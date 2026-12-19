"""Translate GitHub's protected math delimiters for literal page comparisons."""
import re

# Skip ordinary inline code. Only the $-wrapped code spans are inline math.
_SPAN = re.compile(r'\$`([^`$\n]+)`\$|`[^`\n]*`')


def page_text(markdown):
    """Keep the original TeX, prose and quoted text used by the page checks."""
    lines = markdown.splitlines(keepends=True)
    fence = None
    for i, line in enumerate(lines):
        marker = line.rstrip("\n")
        if fence is None:
            if marker.startswith("```"):
                fence = marker
                if marker == "```math":
                    lines[i] = line.replace(marker, "$$")
            else:
                lines[i] = _SPAN.sub(lambda m: "$" + m[1] + "$" if m[1] else m[0], line)
        elif marker == "```":
            if fence == "```math":
                lines[i] = line.replace(marker, "$$")
            fence = None
        elif fence == "```math" and marker.endswith(r"\\%"):
            # The empty TeX comment stops GitHub escaping an end-of-line row break.
            lines[i] = marker[:-1] + line[len(marker):]
    if fence is not None:
        raise ValueError("Unclosed Markdown fence")
    return "".join(lines)
