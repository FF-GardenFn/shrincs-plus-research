"""python3 -B work/print_report.py -> REPORT.pdf, exactly three A4 pages.
Small standard-library typesetter for this report. Uses the PDF core Helvetica
fonts, so no font files, browser, external packages or network are needed.
"""
from pathlib import Path
import re
import unicodedata
from functools import lru_cache
HERE=Path(__file__).resolve().parent
# Standard Helvetica advance widths, ASCII 32..126, in 1/1000 em.
FONT=[278,278,355,556,556,889,667,191,333,333,389,584,278,333,278,278]+[556]*10+[278,278,584,584,584,556,1015]+[667,667,722,722,667,611,778,722,278,500,667,556,833,722,778,667,778,722,667,611,722,667,944,667,667,611]+[278,278,278,469,556,333]+[556,556,500,556,556,278,556,556,222,222,500,222,833,556,556,556,556,333,500,278,556,500,722,500,500,500]+[334,260,334,584]
assert len(FONT)==95
SUPER='⁰¹²³⁴⁵⁶⁷⁸⁹⁻⁺ᵛⁱ';SUB='₀₁₂₃₄₅₆₇₈₉ᵢ';sup=str.maketrans(SUPER,'0123456789-+vi');sub=str.maketrans(SUB,'0123456789i')
REPL={'·':'*','×':'x','−':'-','→':' -> ','≥':'>=','≤':'<=','²':'^2','δ':'delta_','μ':'mu','θ':'theta','∏':'prod','⌊':'floor(','⌋':')','⌈':'ceil(','⌉':')','–':'-','—':' -- ','’':"'",'“':'"','”':'"','…':'...','Σ':'sum','′':"'"}
def clean(s):
    s=re.sub(r'\[([^\]]+)\]\([^)]+\)',r'\1',s).replace('**','').replace('`','')
    s=re.sub('['+SUPER+']+',lambda m:'^'+m[0].translate(sup),s);s=re.sub('['+SUB+']+',lambda m:'_'+m[0].translate(sub),s)
    s=''.join(REPL.get(c,c) for c in s);s=unicodedata.normalize('NFKD',s)
    if not s.isascii():raise ValueError('unmapped characters: '+repr([c for c in s if not c.isascii()]))
    return ' '.join(s.split())
@lru_cache(None)
def width(s):return sum(FONT[ord(c)-32] for c in s)/1000

def wrap(s,w,pt):
    lines=[];line=''
    for word in s.split():
        if line and width(line+' '+word)*pt>w:lines.append(line);line=''
        while width(word)*pt>w:
            cut=1
            while cut<len(word) and width(word[:cut+1])*pt<=w:cut+=1
            lines.append(word[:cut]);word=word[cut:]
        if word:line=(line+' '+word).strip()
    return lines+[line] if line else lines

def elements(s):
    lines=iter(s.splitlines());table=[]
    for raw in lines:
        if raw.startswith('|'):
            cells=[t.strip() for t in raw.strip('|').split('|')]
            if not re.fullmatch('[: -]+',cells[0]):table.append(cells)
        else:
            if table:yield ('table',table);table=[]
            if raw.strip():yield ('para',raw.strip())
    if table:yield ('table',table)

def escape(s):return s.replace('\\','\\\\').replace('(','\\(').replace(')','\\)')
W=595.28;H=841.89;M=33; usable=W-2*M

def render(src,num,pt):
    out=[]; y=H-46; leading=pt*1.21
    def txt(x,y,s,size,font='F1',fg='.12 .16 .21'):
        out.append(f'BT /{font} {size:.2f} Tf {fg} rg 1 0 0 1 {x:.2f} {y:.2f} Tm ({escape(s)}) Tj ET')
    def rect(x,y,w,h,fg):out.append(f'{fg} rg {x:.2f} {y:.2f} {w:.2f} {h:.2f} re f')
    txt(M,H-24,'HASH-BASED SIGNATURES   /   REFERENCE ROW 2822',8,'F2','.15 .30 .38');txt(W-89,H-24,f'AUDIT   {num} / 3',8,'F2','.15 .30 .38');rect(M,H-30,usable,.9,'.25 .47 .53')
    for which,data in elements(src):
        if which=='para':
            # Separate inline bold lead from the following detail; measurements
            # for core Helvetica Bold allow a conservative 9% extra line width.
            m=re.match(r'^\*\*(.*?)\*\*\s*(.*)$',data)
            parts=[(clean(m[1]),True),(clean(m[2]),False)] if m else [(clean(data),False)]
            for string,bold in parts:
                if not string:continue
                sz=pt+.45 if bold else pt
                for line in wrap(string,usable/(1.09 if bold else 1),sz):
                    txt(M,y,line,sz,'F2' if bold else 'F1');y-=leading*(1.03 if bold else 1)
            y-=pt*.48
        else:
            k=clean(data[0][0]);fr=([.16,.45,.39] if k=='Field' else [.14,.408,.452] if k=='Blocks' else [.48,.27,.25] if k.startswith('Per-query') else [.26,.74]);cw=[p*usable for p in fr]; sz=pt-.35
            for i,row in enumerate(data):
                assert len(row)==len(cw)
                cells=[wrap(clean(cell),(w-9)/(1.09 if i==0 else 1),sz) for cell,w in zip(row,cw)]
                height=max(map(len,cells))*leading+pt*.45;rect(M,y-height+sz+1,usable,height,'.88 .93 .94' if not i else ('.96 .97 .975' if i%2 else '1 1 1'))
                x=M
                for cell,w in zip(cells,cw):
                    for j,line in enumerate(cell):txt(x+4,y-1-j*leading,line,sz,'F2' if not i else 'F1')
                    x+=w
                y-=height
            y-=pt*.56
    txt(M,20,'Reference bounds and design estimates; exact witnesses in the accompanying Python scripts.',7.4,fg='.35 .40 .43')
    return y,'\n'.join(out).encode('ascii')

def main():
    pages=re.split(r'<div[^\n]*break-after[^\n]*></div>',(HERE/'REPORT.md').read_text());assert len(pages)==3
    objects=[b'',b'']
    def obj(val):objects.append(val);return len(objects)
    reg=obj(b'<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>'); bold=obj(b'<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica-Bold >>'); page_ids=[]
    for i,page in enumerate(pages,1):
        for tenth in range(106,84,-1):
            size=tenth/10;y,bs=render(page,i,size)
            if y>=34:break
        else:raise ValueError(f'page {i} exceeds printable height')
        cid=obj(f'<< /Length {len(bs)} >>\nstream\n'.encode()+bs+b'\nendstream');page_ids.append(obj(f'<< /Type /Page /Parent 2 0 R /MediaBox [0 0 {W} {H}] /Resources << /Font << /F1 {reg} 0 R /F2 {bold} 0 R >> >> /Contents {cid} 0 R >>'.encode()));print(f'page {i}: {size:.1f} pt body, bottom {y:.1f} pt')
    objects[0]=b'<< /Type /Catalog /Pages 2 0 R >>';objects[1]=('<< /Type /Pages /Count 3 /Kids ['+' '.join(f'{i} 0 R' for i in page_ids)+'] >>').encode()
    pdf=bytearray(b'%PDF-1.4\n');offs=[0]
    for i,v in enumerate(objects,1):offs.append(len(pdf));pdf.extend(f'{i} 0 obj\n'.encode()+v+b'\nendobj\n')
    start=len(pdf);pdf.extend(f'xref\n0 {len(offs)}\n0000000000 65535 f \n'.encode());pdf.extend(b''.join(f'{offset:010d} 00000 n \n'.encode() for offset in offs[1:]));pdf.extend(f'trailer\n<< /Size {len(offs)} /Root 1 0 R >>\nstartxref\n{start}\n%%EOF\n'.encode());(HERE/'REPORT.pdf').write_bytes(pdf)
if __name__=='__main__':main()
