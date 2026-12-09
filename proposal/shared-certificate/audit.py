"""Verify the saved packets and signatures from disk, without running the signer."""
import json
from hashlib import sha256
from pathlib import Path
from group import expand, verify_members
from stateless import CERT, SIZE


def main():
    root = Path(__file__).resolve().parent / 'vectors'
    manifest = json.loads((root/'manifest.json').read_text())
    pub = bytes.fromhex(manifest['public_key'])
    for group in manifest['groups']:
        name = group['label']
        auth, sigs = {}, []
        for item in group['members']:
            i = item['input']
            auth[i] = pub, bytes.fromhex(item['message']), bytes.fromhex(manifest['context'])
            sig = (root/f'{name}-i{i}.sig').read_bytes()
            assert sha256(sig).hexdigest() == item['sha256']
            sigs.append((i, sig))
        decoded = expand((root/f'{name}.group.bin').read_bytes(), auth)
        checks = verify_members(auth, decoded)
        assert decoded == sigs and checks == [(True,c) for c in group['verify_blocks']]
        suffix = (root/f'{name}.suffix.bin').read_bytes()
        cut = SIZE - group['depth']*CERT
        assert all(len(sig) == SIZE and sig[cut:] == suffix for i, sig in sigs)
        sha = sha256(suffix).hexdigest()
        assert sha == group['suffix_sha256']
        print(f'CHECKED {name}: {len(sigs)} originals identical to expansion; all verified; [{cut}:{SIZE}] SHA256={sha}')


if __name__ == '__main__':
    main()
