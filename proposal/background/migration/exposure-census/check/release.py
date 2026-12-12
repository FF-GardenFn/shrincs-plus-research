"""Check the archive and the detached-signature status from a fresh keyring."""
from hashlib import file_digest
import json
from pathlib import Path
import sys

pins = json.loads((Path(__file__).resolve().parents[1]/'tables/run.json').read_text())
release = pins['release']
archive = f'bitcoin-{release}-x86_64-linux-gnu.tar.gz'


def signed_by(lines):
    valid, flagged = {}, set()
    for line in lines:
        fields = line.split()
        if len(fields) < 3 or fields[0] != '[GNUPG:]':
            continue
        kind, signer = fields[1:3]
        if kind == 'BADSIG':
            raise ValueError('Bad signature')
        if kind in ('EXPKEYSIG', 'REVKEYSIG', 'EXPSIG'):
            flagged.add(signer[-16:])
        if kind == 'VALIDSIG':
            valid[signer] = fields[-1]
    return {p for key,p in valid.items() if key[-16:] not in flagged and p in pins['fingerprints']}


def check(folder):
    with (folder/archive).open('rb') as f:
        digest = file_digest(f,'sha256').hexdigest()
    if digest != pins['archive_sha256']:
        sys.exit('Archive hash differs')
    if f'{digest}  {archive}' not in (folder/'SHA256SUMS').read_text().splitlines():
        sys.exit('Pinned hash absent from checksum file')
    with (folder/'status.txt').open() as status:
        signers = signed_by(status)
    if len(signers) < pins['required_builders']:
        sys.exit('Too few valid signatures from distinct pinned primary keys')
    print(f'PASS  {archive}  {digest}  {len(signers)} pinned primary keys')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
