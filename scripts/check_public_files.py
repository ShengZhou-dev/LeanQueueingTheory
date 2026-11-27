#!/usr/bin/env python3
"""Check the Git publication set, including untracked, non-ignored files."""
from pathlib import Path
import hashlib
import json
import os
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPORTS = {
    'docs/audit-and-roadmap.pdf',
    'docs/reuse-and-continuous-time.pdf',
    'docs/textbook-integration.pdf',
    'docs/virtual-circuit.pdf',
}


def main():
    listing = subprocess.check_output(
        ['git', 'ls-files', '--cached', '--others', '--exclude-standard', '-z'], cwd=ROOT
    )
    names = {os.fsdecode(name) for name in listing.split(b'\0') if name}
    books = json.loads((ROOT / 'docs/references.json').read_text())['books']
    book_hashes = {book['sha256'] for book in books}
    failures = []
    for name in sorted(names):
        path = ROOT / name
        if name.split('/')[0] in {'private', 'tmp', 'dist', '.lake'}:
            failures.append(name)
        elif path.is_symlink():
            failures.append(name + ' (symbolic link)')
        elif path.is_file():
            with path.open('rb') as source:
                head = source.read(1024)
            if path.suffix.lower() == '.epub':
                failures.append(name)
            elif head.startswith(b'%PDF-') or path.suffix.lower() == '.pdf':
                if name not in REPORTS or not head.startswith(b'%PDF-'):
                    failures.append(name)
                elif hashlib.sha256(path.read_bytes()).hexdigest() in book_hashes:
                    failures.append(name + ' (reference book)')
    if failures:
        raise SystemExit('Files outside the public distribution:\n' + '\n'.join(failures))
    print(f'Public file check passed: {len(names)} paths, {len(names & REPORTS)} project PDFs.')


if __name__ == '__main__':
    main()
