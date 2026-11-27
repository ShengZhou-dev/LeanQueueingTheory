#!/usr/bin/env python3
"""Build the library/examples and audit the project namespace's axiom closure."""
from pathlib import Path
import re
import subprocess
import check_curriculum

ROOT = Path(__file__).resolve().parents[1]


def without_comments(source):
    """Remove nested Lean block comments and line comments for the source guard."""
    out, i, depth = [], 0, 0
    while i < len(source):
        if source.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and source.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end < 0 else end
        else:
            out.append(source[i])
            i += 1
    if depth:
        raise SystemExit('Unterminated Lean block comment')
    return ''.join(out)


files = [ROOT / 'LeanQueueingTheory.lean', *sorted((ROOT / 'LeanQueueingTheory').rglob('*.lean'))]
for path in files:
    # Conservative guard for this source layout, not a general Lean parser.
    code = without_comments(path.read_text())
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', code):
        raise SystemExit(f'Forbidden proof shortcut in {path.relative_to(ROOT)}')
# Project Lean options in lakefile.toml make warnings errors for every built module.
modules = ['.'.join(path.relative_to(ROOT).with_suffix('').parts) for path in files]
subprocess.run(['lake', 'build', *modules], cwd=ROOT, check=True)
subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', 'scripts/Audit.lean'],
               cwd=ROOT, check=True)
check_curriculum.check()
print(f'Validated {len(files)} Lean source files; no proof placeholders or extra axioms.')
