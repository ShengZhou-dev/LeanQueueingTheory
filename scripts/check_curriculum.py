#!/usr/bin/env python3
"""Check curriculum metadata and resolve every proof link in the Lean environment.

Run after `lake build`; no reference PDF or extra Python package is needed in CI.
This checks traceability, not mathematical equivalence to a prose textbook claim.
"""
from pathlib import Path
import json
import re
import subprocess
import curriculum_tables

ROOT = Path(__file__).resolve().parents[1]


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def aggregate_status(rows):
    statuses = {r['status'] for r in rows}
    if not statuses:
        return 'context'
    if len(statuses) == 1:
        return statuses.pop()
    if statuses == {'proved', 'refuted'}:
        return 'resolved_with_counterexamples'
    return 'partial'


def check():
    data = json.loads((ROOT / 'docs/textbook-coverage.json').read_text())
    items, sections = data['items'], data['sections']
    ids = [r['id'] for r in items]
    require(len(ids) == len(set(ids)), 'Duplicate curriculum item ID')
    expected = {f'T{c}.{i}' for c, n in [(2, 6), (3, 3), (5, 4), (6, 8), (7, 25), (8, 16)]
                for i in range(1, n + 1)}
    actual = {r['id'] for r in items if r['kind'] == 'theorem'}
    require(actual == expected, f'Numbered theorem mismatch: {actual ^ expected}')
    require((ROOT / 'docs/textbook-theorem-index.tex').read_text() == curriculum_tables.render(data),
            'Stale report index: run python3 scripts/curriculum_tables.py')
    section_ids = {s['id'] for s in sections}
    require(len(section_ids) == len(sections), 'Duplicate section ID')
    require({c['number'] for c in data['chapters']} == set(range(1, 9)), 'Missing chapter')
    allowed_status = set(data['policy']['status'])
    names = set()
    for r in items:
        require(r['section'] in section_ids, f'Unknown section in {r["id"]}')
        require(r['chapter'] == int(r['section'].split('.')[0]), f'Chapter mismatch: {r["id"]}')
        require(r['status'] in allowed_status and r['scope'], f'Missing status/scope: {r["id"]}')
        require((r['status'] in ('proved', 'partial', 'refuted')) == bool(r['lean_declarations']),
                f'Proof/status mismatch: {r["id"]}')
        if r['status'] == 'refuted':
            require((r.get('original_statement') or r.get('original_statement_tex')) and r.get('counterexample'),
                    f'Missing original statement or counterexample: {r["id"]}')
        for name in r['lean_declarations']:
            require(re.fullmatch(r'LeanQueueingTheory(?:\.[A-Za-z_][A-Za-z_0-9]*)+', name),
                    f'Invalid declaration name: {name}')
            names.add(name)
    for r in [*items, *sections, *data['chapters']]:
        require(r['pdf_page'] == r['printed_page'] + data['source']['page_offset']
                and 0 < r['pdf_page'] <= data['source']['pdf_pages'], 'Invalid source locator')
    by_id = {r['id']: r for r in items}
    for chapter in data['chapters']:
        rows = [r for r in items if r['chapter'] == chapter['number']]
        require(chapter['status'] == aggregate_status(rows), f'Stale chapter status: {chapter["number"]}')
    for s in sections:
        expected_items = {r['id'] for r in items if r['section'] == s['id']
                          or r['section'].startswith(s['id'] + '.')}
        require(set(s['items']) == expected_items, f'Stale section index: {s["id"]}')
        related = set(s.get('related_items', []))
        require(related <= by_id.keys(), f'Unknown cross-reference: {s["id"]}')
        expected_status = aggregate_status(by_id[item] for item in expected_items | related)
        require(s['status'] == expected_status, f'Stale section status: {s["id"]}')
    refs = json.loads((ROOT / 'docs/references.json').read_text())
    ref_ids = {r['id'] for r in refs['books']}
    require(len(ref_ids) == len(refs['books']), 'Duplicate reference ID')
    for assignment in refs['chapter_assignments']:
        require(set(assignment['references']) <= ref_ids, 'Unknown assigned reference')
    scratch = ROOT / 'tmp' / 'curriculum-audit'
    scratch.mkdir(parents=True, exist_ok=True)
    quoted = ',\n    '.join('`' + name for name in sorted(names))
    audit = scratch / 'ProofLinks.lean'
    audit.write_text('''import LeanQueueingTheory
open Lean in
run_cmd do
  let env ← getEnv
  let names : List Name := [
    ''' + quoted + ''']
  for name in names do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Curriculum proof link is not an imported theorem: {name}"
  logInfo m!"Curriculum links resolved: {names.length} theorems."
''')
    subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(audit)],
                   cwd=ROOT, check=True)
    print(f'Curriculum checked: 8 chapters, {len(sections)} sections, '
          f'{len(expected)} numbered theorems, {len(items)} tracked items.')


if __name__ == '__main__':
    check()
