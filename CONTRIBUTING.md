# Contributing

Use the pinned toolchain and run `python3 scripts/check.py` before submitting.
Keep public results in the `LeanQueueingTheory` namespace and add imports to the
umbrella module. Examples belong in `LeanQueueingTheory/Examples/`.

For each mathematical addition, document the textbook location, exact assumptions,
units and indexing convention, whether it is deterministic, algebraic, probabilistic
or asymptotic, and the relationship to Mathlib and existing queueing libraries.
Use focused Mathlib imports. Prove integrability/summability where expectations or
infinite sums require them. Check boundary cases such as zero arrivals, empty
cohorts, and finite-window truncation.

Do not introduce proof placeholders or project axioms. Do not assume the desired
queueing conclusion as a field of a model and then advertise projecting that field
as a proof of the original theorem. An interface consequence is legitimate when
its scope and unproved construction obligations are explicit.

The course order and proof status live in `docs/textbook-coverage.json`. For a new
result, record its exact scope and fully qualified theorem names, then run
`python3 scripts/curriculum_tables.py` to refresh the report index. The checker
resolves these links in Lean and checks the numbered-theorem inventory. Do not
mark a process theorem complete after proving only a one-time marginal result.
Record English-reference pages actually checked in `docs/references.json`;
planned reference assignments do not count as reviewed evidence.

Keep research-paper-specific assumptions out of the generic library. Preserve
upstream authorship and licenses when reusing source. Local reference books and
extracted textbook material belong outside the public distribution. Put author-only notes and their editable sources under the ignored `private/` directory. Run `python3 scripts/check_public_files.py` in the checkout before preparing a release.

Mathematical reports use editable LaTeX source and compiled formulas, including
inline formulas. Rebuild and visually inspect PDFs after changes:

```sh
xelatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/audit-and-roadmap.tex
python3 scripts/curriculum_tables.py
xelatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/textbook-integration.tex
```
