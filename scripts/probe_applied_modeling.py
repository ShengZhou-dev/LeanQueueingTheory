#!/usr/bin/env python3
"""Recheck one immutable upstream interface with this project's toolchain.

This is an opt-in compatibility probe, not a production dependency or a full
AppliedModelingLib build. Pass --source for an offline, hash-verified source file.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import urllib.request

ROOT = Path(__file__).resolve().parents[1]
COMMIT = '194edcc95df74806a39b961d10dedddc6e730cce'
PATH = 'AppliedModelingLib/Queueing/Lindley/Recursion.lean'
BLOB = 'cb2ad94df569a47173e57b60079e8463428dd6e7'
URL = f'https://raw.githubusercontent.com/nikhgarg/AppliedModelingLib/{COMMIT}/{PATH}'

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--source', type=Path, help='Exact upstream file; its Git blob hash is verified')
args = parser.parse_args()
if args.source:
    data = args.source.read_bytes()
else:
    with urllib.request.urlopen(URL, timeout=60) as response:
        data = response.read()
blob = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
if blob != BLOB:
    raise SystemExit(f'Upstream blob mismatch: expected {BLOB}, got {blob}')
source = data.decode('utf-8')
# Replace only the broad tactic import with focused available imports. No upstream
# definition, theorem statement or proof is modified.
assert source.count('import Mathlib.Tactic\n') == 1
imports = '''import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import LeanQueueingTheory.Queue.Lindley
import Lean.Util.CollectAxioms
'''
source = source.replace('import Mathlib.Tactic\n', imports)
bridge = r'''
namespace LeanQueueingTheory.CompatibilityProbe
open AppliedModelingLib.Probability.Queueing

/-- Reuse the exact upstream initial-state convention through the generic adapter. -/
theorem waiting_eq_aml (initial : ℝ) (service gap : ℕ → ℝ) :
    LeanQueueingTheory.Lindley.waiting initial service gap =
      lindleyWorkloadFrom initial (fun n => service n - gap n) := by
  symm
  apply LeanQueueingTheory.Lindley.eq_waiting_of_recursion rfl
  intro n
  rw [lindleyWorkloadFrom]
  congr 1
  ring

end LeanQueueingTheory.CompatibilityProbe

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if (`AppliedModelingLib.Probability.Queueing).isPrefixOf name ||
        (`LeanQueueingTheory.CompatibilityProbe).isPrefixOf name then
      count := count + 1
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do
          throwError "Unapproved axiom {ax} in {name}"
  if count == 0 then throwError "Empty upstream audit"
  logInfo m!"Upstream compatibility and axiom audit passed: {count} declarations."
'''
output = ROOT / 'tmp' / 'AMLCompatibilityProbe.lean'
output.parent.mkdir(exist_ok=True)
output.write_text(source + '\n' + bridge)
subprocess.run(['lake', 'build', 'LeanQueueingTheory.Queue.Lindley'], cwd=ROOT, check=True)
subprocess.run(['lake', 'env', 'lean', '-DwarningAsError=true', str(output)], cwd=ROOT, check=True)
print(f'Verified {PATH} at {COMMIT}; import-only adjustment and recurrence adapter passed.')
