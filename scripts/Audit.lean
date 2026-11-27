import LeanQueueingTheory
import LeanQueueingTheory.Examples.Basic
import LeanQueueingTheory.Examples.ContinuousTime
import LeanQueueingTheory.Examples.Chapter02
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    if `LeanQueueingTheory |>.isPrefixOf name then
      checked := checked + 1
      for ax in ← Lean.collectAxioms name do
        unless allowed.contains ax do
          throwError "Unapproved axiom {ax} in {name}"
  if checked == 0 then
    throwError "No project declarations found"
  logInfo m!"Axiom audit passed for {checked} project declarations (including generated declarations)."
