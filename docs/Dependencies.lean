import Lean
import Solution

/-! Read-only audit of the loaded declarations. This file is outside the proof imports. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut work := [``Fivefold.weak_fivefold]
  for _ in [:100000] do
    let n :: rest := work | break
    work := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing declaration {n}"
    for c in ci.getUsedConstantsAsSet do
      if (`Fivefold).isPrefixOf c || (`_private.WeakFivefold).isPrefixOf c ||
          (`_private.Solution).isPrefixOf c then
        if !seen.contains c then work := c :: work
  unless work.isEmpty do throwError "unfinished dependency traversal"
  for n in seen do
    if (`Fivefold).isPrefixOf n then IO.println s!"reachable {n}"
