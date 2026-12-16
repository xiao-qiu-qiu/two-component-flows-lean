import TwoComponentFlows

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#check TwoComponentFlows.signed_cut
#check TwoComponentFlows.minimum_size
#check TwoComponentFlows.counterexample
#check TwoComponentFlows.acz_extension_false
#check TwoComponentFlows.sharp_minimum

#print axioms TwoComponentFlows.signed_cut
#print axioms TwoComponentFlows.minimum_size
#print axioms TwoComponentFlows.counterexample
#print axioms TwoComponentFlows.acz_extension_false
#print axioms TwoComponentFlows.sharp_minimum

run_cmd do
  let env ← getEnv
  let modules := #[`FlowCuts, `FlowGraph, `FlowThree, `FlowBounds, `FlowExample,
    `FlowDual, `TwoComponentFlows]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  unless count == modules.size do throwError "Missing project module"
  for ax in allowed do
    unless found.contains ax do throwError "Expected dependency missing {ax}"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``TwoComponentFlows.signed_cut, ``TwoComponentFlows.minimum_size,
      ``TwoComponentFlows.counterexample, ``TwoComponentFlows.acz_extension_false,
      ``TwoComponentFlows.sharp_minimum] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
