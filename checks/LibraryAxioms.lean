import ADMath
import ArvesonDouglas
import Lean.Util.CollectAxioms

/-! Check the union of all kernel dependencies of theorem
declarations in the two local libraries, including private theorems. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut mods : NameSet := {}
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`ADMath).isPrefixOf mod || (`ArvesonDouglas).isPrefixOf mod do continue
    mods := mods.insert mod
    match ci with
    | .thmInfo _ => roots := roots.push n
    | _ => pure ()
  if roots.isEmpty then throwError "No project theorems found for kernel audit"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in state.axioms do
    unless allowed.contains ax do throwError "Project proof depends on unexpected axiom {ax}"
  logInfo m!"Checked {roots.size} theorem declarations against the kernel environment."
  logInfo m!"Imported project modules with declarations: {mods.toList.mergeSort Name.quickLt}"
  logInfo m!"Axiom union: {state.axioms.toList.mergeSort Name.quickLt}"
