import CompletedSpectralTheorem
import Lean.Util.CollectAxioms

/-! Audit all theorems in the six spectral supplements, including their
private lemmas, independently of the printed axioms of the main result. -/
open Lean in
run_cmd do
  let env ← getEnv
  let modules : List Name := [`SingularValues, `SingularExpansion, `SpectralEndpoint,
    `SpectralMultiplicity, `GradedSingularFamily, `CompletedSpectralTheorem]
  let mut roots : Array Name := #[]
  let mut covered : NameSet := {}
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modules.contains m do continue
    match ci with
    | .thmInfo _ =>
      roots := roots.push n
      covered := covered.insert m
    | .axiomInfo _ => throwError "Unexpected additional spectral axiom {n}"
    | _ => pure ()
  unless modules.all covered.contains do throwError "Spectral modules missing from audit"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  for ax in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unexpected spectral dependency {ax}"
  logInfo m!"Audited {roots.size} spectral theorem declarations in {modules.length} modules."

#print axioms ADMath.CompletedSpectralTheorem.homogeneous
#print axioms ADMath.CompletedSpectralTheorem.affine_cone
