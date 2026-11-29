import Lean.Replay
import Lean.Util.Path

/-! Replay the compiled local libraries from their kernel declaration data.
Run with the exact LEAN_PATH of a successful project compilation:
  lean --run checks/KernelReplay.lean .
The optional directory argument locates the lean/ and mathlib/ source roots.
Only external modules are imported into the destination environment. -/
open Lean System

namespace KernelReplayCheck

partial def sourceModules (dir : FilePath) (modulePrefix : Name) : IO (Array Name) := do
  let mut result := #[]
  for ent in ← dir.readDir do
    if ← ent.path.isDir then
      result := result ++ (← sourceModules ent.path (modulePrefix.str ent.fileName))
    else if ent.path.extension == some "lean" then
      let some stem := ent.path.fileStem | throw <| IO.userError s!"Invalid Lean source: {ent.path}"
      result := result.push (modulePrefix.str stem)
  return result

def replayProject (root : FilePath) : IO Unit := do
  initSearchPath (← findSysroot)
  let names := ((← sourceModules (root / "lean") .anonymous) ++
    (← sourceModules (root / "mathlib") .anonymous)).qsort Name.quickLt
  if names.isEmpty then throw <| IO.userError "No project modules found"
  let project := names.foldl (fun (acc : NameSet) n => acc.insert n) {}
  let source ← importModules (names.map (fun name => { module := name })) {} (loadExts := false)
  for name in names do
    unless source.header.moduleNames.contains name do
      throw <| IO.userError s!"Missing compiled project module: {name}"
  let external := source.header.moduleNames.filter (fun n => !project.contains n)
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut batches : Std.HashMap Name (Std.HashMap Name ConstantInfo) := {}
  let mut theorems := 0
  let mut skipped := 0
  let mut contributing : NameSet := {}
  for (name, ci) in source.constants do
    let some idx := source.getModuleIdxFor? name | continue
    let mod := source.header.moduleNames[idx.toNat]!
    if project.contains mod then
      constants := constants.insert name ci
      batches := batches.insert mod ((batches.getD mod {}).insert name ci)
      contributing := contributing.insert mod
      if ci.isUnsafe || ci.isPartial then skipped := skipped+1
      else
        match ci with
        | .axiomInfo _ => throw <| IO.userError s!"Unexpected safe project axiom: {name}"
        | .thmInfo _ => theorems := theorems+1
        | _ => pure ()
  if theorems == 0 then throw <| IO.userError "No local theorem declaration found"
  IO.println s!"Source: {names.size} local modules ({contributing.toList.length} with declarations), {external.size} external dependency modules"
  IO.println s!"Collected: {constants.size} local declarations, {theorems} safe theorems, {skipped} unsafe or partial declarations"
  let target ← importModules (external.map (fun name => {module := name})) {} (loadExts := false)
  for n in target.header.moduleNames do
    if project.contains n then throw <| IO.userError s!"Destination imported local module: {n}"
  for (n, _) in constants do
    if (target.toKernelEnv.find? n).isSome then
      throw <| IO.userError s!"Destination already contains local declaration: {n}"
  IO.println "Destination checked: zero local modules and zero local declarations"
  -- Isolate each source module's elaborator-private auxiliary namespace.
  -- ofKernelEnv retains only the kernel environment already verified so far.
  -- No project declarations are imported or inserted by this conversion.
  let stdout ← IO.getStdout
  stdout.flush
  let mut checked := target
  let mut count := 0
  for mod in source.header.moduleNames do
    let some batch := batches[mod]? | continue
    checked ← Environment.replay batch ((Environment.ofKernelEnv checked.toKernelEnv).setMainModule mod)
    count := count+1
    if count % 20 == 0 then
      IO.println s!"Replayed {count}/{contributing.toList.length} declaration-bearing project modules"
      stdout.flush
  -- Consult the kernel map directly. Environment.contains queries the
  -- elaborator's asynchronous name index, which ofKernelEnv does not rebuild.
  let kernel := checked.toKernelEnv
  let mut verified := 0
  for (name, ci) in constants do
    unless ci.isUnsafe || ci.isPartial do
      let some replayed := kernel.find? name |
        throw <| IO.userError s!"Declaration missing after replay: {name}"
      unless replayed.type == ci.type do
        throw <| IO.userError s!"Declaration type changed after replay: {name}"
      verified := verified+1
  for required in [`ADMath.VerifiedHomogeneous.paper, `ADMath.VerifiedAlgebraicQuotients.homogeneous] do
    unless constants.contains required && (kernel.find? required).isSome do
      throw <| IO.userError s!"Required theorem missing after replay: {required}"
  IO.println s!"KernelReplay VERIFIED: {verified} safe declarations including {theorems} theorems"

end KernelReplayCheck

def main (args : List String) : IO Unit := do
  let root : FilePath ← match args with
    | [] => pure "."
    | [root] => pure root
    | _ => throw <| IO.userError "usage: lean --run checks/KernelReplay.lean [project-root]"
  KernelReplayCheck.replayProject root
