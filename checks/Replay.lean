import Lean

/- A separate audit tool. The proof modules do not import this file.
   Read its constants, import only its external dependencies, and
   ask Lean's own kernel to replay the logical declarations. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut defs : Std.HashMap Name ConstantInfo := {}
  let mut imports : Array Import := #[]
  unless args.length == 1 do throw (IO.userError "Expected one proof module")
  let mut runtime : Std.HashSet Name := {}
  let mut count := 0
  for file in args do
    let (data, _) ← readModuleData file
    for imp in data.imports do
      if imp.module == `Init || imp.module.getRoot == `Mathlib then
        unless imports.any (fun i => i.module == imp.module) do
          imports := imports.push imp
    for c in data.constants do
      -- Match Lean.Environment.replay on partial runtime implementations
      -- of terminating recursive definitions. Replay the logical definition.
      if c.isPartial then
        unless c.name.toString.endsWith "._unsafe_rec" do
          throw (IO.userError s!"Unexpected partial declaration {c.name}")
        runtime := runtime.insert c.name
        continue
      -- Lean's compiler also emits unsafe runtime implementations. They
      -- cannot be used by the proof or imported into the replay environment.
      if c.isUnsafe then
        match c with
        | .defnInfo _ => runtime := runtime.insert c.name
        | .axiomInfo _ =>
          -- The compiler represents some specializations with unsafe
          -- placeholder constants. Never add them to the logical base.
          let parts := c.name.toString.splitOn "._spec_"
          unless parts.length > 1 && (parts.getLast?.getD "").toNat?.isSome do
            throw (IO.userError s!"Unexpected runtime placeholder {c.name}")
          runtime := runtime.insert c.name
        | _ => throw (IO.userError s!"Unexpected unsafe constant {c.name}")
        continue
      match c with
      | .axiomInfo _ => throw (IO.userError s!"New axiom {c.name}")
      | .thmInfo _ => count := count + 1
      | _ => pure ()
      if defs.contains c.name then throw (IO.userError s!"Duplicate declaration {c.name}")
      defs := defs.insert c.name c
  for n in [`SampleCompression.Pentagon.Scheme, `SampleCompression.Pentagon.UCS,
            `SampleCompression.Pentagon.vc_exact, `SampleCompression.Pentagon.joined_bounds,
            `SampleCompression.Pentagon.joined_limit, `SampleCompression.Pentagon.strict_conjecture_false] do
    unless defs.contains n do throw (IO.userError s!"Missing declaration {n}")
  for (name, c) in defs do
    for dep in c.getUsedConstantsAsSet do
      if runtime.contains dep then throw (IO.userError s!"Runtime dependency {dep} in {name}")
  IO.println s!"Excluded {runtime.size} runtime constants. No logical declaration refers to them."
  let base ← importModules imports {} 0
  for (n, _) in defs do
    if base.contains n then throw (IO.userError s!"Import collision {n}")
  let checked ← base.replay defs
  for (n, _) in defs do
    unless checked.contains n do throw (IO.userError s!"Missing after replay {n}")
  let names := defs.keys
  let collect : CollectAxioms.M Unit := do
    for n in names do CollectAxioms.collect n
  let (_, s) := ((collect.run checked).run {})
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in s.axioms do
    unless allowed.contains n do throw (IO.userError s!"Unexpected axiom {n}")
  IO.println s!"Kernel replay passed for {args.length} modules, {defs.size} constants, {count} theorem declarations."
  IO.println s!"Axioms across the replayed declarations {s.axioms}"
