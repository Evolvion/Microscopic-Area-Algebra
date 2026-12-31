import AreaAlgebra
import Lean

/-! Audit the actual declarations in every imported project module. This
also covers private proofs, generated declarations and definitions used to
state the results. The replay script cross-checks this output against the
source tree and counts the explicitly named theorem and lemma statements. -/

open Lean

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  let mut publicProofs := 0
  let mut declarations := 0
  let mut modules := 0
  for mod in env.header.moduleNames, md in env.header.moduleData do
    unless (`AreaAlgebra).isPrefixOf mod do continue
    modules := modules + 1
    IO.println s!"MODULE {mod}"
    for ci in md.constants do
      let name := ci.name
      if ci.isAxiom then throwError "local axiom {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      declarations := declarations + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} uses unexpected axiom {ax}"
        unless used.contains ax do used := used.push ax
      if ci.isTheorem && !isPrivateName name && !name.isInternal && !name.hasMacroScopes then
        publicProofs := publicProofs + 1
        IO.println s!"PROOF {name}"
  if publicProofs == 0 then throwError "no project proofs found"
  IO.println s!"Audited {declarations} declarations in {modules} modules."
  IO.println s!"Axioms used: {used.toList}"

  -- Follow actual local declaration dependencies, including definitions
  -- and generated auxiliaries. The driver counts only named statements.
  for (tag,root) in #[("EXAMPLE", `AreaAlgebra.CurrentExample.realized),
      ("NORM", `AreaAlgebra.CurrentPhysical.compression),
      ("CYCLIC", `AreaAlgebra.CurrentPhysical.cyclic),
      ("DUAL", `AreaAlgebra.CurrentDual.lineDual),
      ("FLOW", `AreaAlgebra.CurrentLemma.compression)] do
    let mut remaining := #[root]
    let mut seen : NameSet := {}
    while !remaining.isEmpty do
      let name := remaining.back!
      remaining := remaining.pop
      if seen.contains name then continue
      seen := seen.insert name
      let some m := env.getModuleIdxFor? name | continue
      let mod := env.header.moduleNames[m.toNat]!
      unless (`AreaAlgebra).isPrefixOf mod do continue
      let some ci := env.find? name | continue
      if tag == "EXAMPLE" then
        for banned in #[`AreaAlgebra.CurrentNet, `AreaAlgebra.CurrentPhysical,
            `AreaAlgebra.CurrentImplementation, `AreaAlgebra.CurrentDual,
            `AreaAlgebra.CurrentInvariant.Kinetic] do
          if banned.isPrefixOf name then
            throwError "{root} depends on representation input {name}"
      if tag != "FLOW" then
        for banned in #[`AreaAlgebra.CurrentFlow, `AreaAlgebra.CurrentProjected,
            `AreaAlgebra.CurrentRegular, `AreaAlgebra.CurrentStress.Comparison,
            `AreaAlgebra.CurrentLemma.Realization] do
          if banned.isPrefixOf name then
            throwError "{root} depends on the alternate stress flow via {name}"
      if ci.isTheorem then IO.println s!"TRACE {tag} {name}"
      for d in ci.getUsedConstantsAsSet do
        if !seen.contains d then remaining := remaining.push d
