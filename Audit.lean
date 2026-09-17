import GIRW
import Lean.Util.CollectAxioms

open Lean Elab Command

/- All project definitions/theorems, including generated auxiliaries, must use
   only Lean's standard logical axioms. In particular this rejects sorryAx,
   custom axioms, and compiler-trust axioms used by native decision procedures.
   Exact type checks below additionally require unconditional proofs of all
   three original end-to-end specifications.
-/
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    if (`GIRW).isPrefixOf name then
      if info.isAxiom then
        throwError "Project axiom declaration: {name}"
      if info.isTheorem || info.isDefinition then
        let axioms ← collectAxioms name
        let forbidden := axioms.filter (fun ax => !allowed.contains ax)
        unless forbidden.isEmpty do
          throwError "Disallowed axioms in {name}: {forbidden}"
        declarations := declarations + 1
        if info.isTheorem then theorems := theorems + 1
  logInfo m!"GIRW_AXIOM_AUDIT_OK declarations={declarations} theorem_constants={theorems}"

#check (GIRW.bhm_verified : GIRW.BHMExpectationStatement)
#check (GIRW.lnr_verified : GIRW.LNRExpectationStatement)
#check (GIRW.lnr_strict_verified : GIRW.LNRStrictStatement)

#print axioms GIRW.bhm_verified
#print axioms GIRW.lnr_verified
#print axioms GIRW.lnr_strict_verified

run_cmd logInfo "GIRW_MAIN_THEOREMS_CHECKED"
