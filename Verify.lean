import Theorem2
import Lean.Util.CollectAxioms

/-! # Theorem statements and axiom checks -/

#check ExpSpacing.lemma1
#check SimplexLP.lemma5
#check SimplexLP.lemma6
#check SimplexLP.lemma7
#check SimplexLP.lemma8
#check SimplexLP.theorem2

#print axioms ExpSpacing.lemma1
#print axioms SimplexLP.lemma5
#print axioms SimplexLP.lemma6
#print axioms SimplexLP.lemma7
#print axioms SimplexLP.lemma8
#print axioms SimplexLP.theorem2

-- Reject unexpected axioms in the main theorems and their variants.
open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Name := [
    ``ExpSpacing.lemma1, ``SimplexLP.lemma5, ``SimplexLP.lemma6,
    ``SimplexLP.lemma7, ``SimplexLP.lemma8, ``SimplexLP.theorem2,
    ``SimplexLP.lemma5_explicit, ``SimplexLP.lemma6_product,
    ``SimplexLP.lemma7_iid, ``SimplexLP.lemma7_upper, ``SimplexLP.lemma8_lower,
    ``SimplexLP.simplexTerm_littleO, ``SimplexLP.theorem2_ratio,
    ``SimplexLP.theorem2_unique]
  for decl in targets do
    let .thmInfo _ ← getConstInfo decl
      | throwError "{decl} is not a theorem"
    let deps ← collectAxioms decl
    for dep in deps do
      unless allowed.contains dep do
        throwError "{decl} depends on an unexpected axiom: {dep}"
    logInfo m!"PASS {decl}  {deps.qsort Name.lt |>.toList}"
  logInfo m!"Axiom audit passed for {targets.length} theorems."
