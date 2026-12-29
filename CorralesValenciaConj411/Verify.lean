/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CorralesValenciaConj411

/-!
# Axiom Verification (`CorralesValenciaConj411.Verify`)

Audits all eight explicitly stated comparison theorems in `CorralesValenciaConj411` (all 8
compared declarations matching `Challenge.lean`) via `#print axioms`, verifying only the standard
axioms `{propext, Classical.choice, Quot.sound}` with zero `sorry` and zero `native_decide`.
-/

#print axioms CorralesValenciaConj411.twoMatching_minor_eq_pm_principalMinor
#print axioms CorralesValenciaConj411.principalMinor_mem_criticalIdeal
#print axioms CorralesValenciaConj411.principalMinor_leadingTerm_universal
#print axioms CorralesValenciaConj411.feasibleLoopSet_iff_pathCover
#print axioms CorralesValenciaConj411.pathCover_minmax
#print axioms CorralesValenciaConj411.topDegree_mem_contains_feasible
#print axioms CorralesValenciaConj411.candidateBasis_isReducedUniversalGrobnerBasis
#print axioms CorralesValenciaConj411.corrales_valencia_conj_4_11
