/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Challenge

/-!
# Definition Tests and Hypothesis-Satisfiability Witnesses (`CorralesValenciaConj411.Sanity`)

Standalone tests against `Challenge.lean` (zero extra imports):
* Hypothesis-satisfiability witnesses for all eight compared theorems (`C1`–`C8`), including
  the nontrivial two-vertex path tree `P₂ = (⊤ : SimpleGraph (Fin 2))`.
* Affirmative and negative tests covering all 16 project-local specification definitions
  in `Challenge.lean`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CorralesValenciaConj411.Sanity

open CorralesValenciaConj411

/-- Two-vertex path tree `P₂` on `Fin 2`. -/
abbrev P2 : SimpleGraph (Fin 2) := ⊤

/-- One-vertex tree `P₁` on `Fin 1`. -/
abbrev P1 : SimpleGraph (Fin 1) := ⊥

/-- Lift a `MonomialOrder.{0, 0}` to an arbitrary synonym universe `u` via `ULift`. -/
private noncomputable def liftMonomialOrder.{u} {V : Type} (m : MonomialOrder.{0, 0} V) :
    MonomialOrder.{0, u} V where
  syn := ULift.{u} m.syn
  addCommMonoidSyn := inferInstance
  linearOrderSyn :=
    LinearOrder.lift' ULift.down (fun a b h => by cases a; cases b; exact congrArg ULift.up h)
  isOrderedAddMonoid_syn :=
    { add_le_add_left := fun a b h c =>
        m.isOrderedAddMonoid_syn.add_le_add_left a.down b.down h c.down }
  toSyn :=
    { toFun := fun x => ULift.up (m.toSyn x)
      invFun := fun y => m.toSyn.symm y.down
      left_inv := fun x => m.toSyn.left_inv x
      right_inv := fun y => by cases y; exact congrArg ULift.up (m.toSyn.right_inv _)
      map_add' := fun x y => congrArg ULift.up (m.toSyn.map_add x y) }
  toSyn_monotone := fun _ _ h => m.toSyn_monotone h
  wellFoundedLT_syn := InvImage.wf ULift.down m.wellFoundedLT_syn

private lemma P1_isTree : P1.IsTree :=
  SimpleGraph.IsTree.of_subsingleton

private lemma P2_isTree : P2.IsTree := by
  refine ⟨SimpleGraph.Connected.mk ?_, ?_⟩
  · intro u v
    by_cases huv : u = v
    · exact huv ▸ SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable (show P2.Adj u v from huv)
  · exact SimpleGraph.IsAcyclic.of_card_le_two (by simp)

private lemma P2_edge_mem : s((0 : Fin 2), (1 : Fin 2)) ∈ P2.edgeSet := by
  show P2.Adj 0 1
  decide

private lemma P2_isTwoMatching_edge :
    IsTwoMatching P2 1 {s((0 : Fin 2), (1 : Fin 2))} ∅ := by
  refine ⟨?_, by simp, ?_⟩
  · intro e he
    rw [Finset.mem_singleton] at he
    exact he ▸ P2_edge_mem
  · intro v
    cases v using Fin.cases with
    | zero => decide
    | succ j =>
      cases j using Fin.cases with
      | zero => decide
      | succ k => exact Fin.elim0 k

/-! ### Hypothesis-Satisfiability Witnesses -/

/-- Hypothesis-satisfiability witness for `twoMatching_minor_eq_pm_principalMinor` (C1),
on the two-vertex tree `P₂` with `j = 1`, `E = {s(0, 1)}`, `F = ∅`. -/
theorem twoMatching_minor_eq_pm_principalMinor_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : DecidableRel T.Adj) (_ : T.IsTree) (j : ℕ) (E : Finset (Sym2 V))
      (F : Finset V) (_ : IsTwoMatching T j E F), True :=
  ⟨Fin 2, inferInstance, inferInstance, P2, inferInstance, P2_isTree,
    1, {s(0, 1)}, ∅, P2_isTwoMatching_edge, trivial⟩

/-- Hypothesis-satisfiability witness for `principalMinor_mem_criticalIdeal` (C2). -/
theorem principalMinor_mem_criticalIdeal_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : DecidableRel T.Adj) (_ : T.IsTree) (j : ℕ) (F : Finset V)
      (_ : IsFeasibleLoopSet T j F), True :=
  ⟨Fin 2, inferInstance, inferInstance, P2, inferInstance, P2_isTree,
    1, ∅, ⟨{s(0, 1)}, P2_isTwoMatching_edge⟩, trivial⟩

/-- Hypothesis-satisfiability witness for `principalMinor_leadingTerm_universal` (C3). -/
theorem principalMinor_leadingTerm_universal_nonvacuous :
    ∃ (V : Type) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : DecidableRel T.Adj) (F : Finset V) (m : MonomialOrder V), True :=
  ⟨Fin 2, inferInstance, P2, inferInstance, {0, 1},
    liftMonomialOrder (MonomialOrder.degLex (σ := Fin 2)), trivial⟩

/-- Hypothesis-satisfiability witness for `feasibleLoopSet_iff_pathCover` (C4). -/
theorem feasibleLoopSet_iff_pathCover_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : T.IsTree) (j : ℕ) (_ : j ≤ Fintype.card V) (_ : Finset V), True :=
  ⟨Fin 2, inferInstance, inferInstance, P2, P2_isTree, 1, by decide, ∅, trivial⟩

/-- Hypothesis-satisfiability witness for `pathCover_minmax` (C5). -/
theorem pathCover_minmax_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : T.IsTree) (_ : Finset V), True :=
  ⟨Fin 2, inferInstance, inferInstance, P2, P2_isTree, {0, 1}, trivial⟩

private lemma X0_mem_P1_criticalIdeal :
    (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ∈ criticalIdeal P1 1 := by
  refine Ideal.subset_span ?_
  refine ⟨Function.Embedding.refl (Fin 1), Function.Embedding.refl (Fin 1), ?_⟩
  simp [genLaplacian]

/-- Hypothesis-satisfiability witness for `topDegree_mem_contains_feasible` (C6). -/
theorem topDegree_mem_contains_feasible_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : DecidableRel T.Adj) (_ : T.IsTree) (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ Fintype.card V)
      (f : MvPolynomial V ℤ) (_ : f ∈ criticalIdeal T j)
      (α : V →₀ ℕ) (_ : α ∈ f.support)
      (_ : ∀ β ∈ f.support, (β.sum fun _ e => e) ≤ (α.sum fun _ e => e)), True := by
  refine ⟨Fin 1, inferInstance, inferInstance, P1, inferInstance, P1_isTree,
    1, le_refl 1, by decide, MvPolynomial.X 0, X0_mem_P1_criticalIdeal,
    Finsupp.single 0 1, ?_, ?_, trivial⟩
  · rw [MvPolynomial.support_X]
    exact Finset.mem_singleton_self _
  · intro β hβ
    rw [MvPolynomial.support_X, Finset.mem_singleton] at hβ
    exact hβ ▸ le_refl _

/-- Hypothesis-satisfiability witness for `candidateBasis_isReducedUniversalGrobnerBasis` (C7). -/
theorem candidateBasis_isReducedUniversalGrobnerBasis_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (T : SimpleGraph V)
      (_ : DecidableRel T.Adj) (_ : T.IsTree) (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ Fintype.card V)
      (m : MonomialOrder V), True :=
  ⟨Fin 2, inferInstance, inferInstance, P2, inferInstance, P2_isTree,
    1, le_refl 1, by decide, liftMonomialOrder (MonomialOrder.degLex (σ := Fin 2)), trivial⟩

/-- Hypothesis-satisfiability witness for `corrales_valencia_conj_4_11` (C8). -/
theorem corrales_valencia_conj_4_11_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (T : SimpleGraph V)
      (_ : DecidableRel T.Adj) (_ : T.IsTree) (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ Fintype.card V), True :=
  ⟨Fin 2, inferInstance, inferInstance, P2, inferInstance, P2_isTree,
    1, le_refl 1, by decide, trivial⟩

/-! ### Affirmative and Negative Tests Covering All 16 Definitions -/

theorem sanity_pos_genLaplacian_diag :
    genLaplacian P2 0 0 = MvPolynomial.X (0 : Fin 2) := by
  simp [genLaplacian]

theorem sanity_neg_genLaplacian_adj :
    genLaplacian P2 0 1 ≠ 0 := by
  have h : genLaplacian P2 0 1 = -1 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have hadj : P2.Adj 0 1 := h01
    simp [genLaplacian, h01, hadj]
  rw [h]
  intro h0
  have hc := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) h0
  simp at hc

theorem sanity_pos_matrixMinors_P1 :
    MvPolynomial.X (0 : Fin 1) ∈ matrixMinors (genLaplacian P1) 1 := by
  refine ⟨Function.Embedding.refl (Fin 1), Function.Embedding.refl (Fin 1), ?_⟩
  simp [genLaplacian]

theorem sanity_neg_matrixMinors_P1 :
    (1 : MvPolynomial (Fin 1) ℤ) ∉ matrixMinors (genLaplacian P1) 1 := by
  rintro ⟨r, c, h⟩
  have hr : r 0 = 0 := Subsingleton.elim _ _
  have hc : c 0 = 0 := Subsingleton.elim _ _
  rw [Matrix.det_fin_one, Matrix.submatrix_apply, hr, hc] at h
  have hcoeff := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℤ))) h
  simp [genLaplacian] at hcoeff

theorem sanity_pos_criticalIdeal_P1 :
    MvPolynomial.X (0 : Fin 1) ∈ criticalIdeal P1 1 :=
  X0_mem_P1_criticalIdeal

theorem sanity_neg_criticalIdeal_P1 :
    (1 : MvPolynomial (Fin 1) ℤ) ∉ criticalIdeal P1 1 := by
  intro h1
  have hker : criticalIdeal P1 1 ≤ RingHom.ker (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℤ))) := by
    rw [criticalIdeal, Ideal.span_le]
    rintro p ⟨r, c, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, Matrix.det_fin_one, Matrix.submatrix_apply]
    have hr : r 0 = 0 := Subsingleton.elim _ _
    have hc : c 0 = 0 := Subsingleton.elim _ _
    simp [genLaplacian, hr, hc]
  have h0 := RingHom.mem_ker.mp (hker h1)
  simp at h0

theorem sanity_pos_isTwoMatching_P2 :
    IsTwoMatching P2 1 {s((0 : Fin 2), (1 : Fin 2))} ∅ :=
  P2_isTwoMatching_edge

theorem sanity_neg_isTwoMatching_loopConflict :
    ¬ IsTwoMatching P2 2 {s((0 : Fin 2), (1 : Fin 2))} {0} := by
  rintro ⟨_, _, hdeg⟩
  have h0 := hdeg 0
  have hfilt : ({s((0 : Fin 2), (1 : Fin 2))} : Finset (Sym2 (Fin 2))).filter (fun e => (0 : Fin 2) ∈ e) =
      {s(0, 1)} := by
    decide
  rw [hfilt] at h0
  simp at h0

theorem sanity_pos_isFeasibleLoopSet_P2 :
    IsFeasibleLoopSet P2 1 ∅ :=
  ⟨{s(0, 1)}, P2_isTwoMatching_edge⟩

theorem sanity_neg_isFeasibleLoopSet_P2 :
    ¬ IsFeasibleLoopSet P2 2 ∅ := by
  rintro ⟨E, hE, hcard, _⟩
  simp only [Finset.card_empty, add_zero] at hcard
  have hsub : E ⊆ {s((0 : Fin 2), (1 : Fin 2))} := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := hE _ he
      match u, v with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl huv
      | ⟨0, _⟩, ⟨1, _⟩ => simp
      | ⟨1, _⟩, ⟨0, _⟩ => simp [Sym2.eq_swap]
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl huv
  have hle := Finset.card_le_card hsub
  simp [hcard] at hle

theorem sanity_pos_isMinimalFeasibleLoopSet_P2 :
    IsMinimalFeasibleLoopSet P2 1 ∅ := by
  refine ⟨sanity_pos_isFeasibleLoopSet_P2, ?_⟩
  intro F' _ hss
  exact Finset.not_ssubset_empty F' hss

theorem sanity_neg_isMinimalFeasibleLoopSet_P2 :
    ¬ IsMinimalFeasibleLoopSet P2 1 {0} := by
  rintro ⟨_, hmin⟩
  exact hmin ∅ sanity_pos_isFeasibleLoopSet_P2 (Finset.empty_ssubset.mpr (Finset.singleton_nonempty 0))

theorem sanity_pos_principalMinor_empty :
    principalMinor P2 ∅ = 1 := by
  simp [principalMinor, Matrix.det_isEmpty]

theorem sanity_neg_principalMinor_singleton :
    principalMinor P1 {0} ≠ 1 := by
  intro h
  have hval : principalMinor P1 {0} = MvPolynomial.X 0 := by
    unfold principalMinor
    rw [Matrix.det_unique]
    simp [genLaplacian]
  rw [hval] at h
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℤ))) h
  simp at h0

theorem sanity_pos_indicatorMonomial_mem :
    indicatorMonomial ({0} : Finset (Fin 2)) 0 = 1 := by
  simp [indicatorMonomial]

theorem sanity_neg_indicatorMonomial_empty :
    indicatorMonomial (∅ : Finset (Fin 2)) 0 ≠ 1 := by
  simp [indicatorMonomial]

theorem sanity_pos_candidateBasis_P2 :
    (1 : MvPolynomial (Fin 2) ℤ) ∈ candidateBasis P2 1 :=
  ⟨∅, sanity_pos_isMinimalFeasibleLoopSet_P2, sanity_pos_principalMinor_empty.symm⟩

theorem sanity_neg_candidateBasis_P2 :
    MvPolynomial.X (0 : Fin 2) ∉ candidateBasis P2 1 := by
  rintro ⟨F, hFmin, hEq⟩
  have hF0 : F = ∅ := by
    by_contra hne
    have hss : ∅ ⊂ F := Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    exact hFmin.2 ∅ sanity_pos_isFeasibleLoopSet_P2 hss
  rw [hF0, sanity_pos_principalMinor_empty] at hEq
  have h0 := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℤ))) hEq
  simp at h0

theorem sanity_pos_isSimplePath_P2 :
    IsSimplePath P2 [0, 1] := by
  refine ⟨by decide, by decide, ?_⟩
  rw [List.isChain_cons]
  refine ⟨?_, List.isChain_singleton 1⟩
  intro y hy
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hy
  show P2.Adj 0 1
  decide

theorem sanity_neg_isSimplePath_dup :
    ¬ IsSimplePath P2 [0, 0] := by
  rintro ⟨_, hnodup, _⟩
  exact absurd hnodup (by decide)

theorem sanity_pos_isPathCover_P2 :
    IsPathCover P2 {0, 1} {[0, 1]} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_singleton] at hp
    exact hp ▸ sanity_pos_isSimplePath_P2
  · intro p hp q hq hne
    rw [Finset.mem_singleton] at hp hq
    exact absurd (hp.trans hq.symm) hne
  · intro v _
    refine ⟨[0, 1], Finset.mem_singleton_self _, ?_⟩
    cases v using Fin.cases with
    | zero => decide
    | succ j =>
      cases j using Fin.cases with
      | zero => decide
      | succ k => exact Fin.elim0 k

theorem sanity_neg_isPathCover_empty :
    ¬ IsPathCover P2 {0} ∅ := by
  rintro ⟨_, _, hcov⟩
  obtain ⟨p, hp, _⟩ := hcov 0 (Finset.mem_singleton_self 0)
  exact Finset.notMem_empty p hp

theorem sanity_pos_isComponentMeeting_P2 :
    IsComponentMeeting P2 ∅ {0} {0, 1} := by
  refine ⟨⟨0, by decide, by decide⟩, by simp, ?_, ?_⟩
  · intro u _ v _
    by_cases huv : u = v
    · exact huv ▸ ⟨SimpleGraph.Walk.nil, by simp⟩
    · exact ⟨SimpleGraph.Walk.cons (show P2.Adj u v from huv) SimpleGraph.Walk.nil, by simp⟩
  · intro _ _ v _ _
    cases v using Fin.cases with
    | zero => decide
    | succ j =>
      cases j using Fin.cases with
      | zero => decide
      | succ k => exact Fin.elim0 k

theorem sanity_neg_isComponentMeeting_notMax :
    ¬ IsComponentMeeting P2 ∅ {0} {0} := by
  rintro ⟨_, _, _, hclosed⟩
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) :=
    hclosed 0 (Finset.mem_singleton_self 0) 1 (Finset.notMem_empty 1) (by show P2.Adj 0 1; decide)
  exact absurd h1 (by decide)

theorem sanity_pos_isComponentsMeetingSet_P2 :
    IsComponentsMeetingSet P2 ∅ {0} {{0, 1}} := by
  intro C
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl; exact sanity_pos_isComponentMeeting_P2
  · intro hC
    obtain ⟨v₀, hv₀C, hv₀0⟩ := hC.1
    rw [Finset.mem_singleton] at hv₀0
    subst hv₀0
    have h1C : (1 : Fin 2) ∈ C :=
      hC.2.2.2 0 hv₀C 1 (Finset.notMem_empty 1) (by show P2.Adj 0 1; decide)
    ext x
    cases x using Fin.cases with
    | zero => simp [hv₀C]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [h1C]
      | succ k => exact Fin.elim0 k

theorem sanity_neg_isComponentsMeetingSet_empty :
    ¬ IsComponentsMeetingSet P2 ∅ {0} ∅ := by
  intro h
  have hmem := (h {0, 1}).mpr sanity_pos_isComponentMeeting_P2
  exact Finset.notMem_empty _ hmem

theorem sanity_pos_leadingTermIdeal_X0 :
    MvPolynomial.X (0 : Fin 1) ∈
      leadingTermIdeal (MonomialOrder.degLex (σ := Fin 1)) {MvPolynomial.X 0} := by
  have hlt : (MonomialOrder.degLex (σ := Fin 1)).leadingTerm (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) =
      MvPolynomial.X 0 := by
    rw [MonomialOrder.leadingTerm, MonomialOrder.degree_X, MonomialOrder.leadingCoeff_X, MvPolynomial.X]
  have hmem : (MonomialOrder.degLex (σ := Fin 1)).leadingTerm (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ∈
      leadingTermIdeal (MonomialOrder.degLex (σ := Fin 1)) {MvPolynomial.X 0} :=
    Ideal.subset_span ⟨MvPolynomial.X 0, Set.mem_singleton _, rfl⟩
  rwa [hlt] at hmem

theorem sanity_neg_leadingTermIdeal_one :
    (1 : MvPolynomial (Fin 1) ℤ) ∉
      leadingTermIdeal (MonomialOrder.degLex (σ := Fin 1)) {MvPolynomial.X 0} := by
  intro h1
  have hker : leadingTermIdeal (MonomialOrder.degLex (σ := Fin 1)) {MvPolynomial.X 0} ≤
      RingHom.ker (MvPolynomial.eval (fun _ : Fin 1 => (0 : ℤ))) := by
    rw [leadingTermIdeal, Ideal.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [Set.mem_singleton_iff] at hp
    subst hp
    rw [SetLike.mem_coe, RingHom.mem_ker, MonomialOrder.leadingTerm,
        MonomialOrder.degree_X, MonomialOrder.leadingCoeff_X]
    change MvPolynomial.eval (fun _ : Fin 1 => (0 : ℤ)) (MvPolynomial.X 0) = 0
    simp
  have h0 := RingHom.mem_ker.mp (hker h1)
  simp at h0

theorem sanity_pos_isGrobnerBasis_P1 :
    IsGrobnerBasis (MonomialOrder.degLex (σ := Fin 1))
      (criticalIdeal P1 1) {MvPolynomial.X 0} := by
  have hltX : (MonomialOrder.degLex (σ := Fin 1)).leadingTerm
      (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = MvPolynomial.X 0 := by
    rw [MonomialOrder.leadingTerm, MonomialOrder.degree_X, MonomialOrder.leadingCoeff_X, MvPolynomial.X]
  have hI_eq : criticalIdeal P1 1 = Ideal.span {MvPolynomial.X (0 : Fin 1)} := by
    apply le_antisymm
    · rw [criticalIdeal, Ideal.span_le]
      rintro _ ⟨r, c, rfl⟩
      have hr : r 0 = 0 := Subsingleton.elim _ _
      have hc : c 0 = 0 := Subsingleton.elim _ _
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, hr, hc]
      simp only [genLaplacian, ↓reduceIte]
      exact Ideal.subset_span (Set.mem_singleton _)
    · rw [Ideal.span_le]
      rintro p hp
      rw [Set.mem_singleton_iff] at hp
      exact hp ▸ X0_mem_P1_criticalIdeal
  refine ⟨Set.finite_singleton _, ?_, ?_, ?_⟩
  · intro b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact MvPolynomial.X_ne_zero 0
  · intro b hb
    rw [Set.mem_singleton_iff] at hb
    exact hb ▸ X0_mem_P1_criticalIdeal
  · apply le_antisymm
    · exact Ideal.span_mono (Set.image_mono (by
        intro b hb; rw [Set.mem_singleton_iff] at hb; exact hb ▸ X0_mem_P1_criticalIdeal))
    · rw [leadingTermIdeal, Ideal.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [SetLike.mem_coe, hI_eq, Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      by_cases hq : q = 0
      · subst hq; simp [MonomialOrder.leadingTerm]
      · let hm := MonomialOrder.degLex (σ := Fin 1)
        have hXne : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ≠ 0 := MvPolynomial.X_ne_zero 0
        have hdeg := hm.degree_mul hXne hq
        rw [MonomialOrder.degree_X] at hdeg
        have hlt_eq : hm.leadingTerm (MvPolynomial.X 0 * q) =
            MvPolynomial.monomial (hm.degree q) (hm.leadingCoeff (MvPolynomial.X 0 * q)) *
              hm.leadingTerm (MvPolynomial.X 0) := by
          rw [MonomialOrder.leadingTerm, hltX, hdeg, add_comm]
          conv_rhs => arg 2; rw [MvPolynomial.X]
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [SetLike.mem_coe, hlt_eq]
        exact (leadingTermIdeal hm {MvPolynomial.X 0}).mul_mem_left _
          (Ideal.subset_span ⟨MvPolynomial.X 0, Set.mem_singleton _, rfl⟩)

theorem sanity_neg_isGrobnerBasis_empty :
    ¬ IsGrobnerBasis (MonomialOrder.degLex (σ := Fin 1)) (criticalIdeal P1 1) ∅ := by
  rintro ⟨_, _, _, hlt⟩
  have hX_in : MvPolynomial.X (0 : Fin 1) ∈
      leadingTermIdeal (MonomialOrder.degLex (σ := Fin 1)) (criticalIdeal P1 1 : Set _) := by
    have hltX : (MonomialOrder.degLex (σ := Fin 1)).leadingTerm
        (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) = MvPolynomial.X 0 := by
      rw [MonomialOrder.leadingTerm, MonomialOrder.degree_X, MonomialOrder.leadingCoeff_X, MvPolynomial.X]
    rw [← hltX]
    exact Ideal.subset_span ⟨MvPolynomial.X 0, X0_mem_P1_criticalIdeal, rfl⟩
  rw [← hlt, leadingTermIdeal, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hX_in
  exact MvPolynomial.X_ne_zero 0 hX_in

theorem sanity_pos_isReducedGrobnerBasis_P1 :
    IsReducedGrobnerBasis (MonomialOrder.degLex (σ := Fin 1))
      (criticalIdeal P1 1) {MvPolynomial.X 0} := by
  refine ⟨sanity_pos_isGrobnerBasis_P1, ?_, ?_⟩
  · intro b hb
    rw [Set.mem_singleton_iff] at hb
    exact hb ▸ MonomialOrder.leadingCoeff_X
  · intro b₁ hb₁ b₂ hb₂ hne
    rw [Set.mem_singleton_iff] at hb₁ hb₂
    exact absurd (hb₁.trans hb₂.symm) hne

theorem sanity_neg_isReducedGrobnerBasis_nonMonic :
    ¬ IsReducedGrobnerBasis (MonomialOrder.degLex (σ := Fin 1))
      (criticalIdeal P1 1) {MvPolynomial.C 2 * MvPolynomial.X 0} := by
  rintro ⟨_, hmonic, _⟩
  have h2 := hmonic (MvPolynomial.C 2 * MvPolynomial.X 0) (Set.mem_singleton _)
  have hlc : (MonomialOrder.degLex (σ := Fin 1)).leadingCoeff
      (MvPolynomial.C (2 : ℤ) * MvPolynomial.X (0 : Fin 1)) = 2 := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one, MonomialOrder.leadingCoeff_monomial]
  rw [hlc] at h2
  omega

end CorralesValenciaConj411.Sanity
