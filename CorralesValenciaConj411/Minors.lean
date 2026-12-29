/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CorralesValenciaConj411.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Candidate Minors and Universal Leading Terms (`CorralesValenciaConj411.Minors`)

Proves the first three compared theorems of `CorralesValenciaConj411`:
* `principalMinor_leadingTerm_universal`: for every simple graph `T`, finite subset `F ⊆ V`,
  and monomial order `m`, `D_F = det L(T, X)[F, F]` has leading monomial `x_F`, leading
  coefficient `1`, and every monomial in its support divides `x_F`.
* `twoMatching_minor_eq_pm_principalMinor`: the tree edge-cut flow proof of Lemma 3.2 of
  Corrales and Valencia (`arXiv:1504.06239v2`), showing that orienting the non-loop paths of
  any size-`j` `2`-matching `(E, F)` yields a `j × j` minor of `L(T, X)` equal to `±D_F`.
* `principalMinor_mem_criticalIdeal`: `D_F ∈ I_j(T, X)` for every finite tree `T` and every loop set
  `F` that is feasible of size `j`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CorralesValenciaConj411

open scoped MonomialOrder

section UniversalLeadingTerm

private lemma indicatorMonomial_apply {V : Type} [DecidableEq V] (F : Finset V) (v : V) :
    indicatorMonomial F v = if v ∈ F then 1 else 0 := by
  classical
  unfold indicatorMonomial
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

private lemma indicatorMonomial_le_iff {V : Type} [DecidableEq V] (F : Finset V) (c : V →₀ ℕ) :
    indicatorMonomial F ≤ c ↔ ∀ v ∈ F, 1 ≤ c v := by
  constructor
  · intro h v hv
    have hv' := h v
    rw [indicatorMonomial_apply, if_pos hv] at hv'
    exact hv'
  · intro h v
    rw [indicatorMonomial_apply]
    split_ifs with hv
    · exact h v hv
    · exact Nat.zero_le _

private lemma prod_genLaplacian_eq {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (F : Finset V)
    (σ : Equiv.Perm { v : V // v ∈ F }) :
    (∃ d : V →₀ ℕ, ∃ c : ℤ,
      d ≤ indicatorMonomial F ∧
      (σ ≠ 1 → d ≠ indicatorMonomial F) ∧
      (σ = 1 → d = indicatorMonomial F ∧ c = 1) ∧
      (∏ i : { v : V // v ∈ F }, genLaplacian T (σ i).val i.val) =
        MvPolynomial.monomial d c) := by
  classical
  by_cases hzero : ∃ i : { v : V // v ∈ F }, (σ i).val ≠ i.val ∧ ¬ T.Adj (σ i).val i.val
  · obtain ⟨i₀, hne, hnadj⟩ := hzero
    refine ⟨0, 0, bot_le, ?_, ?_, ?_⟩
    · intro _ h0
      have hne' : σ i₀ ≠ i₀ := fun h => hne (congrArg Subtype.val h)
      have h1 : indicatorMonomial F i₀.val = 1 := by
        rw [indicatorMonomial_apply, if_pos i₀.2]
      have h2 := congrArg (fun f : V →₀ ℕ => f i₀.val) h0
      simp [h1] at h2
    · intro h1
      subst h1
      exact absurd rfl hne
    · rw [MvPolynomial.monomial_zero', map_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [genLaplacian, hne, hnadj]
  · push_neg at hzero
    let fixSet : Finset { v : V // v ∈ F } := Finset.univ.filter (fun i => σ i = i)
    let moveSet : Finset { v : V // v ∈ F } := Finset.univ.filter (fun i => σ i ≠ i)
    let d : V →₀ ℕ := fixSet.sum (fun i => Finsupp.single i.val 1)
    let c : ℤ := (-1 : ℤ) ^ moveSet.card
    have hd_apply : ∀ v : V, d v = if h : v ∈ F then (if σ ⟨v, h⟩ = ⟨v, h⟩ then 1 else 0) else 0 := by
      intro v
      dsimp [d, fixSet]
      rw [Finsupp.finsetSum_apply]
      by_cases hv : v ∈ F
      · rw [dif_pos hv]
        by_cases hfix : σ ⟨v, hv⟩ = ⟨v, hv⟩
        · rw [if_pos hfix]
          rw [Finset.sum_eq_single ⟨v, hv⟩]
          · simp [Finsupp.single_apply]
          · intro b _ hne
            have hval : b.val ≠ v := fun h => hne (Subtype.ext h)
            simp [Finsupp.single_apply, hval]
          · intro hnot
            simp [hfix] at hnot
        · rw [if_neg hfix]
          apply Finset.sum_eq_zero
          intro b hb
          have hb_fix : σ b = b := (Finset.mem_filter.mp hb).2
          have hval : b.val ≠ v := by
            intro h
            have hb_eq : b = ⟨v, hv⟩ := Subtype.ext h
            exact hfix (hb_eq ▸ hb_fix)
          simp [Finsupp.single_apply, hval]
      · rw [dif_neg hv]
        apply Finset.sum_eq_zero
        intro b _
        have hval : b.val ≠ v := fun h => hv (h ▸ b.2)
        simp [Finsupp.single_apply, hval]
    have hd_le : d ≤ indicatorMonomial F := by
      intro v
      rw [hd_apply, indicatorMonomial_apply]
      by_cases hv : v ∈ F
      · rw [dif_pos hv, if_pos hv]
        split_ifs <;> omega
      · rw [dif_neg hv, if_neg hv]
    have hprod_eq :
        (∏ i : { v : V // v ∈ F }, genLaplacian T (σ i).val i.val) =
          MvPolynomial.monomial d c := by
      have hsplit :
          (∏ i : { v : V // v ∈ F }, genLaplacian T (σ i).val i.val) =
            (∏ i ∈ fixSet, genLaplacian T (σ i).val i.val) *
              (∏ i ∈ moveSet, genLaplacian T (σ i).val i.val) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => σ i = i)]
      rw [hsplit]
      have hfix_prod :
          (∏ i ∈ fixSet, genLaplacian T (σ i).val i.val) =
            MvPolynomial.monomial d (1 : ℤ) := by
        have hstep :
            ∀ s : Finset { v : V // v ∈ F },
              (∀ i ∈ s, σ i = i) →
              (∏ i ∈ s, genLaplacian T (σ i).val i.val) =
                MvPolynomial.monomial (s.sum fun i => Finsupp.single i.val 1) (1 : ℤ) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            intro _
            simp [MvPolynomial.monomial_zero']
          | @insert a s ha ih =>
            intro hmem
            have ha_fix : σ a = a := hmem a (Finset.mem_insert_self a s)
            rw [Finset.prod_insert ha, Finset.sum_insert ha,
                ih (fun i hi => hmem i (Finset.mem_insert_of_mem hi))]
            have hgen : genLaplacian T (σ a).val a.val =
                MvPolynomial.monomial (Finsupp.single a.val 1) (1 : ℤ) := by
              simp [genLaplacian, ha_fix, MvPolynomial.X]
            rw [hgen, MvPolynomial.monomial_mul_monomial, one_mul]
        exact hstep fixSet (fun i hi => (Finset.mem_filter.mp hi).2)
      have hmove_prod :
          (∏ i ∈ moveSet, genLaplacian T (σ i).val i.val) =
            MvPolynomial.C c := by
        have hmem : ∀ i ∈ moveSet, genLaplacian T (σ i).val i.val = (-1 : MvPolynomial V ℤ) := by
          intro i hi
          have hne : σ i ≠ i := (Finset.mem_filter.mp hi).2
          have hvalne : (σ i).val ≠ i.val := fun h => hne (Subtype.ext h)
          have hadj : T.Adj (σ i).val i.val := hzero i hvalne
          simp [genLaplacian, hvalne, hadj]
        rw [Finset.prod_congr rfl hmem, Finset.prod_const]
        simp [c]
      rw [hfix_prod, hmove_prod, mul_comm, MvPolynomial.C_mul_monomial, mul_one]
    refine ⟨d, c, hd_le, ?_, ?_, hprod_eq⟩
    · intro hne hd_eq
      have hex : ∃ i : { v : V // v ∈ F }, σ i ≠ i := by
        by_contra hall
        push_neg at hall
        exact hne (Equiv.ext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have h1 := congrArg (fun f : V →₀ ℕ => f i₀.val) hd_eq
      rw [hd_apply, dif_pos i₀.2, if_neg hi₀, indicatorMonomial_apply, if_pos i₀.2] at h1
      omega
    · intro h1
      subst h1
      constructor
      · ext v
        rw [hd_apply, indicatorMonomial_apply]
        by_cases hv : v ∈ F
        · simp [hv]
        · simp [hv]
      · have hme : moveSet = ∅ := by
          ext i
          simp [moveSet]
        simp [c, hme]

private lemma principalMinor_coeff_indicator {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (F : Finset V) :
    (principalMinor T F).coeff (indicatorMonomial F) = 1 := by
  classical
  unfold principalMinor
  rw [Matrix.det_apply]
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm { v : V // v ∈ F })]
  · simp only [Matrix.submatrix_apply, Equiv.Perm.sign_one, one_smul]
    obtain ⟨d, c, _, _, h1, hprod⟩ := prod_genLaplacian_eq T F 1
    obtain ⟨hd, hc⟩ := h1 rfl
    rw [hprod, hd, hc, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro σ _ hne
    simp only [Matrix.submatrix_apply]
    obtain ⟨d, c, _, hne_d, _, hprod⟩ := prod_genLaplacian_eq T F σ
    rw [hprod, Units.smul_def, MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial,
        if_neg (hne_d hne)]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private lemma principalMinor_support_le {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (F : Finset V)
    {c : V →₀ ℕ} (hc : c ∈ (principalMinor T F).support) :
    c ≤ indicatorMonomial F := by
  classical
  unfold principalMinor at hc
  rw [Matrix.det_apply] at hc
  have hmem := MvPolynomial.support_sum hc
  rw [Finset.mem_biUnion] at hmem
  obtain ⟨σ, _, hσ⟩ := hmem
  simp only [Matrix.submatrix_apply] at hσ
  obtain ⟨d, a, hd_le, _, _, hprod⟩ := prod_genLaplacian_eq T F σ
  rw [hprod, Units.smul_def, MvPolynomial.smul_monomial] at hσ
  have hsub := MvPolynomial.support_monomial_subset hσ
  rw [Finset.mem_singleton] at hsub
  exact hsub ▸ hd_le

/-- C3 (Universal monic leading term): For every simple graph `T`, every finite vertex subset `F`,
and every monomial order `m`, `D_F` has leading monomial `x_F`, leading coefficient `1`, and every
monomial in its support divides `x_F`. -/
theorem principalMinor_leadingTerm_universal
    {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (F : Finset V) (m : MonomialOrder V) :
    m.degree (principalMinor T F) = indicatorMonomial F ∧
    m.leadingCoeff (principalMinor T F) = 1 ∧
    ∀ c ∈ (principalMinor T F).support, c ≤ indicatorMonomial F := by
  have hcoeff : (principalMinor T F).coeff (indicatorMonomial F) = 1 :=
    principalMinor_coeff_indicator T F
  have hmem : indicatorMonomial F ∈ (principalMinor T F).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact one_ne_zero
  have hdeg : m.degree (principalMinor T F) = indicatorMonomial F := by
    apply m.toSyn.injective
    apply le_antisymm
    · rw [m.degree_le_iff]
      intro c hc
      exact m.toSyn_monotone (principalMinor_support_le T F hc)
    · exact m.le_degree hmem
  refine ⟨hdeg, ?_, fun c hc => principalMinor_support_le T F hc⟩
  rw [MonomialOrder.leadingCoeff, hdeg, hcoeff]

end UniversalLeadingTerm

section TreeFlowAndOrientation

/-- Any skew-symmetric, divergence-free integer flow supported on the edges of a finite tree
is identically zero (edge-cut uniqueness). -/
private lemma tree_divergence_free_flow_eq_zero
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (δ : V → V → ℤ)
    (hskew : ∀ u v, δ u v = -δ v u)
    (hsupp : ∀ u v, ¬ T.Adj u v → δ u v = 0)
    (hdiv : ∀ u, ∑ v : V, δ u v = 0) :
    ∀ u v, δ u v = 0 := by
  classical
  intro a b
  by_cases hab : T.Adj a b
  · have hbridge : T.IsBridge s(a, b) :=
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hab
    have hnotreach : ¬ (T.deleteEdges {s(a, b)}).Reachable a b :=
      SimpleGraph.isBridge_iff.mp hbridge
    let C : Finset V := Finset.univ.filter (fun x => (T.deleteEdges {s(a, b)}).Reachable a x)
    have haC : a ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ a, SimpleGraph.Reachable.refl a⟩
    have hbC : b ∉ C := fun hb => hnotreach (Finset.mem_filter.mp hb).2
    have hsum_zero : ∑ x ∈ C, ∑ v : V, δ x v = 0 :=
      Finset.sum_eq_zero (fun x _ => hdiv x)
    have hsplit :
        (∑ x ∈ C, ∑ v : V, δ x v) =
          (∑ x ∈ C, ∑ v ∈ C, δ x v) + (∑ x ∈ C, ∑ v ∈ Cᶜ, δ x v) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_add_sum_compl]
    have hinternal : ∑ x ∈ C, ∑ v ∈ C, δ x v = 0 := by
      have hswap : (∑ x ∈ C, ∑ v ∈ C, δ x v) = -(∑ x ∈ C, ∑ v ∈ C, δ x v) := by
        calc
          ∑ x ∈ C, ∑ v ∈ C, δ x v = ∑ v ∈ C, ∑ x ∈ C, δ x v := Finset.sum_comm
          _ = ∑ v ∈ C, ∑ x ∈ C, (-δ v x) := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => hskew x v
          _ = -(∑ v ∈ C, ∑ x ∈ C, δ v x) := by simp [Finset.sum_neg_distrib]
      linarith
    have hboundary : ∑ x ∈ C, ∑ v ∈ Cᶜ, δ x v = δ a b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · intro y hy hyne
          by_cases hadj : T.Adj a y
          · exfalso
            have hyC : y ∉ C := Finset.mem_compl.mp hy
            have hne_edge : s(a, y) ≠ s(a, b) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨hba, _⟩
              · exact hyne rfl
              · exact hab.ne hba
            have hdel_adj : (T.deleteEdges {s(a, b)}).Adj a y := by
              rw [SimpleGraph.deleteEdges_adj]
              exact ⟨hadj, by simpa using hne_edge⟩
            exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdel_adj.reachable⟩)
          · exact hsupp a y hadj
        · intro hbnot
          exact absurd (Finset.mem_compl.mpr hbC) hbnot
      · intro x hx hxne
        apply Finset.sum_eq_zero
        intro y hy
        by_cases hadj : T.Adj x y
        · exfalso
          have hxR : (T.deleteEdges {s(a, b)}).Reachable a x := (Finset.mem_filter.mp hx).2
          have hyC : y ∉ C := Finset.mem_compl.mp hy
          have hne_edge : s(x, y) ≠ s(a, b) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
            · exact hxne rfl
            · exact hbC hx
          have hdel_adj : (T.deleteEdges {s(a, b)}).Adj x y := by
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hadj, by simpa using hne_edge⟩
          exact hyC (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxR.trans hdel_adj.reachable⟩)
        · exact hsupp x y hadj
      · intro hanot
        exact absurd haC hanot
    rw [hsplit, hinternal, zero_add, hboundary] at hsum_zero
    exact hsum_zero
  · exact hsupp a b hab

/-- Every nonempty finite set of edges in a tree has a vertex of incident degree `1`
(a deepest endpoint relative to an arbitrary root). -/
private lemma exists_deg_one_vertex_of_tree_edges
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ T.edgeSet) (hne : E.Nonempty) :
    ∃ (w p : V), s(w, p) ∈ E ∧
      E.filter (fun e => w ∈ e) = {s(w, p)} := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  have hr : Nonempty V := hT.connected.nonempty
  obtain ⟨r⟩ := hr
  let incVerts : Finset V := Finset.univ.filter (fun v => ∃ e ∈ E, v ∈ e)
  have hinc_ne : incVerts.Nonempty := by
    induction e₀ using Sym2.ind with
    | _ u v =>
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨s(u, v), he₀, Sym2.mem_mk_left u v⟩⟩⟩
  let pathLen : V → ℕ := fun v => (hT.existsUnique_path r v).choose.length
  obtain ⟨w, hw_mem, hw_max⟩ := Finset.exists_max_image incVerts pathLen hinc_ne
  obtain ⟨e₁, he₁E, hw_in_e₁⟩ := (Finset.mem_filter.mp hw_mem).2
  let p : V := Sym2.Mem.other' hw_in_e₁
  have hwp_eq : s(w, p) = e₁ := Sym2.other_spec' hw_in_e₁
  have hwp_mem : s(w, p) ∈ E := hwp_eq.symm ▸ he₁E
  have hpw_adj : T.Adj w p := T.mem_edgeSet.mp (hE _ hwp_mem)
  have hunique_nb : ∀ u : V, s(w, u) ∈ E →
      u = (hT.existsUnique_path r w).choose.penultimate := by
    intro u hwuE
    have hwu_adj : T.Adj w u := T.mem_edgeSet.mp (hE _ hwuE)
    have hu_inc : u ∈ incVerts :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨s(w, u), hwuE, Sym2.mem_mk_right w u⟩⟩
    have hle : pathLen u ≤ pathLen w := hw_max u hu_inc
    set pw := (hT.existsUnique_path r w).choose
    have hpw_isPath : pw.IsPath := (hT.existsUnique_path r w).choose_spec.1
    set pu := (hT.existsUnique_path r u).choose
    have hpu_isPath : pu.IsPath := (hT.existsUnique_path r u).choose_spec.1
    have hu_in_pw : u ∈ pw.support := by
      by_contra hu_not
      have hconcat_isPath : (pw.concat hwu_adj).IsPath :=
        hpw_isPath.concat hu_not hwu_adj
      have hpu_eq : pu = pw.concat hwu_adj :=
        (hT.existsUnique_path r u).choose_spec.2 (pw.concat hwu_adj) hconcat_isPath |>.symm
      have hlen : pathLen u = pathLen w + 1 := by
        change pu.length = pw.length + 1
        rw [hpu_eq, SimpleGraph.Walk.length_concat]
      omega
    exact hT.isAcyclic.eq_penultimate_of_adj_end hpw_isPath hwu_adj hu_in_pw
  refine ⟨w, p, hwp_mem, ?_⟩
  ext e
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨heE, hw_in⟩
    let u : V := Sym2.Mem.other' hw_in
    have hwu_eq : s(w, u) = e := Sym2.other_spec' hw_in
    have hwuE : s(w, u) ∈ E := hwu_eq.symm ▸ heE
    have hu_eq : u = p := (hunique_nb u hwuE).trans (hunique_nb p hwp_mem).symm
    rw [← hwu_eq, hu_eq]
  · rintro rfl
    exact ⟨hwp_mem, Sym2.mem_mk_left w p⟩

/-- Any acyclic edge set of maximum degree `≤ 2` in a finite tree admits a consistent
orientation into directed arcs `A ⊆ V × V` with all in-degrees and out-degrees at most `1`. -/
private lemma exists_path_orientation
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ T.edgeSet)
    (hdeg : ∀ v : V, (E.filter (fun e => v ∈ e)).card ≤ 2) :
    ∃ A : Finset (V × V),
      A.card = E.card ∧
      (∀ a ∈ A, s(a.1, a.2) ∈ E) ∧
      (∀ e ∈ E, ∃! a ∈ A, s(a.1, a.2) = e) ∧
      (∀ v : V, (A.filter (fun a => a.1 = v)).card ≤ 1) ∧
      (∀ v : V, (A.filter (fun a => a.2 = v)).card ≤ 1) := by
  classical
  induction hcard : E.card generalizing E with
  | zero =>
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE0
    exact ⟨∅, by simp, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, p, hwpE, hfilt_w⟩ := exists_deg_one_vertex_of_tree_edges T hT E hE hne
    have hwp_adj : T.Adj w p := T.mem_edgeSet.mp (hE _ hwpE)
    have hwp_ne : w ≠ p := hwp_adj.ne
    let E' : Finset (Sym2 V) := E.erase s(w, p)
    have hE'_card : E'.card = m := by
      rw [Finset.card_erase_of_mem hwpE, hcard]
      omega
    have hE'_sub : ∀ e ∈ E', e ∈ T.edgeSet := fun e he => hE e (Finset.mem_of_mem_erase he)
    have hE'_deg : ∀ v : V, (E'.filter (fun e => v ∈ e)).card ≤ 2 := by
      intro v
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
        (hdeg v)
    obtain ⟨A', hA'_card, hA'_in, hA'_bij, hA'_out, hA'_in_deg⟩ := ih E' hE'_sub hE'_deg hE'_card
    have hw_not_E' : ∀ e ∈ E', w ∉ e := by
      intro e he hwin
      have hmem : e ∈ E.filter (fun e => w ∈ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase he, hwin⟩
      rw [hfilt_w, Finset.mem_singleton] at hmem
      exact (Finset.mem_erase.mp he).1 hmem
    have hw_out0 : (A'.filter (fun a => a.1 = w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha h1
      exact hw_not_E' _ (hA'_in a ha) (h1 ▸ Sym2.mem_mk_left a.1 a.2)
    have hw_in0 : (A'.filter (fun a => a.2 = w)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha h2
      exact hw_not_E' _ (hA'_in a ha) (h2 ▸ Sym2.mem_mk_right a.1 a.2)
    have hp_deg_E' : (E'.filter (fun e => p ∈ e)).card ≤ 1 := by
      have h1 : E.filter (fun e => p ∈ e) = insert s(w, p) (E'.filter (fun e => p ∈ e)) := by
        ext e
        simp only [E', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨heE, hpin⟩
          by_cases heq : e = s(w, p)
          · exact Or.inl heq
          · exact Or.inr ⟨⟨heq, heE⟩, hpin⟩
        · rintro (rfl | ⟨⟨_, heE⟩, hpin⟩)
          · exact ⟨hwpE, Sym2.mem_mk_right w p⟩
          · exact ⟨heE, hpin⟩
      have hnotmem : s(w, p) ∉ E'.filter (fun e => p ∈ e) := by
        simp [E']
      have hle2 := hdeg p
      rw [h1, Finset.card_insert_of_notMem hnotmem] at hle2
      omega
    have hp_sum :
        (A'.filter (fun a => a.1 = p)).card + (A'.filter (fun a => a.2 = p)).card ≤ 1 := by
      have hdisj : Disjoint (A'.filter (fun a => a.1 = p)) (A'.filter (fun a => a.2 = p)) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        have h1 : a.1 = p := (Finset.mem_filter.mp ha1).2
        have h2 : a.2 = p := (Finset.mem_filter.mp ha2).2
        have hadj : T.Adj a.1 a.2 := T.mem_edgeSet.mp (hE'_sub _ (hA'_in a (Finset.mem_filter.mp ha1).1))
        exact hadj.ne (h1.trans h2.symm)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hcard_le :
          ((A'.filter (fun a => a.1 = p)) ∪ (A'.filter (fun a => a.2 = p))).card ≤
            (E'.filter (fun e => p ∈ e)).card := by
        refine Finset.card_le_card_of_injOn (fun a => s(a.1, a.2)) ?_ ?_
        · intro a ha
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_filter] at ha ⊢
          rcases ha with ⟨haA, rfl⟩ | ⟨haA, rfl⟩
          · exact ⟨hA'_in a haA, Sym2.mem_mk_left a.1 a.2⟩
          · exact ⟨hA'_in a haA, Sym2.mem_mk_right a.1 a.2⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          have ha₁A : a₁ ∈ A' := by
            rcases Finset.mem_union.mp ha₁ with h | h <;> exact (Finset.mem_filter.mp h).1
          have ha₂A : a₂ ∈ A' := by
            rcases Finset.mem_union.mp ha₂ with h | h <;> exact (Finset.mem_filter.mp h).1
          obtain ⟨a₀, ⟨_, _⟩, huniq⟩ := hA'_bij s(a₁.1, a₁.2) (hA'_in a₁ ha₁A)
          exact (huniq a₁ ⟨ha₁A, rfl⟩).trans (huniq a₂ ⟨ha₂A, heq.symm⟩).symm
      exact hcard_le.trans hp_deg_E'
    have hnot_in_A' : ∀ x y : V, s(x, y) = s(w, p) → (x, y) ∉ A' := by
      intro x y heq hmem
      have h1 := hA'_in (x, y) hmem
      rw [heq] at h1
      exact (Finset.mem_erase.mp h1).1 rfl
    by_cases hpout : (A'.filter (fun a => a.1 = p)).card = 0
    · -- Orient as (p, w)
      refine ⟨insert (p, w) A', ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (hnot_in_A' p w (Sym2.eq_swap)), hA'_card]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · rw [Sym2.eq_swap]; exact hwpE
        · exact Finset.mem_of_mem_erase (hA'_in a ha')
      · intro e he
        by_cases heq : e = s(w, p)
        · subst heq
          refine ⟨(p, w), ⟨Finset.mem_insert_self _ _, Sym2.eq_swap⟩, ?_⟩
          rintro a ⟨ha, hsa⟩
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rfl
          · exact absurd ha' (hnot_in_A' a.1 a.2 hsa)
        · obtain ⟨a, ⟨haA, hsa⟩, huniq⟩ := hA'_bij e (Finset.mem_erase.mpr ⟨heq, he⟩)
          refine ⟨a, ⟨Finset.mem_insert_of_mem haA, hsa⟩, ?_⟩
          rintro b ⟨hb, hsb⟩
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd (hsb.symm.trans Sym2.eq_swap) heq
          · exact huniq b ⟨hb', hsb⟩
      · intro v
        rw [Finset.filter_insert]
        split_ifs with hv
        · subst hv
          rw [Finset.card_insert_of_notMem (fun h => hnot_in_A' p w Sym2.eq_swap (Finset.mem_filter.mp h).1),
              hpout]
        · exact hA'_out v
      · intro v
        rw [Finset.filter_insert]
        split_ifs with hv
        · subst hv
          rw [Finset.card_insert_of_notMem (fun h => hnot_in_A' p w Sym2.eq_swap (Finset.mem_filter.mp h).1),
              hw_in0]
        · exact hA'_in_deg v
    · -- Orient as (w, p) since in-degree of p is 0
      have hpin : (A'.filter (fun a => a.2 = p)).card = 0 := by omega
      refine ⟨insert (w, p) A', ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (hnot_in_A' w p rfl), hA'_card]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact hwpE
        · exact Finset.mem_of_mem_erase (hA'_in a ha')
      · intro e he
        by_cases heq : e = s(w, p)
        · subst heq
          refine ⟨(w, p), ⟨Finset.mem_insert_self _ _, rfl⟩, ?_⟩
          rintro a ⟨ha, hsa⟩
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rfl
          · exact absurd ha' (hnot_in_A' a.1 a.2 hsa)
        · obtain ⟨a, ⟨haA, hsa⟩, huniq⟩ := hA'_bij e (Finset.mem_erase.mpr ⟨heq, he⟩)
          refine ⟨a, ⟨Finset.mem_insert_of_mem haA, hsa⟩, ?_⟩
          rintro b ⟨hb, hsb⟩
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd hsb.symm heq
          · exact huniq b ⟨hb', hsb⟩
      · intro v
        rw [Finset.filter_insert]
        split_ifs with hv
        · subst hv
          rw [Finset.card_insert_of_notMem (fun h => hnot_in_A' w p rfl (Finset.mem_filter.mp h).1),
              hw_out0]
        · exact hA'_out v
      · intro v
        rw [Finset.filter_insert]
        split_ifs with hv
        · subst hv
          rw [Finset.card_insert_of_notMem (fun h => hnot_in_A' w p rfl (Finset.mem_filter.mp h).1),
              hpin]
        · exact hA'_in_deg v

/-- C1 (Lemma 3.2 flow identity): For any finite tree `T` and any size-`j` `2`-matching `(E, F)`
of `T^ℓ`, orienting the non-loop paths produces a `j × j` minor of `L(T, X)` equal to `±D_F`. -/
theorem twoMatching_minor_eq_pm_principalMinor
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (E : Finset (Sym2 V)) (F : Finset V) (hM : IsTwoMatching T j E F) :
    ∃ (r c : Fin j ↪ V),
      ((genLaplacian T).submatrix r c).det = principalMinor T F ∨
      ((genLaplacian T).submatrix r c).det = -principalMinor T F := by
  classical
  rcases hM with ⟨hE_sub, hcard_j, hdeg_tot⟩
  have hdeg_E : ∀ v : V, (E.filter (fun e => v ∈ e)).card ≤ 2 := fun v =>
    le_trans (Nat.le_add_right _ _) (hdeg_tot v)
  have hF_disj_E : ∀ v ∈ F, ∀ e ∈ E, v ∉ e := by
    intro v hv e he hvin
    have hpos : 1 ≤ (E.filter (fun e => v ∈ e)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hvin⟩⟩
    have hle := hdeg_tot v
    rw [if_pos hv] at hle
    omega
  obtain ⟨A, hA_card, hA_in, hA_bij, hA_out, hA_in_deg⟩ :=
    exists_path_orientation T hT E hE_sub hdeg_E
  have hA_adj : ∀ a ∈ A, T.Adj a.1 a.2 := fun a ha => T.mem_edgeSet.mp (hE_sub _ (hA_in a ha))
  have hA_ne : ∀ a ∈ A, a.1 ≠ a.2 := fun a ha => (hA_adj a ha).ne
  have hA_fst_inj : Set.InjOn Prod.fst (A : Set (V × V)) := by
    intro a₁ ha₁ a₂ ha₂ h1
    by_contra hne
    have htwo : 2 ≤ (A.filter (fun a => a.1 = a₁.1)).card := by
      refine Finset.one_lt_card.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, rfl⟩,
        a₂, Finset.mem_filter.mpr ⟨ha₂, h1.symm⟩, hne⟩
    have hle := hA_out a₁.1
    omega
  have hA_snd_inj : Set.InjOn Prod.snd (A : Set (V × V)) := by
    intro a₁ ha₁ a₂ ha₂ h2
    by_contra hne
    have htwo : 2 ≤ (A.filter (fun a => a.2 = a₁.2)).card := by
      refine Finset.one_lt_card.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, rfl⟩,
        a₂, Finset.mem_filter.mpr ⟨ha₂, h2.symm⟩, hne⟩
    have hle := hA_in_deg a₁.2
    omega
  let Tails : Finset V := A.image Prod.fst
  let Heads : Finset V := A.image Prod.snd
  have hTails_card : Tails.card = E.card := by
    rw [Finset.card_image_of_injOn hA_fst_inj, hA_card]
  have hHeads_card : Heads.card = E.card := by
    rw [Finset.card_image_of_injOn hA_snd_inj, hA_card]
  have hdisj_FT : Disjoint F Tails := by
    rw [Finset.disjoint_left]
    intro v hvF hvT
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hvT
    exact hF_disj_E a.1 hvF _ (hA_in a haA) (Sym2.mem_mk_left a.1 a.2)
  have hdisj_FH : Disjoint F Heads := by
    rw [Finset.disjoint_left]
    intro v hvF hvH
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hvH
    exact hF_disj_E a.2 hvF _ (hA_in a haA) (Sym2.mem_mk_right a.1 a.2)
  let I : Finset V := F ∪ Tails
  let J : Finset V := F ∪ Heads
  have hI_card : I.card = j := by
    rw [Finset.card_union_of_disjoint hdisj_FT, hTails_card, add_comm, hcard_j]
  have hJ_card : J.card = j := by
    rw [Finset.card_union_of_disjoint hdisj_FH, hHeads_card, add_comm, hcard_j]
  -- Canonical bijection eA : {v // v ∈ I} ≃ {v // v ∈ J}
  have hex_head : ∀ u ∈ Tails, ∃ v : V, (u, v) ∈ A := by
    intro u hu
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨a.2, haA⟩
  have hex_tail : ∀ v ∈ Heads, ∃ u : V, (u, v) ∈ A := by
    intro v hv
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨a.1, haA⟩
  let toJ : { v : V // v ∈ I } → { v : V // v ∈ J } := fun i =>
    if hF : i.1 ∈ F then ⟨i.1, Finset.mem_union_left Heads hF⟩
    else
      have hT_mem : i.1 ∈ Tails :=
        (Finset.mem_union.mp i.2).resolve_left hF
      ⟨(hex_head i.1 hT_mem).choose,
        Finset.mem_union_right F (Finset.mem_image.mpr ⟨(i.1, (hex_head i.1 hT_mem).choose),
          (hex_head i.1 hT_mem).choose_spec, rfl⟩)⟩
  let toI : { v : V // v ∈ J } → { v : V // v ∈ I } := fun k =>
    if hF : k.1 ∈ F then ⟨k.1, Finset.mem_union_left Tails hF⟩
    else
      have hH_mem : k.1 ∈ Heads :=
        (Finset.mem_union.mp k.2).resolve_left hF
      ⟨(hex_tail k.1 hH_mem).choose,
        Finset.mem_union_right F (Finset.mem_image.mpr ⟨((hex_tail k.1 hH_mem).choose, k.1),
          (hex_tail k.1 hH_mem).choose_spec, rfl⟩)⟩
  have htoJ_F : ∀ (i : { v : V // v ∈ I }), i.1 ∈ F → (toJ i).1 = i.1 := by
    intro i hi
    simp [toJ, hi]
  have htoJ_A : ∀ (i : { v : V // v ∈ I }), i.1 ∉ F → (i.1, (toJ i).1) ∈ A := by
    intro i hi
    have hT_mem : i.1 ∈ Tails := (Finset.mem_union.mp i.2).resolve_left hi
    simp only [toJ, dif_neg hi]
    exact (hex_head i.1 hT_mem).choose_spec
  have htoJ_notF : ∀ (i : { v : V // v ∈ I }), i.1 ∉ F → (toJ i).1 ∉ F := by
    intro i hi hmem
    have hA_mem := htoJ_A i hi
    exact hF_disj_E (toJ i).1 hmem _ (hA_in _ hA_mem) (Sym2.mem_mk_right _ _)
  have htoI_F : ∀ (k : { v : V // v ∈ J }), k.1 ∈ F → (toI k).1 = k.1 := by
    intro k hk
    simp [toI, hk]
  have htoI_A : ∀ (k : { v : V // v ∈ J }), k.1 ∉ F → ((toI k).1, k.1) ∈ A := by
    intro k hk
    have hH_mem : k.1 ∈ Heads := (Finset.mem_union.mp k.2).resolve_left hk
    simp only [toI, dif_neg hk]
    exact (hex_tail k.1 hH_mem).choose_spec
  let eA : { v : V // v ∈ I } ≃ { v : V // v ∈ J } :=
    { toFun := toJ
      invFun := toI
      left_inv := fun i => by
        apply Subtype.ext
        by_cases hi : i.1 ∈ F
        · rw [htoI_F (toJ i) (by rw [htoJ_F i hi]; exact hi), htoJ_F i hi]
        · have hA1 : (i.1, (toJ i).1) ∈ A := htoJ_A i hi
          have hA2 : ((toI (toJ i)).1, (toJ i).1) ∈ A := htoI_A (toJ i) (htoJ_notF i hi)
          have heq := hA_snd_inj hA2 hA1 rfl
          exact congrArg Prod.fst heq
      right_inv := fun k => by
        apply Subtype.ext
        by_cases hk : k.1 ∈ F
        · rw [htoJ_F (toI k) (by rw [htoI_F k hk]; exact hk), htoI_F k hk]
        · have hA1 : ((toI k).1, k.1) ∈ A := htoI_A k hk
          have hnotF : (toI k).1 ∉ F := fun hm =>
            hF_disj_E (toI k).1 hm _ (hA_in _ hA1) (Sym2.mem_mk_left _ _)
          have hA2 : ((toI k).1, (toJ (toI k)).1) ∈ A := htoJ_A (toI k) hnotF
          have heq := hA_fst_inj hA2 hA1 rfl
          exact congrArg Prod.snd heq }
  let M : Matrix { v : V // v ∈ I } { v : V // v ∈ I } (MvPolynomial V ℤ) :=
    fun i₁ i₂ => genLaplacian T i₁.1 (eA i₂).1
  -- Key flow lemma: any permutation σ with nonzero product in M.det fixes every i with i.1 ∉ F.
  have hσ_fix : ∀ σ : Equiv.Perm { v : V // v ∈ I },
      (∏ i : { v : V // v ∈ I }, M (σ i) i) ≠ 0 →
      ∀ i : { v : V // v ∈ I }, i.1 ∉ F → σ i = i := by
    intro σ hprod_ne
    have hfactor_ne : ∀ i : { v : V // v ∈ I }, genLaplacian T (σ i).1 (eA i).1 ≠ 0 := by
      intro i h0
      exact hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hfactor_adj : ∀ i : { v : V // v ∈ I },
        (σ i).1 = (eA i).1 ∨ T.Adj (σ i).1 (eA i).1 := by
      intro i
      by_cases heq : (σ i).1 = (eA i).1
      · exact Or.inl heq
      · right
        by_contra hnadj
        exact hfactor_ne i (by simp [genLaplacian, heq, hnadj])
    let g : Equiv.Perm { v : V // v ∈ I } → V → V → ℤ := fun τ u v =>
      if ∃ i : { v : V // v ∈ I }, (τ i).1 = u ∧ (eA i).1 = v then 1 else 0
    have hg_row : ∀ (τ : Equiv.Perm { v : V // v ∈ I }) (u : V),
        ∑ v : V, g τ u v = if u ∈ I then 1 else 0 := by
      intro τ u
      by_cases hu : u ∈ I
      · rw [if_pos hu]
        let i₀ : { v : V // v ∈ I } := τ⁻¹ ⟨u, hu⟩
        rw [Finset.sum_eq_single (eA i₀).1]
        · dsimp only [g]; rw [if_pos ⟨i₀, by simp [i₀], rfl⟩]
        · intro v _ hvne
          dsimp only [g]
          rw [if_neg]
          rintro ⟨i, hi1, hi2⟩
          have hi_eq : i = i₀ := by
            apply τ.injective
            apply Subtype.ext
            simpa [i₀] using hi1
          exact hvne (hi_eq ▸ hi2).symm
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg hu]
        apply Finset.sum_eq_zero
        intro v _
        dsimp only [g]
        rw [if_neg]
        rintro ⟨i, hi1, _⟩
        exact hu (hi1 ▸ (τ i).2)
    have hg_col : ∀ (τ : Equiv.Perm { v : V // v ∈ I }) (v : V),
        ∑ u : V, g τ u v = if v ∈ J then 1 else 0 := by
      intro τ v
      by_cases hv : v ∈ J
      · rw [if_pos hv]
        let i₀ : { v : V // v ∈ I } := eA.symm ⟨v, hv⟩
        rw [Finset.sum_eq_single (τ i₀).1]
        · dsimp only [g]; rw [if_pos ⟨i₀, rfl, by simp [i₀]⟩]
        · intro u _ hune
          dsimp only [g]
          rw [if_neg]
          rintro ⟨i, hi1, hi2⟩
          have hi_eq : i = i₀ := by
            apply eA.injective
            apply Subtype.ext
            simpa [i₀] using hi2
          exact hune (hi_eq ▸ hi1).symm
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · rw [if_neg hv]
        apply Finset.sum_eq_zero
        intro u _
        dsimp only [g]
        rw [if_neg]
        rintro ⟨i, _, hi2⟩
        exact hv (hi2 ▸ (eA i).2)
    let net : Equiv.Perm { v : V // v ∈ I } → V → V → ℤ := fun τ u v => g τ u v - g τ v u
    let δ : V → V → ℤ := fun u v => net σ u v - net 1 u v
    have hδ_zero : ∀ u v, δ u v = 0 := by
      apply tree_divergence_free_flow_eq_zero T hT δ
      · intro u v; dsimp [δ, net]; ring
      · intro u v hnadj
        have hgσ1 : g σ u v = 0 ∨ u = v := by
          by_cases huv : u = v
          · exact Or.inr huv
          · left
            dsimp only [g]
            rw [if_neg]
            rintro ⟨i, hi1, hi2⟩
            rcases hfactor_adj i with heq | hadj
            · exact huv (hi1.symm.trans (heq.trans hi2))
            · exact hnadj (hi1 ▸ hi2 ▸ hadj)
        have hgσ2 : g σ v u = 0 ∨ u = v := by
          by_cases huv : u = v
          · exact Or.inr huv
          · left
            dsimp only [g]
            rw [if_neg]
            rintro ⟨i, hi1, hi2⟩
            rcases hfactor_adj i with heq | hadj
            · exact huv (hi2.symm.trans (heq.symm.trans hi1))
            · exact hnadj (hi1 ▸ hi2 ▸ hadj).symm
        have hg1_1 : g 1 u v = 0 ∨ u = v := by
          by_cases huv : u = v
          · exact Or.inr huv
          · left
            dsimp only [g]
            rw [if_neg]
            rintro ⟨i, hi1, hi2⟩
            by_cases hiF : i.1 ∈ F
            · have heq := htoJ_F i hiF
              exact huv (hi1.symm.trans (heq.symm.trans hi2))
            · have hadj := hA_adj _ (htoJ_A i hiF)
              exact hnadj (hi1 ▸ hi2 ▸ hadj)
        have hg1_2 : g 1 v u = 0 ∨ u = v := by
          by_cases huv : u = v
          · exact Or.inr huv
          · left
            dsimp only [g]
            rw [if_neg]
            rintro ⟨i, hi1, hi2⟩
            by_cases hiF : i.1 ∈ F
            · have heq := htoJ_F i hiF
              exact huv (hi2.symm.trans (heq.trans hi1))
            · have hadj := hA_adj _ (htoJ_A i hiF)
              exact hnadj (hi1 ▸ hi2 ▸ hadj).symm
        by_cases huv : u = v
        · subst huv; dsimp [δ, net]; ring
        · simp [δ, net, hgσ1.resolve_right huv, hgσ2.resolve_right huv,
                hg1_1.resolve_right huv, hg1_2.resolve_right huv]
      · intro u
        simp only [δ, net, Finset.sum_sub_distrib, hg_row, hg_col]
        ring
    intro i hi_notF
    have hA_i : (i.1, (eA i).1) ∈ A := htoJ_A i hi_notF
    have hg1_pos : g 1 i.1 (eA i).1 = 1 := if_pos ⟨i, rfl, rfl⟩
    have hg1_rev : g 1 (eA i).1 i.1 = 0 := by
      dsimp only [g]
      rw [if_neg]
      rintro ⟨i', hi'1, hi'2⟩
      change i'.1 = (eA i).1 at hi'1
      by_cases hi'F : i'.1 ∈ F
      · have h1 := htoJ_F i' hi'F
        exact (hA_ne _ hA_i) (hi'2.symm.trans (h1.trans hi'1))
      · have hA_i' : (i'.1, (eA i').1) ∈ A := htoJ_A i' hi'F
        have hs_eq : s(i'.1, (eA i').1) = s(i.1, (eA i).1) := by
          rw [hi'1, hi'2, Sym2.eq_swap]
        obtain ⟨a₀, _, huniq⟩ := hA_bij s(i.1, (eA i).1) (hA_in _ hA_i)
        have heq_pair : (i'.1, (eA i').1) = (i.1, (eA i).1) :=
          (huniq _ ⟨hA_i', hs_eq⟩).trans (huniq _ ⟨hA_i, rfl⟩).symm
        have h1 : i'.1 = i.1 := congrArg Prod.fst heq_pair
        exact (hA_ne _ hA_i) (h1.symm.trans hi'1)
    have hnet_eq : g σ i.1 (eA i).1 - g σ (eA i).1 i.1 = 1 := by
      have h0 := hδ_zero i.1 (eA i).1
      dsimp [δ, net] at h0
      rw [hg1_pos, hg1_rev] at h0
      linarith
    have hgσ_pos : g σ i.1 (eA i).1 = 1 := by
      by_contra hne1
      have h0 : g σ i.1 (eA i).1 = 0 := by
        dsimp [g] at hne1 ⊢
        split_ifs at hne1 ⊢ <;> omega
      have hge0 : 0 ≤ g σ (eA i).1 i.1 := by
        dsimp [g]; split_ifs <;> omega
      linarith
    have hex : ∃ i' : { v : V // v ∈ I }, (σ i').1 = i.1 ∧ (eA i').1 = (eA i).1 := by
      by_contra hno
      dsimp only [g] at hgσ_pos
      rw [if_neg hno] at hgσ_pos
      norm_num at hgσ_pos
    obtain ⟨i', hi'1, hi'2⟩ := hex
    have hi'_eq : i' = i := eA.injective (Subtype.ext hi'2)
    rw [hi'_eq] at hi'1
    exact Subtype.ext hi'1
  -- Compute M.det = (-1)^E.card * principalMinor T F
  let eF : { v : V // v ∈ F } ≃ { i : { v : V // v ∈ I } // i.1 ∈ F } :=
    { toFun := fun v => ⟨⟨v.1, Finset.mem_union_left Tails v.2⟩, v.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hM_det : M.det = ((-1 : ℤ) ^ E.card : MvPolynomial V ℤ) * principalMinor T F := by
    rw [Matrix.det_apply, principalMinor, Matrix.det_apply, Finset.mul_sum]
    let Sfix : Finset (Equiv.Perm { v : V // v ∈ I }) :=
      Finset.univ.filter (fun σ => ∀ i : { v : V // v ∈ I }, i.1 ∉ F → σ i = i)
    have hsum_restrict :
        (∑ σ : Equiv.Perm { v : V // v ∈ I }, Equiv.Perm.sign σ • ∏ i, M (σ i) i) =
          ∑ σ ∈ Sfix, Equiv.Perm.sign σ • ∏ i, M (σ i) i := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro σ _ hnot
      have hzero : (∏ i : { v : V // v ∈ I }, M (σ i) i) = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ_fix σ hne⟩)
      rw [hzero, smul_zero]
    rw [hsum_restrict]
    refine (Finset.sum_nbij'
      (fun (τ : Equiv.Perm { v : V // v ∈ F }) => τ.extendDomain eF)
      (fun (σ : Equiv.Perm { v : V // v ∈ I }) =>
        if h : ∀ i : { v : V // v ∈ I }, i.1 ∉ F → σ i = i then
          eF.symm.permCongr
            (Equiv.Perm.subtypePerm σ (p := fun i : { v : V // v ∈ I } => i.1 ∈ F) (fun i => by
              constructor
              · intro hσF
                by_contra hnot
                rw [h i hnot] at hσF
                exact hnot hσF
              · intro hiF
                by_contra hnot
                have hfix := h (σ i) hnot
                have heq := σ.injective hfix
                exact hnot (heq.symm ▸ hiF)))
        else 1)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro τ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i hi
      exact Equiv.Perm.extendDomain_apply_not_subtype τ eF hi
    · intro σ _; exact Finset.mem_univ _
    · intro τ _
      have hfix : ∀ i : { v : V // v ∈ I }, i.1 ∉ F → (τ.extendDomain eF) i = i :=
        fun i hi => Equiv.Perm.extendDomain_apply_not_subtype τ eF hi
      rw [dif_pos hfix]
      ext v
      have himg : (τ.extendDomain eF) (eF v).1 = (eF (τ v)).1 :=
        Equiv.Perm.extendDomain_apply_image τ eF v
      change ((τ.extendDomain eF) (eF v).1).1 = (τ v).1
      rw [himg]
      rfl
    · intro σ hσ
      have hfix : ∀ i : { v : V // v ∈ I }, i.1 ∉ F → σ i = i := (Finset.mem_filter.mp hσ).2
      rw [dif_pos hfix]
      ext i
      by_cases hi : i.1 ∈ F
      · have := Equiv.Perm.extendDomain_apply_image
          (eF.symm.permCongr
            (Equiv.Perm.subtypePerm σ (p := fun x : { v : V // v ∈ I } => x.1 ∈ F) (fun x => by
              constructor
              · intro hσF; by_contra hn; rw [hfix x hn] at hσF; exact hn hσF
              · intro hxF; by_contra hn; exact hn ((σ.injective (hfix (σ x) hn)).symm ▸ hxF))))
          eF ⟨i.1, hi⟩
        simpa [eF] using congrArg Subtype.val this
      · rw [Equiv.Perm.extendDomain_apply_not_subtype _ eF hi, hfix i hi]
    · intro τ _
      rw [Equiv.Perm.sign_extendDomain, mul_smul_comm]
      congr 1
      have hsplit :
          (∏ i : { v : V // v ∈ I }, M ((τ.extendDomain eF) i) i) =
            (∏ i ∈ Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∈ F),
              M ((τ.extendDomain eF) i) i) *
            (∏ i ∈ Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∉ F),
              M ((τ.extendDomain eF) i) i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : { v : V // v ∈ I } => i.1 ∈ F)]
      have h_off :
          ((-1 : ℤ) ^ E.card : MvPolynomial V ℤ) =
            ∏ i ∈ Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∉ F),
              M ((τ.extendDomain eF) i) i := by
        have hfactors :
            ∀ i ∈ Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∉ F),
              M ((τ.extendDomain eF) i) i = (-1 : MvPolynomial V ℤ) := by
          intro i hi
          have hi_notF : i.1 ∉ F := (Finset.mem_filter.mp hi).2
          rw [Equiv.Perm.extendDomain_apply_not_subtype τ eF hi_notF]
          have hA_i : (i.1, (eA i).1) ∈ A := htoJ_A i hi_notF
          have hne := hA_ne _ hA_i
          have hadj := hA_adj _ hA_i
          simp [M, genLaplacian, hne, hadj]
        rw [Finset.prod_congr rfl hfactors, Finset.prod_const]
        have hcard_off :
            (Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∉ F)).card = E.card := by
          have hcard_in :
              (Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∈ F)).card = F.card := by
            refine Finset.card_bij (fun (i : { v : V // v ∈ I }) _ => i.1) ?_ ?_ ?_
            · intro i hi; exact (Finset.mem_filter.mp hi).2
            · intro i₁ _ i₂ _ h; exact Subtype.ext h
            · intro v hv
              exact ⟨⟨v, Finset.mem_union_left Tails hv⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset { v : V // v ∈ I }))
            (p := fun i : { v : V // v ∈ I } => i.1 ∈ F)
          rw [hcard_in, Finset.card_univ, Fintype.card_coe, hI_card, ← hcard_j] at htot
          omega
        rw [hcard_off]
        norm_cast
      have h_on :
          (∏ i : { v : V // v ∈ F }, (genLaplacian T).submatrix Subtype.val Subtype.val (τ i) i) =
            ∏ i ∈ Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∈ F),
              M ((τ.extendDomain eF) i) i := by
        refine Finset.prod_nbij (fun (v : { v : V // v ∈ F }) => (eF v).1) ?_ ?_ ?_ ?_
        · intro v _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩
        · intro v₁ _ v₂ _ h
          exact eF.injective (Subtype.ext h)
        · intro i hi
          have hiF : i.1 ∈ F := (Finset.mem_filter.mp hi).2
          exact ⟨⟨i.1, hiF⟩, Finset.mem_univ _, rfl⟩
        · intro v _
          have himg : (τ.extendDomain eF) (eF v).1 = (eF (τ v)).1 :=
            Equiv.Perm.extendDomain_apply_image τ eF v
          have htoJ_v : (eA (eF v).1).1 = v.1 := htoJ_F (eF v).1 v.2
          change genLaplacian T (τ v).1 v.1 =
            genLaplacian T ((τ.extendDomain eF) (eF v).1).1 (eA (eF v).1).1
          rw [himg, htoJ_v]
          rfl
      rw [hsplit, mul_comm (∏ i ∈ Finset.univ.filter (fun i : { v : V // v ∈ I } => i.1 ∈ F), _),
          h_off, h_on]
  -- Transfer M to a Fin j ↪ V submatrix via eI : Fin j ≃ {v // v ∈ I}
  have hcard_coeI : Fintype.card { v : V // v ∈ I } = j := by
    rw [Fintype.card_coe, hI_card]
  let eI : Fin j ≃ { v : V // v ∈ I } := (Fintype.equivFinOfCardEq hcard_coeI).symm
  let r : Fin j ↪ V := ⟨fun k => (eI k).1, fun k₁ k₂ h => eI.injective (Subtype.ext h)⟩
  let c : Fin j ↪ V := ⟨fun k => (eA (eI k)).1, fun k₁ k₂ h => eI.injective (eA.injective (Subtype.ext h))⟩
  have hsub_eq : (genLaplacian T).submatrix r c = M.submatrix eI eI := rfl
  have hdet_rc : ((genLaplacian T).submatrix r c).det = M.det := by
    rw [hsub_eq, Matrix.det_submatrix_equiv_self]
  refine ⟨r, c, ?_⟩
  rw [hdet_rc, hM_det]
  rcases Nat.even_or_odd E.card with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have h1 : (-1 : ℤ) ^ E.card = 1 := by
      rw [hk, ← two_mul, pow_mul]
      norm_num
    rw [← Int.cast_pow, h1, Int.cast_one, one_mul]
  · right
    have h1 : (-1 : ℤ) ^ E.card = -1 := by
      rw [hk, pow_succ, pow_mul]
      norm_num
    rw [← Int.cast_pow, h1, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- C2 (Candidate minors in `I_j`): For any finite tree `T` and any feasible loop set `F`
of size `j`, the principal minor `D_F = det L(T, X)[F, F]` belongs to `I_j(T, X)`. -/
theorem principalMinor_mem_criticalIdeal
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (F : Finset V) (hF : IsFeasibleLoopSet T j F) :
    principalMinor T F ∈ criticalIdeal T j := by
  obtain ⟨E, hM⟩ := hF
  obtain ⟨r, c, hpos | hneg⟩ := twoMatching_minor_eq_pm_principalMinor T hT j E F hM
  · have hmem : ((genLaplacian T).submatrix r c).det ∈ matrixMinors (genLaplacian T) j :=
      ⟨r, c, rfl⟩
    rw [← hpos]
    exact Ideal.subset_span hmem
  · have hmem : ((genLaplacian T).submatrix r c).det ∈ matrixMinors (genLaplacian T) j :=
      ⟨r, c, rfl⟩
    have hneg_mem : -principalMinor T F ∈ criticalIdeal T j := by
      rw [← hneg]
      exact Ideal.subset_span hmem
    simpa using (criticalIdeal T j).neg_mem hneg_mem

end TreeFlowAndOrientation

end CorralesValenciaConj411
