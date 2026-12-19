/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CorralesValenciaConj411.Defs
import CorralesValenciaConj411.Minors
import CorralesValenciaConj411.Specialization
import Mathlib.RingTheory.MvPolynomial.Groebner

/-!
# Reduced Universal Gröbner Basis and Conjecture 4.11 (`CorralesValenciaConj411.GroebnerBasis`)

Proves the two headline compared theorems C7 and C8 of `CorralesValenciaConj411`:
* `candidateBasis_isReducedUniversalGrobnerBasis`: for every finite tree `T`, every `1 ≤ j ≤ |V|`,
  and **every** monomial order `m : MonomialOrder V`, the deduplicated inclusion-minimal
  `2`-matching minors `B_j = { D_F | F minimal feasible }` generate `I_j(T, X)` over `ℤ[X]`
  (Theorem 3.7, previewed as Theorem 3.6 in the introduction) and form a reduced Gröbner basis
  of `I_j(T, X)` over `ℤ[X]` with respect to `m`.
* `corrales_valencia_conj_4_11`: Conjecture 4.11 of Hugo Corrales and Carlos E. Valencia
  (`arXiv:1504.06239v2`) in degree lexicographic order (`MonomialOrder.degLex`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CorralesValenciaConj411

open scoped MonomialOrder

private lemma indicatorMonomial_apply' {V : Type} [DecidableEq V] (F : Finset V) (v : V) :
    indicatorMonomial F v = if v ∈ F then 1 else 0 := by
  classical
  unfold indicatorMonomial
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq']

/-- C7 (Reduced universal Gröbner basis over `ℤ[X]`): For every finite tree `T`, every
`1 ≤ j ≤ |V|`, and every monomial order `m`, the deduplicated minimal `2`-matching minors `B_j`
generate `I_j(T, X)` (recovering Theorem 3.7, previewed as Theorem 3.6 in the introduction)
and form a reduced Gröbner basis of `I_j(T, X)` over `ℤ[X]` with respect to `m`. -/
theorem candidateBasis_isReducedUniversalGrobnerBasis
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V) (m : MonomialOrder V) :
    Ideal.span (candidateBasis T j) = criticalIdeal T j ∧
    IsReducedGrobnerBasis m (criticalIdeal T j) (candidateBasis T j) := by
  classical
  set B : Set (MvPolynomial V ℤ) := candidateBasis T j
  have hB_fin : B.Finite := by
    have hsub : B ⊆ principalMinor T '' (Set.univ : Set (Finset V)) := by
      rintro p ⟨F, _, rfl⟩
      exact ⟨F, Set.mem_univ F, rfl⟩
    exact (Set.finite_univ.image (principalMinor T)).subset hsub
  have hB_monic : ∀ b ∈ B, m.leadingCoeff b = 1 := by
    rintro b ⟨F, _, rfl⟩
    exact (principalMinor_leadingTerm_universal T F m).2.1
  have hB_unit : ∀ b ∈ B, IsUnit (m.leadingCoeff b) := by
    intro b hb
    rw [hB_monic b hb]
    exact isUnit_one
  have hB_ne0 : ∀ b ∈ B, b ≠ 0 := by
    intro b hb h0
    have h1 := hB_monic b hb
    rw [h0, MonomialOrder.leadingCoeff_zero] at h1
    exact zero_ne_one h1
  have hB_sub_I : B ⊆ (criticalIdeal T j : Set (MvPolynomial V ℤ)) := by
    rintro b ⟨F, hFmin, rfl⟩
    exact principalMinor_mem_criticalIdeal T hT j F hFmin.1
  -- Division of any f ∈ I_j by the monic family B leaves remainder 0
  have hdiv_zero : ∀ f ∈ criticalIdeal T j,
      ∃ g : B →₀ MvPolynomial V ℤ,
        f = Finsupp.linearCombination (MvPolynomial V ℤ) (fun b : B => (b : MvPolynomial V ℤ)) g ∧
        ∀ b : B, m.degree ((b : MvPolynomial V ℤ) * g b) ≼[m] m.degree f := by
    intro f hf
    obtain ⟨g, r, hf_eq, hdeg_le, hr_red⟩ := MonomialOrder.div_set (m := m) hB_unit f
    have hlin_mem :
        Finsupp.linearCombination (MvPolynomial V ℤ) (fun b : B => (b : MvPolynomial V ℤ)) g ∈
          criticalIdeal T j := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      refine (criticalIdeal T j).sum_mem fun b _ => ?_
      rw [smul_eq_mul]
      exact (criticalIdeal T j).mul_mem_left (g b) (hB_sub_I b.2)
    have hr_mem : r ∈ criticalIdeal T j := by
      have hr_sub : r = f -
          Finsupp.linearCombination (MvPolynomial V ℤ) (fun b : B => (b : MvPolynomial V ℤ)) g := by
        rw [hf_eq, add_sub_cancel_left]
      rw [hr_sub]
      exact (criticalIdeal T j).sub_mem hf hlin_mem
    have hr0 : r = 0 := by
      by_contra hr_ne
      have hsupp_ne : r.support.Nonempty := MvPolynomial.support_nonempty.mpr hr_ne
      obtain ⟨α, hα, hα_max⟩ :=
        Finset.exists_max_image r.support (fun β : V →₀ ℕ => β.sum fun _ e => e) hsupp_ne
      obtain ⟨F, hFmin, hF_le⟩ :=
        topDegree_mem_contains_feasible T hT j hj1 hjn r hr_mem α hα hα_max
      have hb_mem : principalMinor T F ∈ B := ⟨F, hFmin, rfl⟩
      have hdeg_b : m.degree (principalMinor T F) = indicatorMonomial F :=
        (principalMinor_leadingTerm_universal T F m).1
      rw [← hdeg_b] at hF_le
      exact hr_red α hα (principalMinor T F) hb_mem hF_le
    rw [hr0, add_zero] at hf_eq
    exact ⟨g, hf_eq, hdeg_le⟩
  have hspan_eq : Ideal.span B = criticalIdeal T j := by
    apply le_antisymm
    · exact Ideal.span_le.mpr hB_sub_I
    · intro f hf
      obtain ⟨g, hf_eq, _⟩ := hdiv_zero f hf
      rw [hf_eq, Finsupp.linearCombination_apply, Finsupp.sum]
      refine (Ideal.span B).sum_mem fun b _ => ?_
      rw [smul_eq_mul]
      exact (Ideal.span B).mul_mem_left (g b) (Ideal.subset_span b.2)
  have hlt_eq : leadingTermIdeal m B = leadingTermIdeal m (criticalIdeal T j : Set (MvPolynomial V ℤ)) := by
    apply le_antisymm
    · exact Ideal.span_mono (Set.image_mono hB_sub_I)
    · rw [leadingTermIdeal, Ideal.span_le]
      rintro _ ⟨f, hf, rfl⟩
      by_cases hf0 : f = 0
      · subst hf0
        have h0 : m.leadingTerm (0 : MvPolynomial V ℤ) = 0 := by
          simp [MonomialOrder.leadingTerm, MonomialOrder.leadingCoeff_zero]
        rw [h0]
        exact (leadingTermIdeal m B).zero_mem
      · obtain ⟨g, hf_eq, hdeg_le⟩ := hdiv_zero f hf
        have hdeg_mem : m.degree f ∈ f.support := (m.degree_mem_support_iff f).mpr hf0
        have hsupp_eq : f.support = (∑ b ∈ g.support, g b • (b : MvPolynomial V ℤ)).support := by
          rw [hf_eq, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hsupp_eq] at hdeg_mem
        have hsum_supp := MvPolynomial.support_sum hdeg_mem
        rw [Finset.mem_biUnion] at hsum_supp
        obtain ⟨b, hb_supp, hdeg_in_b⟩ := hsum_supp
        have hgb_ne : g b ≠ 0 := Finsupp.mem_support_iff.mp hb_supp
        have hb_ne : (b : MvPolynomial V ℤ) ≠ 0 := hB_ne0 b.1 b.2
        rw [smul_eq_mul, mul_comm] at hdeg_in_b
        have hle1 : m.degree f ≼[m] m.degree ((b : MvPolynomial V ℤ) * g b) :=
          m.le_degree hdeg_in_b
        have hle2 : m.degree ((b : MvPolynomial V ℤ) * g b) ≼[m] m.degree f := hdeg_le b
        have hdeg_eq : m.degree f = m.degree (b : MvPolynomial V ℤ) + m.degree (g b) := by
          have hsyn : m.toSyn (m.degree f) = m.toSyn (m.degree ((b : MvPolynomial V ℤ) * g b)) :=
            le_antisymm hle1 hle2
          exact (m.toSyn.injective hsyn).trans (m.degree_mul hb_ne hgb_ne)
        have hlt_factor :
            m.leadingTerm f =
              MvPolynomial.monomial (m.degree (g b)) (m.leadingCoeff f) *
                m.leadingTerm (b : MvPolynomial V ℤ) := by
          have hb_mon : m.leadingCoeff (b : MvPolynomial V ℤ) = 1 := hB_monic b.1 b.2
          rw [MonomialOrder.leadingTerm, MonomialOrder.leadingTerm, hb_mon,
              MvPolynomial.monomial_mul_monomial, mul_one, add_comm, ← hdeg_eq]
        rw [SetLike.mem_coe, hlt_factor]
        exact (leadingTermIdeal m B).mul_mem_left _ (Ideal.subset_span ⟨b.1, b.2, rfl⟩)
  have hreduced :
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ c ∈ b₁.support, ¬ (m.degree b₂ ≤ c) := by
    rintro b₁ ⟨F₁, hF₁, rfl⟩ b₂ ⟨F₂, hF₂, rfl⟩ hne c hc hdiv
    have hFne : F₁ ≠ F₂ := fun h => hne (congrArg (principalMinor T) h)
    have hnot_sub : ¬ (F₂ ⊆ F₁) := by
      intro hsub
      exact hF₁.2 F₂ hF₂.1 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hFne.symm⟩)
    obtain ⟨v, hvF₂, hvnotF₁⟩ := Finset.not_subset.mp hnot_sub
    have h1 : m.degree (principalMinor T F₂) = indicatorMonomial F₂ :=
      (principalMinor_leadingTerm_universal T F₂ m).1
    have h2 : c ≤ indicatorMonomial F₁ :=
      (principalMinor_leadingTerm_universal T F₁ m).2.2 c hc
    rw [h1] at hdiv
    have hv_le : indicatorMonomial F₂ v ≤ indicatorMonomial F₁ v :=
      (hdiv v).trans (h2 v)
    rw [indicatorMonomial_apply', if_pos hvF₂, indicatorMonomial_apply', if_neg hvnotF₁] at hv_le
    omega
  exact ⟨hspan_eq, ⟨⟨hB_fin, hB_ne0, hB_sub_I, hlt_eq⟩, hB_monic, hreduced⟩⟩

/-- C8 (Conjecture 4.11 of Corrales and Valencia, `arXiv:1504.06239v2`): For every finite tree `T`
on linearly ordered vertices `V` and every `1 ≤ j ≤ |V|`, the deduplicated minimal `2`-matching
determinants `B_j` form a reduced Gröbner basis of `I_j(T, X)` over `ℤ[X]` in degree
lexicographic order (`MonomialOrder.degLex`). -/
theorem corrales_valencia_conj_4_11
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V) :
    IsReducedGrobnerBasis (MonomialOrder.degLex (σ := V))
      (criticalIdeal T j) (candidateBasis T j) :=
  (candidateBasis_isReducedUniversalGrobnerBasis T hT j hj1 hjn
    (MonomialOrder.degLex (σ := V))).2

end CorralesValenciaConj411
