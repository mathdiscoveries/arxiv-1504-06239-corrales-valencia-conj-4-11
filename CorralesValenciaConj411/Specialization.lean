/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CorralesValenciaConj411.Defs
import CorralesValenciaConj411.PathCover
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Low-Rank Diagonal Specializations and Top-Degree Monomials (`CorralesValenciaConj411.Specialization`)

Proves compared theorem C6 (`topDegree_mem_contains_feasible`):
* For any finite tree `T`, `1 ≤ j ≤ |V|`, and subset `B ⊆ V` containing no feasible loop set,
  the min-max theorem `pathCover_minmax` supplies a separator `S` with `c_R(T - S) ≥ |V| - j + 1 + |S|`.
* Specializing `x_v = t^2 a_v` (`a_v > 0`) on `B`, `x_v = t` on unmarked `R = V \ B`, and
  `x_w = bᵀ H⁻¹ b → 0` on one marked vertex `w ∈ K ∩ R` per `R`-meeting component `K` of `T - S`
  makes `L(T, x(t))` have kernel dimension `≥ |V| - j + 1`, hence kills every `j × j` minor
  and every polynomial `f ∈ I_j(T, X)`.
* Dividing by `t^(2d)` as `t → ∞` forces the top homogeneous `B`-supported part of `f` to
  vanish on `(0, ∞)^B` and hence identically in `ℤ[X]`, proving that every maximum-degree
  monomial of any nonzero `f ∈ I_j(T, X)` is divisible by `x_F` for some inclusion-minimal
  feasible loop set `F`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CorralesValenciaConj411

open scoped Matrix

section LinearAlgebraHelpers

/-- If a real `n × n` matrix `M` has kernel dimension `> n - j` (written `j + ker > n`),
then every `j × j` minor of `M` vanishes. -/
private lemma submatrix_det_eq_zero_of_finrank_ker
    {V : Type} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (j : ℕ)
    (hker : Fintype.card V < j + Module.finrank ℝ (LinearMap.ker M.mulVecLin))
    (r c : Fin j ↪ V) :
    (M.submatrix r c).det = 0 := by
  by_contra hdet
  have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_pi] at hrn
  have hrange_lt : Module.finrank ℝ (LinearMap.range M.mulVecLin) < j := by omega
  -- The j columns indexed by c lie in range(M.mulVecLin) and are linearly independent
  let colVec : Fin j → LinearMap.range M.mulVecLin := fun i =>
    ⟨M *ᵥ Pi.single (c i) (1 : ℝ), ⟨Pi.single (c i) 1, Matrix.mulVecLin_apply M _⟩⟩
  have hind : LinearIndependent ℝ colVec := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum
    have hval : (∑ i : Fin j, α i • (M *ᵥ Pi.single (c i) (1 : ℝ))) = 0 := by
      have h1 := congrArg Subtype.val hsum
      simpa [colVec] using h1
    have hsub_mul : (M.submatrix r c) *ᵥ α = 0 := by
      ext l
      have hl := congrFun hval (r l)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.submatrix_apply] at hl ⊢
      have hterm : ∀ i : Fin j,
          (∑ x : V, M (r l) x * (Pi.single (M := fun _ : V => ℝ) (c i) (1 : ℝ)) x) =
            M (r l) (c i) := by
        intro i
        rw [Finset.sum_eq_single (c i)]
        · simp
        · intro x _ hxne; simp [Pi.single_eq_of_ne hxne]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      simp_rw [hterm, mul_comm (α _)] at hl
      exact hl
    have hinj : Function.Injective (M.submatrix r c).mulVec :=
      Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    have hα0 : α = 0 := hinj (by simpa [Matrix.mulVec_zero] using hsub_mul)
    intro i
    exact congrFun hα0 i
  have hle := hind.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Strict diagonal dominance in `ℓ^∞` norm: if a real matrix `H` of size `≤ N` has diagonal entries
`≥ δ > N` and off-diagonal entries of absolute value `≤ 1`, then `H` is invertible and
`‖H⁻¹ b‖_∞ ≤ 1 / (δ - N)` for every `b` with `‖b‖_∞ ≤ 1`. -/
private lemma diag_dominant_invertible_bound
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℝ) (δ : ℝ) (N : ℕ)
    (hdiag : ∀ i : ι, δ ≤ H i i)
    (hoff : ∀ i j : ι, i ≠ j → |H i j| ≤ 1)
    (hcard : Fintype.card ι ≤ N)
    (hδ : (N : ℝ) < δ) :
    IsUnit H.det ∧
    ∀ (b : ι → ℝ), (∀ i, |b i| ≤ 1) →
      ∀ i, |(H⁻¹ *ᵥ b) i| ≤ 1 / (δ - (N : ℝ)) := by
  have hgap : 0 < δ - (N : ℝ) := by linarith
  have hnorm_bound : ∀ z : ι → ℝ, ∀ i₀ : ι, (∀ j, |z j| ≤ |z i₀|) →
      (δ - (N : ℝ)) * |z i₀| ≤ |(H *ᵥ z) i₀| := by
    intro z i₀ hmax
    have hsplit : (H *ᵥ z) i₀ = H i₀ i₀ * z i₀ + ∑ j ∈ Finset.univ.erase i₀, H i₀ j * z j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hoff_sum : |∑ j ∈ Finset.univ.erase i₀, H i₀ j * z j| ≤ (N : ℝ) * |z i₀| := by
      calc |∑ j ∈ Finset.univ.erase i₀, H i₀ j * z j|
          ≤ ∑ j ∈ Finset.univ.erase i₀, |H i₀ j * z j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, |z i₀| := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hne : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
            rw [abs_mul]
            calc |H i₀ j| * |z j| ≤ 1 * |z i₀| :=
                  mul_le_mul (hoff i₀ j hne) (hmax j) (abs_nonneg _) (by norm_num)
              _ = |z i₀| := one_mul _
        _ = ((Finset.univ.erase i₀).card : ℝ) * |z i₀| := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * |z i₀| := by
            have hc : (Finset.univ.erase i₀).card ≤ N :=
              (Finset.card_erase_le).trans (by simpa [Finset.card_univ] using hcard)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (abs_nonneg _)
    have hdiag_pos : 0 ≤ H i₀ i₀ := by
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith [hdiag i₀]
    have htri : |H i₀ i₀ * z i₀| - |∑ j ∈ Finset.univ.erase i₀, H i₀ j * z j| ≤ |(H *ᵥ z) i₀| := by
      rw [hsplit]
      have h2 := abs_add_le (H i₀ i₀ * z i₀ + ∑ j ∈ Finset.univ.erase i₀, H i₀ j * z j)
        (-(∑ j ∈ Finset.univ.erase i₀, H i₀ j * z j))
      simp only [add_neg_cancel_right, abs_neg] at h2
      linarith
    have hdiag_term : δ * |z i₀| ≤ |H i₀ i₀ * z i₀| := by
      rw [abs_mul, abs_of_nonneg hdiag_pos]
      exact mul_le_mul_of_nonneg_right (hdiag i₀) (abs_nonneg _)
    linarith
  have hunit_H : IsUnit H := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro z₁ z₂ hmul
    by_contra hne
    have hdiff_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hnonempty : (Finset.univ : Finset ι).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hdiff_ne
      ext i
      exact absurd (Finset.mem_univ i) (hempty ▸ Finset.notMem_empty i)
    obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |(z₁ - z₂) i|) hnonempty
    have hpos : 0 < |(z₁ - z₂) i₀| := by
      by_contra hle
      push_neg at hle
      apply hdiff_ne
      ext i
      have hi0 : |(z₁ - z₂) i| ≤ 0 := (hmax i (Finset.mem_univ i)).trans hle
      exact abs_eq_zero.mp (le_antisymm hi0 (abs_nonneg _))
    have hmul0 : H *ᵥ (z₁ - z₂) = 0 := by
      rw [Matrix.mulVec_sub, hmul, sub_self]
    have hbd := hnorm_bound (z₁ - z₂) i₀ (fun j => hmax j (Finset.mem_univ j))
    rw [hmul0, Pi.zero_apply, abs_zero] at hbd
    have hprod_pos : 0 < (δ - (N : ℝ)) * |(z₁ - z₂) i₀| := mul_pos hgap hpos
    linarith
  have hunit_det : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hunit_H
  refine ⟨hunit_det, ?_⟩
  intro b hb i
  let y : ι → ℝ := H⁻¹ *ᵥ b
  have hHy : H *ᵥ y = b := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hunit_det, Matrix.one_mulVec]
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|) ⟨i, Finset.mem_univ i⟩
  have hbd := hnorm_bound y i₀ (fun j => hmax j (Finset.mem_univ j))
  rw [hHy] at hbd
  have h1 : (δ - (N : ℝ)) * |y i₀| ≤ 1 := hbd.trans (hb i₀)
  have h2 : |y i₀| ≤ 1 / (δ - (N : ℝ)) := (le_div_iff₀' hgap).mpr h1
  exact (hmax i (Finset.mem_univ i)).trans h2

end LinearAlgebraHelpers

section PositiveOrthantVanishing

/-- A polynomial in `ℤ[X]` supported on variables in `B` that vanishes at every point with
strictly positive real coordinates on `B` is the zero polynomial. -/
private lemma mvPolynomial_eq_zero_of_eval_pos
    {V : Type} [DecidableEq V] :
    ∀ (B : Finset V) (g : MvPolynomial V ℤ),
      (∀ α ∈ g.support, α.support ⊆ B) →
      (∀ a : V → ℝ, (∀ v ∈ B, 0 < a v) → MvPolynomial.eval₂ (Int.castRingHom ℝ) a g = 0) →
      g = 0 := by
  classical
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro g hsupp heval
    have honly0 : ∀ α ∈ g.support, α = 0 := by
      intro α hα
      ext v
      by_contra hne
      have hv : v ∈ α.support := Finsupp.mem_support_iff.mpr hne
      exact Finset.notMem_empty v (hsupp α hα hv)
    have hcoeff0 : g.coeff 0 = 0 := by
      have h0 := heval (fun _ => 0) (fun _ hv => absurd hv (Finset.notMem_empty _))
      rw [MvPolynomial.eval₂_eq] at h0
      by_cases h0mem : (0 : V →₀ ℕ) ∈ g.support
      · have hsup_eq : g.support = {0} := by
          ext α
          rw [Finset.mem_singleton]
          exact ⟨honly0 α, fun h => h ▸ h0mem⟩
        rw [hsup_eq, Finset.sum_singleton] at h0
        simp only [Finsupp.support_zero, Finset.prod_empty, mul_one,
          Int.coe_castRingHom, Int.cast_eq_zero] at h0
        exact h0
      · exact MvPolynomial.notMem_support_iff.mp h0mem
    ext α
    by_cases hα : α ∈ g.support
    · rw [honly0 α hα, hcoeff0]; simp
    · rw [MvPolynomial.notMem_support_iff.mp hα]; simp
  | @insert v₀ B' hv₀ ih =>
    intro g hsupp heval
    -- Slice g by the exponent k of v₀
    let slice : ℕ → MvPolynomial V ℤ := fun k =>
      ∑ α ∈ g.support.filter (fun α => α v₀ = k),
        MvPolynomial.monomial (α.erase v₀) (g.coeff α)
    have hslice_coeff : ∀ (k : ℕ) (β : V →₀ ℕ),
        (slice k).coeff β = if β v₀ = 0 then g.coeff (β + Finsupp.single v₀ k) else 0 := by
      intro k β
      dsimp [slice]
      rw [MvPolynomial.coeff_sum]
      by_cases hβ0 : β v₀ = 0
      · rw [if_pos hβ0]
        let α₀ : V →₀ ℕ := β + Finsupp.single v₀ k
        have hα₀_v0 : α₀ v₀ = k := by simp [α₀, hβ0]
        have hα₀_erase : α₀.erase v₀ = β := by
          ext v
          by_cases hv : v = v₀
          · subst hv; simp [hβ0]
          · simp [α₀, Finsupp.erase_ne hv, Finsupp.single_eq_of_ne hv]
        by_cases hmem : α₀ ∈ g.support
        · rw [Finset.sum_eq_single α₀]
          · rw [hα₀_erase, MvPolynomial.coeff_monomial, if_pos rfl]
          · intro α hα hne
            rw [MvPolynomial.coeff_monomial, if_neg]
            intro herase
            apply hne
            have hαv0 : α v₀ = k := (Finset.mem_filter.mp hα).2
            ext v
            by_cases hv : v = v₀
            · subst hv; exact hαv0.trans hα₀_v0.symm
            · have h1 := congrArg (fun f : V →₀ ℕ => f v) herase
              simpa [Finsupp.erase_ne hv, α₀, Finsupp.single_eq_of_ne hv] using h1
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨hmem, hα₀_v0⟩) hnot
        · rw [MvPolynomial.notMem_support_iff.mp hmem]
          apply Finset.sum_eq_zero
          intro α hα
          rw [MvPolynomial.coeff_monomial, if_neg]
          intro herase
          have hαv0 : α v₀ = k := (Finset.mem_filter.mp hα).2
          have hαeq : α = α₀ := by
            ext v
            by_cases hv : v = v₀
            · subst hv; exact hαv0.trans hα₀_v0.symm
            · have h1 := congrArg (fun f : V →₀ ℕ => f v) herase
              simpa [Finsupp.erase_ne hv, α₀, Finsupp.single_eq_of_ne hv] using h1
          exact hmem (hαeq ▸ (Finset.mem_filter.mp hα).1)
      · rw [if_neg hβ0]
        apply Finset.sum_eq_zero
        intro α _
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro herase
        have h0 := congrArg (fun f : V →₀ ℕ => f v₀) herase
        simp only [Finsupp.erase_same] at h0
        exact hβ0 h0.symm
    have hslice_supp : ∀ (k : ℕ) (β : V →₀ ℕ), β ∈ (slice k).support → β.support ⊆ B' := by
      intro k β hβ v hv
      rw [MvPolynomial.mem_support_iff, hslice_coeff] at hβ
      by_cases hβ0 : β v₀ = 0
      · rw [if_pos hβ0] at hβ
        have hmem : β + Finsupp.single v₀ k ∈ g.support := MvPolynomial.mem_support_iff.mpr hβ
        have hv_ne : v ≠ v₀ := fun h => Finsupp.mem_support_iff.mp hv (h ▸ hβ0)
        have hv_in : v ∈ (β + Finsupp.single v₀ k).support := by
          rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_of_ne hv_ne, add_zero]
          exact Finsupp.mem_support_iff.mp hv
        exact (Finset.mem_insert.mp (hsupp _ hmem hv_in)).resolve_left hv_ne
      · rw [if_neg hβ0] at hβ; exact absurd rfl hβ
    -- Show every slice k vanishes for every positive assignment a on B'
    let D : ℕ := g.support.sup (fun α => α v₀)
    have hslice_zero : ∀ k : ℕ, slice k = 0 := by
      intro k
      apply ih (slice k) (hslice_supp k)
      intro a ha_pos
      -- Construct univariate polynomial P(x) = ∑_{r ≤ D} (eval₂ a (slice r)) * X^r
      let P : Polynomial ℝ :=
        ∑ r ∈ Finset.range (D + 1),
          Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom ℝ) a (slice r)) * Polynomial.X ^ r
      have hP_eval : ∀ x : ℝ, P.eval x =
          MvPolynomial.eval₂ (Int.castRingHom ℝ) (Function.update a v₀ x) g := by
        intro x
        dsimp [P]
        rw [Polynomial.eval_finsetSum]
        have hterm_eq : ∀ r ∈ Finset.range (D + 1),
            (Polynomial.C (MvPolynomial.eval₂ (Int.castRingHom ℝ) a (slice r)) * Polynomial.X ^ r).eval x =
            ∑ α ∈ g.support.filter (fun α => α v₀ = r),
              ((g.coeff α : ℝ) * ∏ v ∈ α.support, (Function.update a v₀ x v) ^ α v) := by
          intro r _
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          dsimp [slice]
          rw [MvPolynomial.eval₂_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α hα => ?_
          have hαr : α v₀ = r := (Finset.mem_filter.mp hα).2
          rw [MvPolynomial.eval₂_monomial, Int.coe_castRingHom, mul_assoc]
          congr 1
          rw [Finsupp.prod]
          have hprod_upd :
              (∏ v ∈ (α.erase v₀).support, a v ^ (α.erase v₀) v) =
              ∏ v ∈ α.support.erase v₀, Function.update a v₀ x v ^ α v := by
            have hsup : (α.erase v₀).support = α.support.erase v₀ := Finsupp.support_erase
            rw [hsup]
            refine Finset.prod_congr rfl fun v hv => ?_
            have hne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
            rw [Finsupp.erase_ne hne, Function.update_of_ne hne]
          rw [hprod_upd]
          by_cases hv0_mem : v₀ ∈ α.support
          · have hgoal :=
              Finset.mul_prod_erase α.support (fun v => Function.update a v₀ x v ^ α v) hv0_mem
            rw [Function.update_self, hαr, mul_comm] at hgoal
            exact hgoal
          · have hr0 : r = 0 := hαr.symm.trans (Finsupp.notMem_support_iff.mp hv0_mem)
            rw [hr0, pow_zero, mul_one, Finset.erase_eq_of_notMem hv0_mem]
        rw [Finset.sum_congr rfl hterm_eq]
        rw [MvPolynomial.eval₂_eq]
        have hpart :
            (∑ r ∈ Finset.range (D + 1),
              ∑ α ∈ g.support.filter (fun α => α v₀ = r),
                (g.coeff α : ℝ) * ∏ v ∈ α.support, Function.update a v₀ x v ^ α v) =
            ∑ α ∈ g.support,
              (g.coeff α : ℝ) * ∏ v ∈ α.support, Function.update a v₀ x v ^ α v := by
          rw [← Finset.sum_biUnion]
          · refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext α
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hα, _⟩; exact hα
            · intro hα
              have hle : α v₀ ≤ D := Finset.le_sup (f := fun β : V →₀ ℕ => β v₀) hα
              exact ⟨α v₀, by omega, hα, rfl⟩
          · intro r₁ _ r₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro α h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        simpa [Int.coe_castRingHom] using hpart
      have hP_zero : P = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot P
        refine Set.infinite_of_injective_forall_mem
          (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ))
          (fun m n h => by
            have h1 : m + 1 = n + 1 := Nat.cast_injective h
            omega) ?_
        intro n
        change P.eval ((n + 1 : ℕ) : ℝ) = 0
        rw [hP_eval]
        apply heval
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · rw [Function.update_self]; positivity
        · have hne : v ≠ v₀ := fun h => hv₀ (h ▸ hv')
          rw [Function.update_of_ne hne]; exact ha_pos v hv'
      by_cases hk : k ≤ D
      · have hcoeff : P.coeff k = 0 := by rw [hP_zero, Polynomial.coeff_zero]
        dsimp [P] at hcoeff
        rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k] at hcoeff
        · simpa [Polynomial.coeff_C_mul_X_pow] using hcoeff
        · intro r _ hrk
          simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hrk]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · -- For k > D, slice k is already 0
        have hempty : g.support.filter (fun α => α v₀ = k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro α hα hαk
          have hle : α v₀ ≤ D := Finset.le_sup (f := fun β : V →₀ ℕ => β v₀) hα
          omega
        simp [slice, hempty]
    ext α
    have h0 := congrArg (fun p : MvPolynomial V ℤ => p.coeff (α.erase v₀)) (hslice_zero (α v₀))
    rw [hslice_coeff, if_pos (Finsupp.erase_same)] at h0
    have hadd : α.erase v₀ + Finsupp.single v₀ (α v₀) = α := by
      ext v
      by_cases hv : v = v₀
      · subst hv; simp
      · simp [Finsupp.erase_ne hv, Finsupp.single_eq_of_ne hv]
    rw [hadd] at h0
    simpa using h0

end PositiveOrthantVanishing

section DiagonalSpecialization

/-- For any finite tree `T`, `1 ≤ j ≤ |V|`, and `B ⊆ V` containing no feasible loop set of
size `j`, every polynomial `f ∈ I_j(T, X)` has vanishing top-degree `B`-supported part. -/
private lemma top_B_part_eq_zero_of_no_feasible
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V)
    (B : Finset V) (hnoF : ¬ ∃ F : Finset V, F ⊆ B ∧ IsFeasibleLoopSet T j F)
    (f : MvPolynomial V ℤ) (hf : f ∈ criticalIdeal T j)
    (d : ℕ) (hd : ∀ β ∈ f.support, (β.sum fun _ e => e) ≤ d) :
    (∑ α ∈ f.support.filter (fun α => (α.sum fun _ e => e) = d ∧ α.support ⊆ B),
      MvPolynomial.monomial α (f.coeff α)) = 0 := by
  classical
  let R : Finset V := Finset.univ \ B
  have hnoP : ∀ P : Finset (List V), IsPathCover T R P → Fintype.card V < P.card + j := by
    intro P hP
    by_contra hle
    push_neg at hle
    exact hnoF ((feasibleLoopSet_iff_pathCover T hT j hjn B).mpr ⟨P, hP, hle⟩)
  obtain ⟨_, P₀, S, K, hP₀, hK_spec, hK_card⟩ := pathCover_minmax T hT R
  have hc_ge : Fintype.card V + S.card < j + K.card := by
    have hlt := hnoP P₀ hP₀
    omega
  -- Pairwise disjointness of components in K
  have hK_disj : ∀ C₁ ∈ K, ∀ C₂ ∈ K, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    apply hne
    have hM1 := (hK_spec C₁).mp hC₁
    have hM2 := (hK_spec C₂).mp hC₂
    have hwalk_mem : ∀ (C : Finset V), IsComponentMeeting T S R C →
        ∀ (u v : V) (w : T.Walk u v), u ∈ C → (∀ z ∈ w.support, z ∉ S) → v ∈ C := by
      intro C hC u v w
      induction w with
      | nil => intro hu _; exact hu
      | @cons p q s hadj rest ihr =>
        intro hp hw
        exact ihr (hC.2.2.2 p hp q (hw q (by simp)) hadj)
          (fun z hz => hw z (List.mem_cons_of_mem p hz))
    ext y
    constructor
    · intro hy1
      obtain ⟨w, hw⟩ := hM1.2.2.1 x hx1 y hy1
      exact hwalk_mem C₂ hM2 x y w hx2 hw
    · intro hy2
      obtain ⟨w, hw⟩ := hM2.2.2.1 x hx2 y hy2
      exact hwalk_mem C₁ hM1 x y w hx1 hw
  -- Pick one marked vertex w_C ∈ C ∩ R for each C ∈ K
  let mark : ∀ C, C ∈ K → V := fun C hC => ((hK_spec C).mp hC).1.choose
  have hmark_C : ∀ C (hC : C ∈ K), mark C hC ∈ C := fun C hC => ((hK_spec C).mp hC).1.choose_spec.1
  have hmark_R : ∀ C (hC : C ∈ K), mark C hC ∈ R := fun C hC => ((hK_spec C).mp hC).1.choose_spec.2
  -- Apply positive-orthant vanishing to g = top B-supported part of f
  let g : MvPolynomial V ℤ :=
    ∑ α ∈ f.support.filter (fun α => (α.sum fun _ e => e) = d ∧ α.support ⊆ B),
      MvPolynomial.monomial α (f.coeff α)
  have hg_supp : ∀ α ∈ g.support, α.support ⊆ B := by
    intro α hα
    have hsub := MvPolynomial.support_sum hα
    rw [Finset.mem_biUnion] at hsub
    obtain ⟨β, hβ, hαβ⟩ := hsub
    have hαeq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hαβ)
    exact hαeq ▸ (Finset.mem_filter.mp hβ).2.2
  apply mvPolynomial_eq_zero_of_eval_pos B g hg_supp
  intro a ha_pos
  -- Minimum positive weight m_a = min(1, min_{v ∈ B} a v) > 0
  have hm_exists : ∃ m_a : ℝ, 0 < m_a ∧ m_a ≤ 1 ∧ ∀ v ∈ B, m_a ≤ a v := by
    by_cases hBne : B.Nonempty
    · obtain ⟨v₀, hv₀, hv₀_min⟩ := Finset.exists_min_image B a hBne
      refine ⟨min 1 (a v₀), lt_min zero_lt_one (ha_pos v₀ hv₀), min_le_left _ _, ?_⟩
      intro v hv
      exact (min_le_right _ _).trans (hv₀_min v hv)
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      exact ⟨1, zero_lt_one, le_refl 1, fun v hv => absurd (hBne ▸ hv) (Finset.notMem_empty v)⟩
  obtain ⟨m_a, hm_pos, hm_le1, hm_le_a⟩ := hm_exists
  -- For any t with m_a * t > 2 * (card V + 1) and t ≥ 1, build the diagonal specialization x(t)
  have hspec_exists : ∀ t : ℝ, 1 ≤ t → (2 * (Fintype.card V + 1) : ℝ) ≤ m_a * t →
      ∃ x : V → ℝ,
        (∀ v ∈ B, x v = t ^ 2 * a v) ∧
        (∀ v ∉ B, |x v| ≤ t) ∧
        (∀ C (hC : C ∈ K), |x (mark C hC)| ≤ 1) ∧
        MvPolynomial.eval₂ (Int.castRingHom ℝ) x f = 0 := by
    intro t ht1 ht_big
    let N : ℕ := Fintype.card V
    have hδ_gt : (N : ℝ) < m_a * t := by
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      dsimp [N] at hN0 ⊢
      linarith
    have hgap_ge : (N : ℝ) + 1 ≤ m_a * t - (N : ℝ) := by
      dsimp [N] at ht_big ⊢
      linarith
    -- Base diagonal assignment before adjusting marked vertices
    let baseDiag : V → ℝ := fun v => if v ∈ B then t ^ 2 * a v else t
    -- For each C ∈ K, build H_C on C \ {w_C}, show invertible, and compute x_w = bᵀ H_C⁻¹ b and null vector
    have hcomp_data : ∀ C (hC : C ∈ K),
        ∃ (xw : ℝ) (vK : V → ℝ),
          |xw| ≤ 1 ∧
          vK (mark C hC) = 1 ∧
          (∀ u, u ∉ C → vK u = 0) ∧
          (∀ u ∈ C,
            (if u = mark C hC then xw else baseDiag u) * vK u +
              ∑ y ∈ C.erase u, (if T.Adj u y then (-1 : ℝ) else 0) * vK y = 0) := by
      intro C hC
      let w := mark C hC
      let C' : Finset V := C.erase w
      let H : Matrix { u : V // u ∈ C' } { u : V // u ∈ C' } ℝ :=
        fun u₁ u₂ => if u₁ = u₂ then baseDiag u₁.1 else if T.Adj u₁.1 u₂.1 then -1 else 0
      let b : { u : V // u ∈ C' } → ℝ := fun u => if T.Adj u.1 w then -1 else 0
      have hH_diag : ∀ u : { u : V // u ∈ C' }, m_a * t ≤ H u u := by
        intro u
        simp only [H, ↓reduceIte, baseDiag]
        by_cases huB : u.1 ∈ B
        · rw [if_pos huB]
          have ha_u : m_a ≤ a u.1 := hm_le_a u.1 huB
          have ht_sq : t ≤ t ^ 2 := by nlinarith
          calc m_a * t ≤ a u.1 * t := mul_le_mul_of_nonneg_right ha_u (by linarith)
            _ = t * a u.1 := mul_comm _ _
            _ ≤ t ^ 2 * a u.1 := mul_le_mul_of_nonneg_right ht_sq (by linarith)
        · rw [if_neg huB]
          nlinarith
      have hH_off : ∀ u₁ u₂ : { u : V // u ∈ C' }, u₁ ≠ u₂ → |H u₁ u₂| ≤ 1 := by
        intro u₁ u₂ hne
        simp only [H, if_neg hne]
        split_ifs <;> norm_num
      have hC'_card : Fintype.card { u : V // u ∈ C' } ≤ N := by
        rw [Fintype.card_coe]
        exact Finset.card_le_univ C'
      obtain ⟨hdet_unit, hinv_bd⟩ :=
        diag_dominant_invertible_bound H (m_a * t) N hH_diag hH_off hC'_card hδ_gt
      have hb_bd : ∀ u, |b u| ≤ 1 := by
        intro u; dsimp [b]; split_ifs <;> norm_num
      let y : { u : V // u ∈ C' } → ℝ := H⁻¹ *ᵥ b
      have hHy : H *ᵥ y = b := by
        dsimp [y]
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv H hdet_unit, Matrix.one_mulVec]
      let xw : ℝ := ∑ u : { u : V // u ∈ C' }, b u * y u
      have hxw_bd : |xw| ≤ 1 := by
        calc |xw| ≤ ∑ u : { u : V // u ∈ C' }, |b u * y u| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _u : { u : V // u ∈ C' }, (1 / (m_a * t - (N : ℝ))) := by
              refine Finset.sum_le_sum fun u _ => ?_
              rw [abs_mul]
              calc |b u| * |y u| ≤ 1 * (1 / (m_a * t - (N : ℝ))) :=
                    mul_le_mul (hb_bd u) (hinv_bd b hb_bd u) (abs_nonneg _) (by norm_num)
                _ = 1 / (m_a * t - (N : ℝ)) := one_mul _
          _ = (Fintype.card { u : V // u ∈ C' } : ℝ) * (1 / (m_a * t - (N : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (N : ℝ) / (m_a * t - (N : ℝ)) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hC'_card) (by linarith)
          _ ≤ 1 := by
              rw [div_le_one (by linarith)]
              linarith
      let vK : V → ℝ := fun u =>
        if u = w then 1
        else if h : u ∈ C' then -y ⟨u, h⟩
        else 0
      refine ⟨xw, vK, hxw_bd, by simp [vK, w], ?_, ?_⟩
      · intro u huC
        have huw : u ≠ w := fun h => huC (h ▸ hmark_C C hC)
        have huC' : u ∉ C' := fun h => huC (Finset.mem_of_mem_erase h)
        simp [vK, huw, huC']
      · intro u huC
        by_cases huw : u = w
        · subst huw
          have hww : w = mark C hC := rfl
          have hvKw : vK w = 1 := by simp [vK]
          rw [if_pos hww, hvKw, mul_one]
          have hsum_eq :
              (∑ z ∈ C.erase w, (if T.Adj w z then (-1 : ℝ) else 0) * vK z) =
              -∑ z : { z : V // z ∈ C' }, b z * y z := by
            rw [← Finset.sum_neg_distrib]
            change (∑ z ∈ C', _) = _
            rw [← Finset.sum_coe_sort C']
            refine Finset.sum_congr rfl fun z _ => ?_
            have hzne : z.1 ≠ w := (Finset.mem_erase.mp z.2).1
            simp only [vK, hzne, ↓reduceIte, z.2, ↓reduceDIte, b]
            by_cases hadj : T.Adj z.1 w
            · simp [hadj, hadj.symm]
            · have hadj' : ¬ T.Adj w z.1 := fun h => hadj h.symm
              simp [hadj, hadj']
          rw [hsum_eq]
          change (∑ z : { z : V // z ∈ C' }, b z * y z) + -(∑ z : { z : V // z ∈ C' }, b z * y z) = 0
          ring
        · have huC' : u ∈ C' := Finset.mem_erase.mpr ⟨huw, huC⟩
          have hw_in_erase : w ∈ C.erase u := Finset.mem_erase.mpr ⟨Ne.symm huw, hmark_C C hC⟩
          have hrow := congrFun hHy ⟨u, huC'⟩
          simp only [Matrix.mulVec, dotProduct] at hrow
          have hsplit_er :
              (∑ z ∈ C.erase u, (if T.Adj u z then (-1 : ℝ) else 0) * vK z) =
              (if T.Adj u w then (-1 : ℝ) else 0) * 1 +
                ∑ z ∈ (C.erase u).erase w, (if T.Adj u z then (-1 : ℝ) else 0) * vK z := by
            rw [← Finset.add_sum_erase _ _ hw_in_erase]
            simp [vK]
          rw [if_neg huw, hsplit_er]
          have hvu : vK u = -y ⟨u, huC'⟩ := by simp [vK, huw, huC']
          rw [hvu]
          -- Relate the sum over (C.erase u).erase w to the off-diagonal part of (H *ᵥ y) ⟨u, huC'⟩
          have hsum_H :
              baseDiag u * (-y ⟨u, huC'⟩) +
                ∑ z ∈ (C.erase u).erase w, (if T.Adj u z then (-1 : ℝ) else 0) * vK z =
              -(∑ z : { z : V // z ∈ C' }, H ⟨u, huC'⟩ z * y z) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, huC'⟩ : { z : V // z ∈ C' }))]
            simp only [H, ↓reduceIte, neg_add_rev]
            have htail :
                (∑ z ∈ (C.erase u).erase w, (if T.Adj u z then (-1 : ℝ) else 0) * vK z) =
                -(∑ z ∈ Finset.univ.erase (⟨u, huC'⟩ : { z : V // z ∈ C' }),
                  (if (⟨u, huC'⟩ : { z : V // z ∈ C' }) = z then baseDiag u
                   else if T.Adj u z.1 then -1 else 0) * y z) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_nbij'
                (fun z => if h : z ∈ C' then ⟨z, h⟩ else ⟨u, huC'⟩)
                (fun z => z.1) ?_ ?_ ?_ ?_ ?_
              · intro z hz
                have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
                have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
                have hzC : z ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
                have hzC' : z ∈ C' := Finset.mem_erase.mpr ⟨hzw, hzC⟩
                rw [dif_pos hzC']
                exact Finset.mem_erase.mpr ⟨fun h => hzu (congrArg Subtype.val h), Finset.mem_univ _⟩
              · intro z hz
                have hzu : z.1 ≠ u := fun h => (Finset.mem_erase.mp hz).1 (Subtype.ext h)
                have hzw : z.1 ≠ w := (Finset.mem_erase.mp z.2).1
                have hzC : z.1 ∈ C := Finset.mem_of_mem_erase z.2
                exact Finset.mem_erase.mpr ⟨hzw, Finset.mem_erase.mpr ⟨hzu, hzC⟩⟩
              · intro z hz
                have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
                have hzC : z ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
                have hzC' : z ∈ C' := Finset.mem_erase.mpr ⟨hzw, hzC⟩
                simp [hzC']
              · intro z _
                simp [z.2]
              · intro z hz
                have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
                have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
                have hzC : z ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
                have hzC' : z ∈ C' := Finset.mem_erase.mpr ⟨hzw, hzC⟩
                have hsub_ne : (⟨u, huC'⟩ : { z : V // z ∈ C' }) ≠ ⟨z, hzC'⟩ :=
                  fun h => hzu (congrArg Subtype.val h).symm
                simp only [dif_pos hzC', if_neg hsub_ne, vK, if_neg hzw, dif_pos hzC']
                ring
            rw [htail]
            ring
          have hfinal : baseDiag u * (-y ⟨u, huC'⟩) +
              ((if T.Adj u w then (-1 : ℝ) else 0) * 1 +
                ∑ z ∈ (C.erase u).erase w, (if T.Adj u z then (-1 : ℝ) else 0) * vK z) =
              b ⟨u, huC'⟩ - ∑ z : { z : V // z ∈ C' }, H ⟨u, huC'⟩ z * y z := by
            have hb_eq : b ⟨u, huC'⟩ = if T.Adj u w then (-1 : ℝ) else 0 := rfl
            rw [hb_eq]
            linarith [hsum_H]
          rw [hfinal, hrow, sub_self]
    -- Assemble global specialization x : V → ℝ using disjointness of components in K
    let x : V → ℝ := fun v =>
      if h : ∃ C : Finset V, ∃ hC : C ∈ K, v = mark C hC then
        (hcomp_data h.choose h.choose_spec.choose).choose
      else baseDiag v
    have hx_B : ∀ v ∈ B, x v = t ^ 2 * a v := by
      intro v hvB
      have hnot_mark : ¬ ∃ C : Finset V, ∃ hC : C ∈ K, v = mark C hC := by
        rintro ⟨C, hC, rfl⟩
        exact (Finset.mem_sdiff.mp (hmark_R C hC)).2 hvB
      simp [x, hnot_mark, baseDiag, hvB]
    have hx_mark : ∀ C (hC : C ∈ K), x (mark C hC) = (hcomp_data C hC).choose := by
      intro C hC
      have hex : ∃ C' : Finset V, ∃ hC' : C' ∈ K, mark C hC = mark C' hC' := ⟨C, hC, rfl⟩
      simp only [x, dif_pos hex]
      have hCeq : hex.choose = C := by
        by_contra hne
        have hdisj := hK_disj hex.choose hex.choose_spec.choose C hC hne
        have hm1 : mark C hC ∈ hex.choose :=
          Eq.subst (motive := fun z => z ∈ hex.choose)
            hex.choose_spec.choose_spec.symm (hmark_C hex.choose hex.choose_spec.choose)
        exact Finset.disjoint_left.mp hdisj hm1 (hmark_C C hC)
      have hfun : ∀ (C₁ : Finset V) (h₁ : C₁ ∈ K) (C₂ : Finset V) (h₂ : C₂ ∈ K),
          C₁ = C₂ → (hcomp_data C₁ h₁).choose = (hcomp_data C₂ h₂).choose := by
        rintro C₁ h₁ _ h₂ rfl; rfl
      exact hfun hex.choose hex.choose_spec.choose C hC hCeq
    have hx_notB : ∀ v ∉ B, |x v| ≤ t := by
      intro v hvB
      by_cases hex : ∃ C : Finset V, ∃ hC : C ∈ K, v = mark C hC
      · obtain ⟨C, hC, rfl⟩ := hex
        rw [hx_mark C hC]
        exact ((hcomp_data C hC).choose_spec.choose_spec.1).trans ht1
      · simp only [x, dif_neg hex, baseDiag, if_neg hvB]
        rw [abs_of_nonneg (by linarith)]
    -- Specialized real matrix M_x = L(T, x)
    let Mx : Matrix V V ℝ := fun u v => if u = v then x u else if T.Adj u v then -1 else 0
    -- For each C ∈ K, its component vector vK is killed by every row u ∉ S
    let vOf : { C : Finset V // C ∈ K } → (V → ℝ) := fun C =>
      (hcomp_data C.1 C.2).choose_spec.choose
    have hvOf_ann : ∀ (C : { C : Finset V // C ∈ K }) (u : V), u ∉ S → (Mx *ᵥ vOf C) u = 0 := by
      intro C u huS
      have hspec := (hcomp_data C.1 C.2).choose_spec.choose_spec
      simp only [Matrix.mulVec, dotProduct]
      by_cases huC : u ∈ C.1
      · -- Only terms z ∈ C.1 are nonzero since vOf C vanishes outside C.1
        have hrestrict : (∑ z : V, Mx u z * vOf C z) = ∑ z ∈ C.1, Mx u z * vOf C z := by
          symm
          refine Finset.sum_subset (Finset.subset_univ C.1) ?_
          intro z _ hznot
          have hv0 : vOf C z = 0 := hspec.2.2.1 z hznot
          rw [hv0, mul_zero]
        rw [hrestrict, ← Finset.add_sum_erase _ _ huC]
        have hdiag_u : Mx u u = if u = mark C.1 C.2 then (hcomp_data C.1 C.2).choose else baseDiag u := by
          simp only [Mx, ↓reduceIte]
          by_cases huw : u = mark C.1 C.2
          · rw [if_pos huw, huw, hx_mark C.1 C.2]
          · rw [if_neg huw]
            have hnot_other : ¬ ∃ C' : Finset V, ∃ hC' : C' ∈ K, u = mark C' hC' := by
              rintro ⟨C', hC', hu'⟩
              by_cases hCC' : C' = C.1
              · subst hCC'; exact huw hu'
              · exact Finset.disjoint_left.mp (hK_disj C' hC' C.1 C.2 hCC')
                  (hu'.symm ▸ hmark_C C' hC') huC
            simp [x, hnot_other]
        rw [hdiag_u]
        have hoff_u : ∀ z ∈ C.1.erase u, Mx u z = if T.Adj u z then (-1 : ℝ) else 0 := by
          intro z hz
          have hne : u ≠ z := (Finset.mem_erase.mp hz).1.symm
          simp [Mx, hne]
        rw [Finset.sum_congr rfl fun z hz => by rw [hoff_u z hz]]
        exact hspec.2.2.2 u huC
      · apply Finset.sum_eq_zero
        intro z _
        by_cases hzC : z ∈ C.1
        · have hne : u ≠ z := fun h => huC (h ▸ hzC)
          have hnadj : ¬ T.Adj u z := by
            intro hadj
            have hM := (hK_spec C.1).mp C.2
            exact huC (hM.2.2.2 z hzC u huS hadj.symm)
          simp [Mx, hne, hnadj]
        · have hv0 : vOf C z = 0 := hspec.2.2.1 z hzC
          rw [hv0, mul_zero]
    -- The K.card vectors vOf are linearly independent
    have hvOf_ind : LinearIndependent ℝ vOf := by
      rw [Fintype.linearIndependent_iff]
      intro α hsum C
      have hval := congrFun hsum (mark C.1 C.2)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hval
      rw [Finset.sum_eq_single C] at hval
      · have h1 := (hcomp_data C.1 C.2).choose_spec.choose_spec.2.1
        dsimp only [vOf] at hval
        rw [h1, mul_one] at hval
        exact hval
      · intro C' _ hne
        have hnotC' : mark C.1 C.2 ∉ C'.1 := fun hm =>
          Finset.disjoint_left.mp (hK_disj C.1 C.2 C'.1 C'.2 (fun h => hne (Subtype.ext h.symm)))
            (hmark_C C.1 C.2) hm
        dsimp only [vOf]
        rw [(hcomp_data C'.1 C'.2).choose_spec.choose_spec.2.2.1 _ hnotC', mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ C) hnot
    -- Span W of vOf has dimension K.card; restricting Mx to rows S leaves kernel dim ≥ K.card - S.card
    let W : Submodule ℝ (V → ℝ) := Submodule.span ℝ (Set.range vOf)
    have hW_dim : K.card ≤ Module.finrank ℝ W := by
      let vOfW : { C : Finset V // C ∈ K } → W := fun C =>
        ⟨vOf C, Submodule.subset_span ⟨C, rfl⟩⟩
      have hindW : LinearIndependent ℝ vOfW := by
        rw [Fintype.linearIndependent_iff]
        intro α hsum
        apply Fintype.linearIndependent_iff.mp hvOf_ind α
        have := congrArg Subtype.val hsum
        simpa [vOfW] using this
      have hle := hindW.fintype_card_le_finrank
      simpa [Fintype.card_coe] using hle
    have hW_ann : ∀ w : W, ∀ u, u ∉ S → (Mx *ᵥ w.1) u = 0 := by
      intro ⟨w, hw⟩ u huS
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨C, rfl⟩; exact hvOf_ann C u huS
      · simp
      · intro x₁ x₂ _ _ h1 h2; simp [Matrix.mulVec_add, h1, h2]
      · intro r x₁ _ h1; simp [Matrix.mulVec_smul, h1]
    let φ : W →ₗ[ℝ] ({ s : V // s ∈ S } → ℝ) :=
      { toFun := fun w s => (Mx *ᵥ w.1) s.1
        map_add' := fun w₁ w₂ => by ext s; simp [Matrix.mulVec_add]
        map_smul' := fun r w => by ext s; simp [Matrix.mulVec_smul] }
    have hφ_rn := LinearMap.finrank_range_add_finrank_ker φ
    have hφ_range : Module.finrank ℝ (LinearMap.range φ) ≤ S.card := by
      have hle := (LinearMap.range φ).finrank_le
      simpa [Module.finrank_pi, Fintype.card_coe] using hle
    have hker_sub : Module.finrank ℝ (LinearMap.ker φ) ≤
        Module.finrank ℝ (LinearMap.ker Mx.mulVecLin) := by
      let inc : LinearMap.ker φ →ₗ[ℝ] LinearMap.ker Mx.mulVecLin :=
        { toFun := fun ⟨w, hw⟩ => ⟨w.1, by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
            ext u
            by_cases huS : u ∈ S
            · exact congrFun (LinearMap.mem_ker.mp hw) ⟨u, huS⟩
            · exact hW_ann w u huS⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective inc := by
        intro a b hab
        have hval : a.1.1 = b.1.1 := congrArg (fun x : LinearMap.ker Mx.mulVecLin => x.1) hab
        exact Subtype.ext (Subtype.ext hval)
      exact inc.finrank_le_finrank_of_injective hinj
    have hker_gt : Fintype.card V < j + Module.finrank ℝ (LinearMap.ker Mx.mulVecLin) := by
      omega
    -- Therefore every j × j minor of Mx vanishes, so eval₂Hom x kills criticalIdeal T j
    let ev : MvPolynomial V ℤ →+* ℝ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x
    have hev_L : (genLaplacian T).map ev = Mx := by
      ext u v
      simp only [Matrix.map_apply, genLaplacian, Mx, ev]
      by_cases huv : u = v
      · simp [huv]
      · by_cases hadj : T.Adj u v
        · simp [huv, hadj]
        · simp [huv, hadj]
    have hkill : ∀ p ∈ criticalIdeal T j, ev p = 0 := by
      intro p hp
      have hle : criticalIdeal T j ≤ RingHom.ker ev := by
        rw [criticalIdeal, Ideal.span_le]
        rintro q ⟨r, c, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.map_det, RingHom.mapMatrix_apply,
          ← Matrix.submatrix_map, hev_L]
        exact submatrix_det_eq_zero_of_finrank_ker Mx j hker_gt r c
      exact RingHom.mem_ker.mp (hle hp)
    exact ⟨x, hx_B, hx_notB, fun C hC => (hx_mark C hC).symm ▸ (hcomp_data C hC).choose_spec.choose_spec.1,
      hkill f hf⟩
  -- Now take t → ∞ via Archimedean bound on |0 - eval₂ a g| ≤ C_err / t
  by_contra hne
  let ε : ℝ := |MvPolynomial.eval₂ (Int.castRingHom ℝ) a g|
  have hε_pos : 0 < ε := abs_pos.mpr hne
  let bad : Finset (V →₀ ℕ) :=
    f.support.filter (fun α => ¬ ((α.sum fun _ e => e) = d ∧ α.support ⊆ B))
  let C_err : ℝ := ∑ α ∈ bad, |(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, (a v) ^ α v
  have hCerr_nonneg : 0 ≤ C_err := by
    apply Finset.sum_nonneg
    intro α _
    apply mul_nonneg (abs_nonneg _)
    apply Finset.prod_nonneg
    intro v hv
    exact pow_nonneg (le_of_lt (ha_pos v (Finset.mem_inter.mp hv).2)) _
  obtain ⟨M_nat, hM_gt⟩ := exists_nat_gt (max (max 1 ((2 * (Fintype.card V + 1) : ℝ) / m_a)) (C_err / ε))
  let t : ℝ := (M_nat : ℝ)
  have ht1 : 1 ≤ t := le_of_lt ((le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hM_gt))
  have ht_pos : 0 < t := by linarith
  have ht_big : (2 * (Fintype.card V + 1) : ℝ) ≤ m_a * t := by
    have h1 : (2 * (Fintype.card V + 1) : ℝ) / m_a < t :=
      (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hM_gt)
    exact le_of_lt ((div_lt_iff₀' hm_pos).mp h1)
  have ht_err : C_err / ε < t := (le_max_right _ _).trans_lt hM_gt
  obtain ⟨x, hx_B, hx_notB, _, hf0⟩ := hspec_exists t ht1 ht_big
  -- Split eval₂ x f into good (B-supported degree d) and bad terms, then divide by t^(2*d)
  let good : Finset (V →₀ ℕ) :=
    f.support.filter (fun α => (α.sum fun _ e => e) = d ∧ α.support ⊆ B)
  have hgood_eval :
      (∑ α ∈ good, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v) =
      t ^ (2 * d) * MvPolynomial.eval₂ (Int.castRingHom ℝ) a g := by
    dsimp [g]
    rw [MvPolynomial.eval₂_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    obtain ⟨_, hdeg, hsubB⟩ := Finset.mem_filter.mp hα
    rw [MvPolynomial.eval₂_monomial, Int.coe_castRingHom, Finsupp.prod]
    have hprod_x :
        (∏ v ∈ α.support, x v ^ α v) = t ^ (2 * d) * ∏ v ∈ α.support, a v ^ α v := by
      have hterm : ∀ v ∈ α.support, x v ^ α v = t ^ (2 * α v) * a v ^ α v := by
        intro v hv
        rw [hx_B v (hsubB hv), mul_pow, ← pow_mul]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 1
      have hsum2 : ∑ v ∈ α.support, 2 * α v = 2 * d := by
        rw [← Finset.mul_sum]
        have : ∑ v ∈ α.support, α v = α.sum (fun _ e => e) := rfl
        rw [this, hdeg]
      rw [hsum2]
    rw [hprod_x]; ring
  have hbad_bound :
      |∑ α ∈ bad, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v| ≤ t ^ (2 * d) * (C_err / t) := by
    have hterm_bd : ∀ α ∈ bad,
        |(f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v| ≤
        t ^ (2 * d) * (|(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, (a v) ^ α v) / t := by
      intro α hα
      have hα_supp : α ∈ f.support := (Finset.mem_filter.mp hα).1
      have hα_notgood : ¬ ((α.sum fun _ e => e) = d ∧ α.support ⊆ B) := (Finset.mem_filter.mp hα).2
      have hdeg_le : (α.sum fun _ e => e) ≤ d := hd α hα_supp
      let degB : ℕ := ∑ v ∈ α.support ∩ B, α v
      let degR : ℕ := ∑ v ∈ α.support \ B, α v
      have hdeg_split : degB + degR = α.sum (fun _ e => e) := by
        dsimp [degB, degR]
        change (∑ v ∈ α.support ∩ B, α v) + (∑ v ∈ α.support \ B, α v) = ∑ v ∈ α.support, α v
        exact Finset.sum_inter_add_sum_sdiff α.support B _
      have hexp_lt : 2 * degB + degR + 1 ≤ 2 * d := by
        by_cases hdeg_eq : (α.sum fun _ e => e) = d
        · have hnotB : ¬ α.support ⊆ B := fun hsub => hα_notgood ⟨hdeg_eq, hsub⟩
          obtain ⟨v₀, hv₀_s, hv₀_notB⟩ := Finset.not_subset.mp hnotB
          have hv₀_pos : 1 ≤ α v₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv₀_s)
          have hdegR_pos : 1 ≤ degR := by
            have hv₀_diff : v₀ ∈ α.support \ B := Finset.mem_sdiff.mpr ⟨hv₀_s, hv₀_notB⟩
            have hle : α v₀ ≤ degR := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv₀_diff
            omega
          omega
        · omega
      rw [abs_mul, Finset.abs_prod]
      have hprod_split :
          (∏ v ∈ α.support, |x v ^ α v|) =
          (∏ v ∈ α.support ∩ B, |x v ^ α v|) * (∏ v ∈ α.support \ B, |x v ^ α v|) := by
        exact (Finset.prod_inter_mul_prod_sdiff α.support B _).symm
      rw [hprod_split]
      have hprodB :
          (∏ v ∈ α.support ∩ B, |x v ^ α v|) =
          t ^ (2 * degB) * ∏ v ∈ α.support ∩ B, (a v) ^ α v := by
        have h1 : ∀ v ∈ α.support ∩ B, |x v ^ α v| = t ^ (2 * α v) * (a v) ^ α v := by
          intro v hv
          have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
          have hav : 0 < a v := ha_pos v hvB
          rw [hx_B v hvB, mul_pow, ← pow_mul, abs_of_nonneg (by positivity)]
        rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 1
        dsimp [degB]
        rw [← Finset.mul_sum]
      have hprodR : (∏ v ∈ α.support \ B, |x v ^ α v|) ≤ t ^ degR := by
        calc (∏ v ∈ α.support \ B, |x v ^ α v|)
            ≤ ∏ v ∈ α.support \ B, t ^ α v := by
              refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun v hv => ?_
              rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (hx_notB v (Finset.mem_sdiff.mp hv).2) _
          _ = t ^ degR := Finset.prod_pow_eq_pow_sum _ _ _
      have hpow_le : t ^ (2 * degB) * t ^ degR ≤ t ^ (2 * d) / t := by
        rw [← pow_add, le_div_iff₀ ht_pos, ← pow_succ]
        exact pow_le_pow_right₀ ht1 hexp_lt
      rw [hprodB]
      have hnonneg_a : 0 ≤ |(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, (a v) ^ α v :=
        mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun v hv =>
          pow_nonneg (le_of_lt (ha_pos v (Finset.mem_inter.mp hv).2)) _)
      calc |(f.coeff α : ℝ)| * (t ^ (2 * degB) * (∏ v ∈ α.support ∩ B, a v ^ α v) *
              ∏ v ∈ α.support \ B, |x v ^ α v|)
          ≤ |(f.coeff α : ℝ)| * (t ^ (2 * degB) * (∏ v ∈ α.support ∩ B, a v ^ α v) * t ^ degR) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine mul_le_mul_of_nonneg_left hprodR ?_
            exact mul_nonneg (by positivity) (Finset.prod_nonneg fun v hv =>
              pow_nonneg (le_of_lt (ha_pos v (Finset.mem_inter.mp hv).2)) _)
        _ = (|(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, a v ^ α v) * (t ^ (2 * degB) * t ^ degR) := by
            ring
        _ ≤ (|(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, a v ^ α v) * (t ^ (2 * d) / t) := by
            exact mul_le_mul_of_nonneg_left hpow_le hnonneg_a
        _ = t ^ (2 * d) * (|(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, a v ^ α v) / t := by ring
    calc |∑ α ∈ bad, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v|
        ≤ ∑ α ∈ bad, |(f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ α ∈ bad, t ^ (2 * d) * (|(f.coeff α : ℝ)| * ∏ v ∈ α.support ∩ B, (a v) ^ α v) / t :=
          Finset.sum_le_sum hterm_bd
      _ = t ^ (2 * d) * (C_err / t) := by
          dsimp [C_err]
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
  have hsum_split :
      (∑ α ∈ good, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v) +
      (∑ α ∈ bad, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v) = 0 := by
    have h1 := Finset.sum_filter_add_sum_filter_not f.support
      (fun α => (α.sum fun _ e => e) = d ∧ α.support ⊆ B)
      (fun α => (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v)
    rw [MvPolynomial.eval₂_eq] at hf0
    simp only [Int.coe_castRingHom, Finsupp.prod] at hf0
    exact h1.trans hf0
  have hneg_eq :
      t ^ (2 * d) * MvPolynomial.eval₂ (Int.castRingHom ℝ) a g =
      -(∑ α ∈ bad, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v) := by
    linarith [hgood_eval, hsum_split]
  have habs_eq : t ^ (2 * d) * ε ≤ t ^ (2 * d) * (C_err / t) := by
    have hpow_pos : 0 ≤ t ^ (2 * d) := by positivity
    calc t ^ (2 * d) * ε
        = |t ^ (2 * d) * MvPolynomial.eval₂ (Int.castRingHom ℝ) a g| := by
          rw [abs_mul, abs_of_nonneg hpow_pos]
      _ = |∑ α ∈ bad, (f.coeff α : ℝ) * ∏ v ∈ α.support, x v ^ α v| := by
          rw [hneg_eq, abs_neg]
      _ ≤ t ^ (2 * d) * (C_err / t) := hbad_bound
  have hε_le : ε ≤ C_err / t := le_of_mul_le_mul_left habs_eq (by positivity)
  have hCerr_lt : C_err / t < ε := by
    rw [div_lt_iff₀ ht_pos]
    have h1 := (div_lt_iff₀ hε_pos).mp ht_err
    rwa [mul_comm] at h1
  linarith

/-- C6 (Top-degree monomial divisibility via low-rank diagonal specialization): For every finite
tree `T`, `1 ≤ j ≤ |V|`, every `f ∈ I_j(T, X)`, and every monomial `α ∈ supp(f)` of maximum
total degree, some inclusion-minimal feasible loop set `F` satisfies `x_F ∣ x^α`. -/
theorem topDegree_mem_contains_feasible
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V)
    (f : MvPolynomial V ℤ) (hf : f ∈ criticalIdeal T j)
    (α : V →₀ ℕ) (hα : α ∈ f.support)
    (hmax : ∀ β ∈ f.support, (β.sum fun _ e => e) ≤ (α.sum fun _ e => e)) :
    ∃ F : Finset V, IsMinimalFeasibleLoopSet T j F ∧ indicatorMonomial F ≤ α := by
  classical
  have hex_feas : ∃ F₀ : Finset V, F₀ ⊆ α.support ∧ IsFeasibleLoopSet T j F₀ := by
    by_contra hnoF
    have hg0 := top_B_part_eq_zero_of_no_feasible T hT j hj1 hjn α.support hnoF f hf
      (α.sum fun _ e => e) hmax
    have hcoeff0 := congrArg (fun p : MvPolynomial V ℤ => p.coeff α) hg0
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff0
    · rw [MvPolynomial.coeff_monomial, if_pos rfl] at hcoeff0
      exact MvPolynomial.mem_support_iff.mp hα (by simpa using hcoeff0)
    · intro β _ hne
      rw [MvPolynomial.coeff_monomial, if_neg hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hα, rfl, Finset.Subset.refl _⟩) hnot
  -- Descend to an inclusion-minimal feasible subset F ⊆ F₀ ⊆ α.support
  obtain ⟨F₀, hF₀_sub, hF₀_feas⟩ := hex_feas
  have hmin : ∀ (k : ℕ) (F : Finset V), F.card ≤ k → F ⊆ α.support → IsFeasibleLoopSet T j F →
      ∃ F_min : Finset V, IsMinimalFeasibleLoopSet T j F_min ∧ F_min ⊆ α.support := by
    intro k
    induction k with
    | zero =>
      intro F hFcard hFsub hFfeas
      have hF0 : F = ∅ := Finset.card_eq_zero.mp (by omega)
      refine ⟨F, ⟨hFfeas, ?_⟩, hFsub⟩
      intro F' _ hss
      rw [hF0] at hss
      exact Finset.not_ssubset_empty F' hss
    | succ k ihk =>
      intro F hFcard hFsub hFfeas
      by_cases hminF : ∀ F' : Finset V, IsFeasibleLoopSet T j F' → ¬ (F' ⊂ F)
      · exact ⟨F, ⟨hFfeas, hminF⟩, hFsub⟩
      · push_neg at hminF
        obtain ⟨F', hF'feas, hF'ss⟩ := hminF
        have hlt : F'.card < F.card := Finset.card_lt_card hF'ss
        exact ihk F' (by omega) (hF'ss.1.trans hFsub) hF'feas
  obtain ⟨F, hF_min, hF_sub⟩ := hmin F₀.card F₀ (le_refl _) hF₀_sub hF₀_feas
  refine ⟨F, hF_min, ?_⟩
  intro v
  unfold indicatorMonomial
  rw [Finsupp.finsetSum_apply]
  by_cases hv : v ∈ F
  · have hv_supp : v ∈ α.support := hF_sub hv
    have hv_pos : 1 ≤ α v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv_supp)
    rw [Finset.sum_eq_single v]
    · simpa [Finsupp.single_apply] using hv_pos
    · intro u _ hne; simp [Finsupp.single_apply, hne]
    · intro hnot; exact absurd hv hnot
  · have hzero : (∑ u ∈ F, Finsupp.single u 1 v) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have hne : u ≠ v := fun h => hv (h ▸ hu)
      simp [Finsupp.single_apply, hne]
    rw [hzero]
    exact Nat.zero_le _

end DiagonalSpecialization

end CorralesValenciaConj411
