/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex

/-!
# Palomar Challenge: Reduced Universal Gröbner Bases of Critical Ideals of Trees (`arXiv:1504.06239v2`)

Statement-first pure-kernel Lean 4 (`v4.35.0` + Mathlib) specification for the proof of
Conjecture 4.11 of Hugo Corrales and Carlos E. Valencia (*Critical ideals of trees*,
`arXiv:1504.06239v2`, Definition 2.8, Section 3, Lemma 3.2, Theorem 3.7 [previewed as
Theorem 3.6 in the introduction], and Conjecture 4.11) and the
equivalent all-orders formulation that the inclusion-minimal `2`-matching determinants form a
reduced universal Gröbner basis of every `j`-critical ideal `I_j(T, X) ⊆ ℤ[X]` of a finite tree `T`
for every monomial order.

All definitions are verbatim copies of `CorralesValenciaConj411/Defs.lean`. The eight compared
theorems below intentionally hold Palomar Comparator `sorry` placeholders; `Solution.lean` and
`CorralesValenciaConj411` prove all eight unconditionally with zero `sorry`, zero `native_decide`,
and standard Lean 4 axioms `{propext, Classical.choice, Quot.sound}` only.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CorralesValenciaConj411

/-- The generalized Laplacian matrix `L(T, X) = diag(x_v) - A(T)` over `ℤ[x_v : v ∈ V]`. -/
noncomputable def genLaplacian {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : Matrix V V (MvPolynomial V ℤ) :=
  fun u v => if u = v then MvPolynomial.X u else if T.Adj u v then -1 else 0

/-- The set of all `j × j` minors of a matrix `M` over `ℤ[X]`, indexed by pairs of injections
`r, c : Fin j ↪ V`. Reordering rows or columns changes a minor only by `±1`, leaving the
generated ideal unchanged. -/
noncomputable def matrixMinors {V : Type} (M : Matrix V V (MvPolynomial V ℤ)) (j : ℕ) :
    Set (MvPolynomial V ℤ) :=
  { p | ∃ (r c : Fin j ↪ V), p = (M.submatrix r c).det }

/-- The `j`-critical ideal `I_j(T, X) = ⟨j-minors of L(T, X)⟩ ⊆ ℤ[X]`. -/
noncomputable def criticalIdeal {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (j : ℕ) : Ideal (MvPolynomial V ℤ) :=
  Ideal.span (matrixMinors (genLaplacian T) j)

/-- A size-`j` `2`-matching of the looped tree `T^ℓ` (Corrales and Valencia, Definition 2.1),
represented by its set `E` of non-loop edges of `T` and its set `F` of vertices carrying loops.
Every vertex has degree at most `2`, counting each loop twice, and `|E| + |F| = j`. -/
def IsTwoMatching {V : Type} [DecidableEq V]
    (T : SimpleGraph V) (j : ℕ) (E : Finset (Sym2 V)) (F : Finset V) : Prop :=
  (∀ e ∈ E, e ∈ T.edgeSet) ∧
  E.card + F.card = j ∧
  ∀ v : V, (E.filter (fun e => v ∈ e)).card + (if v ∈ F then 2 else 0) ≤ 2

/-- `F` is a feasible loop set of size `j` if some size-`j` `2`-matching of `T^ℓ` has loop set `F`. -/
def IsFeasibleLoopSet {V : Type} [DecidableEq V]
    (T : SimpleGraph V) (j : ℕ) (F : Finset V) : Prop :=
  ∃ E : Finset (Sym2 V), IsTwoMatching T j E F

/-- `F` is an inclusion-minimal feasible loop set of size `j` (Definition 2.8 of `arXiv:1504.06239v2`):
no size-`j` `2`-matching of `T^ℓ` has a strictly smaller loop set `F' ⊂ F`. -/
def IsMinimalFeasibleLoopSet {V : Type} [DecidableEq V]
    (T : SimpleGraph V) (j : ℕ) (F : Finset V) : Prop :=
  IsFeasibleLoopSet T j F ∧ ∀ F' : Finset V, IsFeasibleLoopSet T j F' → ¬ (F' ⊂ F)

/-- The principal minor `D_F = det L(T, X)[F, F]`, equal to `1` when `F = ∅`. -/
noncomputable def principalMinor {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (F : Finset V) : MvPolynomial V ℤ :=
  ((genLaplacian T).submatrix (Subtype.val : { v : V // v ∈ F } → V) Subtype.val).det

/-- The squarefree exponent vector corresponding to the monomial `x_F = ∏_{v ∈ F} x_v`. -/
noncomputable def indicatorMonomial {V : Type} (F : Finset V) : V →₀ ℕ :=
  F.sum (fun v => Finsupp.single v 1)

/-- The deduplicated candidate basis `B_j = { D_F | F inclusion-minimal feasible for size j }`. -/
noncomputable def candidateBasis {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (j : ℕ) : Set (MvPolynomial V ℤ) :=
  { p | ∃ F : Finset V, IsMinimalFeasibleLoopSet T j F ∧ p = principalMinor T F }

/-- A nonempty simple path in `T` (singletons `[v]` included). -/
def IsSimplePath {V : Type} (T : SimpleGraph V) (p : List V) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ List.IsChain T.Adj p

/-- `P` is a set of pairwise vertex-disjoint simple paths in `T` covering `R`
(paths may use vertices outside `R`, and singletons count). -/
def IsPathCover {V : Type} (T : SimpleGraph V) (R : Finset V) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, IsSimplePath T p) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ v : V, v ∈ p → v ∉ q) ∧
  (∀ v ∈ R, ∃ p ∈ P, v ∈ p)

/-- `C` is a connected component of `T - S` that intersects `R`. -/
def IsComponentMeeting {V : Type} (T : SimpleGraph V) (S R C : Finset V) : Prop :=
  (∃ v ∈ C, v ∈ R) ∧
  (∀ v ∈ C, v ∉ S) ∧
  (∀ u ∈ C, ∀ v ∈ C, ∃ w : T.Walk u v, ∀ x ∈ w.support, x ∉ S) ∧
  (∀ u ∈ C, ∀ v : V, v ∉ S → T.Adj u v → v ∈ C)

/-- `K` holds exactly the finite components of `T - S` meeting `R`: all of them if `V` is finite. -/
def IsComponentsMeetingSet {V : Type} (T : SimpleGraph V) (S R : Finset V)
    (K : Finset (Finset V)) : Prop :=
  ∀ C : Finset V, C ∈ K ↔ IsComponentMeeting T S R C

/-- The leading term ideal `Lt_m(S) = ⟨lt_m(f) | f ∈ S⟩ ⊆ ℤ[X]` with respect to `m`. -/
noncomputable def leadingTermIdeal {V : Type} (m : MonomialOrder V)
    (S : Set (MvPolynomial V ℤ)) : Ideal (MvPolynomial V ℤ) :=
  Ideal.span (m.leadingTerm '' S)

/-- `B` is a Gröbner basis of `I ⊆ ℤ[X]` with respect to monomial order `m`
(Corrales and Valencia, Section 4 over the PID `ℤ`): `B` is finite, consists of nonzero
elements of `I`, and satisfies `Lt_m(B) = Lt_m(I)`. -/
def IsGrobnerBasis {V : Type} (m : MonomialOrder V)
    (I : Ideal (MvPolynomial V ℤ)) (B : Set (MvPolynomial V ℤ)) : Prop :=
  B.Finite ∧
  (∀ b ∈ B, b ≠ 0) ∧
  B ⊆ (I : Set (MvPolynomial V ℤ)) ∧
  leadingTermIdeal m B = leadingTermIdeal m (I : Set (MvPolynomial V ℤ))

/-- `B` is a reduced Gröbner basis of `I ⊆ ℤ[X]` with respect to `m`: it is a Gröbner basis,
every `b ∈ B` is monic (`lc_m(b) = 1`), and no nonzero term of `b₁ ∈ B` is divisible by
`lp_m(b₂)` for any `b₂ ∈ B` with `b₂ ≠ b₁`. -/
def IsReducedGrobnerBasis {V : Type} (m : MonomialOrder V)
    (I : Ideal (MvPolynomial V ℤ)) (B : Set (MvPolynomial V ℤ)) : Prop :=
  IsGrobnerBasis m I B ∧
  (∀ b ∈ B, m.leadingCoeff b = 1) ∧
  (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → ∀ c ∈ b₁.support, ¬ (m.degree b₂ ≤ c))

/-- C1 (Lemma 3.2 flow identity): For any finite tree `T` and any size-`j` `2`-matching `(E, F)`
of `T^ℓ`, orienting the non-loop paths produces a `j × j` minor of `L(T, X)` equal to `±D_F`. -/
theorem twoMatching_minor_eq_pm_principalMinor
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (E : Finset (Sym2 V)) (F : Finset V) (hM : IsTwoMatching T j E F) :
    ∃ (r c : Fin j ↪ V),
      ((genLaplacian T).submatrix r c).det = principalMinor T F ∨
      ((genLaplacian T).submatrix r c).det = -principalMinor T F := by
  sorry

/-- C2 (Candidate minors in `I_j`): For any finite tree `T` and any feasible loop set `F`
of size `j`, the principal minor `D_F = det L(T, X)[F, F]` belongs to `I_j(T, X)`. -/
theorem principalMinor_mem_criticalIdeal
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (F : Finset V) (hF : IsFeasibleLoopSet T j F) :
    principalMinor T F ∈ criticalIdeal T j := by
  sorry

/-- C3 (Universal monic leading term): For every simple graph `T`, every finite vertex subset `F`,
and every monomial order `m`, `D_F` has leading monomial `x_F`, leading coefficient `1`, and every
monomial in its support divides `x_F`. -/
theorem principalMinor_leadingTerm_universal
    {V : Type} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (F : Finset V) (m : MonomialOrder V) :
    m.degree (principalMinor T F) = indicatorMonomial F ∧
    m.leadingCoeff (principalMinor T F) = 1 ∧
    ∀ c ∈ (principalMinor T F).support, c ≤ indicatorMonomial F := by
  sorry

/-- C4 (Feasible loop sets vs. path covers): For a finite tree `T`, `j ≤ |V|`, and `B ⊆ V`,
`B` contains a feasible loop set of size `j` iff `V \ B` can be covered by `r` vertex-disjoint
paths of `T` with `r + j ≤ |V|` (equivalently `p(V \ B) ≤ |V| - j`). -/
theorem feasibleLoopSet_iff_pathCover
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (j : ℕ) (hjn : j ≤ Fintype.card V) (B : Finset V) :
    (∃ F : Finset V, F ⊆ B ∧ IsFeasibleLoopSet T j F) ↔
    ∃ P : Finset (List V), IsPathCover T (Finset.univ \ B) P ∧ P.card + j ≤ Fintype.card V := by
  sorry

/-- C5 (Tree path-cover min-max identity): For every finite tree `T` and every `R ⊆ V`,
`c_R(T - S) ≤ |P| + |S|` for every path cover `P` of `R` and every separator `S ⊆ V`,
and equality `c_R(T - S) = |P| + |S|` is achieved by some pair `(P, S)`. -/
theorem pathCover_minmax
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (R : Finset V) :
    (∀ (P : Finset (List V)) (S : Finset V) (K : Finset (Finset V)),
      IsPathCover T R P → IsComponentsMeetingSet T S R K → K.card ≤ P.card + S.card) ∧
    (∃ (P : Finset (List V)) (S : Finset V) (K : Finset (Finset V)),
      IsPathCover T R P ∧ IsComponentsMeetingSet T S R K ∧ K.card = P.card + S.card) := by
  sorry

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
  sorry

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
  sorry

/-- C8 (Conjecture 4.11 of Corrales and Valencia, `arXiv:1504.06239v2`): For every finite tree `T`
on linearly ordered vertices `V` and every `1 ≤ j ≤ |V|`, the deduplicated minimal `2`-matching
determinants `B_j` form a reduced Gröbner basis of `I_j(T, X)` over `ℤ[X]` in degree
lexicographic order (`MonomialOrder.degLex`). -/
theorem corrales_valencia_conj_4_11
    {V : Type} [Fintype V] [LinearOrder V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ Fintype.card V) :
    IsReducedGrobnerBasis (MonomialOrder.degLex (σ := V))
      (criticalIdeal T j) (candidateBasis T j) := by
  sorry

end CorralesValenciaConj411
