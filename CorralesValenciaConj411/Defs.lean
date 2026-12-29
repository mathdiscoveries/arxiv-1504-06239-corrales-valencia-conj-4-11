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
# Core Definitions (`CorralesValenciaConj411.Defs`)

Pure-kernel definitions matching `Challenge.lean` verbatim for the proof of Conjecture 4.11 of
Hugo Corrales and Carlos E. Valencia (`arXiv:1504.06239v2`) and the reduced universal Gröbner
basis theorem for critical ideals of finite trees over `ℤ[X]`.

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

end CorralesValenciaConj411
