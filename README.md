# Proof of Corrales-Valencia Conjecture 4.11 on Critical Ideals of Trees (arXiv:1504.06239)

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`, zero umbrella imports, zero `sorry` outside `Challenge.lean`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) formalization proving Conjecture 4.11 of H. Corrales and C. E. Valencia (*Critical ideals of trees*, `arXiv:1504.06239v2`, Definition 2.8, Theorem 3.7 [previewed as Theorem 3.6 in the introduction], and Conjecture 4.11) simultaneously for every monomial order: the minimal `2`-matching determinants form a **reduced universal Gröbner basis** of every `j`-critical ideal `I_j(T, X) ⊆ ℤ[X]` of a finite tree `T`. Because each determinant has the same leading monomial in every order, this form is equivalent to the degree lexicographic statement.

## Result Summary

Let `T` be a finite tree on `n ≥ 1` vertices `V` with generalized Laplacian `L(T, X) = diag(x_v) - A(T)` over `ℤ[x_v : v ∈ V]`, and for `1 ≤ j ≤ n` let `I_j(T, X) = ⟨j-minors of L(T, X)⟩ ⊆ ℤ[X]` be its `j`-critical ideal. Let `T^ℓ` be obtained by adding a single loop at each vertex (counted twice toward degree), let `F ⊆ V` be an inclusion-minimal feasible loop set of a size-`j` `2`-matching of `T^ℓ`, write `D_F = det L(T, X)[F, F]` (with `D_∅ = 1`), and set `B_j = { D_F | F inclusion-minimal feasible for size j }`.

All 8 compared declarations (grouped editorially as 5 main statements, items 4 to 8, and 3 supporting statements, items 1 to 3) in `Challenge.lean` / `Solution.lean` / `comparator.json` are proved unconditionally across `CorralesValenciaConj411/{Minors,PathCover,Specialization,GroebnerBasis}.lean`:
1. `twoMatching_minor_eq_pm_principalMinor`: existence of a `j × j` minor of `L(T, X)` equal to `+D_F` or `-D_F` for every size-`j` `2`-matching `(E, F)` of `T^ℓ` (proved via path orientation and tree edge-cut flows)
2. `principalMinor_mem_criticalIdeal`: `D_F ∈ I_j(T, X)` for every feasible loop set `F`
3. `principalMinor_leadingTerm_universal`: universal monic leading monomial `x_F` and monomial-divisor property (`c ≤ x_F` for all `c ∈ supp(D_F)`) of `D_F` for every finite subset `F` and every monomial order
4. `feasibleLoopSet_iff_pathCover`: `B` contains a size-`j` feasible loop set if and only if `V \ B` admits a cover by `r` vertex-disjoint simple paths with `r + j ≤ |V|`
5. `pathCover_minmax`: tree path-covering min-max identity `p(R) = max_{S ⊆ V} [c_R(T - S) - |S|]`
6. `topDegree_mem_contains_feasible`: low-rank diagonal specialization proof that every maximum-degree monomial of any `f ∈ I_j(T, X)` is divisible by `x_F` for some minimal feasible `F`
7. `candidateBasis_isReducedUniversalGrobnerBasis`: `B_j` generates `I_j(T, X)` (Theorem 3.7, previewed as Theorem 3.6 in the introduction) and is a reduced universal Gröbner basis of `I_j(T, X)` over `ℤ[X]` for every monomial order `m`
8. `corrales_valencia_conj_4_11`: Conjecture 4.11 of Corrales and Valencia (`arXiv:1504.06239v2`) in degree lexicographic order (`MonomialOrder.degLex`)

The checksum-linked statement-fidelity record `CorralesValenciaConj411/fidelity.json` uses the same grouping: it marks C1–C3 (items 1 to 3) as supporting and C4–C8 (items 4 to 8) as main. The grouping does not affect any kernel or comparison check.

## Package Layout

- `Challenge.lean`: standalone statement-first specification declaring all 16 definitions and 8 compared theorem statements (intentional Palomar Comparator `sorry` placeholders).
- `CorralesValenciaConj411/Defs.lean`: core definitions matching `Challenge.lean` verbatim.
- `CorralesValenciaConj411/Minors.lean`: proofs of `principalMinor_leadingTerm_universal`, `twoMatching_minor_eq_pm_principalMinor`, and `principalMinor_mem_criticalIdeal`.
- `CorralesValenciaConj411/PathCover.lean`: proofs of `feasibleLoopSet_iff_pathCover` and `pathCover_minmax`.
- `CorralesValenciaConj411/Specialization.lean`: proof of `topDegree_mem_contains_feasible`.
- `CorralesValenciaConj411/GroebnerBasis.lean`: proofs of `candidateBasis_isReducedUniversalGrobnerBasis` and `corrales_valencia_conj_4_11`.
- `CorralesValenciaConj411/Sanity.lean`: standalone affirmative and negative tests covering all 16 definitions plus 8 canonical hypothesis-satisfiability witnesses covering all 8 compared theorems.
- `CorralesValenciaConj411/Verify.lean`: `#print axioms` audit over all 8 compared theorems in `CorralesValenciaConj411`.
- `Solution.lean` and `comparator.json`: Palomar Comparator entrypoint and comparison manifest.

## Building and Checking

From this folder, the following command builds the library, runs the tests and witnesses in `Sanity.lean`, and prints the axioms used by each compared theorem through `Verify.lean`:

```
lake build CorralesValenciaConj411 CorralesValenciaConj411.Verify CorralesValenciaConj411.Sanity
```

## Prior Work and References

- H. Corrales and C. E. Valencia, *Critical ideals of trees*, `arXiv:1504.06239v2` (submitted 2015-04-23, revised 2017-06-12, `Zbl arXiv:1504.06239`; source TeX and PDF read in full text; Definition 2.8, Theorem 3.7 [previewed as Theorem 3.6 in the introduction], and Conjecture 4.11 formalized here; Theorem 4.8 is the `j = n - 1` special case of Conjecture 4.11).
- H. Corrales and C. E. Valencia, *On the critical ideals of graphs*, *Linear Algebra and its Applications* **439**(12):3870–3892 (2013), `doi:10.1016/j.laa.2013.10.011`, `arxiv:1205.3105` (open-access preprint `arXiv:1205.3105v3` read in full text; introduces critical ideals of graphs, gives reduced Gröbner bases for complete graphs and for the ideals I_{n-1} of cycles, and shows that the path P_n has algebraic co-rank n - 1).
- W. W. Adams and P. Loustaunau, *An Introduction to Gröbner Bases*, Graduate Studies in Mathematics, Vol. 3, American Mathematical Society, Providence, RI (1994), `doi:10.1090/gsm/003`, `Zbl 0803.13015` (metadata verified; book not read in full).
- C. A. Alfaro and J. C.-H. Lin, *Critical ideals, minimum rank and zero forcing number*, *Appl. Math. Comput.* **358**:305–313 (2019), `doi:10.1016/j.amc.2019.04.043`, `arXiv:1710.03386v1` (read in full text; recalls M(T) = P(T) = Δ(T) for trees, relates them to algebraic co-rank (Theorem 12, p. 8) and proves ν₂(T) = n − P(T) directly (Proposition 13, p. 8), the full-vertex case of the path-cover statements here; no Gröbner basis for a general tree).
- C. A. Alfaro and R. R. Villagrán, *The structure of sandpile groups of outerplanar graphs*, preprint `arXiv:2005.01314` (2020; read in full text; restates the Corrales-Valencia generator theorem (Lemma 11, p. 8), applies it to sandpile groups of biconnected outerplane graphs whose weak dual is a tree (Theorem 12, p. 8), recalls γ(T) = ν₂(T) and the vertex-deletion formula (Remark 14, p. 10), and uses the co-rank characterization of paths (Section 3.1, p. 10); no Gröbner basis for a general tree).
- A. Ćustić and S. Lendl, *The Steiner cycle and path cover problem on interval graphs*, *J. Comb. Optim.* **43**(1):226–234 (2022), `doi:10.1007/s10878-021-00757-7`, preprint `arXiv:1802.08577v1` (preprint read in full text; Proposition 1 is the separator lower bound for general graphs, and Theorem 5 proves optimality on interval graphs).
- C. R. Johnson and A. Leal Duarte, *The maximum multiplicity of an eigenvalue in a matrix whose graph is a tree*, *Linear Multilinear Algebra* **46**(1–2):139–144 (1999), `doi:10.1080/03081089908818608` (metadata verified; full text not accessed).
- Y. Gao, *On the Critical Ideals of Complete Multipartite Graphs*, *Electron. J. Linear Algebra* **36**:94–105 (2020), `doi:10.13001/ela.2020.5123` (open-access PDF read in full text).
- C. A. Alfaro, *Critical ideals and applications*, *Matemática Contemporânea* **46**(7) (2020), `doi:10.21711/231766362020/rmc467` (open-access PDF read in full text).
- X. Li and H. Chen, *A note on the critical ideals of a cycle*, *Discrete Mathematics* **345**(12):113107 (2022), `doi:10.1016/j.disc.2022.113107`, `Zbl 1497.13040` (metadata verified and signed zbMATH review consulted; journal PDF not accessed).
- I.-J. Kim, *Algorithmic proof of MaxMult(T) = p(T)*, *Commun. Korean Math. Soc.* **27**(4):665–668 (2012), `doi:10.4134/CKMS.2012.27.4.665` (metadata verified; full text not accessed; concerns the full-vertex path cover number, while `pathCover_minmax` allows an arbitrary prescribed vertex subset).
- C. A. Alfaro, J. P. Serrano, and R. R. Villagrán, *Determinantal Ideals of Graphs*, in *Handbook of Visual, Experimental and Computational Mathematics*, pp. 1–32, Springer Nature Switzerland (2025), `doi:10.1007/978-3-030-93954-0_75-1` (metadata verified; paywalled chapter not accessed).

## Disclosure

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
