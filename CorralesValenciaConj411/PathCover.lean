/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CorralesValenciaConj411.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Path Covers and Tree Min-Max Theorem (`CorralesValenciaConj411.PathCover`)

Proves compared theorems C4 and C5 of `CorralesValenciaConj411`:
* `feasibleLoopSet_iff_pathCover`: for a finite tree `T`, `j ≤ |V|` and `B ⊆ V`, `B` contains a
  feasible loop set of size `j` if and only if `V \ B` can be covered by `r` vertex-disjoint simple
  paths in `T` with `r + j ≤ |V|`.
* `pathCover_minmax`: for every finite tree `T` and every `R ⊆ V`, every path cover `P` of `R`
  and separator `S ⊆ V` satisfy `c_R(T - S) ≤ |P| + |S|`, and equality `c_R(T - S) = |P| + |S|`
  is attained by rooted-tree induction.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

@[expose] public section

namespace CorralesValenciaConj411

section PathEdgesAndFeasibility

/-- The set of undirected edges traversed by a vertex list `p`. -/
private def pathEdges {V : Type} [DecidableEq V] : List V → Finset (Sym2 V)
  | [] => ∅
  | [_] => ∅
  | u :: v :: rest => insert s(u, v) (pathEdges (v :: rest))

private lemma pathEdges_subset_edgeSet {V : Type} [DecidableEq V]
    (T : SimpleGraph V) : ∀ p : List V, List.IsChain T.Adj p →
    ∀ e ∈ pathEdges p, e ∈ T.edgeSet
  | [], _, e, he => by simp [pathEdges] at he
  | [_], _, e, he => by simp [pathEdges] at he
  | u :: v :: rest, hch, e, he => by
    rw [pathEdges, Finset.mem_insert] at he
    have hcons := List.isChain_cons.mp hch
    have hadj : T.Adj u v := hcons.1 v (by simp)
    rcases he with rfl | he'
    · exact T.mem_edgeSet.mpr hadj
    · exact pathEdges_subset_edgeSet T (v :: rest) hcons.2 e he'

private lemma mem_of_mem_pathEdges {V : Type} [DecidableEq V] :
    ∀ (p : List V) (e : Sym2 V), e ∈ pathEdges p → ∀ x ∈ e, x ∈ p
  | [], _, he, _, _ => by simp [pathEdges] at he
  | [_], _, he, _, _ => by simp [pathEdges] at he
  | u :: v :: rest, e, he, x, hx => by
    rw [pathEdges, Finset.mem_insert] at he
    rcases he with rfl | he'
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · simp
      · simp
    · exact List.mem_cons_of_mem u (mem_of_mem_pathEdges (v :: rest) e he' x hx)

private lemma pathEdges_card_add_one {V : Type} [DecidableEq V] :
    ∀ (p : List V), p ≠ [] → p.Nodup → (pathEdges p).card + 1 = p.length
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [pathEdges]
  | u :: v :: rest, _, hnodup => by
    have hcons := List.nodup_cons.mp hnodup
    have hnotmem : s(u, v) ∉ pathEdges (v :: rest) := by
      intro hmem
      exact hcons.1 (mem_of_mem_pathEdges (v :: rest) s(u, v) hmem u (Sym2.mem_mk_left u v))
    rw [pathEdges, Finset.card_insert_of_notMem hnotmem]
    have ih := pathEdges_card_add_one (v :: rest) (List.cons_ne_nil v rest) hcons.2
    simp only [List.length_cons] at ih ⊢
    omega

private lemma pathEdges_deg_le {V : Type} [DecidableEq V] :
    ∀ (p : List V), p.Nodup →
      (∀ v : V, (pathEdges p |>.filter (fun e => v ∈ e)).card ≤ 2) ∧
      (∀ v : V, p.head? = some v → (pathEdges p |>.filter (fun e => v ∈ e)).card ≤ 1) ∧
      (∀ v : V, v ∉ p → (pathEdges p |>.filter (fun e => v ∈ e)).card = 0)
  | [], _ => by simp [pathEdges]
  | [u], _ => by simp [pathEdges]
  | u :: v :: rest, hnodup => by
    have hcons := List.nodup_cons.mp hnodup
    obtain ⟨ih_deg, ih_head, ih_out⟩ := pathEdges_deg_le (v :: rest) hcons.2
    have hnotmem : s(u, v) ∉ pathEdges (v :: rest) := by
      intro hmem
      exact hcons.1 (mem_of_mem_pathEdges (v :: rest) s(u, v) hmem u (Sym2.mem_mk_left u v))
    have hfilter : ∀ x : V,
        (pathEdges (u :: v :: rest)).filter (fun e => x ∈ e) =
          if x ∈ s(u, v) then insert s(u, v) ((pathEdges (v :: rest)).filter (fun e => x ∈ e))
          else (pathEdges (v :: rest)).filter (fun e => x ∈ e) := by
      intro x
      rw [pathEdges, Finset.filter_insert]
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rw [hfilter x]
      split_ifs with hx
      · have hnot : s(u, v) ∉ (pathEdges (v :: rest)).filter (fun e => x ∈ e) :=
          fun h => hnotmem (Finset.mem_filter.mp h).1
        rw [Finset.card_insert_of_notMem hnot]
        rcases Sym2.mem_iff.mp hx with hxu | hxv
        · rw [hxu, ih_out u hcons.1]; omega
        · have hv := ih_head v rfl; rw [hxv]; omega
      · exact ih_deg x
    · intro x hx
      simp only [List.head?_cons, Option.some.injEq] at hx
      subst hx
      rw [hfilter u, if_pos (Sym2.mem_mk_left u v)]
      have hnot : s(u, v) ∉ (pathEdges (v :: rest)).filter (fun e => u ∈ e) :=
        fun h => hnotmem (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hnot, ih_out u hcons.1]
    · intro x hx
      have hxu : x ≠ u := fun h => hx (h ▸ List.mem_cons_self)
      have hxrest : x ∉ v :: rest := fun h => hx (List.mem_cons_of_mem u h)
      have hxv : x ≠ v := fun h => hxrest (h ▸ List.mem_cons_self)
      have hxnot : x ∉ s(u, v) := by
        intro h; rcases Sym2.mem_iff.mp h with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl
      rw [hfilter x, if_neg hxnot, ih_out x hxrest]

private lemma pathEdges_concat {V : Type} [DecidableEq V] :
    ∀ (p : List V) (w : V) (h : p ≠ []),
      pathEdges (p ++ [w]) = insert s(p.getLast h, w) (pathEdges p)
  | [], _, h => absurd rfl h
  | [u], w, _ => by simp [pathEdges]
  | u :: v :: rest, w, _ => by
    have hne : v :: rest ≠ [] := List.cons_ne_nil v rest
    have ih := pathEdges_concat (v :: rest) w hne
    simp only [List.cons_append, pathEdges, List.getLast_cons hne] at ih ⊢
    rw [ih, Finset.insert_comm]

private lemma interior_deg_ge_two {V : Type} [DecidableEq V] :
    ∀ (p : List V) (hp : p.Nodup) (v : V),
      v ∈ p → p.head? ≠ some v → p.getLast? ≠ some v →
      2 ≤ (pathEdges p |>.filter (fun e => v ∈ e)).card
  | [], _, _, hv, _, _ => by simp at hv
  | [a], _, v, hv, hhead, _ => by
    simp only [List.mem_singleton] at hv
    exact absurd (by simp [hv]) hhead
  | [a, b], _, v, hv, hhead, hlast => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact absurd rfl hhead
    · exact absurd rfl hlast
  | a :: b :: c :: rest, hp, v, hv, hhead, hlast => by
    have hcons := List.nodup_cons.mp hp
    have hva : v ≠ a := fun h => hhead (by simp [h])
    have hv_tail : v ∈ b :: c :: rest := (List.mem_cons.mp hv).resolve_left hva
    have hnotmem : s(a, b) ∉ pathEdges (b :: c :: rest) := by
      intro hm
      exact hcons.1 (mem_of_mem_pathEdges (b :: c :: rest) s(a, b) hm a (Sym2.mem_mk_left a b))
    by_cases hvb : v = b
    · subst hvb
      have hne_edges : s(a, v) ≠ s(v, c) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨hav, _⟩ | ⟨hac, _⟩
        · exact hva hav.symm
        · exact hcons.1 (hac ▸ List.mem_cons_of_mem v List.mem_cons_self)
      have h1 : s(a, v) ∈ (pathEdges (a :: v :: c :: rest)).filter (fun e => v ∈ e) := by
        simp [pathEdges]
      have h2 : s(v, c) ∈ (pathEdges (a :: v :: c :: rest)).filter (fun e => v ∈ e) := by
        simp [pathEdges]
      exact Finset.one_lt_card.mpr ⟨s(a, v), h1, s(v, c), h2, hne_edges⟩
    · have hhead' : (b :: c :: rest).head? ≠ some v := by
        simp [Ne.symm hvb]
      have hlast' : (b :: c :: rest).getLast? ≠ some v := by
        simpa [List.getLast?_cons_cons] using hlast
      have ih := interior_deg_ge_two (b :: c :: rest) hcons.2 v hv_tail hhead' hlast'
      refine ih.trans (Finset.card_le_card ?_)
      intro e he
      simp only [pathEdges, Finset.mem_filter, Finset.mem_insert] at he ⊢
      exact ⟨Or.inr he.1, he.2⟩

/-- Same deepest-endpoint leaf lemma as in `Minors.lean` (kept private for 8/8 `Verify.lean` scope). -/
private lemma exists_deg_one_vertex_tree
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ T.edgeSet) (hne : E.Nonempty) :
    ∃ (w p : V), s(w, p) ∈ E ∧
      E.filter (fun e => w ∈ e) = {s(w, p)} := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨r⟩ := hT.connected.nonempty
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
    have hu_in_pw : u ∈ pw.support := by
      by_contra hu_not
      have hconcat_isPath : (pw.concat hwu_adj).IsPath :=
        hpw_isPath.concat hu_not hwu_adj
      have hpu_eq : pu = pw.concat hwu_adj :=
        ((hT.existsUnique_path r u).choose_spec.2 (pw.concat hwu_adj) hconcat_isPath).symm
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

/-- Any acyclic edge set of maximum degree `≤ 2` on a vertex set `U` in a tree decomposes into
pairwise vertex-disjoint simple paths partitioning `U` whose combined edge set equals `E`. -/
private lemma decompose_maxDegTwo_into_paths
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (U : Finset V) (E : Finset (Sym2 V))
    (hE_sub : ∀ e ∈ E, e ∈ T.edgeSet)
    (hE_U : ∀ e ∈ E, ∀ v ∈ e, v ∈ U)
    (hdeg : ∀ v : V, (E.filter (fun e => v ∈ e)).card ≤ 2) :
    ∃ P : Finset (List V),
      (∀ q ∈ P, IsSimplePath T q) ∧
      (∀ q₁ ∈ P, ∀ q₂ ∈ P, q₁ ≠ q₂ → ∀ v : V, v ∈ q₁ → v ∉ q₂) ∧
      (∀ v : V, v ∈ U ↔ ∃ q ∈ P, v ∈ q) ∧
      P.biUnion pathEdges = E := by
  classical
  induction hcard : E.card generalizing U E with
  | zero =>
    have hE0 : E = ∅ := Finset.card_eq_zero.mp hcard
    subst hE0
    refine ⟨U.image (fun v => [v]), ?_, ?_, ?_, ?_⟩
    · intro q hq
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨List.cons_ne_nil v [], List.nodup_singleton v, List.isChain_singleton v⟩
    · intro q₁ hq₁ q₂ hq₂ hne v hv₁ hv₂
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hq₂
      simp only [List.mem_singleton] at hv₁ hv₂
      subst hv₁; subst hv₂
      exact hne rfl
    · intro v
      constructor
      · intro hv; exact ⟨[v], Finset.mem_image_of_mem _ hv, List.mem_singleton_self v⟩
      · rintro ⟨q, hq, hvq⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
        rw [List.mem_singleton] at hvq
        exact hvq ▸ hu
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      rintro q ⟨u, _, rfl⟩ he
      simp [pathEdges] at he
  | succ m ih =>
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w, p, hwpE, hfilt_w⟩ := exists_deg_one_vertex_tree T hT E hE_sub hne
    have hwp_adj : T.Adj w p := T.mem_edgeSet.mp (hE_sub _ hwpE)
    have hwp_ne : w ≠ p := hwp_adj.ne
    have hwU : w ∈ U := hE_U _ hwpE w (Sym2.mem_mk_left w p)
    have hpU : p ∈ U := hE_U _ hwpE p (Sym2.mem_mk_right w p)
    let U' : Finset V := U.erase w
    let E' : Finset (Sym2 V) := E.erase s(w, p)
    have hE'_card : E'.card = m := by
      rw [Finset.card_erase_of_mem hwpE, hcard]; omega
    have hw_not_E' : ∀ e ∈ E', w ∉ e := by
      intro e he hwin
      have hmem : e ∈ E.filter (fun e => w ∈ e) :=
        Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase he, hwin⟩
      rw [hfilt_w, Finset.mem_singleton] at hmem
      exact (Finset.mem_erase.mp he).1 hmem
    have hE'_U' : ∀ e ∈ E', ∀ v ∈ e, v ∈ U' := by
      intro e he v hv
      refine Finset.mem_erase.mpr ⟨?_, hE_U e (Finset.mem_of_mem_erase he) v hv⟩
      intro rfl
      exact hw_not_E' e he hv
    have hE'_deg : ∀ v : V, (E'.filter (fun e => v ∈ e)).card ≤ 2 := fun v =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans (hdeg v)
    obtain ⟨P', hP'_path, hP'_disj, hP'_part, hP'_edges⟩ :=
      ih U' E' (fun e he => hE_sub e (Finset.mem_of_mem_erase he)) hE'_U' hE'_deg hE'_card
    have hpU' : p ∈ U' := Finset.mem_erase.mpr ⟨hwp_ne.symm, hpU⟩
    obtain ⟨q, hqP', hpq⟩ := (hP'_part p).mp hpU'
    have hq_path : IsSimplePath T q := hP'_path q hqP'
    have hw_not_q : w ∉ q := by
      intro hwq
      have hwU' := (hP'_part w).mpr ⟨q, hqP', hwq⟩
      exact (Finset.mem_erase.mp hwU').1 rfl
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
      have hnot : s(w, p) ∉ E'.filter (fun e => p ∈ e) := by simp [E']
      have h2 := hdeg p
      rw [h1, Finset.card_insert_of_notMem hnot] at h2
      omega
    have hp_deg_q : (pathEdges q |>.filter (fun e => p ∈ e)).card ≤ 1 := by
      have hsub : pathEdges q ⊆ E' := by
        rw [← hP'_edges]
        exact Finset.subset_biUnion_of_mem pathEdges hqP'
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans hp_deg_E'
    have hp_end : q.head? = some p ∨ q.getLast? = some p := by
      by_contra hneither
      push_neg at hneither
      have h2 := interior_deg_ge_two q hq_path.2.1 p hpq hneither.1 hneither.2
      omega
    -- Extend q by attaching w at the p-endpoint
    let q' : List V := if q.head? = some p then w :: q else q ++ [w]
    have hq'_mem : ∀ v : V, v ∈ q' ↔ v = w ∨ v ∈ q := by
      intro v
      dsimp [q']
      split_ifs <;> simp [or_comm]
    have hq'_path : IsSimplePath T q' := by
      dsimp [q']
      split_ifs with hhead
      · refine ⟨List.cons_ne_nil w q, List.nodup_cons.mpr ⟨hw_not_q, hq_path.2.1⟩, ?_⟩
        rw [List.isChain_cons]
        refine ⟨?_, hq_path.2.2⟩
        intro y hy
        rw [hhead, Option.mem_def, Option.some.injEq] at hy
        exact hy ▸ hwp_adj
      · have hlast : q.getLast? = some p := hp_end.resolve_left hhead
        have hlast_val : q.getLast hq_path.1 = p := by
          rw [List.getLast?_eq_some_getLast hq_path.1] at hlast
          exact Option.some.inj hlast
        refine ⟨by simp, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hq_path.2.1, List.nodup_singleton w, ?_⟩
          intro x hx y hy rfl
          rw [List.mem_singleton] at hy
          exact hw_not_q (hy ▸ hx)
        · rw [List.isChain_append]
          refine ⟨hq_path.2.2, List.isChain_singleton w, ?_⟩
          intro x hx y hy
          rw [hlast, Option.mem_def, Option.some.injEq] at hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          rw [← hx, ← hy]
          exact hwp_adj.symm
    have hq'_edges : pathEdges q' = insert s(w, p) (pathEdges q) := by
      dsimp [q']
      split_ifs with hhead
      · cases q with
        | nil => simp at hhead
        | cons a rest =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          simp [pathEdges]
      · have hlast : q.getLast? = some p := hp_end.resolve_left hhead
        have hlast_val : q.getLast hq_path.1 = p := by
          rw [List.getLast?_eq_some_getLast hq_path.1] at hlast
          exact Option.some.inj hlast
        rw [pathEdges_concat q w hq_path.1, hlast_val, Sym2.eq_swap]
    refine ⟨insert q' (P'.erase q), ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact hq'_path
      · exact hP'_path r (Finset.mem_of_mem_erase hr')
    · intro r₁ hr₁ r₂ hr₂ hne v hv₁ hv₂
      rcases Finset.mem_insert.mp hr₁ with rfl | hr₁' <;>
        rcases Finset.mem_insert.mp hr₂ with rfl | hr₂'
      · exact hne rfl
      · rcases (hq'_mem v).mp hv₁ with hvw | hvq
        · rw [hvw] at hv₂
          have hwU' := (hP'_part w).mpr ⟨r₂, Finset.mem_of_mem_erase hr₂', hv₂⟩
          exact (Finset.mem_erase.mp hwU').1 rfl
        · exact hP'_disj q hqP' r₂ (Finset.mem_of_mem_erase hr₂')
            (Ne.symm (Finset.mem_erase.mp hr₂').1) v hvq hv₂
      · rcases (hq'_mem v).mp hv₂ with hvw | hvq
        · rw [hvw] at hv₁
          have hwU' := (hP'_part w).mpr ⟨r₁, Finset.mem_of_mem_erase hr₁', hv₁⟩
          exact (Finset.mem_erase.mp hwU').1 rfl
        · exact hP'_disj r₁ (Finset.mem_of_mem_erase hr₁') q hqP'
            (Finset.mem_erase.mp hr₁').1 v hv₁ hvq
      · exact hP'_disj r₁ (Finset.mem_of_mem_erase hr₁') r₂ (Finset.mem_of_mem_erase hr₂') hne v hv₁ hv₂
    · intro v
      constructor
      · intro hvU
        by_cases hvw : v = w
        · exact ⟨q', Finset.mem_insert_self _ _, (hq'_mem v).mpr (Or.inl hvw)⟩
        · obtain ⟨r, hrP', hvr⟩ := (hP'_part v).mp (Finset.mem_erase.mpr ⟨hvw, hvU⟩)
          by_cases hrq : r = q
          · subst hrq
            exact ⟨q', Finset.mem_insert_self _ _, (hq'_mem v).mpr (Or.inr hvr)⟩
          · exact ⟨r, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrq, hrP'⟩), hvr⟩
      · rintro ⟨r, hr, hvr⟩
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · rcases (hq'_mem v).mp hvr with rfl | hvq
          · exact hwU
          · exact Finset.mem_of_mem_erase ((hP'_part v).mpr ⟨q, hqP', hvq⟩)
        · exact Finset.mem_of_mem_erase ((hP'_part v).mpr ⟨r, Finset.mem_of_mem_erase hr', hvr⟩)
    · ext e
      simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨r, rfl | ⟨_, hrP'⟩, her⟩
        · rw [hq'_edges, Finset.mem_insert] at her
          rcases her with rfl | heq
          · exact hwpE
          · have heE' : e ∈ E' := hP'_edges ▸ Finset.mem_biUnion.mpr ⟨q, hqP', heq⟩
            exact Finset.mem_of_mem_erase heE'
        · have heE' : e ∈ E' := hP'_edges ▸ Finset.mem_biUnion.mpr ⟨r, hrP', her⟩
          exact Finset.mem_of_mem_erase heE'
      · intro heE
        by_cases hewp : e = s(w, p)
        · subst hewp
          exact ⟨q', Or.inl rfl, hq'_edges.symm ▸ Finset.mem_insert_self _ _⟩
        · have heE' : e ∈ E' := Finset.mem_erase.mpr ⟨hewp, heE⟩
          rw [← hP'_edges, Finset.mem_biUnion] at heE'
          obtain ⟨r, hrP', her⟩ := heE'
          by_cases hrq : r = q
          · subst hrq
            exact ⟨q', Or.inl rfl, hq'_edges.symm ▸ Finset.mem_insert_of_mem her⟩
          · exact ⟨r, Or.inr ⟨hrq, hrP'⟩, her⟩

/-- C4 (Feasible loop sets vs. path covers): For a finite tree `T`, `j ≤ |V|`, and `B ⊆ V`,
`B` contains a feasible loop set of size `j` iff `V \ B` can be covered by `r` vertex-disjoint
paths of `T` with `r + j ≤ |V|` (equivalently `p(V \ B) ≤ |V| - j`). -/
theorem feasibleLoopSet_iff_pathCover
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (hT : T.IsTree) (j : ℕ) (hjn : j ≤ Fintype.card V) (B : Finset V) :
    (∃ F : Finset V, F ⊆ B ∧ IsFeasibleLoopSet T j F) ↔
    ∃ P : Finset (List V), IsPathCover T (Finset.univ \ B) P ∧ P.card + j ≤ Fintype.card V := by
  classical
  constructor
  · rintro ⟨F, hFB, E, hE_sub, hcard_j, hdeg_tot⟩
    let U : Finset V := Finset.univ \ F
    have hE_U : ∀ e ∈ E, ∀ v ∈ e, v ∈ U := by
      intro e he v hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
      intro hvF
      have hpos : 1 ≤ (E.filter (fun e' => v ∈ e')).card :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hv⟩⟩
      have hle := hdeg_tot v
      rw [if_pos hvF] at hle
      omega
    have hdeg_E : ∀ v : V, (E.filter (fun e => v ∈ e)).card ≤ 2 := fun v =>
      le_trans (Nat.le_add_right _ _) (hdeg_tot v)
    obtain ⟨P, hP_path, hP_disj, hP_part, hP_edges⟩ :=
      decompose_maxDegTwo_into_paths T hT U E hE_sub hE_U hdeg_E
    have hP_edge_disj : Set.PairwiseDisjoint (P : Set (List V)) pathEdges := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ u v =>
        have hu1 := mem_of_mem_pathEdges p₁ s(u, v) he₁ u (Sym2.mem_mk_left u v)
        have hu2 := mem_of_mem_pathEdges p₂ s(u, v) he₂ u (Sym2.mem_mk_left u v)
        exact hP_disj p₁ hp₁ p₂ hp₂ hne u hu1 hu2
    have hP_vert_disj : Set.PairwiseDisjoint (P : Set (List V)) List.toFinset := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hP_disj p₁ hp₁ p₂ hp₂ hne v (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂)
    have hU_eq : U = P.biUnion List.toFinset := by
      ext v
      rw [Finset.mem_biUnion, hP_part v]
      simp only [List.mem_toFinset]
    have hE_card : E.card = ∑ q ∈ P, (pathEdges q).card := by
      rw [← hP_edges, Finset.card_biUnion hP_edge_disj]
    have hU_card : U.card = ∑ q ∈ P, q.length := by
      rw [hU_eq, Finset.card_biUnion hP_vert_disj]
      refine Finset.sum_congr rfl fun q hq => ?_
      exact List.toFinset_card_of_nodup (hP_path q hq).2.1
    have hsum_eq : E.card + P.card = U.card := by
      rw [hE_card, hU_card, show P.card = ∑ _q ∈ P, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      simpa using pathEdges_card_add_one q (hP_path q hq).1 (hP_path q hq).2.1
    have hUF : U.card + F.card = Fintype.card V := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ F)
      simpa [U, Finset.card_univ] using h1
    refine ⟨P, ⟨hP_path, hP_disj, ?_⟩, by omega⟩
    intro v hv
    have hvU : v ∈ U := by
      rw [Finset.mem_sdiff] at hv ⊢
      exact ⟨hv.1, fun hvF => hv.2 (hFB hvF)⟩
    exact (hP_part v).mp hvU
  · rintro ⟨P, ⟨hP_path, hP_disj, hP_cov⟩, hcard_le⟩
    let U : Finset V := P.biUnion List.toFinset
    let E₀ : Finset (Sym2 V) := P.biUnion pathEdges
    let F₀ : Finset V := Finset.univ \ U
    have hF₀B : F₀ ⊆ B := by
      intro v hv
      have hvnotU : v ∉ U := (Finset.mem_sdiff.mp hv).2
      by_contra hvnotB
      obtain ⟨q, hqP, hvq⟩ := hP_cov v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvnotB⟩)
      exact hvnotU (Finset.mem_biUnion.mpr ⟨q, hqP, List.mem_toFinset.mpr hvq⟩)
    have hP_edge_disj : Set.PairwiseDisjoint (P : Set (List V)) pathEdges := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      induction e using Sym2.ind with
      | _ u v =>
        exact hP_disj p₁ hp₁ p₂ hp₂ hne u
          (mem_of_mem_pathEdges p₁ _ he₁ u (Sym2.mem_mk_left u v))
          (mem_of_mem_pathEdges p₂ _ he₂ u (Sym2.mem_mk_left u v))
    have hP_vert_disj : Set.PairwiseDisjoint (P : Set (List V)) List.toFinset := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hP_disj p₁ hp₁ p₂ hp₂ hne v (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂)
    have hE₀_card : E₀.card = ∑ q ∈ P, (pathEdges q).card := Finset.card_biUnion hP_edge_disj
    have hU_card : U.card = ∑ q ∈ P, q.length := by
      rw [Finset.card_biUnion hP_vert_disj]
      refine Finset.sum_congr rfl fun q hq => List.toFinset_card_of_nodup (hP_path q hq).2.1
    have hE₀_P : E₀.card + P.card = U.card := by
      rw [hE₀_card, hU_card, show P.card = ∑ _q ∈ P, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => by
        simpa using pathEdges_card_add_one q (hP_path q hq).1 (hP_path q hq).2.1
    have hUF₀ : F₀.card + U.card = Fintype.card V := by
      simpa [F₀, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hE₀_sub : ∀ e ∈ E₀, e ∈ T.edgeSet := by
      intro e he
      obtain ⟨q, hqP, heq⟩ := Finset.mem_biUnion.mp he
      exact pathEdges_subset_edgeSet T q (hP_path q hqP).2.2 e heq
    have hdeg_E₀F₀ : ∀ v : V,
        (E₀.filter (fun e => v ∈ e)).card + (if v ∈ F₀ then 2 else 0) ≤ 2 := by
      intro v
      by_cases hvU : v ∈ U
      · have hvnotF₀ : v ∉ F₀ := fun h => (Finset.mem_sdiff.mp h).2 hvU
        rw [if_neg hvnotF₀, add_zero]
        obtain ⟨q, hqP, hvq⟩ := Finset.mem_biUnion.mp hvU
        have hvq' : v ∈ q := List.mem_toFinset.mp hvq
        have hfilt_eq : E₀.filter (fun e => v ∈ e) = (pathEdges q).filter (fun e => v ∈ e) := by
          ext e
          simp only [E₀, Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨r, hrP, her⟩, hve⟩
            have hvr : v ∈ r := mem_of_mem_pathEdges r e her v hve
            have hrq : r = q := by
              by_contra hne
              exact hP_disj r hrP q hqP hne v hvr hvq'
            exact ⟨hrq ▸ her, hve⟩
          · rintro ⟨heq, hve⟩
            exact ⟨⟨q, hqP, heq⟩, hve⟩
        rw [hfilt_eq]
        exact (pathEdges_deg_le q (hP_path q hqP).2.1).1 v
      · have hvF₀ : v ∈ F₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
        rw [if_pos hvF₀]
        have hzero : (E₀.filter (fun e => v ∈ e)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he hve
          obtain ⟨q, hqP, heq⟩ := Finset.mem_biUnion.mp he
          exact hvU (Finset.mem_biUnion.mpr ⟨q, hqP, List.mem_toFinset.mpr
            (mem_of_mem_pathEdges q e heq v hve)⟩)
        rw [hzero]
    have hcap : j ≤ E₀.card + F₀.card := by omega
    by_cases hjE : j ≤ E₀.card
    · obtain ⟨E, hEE₀, hEcard⟩ := Finset.exists_subset_card_eq hjE
      refine ⟨∅, Finset.empty_subset B, E, fun e he => hE₀_sub e (hEE₀ he),
        by simp [hEcard], ?_⟩
      intro v
      have h1 := (Finset.card_le_card (Finset.filter_subset_filter _ hEE₀)).trans
        (le_trans (Nat.le_add_right _ _) (hdeg_E₀F₀ v))
      simpa using h1
    · have hjF : j - E₀.card ≤ F₀.card := by omega
      obtain ⟨F, hFF₀, hFcard⟩ := Finset.exists_subset_card_eq hjF
      refine ⟨F, hFF₀.trans hF₀B, E₀, hE₀_sub, by omega, ?_⟩
      intro v
      have hle := hdeg_E₀F₀ v
      by_cases hvF : v ∈ F
      · rw [if_pos hvF]; rw [if_pos (hFF₀ hvF)] at hle; exact hle
      · rw [if_neg hvF]; omega

end PathEdgesAndFeasibility

section MinMaxLowerBound

/-- Split a list at vertices in `S`, returning maximal nonempty contiguous sublists avoiding `S`. -/
private def splitBy {V : Type} [DecidableEq V] (S : Finset V) : List V → List (List V)
  | [] => []
  | x :: xs =>
    if x ∈ S then splitBy S xs
    else
      match xs with
      | [] => [[x]]
      | y :: ys =>
        if y ∈ S then [x] :: splitBy S (y :: ys)
        else
          match splitBy S (y :: ys) with
          | [] => [[x]]
          | c :: cs => (x :: c) :: cs

private lemma splitBy_length_le {V : Type} [DecidableEq V] (S : Finset V) :
    ∀ l : List V,
      (splitBy S l).length ≤ (if l.head?.any (fun v => decide (v ∉ S)) then 1 else 0) +
        l.countP (fun v => decide (v ∈ S))
  | [] => by simp [splitBy]
  | [x] => by
    by_cases hx : x ∈ S <;> simp [splitBy, hx]
  | x :: y :: ys => by
    have ih := splitBy_length_le S (y :: ys)
    by_cases hx : x ∈ S
    · simp only [splitBy, hx, ↓reduceIte, List.head?_cons, Option.any_some, decide_eq_true_eq,
        not_true_eq_false, List.countP_cons, zero_add] at ih ⊢
      by_cases hy : y ∈ S <;>
        simp only [hy, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add] at ih ⊢ <;>
        omega
    · by_cases hy : y ∈ S
      · simp only [splitBy, hx, hy, ↓reduceIte, List.length_cons, List.head?_cons,
          Option.any_some, decide_eq_true_eq, not_false_eq_true, not_true_eq_false,
          List.countP_cons, zero_add] at ih ⊢
        omega
      · simp only [splitBy, hx, hy, ↓reduceIte, List.head?_cons, Option.any_some,
          decide_eq_true_eq, not_false_eq_true, List.countP_cons] at ih ⊢
        cases hsp : splitBy S (y :: ys) with
        | nil => simp
        | cons c cs =>
          rw [hsp] at ih
          simpa using ih

private lemma splitBy_props {V : Type} [DecidableEq V] (T : SimpleGraph V) (S : Finset V) :
    ∀ l : List V, List.IsChain T.Adj l →
      (∀ c ∈ splitBy S l, c ≠ [] ∧ List.IsChain T.Adj c ∧ ∀ v ∈ c, v ∉ S) ∧
      (∀ v ∈ l, v ∉ S → ∃ c ∈ splitBy S l, v ∈ c)
  | [], _ => by simp [splitBy]
  | [x], _ => by
    by_cases hx : x ∈ S
    · simp [splitBy, hx]
    · simp [splitBy, hx]
  | x :: y :: ys, hch => by
    have hcons := List.isChain_cons.mp hch
    have hxy : T.Adj x y := hcons.1 y (by simp)
    obtain ⟨ih_all, ih_mem⟩ := splitBy_props T S (y :: ys) hcons.2
    by_cases hx : x ∈ S
    · simp only [splitBy, if_pos hx]
      refine ⟨ih_all, ?_⟩
      intro v hv hvS
      have hv_ne : v ≠ x := fun h => hvS (h ▸ hx)
      exact ih_mem v ((List.mem_cons.mp hv).resolve_left hv_ne) hvS
    · by_cases hy : y ∈ S
      · simp only [splitBy, if_neg hx, if_pos hy]
        refine ⟨?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨List.cons_ne_nil x [], List.isChain_singleton x,
              fun v hv => (List.mem_singleton.mp hv) ▸ hx⟩
          · exact ih_all c hc'
        · intro v hv hvS
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨[v], List.mem_cons_self, List.mem_singleton_self v⟩
          · obtain ⟨c, hc, hvc⟩ := ih_mem v hv' hvS
            exact ⟨c, List.mem_cons_of_mem _ hc, hvc⟩
      · simp only [splitBy, if_neg hx, if_neg hy]
        -- Since y ∉ S, splitBy S (y :: ys) is nonempty and its first chunk starts with y.
        have hhead_chunk :
            ∃ c cs, splitBy S (y :: ys) = c :: cs ∧ c.head? = some y := by
          cases ys with
          | nil =>
            exact ⟨[y], [], by simp [splitBy, hy], rfl⟩
          | cons z zs =>
            by_cases hz : z ∈ S
            · exact ⟨[y], splitBy S (z :: zs), by simp [splitBy, hy, hz], rfl⟩
            · cases h2 : splitBy S (z :: zs) with
              | nil => exact ⟨[y], [], by simp [splitBy, hy, hz, h2], rfl⟩
              | cons c' cs' => exact ⟨y :: c', cs', by simp [splitBy, hy, hz, h2], rfl⟩
        obtain ⟨c, cs, hsp, hchead⟩ := hhead_chunk
        rw [hsp]
        have hc_prop := ih_all c (hsp ▸ List.mem_cons_self)
        refine ⟨?_, ?_⟩
        · intro d hd
          rcases List.mem_cons.mp hd with rfl | hd'
          · refine ⟨List.cons_ne_nil x c, ?_, ?_⟩
            · rw [List.isChain_cons]
              refine ⟨?_, hc_prop.2.1⟩
              intro z hz
              rw [hchead, Option.mem_def, Option.some.injEq] at hz
              exact hz ▸ hxy
            · intro v hv
              rcases List.mem_cons.mp hv with rfl | hvc
              · exact hx
              · exact hc_prop.2.2 v hvc
          · exact ih_all d (hsp ▸ List.mem_cons_of_mem c hd')
        · intro v hv hvS
          rcases List.mem_cons.mp hv with hvx | hv'
          · exact ⟨x :: c, List.mem_cons_self, hvx ▸ List.mem_cons_self⟩
          · obtain ⟨d, hd, hvd⟩ := ih_mem v hv' hvS
            rw [hsp] at hd
            rcases List.mem_cons.mp hd with rfl | hd'
            · exact ⟨x :: d, List.mem_cons_self, List.mem_cons_of_mem x hvd⟩
            · exact ⟨d, List.mem_cons_of_mem _ hd', hvd⟩

private lemma walk_of_isChain {V : Type} (T : SimpleGraph V) (S : Finset V) :
    ∀ (l : List V), List.IsChain T.Adj l → (∀ v ∈ l, v ∉ S) →
      ∀ u ∈ l, ∀ v ∈ l, ∃ w : T.Walk u v, ∀ x ∈ w.support, x ∉ S
  | [], _, _, _, hu, _, _ => by simp at hu
  | [a], _, hS, u, hu, v, hv => by
    rcases List.mem_singleton.mp hu with rfl
    rcases List.mem_singleton.mp hv with rfl
    exact ⟨SimpleGraph.Walk.nil, fun x hx => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
      subst hx
      exact hS _ (List.mem_singleton_self _)⟩
  | a :: b :: rest, hch, hS, u, hu, v, hv => by
    have hcons := List.isChain_cons.mp hch
    have hab : T.Adj a b := hcons.1 b (by simp)
    have hS_tail : ∀ x ∈ b :: rest, x ∉ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
    have haS : a ∉ S := hS a List.mem_cons_self
    have ih := walk_of_isChain T S (b :: rest) hcons.2 hS_tail
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact ⟨SimpleGraph.Walk.nil, fun x hx => by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        exact hx ▸ haS⟩
    · obtain ⟨w, hw⟩ := ih b List.mem_cons_self v hv'
      refine ⟨SimpleGraph.Walk.cons hab w, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact haS
      · exact hw x hx'
    · obtain ⟨w, hw⟩ := ih u hu' b List.mem_cons_self
      refine ⟨w.concat hab.symm, fun x hx => ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact hw x hx'
      · exact haS
    · exact ih u hu' v hv'

private lemma component_mem_of_walk {V : Type}
    (T : SimpleGraph V) (S R C : Finset V) (hC : IsComponentMeeting T S R C)
    {u v : V} (hu : u ∈ C) (w : T.Walk u v) (hw : ∀ x ∈ w.support, x ∉ S) :
    v ∈ C := by
  induction w with
  | nil => exact hu
  | @cons a b d hadj rest ih =>
    have hbS : b ∉ S := hw b (by simp)
    have hbC : b ∈ C := hC.2.2.2 a hu b hbS hadj
    exact ih hbC (fun x hx => hw x (List.mem_cons_of_mem a hx))

private lemma pathCover_minmax_le
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (R : Finset V)
    (P : Finset (List V)) (S : Finset V) (K : Finset (Finset V))
    (hP : IsPathCover T R P) (hK : IsComponentsMeetingSet T S R K) :
    K.card ≤ P.card + S.card := by
  classical
  -- Map each component C ∈ K to an index (p, idx) of a chunk of splitBy S p lying in C
  let chunks : Finset (List V × ℕ) :=
    P.biUnion (fun p => (Finset.range (splitBy S p).length).image (fun i => (p, i)))
  have hchunks_card : chunks.card ≤ P.card + S.card := by
    have h1 : chunks.card ≤ ∑ p ∈ P, (splitBy S p).length := by
      refine (Finset.card_biUnion_le).trans ?_
      refine Finset.sum_le_sum fun p _ => ?_
      exact (Finset.card_image_le).trans (by simp)
    have h2 : ∑ p ∈ P, (splitBy S p).length ≤
        ∑ p ∈ P, (1 + p.countP (fun v => decide (v ∈ S))) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hle := splitBy_length_le S p
      split_ifs at hle <;> omega
    have hcount_eq : ∀ p ∈ P, p.countP (fun v => decide (v ∈ S)) = (p.toFinset ∩ S).card := by
      intro p hp
      have hnodup := (hP.1 p hp).2.1
      have hfilt : (p.filter (fun v => decide (v ∈ S))).toFinset = p.toFinset ∩ S := by
        ext v; simp
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnodup.filter _), hfilt]
    have hdisj_S : Set.PairwiseDisjoint (P : Set (List V)) (fun p => p.toFinset ∩ S) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hP.2.1 p₁ hp₁ p₂ hp₂ hne v
        (List.mem_toFinset.mp (Finset.mem_inter.mp hv₁).1)
        (List.mem_toFinset.mp (Finset.mem_inter.mp hv₂).1)
    have hS_le : (∑ p ∈ P, p.countP (fun v => decide (v ∈ S))) ≤ S.card := by
      rw [Finset.sum_congr rfl hcount_eq, ← Finset.card_biUnion hdisj_S]
      refine Finset.card_le_card ?_
      intro v hv
      obtain ⟨p, _, hvp⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_inter.mp hvp).2
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  have hchoose : ∀ C ∈ K, ∃ pair ∈ chunks,
      ∃ (hi : pair.2 < (splitBy S pair.1).length),
        ∀ v ∈ (splitBy S pair.1)[pair.2]'hi, v ∈ C := by
    intro C hCK
    have hC : IsComponentMeeting T S R C := (hK C).mp hCK
    obtain ⟨v₀, hv₀C, hv₀R⟩ := hC.1
    have hv₀notS : v₀ ∉ S := hC.2.1 v₀ hv₀C
    obtain ⟨p, hpP, hv₀p⟩ := hP.2.2 v₀ hv₀R
    obtain ⟨hall, hmem⟩ := splitBy_props T S p (hP.1 p hpP).2.2
    obtain ⟨c, hc_mem, hv₀c⟩ := hmem v₀ hv₀p hv₀notS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_mem
    refine ⟨(p, i), Finset.mem_biUnion.mpr ⟨p, hpP, Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr hi, rfl⟩⟩, hi, ?_⟩
    have hc_prop := hall _ (List.getElem_mem hi)
    intro v hv
    obtain ⟨w, hw⟩ := walk_of_isChain T S _ hc_prop.2.1 hc_prop.2.2 v₀ hv₀c v hv
    exact component_mem_of_walk T S R C hC hv₀C w hw
  have hinj : ∀ (C₁ : Finset V) (hC₁ : C₁ ∈ K) (C₂ : Finset V) (hC₂ : C₂ ∈ K),
      (hchoose C₁ hC₁).choose = (hchoose C₂ hC₂).choose → C₁ = C₂ := by
    intro C₁ hC₁ C₂ hC₂ heq
    have h1 := (hchoose C₁ hC₁).choose_spec
    have h2 := (hchoose C₂ hC₂).choose_spec
    obtain ⟨hp1, hi1, hsub1⟩ := h1
    obtain ⟨hp2, hi2, hsub2⟩ := h2
    set pair := (hchoose C₁ hC₁).choose
    have hpP : pair.1 ∈ P := by
      obtain ⟨p, hp, himg⟩ := Finset.mem_biUnion.mp hp1
      obtain ⟨i, _, hpi⟩ := Finset.mem_image.mp himg
      have : p = pair.1 := congrArg Prod.fst hpi
      exact this ▸ hp
    have hchunk_ne : (splitBy S pair.1)[pair.2]'hi1 ≠ [] :=
      ((splitBy_props T S pair.1 (hP.1 pair.1 hpP).2.2).1 _ (List.getElem_mem hi1)).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hchunk_ne
    have hx1 : x ∈ C₁ := hsub1 x hx
    have hx2 : x ∈ C₂ := by
      have : x ∈ (splitBy S (hchoose C₂ hC₂).choose.1)[(hchoose C₂ hC₂).choose.2]'hi2 := by
        simpa [pair, heq] using hx
      exact hsub2 x this
    have hM1 := (hK C₁).mp hC₁
    have hM2 := (hK C₂).mp hC₂
    ext y
    constructor
    · intro hy1
      obtain ⟨w, hw⟩ := hM1.2.2.1 x hx1 y hy1
      exact component_mem_of_walk T S R C₂ hM2 hx2 w hw
    · intro hy2
      obtain ⟨w, hw⟩ := hM2.2.2.1 x hx2 y hy2
      exact component_mem_of_walk T S R C₁ hM1 hx1 w hw
  have hcardK : K.card ≤ chunks.card := by
    refine Finset.card_le_card_of_injOn
      (fun C => if h : C ∈ K then (hchoose C h).choose else ([], 0)) ?_ ?_
    · intro C hC
      simp only [Finset.mem_coe] at hC ⊢
      rw [dif_pos hC]
      exact (hchoose C hC).choose_spec.1
    · intro C₁ hC₁ C₂ hC₂ heq
      simp only [Finset.mem_coe] at hC₁ hC₂
      dsimp only at heq
      rw [dif_pos hC₁, dif_pos hC₂] at heq
      exact hinj C₁ hC₁ C₂ hC₂ heq
  exact hcardK.trans hchunks_card

end MinMaxLowerBound

section MinMaxAttainment

/-- Restricted path-cover & component-meeting predicates on an induced subtree `U ⊆ V`. -/
private def IsSubtreePathCover {V : Type} (T : SimpleGraph V) (U R : Finset V)
    (P : Finset (List V)) : Prop :=
  IsPathCover T R P ∧ ∀ p ∈ P, ∀ v ∈ p, v ∈ U

private def IsSubtreeComponentMeeting {V : Type} (T : SimpleGraph V) (U S R C : Finset V) : Prop :=
  C ⊆ U ∧
  (∃ v ∈ C, v ∈ R) ∧
  (∀ v ∈ C, v ∉ S) ∧
  (∀ u ∈ C, ∀ v ∈ C, ∃ w : T.Walk u v, ∀ x ∈ w.support, x ∈ U ∧ x ∉ S) ∧
  (∀ u ∈ C, ∀ v ∈ U, v ∉ S → T.Adj u v → v ∈ C)

/-- Rooted-tree induction on an induced subtree `U ⊆ V` proving attainment of `c_R(T[U] - S) = |P| + |S|`
with `S ⊆ U` and paths staying inside `U`. -/
private lemma subtree_minmax_attain
    {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) :
    ∀ (n : ℕ) (U R : Finset V), U.card ≤ n →
      (T.induce (U : Set V)).IsTree → R ⊆ U →
      ∃ (P : Finset (List V)) (S : Finset V) (K : Finset (Finset V)),
        S ⊆ U ∧
        IsSubtreePathCover T U R P ∧
        (∀ C : Finset V, C ∈ K ↔ IsSubtreeComponentMeeting T U S R C) ∧
        K.card = P.card + S.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro U _ hcard hU _
    exfalso
    obtain ⟨⟨r, hr⟩⟩ := hU.connected.nonempty
    have hpos : 0 < U.card := Finset.card_pos.mpr ⟨r, hr⟩
    omega
  | succ m ih =>
    intro U R hcard hU hRU
    by_cases hR0 : R = ∅
    · subst hR0
      refine ⟨∅, ∅, ∅, Finset.empty_subset U, ⟨⟨by simp, by simp, by simp⟩, by simp⟩, ?_, by simp⟩
      intro C
      simp [IsSubtreeComponentMeeting]
    · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR0
      obtain ⟨r⟩ := hU.connected.nonempty
      -- Unique path from r to each vertex in T[U]
      let rootPath : ∀ x : { v : V // v ∈ U }, (T.induce (U : Set V)).Walk r x :=
        fun x => (hU.existsUnique_path r x).choose
      have hrootPath_isPath : ∀ x, (rootPath x).IsPath :=
        fun x => (hU.existsUnique_path r x).choose_spec.1
      have hrootPath_uniq : ∀ x (q : (T.induce (U : Set V)).Walk r x), q.IsPath → q = rootPath x :=
        fun x q hq => (hU.existsUnique_path r x).choose_spec.2 q hq
      -- Subtree rooted at u in U
      let subtree : { v : V // v ∈ U } → Finset V := fun u =>
        U.filter (fun x => ∃ hx : x ∈ U, u ∈ (rootPath ⟨x, hx⟩).support)
      let children : { v : V // v ∈ U } → Finset V := fun u =>
        U.filter (fun c => T.Adj u.1 c ∧ ∃ hc : c ∈ U, u ∈ (rootPath ⟨c, hc⟩).support)
      have hmem_subtree : ∀ u x, x ∈ subtree u ↔ ∃ hx : x ∈ U, u ∈ (rootPath ⟨x, hx⟩).support := by
        intro u x
        simp only [subtree, Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
      have hself_subtree : ∀ u, u.1 ∈ subtree u := fun u =>
        (hmem_subtree u u.1).mpr ⟨u.2, SimpleGraph.Walk.end_mem_support _⟩
      have hsubtree_sub : ∀ u, subtree u ⊆ U := fun u => Finset.filter_subset _ _
      have hchild_path : ∀ u (c : { v : V // v ∈ U }), c.1 ∈ children u →
          ∃ hadj : (T.induce (U : Set V)).Adj u c, rootPath c = (rootPath u).concat hadj := by
        intro u c hc
        have hcf := (Finset.mem_filter.mp hc).2
        have hadj : (T.induce (U : Set V)).Adj u c := hcf.1
        obtain ⟨_, hu_mem⟩ := hcf.2
        exact ⟨hadj, hU.isAcyclic.path_concat (hrootPath_isPath u) (hrootPath_isPath c) hadj hu_mem⟩
      -- Key boundary lemma: any edge inside U leaving subtree w must start at w!
      have hboundary : ∀ (w : { v : V // v ∈ U }) (x y : V),
          x ∈ subtree w → y ∈ U → y ∉ subtree w → T.Adj x y → x = w.1 := by
        intro w x y hx hy hy_not hadj
        obtain ⟨hxU, hw_in_x⟩ := (hmem_subtree w x).mp hx
        have hadj_ind : (T.induce (U : Set V)).Adj ⟨x, hxU⟩ ⟨y, hy⟩ := hadj
        by_cases hy_in_x : (⟨y, hy⟩ : { v : V // v ∈ U }) ∈ (rootPath ⟨x, hxU⟩).support
        · have hcat : rootPath ⟨x, hxU⟩ = (rootPath ⟨y, hy⟩).concat hadj_ind.symm :=
            hU.isAcyclic.path_concat (hrootPath_isPath ⟨y, hy⟩) (hrootPath_isPath ⟨x, hxU⟩)
              hadj_ind.symm hy_in_x
          rw [hcat, SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hw_in_x
          rcases hw_in_x with hw_in_y | hwx
          · exact absurd ((hmem_subtree w y).mpr ⟨hy, hw_in_y⟩) hy_not
          · exact (congrArg Subtype.val hwx).symm
        · have hcat : (rootPath ⟨x, hxU⟩).concat hadj_ind = rootPath ⟨y, hy⟩ :=
            hrootPath_uniq ⟨y, hy⟩ _ ((hrootPath_isPath ⟨x, hxU⟩).concat hy_in_x hadj_ind)
          exfalso
          apply hy_not
          refine (hmem_subtree w y).mpr ⟨hy, ?_⟩
          rw [← hcat, SimpleGraph.Walk.support_concat, List.mem_append]
          exact Or.inl hw_in_x
      -- Transitivity of subtree containment
      have hsubtree_trans : ∀ (u w : { v : V // v ∈ U }), w.1 ∈ subtree u → subtree w ⊆ subtree u := by
        intro u w hwu x hx
        obtain ⟨hxU, hw_in_x⟩ := (hmem_subtree w x).mp hx
        obtain ⟨_, hu_in_w⟩ := (hmem_subtree u w.1).mp hwu
        have htake : (rootPath ⟨x, hxU⟩).takeUntil w hw_in_x = rootPath w :=
          hrootPath_uniq w _ ((hrootPath_isPath ⟨x, hxU⟩).takeUntil hw_in_x)
        refine (hmem_subtree u x).mpr ⟨hxU, ?_⟩
        rw [← htake] at hu_in_w
        exact SimpleGraph.Walk.support_takeUntil_subset_support _ _ hu_in_w
      -- Proper strict containment for children
      have hsubtree_child_ssub : ∀ (u c : { v : V // v ∈ U }), c.1 ∈ children u →
          u.1 ∉ subtree c ∧ subtree c ⊂ subtree u := by
        intro u c hc
        obtain ⟨hadj, hcat⟩ := hchild_path u c hc
        have hcu : c.1 ∈ subtree u := by
          refine (hmem_subtree u c.1).mpr ⟨c.2, ?_⟩
          rw [hcat, SimpleGraph.Walk.support_concat, List.mem_append]
          exact Or.inl (SimpleGraph.Walk.end_mem_support _)
        have hnotu : u.1 ∉ subtree c := by
          intro hu_in_c
          obtain ⟨_, hc_in_u⟩ := (hmem_subtree c u.1).mp hu_in_c
          have hne : c ∉ (rootPath u).support :=
            hU.isAcyclic.ne_mem_support_of_support_of_adj_of_isPath
              (hrootPath_isPath c) (hrootPath_isPath u) hadj.symm
              (by rw [hcat, SimpleGraph.Walk.support_concat, List.mem_append]
                  exact Or.inl (SimpleGraph.Walk.end_mem_support _))
          exact hne hc_in_u
        refine ⟨hnotu, Finset.ssubset_iff_subset_ne.mpr ⟨hsubtree_trans u c hcu, ?_⟩⟩
        intro heq
        exact hnotu (heq ▸ hself_subtree u)
      -- Decomposition: x ∈ subtree u ∧ x ≠ u.1 → ∃! child c ∈ children u, x ∈ subtree c
      have hsubtree_decomp : ∀ (u : { v : V // v ∈ U }) (x : V),
          x ∈ subtree u → x ≠ u.1 →
          ∃! c : { v : V // v ∈ U }, c.1 ∈ children u ∧ x ∈ subtree c := by
        intro u x hxu hne
        obtain ⟨hxU, hu_in_x⟩ := (hmem_subtree u x).mp hxu
        obtain ⟨q, hq_def⟩ : ∃ q : (T.induce (U : Set V)).Walk u ⟨x, hxU⟩,
            q = (rootPath ⟨x, hxU⟩).dropUntil u hu_in_x := ⟨_, rfl⟩
        have hq_path : q.IsPath := hq_def ▸ (hrootPath_isPath ⟨x, hxU⟩).dropUntil hu_in_x
        have htake_u : (rootPath ⟨x, hxU⟩).takeUntil u hu_in_x = rootPath u :=
          hrootPath_uniq u _ ((hrootPath_isPath ⟨x, hxU⟩).takeUntil hu_in_x)
        have hspec : (rootPath u).append q = rootPath ⟨x, hxU⟩ := by
          rw [hq_def, ← htake_u]; exact SimpleGraph.Walk.take_spec _ hu_in_x
        cases q with
        | nil =>
          exact absurd rfl hne
        | @cons _ c _ huc_adj rest =>
          have hc_in_x : c ∈ (rootPath ⟨x, hxU⟩).support := by
            rw [← hspec, SimpleGraph.Walk.support_append, List.mem_append]
            right
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
            exact SimpleGraph.Walk.start_mem_support rest
          have hc_not_u : c ∉ (rootPath u).support := by
            intro hcu
            have hnodup := (hrootPath_isPath ⟨x, hxU⟩).support_nodup
            rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
            simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnodup
            have hdisj := List.nodup_append.mp hnodup
            exact hdisj.2.2 c hcu c (SimpleGraph.Walk.start_mem_support rest) rfl
          have hroot_c : rootPath c = (rootPath u).concat huc_adj :=
            (hrootPath_uniq c _ ((hrootPath_isPath u).concat hc_not_u huc_adj)).symm
          have hc_child : c.1 ∈ children u := by
            refine Finset.mem_filter.mpr ⟨c.2, huc_adj, c.2, ?_⟩
            rw [hroot_c, SimpleGraph.Walk.support_concat, List.mem_append]
            exact Or.inl (SimpleGraph.Walk.end_mem_support _)
          have hx_subc : x ∈ subtree c := (hmem_subtree c x).mpr ⟨hxU, hc_in_x⟩
          refine ⟨c, ⟨hc_child, hx_subc⟩, ?_⟩
          intro c' ⟨hc'_child, hx_subc'⟩
          obtain ⟨hadj', _⟩ := hchild_path u c' hc'_child
          obtain ⟨_, hc'_in_x⟩ := (hmem_subtree c' x).mp hx_subc'
          have hc'_in_q : c' ∈ (SimpleGraph.Walk.cons huc_adj rest).support := by
            rw [← hspec, SimpleGraph.Walk.support_append, List.mem_append] at hc'_in_x
            rcases hc'_in_x with hc'_in_u | hc'_in_qtail
            · exfalso
              have hnotu := (hsubtree_child_ssub u c' hc'_child).1
              exact hnotu ((hmem_subtree c' u.1).mpr ⟨u.2, hc'_in_u⟩)
            · exact List.mem_of_mem_tail hc'_in_qtail
          simpa using hU.isAcyclic.eq_snd_of_adj_start hq_path hadj' hc'_in_q
      -- Helper: if every vertex in subtree w has at most 1 active child (intersecting R),
      -- then there is a single simple path starting at w inside subtree w covering R ∩ subtree w.
      let activeChildren : { v : V // v ∈ U } → Finset V := fun u =>
        (children u).filter (fun c => ∃ hc : c ∈ U, (subtree ⟨c, hc⟩ ∩ R).Nonempty)
      have hsingle_path : ∀ (w : { v : V // v ∈ U }),
          (∀ z : { v : V // v ∈ U }, z.1 ∈ subtree w → (activeChildren z).card ≤ 1) →
          ∃ p : List V, IsSimplePath T p ∧ p.head? = some w.1 ∧
            (∀ v ∈ p, v ∈ subtree w) ∧ (∀ v ∈ subtree w ∩ R, v ∈ p) := by
        -- Strong induction on (subtree w).card
        have hstrong : ∀ (k : ℕ) (w : { v : V // v ∈ U }), (subtree w).card ≤ k →
            (∀ z : { v : V // v ∈ U }, z.1 ∈ subtree w → (activeChildren z).card ≤ 1) →
            ∃ p : List V, IsSimplePath T p ∧ p.head? = some w.1 ∧
              (∀ v ∈ p, v ∈ subtree w) ∧ (∀ v ∈ subtree w ∩ R, v ∈ p) := by
          intro k
          induction k with
          | zero =>
            intro w hk _
            exfalso
            have hpos : 0 < (subtree w).card := Finset.card_pos.mpr ⟨w.1, hself_subtree w⟩
            omega
          | succ k ihk =>
            intro w hwk hle1
            by_cases hact : (activeChildren w).Nonempty
            · obtain ⟨c₀, hc₀⟩ := hact
              have hc₀_child : c₀ ∈ children w := (Finset.mem_filter.mp hc₀).1
              have hc₀U : c₀ ∈ U := (Finset.mem_filter.mp hc₀_child).1
              have hc₀_adj : T.Adj w.1 c₀ := (Finset.mem_filter.mp hc₀_child).2.1
              have hssub := (hsubtree_child_ssub w ⟨c₀, hc₀U⟩ hc₀_child)
              have hcard_lt : (subtree ⟨c₀, hc₀U⟩).card ≤ k := by
                have := Finset.card_lt_card hssub.2; omega
              obtain ⟨q, hq_path, hq_head, hq_sub, hq_cov⟩ :=
                ihk ⟨c₀, hc₀U⟩ hcard_lt (fun z hz => hle1 z (hssub.2.1 hz))
              refine ⟨w.1 :: q, ?_, rfl, ?_, ?_⟩
              · refine ⟨List.cons_ne_nil w.1 q, List.nodup_cons.mpr ⟨fun hwq => hssub.1 (hq_sub w.1 hwq), hq_path.2.1⟩, ?_⟩
                rw [List.isChain_cons]
                refine ⟨?_, hq_path.2.2⟩
                intro y hy
                rw [hq_head, Option.mem_def, Option.some.injEq] at hy
                exact hy ▸ hc₀_adj
              · intro v hv
                rcases List.mem_cons.mp hv with rfl | hvq
                · exact hself_subtree w
                · exact hssub.2.1 (hq_sub v hvq)
              · intro v hv
                obtain ⟨hv_sub, hvR⟩ := Finset.mem_inter.mp hv
                by_cases hvw : v = w.1
                · exact hvw ▸ List.mem_cons_self
                · obtain ⟨c, ⟨hc_child, hv_subc⟩, _⟩ := hsubtree_decomp w v hv_sub hvw
                  have hc_act : c.1 ∈ activeChildren w :=
                    Finset.mem_filter.mpr ⟨hc_child, c.2, ⟨v, Finset.mem_inter.mpr ⟨hv_subc, hvR⟩⟩⟩
                  have hc_eq : c.1 = c₀ := by
                    have hle := hle1 w (hself_subtree w)
                    by_contra hne
                    have h2 : 2 ≤ (activeChildren w).card :=
                      Finset.one_lt_card.mpr ⟨c.1, hc_act, c₀, hc₀, hne⟩
                    omega
                  have hc_sub : c = ⟨c₀, hc₀U⟩ := Subtype.ext hc_eq
                  rw [hc_sub] at hv_subc
                  exact List.mem_cons_of_mem w.1 (hq_cov v (Finset.mem_inter.mpr ⟨hv_subc, hvR⟩))
            · rw [Finset.not_nonempty_iff_eq_empty] at hact
              refine ⟨[w.1], ⟨List.cons_ne_nil _ _, List.nodup_singleton _, List.isChain_singleton _⟩,
                rfl, fun v hv => (List.mem_singleton.mp hv) ▸ hself_subtree w, ?_⟩
              intro v hv
              obtain ⟨hv_sub, hvR⟩ := Finset.mem_inter.mp hv
              by_cases hvw : v = w.1
              · exact List.mem_singleton.mpr hvw
              · exfalso
                obtain ⟨c, ⟨hc_child, hv_subc⟩, _⟩ := hsubtree_decomp w v hv_sub hvw
                have hc_act : c.1 ∈ activeChildren w :=
                  Finset.mem_filter.mpr ⟨hc_child, c.2, ⟨v, Finset.mem_inter.mpr ⟨hv_subc, hvR⟩⟩⟩
                rw [hact] at hc_act
                exact Finset.notMem_empty _ hc_act
        exact fun w hw => hstrong (subtree w).card w (le_refl _) hw
      -- Helper: every subtree c (c ∈ children u) is connected inside U \ {u}
      have hsubtree_conn : ∀ (c : { v : V // v ∈ U }) (x y : V),
          x ∈ subtree c → y ∈ subtree c →
          ∃ w : T.Walk x y, ∀ z ∈ w.support, z ∈ subtree c := by
        intro c x y hx hy
        have hto_c : ∀ v, v ∈ subtree c →
            ∃ w : T.Walk c.1 v, ∀ z ∈ w.support, z ∈ subtree c := by
          intro v hv
          obtain ⟨hvU, hc_in_v⟩ := (hmem_subtree c v).mp hv
          let q := (rootPath ⟨v, hvU⟩).dropUntil c hc_in_v
          let f := (SimpleGraph.Embedding.induce (G := T) (U : Set V)).toHom
          let w : T.Walk (f c) (f ⟨v, hvU⟩) := q.map f
          refine ⟨w, ?_⟩
          intro z hz
          have hsm : w.support = List.map f q.support := SimpleGraph.Walk.support_map f q
          have hz' : z ∈ List.map f q.support := Eq.mp (congrArg (z ∈ ·) hsm) hz
          obtain ⟨a, ha_in_q, rfl⟩ := List.mem_map.mp hz'
          have ha_in_v : a ∈ (rootPath ⟨v, hvU⟩).support :=
            SimpleGraph.Walk.support_dropUntil_subset_support _ _ ha_in_q
          have htake_a : (rootPath ⟨v, hvU⟩).takeUntil a ha_in_v = rootPath a :=
            hrootPath_uniq a _ ((hrootPath_isPath ⟨v, hvU⟩).takeUntil ha_in_v)
          have htake_c : (rootPath ⟨v, hvU⟩).takeUntil c hc_in_v = rootPath c :=
            hrootPath_uniq c _ ((hrootPath_isPath ⟨v, hvU⟩).takeUntil hc_in_v)
          have hspec := SimpleGraph.Walk.take_spec (rootPath ⟨v, hvU⟩) hc_in_v
          -- Show c ∈ (rootPath a).support
          refine (hmem_subtree c a.1).mpr ⟨a.2, ?_⟩
          rw [← htake_a]
          -- If a = c, trivial; otherwise takeUntil c is a prefix of takeUntil a
          by_cases hac : a = c
          · subst hac; exact SimpleGraph.Walk.end_mem_support _
          · by_contra hc_not_a
            have hspec_a := SimpleGraph.Walk.take_spec (rootPath ⟨v, hvU⟩) ha_in_v
            have hc_in_dropa : c ∈ ((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).support := by
              have hmem := hc_in_v
              rw [← hspec_a, SimpleGraph.Walk.support_append, List.mem_append] at hmem
              rcases hmem with h1 | h2
              · exact absurd h1 hc_not_a
              · exact List.mem_of_mem_tail h2
            -- Then a appears strictly before c on rootPath v, contradicting a ∈ (dropUntil c).support
            have ha_not_in_tail : a ∉ ((rootPath ⟨v, hvU⟩).dropUntil c hc_in_v).support.tail := by
              have hnodup := (hrootPath_isPath ⟨v, hvU⟩).support_nodup
              rw [← hspec, SimpleGraph.Walk.support_append] at hnodup
              have hdisj := List.nodup_append.mp hnodup
              have ha_in_takec : a ∈ ((rootPath ⟨v, hvU⟩).takeUntil c hc_in_v).support := by
                have hwalk_c : ((rootPath ⟨v, hvU⟩).takeUntil a ha_in_v).append
                    (((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).takeUntil c hc_in_dropa) =
                    (rootPath ⟨v, hvU⟩).takeUntil c hc_in_v := by
                  have hsub_walk : ((rootPath ⟨v, hvU⟩).takeUntil a ha_in_v).append
                      (((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).takeUntil c hc_in_dropa) =
                      rootPath c := by
                    apply hrootPath_uniq c
                    rw [SimpleGraph.Walk.isPath_def]
                    have hpref : (((rootPath ⟨v, hvU⟩).takeUntil a ha_in_v).append
                        (((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).takeUntil c hc_in_dropa)).support <+:
                        (rootPath ⟨v, hvU⟩).support := by
                      conv_rhs => rw [← hspec_a]
                      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append]
                      have hp2 : (((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).takeUntil c hc_in_dropa).support.tail <+:
                          ((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).support.tail := by
                        have hsp2 := SimpleGraph.Walk.take_spec ((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v) hc_in_dropa
                        conv_rhs => rw [← hsp2]
                        rw [SimpleGraph.Walk.support_append]
                        cases hts : (((rootPath ⟨v, hvU⟩).dropUntil a ha_in_v).takeUntil c hc_in_dropa).support with
                        | nil => exact List.nil_prefix
                        | cons hd tl =>
                          simp only [List.cons_append, List.tail_cons]
                          exact List.prefix_append tl _
                      rcases hp2 with ⟨t, ht⟩
                      exact ⟨t, by rw [List.append_assoc, ht]⟩
                    exact (hrootPath_isPath ⟨v, hvU⟩).support_nodup.sublist hpref.sublist
                  exact hsub_walk.trans htake_c.symm
                rw [← hwalk_c, SimpleGraph.Walk.support_append, List.mem_append]
                exact Or.inl (SimpleGraph.Walk.end_mem_support _)
              exact fun ha_tl => hdisj.2.2 a ha_in_takec a ha_tl rfl
            have ha_eq_c : a = c := by
              dsimp only [q] at ha_in_q
              cases hq : ((rootPath ⟨v, hvU⟩).dropUntil c hc_in_v) with
              | nil =>
                simp only [hq, SimpleGraph.Walk.support_nil, List.mem_singleton] at ha_in_q
                exact ha_in_q
              | cons hadj' rest =>
                simp only [hq, SimpleGraph.Walk.support_cons, List.mem_cons] at ha_in_q
                simp only [hq, SimpleGraph.Walk.support_cons, List.tail_cons] at ha_not_in_tail
                exact ha_in_q.resolve_right ha_not_in_tail
            exact hac ha_eq_c
        obtain ⟨wx, hwx⟩ := hto_c x hx
        obtain ⟨wy, hwy⟩ := hto_c y hy
        refine ⟨wx.reverse.append wy, fun z hz => ?_⟩
        rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
        rcases hz with hz1 | hz2
        · exact hwx z (by simpa [SimpleGraph.Walk.support_reverse] using hz1)
        · exact hwy z (List.mem_of_mem_tail hz2)
      -- Split into Case 1 (no vertex has ≥ 2 active children) vs
      -- Case 2 (branching vertex of minimum subtree size)
      let branchVerts : Finset { v : V // v ∈ U } :=
        Finset.univ.filter (fun u => 2 ≤ (activeChildren u).card)
      by_cases hbranch : branchVerts.Nonempty
      · -- Case 2: pick u ∈ branchVerts minimizing (subtree u).card
        obtain ⟨u, hu_mem, hu_min⟩ :=
          Finset.exists_min_image branchVerts (fun w => (subtree w).card) hbranch
        have hu_ge2 : 2 ≤ (activeChildren u).card := (Finset.mem_filter.mp hu_mem).2
        -- Every active child c of u has a single downward path q_c starting at c covering R ∩ subtree c
        have hchild_paths : ∀ c ∈ activeChildren u,
            ∃ (hcU : c ∈ U) (q : List V),
              IsSimplePath T q ∧ q.head? = some c ∧
              (∀ v ∈ q, v ∈ subtree ⟨c, hcU⟩) ∧
              (∀ v ∈ subtree ⟨c, hcU⟩ ∩ R, v ∈ q) := by
          intro c hc
          have hc_child : c ∈ children u := (Finset.mem_filter.mp hc).1
          have hcU : c ∈ U := (Finset.mem_filter.mp hc_child).1
          have hssub := (hsubtree_child_ssub u ⟨c, hcU⟩ hc_child).2
          refine ⟨hcU, ?_⟩
          apply hsingle_path ⟨c, hcU⟩
          intro z hz
          by_contra hgt
          push_neg at hgt
          have hz_mem : z ∈ branchVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩
          have hle := hu_min z hz_mem
          have hz_ssub : subtree z ⊂ subtree u :=
            (hsubtree_trans ⟨c, hcU⟩ z hz).trans_ssubset hssub
          have hlt := Finset.card_lt_card hz_ssub
          omega
        -- Pick two distinct active children c₁, c₂ of u
        obtain ⟨c₁, hc₁, c₂, hc₂, hc₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < (activeChildren u).card)
        let qOf : ∀ c, c ∈ activeChildren u → List V := fun c hc => (hchild_paths c hc).choose_spec.choose
        have hqOf_spec : ∀ c (hc : c ∈ activeChildren u),
            IsSimplePath T (qOf c hc) ∧ (qOf c hc).head? = some c ∧
            (∀ v ∈ qOf c hc, v ∈ subtree ⟨c, (hchild_paths c hc).choose⟩) ∧
            (∀ v ∈ subtree ⟨c, (hchild_paths c hc).choose⟩ ∩ R, v ∈ qOf c hc) :=
          fun c hc => (hchild_paths c hc).choose_spec.choose_spec
        -- Join q₁.reverse ++ [u.1] ++ q₂ into a single simple path inside subtree u
        let q₁ := qOf c₁ hc₁
        let q₂ := qOf c₂ hc₂
        let qJoin : List V := q₁.reverse ++ u.1 :: q₂
        have hc₁_adj : T.Adj u.1 c₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₁).1).2.1
        have hc₂_adj : T.Adj u.1 c₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hc₂).1).2.1
        have hdisj_children : ∀ (a b : { v : V // v ∈ U }),
            a.1 ∈ children u → b.1 ∈ children u → a ≠ b → Disjoint (subtree a) (subtree b) := by
          intro a b ha hb hab
          rw [Finset.disjoint_left]
          intro x hxa hxb
          have hxu : x ∈ subtree u := (hsubtree_child_ssub u a ha).2.1 hxa
          have hne_u : x ≠ u.1 := fun h => (hsubtree_child_ssub u a ha).1 (h ▸ hxa)
          obtain ⟨c, _, huniq⟩ := hsubtree_decomp u x hxu hne_u
          exact hab ((huniq a ⟨ha, hxa⟩).trans (huniq b ⟨hb, hxb⟩).symm)
        have hqJoin_path : IsSimplePath T qJoin := by
          have hq1 := hqOf_spec c₁ hc₁
          have hq2 := hqOf_spec c₂ hc₂
          have hss1 := hsubtree_child_ssub u ⟨c₁, (hchild_paths c₁ hc₁).choose⟩ (Finset.mem_filter.mp hc₁).1
          have hss2 := hsubtree_child_ssub u ⟨c₂, (hchild_paths c₂ hc₂).choose⟩ (Finset.mem_filter.mp hc₂).1
          have hdisj12 : Disjoint (subtree ⟨c₁, (hchild_paths c₁ hc₁).choose⟩)
              (subtree ⟨c₂, (hchild_paths c₂ hc₂).choose⟩) :=
            hdisj_children ⟨c₁, (hchild_paths c₁ hc₁).choose⟩ ⟨c₂, (hchild_paths c₂ hc₂).choose⟩
              (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 (fun h => hc₁₂ (congrArg Subtype.val h))
          refine ⟨by simp [qJoin], ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨List.nodup_reverse.mpr hq1.1.2.1, List.nodup_cons.mpr ⟨fun hu2 => hss2.1 (hq2.2.2.1 u.1 hu2), hq2.1.2.1⟩, ?_⟩
            intro x hx y hy rfl
            rw [List.mem_reverse] at hx
            rcases List.mem_cons.mp hy with rfl | hy2
            · exact hss1.1 (hq1.2.2.1 _ hx)
            · exact Finset.disjoint_left.mp hdisj12 (hq1.2.2.1 _ hx) (hq2.2.2.1 _ hy2)
          · rw [List.isChain_append]
            refine ⟨?_, ?_, ?_⟩
            · rw [List.isChain_reverse]
              have : (fun a b => T.Adj b a) = T.Adj := by
                funext a b; exact propext (T.adj_comm b a)
              rw [this]; exact hq1.1.2.2
            · rw [List.isChain_cons]
              refine ⟨?_, hq2.1.2.2⟩
              intro y hy
              rw [hq2.2.1, Option.mem_def, Option.some.injEq] at hy
              exact hy ▸ hc₂_adj
            · intro x hx y hy
              rw [List.getLast?_reverse, hq1.2.1, Option.mem_def, Option.some.injEq] at hx
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              rw [← hx, ← hy]
              exact hc₁_adj.symm
        let restAct : Finset V := (activeChildren u).erase c₁ |>.erase c₂
        have hrest_card : restAct.card + 2 = (activeChildren u).card := by
          have hc2_in : c₂ ∈ (activeChildren u).erase c₁ := Finset.mem_erase.mpr ⟨hc₁₂.symm, hc₂⟩
          rw [Finset.card_erase_of_mem hc2_in, Finset.card_erase_of_mem hc₁]
          omega
        let restPaths : Finset (List V) :=
          restAct.attach.image (fun x => qOf x.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)))
        have hrestPaths_card : restPaths.card = restAct.card := by
          rw [Finset.card_image_of_injOn, Finset.card_attach]
          intro a _ b _ heq
          have ha_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a.2)
          have hb_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b.2)
          have ha_head := (hqOf_spec a.1 ha_act).2.1
          have hb_head := (hqOf_spec b.1 hb_act).2.1
          have : some a.1 = some b.1 := ha_head.symm.trans ((congrArg List.head? heq).trans hb_head)
          exact Subtype.ext (Option.some.inj this)
        let Pu : Finset (List V) := insert qJoin restPaths
        have hqJoin_not_rest : qJoin ∉ restPaths := by
          intro hmem
          obtain ⟨x, _, hx_eq⟩ := Finset.mem_image.mp hmem
          have hx_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)
          have hu_in_qJoin : u.1 ∈ qJoin := by simp [qJoin]
          rw [← hx_eq] at hu_in_qJoin
          have hssx := hsubtree_child_ssub u ⟨x.1, (hchild_paths x.1 hx_act).choose⟩ (Finset.mem_filter.mp hx_act).1
          exact hssx.1 ((hqOf_spec x.1 hx_act).2.2.1 u.1 hu_in_qJoin)
        have hPu_card : Pu.card + 1 = (activeChildren u).card := by
          rw [Finset.card_insert_of_notMem hqJoin_not_rest, hrestPaths_card]
          omega
        have hPu_in_sub : ∀ p ∈ Pu, ∀ v ∈ p, v ∈ subtree u := by
          intro p hp v hv
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · simp only [qJoin, List.mem_append, List.mem_reverse, List.mem_cons] at hv
            rcases hv with hv1 | rfl | hv2
            · exact (hsubtree_child_ssub u _ (Finset.mem_filter.mp hc₁).1).2.1 ((hqOf_spec c₁ hc₁).2.2.1 v hv1)
            · exact hself_subtree u
            · exact (hsubtree_child_ssub u _ (Finset.mem_filter.mp hc₂).1).2.1 ((hqOf_spec c₂ hc₂).2.2.1 v hv2)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp'
            have hx_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)
            exact (hsubtree_child_ssub u _ (Finset.mem_filter.mp hx_act).1).2.1 ((hqOf_spec x.1 hx_act).2.2.1 v hv)
        have hPu_path : ∀ p ∈ Pu, IsSimplePath T p := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · exact hqJoin_path
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp'
            exact (hqOf_spec x.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2))).1
        have hPu_disj : ∀ p₁ ∈ Pu, ∀ p₂ ∈ Pu, p₁ ≠ p₂ → ∀ v, v ∈ p₁ → v ∉ p₂ := by
          intro p₁ hp₁ p₂ hp₂ hne v hv₁ hv₂
          rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
            rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
          · exact hne rfl
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp₂'
            have hx_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)
            have hx_ne2 : x.1 ≠ c₂ := (Finset.mem_erase.mp x.2).1
            have hx_ne1 : x.1 ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.2)).1
            have hvx := (hqOf_spec x.1 hx_act).2.2.1 v hv₂
            simp only [qJoin, List.mem_append, List.mem_reverse, List.mem_cons] at hv₁
            rcases hv₁ with hv1 | rfl | hv2
            · exact Finset.disjoint_left.mp
                (hdisj_children ⟨c₁, _⟩ ⟨x.1, _⟩ (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hx_act).1
                  (fun h => hx_ne1 (congrArg Subtype.val h).symm))
                ((hqOf_spec c₁ hc₁).2.2.1 v hv1) hvx
            · exact (hsubtree_child_ssub u _ (Finset.mem_filter.mp hx_act).1).1 hvx
            · exact Finset.disjoint_left.mp
                (hdisj_children ⟨c₂, _⟩ ⟨x.1, _⟩ (Finset.mem_filter.mp hc₂).1 (Finset.mem_filter.mp hx_act).1
                  (fun h => hx_ne2 (congrArg Subtype.val h).symm))
                ((hqOf_spec c₂ hc₂).2.2.1 v hv2) hvx
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp₁'
            have hx_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)
            have hx_ne2 : x.1 ≠ c₂ := (Finset.mem_erase.mp x.2).1
            have hx_ne1 : x.1 ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.2)).1
            have hvx := (hqOf_spec x.1 hx_act).2.2.1 v hv₁
            simp only [qJoin, List.mem_append, List.mem_reverse, List.mem_cons] at hv₂
            rcases hv₂ with hv1 | rfl | hv2
            · exact Finset.disjoint_left.mp
                (hdisj_children ⟨x.1, _⟩ ⟨c₁, _⟩ (Finset.mem_filter.mp hx_act).1 (Finset.mem_filter.mp hc₁).1
                  (fun h => hx_ne1 (congrArg Subtype.val h)))
                hvx ((hqOf_spec c₁ hc₁).2.2.1 v hv1)
            · exact (hsubtree_child_ssub u _ (Finset.mem_filter.mp hx_act).1).1 hvx
            · exact Finset.disjoint_left.mp
                (hdisj_children ⟨x.1, _⟩ ⟨c₂, _⟩ (Finset.mem_filter.mp hx_act).1 (Finset.mem_filter.mp hc₂).1
                  (fun h => hx_ne2 (congrArg Subtype.val h)))
                hvx ((hqOf_spec c₂ hc₂).2.2.1 v hv2)
          · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp₁'
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hp₂'
            have hx_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)
            have hy_act := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y.2)
            have hxy : x.1 ≠ y.1 := fun h => hne (by
              have : x = y := Subtype.ext h
              subst this; rfl)
            exact Finset.disjoint_left.mp
              (hdisj_children ⟨x.1, _⟩ ⟨y.1, _⟩ (Finset.mem_filter.mp hx_act).1 (Finset.mem_filter.mp hy_act).1
                (fun h => hxy (congrArg (fun z : { v : V // v ∈ U } => z.1) h)))
              ((hqOf_spec x.1 hx_act).2.2.1 v hv₁) ((hqOf_spec y.1 hy_act).2.2.1 v hv₂)
        have hPu_cov : ∀ v ∈ subtree u ∩ R, ∃ p ∈ Pu, v ∈ p := by
          intro v hv
          obtain ⟨hv_sub, hvR⟩ := Finset.mem_inter.mp hv
          by_cases hvu : v = u.1
          · exact ⟨qJoin, Finset.mem_insert_self _ _, by simp [qJoin, hvu]⟩
          · obtain ⟨c, ⟨hc_child, hv_subc⟩, _⟩ := hsubtree_decomp u v hv_sub hvu
            have hc_act : c.1 ∈ activeChildren u :=
              Finset.mem_filter.mpr ⟨hc_child, c.2, ⟨v, Finset.mem_inter.mpr ⟨hv_subc, hvR⟩⟩⟩
            by_cases h1 : c.1 = c₁
            · have : c = ⟨c₁, (hchild_paths c₁ hc₁).choose⟩ := Subtype.ext h1
              rw [this] at hv_subc
              have hvq := (hqOf_spec c₁ hc₁).2.2.2 v (Finset.mem_inter.mpr ⟨hv_subc, hvR⟩)
              exact ⟨qJoin, Finset.mem_insert_self _ _, by simp [qJoin, q₁, hvq]⟩
            · by_cases h2 : c.1 = c₂
              · have : c = ⟨c₂, (hchild_paths c₂ hc₂).choose⟩ := Subtype.ext h2
                rw [this] at hv_subc
                have hvq := (hqOf_spec c₂ hc₂).2.2.2 v (Finset.mem_inter.mpr ⟨hv_subc, hvR⟩)
                exact ⟨qJoin, Finset.mem_insert_self _ _, by simp [qJoin, q₂, hvq]⟩
              · have hc_rest : c.1 ∈ restAct :=
                  Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hc_act⟩⟩
                have hc_eq : c = ⟨c.1, (hchild_paths c.1 hc_act).choose⟩ := rfl
                have hvq := (hqOf_spec c.1 hc_act).2.2.2 v (Finset.mem_inter.mpr ⟨hv_subc, hvR⟩)
                exact ⟨qOf c.1 hc_act,
                  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨c.1, hc_rest⟩, Finset.mem_attach _ _, rfl⟩),
                  hvq⟩
        -- Child components Ku = { subtree c | c ∈ activeChildren u }
        let Ku : Finset (Finset V) :=
          (activeChildren u).attach.image (fun x => subtree ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1⟩)
        have hKu_card : Ku.card = (activeChildren u).card := by
          rw [Finset.card_image_of_injOn, Finset.card_attach]
          intro a _ b _ heq
          dsimp only at heq
          by_contra hne
          have hdisj := hdisj_children
            ⟨a.1, (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).1⟩
            ⟨b.1, (Finset.mem_filter.mp (Finset.mem_filter.mp b.2).1).1⟩
            (Finset.mem_filter.mp a.2).1 (Finset.mem_filter.mp b.2).1
            (fun h => hne (Subtype.ext (congrArg (fun z : { v : V // v ∈ U } => z.1) h)))
          have ha_mem := hself_subtree ⟨a.1, (Finset.mem_filter.mp (Finset.mem_filter.mp a.2).1).1⟩
          exact Finset.disjoint_left.mp hdisj ha_mem (heq ▸ ha_mem)
        -- Helper: for any S' ⊆ U \ subtree u, every C ∈ Ku is a component of T[U] - insert u.1 S'
        let U' : Finset V := U \ subtree u
        have hchild_is_comp : ∀ (S' : Finset V), S' ⊆ U' → ∀ C ∈ Ku,
            IsSubtreeComponentMeeting T U (insert u.1 S') R C := by
          intro S' hS' C hCKu
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCKu
          set c : { v : V // v ∈ U } := ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1⟩
          have hc_child : c.1 ∈ children u := (Finset.mem_filter.mp x.2).1
          have hss := hsubtree_child_ssub u c hc_child
          have hdisjS : ∀ v ∈ subtree c, v ∉ insert u.1 S' := by
            intro v hvc hvS
            rcases Finset.mem_insert.mp hvS with rfl | hvS'
            · exact hss.1 hvc
            · exact (Finset.mem_sdiff.mp (hS' hvS')).2 (hss.2.1 hvc)
          refine ⟨hsubtree_sub c, ?_, hdisjS, ?_, ?_⟩
          · obtain ⟨_, v₀, hv₀⟩ := (Finset.mem_filter.mp x.2).2
            exact ⟨v₀, (Finset.mem_inter.mp hv₀).1, (Finset.mem_inter.mp hv₀).2⟩
          · intro a ha b hb
            obtain ⟨w, hw⟩ := hsubtree_conn c a b ha hb
            exact ⟨w, fun z hz => ⟨hsubtree_sub c (hw z hz), hdisjS z (hw z hz)⟩⟩
          · intro a ha b hbU hb_notS hadj
            by_contra hb_notc
            have hac : a = c.1 := hboundary c a b ha hbU hb_notc hadj
            subst hac
            -- b is adjacent to c outside subtree c; in a tree its unique neighbor outside subtree c is u!
            obtain ⟨hadj_uc, hcat⟩ := hchild_path u c hc_child
            have hb_eq_u : b = u.1 := by
              have hcb : (T.induce (U : Set V)).Adj c ⟨b, hbU⟩ := hadj
              have hb_in_c : (⟨b, hbU⟩ : { v : V // v ∈ U }) ∈ (rootPath c).support := by
                by_contra hb_not_in
                have hpath_b : rootPath ⟨b, hbU⟩ = (rootPath c).concat hcb :=
                  (hrootPath_uniq ⟨b, hbU⟩ _ ((hrootPath_isPath c).concat hb_not_in hcb)).symm
                exact hb_notc ((hmem_subtree c b).mpr ⟨hbU, by
                  rw [hpath_b, SimpleGraph.Walk.support_concat, List.mem_append]
                  exact Or.inl (SimpleGraph.Walk.end_mem_support _)⟩)
              have hpen := hU.isAcyclic.eq_penultimate_of_adj_end (hrootPath_isPath c) hcb hb_in_c
              have hpen_u := hU.isAcyclic.eq_penultimate_of_adj_end (hrootPath_isPath c) hadj_uc.symm
                (by rw [hcat, SimpleGraph.Walk.support_concat, List.mem_append]
                    exact Or.inl (SimpleGraph.Walk.end_mem_support _))
              exact congrArg Subtype.val (hpen.trans hpen_u.symm)
            exact hb_notS (hb_eq_u ▸ Finset.mem_insert_self u.1 S')
        -- Subcase 2a: u = r (so U' = ∅) vs Subcase 2b: u ≠ r (recurse on U')
        by_cases hur : u = r
        · subst hur
          have hsub_all : subtree u = U := by
            ext x
            rw [hmem_subtree u x]
            exact ⟨fun h => h.1, fun hx => ⟨hx, SimpleGraph.Walk.start_mem_support _⟩⟩
          refine ⟨Pu, {u.1}, Ku, by simp [u.2], ⟨⟨hPu_path, hPu_disj, ?_⟩, fun p hp v hv => hsubtree_sub u (hPu_in_sub p hp v hv)⟩,
            ?_, by rw [hKu_card, Finset.card_singleton]; exact hPu_card.symm⟩
          · intro v hvR
            exact hPu_cov v (Finset.mem_inter.mpr ⟨hsub_all.symm ▸ hRU hvR, hvR⟩)
          · intro C
            constructor
            · intro hCKu
              simpa using hchild_is_comp ∅ (Finset.empty_subset _) C hCKu
            · intro hC
              obtain ⟨v₀, hv₀C, hv₀R⟩ := hC.2.1
              have hv₀_neu : v₀ ≠ u.1 := fun h => hC.2.2.1 v₀ hv₀C (Finset.mem_singleton.mpr h)
              obtain ⟨c, ⟨hc_child, hv₀_subc⟩, _⟩ := hsubtree_decomp u v₀ (hsub_all.symm ▸ hC.1 hv₀C) hv₀_neu
              have hc_act : c.1 ∈ activeChildren u :=
                Finset.mem_filter.mpr ⟨hc_child, c.2, ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_subc, hv₀R⟩⟩⟩
              have hC_subc : C = subtree c := by
                have hcomp_c : IsSubtreeComponentMeeting T U {u.1} R (subtree c) :=
                  hchild_is_comp ∅ (Finset.empty_subset _) (subtree c)
                    (Finset.mem_image.mpr ⟨⟨c.1, hc_act⟩, Finset.mem_attach _ _, rfl⟩)
                ext y
                constructor
                · intro hyC
                  obtain ⟨w, hw⟩ := hC.2.2.2.1 v₀ hv₀C y hyC
                  -- walk inside U \ {u} from v₀ ∈ subtree c stays in subtree c
                  have : ∀ (a b : V) (w' : T.Walk a b), a ∈ subtree c →
                      (∀ z ∈ w'.support, z ∈ U ∧ z ∉ ({u.1} : Finset V)) → b ∈ subtree c := by
                    intro a b w'
                    induction w' with
                    | nil => intro ha _; exact ha
                    | @cons p q s hadj' rest ihr =>
                      intro hp hw'
                      have hqU : q ∈ U := (hw' q (by simp)).1
                      have hqS : q ∉ ({u.1} : Finset V) := (hw' q (by simp)).2
                      exact ihr (hcomp_c.2.2.2.2 p hp q hqU hqS hadj')
                        (fun z hz => hw' z (List.mem_cons_of_mem p hz))
                  exact this v₀ y w hv₀_subc hw
                · intro hyc
                  obtain ⟨w, hw⟩ := hcomp_c.2.2.2.1 v₀ hv₀_subc y hyc
                  have : ∀ (a b : V) (w' : T.Walk a b), a ∈ C →
                      (∀ z ∈ w'.support, z ∈ U ∧ z ∉ ({u.1} : Finset V)) → b ∈ C := by
                    intro a b w'
                    induction w' with
                    | nil => intro ha _; exact ha
                    | @cons p q s hadj' rest ihr =>
                      intro hp hw'
                      exact ihr (hC.2.2.2.2 p hp q (hw' q (by simp)).1 (hw' q (by simp)).2 hadj')
                        (fun z hz => hw' z (List.mem_cons_of_mem p hz))
                  exact this v₀ y w hv₀C hw
              rw [hC_subc]
              exact Finset.mem_image.mpr ⟨⟨c.1, hc_act⟩, Finset.mem_attach _ _, rfl⟩
        · -- Subcase 2b: u ≠ r, so r ∈ U' = U \ subtree u and T[U'] is a smaller tree
          have hrU' : r.1 ∈ U' := by
            refine Finset.mem_sdiff.mpr ⟨r.2, ?_⟩
            intro hru
            obtain ⟨_, hu_in_r⟩ := (hmem_subtree u r.1).mp hru
            have hrnil : rootPath r = SimpleGraph.Walk.nil :=
              (hrootPath_uniq r SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm
            rw [hrnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hu_in_r
            exact hur hu_in_r
          have hU'_tree : (T.induce (U' : Set V)).IsTree := by
            haveI : Nonempty { v : V // v ∈ U' } := ⟨⟨r.1, hrU'⟩⟩
            refine ⟨SimpleGraph.Connected.mk ?_, hU.isAcyclic.comap
              ⟨fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩, fun h => h⟩
              (fun a b h => Subtype.ext (congrArg (fun z : { v : V // v ∈ U } => z.1) h))⟩
            intro x y
            have hto_r : ∀ a : { v : V // v ∈ U' }, (T.induce (U' : Set V)).Reachable ⟨r.1, hrU'⟩ a := by
              intro a
              have haU : a.1 ∈ U := (Finset.mem_sdiff.mp a.2).1
              have hall_U' : ∀ z ∈ (rootPath ⟨a.1, haU⟩).support, z.1 ∈ U' := by
                intro z hz
                refine Finset.mem_sdiff.mpr ⟨z.2, ?_⟩
                intro hzu
                obtain ⟨_, hu_in_z⟩ := (hmem_subtree u z.1).mp hzu
                have htake := hrootPath_uniq z _ ((hrootPath_isPath ⟨a.1, haU⟩).takeUntil hz)
                rw [← htake] at hu_in_z
                have hu_in_a := SimpleGraph.Walk.support_takeUntil_subset_support _ _ hu_in_z
                exact (Finset.mem_sdiff.mp a.2).2 ((hmem_subtree u a.1).mpr ⟨haU, hu_in_a⟩)
              -- Lift rootPath ⟨a.1, haU⟩ into T[U']
              have hlift : ∀ (v₁ v₂ : { v : V // v ∈ U }) (w : (T.induce (U : Set V)).Walk v₁ v₂)
                  (hv₁ : v₁.1 ∈ U') (hv₂ : v₂.1 ∈ U'),
                  (∀ z ∈ w.support, z.1 ∈ U') →
                  (T.induce (U' : Set V)).Reachable ⟨v₁.1, hv₁⟩ ⟨v₂.1, hv₂⟩ := by
                intro v₁ v₂ w
                induction w with
                | nil => intro hv₁ hv₂ _; exact SimpleGraph.Reachable.refl _
                | @cons p q s hadj' rest ihr =>
                  intro hp hs hw
                  have hq : q.1 ∈ U' := hw q (by simp)
                  have hadj_U' : (T.induce (U' : Set V)).Adj ⟨p.1, hp⟩ ⟨q.1, hq⟩ := hadj'
                  exact SimpleGraph.Adj.reachable hadj_U' |>.trans
                    (ihr hq hs (fun z hz => hw z (List.mem_cons_of_mem p hz)))
              exact hlift r ⟨a.1, haU⟩ (rootPath ⟨a.1, haU⟩) hrU' a.2 hall_U'
            exact (hto_r x).symm.trans (hto_r y)
          have hU'_card : U'.card ≤ m := by
            have hlt : U'.card < U.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
                have hu_in : u.1 ∈ U' := by rw [heq]; exact u.2
                exact (Finset.mem_sdiff.mp hu_in).2 (hself_subtree u)⟩)
            omega
          let R' : Finset V := R ∩ U'
          obtain ⟨P', S', K', hS'U', hP'_sub, hK'_spec, hcard'⟩ :=
            ih U' R' hU'_card hU'_tree Finset.inter_subset_right
          have hdisj_PP : Disjoint P' Pu := by
            rw [Finset.disjoint_left]
            intro p hp' hpu
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p (hPu_path p hpu).1
            exact (Finset.mem_sdiff.mp (hP'_sub.2 p hp' x hx)).2 (hPu_in_sub p hpu x hx)
          have hu_not_S' : u.1 ∉ S' := fun h => (Finset.mem_sdiff.mp (hS'U' h)).2 (hself_subtree u)
          have hdisj_KK : Disjoint K' Ku := by
            rw [Finset.disjoint_left]
            intro C hCK' hCKu
            have hM' := (hK'_spec C).mp hCK'
            obtain ⟨v₀, hv₀C, _⟩ := hM'.2.1
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hCKu
            have hss := hsubtree_child_ssub u
              ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).1⟩
              (Finset.mem_filter.mp x.2).1
            exact (Finset.mem_sdiff.mp (hM'.1 hv₀C)).2 (hss.2.1 hv₀C)
          refine ⟨P' ∪ Pu, insert u.1 S', K' ∪ Ku,
            Finset.insert_subset_iff.mpr ⟨u.2, hS'U'.trans Finset.sdiff_subset⟩,
            ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
          · intro p hp
            rcases Finset.mem_union.mp hp with hp' | hpu
            · exact hP'_sub.1.1 p hp'
            · exact hPu_path p hpu
          · intro p₁ hp₁ p₂ hp₂ hne v hv₁ hv₂
            rcases Finset.mem_union.mp hp₁ with h1 | h1 <;> rcases Finset.mem_union.mp hp₂ with h2 | h2
            · exact hP'_sub.1.2.1 p₁ h1 p₂ h2 hne v hv₁ hv₂
            · exact (Finset.mem_sdiff.mp (hP'_sub.2 p₁ h1 v hv₁)).2 (hPu_in_sub p₂ h2 v hv₂)
            · exact (Finset.mem_sdiff.mp (hP'_sub.2 p₂ h2 v hv₂)).2 (hPu_in_sub p₁ h1 v hv₁)
            · exact hPu_disj p₁ h1 p₂ h2 hne v hv₁ hv₂
          · intro v hvR
            by_cases hv_sub : v ∈ subtree u
            · obtain ⟨p, hp, hvp⟩ := hPu_cov v (Finset.mem_inter.mpr ⟨hv_sub, hvR⟩)
              exact ⟨p, Finset.mem_union_right P' hp, hvp⟩
            · have hvR' : v ∈ R' := Finset.mem_inter.mpr ⟨hvR, Finset.mem_sdiff.mpr ⟨hRU hvR, hv_sub⟩⟩
              obtain ⟨p, hp, hvp⟩ := hP'_sub.1.2.2 v hvR'
              exact ⟨p, Finset.mem_union_left Pu hp, hvp⟩
          · intro p hp v hv
            rcases Finset.mem_union.mp hp with hp' | hpu
            · exact Finset.sdiff_subset (hP'_sub.2 p hp' v hv)
            · exact hsubtree_sub u (hPu_in_sub p hpu v hv)
          · -- Exact characterization of K' ∪ Ku as components of T[U] - insert u.1 S' meeting R
            intro C
            rw [Finset.mem_union, hK'_spec C]
            constructor
            · rintro (hM' | hCKu)
              · refine ⟨hM'.1.trans Finset.sdiff_subset,
                  let ⟨v₀, hv₀C, hv₀R'⟩ := hM'.2.1; ⟨v₀, hv₀C, (Finset.mem_inter.mp hv₀R').1⟩,
                  fun v hvC hvS => by
                    rcases Finset.mem_insert.mp hvS with rfl | hvS'
                    · exact (Finset.mem_sdiff.mp (hM'.1 hvC)).2 (hself_subtree u)
                    · exact hM'.2.2.1 v hvC hvS',
                  fun a ha b hb => by
                    obtain ⟨w, hw⟩ := hM'.2.2.2.1 a ha b hb
                    refine ⟨w, fun z hz => ⟨Finset.sdiff_subset (hw z hz).1, ?_⟩⟩
                    intro hzS
                    rcases Finset.mem_insert.mp hzS with hzu | hzS'
                    · exact (Finset.mem_sdiff.mp (hw z hz).1).2 (hzu ▸ hself_subtree u)
                    · exact (hw z hz).2 hzS',
                  fun a ha b hbU hb_notS hadj => ?_⟩
                have hb_neu : b ≠ u.1 := fun h => hb_notS (h ▸ Finset.mem_insert_self u.1 S')
                have hbU' : b ∈ U' := by
                  refine Finset.mem_sdiff.mpr ⟨hbU, ?_⟩
                  intro hb_sub
                  have hba := hboundary u b a hb_sub (Finset.sdiff_subset (hM'.1 ha))
                    (Finset.mem_sdiff.mp (hM'.1 ha)).2 hadj.symm
                  exact hb_neu hba
                exact hM'.2.2.2.2 a ha b hbU' (fun h => hb_notS (Finset.mem_insert_of_mem h)) hadj
              · exact hchild_is_comp S' hS'U' C hCKu
            · intro hC
              obtain ⟨v₀, hv₀C, hv₀R⟩ := hC.2.1
              by_cases hv₀_sub : v₀ ∈ subtree u
              · right
                have hv₀_neu : v₀ ≠ u.1 := fun h => hC.2.2.1 v₀ hv₀C (h ▸ Finset.mem_insert_self u.1 S')
                obtain ⟨c, ⟨hc_child, hv₀_subc⟩, _⟩ := hsubtree_decomp u v₀ hv₀_sub hv₀_neu
                have hc_act : c.1 ∈ activeChildren u :=
                  Finset.mem_filter.mpr ⟨hc_child, c.2, ⟨v₀, Finset.mem_inter.mpr ⟨hv₀_subc, hv₀R⟩⟩⟩
                have hCKu_c : subtree c ∈ Ku :=
                  Finset.mem_image.mpr ⟨⟨c.1, hc_act⟩, Finset.mem_attach _ _, rfl⟩
                have hcomp_c := hchild_is_comp S' hS'U' (subtree c) hCKu_c
                have hC_eq : C = subtree c := by
                  ext y
                  constructor
                  · intro hyC
                    obtain ⟨w, hw⟩ := hC.2.2.2.1 v₀ hv₀C y hyC
                    have : ∀ (a b : V) (w' : T.Walk a b), a ∈ subtree c →
                        (∀ z ∈ w'.support, z ∈ U ∧ z ∉ insert u.1 S') → b ∈ subtree c := by
                      intro a b w'
                      induction w' with
                      | nil => intro ha _; exact ha
                      | @cons p q s hadj' rest ihr =>
                        intro hp hw'
                        exact ihr (hcomp_c.2.2.2.2 p hp q (hw' q (by simp)).1 (hw' q (by simp)).2 hadj')
                          (fun z hz => hw' z (List.mem_cons_of_mem p hz))
                    exact this v₀ y w hv₀_subc hw
                  · intro hyc
                    obtain ⟨w, hw⟩ := hcomp_c.2.2.2.1 v₀ hv₀_subc y hyc
                    have : ∀ (a b : V) (w' : T.Walk a b), a ∈ C →
                        (∀ z ∈ w'.support, z ∈ U ∧ z ∉ insert u.1 S') → b ∈ C := by
                      intro a b w'
                      induction w' with
                      | nil => intro ha _; exact ha
                      | @cons p q s hadj' rest ihr =>
                        intro hp hw'
                        exact ihr (hC.2.2.2.2 p hp q (hw' q (by simp)).1 (hw' q (by simp)).2 hadj')
                          (fun z hz => hw' z (List.mem_cons_of_mem p hz))
                    exact this v₀ y w hv₀C hw
                exact hC_eq ▸ hCKu_c
              · left
                -- C lies entirely inside U' because no walk avoiding u crosses into subtree u
                have hwalk_U' : ∀ (a b : V) (w : T.Walk a b), a ∈ U' →
                    (∀ z ∈ w.support, z ∈ U ∧ z ∉ insert u.1 S') → ∀ z ∈ w.support, z ∈ U' := by
                  intro a b w
                  induction w with
                  | nil =>
                    intro ha _ z hz
                    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
                    exact hz ▸ ha
                  | @cons p q s hadj' rest ihr =>
                    intro hp hw z hz
                    rcases List.mem_cons.mp hz with rfl | hz'
                    · exact hp
                    · have hqU' : q ∈ U' := by
                        refine Finset.mem_sdiff.mpr ⟨(hw q (by simp)).1, ?_⟩
                        intro hq_sub
                        have hqp := hboundary u q p hq_sub (Finset.sdiff_subset hp)
                          (Finset.mem_sdiff.mp hp).2 hadj'.symm
                        exact (hw q (by simp)).2 (hqp ▸ Finset.mem_insert_self u.1 S')
                      exact ihr hqU' (fun x hx => hw x (List.mem_cons_of_mem p hx)) z hz'
                have hCU' : C ⊆ U' := by
                  intro y hyC
                  obtain ⟨w, hw⟩ := hC.2.2.2.1 v₀ hv₀C y hyC
                  exact hwalk_U' v₀ y w (Finset.mem_sdiff.mpr ⟨hC.1 hv₀C, hv₀_sub⟩) hw y
                    (SimpleGraph.Walk.end_mem_support w)
                refine ⟨hCU', ⟨v₀, hv₀C, Finset.mem_inter.mpr ⟨hv₀R, hCU' hv₀C⟩⟩,
                  fun v hvC hvS' => hC.2.2.1 v hvC (Finset.mem_insert_of_mem hvS'),
                  fun a ha b hb => by
                    obtain ⟨w, hw⟩ := hC.2.2.2.1 a ha b hb
                    exact ⟨w, fun z hz => ⟨hwalk_U' a b w (hCU' ha) hw z hz,
                      fun hzS' => (hw z hz).2 (Finset.mem_insert_of_mem hzS')⟩⟩,
                  fun a ha b hbU' hb_notS' hadj =>
                    hC.2.2.2.2 a ha b (Finset.sdiff_subset hbU') (fun hbS => by
                      rcases Finset.mem_insert.mp hbS with rfl | hbS'
                      · exact (Finset.mem_sdiff.mp hbU').2 (hself_subtree u)
                      · exact hb_notS' hbS') hadj⟩
          · rw [Finset.card_union_of_disjoint hdisj_KK, Finset.card_union_of_disjoint hdisj_PP,
                Finset.card_insert_of_notMem hu_not_S', hcard', hKu_card]
            omega
      · -- Case 1: every vertex in U has at most 1 active child -> single path from r, S = ∅
        have hall_le1 : ∀ z : { v : V // v ∈ U }, z.1 ∈ subtree r → (activeChildren z).card ≤ 1 := by
          intro z _
          by_contra hgt
          push_neg at hgt
          exact hbranch ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, by omega⟩⟩
        obtain ⟨p, hp_path, _, hp_sub, hp_cov⟩ := hsingle_path r hall_le1
        have hsub_all : subtree r = U := by
          ext x
          rw [hmem_subtree r x]
          exact ⟨fun h => h.1, fun hx => ⟨hx, SimpleGraph.Walk.start_mem_support _⟩⟩
        refine ⟨{p}, ∅, {U}, Finset.empty_subset U,
          ⟨⟨by simp [hp_path], by simp, fun v hvR =>
            ⟨p, Finset.mem_singleton_self p, hp_cov v (Finset.mem_inter.mpr ⟨hsub_all.symm ▸ hRU hvR, hvR⟩)⟩⟩,
            fun q hq v hv => by rw [Finset.mem_singleton.mp hq] at hv; exact hsubtree_sub r (hp_sub v hv)⟩,
          ?_, by simp⟩
        intro C
        rw [Finset.mem_singleton]
        constructor
        · intro hCU
          rw [hCU]
          obtain ⟨v₀, hv₀R⟩ := hRne
          refine ⟨Finset.Subset.refl U, ⟨v₀, hRU hv₀R, hv₀R⟩, by simp, ?_, fun _ _ _ hb _ _ => hb⟩
          intro a ha b hb
          obtain ⟨w, hw⟩ := hsubtree_conn r a b (hsub_all.symm ▸ ha) (hsub_all.symm ▸ hb)
          exact ⟨w, fun z hz => ⟨hsub_all ▸ hw z hz, Finset.notMem_empty z⟩⟩
        · intro hC
          obtain ⟨v₀, hv₀C, _⟩ := hC.2.1
          apply Finset.Subset.antisymm hC.1
          intro y hyU
          obtain ⟨w, hw⟩ := hsubtree_conn r v₀ y (hsub_all.symm ▸ hC.1 hv₀C) (hsub_all.symm ▸ hyU)
          have : ∀ (a b : V) (w' : T.Walk a b), a ∈ C →
              (∀ z ∈ w'.support, z ∈ U) → b ∈ C := by
            intro a b w'
            induction w' with
            | nil => intro ha _; exact ha
            | @cons x₁ x₂ x₃ hadj' rest ihr =>
              intro hx₁ hw'
              exact ihr (hC.2.2.2.2 x₁ hx₁ x₂ (hw' x₂ (by simp)) (Finset.notMem_empty x₂) hadj')
                (fun z hz => hw' z (List.mem_cons_of_mem x₁ hz))
          exact this v₀ y w hv₀C (fun z hz => hsub_all ▸ hw z hz)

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
  refine ⟨fun P S K hP hK => pathCover_minmax_le T R P S K hP hK, ?_⟩
  -- T.induce (Finset.univ : Set V) is isomorphic to T, hence a tree
  let iso : T.induce ((Finset.univ : Finset V) : Set V) ≃g T :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, Finset.mem_univ v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  have huniv_tree : (T.induce ((Finset.univ : Finset V) : Set V)).IsTree :=
    iso.isTree_iff.mpr hT
  obtain ⟨P, S, K, _, hP_sub, hK_spec, hcard⟩ :=
    subtree_minmax_attain T (Finset.univ : Finset V).card Finset.univ R (le_refl _) huniv_tree
      (Finset.subset_univ R)
  refine ⟨P, S, K, hP_sub.1, ?_, hcard⟩
  intro C
  rw [hK_spec C]
  constructor
  · intro hM
    exact ⟨hM.2.1, hM.2.2.1,
      fun u hu v hv => let ⟨w, hw⟩ := hM.2.2.2.1 u hu v hv; ⟨w, fun x hx => (hw x hx).2⟩,
      fun u hu v hvS hadj => hM.2.2.2.2 u hu v (Finset.mem_univ v) hvS hadj⟩
  · intro hM
    exact ⟨Finset.subset_univ C, hM.1, hM.2.1,
      fun u hu v hv => let ⟨w, hw⟩ := hM.2.2.1 u hu v hv; ⟨w, fun x hx => ⟨Finset.mem_univ x, hw x hx⟩⟩,
      fun u hu v _ hvS hadj => hM.2.2.2 u hu v hvS hadj⟩

end MinMaxAttainment

end CorralesValenciaConj411
