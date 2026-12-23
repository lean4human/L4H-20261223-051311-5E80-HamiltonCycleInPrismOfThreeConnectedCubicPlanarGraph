import CubicMatching

open SimpleGraph Finset

namespace PrismCut

variable {V : Type} [Fintype V] {F : SimpleGraph V}

theorem bipartite_cycles_split (hc : F.IsCycles) (hb : F.IsBipartite) :
    ∃ A B : SimpleGraph V, A ⊔ B = F ∧ Disjoint A B ∧
      ∀ v ∈ F.support, (A.neighborSet v).ncard = 1 ∧ (B.neighborSet v).ncard = 1 := by
  classical
  let S := F.support
  let J := F.induce S
  let : DecidableRel F.Adj := Classical.decRel _
  let : DecidableRel J.Adj := inferInstanceAs (DecidableRel (F.induce F.support).Adj)
  obtain ⟨c, hcol⟩ := hb
  have hj : J.IsBipartite := ⟨fun v ↦ c v.val, fun hv ↦ hcol hv⟩
  have hdeg (v : S) : J.degree v = 2 := by
    change (F.induce F.support).degree v = 2
    rw [degree_induce_support]
    have hh := hc v.property
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree] at hh
    exact hh
  obtain ⟨M, hM⟩ := regular_bipartite_has_perfect_matching (by decide : 0 < 2) hdeg hj
  let emb : S ↪ V := Function.Embedding.subtype fun v ↦ v ∈ S
  let A := M.spanningCoe.map emb
  let B := F \ A
  have hle : A ≤ F := by
    intro u v huv
    obtain ⟨x,y,hxy,hx,hy⟩ := map_adj emb M.spanningCoe u v |>.mp huv
    have h' : F.Adj x.val y.val := M.adj_sub (by simpa using hxy)
    exact hx ▸ hy ▸ h'
  have hsup : A ⊔ B = F := by
    ext u v
    change A.Adj u v ∨ (F.Adj u v ∧ ¬ A.Adj u v) ↔ F.Adj u v
    exact ⟨fun h ↦ h.elim (fun hp ↦ hle hp) And.left, fun h ↦
      if ha : A.Adj u v then .inl ha else .inr ⟨h,ha⟩⟩
  have hdis : Disjoint A B := SimpleGraph.disjoint_left.mpr (fun _ _ ha hb ↦ hb.2 ha)
  refine ⟨A, B, hsup, hdis, ?_⟩
  intro v hv
  let x : S := ⟨v,hv⟩
  obtain ⟨y, hxy, hyu⟩ := Subgraph.isPerfectMatching_iff.mp hM x
  have hay : A.neighborSet v = {y.val} := by
    ext w
    constructor
    · intro hw
      obtain ⟨a,b,hab,ha,hb'⟩ := map_adj emb M.spanningCoe v w |>.mp hw
      have he : a = x := Subtype.ext ha
      subst a
      have hb'' : b = y := hyu b (by simpa using hab)
      exact Set.mem_singleton_iff.mpr (hb'.symm.trans (congrArg Subtype.val hb''))
    · intro hw
      have hw' := Set.mem_singleton_iff.mp hw
      subst w
      exact (map_adj emb M.spanningCoe v y.val).mpr ⟨x,y,by simpa using hxy,rfl,rfl⟩
  have hF : (F.neighborSet v).ncard = 2 := hc hv
  refine ⟨by simp [hay], ?_⟩
  have hA : y.val ∈ A.neighborSet v := by
    rw [hay]
    exact Set.mem_singleton _
  have hmem : y.val ∈ F.neighborSet v := hle hA
  change ((F \ A).neighborSet v).ncard = 1
  rw [neighborSet_sdiff, hay, Set.ncard_sdiff_singleton_of_mem hmem, hF]

end PrismCut
