import SpanningBipartite

open SimpleGraph Finset

namespace PrismCut

variable {V : Type} [Fintype V] {H : SimpleGraph V}

theorem edgeConnected_of_twoEdgesAcross (hc : TwoEdgesAcross H) : H.IsEdgeConnected 2 := by
  classical
  rw [isEdgeConnected_two]
  intro e a b
  by_contra hab
  let J := H.deleteEdges {e}
  let d (v : V) : Bool := decide (J.Reachable a v)
  have ha : d a = true := by simp [d]
  have hb : d b = false := by simpa [d, J] using hab
  have hsub : cutEdges H d ⊆ {e} := by
    intro f hf
    induction f using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hd⟩ := (mem_cutEdges _ _ _ _).mp hf
      by_contra! hne
      have hJ : J.Adj u v := deleteEdges_adj.mpr ⟨huv, by simpa using hne⟩
      exact hd (Bool.decide_congr
        ⟨fun hu ↦ hu.trans hJ.reachable, fun hv ↦ hv.trans hJ.symm.reachable⟩)
  have hlo := hc d ⟨b,hb⟩ ⟨a,ha⟩
  have hhi := card_le_card hsub
  simp only [card_singleton] at hhi
  omega

theorem frozen_has_bridgeless_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : prismBase G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ H.IsEdgeConnected 2 ∧
      (∀ v : V, 2 ≤ (H.neighborSet v).ncard ∧ (H.neighborSet v).ncard ≤ 3) := by
  classical
  obtain ⟨c, htwo⟩ := exists_twoEdgesAcross_of_frozen h
  let H := crossGraph G c
  let : DecidableRel H.Adj := Classical.decRel _
  have hle : H ≤ G := crossGraph_le G c
  have hb := edgeConnected_of_twoEdgesAcross htwo
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.1; omega)
  refine ⟨H, hle, crossGraph_bipartite G c, hb, ?_⟩
  intro v
  rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
  refine ⟨?_, (degree_le_of_le hle).trans_eq (h.2.2.1 v)⟩
  exact_mod_cast (hb.le_degree (u := v))

end PrismCut
