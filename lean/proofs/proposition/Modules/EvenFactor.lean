import ProjectedFactor
import Bridgeless

open SimpleGraph Finset

namespace PrismCut

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem cycle_factor_of_bridgeless (hdeg : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (hG : G.IsEdgeConnected 2) :
    ∃ F : SimpleGraph V, F ≤ G ∧ F.IsCycles ∧ ∀ v : V,
      (F.neighborSet v).ncard = 2 ∨ (G.degree v = 2 ∧ (F.neighborSet v).ncard = 0) := by
  classical
  let P := Ports.ofDegrees G
  let : DecidableRel P.graph.Adj := Classical.decRel _
  have hP (x : P.Vertex) : P.graph.degree x = 3 := by
    have hd := Ports.ofDegrees_cubic hdeg x
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree] at hd
    exact hd
  obtain ⟨M, hM⟩ := cubic_has_perfect_matching hP (P.edgeConnected hG)
  have hd (v : V) : ((P.projected M).neighborSet v).ncard = 2 ∨
      (G.degree v = 2 ∧ ((P.projected M).neighborSet v).ncard = 0) := by
    have hwide (hw : P.wide v = true) : (G.neighborSet v).ncard = 2 := by
      rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
      exact of_decide_eq_true hw
    have hnarrow (hn : P.wide v = false) : (G.neighborSet v).ncard = 3 := by
      rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
      exact (hdeg v).resolve_left (Bool.of_decide_false hn)
    exact (P.projected_degree hM v hwide hnarrow).imp id
      (fun h ↦ ⟨of_decide_eq_true h.1, h.2⟩)
  refine ⟨P.projected M, P.projected_le, ?_, hd⟩
  intro v hv
  apply (hd v).resolve_right
  intro hh
  have he : (P.projected M).neighborSet v = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp hh.2
  exact hv.ne_empty he

theorem frozen_has_bipartite_cycle_factor (h : prismBase G) :
    ∃ H F : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ H.Connected ∧ F ≤ H ∧ F.IsCycles ∧
      (∀ v : V, (H.neighborSet v).ncard ≤ 3 ∧
        ((F.neighborSet v).ncard = 2 ∨
          ((H.neighborSet v).ncard = 2 ∧ (F.neighborSet v).ncard = 0))) := by
  classical
  obtain ⟨H, hle, hbip, hc, hdegree⟩ := frozen_has_bridgeless_bipartite h
  let : DecidableRel H.Adj := Classical.decRel _
  let : Nonempty V := Fintype.card_pos_iff.mp (by have := h.1; omega)
  have hdeg (v : V) : H.degree v = 2 ∨ H.degree v = 3 := by
    have hv := hdegree v
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree] at hv
    omega
  obtain ⟨F, hF, hcycles, hFdeg⟩ := cycle_factor_of_bridgeless hdeg hc
  refine ⟨H, F, hle, hbip, hc.connected (by decide), hF, hcycles, fun v ↦ ⟨(hdegree v).2, ?_⟩⟩
  have he : (H.neighborSet v).ncard = H.degree v := by
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
  rw [he]
  exact hFdeg v

end PrismCut
