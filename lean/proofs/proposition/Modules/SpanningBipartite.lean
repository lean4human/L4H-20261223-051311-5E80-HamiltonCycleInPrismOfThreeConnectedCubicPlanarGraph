import VertexCuts

open SimpleGraph Finset

namespace PrismCut

variable {V : Type} [Fintype V] {H : SimpleGraph V}

def TwoEdgesAcross (H : SimpleGraph V) : Prop :=
  ∀ d : V → Bool, (∃ v, d v = false) → (∃ v, d v = true) → 2 ≤ (cutEdges H d).card

theorem preconnected_of_twoEdgesAcross (hc : TwoEdgesAcross H) : H.Preconnected := by
  classical
  intro a b
  by_contra hab
  let d (v : V) : Bool := decide (H.Reachable a v)
  have ha : d a = true := by simp [d]
  have hb : d b = false := by simp [d, hab]
  have hone (u v : V) (he : H.Adj u v) : d u = d v := by
    change decide (H.Reachable a u) = decide (H.Reachable a v)
    apply Bool.decide_congr
    exact ⟨fun hu ↦ hu.trans he.reachable, fun hv ↦ hv.trans he.symm.reachable⟩
  have hempty : cutEdges H d = ∅ := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [mem_cutEdges, notMem_empty, iff_false, not_and, not_not]
      exact hone u v
  have := hc d ⟨b,hb⟩ ⟨a,ha⟩
  simp [hempty] at this

theorem induced_preconnected_of_twoEdgesAcross [DecidableRel H.Adj]
    (hc : TwoEdgesAcross H) (hdeg : ∀ v, H.degree v ≤ 3) (x : V) :
    (H.induce ({x}ᶜ : Set V)).Preconnected := by
  classical
  let J := H.induce ({x}ᶜ : Set V)
  intro a b
  by_contra hab
  let d (v : V) : Bool := if hv : v ≠ x then decide (J.Reachable a ⟨v, hv⟩) else false
  have ha : d a.val = true := by simp [d, show a.val ≠ x from a.property, J]
  have hb : d b.val = false := by simpa [d, show b.val ≠ x from b.property] using hab
  have hsame (u v : V) (hu : u ≠ x) (hv : v ≠ x) (he : H.Adj u v) : d u = d v := by
    let u' : ({x}ᶜ : Set V) := ⟨u, hu⟩
    let v' : ({x}ᶜ : Set V) := ⟨v, hv⟩
    have he' : J.Adj u' v' := he
    simpa only [d, dite_eq_left hu, dite_eq_left hv] using Bool.decide_congr
      (show J.Reachable a u' ↔ J.Reachable a v' from
        ⟨fun hau ↦ hau.trans he'.reachable, fun hav ↦ hav.trans he'.symm.reachable⟩)
  let S (i : Bool) := (H.neighborFinset x).filter (fun v ↦ d v = i)
  let side (i : Bool) (v : V) : Bool := decide (v ≠ x ∧ d v = i)
  have hsub (i : Bool) : cutEdges H (side i) ⊆ (S i).image (fun v ↦ s(x,v)) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hadj, hneq⟩ := (mem_cutEdges _ _ _ _).mp he
      by_cases hu : u = x
      · subst u
        have hv : d v = i := by
          simpa [side, hadj.ne.symm] using hneq
        exact mem_image.mpr ⟨v, mem_filter.mpr ⟨(mem_neighborFinset H _ _).mpr hadj, hv⟩, rfl⟩
      · by_cases hv : v = x
        · subst v
          have hd : d u = i := by
            simpa [side, hadj.ne] using hneq
          exact mem_image.mpr
            ⟨u, mem_filter.mpr ⟨(mem_neighborFinset H _ _).mpr hadj.symm, hd⟩, Sym2.eq_swap⟩
        · exact (hneq (by simp [side, hu, hv, hsame u v hu hv hadj])).elim
  have hcut (i : Bool) : 2 ≤ (S i).card := by
    have hempty : side i x = false := by simp [side]
    have hsome : ∃ v, side i v = true := by
      cases i
      · exact ⟨b.val, by simp [side, (show b.val ≠ x from b.property), hb]⟩
      · exact ⟨a.val, by simp [side, (show a.val ≠ x from a.property), ha]⟩
    exact (hc _ ⟨x,hempty⟩ hsome).trans ((card_le_card (hsub i)).trans card_image_le)
  have hsum : (S false).card + (S true).card = H.degree x := by
    simpa [S, Bool.not_eq_false, card_neighborFinset_eq_degree] using
      card_filter_add_card_filter_not (s := H.neighborFinset x) (fun v ↦ d v = false)
  have h0 := hcut false
  have h1 := hcut true
  have hx := hdeg x
  omega

theorem exists_twoEdgesAcross_of_frozen {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : prismBase G) : ∃ c, TwoEdgesAcross (crossGraph G c) := by
  obtain ⟨c, hbalance⟩ := exists_balanced_cut G
  refine ⟨c, ?_⟩
  intro d hfalse htrue
  have hlo := large_cut_of_prismBase h d hfalse htrue
  have hhi := hbalance d
  omega

theorem frozen_has_spanning_bipartite {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : prismBase G) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧ H.Connected ∧
      (∀ x : V, (H.induce ({x}ᶜ : Set V)).Connected) ∧
      (∀ v : V, (H.neighborSet v).ncard ≤ 3) := by
  classical
  obtain ⟨c, htwo⟩ := exists_twoEdgesAcross_of_frozen h
  let H := crossGraph G c
  let : DecidableRel H.Adj := Classical.decRel _
  have hle : H ≤ G := crossGraph_le G c
  have hdeg (v : V) : H.degree v ≤ 3 :=
    (degree_le_of_le hle).trans_eq (h.2.2.1 v)
  have hn : Nonempty V := Fintype.card_pos_iff.mp (by have := h.1; omega)
  have hnon (x : V) : Nonempty ({x}ᶜ : Set V) := by
    simpa using (h.2.1 {x} (by simp)).nonempty
  have hc : H.Connected :=
    { preconnected := preconnected_of_twoEdgesAcross htwo, nonempty := hn }
  refine ⟨H, hle, crossGraph_bipartite G c, hc, ?_, ?_⟩
  · intro x
    exact
      { preconnected := induced_preconnected_of_twoEdgesAcross htwo hdeg x
        nonempty := hnon x }
  · intro v
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree]
    exact hdeg v

end PrismCut
