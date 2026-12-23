import Assembly

open SimpleGraph Finset

namespace PrismCut.SplitFactor

variable {V : Type} [Fintype V] {H : SimpleGraph V} (F : SplitFactor H)

private theorem along_add_edge_left (D : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hn : ¬D.Adj u v) : F.along (D ⊔ edge u v) u = F.along D u + 1 := by
  have he : (edge u v).neighborSet u = {v} := by
    ext w
    change (edge u v).Adj u w ↔ w = v
    refine ⟨?_, ?_⟩
    · intro h
      have h' := (edge_adj u v u w).mp h
      exact h'.1.elim And.right (fun hx ↦ (huv hx.1).elim)
    · intro hw
      subst w
      exact (edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩,huv⟩
  have hd : Disjoint (D.neighborSet u) ({v} : Set V) := by simpa using hn
  rw [along, along, neighborSet_sup, he, Set.ncard_union_eq hd, Set.ncard_singleton]
  omega

private theorem along_add_edge_right (D : SimpleGraph V) {u v : V} (huv : u ≠ v)
    (hn : ¬D.Adj u v) : F.along (D ⊔ edge u v) v = F.along D v + 1 := by
  rw [edge_comm]
  exact F.along_add_edge_left D huv.symm (fun h ↦ hn h.symm)

omit [Fintype V] in
private theorem along_add_edge_other (D : SimpleGraph V) {u v w : V} (hu : w ≠ u) (hv : w ≠ v) :
    F.along (D ⊔ edge u v) w = F.along D w := by
  have he : (edge u v).neighborSet w = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    intro z hz
    rcases ((edge_adj u v w z).mp hz).1 with h | h
    · exact hu h.1
    · exact hv h.1)
  simp [along, he]

omit [Fintype V] in
private theorem unordered_rung {u : V} {x y : V × Fin 2}
    (hx : x.1 = u) (hy : y.1 = u) (hi : x.2 ≠ y.2) :
    s(x,y) = s((u,0),(u,1)) := by
  have hl : ∀ i j : Fin 2, i ≠ j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by decide
  apply Sym2.eq_iff.mpr
  exact (hl _ _ hi).imp (fun h ↦ ⟨Prod.ext hx h.1, Prod.ext hy h.2⟩)
    (fun h ↦ ⟨Prod.ext hx h.1, Prod.ext hy h.2⟩)

private theorem joins_across (D : SimpleGraph V) (hD : D ≤ H \ F.factor)
    {u v : V} (he : (H \ F.factor).Adj u v)
    (hsep : ¬(F.prism D).Reachable (u,0) (v,0)) :
    (∀ x y, (F.prism D).Reachable x y → (F.prism (D ⊔ edge u v)).Reachable x y) ∧
    (F.prism (D ⊔ edge u v)).Reachable (u,0) (v,0) := by
  have hne : ¬D.Adj u v := fun h ↦ hsep
    (show (F.prism D).Adj (u,0) (v,0) from Or.inl ⟨rfl, Or.inr h⟩).reachable
  have eadj : (edge u v).Adj u v := (edge_adj u v u v).mpr ⟨Or.inl ⟨rfl,rfl⟩, he.ne⟩
  have hD' : D ⊔ edge u v ≤ H \ F.factor := sup_le hD ((edge_le_iff (H \ F.factor)).mpr (Or.inr he))
  have hleft := F.along_add_edge_left D he.ne hne
  have hright := F.along_add_edge_right D he.ne hne
  have hlu : F.along D u ≤ 1 := by
    have hh := F.along_le_two _ hD' u
    omega
  have hlv : F.along D v ≤ 1 := by
    have hh := F.along_le_two _ hD' v
    omega
  have hru : (F.prism D).Adj (u,0) (u,1) := Or.inr ⟨rfl,(by decide : (0 : Fin 2) ≠ 1),hlu⟩
  have hrv : (F.prism D).Adj (v,0) (v,1) := Or.inr ⟨rfl,(by decide : (0 : Fin 2) ≠ 1),hlv⟩
  refine optional_two_edge_switch (dropLeft := F.along D u = 1) (dropRight := F.along D v = 1)
    hru hrv hsep (Or.inl ⟨rfl, Or.inr (Or.inr eadj)⟩)
    (F.rung_detour D hD u) (F.rung_detour D hD v) ?_
  intro x y ho hdropu hdropv
  rcases ho with ⟨hi,ha⟩ | ⟨hv,hi,ha⟩
  · exact Or.inl ⟨hi, ha.elim Or.inl (fun hd ↦ Or.inr (Or.inl hd))⟩
  · refine Or.inr ⟨hv,hi,?_⟩
    by_cases hu : x.1 = u
    · have hkeep : F.along D u ≠ 1 := fun h ↦ hdropu h (unordered_rung hu (hv.symm.trans hu) hi)
      rw [hu, hleft]
      omega
    by_cases hv' : x.1 = v
    · have hkeep : F.along D v ≠ 1 := fun h ↦ hdropv h (unordered_rung hv' (hv.symm.trans hv') hi)
      rw [hv', hright]
      omega
    rw [F.along_add_edge_other D hu hv']
    exact ha

theorem exists_connected_prism [Nonempty V] (hH : H.Connected) :
    ∃ D ≤ H \ F.factor, (F.prism D).Connected := by
  classical
  let pairs (D : SimpleGraph V) : Finset ((V × Fin 2) × (V × Fin 2)) :=
    univ.filter (fun p ↦ (F.prism D).Reachable p.1 p.2)
  let good := (univ : Finset (SimpleGraph V)).filter
    (fun D ↦ D ≤ H \ F.factor ∧ ∀ v : V, (F.prism D).Reachable (v,0) (v,1))
  have hgood : good.Nonempty := by
    refine ⟨⊥, mem_filter.mpr ⟨mem_univ _, bot_le, ?_⟩⟩
    intro v
    have ha : F.along ⊥ v ≤ 1 := by
      have hD : (⊥ : SimpleGraph V).neighborSet v = ∅ := rfl
      simp only [along, hD, Set.ncard_empty, zero_add, activeDegree]
      split <;> decide
    exact (show (F.prism ⊥).Adj (v,0) (v,1) from Or.inr ⟨rfl,(by decide : (0 : Fin 2) ≠ 1),ha⟩).reachable
  obtain ⟨D,hD,hmax⟩ := exists_max_image good (fun D ↦ (pairs D).card) hgood
  obtain ⟨hle,hrung⟩ := (mem_filter.mp hD).2
  have outside {u v : V} (he : (H \ F.factor).Adj u v) : (F.prism D).Reachable (u,0) (v,0) := by
    by_contra hn
    let D' := D ⊔ edge u v
    obtain ⟨hkeep,hnew⟩ := F.joins_across D hle he hn
    have hg : D' ∈ good := mem_filter.mpr
      ⟨mem_univ _, sup_le hle ((edge_le_iff (H \ F.factor)).mpr (Or.inr he)), fun w ↦ hkeep _ _ (hrung w)⟩
    have hsub : pairs D ⊆ pairs D' := fun p hp ↦
      mem_filter.mpr ⟨mem_univ _, hkeep _ _ (mem_filter.mp hp).2⟩
    have hstrict : pairs D ⊂ pairs D' := by
      apply (ssubset_iff_subset_not_subset).mpr
      refine ⟨hsub, ?_⟩
      intro hle'
      have hp : ((u,0),(v,0)) ∈ pairs D' := mem_filter.mpr ⟨mem_univ _, hnew⟩
      exact hn (mem_filter.mp (hle' hp)).2
    exact (not_lt_of_ge (hmax D' hg)) (card_lt_card hstrict)
  have hadj (u v : V) (he : H.Adj u v) : (F.prism D).Reachable (u,0) (v,0) := by
    by_cases hf : F.factor.Adj u v
    · rw [← F.layer_sup] at hf
      rcases hf with h | h
      · exact (show (F.prism D).Adj (u,0) (v,0) from Or.inl ⟨rfl, Or.inl h⟩).reachable
      · exact (hrung u).trans
          ((show (F.prism D).Adj (u,1) (v,1) from Or.inl ⟨rfl, Or.inl h⟩).reachable.trans
            (hrung v).symm)
    · exact outside ⟨he,hf⟩
  have hbase (u v : V) : (F.prism D).Reachable (u,0) (v,0) := by
    have hr := hH.preconnected u v
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Reachable.rfl
    | tail _ h ih => exact ih.trans (hadj _ _ h)
  have layer (u : V) (i : Fin 2) : (F.prism D).Reachable (u,0) (u,i) := by
    have hi := (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i
    rcases hi with rfl | rfl
    · exact Reachable.rfl
    · exact hrung u
  refine ⟨D,hle, { preconnected := ?_ }⟩
  rintro ⟨u,i⟩ ⟨v,j⟩
  exact (layer u i).symm.trans ((hbase u v).trans (layer v j))

theorem connected_prism_isCycles [Nontrivial V] (D : SimpleGraph V) (hD : D ≤ H \ F.factor)
    (hc : (F.prism D).Connected) : (F.prism D).IsCycles := by
  classical
  intro x _
  rw [F.prism_neighbor_ncard D hD]
  have hcap := F.along_le_two D hD x.1
  have hp : 0 < F.along D x.1 := by
    by_contra! hz
    have hzero : F.along D x.1 = 0 := by omega
    obtain ⟨v,hv⟩ := exists_ne x.1
    let color (z : V × Fin 2) : Bool := decide (z.1 = x.1)
    have he := Reachable.color_eq (hc.preconnected x (v,0)) color (by
      intro a b h
      rcases h with ⟨hi, hh⟩ | ⟨he, _, _⟩
      · have ha := F.along_pos_of_horizontal hh
        have hb : 0 < F.along D b.1 :=
          F.along_pos_of_horizontal (x := b) (y := a) (hi ▸ hh.symm)
        have hn₁ : a.1 ≠ x.1 := by intro h; rw [h,hzero] at ha; omega
        have hn₂ : b.1 ≠ x.1 := by intro h; rw [h,hzero] at hb; omega
        simp [color, hn₁, hn₂]
      · simp [color, he])
    simp [color, hv] at he
  split <;> omega

include F in
theorem prism_hamiltonian [DecidableEq V] [Nontrivial V] (hH : H.Connected) :
    ∃ x, ∃ C : (H.boxProd (⊤ : SimpleGraph (Fin 2))).Walk x x, C.IsHamiltonianCycle := by
  classical
  obtain ⟨D,hD,hconn⟩ := F.exists_connected_prism hH
  have hcycles := F.connected_prism_isCycles D hD hconn
  obtain ⟨x⟩ := hconn.nonempty
  obtain ⟨y,hy⟩ := exists_ne x
  have hn : ((F.prism D).neighborSet x).Nonempty := by
    obtain ⟨p⟩ := hconn.preconnected x y
    cases p with
    | nil => exact (hy rfl).elim
    | cons h _ => exact ⟨_, h⟩
  let c := (F.prism D).connectedComponentMk x
  obtain ⟨C,hC,hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := c) (by simp [c]) hn
  have hham : C.IsHamiltonianCycle := by
    apply Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr
    refine ⟨hC, fun z ↦ C.mem_verts_toSubgraph.mp ?_⟩
    rw [hverts]
    exact (c.mem_supp_iff z).mpr (ConnectedComponent.sound (hconn.preconnected z x))
  let hle := F.prism_le D (hD.trans (fun _ _ h ↦ h.1))
  exact ⟨x, C.mapLe hle, hham.map (f := Hom.ofLE hle) Function.bijective_id⟩

end PrismCut.SplitFactor
