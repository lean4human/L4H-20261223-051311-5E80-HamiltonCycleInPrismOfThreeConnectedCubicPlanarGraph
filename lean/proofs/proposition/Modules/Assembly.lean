import LayerMatchings
import EvenFactor
import JoinSwitch

open SimpleGraph

namespace PrismCut

variable {V : Type}

/-- The cycle edges partition into two matchings, one per layer. -/
structure SplitFactor (H : SimpleGraph V) where
  factor : SimpleGraph V
  layer : Fin 2 → SimpleGraph V
  le : factor ≤ H
  layer_sup : layer 0 ⊔ layer 1 = factor
  layer_degree : ∀ i v, v ∈ factor.support → ((layer i).neighborSet v).ncard = 1
  degree : ∀ v, (H.neighborSet v).ncard ≤ 3 ∧
    ((factor.neighborSet v).ncard = 2 ∨
      ((H.neighborSet v).ncard = 2 ∧ (factor.neighborSet v).ncard = 0))

namespace SplitFactor

variable {H : SimpleGraph V} (F : SplitFactor H)

theorem layer_le (i : Fin 2) : F.layer i ≤ F.factor := by
  have hi : i = 0 ∨ i = 1 := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · rw [← F.layer_sup]
    exact le_sup_left
  · rw [← F.layer_sup]
    exact le_sup_right

noncomputable def activeDegree (v : V) : ℕ := by
  classical
  exact if v ∈ F.factor.support then 1 else 0

noncomputable def along (D : SimpleGraph V) (v : V) : ℕ :=
  (D.neighborSet v).ncard + F.activeDegree v

private theorem layer_ncard (i : Fin 2) (v : V) :
    ((F.layer i).neighborSet v).ncard = F.activeDegree v := by
  classical
  by_cases h : v ∈ F.factor.support
  · exact (F.layer_degree i v h).trans (by simp [activeDegree, h])
  · have he : (F.layer i).neighborSet v = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun _ hv ↦ h ⟨_, F.layer_le _ hv⟩)
    simp [he, activeDegree, h]

def prism (D : SimpleGraph V) : SimpleGraph (V × Fin 2) where
  Adj x y := (x.2 = y.2 ∧ (F.layer x.2 ⊔ D).Adj x.1 y.1) ∨
    (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ F.along D x.1 ≤ 1)
  symm := ⟨by
    intro x y h
    rcases h with ⟨hi, he⟩ | ⟨hv, hi, he⟩
    · exact Or.inl ⟨hi.symm, hi ▸ he.symm⟩
    · exact Or.inr ⟨hv.symm, hi.symm, hv ▸ he⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, he⟩ | ⟨_, hi, _⟩
    · exact he.ne rfl
    · exact hi rfl⟩

theorem prism_le (D : SimpleGraph V) (hD : D ≤ H) :
    F.prism D ≤ H.boxProd (⊤ : SimpleGraph (Fin 2)) := by
  intro x y h
  rw [boxProd_adj]
  rcases h with ⟨hi, he⟩ | ⟨hv, hi, _⟩
  · exact Or.inl ⟨(sup_le ((F.layer_le _).trans F.le) hD) he, hi⟩
  · exact Or.inr ⟨hi, hv⟩

variable [Fintype V]

theorem along_le_two (D : SimpleGraph V) (hD : D ≤ H \ F.factor) (v : V) :
    F.along D v ≤ 2 := by
  classical
  have hdis : Disjoint (D.neighborSet v) (F.factor.neighborSet v) := by
    rw [Set.disjoint_left]
    intro w hd hf
    exact (hD hd).2 hf
  have hsub : D.neighborSet v ∪ F.factor.neighborSet v ⊆ H.neighborSet v := by
    intro w hw
    exact hw.elim (fun h ↦ (hD h).1) (fun h ↦ F.le h)
  have hb := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdis] at hb
  obtain ⟨hh, h | ⟨hh, hf⟩⟩ := F.degree v
  · unfold along activeDegree
    split <;> omega
  · have hs : v ∉ F.factor.support := by
      intro hv
      have hne : (F.factor.neighborSet v).Nonempty := hv
      exact hne.ne_empty ((Set.ncard_eq_zero (Set.toFinite _)).mp hf)
    simp only [along, activeDegree, ite_eq_right hs, Nat.add_zero]
    omega

theorem prism_neighbor_ncard (D : SimpleGraph V) (hD : D ≤ H \ F.factor) (x : V × Fin 2) :
    ((F.prism D).neighborSet x).ncard =
      F.along D x.1 + (if F.along D x.1 ≤ 1 then 1 else 0) := by
  classical
  let A := (fun v : V ↦ (v, x.2)) '' ((F.layer x.2 ⊔ D).neighborSet x.1)
  let B : Set (V × Fin 2) := if F.along D x.1 ≤ 1 then {(x.1, 1-x.2)} else ∅
  have hinj : Function.Injective (fun v : V ↦ (v, x.2)) := fun _ _ h ↦ congrArg Prod.fst h
  have hl : ((F.layer x.2 ⊔ D).neighborSet x.1).ncard = F.along D x.1 := by
    rw [neighborSet_sup, Set.ncard_union_eq, F.layer_ncard, along, Nat.add_comm]
    rw [Set.disjoint_left]
    intro w ha hd
    exact (hD hd).2 (F.layer_le _ ha)
  have hdim : ∀ i j : Fin 2, i ≠ j ↔ j = 1-i := by decide
  have he : (F.prism D).neighborSet x = A ∪ B := by
    ext y
    change ((x.2 = y.2 ∧ (F.layer x.2 ⊔ D).Adj x.1 y.1) ∨
      (x.1 = y.1 ∧ x.2 ≠ y.2 ∧ F.along D x.1 ≤ 1)) ↔ y ∈ A ∪ B
    have hA : y ∈ A ↔ x.2 = y.2 ∧ (F.layer x.2 ⊔ D).Adj x.1 y.1 := by
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨rfl,hw⟩
      · intro h
        exact ⟨y.1, h.2, Prod.ext rfl h.1⟩
    have hB : y ∈ B ↔ x.1 = y.1 ∧ x.2 ≠ y.2 ∧ F.along D x.1 ≤ 1 := by
      by_cases h : F.along D x.1 ≤ 1
      · simp [B, h, Prod.ext_iff, hdim, eq_comm (a := x.1)]
      · simp [B, h]
    rw [Set.mem_union, hA, hB]
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨w, _, rfl⟩ := hy
    by_cases h : F.along D x.1 ≤ 1
    · have heq : (w, x.2) = (x.1, 1-x.2) := by simpa [B, h] using hy'
      exact ((hdim x.2 x.2).mpr (congrArg Prod.snd heq)) rfl
    · simp [B, h] at hy'
  rw [he, Set.ncard_union_eq hd, Set.ncard_image_of_injective _ hinj, hl]
  congr 1
  by_cases h : F.along D x.1 ≤ 1 <;> simp [B,h]

private def activePrism (D : SimpleGraph V) : SimpleGraph (V × Fin 2) :=
  (F.prism D).between {x | 0 < F.along D x.1} {x | 0 < F.along D x.1}

theorem along_pos_of_horizontal {D : SimpleGraph V}
    {x y : V × Fin 2} (he : (F.layer x.2 ⊔ D).Adj x.1 y.1) :
    0 < F.along D x.1 := by
  classical
  rcases he with h | h
  · have hs : x.1 ∈ F.factor.support := ⟨_, F.layer_le _ h⟩
    simp [along, activeDegree, hs]
  · have hp : 0 < (D.neighborSet x.1).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨y.1,h⟩
    unfold along
    omega

private theorem same_positive_along (D : SimpleGraph V)
    {x y : V × Fin 2} (h : (F.prism D).Adj x y) :
    (0 < F.along D x.1) ↔ (0 < F.along D y.1) := by
  rcases h with ⟨hi, ha⟩ | ⟨hv, _, _⟩
  · have hx := F.along_pos_of_horizontal ha
    have ha' : (F.layer y.2 ⊔ D).Adj y.1 x.1 := hi ▸ ha.symm
    have hy := F.along_pos_of_horizontal ha'
    exact iff_of_true hx hy
  · rw [hv]

private theorem activePrism_isCycles (D : SimpleGraph V) (hD : D ≤ H \ F.factor) :
    (F.activePrism D).IsCycles := by
  classical
  intro x hx
  obtain ⟨y,hy⟩ := hx
  have hp : 0 < F.along D x.1 := hy.2.elim And.left And.left
  have he : (F.activePrism D).neighborSet x = (F.prism D).neighborSet x := by
    ext z
    constructor
    · exact fun hz ↦ hz.1
    · intro hz
      exact ⟨hz, Or.inl ⟨hp, (F.same_positive_along D hz).mp hp⟩⟩
  rw [he, F.prism_neighbor_ncard D hD]
  have hcap := F.along_le_two D hD x.1
  split <;> omega

theorem rung_detour (D : SimpleGraph V) (hD : D ≤ H \ F.factor) (v : V)
    (h : F.along D v = 1) :
    ((F.prism D).deleteEdges {s((v,0),(v,1))}).Reachable (v,0) (v,1) := by
  have ha : (F.activePrism D).Adj (v,0) (v,1) := by
    refine ⟨Or.inr ⟨rfl, (by decide : (0 : Fin 2) ≠ 1), by simp [h]⟩, Or.inl ⟨?_, ?_⟩⟩ <;> simp [h]
  have hp := (F.activePrism_isCycles D hD).reachable_deleteEdges ha
  exact hp.mono (deleteEdges_mono (G := F.activePrism D) (H := F.prism D) between_le)

end SplitFactor
end PrismCut
