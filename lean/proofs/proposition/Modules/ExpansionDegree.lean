import Expansion

open SimpleGraph Finset

namespace PrismCut.Ports

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def portIndex (v : V) (w : G.neighborSet v) : Fin 4 :=
  if h : G.degree v = 2 then
    Fin.castLE (by decide : 2 ≤ 4) ((Fintype.equivFinOfCardEq
      ((card_neighborSet_eq_degree G v).trans h)) w)
  else 0

noncomputable def ofDegrees (G : SimpleGraph V) [DecidableRel G.Adj] : Ports G where
  wide v := decide (G.degree v = 2)
  port := portIndex
  narrow_port := by
    intro v w hv
    rw [portIndex, dite_eq_right (Bool.of_decide_false hv)]
  wide_port_lt := by
    intro v w hv
    have hd : G.degree v = 2 := of_decide_eq_true hv
    rw [portIndex, dite_eq_left hd]
    exact ((Fintype.equivFinOfCardEq ((card_neighborSet_eq_degree G v).trans hd)) w).isLt
  wide_port_unique := by
    intro v i hv hi
    have hd : G.degree v = 2 := of_decide_eq_true hv
    let equiv : G.neighborSet v ≃ Fin 2 := Fintype.equivFinOfCardEq
      ((card_neighborSet_eq_degree G v).trans hd)
    let j : Fin 2 := ⟨i.val, hi⟩
    refine ⟨equiv.symm j, ?_, ?_⟩
    · change portIndex v (equiv.symm j) = i
      rw [portIndex, dite_eq_left hd]
      change Fin.castLE (by decide : 2 ≤ 4) (equiv (equiv.symm j)) = i
      rw [equiv.apply_symm_apply]
      rfl
    · intro w hw
      have he : equiv w = j := by
        rw [portIndex, dite_eq_left hd] at hw
        exact Fin.ext (congrArg (fun z : Fin 4 ↦ z.val) hw)
      exact equiv.injective (he.trans (equiv.apply_symm_apply j).symm)

@[simp] theorem ofDegrees_wide (v : V) : (ofDegrees G).wide v = decide (G.degree v = 2) := rfl

variable (P : Ports G)

private def inside (x : P.Vertex) : Set P.Vertex := {y | P.internal x y}

private def outside (x : P.Vertex) : Set P.Vertex := {y | P.external x y}

private def fiber (x : P.Vertex) : Set (G.neighborSet (P.base x)) :=
  {w | P.port (P.base x) w = P.index x}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem inside_card_of_wide (x : P.Vertex) (hw : P.wide (P.base x) = true) :
    (P.inside x).ncard = if P.index x < 2 then 2 else 3 := by
  classical
  let e : P.inside x ≃ diamond.neighborSet (P.index x) :=
    { toFun y := ⟨P.index y.val, y.property.2.2⟩
      invFun i := ⟨P.atBlock (P.base x) hw i.val, rfl, hw, i.property⟩
      left_inv y := Subtype.ext (P.vertex_ext y.property.1 rfl)
      right_inv _ := rfl }
  rw [Set.ncard_congr' e, Set.ncard_eq_toFinset_card', ← neighborFinset_def,
    neighborFinset_eq_filter]
  exact diamond_internal_degree _

omit [Fintype V] [DecidableRel G.Adj] in
private theorem inside_card_of_narrow (x : P.Vertex) (hw : P.wide (P.base x) = false) :
    (P.inside x).ncard = 0 := by
  have he : P.inside x = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    have htrue : P.wide (P.base x) = true := hy.2.1
    simp [hw] at htrue
  rw [he, Set.ncard_empty]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem outside_card (x : P.Vertex) : (P.outside x).ncard = (P.fiber x).ncard := by
  classical
  let e : P.outside x ≃ P.fiber x :=
    { toFun y := ⟨⟨P.base y.val, y.property.choose⟩, y.property.choose_spec.1.symm⟩
      invFun w :=
        ⟨P.atPort w.val.val ⟨P.base x, w.val.property.symm⟩, w.val.property, w.property.symm, rfl⟩
      left_inv y := Subtype.ext (P.vertex_ext rfl y.property.choose_spec.2.symm)
      right_inv _ := rfl }
  exact Set.ncard_congr' e

omit [Fintype V] [DecidableRel G.Adj] in
private theorem fiber_card_of_wide (x : P.Vertex) (hw : P.wide (P.base x) = true) :
    (P.fiber x).ncard = if P.index x < 2 then 1 else 0 := by
  classical
  by_cases hi : P.index x < 2
  · obtain ⟨w, hwf, hu⟩ := P.wide_port_unique (P.base x) (P.index x) hw hi
    rw [ite_eq_left hi]
    apply Set.ncard_eq_one.mpr
    refine ⟨w, ?_⟩
    ext z
    exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hu z hz),
      fun hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hwf⟩
  · rw [ite_eq_right hi]
    have he : P.fiber x = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w h
      exact hi (h ▸ P.wide_port_lt (P.base x) w hw)
    simp [he]

private theorem fiber_card_of_narrow (x : P.Vertex) (hw : P.wide (P.base x) = false) :
    (P.fiber x).ncard = G.degree (P.base x) := by
  classical
  have hx : P.index x = 0 := x.property.resolve_left (by
    change ¬P.wide (P.base x) = true
    simp [hw])
  have he : P.fiber x = Set.univ := by
    ext w
    simp [fiber, hx, P.narrow_port _ w hw]
  rw [he, Set.ncard_univ, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

theorem ncard_neighborSet (x : P.Vertex) (h : P.wide (P.base x) = false → G.degree (P.base x) = 3) :
    (P.graph.neighborSet x).ncard = 3 := by
  classical
  have he : P.graph.neighborSet x = P.inside x ∪ P.outside x := rfl
  have hd : Disjoint (P.inside x) (P.outside x) := by
    rw [Set.disjoint_left]
    intro y hleft hright
    exact hright.choose.ne hleft.1
  rw [he, Set.ncard_union_eq hd, P.outside_card x]
  cases hw : P.wide (P.base x)
  · rw [P.inside_card_of_narrow x hw, P.fiber_card_of_narrow x hw, h hw]
  · rw [P.inside_card_of_wide x hw, P.fiber_card_of_wide x hw]
    split <;> decide

theorem ofDegrees_cubic (h : ∀ v, G.degree v = 2 ∨ G.degree v = 3)
    (x : (ofDegrees G).Vertex) : ((ofDegrees G).graph.neighborSet x).ncard = 3 := by
  apply ncard_neighborSet
  intro hx
  let v := (ofDegrees G).base x
  exact (h v).resolve_left (Bool.of_decide_false hx)

end PrismCut.Ports
