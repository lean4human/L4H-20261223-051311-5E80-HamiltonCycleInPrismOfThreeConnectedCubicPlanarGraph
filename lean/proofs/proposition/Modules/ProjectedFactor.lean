import ExpansionDegree
import CubicMatching
import DiamondParity

open SimpleGraph Finset

namespace PrismCut.Ports

variable {V : Type} {G : SimpleGraph V} (P : Ports G)
variable {M : P.graph.Subgraph} (hM : M.IsPerfectMatching)

noncomputable def mate (x : P.Vertex) : P.Vertex :=
  (Subgraph.isPerfectMatching_iff.mp hM x).exists.choose

theorem mate_adj (x : P.Vertex) : M.Adj x (mate P hM x) :=
  (Subgraph.isPerfectMatching_iff.mp hM x).exists.choose_spec

theorem eq_mate {x y : P.Vertex} (h : M.Adj x y) : y = mate P hM x :=
  (Subgraph.isPerfectMatching_iff.mp hM x).unique h (P.mate_adj hM x)

theorem mate_mate (x : P.Vertex) : mate P hM (mate P hM x) = x :=
  (P.eq_mate hM (P.mate_adj hM x).symm).symm

def projected (M : P.graph.Subgraph) : SimpleGraph V where
  Adj v w := ∃ h : G.Adj v w, ¬M.Adj (P.atPort v ⟨w, h⟩) (P.atPort w ⟨v, h.symm⟩)
  symm := ⟨by
    intro v w h
    obtain ⟨ha, hm⟩ := h
    exact ⟨ha.symm, fun he ↦ hm he.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.choose.ne rfl⟩

theorem projected_le : P.projected M ≤ G := fun _ _ h ↦ h.choose

theorem projected_adj {v w : V} (ha : G.Adj v w) :
    (P.projected M).Adj v w ↔ ¬M.Adj (P.atPort v ⟨w, ha⟩) (P.atPort w ⟨v, ha.symm⟩) :=
  ⟨fun h ↦ h.choose_spec, fun hm ↦ ⟨ha, hm⟩⟩

noncomputable def insideMate (v : V) (hw : P.wide v = true) (i : Fin 4) : Option (Fin 4) := by
  classical
  let y := P.mate hM (P.atBlock v hw i)
  exact if P.base y = v then some (P.index y) else none

private theorem insideMate_none (v : V) (hw : P.wide v = true) (i : Fin 4) :
    P.insideMate hM v hw i = none ↔ P.base (P.mate hM (P.atBlock v hw i)) ≠ v := by
  classical
  by_cases he : P.base (P.mate hM (P.atBlock v hw i)) = v <;> simp [insideMate, he]

private theorem insideMate_pair (v : V) (hw : P.wide v = true) (i j : Fin 4)
    (h : P.insideMate hM v hw i = some j) : i ≠ j ∧ P.insideMate hM v hw j = some i := by
  classical
  have he : P.base (P.mate hM (P.atBlock v hw i)) = v := by
    by_contra hn
    simp [insideMate, hn] at h
  have hi : P.index (P.mate hM (P.atBlock v hw i)) = j := by
    simpa [insideMate, he] using h
  have hmate : P.mate hM (P.atBlock v hw i) = P.atBlock v hw j :=
    P.vertex_ext he hi
  have hmate' : P.mate hM (P.atBlock v hw j) = P.atBlock v hw i := by
    rw [← hmate, P.mate_mate hM]
  refine ⟨?_, by simp [insideMate, hmate']⟩
  intro hij
  exact (P.mate_adj hM (P.atBlock v hw i)).ne
    ((congrArg (P.atBlock v hw) hij).trans hmate.symm)

private theorem internal_at_nonport (v : V) (hw : P.wide v = true) (i : Fin 4)
    (hi : ¬i < 2) : P.insideMate hM v hw i ≠ none := by
  intro h
  have hbase := (P.insideMate_none hM v hw i).mp h
  rcases (P.mate_adj hM (P.atBlock v hw i)).adj_sub with ⟨he, _, _⟩ | ⟨ha, h1, _⟩
  · exact hbase he.symm
  · apply hi
    change i = P.port v ⟨_, ha⟩ at h1
    rw [h1]
    exact P.wide_port_lt v ⟨_, ha⟩ hw

private theorem match_at_wide_port (v : V) (hw : P.wide v = true)
    (w : G.neighborSet v) :
    M.Adj (P.atPort v w) (P.atPort w.val ⟨v, w.property.symm⟩) ↔
      P.insideMate hM v hw (P.port v w) = none := by
  rw [P.insideMate_none hM v hw]
  let x := P.atPort v w
  let y := P.atPort w.val ⟨v,w.property.symm⟩
  have hx : P.atBlock v hw (P.port v w) = x := P.vertex_ext rfl rfl
  rw [hx]
  constructor
  · intro hm
    have hym := P.eq_mate hM hm
    rw [← hym]
    exact w.property.ne.symm
  · intro hbase
    have hm := P.mate_adj hM x
    rcases hm.adj_sub with ⟨he, _, _⟩ | ⟨ha, h1, h2⟩
    · exact (hbase he.symm).elim
    · let u : G.neighborSet v := ⟨P.base (P.mate hM x), ha⟩
      obtain ⟨z, _, hz⟩ := P.wide_port_unique v (P.port v w) hw (P.wide_port_lt v w hw)
      have heq : u = w := (hz u h1.symm).trans (hz w rfl).symm
      have hmy : P.mate hM x = y := by
        apply P.vertex_ext
        · exact congrArg Subtype.val heq
        · have heq' := congrArg Subtype.val heq
          change P.base (P.mate hM x) = w.val at heq'
          rw [h2]
          change P.port (P.base (P.mate hM x)) ⟨v, ha.symm⟩ = P.port w.val ⟨v,w.property.symm⟩
          exact congrArg (fun z : G.neighborSet v ↦ P.port z.val ⟨v,z.property.symm⟩) heq
      change M.Adj x y
      rwa [← hmy]

private theorem wide_port_synchrony (v : V) (hw : P.wide v = true) (w : G.neighborSet v) :
    M.Adj (P.atPort v w) (P.atPort w.val ⟨v,w.property.symm⟩) ↔
      P.insideMate hM v hw 0 = none := by
  rw [P.match_at_wide_port hM v hw w]
  have hboth := diamond_boundary_parity (P.insideMate hM v hw) (P.insideMate_pair hM v hw)
    (P.internal_at_nonport hM v hw 2 (by decide))
    (P.internal_at_nonport hM v hw 3 (by decide))
  have hi := P.wide_port_lt v w hw
  have hcases : P.port v w = 0 ∨ P.port v w = 1 := by
    have hval : (P.port v w).val = 0 ∨ (P.port v w).val = 1 := by
      change (P.port v w).val < 2 at hi
      omega
    exact hval.imp Fin.ext Fin.ext
  rcases hcases with hp | hp
  · rw [hp]
  · rw [hp]
    exact hboth.symm

include hM in
private theorem narrow_mate_neighbour (v : V) (hw : P.wide v = false) :
    ∃ w : G.neighborSet v, ∀ u : G.neighborSet v,
      M.Adj (P.atPort v u) (P.atPort u.val ⟨v,u.property.symm⟩) ↔ u = w := by
  let x := P.atZero v
  have hm := P.mate_adj hM x
  rcases hm.adj_sub with ⟨_, ht, _⟩ | ⟨ha, _, h2⟩
  · change P.wide v = true at ht
    simp [hw] at ht
  · let w : G.neighborSet v := ⟨P.base (P.mate hM x), ha⟩
    have hy : P.mate hM x = P.atPort w.val ⟨v,w.property.symm⟩ := P.vertex_ext rfl h2
    refine ⟨w, fun u ↦ ?_⟩
    have hx : P.atPort v u = x := P.vertex_ext rfl (P.narrow_port v u hw)
    rw [hx]
    constructor
    · intro hmu
      exact Subtype.ext (congrArg P.base (P.eq_mate hM hmu))
    · intro he
      subst u
      rwa [← hy]

include hM in
theorem projected_degree [Fintype V] (v : V)
    (hwide : P.wide v = true → (G.neighborSet v).ncard = 2)
    (hnarrow : P.wide v = false → (G.neighborSet v).ncard = 3) :
    ((P.projected M).neighborSet v).ncard = 2 ∨
    (P.wide v = true ∧ ((P.projected M).neighborSet v).ncard = 0) := by
  classical
  cases hw : P.wide v
  · obtain ⟨w, hmatch⟩ := P.narrow_mate_neighbour hM v hw
    have he : (P.projected M).neighborSet v = G.neighborSet v \ {w.val} := by
      ext u
      change (P.projected M).Adj v u ↔ G.Adj v u ∧ u ≠ w.val
      by_cases hu : G.Adj v u
      · rw [P.projected_adj hu, hmatch ⟨u,hu⟩]
        exact ⟨fun he ↦ ⟨hu, fun hu' ↦ he (Subtype.ext hu')⟩,
          fun he hu' ↦ he.2 (congrArg Subtype.val hu')⟩
      · exact ⟨fun he ↦ (hu he.choose).elim, fun he ↦ (hu he.1).elim⟩
    left
    rw [he, Set.ncard_sdiff_singleton_of_mem w.property, hnarrow hw]
  · by_cases hm : P.insideMate hM v hw 0 = none
    · right
      refine ⟨rfl, ?_⟩
      have he : (P.projected M).neighborSet v = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hp : (P.projected M).Adj v u := hu
        exact hp.choose_spec ((P.wide_port_synchrony hM v hw ⟨u,hp.choose⟩).mpr hm)
      simp [he]
    · left
      have he : (P.projected M).neighborSet v = G.neighborSet v := by
        ext u
        change (P.projected M).Adj v u ↔ G.Adj v u
        exact ⟨fun he ↦ he.choose, fun hu ↦ (P.projected_adj hu).mpr
          (fun hm' ↦ hm ((P.wide_port_synchrony hM v hw ⟨u,hu⟩).mp hm'))⟩
      exact (congrArg Set.ncard he).trans (hwide hw)

end PrismCut.Ports
