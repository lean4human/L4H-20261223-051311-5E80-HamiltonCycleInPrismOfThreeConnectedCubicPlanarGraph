import Diamond
import Mathlib.Combinatorics.SimpleGraph.Finite

open SimpleGraph Finset

namespace PrismCut

variable {V : Type} {G : SimpleGraph V}

/-- The two neighbours of a replaced vertex are assigned to the two ports. -/
structure Ports (G : SimpleGraph V) where
  wide : V → Bool
  port : (v : V) → G.neighborSet v → Fin 4
  narrow_port : ∀ v (w : G.neighborSet v), wide v = false → port v w = 0
  wide_port_lt : ∀ v (w : G.neighborSet v), wide v = true → port v w < 2
  wide_port_unique : ∀ v i, wide v = true → i < 2 → ∃! w, port v w = i

namespace Ports

variable (P : Ports G)

def Vertex := {z : V × Fin 4 // P.wide z.1 = true ∨ z.2 = 0}

instance [Fintype V] : Fintype P.Vertex := by
  classical
  unfold Vertex
  infer_instance

def base (x : P.Vertex) : V := x.val.1

def index (x : P.Vertex) : Fin 4 := x.val.2

theorem vertex_ext {x y : P.Vertex} (hb : P.base x = P.base y) (hi : P.index x = P.index y) :
    x = y := Subtype.ext (Prod.ext hb hi)

def atZero (v : V) : P.Vertex := ⟨(v, 0), .inr rfl⟩

def atBlock (v : V) (hv : P.wide v = true) (i : Fin 4) : P.Vertex := ⟨(v, i), .inl hv⟩

def atPort (v : V) (w : G.neighborSet v) : P.Vertex := by
  refine ⟨(v, P.port v w), ?_⟩
  cases hv : P.wide v
  · exact Or.inr (P.narrow_port v w hv)
  · exact Or.inl rfl

@[simp] theorem base_atZero (v : V) : P.base (P.atZero v) = v := rfl

@[simp] theorem base_atBlock (v : V) (hv : P.wide v = true) (i : Fin 4) :
    P.base (P.atBlock v hv i) = v := rfl

@[simp] theorem index_atBlock (v : V) (hv : P.wide v = true) (i : Fin 4) :
    P.index (P.atBlock v hv i) = i := rfl

@[simp] theorem base_atPort (v : V) (w : G.neighborSet v) :
    P.base (P.atPort v w) = v := rfl

@[simp] theorem index_atPort (v : V) (w : G.neighborSet v) :
    P.index (P.atPort v w) = P.port v w := rfl

def internal (x y : P.Vertex) : Prop :=
  P.base x = P.base y ∧ P.wide (P.base x) = true ∧ diamond.Adj (P.index x) (P.index y)

def external (x y : P.Vertex) : Prop :=
  ∃ h : G.Adj (P.base x) (P.base y),
    P.index x = P.port (P.base x) ⟨P.base y, h⟩ ∧
    P.index y = P.port (P.base y) ⟨P.base x, h.symm⟩

def graph : SimpleGraph P.Vertex where
  Adj x y := P.internal x y ∨ P.external x y
  symm := ⟨by
    intro x y h
    rcases h with ⟨hb, hw, hi⟩ | ⟨ha, h1, h2⟩
    · exact Or.inl ⟨hb.symm, hb ▸ hw, hi.symm⟩
    · exact Or.inr ⟨ha.symm, h2, h1⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with ⟨_, _, hi⟩ | ⟨ha, _, _⟩
    · exact hi.ne rfl
    · exact ha.ne rfl⟩

theorem lift_adj {v w : V} (h : G.Adj v w) :
    P.graph.Adj (P.atPort v ⟨w, h⟩) (P.atPort w ⟨v, h.symm⟩) :=
  Or.inr ⟨h, rfl, rfl⟩

def blockHom (v : V) (hw : P.wide v = true) : diamond →g P.graph where
  toFun := P.atBlock v hw
  map_rel' h := Or.inl ⟨rfl, hw, h⟩

theorem atBlock_injective (v : V) (hw : P.wide v = true) :
    Function.Injective (P.atBlock v hw) :=
  fun _ _ h ↦ congrArg P.index h

theorem same_base_reachable (e : Sym2 P.Vertex) {x y : P.Vertex}
    (hb : P.base x = P.base y) : (P.graph.deleteEdges {e}).Reachable x y := by
  classical
  cases hw : P.wide (P.base x)
  · have hx : P.index x = 0 := x.property.resolve_left (by
      change ¬P.wide (P.base x) = true
      simp [hw])
    have hy : P.index y = 0 := y.property.resolve_left (by
      change ¬P.wide (P.base y) = true
      rw [← hb, hw]
      decide)
    have he := P.vertex_ext hb (hx.trans hy.symm)
    subst y
    exact Reachable.rfl
  · let f := P.atBlock (P.base x) hw
    have hf : Function.Injective f := P.atBlock_injective _ _
    have hx : f (P.index x) = x := P.vertex_ext rfl rfl
    have hy : f (P.index y) = y := P.vertex_ext hb rfl
    obtain ⟨d, hd⟩ : ∃ d : Sym2 (Fin 4), ∀ p q, s(f p, f q) = e → s(p,q) = d := by
      by_cases he : ∃ d : Sym2 (Fin 4), d.map f = e
      · obtain ⟨d, he⟩ := he
        exact ⟨d, fun p q h ↦ Sym2.map.injective hf (h.trans he.symm)⟩
      · exact ⟨s(0,0), fun p q h ↦ (he ⟨s(p,q), h⟩).elim⟩
    let hom : diamond.deleteEdges {d} →g P.graph.deleteEdges {e} :=
      { toFun := f
        map_rel' := by
          intro p q h
          obtain ⟨ha, hne⟩ := deleteEdges_adj.mp h
          exact deleteEdges_adj.mpr
            ⟨(P.blockHom _ hw).map_rel ha, fun hmem ↦ hne (Set.mem_singleton_iff.mpr
              (hd p q (Set.mem_singleton_iff.mp hmem)))⟩ }
    have hh := (isEdgeConnected_two.mp diamond_edgeConnected d (P.index x) (P.index y)).map hom
    change (P.graph.deleteEdges {e}).Reachable (f (P.index x)) (f (P.index y)) at hh
    simpa only [hx, hy] using hh

theorem edgeConnected (hG : G.IsEdgeConnected 2) : P.graph.IsEdgeConnected 2 := by
  rw [isEdgeConnected_two] at hG ⊢
  intro e x y
  let J := P.graph.deleteEdges {e}
  have step {u v : V} (h : (G.deleteEdges {e.map P.base}).Adj u v) :
      J.Reachable (P.atZero u) (P.atZero v) := by
    obtain ⟨ha, hne⟩ := deleteEdges_adj.mp h
    let p := P.atPort u ⟨v, ha⟩
    let q := P.atPort v ⟨u, ha.symm⟩
    have hpq : J.Adj p q := deleteEdges_adj.mpr ⟨P.lift_adj ha, by
      intro hm
      have he := congrArg (Sym2.map P.base) (Set.mem_singleton_iff.mp hm)
      exact hne (Set.mem_singleton_iff.mpr he)⟩
    exact (P.same_base_reachable e (x := P.atZero u) (y := p) rfl).trans
      (hpq.reachable.trans (P.same_base_reachable e (x := q) (y := P.atZero v) rfl))
  have hall (u v : V) (path : (G.deleteEdges {e.map P.base}).Reachable u v) :
      J.Reachable (P.atZero u) (P.atZero v) := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact Reachable.rfl
    | tail _ h ih => exact ih.trans (step h)
  have hmid := hall _ _ (hG (e.map P.base) (P.base x) (P.base y))
  exact (P.same_base_reachable e (x := x) (y := P.atZero (P.base x)) rfl).trans
    (hmid.trans (P.same_base_reachable e (x := P.atZero (P.base y)) (y := y) rfl))

end Ports
end PrismCut
