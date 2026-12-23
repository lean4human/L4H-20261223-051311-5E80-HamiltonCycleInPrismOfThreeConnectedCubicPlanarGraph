import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open SimpleGraph

namespace PrismCut

variable {W : Type} {A B : SimpleGraph W}

private theorem reachable_mono_edges
    (h : ∀ x y, A.Adj x y → B.Reachable x y) {u v : W} (p : A.Reachable u v) :
    B.Reachable u v := by
  rw [reachable_iff_reflTransGen] at p
  induction p with
  | refl => exact Reachable.rfl
  | tail _ hxy ih => exact ih.trans (h _ _ hxy)

private theorem deletion_detour_kept {a b c d : W}
    (hcd : A.Adj c d) (hsep : ¬A.Reachable a c)
    (hp : (A.deleteEdges {s(a,b)}).Reachable a b)
    (hkeep : ∀ x y, A.Adj x y → s(x,y) ≠ s(a,b) → s(x,y) ≠ s(c,d) → B.Adj x y) :
    B.Reachable a b := by
  have hall (v : W) (p : (A.deleteEdges {s(a,b)}).Reachable a v) : B.Reachable a v := by
    rw [reachable_iff_reflTransGen] at p
    induction p with
    | refl => exact Reachable.rfl
    | @tail x y hx he ih =>
      have hx' : A.Reachable a x := ((reachable_iff_reflTransGen _ _).mpr hx).mono (by
        intro u v huv
        exact (deleteEdges_adj.mp huv).1)
      obtain ⟨ha, hn⟩ := deleteEdges_adj.mp he
      have hne : s(x,y) ≠ s(c,d) := by
        intro hs
        rcases Sym2.eq_iff.mp hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hsep hx'
        · exact hsep (hx'.trans hcd.symm.reachable)
      exact ih.trans (hkeep x y ha (by simpa using hn) hne).reachable
  exact hall b hp

/-- Join two different components. A rung may be removed at either endpoint
provided that its original component supplies a detour. -/
theorem optional_two_edge_switch {a b c d : W} {dropLeft dropRight : Prop}
    (hab : A.Adj a b) (hcd : A.Adj c d) (hsep : ¬A.Reachable a c) (hjoin : B.Adj a c)
    (hleft : dropLeft → (A.deleteEdges {s(a,b)}).Reachable a b)
    (hright : dropRight → (A.deleteEdges {s(c,d)}).Reachable c d)
    (hkeep : ∀ x y, A.Adj x y →
      (dropLeft → s(x,y) ≠ s(a,b)) → (dropRight → s(x,y) ≠ s(c,d)) → B.Adj x y) :
    (∀ x y, A.Reachable x y → B.Reachable x y) ∧ B.Reachable a c := by
  classical
  have hsep' : ¬ A.Reachable c a := fun h ↦ hsep h.symm
  have hne : s(a,b) ≠ s(c,d) := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨ha,_⟩ | ⟨_, hb⟩
    · exact hsep (ha ▸ Reachable.rfl)
    · exact hsep (hb ▸ hab.reachable)
  have hl : B.Reachable a b := by
    by_cases hd : dropLeft
    · exact deletion_detour_kept hcd hsep (hleft hd) fun x y h h1 h2 ↦
        hkeep x y h (fun _ ↦ h1) (fun _ ↦ h2)
    · exact (hkeep a b hab (fun h ↦ (hd h).elim) (fun _ ↦ hne)).reachable
  have hr : B.Reachable c d := by
    by_cases hd : dropRight
    · exact deletion_detour_kept hab hsep' (hright hd) fun x y h h1 h2 ↦
        hkeep x y h (fun _ ↦ h2) (fun _ ↦ h1)
    · exact (hkeep c d hcd (fun _ ↦ hne.symm) (fun h ↦ (hd h).elim)).reachable
  refine ⟨fun _ _ h ↦ reachable_mono_edges ?_ h, hjoin.reachable⟩
  intro x y h
  by_cases hl' : s(x,y) = s(a,b)
  · rcases Sym2.eq_iff.mp hl' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hl
    · exact hl.symm
  by_cases hr' : s(x,y) = s(c,d)
  · rcases Sym2.eq_iff.mp hr' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hr
    · exact hr.symm
  exact (hkeep x y h (fun _ ↦ hl') (fun _ ↦ hr')).reachable

end PrismCut
