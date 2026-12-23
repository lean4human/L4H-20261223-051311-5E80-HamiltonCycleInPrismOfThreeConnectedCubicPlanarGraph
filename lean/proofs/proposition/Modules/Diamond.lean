import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Data.Fin.Basic

open Finset SimpleGraph

namespace PrismCut

def diamond : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ s(i,j) ≠ s(0,1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun he ↦ h.2 ((Sym2.eq_swap).trans he)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance : DecidableRel diamond.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ s(i,j) ≠ s(0,1)))

theorem diamond_internal_degree (i : Fin 4) :
    (univ.filter (fun j ↦ diamond.Adj i j)).card = if i < 2 then 2 else 3 := by
  have hh : ∀ i : Fin 4,
    (univ.filter (fun j ↦ diamond.Adj i j)).card = if i < 2 then 2 else 3 := by decide
  exact hh i

private def survives (e : Sym2 (Fin 4)) (i j : Fin 4) : Prop :=
  diamond.Adj i j ∧ s(i,j) ≠ e

private instance (e : Sym2 (Fin 4)) : DecidableRel (survives e) :=
  fun i j ↦ inferInstanceAs (Decidable (diamond.Adj i j ∧ s(i,j) ≠ e))

private theorem diamond_routes (i j p q : Fin 4) :
    i = j ∨ survives s(p,q) i j ∨ ∃ k, survives s(p,q) i k ∧ survives s(p,q) k j := by
  have hh : ∀ i j p q : Fin 4,
      i = j ∨ survives s(p,q) i j ∨ ∃ k, survives s(p,q) i k ∧ survives s(p,q) k j := by
    decide
  exact hh i j p q

theorem diamond_edgeConnected : diamond.IsEdgeConnected 2 := by
  rw [isEdgeConnected_two]
  intro e i j
  induction e using Sym2.inductionOn with
  | _ p q =>
    rcases diamond_routes i j p q with rfl | h | ⟨k, h₁, h₂⟩
    · exact Reachable.rfl
    · exact (show (diamond.deleteEdges {s(p,q)}).Adj i j from
        deleteEdges_adj.mpr ⟨h.1, h.2⟩).reachable
    · have he₁ : (diamond.deleteEdges {s(p,q)}).Adj i k := deleteEdges_adj.mpr ⟨h₁.1, h₁.2⟩
      have he₂ : (diamond.deleteEdges {s(p,q)}).Adj k j := deleteEdges_adj.mpr ⟨h₂.1, h₂.2⟩
      exact he₁.reachable.trans he₂.reachable

end PrismCut
