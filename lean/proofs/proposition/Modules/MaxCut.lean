import Target
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

open SimpleGraph Finset

namespace PrismCut

variable {V : Type}

def crossGraph (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ c u ≠ c v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

theorem crossGraph_le (G : SimpleGraph V) (c : V → Bool) : crossGraph G c ≤ G :=
  fun _ _ h ↦ h.1

theorem crossGraph_bipartite (G : SimpleGraph V) (c : V → Bool) :
    (crossGraph G c).IsBipartite := by
  refine (show (crossGraph G c).IsBipartiteWith {v | c v = false} {v | c v = true} from
    ⟨?_, ?_⟩).isBipartite
  · rw [Set.disjoint_left]
    intro v hv hw
    change c v = false at hv
    change c v = true at hw
    simp [hv] at hw
  · intro u v h
    change (c u = false ∧ c v = true) ∨ (c u = true ∧ c v = false)
    rcases h with ⟨_, hne⟩
    cases hu : c u <;> cases hv : c v <;> simp_all

variable [Fintype V]

noncomputable def cutEdges (G : SimpleGraph V) (c : V → Bool) : Finset (Sym2 V) := by
  classical
  exact (crossGraph G c).edgeFinset

@[simp] theorem mem_cutEdges (G : SimpleGraph V) (c : V → Bool) (u v : V) :
    s(u,v) ∈ cutEdges G c ↔ G.Adj u v ∧ c u ≠ c v := by
  classical
  change s(u,v) ∈ (crossGraph G c).edgeFinset ↔ _
  rw [mem_edgeFinset]
  rfl

def flip (c d : V → Bool) (u : V) : Bool := if d u then !c u else c u

theorem maxCut_balance (G : SimpleGraph V) (c : V → Bool)
    (hmax : ∀ c', (cutEdges G c').card ≤ (cutEdges G c).card) (d : V → Bool) :
    (cutEdges G d).card ≤ 2 * (cutEdges (crossGraph G c) d).card := by
  classical
  let A := cutEdges (crossGraph G c) d
  let B := cutEdges G d \ A
  let C := cutEdges G c \ A
  have hA : A ⊆ cutEdges G d := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h := (mem_cutEdges (crossGraph G c) d u v).mp he
      exact (mem_cutEdges G d u v).mpr ⟨h.1.1, h.2⟩
  have hA' : A ⊆ cutEdges G c := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      exact (mem_cutEdges _ _ _ _).mpr ((mem_cutEdges _ _ _ _).mp he).1
  have hCB : cutEdges G (flip c d) = C ∪ B := by
    ext e
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [C, B, A, mem_union, mem_sdiff, mem_cutEdges, crossGraph, flip]
      cases c u <;> cases c v <;> cases d u <;> cases d v <;> simp
  have hdis : Disjoint C B := by
    rw [Finset.disjoint_left]
    intro e hc hb
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [C, B, A, mem_sdiff, mem_cutEdges, crossGraph] at hc hb
      exact hc.2 ⟨hc.1, hb.1.2⟩
  have h₁ : C.card + A.card = (cutEdges G c).card := card_sdiff_add_card_eq_card hA'
  have h₂ : B.card + A.card = (cutEdges G d).card := card_sdiff_add_card_eq_card hA
  have h₃ := hmax (flip c d)
  rw [hCB, card_union_of_disjoint hdis, ← h₁] at h₃
  change (cutEdges G d).card ≤ 2 * A.card
  omega

theorem exists_balanced_cut (G : SimpleGraph V) :
    ∃ c : V → Bool, ∀ d : V → Bool,
      (cutEdges G d).card ≤ 2 * (cutEdges (crossGraph G c) d).card := by
  classical
  obtain ⟨c, _, hc⟩ := exists_max_image (univ : Finset (V → Bool))
    (fun c ↦ (cutEdges G c).card) ⟨fun _ ↦ false, mem_univ _⟩
  exact ⟨c, maxCut_balance G c (fun d ↦ hc d (mem_univ _))⟩

end PrismCut
