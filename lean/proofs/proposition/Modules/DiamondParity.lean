import Mathlib.Data.Fin.Basic

namespace PrismCut

private theorem remaining_port_impossible (p : Fin 4 → Option (Fin 4))
    (hsym : ∀ i j, p i = some j → i ≠ j ∧ p j = some i)
    {a b c d : Fin 4} (hcover : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d)
    (ha : p a = none) (hbc : p b = some c) (hdb : d ≠ b) (hdc : d ≠ c) :
    p d = none := by
  cases h : p d with
  | none => rfl
  | some i =>
    have ⟨hdi, hid⟩ := hsym d i h
    rcases hcover i with hi | hi | hi | hi
    · rw [hi, ha] at hid
      contradiction
    · rw [hi] at hid
      exact (hdc (Option.some.inj (hid.symm.trans hbc))).elim
    · rw [hi] at hid
      exact (hdb (Option.some.inj (hid.symm.trans (hsym b c hbc).2))).elim
    · exact (hdi hi.symm).elim

private theorem other_port (p : Fin 4 → Option (Fin 4))
    (hsym : ∀ i j, p i = some j → i ≠ j ∧ p j = some i)
    {a b : Fin 4} (hcover : ∀ i, i = a ∨ i = b ∨ i = 2 ∨ i = 3)
    (ha : p a = none) (hb2 : b ≠ 2) (hb3 : b ≠ 3)
    (h2 : p 2 ≠ none) (h3 : p 3 ≠ none) : p b = none := by
  cases h : p b with
  | none => rfl
  | some i =>
    have ⟨hbi, hib⟩ := hsym b i h
    rcases hcover i with rfl | rfl | rfl | rfl
    · simp [ha] at hib
    · exact (hbi rfl).elim
    · exact (h3 (remaining_port_impossible p hsym hcover ha h hb3.symm (by decide))).elim
    · have hcover' (j : Fin 4) : j = a ∨ j = b ∨ j = 3 ∨ j = 2 := by
        rcases hcover j with hj | hj | hj | hj
        · exact Or.inl hj
        · exact Or.inr (Or.inl hj)
        · exact Or.inr (Or.inr (Or.inr hj))
        · exact Or.inr (Or.inr (Or.inl hj))
      exact (h2 (remaining_port_impossible p hsym hcover' ha h hb2.symm (by decide))).elim

theorem diamond_boundary_parity
    (pair : Fin 4 → Option (Fin 4))
    (hsym : ∀ i j, pair i = some j → i ≠ j ∧ pair j = some i)
    (h2 : pair 2 ≠ none) (h3 : pair 3 ≠ none) :
    pair 0 = none ↔ pair 1 = none := by
  exact ⟨fun h ↦ other_port pair hsym (by decide) h (by decide) (by decide) h2 h3,
    fun h ↦ other_port pair hsym (by decide) h (by decide) (by decide) h2 h3⟩

end PrismCut
