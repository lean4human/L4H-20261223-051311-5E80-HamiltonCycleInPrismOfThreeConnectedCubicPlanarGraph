import MaxCut

open SimpleGraph Finset PrismCut

namespace PrismCut

variable {W : Type} {J : SimpleGraph W}

theorem Reachable.color_eq {x y : W} (h : J.Reachable x y) (c : W → Bool)
    (hcolor : ∀ u v, J.Adj u v → c u = c v) : c x = c y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hcolor _ _ he)

variable {V : Type} [Fintype V] {G : SimpleGraph V}

noncomputable def endpoints (G : SimpleGraph V) (d : V → Bool) (i : Bool) : Finset V := by
  classical
  exact univ.filter fun v ↦ d v = i ∧ ∃ w, G.Adj v w ∧ d v ≠ d w

@[simp] theorem mem_endpoints (G : SimpleGraph V) (d : V → Bool) (i : Bool) (v : V) :
    v ∈ endpoints G d i ↔ d v = i ∧ ∃ w, G.Adj v w ∧ d v ≠ d w := by
  classical
  simp [endpoints]

theorem endpoints_card_le (G : SimpleGraph V) (d : V → Bool) (i : Bool) :
    (endpoints G d i).card ≤ (cutEdges G d).card := by
  classical
  let w (v : V) : V := if h : ∃ w, G.Adj v w ∧ d v ≠ d w then h.choose else v
  have hadj (v : V) (hv : v ∈ endpoints G d i) : G.Adj v (w v) ∧ d v ≠ d (w v) := by
    have hv' := ((mem_endpoints _ _ _ _).mp hv).2
    simpa only [w, dite_eq_left hv'] using hv'.choose_spec
  apply card_le_card_of_injOn (fun v ↦ s(v,w v))
  · intro v hv
    exact (mem_cutEdges _ _ _ _).mpr (hadj v hv)
  · intro v hv u hu he
    rcases Sym2.eq_iff.mp he with ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    · have hc : d v = d u := ((mem_endpoints _ _ _ _).mp hv).1.trans
          ((mem_endpoints _ _ _ _).mp hu).1.symm
      exact ((hadj u hu).2 (hc.symm.trans (congrArg d h))).elim

variable [DecidableRel G.Adj]

theorem mem_endpoints_of_small_cut (h : prismBase G) (d : V → Bool) (i : Bool)
    (hne : ∃ w, d w ≠ i) (hs : (cutEdges G d).card ≤ 2) {v : V} (hv : d v = i) :
    v ∈ endpoints G d i := by
  classical
  by_contra hv'
  obtain ⟨w, hw⟩ := hne
  have hw' : w ∉ endpoints G d i := fun he ↦ hw ((mem_endpoints _ _ _ _).mp he).1
  let a : ((endpoints G d i : Set V)ᶜ : Set V) := ⟨v, hv'⟩
  let b : ((endpoints G d i : Set V)ᶜ : Set V) := ⟨w, hw'⟩
  have hc := h.2.1 (endpoints G d i) ((endpoints_card_le G d i).trans hs)
  have he := Reachable.color_eq (hc.preconnected a b) (fun u ↦ d u.val) (by
    intro u u' hAdj
    by_contra hne
    have hAdj' : G.Adj u.val u'.val := hAdj
    by_cases hi : d u.val = i
    · exact u.property ((mem_endpoints _ _ _ _).mpr ⟨hi, u'.val, hAdj', hne⟩)
    · have hi' : d u'.val = i := by
        cases i <;> cases h₁ : d u.val <;> cases h₂ : d u'.val <;> simp_all
      exact u'.property ((mem_endpoints _ _ _ _).mpr ⟨hi', u.val, hAdj'.symm, Ne.symm hne⟩))
  exact hw (he.symm.trans hv)

theorem large_cut_of_prismBase (h : prismBase G) (d : V → Bool)
    (hfalse : ∃ v, d v = false) (htrue : ∃ v, d v = true) :
    3 ≤ (cutEdges G d).card := by
  classical
  by_contra! hsmall
  have hsmall' : (cutEdges G d).card ≤ 2 := by omega
  let A := univ.filter (fun v : V ↦ d v = false)
  let B := univ.filter (fun v : V ↦ d v = true)
  have hAB : A.card + B.card = Fintype.card V := by
    have he := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v ↦ d v = false)
    simpa [A, B, Bool.not_eq_false] using he
  have hA : A.card ≤ 2 := by
    refine (card_le_card (t := endpoints G d false) ?_).trans
      ((endpoints_card_le _ _ _).trans hsmall')
    intro v hv
    obtain ⟨w, hw⟩ := htrue
    exact mem_endpoints_of_small_cut h d false ⟨w, by simp [hw]⟩ hsmall'
      (mem_filter.mp hv).2
  have hB : B.card ≤ 2 := by
    refine (card_le_card (t := endpoints G d true) ?_).trans
      ((endpoints_card_le _ _ _).trans hsmall')
    intro v hv
    obtain ⟨w, hw⟩ := hfalse
    exact mem_endpoints_of_small_cut h d true ⟨w, by simp [hw]⟩ hsmall'
      (mem_filter.mp hv).2
  have hcard := h.1
  have hfull : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have he : G.neighborFinset u = univ.erase u := by
      apply eq_of_subset_of_card_le
      · intro w hw
        exact mem_erase.mpr ⟨((mem_neighborFinset G _ _).mp hw).ne.symm, mem_univ _⟩
      · rw [card_neighborFinset_eq_degree, h.2.2.1, card_erase_of_mem (mem_univ _), card_univ]
        omega
    apply (mem_neighborFinset G _ _).mp
    rw [he]
    exact mem_erase.mpr ⟨huv.symm, mem_univ _⟩
  obtain ⟨a, a', ha, ha', haa'⟩ := one_lt_card_iff.mp (show 1 < A.card by omega)
  obtain ⟨b, b', hb, hb', hbb'⟩ := one_lt_card_iff.mp (show 1 < B.card by omega)
  have hda : d a = false := (mem_filter.mp ha).2
  have hda' : d a' = false := (mem_filter.mp ha').2
  have hdb : d b = true := (mem_filter.mp hb).2
  have hdb' : d b' = true := (mem_filter.mp hb').2
  have hab : a ≠ b := by intro he; rw [he, hdb] at hda; contradiction
  have hab' : a ≠ b' := by intro he; rw [he, hdb'] at hda; contradiction
  have ha'b : a' ≠ b := by intro he; rw [he, hdb] at hda'; contradiction
  have h₁ : s(a,b) ∈ cutEdges G d := by simp [hfull a b hab, hda, hdb]
  have h₂ : s(a,b') ∈ cutEdges G d := by simp [hfull a b' hab', hda, hdb']
  have h₃ : s(a',b) ∈ cutEdges G d := by simp [hfull a' b ha'b, hda', hdb]
  have hn₁ : s(a,b) ≠ s(a,b') := by simp [hbb', hab']
  have hn₂ : s(a,b) ≠ s(a',b) := by simp [haa', hab]
  have hn₃ : s(a,b') ≠ s(a',b) := by simp [haa', hab]
  have hsub : {s(a,b), s(a,b'), s(a',b)} ⊆ cutEdges G d := by
    simp [insert_subset_iff, h₁, h₂, h₃]
  have hle := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hn₁, hn₂]), card_insert_of_notMem (by simp [hn₃]),
    card_singleton] at hle
  omega

end PrismCut
