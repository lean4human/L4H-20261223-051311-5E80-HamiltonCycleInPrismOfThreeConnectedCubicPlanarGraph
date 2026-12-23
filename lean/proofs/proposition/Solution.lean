import Target
import FinishAssembly

open SimpleGraph

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro V _ _ G _ h
  obtain ⟨H,F,hHG,hb,hc,hFH,hcyc,hd⟩ := PrismCut.frozen_has_bipartite_cycle_factor h
  have hF : F.IsBipartite := by
    obtain ⟨c,hcol⟩ := hb
    exact ⟨c, fun he ↦ hcol (hFH he)⟩
  obtain ⟨A,B,hab,_,hm⟩ := PrismCut.bipartite_cycles_split hcyc hF
  let data : PrismCut.SplitFactor H :=
    { factor := F
      layer := fun i ↦ if i = 0 then A else B
      le := hFH
      layer_sup := by simpa using hab
      layer_degree := by
        intro i v hv
        split
        · exact (hm v hv).1
        · exact (hm v hv).2
      degree := hd }
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by have := h.1; omega)
  obtain ⟨x,P,hP⟩ := data.prism_hamiltonian hc
  have hle : H.boxProd (⊤ : SimpleGraph (Fin 2)) ≤ G.boxProd (⊤ : SimpleGraph (Fin 2)) := by
    intro a b h
    rw [boxProd_adj] at h ⊢
    exact h.elim (fun he ↦ Or.inl ⟨hHG he.1, he.2⟩) Or.inr
  exact ⟨x, P.mapLe hle, hP.map (f := Hom.ofLE hle) Function.bijective_id⟩
