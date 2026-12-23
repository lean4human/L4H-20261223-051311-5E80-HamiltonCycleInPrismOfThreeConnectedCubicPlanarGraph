import VertexCuts
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Hall

open SimpleGraph Finset

namespace PrismCut

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def outDarts (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) :
    Finset G.Dart := by
  classical exact univ.filter (fun d ↦ d.fst ∈ s)

private noncomputable def exits (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) :
    Finset G.Dart := by
  classical exact (outDarts G s).filter (fun d ↦ d.snd ∉ s)

private theorem mem_outDarts (s : Set V) (d : G.Dart) :
    d ∈ outDarts G s ↔ d.fst ∈ s := by
  classical
  simp [outDarts]

private theorem mem_exits (s : Set V) (d : G.Dart) :
    d ∈ exits G s ↔ d.fst ∈ s ∧ d.snd ∉ s := by
  classical
  simp [exits, mem_outDarts]

private theorem outDarts_card {k : ℕ} (hdeg : ∀ v, G.degree v = k) (s : Set V) :
    (outDarts G s).card = k * s.ncard := by
  classical
  have hh := card_eq_sum_card_fiberwise (f := fun d : G.Dart ↦ d.fst) (s := outDarts G s)
    (t := s.toFinset) (fun d hd ↦ Set.mem_toFinset.mpr ((mem_outDarts s d).mp hd))
  rw [hh]
  calc
    (∑ v ∈ s.toFinset, ((outDarts G s).filter fun d ↦ d.fst = v).card) =
        ∑ _ ∈ s.toFinset, k := by
      apply sum_congr rfl
      intro v hv
      have hey : (outDarts G s).filter (fun d ↦ d.fst = v) =
          univ.filter (fun d : G.Dart ↦ d.fst = v) := by
        ext d
        simp only [mem_filter, mem_univ, true_and, mem_outDarts]
        exact and_iff_right_of_imp (fun he ↦ he.symm ▸ Set.mem_toFinset.mp hv)
      rw [hey]
      exact (dart_fst_fiber_card_eq_degree G v).trans (hdeg v)
    _ = k * s.ncard := by simp [Set.ncard_eq_toFinset_card', Nat.mul_comm]

private theorem exits_odd (hdeg : ∀ v, G.degree v = 3) {s : Set V} (hs : Odd s.ncard) :
    Odd (exits G s).card := by
  classical
  let inner := (outDarts G s).filter (fun d ↦ d.snd ∈ s)
  let K := G.between s s
  let : DecidableRel K.Adj := Classical.decRel _
  let e : ↥inner ≃ K.Dart :=
    { toFun d := ⟨d.val.toProd, d.val.adj, Or.inl
        ⟨(mem_outDarts s d.val).mp (mem_filter.mp d.property).1,
          (mem_filter.mp d.property).2⟩⟩
      invFun d := ⟨⟨d.toProd, d.adj.1⟩, mem_filter.mpr
        ⟨(mem_outDarts s _).mpr (d.adj.2.elim And.left And.left),
          d.adj.2.elim And.right And.right⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  have he : inner.card = 2 * K.edgeFinset.card := by
    rw [← Fintype.card_coe, Fintype.card_congr e, dart_card_eq_twice_card_edges]
  have hd : inner.card + (exits G s).card = 3 * s.ncard := by
    rw [← outDarts_card hdeg s]
    exact card_filter_add_card_filter_not (fun d : G.Dart ↦ d.snd ∈ s)
  obtain ⟨k, hk⟩ := hs
  have hp : (exits G s).card % 2 = 1 := by omega
  exact ⟨(exits G s).card / 2, by omega⟩

private theorem exits_at_least_three (hdeg : ∀ v, G.degree v = 3)
    (hG : G.IsEdgeConnected 2) {s : Set V} (hs : Odd s.ncard) :
    3 ≤ (exits G s).card := by
  classical
  by_contra! hlo
  obtain ⟨k, hk⟩ := exits_odd hdeg hs
  have hone : (exits G s).card = 1 := by omega
  obtain ⟨d, hd⟩ := card_eq_one.mp hone
  have hdmem : d ∈ exits G s := by simp [hd]
  obtain ⟨hds, hdt⟩ := (mem_exits s d).mp hdmem
  let color (v : V) : Bool := decide (v ∈ s)
  have hpath := isEdgeConnected_two.mp hG d.edge d.fst d.snd
  have hcolor : color d.fst = color d.snd := Reachable.color_eq hpath color (by
    intro a b hab
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hab
    apply Bool.decide_congr
    constructor
    · intro ha
      by_contra hb
      let p : G.Dart := ⟨(a,b), hadj⟩
      have hp : p ∈ exits G s := (mem_exits s p).mpr ⟨ha, hb⟩
      have hpd : p = d := mem_singleton.mp (hd ▸ hp)
      exact hne (Set.mem_singleton_iff.mpr (congrArg Dart.edge hpd))
    · intro hb
      by_contra ha
      let p : G.Dart := ⟨(b,a), hadj.symm⟩
      have hp : p ∈ exits G s := (mem_exits s p).mpr ⟨hb, ha⟩
      have hpd : p = d := mem_singleton.mp (hd ▸ hp)
      exact hne (Set.mem_singleton_iff.mpr (Sym2.eq_swap.trans (congrArg Dart.edge hpd))))
  simp [color, hds, hdt] at hcolor

/-- Petersen's theorem for simple bridgeless cubic graphs, via Tutte's theorem. -/
theorem cubic_has_perfect_matching (hdeg : ∀ v, G.degree v = 3)
    (hG : G.IsEdgeConnected 2) : ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [tutte]
  intro s hbad
  let D := ((⊤ : G.Subgraph).deleteVerts s).coe
  let C : Finset D.ConnectedComponent := D.oddComponents.toFinset
  let baseSet (c : D.ConnectedComponent) : Set V := Subtype.val '' c.supp
  let E (c : D.ConnectedComponent) : Finset G.Dart := exits G (baseSet c)
  have hodd (c : D.ConnectedComponent) (hc : c ∈ C) : Odd (baseSet c).ncard := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact (Set.mem_toFinset (s := D.oddComponents)).mp hc
  have hE (c : D.ConnectedComponent) (hc : c ∈ C) : 3 ≤ (E c).card :=
    exits_at_least_three hdeg hG (hodd c hc)
  have hdis : (C : Set D.ConnectedComponent).PairwiseDisjoint E := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro d ha hb
    obtain ⟨x, hx, hxd⟩ := ((mem_exits (baseSet a) d).mp ha).1
    obtain ⟨y, hy, hyd⟩ := ((mem_exits (baseSet b) d).mp hb).1
    have he : x = y := Subtype.ext (hxd.trans hyd.symm)
    subst y
    exact hab (((ConnectedComponent.mem_supp_iff a x).mp hx).symm.trans
      ((ConnectedComponent.mem_supp_iff b x).mp hy))
  have hsub : C.biUnion E ⊆ (outDarts G s).image (fun d ↦ d.symm) := by
    intro d hd
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hd
    obtain ⟨hf, ht⟩ := (mem_exits (baseSet c) d).mp hc
    have hs : d.snd ∈ s := by
      by_contra hn
      obtain ⟨x, hx, hxd⟩ := hf
      let y : ((⊤ : G.Subgraph).deleteVerts s).verts := ⟨d.snd, by simp [hn]⟩
      have hxy : D.Adj x y := by
        have hp : d.fst ∉ s := by simpa [hxd] using x.property.2
        change ((⊤ : G.Subgraph).deleteVerts s).Adj x.val d.snd
        simp [hxd, hp, hn, d.adj]
      exact ht ⟨y, (ConnectedComponent.mem_supp_congr_adj c hxy).mp hx, rfl⟩
    exact mem_image.mpr ⟨d.symm, (mem_outDarts s _).mpr hs, Dart.symm_symm _⟩
  have hhi := (card_le_card hsub).trans (card_image_le (f := fun d : G.Dart ↦ d.symm))
  rw [card_biUnion hdis, outDarts_card hdeg] at hhi
  have hlo : C.card * 3 ≤ ∑ c ∈ C, (E c).card :=
    calc
      _ = ∑ _ ∈ C, (3 : ℕ) := by simp
      _ ≤ _ := sum_le_sum (fun c hc ↦ hE c hc)
  change s.ncard < D.oddComponents.ncard at hbad
  have hbad' : s.ncard < C.card := by
    simpa only [C, ← Set.ncard_eq_toFinset_card'] using hbad
  omega

/-- A finite regular bipartite graph of positive degree admits a perfect matching. -/
theorem regular_bipartite_has_perfect_matching {k : ℕ} (hk : 0 < k)
    (hdeg : ∀ v, G.degree v = k) (hb : G.IsBipartite) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨a, b, hab⟩ := hb.exists_isBipartiteWith
  apply exists_isPerfectMatching_of_forall_ncard_le hab
  intro s
  let neighbours : Set V := ⋃ x ∈ s, G.neighborSet x
  have hsub : (outDarts G s).image (fun d ↦ d.symm) ⊆ outDarts G neighbours := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    apply (mem_outDarts _ _).mpr
    exact Set.mem_iUnion₂.mpr ⟨a.fst, (mem_outDarts s a).mp ha, a.adj⟩
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (fun a b h ↦ by simpa using congrArg Dart.symm h),
    outDarts_card hdeg, outDarts_card hdeg] at hcard
  exact (Nat.le_of_mul_le_mul_left hcard hk)

end PrismCut
