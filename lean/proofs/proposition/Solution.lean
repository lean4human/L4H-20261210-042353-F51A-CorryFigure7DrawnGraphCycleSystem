import Target

open SimpleGraph

private abbrev CorryCone.EdgeIndex :=
  {p : Fin 7 × Fin 7 //
    p.1 ≠ 0 ∧ p.1 < p.2 ∧ CorryFigureSeven.part p.1 ≠ CorryFigureSeven.part p.2}

private def CorryCone.triangle (u v : Fin 7) : Set (Sym2 (Fin 7)) :=
  {s(u, v), s(0, u), s(0, v)}

private theorem CorryCone.triangle_symm (u v : Fin 7) :
    CorryCone.triangle u v = CorryCone.triangle v u := by
  ext e
  simp [CorryCone.triangle, Sym2.eq_swap, or_comm]

private theorem CorryCone.spoke (u : Fin 7) (hu : u ≠ 0) :
    CorryFigureSeven.graph.Adj 0 u := by
  change CorryFigureSeven.part 0 ≠ CorryFigureSeven.part u
  revert u
  decide

private theorem CorryCone.triangle_circuit {u v : Fin 7} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : CorryFigureSeven.graph.Adj u v) :
    CorryFigureSeven.IsCircuit (CorryCone.triangle u v) := by
  let p := Walk.cons h ((CorryCone.spoke v hv).symm.toWalk)
  have hp : p.IsPath := by simp [p, Walk.cons_isPath_iff, hu, hv, h.ne]
  have he : s(0, u) ∉ p.edges := by
    simp [p, hu, Ne.symm hv, h.ne]
  refine ⟨0, Walk.cons (CorryCone.spoke u hu) p,
    SimpleGraph.Path.cons_isCycle ⟨p, hp⟩ _ he, ?_⟩
  ext e
  simp [p, CorryCone.triangle, Adj.toWalk, Walk.edgeSet_cons, Sym2.eq_swap,
    or_left_comm]

private theorem CorryCone.chord {u v i j : Fin 7} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : s(u, v) ∈ CorryCone.triangle i j) :
    (u = i ∧ v = j) ∨ (u = j ∧ v = i) := by
  simpa [CorryCone.triangle, Sym2.eq_iff, hu, hv] using h

private theorem CorryCone.spoke_mem {u i j : Fin 7} (hi : i ≠ 0) (hj : j ≠ 0) :
    s(0, u) ∈ CorryCone.triangle i j ↔ u = i ∨ u = j := by
  simp [CorryCone.triangle, Ne.symm hi, Ne.symm hj]

private def CorryCone.family : Set (Set (Sym2 (Fin 7))) :=
  Set.range fun e : CorryCone.EdgeIndex => CorryCone.triangle e.val.1 e.val.2

private theorem CorryCone.index_right_ne (e : CorryCone.EdgeIndex) : e.val.2 ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) e.property.2.1)

private theorem CorryCone.family_card : CorryCone.family.ncard = 12 := by
  unfold CorryCone.family
  rw [Set.ncard_range_of_injective]
  · rw [Nat.card_eq_fintype_card]
    decide
  · intro e f h
    change CorryCone.triangle e.val.1 e.val.2 = CorryCone.triangle f.val.1 f.val.2 at h
    have hm : s(e.val.1, e.val.2) ∈ CorryCone.triangle f.val.1 f.val.2 := by
      rw [← h]
      simp [CorryCone.triangle]
    rcases CorryCone.chord e.property.1 (CorryCone.index_right_ne e) hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · have hlt := e.property.2.1
      rw [h1, h2] at hlt
      exact (lt_asymm hlt f.property.2.1).elim

private theorem CorryCone.circuit_is_matroid_cycle {D : Set (Sym2 (Fin 7))}
    (h : CorryFigureSeven.IsCircuit D) : CorryFigureSeven.IsMatroidCycle D :=
  fun _ he => ⟨D, h, he, Set.Subset.rfl⟩

private def CorryCone.rim (S : Set (Set (Sym2 (Fin 7)))) : SimpleGraph (Fin 7) where
  Adj u v := u ≠ 0 ∧ v ≠ 0 ∧ CorryFigureSeven.graph.Adj u v ∧ CorryCone.triangle u v ∈ S
  symm := ⟨fun u v h =>
    ⟨h.2.1, h.1, h.2.2.1.symm, CorryCone.triangle_symm u v ▸ h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1.ne rfl⟩

private def CorryCone.uniqueGraph (S : Set (Set (Sym2 (Fin 7)))) : SimpleGraph (Fin 7) where
  Adj u v := CorryFigureSeven.graph.Adj u v ∧ s(u, v) ∈ CorryFigureSeven.uniqueUnion S
  symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem CorryCone.rim_le_unique {S : Set (Set (Sym2 (Fin 7)))}
    (hS : S ⊆ CorryCone.family) : CorryCone.rim S ≤ CorryCone.uniqueGraph S := by
  intro u v huv
  obtain ⟨hu, hv, hG, ht⟩ := huv
  refine ⟨hG, ⟨CorryCone.triangle u v, ⟨ht, by simp [CorryCone.triangle]⟩, ?_⟩⟩
  intro D hD
  obtain ⟨e, rfl⟩ := hS hD.1
  rcases CorryCone.chord hu hv hD.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact CorryCone.triangle_symm _ _

private theorem CorryCone.unique_spoke {S : Set (Set (Sym2 (Fin 7)))}
    (hS : S ⊆ CorryCone.family) {u v : Fin 7} (h : (CorryCone.rim S).Adj u v)
    (only : ∀ w, (CorryCone.rim S).Adj u w → w = v) :
    (CorryCone.uniqueGraph S).Adj 0 u := by
  obtain ⟨hu, hv, huv, ht⟩ := h
  refine ⟨CorryCone.spoke u hu, ⟨CorryCone.triangle u v, ⟨ht, by simp [CorryCone.triangle]⟩, ?_⟩⟩
  intro D hD
  obtain ⟨e, rfl⟩ := hS hD.1
  have he := e.property.1
  have he' := CorryCone.index_right_ne e
  have hG : CorryFigureSeven.graph.Adj e.val.1 e.val.2 := e.property.2.2
  rcases (CorryCone.spoke_mem he he').mp hD.2 with hleft | hright
  · subst u
    have hv' := only e.val.2 ⟨he, he', hG, hD.1⟩
    change CorryCone.triangle e.val.1 e.val.2 = CorryCone.triangle e.val.1 v
    rw [hv']
  · subst u
    have hsymm : (CorryCone.rim S).Adj e.val.2 e.val.1 :=
      ((show (CorryCone.rim S).Adj e.val.1 e.val.2 from ⟨he, he', hG, hD.1⟩)).symm
    have hv' := only e.val.1 hsymm
    change CorryCone.triangle e.val.1 e.val.2 = CorryCone.triangle e.val.2 v
    rw [← hv']
    exact CorryCone.triangle_symm _ _

private theorem CorryCone.longest_start {G : SimpleGraph (Fin 7)}
    (hG : G.IsAcyclic) {u v : Fin 7} {p : G.Walk u v} (hp : p.IsPath)
    (hmax : ∀ u' v' (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length)
    {w : Fin 7} (hw : G.Adj u w) : w = p.snd := by
  apply hG.eq_snd_of_adj_start hp hw
  by_contra hmem
  have hnew : (Walk.cons hw.symm p).IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hp, hmem⟩
  have hle := hmax _ _ _ hnew
  simp at hle

private theorem CorryCone.no_center {S : Set (Set (Sym2 (Fin 7)))} {u v : Fin 7}
    (p : (CorryCone.rim S).Walk u v) (hu : u ≠ 0) : 0 ∉ p.support := by
  induction p with
  | nil => simpa using Ne.symm hu
  | cons h p ih =>
    simp only [Walk.support_cons, List.mem_cons, not_or]
    exact ⟨Ne.symm hu, ih h.2.1⟩

private theorem CorryCone.circuit_of_cycle {S : Set (Set (Sym2 (Fin 7)))}
    {u : Fin 7} (p : (CorryCone.uniqueGraph S).Walk u u) (hp : p.IsCycle) :
    ∃ D, CorryFigureSeven.IsCircuit D ∧ D ⊆ CorryFigureSeven.uniqueUnion S := by
  have hle : CorryCone.uniqueGraph S ≤ CorryFigureSeven.graph := fun _ _ h => h.1
  refine ⟨p.edgeSet, ⟨u, p.mapLe hle, hp.mapLe hle, (p.edgeSet_mapLe_eq_edgeSet hle).symm⟩, ?_⟩
  intro e he
  have h := p.edgeSet_subset_edgeSet he
  revert h
  refine Sym2.ind (fun a b h => ?_) e
  exact (show CorryFigureSeven.graph.Adj a b ∧
    s(a, b) ∈ CorryFigureSeven.uniqueUnion S from h).2

private theorem CorryCone.subfamily {S : Set (Set (Sym2 (Fin 7)))}
    (hS : S ⊆ CorryCone.family) (hne : S.Nonempty) :
    ∃ D, CorryFigureSeven.IsCircuit D ∧ D ⊆ CorryFigureSeven.uniqueUnion S := by
  classical
  let R := CorryCone.rim S
  let U := CorryCone.uniqueGraph S
  have hle : R ≤ U := CorryCone.rim_le_unique hS
  by_cases hforest : R.IsAcyclic
  · obtain ⟨D, hD⟩ := hne
    obtain ⟨e, rfl⟩ := hS hD
    have he : R.Adj e.val.1 e.val.2 :=
      ⟨e.property.1, CorryCone.index_right_ne e, e.property.2.2, hD⟩
    obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length R
    have hpos : 0 < p.length := by
      have h := hmax _ _ he.toWalk (by simpa using he.ne)
      exact Nat.lt_of_succ_le (by simpa using h)
    have hnotnil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hpos
    have hstart : R.Adj u p.snd := p.adj_snd hnotnil
    have hrev : ¬ p.reverse.Nil := by simpa using hnotnil
    have hlast : R.Adj v p.reverse.snd := p.reverse.adj_snd hrev
    have hu := hstart.1
    have hfinish := hlast.1
    have hleft : U.Adj 0 u :=
      CorryCone.unique_spoke hS hstart (fun _ => CorryCone.longest_start hforest hp hmax)
    have hright : U.Adj 0 v := CorryCone.unique_spoke hS hlast (fun w hw =>
      CorryCone.longest_start hforest hp.reverse (fun a b q hq => by simpa using hmax a b q hq) hw)
    let p' := p.mapLe hle
    have hpath : p'.IsPath := hp.mapLe hle
    have hzero : 0 ∉ p'.support := by
      simpa [p'] using CorryCone.no_center p hu
    let q := p'.concat hright.symm
    have hq : q.IsPath := hpath.concat hzero hright.symm
    have huv : u ≠ v := mt hp.nil_iff_eq.mpr hnotnil
    have hspoke : s(0, u) ∉ q.edges := by
      rw [← Walk.mem_edgeSet, Walk.edgeSet_concat]
      intro hs
      rcases Set.mem_insert_iff.mp hs with hs | hs
      · rcases Sym2.eq_iff.mp hs with ⟨hz, _⟩ | ⟨_, huv'⟩
        · exact hfinish hz.symm
        · exact huv huv'
      · exact hzero (p'.fst_mem_support_of_mem_edges (Walk.mem_edgeSet.mp hs))
    exact CorryCone.circuit_of_cycle (Walk.cons hleft q)
      (SimpleGraph.Path.cons_isCycle ⟨q, hq⟩ _ hspoke)
  · unfold SimpleGraph.IsAcyclic at hforest
    push Not at hforest
    obtain ⟨u, p, hp⟩ := hforest
    exact CorryCone.circuit_of_cycle (p.mapLe hle) (hp.mapLe hle)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨CorryCone.family, CorryCone.family_card, ?_, fun _ => CorryCone.subfamily⟩
  intro D hD
  obtain ⟨e, rfl⟩ := hD
  exact CorryCone.circuit_is_matroid_cycle
    (CorryCone.triangle_circuit e.property.1 (CorryCone.index_right_ne e) e.property.2.2)
