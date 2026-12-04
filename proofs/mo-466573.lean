import OMAStatements.S_mo_466573

open OMA.S_mo_466573 in
theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ _ _ _ _ φ ω hω
  obtain ⟨⟨hpos, h1⟩, hn⟩ := hω
  refine ⟨⟨?_, by simpa using h1⟩, ?_⟩
  · intro x hx
    have hm : 0 ≤ φ x := by simpa using OrderHomClass.mono φ hx
    exact hpos _ hm
  · intro ι _ _ _ y a hsa hmono hlub
    apply hn ι (fun i => φ (y i)) (φ a)
    · exact fun i => (hsa i).map φ
    · exact (OrderHomClass.mono φ).comp hmono
    · have hImage := (OrderIso.isLUB_image' (OrderIsoClass.toOrderIso φ)).2 hlub
      rw [← Set.range_comp] at hImage
      exact hImage
