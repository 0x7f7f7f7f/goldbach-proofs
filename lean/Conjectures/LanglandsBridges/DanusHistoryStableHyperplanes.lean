import Mathlib

theorem Conjectures.LanglandsBridges.DanusHistoryStableHyperplanes : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (T : Module.End k V), IsNilpotent T →
      ∀ H : Submodule k V,
        ((H ≠ ⊤ ∧ H ≤ H.comap T ∧
          (∀ W : Submodule k V, H < W → W ≤ W.comap T → W = ⊤)) ↔
          (LinearMap.range T ≤ H ∧ Module.finrank k (V ⧸ H) = 1))) := by
  intro k V _ _ _ _ T hT H
  obtain ⟨n, hn⟩ := hT
  have hco : IsCoatom H ↔ Module.finrank k (V ⧸ H) = 1 := by
    rw [← isSimpleModule_iff_isCoatom, isSimpleModule_iff_finrank_eq_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hr : LinearMap.range T ≤ H := by
      by_contra hc
      have h4 : H ⊔ LinearMap.range T = ⊤ := by
        refine h3 _ (lt_of_le_of_ne le_sup_left ?_) ?_
        · intro h
          exact hc (h ▸ le_sup_right)
        · intro x _
          exact Submodule.mem_sup_right ⟨x, rfl⟩
      have h5 : ∀ m x, ∃ y ∈ H, ∃ z, x = y + (T^m) z := by
        intro m
        induction m with
        | zero => intro x; exact ⟨0, H.zero_mem, x, by simp⟩
        | succ m ih =>
          intro x
          obtain ⟨y, hy, z, hz⟩ := ih x
          obtain ⟨y', hy', _, ⟨w, rfl⟩, hz'⟩ := Submodule.mem_sup.mp
            (show z ∈ H ⊔ LinearMap.range T by rw [h4]; trivial)
          have h6 : ∀ j, (T^j) y' ∈ H := by
            intro j
            induction j with
            | zero => simpa using hy'
            | succ j ihj =>
              rw [pow_succ']
              exact h2 ihj
          refine ⟨y + (T^m) y', H.add_mem hy (h6 m), w, ?_⟩
          rw [hz, ← hz', map_add, pow_succ, add_assoc]
          rfl
      apply h1
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, hy, z, hz⟩ := h5 n x
      rw [hz, hn]
      simpa using hy
    refine ⟨hr, hco.mp ⟨h1, fun W hW => h3 W hW fun x _ => hW.le (hr ⟨x, rfl⟩)⟩⟩
  · rintro ⟨hr, h1⟩
    have h2 := hco.mpr h1
    exact ⟨h2.1, fun x _ => hr ⟨x, rfl⟩, fun W hW _ => h2.2 W hW⟩
