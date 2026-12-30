import Mathlib

theorem Conjectures.LanglandsBridges.DanusCubicSliceCorrection : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W]
      [Module k W] (F : V → W) (R : Submodule k W),
      Function.Injective F → (∀ v w, F (v+w) = F v + F w) →
      (∀ (a : k) v, F (a • v) = a^3 • F v) →
      IsCompl R (Submodule.span k (Set.range F)) →
      (∀ a : k, ∃ b : k, b^3 = a) →
      ∀ w : W, ∃! p : R × V, w = p.1.val + F p.2) := by
  classical
  intro k V W _ _ _ _ _ F R hi ha hs hc hb w
  obtain ⟨u,v,he,hu⟩ := R.existsUnique_add_of_isCompl hc w
  have all (x : W) (h : x ∈ Submodule.span k (Set.range F)) : ∃ y, F y = x := by
    induction h using Submodule.span_induction with
    | mem x h => exact h
    | zero => exact ⟨(0:k) • (0:V),by rw [hs];simp⟩
    | add x z _ _ h g =>
      obtain ⟨y,rfl⟩ := h
      obtain ⟨t,rfl⟩ := g
      exact ⟨y+t,ha y t⟩
    | smul a x _ h =>
      obtain ⟨y,rfl⟩ := h
      obtain ⟨b,rfl⟩ := hb a
      exact ⟨b • y,hs b y⟩
  obtain ⟨y,hy⟩ := all v v.property
  refine ⟨(u,y),by change w = u.val + F y;rw [hy,he],?_⟩
  rintro ⟨r,t⟩ ht
  have h := hu r ⟨F t,Submodule.subset_span ⟨t,rfl⟩⟩ ht.symm
  exact Prod.ext h.1 (hi ((congrArg Subtype.val h.2).trans hy.symm))
