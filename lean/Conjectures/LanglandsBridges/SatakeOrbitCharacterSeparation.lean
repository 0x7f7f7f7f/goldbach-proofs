import Mathlib

theorem Conjectures.LanglandsBridges.SatakeOrbitCharacterSeparation : (by
  classical
  exact
    ∀ (X W : Type) [CommGroup X] [Group W] [Fintype W]
      (σ : W →* MulAut X) (s t : X →* ℂˣ),
      Iff (∀ m : X, ∑ w : W, (s (σ w m) : ℂ) = ∑ w : W, (t (σ w m) : ℂ))
        (∃ w : W, ∀ m : X, s m = t (σ w m))) := by
  classical
  intro X W _ _ _ σ s t
  constructor
  · intro h
    let c (u : X →* ℂˣ) (w : W) := (Units.coeHom ℂ).comp (u.comp (σ w).toMonoidHom)
    have H : (∑ w, ⇑(c s w)) = ∑ w, ⇑(c t w) := by
      funext m
      rw [Finset.sum_apply, Finset.sum_apply]
      exact h m
    let l := linearIndependent_monoidHom X ℂ
    obtain ⟨f, hf⟩ := ((Finsupp.lapply (R := ℂ) (M := ℂ) (c s 1)).comp l.repr).exists_extend
    have val (u : X →* ℂ) : f ⇑u = if u = c s 1 then 1 else 0 := by
      let y : Submodule.span ℂ (Set.range (fun v : X →* ℂ => ⇑v)) :=
        ⟨⇑u, Submodule.subset_span ⟨u, rfl⟩⟩
      have he := LinearMap.congr_fun hf y
      change f ⇑u = (l.repr y) (c s 1) at he
      rw [he, l.repr_eq_single u y rfl, Finsupp.single_apply]
    replace H := congrArg f H
    simp only [map_sum, val, Finset.sum_boole] at H
    have hn : 0 < (Finset.univ.filter fun w => c s w = c s 1).card :=
      Finset.card_pos.mpr ⟨1, by simp⟩
    norm_cast at H
    rw [H] at hn
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hn
    refine ⟨w, fun m => Units.ext ?_⟩
    have he := DFunLike.congr_fun (Finset.mem_filter.mp hw).2.symm m
    simpa [c] using he
  · rintro ⟨w, hw⟩ m
    simpa only [hw, Equiv.coe_mulLeft, map_mul, MulAut.mul_apply] using
      Equiv.sum_comp (Equiv.mulLeft w) (fun v => (t (σ v m) : ℂ))
