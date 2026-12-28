import Mathlib

theorem Conjectures.GeneralizedRamanujan.FrobeniusCycleProduct : (by
  classical
  exact ∀ (I A : Type) [Fintype I] [CommGroup A] (σ : Equiv.Perm I) (c : I → A)
    (a : A) (e f : ℕ), 0 < f → Fintype.card I = e * f →
    (∀ (i : I) (n : ℕ), 0 < n → (σ ^ n) i = i →
      ∃ m : ℕ, n = f * m ∧ (∏ j ∈ Finset.range n, c ((σ ^ j) i)) = a ^ m) →
    (∏ i, c i) = a ^ e) := by
  classical
  intro I A _ _ σ c a e f hf hc h
  have aux (S : Finset I) (hs : Set.MapsTo σ S S) :
      ∃ k : ℕ, S.card = f*k ∧ (∏ i ∈ S, c i) = a^k := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · exact ⟨0,by simp⟩
      let n := Function.minimalPeriod σ x
      have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts x)
      have hr : (σ : I → I)^[n] x = x := Function.isPeriodicPt_minimalPeriod σ x
      obtain ⟨m,hm,hp⟩ := h x n hn (by rw [Equiv.Perm.coe_pow];exact hr)
      let g (j : ℕ) := (σ : I → I)^[j] x
      let O := (Finset.range n).image g
      have hi : Set.InjOn g ↑(Finset.range n) := by
        intro j hj k hk he
        exact Function.iterate_injOn_Iio_minimalPeriod (f:=σ) (x:=x)
          (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) he
      have sub : O ⊆ S := Finset.image_subset_iff.mpr (fun j _ => (hs.iterate j) hx)
      have hO : O.image σ = O := by
        apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_image_of_injective _ σ.injective])
        apply Finset.image_subset_iff.mpr
        intro y hy
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
        have he : σ (g j) = g (j+1) := (Function.iterate_succ_apply' _ _ _).symm
        rw [he]
        rcases (show j+1 ≤ n from Finset.mem_range.mp hj).eq_or_lt with heq|hlt
        · rw [show j+1=n by omega]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn,hr.symm⟩
        exact Finset.mem_image.mpr ⟨_,Finset.mem_range.mpr hlt,rfl⟩
      have hnO : O.Nonempty := ⟨x,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hn,rfl⟩⟩
      obtain ⟨k,hk,hprod⟩ := ih _ (Finset.sdiff_ssubset sub hnO) (by
        intro y hy
        obtain ⟨hy,hno⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨hs hy,fun hmem => hno ?_⟩
        rw [←hO] at hmem
        obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hmem
        exact σ.injective he ▸ hz)
      refine ⟨k+m,?_,?_⟩
      · have ho : O.card = f*m := by unfold O;rw [Finset.card_image_of_injOn hi,Finset.card_range,hm]
        rw [mul_add,←hk,←ho,Finset.card_sdiff_add_card_eq_card sub]
      · simp only [Equiv.Perm.coe_pow] at hp
        rw [←Finset.prod_sdiff sub,hprod,pow_add]
        exact congrArg (a^k * ·) ((Finset.prod_image hi).trans hp)
  obtain ⟨k,hk,hp⟩ := aux Finset.univ (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ,hc,mul_comm e] at hk
  rwa [Nat.eq_of_mul_eq_mul_left hf hk]
