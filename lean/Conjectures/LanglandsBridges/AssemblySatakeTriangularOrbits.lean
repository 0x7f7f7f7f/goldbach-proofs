import Mathlib

theorem Conjectures.LanglandsBridges.AssemblySatakeTriangularOrbits : (by
  classical
  exact
    ∀ (X W J : Type) [CommGroup X] [Group W] [Fintype W]
      (σ : W →* MulAut X) (P : J → MonoidAlgebra ℂ X)
      (height : X → ℕ),
      let val := fun (t : X →* ℂˣ) => MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp t)
      (∀ w m, height (σ w m) = height m) →
      (∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) = P j) →
      (∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
        height x < height m ∨ ∃ w, x = σ w m) →
      ∀ s t : X →* ℂˣ, ((∀ j, val s (P j) = val t (P j)) ↔
        ∃ w, ∀ m, s m = t (σ w m))) := by
  classical
  intro X W J _ _ _ σ P height val hheight hinv htri s t
  constructor
  · intro hval
    let orbitSum : X → MonoidAlgebra ℂ X :=
      fun m => ∑ w : W, MonoidAlgebra.single (σ w m) (1 : ℂ)
    have hcoeff_inv : ∀ (j : J) (w : W) (x : X),
        (P j).coeff (σ w x) = (P j).coeff x := by
      intro j w x
      have h := congr_arg (fun p : MonoidAlgebra ℂ X => p.coeff (σ w x)) (hinv j w)
      simp only [MonoidAlgebra.mapDomainAlgHom_apply] at h
      change (Finsupp.mapDomain (⇑(σ w)) (P j).coeff) ((σ w) x) = (P j).coeff ((σ w) x) at h
      rw [Finsupp.mapDomain_apply_of_injective (σ w).injective] at h
      exact h.symm
    have horbit_inv : ∀ (w : W) (m : X), orbitSum (σ w m) = orbitSum m := by
      intro w m
      dsimp only [orbitSum]
      refine Fintype.sum_equiv (Equiv.mulRight w) _ _ ?_
      intro u
      simp [map_mul, MulAut.mul_apply]
    have hdecomp : ∀ j : J,
        ∑ x ∈ (P j).coeff.support, (P j).coeff x • orbitSum x = (Fintype.card W : ℂ) • P j := by
      intro j
      calc
        ∑ x ∈ (P j).coeff.support, (P j).coeff x • orbitSum x
            = ∑ x ∈ (P j).coeff.support, ∑ w : W, MonoidAlgebra.single (σ w x) ((P j).coeff x) := by
              refine Finset.sum_congr rfl ?_
              intro x _
              simp [orbitSum, Finset.smul_sum, MonoidAlgebra.smul_single]
        _ = ∑ w : W, ∑ x ∈ (P j).coeff.support, MonoidAlgebra.single (σ w x) ((P j).coeff x) :=
              Finset.sum_comm
        _ = ∑ w : W, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (P j) := by
              refine Finset.sum_congr rfl ?_
              intro w _
              have hP : P j = ∑ x ∈ (P j).coeff.support, MonoidAlgebra.single x ((P j).coeff x) := by
                ext y
                have hy := congr_arg (fun f : X →₀ ℂ => f y) (Finsupp.sum_single (P j).coeff)
                simp only [Finsupp.sum, Finset.sum_apply'] at hy ⊢
                simpa [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_sum] using hy.symm
              conv_rhs => rw [hP, map_sum]
              refine Finset.sum_congr rfl ?_
              intro x _
              simp [MonoidAlgebra.mapDomainAlgHom_apply]
        _ = ∑ _w : W, P j := by
              refine Finset.sum_congr rfl ?_
              intro w _
              exact hinv j w
        _ = (Fintype.card W : ℂ) • P j := by
              rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    have hval_orbit : ∀ m : X, val s (orbitSum m) = val t (orbitSum m) := by
      suffices h : ∀ n : ℕ, ∀ m : X, height m = n → val s (orbitSum m) = val t (orbitSum m) by
        exact fun m => h (height m) m rfl
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro m hm
        obtain ⟨j, hj_ne, hj_supp⟩ := htri m
        have hsum_eq :
            ∑ x ∈ (P j).coeff.support, (P j).coeff x * val s (orbitSum x) =
            ∑ x ∈ (P j).coeff.support, (P j).coeff x * val t (orbitSum x) := by
          have hs := congr_arg (val s) (hdecomp j)
          have ht := congr_arg (val t) (hdecomp j)
          simp only [map_sum, map_smul, smul_eq_mul] at hs ht
          rw [hs, ht, hval j]
        let A := (P j).coeff.support.filter fun x => ∃ w : W, x = σ w m
        let B := (P j).coeff.support.filter fun x => ¬ ∃ w : W, x = σ w m
        have hsplit : ∀ f : X → ℂ,
            ∑ x ∈ (P j).coeff.support, f x = ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
          intro f
          simpa [A, B] using (Finset.sum_filter_add_sum_filter_not (P j).coeff.support
            (fun x => ∃ w : W, x = σ w m) f).symm
        rw [hsplit, hsplit] at hsum_eq
        have hB : ∑ x ∈ B, (P j).coeff x * val s (orbitSum x) =
                  ∑ x ∈ B, (P j).coeff x * val t (orbitSum x) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          have hx_supp : (P j).coeff x ≠ 0 := by
            exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hx).1
          have hx_not : ¬ ∃ w : W, x = σ w m := (Finset.mem_filter.mp hx).2
          have hx_lt : height x < n := by
            rcases hj_supp x hx_supp with hlt | hw
            · exact hm ▸ hlt
            · exact absurd hw hx_not
          rw [ih (height x) hx_lt x rfl]
        rw [hB] at hsum_eq
        have hA_eq := add_right_cancel hsum_eq
        have hA_val : ∀ u : X →* ℂˣ,
            ∑ x ∈ A, (P j).coeff x * val u (orbitSum x) =
            (A.card : ℂ) * (P j).coeff m * val u (orbitSum m) := by
          intro u
          have : ∑ x ∈ A, (P j).coeff x * val u (orbitSum x) =
                 ∑ _x ∈ A, (P j).coeff m * val u (orbitSum m) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            obtain ⟨w, rfl⟩ := (Finset.mem_filter.mp hx).2
            rw [hcoeff_inv j w m, horbit_inv w m]
          rw [this, Finset.sum_const, nsmul_eq_mul, mul_assoc]
        rw [hA_val s, hA_val t] at hA_eq
        have hmA : m ∈ A := by
          refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hj_ne, ⟨1, by simp⟩⟩
        have hcard_ne : (A.card : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨m, hmA⟩)
        exact mul_left_cancel₀ (mul_ne_zero hcard_ne hj_ne) hA_eq
    let g : W → (X →* ℂ) := fun w => (Units.coeHom ℂ).comp (s.comp (σ w).toMonoidHom)
    let f : W → (X →* ℂ) := fun w => (Units.coeHom ℂ).comp (t.comp (σ w).toMonoidHom)
    let S : Finset (X →* ℂ) :=
      Finset.univ.image g ∪ Finset.univ.image f
    let cg : (X →* ℂ) → ℂ := fun χ => ((Finset.univ.filter fun w : W => g w = χ).card : ℂ)
    let cf : (X →* ℂ) → ℂ := fun χ => ((Finset.univ.filter fun w : W => f w = χ).card : ℂ)
    have hsum_fun : ∀ m : X, ∑ w : W, g w m = ∑ w : W, f w m := by
      intro m
      have h := hval_orbit m
      simpa [orbitSum, val, g, f, map_sum] using h
    have hlin : ∑ χ ∈ S, (cg χ - cf χ) • (χ : X → ℂ) = 0 := by
      funext m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero]
      have hgroup : ∀ (h : W → (X →* ℂ)), (∀ w, h w ∈ S) →
          ∑ χ ∈ S, ((Finset.univ.filter fun w : W => h w = χ).card : ℂ) * χ m =
          ∑ w : W, h w m := by
        intro h hh
        rw [← Finset.sum_fiberwise_of_maps_to (g := h) (fun w _ => hh w) (fun w => h w m)]
        refine Finset.sum_congr rfl ?_
        intro χ _
        have : ∑ w ∈ Finset.univ.filter (fun w => h w = χ), h w m =
               ∑ _w ∈ Finset.univ.filter (fun w => h w = χ), χ m := by
          refine Finset.sum_congr rfl ?_
          intro w hw
          simp [(Finset.mem_filter.mp hw).2]
        rw [this, Finset.sum_const, nsmul_eq_mul]
      rw [hgroup g (fun w => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))),
          hgroup f (fun w => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)))]
      exact hsum_fun m
    have hli : LinearIndependent ℂ (fun χ : X →* ℂ => (χ : X → ℂ)) :=
      linearIndependent_monoidHom X ℂ
    have hcg_cf : cg (g 1) = cf (g 1) := by
      have hg1 : g 1 ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ 1))
      have h0 := (linearIndependent_iff'.mp hli) S (fun χ => cg χ - cf χ) hlin (g 1) hg1
      exact sub_eq_zero.mp h0
    have hcard_eq : (Finset.univ.filter fun w : W => g w = g 1).card =
                    (Finset.univ.filter fun w : W => f w = g 1).card := by
      exact Nat.cast_injective hcg_cf
    have hpos : 0 < (Finset.univ.filter fun w : W => f w = g 1).card := by
      rw [← hcard_eq]
      exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl⟩⟩
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    refine ⟨w, fun m => ?_⟩
    have hm := congr_arg (fun χ : X →* ℂ => χ m) (Finset.mem_filter.mp hw).2
    apply Units.ext
    simpa [g, f] using hm.symm
  · rintro ⟨w, hw⟩ j
    have hcomp : val s = (val t).comp (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom) := by
      apply MonoidAlgebra.algHom_ext
      · intro m
        simp [val, hw m]
      · ext
    rw [hcomp, AlgHom.comp_apply, hinv j w]
