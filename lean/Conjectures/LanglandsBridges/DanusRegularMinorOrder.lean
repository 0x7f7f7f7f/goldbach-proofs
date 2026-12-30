import Mathlib

theorem Conjectures.LanglandsBridges.DanusRegularMinorOrder : (by
  classical
  exact
    ∀ (n : ℕ) (X : Type) (A : X → Fin n → PowerSeries ℂ),
      let E := fun (v : Fin n → ℂ) x =>
        ∑ j, (∑' l, PowerSeries.coeff l (A x j)) * v j
      (∀ x j, Summable (fun l => ‖PowerSeries.coeff l (A x j)‖)) →
      Function.Injective E →
      ∃ (s : Fin n → X) (d : ℕ) (u : PowerSeries ℂ),
        Function.Injective s ∧
        let M := Matrix.of (fun i j => A (s i) j)
        M.det = PowerSeries.X ^ d * u ∧ PowerSeries.constantCoeff u ≠ 0 ∧
        (Matrix.of (fun i j => ∑' l, PowerSeries.coeff l (A (s i) j))).det ≠ 0) := by
  set_option maxHeartbeats 8000000 in
    classical
    have mul (f g : PowerSeries ℂ)
        (hf : Summable (fun l => ‖PowerSeries.coeff l f‖))
        (hg : Summable (fun l => ‖PowerSeries.coeff l g‖)) :
        Summable (fun l => ‖PowerSeries.coeff l (f * g)‖) ∧
        (∑' l, PowerSeries.coeff l (f * g)) =
          (∑' l, PowerSeries.coeff l f) * (∑' l, PowerSeries.coeff l g) := by
      simp only [PowerSeries.coeff_mul]
      exact ⟨summable_norm_sum_mul_antidiagonal_of_summable_norm
        (f := fun l => PowerSeries.coeff l f) (g := fun l => PowerSeries.coeff l g) hf hg,
        (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          (f := fun l => PowerSeries.coeff l f) (g := fun l => PowerSeries.coeff l g) hf hg).symm⟩
    have minor (n : ℕ) (X : Type) (a : X → Fin n → ℂ)
        (hi : Function.Injective (fun (v : Fin n → ℂ) x => ∑ j, a x j * v j)) :
        ∃ s : Fin n → X, Function.Injective s ∧
          (Matrix.of (fun i j => a (s i) j)).det ≠ 0 := by
      classical
      let A : Matrix X (Fin n) ℂ := Matrix.of a
      have hi' : Function.Injective A.mulVec := hi
      have hsp : Submodule.span ℂ (Set.range a) = ⊤ :=
        (span_flip_eq_top_iff_linearIndependent (f := A.col)).2
          ((Matrix.mulVec_injective_iff (M := A)).1 hi')
      obtain ⟨ι, t, ht, he, hl⟩ := exists_linearIndependent' ℂ a
      let b : Module.Basis ι ℂ (Fin n → ℂ) := Module.Basis.mk hl (he.trans hsp).ge
      let e : Fin n ≃ ι := (Pi.basisFun ℂ (Fin n)).indexEquiv b
      refine ⟨t ∘ e, ht.comp e.injective, ?_⟩
      apply IsUnit.ne_zero
      apply (Matrix.isUnit_iff_isUnit_det _).1
      apply Matrix.mulVec_injective_iff_isUnit.1
      apply Matrix.mulVec_injective_iff.2
      apply span_flip_eq_top_iff_linearIndependent.1
      change Submodule.span ℂ (Set.range ((a ∘ t) ∘ ⇑e)) = ⊤
      rw [e.surjective.range_comp, he, hsp]
    
    
    intro n X A E ha hi
    obtain ⟨s,hs,hdet⟩ := minor n X (fun x j => ∑' l, PowerSeries.coeff l (A x j)) hi
    let Z := {f : PowerSeries ℂ | Summable (fun l => PowerSeries.coeff l f)}
    have ss (f : PowerSeries ℂ) (h : f ∈ Z) : Summable (fun l => PowerSeries.coeff l f) := h
    have za {f g : PowerSeries ℂ} (hf : f ∈ Z) (hg : g ∈ Z) : f + g ∈ Z := by
      change Summable (fun l => PowerSeries.coeff l (f+g))
      simp only [map_add]
      exact (ss f hf).add (ss g hg)
    have zn {f : PowerSeries ℂ} (hf : f ∈ Z) : -f ∈ Z := by
      change Summable (fun l => PowerSeries.coeff l (-f))
      simp only [map_neg]
      exact (ss f hf).neg
    have zm {f g : PowerSeries ℂ} (hf : f ∈ Z) (hg : g ∈ Z) : f*g ∈ Z :=
      (mul f g (ss f hf).norm (ss g hg).norm).1.of_norm
    have z1 : (1 : PowerSeries ℂ) ∈ Z := by
      change Summable (fun l => PowerSeries.coeff l (1 : PowerSeries ℂ))
      simp only [PowerSeries.coeff_one]
      exact summable_of_ne_finset_zero (s := {0}) (fun n hn => if_neg (by simpa using hn))
    let R := Subring.mk' Z ⟨⟨Z,zm⟩,z1⟩ ⟨⟨⟨Z,za⟩,by simp [Z]⟩,zn⟩ rfl rfl
    have sm (f : R) : Summable (fun l => PowerSeries.coeff l f.val) := f.property
    let ev : R →+* ℂ := {
      toFun := fun f => ∑' l, PowerSeries.coeff l f.val
      map_zero' := by simp
      map_one' := by simp [PowerSeries.coeff_one]
      map_add' := by
        intro f g
        simp only [Subring.coe_add, map_add]
        exact (sm f).tsum_add (sm g)
      map_mul' := by
        intro f g
        exact (mul f.val g.val (sm f).norm (sm g).norm).2 }
    let Q : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨A (s i) j,(ha (s i) j).of_norm⟩
    let M := Matrix.of (fun i j => A (s i) j)
    have hM : M.det ≠ 0 := by
      have hn : ev Q.det ≠ 0 := by rw [ev.map_det]; exact hdet
      intro h
      apply hn
      have he : Q.det = 0 := by
        apply Subtype.ext
        change R.subtype Q.det = 0
        rw [R.subtype.map_det]
        exact h
      rw [he,map_zero]
    refine ⟨s, M.det.order.toNat, M.det.divXPowOrder, hs,
      PowerSeries.X_pow_order_mul_divXPowOrder.symm, ?_,hdet⟩
    exact mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hM
