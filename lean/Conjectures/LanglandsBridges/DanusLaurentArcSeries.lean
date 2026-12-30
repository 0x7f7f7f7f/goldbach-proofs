import Mathlib

theorem Conjectures.LanglandsBridges.DanusLaurentArcSeries : (by
  classical
  exact
    ∀ (n : ℕ) (z : Fin n → ℂ),
      let R := AddMonoidAlgebra ℂ (Fin n → ℤ)
      let ev := fun (p : R) (t : ℂ) =>
        p.coeff.sum (fun m c => c * ∏ j, Complex.exp (t * z j) ^ m j)
      ∃ γ : R →ₐ[ℂ] PowerSeries ℂ, ∀ p : R,
        (∀ t : ℂ, HasSum (fun l => PowerSeries.coeff l (γ p) * t^l) (ev p t)) ∧
        (∀ t : ℂ, Summable (fun l => ‖PowerSeries.coeff l (γ p) * t^l‖)) ∧
        ∀ l, PowerSeries.coeff l (γ p) =
          p.coeff.sum (fun m c => c * (∑ j, (m j : ℂ) * z j)^l / (Nat.factorial l : ℂ))) := by
  classical
  intro n z R ev
  let a (m : Fin n → ℤ) : ℂ := ∑ j, (m j : ℂ) * z j
  let h : Multiplicative (Fin n → ℤ) →* PowerSeries ℂ :=
    { toFun := fun m => PowerSeries.rescale (a m.toAdd) (PowerSeries.exp ℂ)
      map_one' := by
        change PowerSeries.rescale (a 0) _ = _
        simp [a]
      map_mul' := by
        intro x y
        change PowerSeries.rescale (a (x.toAdd + y.toAdd)) _ = _
        have e (u v : Fin n → ℤ) : a (u+v) = a u + a v := by
          simp [a,add_mul,Finset.sum_add_distrib]
        rw [e,PowerSeries.exp_mul_exp_eq_exp_add] }
  let γ := AddMonoidAlgebra.lift ℂ (PowerSeries ℂ) (Fin n → ℤ) h
  refine ⟨γ,?_⟩
  intro p
  have co (l : ℕ) : PowerSeries.coeff l (γ p) =
      ∑ m ∈ p.coeff.support, p.coeff m * (a m)^l / (Nat.factorial l : ℂ) := by
    unfold γ
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro m _
    rw [PowerSeries.coeff_smul]
    change p.coeff m * PowerSeries.coeff l (PowerSeries.rescale (a m) (PowerSeries.exp ℂ)) = _
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv, mul_assoc]
  have hs (t : ℂ) : HasSum (fun l => PowerSeries.coeff l (γ p) * t^l) (ev p t) := by
    simp only [co, Finset.sum_mul, ev, Finsupp.sum]
    apply hasSum_sum
    intro m _
    have e : (∏ j, Complex.exp (t * z j) ^ m j) = Complex.exp (a m * t) := by
      unfold a
      rw [Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl ?_
      intro j _
      rw [← Complex.exp_int_mul]
      congr 1
      ring
    rw [e, Complex.exp_eq_exp_ℂ]
    refine ((NormedSpace.expSeries_div_hasSum_exp (a m * t)).mul_left (p.coeff m)).congr_fun ?_
    intro l
    rw [mul_pow]
    ring
  exact ⟨hs,fun t => summable_norm_iff.mpr (hs t).summable,co⟩
