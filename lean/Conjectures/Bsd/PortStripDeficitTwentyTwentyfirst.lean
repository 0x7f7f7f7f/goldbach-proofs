import Mathlib

theorem Conjectures.Bsd.PortStripDeficitTwentyTwentyfirst : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s);
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ s : ℂ, 1 < s.re → s.re ≤ 3/2 → L s ≠ 0) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
    ∀ r : ℕ, 0 < r → (r : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
     ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (r:ℝ) - 1/2 < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ((20 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 < x ∧ x < 1 / 21 ∧
          39 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
      L ((10 / 9 : ℝ) : ℂ) ≠ 0 ∧ L ((8 / 7 : ℝ) : ℂ) ≠ 0)) := by
  intro lf IsL Euler hs hd E hell L hL hrank
  have h1 : L ((10 / 9 : ℝ) : ℂ) ≠ 0 :=
    hs E hell L hL _ (by simp only [Complex.ofReal_re]; norm_num)
      (by simp only [Complex.ofReal_re]; norm_num)
  have h2 : L ((8 / 7 : ℝ) : ℂ) ≠ 0 :=
    hs E hell L hL _ (by simp only [Complex.ofReal_re]; norm_num)
      (by simp only [Complex.ofReal_re]; norm_num)
  have hev := hd E hell L hL 20 (by norm_num) hrank
  refine ⟨?_, h1, h2⟩
  filter_upwards [hev, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 21 by norm_num))] with x hx hx0 hx21
  refine ⟨hx0, hx21, ?_⟩
  have hcast : (39 / 2 : ℝ) = ((20 : ℕ) : ℝ) - 1 / 2 := by norm_num
  rw [hcast]
  exact hx
