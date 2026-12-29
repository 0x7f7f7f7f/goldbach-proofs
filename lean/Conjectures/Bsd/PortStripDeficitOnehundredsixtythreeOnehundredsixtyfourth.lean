import Mathlib

theorem Conjectures.Bsd.PortStripDeficitOnehundredsixtythreeOnehundredsixtyfourth : (by
  classical
  exact
    let lf : WeierstrassCurve ℚ → ℂ → Nat.Primes → ℂ := fun E s p =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    let IsL : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    let Euler : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop := fun E L =>
      ∀ s : ℂ, 3 / 2 < s.re → HasProd (lf E s) (L s)
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ∀ s : ℂ, 1 < s.re → s.re ≤ 3 / 2 → L s ≠ 0) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ∀ r : ℕ, 0 < r → ((r : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
        ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (r : ℝ) - 1 / 2 < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) →
    (∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∀ L : ℂ → ℂ, IsL E L →
      ((163 : ℕ) : Cardinal) ≤ Module.rank ℤ E.toAffine.Point →
      (∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (325 / 2 : ℝ) < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) ∧
      L ((149 / 148 : ℝ) : ℂ) ≠ 0 ∧ L ((148 / 147 : ℝ) : ℂ) ≠ 0 ∧
      L ((147 / 146 : ℝ) : ℂ) ≠ 0)) := by
  classical
  intro lf il eu hstrip hgrowth E hE L hL hr
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert hgrowth E hE L hL 163 (by decide) hr using 2
    norm_num
  · exact hstrip E hE L hL ((149/148 : ℝ) : ℂ) (by simp; norm_num) (by simp; norm_num)
  · exact hstrip E hE L hL ((148/147 : ℝ) : ℂ) (by simp; norm_num) (by simp; norm_num)
  · exact hstrip E hE L hL ((147/146 : ℝ) : ℂ) (by simp; norm_num) (by simp; norm_num)
