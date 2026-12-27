import Mathlib
import Conjectures.Bsd.NonvanishingRational
import Conjectures.Bsd.ClosureLowShortBridge
import Conjectures.Bsd.ClosureRadcomIndependentOfShort

-- Adapted from Conjectures.Bsd.ClosureRadcomIndependentOfShort and
-- Conjectures.Bsd.ClosureLowShortBridge, openai/math, Apache-2.0.
-- The analytic order is finite by NonvanishingRational and analytic continuation.
open WeierstrassCurve ChangePoints

theorem Conjectures.Bsd.PortLowerOfSpine : (by
  classical
  exact
    let IsLFunctionW : WeierstrassCurve ℚ → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
          (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
           ((E.baseChange (Padic p)).localPolynomial (PadicInt p)).eval₂
             (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    let IsLFunctionA : (E : WeierstrassCurve.Affine ℚ) → (ℂ → ℂ) → Prop :=
      fun E L => Differentiable ℂ L ∧
        ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun p : Nat.Primes =>
          (letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
           ((E.baseChange (Padic (p : ℕ))).localPolynomial
             (PadicInt (p : ℕ))).eval₂
             (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) (L s)
    (∀ (a b : ℤ), 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → ∀ (k : ℕ), 0 < k →
      (∃ (E : WeierstrassCurve ℚ), E.IsElliptic ∧
        ∃ u : WeierstrassCurve.VariableChange ℚ,
          u • E = WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ : WeierstrassCurve ℤ)
            (Int.castRingHom ℚ) ∧
        ∃ L : ℂ → ℂ, IsLFunctionW E L ∧ analyticOrderAt L 1 = (k : ℕ∞)) →
      ∃ P : Fin k → (WeierstrassCurve.map (⟨0, 0, 0, a, b⟩ :
          WeierstrassCurve ℤ) (Int.castRingHom ℚ)).toAffine.Point,
        ∀ v : Fin k → ℤ, (∑ i, v i • P i) = 0 → v = 0) →
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
        IsLFunctionA E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        ∃ P : Fin m → E.Point,
          ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0) ∧
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
        IsLFunctionA E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
        (m : Cardinal) ≤ Module.rank ℤ E.Point)) := by
  intro IsLFunctionW IsLFunctionA short
  have transfer : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
      IsLFunctionA E L → ∀ m : ℕ, (m : ℕ∞) ≤ analyticOrderAt L 1 →
      ∃ P : Fin m → E.Point, ∀ v : Fin m → ℤ, IsOfFinAddOrder (∑ i, v i • P i) → v = 0 := by
    intro E hE L hL m hm
    by_cases m0 : m = 0
    · subst m
      exact ⟨0, fun _ _ => Subsingleton.elim _ _⟩
    have hne : analyticOrderAt L 1 ≠ ⊤ := by
      intro htop
      have hdiff : Differentiable ℂ L := hL.1
      have ha : AnalyticOnNhd ℂ L Set.univ := fun z _ => hdiff.analyticAt z
      have he : L = fun _ => (0 : ℂ) :=
        ha.eq_of_eventuallyEq analyticOnNhd_const (z₀ := 1) (analyticOrderAt_eq_top.mp htop)
      exact Conjectures.Bsd.NonvanishingRational E L hL 3 (by norm_num) (congrFun he 3)
    let a := (analyticOrderAt L 1).toNat
    have ha : analyticOrderAt L 1 = (a : ℕ∞) := (ENat.natCast_toNat hne).symm
    rw [ha, ENat.natCast_le_natCast] at hm
    obtain ⟨⟨a₁,a₂,a₃,A,B⟩,h₁,h₂,h₃,D,c,eq⟩ :=
      Conjectures.Bsd.ClosureRcAHwExistsShort (E : WeierstrassCurve ℚ)
    change a₁ = 0 at h₁
    change a₂ = 0 at h₂
    change a₃ = 0 at h₃
    subst a₁ a₂ a₃
    have nz : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
      intro q
      apply D
      simp only [Δ,b₂,b₄,b₆,b₈]
      linear_combination -16 * q
    have points := short A B nz a (lt_of_lt_of_le (Nat.pos_of_ne_zero m0) hm)
      ⟨E,hE,c,eq,L,hL,ha⟩
    rw [← eq] at points
    obtain ⟨P,ind⟩ := points
    have hp : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr
      fun g hg i => congrFun (ind g hg) i
    have hq := (hp.comp _ (Fin.castLE_injective hm)).map' (hom E c).toIntLinearMap
      (LinearMap.ker_eq_bot.mpr (inj E c))
    refine ⟨(hom E c).toIntLinearMap ∘ (P ∘ Fin.castLE hm), fun v hv => ?_⟩
    obtain ⟨n,hn,hz⟩ := hv.exists_nsmul_eq_zero
    have hn' : (n:ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    funext i
    apply (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hq
      (fun j => (n:ℤ)*v j) ?_ i)).resolve_left hn'
    rw [← Nat.cast_smul_eq_nsmul ℤ, Finset.smul_sum] at hz
    simpa only [mul_smul] using hz
  
  refine ⟨transfer, ?_⟩
  intro E hE L hL m hm
  obtain ⟨P,hP⟩ := transfer E L hL m hm
  have hi : LinearIndependent ℤ P := Fintype.linearIndependent_iff.mpr (by
    intro v hv i
    exact congrFun (hP v (by rw [hv]; simp)) i)
  simpa using hi.cardinal_le_rank
