import Mathlib
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CommonDefs
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.HenselContent
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.StationaryPhaseA2
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.InflectionLatticeAndDualSum
import Conjectures.SunTwentyFour.HessianInflectionAndCommonContent.CrossModulusAndEntry

open SunHessianInflection

theorem Conjectures.SunTwentyFour.HessianInflectionAndCommonContent : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let eC : ℝ → ℂ := fun θ => Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let Psi : ℕ → ℕ → ℤ × ℤ → ℂ := fun d N h =>
    ∑ z ∈ Finset.range d ×ˢ Finset.range d,
      if F0 z.1 z.2 % d = N % d then
        eC ((((h.1 * (z.1 : ℤ) + h.2 * (z.2 : ℤ)) : ℤ) : ℝ) / (d : ℝ))
      else 0
  let Kd : ℕ → ℕ → ℤ × ℤ → ℂ := fun d N h =>
    ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * Psi d N h
  let beta : ℕ → ℕ → ℕ → ℂ := fun N r m =>
    ∏ p ∈ m.primeFactors.filter (fun p => ¬ (p ∣ r)), ((rho p N : ℂ) / (p : ℂ))
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  exact
    (∀ h1 h2 : ℤ, (h1 ≠ 0 ∨ h2 ≠ 0) →
      h1 ^ 4 - 2244674 * h1 ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 ≠ 0 ∧
      (12 * h1 - h2) ^ 4 - 2244674 * (12 * h1 - h2) ^ 2 * h2 ^ 2 + 577 * h2 ^ 4 ≠ 0) ∧
    (∀ (N r m : ℕ) (h : ℤ × ℤ),
      1 ≤ r → 1 ≤ m → Nat.Coprime (r * m) (6 * 577 * N) →
      Psi (r * m) N ((m : ℤ) * h.1, (m : ℤ) * h.2) =
        (m : ℂ) * Psi r N h * beta N r m) ∧
    (∀ (W : SchwartzMap (ℝ × ℝ) ℂ) (ε : ℝ), 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ (N d : ℕ) (H : ℝ),
          1 ≤ N → 1 ≤ d → Nat.Coprime d (6 * 11 * 59 * 577 * N) → 1 ≤ H →
          (∑' h : ℤ × ℤ, if h = (0, 0) then (0 : ℝ) else ‖W ((h.1 : ℝ) / H, (h.2 : ℝ) / H) * Kd d N h‖) ≤
            C * (d : ℝ) ^ ε * (H ^ 2 + H)) ∧
    (∀ (Φ : SchwartzMap (ℝ × ℝ) ℂ) (Wm : ℝ → ℝ),
      ContDiff ℝ ⊤ Wm →
      (∀ x, Wm x ≠ 0 → (1 : ℝ) / 2 < x ∧ x < 4) →
      ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, 0 < C ∧
          ∀ (N R M : ℕ) (P : ℝ),
            1 ≤ N → 1 ≤ R → 1 ≤ M → 1 ≤ P →
            let D : ℝ := ((R * M : ℕ) : ℝ)
            let Lbad : ℕ := 6 * 11 * 59 * 577 * N
            ‖∑ r ∈ (Finset.Icc R (2 * R)).filter (fun r => Nat.Coprime r Lbad),
              (((P ^ 2 / ((r : ℝ) ^ 2)) * (chi4 r : ℝ) : ℝ) : ℂ) *
                (∑' h : ℤ × ℤ,
                  if h = (0, 0) then (0 : ℂ)
                  else Φ (P * (h.1 : ℝ) / (r : ℝ), P * (h.2 : ℝ) / (r : ℝ)) * Psi r N h) *
                (∑ m ∈ (Finset.Icc M (2 * M)).filter (fun m => Nat.Coprime m Lbad),
                  (((chi4 m : ℝ) * Wm ((m : ℝ) / (M : ℝ)) / (m : ℝ) : ℝ) : ℂ) * beta N r m)‖ ≤
              C * ((N : ℝ) * D) ^ ε * (((R : ℝ) ^ 2) / Real.sqrt D + P * (R : ℝ) / Real.sqrt D))) := by
  have h3 := conjunct3_of_Kd_bound Kd_global_bound
  refine ⟨conjunct1, ?_, ?_, ?_⟩
  · intro N r m h hr hm hcop
    have h2 := conjunct2 N r m h hr hm hcop
    simp only [Psi, F0, eC, beta, rho] at h2
    convert h2 using 2 <;> congr!
  · intro W ε hε
    obtain ⟨C, hC, hbound⟩ := h3 W ε hε
    refine ⟨C, hC, fun N d H hN hd hcop hH => ?_⟩
    have hb := hbound N d H hN hd hcop hH
    simp only [Kd, Psi, F0, eC] at hb
    convert hb using 2; congr!
  · intro Φ Wm hWm hsupp ε hε
    obtain ⟨C, hC, hbound⟩ := conjunct4_of_conjunct3 h3 Φ Wm hWm hsupp ε hε
    refine ⟨C, hC, fun N R M P hN hR hM hP => ?_⟩
    have hb := hbound N R M P hN hR hM hP
    simp only [Psi, F0, eC, beta, rho, chi4, Lbad] at hb
    convert hb using 2; congr!
