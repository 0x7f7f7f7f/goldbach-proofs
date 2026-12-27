import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Affine
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Smooth
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Base
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Small
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Cover
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Force
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Bridge
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Finish

theorem Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let OddPrimitiveSun24 : ℕ → Prop := fun n =>
    ∃ x y z w : ℕ,
      n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ z ≤ w ∧ IsSquare x ∧ IsSquare (x + 24 * y) ∧
      ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ x ∧ p ∣ y ∧ p ∣ z ∧ p ∣ w)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let chi4 : ℕ → ℤ := fun n =>
    if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0
  exact
    (∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p (6 * 577) →
      letI : Fact p.Prime := ⟨hp⟩
      ∀ u v : ZMod p × ZMod p,
        let ep : ZMod p → ℂ := fun x =>
          Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℂ) / (p : ℂ)))
        let Psi : ZMod p → ZMod p × ZMod p → ℂ := fun n w =>
          ∑ z ∈ Finset.univ.filter (fun z : ZMod p × ZMod p =>
            z.1 ^ 4 + (z.2 * (z.1 + 6 * z.2)) ^ 2 = n), ep (w.1 * z.1 + w.2 * z.2)
        let SAff : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
          Finset.univ.filter (fun xy =>
            xy ≠ ((0, 0), (0, 0)) ∧
            xy.1.1 ^ 4 + (xy.1.2 * (xy.1.1 + 6 * xy.1.2)) ^ 2 =
            xy.2.1 ^ 4 + (xy.2.2 * (xy.2.1 + 6 * xy.2.2)) ^ 2)
        let SHAff : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) :=
          SAff.filter (fun xy =>
            u.1 * xy.1.1 + u.2 * xy.1.2 = v.1 * xy.2.1 + v.2 * xy.2.2)
        ((p - 1 : ℕ) : ℂ) * (∑ n : ZMod p, Psi n u * starRingEnd ℂ (Psi n v)) =
          ((p - 1 : ℕ) : ℂ) - (SAff.card : ℂ) + (p : ℂ) * (SHAff.card : ℂ)) ∧
    (∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∃ K : ℝ, 0 < K ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
        ∀ (P a0 t0 : ℕ), N0 ≤ P → a0 < L → t0 < L →
          let X : ℕ := P ^ 4
          let box : Finset (ℕ × ℕ) :=
            (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
              (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
          let Wsum : ℝ := ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
          let Ep : ℕ → ℕ → ℝ := fun p N =>
            (∑ ξ ∈ box, if F0 ξ.1 ξ.2 % p = N % p then W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) else 0) -
            ((rho p N : ℝ) / ((p : ℝ) ^ 2)) * Wsum
          ∑ N ∈ Finset.Icc X (2 * X),
            (∑ p ∈ (Finset.Icc (P ^ 2 / 2) (2 * P ^ 2)).filter
              (fun p => p.Prime ∧ Nat.Coprime p (6 * 577 * N)), (chi4 p : ℝ) * Ep p N) ^ 2 ≤
            K * (X : ℝ) * (P : ℝ) ^ 3 / Real.log (P : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 1 ≤ X →
          (((Finset.Icc 1 X).filter (fun n => FourthPowerFree n ∧ ¬ OddPrimitiveSun24 n)).card : ℝ) ≤
            C * (X : ℝ) ^ ((11 : ℝ) / 16 + ε))) := by
  classical
  refine ⟨OP.affine, OP.smooth, ?_⟩
  intro ε hε
  obtain ⟨C,hC,hbound⟩ :=
    OP.finish_bound (OP.bridge (OP.force OP.base_est OP.small_est OP.cover)) ε hε
  refine ⟨C,hC,fun X hX => le_trans ?_ (hbound X hX)⟩
  refine Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro n hn
  exact Finset.mem_filter.mpr (Finset.mem_filter.mp hn)
