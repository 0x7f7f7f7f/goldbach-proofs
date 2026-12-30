import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Spend
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Words

open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun

structure Budget (t P : ℕ) (W : ℝ) : Prop where
  big : 100 ≤ W
  harm : 1 + Real.log (Qmax P) ≤ W
  rad : ∀ D : ℕ, 1 ≤ D → D ≤ Qmax P →
    (∑ q ∈ Icc 1 D, 1 / (xvRad q:ℝ)) ≤ W
  reps : ∀ R : ℕ, 1 ≤ R → R ≤ P → ∀ S : Finset ℕ, S ⊆ Icc 1 R →
    (∑ n ∈ Icc 1 (R^t), ‖HalfSun.reps S t n‖^2) ≤ W * (R:ℝ)^t
  low : ∀ (q L Y a b : ℕ) [NeZero q], q ≤ Qmax P → 1 ≤ Y → 1 ≤ L →
    6*577 ∣ L → q.Coprime L → q ≤ Y^2 →
    ∀ (K : ℝ), 0 < K → ∀ w : ZMod q → ℂ, (∀ x, ‖w x‖ ≤ K/q) →
      mass (mix w (raw q (rect L a b Y Y))) ≤
        W * ((q:ℝ) / xvRad q) * K^2 * (Y:ℝ)^2
  high : ∀ (q Y : ℕ) [NeZero q], q ≤ Qmax P → 1 ≤ Y →
    q.Coprime (6*577) → q ≤ Y^2 →
    ∀ (B : Finset (ℕ×ℕ)), B ⊆ range (Y+1) ×ˢ range (Y+1) →
    ∀ e : ZMod q → ℂ, mass (mix e (raw q B)) ≤ W*(Y:ℝ)^4 * mass e
  raw : ∀ (Q L Y : ℕ) (B : Finset (ℕ×ℕ)),
    1 ≤ Q → Q ≤ Qmax P → 6*577 ∣ L → 1 ≤ Y → Y ≤ P → B ⊆ range (Y+1) ×ˢ range (Y+1) →
    spend Q L (boxes B) ≤ W * ((Q:ℝ)*Y^2+(Y:ℝ)^4)
  sig : ∀ (D : ℕ) (E : Finset ℕ) (a : ℕ → ℂ), E ⊆ Icc 1 (top P) → unitOn E a →
    (∑ q ∈ Icc 1 D, (q:ℝ)⁻¹ * ∑ k ∈ Icc 1 q, ‖signal E a q k‖^2) ≤
      (D:ℝ)*E.card + W*(E.card:ℝ)^2

structure Scale (t P R Y D : ℕ) (W : ℝ) : Prop where
  rp : 1 ≤ R
  ru : R ≤ P
  yp : 1 ≤ Y
  yu : Y ≤ P
  dp : 1 ≤ D
  du : D ≤ Qmax P
  len : D^2 ≤ R^t
  cut : D*R^5 ≤ Y^2
  rev : Y^2 ≤ 2*D*R^5
  fit : R^2*Y ≤ P
  back : P ≤ 2*R^2*Y
  gain : W^(100*t) ≤ (R:ℝ)
