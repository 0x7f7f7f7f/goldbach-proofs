import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowReturn
-- SPDX-License-Identifier: Apache-2.0

/- A progression of good returns at all smaller scales gives one frequency
accurate to the window width divided by the full scale. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma near_return {A : ℕ} {T e θ : ℝ} (hT : 1 ≤ T) (hA : T ≤ A)
    (he : 0 ≤ e) (heT : 8*T^2*e ≤ 1)
    (h : ∀ j : ℕ, 1 ≤ j → T*j ≤ A →
      ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ T ∧ near (k * (j * θ)) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ T ∧ near (q*θ) (2*T^2*e/A) := by
  have hT0 : 0 < T := by linarith
  have hA0 := hT0.trans_le hA
  obtain ⟨q,hq,hqt,h1⟩ := h 1 le_rfl (by simpa using hA)
  rw [Nat.cast_one,one_mul] at h1
  obtain ⟨z,hz⟩ := h1
  let w := q*θ-(z:ℝ)
  have hw : |w| ≤ T*e := hz.trans (le_mul_of_one_le_left he hT)
  have hall : ∀ j : ℕ, T*j ≤ A → (j:ℝ) * |w| ≤ T*e := by
    intro j
    induction j with
    | zero => simp; positivity
    | succ j ih =>
      intro hs
      have hi := ih ((mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_succ _)) hT0.le).trans hs)
      obtain ⟨k,hk,hkt,hkθ⟩ := h (j+1) (Nat.succ_pos j) hs
      have hn := (near_mul_nat hkθ q).remove_int (z:=((k:ℤ)*(j+1:ℕ))*z)
      rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast] at hn
      have hin : near (k * (((j+1:ℕ):ℝ) * w)) (q*e) := by
        convert hn using 1
        dsimp [w]
        ring
      have hsmall : |(k:ℝ)*(((j+1:ℕ):ℝ) * w)| < 1/2 := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
        have hh : ((j+1:ℕ):ℝ) * |w| ≤ 2 * T * e := by push_cast; linarith
        exact (mul_le_mul hkt hh (by positivity) hT0.le).trans_lt (by linarith)
      have hex := hin.exact_of_small hsmall
      rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)] at hex
      have hkl : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact (le_mul_of_one_le_left (by positivity) hkl).trans
        (hex.trans (mul_le_mul_of_nonneg_right hqt he))
  let j : ℕ := ⌊(A:ℝ)/T⌋₊
  have hj : T * j ≤ A := (le_div_iff₀' hT0).mp (Nat.floor_le (by positivity))
  have hj1 : 1 ≤ j := Nat.le_floor ((one_le_div hT0).mpr hA)
  have hj2 : (A:ℝ) ≤ 2*T*j := by
    have hl : (A:ℝ) / T < (j:ℝ)+1 := Nat.lt_floor_add_one _
    have hu : (1:ℝ) ≤ j := by exact_mod_cast hj1
    have : (A:ℝ)/T ≤ 2*j := by linarith
    linarith [(div_le_iff₀ hT0).mp this]
  refine ⟨q,hq,hqt,z,?_⟩
  rw [le_div_iff₀' hA0]
  calc
    _ ≤ 2*T*j*|w| := mul_le_mul_of_nonneg_right hj2 (abs_nonneg w)
    _ = 2*T*(j*|w|) := by ring
    _ ≤ 2*T*(T*e) := mul_le_mul_of_nonneg_left (hall j hj) (by positivity)
    _ = _ := by ring

lemma linear_return {D θ b e : ℝ} {A : ℕ} {P : ℕ → Prop} (hd : 16 ≤ D)
    (hA : D^4 ≤ A) (he : 0 ≤ e) (het : 16*D^8*e ≤ 1)
    (hm : many A D P) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (h : ∀ a, P a → near (a*θ+b) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^4 ∧ near (q*θ) (4*D^8*e/A) := by
  have hD : 0 < D := by linarith
  have ht := one_le_pow₀ (show 1 ≤ D by linarith) (n:=4)
  rw [show 4*D^8*e=2*(D^4)^2*(e+e) by ring]
  refine near_return ht hA (by positivity) (by linarith) ?_
  intro j hj ha
  obtain ⟨k,hk,hk',hdiff⟩ := many_stride hm hd hp j hj ha
  obtain ⟨a,ha₁,ha₂⟩ := hdiff.exists_pt (by positivity)
  refine ⟨k,hk,hk',?_⟩
  convert (h _ ha₂).sub (h _ ha₁) using 1
  push_cast
  ring

end Conjectures.Goldbach.Maynard11over21.Single
