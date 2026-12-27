import Conjectures.TriangleLogSaving.Ig04.Core
import Conjectures.TriangleLogSaving.Ig02.Laplace
import Conjectures.TriangleLogSaving.Bh03.Series
import Conjectures.TriangleLogSaving.Bh03.Alpha
import Conjectures.TriangleLogSaving.Is6

/-!
For integer generators, the prime-power sum in BH03 has only one
possible exponent for each base. Transfer its Dirichlet-series identity
to the transform of the change in the coefficients.
-/

noncomputable section
namespace IGTwo
open MeasureTheory Filter Complex
open scoped Classical

lemma powers_eq (P : ℕ → Bool) (n : ℕ) :
    BH26.primePowers (BH26.gen P) n = IntegerGenerator.L P n := by
  unfold BH26.primePowers IntegerGenerator.L
  apply Finset.sum_congr rfl
  intro p hp
  have h2 : 1 < p := (Finset.mem_Icc.mp hp).1
  by_cases h : 0 < ((Finset.Icc 1 n).filter fun k : ℕ => p ^ k = n).card
  · obtain ⟨k,hk⟩ := Finset.card_pos.mp h
    obtain ⟨hk,hkn⟩ := Finset.mem_filter.mp hk
    rw [Finset.sum_eq_single_of_mem k hk, ite_eq_left hkn, BH26.gen]
    · simp only [gt_iff_lt, h, and_true]
    · intro j _ hj
      exact ite_eq_right (fun he => hj ((pow_right_strictMono₀ h2).injective (he.trans hkn.symm)))
  · have hn (k : ℕ) (hk : k ∈ Finset.Icc 1 n) : p^k ≠ n :=
      fun he => h (Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨hk,he⟩⟩)
    rw [Finset.sum_eq_zero (fun k hk => ite_eq_right (hn k hk))]
    simp only [gt_iff_lt,h,and_false,ite_false]

def coeff (P : ℕ → Bool) (n : ℕ) : ℂ := (BH26.a P n : ℂ)

lemma far {P : ℕ → Bool} {θ C : ℝ} (ht : θ < 1/4) (hr : BH26.Regular P θ C)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (coeff P) s ∧
    BH26.F P s * BH26.Z s * LSeries (coeff P) s =
      BH26.F P s * deriv BH26.Z s - deriv (BH26.F P) s * BH26.Z s := by
  obtain ⟨α,hα⟩ := BH26.edge_exists P
  have he := hα.le_one.trans_lt hs
  exact ⟨BH26.abs_lseries (hα.right s.re he).2.2.1,
    BH26.FZ_dirichlet ht hr hα s (by linarith) he⟩

lemma real_im (P : ℕ → Bool) (x : ℝ) : (BH26.F P x).im = 0 := by
  unfold BH26.F BH26.J
  rw [← real_axis (A := BH26.total P) x]
  simp

lemma specialize {P : ℕ → Bool} {M : ℂ → ℂ} {m : ℕ → ℝ → ℂ} {a B θ C : ℝ}
    (ht : θ < 1/4) (hr : BH26.Regular P θ C)
    (h : SeriesBound a m) (ha : 0 < a) (hb : a ≤ 1)
    (hp : 0 ≤ B)
    (hN : ∀ n : ℕ, 1 ≤ n →
      ‖(∑ i ∈ Finset.Icc 1 n, coeff P i) - acc (series m) (Real.log n)‖ ≤ B * (n:ℝ)^(0.45:ℝ))
    (hm : AnalyticOnNhd ℂ M (right (1/2))) (hs : ∃ s : ℂ, 1 < s.re ∧ ‖M s‖ < 1)
    (hmom : ∀ (j : ℕ) (s : ℂ), LT (m j) s = -deriv M s * (-M s)^j) :
    Relation (BH26.F P) BH26.Z M (correction (coeff P) m) := by
  have hθ (z : ℂ) (hz : z ∈ right (1/2)) : θ < z.re := by
    change 1/2 < z.re at hz
    linarith
  apply extract (by simp [coeff,BH26.a_zero]) (by simp [coeff,BH26.a_one])
    h ha hb hp hN
    (fun s h' => (hr.2.2.2 s (hθ s h')).2.1)
    (fun s h' => (hr.2.2.2 s (hθ s h')).2.2) hm (by simp [BH26.F])
    (far ht hr) hs hmom

end IGTwo

namespace IGTwo
open MeasureTheory Complex Ig04Core
open scoped Classical
noncomputable section

variable {T a c : ℝ} {z : ℂ}

def signed (φ : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℂ :=
  (-1:ℂ)^j * (φ j t : ℂ)

lemma modelBound {φ : ℕ → ℝ → ℝ} {J : ℕ → ℝ → ℂ}
    {r : ℂ} {V : ℝ → ℂ} {g : ℝ → ℝ} {q : ℝ}
    (hc : ∀ j, Continuous (φ j))
    (hz : ∀ j t, t ≤ 0 → φ j t = 0)
    (hv : ∀ t, (V t).re = a) (hi : Integrable g)
    (hq : 0 ≤ q) (h1 : q < 1)
    (hb : ∀ j t, ‖J j t‖ ≤ g t * q^j)
    (hi' : ∀ j y, (φ j y:ℂ) = r * ∫ t, J j t * Complex.exp (V t * y)) :
    Nonempty (SeriesBound a (signed φ)) := by
  refine majorant (r := r) (T := fun j t => (-1:ℂ)^j * J j t)
    ?_ ?_ hq h1 hi hv ?_ ?_
  · exact fun j => continuous_const.mul (continuous_ofReal.comp (hc j))
  · intro j t ht
    simp [signed,hz j t ht]
  · intro j t
    simpa using hb j t
  intro j y
  rw [signed,hi',mul_left_comm ((-1:ℂ)^j) r,← integral_const_mul]
  simp only [mul_assoc]

lemma signedAcc {φ : ℕ → ℝ → ℝ}
    (h : SeriesBound a (signed φ)) (ha : 0 < a) {n : ℕ} {w : ℝ}
    (hs : HasSum (fun j : ℕ => (-1:ℂ)^j *
      (↑(∫ t in Set.Iic (Real.log n), φ j t) : ℂ)) (w:ℂ)) :
    acc (series (signed φ)) (Real.log n) = (w:ℂ) := by
  apply (h.acc_sum ha (Real.log n)).unique
  refine hs.congr_fun ?_
  intro j
  rw [acc]
  simp only [signed,integral_const_mul,integral_complex_ofReal]

lemma signedLT {φ : ℕ → ℝ → ℝ}
    (hm : ∀ j (s : ℂ), (∫ t, (φ j t : ℂ) * Complex.exp (-s * t)) =
      -deriv (seedM T) s * seedM T s ^ j) (j : ℕ) (s : ℂ) :
    LT (signed φ j) s = -deriv (seedM T) s * (-seedM T s)^j := by
  have he : LT (signed φ j) s =
      (-1:ℂ)^j * ∫ t, (φ j t : ℂ) * Complex.exp (-s * t) := by
    unfold LT signed kernel
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  rw [he,hm,neg_eq_neg_one_mul (seedM T s),mul_pow]
  ring

lemma detected {P : ℕ → Bool} {θ C : ℝ} {φ : ℕ → ℝ → ℝ} {w : ℕ → ℝ} {B : ℝ}
    (hp : Spectrum T a c z) (ht : θ < 1/4) (hr : BH26.Regular P θ C)
    (hZ : BH26.Z z = 0 → BH26.F P z = 0)
    (han : ∀ s, AnalyticAt ℂ (seedM T) s)
    (hsmall : ∃ s : ℂ, 1 < s.re ∧ ‖seedM T s‖ < 1)
    (h : SeriesBound a (signed φ))
    (hmod : ∀ n : ℕ, 1 ≤ n → HasSum (fun j : ℕ => (-1:ℂ)^j *
      (↑(∫ t in Set.Iic (Real.log n), φ j t) : ℂ)) (w n:ℂ))
    (hm : ∀ j (s : ℂ), (∫ t, (φ j t : ℂ) * Complex.exp (-s * t)) =
      -deriv (seedM T) s * seedM T s ^ j)
    (hB : 1 ≤ B)
    (herr : ∀ n : ℕ, 1 ≤ n →
      |(∑ i ∈ Finset.Icc 1 n, BH26.a P i) - w n| ≤ B * (n:ℝ)^(0.45:ℝ)) :
    (∀ x : ℝ, 1/2 < x → x < 1 → 0 < (BH26.F P x).re) ∧ BH26.F P z = 0 := by
  have hb : a ≤ 1 := by linarith only [hp.hs',hp.hc,hp.hg]
  have ha : 0 < a := by linarith only [hp.hs,hp.ha]
  have hsums (n : ℕ) (hn : 1 ≤ n) :
      ‖(∑ i ∈ Finset.Icc 1 n, coeff P i) - acc (series (signed φ)) (Real.log n)‖ ≤
      B * (n:ℝ)^(0.45:ℝ) := by
    rw [signedAcc h ha (hmod n hn)]
    simp only [coeff,← ofReal_sum,← ofReal_sub,norm_real,Real.norm_eq_abs]
    exact herr n hn
  have hrel := specialize ht hr h ha hb (zero_le_one.trans hB) hsums
    (fun s _ => han s) hsmall (signedLT hm)
  have hc : c ≤ z.re := by linarith only [hp.ha,hp.hg]
  have he := (hp.pair z hc).mpr (.inl rfl)
  constructor
  · apply hrel.pos _ _ (real_im _)
    · intro x hx hx'
      exact BH26.Z_real_nonzero ht hr (by linarith only [ht,hx]) hx'
    · intro x
      exact real_seed Quarter.win (fun y => (Quarter.win_bound y).1) T x _ (scaled_pos T).le
  · exact hrel.root hp.hs he (hp.simple z hc he) hZ
end
end IGTwo

namespace IGTwo

lemma fluctuation {u v : ℝ} (h : v < -u) : u < |v| := by
  have he := neg_lt_neg h
  rw [neg_neg] at he
  exact he.trans_le (neg_le_abs _)

end IGTwo
