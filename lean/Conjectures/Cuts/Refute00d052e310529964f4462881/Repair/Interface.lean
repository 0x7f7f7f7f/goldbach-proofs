import Conjectures.Cuts.Refute00d052e310529964f4462881.Mix.Result
import Conjectures.Cuts.Refute00d052e310529964f4462881.Slow.Control
import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Inverse

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

open Slow Mix

variable {T x κ : ℝ} {M : ℝ → ℝ}

theorem model_ceiling (κ : ℝ) (hm : Tame M) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ x : ℝ, |model κ M T x| ≤ K := by
  obtain ⟨A,hA,ha,_⟩ := tame_H κ
  obtain ⟨B,hB,hb,_⟩ := tame_J κ
  obtain ⟨C,hC,hc,_⟩ := tame_V κ
  obtain ⟨D,hD,hd,_⟩ := hm
  refine ⟨(A + 10*D) + (A*10*C + 1*B), by positivity, fun T ht x => ?_⟩
  unfold model
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    refine (abs_add_le _ _).trans (add_le_add (ha x) ?_)
    rw [abs_mul]
    exact mul_le_mul (adjust_ten ht x) (hd x) (abs_nonneg _) (by norm_num)
  · rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ?_
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    exact add_le_add (mul_le_mul (mul_le_mul (ha x) (adjust_ten ht x)
      (abs_nonneg _) hA.le) (hc x) (abs_nonneg _) (by positivity))
      (mul_le_mul ((knob_abs ht x).trans (size_unit ht x)) (hb x) (abs_nonneg _) zero_le_one)

theorem model_plateau (κ : ℝ) (hm : Tame M) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 1 ≤ T → ∀ x : ℝ, |x| ≤ 6*T/5 →
      |model κ M T x - carrier κ x * Real.sin (π*x^2)| ≤ K / T^42 := by
  obtain ⟨A,hA,ha,_⟩ := tame_H κ
  obtain ⟨B,hB,hb,_⟩ := tame_J κ
  obtain ⟨C,hC,hc,_⟩ := tame_V κ
  obtain ⟨D,hD,hd,_⟩ := hm
  have hp := smallC_pos
  refine ⟨8*smallC*D + (A*(8*smallC)*C+smallC*B), by positivity, fun T h x hx => ?_⟩
  have ht : 0 < T := by linarith
  have he := adjust_small h hx
  have hz := (knob_abs h x).trans (size_small h hx)
  unfold model
  rw [add_mul, add_assoc, add_sub_cancel_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (carrier κ x * adjust T x * shift κ x - _)]
  refine (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))).trans ?_
  refine (add_le_add le_rfl (abs_sub _ _)).trans ?_
  simp only [abs_mul]
  refine (add_le_add (mul_le_mul he (hd x) (abs_nonneg _) (by positivity))
    (add_le_add (mul_le_mul (mul_le_mul (ha x) he (abs_nonneg _) hA.le) (hc x)
      (abs_nonneg _) (by positivity)) (mul_le_mul hz (hb x) (abs_nonneg _)
      (by positivity)))).trans ?_
  exact le_of_eq (by ring)

def Approx (κ : ℝ) (M : ℝ → ℝ) (T C : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ n : ℕ, 1 ≤ n → |sampled f n| ≤ C*T^2) ∧
  ∀ x : ℝ, 9*T/10 ≤ x →
    |observe f x / amp T x - model κ M T x| ≤ C*(size T x/base T + 1/x^44)

def Candidate (κ : ℝ) (M : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∃ f : ℝ → ℝ, ker f ∧ Approx κ M T C f

theorem plain_plateau (κ : ℝ) (hm : Tame M) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 2 ≤ T → ∀ f, Approx κ M T C f →
      ∀ x : ℝ, 9*T/10 ≤ x → x ≤ 6*T/5 →
      |observe f x - carrier κ x * Real.sin (π*x^2)| ≤ D/T^42 := by
  obtain ⟨K,hK,hk⟩ := model_plateau κ hm
  have hsc := smallC_pos
  refine ⟨C*(smallC+2^42)+K, by positivity, fun T ht f hf x hl hu => ?_⟩
  have ht' : 1 ≤ T := by linarith
  have ht0 : 0 < T := by linarith
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have ha : |x| ≤ 6*T/5 := by rwa [abs_of_pos hx0]
  have he := hf.2 x hl
  rw [amp_flat ht' (ha.trans (by linarith)), div_one] at he
  have hr : 1/x^44 ≤ 2^42/T^42 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h1 := pow_le_pow_left₀ ht0.le (show T ≤ 2*x by linarith) 42
    rw [mul_pow] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide))
      (by norm_num))
  refine (abs_sub_le (observe f x) (model κ M T x) _).trans ?_
  refine (add_le_add (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (size_local ht' ha) hr) hC.le)) (hk T ht' x ha)).trans ?_
  exact le_of_eq (by ring)

end Mesh.Repair

end

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

open Slow Mix

structure ExactTail (κ : ℝ) (M : ℝ → ℝ) (N : ℕ) (T C : ℝ) (f : ℝ → ℝ) : Prop where
  good : ker f
  early : ∀ n : ℕ, 1 ≤ n → n ≤ N → f (node n) = 0
  low : ∀ x : ℝ, T ≤ x → x^2 ≥ T^2 + 1/2 → x ≤ 6*T/5 →
    |observe f x - carrier κ x * Real.sin (π*x^2)| ≤ C/T^20
  late : ∀ x : ℝ, 21*T/20 ≤ x →
    |observe f x / amp T x - model κ M T x| ≤ C*(size T x/base T)

def Supplied (κ : ℝ) (M : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (N : ℕ), 2 ≤ T → (N:ℝ) = T^2 →
    ∃ f : ℝ → ℝ, ExactTail κ M N T C f

def highShift (M : ℝ → ℝ) (T X : ℝ) : ℝ := adjust T X * M X

end Mesh.Repair

end

noncomputable section
open MeasureTheory Filter HalfLog Finset
open scoped Real Topology Classical ArithmeticFunction.Moebius
namespace Mesh.Repair

open Slow Mix

variable {N n : ℕ} {κ ε δ C T : ℝ} {f M : ℝ → ℝ}

private theorem tiny (hC : 0 < C) (hT : 2 ≤ T) (hlarge : C*2^12 ≤ T)
    (hn : N < n) (hx : Real.sqrt n ≤ 11*T/10) :
    C / T^20 ≤ 1 / (Real.sqrt n)^12 := by
  have ht : 0 < T := by linarith
  have hpos : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ C * (2*T)^12 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _) hC.le
    _ = C*2^12 * T^12 := by rw [mul_pow, mul_assoc]
    _ ≤ T * T^12 := mul_le_mul_of_nonneg_right hlarge (by positivity)
    _ = T^13 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)

theorem short_grid (hC : 0 < C) (hT : 2 ≤ T) (hlarge : C*2^12 ≤ T)
    (hN : (N:ℝ) = T^2) (hf : ExactTail κ M N T C f)
    (he : ε < 1/16) (hn : N < n) (hx : Real.sqrt n ≤ 11*T/10) :
    nearGrid κ ε (Real.sqrt n) (reading f (amp T) n) := by
  intro t ht
  have hlow : (N:ℝ)+1 ≤ n := by exact_mod_cast hn
  have h1 := abs_le.mp ht
  have h2 : 0 ≤ (n:ℝ)+t := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  let x := Real.sqrt (n+t)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxs : x^2 = n+t := Real.sq_sqrt h2
  have hs : x^2 ≥ T^2+1/2 := by linarith
  have hxn := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have hl : T ≤ x := by nlinarith
  have hu : x ≤ 6*T/5 := by
    have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    nlinarith
  have hh := hf.low x hl hs hu
  have ha := amp_flat (show 1 ≤ T by linarith)
    (show |x| ≤ 3*T/2 by rw [abs_of_nonneg hx0]; linarith)
  have hr : reading f (amp T) n t = (-1:ℝ)^n * observe f x := by
    unfold reading observe
    change _ / (_ * amp T x) = _
    rw [ha, mul_one, show Real.log x = Real.log (n+t)/2 from Real.log_sqrt h2,
      mul_div_assoc]
  have hp : Real.sin (π*x^2) = (-1)^n * Real.sin (π*t) := by
    rw [hxs, show π*((n:ℝ)+t) = π*t + n*π by ring, Real.sin_add_nat_mul_pi]
  rw [hp] at hh
  rw [hr, hxn]
  change |(-1:ℝ)^n * observe f x - carrier κ x*Real.sin (π*t)| ≤ _
  rw [show (-1:ℝ)^n * observe f x - carrier κ x*Real.sin (π*t) =
    (-1:ℝ)^n * (observe f x - carrier κ x*((-1)^n * Real.sin (π*t))) by
      have hs' : ((-1:ℝ)^n)^2 = 1 := by rw [← pow_mul, mul_comm n, pow_mul]; simp
      linear_combination (carrier κ x*Real.sin (π*t)) * hs',
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hh.trans (tiny hC hT hlarge hn hx)

def LongRead (κ : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ C ε δ : ℝ, 0 < C → 0 < ε → ε < 1/16 → 0 < δ →
    ∃ L : ℝ, ∀ (T : ℝ) (N : ℕ) (f : ℝ → ℝ),
    L ≤ T → 2 ≤ T → ExactTail κ M N T C f →
    ∀ n : ℕ, 11*T/10 ≤ Real.sqrt n → tailGrid κ ε (Real.sqrt n) δ (reading f (amp T) n)

theorem exhaustion (h : Supplied κ M) (hr : LongRead κ M) : survives κ := by
  obtain ⟨C,hC,hf⟩ := h
  intro ε he he' δ hd L
  obtain ⟨K,hK⟩ := hr C ε δ hC he he' hd
  obtain ⟨d,hd'⟩ := exists_nat_gt (max (max 2 (L:ℝ)) (max K (C*2^12)))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at hd'
  have hT := hd'.1.1.le
  have hL : L ≤ d := by exact_mod_cast hd'.1.2.le
  have hN : ((d^2:ℕ):ℝ) = (d:ℝ)^2 := by push_cast; rfl
  obtain ⟨f,hex⟩ := hf d (d^2) hT hN
  refine ⟨d^2, f, amp d, hL.trans (Nat.le_self_pow (by decide) d), hex.good,
    amp_pos _, hex.early, fun n hn => ?_⟩
  rcases le_total (Real.sqrt n) (11*(d:ℝ)/10) with hx|hx
  · exact Or.inl (short_grid hC hT hd'.2.2.le hN hex he' hn hx)
  · exact Or.inr (hK _ _ f hd'.2.1.le hT hex n hx)

end Mesh.Repair

end
