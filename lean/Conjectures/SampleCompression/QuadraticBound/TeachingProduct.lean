import Conjectures.SampleCompression.QuadraticBound.Edges
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Teaching
open OneInclusion OneInclusion.Row
variable {n : ℕ} {p q : ℝ}

def mix (p a b : ℝ) := (1-p)*a + p*b

lemma mix_pos {a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix p a b := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hp') ha.le) (mul_pos hp hb)

private theorem mix_upper {a b c : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (ha : a ≤ c) (hb : b ≤ c) : mix p a b ≤ c := by
  calc
    _ ≤ (1-p)*c + p*c := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left hb hp.le)
    _ = c := by ring

theorem one_bit {a b u v : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (hau : a*u ≤ 1) (hav : a*v ≤ 1) (hbu : q*b*u ≤ 1) (hbv : b*v ≤ 1) :
    mix (p*q) a b * mix p u v ≤ 1 := by
  have hpq : p*q ≤ 1 := mul_le_one₀ hp' hq.le hq'
  have hpos := mix_pos hp hp' hu hv
  rcases le_total b a with hba | hab
  · calc
      _ ≤ a * mix p u v :=
        mul_le_mul_of_nonneg_right (mix_upper (mul_pos hp hq) hpq le_rfl hba) hpos.le
      _ = mix p (a*u) (a*v) := by unfold mix; ring
      _ ≤ 1 := mix_upper hp hp' hau hav
  let t := max a (q*b)
  have hat : a ≤ t := le_max_left _ _
  have hqt : q*b ≤ t := le_max_right _ _
  have ht : 0 < t := (mul_pos hq hb).trans_le hqt
  have htb : t ≤ b := max_le hab (mul_le_of_le_one_left hb.le hq')
  have htu : t*u ≤ 1 := by
    rcases max_choice a (q*b) with h | h <;> unfold t <;> rw [h] <;> assumption
  have hcomp : mix (p*q) a b ≤ mix (p*q) t b := add_le_add (mul_le_mul_of_nonneg_left hat (sub_nonneg.mpr hpq)) le_rfl
  have hprod : mix (p*q) t b * ((1-p)*b+p*t) ≤ t*b := by
    have h1 : 0 ≤ (1-p*q)*t - q*(1-p)*b := by
      have h2 := mul_le_mul_of_nonneg_left hqt (sub_nonneg.mpr hpq)
      have h3 := mul_nonneg (mul_nonneg (mul_pos hp hq).le
        (sub_nonneg.mpr hq')) hb.le
      linarith
    have h4 := mul_nonneg (mul_nonneg hp.le (sub_nonneg.mpr htb)) h1
    unfold mix
    linarith
  have hw : mix p u v * (t*b) ≤ (1-p)*b+p*t := by
    calc
      _ = (1-p)*b*(t*u) + p*t*(b*v) := by unfold mix; ring
      _ ≤ (1-p)*b*1 + p*t*1 := add_le_add (mul_le_mul_of_nonneg_left htu
          (mul_nonneg (sub_nonneg.mpr hp') hb.le))
          (mul_le_mul_of_nonneg_left hbv (mul_pos hp ht).le)
      _ = _ := by ring
  refine le_trans (mul_le_mul_of_nonneg_right hcomp hpos.le) ?_
  apply le_of_mul_le_mul_right _ (mul_pos ht hb)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul_of_nonneg_left hw (mix_pos (mul_pos hp hq) hpq ht hb).le).trans hprod

def miss : {n : ℕ} → Row n → Row n → ℕ
  | 0, nil, nil => 0
  | _+1, cons a x, cons b y =>
    miss x y + if a && !b then 1 else 0

def expect (p : ℝ) : {n : ℕ} → (Row n → ℝ) → ℝ
  | 0, f => f nil
  | _+1, f => mix p (expect p (fun x => f (cons false x)))
                         (expect p (fun x => f (cons true x)))

lemma expect_pos (hp : 0 < p) (hp' : p ≤ 1)
    {f : Row n → ℝ} (hf : ∀ x, 0 < f x) : 0 < expect p f := by
  induction n with
  | zero => exact hf nil
  | succ n ih =>
    rw [expect]
    exact mix_pos hp hp' (ih (fun x => hf (cons false x))) (ih (fun x => hf (cons true x)))

lemma expect_scale (c : ℝ) (f : Row n → ℝ) :
    expect p (fun x => c * f x) = c * expect p f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [expect]
    rw [ih (fun x => f (cons false x)), ih (fun x => f (cons true x))]
    unfold mix
    ring

theorem tensor (hp : 0 < p) (hp' : p ≤ 1) (hq : 0 < q) (hq' : q ≤ 1)
    (f g : Row n → ℝ) (hf : ∀ x, 0 < f x) (hg : ∀ y, 0 < g y)
    (h : ∀ x y, q ^ miss x y * f x * g y ≤ 1) :
    expect (p*q) f * expect p g ≤ 1 := by
  induction n with
  | zero => simpa [miss, expect] using h nil nil
  | succ n ih =>
    simp only [expect]
    apply one_bit hp hp' hq hq'
    · exact expect_pos (mul_pos hp hq) (mul_le_one₀ hp' hq.le hq') (fun x => hf (cons true x))
    · exact expect_pos hp hp' (fun x => hg (cons false x))
    · exact expect_pos hp hp' (fun x => hg (cons true x))
    · exact ih _ _ (fun x => hf _) (fun x => hg _) (fun x y => by
        simpa [miss] using h (cons false x) (cons false y))
    · exact ih _ _ (fun x => hf _) (fun x => hg _) (fun x y => by
        simpa [miss] using h (cons false x) (cons true y))
    · rw [← expect_scale q]
      refine ih _ _ (fun x => mul_pos hq (hf _)) (fun x => hg _) ?_
      intro x y
      simpa [miss, pow_succ, mul_assoc] using h (cons true x) (cons false y)
    · exact ih _ _ (fun x => hf _) (fun x => hg _) (fun x y => by
        simpa [miss] using h (cons true x) (cons true y))

def peak : {n : ℕ} → (Row n → ℝ) → ℝ
  | 0, f => f nil
  | _+1, f => max (peak (fun x => f (cons false x)))
                   (peak (fun x => f (cons true x)))

lemma le_peak (f : Row n → ℝ) (x : Row n) : f x ≤ peak f := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih =>
    rw [peak]
    cases a
    · exact le_max_of_le_left (ih (fun z => f (cons false z)))
    · exact le_max_of_le_right (ih (fun z => f (cons true z)))

lemma peak_attained (f : Row n → ℝ) : ∃ x, peak f = f x := by
  induction n with
  | zero => exact ⟨nil, rfl⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih (fun z => f (cons false z))
    obtain ⟨y,hy⟩ := ih (fun z => f (cons true z))
    rw [peak, hx, hy]
    rcases max_choice (f (cons false x)) (f (cons true y)) with h|h
    · exact ⟨cons false x, h⟩
    · exact ⟨cons true y, h⟩

theorem retention_comparison {r : ℝ} (hr : 0 < r) (hrp : r ≤ p) (hp : p ≤ 1)
    (f : Row n → ℝ) (hf : ∀ x, 0 < f x) :
    expect p (fun y => 1 / peak (fun x => (r/p)^miss x y * f x)) ≤
      1 / expect r f := by
  have hpos := hr.trans_le hrp
  have hq := div_pos hr hpos
  have hq' := (div_le_one hpos).mpr hrp
  let k (y : Row n) := peak (fun x => (r/p)^miss x y * f x)
  have hk (y : Row n) : 0 < k y :=
    (mul_pos (pow_pos hq (miss y y)) (hf y)).trans_le
      (le_peak (fun x => (r/p)^miss x y * f x) y)
  have h := tensor hpos hp hq hq' f (fun y => 1/k y) hf
    (fun y => one_div_pos.mpr (hk y)) (by
      intro x y
      rw [← mul_div_assoc, mul_one]
      exact (div_le_one (hk y)).mpr (le_peak (fun z => (r/p)^miss z y * f z) x))
  rw [mul_div_cancel₀ _ hpos.ne', mul_comm] at h
  exact (le_div_iff₀ (expect_pos hr (hrp.trans hp) hf)).mpr h

end SampleCompression.Teaching
end
