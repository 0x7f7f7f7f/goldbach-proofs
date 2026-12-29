import Mathlib
import Conjectures.TriangleLogSaving.Zk03.Lower
import Conjectures.TriangleLogSaving.Zk03.SmScale
import Conjectures.TriangleLogSaving.Zk03.SmSpread
import Conjectures.TriangleLogSaving.Zk03.Repair

noncomputable section
open MeasureTheory Filter ZE QuartZ
open scoped Real Topology

namespace CubicZ

def m3 (f : ℝ → ℝ) : ℝ := ∫ x : ℝ, |x| ^ 3 * f x

def Q3 (T b ε : ℝ) : Set ℝ :=
  {m : ℝ | ∃ f, QuartZ.Tail T f ∧ QuartZ.Y T f ≤ b + ε ∧ m = T ^ 3 * m3 f}

lemma threeInt {f : ℝ → ℝ} (hf : ZE.fast 2 f) : Integrable (fun x : ℝ => |x| ^ 3 * f x) := by
  obtain ⟨hc, C, hC, hf'⟩ := hf
  refine (QuartZ.nExpInt.const_mul (6 * C)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have he := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 3
  norm_num [Nat.factorial] at he
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  refine (mul_le_mul (show |x| ^ 3 ≤ 6 * Real.exp |x| by linarith) (hf' x)
    (abs_nonneg _) (by positivity)).trans ?_
  unfold QuartZ.nExp
  rw [show 6 * Real.exp |x| * (C * Real.exp (-(2 * |x|))) =
    6 * C * (Real.exp |x| * Real.exp (-(2 * |x|))) by ring,
    ← Real.exp_add, show |x| + -(2 * |x|) = -|x| by ring]

lemma threeNonneg {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ m3 f :=
  integral_nonneg (fun x => mul_nonneg (by positivity) (h x))

lemma fourthCos_kernel (u d : ℝ) :
    |Real.cos (u - 2 * d) - 4 * Real.cos (u - d) + 6 * Real.cos u -
      4 * Real.cos (u + d) + Real.cos (u + 2 * d)| ≤ (2 - 2 * Real.cos d) ^ 2 := by
  have he : Real.cos (u - 2 * d) - 4 * Real.cos (u - d) + 6 * Real.cos u -
      4 * Real.cos (u + d) + Real.cos (u + 2 * d) = Real.cos u * (2 - 2 * Real.cos d) ^ 2 := by
    rw [Real.cos_sub, Real.cos_sub, Real.cos_add, Real.cos_add, Real.cos_two_mul]
    ring
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg (2 - 2 * Real.cos d))]
  exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_cos_le_one u)

lemma fourthInt_z {a b c d e r : ℝ → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c)
    (hd : Integrable d) (he : Integrable e) (hr : Integrable r)
    (hle : ∀ x, |a x - 4 * b x + 6 * c x - 4 * d x + e x| ≤ r x) :
    |(∫ x, a x) - 4 * (∫ x, b x) + 6 * (∫ x, c x) - 4 * (∫ x, d x) + (∫ x, e x)| ≤
      ∫ x, r x := by
  have hab : Integrable (fun x => a x - 4 * b x) := ha.sub (hb.const_mul 4)
  have habc : Integrable (fun x => a x - 4 * b x + 6 * c x) := hab.add (hc.const_mul 6)
  have habcd : Integrable (fun x => a x - 4 * b x + 6 * c x - 4 * d x) := habc.sub (hd.const_mul 4)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ha (hb.const_mul 4), ← integral_add hab (hc.const_mul 6),
    ← integral_sub habc (hd.const_mul 4), ← integral_add habcd he]
  exact abs_integral_le_integral_abs.trans (integral_mono (habcd.add he).abs hr hle)

lemma kernelInt {f : ℝ → ℝ} (hp : ZE.prob f) (h : ℝ) :
    Integrable (fun x : ℝ => (2 - 2 * Real.cos (h * x)) ^ 2 * f x) := by
  refine (hp.2.1.const_mul 16).mono'
    ((by fun_prop : Continuous (fun x : ℝ => (2 - 2 * Real.cos (h * x)) ^ 2)).aestronglyMeasurable.mul
      hp.2.1.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hp.1 x)]
  have h1 : |2 - 2 * Real.cos (h * x)| ≤ 4 := by
    have hc := abs_le.mp (Real.abs_cos_le_one (h * x))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : (2 - 2 * Real.cos (h * x)) ^ 2 ≤ 16 := by
    have := sq_le_sq.mpr (show |2 - 2 * Real.cos (h * x)| ≤ |(4 : ℝ)| by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; exact h1)
    linarith
  exact mul_le_mul_of_nonneg_right h2 (hp.1 x)

lemma edge_kernel {T : ℝ} {f : ℝ → ℝ} (hf : QuartZ.Tail T f) {η : ℝ}
    (highFreq : ∀ y : ℝ, T ≤ y → |QuartZ.cf f y| ≤ η) {y : ℝ} (hy : y ≤ T) :
    |QuartZ.cf f y| ≤ 15 * η + ∫ x : ℝ, (2 - 2 * Real.cos ((T - y) * x)) ^ 2 * f x := by
  let h := T - y
  have hp := hf.2.1
  have hd := fourthInt_z (QuartZ.cfInt hp y) (QuartZ.cfInt hp T) (QuartZ.cfInt hp (T + h))
    (QuartZ.cfInt hp (T + 2 * h)) (QuartZ.cfInt hp (T + 3 * h)) (kernelInt hp h)
  have hd' : |QuartZ.cf f y - 4 * QuartZ.cf f T + 6 * QuartZ.cf f (T + h) -
      4 * QuartZ.cf f (T + 2 * h) + QuartZ.cf f (T + 3 * h)| ≤
      ∫ x : ℝ, (2 - 2 * Real.cos (h * x)) ^ 2 * f x := by
    apply hd
    intro x
    have he := fourthCos_kernel ((T + h) * x) (h * x)
    rw [show (T + h) * x - 2 * (h * x) = y * x by unfold h; ring,
        show (T + h) * x - h * x = T * x by ring,
        show (T + h) * x + h * x = (T + 2 * h) * x by ring,
        show (T + h) * x + 2 * (h * x) = (T + 3 * h) * x by ring] at he
    have hm := mul_le_mul_of_nonneg_right he (hp.1 x)
    rw [← abs_of_nonneg (hp.1 x), ← abs_mul, abs_of_nonneg (hp.1 x)] at hm
    convert hm using 1
    congr 1
    ring
  have hh : 0 ≤ h := sub_nonneg.mpr hy
  have h1 := abs_le.mp (highFreq T le_rfl)
  have h2 := abs_le.mp (highFreq (T + h) (by linarith))
  have h3 := abs_le.mp (highFreq (T + 2 * h) (by linarith))
  have h4 := abs_le.mp (highFreq (T + 3 * h) (by linarith))
  rw [abs_le] at hd' ⊢
  constructor <;> linarith only [hd', h1, h2, h3, h4]

lemma cos_budget_z (n : ℝ) (hn : 0 < n) :
    π ^ 2 / (2 * n ^ 2) - 12 / n ^ 4 ≤ 1 - Real.cos (π / n) := by
  let u := π / (2 * n)
  have hu : 0 ≤ u := by unfold u; positivity
  have hsin : u ^ 2 - u ^ 4 / 3 ≤ Real.sin u ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (Real.sin_ge_sub_cube hu) hu,
      sq_nonneg (Real.sin u - u)]
  have hp : π ^ 4 ≤ 256 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_four.le 4
    norm_num at h
    exact h
  rw [show π / n = 2 * u by unfold u; ring, Real.cos_two_mul_eq_one_sub]
  refine le_trans (b := 2 * (u ^ 2 - u ^ 4 / 3)) ?_ (by linarith)
  unfold u
  field_simp
  linarith

lemma budget_z (n y : ℝ) (hn : 100 ≤ n) (hy : y ≤ π ^ 2 / 8 + 1 / (4 * n)) :
    4 * y / (n + 1) ^ 2 + 2 / n ^ 3 ≤ π ^ 2 / (2 * n ^ 2) := by
  have hnp : 0 < n := by linarith
  have hp : 9 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
  have hdiv : 4 * y / (n + 1) ^ 2 ≤ 4 * (π ^ 2 / 8 + 1 / (4 * n)) / (n + 1) ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num : (0 : ℝ) ≤ 4))
      (sq_nonneg (n + 1))
  refine le_trans (show 4 * y / (n + 1) ^ 2 + 2 / n ^ 3 ≤
    4 * (π ^ 2 / 8 + 1 / (4 * n)) / (n + 1) ^ 2 + 2 / n ^ 3 by linarith) ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg n),
    mul_le_mul_of_nonneg_right hp hnp.le]

lemma forced_edge (n y D : ℝ) (hn : 100 ≤ n)
    (hy : y ≤ π ^ 2 / 8 + 1 / (4 * n))
    (h : 1 - 4 * y / (n + 1) ^ 2 ≤ Real.cos (π / n) + 1 / (4 * n ^ 3) + 16 * D) :
    1 / (16 * n ^ 3) ≤ D := by
  have hnp : 0 < n := by linarith
  have he : 12 / n ^ 4 + 1 / (4 * n ^ 3) ≤ 1 / n ^ 3 := by field_simp; linarith
  have h1 : 1 / n ^ 3 ≤ 16 * D := by
    linarith [cos_budget_z n hnp, budget_z n y hn hy, show 2 / n ^ 3 = 2 * (1 / n ^ 3) by ring]
  rw [show 1 / (16 * n ^ 3) = (1 / n ^ 3) / 16 by ring, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  linarith

lemma geom_half_sum_eq (n : ℕ) :
    ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

lemma geom_half_sum (n : ℕ) : ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d ≤ 2 := by
  rw [geom_half_sum_eq]
  have h : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma dec_pow {h : ℕ → ℝ} (hdec : ∀ m, h (m + 1) ≤ h m / 2) (a d : ℕ) :
    h (a + d) ≤ h a * (1 / 2 : ℝ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := hdec (a + d)
    rw [show a + (d + 1) = (a + d) + 1 by omega, pow_succ]
    linarith

lemma geom_dec_sum {h : ℕ → ℝ} (hpos : ∀ m, 0 < h m)
    (hdec : ∀ m, h (m + 1) ≤ h m / 2) {s : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ m ∈ s, h m ≤ B) : ∑ m ∈ s, h m ≤ 2 * B := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
    linarith
  let a := s.min' hs
  let M := s.max' hs
  have ha : a ∈ s := Finset.min'_mem s hs
  have hha : h a ≤ B := hle a ha
  have hinj : Set.InjOn (fun m : ℕ => m - a) (s : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : a ≤ m₁ := Finset.min'_le s m₁ hm₁
    have h2 : a ≤ m₂ := Finset.min'_le s m₂ hm₂
    omega
  have hsub : s.image (fun m => m - a) ⊆ Finset.range (M - a + 1) := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    have h1 : a ≤ m := Finset.min'_le s m hm
    have h2 : m ≤ M := Finset.le_max' s m hm
    rw [Finset.mem_range]
    omega
  have heq : ∑ m ∈ s, h m = ∑ d ∈ s.image (fun m => m - a), h (a + d) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : a ≤ m := Finset.min'_le s m hm
    rw [Nat.add_sub_of_le h1]
  calc
    ∑ m ∈ s, h m = ∑ d ∈ s.image (fun m => m - a), h (a + d) := heq
    _ ≤ ∑ d ∈ Finset.range (M - a + 1), h (a + d) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => (hpos _).le
    _ ≤ ∑ d ∈ Finset.range (M - a + 1), h a * (1 / 2 : ℝ) ^ d :=
      Finset.sum_le_sum fun d _ => dec_pow hdec a d
    _ = h a * ∑ d ∈ Finset.range (M - a + 1), (1 / 2 : ℝ) ^ d := (Finset.mul_sum _ _ _).symm
    _ ≤ h a * 2 := mul_le_mul_of_nonneg_left (geom_half_sum _) (hpos a).le
    _ ≤ 2 * B := by linarith

lemma geom_inc_sum {h : ℕ → ℝ} (hpos : ∀ m, 0 < h m)
    (hdec : ∀ m, h (m + 1) ≤ h m / 2) {s : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ m ∈ s, 1 / (h m) ^ 3 ≤ B) : ∑ m ∈ s, 1 / (h m) ^ 3 ≤ 2 * B := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
    linarith
  let b := s.max' hs
  have hb : b ∈ s := Finset.max'_mem s hs
  have hhb : 1 / (h b) ^ 3 ≤ B := hle b hb
  have hhbpos : 0 < h b := hpos b
  have hterm : ∀ m ∈ s, 1 / (h m) ^ 3 ≤ (1 / (h b) ^ 3) * (1 / 2 : ℝ) ^ (b - m) := by
    intro m hm
    have hhmpos : 0 < h m := hpos m
    have hmb : m ≤ b := Finset.le_max' s m hm
    have hd := dec_pow hdec m (b - m)
    rw [Nat.add_sub_of_le hmb] at hd
    have h1 : 1 / h m ≤ (1 / h b) * (1 / 2 : ℝ) ^ (b - m) := by
      rw [div_le_iff₀ hhmpos]
      have heq : 1 / h b * (1 / 2 : ℝ) ^ (b - m) * h m = (h m * (1 / 2 : ℝ) ^ (b - m)) / h b := by
        ring
      rw [heq, le_div_iff₀ hhbpos]
      linarith
    have h3 : (1 / h m) ^ 3 ≤ ((1 / h b) * (1 / 2 : ℝ) ^ (b - m)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    have hp : ((1 / 2 : ℝ) ^ (b - m)) ^ 3 ≤ (1 / 2 : ℝ) ^ (b - m) := by
      have hu : (1 / 2 : ℝ) ^ (b - m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hl : 0 ≤ (1 / 2 : ℝ) ^ (b - m) := by positivity
      nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ (b - m))]
    rw [div_pow, one_pow, mul_pow, div_pow, one_pow] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hinj : Set.InjOn (fun m : ℕ => b - m) (s : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp only at heq
    have h1 : m₁ ≤ b := Finset.le_max' s m₁ hm₁
    have h2 : m₂ ≤ b := Finset.le_max' s m₂ hm₂
    omega
  have hsub : s.image (fun m => b - m) ⊆ Finset.range (b + 1) := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
    rw [Finset.mem_range]
    omega
  calc
    ∑ m ∈ s, 1 / (h m) ^ 3 ≤ ∑ m ∈ s, (1 / (h b) ^ 3) * (1 / 2 : ℝ) ^ (b - m) :=
      Finset.sum_le_sum hterm
    _ = ∑ d ∈ s.image (fun m => b - m), (1 / (h b) ^ 3) * (1 / 2 : ℝ) ^ d :=
      (Finset.sum_image (f := fun d => (1 / (h b) ^ 3) * (1 / 2 : ℝ) ^ d) hinj).symm
    _ ≤ ∑ d ∈ Finset.range (b + 1), (1 / (h b) ^ 3) * (1 / 2 : ℝ) ^ d :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (1 / (h b) ^ 3) * ∑ d ∈ Finset.range (b + 1), (1 / 2 : ℝ) ^ d :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (h b) ^ 3) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum _) (by positivity)
    _ ≤ 2 * B := by linarith

lemma dyadic_cos_sum {h : ℕ → ℝ} (hpos : ∀ m, 0 < h m)
    (hdec : ∀ m, h (m + 1) ≤ h m / 2) (s : Finset ℕ) (x : ℝ) :
    ∑ m ∈ s, (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3 ≤ 34 * |x| ^ 3 := by
  by_cases hx : x = 0
  · simp [hx]
  have hxp : 0 < |x| := abs_pos.mpr hx
  rw [← Finset.sum_filter_add_sum_filter_not s (fun m => h m * |x| ≤ 1)]
  have hpart1 :
      ∑ m ∈ s.filter (fun m => h m * |x| ≤ 1), (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3 ≤
        2 * |x| ^ 3 := by
    have h1 : ∀ m ∈ s.filter (fun m => h m * |x| ≤ 1),
        (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3 ≤ h m * |x| ^ 4 := by
      intro m _
      have hc : 2 - 2 * Real.cos (h m * x) ≤ (h m * x) ^ 2 := by
        linarith only [(Real.one_sub_sq_div_two_le_cos : 1 - (h m * x) ^ 2 / 2 ≤ Real.cos (h m * x))]
      have hsq : (2 - 2 * Real.cos (h m * x)) ^ 2 ≤ ((h m * x) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith [Real.cos_le_one (h m * x)]) hc 2
      rw [div_le_iff₀ (pow_pos (hpos m) 3)]
      calc
        (2 - 2 * Real.cos (h m * x)) ^ 2 ≤ ((h m * x) ^ 2) ^ 2 := hsq
        _ = (h m * |x| ^ 4) * (h m) ^ 3 := by
          rw [mul_pow, ← sq_abs x]
          ring
    have h2 : ∑ m ∈ s.filter (fun m => h m * |x| ≤ 1), h m ≤ 2 * (1 / |x|) := by
      refine geom_dec_sum hpos hdec (by positivity) fun m hm => ?_
      have hle := (Finset.mem_filter.mp hm).2
      rw [le_div_iff₀ hxp]
      exact hle
    calc
      ∑ m ∈ s.filter (fun m => h m * |x| ≤ 1), (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3
        ≤ ∑ m ∈ s.filter (fun m => h m * |x| ≤ 1), h m * |x| ^ 4 := Finset.sum_le_sum h1
      _ = (∑ m ∈ s.filter (fun m => h m * |x| ≤ 1), h m) * |x| ^ 4 := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (1 / |x|)) * |x| ^ 4 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 * |x| ^ 3 := by field_simp
  have hpart2 :
      ∑ m ∈ s.filter (fun m => ¬ h m * |x| ≤ 1), (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3 ≤
        32 * |x| ^ 3 := by
    have h1 : ∀ m ∈ s.filter (fun m => ¬ h m * |x| ≤ 1),
        (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3 ≤ 16 * (1 / (h m) ^ 3) := by
      intro m _
      have hhm : 0 < h m := hpos m
      have hc := abs_le.mp (Real.abs_cos_le_one (h m * x))
      have hsq : (2 - 2 * Real.cos (h m * x)) ^ 2 ≤ 16 := by nlinarith
      rw [show 16 * (1 / (h m) ^ 3) = 16 / (h m) ^ 3 by ring]
      exact div_le_div_of_nonneg_right hsq (by positivity)
    have h2 : ∑ m ∈ s.filter (fun m => ¬ h m * |x| ≤ 1), 1 / (h m) ^ 3 ≤ 2 * |x| ^ 3 := by
      refine geom_inc_sum hpos hdec (by positivity) fun m hm => ?_
      have hhm : 0 < h m := hpos m
      have hgt : 1 < h m * |x| := not_le.mp (Finset.mem_filter.mp hm).2
      have hinv : 1 / h m ≤ |x| := (div_le_iff₀ hhm).mpr (by linarith)
      have h3 := pow_le_pow_left₀ (by positivity) hinv 3
      rwa [div_pow, one_pow] at h3
    calc
      ∑ m ∈ s.filter (fun m => ¬ h m * |x| ≤ 1), (2 - 2 * Real.cos (h m * x)) ^ 2 / (h m) ^ 3
        ≤ ∑ m ∈ s.filter (fun m => ¬ h m * |x| ≤ 1), 16 * (1 / (h m) ^ 3) := Finset.sum_le_sum h1
      _ = 16 * ∑ m ∈ s.filter (fun m => ¬ h m * |x| ≤ 1), 1 / (h m) ^ 3 :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ 16 * (2 * |x| ^ 3) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 32 * |x| ^ 3 := by ring
  linarith

lemma exists_eta (s : Finset ℕ) (hs : ∀ m ∈ s, 6 ≤ 8 ^ m) :
    ∃ η : ℝ, 0 < η ∧ ∀ m ∈ s, η ≤ 1 / (2000 * ((8 ^ m : ℕ) : ℝ) ^ 3) ∧
      ∀ f : ℝ → ℝ, ZE.prob f → ∀ t D : ℝ, 0 ≤ D →
      (∀ k : ℕ, 8 ^ m + 1 ≤ k → |QuartZ.cf f (k * t)| ≤ η) →
      (∀ k : ℕ, 8 ^ m - 1 ≤ k → k ≤ 8 ^ m → |QuartZ.cf f (k * t)| ≤ D) →
      QuartZ.cf f t ≤ Real.cos (π / ((8 ^ m : ℕ) : ℝ)) +
        1 / (4 * ((8 ^ m : ℕ) : ℝ) ^ 3) + 16 * D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s ha ih =>
    have ha6 : 6 ≤ 8 ^ a := hs a (Finset.mem_insert_self a s)
    obtain ⟨η₁, hη₁, h1⟩ := ih (fun m hm => hs m (Finset.mem_insert_of_mem hm))
    have hLpos : (0 : ℝ) < ((8 ^ a : ℕ) : ℝ) := by exact_mod_cast (show 0 < 8 ^ a by positivity)
    obtain ⟨η₂, hη₂, h2⟩ := QuartZ.edgegrid (8 ^ a) ha6 (1 / (4 * ((8 ^ a : ℕ) : ℝ) ^ 3))
      (by positivity)
    let η := min η₁ (min η₂ (1 / (2000 * ((8 ^ a : ℕ) : ℝ) ^ 3)))
    refine ⟨η, lt_min hη₁ (lt_min hη₂ (by positivity)), fun m hm => ?_⟩
    rcases Finset.mem_insert.mp hm with rfl | hms
    · refine ⟨(min_le_right _ _).trans (min_le_right _ _), fun f hf t D hD hhi hbd => ?_⟩
      exact h2 f hf t D hD
        (fun k hk => (hhi k hk).trans ((min_le_right _ _).trans (min_le_left _ _))) hbd
    · refine ⟨(min_le_left _ _).trans (h1 m hms).1, fun f hf t D hD hhi hbd => ?_⟩
      exact (h1 m hms).2 f hf t D hD
        (fun k hk => (hhi k hk).trans (min_le_left _ _)) hbd

lemma step_bound {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} (hf : QuartZ.Tail T f)
    {ε η : ℝ} (hε : 0 < ε) (hy : QuartZ.Y T f ≤ π ^ 2 / 8 + 2 * ε)
    (ht : ∀ y : ℝ, T ≤ y → |QuartZ.cf f y| ≤ η)
    {m : ℕ} (hm3 : 3 ≤ m) (hLeps : ((8 ^ m : ℕ) : ℝ) ≤ 1 / (8 * ε))
    (hη1 : η ≤ 1 / (2000 * ((8 ^ m : ℕ) : ℝ) ^ 3))
    (hη2 : ∀ f : ℝ → ℝ, ZE.prob f → ∀ t D : ℝ, 0 ≤ D →
      (∀ k : ℕ, 8 ^ m + 1 ≤ k → |QuartZ.cf f (k * t)| ≤ η) →
      (∀ k : ℕ, 8 ^ m - 1 ≤ k → k ≤ 8 ^ m → |QuartZ.cf f (k * t)| ≤ D) →
      QuartZ.cf f t ≤ Real.cos (π / ((8 ^ m : ℕ) : ℝ)) +
        1 / (4 * ((8 ^ m : ℕ) : ℝ) ^ 3) + 16 * D) :
    (1 / 32 : ℝ) ≤
      T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos ((T / (((8 ^ m : ℕ) : ℝ) + 1)) * x)) ^ 2 /
        (T / (((8 ^ m : ℕ) : ℝ) + 1)) ^ 3 * f x) +
      8 * T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / (((8 ^ m : ℕ) : ℝ) + 1)) * x)) ^ 2 /
        (2 * T / (((8 ^ m : ℕ) : ℝ) + 1)) ^ 3 * f x) := by
  let L : ℕ := 8 ^ m
  have hL100 : (100 : ℝ) ≤ (L : ℝ) := by
    have h8 : 512 ≤ L := by
      unfold L
      calc
        512 = 8 ^ 3 := by norm_num
        _ ≤ 8 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
    have h8' : (512 : ℝ) ≤ (L : ℝ) := by exact_mod_cast h8
    linarith
  have hLp : (0 : ℝ) < (L : ℝ) := by linarith
  have h2eps : 2 * ε ≤ 1 / (4 * (L : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ε)).mp hLeps
    linarith
  let t : ℝ := T / ((L : ℝ) + 1)
  have htp : 0 < t := by unfold t; positivity
  have heq : ((L : ℝ) + 1) * t = T := mul_div_cancel₀ _ (by positivity)
  let y1 : ℝ := (L : ℝ) * t
  let y2 : ℝ := ((L - 1 : ℕ) : ℝ) * t
  let D : ℝ := max |QuartZ.cf f y2| |QuartZ.cf f y1|
  have hD0 : 0 ≤ D := le_max_of_le_right (abs_nonneg _)
  have hhi : ∀ k : ℕ, L + 1 ≤ k → |QuartZ.cf f (k * t)| ≤ η := by
    intro k hk
    have hk' : (L : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    exact ht _ (heq.ge.trans (mul_le_mul_of_nonneg_right hk' htp.le))
  have hbd : ∀ k : ℕ, L - 1 ≤ k → k ≤ L → |QuartZ.cf f (k * t)| ≤ D := by
    intro k hk1 hk2
    have hcases : k = L - 1 ∨ k = L := by omega
    rcases hcases with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcf : 1 - 4 * QuartZ.Y T f / ((L : ℝ) + 1) ^ 2 ≤
      Real.cos (π / (L : ℝ)) + 1 / (4 * (L : ℝ) ^ 3) + 16 * D := by
    calc
      1 - 4 * QuartZ.Y T f / ((L : ℝ) + 1) ^ 2 = 1 - 4 * t ^ 2 * (ZE.cost f - 1) := by
        unfold t QuartZ.Y; rw [div_pow]; ring
      _ ≤ QuartZ.cf f t := QuartZ.cfLow hf t
      _ ≤ _ := hη2 f hf.2.1 t D hD0 hhi hbd
  have hDlow : 1 / (16 * (L : ℝ) ^ 3) ≤ D :=
    forced_edge (L : ℝ) (QuartZ.Y T f) D hL100 (by linarith) hcf
  have hDsum : D ≤ |QuartZ.cf f y1| + |QuartZ.cf f y2| :=
    max_le (by linarith [abs_nonneg (QuartZ.cf f y1)])
      (by linarith [abs_nonneg (QuartZ.cf f y2)])
  have hy1le : y1 ≤ T := by unfold y1; nlinarith [heq, htp]
  have hy2le : y2 ≤ T := by
    have h1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.sub_le L 1)
    have h2 : y2 ≤ y1 := mul_le_mul_of_nonneg_right h1 htp.le
    linarith
  have hTy1 : T - y1 = T / ((L : ℝ) + 1) := by
    unfold y1 t
    field_simp
    ring
  have hTy2 : T - y2 = 2 * T / ((L : ℝ) + 1) := by
    have hL1 : 1 ≤ L := by
      have : (1 : ℝ) ≤ (L : ℝ) := by linarith
      exact_mod_cast this
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := Nat.cast_sub hL1
    unfold y2 t
    rw [hcast]
    field_simp
    ring
  have he1 := edge_kernel hf ht hy1le
  have he2 := edge_kernel hf ht hy2le
  rw [hTy1] at he1
  rw [hTy2] at he2
  have h30 : 30 * η ≤ 1 / (32 * (L : ℝ) ^ 3) := by
    have h1 : 30 * η ≤ 30 * (1 / (2000 * (L : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left hη1 (by norm_num)
    refine h1.trans ?_
    have hpos : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
    rw [show 30 * (1 / (2000 * (L : ℝ) ^ 3)) = (30 / 2000) / (L : ℝ) ^ 3 by ring,
      show 1 / (32 * (L : ℝ) ^ 3) = (1 / 32) / (L : ℝ) ^ 3 by ring]
    exact div_le_div_of_nonneg_right (by norm_num) hpos.le
  have hsumI : 1 / (32 * (L : ℝ) ^ 3) ≤
      (∫ x : ℝ, (2 - 2 * Real.cos ((T / ((L : ℝ) + 1)) * x)) ^ 2 * f x) +
      (∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / ((L : ℝ) + 1)) * x)) ^ 2 * f x) := by
    have hhalf : 1 / (16 * (L : ℝ) ^ 3) = 1 / (32 * (L : ℝ) ^ 3) + 1 / (32 * (L : ℝ) ^ 3) := by
      ring
    linarith
  have hI1nn : 0 ≤ ∫ x : ℝ, (2 - 2 * Real.cos ((T / ((L : ℝ) + 1)) * x)) ^ 2 * f x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf.2.1.1 x)
  have hI2nn : 0 ≤ ∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / ((L : ℝ) + 1)) * x)) ^ 2 * f x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hf.2.1.1 x)
  have hmul := mul_le_mul_of_nonneg_left hsumI (show 0 ≤ (L : ℝ) ^ 3 by positivity)
  rw [show (L : ℝ) ^ 3 * (1 / (32 * (L : ℝ) ^ 3)) = (1 / 32 : ℝ) by field_simp, mul_add] at hmul
  have hLle : (L : ℝ) ^ 3 ≤ ((L : ℝ) + 1) ^ 3 :=
    pow_le_pow_left₀ hLp.le (by linarith) 3
  have hscale1 : (L : ℝ) ^ 3 *
      (∫ x : ℝ, (2 - 2 * Real.cos ((T / ((L : ℝ) + 1)) * x)) ^ 2 * f x) ≤
      T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos ((T / ((L : ℝ) + 1)) * x)) ^ 2 /
        (T / ((L : ℝ) + 1)) ^ 3 * f x) := by
    have he1' : T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos ((T / ((L : ℝ) + 1)) * x)) ^ 2 /
        (T / ((L : ℝ) + 1)) ^ 3 * f x) =
        ((L : ℝ) + 1) ^ 3 *
          (∫ x : ℝ, (2 - 2 * Real.cos ((T / ((L : ℝ) + 1)) * x)) ^ 2 * f x) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      field_simp
    rw [he1']
    exact mul_le_mul_of_nonneg_right hLle hI1nn
  have hscale2 : (L : ℝ) ^ 3 *
      (∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / ((L : ℝ) + 1)) * x)) ^ 2 * f x) ≤
      8 * T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / ((L : ℝ) + 1)) * x)) ^ 2 /
        (2 * T / ((L : ℝ) + 1)) ^ 3 * f x) := by
    have he2' : 8 * T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / ((L : ℝ) + 1)) * x)) ^ 2 /
        (2 * T / ((L : ℝ) + 1)) ^ 3 * f x) =
        ((L : ℝ) + 1) ^ 3 *
          (∫ x : ℝ, (2 - 2 * Real.cos ((2 * T / ((L : ℝ) + 1)) * x)) ^ 2 * f x) := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      field_simp
      ring
    rw [he2']
    exact mul_le_mul_of_nonneg_right hLle hI2nn
  linarith

lemma lower_m3 (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / (8 : ℝ) ^ 8) :
    ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → ℝ, QuartZ.Tail T f → QuartZ.Y T f ≤ π ^ 2 / 8 + 2 * ε →
      (1 / 1000000 : ℝ) * Real.log (1 / ε) ≤ T ^ 3 * m3 f := by
  let N : ℕ := ⌊1 / (8 * ε)⌋₊
  let M : ℕ := Nat.log 8 N
  have h87 : (8 ^ 7 : ℝ) ≤ 1 / (8 * ε) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hε' (by norm_num : (0 : ℝ) ≤ 8 ^ 7 * 8)
    linarith
  have hNge : 8 ^ 7 ≤ N := Nat.le_floor (by exact_mod_cast h87)
  have hNne : N ≠ 0 := by
    have : 0 < 8 ^ 7 := by positivity
    omega
  have hM7 : 7 ≤ M := by
    have h1 : Nat.log 8 (8 ^ 7) ≤ Nat.log 8 N := Nat.log_mono_right hNge
    rwa [Nat.log_pow (by norm_num : 1 < 8) 7] at h1
  have hMle : 8 ^ M ≤ N := Nat.pow_log_le_self 8 hNne
  have hMlt : N < 8 ^ (M + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 8) N
  let s : Finset ℕ := Finset.Icc 3 M
  have hs6 : ∀ m ∈ s, 6 ≤ 8 ^ m := by
    intro m hm
    have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
    calc
      6 ≤ 8 ^ 3 := by norm_num
      _ ≤ 8 ^ m := Nat.pow_le_pow_right (by norm_num) hm3
  obtain ⟨η, hη, hηall⟩ := exists_eta s hs6
  filter_upwards [eventually_gt_atTop (0 : ℝ), QuartZ.high η hη] with T hT ht
  intro f hf hy
  have hsmall : QuartZ.Y T f ≤ π ^ 2 := by
    have hpi : 3 < π := Real.pi_gt_three
    nlinarith
  have ht' : ∀ y : ℝ, T ≤ y → |QuartZ.cf f y| ≤ η := ht f hf hsmall
  let h1 : ℕ → ℝ := fun m => T / (((8 ^ m : ℕ) : ℝ) + 1)
  let h2 : ℕ → ℝ := fun m => 2 * T / (((8 ^ m : ℕ) : ℝ) + 1)
  have hh1pos : ∀ m, 0 < h1 m := fun m => by unfold h1; positivity
  have hh2pos : ∀ m, 0 < h2 m := fun m => by unfold h2; positivity
  have hh1dec : ∀ m, h1 (m + 1) ≤ h1 m / 2 := by
    intro m
    unfold h1
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (((8 ^ (m + 1) : ℕ) : ℝ)) = 8 * ((8 ^ m : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpow]
    have hnn : (1 : ℝ) ≤ ((8 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 8 ^ m from Nat.one_le_pow m 8 (by norm_num))
    exact mul_le_mul_of_nonneg_left (by linarith) hT.le
  have hh2dec : ∀ m, h2 (m + 1) ≤ h2 m / 2 := by
    intro m
    unfold h2
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (((8 ^ (m + 1) : ℕ) : ℝ)) = 8 * ((8 ^ m : ℕ) : ℝ) := by
      push_cast [pow_succ]; ring
    rw [hpow]
    have hnn : (1 : ℝ) ≤ ((8 ^ m : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 8 ^ m from Nat.one_le_pow m 8 (by norm_num))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hstep : ∀ m ∈ s,
      (1 / 32 : ℝ) ≤
        T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos (h1 m * x)) ^ 2 / (h1 m) ^ 3 * f x) +
        8 * T ^ 3 * (∫ x : ℝ, (2 - 2 * Real.cos (h2 m * x)) ^ 2 / (h2 m) ^ 3 * f x) := by
    intro m hm
    obtain ⟨hm3, hmM⟩ := Finset.mem_Icc.mp hm
    have hLeps : ((8 ^ m : ℕ) : ℝ) ≤ 1 / (8 * ε) := by
      have h1' : 8 ^ m ≤ N := (Nat.pow_le_pow_right (by norm_num) hmM).trans hMle
      have h2' : ((8 ^ m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1'
      exact h2'.trans (Nat.floor_le (by positivity))
    exact step_bound hT hf hε hy ht' hm3 hLeps (hηall m hm).1 (hηall m hm).2
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hint1 : ∀ m ∈ s,
      Integrable (fun x : ℝ => (2 - 2 * Real.cos (h1 m * x)) ^ 2 / (h1 m) ^ 3 * f x) := by
    intro m _
    convert (kernelInt hf.2.1 (h1 m)).const_mul (1 / (h1 m) ^ 3) using 1
    ext x
    ring
  have hint2 : ∀ m ∈ s,
      Integrable (fun x : ℝ => (2 - 2 * Real.cos (h2 m * x)) ^ 2 / (h2 m) ^ 3 * f x) := by
    intro m _
    convert (kernelInt hf.2.1 (h2 m)).const_mul (1 / (h2 m) ^ 3) using 1
    ext x
    ring
  have hI1 : ∑ m ∈ s, (∫ x : ℝ, (2 - 2 * Real.cos (h1 m * x)) ^ 2 / (h1 m) ^ 3 * f x) ≤
      34 * m3 f := by
    rw [← integral_finsetSum s hint1]
    unfold m3
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum s hint1) ((threeInt hf.1).const_mul 34) fun x => ?_
    change (∑ m ∈ s, (2 - 2 * Real.cos (h1 m * x)) ^ 2 / (h1 m) ^ 3 * f x) ≤
      34 * (|x| ^ 3 * f x)
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dyadic_cos_sum hh1pos hh1dec s x) (hf.2.1.1 x)
  have hI2 : ∑ m ∈ s, (∫ x : ℝ, (2 - 2 * Real.cos (h2 m * x)) ^ 2 / (h2 m) ^ 3 * f x) ≤
      34 * m3 f := by
    rw [← integral_finsetSum s hint2]
    unfold m3
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum s hint2) ((threeInt hf.1).const_mul 34) fun x => ?_
    change (∑ m ∈ s, (2 - 2 * Real.cos (h2 m * x)) ^ 2 / (h2 m) ^ 3 * f x) ≤
      34 * (|x| ^ 3 * f x)
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dyadic_cos_sum hh2pos hh2dec s x) (hf.2.1.1 x)
  have hcard : (s.card : ℝ) = (M : ℝ) - 2 := by
    have hc : s.card = M - 2 := by unfold s; rw [Nat.card_Icc]; omega
    rw [hc, Nat.cast_sub (by omega : 2 ≤ M)]
    norm_num
  have hlog : Real.log (1 / ε) ≤ 16 * ((M : ℝ) - 2) := by
    have hlt1 : 1 / (8 * ε) < (8 : ℝ) ^ (M + 1) := by
      have h1' : 1 / (8 * ε) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2' : (N : ℝ) + 1 ≤ ((8 ^ (M + 1) : ℕ) : ℝ) := by exact_mod_cast hMlt
      have h3' : ((8 ^ (M + 1) : ℕ) : ℝ) = (8 : ℝ) ^ (M + 1) := by push_cast; rfl
      linarith
    have hlog1 : Real.log (1 / (8 * ε)) ≤ ((M + 1 : ℕ) : ℝ) * Real.log 8 := by
      have hle := Real.log_le_log (by positivity) hlt1.le
      rwa [Real.log_pow] at hle
    have hlog_div : Real.log (1 / (8 * ε)) = Real.log (1 / ε) - Real.log 8 := by
      rw [show 1 / (8 * ε) = (1 / ε) / 8 by ring,
        Real.log_div (by positivity) (by norm_num)]
    have hlog_big : 8 * Real.log 8 ≤ Real.log (1 / ε) := by
      have h88 : (8 : ℝ) ^ 8 ≤ 1 / ε := by
        rw [le_div_iff₀ hε]
        have := mul_le_mul_of_nonneg_left hε' (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ 8)
        linarith
      have h := Real.log_le_log (by positivity) h88
      rw [Real.log_pow] at h
      push_cast at h
      exact h
    have hlog8_le : Real.log 8 ≤ 7 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
      linarith
    have hlog8_pos : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
    have hM2 : ((M + 1 : ℕ) : ℝ) ≤ 2 * ((M : ℝ) - 2) := by
      have hM7' : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM7
      push_cast
      linarith
    have hmul7 : ((M + 1 : ℕ) : ℝ) * Real.log 8 ≤ 2 * ((M : ℝ) - 2) * 7 := by
      refine mul_le_mul hM2 hlog8_le hlog8_pos ?_
      have hM7' : (7 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM7
      linarith
    linarith
  have hT3 : 0 < T ^ 3 := by positivity
  have hcomb : ((M : ℝ) - 2) * (1 / 32) ≤ 306 * (T ^ 3 * m3 f) := by
    rw [hcard] at hsum
    have h1' := mul_le_mul_of_nonneg_left hI1 hT3.le
    have h2' := mul_le_mul_of_nonneg_left hI2 (show 0 ≤ 8 * T ^ 3 by positivity)
    linarith
  linarith

lemma wave_decay_z (x : ℝ) : x ^ 4 * QuartZ.K x ≤ (2 * (π / 2) ^ 2 + π) ^ 2 := by
  let p := π / 2
  let c := Complex.I * x
  let e := fun t : ℝ => Complex.exp (c * t)
  let g := fun t : ℝ => c * (Real.cos (π * t / 2) : ℂ) + (p : ℂ) * (Real.sin (π * t / 2) : ℂ)
  let f := fun t : ℝ => (Real.cos (π * t / 2) : ℂ) * e t
  have hd (t : ℝ) : HasDerivAt (fun y => g y * e y)
      (((p : ℂ) ^ 2 - (x : ℂ) ^ 2) * f t) t := by
    have ht : HasDerivAt (fun y => π * y / 2) p t := by
      simpa [p] using (((hasDerivAt_id' t).const_mul π).div_const 2)
    have he : HasDerivAt (fun y : ℝ => c * y) c t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul c)
    have hc : c ^ 2 = -(x : ℂ) ^ 2 := by unfold c; rw [mul_pow, Complex.I_sq, neg_one_mul]
    convert (((ht.cos.ofReal_comp.const_mul c).add
      (ht.sin.ofReal_comp.const_mul (p : ℂ))).mul he.cexp) using 1
    simp only [f, e, Pi.add_apply, Complex.ofReal_neg, Complex.ofReal_mul]
    linear_combination -((Real.cos (π * t / 2) : ℂ) * Complex.exp (c * t)) * hc
  have hi : IntervalIntegrable (fun t => ((p : ℂ) ^ 2 - (x : ℂ) ^ 2) * f t) volume (-1) 1 :=
    Continuous.intervalIntegrable (by unfold f e; fun_prop) _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := -1) (b := 1) (fun t _ => hd t) hi
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_const_mul] at h
  change ((p : ℂ) ^ 2 - (x : ℂ) ^ 2) * QuartZ.wave x = g 1 * e 1 - g (-1) * e (-1) at h
  have h' : (x : ℂ) ^ 2 * QuartZ.wave x =
      (p : ℂ) ^ 2 * QuartZ.wave x - (g 1 * e 1 - g (-1) * e (-1)) := by
    rw [← h]; ring
  have he (t : ℝ) : ‖e t‖ = 1 := by simp [e, c, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hp : 0 < p := by unfold p; positivity
  have hg : g 1 = p := by simp [g]
  have hg' : g (-1) = -(p : ℂ) := by simp [g, neg_div]
  have hw : ‖QuartZ.wave x‖ ≤ 2 := by
    have hmax := QuartZ.mode.2.2.2.1 x
    unfold QuartZ.K at hmax
    nlinarith
  have hx : x ^ 2 * ‖QuartZ.wave x‖ ≤ 2 * p ^ 2 + π := by
    calc
      _ = ‖(x : ℂ) ^ 2 * QuartZ.wave x‖ := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖(p : ℂ) ^ 2 * QuartZ.wave x‖ + (‖g 1 * e 1‖ + ‖g (-1) * e (-1)‖) := by
        rw [h']
        linarith [norm_sub_le ((p : ℂ) ^ 2 * QuartZ.wave x) (g 1 * e 1 - g (-1) * e (-1)),
          norm_sub_le (g 1 * e 1) (g (-1) * e (-1))]
      _ ≤ _ := by
        simp only [hg, hg', norm_mul, norm_neg, he, mul_one, norm_pow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hp]
        linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg p), show 2 * p = π by unfold p; ring]
  rw [QuartZ.K, show x ^ 4 = (x ^ 2) ^ 2 by ring, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hx 2

lemma integral_inv_shift_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => 1 / (t + c) ^ 2) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), 1 / (t + c) ^ 2) = 1 / c := by
  let g : ℝ → ℝ := fun t => -(t + c)⁻¹
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (1 / (t + c) ^ 2) t := by
    intro t ht
    have hpos : 0 < t + c := by linarith [Set.mem_Ici.mp ht]
    have h1 := ((hasDerivAt_id' t).add_const c).inv hpos.ne'
    exact (show HasDerivAt g (-(-1 / (t + c) ^ 2)) t from h1.neg).congr_deriv (by ring)
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (t + c) ^ 2 := fun t _ => by positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t + c) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h2 := (tendsto_inv_atTop_zero.comp h1).neg
    simpa [g] using h2
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn htend]
  simp [g]

lemma integral_log_diff {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    IntegrableOn (fun t : ℝ => 1 / (t + 1 / a) - 1 / (t + 1 / b)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (1 / (t + 1 / a) - 1 / (t + 1 / b))) = Real.log (a / b) := by
  have ha : 0 < a := lt_of_lt_of_le hb hba
  let g : ℝ → ℝ := fun t => Real.log (t + 1 / a) - Real.log (t + 1 / b)
  have hd : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (1 / (t + 1 / a) - 1 / (t + 1 / b)) t := by
    intro t ht
    have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
    have hpa : 0 < t + 1 / a := by positivity
    have hpb : 0 < t + 1 / b := by positivity
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x + 1 / a)) (1 / (t + 1 / a)) t := by
      simpa using ((hasDerivAt_id t).add_const (1 / a)).log hpa.ne'
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x + 1 / b)) (1 / (t + 1 / b)) t := by
      simpa using ((hasDerivAt_id t).add_const (1 / b)).log hpb.ne'
    exact h1.sub h2
  have hnn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ 1 / (t + 1 / a) - 1 / (t + 1 / b) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hab : 1 / a ≤ 1 / b := one_div_le_one_div_of_le hb hba
    have hle : t + 1 / a ≤ t + 1 / b := by linarith
    have hdiv : 1 / (t + 1 / b) ≤ 1 / (t + 1 / a) :=
      one_div_le_one_div_of_le (by positivity) hle
    linarith
  have htend : Tendsto g atTop (𝓝 0) := by
    have hnum : Tendsto (fun t : ℝ => 1 + (1 / a) * t⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (1 / a))
    have hden : Tendsto (fun t : ℝ => 1 + (1 / b) * t⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul (1 / b))
    have hrat : Tendsto (fun t : ℝ => (1 + (1 / a) * t⁻¹) / (1 + (1 / b) * t⁻¹)) atTop (𝓝 1) := by
      have h := hnum.div hden one_ne_zero
      rw [div_one] at h
      exact h
    have hlog : Tendsto (fun t : ℝ => Real.log ((1 + (1 / a) * t⁻¹) / (1 + (1 / b) * t⁻¹)))
        atTop (𝓝 0) := by
      have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
      rw [Real.log_one] at h
      exact h
    refine hlog.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpa : 0 < t + 1 / a := by positivity
    have hpb : 0 < t + 1 / b := by positivity
    have hrat_eq : (1 + (1 / a) * t⁻¹) / (1 + (1 / b) * t⁻¹) = (t + 1 / a) / (t + 1 / b) := by
      field_simp
    rw [hrat_eq, Real.log_div hpa.ne' hpb.ne']
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hnn htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn htend]
  simp only [g, zero_add, one_div, Real.log_inv]
  rw [Real.log_div ha.ne' hb.ne']
  ring

lemma cubic_smooth_bound {a b : ℝ} (hb : 0 < b) (hba : 2 * b ≤ a)
    (hf : ZE.fast 2 (QuartZ.smooth a b)) (hsym : ZE.sym (QuartZ.smooth a b)) :
    m3 (QuartZ.smooth a b) ≤
      (32 + 8 * (2 * (π / 2) ^ 2 + π) ^ 2 +
        16 * (2 * (π / 2) ^ 2 + π) ^ 2 * Real.log (a / b)) / a ^ 4 := by
  have ha : 0 < a := by linarith
  have hba' : b ≤ a := by linarith
  let D₀ : ℝ := (2 * (π / 2) ^ 2 + π) ^ 2
  have hD₀ : 0 ≤ D₀ := sq_nonneg _
  let g1 : ℝ → ℝ := fun t => (16 / a ^ 4) * (1 / a * (1 / (t + 1 / a) ^ 2))
  let g2 : ℝ → ℝ := fun t => (8 * D₀ / a ^ 4) * (1 / (t + 1 / a) - 1 / (t + 1 / b))
  let g3 : ℝ → ℝ := fun t => (4 * D₀ / a ^ 4) * (1 / b * (1 / (t + 1 / b) ^ 2))
  have h1 := integral_inv_shift_sq (c := 1 / a) (by positivity)
  have h2 := integral_log_diff hb hba'
  have h3 := integral_inv_shift_sq (c := 1 / b) (by positivity)
  have hg1int : IntegrableOn g1 (Set.Ioi 0) := (h1.1.const_mul (1 / a)).const_mul (16 / a ^ 4)
  have hg2int : IntegrableOn g2 (Set.Ioi 0) := h2.1.const_mul (8 * D₀ / a ^ 4)
  have hg3int : IntegrableOn g3 (Set.Ioi 0) := (h3.1.const_mul (1 / b)).const_mul (4 * D₀ / a ^ 4)
  have hm3eq : m3 (QuartZ.smooth a b) =
      2 * ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * QuartZ.smooth a b t := by
    have hev : (fun x : ℝ => |x| ^ 3 * QuartZ.smooth a b x) =
        (fun x : ℝ => |x| ^ 3 * QuartZ.smooth a b |x|) := by
      ext x
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, hsym x]
    unfold m3
    rw [hev]
    exact integral_comp_abs (f := fun t : ℝ => t ^ 3 * QuartZ.smooth a b t)
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      t ^ 3 * QuartZ.smooth a b t ≤ g1 t + g2 t + g3 t := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hg1nn : 0 ≤ g1 t := by unfold g1; positivity
    have hg2nn : 0 ≤ g2 t := by
      unfold g2
      have hab : 1 / a ≤ 1 / b := one_div_le_one_div_of_le hb hba'
      have hdiv : 1 / (t + 1 / b) ≤ 1 / (t + 1 / a) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact mul_nonneg (by positivity) (by linarith)
    have hg3nn : 0 ≤ g3 t := by unfold g3; positivity
    have hgauss : Real.exp (-(t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    have hsinc1 : Real.sinc (b * t) ^ 2 ≤ 1 := by
      have h := Real.abs_sinc_le_one (b * t)
      have := sq_le_sq.mpr (show |Real.sinc (b * t)| ≤ |(1 : ℝ)| by simpa using h)
      simpa using this
    have hKnn : 0 ≤ QuartZ.K (a * t) := QuartZ.mode.2.1 (a * t)
    have hraw_le : QuartZ.raw a t ≤ QuartZ.K (a * t) :=
      mul_le_of_le_one_left hKnn hgauss
    have hsm_le : QuartZ.smooth a b t ≤ QuartZ.K (a * t) * Real.sinc (b * t) ^ 2 :=
      mul_le_mul_of_nonneg_right hraw_le (sq_nonneg _)
    by_cases hta : t ≤ 1 / a
    · have hK4 : QuartZ.K (a * t) ≤ 4 := QuartZ.mode.2.2.2.1 (a * t)
      have h1' : t ^ 3 * QuartZ.smooth a b t ≤ 4 / a ^ 3 := by
        have ht3 : t ^ 3 ≤ (1 / a) ^ 3 := pow_le_pow_left₀ ht0.le hta 3
        have hsm4 : QuartZ.smooth a b t ≤ 4 :=
          hsm_le.trans ((mul_le_of_le_one_right hKnn hsinc1).trans hK4)
        have hm := mul_le_mul ht3 hsm4
          (mul_nonneg (mul_nonneg (Real.exp_pos _).le hKnn) (sq_nonneg _)) (by positivity)
        calc
          t ^ 3 * QuartZ.smooth a b t ≤ (1 / a) ^ 3 * 4 := hm
          _ = 4 / a ^ 3 := by ring
      have h2' : 4 / a ^ 3 ≤ g1 t := by
        unfold g1
        have hsum : t + 1 / a ≤ 2 / a := by linarith [show 1 / a + 1 / a = 2 / a by ring]
        have hsq : (t + 1 / a) ^ 2 ≤ (2 / a) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
        have hinv : 1 / (2 / a) ^ 2 ≤ 1 / (t + 1 / a) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) hsq
        have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (16 / a ^ 4) * (1 / a) by positivity)
        calc
          4 / a ^ 3 = (16 / a ^ 4) * (1 / a) * (1 / (2 / a) ^ 2) := by field_simp; ring
          _ ≤ (16 / a ^ 4) * (1 / a) * (1 / (t + 1 / a) ^ 2) := hmul
          _ = (16 / a ^ 4) * (1 / a * (1 / (t + 1 / a) ^ 2)) := by ring
      linarith
    · push Not at hta
      have hKdec : QuartZ.K (a * t) ≤ D₀ / (a * t) ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        rw [mul_comm]
        exact wave_decay_z (a * t)
      by_cases htb : t ≤ 1 / b
      · have h1' : t ^ 3 * QuartZ.smooth a b t ≤ D₀ / (a ^ 4 * t) := by
          have hsm : QuartZ.smooth a b t ≤ D₀ / (a * t) ^ 4 :=
            hsm_le.trans ((mul_le_of_le_one_right hKnn hsinc1).trans hKdec)
          calc
            t ^ 3 * QuartZ.smooth a b t ≤ t ^ 3 * (D₀ / (a * t) ^ 4) :=
              mul_le_mul_of_nonneg_left hsm (by positivity)
            _ = D₀ / (a ^ 4 * t) := by field_simp
        have h2' : D₀ / (a ^ 4 * t) ≤ g2 t := by
          unfold g2
          have hpa : 0 < t + 1 / a := by positivity
          have hpb : 0 < t + 1 / b := by positivity
          have hdiff : 1 / (t + 1 / a) - 1 / (t + 1 / b) =
              (1 / b - 1 / a) / ((t + 1 / a) * (t + 1 / b)) := by
            field_simp
            ring
          have hnum : 1 / (2 * b) ≤ 1 / b - 1 / a := by
            have : 1 / a ≤ 1 / (2 * b) := one_div_le_one_div_of_le (by positivity) hba
            have heq : 1 / b - 1 / (2 * b) = 1 / (2 * b) := by field_simp; ring
            linarith
          have hden : (t + 1 / a) * (t + 1 / b) ≤ (2 * t) * (2 / b) :=
            mul_le_mul (by linarith) (by linarith [show 1 / b + 1 / b = 2 / b by ring])
              (by positivity) (by positivity)
          have hq : 1 / (8 * t) ≤ 1 / (t + 1 / a) - 1 / (t + 1 / b) := by
            rw [hdiff]
            calc
              1 / (8 * t) = (1 / (2 * b)) / ((2 * t) * (2 / b)) := by field_simp; ring
              _ ≤ (1 / b - 1 / a) / ((2 * t) * (2 / b)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
              _ ≤ (1 / b - 1 / a) / ((t + 1 / a) * (t + 1 / b)) :=
                div_le_div_of_nonneg_left (by linarith [show 0 < 1 / (2 * b) by positivity])
                  (by positivity) hden
          calc
            D₀ / (a ^ 4 * t) = (8 * D₀ / a ^ 4) * (1 / (8 * t)) := by field_simp
            _ ≤ (8 * D₀ / a ^ 4) * (1 / (t + 1 / a) - 1 / (t + 1 / b)) :=
              mul_le_mul_of_nonneg_left hq (by positivity)
        linarith
      · push Not at htb
        have hsinc2 : Real.sinc (b * t) ^ 2 ≤ 1 / (b * t) ^ 2 := by
          rw [Real.sinc_of_ne_zero (by positivity), div_pow]
          exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
        have hbt1 : 1 ≤ b * t := by
          have := (div_lt_iff₀ hb).mp htb
          linarith
        have h1' : t ^ 3 * QuartZ.smooth a b t ≤ D₀ / (a ^ 4 * b * t ^ 2) := by
          have hsm : QuartZ.smooth a b t ≤ (D₀ / (a * t) ^ 4) * (1 / (b * t) ^ 2) :=
            hsm_le.trans (mul_le_mul hKdec hsinc2 (sq_nonneg _) (by positivity))
          calc
            t ^ 3 * QuartZ.smooth a b t
              ≤ t ^ 3 * ((D₀ / (a * t) ^ 4) * (1 / (b * t) ^ 2)) :=
                mul_le_mul_of_nonneg_left hsm (by positivity)
            _ = D₀ / (a ^ 4 * b * t ^ 2) * (1 / (b * t)) := by field_simp
            _ ≤ D₀ / (a ^ 4 * b * t ^ 2) * 1 :=
              mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hbt1) (by positivity)
            _ = D₀ / (a ^ 4 * b * t ^ 2) := mul_one _
        have h2' : D₀ / (a ^ 4 * b * t ^ 2) ≤ g3 t := by
          unfold g3
          have hsum : t + 1 / b ≤ 2 * t := by linarith
          have hsq : (t + 1 / b) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) hsum 2
          have hinv : 1 / (2 * t) ^ 2 ≤ 1 / (t + 1 / b) ^ 2 :=
            one_div_le_one_div_of_le (by positivity) hsq
          have hmul := mul_le_mul_of_nonneg_left hinv (show 0 ≤ (4 * D₀ / a ^ 4) * (1 / b) by positivity)
          calc
            D₀ / (a ^ 4 * b * t ^ 2) = (4 * D₀ / a ^ 4) * (1 / b) * (1 / (2 * t) ^ 2) := by
              field_simp; ring
            _ ≤ (4 * D₀ / a ^ 4) * (1 / b) * (1 / (t + 1 / b) ^ 2) := hmul
            _ = (4 * D₀ / a ^ 4) * (1 / b * (1 / (t + 1 / b) ^ 2)) := by ring
        linarith
  have hsmInt : IntegrableOn (fun t : ℝ => t ^ 3 * QuartZ.smooth a b t) (Set.Ioi 0) := by
    refine ((threeInt hf).integrableOn).congr_fun ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    dsimp only
    rw [abs_of_pos ht0]
  have hint_le : (∫ t in Set.Ioi (0 : ℝ), t ^ 3 * QuartZ.smooth a b t) ≤
      ∫ t in Set.Ioi (0 : ℝ), (g1 t + g2 t + g3 t) := by
    refine setIntegral_mono_on hsmInt ((hg1int.add hg2int).add hg3int) measurableSet_Ioi hpt
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ), (g1 t + g2 t + g3 t)) =
      (16 + 4 * D₀ + 8 * D₀ * Real.log (a / b)) / a ^ 4 := by
    have hg12 : IntegrableOn (fun t : ℝ => g1 t + g2 t) (Set.Ioi 0) := hg1int.add hg2int
    rw [integral_add hg12 hg3int, integral_add hg1int hg2int]
    unfold g1 g2 g3
    rw [integral_const_mul, integral_const_mul, h1.2, integral_const_mul, h2.2,
      integral_const_mul, integral_const_mul, h3.2]
    field_simp
    ring
  rw [hm3eq]
  rw [hint_eq] at hint_le
  have h2eq : 2 * ((16 + 4 * D₀ + 8 * D₀ * Real.log (a / b)) / a ^ 4) =
      (32 + 8 * D₀ + 16 * D₀ * Real.log (a / b)) / a ^ 4 := by ring
  change 2 * ∫ t in Set.Ioi (0 : ℝ), t ^ 3 * QuartZ.smooth a b t ≤
    (32 + 8 * D₀ + 16 * D₀ * Real.log (a / b)) / a ^ 4
  linarith

lemma unit_cost_z {f : ℝ → ℝ} (hf : ZE.fast 2 f) (hp : ZE.prob f) : 1 ≤ ZE.cost f := by
  refine hp.2.2.symm.le.trans (integral_mono hp.2.1 (QuartZ.nCostInt hf) ?_)
  intro x
  exact le_mul_of_one_le_left (hp.1 x) (Real.one_le_cosh _)

lemma lift3 : ∀ D : ℝ, 0 < D → ∃ H : ℝ, 0 < H ∧ ∀ T : ℝ, 2 ≤ T → ∀ f g : ℝ → ℝ,
    ZE.fast 4 f → ZE.sym f → (∀ x, 0 ≤ f x) → 0 < (∫ x, f x) →
    ZE.fast 2 g → ZE.sym g → (∀ x, |g x| ≤ (D / T ^ 6) * Real.exp (-(2 * |x|))) →
    (∀ s : ℂ, ZE.zero s → T < |s.im| → ZE.kills (fun x => f x + g x) s) →
    ∃ k : ℝ → ℝ, QuartZ.Tail T k ∧
    (ZE.cost k - 1) * (∫ x, f x) ≤ ZE.cost f - (∫ x, f x) + H / T ^ 6 ∧
    m3 k * (∫ x, f x) ≤ m3 f + H / T ^ 6 := by
  intro D hD
  obtain ⟨q, _, hq, hsq, hpq, hvq, c, hc, hl⟩ := ZE.filler
  have hqcost : 0 < ZE.cost q := lt_of_lt_of_le zero_lt_one (unit_cost_z hq hpq)
  have hmq := threeNonneg hpq.1
  refine ⟨2 * (D / c) * (ZE.cost q + m3 q), by positivity, ?_⟩
  intro T hT f g hf hsf hpf hmf hg hsg hgb hv
  have ht : 0 < T := by linarith
  let a := (D / c) / T ^ 6
  have ha : 0 < a := by unfold a; positivity
  have hgq (x : ℝ) : |g x| ≤ a * q x := by
    refine (hgb x).trans ?_
    rw [show D / T ^ 6 = a * c by unfold a; field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x) ha.le
  let h := fun x => (f x + g x) + a * q x
  have hf' : ZE.fast 2 f := QuartZ.nSlow (by norm_num) hf
  have hfg := QuartZ.nSum hf' hg
  have haq := QuartZ.nMul ha hq
  have hh : ZE.fast 2 h := QuartZ.nSum hfg haq
  have hfh (x : ℝ) : f x ≤ h x := by
    unfold h
    linarith [neg_le_abs (g x), hgq x]
  have hh0 (x : ℝ) : 0 ≤ h x := (hpf x).trans (hfh x)
  let m := ∫ x : ℝ, h x
  have hm : (∫ x, f x) ≤ m := integral_mono (QuartZ.nInt hf') (QuartZ.nInt hh) hfh
  have hm0 : 0 < m := hmf.trans_le hm
  have hi : 0 < m⁻¹ := by positivity
  let k := fun x => m⁻¹ * h x
  have hk : ZE.fast 2 k := QuartZ.nMul hi hh
  have hpk : ZE.prob k := by
    refine ⟨fun x => mul_nonneg hi.le (hh0 x), QuartZ.nInt hk, ?_⟩
    unfold k
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm0.ne'
  have hle (x : ℝ) : h x ≤ f x + 2 * a * q x := by
    unfold h
    linarith [le_abs_self (g x), hgq x]
  have hb : 2 * (D / c) * (ZE.cost q + m3 q) / T ^ 6 = 2 * a * ZE.cost q + 2 * a * m3 q := by
    unfold a; ring
  refine ⟨k, ⟨hk, hpk, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [k, h, hsf x, hsg x, hsq x]
  · intro s hs hTs
    obtain ⟨ho, hv'⟩ := hv s hs hTs
    refine ⟨ho, fun j hj => ?_⟩
    unfold k h
    rw [QuartZ.nJmul, QuartZ.nJsum hfg haq hs, QuartZ.nJmul, hv' j hj, (hvq s hs).2 j hj]
    ring
  · have hcst : ZE.cost k * m = ZE.cost h := by
      unfold ZE.cost k
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      field_simp
    refine (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (unit_cost_z hk hpk))).trans ?_
    rw [sub_mul, one_mul, hcst]
    have hub := QuartZ.nCostBound hh hf' hq (2 * a) hle
    rw [hb]
    linarith [mul_nonneg (show 0 ≤ 2 * a by positivity) hmq]
  · have hnorm : m3 k * m = m3 h := by
      unfold m3 k
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      field_simp
    have hcmp := integral_mono (threeInt hh)
      ((threeInt hf').add ((threeInt hq).const_mul (2 * a)))
      (show (fun x => |x| ^ 3 * h x) ≤ (fun x => |x| ^ 3 * f x) + (fun x => 2 * a * (|x| ^ 3 * q x)) from
        fun x => by
          convert mul_le_mul_of_nonneg_left (hle x) (show 0 ≤ |x| ^ 3 by positivity) using 1
          simp only [Pi.add_apply]
          ring)
    simp only [Pi.add_apply] at hcmp
    rw [integral_add (threeInt hf') ((threeInt hq).const_mul (2 * a)), integral_const_mul] at hcmp
    refine (mul_le_mul_of_nonneg_left hm (threeNonneg hpk.1)).trans ?_
    rw [hnorm, hb]
    change m3 h ≤ m3 f + 2 * a * m3 q at hcmp
    linarith [show 0 ≤ 2 * a * ZE.cost q by positivity]

lemma b_budget_z {b ε : ℝ} (hb : 2 / 5 ≤ b) (he : 0 < ε) (he1 : ε ≤ 1)
    (hb' : b = (1 - ε / 100) / 2) (hp : π ^ 2 ≤ 16) :
    π ^ 2 / (32 * b ^ 2) + ε / 100 ≤ (π ^ 2 / 8 + ε / 2) * (1 - ε / 50) := by
  have hsq : 4 / 25 ≤ b ^ 2 := by nlinarith
  have hdef : 1 - 4 * b ^ 2 ≤ ε / 50 := by rw [hb']; nlinarith [sq_nonneg ε]
  have aux : π ^ 2 / (32 * b ^ 2) ≤ π ^ 2 / 8 + ε / 8 := by
    rw [div_le_iff₀ (by linarith : 0 < 32 * b ^ 2)]
    linarith only [mul_le_mul_of_nonneg_left hdef (sq_nonneg π),
      mul_le_mul_of_nonneg_right hp he.le, mul_le_mul_of_nonneg_left hsq he.le, he]
  linarith only [aux, mul_le_mul_of_nonneg_right hp he.le,
    mul_le_mul_of_nonneg_left he1 he.le, he]

lemma d_budget_z {b d ε : ℝ} (hb : 2 / 5 ≤ b) (he : 0 < ε) (he1 : ε ≤ 1)
    (hd : d = ε / 500) (hp : π ^ 2 ≤ 16) :
    π ^ 2 * d ^ 2 / b ^ 2 ≤ ε / 100 := by
  have hsq : 4 / 25 ≤ b ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith : 0 < b ^ 2), hd]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg ε),
    mul_le_mul_of_nonneg_left he1 he.le, mul_le_mul_of_nonneg_left hsq he.le, he]

lemma sizes3 (M K₁ : ℝ) (hM : 0 < M) (hK₁ : 0 < K₁) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ b d : ℝ, 0 < b ∧ 0 < d ∧ 2 * d ≤ b ∧ 2 * b + 2 * d < 1 ∧
      b / d ≤ 500 / ε ∧
      ∀ H : ℝ, 0 < H →
      ∀ᶠ T : ℝ in atTop, ∀ m : ℝ,
        (1 - π ^ 2 / (4 * (b * T) ^ 2) - π ^ 2 * (d * T) ^ 2 / (b * T) ^ 2) * (M / (b * T)) ≤ m →
        0 < m ∧
        (∀ y : ℝ, y * m ≤ (π ^ 2 / (32 * (b * T) ^ 2)) * (M / (b * T)) + H / T ^ 6 →
          T ^ 2 * y ≤ π ^ 2 / 8 + ε / 2) ∧
        (∀ z : ℝ, z * m ≤ K₁ * Real.log (1 / ε) / (b * T) ^ 4 + H / T ^ 6 →
          T ^ 3 * z ≤ (2 * (16 * K₁ + 2) / M) * Real.log (1 / ε)) := by
  intro ε hε hεhalf
  have hε1 : ε ≤ 1 := by linarith
  let b : ℝ := (1 - ε / 100) / 2
  let d : ℝ := ε / 500
  have hb : 2 / 5 ≤ b := by unfold b; linarith
  have hb1 : b ≤ 1 := by unfold b; linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < d := by unfold d; positivity
  have h2db : 2 * d ≤ b := by unfold b d; linarith
  have hbd : 2 * b + 2 * d < 1 := by unfold b d; linarith
  have hbd500 : b / d ≤ 500 / ε := by
    unfold d
    rw [div_le_div_iff₀ (by positivity) hε]
    have hbe : b * ε ≤ ε := mul_le_of_le_one_left hε.le hb1
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2le : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hlogeps : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h2le
  have hlog_one : 1 ≤ 2 * Real.log (1 / ε) := by linarith
  have hlognn : 0 ≤ Real.log (1 / ε) := by linarith
  refine ⟨b, d, hb0, hd0, h2db, hbd, hbd500, ?_⟩
  intro H hH
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop H,
    eventually_ge_atTop (H / (M * (ε / 100))),
    eventually_ge_atTop ((π ^ 2 / (4 * b ^ 2)) / (ε / 100))] with T hT hTH hTE hTB
  have hT0 : 0 < T := by linarith
  have hts : T ≤ T ^ 2 := by nlinarith only [hT]
  have hp : π ^ 2 ≤ 16 := by nlinarith only [Real.pi_lt_four, Real.pi_pos]
  have herr : H / T ≤ M * (ε / 100) := (div_le_iff₀ hT0).mpr
    (by linarith only [(div_le_iff₀ (by positivity)).mp hTE])
  have hfirst : π ^ 2 / (4 * (b * T) ^ 2) ≤ ε / 100 := by
    rw [show π ^ 2 / (4 * (b * T) ^ 2) = π ^ 2 / (4 * b ^ 2) / T ^ 2 by field_simp,
      div_le_iff₀ (by positivity : 0 < T ^ 2)]
    linarith only [(div_le_iff₀ (by positivity)).mp (hTB.trans hts)]
  have hsecond : π ^ 2 * (d * T) ^ 2 / (b * T) ^ 2 ≤ ε / 100 := by
    rw [show π ^ 2 * (d * T) ^ 2 / (b * T) ^ 2 = π ^ 2 * d ^ 2 / b ^ 2 by field_simp]
    exact d_budget_z hb hε hε1 rfl hp
  intro m hm
  have hl : (1 - ε / 50) * M ≤ m * (b * T) := by
    rw [← div_le_iff₀ (by positivity : 0 < b * T), mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hfirst, hsecond])
      (show 0 ≤ M / (b * T) by positivity)) hm
  have hl' : M / 2 ≤ m * (b * T) := by
    linarith only [hl, mul_le_mul_of_nonneg_right hε1 hM.le, hM]
  have hm' : 0 < m * (b * T) := by linarith
  refine ⟨pos_of_mul_pos_left hm' (by positivity), ?_, ?_⟩
  · intro y hy
    apply le_of_mul_le_mul_right _ hm'
    have hbt : b / T ^ 2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hb1, hT])
    calc
      T ^ 2 * y * (m * (b * T)) = (y * m) * (T ^ 2 * (b * T)) := by ring
      _ ≤ ((π ^ 2 / (32 * (b * T) ^ 2)) * (M / (b * T)) + H / T ^ 6) * (T ^ 2 * (b * T)) :=
        mul_le_mul_of_nonneg_right hy (by positivity)
      _ = π ^ 2 / (32 * b ^ 2) * M + (H / T) * (b / T ^ 2) := by field_simp
      _ ≤ (π ^ 2 / (32 * b ^ 2) + ε / 100) * M := by
        linarith only [(mul_le_of_le_one_right (by positivity : 0 ≤ H / T) hbt).trans herr]
      _ ≤ ((π ^ 2 / 8 + ε / 2) * (1 - ε / 50)) * M :=
        mul_le_mul_of_nonneg_right (b_budget_z hb hε hε1 rfl hp) hM.le
      _ ≤ (π ^ 2 / 8 + ε / 2) * (m * (b * T)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hl (by positivity)
  · intro z hz
    apply le_of_mul_le_mul_right _ hm'
    have hcube : (2 / 5 : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
    have hKdiv : K₁ / b ^ 3 ≤ 16 * K₁ := by
      rw [div_le_iff₀ (by positivity : 0 < b ^ 3)]
      have h125 : (16 : ℝ) * (2 / 5) ^ 3 = 128 / 125 := by norm_num
      nlinarith only [mul_le_mul_of_nonneg_left hcube hK₁.le, h125, hK₁]
    have htail : b * (H / T ^ 2) ≤ 2 * Real.log (1 / ε) := by
      have hh : H / T ^ 2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [hT, hTH])
      have hbH : b * (H / T ^ 2) ≤ 1 := (mul_le_of_le_one_right hb0.le hh).trans hb1
      linarith
    calc
      T ^ 3 * z * (m * (b * T)) = (z * m) * (T ^ 3 * (b * T)) := by ring
      _ ≤ (K₁ * Real.log (1 / ε) / (b * T) ^ 4 + H / T ^ 6) * (T ^ 3 * (b * T)) :=
        mul_le_mul_of_nonneg_right hz (by positivity)
      _ = (K₁ / b ^ 3) * Real.log (1 / ε) + b * (H / T ^ 2) := by field_simp
      _ ≤ (16 * K₁) * Real.log (1 / ε) + 2 * Real.log (1 / ε) := by
        linarith [mul_le_mul_of_nonneg_right hKdiv hlognn, htail]
      _ = (2 * (16 * K₁ + 2) / M) * Real.log (1 / ε) * (M / 2) := by field_simp
      _ ≤ (2 * (16 * K₁ + 2) / M) * Real.log (1 / ε) * (m * (b * T)) :=
        mul_le_mul_of_nonneg_left hl' (by positivity)

lemma upper_m3 : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ᶠ T : ℝ in atTop, ∃ k : ℝ → ℝ, QuartZ.Tail T k ∧ QuartZ.Y T k ≤ π ^ 2 / 8 + ε / 2 ∧
      T ^ 3 * m3 k ≤ C * Real.log (1 / ε) := by
  obtain ⟨_, _, _, _, _, _, hM, _⟩ := QuartZ.mode
  obtain ⟨_, _, hsm⟩ := QuartZ.smscale
  let M : ℝ := ∫ x : ℝ, QuartZ.K x
  let D₀ : ℝ := (2 * (π / 2) ^ 2 + π) ^ 2
  let K₁ : ℝ := 2 * (32 + 8 * D₀) + 11 * (16 * D₀)
  have hD₀ : 0 < D₀ := by unfold D₀; positivity
  have hK₁ : 0 < K₁ := by unfold K₁; positivity
  refine ⟨2 * (16 * K₁ + 2) / M, by positivity, ?_⟩
  intro ε hε hεhalf
  obtain ⟨b, d, hb0, hd0, h2db, hbd, hbd500, hsize⟩ := sizes3 M K₁ hM hK₁ ε hε hεhalf
  let r : ℝ := (1 + (2 * b + 2 * d)) / 2
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := by unfold r; linarith
  have hbr : 2 * b + 2 * d < r := by unfold r; linarith
  obtain ⟨A, hA, ha⟩ := QuartZ.smspread b d r hb0 hd0 hbr hr1
  obtain ⟨D, hD, hg⟩ := QuartZ.repair r hr hr1 A hA
  obtain ⟨H, hH, hk⟩ := lift3 D hD
  have hK1bound : 32 + 8 * D₀ + 16 * D₀ * Real.log (b / d) ≤ K₁ * Real.log (1 / ε) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2le : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε).mpr (by linarith)
    have hlogeps : Real.log 2 ≤ Real.log (1 / ε) := Real.log_le_log (by norm_num) h2le
    have hlog_one : 1 ≤ 2 * Real.log (1 / ε) := by linarith
    have hlog_bd : Real.log (b / d) ≤ 11 * Real.log (1 / ε) := by
      have h1 : Real.log (b / d) ≤ Real.log (500 / ε) :=
        Real.log_le_log (by positivity) hbd500
      have h2 : Real.log (500 / ε) = Real.log 500 + Real.log (1 / ε) := by
        rw [show 500 / ε = 500 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
      have h500 : Real.log 500 ≤ 10 * Real.log 2 := by
        have h : (500 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
        have hl := Real.log_le_log (by norm_num) h
        rwa [Real.log_pow] at hl
      linarith
    unfold K₁
    have hA1 : 32 + 8 * D₀ ≤ (32 + 8 * D₀) * (2 * Real.log (1 / ε)) :=
      le_mul_of_one_le_right (by positivity) hlog_one
    have hB1 : 16 * D₀ * Real.log (b / d) ≤ 16 * D₀ * (11 * Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left hlog_bd (by positivity)
    linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsize H hH] with T hT h
  have hT0 : 0 < T := by linarith
  obtain ⟨hf, he, hnn, hm, hy, _⟩ := hsm (b * T) (d * T) (by positivity) (by positivity)
  obtain ⟨hm0, h1, h2⟩ := h _ hm
  obtain ⟨g, hg1, hg2, hg3, hg4⟩ := hg T hT _ hf he (ha T hT)
  obtain ⟨k, hk1, hk2, hk3⟩ := hk T hT _ g hf he hnn hm0 hg1 hg2 hg3 hg4
  have hm3sm : m3 (QuartZ.smooth (b * T) (d * T)) ≤
      K₁ * Real.log (1 / ε) / (b * T) ^ 4 := by
    have h2dbT : 2 * (d * T) ≤ b * T := by
      have h := mul_le_mul_of_nonneg_right h2db hT0.le
      linarith
    have hcb := cubic_smooth_bound (a := b * T) (b := d * T) (by positivity) h2dbT
      (QuartZ.nSlow (by norm_num) hf) he
    have hratio : (b * T) / (d * T) = b / d := by field_simp
    rw [hratio] at hcb
    exact hcb.trans (div_le_div_of_nonneg_right hK1bound (by positivity))
  exact ⟨k, hk1, h1 _ (hk2.trans (by gcongr)), h2 _ (hk3.trans (by gcongr))⟩

end CubicZ

theorem Conjectures.TriangleLogSaving.Zn04 : (open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ MeasureTheory.Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let tail := fun (T : ℝ) f =>
 fast f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kill f s
let Y := fun (T : ℝ) f => T^2*(V f - 1)
let levels := fun T : ℝ => {y : ℝ | ∃ f, tail T f ∧ Y T f = y}
∃ c C ε₀ : ℝ, 0 < c ∧ c ≤ C ∧ 0 < ε₀ ∧ ε₀ ≤ 1/2 ∧
∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
∃ T₀ : ℝ, 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
let Q := {m : ℝ | ∃ f, tail T f ∧ Y T f ≤ b + ε ∧
 m = T^3 * (∫ x : ℝ, |x|^3 * f x)}
Q.Nonempty ∧ ∃ M : ℝ, IsGLB Q M ∧ c * Real.log (1/ε) ≤ M ∧ M ≤ C * Real.log (1/ε)) := by
  classical
  intro zero J kill sym prob fast V tail Y levels
  obtain ⟨C, hC, hup⟩ := CubicZ.upper_m3
  refine ⟨1 / 1000000, max C 1, 1 / (8 : ℝ) ^ 8, by norm_num,
    le_trans (by norm_num) (le_max_right _ _), by norm_num, by norm_num, ?_⟩
  intro ε hε hε'
  have hεhalf : ε ≤ 1 / 2 := le_trans hε' (by norm_num)
  obtain ⟨T₀, h₀⟩ := Filter.eventually_atTop.1
    (((QuartZ.lower (ε / 2) (by positivity)).and
      (CubicZ.lower_m3 ε hε hε')).and (hup ε hε hεhalf))
  refine ⟨max 2 T₀, le_max_left _ _, ?_⟩
  intro T hT
  obtain ⟨⟨hl, hs⟩, f, hf, hfy, hfm⟩ := h₀ T ((le_max_right _ _).trans hT)
  let b := sInf (QuartZ.levels T)
  have hy : QuartZ.Y T f ∈ QuartZ.levels T := ⟨f, hf, rfl⟩
  have hn : (QuartZ.levels T).Nonempty := ⟨_, hy⟩
  have hb : IsGLB (QuartZ.levels T) b :=
    isGLB_csInf hn ⟨π ^ 2 / 8 - ε / 2, fun _ ha => hl _ ha⟩
  have hb' : π ^ 2 / 8 - ε / 2 ≤ b :=
    hb.2 (show π ^ 2 / 8 - ε / 2 ∈ lowerBounds (QuartZ.levels T) from fun _ ha => hl _ ha)
  have hb'' : b ≤ π ^ 2 / 8 + ε / 2 := (hb.1 hy).trans hfy
  refine ⟨b, hn, hb, ?_⟩
  have hm : T ^ 3 * CubicZ.m3 f ∈ CubicZ.Q3 T b ε := ⟨f, hf, by linarith, rfl⟩
  have hQ : (CubicZ.Q3 T b ε).Nonempty := ⟨_, hm⟩
  have hlow : (1 / 1000000 : ℝ) * Real.log (1 / ε) ∈ lowerBounds (CubicZ.Q3 T b ε) := by
    rintro _ ⟨g, hg, hgy, rfl⟩
    exact hs g hg (by linarith)
  have hM := isGLB_csInf hQ ⟨_, hlow⟩
  have hlog : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε).mpr (by linarith))
  refine ⟨hQ, _, hM, hM.2 hlow, ?_⟩
  exact (hM.1 hm).trans (hfm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog))
