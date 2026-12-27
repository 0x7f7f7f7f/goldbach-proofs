import Conjectures.SampleCompression.QuadraticBound.Drift

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Prefix

open Finset SampleCompression.Potential

abbrev Mask (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def agree (k : ℕ) (d e : Mask n) := ∀ j : Fin n, j.val < k → d j = e j

def adapted (π : Fin n → Mask n → ℝ) :=
  ∀ i : Fin n, ∀ d e, agree i.val d e → π i d = π i e

def factor (s : ℝ) (b : Bool) := if b then s else 1-s

def weight (π : Fin n → Mask n → ℝ) (d : Mask n) :=
  ∏ i, factor (π i d) (d i)

lemma head_const {π : Fin (n+1) → Mask (n+1) → ℝ} (hp : adapted π)
    (d e : Mask (n+1)) : π 0 d = π 0 e :=
  hp 0 d e (by intro j hj; exact False.elim (Nat.not_lt_zero j.val hj))

def tail (π : Fin (n+1) → Mask (n+1) → ℝ) (b : Bool)
    (i : Fin n) (d : Mask n) := π i.succ (Fin.cons b d)

lemma tail_adapted {π : Fin (n+1) → Mask (n+1) → ℝ} (hp : adapted π) (b : Bool) :
    adapted (tail π b) := by
  intro i d e he
  apply hp
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simpa using fun hj : j.val + 1 < i.val + 1 => he j (Nat.lt_of_succ_lt_succ hj)

lemma weight_cons {π : Fin (n+1) → Mask (n+1) → ℝ} (hp : adapted π)
    (b : Bool) (d : Mask n) :
    weight π (Fin.cons b d) =
      factor (π 0 (fun _ => false)) b * weight (tail π b) d := by
  rw [weight, Fin.prod_univ_succ, head_const hp _ (fun _ => false)]
  simp [Fin.cons_zero, weight, tail]

theorem weight_total {π : Fin n → Mask n → ℝ} (hp : adapted π) :
    ∑ d, weight π d = 1 := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) (weight π),
      Fintype.sum_prod_type]
    have hf (b : Bool) :
        (∑ d : Mask n, weight π (Fin.cons b d)) = factor (π 0 (fun _ => false)) b := by
      simp_rw [weight_cons hp]
      rw [← mul_sum, ih (tail_adapted hp b), mul_one]
    change ∑ b : Bool, ∑ d : Mask n, weight π (Fin.cons b d) = 1
    simp_rw [hf]
    rw [Fintype.sum_bool]
    simp [factor]

lemma factor_pos {s : ℝ} (hs : 0 < s ∧ s < 1) (b : Bool) : 0 < factor s b := by
  cases b
  · exact sub_pos.mpr hs.2
  · exact hs.1

lemma weight_pos {π : Fin n → Mask n → ℝ}
    (h : ∀ i d, 0 < π i d ∧ π i d < 1) (d : Mask n) : 0 < weight π d :=
  prod_pos fun i _ => factor_pos (h i d) _

def coinLaw {π : Fin n → Mask n → ℝ} (hp : adapted π)
    (h : ∀ i d, 0 < π i d ∧ π i d < 1) : Law (Mask n) :=
  ⟨weight π,fun d => (weight_pos h d).le,weight_total hp⟩

open scoped Classical

def cyl (P : Law (Mask n)) (d : Mask n) (k : ℕ) : ℝ :=
  ∑ e, if agree k d e then P.prob e else 0

def heads (P : Law (Mask n)) (i : Fin n) (d : Mask n) : ℝ :=
  ∑ e, if agree i.val d e ∧ e i = true then P.prob e else 0

def initial (P : Law (Mask n)) (i : Fin n) (d : Mask n) :=
  heads P i d / cyl P d i.val

lemma initial_adapted (P : Law (Mask n)) : adapted (initial P) := by
  intro i d e he
  have hg (x : Mask n) : agree i.val d x ↔ agree i.val e x := by
    constructor
    · intro h j hj
      rw [← he j hj,h j hj]
    · intro h j hj
      rw [he j hj,h j hj]
  simp only [initial,heads,cyl,hg]

lemma cyl_pos {P : Law (Mask n)} (hp : ∀ d, 0 < P.prob d) (d : Mask n) (k : ℕ) :
    0 < cyl P d k := by
  refine sum_pos' (fun e _ => ?_) ⟨d,mem_univ _,?_⟩
  · split
    · exact P.nonneg e
    · exact le_rfl
  · rw [ite_eq_left (show agree k d d from fun _ _ => rfl)]
    exact hp d

lemma cyl_zero (P : Law (Mask n)) (d : Mask n) : cyl P d 0 = 1 := by
  simpa [cyl,agree] using P.total

lemma cyl_full (P : Law (Mask n)) (d : Mask n) : cyl P d n = P.prob d := by
  have eq (e : Mask n) : agree n d e ↔ e = d :=
    ⟨fun h => funext (fun i => (h i i.isLt).symm), by rintro rfl; exact fun _ _ => rfl⟩
  simp [cyl,eq]

lemma agree_succ (i : Fin n) (d e : Mask n) :
    agree (i.val+1) d e ↔ agree i.val d e ∧ d i = e i := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (Nat.lt_succ_of_lt hj),h i (Nat.lt_succ_self _)⟩
  · rintro ⟨h,he⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact h j hlt
    · rw [Fin.ext heq]
      exact he

lemma cyl_factor {P : Law (Mask n)} (hp : ∀ d, 0 < P.prob d) (d : Mask n) (i : Fin n) :
    cyl P d (i.val+1) = cyl P d i.val * factor (initial P i d) (d i) := by
  have he : cyl P d i.val * initial P i d = heads P i d :=
    mul_div_cancel₀ _ (cyl_pos hp d i.val).ne'
  cases hd : d i with
  | true =>
    change _ = cyl P d i.val * initial P i d
    rw [he]
    unfold cyl heads
    refine sum_congr rfl fun e _ => ?_
    rw [agree_succ, hd]
    by_cases hx : agree i.val d e <;> cases hi : e i <;> simp [hx]
  | false =>
    change _ = cyl P d i.val * (1 - initial P i d)
    rw [mul_sub, mul_one, he]
    unfold cyl heads
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    rw [agree_succ, hd]
    by_cases hx : agree i.val d e <;> cases hi : e i <;> simp [hx]

theorem initial_weight {P : Law (Mask n)} (hp : ∀ d, 0 < P.prob d) (d : Mask n) :
    weight (initial P) d = P.prob d := by
  let g (j : ℕ) := cyl P d (j+1) / cyl P d j
  have h (i : Fin n) : factor (initial P i d) (d i) = g i.val := by
    dsimp [g]
    rw [cyl_factor hp d i,mul_div_cancel_left₀ _ (cyl_pos hp d _).ne']
  simp_rw [weight,h]
  rw [Fin.prod_univ_eq_prod_range, ← cyl_full P d]
  refine prod_range_induction g (cyl P d) (cyl_zero P d) n fun k _ => ?_
  exact (mul_div_cancel₀ _ (cyl_pos hp d k).ne').symm

def slope (s a : ℝ) := s*(1-s)/(a*(1-a))
def shifted (s a r : ℝ) := s + slope s a * (r-a)
def score (s a r w : ℝ) (b : Bool) :=
  if b then w * slope s a / shifted s a r else
    -(w * slope s a / (1-shifted s a r))

def ordinary (r w : ℝ) (b : Bool) := if b then w/r else -(w/(1-r))

def coins (P : Law (Mask n)) (a r : Fin n → ℝ) (i : Fin n) (d : Mask n) :=
  shifted (initial P i d) (a i) (r i)

def productCoins (r : Fin n → ℝ) (i : Fin n) (_ : Mask n) := r i

theorem coins_adapted (P : Law (Mask n)) (a r : Fin n → ℝ) :
    adapted (coins P a r) := by
  intro i d e he
  simp only [coins, initial_adapted P i d e he]

lemma coins_start {P : Law (Mask n)} (hp : ∀ d, 0 < P.prob d) (a : Fin n → ℝ) :
    weight (coins P a a) = P.prob := by
  funext d
  simpa [weight,coins,shifted] using initial_weight hp d

lemma shift_factor {s a r : ℝ} (hr : 0 < shifted s a r ∧ shifted s a r < 1)
    (w η : ℝ) (b : Bool) :
    factor (shifted s a (r+η*w)) b =
    factor (shifted s a r) b * (1 + η * score s a r w b) := by
  have he : shifted s a (r+η*w) = shifted s a r + η*w*slope s a := by
    unfold shifted
    ring
  rw [he]
  have hx := hr.1.ne'
  have hy := (sub_pos.mpr hr.2).ne'
  cases b <;> simp only [factor,score,Bool.false_eq_true,if_false,if_true] <;>
    (field_simp; try ring)

lemma weight_update {π τ : Fin n → Mask n → ℝ} (i : Fin n) (d : Mask n)
    (X : ℝ) (hi : factor (τ i d) (d i) = factor (π i d) (d i) * X)
    (hr : ∀ j, j ≠ i → τ j d = π j d) : weight τ d = weight π d * X := by
  rw [weight,weight,← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  rw [hi, mul_right_comm]
  congr 1
  apply congrArg (fun q => factor (π i d) (d i) * q)
  exact prod_congr rfl fun j hj => by rw [hr j (mem_erase.mp hj).1]

lemma prefix_update (P : Law (Mask n)) (a r : Fin n → ℝ) (i : Fin n)
    (d : Mask n) (w η : ℝ) (hr : 0 < coins P a r i d ∧ coins P a r i d < 1) :
    weight (coins P a (Function.update r i (r i+η*w))) d =
    weight (coins P a r) d * (1 + η * score (initial P i d) (a i) (r i) w (d i)) := by
  refine weight_update i d _ ?_ ?_
  · simp only [coins,Function.update_self]
    exact shift_factor hr w η _
  · intro j hj
    simp [coins,Function.update_of_ne hj]

lemma product_update (r : Fin n → ℝ) (i : Fin n)
    (d : Mask n) (w η : ℝ) (hr : 0 < r i ∧ r i < 1) :
    weight (productCoins (Function.update r i (r i+η*w))) d =
    weight (productCoins r) d * (1 + η * ordinary (r i) w (d i)) := by
  refine weight_update i d _ ?_ ?_
  · have hx := hr.1.ne'
    have hy := (sub_pos.mpr hr.2).ne'
    cases hb : d i <;> simp [productCoins, factor, ordinary] <;> (field_simp; try ring)
  · intro j hj
    simp [productCoins,Function.update_of_ne hj]

structure Local (s a r u : ℝ) : Prop where
  apos : 0 < a
  upper : a ≤ 51/100
  une : 0 ≤ u
  usmall : u ≤ 1/2
  bias : s = a + a*(1-a)*u
  close : |r-a| ≤ (6/100)*a

namespace Local

variable {s a r u : ℝ} (h : Local s a r u)

include h

lemma s_bounds : a ≤ s ∧ s ≤ (3/2)*a := by
  have hp := h.apos
  have h1 : 0 ≤ 1-a := by linarith [h.upper]
  constructor
  · rw [h.bias]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hp.le h1) h.une)
  · have hu := mul_le_mul_of_nonneg_left h.usmall (mul_nonneg hp.le h1)
    nlinarith [h.bias]

lemma slope_bounds : 0 ≤ slope s a ∧ slope s a ≤ 3/2 := by
  have hp := h.apos
  obtain ⟨h0,h2⟩ := h.s_bounds
  have h1 : 0 < 1-a := by linarith [h.upper]
  have hs : 0 < s := hp.trans_le h0
  have hs1 : 0 < 1-s := by linarith [h.upper]
  refine ⟨div_nonneg (mul_pos hs hs1).le (mul_pos hp h1).le, ?_⟩
  rw [slope,div_le_iff₀ (mul_pos hp h1)]
  rw [← mul_assoc]
  exact mul_le_mul h2 (by linarith) hs1.le (by positivity)

lemma r_bounds : (9/10)*a ≤ r ∧ r ≤ (11/10)*a := by
  have hp := h.apos
  obtain ⟨h1,h2⟩ := abs_le.mp h.close
  constructor <;> linarith

lemma shifted_bounds : (9/10)*a ≤ shifted s a r ∧ shifted s a r ≤ (8/5)*a := by
  have hp := h.apos
  obtain ⟨h0,h2⟩ := h.s_bounds
  obtain ⟨hk,hk'⟩ := h.slope_bounds
  have h3 := mul_le_mul hk' h.close (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 3/2)
  rw [← abs_of_nonneg hk, ← abs_mul] at h3
  obtain ⟨hm,hp'⟩ := abs_le.mp h3
  unfold shifted
  constructor <;> linarith

lemma valid : 0 < shifted s a r ∧ shifted s a r < 1 := by
  obtain ⟨h1,h2⟩ := h.shifted_bounds
  constructor <;> linarith [h.apos,h.upper]

lemma rate_valid : 0 < r ∧ r < 1 := by
  obtain ⟨h1,h2⟩ := h.r_bounds
  constructor <;> linarith [h.apos,h.upper]

lemma success_identity :
    slope s a * r - shifted s a r = -(s*a*u) := by
  have ha := h.apos.ne'
  have ha' : 1-a ≠ 0 := by linarith [h.upper]
  rw [shifted, slope, h.bias]
  field_simp
  ring

lemma failure_identity :
    slope s a * (1-r) - (1-shifted s a r) = (1-s)*(1-a)*u := by
  have ha := h.apos.ne'
  have ha' : 1-a ≠ 0 := by linarith [h.upper]
  rw [shifted,slope,h.bias]
  field_simp
  ring

theorem score_gap (b : Bool) (w : ℝ) :
    |score s a r w b - ordinary r w b| ≤ 32 * |w| * u := by
  have hp := h.apos
  have hu := h.une
  have hx := h.valid.1
  have hy := h.rate_valid.1
  have hs := h.s_bounds
  cases b with
  | true =>
    have he : score s a r w true - ordinary r w true =
        w * (slope s a * r - shifted s a r) / (shifted s a r * r) := by
      simp only [score,ordinary,if_true]
      field_simp
    have hm : s*a ≤ 32 * (shifted s a r * r) := by
      have hg := mul_le_mul h.shifted_bounds.1 h.r_bounds.1 (by positivity) hx.le
      nlinarith [mul_le_mul_of_nonneg_right hs.2 hp.le]
    have hs' := hp.trans_le hs.1
    rw [he,h.success_identity,abs_div,abs_mul,abs_neg,
      abs_of_nonneg (mul_nonneg (mul_pos hs' hp).le hu),abs_of_pos (mul_pos hx hy),
      div_le_iff₀ (mul_pos hx hy)]
    nlinarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (abs_nonneg w) hu)]
  | false =>
    have hx' : 1/10 ≤ 1 - shifted s a r := by linarith [h.shifted_bounds.2,h.upper]
    have hy' : 2/5 ≤ 1 - r := by linarith [h.r_bounds.2,h.upper]
    have hs' : 0 ≤ 1-s := by linarith [h.upper,hs.2]
    have ha' : 0 ≤ 1-a := by linarith [h.upper]
    have dx : 0 < 1 - shifted s a r := by linarith
    have dy : 0 < 1 - r := by linarith
    have he : score s a r w false - ordinary r w false =
        -(w * (slope s a * (1-r) - (1-shifted s a r)) / ((1-shifted s a r)*(1-r))) := by
      simp [score,ordinary]
      field_simp
      ring
    have hm : (1-s)*(1-a) ≤ 32*((1-shifted s a r)*(1-r)) := by
      have hg := mul_le_mul hx' hy' (by norm_num) dx.le
      have hc := mul_le_mul (show 1-s ≤ 1 by linarith [hs.1])
        (show 1-a ≤ 1 by linarith) ha' (by norm_num)
      linarith
    rw [he,h.failure_identity,abs_neg,abs_div,abs_mul,
      abs_of_nonneg (mul_nonneg (mul_nonneg hs' ha') hu),abs_of_pos (mul_pos dx dy),
      div_le_iff₀ (mul_pos dx dy)]
    nlinarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (abs_nonneg w) hu)]

end Local

def reference {H : Type*} [Fintype H] (P : Law (Mask n)) (K : Kernel (Mask n) H)
    (a r : Fin n → ℝ) (d : Mask n) (h : H) :=
  weight (coins P a r) d * (K d).prob h

lemma reference_start {H : Type*} [Fintype H] {P : Law (Mask n)}
    (hp : ∀ d, 0 < P.prob d) (K : Kernel (Mask n) H) (a : Fin n → ℝ) (d : Mask n) (h : H) :
    reference P K a a d h = P.prob d * (K d).prob h := by
  rw [reference,coins_start hp]

theorem reference_normalized {H : Type*} [Fintype H] (P : Law (Mask n))
    (K : Kernel (Mask n) H) (a r : Fin n → ℝ) :
    ∑ d, ∑ h, reference P K a r d h = 1 := by
  simp only [reference, ← mul_sum, Law.total, mul_one]
  exact weight_total (coins_adapted P a r)

theorem reference_update {H : Type*} [Fintype H] (P : Law (Mask n))
    (K : Kernel (Mask n) H) (a r : Fin n → ℝ) (i : Fin n)
    (d : Mask n) (h : H) (w η : ℝ) (hr : 0 < coins P a r i d ∧ coins P a r i d < 1) :
    reference P K a (Function.update r i (r i+η*w)) d h =
      reference P K a r d h * (1 + η * score (initial P i d) (a i) (r i) w (d i)) := by
  rw [reference,reference,prefix_update P a r i d w η hr,mul_right_comm]

theorem reference_fair {H : Type*} [Fintype H] (P : Law (Mask n))
    (K : Kernel (Mask n) H) (a r : Fin n → ℝ) (i : Fin n)
    (d : Mask n) (h : H) (w η : ℝ) (hr : 0 < coins P a r i d ∧ coins P a r i d < 1) :
    (reference P K a (Function.update r i (r i+η*w)) d h +
     reference P K a (Function.update r i (r i+(-η)*w)) d h)/2 = reference P K a r d h := by
  rw [reference_update P K a r i d h w η hr,reference_update P K a r i d h w (-η) hr]
  ring

theorem score_cost (s a r u w : Fin n → ℝ)
    (d : Mask n) (C : ℝ) (hl : ∀ i, Local (s i) (a i) (r i) (u i))
    (hw : ∀ i, (w i)^2 ≤ C * a i) :
    ∑ i, (score (s i) (a i) (r i) (w i) (d i) - ordinary (r i) (w i) (d i))^2 ≤
      512 * C * ∑ i, a i * u i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hc := (hl i).score_gap (d i) (w i)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs,mul_pow,mul_pow,sq_abs] at hs
  have hu := (hl i).une
  have hu' : (u i)^2 ≤ u i / 2 := by nlinarith [(hl i).usmall]
  have h := mul_le_mul (hw i) hu' (sq_nonneg _) ((sq_nonneg _).trans (hw i))
  nlinarith only [hs,h]

lemma score_center (P : Law (Mask n)) (a r : Fin n → ℝ) (i : Fin n) (w : ℝ)
    (hr : ∀ d, 0 < coins P a r i d ∧ coins P a r i d < 1) :
    ∑ d, weight (coins P a r) d * score (initial P i d) (a i) (r i) w (d i) = 0 := by
  have ht := weight_total (coins_adapted P a (Function.update r i (r i+1*w)))
  simp only [fun d => prefix_update P a r i d w 1 (hr d)] at ht
  simp only [one_mul,mul_add,mul_one,
    sum_add_distrib,weight_total (coins_adapted P a r)] at ht
  linarith

lemma product_adapted (r : Fin n → ℝ) : adapted (productCoins r) :=
  fun _ _ _ _ => rfl

lemma ordinary_center (r : Fin n → ℝ) (i : Fin n) (w : ℝ)
    (hr : 0 < r i ∧ r i < 1) :
    ∑ d, weight (productCoins r) d * ordinary (r i) w (d i) = 0 := by
  have ht := weight_total (product_adapted (Function.update r i (r i+1*w)))
  simp only [fun d => product_update r i d w 1 hr] at ht
  simp only [one_mul,mul_add,mul_one,
    sum_add_distrib,weight_total (product_adapted r)] at ht
  linarith

lemma Local.small {s a r u w : ℝ} (h : Local s a r u) (hw : |w| ≤ a/100) (b : Bool) :
    |ordinary r w b| ≤ 1/20 ∧ |score s a r w b| ≤ 1/4 := by
  have hr := h.r_bounds
  have ht : |ordinary r w b| ≤ 1/20 := by
    cases b with
    | true =>
      have hp := h.rate_valid.1
      simp only [ordinary,if_true,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      linarith [h.apos]
    | false =>
      have hp := sub_pos.mpr h.rate_valid.2
      simp only [ordinary,Bool.false_eq_true,if_false,abs_neg,abs_div,abs_of_pos hp,div_le_iff₀ hp]
      linarith [h.upper]
  have hc := abs_sub_le (score s a r w b) (ordinary r w b) 0
  simp only [sub_zero] at hc
  refine ⟨ht, ?_⟩
  nlinarith [h.score_gap b w,h.upper,mul_le_mul_of_nonneg_left h.usmall (abs_nonneg w)]

end SampleCompression.Prefix
