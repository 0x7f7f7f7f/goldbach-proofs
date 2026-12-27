import Mathlib
import Conjectures.Erdos.P89.LevelLists

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- UniformPlaces -/
section
noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Rate (f : ℝ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ x in atTop, |f x| ≤ exp (b*x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grows (ha : 0 < a) (t : ℝ) :
    ∀ᶠ x in atTop, t ≤ exp (a*x) :=
  (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually (eventually_ge_atTop t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.lt (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x < exp (b*x) := by
  obtain ⟨c,ha,hc⟩ := exists_between hb
  filter_upwards [h c ha, eventually_gt_atTop 0] with x hx hx'
  exact ((le_abs_self _).trans hx).trans_lt (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hc hx'))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.le (h : Rate f a) (hb : a < b) :
    ∀ᶠ x in atTop, f x ≤ exp (b*x) := (h.lt hb).mono fun _ h => h.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.const (t : ℝ) : Rate (fun _ => t) 0 := fun _ h => grows h |t|

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.self : Rate (fun x => x) 0 := by
  intro b hb
  filter_upwards [grows (half_pos hb) (2/b),eventually_ge_atTop 0] with x hx hx'
  rw [abs_of_nonneg hx', show b*x = b/2*x + b/2*x by ring,exp_add]
  have ht : b/2*x ≤ exp (b/2*x) := by linarith [add_one_le_exp (b/2*x)]
  exact le_trans (le_of_eq (show x = 2/b*(b/2*x) by field_simp))
    (mul_le_mul hx ht (by positivity) (exp_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.power (a : ℝ) : Rate (fun x => exp (a*x)) a := by
  intro b hb
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb.le hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.mul (h : Rate f a) (k : Rate g b) : Rate (fun x => f x * g x) (a+b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between (show a < c-b by linarith)
  filter_upwards [h u hu,k (c-u) (by linarith)] with x hx hy
  rw [abs_mul,show c*x = u*x+(c-u)*x by ring,exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.div (h : Rate f a) (b : ℝ) : Rate (fun x => f x / exp (b*x)) (a-b) := by
  simpa only [neg_mul,exp_neg,sub_eq_add_neg,div_eq_mul_inv] using h.mul (Rate.power (-b))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.pow (h : Rate f a) (n : ℕ) : Rate (fun x => f x ^ n) (n*a) := by
  induction n with
  | zero => simpa using Rate.const 1
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ,add_mul,one_mul] using ih.mul h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.add (h : Rate f a) (k : Rate g b) : Rate (fun x => f x + g x) (max a b) := by
  intro c hc
  obtain ⟨u,hu,hv⟩ := exists_between hc
  filter_upwards [h u ((le_max_left _ _).trans_lt hu),k u ((le_max_right _ _).trans_lt hu),
    grows (sub_pos.mpr hv) 2] with x hx hy hz
  calc
    _ ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ exp (u*x) + exp (u*x) := add_le_add hx hy
    _ ≤ exp (c*x) := by
      rw [← two_mul,show c*x = (c-u)*x+u*x by ring,exp_add]
      exact mul_le_mul_of_nonneg_right hz (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.mono (h : Rate f a) (hb : a ≤ b) : Rate f b :=
  fun c hc => h c (hb.trans_lt hc)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.ceil (h : Rate f 0) : Rate (fun x => (⌈f x⌉₊ : ℝ)) 0 := by
  intro c hc
  filter_upwards [h c hc, (Rate.const 2 |>.mul h).le (b := c) (by simpa),
    grows hc 2] with x hx hy hz
  rw [abs_of_nonneg (by positivity)]
  by_cases hf : f x ≤ 0
  · simp [Nat.ceil_eq_zero.mpr hf,(exp_pos _).le]
  · linarith [Nat.ceil_lt_add_one (not_le.mp hf).le]
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.small (h : Rate f a) (ha : a < 0) (ht : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ b := by
  obtain ⟨c,ha,hc⟩ := exists_between ha
  filter_upwards [h.le ha,grows (neg_pos.mpr hc) b⁻¹] with x hx hy
  rw [neg_mul,exp_neg, inv_le_inv₀ ht (exp_pos _)] at hy
  exact hx.trans hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Rate.subpower (h : Rate f a) (hb : 0 < b) :
    ∀ᶠ x in atTop, f x ≤ exp (exp (b*x)) := by
  filter_upwards [h.le (lt_add_one a),((Rate.const (a+1)).mul Rate.self).le (b := b) (by simpa)]
    with x hx hy
  exact hx.trans (exp_le_exp.mpr hy)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pow_scale (a x : ℝ) (n : ℕ) :
    exp (a*x) ^ n = exp ((n*a)*x) := by rw [mul_assoc,exp_nat_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem add_scale (a b x : ℝ) :
    exp (a*x) * exp (b*x) = exp ((a+b)*x) := by rw [add_mul,exp_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem exp_unit (x : ℝ) : exp x = exp (1*x) := by rw [one_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pow_scale_le (x y : ℝ) (n : ℕ) : exp x ^ n ≤ exp y ↔ (n:ℝ)*x ≤ y := by
  rw [← exp_nat_mul, exp_le_exp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, exp (exp (a*x)) ^ n ≤ exp (exp (b*x)) := by
  simp_rw [pow_scale_le]
  exact ((Rate.const n).mul (Rate.power a)).le (by simpa using ha)




end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def big (δ x : ℝ) := exp (exp (δ*x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big_ge (hd : 0 < δ) (C : ℝ) : ∀ᶠ x in atTop, C ≤ big δ x :=
  (Rate.const C).subpower hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big_bound (ha : 0 < δ) (b : ℝ) :
    ∀ᶠ x in atTop, exp (b*x) ≤ big δ x := (Rate.power b).subpower ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big_pow (ha : a < b) (n : ℕ) :
    ∀ᶠ x in atTop, big a x ^ n ≤ big b x := double ha n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big_mono (hx : 0 ≤ x) (ha : a ≤ b) : big a x ≤ big b x :=
  exp_le_exp.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem big_one (a x : ℝ) : 1 ≤ big a x := one_le_exp_iff.mpr (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def bins (c x : ℝ) := ⌈c*x⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bins_rate (c : ℝ) : Rate (fun x => (bins c x : ℝ)) 0 :=
  Rate.ceil (by exact Rate.mul (Rate.const c) Rate.self |>.mono (by simp))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slack_rate (c : ℝ) : Rate (fun x =>
    Additive.binaryLoss (200*bins c x) + bins c x) 0 := by
  unfold Additive.binaryLoss Additive.samples
  push_cast
  apply Rate.mono
  with_reducible repeat' first | exact bins_rate c | apply Rate.const | apply Rate.mul | apply Rate.add | apply Rate.pow
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bin_choices (hc : 0 < c) (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ x in atTop, 0 < bins c x ∧ 2*n ≤ 200*bins c x ∧
      exp (c*x) ≤ exp (bins c x) ∧ exp (c*x) ^ 50 ≤ 2 ^ (200*bins c x) ∧
      (2:ℝ) ^ (200*bins c x) ≤ big δ x ∧
      exp (Additive.binaryLoss (200*bins c x) + bins c x) ≤ big δ x := by
  have hm : ∀ᶠ x in atTop, ((200:ℝ)*bins c x) * log 2 ≤ exp (δ*x) := by
    apply Rate.le
    · exact ((Rate.const 200 |>.mul (bins_rate c)).mul (Rate.const _))
    · simpa
  filter_upwards [hm,(slack_rate c).le hd,
    (tendsto_id.const_mul_atTop hc).eventually (eventually_ge_atTop (2*(n:ℝ))),
    eventually_gt_atTop (0:ℝ)] with x h₁ h₂ h₃ hx
  have hk : c*x ≤ bins c x := Nat.le_ceil _
  have h₄ : 2*(n:ℝ) ≤ bins c x := le_trans h₃ hk
  have h₅ : 2*n ≤ bins c x := by exact_mod_cast h₄
  have h₆ : 0 < c*x := mul_pos hc hx
  have he : (2:ℝ) ^ (200*bins c x) = exp ((200*bins c x)*log 2) := by
    rw [← Nat.cast_ofNat (n := 200) (R := ℝ), ← Nat.cast_mul,exp_nat_mul,exp_log (by norm_num)]
  refine ⟨Nat.ceil_pos.mpr h₆, by omega, exp_le_exp.mpr hk,?_,?_,exp_le_exp.mpr h₂⟩
  · rw [he,← exp_nat_mul,exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (bins c x) : (0:ℝ) ≤ _)]
  · rw [he]
    exact exp_le_exp.mpr h₁
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

set_option maxRecDepth 8192 in
structure Space (K Q Z B M t : ℝ) (n : ℕ) (k m : ℕ) extends Reserves K Z B M k m where
  size : 2 * n ≤ m
  signs : (4:ℝ) ^ n ≤ M
  primes : t ^ n ≤ 2 ^ m
  sample : 8 * ((n:ℝ)*2) ≤ Q
  pack : B * (B ^ 257) ^ (n * 2) ≤ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem space_choice (hd : 0 < δ) (hz : 0 < a) (hb : 5000*a ≤ b) (A : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, ∃ k m, Space (big (δ/2) x) (exp (0.001*x)) (exp (a*x))
      (big (δ/4) x) (exp (b*x)) (exp (A*x)) n k m := by
  let c := max b (n*A)
  have hc : b ≤ c := le_max_left _ _
  have hc' : n*A ≤ c := le_max_right _ _
  have hb' : 0 < b := by linarith
  have hd' : 0 < δ/4 := by positivity
  have hd'' : δ/4 < δ/2 := by linarith
  filter_upwards [bin_choices (hb'.trans_le hc) hd' n,
    grows hz 1024, grows hb' (4^n),grows (show (0:ℝ) < 0.001 by norm_num) (8*(n*2)),
    (Rate.pow (Rate.power a) 1000).subpower hd',
    big_pow hd'' 512,big_pow hd'' (1+257*(n*2)),eventually_ge_atTop 0]
    with x h h₁ h₂ h₃ h₄ h₅ h₆ hx
  obtain ⟨hk,hl,he,hs,hu,hd⟩ := h
  have hm : exp (b*x) ≤ exp (c*x) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc hx)
  refine ⟨bins c x, 200*bins c x,
    ⟨⟨⟨h₁,h₄,h₅⟩,?_,hm.trans he,hk,by omega,(pow_le_pow_left₀ (exp_pos _).le hm _).trans hs,
      hu,hd⟩,hl,h₂,?_,h₃,?_⟩⟩
  · rw [pow_scale,exp_le_exp]
    exact mul_le_mul_of_nonneg_right (by norm_num; exact hb) hx
  · apply le_trans _ hs
    rw [pow_scale,pow_scale,exp_le_exp]
    apply mul_le_mul_of_nonneg_right _ hx
    push_cast
    linarith
  · rwa [pow_add,pow_one,pow_mul] at h₆

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Space.joint (r : Space K Q Z B M T n k m)
    (ht : 1 ≤ T) (hp : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ T) (ho : O ⊆ I) (hc : O.card ≤ n)
    (ip : Function.Injective (prime ∘ Small.atList ps O)) :
    JointRoom (system (Small.atList ps O) ip) K Q Z B M k m := by
  have hb : 1 ≤ B := le_trans (one_le_pow₀ (by linarith [r.base] : 1 ≤ Z)) r.large
  refine ⟨r.toReserves,?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_coe]
    exact (Nat.mul_le_mul_left _ hc).trans r.size
  · rw [Fintype.card_coe]
    exact (pow_le_pow_right₀ (by norm_num) hc).trans r.signs
  · have h := (Levels.prod_upper ps ht hp ho hc).trans r.primes
    unfold Digits.moduli system Small.atList
    rw [Finset.univ_eq_attach,prod_attach O (fun i => prime (ps i))]
    unfold Classes.prodP at h
    exact_mod_cast h
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    push_cast
    exact (by gcongr : 8*((O.card : ℝ)*2) ≤ 8*((n:ℝ)*2)).trans r.sample
  · rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
    apply le_trans _ r.pack
    gcongr
    exact one_le_pow₀ hb
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

structure Region (P : Finset ℂ) (C H N δ x : ℝ) extends Regular P C H where
  one : 1 ≤ C
  cap : H ≤ P.card
  space : big δ x ≤ H
  many : big δ x ≤ N
  law : RectLaw P H N (2 * exp (0.001*x) * exp (0.001*x)^2)
    (Local.scale P C / exp (0.7*x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem stage_choice (hd : 0 < δ) (hj : 100 ≤ j) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      Stage P C H (exp (0.001*x)) (exp (0.7*x)) (exp (j*x)) N
        (big (δ/2) x) (exp (0.001*x)) (exp ((2*j+10)*x)) := by
  have hs : ∀ᶠ x in atTop, exp (j*x)^2 * 1024 * exp (0.7*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have ht : ∀ᶠ x in atTop, 4 * exp (0.001*x) * exp (j*x) ≤ exp ((2*j+10)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hr : ∀ᶠ x in atTop, exp (0.7*x)^110 ≤ exp (j*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, exp (0.001*x) ≤ exp (0.7*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hs,ht,hr,hl,
    grows (show (0:ℝ) < 0.7 by norm_num) 1024, grows (show (0:ℝ) < 0.001 by norm_num) 4096,
    big_pow (show δ/2 < δ by linarith) 2,big_bound (half_pos hd) j,
    (Rate.pow (Rate.power 0.7) 100).subpower hd]
    with x hs ht hr hl hy hq hk hj' hu P C H N h
  have h₁ := big_one (δ/2) x
  have h₂ := (le_self_pow₀ h₁ (by decide : 2 ≠ 0)).trans hk
  refine ⟨h.toRegular,hy,by linarith,by linarith,hl,hr,?_,hs,ht,hk.trans h.space,
    (h₂.trans h.space).trans h.cap,hu.trans h.space,h.law⟩
  apply le_trans _ (hk.trans h.many)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hj' (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem region_first (C : ℝ) (hc : 1 ≤ C) (hC : SparseCount C) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      ∀ N, big 0.1 (W n) ≤ N → Region P C (big 0.15 (W n)) N 0.1 (W n) := by
  have he : ∀ᶠ x in atTop, 4 * (2*exp (0.001*x)*exp (0.001*x)^2)^2 *
      (C * exp (1*x) / exp (0.7*x) + 128*C*exp (0.15*x)) < exp (0.5*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hu : ∀ᶠ x in atTop, 2 * (2*exp (0.001*x)*exp (0.001*x)^2) ≤ big 0.15 x := by
    apply Rate.subpower
    · (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
    · norm_num
  have hn : ∀ᶠ x in atTop, 2 * big 0.15 x ≤ big 1 x := by
    filter_upwards [big_ge (show (0:ℝ) < 0.15 by norm_num) 2,
      big_pow (show (0.15:ℝ) < 1 by norm_num) 2] with x hx hy
    exact le_trans (by rw [sq]; gcongr) hy
  filter_upwards [tendsto_W.eventually he,tendsto_W.eventually hu,
    tendsto_W.eventually hn,tendsto_W.eventually (big_ge (show (0:ℝ) < 0.15 by norm_num) 2),
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n he hu hn h₂ hx h₁ P hP hp N hN
  subst n
  have hw : exp (W P.card) = L P.card := exp_log (L_pos h₁)
  have hn' : big 0.15 (W P.card) ≤ P.card := by
    have h : big 1 (W P.card) = 2 * (P.card:ℝ) := by
      rw [big,one_mul,hw,L,exp_log (by positivity)]
    rw [h] at hn
    linarith
  have hr : Regular P C (big 0.15 (W P.card)) := ⟨hC,by linarith,h₁,h₂⟩
  refine ⟨hr,hc,hn',big_mono hx (by norm_num),hN,hr.first hp (by positivity) (hu.trans hn') ?_⟩
  rw [one_mul,hw,show (0.5:ℝ)*W P.card = W P.card / 2 by ring,Real.exp_half,hw] at he
  unfold Local.scale big
  rw [log_exp]
  convert mul_lt_mul_of_pos_left he (by positivity : 0 < (P.card:ℝ)^3) using 1 <;> ring
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem all_normal (hd : 0 < δ) (hj : 100 ≤ j) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F}, Realization P F → ∀ (I : Finset (Place F.K)), (I.card : ℝ) ≤ N →
      (∀ i ∈ I, exp (A*x) ≤ (prime i : ℝ)) →
      ∃ U axes, ((P \ U).card:ℝ) ≤ 192 * P.card / exp (0.001*x) ∧
        Normalized P U I id axes (exp (j*x)) := by
  let z := 2*j+10
  let b := 5000*z
  have hz : 0 < z := by unfold z; linarith
  refine ⟨50*b, by unfold b z; linarith, ?_⟩
  filter_upwards [stage_choice hd hj,space_choice hd hz (le_refl b) 1 1,
    grows (show (0:ℝ) < 0.001 by norm_num) 4096] with x hs hr hR P C H N h F r I hi hp
  obtain ⟨k,m,hr⟩ := hr
  obtain ⟨U,axes,hl,hu⟩ := normalize_places (ps := id) (hs h) hr.toReserves hR r hi
    (fun i hi => by rw [pow_scale]; norm_num; exact hp i hi)
  exact ⟨U,axes,(le_div_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact hl.le),hu⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem norm_estimate (hd : (Module.finrank ℚ F.K : ℝ) ≤ 100*x^3)
    (hA : 0 ≤ A) (hx : 0 ≤ x) (h : ∀ i ∈ I, (prime (ps i) : ℝ) ≤ exp (A*x)) (i : ι)
    (hi : i ∈ I) :
    (Ideal.absNorm (ps i).asIdeal : ℝ) ≤ exp (100*x^3*(A*x)) := by
  apply le_trans (Nat.cast_le.mpr (Levels.norm_le_prime_pow (ps i)))
  rw [Nat.cast_pow]
  apply le_trans (pow_le_pow_left₀ (by positivity) (h i hi) _)
  rw [← exp_nat_mul,exp_le_exp]
  exact mul_le_mul_of_nonneg_right hd (by positivity)
end Erdos89.Growth

end
end


/- ChoiceOrders -/
section
noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

structure Exponents (A γ η t : ℝ) (l n : ℕ) : Prop where
  high : 1 ≤ A
  low : 0 < γ
  start : 0 < l
  cost : 20000000000 < (l:ℝ)*γ
  base : 20000000000 < t
  cover : (↑(2*(8*l)):ℝ)*A < t
  saving : 0 < η
  margin : η < γ / 100
  budget : 4*((l:ℝ)+1)*η < 0.001
  length : 8*l ≤ n
  moment : 66*t+η < (n:ℝ)*γ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exponents (hA : 1 ≤ A) (hg : 0 < γ) :
    ∃ η t l n, Exponents A γ η t l n := by
  obtain ⟨l,hl⟩ := exists_nat_gt (20000000000 / γ)
  have h := (div_lt_iff₀ hg).mp hl
  have hp : (0:ℝ) < l := (by positivity : (0:ℝ) < 20000000000 / γ).trans hl
  have h₁ : 0 < 4*((l:ℝ)+1) := by positivity
  obtain ⟨η,he,hη⟩ := exists_between
    (show (0:ℝ) < min (γ/100) (0.001/(4*((l:ℝ)+1))) by positivity)
  let t : ℝ := 20000000001 + ↑(2*(8*l))*A
  obtain ⟨n,hn⟩ := exists_nat_gt (max ((66*t+η)/γ) (↑(8*l):ℝ))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  refine ⟨η,t,l,n,hA,hg,Nat.cast_pos.mp hp,h,?_,?_,he,(lt_min_iff.mp hη).1,?_,
    (Nat.cast_lt.mp hb).le,(div_lt_iff₀ hg).mp ha⟩
  · have hh : 0 ≤ (↑(2*(8*l)):ℝ)*A := mul_nonneg (by positivity) (by linarith)
    unfold t
    linarith
  · unfold t
    linarith
  · rw [mul_comm]
    exact (lt_div_iff₀ h₁).mp (lt_min_iff.mp hη).2

variable {t : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.limits (h : Exponents A γ η t l n) :
    ∀ᶠ x in atTop, 2 * exp (1260000*x)^9204 * ((exp (0.7*x)^64)^17)^8 ≤ exp (γ*x)^l ∧
      exp (A*x)^(2*(8*l)) ≤ exp (t*x) ∧
      2 * exp (1260000*x)^9204 ≤ exp (t*x)^16 ∧
      2 * Small.overhead n * exp (0.7*x) ≤ exp (t*x) ∧
      2^n * (2 * exp (t*x)^66) * (1 + A*x)^n * exp (η*x) ≤ exp (γ*x)^n := by
  have hc := h.cost
  have hb := h.base
  have hm := h.moment
  have hl := h.cover
  simp_rw [pow_scale γ, pow_scale t _ 16]
  repeat' apply Eventually.and
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · exact (Rate.pow (Rate.power A) _).le hl
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.area :
    ∀ᶠ x in atTop, 1000 * Small.overhead n * exp (η*x) ≤ exp ((2*η)*x) ∧
      exp ((2*η)*x) ^ 4 ≤ exp (0.001*x) ∧
      3 * (4 * (256 * exp ((2*η)*x)^2)) ^ (l+1) ≤ exp (0.001*x) := by
  have he := h.saving
  have hb := h.budget
  have hp : 1 ≤ l := h.start
  have hl : (1:ℝ) ≤ l := by exact_mod_cast hp
  repeat' apply Eventually.and
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    nlinarith
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.rates :
    ∀ᶠ x in atTop,
      100*x^3 * (7 / exp (η*x)) ≤ exp ((-η/2)*x) ∧
      (exp (γ*x)+1)*(100*x^3) + 100*x^3 *
        (exp ((2*η)*x)^3 + (8*l:ℕ) + (8*l:ℕ) + (exp (γ*x)+n)) ≤ exp ((2*γ)*x) := by
  have he := h.saving
  have hb := h.margin
  have hg := h.low
  apply Eventually.and
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    exact ⟨⟨by linarith,hg⟩,by linarith,hg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.space (hd : 0 < δ) :
    ∀ᶠ x in atTop, (exp (A*x) + 1)*(100*x^3) ≤ big (δ/4) x ∧
      exp (100*x^3*(A*x)) ≤ big (δ/4) x ∧
      (big (δ/4) x)^(n+1) * (big (δ/4) x)^(2*n) ≤ big δ x ∧
      ((exp (0.7*x)^64)^17)^4 ≤ big δ x ∧
      (exp (t*x)^1024)^80 ≤ big δ x ∧ (exp (t*x)^1024)^40 ≤ big δ x ∧
      exp (A*x)^n * exp (t*x)^8 ≤ big δ x ∧
      16 * exp ((2*η)*x) < big δ x := by
  repeat' apply Eventually.and
  · apply Rate.subpower
    · (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
    · positivity
  · simp only [big,exp_le_exp]
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  · simp_rw [← pow_add]
    exact big_pow (by linarith) _
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · apply Rate.subpower _ hd
    (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
  · filter_upwards [((Rate.const 17).mul (Rate.power (2*η))).subpower hd] with x hx
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by norm_num) (exp_pos _)) hx
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.schedule (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ I : Finset (Place F.K), Set.InjOn prime (I : Set (Place F.K)) →
      (∀ i ∈ I, exp (γ*x) ≤ (prime i:ℝ)) → (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∃ k m, Small.Schedule P I (F := F) id C H (exp (0.001*x)) (exp (0.7*x))
        (exp (100*x)) N (big (δ/2) x) (exp (0.001*x)) (exp (210*x))
        (big (δ/4) x) (exp (1260000*x)) (exp ((2*η)*x)) (exp (η*x)) (exp (t*x)) k m n l := by
  have st := stage_choice hd (le_refl 100)
  rw [show (2:ℝ)*100+10 = 210 by norm_num] at st
  have ht : 0 < t := by linarith [h.base]
  have hA : 0 ≤ A := by linarith [h.high]
  filter_upwards [st,space_choice hd (show (0:ℝ) < 210 by norm_num)
      (show (5000:ℝ)*210 ≤ 1260000 by norm_num) A n,
    h.limits,h.area,h.space hd,grows (show (0:ℝ) < 0.7 by norm_num) (Small.overhead n),
    grows h.saving 16,grows ht 1024,big_ge (show 0 < δ/4 by positivity) (n+1),
    eventually_ge_atTop (0:ℝ)] with x hs hr hl ha hd' hy hv ht' hb hx P C H N hP F hf I ip hlo hhi
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hl
  obtain ⟨h₅,h₆,h₇⟩ := ha
  obtain ⟨h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅⟩ := hd'
  obtain ⟨k,m,hr⟩ := hr
  have he : 1 ≤ exp (A*x) := one_le_exp_iff.mpr (mul_nonneg hA hx)
  have hz := hP.space.trans hP.cap
  have hs' := hs hP
  have hi : (I.card:ℝ) ≤ big (δ/4) x := by
    apply le_trans (Small.small_size (Levels.multiplicity I) (by positivity) hhi (exp_pos _).le)
    exact le_trans (mul_le_mul_of_nonneg_left hf (by positivity)) h₈
  refine ⟨k,m,⟨⟨hs',ip,fun i h => ?_,fun _ ho hc => hr.joint (ps := id) he hhi ho hc⟩,
    ⟨hi,hb,h₁₀.trans hP.many,h₅,hv,h₆⟩,
    ⟨hs'.base,hy,h.length,h.start,h₁₁.trans hP.space,?_⟩,
    ⟨⟨hP.toRegular,hP.one,ht',h₁₂.trans hz,h₁₃.trans hP.space⟩,?_,?_,h₃,h₄⟩,
    h₁₅.trans_le hz,h₇⟩⟩
  · exact (norm_estimate (ps := id) hf hA hx hhi i h).trans h₉
  · intro D ho hc
    exact h₁.trans (Levels.prod_lower id (exp_pos _).le hlo ho hc)
  · intro D ho hc
    exact (Levels.prod_upper id he hhi ho hc).trans h₂
  · intro D ho hc
    exact (mul_le_mul_of_nonneg_right (Levels.prod_upper id he hhi ho hc)
      (by positivity)).trans (h₁₄.trans hP.space)
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

variable {t : ℝ} (h : Exponents A γ η t l n)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Exponents.orders (hd : 0 < δ) :
    ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ {E w r}, Small.PairUpper P E w r → 0 ≤ w → exp ((n*A+η)*x) ≤ r →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∀ {i : Bool} (X : Axis P F i), Small.MostlyFixed X id I E
        (exp ((-η/2)*x) * w * P.card^2) (exp ((2*γ)*x)) := by
  filter_upwards [h.schedule hd,h.limits,h.rates,eventually_ge_atTop (0:ℝ)]
    with x hs hl hb hx P C H N hP F hF hf E w r p hw hr I hi i X
  have hA : 0 ≤ A := by linarith [h.high]
  have he := h.saving
  have hv : exp (η*x) ≤ r := le_trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hx)) hr
  have ht : exp (A*x)^n ≤ r := by
    rw [pow_scale]
    exact le_trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he.le) hx)) hr
  have h₁ := hl.2.2.2.2
  rw [← log_exp (A*x)] at h₁
  have ho := Levels.layered (X := X) (G := I) (exp_pos (γ*x)).le
    (fun O hO ip lo => by
      have up : ∀ i ∈ O, (prime i:ℝ) ≤ exp (A*x) := fun i h => hi _ (hO h)
      obtain ⟨k,m,c⟩ := hs hP hf O ip lo up
      exact Levels.from_schedule c hF p hv ht (one_le_exp_iff.mpr (mul_nonneg hA hx))
        up (exp_pos _) h₁ X)
  apply Levels.fixed_mono ho
  · calc
      _ = (Module.finrank ℚ F.K:ℝ) * (7 / exp (η*x)) * w * P.card^2 := by ring
      _ ≤ _ := by
        gcongr
        exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans hb.1
  · apply le_trans _ hb.2
    gcongr

omit h in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem all_small (hd : 0 < δ) (hA : 1 ≤ A) (hg : 0 < γ) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ x in atTop, ∀ {P C H N}, Region P C H N δ x →
      ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*x^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*x)) →
      ∀ {i : Bool} (X : Axis P F i), Small.MostlyFixed X id I P.offDiag
        (exp ((-e)*x) * P.card^2) (exp ((2*γ)*x)) := by
  obtain ⟨η,t,l,n,h⟩ := exponents hA hg
  refine ⟨η/2,half_pos h.saving,?_⟩
  filter_upwards [h.orders hd] with x hs P C H N hP F hF hf I hi i X
  simpa only [neg_div,mul_one] using
    hs hP hF hf (Small.plain P (exp_pos _)) zero_le_one le_rfl I hi X
end Erdos89.Growth

end
end


/- CutPlaces -/
section
noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem expW (hn : 1 ≤ n) : exp (W n) = L n := exp_log (L_pos hn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bigW (hn : 1 ≤ n) : big 1 (W n) = 2 * (n:ℝ) := by
  rw [big,one_mul,expW hn,L,exp_log (by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem power_size (a : ℝ) : ∀ᶠ n in atTop, exp (a*W n) ≤ (n:ℝ) := by
  filter_upwards [tendsto_W.eventually
    (((Rate.const 2).mul (Rate.power a)).subpower (by norm_num : (0:ℝ) < 1)),
    eventually_ge_atTop 1] with n h hn
  change 2*exp (a*W n) ≤ big 1 (W n) at h
  rw [bigW hn] at h
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem power_root (a : ℝ) : ∀ᶠ n in atTop, exp (a*W n) ≤ √(n:ℝ) := by
  filter_upwards [power_size (2*a)] with n hn
  rw [Real.le_sqrt (exp_pos _).le (by positivity),pow_scale]
  push_cast
  exact hn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sqrtL (hn : 1 ≤ n) : √(L n) = exp (0.5*W n) := by
  rw [show (0.5:ℝ)*W n = W n/2 by ring,exp_half,expW hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem count_dist (hn : 1 ≤ P.card) (hp : ratio P ≤ 1) :
    (distinctDistances P:ℝ) ≤ P.card / exp (0.5*W P.card) := by
  rwa [ratio_le_iff hn,one_mul,sqrtL hn] at hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem eq_field (n : ℕ) : Spatial.fieldSpread n = big 0.00045 (W n) := by
  unfold Spatial.fieldSpread Spatial.spreadF Erdos89.Scale.level big
  congr 2
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem root_price (hn : 1 ≤ P.card) (hp : ratio P ≤ 1) 
    {p : ℝ} (hc : p ≤ exp (a*W P.card) * P.card ^ 3)
    (hw : 0 ≤ W P.card) (h : a-0.5 ≤ -2*b) :
    √((distinctDistances P:ℝ) * p) ≤ exp (-b*W P.card)*P.card^2 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ P.card / exp (0.5*W P.card) * (exp (a*W P.card) * P.card ^ 3) :=
      (mul_le_mul_of_nonneg_left hc (by positivity)).trans
        (mul_le_mul_of_nonneg_right (count_dist hn hp) (by positivity))
    _ = exp ((a-0.5)*W P.card)*(P.card:ℝ)^4 := by rw [sub_mul,exp_sub]; ring
    _ ≤ exp ((-2*b)*W P.card)*(P.card:ℝ)^4 := by gcongr
    _ = _ := by rw [mul_pow, pow_scale, show ((2:ℕ):ℝ)* -b = -2*b by push_cast; ring]; ring
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lineCap (x : ℝ) := ⌈exp (0.08*x)⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lineCap_ge (x : ℝ) : exp (0.08*x) ≤ lineCap x := Nat.le_ceil _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lineCap_le (x : ℝ) : (lineCap x:ℝ) ≤ exp (0.08*x)+1 :=
  (Nat.ceil_lt_add_one (exp_pos _).le).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem line_price :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      lineCost P (lineCap (W n)) ≤ exp (-0.06*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, 1 / exp (0.5*x) + (192 / exp (0.08*x) +
      (4 / exp (0.5*x)) * (exp (0.08*x) + 1)) ≤ exp (-0.06*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,power_size 0.5,eventually_ge_atTop 1]
    with n ht hl hn P hP hp
  subst n
  have hn' : 1 ≤ P.card / exp (0.5*W P.card) := (one_le_div (exp_pos _)).mpr hl
  have h₁ := count_dist hn hp
  have h₂ : 2*(distinctDistances P:ℝ)+2 ≤ 4 * (P.card/exp (0.5*W P.card)) := by linarith
  unfold lineCost
  calc
    _ ≤ P.card / exp (0.5*W P.card)*P.card +
        (192 * (P.card:ℝ)^2 / exp (0.08*W P.card) +
        4 * (P.card/exp (0.5*W P.card)) * (P.card * (exp (0.08*W P.card)+1))) := by
      refine add_le_add (le_mul_of_one_le_left (by positivity) hn') (add_le_add ?_ ?_)
      · exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (lineCap_ge _)
      · exact mul_le_mul h₂ (mul_le_mul_of_nonneg_left (lineCap_le _) (by positivity))
          (by positivity) (by positivity)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right ht (sq_nonneg (P.card:ℝ)) using 1 <;> first | rfl | ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compare_price (_hC : 0 ≤ C) (h₀ : 0 ≤ C₀) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n →
      comparisonCost P C C₀ (exp (4*W n)) (Spatial.fieldSpread n) (8*lineCap (W n)) ≤
        exp (0.15*W n)*n^3 := by
  have hr : ∀ᶠ x in atTop, C₀ * (8*(exp (0.08*x)+1)+1) * (1+exp (0.00045*x)) +
      2 * (40 * (C * exp (1*x)) / exp (2*x)) ≤ exp (0.15*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,eventually_ge_atTop 1] with n ht hn P hP
  subst n
  rw [one_mul,expW hn] at ht
  unfold comparisonCost Local.scale
  rw [eq_field,big,log_exp,← exp_half,show 4*W P.card/2=2*W P.card by ring]
  push_cast
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (P.card:ℝ)^3))
  rw [add_mul]
  apply add_le_add
  · gcongr
    exact lineCap_le _
  · exact le_of_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem section_price (hC : 0 ≤ C) (h₀ : 0 ≤ C₀) (hg : γ ≤ 0.001) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      4 * exp (γ*W n) * sectionCost P C C₀ (exp (4*W n)) (Spatial.fieldSpread n)
        (exp (γ*W n)) (lineCap (W n)) ≤ exp (-0.04*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, 4 * exp (γ*x) *
      (exp (-0.06*x) + exp (γ*x)*(6 / exp (4*x)) + exp (-0.15*x)) ≤ exp (-0.04*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    simp only [max_lt_iff,add_max]
    constructor <;> linarith
  filter_upwards [line_price,compare_price hC h₀,tendsto_W.eventually hr,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hl hc ht hw hn P hP hp
  subst n
  have hm := root_price (b := 0.15) hn hp (hc P rfl) hw (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (P.card:ℝ)^2))
  rw [mul_assoc (4 * _),add_mul,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hl P rfl hp) ?_) hm) (by positivity)
  exact le_of_eq (by ring)
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def width (n : ℕ) := exp (4*W n)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def topHeight (n : ℕ) := √(n:ℝ) * width n ^ 501

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem width_ge (t : ℝ) : ∀ᶠ n in atTop, t ≤ width n :=
  tendsto_W.eventually (grows (by norm_num : (0:ℝ)<4) t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ample_windows (m : ℕ) (hm : 2 ≤ m) :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ᶠ n : ℕ in atTop, Windows m (n:ℝ) (width n) (exp (b*W n)) (topHeight n) (√n) := by
  obtain ⟨a,ha,h⟩ := windows_exponent m hm
  have ha' : (1024:ℝ) ≤ a := by exact_mod_cast ha
  refine ⟨↑a*4,by linarith,?_⟩
  filter_upwards [width_ge 2048,width_ge ((m:ℝ)*2*1024),width_ge (2^m*1024),
    width_ge (2*5^m),width_ge ((2*5^m)^m),width_ge (10^(2*(2*m))),
    power_root ((100:ℝ)*(a*4)),eventually_ge_atTop 1] with n h₁ h₂ h₃ h₄ h₅ h₆ h₇ hn
  rw [← pow_scale]
  refine h _ _ _ _ h₁ ((le_div_iff₀ (by norm_num)).mpr h₂)
    ((le_div_iff₀ (by norm_num)).mpr h₃) h₄ h₅ h₆ ?_
    (Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hn))) ?_
  · rw [width,pow_scale,pow_scale]
    push_cast
    exact h₇
  · unfold topHeight
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (show 1 ≤ width n by linarith) (by decide : 202 ≤ 501))
      (Real.sqrt_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem quotas (hg : 0 < γ) (hu : γ ≤ 0.001) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ n in atTop, ∀ d : ℝ, 0 ≤ d → d ≤ 100*(W n)^3 →
      Quotas k (exp (γ*W n)) d (width n) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2004 / γ)
  have hk' : 1 ≤ k := Nat.cast_pos.mp ((by positivity : (0:ℝ)<2004 / γ).trans hk)
  have hr : ∀ᶠ x in atTop, exp (4*x)^501 ≤ exp (γ*x)^k := by
    simp_rw [pow_scale γ]
    have := (div_lt_iff₀ hg).mp hk
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ x in atTop, 100*x^3 ≤ exp (γ*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  refine ⟨k,hk',?_⟩
  filter_upwards [tendsto_W.eventually hr,tendsto_W.eventually hs,
    tendsto_W.eventually (grows hg 8),tendsto_W.eventually (grows hg (2*k)),
    tendsto_W.eventually (eventually_ge_atTop 0)]
    with n hr hs ht ht' hw d h₀ h₁
  exact ⟨ht,h₀,h₁.trans hs,hk',ht',
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith : γ ≤ 4) hw),hr⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem top_traffic (hC : SparseCount C) (hc : 1 ≤ C) :
    ∀ᶠ n in atTop, topHeight n ≤ √(n:ℝ) * Spatial.fieldSpread n ^ 50 ∧
      ∀ {P U : Finset ℂ}, P.card = n → U ⊆ P → Traffic P U C (topHeight n) (√n) (width n) := by
  filter_upwards [width_ge 1024,eventually_ge_atTop 1,
    tendsto_W.eventually ((Rate.pow (Rate.power 4) 501).subpower
      (show (0:ℝ) < 0.00045 by norm_num))] with n hw hn h
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hz := Real.one_le_sqrt.mpr hn'
  have h₁ : 1 ≤ width n := by linarith
  constructor
  · rw [eq_field]
    exact mul_le_mul_of_nonneg_left
      (le_trans h (le_self_pow₀ (big_one _ _) (by decide : 50 ≠ 0))) (by positivity)
  · intro P U hP hu
    refine ⟨hC,hc,hu,hw,by linarith,?_,?_⟩
    · exact le_trans (by linarith : 2 ≤ width n)
        (le_trans (le_self_pow₀ h₁ (by decide : 501 ≠ 0))
          (le_mul_of_one_le_left (by positivity) hz))
    · rw [hP,topHeight,mul_comm _ (√(n:ℝ)),← mul_assoc,Real.mul_self_sqrt (by positivity)]
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cover_range (hg : 0 < γ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∃ l : ℕ, (l:ℝ) ≤ exp (γ*W n) ∧
        √(n:ℝ) ≤ (exp (b*W n)^100)^(2^l : ℕ) := by
  filter_upwards [tendsto_W.eventually ((bins_rate 2).le hg),eventually_ge_atTop 1,
    tendsto_W.eventually (eventually_ge_atTop 1)] with n hl hn hx
  let l := bins 2 (W n)
  have h₁ : 2*W n ≤ l := Nat.le_ceil _
  have h₂ : exp (W n) ≤ (2:ℝ)^l := by
    have he : (2:ℝ)^l = exp ((l:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
    rw [he,exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
  have h₃ : 1 ≤ ((100:ℕ):ℝ)*(b*W n) := by
    push_cast
    nlinarith [one_le_mul_of_one_le_of_one_le hb hx]
  refine ⟨l,hl,?_⟩
  calc
    _ ≤ (n:ℝ) := Real.sqrt_le_self_iff.mpr (.inr (by exact_mod_cast hn))
    _ ≤ big 1 (W n) := by rw [bigW hn]; linarith
    _ ≤ _ := by
      rw [big,one_mul,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
      apply h₂.trans
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact le_mul_of_one_le_right (by positivity) h₃

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem per_length_mono {α : Type*} [DecidableEq α] {f : Segment → α}
    (h : PerLength D f a) (ha : a ≤ b) : PerLength D f b :=
  fun S hs x hx => (h S hs x hx).trans ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_lists (hg : 0 < γ) :
    ∀ᶠ x in atTop, 4 * exp (γ*x) * listBound (exp (γ*x)) (exp (4*x)) ≤ big (6*γ) x := by
  have hr : ∀ᶠ x in atTop, 8*exp (γ*x)*(exp (γ*x)^5+1) ≤ exp (7*γ*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    rw [add_max,max_lt_iff]
    constructor <;> linarith
  have hs : ∀ᶠ x in atTop, 7*γ*x + exp (γ*x)^5 * (511*(4*x)) ≤ exp (6*γ*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    constructor <;> linarith
  filter_upwards [hr,hs,eventually_ge_atTop 0] with x hr hs hx
  have hf := Nat.floor_le (by positivity : 0 ≤ exp (γ*x)^5)
  unfold listBound
  push_cast
  calc
    _ = 8*exp (γ*x)*(↑⌊exp (γ*x)^5⌋₊+1) * ((exp (4*x)^511)^⌊exp (γ*x)^5⌋₊) := by ring
    _ ≤ exp (7*γ*x) * exp (exp (γ*x)^5 * (511*(4*x))) := by
      apply mul_le_mul _ _ (by positivity) (exp_pos _).le
      · exact le_trans (by gcongr) hr
      · rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp]
        push_cast
        gcongr
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr hs
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cut_product (hU : U ⊆ P) (_hV : V ⊆ P) (h₁ : ((P \ U).card:ℝ) ≤ a)
    (h₂ : ((P \ V).card:ℝ) ≤ b) (h₃ : (((U ∩ V) ×ˢ (U ∩ V) \ D).card:ℝ) ≤ c) :
    ((P ×ˢ P \ D).card:ℝ) ≤ 2 * P.card * (a+b) + c := by
  apply sdiff_prod_add ((inter_subset_left : U ∩ V ⊆ U).trans hU) h₃
  have he : P \ (U ∩ V) ⊆ P \ U ∪ P \ V := by grind
  apply le_trans (Nat.cast_le.mpr ((card_le_card he).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  exact add_le_add h₁ h₂

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cut_loss :
    ∀ᶠ x in atTop, ∀ n : ℝ,
      2*n*(192*n/exp (0.001*x)+exp (-x/200)*n) + exp (-0.04*x)*n^2 ≤
      exp (-0.0005*x)*n^2 := by
  have hr : ∀ᶠ x in atTop, 2*(192/exp (0.001*x)+exp (-0.005*x))+exp (-0.04*x) ≤
      exp (-0.0005*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hr] with x hx n
  rw [show -x/200 = -0.005*x by ring]
  convert mul_le_mul_of_nonneg_right hx (sq_nonneg n) using 1 <;> first | rfl | ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Listed (P : Finset ℂ) (A γ : ℝ) :=
  ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W P.card)^3 →
    ∀ I : Finset (Place F.K), (∀ i ∈ I, exp (A*W P.card) ≤ (prime i:ℝ)) →
    ∀ {i : Bool} (X : Axis P F i), ∃ D ⊆ P.offDiag,
      ((P ×ˢ P \ D).card:ℝ) ≤ exp (-0.0005*W P.card)*P.card^2 ∧
      PerLength D (valuations X id I) (big (6*γ) (W P.card))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem all_large (hg : 0 < γ) (hu : γ ≤ 0.001) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 → Listed P A γ := by
  obtain ⟨k,hk,hq⟩ := quotas hg hu
  obtain ⟨b,hb,hw⟩ := ample_windows (2*k) (by omega)
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨C₀,hc₀,hs⟩ := Spatial.spread_result
  obtain ⟨A,hA,hn⟩ := all_normal (show (0:ℝ)<0.1 by norm_num) (show 100 ≤ 100*b by linarith)
  have hc' : 0 ≤ C := by linarith
  have hc₀' : 0 ≤ C₀ := by linarith
  refine ⟨max A (100*b),hA.trans (le_max_left _ _),?_⟩
  filter_upwards [hq,hw,hs,region_first C hc hC,tendsto_W.eventually hn,top_traffic hC hc,
    cover_range hg hb,tendsto_W.eventually (cost_lists hg),section_price hc' hc₀' hu,
    tendsto_W.eventually cut_loss,tendsto_W.eventually (eventually_ge_atTop 0)]
    with n hq hw hs hr hn ht hl hcost hsec hcut hx P hP hp F hf hd I hi i X
  subst n
  let N := max (big 0.1 (W P.card)) (I.card:ℝ)
  obtain ⟨U,axes,h₁,hU⟩ := hn (hr P rfl hp N (le_max_left _ _)) hf I (le_max_right _ _)
    (fun i hi' => (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)).trans (hi i hi'))
  obtain ⟨V,hV,h₂,hLow,_⟩ := hs P rfl hp
  have hh : U ∩ V ⊆ P := (inter_subset_left : U ∩ V ⊆ U).trans hU.sub
  have hL : Spatial.LowOn (U ∩ V) P.card (Spatial.fieldSpread P.card) C₀ :=
    fun T h => hLow T (h.trans (inter_subset_right))
  have he : exp (b*W P.card)^100 = exp (100*b*W P.card) := by rw [pow_scale]; push_cast; rfl
  obtain ⟨l,hlt,hl⟩ := hl
  have hc : 0 < lineCap (W P.card) := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨D,hD,h₃,hlist⟩ := large_orders hw (hU.mono (inter_subset_left : U ∩ V ⊆ U)) he.le
    (fun i hi' => he.le.trans ((exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)).trans (hi i hi')))
    hl (hq _ (by positivity) hd) (multiplicity I) hlt (ht.2 rfl hh) ht.1 hL hc
  have hd' := hD.trans (offDiag_mono hh)
  exact ⟨D,hd',(cut_product hU.sub hV h₁ h₂ (h₃.trans (hsec P rfl hp))).trans (hcut _),
    per_length_mono (original_orders X hlist hd') hcost⟩
end Erdos89.Growth

end
end
