import Mathlib
import Conjectures.Erdos.P89.Disks
import Conjectures.Erdos.P89.Projection

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- LargeScale -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def middle (q : ℝ) := exp (exp (8*q))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def density (q : ℝ) := exp (-exp (5*q))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def side (q : ℝ) := ⌈exp (exp (3*q))⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def doubling (q : ℝ) := ⌈300000*q⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def precision (y : ℝ) := ⌈exp (300*y)⌉₊
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def firstLevel (q : ℝ) := (100*q)^3

structure Large (N : ℕ) (q : ℝ) (C : ℝ) : Prop where
  pos : 0 < N
  size : 10^15 ≤ q
  log : L N = exp (100*q)
  scale : exp (8*q) < Real.log N
  const : Cap C q

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eventually_large (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Large N (W N / 100) C := by
  have ht := tendsto_W.atTop_div_const (by norm_num : (0:ℝ) < 100)
  filter_upwards [eventually_ge_atTop 2,ht.eventually (eventually_ge_atTop (10^15)),
    (Real.tendsto_exp_atTop.comp ht).eventually (eventually_ge_atTop C)] with N hn hq hc'
  let q := W N/100
  have he : L N = exp (100*q) := by
    rw [show 100*q = W N by unfold q;ring,W,exp_log (L_pos (by omega))]
  refine ⟨by omega,hq,he,?_,hc,hc'⟩
  have h₁ := L_le_log hn
  rw [he] at h₁
  have h₂ : 2 * exp (8*q) < exp (100*q) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    change 10^15 ≤ q at hq
    linarith
  change exp (8*q) < _
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.ge (h : Large N q C) : 1 ≤ q := by linarith [h.size]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.posq (h : Large N q C) : 0 < q := by linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.num (h : Large N q C) : Cap N (Real.log N) :=
  ⟨Nat.cast_nonneg _,(exp_log (Nat.cast_pos.mpr h.pos)).symm.le⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.card (h : Large N q C) : (N:ℝ) = exp (Real.log N) := h.num.le.antisymm
    (exp_log (Nat.cast_pos.mpr h.pos)).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.distances (h : Large P.card q C) (hp : ratio P ≤ 1) :
    Cap (distinctDistances P) (Real.log P.card - 50*q) := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  rw [exp_sub,← h.card]
  have ht := (ratio_le_iff h.pos 1).mp hp
  rw [one_mul,h.log,← Real.exp_half,show 100*q/2 = 50*q by ring] at ht
  exact ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.middle_ge (h : Large N q C) : 2 ≤ middle q := by
  unfold middle
  linarith [Real.add_one_le_exp (8*q),Real.add_one_le_exp (exp (8*q)),h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.Hδ (h : Large N q C) : 1/middle q ≤ exp (-200*q)^2 := by
  unfold middle
  rw [← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  have ht := Real.add_one_le_exp (4*q)
  have he : exp (8*q) = exp (4*q) * exp (4*q) := by rw [← Real.exp_add]; ring_nf
  nlinarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.q_cap (h : Large N q C) : Cap q (q/128) := by
  refine ⟨h.posq.le,?_⟩
  rw [show q/128 = q/256 + q/256 by ring,Real.exp_add]
  have ht := Real.add_one_le_exp (q/256)
  nlinarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.first (h : Large N q C) : firstLevel q ≤ exp q := by
  have := h.q_cap
  unfold firstLevel
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_level (hq : 10^15 ≤ q) (hy : firstLevel q ≤ y) :
    10^12*q ≤ y := by
  unfold firstLevel at hy
  have h₁ : (10:ℝ)^15 ≤ q^2 := by nlinarith
  have h₂ : 0 ≤ q := by linarith
  linarith [mul_le_mul_of_nonneg_right h₁ h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_step (hq : 10^15 ≤ q) (x : ℝ) :
    10000 * exp (x*q) < exp ((x+1)*q) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith

end Erdos89.Scale
end
end


/- BudgetScale -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def listCount (q : ℝ) := (1/exp (-200*q)^4 + (1/exp (-100*q))^2)*19

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def listLoss (N d : ℕ) (C q : ℝ) :=
  2*(exp (-100*q)*N^2 + √((d:ℝ)*lightCost N C (middle q) (exp (-200*q))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def discarded (N d : ℕ) (C q : ℝ) :=
  budget N d C (middle q) (exp (3000*q)) (listCount q) (listLoss N d C q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.list_count (h : Large N q C) : Cap (listCount q) (900*q) := by
  unfold listCount
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.light (h : Large N q C) :
    Cap (lightCost N C (middle q) (exp (-200*q))) (3*Real.log N + 10*q) := by
  have h₁ := h.num
  have h₂ := h.const
  rw [lightCost,middle,Real.log_exp,h.log]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.list_loss (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    Cap (listLoss N d C q) (2*Real.log N - 18*q) := by
  have h₁ := h.num
  have h₂ := h.light
  unfold listLoss
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.poly (h : Large N q C) : 10^7*q ≤ exp q := by
  have := h.q_cap
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.big (h : Large N q C) : 10^7*q < Real.log N :=
  h.poly.trans_lt ((exp_le_exp.mpr (by linarith [h.ge] : q ≤ 8*q)).trans_lt h.scale)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.discard (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    Cap (discarded N d C q) (2*Real.log N - 16*q) := by
  have h₁ := h.num
  have h₂ := h.const
  have h₃ := h.list_count
  have h₄ := h.list_loss hd
  unfold discarded budget
  rw [middle,Real.log_exp,h.log]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.discard_small (h : Large N q C) (hd : Cap d (Real.log N - 50*q)) :
    100*discarded N d C q ≤ (N:ℝ)^2 := by
  have hh := h.discard hd
  rw [h.card,← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.start (h : Large P.card q C) (hC : SparseCount C)
    (a : Coordinate P) :
    Budget P a.val (middle q) (exp (3000*q)) (discarded P.card (distinctDistances P) C q) := by
  have hc := h.const.nonneg
  have ht : 1 ≤ exp (3000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hh : exp (-100*q) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [h.ge])
  exact Coordinate.to_budget (a.listed hC hc h.pos h.middle_ge h.Hδ (exp_pos _)
    (exp_pos _) hh) hC hc h.middle_ge ht h.pos

end Erdos89.Scale
end
end


/- SideScale -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.density_pos (h : Large N q C) : 1 < density q * N := by
  rw [density,h.card,← Real.exp_add,Real.one_lt_exp_iff]
  linarith [h.scale,exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.grid_size (h : Large N q C) :
    2048000*exp (3000*q)^9 ≤ middle q ^ 2 * density q := by
  unfold middle density
  rw [← Real.exp_nat_mul (exp (8*q)) 2,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [exp_le_exp.mpr (show 5*q ≤ 8*q by linarith [h.ge]),
    exp_le_exp.mpr (show q ≤ 8*q by linarith [h.ge]),h.poly,h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.k_pos (h : Large N q C) : 0 < doubling q :=
  Nat.ceil_pos.mpr (by linarith [h.ge])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.k_big (h : Large N q C) :
    64*exp (3000*q)^80 ≤ exp (doubling q) := by
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  unfold doubling
  linarith [Nat.le_ceil (300000*q),h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.k_small (h : Large N q C) : (doubling q:ℝ) ≤ 300001*q := by
  unfold doubling
  linarith [Nat.ceil_lt_add_one (by linarith [h.ge] : 0 ≤ 300000*q),h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.rank (h : Large N q C) :
    Cap (rankBound (doubling q)) (q/8) := by
  have hk : Cap (doubling q) (q/64) := by
    refine ⟨Nat.cast_nonneg _,h.k_small.trans ?_⟩
    have := h.q_cap
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  unfold rankBound
  push_cast
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.loss_small (h : Large N q C) :
    Additive.loss (doubling q) ≤ exp q := by
  have := h.rank
  unfold Additive.loss
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.side_bound (_h : Large N q C) :
    Cap (side q) (exp (3*q)+1) :=
  (Cap.unit _).ceil (exp_pos _).le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.side_cost (h : Large N q C) :
    (4*(side q:ℝ)+1)^rankBound (doubling q) ≤ exp (exp (4*q)) := by
  have h₁ : 4*(side q:ℝ)+1 ≤ exp (exp (7*q/2)) := by
    have hs := h.side_bound
    have hv : 1000 * exp (3*q) ≤ exp (7*q/2) := by
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith [h.size]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [Real.add_one_le_exp (3*q),h.ge]
  apply (pow_le_pow_left₀ (by positivity) h₁ _).trans
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have hh := h.rank
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.long (h : Large N q C) :
    8*density q * exp (Additive.loss (doubling q)) *
      (4*(side q:ℝ)+1)^rankBound (doubling q) < 1 := by
  have hb : 0 ≤ 8*density q * exp (Additive.loss (doubling q)) := by unfold density; positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.side_cost hb)
  unfold density
  rw [← Real.exp_zero]
  have ht : 10000*exp (4*q) < exp (5*q) := by
    convert exp_step h.size 4 using 1
    norm_num
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.loss_small,exp_le_exp.mpr (show q ≤ 4*q by linarith [h.ge]),
    Real.add_one_le_exp q,h.ge]

end Erdos89.Scale
end
end


/- Precision -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Range (q y : ℝ) := firstLevel q ≤ y ∧ y ≤ exp q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prec_pos (y : ℝ) : 1 ≤ precision y :=
  Nat.ceil_pos.mpr (exp_pos _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prec_low (y : ℝ) : exp (300*y) ≤ precision y := Nat.le_ceil _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem prec_high (hy : 1 ≤ y) : Cap (precision y) (301*y) :=
  ((Cap.unit _).ceil (show 0 ≤ 300*y by linarith)).mono (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.prec_size (h : Large N q C) (hy : Range q y) :
    4*precision y ≤ side q := by
  have hv := large_level h.size hy.1
  have hs := prec_high (show 1 ≤ y by linarith [h.ge])
  have h₁ : 4*(precision y:ℝ) ≤ exp (exp (3*q)) := by
    have h₂ := exp_step h.size 1
    have ht := exp_le_exp.mpr (show (1+1)*q ≤ 3*q by linarith [h.ge])
    rw [one_mul] at h₂
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [hy.2,Real.add_one_le_exp q,h.ge]
  exact_mod_cast (h₁.trans (Nat.le_ceil _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.prec_dispersion (h : Large N q C) (hy : Range q y) :
    361*exp (10*doubling q)*exp (3000*q)^16 ≤ exp (-120*y)^2 * precision y := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (prec_low y)
    (show 0 ≤ exp (-120*y)^2 by positivity))
  rw [← Real.exp_nat_mul (-120*y),← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [large_level h.size hy.1,h.k_small,h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.prec_parents (h : Large N q C) (hy : Range q y) :
    100352*exp (3000*q)^8 ≤ exp (-120*y)*middle q*density q := by
  have hh : 10000*exp (5*q) < exp (6*q) := by
    convert exp_step h.size 5 using 1
    norm_num
  have h₁ := exp_le_exp.mpr (show 6*q ≤ 8*q by linarith [h.ge])
  have h₂ := exp_le_exp.mpr (show q ≤ 5*q by linarith [h.ge])
  unfold middle density
  rw [← Real.exp_add,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.poly,h.ge,hy.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.prec_loss (h : Large N q C) (hy : Range q y) :
    50000*exp (-120*y) ≤ 1 ∧ 3200000*exp (-120*y)*C*L N ≤ exp (-100*y) := by
  have hc := h.const
  have hv := large_level h.size hy.1
  constructor
  · rw [← Real.exp_zero]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.ge]
  rw [h.log]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def baseError (P : Finset ℂ) (q C : ℝ) :=
  discarded P.card (distinctDistances P) C q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.slopes (h : Large P.card q C) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ s E, Extraction P a.val (density q) (baseError P q C) (exp (3000*q)) s E ∧
      ∀ y, Range q y → SlopeBound a E (middle q) (precision y) (exp (-100*y)) := by
  have h₁ : 0 < density q := exp_pos _
  have h₂ : density q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [exp_pos (5*q)])
  have ht : 1 ≤ exp (3000*q) := Real.one_le_exp_iff.mpr (by linarith [h.ge])
  have hs : 1 ≤ side q := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨s,E,he,hh⟩ := (h.start hC a).slopes (M:=side q) hC h.const.nonneg h.middle_ge
    h.pos h₁ h₂ h.density_pos ht h.grid_size (h.discard_small (h.distances hp))
    h.k_big h.k_pos hs h.long
  refine ⟨s,E,he,?_⟩
  intro y hy
  have hv := h.prec_loss hy
  exact (hh _ (prec_pos y) (h.prec_size hy) _ (exp_pos _) hv.1
    (h.prec_dispersion hy) (h.prec_parents hy)).mono Subset.rfl hv.2

end Erdos89.Scale
end
end


/- NormalizationCost -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.w_lower (h : Large N q C) : 1 < exp (-7*q) * N := by
  rw [h.card,← Real.exp_add,Real.one_lt_exp_iff]
  linarith [h.big,h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.w_upper (h : Large N q C) : exp (-7*q) ≤ 1/4 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),← exp_zero]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.gap (h : Large P.card q C) (hp : ratio P ≤ 1) :
    (distinctDistances P:ℝ) * gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*firstLevel q)) < exp (-7*q)^4 * P.card := by
  have hc := h.const
  have hd := h.distances hp
  have ht := large_level h.size (le_refl (firstLevel q))
  have hg : Cap (gapCost P.card C (middle q) (exp (-200*q))
      (exp (-100*firstLevel q))) (12*q) := by
    rw [gapCost,middle,Real.log_exp,h.log]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    simp only [max_def]
    split_ifs <;> linarith [h.size]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.round (h : Large N q C) (hy : Range q y) :
    4096*(precision y:ℝ) ≤ exp (400*y) := by
  have hv := large_level h.size hy.1
  have := prec_high (by linarith [h.ge] : 1 ≤ y)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.rad (h : Large N q C) (hy : Range q y) :
    1000*density q*exp (3000*q)^16 < exp (-y) := by
  unfold density
  have he : 10000*exp q < exp (2*q) := by
    convert exp_step h.size 1 using 1
    all_goals norm_num
  have hh := exp_le_exp.mpr (show 2*q ≤ 5*q by linarith [h.ge])
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge,h.poly,hy.2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.disk_cost (h : Large P.card q C) (hp : ratio P ≤ 1) (hy : Range q y) :
    (distinctDistances P:ℝ) * (64*C*Real.log (middle q) +
      (7744*exp (3000*q)^96/exp (-y))^4*exp (-100*y)) < P.card/16 := by
  have hc := h.const
  have hd := h.distances hp
  rw [middle,Real.log_exp,lt_div_iff₀ (by norm_num : (0:ℝ)<16)]
  conv_rhs => rw [h.card]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [h.size,large_level h.size hy.1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.loss_bound {s : ℝ} {E : Finset ℂ}
    (h : Large P.card q C) (hp : ratio P ≤ 1)
    (he : Extraction P z (density q) (baseError P q C) (exp (3000*q)) s E) :
    ((P \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ 3*P.card ≤ 4*E.card := by
  have hv := h.discard (h.distances hp)
  have hn : (0:ℝ) < P.card := Nat.cast_pos.mpr h.pos
  have hh := he.loss
  unfold baseError at hh
  constructor
  · apply le_of_mul_le_mul_right _ hn
    apply hh.trans
    conv_rhs => rw [h.card,← Real.exp_add,← Real.exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  apply small_loss he.sub hn hh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  conv_rhs => rw [h.card,← Real.exp_nat_mul]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

end Erdos89.Scale
end
end


/- Normalization -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

structure Normalized (a : Coordinate P) (q : ℝ) (S : Finset ℂ) : Prop where
  sub : S ⊆ P
  loss : ((P \ S).card:ℝ) ≤ exp (-6*q)*P.card
  bounded : ∀ x ∈ S, ‖a.val x‖ ≤ exp (400*firstLevel q)
  disk : ∀ y, Range q y → ∀ c : ℂ,
    ((S.filter fun x => exp (400*y)*‖a.val x-c‖ ≤ 1).card:ℝ) < exp (-y)*P.card
  slopes : ∀ y, Range q y → SlopeBound a S (middle q) (precision y) (exp (-100*y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.normalize (h : Large P.card q C) (hp : ratio P ≤ 1)
    (hC : SparseCount C) (a : Coordinate P) :
    ∃ b : Coordinate P, ∃ S, Normalized b q S ∧ b.slope = a.slope ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/r := by
  obtain ⟨s,E,he,hs⟩ := h.slopes hp hC a
  obtain ⟨hl,hl'⟩ := h.loss_bound hp he
  have hw : exp (-7*q) * P.card ≤ E.card := by
    have h₁ : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast hl'
    nlinarith [h.w_upper]
  have hr : Range q (firstLevel q) := ⟨le_rfl,h.first⟩
  obtain ⟨b,hb,hc,ht,r,hr',c,hb'⟩ := (hs _ hr).anchor (prec_pos _)
    hC h.const.nonneg h.middle_ge h.pos he.sub h.w_lower hw h.Hδ (exp_pos _)
    (exp_pos _).le (h.gap hp)
  let F := fun x => 4096*(precision (firstLevel q):ℝ) ≤ ‖b.val x‖
  let S := E.filter fun x => ¬ F x
  have hu : S ⊆ E := filter_subset _ _
  have hu' := hu.trans he.sub
  have hs' : ∀ y, Range q y → SlopeBound b E (middle q) (precision y) (exp (-100*y)) := by
    simpa only [SlopeBound,Close,hb] using hs
  refine ⟨b,S,⟨hu',?_,?_,?_,fun y hy => (hs' y hy).mono hu le_rfl⟩,hb,r,hr',c,hb'⟩
  · have heq : (P \ S).card = (P \ E).card + (E.filter F).card := by
      have h₁ := card_sdiff_add_card_eq_card he.sub
      have h₂ := card_sdiff_add_card_eq_card hu'
      have h₃ : (E.filter F).card + S.card = E.card := card_filter_add_card_filter_not _
      omega
    rw [heq,Nat.cast_add]
    apply (add_le_add hl ht.le).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  · intro x hx
    exact (le_of_not_ge (mem_filter.mp hx).2).trans (h.round hr)
  intro y hy x
  have ht' : 512*(precision y:ℝ) ≤ exp (400*y) := by linarith [h.round hy]
  exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hu)))
    (he.disk hb' hr' hc h.w_upper h.pos hl' hC h.const.nonneg h.middle_ge (hs' y hy)
      (prec_pos _) ht' (exp_pos _).le (h.disk_cost hp hy) (h.rad hy) (exp_pos _) x)

end Erdos89.Scale
end
end


/- Supply -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Supply (S : Finset ℂ) (G : Motion → Prop) (u v : ℝ) : Prop :=
  ∃ E : Finset Segment, (E.card:ℝ) ≤ u ∧
    ∀ R ⊆ comparisons (S.offDiag \ E) lengthOf,
      (∀ z ∈ R, ¬G (ofPair z)) → (R.card:ℝ) ≤ v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.mono (h : Supply S G u v) (hs : U ⊆ S)
    (hg : ∀ g, G g → G' g) (hu : u ≤ u') (hv : v ≤ v') :
    Supply U G' u' v' := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he.trans hu,?_⟩
  intro R hR hbad
  exact (hr R (hR.trans (comparisons_mono (sdiff_subset_sdiff (offDiag_mono hs)
    Subset.rfl) _)) (fun z hz t => hbad z hz (hg _ t))).trans hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.prune (h : Supply S G u v)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, G (ofPair z) ∧ ¬G' (ofPair z)) → (R.card:ℝ) ≤ v') :
    Supply S G' u (v+v') := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,?_⟩
  intro R hR hbad
  rw [← card_filter_add_card_filter_not (s:=R) (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  exact add_le_add (hr _ ((filter_subset _ _).trans hR) (fun _ hz => (mem_filter.mp hz).2))
    (ha _ ((filter_subset _ _).trans (hR.trans (comparisons_mono sdiff_subset _)))
      fun z hz => ⟨(mem_filter.mp hz).2,hbad z (mem_filter.mp hz).1⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.inter (h : Supply S G u v) (h' : Supply S G' u' v') :
    Supply S (fun g => G g ∧ G' g) (u+u') (v+v') := by
  obtain ⟨E,he,hr⟩ := h
  obtain ⟨F,hf,ht⟩ := h'
  refine ⟨E ∪ F,?_,?_⟩
  · exact (Nat.cast_le.mpr (card_union_le E F)).trans (by rw [Nat.cast_add];exact add_le_add he hf)
  intro R hR hbad
  rw [← card_filter_add_card_filter_not (s:=R) (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  apply add_le_add
  · exact hr _ ((filter_subset _ _).trans (hR.trans (comparisons_mono
      (sdiff_subset_sdiff Subset.rfl subset_union_left) _))) (fun _ hz => (mem_filter.mp hz).2)
  exact ht _ ((filter_subset _ _).trans (hR.trans (comparisons_mono
    (sdiff_subset_sdiff Subset.rfl subset_union_right) _))) fun z hz t =>
      hbad z (mem_filter.mp hz).1 ⟨(mem_filter.mp hz).2,t⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.both (h : Supply S G u v) :
    ∃ (E : Finset Segment) (F : Finset Comparison), (E.card:ℝ) ≤ 2*u ∧ (F.card:ℝ) ≤ 2*v ∧
      ∀ z ∈ comparisons (S.offDiag \ E) lengthOf, z ∉ F →
        G (ofPair z) ∧ G (ofPair (opposite z)) := by
  obtain ⟨E,he,hr⟩ := h
  let F := (comparisons (S.offDiag \ E) lengthOf).filter fun z => ¬G (ofPair z)
  have hf : (F.card:ℝ) ≤ v := hr _ (filter_subset _ _) fun _ hz => (mem_filter.mp hz).2
  refine ⟨E ∪ E.image Prod.swap,F ∪ F.image opposite,?_,?_,?_⟩
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    exact add_le_add he ((Nat.cast_le.mpr card_image_le).trans he)
  · apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,two_mul]
    exact add_le_add hf ((Nat.cast_le.mpr card_image_le).trans hf)
  intro z hz hn
  have hz' := comparisons_mono (sdiff_subset_sdiff Subset.rfl subset_union_left) lengthOf hz
  have ho : opposite z ∈ comparisons (S.offDiag \ E) lengthOf := by
    have hs := opposite_mem (comparisons_mono sdiff_subset _ hz')
    obtain ⟨_,h₂,he⟩ := mem_comparisons.mp hs
    refine mem_comparisons.mpr ⟨(mem_comparisons.mp hz').1,mem_sdiff.mpr ⟨h₂,?_⟩,he⟩
    intro h
    exact (mem_sdiff.mp (mem_comparisons.mp hz).2.1).2 (mem_union_right _
      (mem_image.mpr ⟨_,h,rfl⟩))
  constructor
  · by_contra ha
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hz',ha⟩))
  by_contra ha
  exact hn (mem_union_right _ (mem_image.mpr ⟨opposite z,mem_filter.mpr ⟨ho,ha⟩,rfl⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.test (h : Supply S G u v) (hs : S ⊆ P) {T : Finset Segment}
    (ht : T ⊆ S ×ˢ S)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ T ∧ z.2 ∈ T ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    (T.card:ℝ) ≤ P.card + u + Real.sqrt ((distinctDistances P:ℝ) * (v+v')) := by
  obtain ⟨E,he,hr⟩ := h
  let A := T ∩ (S.offDiag \ E)
  have hu : T ⊆ S.diag ∪ E ∪ A := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (ht hxy)
    by_cases hh : x = y
    · subst y;exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨hx,rfl⟩))
    by_cases hb : (x,y) ∈ E
    · exact mem_union_left _ (mem_union_right _ hb)
    exact mem_union_right _ (mem_inter.mpr ⟨hxy,mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hh⟩,hb⟩⟩)
  have hb := ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (card_union_le _ _) _)
  rw [diag_card] at hb
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at hh
  apply hh.trans
  apply add_le_add (add_le_add (Nat.cast_le.mpr (card_le_card hs)) he)
  apply Real.le_sqrt_of_sq_le
  have ht' : A ⊆ S.offDiag := inter_subset_right.trans sdiff_subset
  apply (poor_via_CS (ht'.trans (offDiag_mono hs))).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← card_filter_add_card_filter_not (s:=comparisons A lengthOf)
    (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  apply add_le_add
  · exact hr _ ((filter_subset _ _).trans (comparisons_mono inter_subset_right _))
      fun _ hz => (mem_filter.mp hz).2
  apply ha _ ((filter_subset _ _).trans (comparisons_mono ht' _))
  intro z hz
  obtain ⟨hz',hg⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz'
  exact ⟨(mem_inter.mp h₁).1,(mem_inter.mp h₂).1,hg⟩

end Erdos89.Scale
end
end


/- Regular -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.four (h : Large N q C) : 4 ≤ N := by
  have h₁ : (4:ℝ) ≤ N := by
    rw [h.card];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.ge,h.big]
  exact_mod_cast h₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.outside (h : Large P.card q C) (hC : SparseCount C) :
    Supply P (Middle P (middle q)) 0 (exp (10*q)*P.card^3) := by
  refine ⟨∅,by simp,?_⟩
  intro R hr hbad
  rw [sdiff_empty] at hr
  apply (hC.outside h.const.nonneg h.middle_ge hr hbad).trans
  rw [middle,Real.log_exp]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  have := h.num
  have := h.const
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.field_set (h : Large P.card q C) (hp : ratio P ≤ 1)
    (F : Finset (Subfield ℂ)) (hf : ∀ E ∈ F, Stable E ∧ ¬Over P E)
    (hs : Cap F.card (2*q)) : Supply P (fun g => ∀ E ∈ F, g.u ∉ E)
      (exp (-17*q)*P.card^2) (exp (23*q)*P.card^3) := by
  let t := ⌈exp (20*q)⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (exp_pos _)
  have ht' : Cap (t:ℝ) (20*q+1) := (Cap.unit _).ceil (by linarith [h.ge])
  have hn : Cap (P.card:ℝ) (Real.log P.card) := h.num
  obtain ⟨T,hT,h₁,h₂⟩ := simultaneously (by linarith [h.four] : 2 ≤ P.card) F hf ht
  refine ⟨P.offDiag \ T,?_,?_⟩
  · rw [card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)]
    apply (sub_le_iff_le_add'.mpr h₁).trans
    have hd := h.distances hp
    have hh : Cap (192 * (P.card:ℝ)^2 / t) (100+2*Real.log P.card-20*q) := by
      refine ⟨by positivity,(div_le_div_of_nonneg_left (by positivity)
        (exp_pos (20*q)) (Nat.le_ceil _)).trans ?_⟩
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith
    conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  intro R hr hbad
  rw [Finset.sdiff_sdiff_eq_self hT] at hr
  have ha := h₂ R (hr.trans (comparisons_mono hT _))
    (fun _ hz => (mem_comparisons.mp (hr hz)).2.1) (fun z hz => by
      have hb := hbad z hz
      push Not at hb
      exact hb)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hh
  apply hh.trans
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.separation (h : Large P.card q C) (hp : ratio P ≤ 1) (hC : SparseCount C)
    {K : Subfield ℂ} (ho : Over P K)
    (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    Supply P (fun g => Middle P (middle q) g ∧ separates A g.u)
      (exp (-17*q)*P.card^2) (exp (24*q)*P.card^3) := by
  have hc : Cap (conflicts A).card (2*q) := by
    refine ⟨by positivity,(Nat.cast_le.mpr (conflicts_card A)).trans ?_⟩
    rw [Nat.cast_pow];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);exact le_rfl
  have hf : ∀ E ∈ conflicts A, Stable E ∧ ¬Over P E := by
    intro E hE
    refine ⟨?_,he E hE⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hE
    exact stable_equalizer _ _
  have ht := (h.outside hC).inter (h.field_set hp (conflicts A) hf hc)
  rw [zero_add] at ht
  obtain ⟨E,hE,hR⟩ := ht
  refine ⟨E,hE,?_⟩
  intro R hr hb
  have hu : R ⊆ all P := hr.trans (comparisons_mono sdiff_subset _)
  apply (hR R hr ?_).trans
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def];split <;> linarith [h.size]
  intro z hz hh
  exact hb z hz ⟨hh.1,separates_of_avoids _ (multiplier_mem ho (hu hz)) (unit (hu hz)) hh.2⟩

end Erdos89.Scale
end
end


/- Coordinates -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {K : Subfield ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def into (K : Subfield ℂ) (x : ℂ) : K :=
  if h : x ∈ K then ⟨x,h⟩ else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem into_coe {x : ℂ} (h : x ∈ K) : (into K x : ℂ) = x := by
  simp [into,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def multiplier (σ : K →+* ℂ) (g : Motion) := σ (into K g.u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem multiplier_inj {A : Finset (K →+* ℂ)} {g : Motion}
    (h : separates A g.u) : Set.InjOn (fun σ : K →+* ℂ => multiplier σ g) ↑A := by
  obtain ⟨hg,hi⟩ := h
  simpa only [multiplier,into,dif_pos hg] using hi

structure Lift (P : Finset ℂ) (K : Subfield ℂ) where
  u : ℂ
  v : ℂ
  ne : u ≠ 0
  mem : ∀ x ∈ P, u*x+v ∈ K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lift_of_over (h : Over P K) : Nonempty (Lift P K) := by
  obtain ⟨u,v,hu,h⟩ := h
  exact ⟨u,v,hu,h⟩

namespace Lift

variable (f : Lift P K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def val (x : ℂ) := into K (f.u*x+f.v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem value {x : ℂ} (hx : x ∈ P) : (f.val x : ℂ) = f.u*x+f.v := into_coe (f.mem x hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem inj : Set.InjOn f.val ↑P := by
  intro x hx y hy he
  have hh := congrArg (fun t : K => (t:ℂ)) he
  rw [f.value hx,f.value hy] at hh
  exact mul_left_cancel₀ f.ne (add_right_cancel hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem relation {g : Motion} {x y : Segment} (hx : x ∈ matchesOf (P ×ˢ P) g)
    (hy : y ∈ matchesOf (P ×ˢ P) g) :
    f.val x.2 - f.val y.2 = into K g.u * (f.val x.1 - f.val y.1) := by
  obtain ⟨hx,eh⟩ := mem_matchesOf.mp hx
  obtain ⟨hy,eh'⟩ := mem_matchesOf.mp hy
  obtain ⟨hx,hx'⟩ := mem_product.mp hx
  obtain ⟨hy,hy'⟩ := mem_product.mp hy
  have ht : (f.val x.2 : ℂ) - f.val y.2 = g.u * ((f.val x.1 : ℂ) - f.val y.1) := by
    rw [f.value hx',f.value hy',f.value hx,f.value hy,← eh,← eh',act,act]
    ring
  by_cases he : x.1 = y.1
  · rw [he] at ht ⊢
    rw [sub_self,mul_zero] at ht ⊢
    exact Subtype.ext (sub_eq_zero.mp ht) |> sub_eq_zero.mpr
  have hd : (f.val x.1 : ℂ) - f.val y.1 ≠ 0 :=
    sub_ne_zero.mpr fun h => he (f.inj hx hy (Subtype.ext h))
  have hg : g.u ∈ K := by
    rw [← (div_eq_iff hd).mpr ht]
    exact K.div_mem (K.sub_mem (f.val _).property (f.val _).property)
      (K.sub_mem (f.val _).property (f.val _).property)
  apply Subtype.ext
  change (f.val x.2 : ℂ) - f.val y.2 = (into K g.u:ℂ) * ((f.val x.1 : ℂ) - f.val y.1)
  rw [into_coe hg,ht]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coordinate (σ : K →+* ℂ) : Coordinate P where
  val := fun x => σ (f.val x)
  inj := fun _ hx _ hy he => f.inj hx hy (σ.injective he)
  slope := multiplier σ
  rel := by
    intro g x hx y hy
    simpa only [map_sub,map_mul,multiplier] using congrArg σ (f.relation hx hy)

end Lift
end Erdos89.Scale
end
end


/- Band -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Band (q : ℝ) (c : ℂ) : Prop :=
  ‖c‖ ≤ exp (1000*firstLevel q) ∧ 1 ≤ ‖c‖ * exp (1000*firstLevel q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Band.ne {c : ℂ} (h : Band q c) : c ≠ 0 := by
  intro he
  have hh := h.2
  norm_num [he] at hh

variable {a : Coordinate P}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tinyEdges (a : Coordinate P) (q : ℝ) (S : Finset ℂ) :=
  (S ×ˢ S).filter fun t => exp (400*firstLevel q)*‖a.val t.2 - a.val t.1‖ ≤ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Normalized.tiny_bound (ha : Normalized a q S) (h : Large P.card q C) :
    ((Scale.tinyEdges a q S).card:ℝ) ≤ exp (-firstLevel q)*P.card^2 := by
  have hm : ∀ t ∈ Scale.tinyEdges a q S, t.1 ∈ P := by
    intro t ht
    exact ha.sub (mem_product.mp (mem_filter.mp ht).1).1
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=Scale.tinyEdges a q S) (t:=P) hm,
    Nat.cast_sum,sq,← mul_assoc, mul_comm _ (P.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  apply le_trans _ (ha.disk _ ⟨le_rfl,h.first⟩ (a.val x)).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hm
    rw [← he]
    exact mem_filter.mpr ⟨(mem_product.mp hm).2,hp'⟩
  intro p hp t ht he
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm) he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Normalized.band (ha : Normalized a q S) (h : Large P.card q C)
    {z : Comparison} (hz : z ∈ all S)
    (hl : z.1 ∉ tinyEdges a q S) (hr : z.2 ∉ tinyEdges a q S) :
    Band q (a.slope (ofPair z)) := by
  have hh := comparisons_mono (offDiag_mono ha.sub) lengthOf hz
  let v := fun t : Segment => ‖a.val t.2 - a.val t.1‖
  let B := exp (400*firstLevel q)
  have hp (t) (ht : t ∈ S.offDiag) (hn : t ∉ tinyEdges a q S) :
      1 ≤ B*v t ∧ v t ≤ B+B := by
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp ht
    refine ⟨le_of_not_gt fun hb => hn (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hb.le⟩),
      norm_sub_le_of_le (ha.bounded _ hy) (ha.bounded _ hx)⟩
  have ht : B*(B+B) ≤ exp (1000*firstLevel q) := by
    unfold B
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_self]
    linarith [h.ge,large_level h.size (le_refl (firstLevel q))]
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz
  obtain ⟨h₃,h₄⟩ := hp _ h₁ hl
  obtain ⟨h₅,h₆⟩ := hp _ h₂ hr
  have he : v z.2 = ‖a.slope (ofPair z)‖ * v z.1 := by
    simpa only [v,left,right,norm_mul] using congrArg norm
      (a.rel _ _ (right_mem hh) _ (left_mem hh))
  have hb : 0 ≤ B := (exp_pos _).le
  constructor
  · apply le_trans _ ht
    calc
      _ ≤ ‖a.slope (ofPair z)‖ * (B*v z.1) := le_mul_of_one_le_right (by positivity) h₃
      _ = B*v z.2 := by rw [he];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₆ hb
  apply h₅.trans
  rw [he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₄ hb).trans ht)
    (norm_nonneg _)

end Erdos89.Scale
end
end


/- CommonSet -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι]

structure Family (P : Finset ℂ) (q : ℝ) (a : ι → Coordinate P)
    (S : Finset ℂ) (G : Motion → Prop) : Prop where
  sub : S ⊆ P
  bounded : ∀ i, ∀ x ∈ S, ‖(a i).val x‖ ≤ exp (400*firstLevel q)
  disk : ∀ i, ∀ y, Range q y → ∀ c : ℂ,
    ((S.filter fun x => exp (400*y)*‖(a i).val x-c‖ ≤ 1).card:ℝ) < exp (-y)*P.card
  slopes : ∀ i, ∀ y, Range q y → SlopeBound (a i) S (middle q) (precision y) (exp (-100*y))
  mid : ∀ g, G g → Middle P (middle q) g
  sep : ∀ g, G g → Function.Injective (fun i => (a i).slope g)
  band : ∀ g, G g → ∀ i, Band q ((a i).slope g)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem union_real {α : Type*} [DecidableEq α] (B : ι → Finset α) {x : ℝ}
    (hb : ∀ i, ((B i).card:ℝ) ≤ x) :
    ((univ.biUnion B).card:ℝ) ≤ Fintype.card ι * x := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i _ => hb i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.common (h : Large P.card q C) {a : ι → Coordinate P}
    (hc : Cap (Fintype.card ι) q) {T : ι → Finset ℂ} (ha : ∀ i, Normalized (a i) q (T i)) :
    ∃ S ⊆ P, (∀ i, S ⊆ T i) ∧ ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S (fun g => ∀ i, Band q ((a i).slope g)) (exp (-17*q)*P.card^2) 0 := by
  let B := univ.biUnion (fun i => P \ T i)
  let S := P \ B
  let E := univ.biUnion fun i => tinyEdges (a i) q (T i)
  have ht (i) : S ⊆ T i := by
    intro x hx
    by_contra hh
    obtain ⟨hp,hb⟩ := mem_sdiff.mp hx
    exact hb (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hp,hh⟩⟩)
  refine ⟨S,sdiff_subset,ht,?_,E,?_,?_⟩
  · have hb : P \ S ⊆ B := by
      intro x hx
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hx
      exact by_contra fun he => hn (mem_sdiff.mpr ⟨hp,he⟩)
    apply (Nat.cast_le.mpr (card_le_card hb)).trans
    apply (union_real _ (fun i => (ha i).loss)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith
  · apply (union_real _ (fun i => (ha i).tiny_bound h)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.ge,large_level h.size (le_refl (firstLevel q))]
  intro R hr hh
  suffices R = ∅ by simp [this]
  apply eq_empty_of_forall_notMem
  intro z hz
  apply hh z hz
  intro i
  have hu := comparisons_mono (sdiff_subset.trans (offDiag_mono (ht i))) lengthOf (hr hz)
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (hr hz)
  exact (ha i).band h hu (fun he => (mem_sdiff.mp h₁).2
    (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)) (fun he => (mem_sdiff.mp h₂).2
    (mem_biUnion.mpr ⟨i,mem_univ _,he⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.family (h : Large P.card q C) (hp : ratio P ≤ 1) (hC : SparseCount C)
    {K : Subfield ℂ} (ho : Over P K) (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      (∀ i : A, (a i).slope = multiplier i.val) ∧ Family P q a S G ∧
      ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S G (exp (-16*q)*P.card^2) (exp (24*q)*P.card^3) := by
  obtain ⟨f⟩ := lift_of_over ho
  choose a T hb using fun i : A => h.normalize hp hC (f.coordinate i.val)
  have hs (i : A) : (a i).slope = multiplier i.val := (hb i).2.1
  have hw : Cap (Fintype.card A) q := by simpa using ha
  obtain ⟨S,hS,ht,hl,hb'⟩ := h.common hw (fun i => (hb i).1)
  let G₀ := fun g => Middle P (middle q) g ∧ separates A g.u
  have hg : Supply S G₀ _ _ := (h.separation hp hC ho A ha he).mono hS (fun _ hg => hg)
    le_rfl le_rfl
  let G := fun g => G₀ g ∧ ∀ i, Band q ((a i).slope g)
  refine ⟨a,S,G,hs,⟨hS,fun i _ hx => (hb i).1.bounded _ (ht i hx),?_,?_,
    fun _ hh => hh.1.1,?_,fun _ hh => hh.2⟩,hl,?_⟩
  · intro i y hy c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (ht i))))
      ((hb i).1.disk y hy c)
  · exact fun i y hy => ((hb i).1.slopes y hy).mono (ht i) le_rfl
  · intro g hh i j hij
    simp only [hs] at hij
    exact Subtype.ext (multiplier_inj hh.1.2 i.property j.property hij)
  apply (hg.inter hb').mono Subset.rfl (fun _ hh => hh) _ (by simp)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self];linarith [h.size]

end Erdos89.Scale
end
end


/- LinearRows -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def rows (I : Finset ι) : Submodule ℂ (ι → ℂ) :=
  { add_mem' := fun hx hy i hi => by simp [hx i hi,hy i hi]
    carrier := { f | ∀ i ∉ I, f i = 0 }
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ hx i hi => by simp [hx i hi] }

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_iff : f ∈ rows I ↔ ∀ i ∉ I, f i = 0 := Iff.rfl

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_mono {J : Finset ι} (h : I ⊆ J) : rows I ≤ rows J :=
  fun _ hf i hi => hf i (mt (@h i) hi)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_empty (hf : f ∈ rows ∅) : f = 0 :=
  funext fun i => hf i (notMem_empty _)

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_reduce (hf : f ∈ rows (insert i I)) (hi : f i = 0) : f ∈ rows I := by
  intro j hj
  by_cases h : j = i
  · exact h.symm ▸ hi
  exact hf j (by simp [h,hj])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def moved (a : ι → Coordinate P) (g : Motion) (f : ι → ℂ) : ι → ℂ :=
  fun i => f i * (a i).slope g

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_moved (hf : f ∈ rows I) : moved a g f ∈ rows I :=
  fun i hi => by simp [moved,hf i hi]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def residual (a : ι → Coordinate P) (g : Motion) (i : ι) (f : ι → ℂ) :=
  moved a g f - (a i).slope g • f

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem rows_residual (hf : f ∈ rows (insert i I)) : residual a g i f ∈ rows I := by
  apply rows_reduce ((rows _).sub_mem (rows_moved hf) ((rows _).smul_mem _ hf))
  simp [moved,mul_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def along (a : ι → Coordinate P) (f : ι → ℂ) (x : ℂ) : ℂ :=
  f ⬝ᵥ (fun i => (a i).val x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_add (x : ℂ) : along a (f+b) x = along a f x + along a b x := add_dotProduct ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_sub (x : ℂ) : along a (f-b) x = along a f x - along a b x := sub_dotProduct ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_smul (c x : ℂ) : along a (c • f) x = c * along a f x := smul_dotProduct ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_moved {t s : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    along a f t.2 - along a f s.2 = along a (moved a g f) t.1 - along a (moved a g f) s.1 := by
  simp only [along,← dotProduct_sub]
  simp only [dotProduct,Pi.sub_apply,moved]
  exact sum_congr rfl fun i _ => by rw [(a i).rel _ _ ht _ hs,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem along_residual {t s : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    along a (residual a g i f) t.1 - along a (residual a g i f) s.1 =
    (along a f t.2 - along a f s.2) - (a i).slope g * (along a f t.1 - along a f s.1) := by
  rw [along_moved ht hs,residual,along_sub,along_sub,along_smul,along_smul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def onPairs (a : ι → Coordinate P) (S : Finset ℂ) : (ι → ℂ) →ₗ[ℂ] (S × S → ℂ) where
  toFun f := fun t => along a f t.1 - along a f t.2
  map_add' := by
    intro f b
    ext1 t
    simp only [along_add,Pi.add_apply]
    abel
  map_smul' := by
    intro c f
    ext1 t
    simp only [along_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def osc (a : ι → Coordinate P) (S : Finset ℂ) (f : ι → ℂ) := ‖onPairs a S f‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_nonneg (a : ι → Coordinate P) (S : Finset ℂ) (f : ι → ℂ) :
    0 ≤ osc a S f := norm_nonneg _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_le (hu : 0 ≤ u) (h : ∀ x ∈ S, ∀ y ∈ S, ‖along a f x-along a f y‖ ≤ u) :
    osc a S f ≤ u :=
  (pi_norm_le_iff_of_nonneg hu).mpr (fun t => h _ t.1.property _ t.2.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem le_osc (a : ι → Coordinate P) (f : ι → ℂ) (hx : x ∈ S) (hy : y' ∈ S) :
    ‖along a f x-along a f y'‖ ≤ osc a S f :=
  norm_le_pi_norm (onPairs a S f) (⟨x,hx⟩,⟨y',hy⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_mono (h : U ⊆ S) : osc a U f ≤ osc a S f :=
  osc_le (osc_nonneg ..) (fun _ hx _ hy => le_osc a f (h hx) (h hy))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_smul (a : ι → Coordinate P) (S : Finset ℂ) (c : ℂ) (f : ι → ℂ) :
    osc a S (c • f) = ‖c‖ * osc a S f := by rw [osc,osc,map_smul,norm_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem osc_sub (a : ι → Coordinate P) (S : Finset ℂ) (f b : ι → ℂ) :
    osc a S (f-b) ≤ osc a S f + osc a S b := by simp only [osc,map_sub];exact norm_sub_le ..

end Erdos89.Scale
end
end


/- Narrowest -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def TopRow (I : Finset ι) (i : ι) (f : ι → ℂ) : Prop :=
  f ∈ rows (insert i I) ∧ f i = 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem narrowest (a : ι → Coordinate P) (S : Finset ℂ) (hi : i ∉ I) :
    ∃ f, TopRow I i f ∧ ∀ b ∈ rows (insert i I), ‖b i‖ * osc a S f ≤ osc a S b := by
  let t : ι → ℂ := Pi.single i (1:ℂ)
  have ht : TopRow I i t := by
    refine ⟨fun j hj => ?_,Pi.single_eq_same ..⟩
    exact Pi.single_eq_of_ne (show j ≠ i by intro h;rw [h] at hj;exact hj (mem_insert_self ..)) _
  let R := (rows I).map (onPairs a S)
  obtain ⟨x,hx,he⟩ := R.closed_of_finiteDimensional.exists_infDist_eq_dist
    ⟨0,R.zero_mem⟩ (onPairs a S t)
  obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hx
  have hu : rows I ≤ rows (insert i I) := rows_mono (subset_insert ..)
  refine ⟨t-r,⟨(rows _).sub_mem ht.1 (hu hr),by rw [Pi.sub_apply,ht.2,hr i hi,sub_zero]⟩,?_⟩
  intro b hb
  by_cases h : b i = 0
  · simpa only [h,norm_zero,zero_mul] using osc_nonneg a S b
  let c := (b i)⁻¹
  have hh : t-c • b ∈ rows I := by
    apply rows_reduce ((rows _).sub_mem ht.1 ((rows _).smul_mem _ hb))
    simp [ht.2,c,h]
  have hh' : onPairs a S (t-c • b) ∈ R := Submodule.mem_map.mpr ⟨_,hh,rfl⟩
  have hs := (le_of_eq he.symm).trans (Metric.infDist_le_dist_of_mem hh')
  rw [dist_eq_norm,dist_eq_norm,← map_sub,← map_sub,sub_sub_cancel] at hs
  change osc a S (t-r) ≤ osc a S (c • b) at hs
  rw [osc_smul,show c = (b i)⁻¹ by rfl,norm_inv] at hs
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr h)).mp hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem narrowest_large (a : ι → Coordinate P) (hi : i ∉ I) (hs : u ≤ S.card) :
    ∃ T ⊆ S, u ≤ T.card ∧ ∃ f, TopRow I i f ∧
      ∀ U ⊆ S, u ≤ U.card → ∀ b ∈ rows (insert i I), ‖b i‖ * osc a T f ≤ osc a U b := by
  choose f hf hm using fun T => narrowest a T hi
  let D := S.powerset.filter fun T => u ≤ T.card
  have hn : D.Nonempty := ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩⟩
  obtain ⟨T,hT,ht⟩ := exists_min_image D (fun T => osc a T (f T)) hn
  obtain ⟨hs,hu⟩ := mem_filter.mp hT
  refine ⟨T,mem_powerset.mp hs,hu,f T,hf _,?_⟩
  intro U hU hh b hb
  exact (mul_le_mul_of_nonneg_left (ht U (mem_filter.mpr ⟨mem_powerset.mpr hU,hh⟩))
    (norm_nonneg _)).trans (hm U b hb)

end Erdos89.Scale
end
end


/- RowBasis -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def samples (a : ι → Coordinate P) (w : ι → ι → ℂ) (x : ℂ) := fun j => along a (w j) x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Describes (a : ι → Coordinate P) (w : ι → ι → ℂ) (f c : ι → ℂ) : Prop :=
  ∀ x, along a f x = c ⬝ᵥ samples a w x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Faithful (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι) :=
  ∀ f ∈ rows I, osc a S f = 0 → f = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Faithful.mono (h : Faithful a S I) {J : Finset ι} (hj : J ⊆ I) :
    Faithful a S J := fun f hf => h f (rows_mono hj hf)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Action (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι)
    (G : Motion → Prop) (B : ℝ) :=
  ∀ g, G g → ∀ f ∈ rows I, ∀ i, osc a S (residual a g i f) ≤ B * osc a S f

structure Frame (a : ι → Coordinate P) (S : Finset ℂ) (I : Finset ι)
    (G : Motion → Prop) (B D : ℝ) (w : ι → ι → ℂ) : Prop where
  mem : ∀ j, w j ∈ rows I
  off : ∀ j ∉ I, w j = 0
  size : ∀ j, osc a S (w j) ≤ D^I.card
  expand : ∀ b ∈ rows I, ∃ c ∈ rows I, Describes a w b c ∧
    D * ‖c‖ ≤ 3^I.card * osc a S b
  near : ∀ g, G g → ∀ i, ∃ c ∈ rows I, Describes a w (residual a g i (w i)) c ∧
    D * ‖c‖ ≤ 3^I.card * B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Faithful.pivot (h : Faithful a S (insert i I)) (hi : i ∉ I) :
    ∃ f ∈ rows (insert i I), osc a S f = 1 ∧
      ∀ b ∈ rows (insert i I), ∃ c : ℂ, b - c • f ∈ rows I ∧ ‖c‖ ≤ osc a S b := by
  obtain ⟨t,ht,hm⟩ := narrowest a S hi
  have hp : 0 < osc a S t := by
    apply lt_of_le_of_ne (osc_nonneg ..)
    intro he
    have hh := ht.2
    simp [h t ht.1 he.symm] at hh
  let d := (osc a S t:ℂ)
  have hd : d ≠ 0 := by unfold d;exact_mod_cast hp.ne'
  have hd' : ‖d‖ = osc a S t := by simp [d,abs_of_pos hp]
  refine ⟨d⁻¹ • t,(rows _).smul_mem _ ht.1,?_,?_⟩
  · rw [osc_smul,norm_inv,hd',inv_mul_cancel₀ hp.ne']
  intro b hb
  refine ⟨b i*d,rows_reduce ((rows _).sub_mem hb
    ((rows _).smul_mem _ ((rows _).smul_mem _ ht.1))) ?_,?_⟩
  · simp [smul_smul,ht.2,hd]
  rw [norm_mul,hd']
  exact hm b hb

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def extendRows (w : ι → ι → ℂ) (f : ι → ℂ) (i : ι) (D : ℝ) (j : ι) : ι → ℂ :=
  (D:ℂ) • (if j = i then f else w j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem eval_extend (h : w i = 0) (x : ℂ) :
    samples a (extendRows w f i D) x = (D:ℂ) •
      (samples a w x + (Pi.single i (along a f x) : ι → ℂ)) := by
  ext1 j
  by_cases he : j = i
  · subst j
    simp [-Complex.coe_smul,samples,extendRows,along_smul,h,show along a 0 x = 0 from zero_dotProduct _]
  simp [-Complex.coe_smul,samples,extendRows,he,along_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem desc_extend {c : ι → ℂ} (h : Describes a w b c)
    (hw : w i = 0) (hc : c i = 0) (x : ℂ) :
    c ⬝ᵥ samples a (extendRows w f i D) x = D * along a b x := by
  rw [eval_extend hw,dotProduct_smul,dotProduct_add,dotProduct_single,hc,h]
  simp

end Erdos89.Scale
end
end


/- Triangular -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

omit [Fintype ι] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem residual_smul (a : ι → Coordinate P) (g : Motion) (i : ι)
    (c : ℂ) (f : ι → ℂ) :
    residual a g i (c • f) = c • residual a g i f := by
  ext1 j
  simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.extend (h : Frame a S I G B D w) (hi : i ∉ I) (hd : 1 ≤ D)
    (hb : 0 ≤ B) (ha : Action a S (insert i I) G B)
    (hf : f ∈ rows (insert i I)) (hs : osc a S f = 1)
    (ht : ∀ b ∈ rows (insert i I), ∃ c : ℂ, b - c • f ∈ rows I ∧ ‖c‖ ≤ osc a S b) :
    Frame a S (insert i I) G B D (extendRows w f i D) := by
  have hu : rows I ≤ rows (insert i I) := rows_mono (subset_insert ..)
  have hw := h.off i hi
  have hd' : 0 < D := by linarith
  have hD : ‖(D:ℂ)‖ = D := by simp [abs_of_pos hd']
  have h₀ : (D:ℂ) ≠ 0 := by exact_mod_cast hd'.ne'
  constructor
  · intro j
    apply (rows _).smul_mem
    split
    · exact hf
    exact hu (h.mem _)
  · intro j hj
    obtain ⟨hj,hh⟩ := not_or.mp (mt mem_insert.mpr hj)
    simp [extendRows,hj,h.off _ hh]
  · intro j
    rw [extendRows,osc_smul,hD,card_insert_of_notMem hi,pow_succ',mul_le_mul_iff_right₀ hd']
    split
    · exact hs.le.trans (one_le_pow₀ hd)
    exact h.size _
  · intro b hbb
    obtain ⟨c,hc,hc'⟩ := ht b hbb
    obtain ⟨l,hl,he,hl'⟩ := h.expand _ hc
    let v : ι → ℂ := Pi.single i c
    have hv : v ∈ rows (insert i I) := fun j hj =>
      Pi.single_eq_of_ne (show j ≠ i by intro e;rw [e] at hj;exact hj (mem_insert_self ..)) _
    refine ⟨(D:ℂ)⁻¹ • (l+v),(rows _).smul_mem _ ((rows _).add_mem (hu hl) hv),?_,?_⟩
    · intro x
      rw [smul_dotProduct,add_dotProduct,desc_extend he hw (hl i hi),along_sub,along_smul,
        smul_eq_mul]
      have hx : v ⬝ᵥ samples a (extendRows w f i D) x = c * (D * along a f x) := by
        rw [show v = Pi.single i c by rfl,single_dotProduct]
        simp [-Complex.coe_smul,samples,extendRows,along_smul]
      rw [hx]
      field_simp
      ring
    rw [norm_smul,norm_inv,hD,← mul_assoc,mul_inv_cancel₀ hd'.ne',one_mul,
      card_insert_of_notMem hi,pow_succ]
    have hv' : ‖v‖ = ‖c‖ := Pi.norm_single _
    have h₁ := (osc_sub a S b (c • f))
    rw [osc_smul,hs,mul_one] at h₁
    have h₂ := le_mul_of_one_le_left (norm_nonneg l) hd
    have h₃ := mul_le_mul_of_nonneg_left
      (h₁.trans (add_le_add le_rfl hc')) (by positivity : 0 ≤ (3:ℝ)^I.card)
    have h₄ := le_mul_of_one_le_left (osc_nonneg a S b)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=I.card))
    linarith only [norm_add_le l v,hv',h₂,h₃,h₄,hl',hc']
  intro g hg j
  have hh : ∃ c ∈ rows I,
      Describes a w (residual a g j (if j = i then f else w j)) c ∧
      D * ‖c‖ ≤ 3^I.card * B := by
    split
    next e =>
      subst j
      obtain ⟨c,hc,he,ht⟩ := h.expand _ (rows_residual (a:=a) (g:=g) hf)
      have h₁ := ha g hg f hf i
      rw [hs,mul_one] at h₁
      exact ⟨c,hc,he,ht.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))⟩
    exact h.near g hg j
  obtain ⟨c,hc,he,hc'⟩ := hh
  refine ⟨c,hu hc,?_,hc'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (card_le_card (subset_insert i I))) hb)⟩
  intro x
  rw [desc_extend he hw (hc i hi),extendRows,residual_smul,along_smul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem has_frame (h : Faithful a S I) (hd : 1 ≤ D) (hb : 0 ≤ B)
    (ha : Action a S I G B) : ∃ w, Frame a S I G B D w := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ => (rows _).zero_mem,fun _ _ => rfl,?_,?_,?_⟩
    · simp [osc]
    · intro b hh
      obtain rfl := rows_empty hh
      refine ⟨0,(rows _).zero_mem,?_,?_⟩
      · intro x; simp [along]
      simp [osc]
    intro g _ i
    refine ⟨0,(rows _).zero_mem,?_,?_⟩
    · intro x
      have hh : moved a g 0 = 0 := by ext;simp [moved]
      simp [residual,hh,along]
    simp [hb]
  | @insert i I hi ih =>
    obtain ⟨w,hw⟩ := ih (h.mono (subset_insert ..))
      (fun g hg _ h' => ha g hg _ (rows_mono (subset_insert ..) h'))
    obtain ⟨f,hf,hs,ht⟩ := h.pivot hi
    exact ⟨_,hw.extend hi hd hb ha hf hs ht⟩

end Erdos89.Scale
end
end


/- FrameAction -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f b : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion} {x y' : ℂ}

variable {w : ι → ι → ℂ} {D B : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def complexAxes (ι : Type*) [Fintype ι] : Axes (ι → ℂ) (ι × Bool) where
  coord i := AddMonoidHom.mk' (fun z => Axes.plane.coord i.2 (z i.1))
    (fun _ _ => map_add _ _ _)
  proj i z := (Axes.plane.proj i.2 (z i.1)).trans (norm_le_pi_norm z _)
  norm z r hr h := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*r)).mpr
    fun i => Axes.plane.norm _ _ hr (fun j => h (i,j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dot_norm (c t : ι → ℂ) : ‖c ⬝ᵥ t‖ ≤ Fintype.card ι * ‖c‖ * ‖t‖ := by
  rw [dotProduct,mul_assoc,← card_univ,← nsmul_eq_mul,← sum_const]
  apply (norm_sum_le ..).trans
  exact sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Coordinate.opp (a : Coordinate P) {t : Comparison} (ht : t ∈ all P) :
    a.slope (ofPair (opposite t)) = - a.slope (ofPair t) := by
  obtain ⟨h₁,h₂,hn⟩ := mem_offDiag.mp (mem_comparisons.mp ht).1
  have hne : a.val t.1.1 - a.val t.1.2 ≠ 0 :=
    sub_ne_zero.mpr (fun e => hn (a.inj h₁ h₂ e))
  apply mul_right_cancel₀ hne
  rw [neg_mul,← a.eq ht,neg_sub]
  exact (a.eq (opposite_mem ht)).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def transform (a : ι → Coordinate P) (g : Motion) (c : ι → ι → ℂ) :
    (ι → ℂ) →+ (ι → ℂ) :=
  AddMonoidHom.mk' (fun t j => (a j).slope g * t j + c j ⬝ᵥ t) (by
    intro x y
    ext1 j
    simp only [Pi.add_apply,dotProduct_add,mul_add]
    abel)

variable {R : ℝ} {c : ι → ι → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem transform_bounds (hr : 1 ≤ R)
    (hh : ∀ i, ‖(a i).slope g‖ ≤ R ∧ 1 ≤ ‖(a i).slope g‖ * R)
    (hc : ∀ i, Fintype.card ι * ‖c i‖ * (2*R) ≤ 1) (t : ι → ℂ) :
    ‖transform a g c t‖ ≤ 2*R*‖t‖ ∧ ‖t‖ ≤ 2*R*‖transform a g c t‖ := by
  have hr' : 0 < R := by linarith
  have he (i) : 2*R * ‖c i ⬝ᵥ t‖ ≤ ‖t‖ := by
    linarith only [mul_le_mul_of_nonneg_left (dot_norm (c i) t) (show 0 ≤ 2*R by positivity),
      mul_le_mul_of_nonneg_right (hc i) (norm_nonneg t)]
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have h₁ := mul_le_mul (hh i).1 (norm_le_pi_norm t i) (norm_nonneg _) hr'.le
    have h₂ := le_mul_of_one_le_left (norm_nonneg (c i ⬝ᵥ t)) (show 1 ≤ 2*R by linarith)
    linarith only [h₁,h₂,he i,le_mul_of_one_le_left (norm_nonneg t) hr]
  have h₁ : ‖t‖ ≤ R*‖transform a g c t‖ + ‖t‖/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have h₂ := le_mul_of_one_le_left (norm_nonneg (t i)) (hh i).2
    have h₃ : ‖(a i).slope g * t i‖ ≤ ‖transform a g c t‖ + ‖c i ⬝ᵥ t‖ := by
      apply le_trans _ (add_le_add (norm_le_pi_norm (transform a g c t) i) le_rfl)
      change _ ≤ ‖(a i).slope g * t i + c i ⬝ᵥ t‖ + _
      simpa using norm_sub_le ((a i).slope g * t i + c i ⬝ᵥ t) (c i ⬝ᵥ t)
    rw [norm_mul] at h₃
    linarith only [h₂,he i,mul_le_mul_of_nonneg_left h₃ hr'.le]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem transform_eq (he : ∀ i, Describes a w (residual a g i (w i)) (c i))
    {s t : Segment} (ht : t ∈ matchesOf (P ×ˢ P) g)
    (hs : s ∈ matchesOf (P ×ˢ P) g) :
    samples a w t.2 - samples a w s.2 =
      transform a g c (samples a w t.1 - samples a w s.1) := by
  ext1 i
  change along a (w i) t.2 - along a (w i) s.2 =
    (a i).slope g * (along a (w i) t.1 - along a (w i) s.1)
      + c i ⬝ᵥ (samples a w t.1 - samples a w s.1)
  rw [dotProduct_sub,← he i,← he i (s.1),along_residual ht hs]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.actions (h : Frame a S I G B D w) (hs : S ⊆ P)
    (hd : 0 < D) (hr : 1 ≤ R)
    (hh : ∀ g, G g → ∀ i, ‖(a i).slope g‖ ≤ R ∧ 1 ≤ ‖(a i).slope g‖ * R)
    (hk : Fintype.card ι * (3^I.card * B) * (2*R) ≤ D) :
    ∃ F : Motion → ((ι → ℂ) →+ (ι → ℂ)),
    ∀ t ∈ all S, G (ofPair t) →
      Axes.Acts S (samples a w) (samples a w) (ofPair t) (F (ofPair t)) (2*R) ∧
      Axes.Acts S (samples a w) (samples a w) (ofPair (opposite t)) (-(F (ofPair t))) (2*R) := by
  choose! m hm he hm' using h.near
  refine ⟨fun g => transform a g (m g),?_⟩
  intro t ht hg
  let g := ofPair t
  have hl (j) : Fintype.card ι * ‖m g j‖ * (2*R) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hd
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm' g hg j) (Nat.cast_nonneg (Fintype.card ι): (0:ℝ) ≤ _))
      (show 0 ≤ 2*R by linarith)
    linarith only [h₁,hk]
  have hb := transform_bounds hr (hh _ hg) hl
  have hu {x : Segment} {g : Motion} (hx : x ∈ matchesOf (S ×ˢ S) g) :
      x ∈ matchesOf (P ×ˢ P) g :=
    filter_subset_filter _ (product_subset_product hs hs) hx
  refine ⟨⟨by linarith,fun x => (hb x).1,fun x => (hb x).2,
    fun _ hx _ hy => transform_eq (he _ hg) (hu hx) (hu hy)⟩,by linarith,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact (hb x).1,
    fun x => by rw [AddMonoidHom.neg_apply,norm_neg];exact (hb x).2,?_⟩
  intro x hx y hy
  have ht' := comparisons_mono (offDiag_mono hs) _ ht
  ext1 i
  rw [AddMonoidHom.neg_apply,Pi.neg_apply]
  change along a (w i) x.2 - along a (w i) y.2 =
    -((a i).slope g * (along a (w i) x.1 - along a (w i) y.1)
      + m g i ⬝ᵥ (samples a w x.1 - samples a w y.1))
  have hneg : moved a (ofPair (opposite t)) (w i) = -moved a g (w i) := by
    ext1 j
    simp [moved,(a j).opp ht',g]
  rw [along_moved (hu hx) (hu hy),hneg,dotProduct_sub,← he _ hg i,← he _ hg i y.1,
    residual,along_sub,along_sub,along_smul,along_smul]
  simp only [along,neg_dotProduct]
  ring

end Erdos89.Scale
end
end


/- WitnessCells -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def neighborhood (Y : Finset ℂ) := d.U.filter fun x => d.X x ∈ Y.image d.X

omit [DecidableEq κ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem neighborhood_size (Y : Finset ℂ) :
    ((d.neighborhood Y).card:ℝ) = ∑ i ∈ Y.image d.X, d.sizeX i := by
  have hm : Set.MapsTo d.X ↑(d.neighborhood Y) ↑(Y.image d.X) :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : (d.neighborhood Y).filter (fun x => d.X x = i) = d.src i := by
    ext x
    simp only [src,neighborhood,mem_filter]
    exact ⟨fun ⟨h,h'⟩ => ⟨h.1,h'⟩,fun ⟨h,e⟩ => ⟨⟨h,e.symm ▸ hi⟩,e⟩⟩
  rw [he];rfl

variable {d} {Y : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem regular_hits (ht : 1 ≤ T) (hk : 0 < mass P g)
    (hv : d.Valence b g) (hy : Y ⊆ d.U) {R : Finset Segment} (hr : R ⊆ d.hits g)
    (hg : ∀ r ∈ R, r.1 ∈ Y ∧ d.Regular P T g (d.labels r)) :
    (R.card:ℝ) * P.card ≤ mass P g * T^3 * (b * (d.neighborhood Y).card) := by
  let A := R.image d.labels
  have ha : A ⊆ d.edges g := image_mono _ hr
  have hs : Y.image d.X ⊆ d.rows := image_mono _ hy
  have hm : ∀ c ∈ A, c.1 ∈ Y.image d.X := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem _ (hg _ hr).1
  have hl : ∑ c ∈ A, d.sizeX c.1 ≤ b * (d.neighborhood Y).card := by
    rw [neighborhood_size]
    apply sum_weight_le (f:=Prod.fst) hm _ _ (fun i hi => (d.sizeX_pos (hs hi)).le)
    exact fun i hi => (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ ha))).trans (hv.row i (hs hi))
  have h₀ : 0 ≤ T := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [card_eq_sum_card_fiberwise (s:=R) (t:=A) (f:=d.labels) (fun _ h => mem_image_of_mem _ h),
    Nat.cast_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro c hc
  have hh : ((R.filter fun r => d.labels r = c).card:ℝ) ≤ d.count g c := by
    unfold count pop
    rw [← hits_fiber]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hr))
  apply (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
  have he := ha hc
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  exact ((hg _ hr).2.compare hk ht he).2.2.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seen (ht : 1 ≤ T) (hk : 0 < mass P g) (hv : d.Valence b g)
    (hy : Y ⊆ d.U) {M : ℝ} (hm : 0 < M)
    (he : 2*M*(d.rejects P T g).card ≤ mass P g)
    {R : Finset Segment} (hr : R ⊆ d.hits g) (hr' : mass P g ≤ M*R.card)
    (hh : ∀ r ∈ R, r.1 ∈ Y) :
    (P.card:ℝ) ≤ 2*M*T^3*b*(d.neighborhood Y).card := by
  let A := R \ d.rejects P T g
  have h₁ : mass P g ≤ 2*M*A.card := by
    have h₂ : (R.card:ℝ) ≤ A.card + ((d.rejects P T g).card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=R) (t:=d.rejects P T g))
    linarith [mul_le_mul_of_nonneg_left h₂ hm.le]
  have hu : A ⊆ R := sdiff_subset
  have h₃ := regular_hits ht hk hv hy (hu.trans hr) (fun r h =>
    ⟨hh _ (hu h),by
      by_contra hn
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hr (hu h),hn⟩)⟩)
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg P.card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left h₃ hm.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reject_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hg : ∀ g ∈ G, ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g) :
    ∑ g ∈ G, ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      96 * b * C * L P.card * P.card^3 := by
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2.1
    exact rejects_le ht hb hn hd hk (hg g h).2.2.1 (hg g h).2.2.2
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have hb' : 0 ≤ b := by linarith
  have hu := fun g hg' => (hg g hg').1
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2.1)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith

end Cells
end Erdos89
end
end


/- Pruning -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

structure Regime (P : Finset ℂ) (q C : ℝ) : Prop extends Large P.card q C where
  ratio_le : ratio P ≤ 1
  incidences : SparseCount C

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def factor (q : ℝ) := exp (300*q)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Visible (P S : Finset ℂ) (q : ℝ) (g : Motion) :=
  mass P g ≤ factor q * mass S g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Regime.rare (h : Regime P q C) (hr : R ⊆ all P)
    (hh : ∀ z ∈ R, right z ∈ S ×ˢ S ∧ ¬Visible P S q (ofPair z)) :
    (R.card:ℝ) ≤ (P.card:ℝ)^3 := by
  have hx := image_scale hr
  have hb := h.incidences.second h.const.nonneg (fun g hg => (hx g hg).1)
    (fun g hg => (hx g hg).2)
  have hf : 0 < factor q := exp_pos _
  have he := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1) (fun _ hz => (hh _ hz).1)
  simp_rw [pop_full] at he
  apply le_of_mul_le_mul_left _ hf
  apply (mul_le_mul_of_nonneg_left he hf.le).trans
  rw [mul_sum]
  apply le_trans _ (hb.trans ?_)
  · apply sum_le_sum
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    rw [sq,mul_left_comm]
    have hj : factor q * mass S (ofPair z) ≤ mass P (ofPair z) :=
      le_of_not_ge (hh _ hz).2
    exact mul_le_mul_of_nonneg_left hj (by unfold mass; positivity)
  rw [mul_right_comm,h.log]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold factor
  have hc := h.const
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.visible (h : Supply S G u v) (hr : Regime P q C) (hs : S ⊆ P) :
    Supply S (fun g => G g ∧ Visible P S q g) u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  apply hr.rare (hR.trans (comparisons_mono (offDiag_mono hs) _))
  exact fun z hz => ⟨(mem_matchesOf.mp (right_mem (hR hz))).1,
    fun t => (hh z hz).2 ⟨(hh z hz).1,t⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.screen {α β : Type*} [DecidableEq α] [DecidableEq β]
    {d : Cells α β} (h : Supply S G u v) (hr : Regime P q C)
    (hs : S ⊆ d.U) (hd : d.U ⊆ P) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hm : 0 < M) (he : 2*M*(96*b*C*L P.card) ≤ T)
    (hrd : ∀ z ∈ all S, G (ofPair z) → d.Ready P b T (ofPair z)) :
    Supply S (fun g => G g ∧ 2*M*(d.rejects P T g).card ≤ mass P g)
       u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  have hR' := hR.trans (comparisons_mono (offDiag_mono (hs.trans hd)) _)
  have hg (g) (hg : g ∈ R.image ofPair) : ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g := by
    have he := image_scale hR' g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨he.1,he.2,hrd _ (hR hz) (hh z hz).1⟩
  have h₁ := Cells.reject_cost hr.incidences hr.const.nonneg ht hb hr.pos hd hg
  have ht' : 0 < T := by linarith
  apply (count_motions hR').trans
  apply le_of_mul_le_mul_right _ ht'
  rw [sum_mul]
  apply le_trans (b := 2*M*(∑ g ∈ R.image ofPair,
    ((d.rejects P T g).card:ℝ)*mass P g*T))
  · rw [mul_sum]
    apply sum_le_sum
    intro g hg'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg'
    have hh' : mass P (ofPair z) ≤ 2*M*(d.rejects P T (ofPair z)).card :=
      le_of_not_ge (fun h => (hh z hz).2 ⟨(hh z hz).1,h⟩)
    rw [sq,← mul_assoc,← mul_assoc]
    gcongr
    · unfold mass; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
    mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (P.card:ℝ)^3 by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Occurs (S : Finset ℂ) (g : Motion) := ∃ z ∈ all S, ofPair z = g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.occurs (h : Supply S G u v) :
    Supply S (fun g => G g ∧ Occurs S g) u v := by
  obtain ⟨E,he,hr⟩ := h
  refine ⟨E,he,?_⟩
  intro R hR hb
  exact hr R hR fun z hz hg => hb z hz
    ⟨hg,z,comparisons_mono sdiff_subset _ (hR hz),rfl⟩

end Erdos89.Scale
end
end


/- RegularGrid -/
section
noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}

variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

variable {R : Finset Comparison} {g : Motion} {T M b : ℝ}

open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β} {E : Finset ℂ} {X : ℂ → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def regularSet (S : Finset ℂ) (G : Motion → Prop) :=
  (all S).filter fun z => G (ofPair z) ∧ G (ofPair (opposite z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.cover (h : Supply d.U G u v)
    (he : d.Qualified P b T (regularSet d.U G)) :
    ∃ A : Finset Segment, (A.card:ℝ) ≤ 2*u ∧ d.Cover P b T A 1 (2*v) := by
  obtain ⟨A,F,ha,hf,hr⟩ := h.both
  refine ⟨A,ha,⟨{d.Y},fun _ => regularSet d.U G,F,by simp,hf,?_,?_⟩⟩
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact he
  intro z hz
  by_cases ht : z ∈ F
  · exact mem_union_left _ ht
  exact mem_union_right _ (mem_biUnion.mpr
    ⟨d.Y,mem_singleton_self _,mem_filter.mpr ⟨comparisons_mono sdiff_subset _ hz,hr z hz ht⟩⟩)

structure Uniform (P S : Finset ℂ) (X : ℂ → α) (T : ℝ) : Prop where
  flat : ∀ i ∈ S.image X, ((S.image X).card:ℝ) * (S.filter fun x => X x = i).card
    ≤ T^16 * P.card
  growth : (((S.image X)-(S.image X)).card:ℝ) ≤ 64*T^80 * (S.image X).card

omit [DecidableEq β] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem uniform_of_retain (hd : d.U ⊆ P) (hu : P.card ≤ 2*d.U.card)
    (hp : 0 < P.card) (hn : P.card ≤ 4*(d.retain P T).card) :
    Uniform P (d.retain P T) d.X T := by
  refine ⟨?_,Cells.small_doubling hd hu hp hn⟩
  intro i hi
  rw [d.retain_fiber _ _ _ hi]
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact Cells.retained_upper hd hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Covers (P S : Finset ℂ) (X : ℂ → α) (q T : ℝ) (g : Motion) :=
  ∀ Y ⊆ S, mass P g ≤ factor q * pop (Y ×ˢ S) g →
    ((S.image X).card:ℝ) ≤ T^22 * (Y.image X).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem covers_of_retain (ht : 2 ≤ T) (hb : b ≤ T) (hm : factor q ≤ T)
    (hd : d.U ⊆ P) (hn : 0 < P.card)
    (hg : 0 < mass P g) (hv : d.Valence b g)
    (he : 2*factor q*(d.rejects P T g).card ≤ mass P g) :
    Covers P (d.retain P T) d.X q T g := by
  intro Y hy hmass
  have ht' : 0 < T := by linarith
  have hl := d.retain_sub P T
  have hs := Cells.seen (by linarith : 1 ≤ T) hg hv (hy.trans hl)
    (show 0 < factor q from exp_pos _) he
    (filter_subset_filter _ (product_subset_product (hy.trans hl) hl)) hmass
    (fun _ hr => (mem_product.mp (mem_matchesOf.mp hr).1).1)
  have hu : d.width P T * (d.neighborhood Y).card ≤ (Y.image d.X).card * (T^16*P.card) := by
    rw [Cells.neighborhood_size,mul_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact Cells.retained_upper hd (hy hx)
  have ha : (P.card:ℝ) ≤ T^6 * (d.neighborhood Y).card := by
    apply hs.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 2*factor q*T^3*T := mul_le_mul_of_nonneg_left hb (by unfold factor; positivity)
      _ ≤ T*T*T^3*T := by gcongr; unfold factor; positivity
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  change d.width P T * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left ha (d.width_nonneg P T),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ T^6 by positivity)]

end Erdos89.Scale
end
end
