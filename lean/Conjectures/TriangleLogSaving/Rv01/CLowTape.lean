import Conjectures.TriangleLogSaving.Rv01.CLowAbel
import Conjectures.TriangleLogSaving.Rv01.CLowCut

noncomputable section
namespace TriangleRv01.Low
open Finset Real MeasureTheory
open scoped Classical

lemma prefix_account {ι : Type} [Fintype ι] [DecidableEq ι] {T m N : ℕ}
    {n : Digits ι T → ℕ} {c : Digits ι T → ℂ} {A : ℝ} {x : ι → ℝ}
    (hm : 0 < m) (hA : 0 ≤ A) (ha : account powers c n N m x ≤ A^(m*2))
    (hs : ∀ i, c i ≠ 0 → n i + 1 < 2^N) :
    Prefix n (fun i => c i * wave (powers i) x) ((N:ℝ)*A) := by
  intro t
  let v := min t (2^N-1)
  have hv : v < 2^N := by
    have hh : (0:ℕ) < 2^N := by positivity
    unfold v; omega
  refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (below_account hm hA ha v hv)
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  have hh := hs i hi
  have he : n i < v ↔ n i < t := by unfold v;omega
  simp only [he]

variable {c : Case}

def bare (c : Case) (l : Small c) : ℝ :=
  if l.val=c.p then 3/5 else (Real.sqrt l.val)⁻¹

structure Tape (c : Case) where
  a : Index c → ℂ
  le : ∀ i, ‖a i‖ ≤ weights (bare c) i

lemma weights_radii (i : Index c) :
    weights (radii c) i =
      Real.exp (delta c * Real.log (Many.part i)) * weights (bare c) i := by
  rw [Many.part_log_sum,Finset.mul_sum,Real.exp_sum,weights,weights,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  rw [mul_left_comm (delta c), Real.exp_nat_mul,← mul_pow,mul_comm]
  rfl

namespace Tape
variable (u : Tape c)

def marked (i : Index c) := if c.keep (Many.part i) then u.a i else 0
def dropped (i : Index c) := if c.keep (Many.part i) then 0 else u.a i
def boosted (i : Index c) := (stretch c:ℂ) * u.dropped i

def price (m : ℕ) (x : Small c → ℝ) :=
  account powers u.marked Many.part (depth c) m x +
    account powers u.boosted Many.part (outer c) m x

def Good (d : Room c) (x : Small c → ℝ) : Prop :=
  Prefix Many.part (fun i => u.marked i * wave (powers i) x) (d.b.w 6) ∧
  Prefix Many.part (fun i => u.dropped i * wave (powers i) x)
    (d.b.w (-9000000000000000000))

lemma price_ct (m : ℕ) : Continuous (u.price m) :=
  (account_ct ..).add (account_ct ..)

lemma price_nn (m : ℕ) (x : Small c → ℝ) : 0 ≤ u.price m x :=
  le_add_of_le_of_nonneg (account_nn ..) (account_nn ..)

variable (d : Room c)
include d

lemma marked_le (i : Index c) : ‖u.marked i‖ ≤ weights (radii c) i := by
  rw [weights_radii]
  have hv := u.le i
  have hw := (norm_nonneg _).trans hv
  have h1 := Real.one_le_exp (mul_nonneg d.delta_pos.le (Many.part_log i))
  refine le_trans ?_ (le_mul_of_one_le_left hw h1)
  unfold marked
  split
  · exact hv
  · simpa using hw

lemma boosted_le (i : Index c) : ‖u.boosted i‖ ≤ weights (radii c) i := by
  rw [weights_radii,boosted,norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ stretch c from (exp_pos _).le)]
  have hv := u.le i
  have hw := (norm_nonneg _).trans hv
  unfold dropped
  split
  · rw [norm_zero,mul_zero]
    exact mul_nonneg (exp_pos _).le hw
  rename_i h
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (d.missed (Many.smooth_part _) h) d.delta_pos.le)) hv (norm_nonneg _) (exp_pos _).le

lemma price_le {m : ℕ} (ha : cost m ≤ Real.log d.b.x) (hm : 0 < m) :
    (∫ x, u.price m x ∂Osc.cube (Small c)) ≤ d.b.w 2321280000000003 := by
  unfold price
  rw [integral_add (Osc.cube_int (account_ct ..)) (Osc.cube_int (account_ct ..))]
  refine (add_le_add (d.account_le ha hm (u.marked_le d) _) (d.account_le ha hm
      (u.boosted_le d) _)).trans ?_
  rw [← d.b.w1]
  exact d.b.add_le
    (d.b.mul_le d.depth_hi le_rfl (d.b.nn _) (k:=6) le_rfl)
    (d.b.mul_le d.outer_hi le_rfl (d.b.nn _) (k:=2321280000000002) le_rfl)
    (by decide) le_rfl

omit d in
lemma lower_factor {b : Osc.Base} {u v t : ℝ} {i j k : ℤ} (hv : 0 ≤ v)
    (hu : b.w i ≤ u) (ht : u*v ≤ t) (he : t ≤ b.w j) (hs : j ≤ i+k) : v ≤ b.w k := by
  apply (mul_le_mul_iff_right₀ (b.p i)).mp
  rw [b.prod]
  exact (mul_le_mul_of_nonneg_right hu hv).trans (ht.trans (he.trans (b.le hs)))

omit d in
lemma restored {ι : Type} [Fintype ι] [DecidableEq ι] {T m N : ℕ}
    {n : Digits ι T → ℕ} {c : Digits ι T → ℂ} {A : ℝ} {x : ι → ℝ}
    {b : Osc.Base} {u : ℝ} {i j k : ℤ}
    (hm : 0 < m) (hA : 0 ≤ A)
    (ha : account powers (fun a => (u:ℂ)*c a) n N m x ≤ A^(m*2))
    (hs : ∀ a, n a + 1 < 2^N)
    (hu : b.w i ≤ u) (he : (N:ℝ)*A ≤ b.w j) (hk : j ≤ i+k) :
    Prefix n (fun a => c a * wave (powers a) x) (b.w k) := by
  intro t
  have hb := prefix_account hm hA ha (fun a _ => hs a) t
  have hp : 0 ≤ u := le_trans (b.nn _) hu
  simp only [mul_assoc,← mul_ite_zero _ (u:ℂ) _,← Finset.mul_sum,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg hp] at hb
  exact lower_factor (norm_nonneg _) hu hb he hk

lemma good {m : ℕ} (hm : 0 < m) {x : Small c → ℝ} (hx : u.price m x ≤ d.b.x^(m*2)) :
    u.Good d x := by
  constructor
  · have ha := (le_add_of_nonneg_right (account_nn powers u.boosted Many.part (outer c) m x)).trans hx
    have hs : ∀ i, u.marked i ≠ 0 → Many.part i + 1 < 2 ^ depth c := by
      intro i hi
      apply d.part_short
      by_contra hh
      exact hi (ite_eq_right hh)
    intro t
    refine (prefix_account hm d.b.pos.le ha hs t).trans ?_
    rw [← d.b.w1]
    exact d.b.mul_le d.depth_hi le_rfl (d.b.nn _) le_rfl
  have ha := (le_add_of_nonneg_left (account_nn powers u.marked Many.part (depth c) m x)).trans hx
  refine restored (j:=2321280000000002) (c:=u.dropped) (N:=outer c)
    (n:=Many.part) (x:=x) hm d.b.pos.le ha d.part_long d.stretch_lo ?_ (by decide)
  rw [← d.b.w1]
  exact d.b.mul_le d.outer_hi le_rfl (d.b.nn _) (by decide)

end Tape
end TriangleRv01.Low
