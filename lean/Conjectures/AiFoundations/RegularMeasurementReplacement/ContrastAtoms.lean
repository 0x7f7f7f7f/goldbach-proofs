import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastTensor
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
把三点符号分布提升为整数直线上的双侧几何分布。
这些整数仅用于比较不同解码器，实际误差的幅度不作概率假设。
-/
noncomputable section
namespace ContrastAtoms

open Finset Real ContrastSigns ContrastTensor
open scoped Classical

def tag (x : ℤ) : Label :=
  if 0 < x then some true else if x < 0 then some false else none

def cost (a b x : ℝ) := if 0 ≤ x then a*x else -b*x

def price (p b : ℝ) := -Real.log (p / (1-b))

def atom (p b : ℝ) (t : ℤ) :=
  (1-p-b) * exp (-cost (price p b) (price b p) t)

variable {p b : ℝ}

theorem positive (hp : 0 < p) (hg : 0 < 1-p-b) : 0 < price p b :=
  neg_pos.mpr (Real.log_neg (div_pos hp (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith)))

theorem atom_pos (hg : 0 < 1-p-b) (t : ℤ) : 0 < atom p b t :=
  mul_pos hg (exp_pos _)

private theorem tail (hp : 0 < p) (hg : 0 < 1-p-b) :
    HasSum (fun n : ℕ => (1-p-b)*exp (-(price p b*((n : ℝ)+1)))) p := by
  have hd : 0 < 1-b := by linarith
  let q := p/(1-b)
  have hq : 0 < q := div_pos hp hd
  have h1 : q < 1 := (div_lt_one hd).mpr (by linarith)
  have h := (hasSum_geometric_of_lt_one hq.le h1).mul_left ((1-p-b)*q)
  have e : (1-p-b)*q*(1-q)⁻¹ = p := by
    rw [← div_eq_mul_inv, div_eq_iff (sub_pos.mpr h1).ne']
    unfold q
    field_simp
    ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [show -(price p b*((n : ℝ)+1)) = Real.log q+(n : ℝ)*Real.log q by
    unfold price q; ring, exp_add, exp_nat_mul, exp_log hq, mul_assoc]

private theorem up (hp : 0 < p) (hg : 0 < 1-p-b) :
    HasSum (fun n : ℕ => atom p b (↑n+1)) p := by
  refine (tail hp hg).congr_fun fun n => ?_
  simp [atom, cost, show (0 : ℝ) ≤ n+1 by positivity]

private theorem down (hb : 0 < b) (hg : 0 < 1-p-b) :
    HasSum (fun n : ℕ => atom p b (-(↑n+1))) b := by
  refine (tail hb (show 0 < 1-b-p by linarith)).congr_fun fun n => ?_
  simp only [atom, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast, cost]
  rw [ite_eq_right (show ¬(0 : ℝ) ≤ -((n : ℝ)+1) from not_le.mpr (neg_lt_zero.mpr (by positivity))),
    neg_mul_neg, show 1-p-b = 1-b-p by ring]

/-- 忽略幅度后，三个标签逐一还原成指定的质量。 -/
theorem marginal (hp : 0 < p) (hb : 0 < b) (hg : 0 < 1-p-b) (s : Label) :
    HasSum (fun t => if tag t = s then atom p b t else 0) (law p b s) := by
  let f (t : ℤ) := if tag t = s then atom p b t else 0
  have pos : HasSum (fun n : ℕ => f ↑n) ((if some true = s then p else 0) + f 0) := by
    have h : HasSum (fun n : ℕ => f ↑(n+1)) (if some true = s then p else 0) := by
      by_cases e : some true = s
      · rw [ite_eq_left e]
        refine (up hp hg).congr_fun fun n => ?_
        simp [f, tag, e]
      simpa only [f, tag, Nat.cast_add, Nat.cast_one, show ∀ n : ℕ, (0 : ℤ) < n+1 by
        intro n; omega, ite_true, ite_eq_right e] using (hasSum_zero (β := ℕ) (α := ℝ))
    simpa only [sum_range_one, Nat.cast_zero] using
      (hasSum_nat_add_iff (f := fun n : ℕ => f ↑n) 1).mp h
  have neg : HasSum (fun n : ℕ => f (-(↑n+1))) (if some false = s then b else 0) := by
    have he (n : ℕ) : tag (-(↑n+1)) = some false := by
      unfold tag
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    by_cases e : some false = s
    · rw [ite_eq_left e]
      refine (down hb hg).congr_fun fun n => ?_
      simp only [f, he, ite_eq_left e]
    rw [ite_eq_right e]
    refine hasSum_zero.congr_fun fun n => ?_
    simp only [f, he, ite_eq_right e]
  have mid : f 0 = if none = s then 1-p-b else 0 := by simp [f, tag, atom, cost]
  have eq : (if some true = s then p else 0) + f 0 +
      (if some false = s then b else 0) = law p b s := by
    rw [mid]
    clear neg pos mid f
    rcases s with _ | (_ | _) <;> simp [law]
  rw [← eq]
  refine (pos.int_rec neg).congr_fun ?_
  intro x
  cases x <;> rfl

variable {n : ℕ}

/-- 有限多个可数空间的独立乘积。 -/
theorem product {A : Type} (w : Fin n → A → ℝ) (u : Fin n → ℝ)
    (hw : ∀ i t, 0 ≤ w i t) (hs : ∀ i, HasSum (w i) (u i)) :
    HasSum (fun x : Fin n → A => ∏ i, w i (x i)) (∏ i, u i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    let v (x : Fin n → A) := ∏ i : Fin n, w i.succ (x i)
    have h : HasSum v (∏ i : Fin n, u i.succ) :=
      ih (fun i => w i.succ) (fun i => u i.succ) (fun i t => hw _ _) (fun i => hs _)
    have h1 : Summable (fun a => ‖w 0 a‖) := by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hw _ _)]
      exact (hs 0).summable
    have h2 : Summable (fun x => ‖v x‖) := by
      have hv (x) : 0 ≤ v x := prod_nonneg fun _ _ => hw _ _
      simp only [Real.norm_eq_abs, abs_of_nonneg (hv _)]
      exact h.summable
    rw [← (Fin.consEquiv fun _ : Fin (n+1) => A).hasSum_iff, Fin.prod_univ_succ]
    refine ((hs 0).mul h (summable_mul_of_summable_norm h1 h2)).congr_fun ?_
    rintro ⟨a,x⟩
    change (∏ i, w i (put a x i)) = _
    rw [Fin.prod_univ_succ]
    simp only [put, Fin.cons_zero, Fin.cons_succ, v]

def mass (p b : Fin n → ℝ) (x : Fin n → ℤ) := ∏ i, atom (p i) (b i) (x i)

def chance (p b : Fin n → ℝ) (ok : (Fin n → Label) → Prop) :=
  score (fun i => law (p i) (b i)) ok

variable {P B : Fin n → ℝ}

theorem mass_pos (hg : ∀ i, 0 < 1-P i-B i) (x : Fin n → ℤ) : 0 < mass P B x :=
  prod_pos fun i _ => atom_pos (hg i) _

theorem single (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i)
    (z : Fin n → Label) :
    HasSum (fun x => if tag ∘ x = z then mass P B x else 0) (∏ i, law (P i) (B i) (z i)) := by
  refine (product (fun i t => if tag t = z i then atom (P i) (B i) t else 0)
    (fun i => law (P i) (B i) (z i)) (fun i _ => ite_nonneg (atom_pos (hg i) _).le le_rfl)
    (fun i => marginal (hp i) (hb i) (hg i) _)).congr_fun ?_
  intro x
  by_cases he : tag ∘ x = z
  · rw [ite_eq_left he]
    exact prod_congr rfl fun i _ => (ite_eq_left (congrFun he i : tag (x i) = z i)).symm
  rw [ite_eq_right he]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  exact (prod_eq_zero (mem_univ i) (ite_eq_right (show tag (x i) ≠ z i from hi))).symm

/-- 任意标签族的质量恰为它的整数提升之和。 -/
theorem lift (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i)
    (ok : (Fin n → Label) → Prop) :
    HasSum (fun x : {x : Fin n → ℤ // ok (tag ∘ x)} => mass P B x.val) (chance P B ok) := by
  let s : Set (Fin n → ℤ) := {x | ok (tag ∘ x)}
  change HasSum (mass P B ∘ (Subtype.val : s → _)) _
  rw [hasSum_subtype_iff_indicator]
  unfold chance score
  rw [← sum_filter]
  refine (hasSum_sum (f := fun z x => if tag ∘ x = z then mass P B x else 0)
    (fun z _ => single hp hb hg z)).congr_fun fun x => ?_
  rw [sum_ite_eq]
  simp only [s, Set.indicator, Set.mem_ofPred_eq, mem_filter, mem_univ, true_and]

theorem total (hp : ∀ i, 0 < P i) (hb : ∀ i, 0 < B i) (hg : ∀ i, 0 < 1-P i-B i) :
    HasSum (mass P B) 1 := by
  have h (i) : HasSum (atom (P i) (B i)) 1 := by
    rw [← law_one (P i) (B i)]
    refine (hasSum_sum (f := fun z t => if tag t = z then atom (P i) (B i) t else 0)
      (fun z _ => marginal (hp i) (hb i) (hg i) z)).congr_fun fun t => ?_
    simp
  have hh := product (fun i => atom (P i) (B i)) (fun i => 1)
    (fun i t => (atom_pos (hg i) t).le) h
  rw [prod_const_one] at hh
  exact hh

end ContrastAtoms
