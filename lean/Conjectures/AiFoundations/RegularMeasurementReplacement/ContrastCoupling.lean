import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastMoment

/-!
从两种局部观测分布的公共质量构造对称配对，给出任意分组数的失败概率下界。
对全部有限标签和有限分组有效，不要求组内各标签等概率。
-/
noncomputable section
namespace ContrastCoupling

open Finset
open scoped Classical

variable {A B G : Type} [Fintype A] [Fintype G]
variable [DecidableEq B]

def marginal (w : A → ℝ) (f : A → B) (s : B) :=
  ∑ a ∈ univ.filter (fun a => f a = s), w a

def overlap [Fintype B] (w : A → ℝ) (f g : A → B) :=
  ∑ s, min (marginal w f s) (marginal w g s)

/-- 在同一个纤维中将两处质量相乘，再除以较大的纤维总质量。零除零按零处理。 -/
def part (w : A → ℝ) (f g : A → B) (a b : A) :=
  if f a = g b then
    w a * w b / max (marginal w f (f a)) (marginal w g (g b))
  else 0

def linked (w : A → ℝ) (f g : A → B) (a b : A) :=
  (part w f g a b + part w f g b a)/2

def rest (w : A → ℝ) (f g : A → B) (a : A) :=
  w a - ∑ b, linked w f g a b

def joint [DecidableEq A] (w : A → ℝ) (f g : A → B) (a b : A) :=
  linked w f g a b + if a = b then rest w f g a else 0

variable {w : A → ℝ} {f g : A → B}

theorem marginal_pos (hw : ∀ a, 0 ≤ w a) (f : A → B) (s : B) :
    0 ≤ marginal w f s := sum_nonneg fun i _ => hw i

theorem part_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a b : A) :
    0 ≤ part w f g a b := by
  unfold part
  split
  · exact div_nonneg (mul_nonneg (hw a) (hw b))
      ((marginal_pos hw _ _).trans (le_max_left _ _))
  exact le_rfl

theorem part_row (w : A → ℝ) (f g : A → B) (a : A) :
    (∑ b, part w f g a b) =
    w a * (marginal w g (f a) / max (marginal w f (f a)) (marginal w g (f a))) := by
  let t := (max (marginal w f (f a)) (marginal w g (f a)))⁻¹
  have eq (b : A) : part w f g a b =
      w a * ((if g b = f a then w b else 0) * t) := by
    by_cases h : f a = g b
    · simp [part, t, h, div_eq_mul_inv, mul_assoc]
    simp [part, h, Ne.symm h]
  simp only [eq, ← mul_sum, ← sum_mul, ← sum_filter]
  rfl

theorem part_le (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a : A) :
    (∑ b, part w f g a b) ≤ w a := by
  rw [part_row]
  apply mul_le_of_le_one_right (hw a)
  have pos := marginal_pos hw g (f a)
  rcases pos.eq_or_lt with h | h
  · rw [← h, zero_div]
    exact zero_le_one
  exact (div_le_one (h.trans_le (le_max_right _ _))).mpr (le_max_right _ _)

theorem part_swap (w : A → ℝ) (f g : A → B) (a b : A) :
    part w f g b a = part w g f a b := by
  simp only [part, show f b = g a ↔ g a = f b from eq_comm, mul_comm (w a), max_comm (marginal w g (g a))]

private theorem overlap_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*(y/max x y) = min x y := by
  by_cases h : x = 0
  · simp [h, min_eq_left hy]
  by_cases k : y = 0
  · simp [k, min_eq_right hx]
  rcases le_total x y with hxy | hxy
  · rw [max_eq_right hxy, min_eq_left hxy, div_self k, mul_one]
  rw [max_eq_left hxy, min_eq_right hxy, mul_div_cancel₀ y h]

theorem part_total [Fintype B] (hw : ∀ a, 0 ≤ w a) (f g : A → B) :
    (∑ a, ∑ b, part w f g a b) = overlap w f g := by
  rw [← sum_fiberwise univ f (fun a => ∑ b, part w f g a b)]
  refine sum_congr rfl fun s _ => ?_
  have h : (∑ a ∈ univ.filter (fun a => f a = s), ∑ b, part w f g a b) =
      marginal w f s * (marginal w g s / max (marginal w f s) (marginal w g s)) := by
    unfold marginal
    rw [sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [part_row, (mem_filter.mp ha).2]
    rfl
  exact h.trans (overlap_eq (marginal_pos hw _ _) (marginal_pos hw _ _))

theorem rest_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a : A) : 0 ≤ rest w f g a := by
  have col : (∑ b, part w f g b a) ≤ w a := by
    simp only [part_swap w f g]
    exact part_le hw g f a
  simp only [rest, linked, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  linarith only [col, part_le hw f g a]

theorem rest_total [Fintype B] (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) (f g : A → B) :
    (∑ a, rest w f g a) = 1-overlap w f g := by
  simp only [rest, sum_sub_distrib, h1, linked, div_eq_mul_inv, ← sum_mul, sum_add_distrib]
  rw [sum_comm (f := fun a b => part w f g b a), part_total hw]
  ring

variable [DecidableEq A]

theorem joint_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (a b : A) :
    0 ≤ joint w f g a b := by
  unfold joint linked
  exact add_nonneg (div_nonneg (add_nonneg (part_pos hw _ _ _ _)
    (part_pos hw _ _ _ _)) (by norm_num)) (ite_nonneg (rest_pos hw f g a) le_rfl)

theorem joint_row (w : A → ℝ) (f g : A → B) (a : A) :
    (∑ b, joint w f g a b) = w a := by
  simp [joint, sum_add_distrib, rest]

theorem joint_symm (w : A → ℝ) (f g : A → B) (a b : A) :
    joint w f g a b = joint w f g b a := by
  by_cases h : a = b
  · rw [h]
  simp [joint, linked, h, Ne.symm h, add_comm]


def Related (f g : A → B) (a b : A) : Prop := f a = g b ∨ f b = g a

theorem unrelated {a b : A} (h : ¬ Related f g a b) :
    joint w f g a b = if a = b then rest w f g a else 0 := by
  have h1 : f a ≠ g b := fun e => h (.inl e)
  have h2 : f b ≠ g a := fun e => h (.inr e)
  simp [joint, linked, part, h1, h2]

def Independent (f g : A → B) (good : (G → A) → Prop) :=
  ∀ u v, good u → good v → (∀ i, u i = v i ∨ Related f g (u i) (v i)) →
    ∀ i, ¬ Related f g (u i) (v i)

def sample (w : A → ℝ) (u : G → A) := ∏ i, w (u i)

def pairWeight (w : A → ℝ) (f g : A → B) (u v : G → A) :=
  ∏ i, joint w f g (u i) (v i)

theorem pair_pos (hw : ∀ a, 0 ≤ w a) (f g : A → B) (u v : G → A) :
    0 ≤ pairWeight w f g u v := prod_nonneg fun _ _ => joint_pos hw _ _ _ _

theorem pair_symm (w : A → ℝ) (f g : A → B) (u v : G → A) :
    pairWeight w f g u v = pairWeight w f g v u :=
  prod_congr rfl fun _ _ => joint_symm _ _ _ _ _

variable [DecidableEq G]

theorem pair_row (w : A → ℝ) (f g : A → B) (u : G → A) :
    (∑ v, pairWeight w f g u v) = sample w u := by
  unfold pairWeight sample
  rw [← Fintype.prod_sum (fun i a => joint w f g (u i) a)]
  simp only [joint_row]

variable {good : (G → A) → Prop}

omit [DecidableEq G] in
private theorem good_pair (hw : ∀ a, 0 ≤ w a) (h : Independent f g good)
    (u v : G → A) (hu : good u) (hv : good v) :
    pairWeight w f g u v ≤ if u = v then sample (rest w f g) u else 0 := by
  by_cases hz : pairWeight w f g u v = 0
  · rw [hz]
    exact ite_nonneg (prod_nonneg fun _ _ => rest_pos hw _ _ _) le_rfl
  have hall (i : G) : u i = v i ∨ Related f g (u i) (v i) := by
    by_contra he
    have nu : u i ≠ v i := fun e => he (.inl e)
    have nr : ¬ Related f g (u i) (v i) := fun e => he (.inr e)
    exact hz (prod_eq_zero (mem_univ i) ((unrelated nr).trans (ite_eq_right nu)))
  have hrel := h u v hu hv hall
  have same : u = v := funext fun i => (hall i).resolve_right (hrel i)
  rw [ite_eq_left same]
  apply le_of_eq
  exact prod_congr rfl fun i _ => (unrelated (hrel i)).trans (ite_eq_left (congrFun same i))

/-- 任何能够在好标签上统一判别的规则，必在剩余标签上付出这项概率。 -/
theorem overlap_lower [Fintype B] (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1)
    (h : Independent f g good) :
    (1-(1-overlap w f g)^Fintype.card G)/2 ≤
      ∑ u ∈ univ.filter (fun u => ¬good u), sample w u := by
  let J := pairWeight (G := G) w f g
  let H := fun (u v : G → A) => if ¬good u then J u v else 0
  let M := ∑ u ∈ univ.filter (fun u => ¬good u), sample w u
  have hm : (∑ u, ∑ v, H u v) = M := by
    unfold M
    rw [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : good u
    · simp [H, hu]
    simp [H, hu, J, pair_row]
  have hm' : (∑ u, ∑ v, H v u) = M := by rw [sum_comm, hm]
  have full : (∑ u, ∑ v, J u v) = 1 := by
    simp only [J, pair_row, sample]
    rw [← Fintype.prod_sum (fun (_ : G) a => w a)]
    simp [h1]
  have rem : (∑ u : G → A, ∑ v, if u = v then sample (rest w f g) u else 0) =
      (1-overlap w f g)^Fintype.card G := by
    simp only [sum_ite_eq, mem_univ, ite_true, sample]
    rw [← Fintype.prod_sum (fun (_ : G) a => rest w f g a)]
    simp [rest_total hw h1]
  have point (u v : G → A) :
      J u v ≤ H u v + H v u + if u = v then sample (rest w f g) u else 0 := by
    have h0 : 0 ≤ (if u = v then sample (rest w f g) u else 0) :=
      ite_nonneg (prod_nonneg fun _ _ => rest_pos hw _ _ _) le_rfl
    have hs : J v u = J u v := pair_symm _ _ _ _ _
    by_cases hu : good u
    · by_cases hv : good v
      · simpa [H, hu, hv] using good_pair hw h u v hu hv
      simp only [H, hu, hv, not_true, not_false_eq_true, ite_true, ite_false, hs, zero_add]
      exact le_add_of_nonneg_right h0
    apply le_add_of_le_of_nonneg _ h0
    unfold H
    rw [ite_eq_left hu]
    exact le_add_of_nonneg_right (ite_nonneg (pair_pos hw _ _ _ _) le_rfl)
  have z := sum_le_sum (s := univ) (fun u _ =>
    sum_le_sum (s := univ) (fun v _ => point u v))
  simp only [sum_add_distrib, full, hm, hm', rem] at z
  change _ ≤ M
  linarith only [z]

end ContrastCoupling
