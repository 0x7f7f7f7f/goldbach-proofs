import Conjectures.SampleCompression.QuadraticBound.RootEdges

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GibbsBudget

open Finset SampleCompression.Potential SampleCompression.Prices
  SampleCompression.Prefix SampleCompression.RootEdges

open scoped Classical
variable {n : ℕ} {H : Type*} {k : ℕ}

def product (a : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i < 1) : Law (Mask n) :=
  coinLaw (product_adapted a) (fun i _ => ha i)

lemma product_pos {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1) (d : Mask n) :
    0 < (product a ha).prob d :=
  weight_pos (π := productCoins a) (fun i _ => ha i) d

lemma product_ratio (a : Fin n → ℝ) (i : Fin n) {x : Mask n} (hx : x i = false) :
    (1-a i) * weight (productCoins a) (Function.update x i true) =
      a i * weight (productCoins a) x := by
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  have he : ∏ j ∈ univ.erase i, factor (a j) (Function.update x i true j) =
      ∏ j ∈ univ.erase i, factor (a j) (x j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [productCoins,he]
  simp only [Function.update_self,hx,factor,if_true,Bool.false_eq_true,if_false]
  ring

lemma same_prefix (i : Fin n) (d x : Mask n) :
    agree i.val d (Function.update x i true) ↔ agree i.val d x := by
  constructor <;> intro h j hj
  · simpa only [Function.update_of_ne (show j ≠ i from ne_of_lt hj)] using h j hj
  · rw [Function.update_of_ne (show j ≠ i from ne_of_lt hj)]
    exact h j hj

lemma erase_eq (i : Fin n) {x : Mask n} (hx : x i = false) : erase x i = x := by
  simp [RootEdges.erase,← hx]

lemma erase_flip (i : Fin n) {x : Mask n} (hx : x i = false) :
    erase (Function.update x i true) i = x := by
  simp [RootEdges.erase,← hx]

def excess (a : Fin n → ℝ) (P : Law (Mask n)) (i : Fin n) (d : Mask n) :=
  (initial P i d - a i) / (a i * (1-a i))

def diff (a : Fin n → ℝ) (U : Mask n → ℝ) (i : Fin n) (x : Mask n) :=
  weight (productCoins a) x * (U x - U (erase x i))

def prefixDiff (a : Fin n → ℝ) (U : Mask n → ℝ) (i : Fin n) (d : Mask n) :=
  ∑ x, if agree i.val d x then diff a U i x else 0

def dev (a : Fin n → ℝ) (U : Mask n → ℝ) (i : Fin n) (x : Mask n) :=
  weight (productCoins a) x * U x * (if x i then 1-a i else -a i)

lemma dev_pair (a : Fin n → ℝ) (U : Mask n → ℝ) (i : Fin n) {x : Mask n} (hx : x i = false) :
    dev a U i x + dev a U i (Function.update x i true) =
      (1-a i) * (diff a U i x + diff a U i (Function.update x i true)) := by
  simp only [dev,diff,erase_eq i hx,erase_flip i hx,hx,Function.update_self,if_true,
    Bool.false_eq_true,if_false]
  linear_combination U x * product_ratio a i hx

lemma dev_total (a : Fin n → ℝ) (U : Mask n → ℝ) (i : Fin n) :
    ∑ x, dev a U i x = (1-a i) * ∑ x, diff a U i x := by
  rw [pair_sum i,pair_sum i (diff a U i),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  cases hx : x i with
  | true => simp
  | false => exact dev_pair a U i hx

lemma dev_prefix (a : Fin n → ℝ) (U : Mask n → ℝ) (i : Fin n) (d : Mask n) :
    ∑ x, (if agree i.val d x then dev a U i x else 0) = (1-a i) * prefixDiff a U i d := by
  rw [pair_sum i,prefixDiff,pair_sum i (fun x => if agree i.val d x then diff a U i x else 0),
    mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [same_prefix]
  by_cases ht : agree i.val d x
  · cases hx : x i
    · simpa [ht] using dev_pair a U i hx
    · simp
  · simp [ht]

lemma diff_pair (a : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i < 1)
    (U : Mask n → ℝ) (i : Fin n) {x : Mask n} (hx : x i = false)
    (hm : U x ≤ U (Function.update x i true))
    (hh : U (Function.update x i true) ≤ 3/2 * U x) :
    diff a U i x + diff a U i (Function.update x i true) ≤
      (a i / 2) * (weight (productCoins a) x * U x +
        weight (productCoins a) (Function.update x i true) * U (Function.update x i true)) := by
  let y := Function.update x i true
  have hy : 0 ≤ weight (productCoins a) y := (product_pos ha y).le
  have he : (1-a i) * weight (productCoins a) y = a i * weight (productCoins a) x :=
    product_ratio a i hx
  simp only [diff,erase_eq i hx,erase_flip i hx]
  have hgap := mul_le_mul_of_nonneg_left hh hy
  have ha' := mul_le_mul_of_nonneg_left hm (mul_nonneg (ha i).1.le hy)
  dsimp [y] at he hgap ha'
  nlinarith only [hgap,ha',congrArg (fun z : ℝ => z * U x) he]

structure Tilted (a : Fin n → ℝ) (P : Law (Mask n)) (U : Mask n → ℝ) (Z : ℝ) : Prop where
  rates : ∀ i, 0 < a i ∧ a i < 1
  Zpos : 0 < Z
  Ppos : ∀ x, 0 < P.prob x
  formula : ∀ x, Z * P.prob x = weight (productCoins a) x * U x
  pair : ∀ x i, U (erase x i) ≤ U x ∧ U x ≤ 3/2 * U (erase x i)

namespace Tilted

variable {a : Fin n → ℝ} {P : Law (Mask n)} {U : Mask n → ℝ} {Z : ℝ}
  (t : Tilted a P U Z)
include t

lemma raw_bias (i : Fin n) (d : Mask n) :
    Z * (heads P i d - a i * cyl P d i.val) = (1-a i) * prefixDiff a U i d := by
  rw [← dev_prefix,heads,cyl,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : agree i.val d x
  · cases hi : x i <;> simp [dev,hx,hi,← t.formula] <;> ring
  · simp [hx]

theorem bias_identity (i : Fin n) (d : Mask n) :
    Z * cyl P d i.val * (a i * excess a P i d) = prefixDiff a U i d := by
  have hd := cyl_pos t.Ppos d i.val
  have hi := (t.rates i).1
  have hi' := sub_pos.mpr (t.rates i).2
  rw [← mul_right_inj' hi'.ne', ← t.raw_bias i d]
  unfold excess initial
  field_simp

lemma diff_nonneg (i : Fin n) (d : Mask n) : 0 ≤ diff a U i d :=
  mul_nonneg (product_pos t.rates d).le (sub_nonneg.mpr (t.pair d i).1)

lemma prefix_diff_le (i : Fin n) (d : Mask n) :
    prefixDiff a U i d ≤ (a i / 2) * (Z * cyl P d i.val) := by
  simp only [prefixDiff,cyl,mul_sum]
  rw [pair_sum i,pair_sum i (fun x => (a i / 2) * (Z * (if agree i.val d x then P.prob x else 0)))]
  refine sum_le_sum fun x _ => ?_
  rw [same_prefix]
  by_cases ht : agree i.val d x
  · cases hx : x i with
    | true => simp
    | false =>
      have hp := t.pair (Function.update x i true) i
      rw [erase_flip i hx] at hp
      simpa only [Bool.false_eq_true,if_false,ite_eq_left ht,t.formula,mul_add] using
        diff_pair a t.rates U i hx hp.1 hp.2
  · simp [ht]

theorem excess_bounds (i : Fin n) (d : Mask n) : 0 ≤ excess a P i d ∧ excess a P i d ≤ 1/2 := by
  have he := t.bias_identity i d
  have hp := mul_pos (mul_pos t.Zpos (cyl_pos t.Ppos d i.val)) (t.rates i).1
  have hn : 0 ≤ prefixDiff a U i d := by
    refine sum_nonneg fun x _ => ?_
    split
    · exact t.diff_nonneg i x
    · exact le_rfl
  constructor
  · apply nonneg_of_mul_nonneg_right _ hp
    linarith only [he,hn]
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [he,t.prefix_diff_le i d]

lemma grid {r : Fin n → ℝ} (hs : ∀ i, a i ≤ 51/100)
    (hclose : ∀ i, |r i-a i| ≤ (6/100)*a i) (i : Fin n) (d : Mask n) :
    Local (initial P i d) (a i) (r i) (excess a P i d) := by
  refine ⟨(t.rates i).1,hs i,(t.excess_bounds i d).1,(t.excess_bounds i d).2,?_,hclose i⟩
  rw [excess,mul_div_cancel₀ _ (mul_pos (t.rates i).1 (sub_pos.mpr (t.rates i).2)).ne']
  ring

lemma cancel (i : Fin n) (g : Mask n → ℝ) :
    ∑ d, P.prob d * ((∑ x, if agree i.val d x then g x else 0) / cyl P d i.val) =
      ∑ x, g x := by
  have hdivide (f : Mask n → ℝ) (c : ℝ) : (∑ x, f x) / c = ∑ x, f x / c := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [hdivide,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ d, (if agree i.val x d then P.prob d else 0) * (g x / cyl P x i.val) := by
      refine sum_congr rfl fun d _ => ?_
      have hs : agree i.val d x ↔ agree i.val x d :=
        ⟨fun h j hj => (h j hj).symm,fun h j hj => (h j hj).symm⟩
      rw [hs]
      by_cases hc : agree i.val x d
      · have he (e : Mask n) : agree i.val x e ↔ agree i.val d e :=
          ⟨fun h j hj => (hc j hj).symm.trans (h j hj),
            fun h j hj => (hc j hj).trans (h j hj)⟩
        simp only [ite_eq_left hc]
        simp only [cyl,he]
      · simp [hc]
    _ = _ := by
      rw [← sum_mul]
      exact mul_div_cancel₀ _ (cyl_pos t.Ppos _ _).ne'

theorem coordinate (i : Fin n) :
    Z * ∑ d, P.prob d * (a i * excess a P i d) = ∑ x, diff a U i x := by
  rw [mul_sum,← t.cancel i (diff a U i)]
  refine sum_congr rfl fun d _ => ?_
  change _ = P.prob d * (prefixDiff a U i d / cyl P d i.val)
  rw [← t.bias_identity]
  have hd := cyl_pos t.Ppos d i.val
  field_simp

theorem tower :
    Z * ∑ d, P.prob d * (∑ i, a i * excess a P i d) =
      ∑ x, weight (productCoins a) x * ∑ i, (U x - U (erase x i)) := by
  simp only [mul_sum]
  rw [sum_comm,sum_comm (f := fun x i => weight (productCoins a) x * (U x - U (erase x i)))]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  exact t.coordinate i

theorem budget {D : ℝ} (hD : ∀ x, ∑ i, (U x - U (erase x i)) ≤ D * U x) :
    ∑ d, P.prob d * (∑ i, a i * excess a P i d) ≤ D := by
  apply (mul_le_mul_iff_right₀ t.Zpos).mp
  rw [t.tower]
  calc
    _ ≤ ∑ x, weight (productCoins a) x * (D * U x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hD x) (product_pos t.rates x).le
    _ = ∑ x, D * (Z * P.prob x) :=
        sum_congr rfl fun x _ => by rw [t.formula,mul_left_comm]
    _ = Z * D := by rw [← mul_sum,← mul_sum,P.total,mul_one,mul_comm]

end Tilted

variable [Fintype H]

def gMask (r : Law H) (μ : Law (Mask n)) (Y : H → Mask n) (p : H → ℝ) : Law (Mask n) where
  prob d := mass (Gibbs r μ (read Y) p (partition r μ (read Y) p) d)
  nonneg d := mass_nonneg fun h => mul_nonneg (tilt_nonneg r p h)
    (div_nonneg (div_nonneg (μ.nonneg d) (partition_pos _ _ _ _).le) (Real.sqrt_nonneg _))
  total := (Gibbs_mass _ _ _ _ _).trans (div_self (partition_pos _ _ _ _).ne')

lemma mask_formula (r : Law H) (μ : Law (Mask n)) (Y : H → Mask n) (p : H → ℝ) (d : Mask n) :
    partition r μ (read Y) p * (gMask r μ Y p).prob d = μ.prob d * roots r p (read Y d) := by
  have hz := partition_pos r μ (read Y) p
  change _ * mass _ = _
  rw [← mass_push (Gibbs r μ (read Y) p _ d) (read Y d)]
  simp only [mass,Gibbs_push,← sum_mul,roots]
  field_simp

lemma mask_positive {r : Law H} {μ : Law (Mask n)} (hr : ∀ h, 0 < r.prob h)
    (hm : ∀ d, 0 < μ.prob d) (Y : H → Mask n) (p : H → ℝ) (d : Mask n) :
    0 < (gMask r μ Y p).prob d := by
  obtain ⟨h,_⟩ := has_atom r
  have hp := Gibbs_pos hr hm (read Y) p (partition_pos r μ (read Y) p) d
  exact mass_pos (fun a => (hp a).le) (hp h)

lemma tilted {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    {r : Law H} (hr : ∀ h, 0 < r.prob h) (Y : H → Mask n) (p : H → ℝ) :
    Tilted a (gMask r (product a ha) Y p) (fun d => roots r p (read Y d))
      (partition r (product a ha) (read Y) p) := by
  refine ⟨ha,partition_pos _ _ _ _,mask_positive hr (product_pos ha) _ _,mask_formula _ _ _ _,?_⟩
  intro d i
  exact ⟨(root_pair r p Y d i).1,(root_pair r p Y d i).2.1⟩

def biasMass (a : Fin n → ℝ) (P : Law (Mask n)) (d : Mask n) : ℝ :=
  ∑ i, a i * excess a P i d

omit [Fintype H] in
lemma mass_nonnegative {a : Fin n → ℝ} {P : Law (Mask n)} {U : Mask n → ℝ} {Z : ℝ}
    (t : Tilted a P U Z) (d : Mask n) : 0 ≤ biasMass a P d :=
  sum_nonneg fun i _ => mul_nonneg (t.rates i).1.le (t.excess_bounds i d).1

theorem gibbs_budget {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    {r : Law H} (hr : ∀ h, 0 < r.prob h) {Y : H → Mask n} (hv : VC Y k) (p : H → ℝ) :
    let P := gMask r (product a ha) Y p
    ∑ d, P.prob d * biasMass a P d ≤ k :=
  (tilted ha hr Y p).budget (root_budget r p hv)

theorem joint_budget {a : Fin n → ℝ} (ha : ∀ i, 0 < a i ∧ a i < 1)
    {r : Law H} (hr : ∀ h, 0 < r.prob h) {Y : H → Mask n} (hv : VC Y k) (p : H → ℝ)
    {q : Law H} {K : Kernel H (Mask n)}
    (hK : joint q.prob K = Gibbs r (product a ha) (read Y) p (partition r (product a ha) (read Y) p)) :
    let P := gMask r (product a ha) Y p
    ∑ d, ∑ h, joint q.prob K d h * biasMass a P d ≤ k := by
  simp only [← sum_mul,hK]
  exact gibbs_budget ha hr hv p

end SampleCompression.GibbsBudget
