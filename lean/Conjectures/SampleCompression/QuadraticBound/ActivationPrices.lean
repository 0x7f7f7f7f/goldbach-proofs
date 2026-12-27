import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ActivationPrices

open Finset

def clip (lo hi y : ℝ) : ℝ := max lo (min hi y)

theorem clip_bounds {lo hi : ℝ} (h : lo ≤ hi) (y : ℝ) :
    lo ≤ clip lo hi y ∧ clip lo hi y ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem below_top {lo hi t a b : ℝ} (fix : clip lo hi (t + a - b) = t)
    (low : t < hi) : a ≤ b := by
  by_contra! bad
  have h : t < clip lo hi (t + a - b) :=
    (lt_min low (by linarith only [bad])).trans_le (le_max_right _ _)
  exact (ne_of_lt h) fix.symm

theorem above_bottom {lo hi t a b : ℝ} (fix : clip lo hi (t + a - b) = t)
    (high : lo < t) : b ≤ a := by
  by_contra! bad
  have h : clip lo hi (t + a - b) < t :=
    max_lt high (lt_of_le_of_lt (min_le_right _ _) (by linarith only [bad]))
  exact (ne_of_lt h) fix

theorem rate_cases {D π r ℓ ε : ℝ} (h : D * π < 1 / 4)
    (fix : clip (D * π) (1 / 4) (r + ℓ - ε) = r) :
    D * π ≤ r ∧ r ≤ 1 / 4 ∧
    (r = D * π → ℓ ≤ ε) ∧
    (D * π < r → r < 1 / 4 → ℓ = ε) ∧
    (r = 1 / 4 → ε ≤ ℓ) := by
  have range := clip_bounds h.le (r + ℓ - ε)
  rw [fix] at range
  exact ⟨range.1, range.2, fun eq => below_top fix (eq.symm ▸ h),
    fun lo hi => le_antisymm (below_top fix hi) (above_bottom fix lo),
    fun eq => above_bottom fix (eq.symm ▸ h)⟩

variable {A X Ω : Type*}

def charge (E : A → Finset X) (v : X → ℝ) (a : A) : ℝ := ∑ x ∈ E a, v x

def rejection (E : A → Finset X) (v : X → ℝ) (a : A) : ℝ :=
  min 1 (charge E v a)

def retained (E : A → Finset X) (w : A → ℝ) (v : X → ℝ) (a : A) : ℝ :=
  w a * (1 - rejection E v a)

variable [Fintype A] [DecidableEq X]

def load (E : A → Finset X) (z : A → ℝ) (x : X) : ℝ :=
  ∑ a, if x ∈ E a then z a else 0

def PriceFixed (E : A → Finset X) (w : A → ℝ) (c v : X → ℝ) : Prop :=
  ∀ x, clip 0 1 (v x + load E (retained E w v) x - c x) = v x

variable {E : A → Finset X} {w : A → ℝ} {c v : X → ℝ}

theorem PriceFixed.range (fix : PriceFixed E w c v) (x : X) :
    0 ≤ v x ∧ v x ≤ 1 := by
  have h := clip_bounds zero_le_one (v x + load E (retained E w v) x - c x)
  rwa [fix x] at h

theorem PriceFixed.charge_nonneg (fix : PriceFixed E w c v) (a : A) :
    0 ≤ charge E v a :=
  sum_nonneg (fun x _ => (fix.range x).1)

theorem PriceFixed.rejection_range (fix : PriceFixed E w c v) (a : A) :
    0 ≤ rejection E v a ∧ rejection E v a ≤ 1 :=
  ⟨le_min zero_le_one (fix.charge_nonneg a), min_le_left _ _⟩

theorem PriceFixed.retained_range (fix : PriceFixed E w c v)
    (hw : ∀ a, 0 ≤ w a) (a : A) : 0 ≤ retained E w v a ∧ retained E w v a ≤ w a := by
  obtain ⟨lo, hi⟩ := fix.rejection_range a
  exact ⟨mul_nonneg (hw a) (sub_nonneg.mpr hi),
    mul_le_of_le_one_right (hw a) (sub_le_self _ lo)⟩

theorem PriceFixed.load_at_one (fix : PriceFixed E w c v) {x : X} (hx : v x = 1) :
    load E (retained E w v) x = 0 := by
  apply sum_eq_zero
  intro a _
  by_cases h : x ∈ E a
  · have hcost : 1 ≤ charge E v a :=
      hx.ge.trans (single_le_sum (f := v) (fun y _ => (fix.range y).1) h)
    simp [retained, rejection, min_eq_left hcost]
  · simp [h]

theorem PriceFixed.lt_one (fix : PriceFixed E w c v) (hc : ∀ x, 0 < c x) (x : X) :
    v x < 1 := by
  rcases (fix.range x).2.eq_or_lt with eq | lt
  · have le := above_bottom (fix x) (by rw [eq]; exact zero_lt_one)
    rw [fix.load_at_one eq] at le
    exact False.elim ((hc x).not_ge le)
  · exact lt

theorem PriceFixed.capacity (fix : PriceFixed E w c v) (hc : ∀ x, 0 < c x) (x : X) :
    load E (retained E w v) x ≤ c x :=
  below_top (fix x) (fix.lt_one hc x)

theorem PriceFixed.saturated (fix : PriceFixed E w c v) (hc : ∀ x, 0 < c x)
    {x : X} (hx : 0 < v x) : load E (retained E w v) x = c x :=
  le_antisymm (fix.capacity hc x) (above_bottom (fix x) hx)

theorem PriceFixed.original_load (fix : PriceFixed E w c v)
    (hw : ∀ a, 0 ≤ w a) (hc : ∀ x, 0 < c x)
    {x : X} (hx : 0 < v x) : c x ≤ load E w x := by
  rw [← fix.saturated hc hx]
  apply sum_le_sum
  intro a _
  split
  · exact (fix.retained_range hw a).2
  · exact le_rfl

section PriceBound

variable [Fintype X]

theorem load_sum (E : A → Finset X) (z : A → ℝ) (v : X → ℝ) :
    ∑ x, load E z x * v x = ∑ a, z a * charge E v a := by
  simp only [load, sum_mul, ite_mul, zero_mul, charge, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by rw [sum_ite_mem, univ_inter]

theorem PriceFixed.spending (fix : PriceFixed E w c v) (hc : ∀ x, 0 < c x) :
    ∑ x, c x * v x = ∑ a, retained E w v a * charge E v a := by
  rw [← load_sum]
  apply sum_congr rfl
  intro x _
  rcases (fix.range x).1.eq_or_lt with eq | pos
  · simp [← eq]
  · rw [fix.saturated hc pos]

theorem PriceFixed.spending_four (fix : PriceFixed E w c v) (hw : ∀ a, 0 ≤ w a)
    (hc : ∀ x, 0 < c x) : 4 * (∑ x, c x * v x) ≤ ∑ a, w a := by
  rw [fix.spending hc, mul_sum]
  apply sum_le_sum
  intro a _
  unfold retained rejection
  rcases le_total 1 (charge E v a) with hi | lo
  · simpa only [min_eq_left hi, sub_self, mul_zero, zero_mul] using hw a
  · rw [min_eq_right lo]
    have h := mul_nonneg (hw a) (sq_nonneg (2 * charge E v a - 1))
    linarith only [h]

theorem PriceFixed.price_bound (fix : PriceFixed E w c v) (hw : ∀ a, 0 ≤ w a)
    (hc : ∀ x, 0 < c x) : ∑ x, c x * v x ≤ ∑ a, w a := by
  have h := sum_nonneg (s := univ) (fun a _ => hw a)
  linarith only [fix.spending_four hw hc, h]

end PriceBound

section Modes

variable [Fintype Ω]

abbrev Profile (A X Ω : Type*) := (A → ℝ) × (Ω → X → ℝ)

def quote (active : Ω → A → Bool) (p r : A → ℝ) (ω : Ω) (a : A) : ℝ :=
  if active ω a then p a / r a else 0

def meanLoss (E : A → Finset X) (active : Ω → A → Bool) (μ : Ω → ℝ)
    (r : A → ℝ) (v : Ω → X → ℝ) (a : A) : ℝ :=
  (∑ ω, if active ω a then μ ω * rejection E (v ω) a else 0) / r a

def guardRate (D : ℝ) (π r : A → ℝ) (a : A) : ℝ :=
  clip (D * π a) (1 / 4) (r a)

def update (E : A → Finset X) (active : Ω → A → Bool) (p π : A → ℝ)
    (c : X → ℝ) (D ε : ℝ) (prob : (A → ℝ) → Ω → ℝ)
    (z : Profile A X Ω) : Profile A X Ω :=
  let r := guardRate D π z.1
  let ℓ := meanLoss E active (prob r) r z.2
  (fun a => clip (D * π a) (1 / 4) (z.1 a + ℓ a - ε),
   fun ω x => clip 0 1 (z.2 ω x +
     load E (retained E (quote active p r ω) (z.2 ω)) x - c x))

variable {active : Ω → A → Bool} {p π : A → ℝ} {D ε : ℝ}
  {prob : (A → ℝ) → Ω → ℝ} {z : Profile A X Ω}

def InBox (π : A → ℝ) (D : ℝ) (z : Profile A X Ω) : Prop :=
  (∀ a, D * π a ≤ z.1 a ∧ z.1 a ≤ 1 / 4) ∧
  (∀ ω x, 0 ≤ z.2 ω x ∧ z.2 ω x ≤ 1)

theorem update_in_box (width : ∀ a, D * π a < 1 / 4) (z : Profile A X Ω) :
    InBox π D (update E active p π c D ε prob z) := by
  exact ⟨fun a => clip_bounds (width a).le _, fun ω x => clip_bounds zero_le_one _⟩

omit [Fintype A] [Fintype Ω] [DecidableEq X] in
theorem InBox.guard (h : InBox π D z) : guardRate D π z.1 = z.1 := by
  funext a
  simp only [guardRate, clip, min_eq_right (h.1 a).2, max_eq_right (h.1 a).1]

theorem continuous_update (lower : ∀ a, 0 < D * π a)
    (continuous_prob : ∀ ω, Continuous fun r => prob r ω)
    (E : A → Finset X) (active : Ω → A → Bool) (p : A → ℝ) (c : X → ℝ) (ε : ℝ) :
    Continuous (update E active p π c D ε prob) := by
  let r : Profile A X Ω → A → ℝ := fun z => guardRate D π z.1
  have cr (a : A) : Continuous (fun z => r z a) :=
    continuous_const.max (continuous_const.min ((continuous_apply a).comp continuous_fst))
  have nz (a : A) (z : Profile A X Ω) : r z a ≠ 0 :=
    (lt_of_lt_of_le (lower a) (le_max_left _ _)).ne'
  have cv (ω : Ω) (x : X) : Continuous (fun z : Profile A X Ω => z.2 ω x) :=
    (continuous_apply x).comp ((continuous_apply ω).comp continuous_snd)
  have cu (ω : Ω) (a : A) :
      Continuous (fun z : Profile A X Ω => rejection E (z.2 ω) a) :=
    continuous_const.min (continuous_finsetSum _ (fun x _ => cv ω x))
  have cw (ω : Ω) (a : A) :
      Continuous (fun z : Profile A X Ω => quote active p (r z) ω a) := by
    by_cases on : active ω a
    · simp only [quote, ite_eq_left on]
      exact continuous_const.div (cr a) (nz a)
    · simp only [quote, ite_eq_right on]
      exact continuous_const
  have ce (a : A) :
      Continuous (fun z : Profile A X Ω => meanLoss E active (prob (r z)) (r z) z.2 a) := by
    unfold meanLoss
    refine Continuous.div ?_ (cr a) (nz a)
    apply continuous_finsetSum
    intro ω _
    by_cases on : active ω a
    · simp only [ite_eq_left on]
      exact ((continuous_prob ω).comp (continuous_pi cr)).mul (cu ω a)
    · simp only [ite_eq_right on]
      exact continuous_const
  have cl (ω : Ω) (x : X) : Continuous (fun z : Profile A X Ω =>
      load E (retained E (quote active p (r z) ω) (z.2 ω)) x) := by
    apply continuous_finsetSum
    intro a _
    by_cases used : x ∈ E a
    · simp only [ite_eq_left used]
      exact (cw ω a).mul (continuous_const.sub (cu ω a))
    · simp only [ite_eq_right used]
      exact continuous_const
  unfold update
  apply Continuous.prodMk
  · apply continuous_pi
    intro a
    exact continuous_const.max (continuous_const.min
      ((((continuous_apply a).comp continuous_fst).add (ce a)).sub continuous_const))
  · refine continuous_pi (fun ω => continuous_pi (fun x => ?_))
    exact continuous_const.max (continuous_const.min (((cv ω x).add (cl ω x)).sub
      continuous_const))

theorem simultaneous (width : ∀ a, D * π a < 1 / 4)
    (fix : update E active p π c D ε prob z = z) :
    (∀ ω, PriceFixed E (quote active p z.1 ω) c (z.2 ω)) ∧
    (∀ a, clip (D * π a) (1 / 4)
      (z.1 a + meanLoss E active (prob z.1) z.1 z.2 a - ε) = z.1 a) := by
  have box : InBox π D z := fix ▸ update_in_box width z
  have rates := congrArg Prod.fst fix
  have prices := congrArg Prod.snd fix
  simp only [update, box.guard] at rates prices
  exact ⟨fun ω x => congrFun (congrFun prices ω) x, fun a => congrFun rates a⟩

theorem mode_conclusions [Fintype X]
    (positive : ∀ a, 0 < D * π a) (width : ∀ a, D * π a < 1 / 4)
    (hp : ∀ a, 0 ≤ p a) (hc : ∀ x, 0 < c x)
    (fix : update E active p π c D ε prob z = z) (ω : Ω) :
    let w := quote active p z.1 ω
    let v := z.2 ω
    (∀ x, 0 ≤ v x ∧ v x < 1) ∧
    (∀ x, load E (retained E w v) x ≤ c x) ∧
    (∀ x, 0 < v x → load E (retained E w v) x = c x) ∧
    4 * (∑ x, c x * v x) ≤ ∑ a, w a := by
  obtain ⟨price, rate⟩ := simultaneous width fix
  have hw : ∀ a, 0 ≤ quote active p z.1 ω a := by
    intro a
    have lo := (rate_cases (width a) (rate a)).1
    unfold quote
    split
    · exact div_nonneg (hp a) ((positive a).le.trans lo)
    · exact le_rfl
  exact ⟨fun x => ⟨((price ω).range x).1, (price ω).lt_one hc x⟩,
    (price ω).capacity hc, fun _ hx => (price ω).saturated hc hx,
    (price ω).spending_four hw hc⟩

variable {μ : Ω → ℝ} {r : A → ℝ}

omit [DecidableEq X] in

theorem expected_quotes
    (hr : ∀ a, 0 < r a)
    (marginal : ∀ a, (∑ ω, if active ω a then μ ω else 0) = r a) :
    (∑ ω, μ ω * ∑ a, quote active p r ω a) = ∑ a, p a := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  calc
    _ = (∑ ω, if active ω a then μ ω else 0) * (p a / r a) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro ω _
      by_cases on : active ω a <;> simp [quote, on]
    _ = p a := by rw [marginal, mul_div_cancel₀ _ (hr a).ne']

omit [Fintype A] [DecidableEq X] in
theorem loss_at_top {v : Ω → X → ℝ} {a : A}
    (hμ : ∀ ω, 0 ≤ μ ω) (hc : ∀ ω, 0 ≤ charge E (v ω) a)
    (width : D * π a < 1 / 4)
    (fix : clip (D * π a) (1 / 4)
      (r a + meanLoss E active μ r v a - ε) = r a) (top : r a = 1 / 4) :
    ε ≤ 4 * ∑ ω, μ ω * charge E (v ω) a := by
  have lower := (rate_cases width fix).2.2.2.2 top
  unfold meanLoss at lower
  rw [top] at lower
  have h :
      (∑ ω, if active ω a then μ ω * rejection E (v ω) a else 0) ≤
        ∑ ω, μ ω * charge E (v ω) a := by
    apply sum_le_sum
    intro ω _
    split
    · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (hμ ω)
    · exact mul_nonneg (hμ ω) (hc ω)
  linarith only [h, lower]

variable [Fintype X]

omit [Fintype Ω] in

theorem PriceFixed.compare {η : ℝ} (fix : PriceFixed E w c v)
    (hw : ∀ a, 0 ≤ w a) (hc : ∀ x, 0 < c x) (hη : 0 ≤ η)
    (small : ∀ x, load E p x ≤ η * c x) :
    4 * (∑ a, p a * charge E v a) ≤ η * ∑ a, w a := by
  have h : (∑ x, load E p x * v x) ≤ η * ∑ x, c x * v x := by
    rw [mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (small x) (fix.range x).1
  rw [load_sum] at h
  have h' := mul_le_mul_of_nonneg_left (fix.spending_four hw hc) hη
  linarith only [h, h']

theorem top_mass {η : ℝ}
    (positive : ∀ a, 0 < D * π a) (width : ∀ a, D * π a < 1 / 4)
    (hp : ∀ a, 0 ≤ p a) (hc : ∀ x, 0 < c x) (hη : 0 ≤ η)
    (small : ∀ x, load E p x ≤ η * c x)
    (fix : update E active p π c D ε prob z = z)
    (hμ : ∀ ω, 0 ≤ prob z.1 ω)
    (marginal : ∀ a, (∑ ω, if active ω a then prob z.1 ω else 0) = z.1 a) :
    ε * (∑ a with z.1 a = 1 / 4, p a) ≤ η * ∑ a, p a := by
  obtain ⟨price, rate⟩ := simultaneous width fix
  have hr (a : A) : 0 < z.1 a :=
    (positive a).trans_le (rate_cases (width a) (rate a)).1
  have hw (ω : Ω) (a : A) : 0 ≤ quote active p z.1 ω a := by
    unfold quote
    split
    · exact div_nonneg (hp a) (hr a).le
    · exact le_rfl
  let f (a : A) := p a * (4 * ∑ ω, prob z.1 ω * charge E (z.2 ω) a)
  have nonneg (a : A) : 0 ≤ f a :=
    mul_nonneg (hp a) (mul_nonneg (by norm_num) (sum_nonneg fun ω _ =>
      mul_nonneg (hμ ω) ((price ω).charge_nonneg a)))
  calc
    _ ≤ ∑ a with z.1 a = 1 / 4, f a := by
      rw [mul_sum]
      apply sum_le_sum
      intro a ha
      have h := loss_at_top hμ (fun ω => (price ω).charge_nonneg a)
        (width a) (rate a) (mem_filter.mp ha).2
      rw [mul_comm ε]
      exact mul_le_mul_of_nonneg_left h (hp a)
    _ ≤ ∑ a, f a := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => nonneg a)
    _ = ∑ ω, prob z.1 ω * (4 * ∑ a, p a * charge E (z.2 ω) a) := by
      simp only [f, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun ω _ => sum_congr rfl fun a _ => by ring
    _ ≤ ∑ ω, prob z.1 ω * (η * ∑ a, quote active p z.1 ω a) := by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left ((price ω).compare (hw ω) hc hη small) (hμ ω)
    _ = η * ∑ a, p a := by
      rw [← expected_quotes (p := p) hr marginal, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end Modes

end SampleCompression.ActivationPrices
end
