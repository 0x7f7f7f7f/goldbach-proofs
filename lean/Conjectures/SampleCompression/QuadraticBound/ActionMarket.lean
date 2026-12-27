import Conjectures.SampleCompression.QuadraticBound.Separation
import Conjectures.SampleCompression.QuadraticBound.Modes

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.ActionMarket

open Finset SampleCompression.Compactness SampleCompression.Potential
open SampleCompression.MenuSeed SampleCompression.Separation
open SampleCompression.ActivationPrices

noncomputable section
open scoped Classical

variable {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ}

structure Data (inj : Set.InjOn rank H) (P : Finset ↥S) (q : Law ↥H)
    (n : ℕ) (D ζ : ℝ) where
  π : Law (Table S n)
  test : Table S n → ↥S
  bound : Loads inj P q π (ζ / D)
  witness : ∀ i, 1 / 8 ≤ disagreement inj P q i (test i)
  pos : 0 < D
  small : ζ ≤ 1 / 32768

variable {inj : Set.InjOn rank H} {P : Finset ↥S} {q : Law ↥H}
    {n : ℕ} {D ζ : ℝ}

namespace Data

variable (m : Data inj P q n D ζ)

abbrev Action := ↥(actions inj P q m.π m.test)

def row (a : m.Action) : ↥H := a.val.1
def index (a : m.Action) : Table S n := a.val.2
def changed (a : m.Action) : Finset ↥S := changes inj P a.val
def weight (a : m.Action) : ℝ := pairWeight q m.π a.val
def frequency (a : m.Action) : ℝ := m.π.prob (m.index a)

theorem spec (a : m.Action) :
    0 < q.prob (m.row a) ∧ 0 < m.frequency a ∧
    m.test (m.index a) ∈ m.changed a ∧ Disjoint P (m.changed a) :=
  action_spec inj P q m.π m.test a.property

theorem unique (a b : m.Action) (r : m.row a = m.row b) (i : m.index a = m.index b) :
    a = b := Subtype.ext (Prod.ext r i)

theorem weight_pos (a : m.Action) : 0 < m.weight a :=
  mul_pos (m.spec a).1 (m.spec a).2.1

theorem positive (a : m.Action) : 0 < D * m.frequency a :=
  mul_pos m.pos (m.spec a).2.1

theorem frequency_small (i : Table S n) : D * m.π.prob i ≤ 8 * ζ := by
  have h := Loads.index_bound inj P q m.bound i (m.test i) (m.witness i)
  rw [← mul_div_assoc, le_div_iff₀ m.pos, mul_comm] at h
  exact h

theorem width (a : m.Action) : D * m.frequency a < 1 / 4 := by
  have bound : D * m.frequency a ≤ 8 * ζ := m.frequency_small _
  linarith only [bound, m.small]

theorem total : 1 / 8 ≤ ∑ a, m.weight a ∧ (∑ a, m.weight a) ≤ 1 := by
  unfold weight
  rw [sum_coe_sort]
  exact ⟨action_lower inj P q m.π m.test m.witness, action_upper inj P q m.π m.test⟩

def uses (a : m.Action) : Finset (↥S ⊕ ↥H) :=
  insert (Sum.inr (m.row a)) ((m.changed a).image Sum.inl)

theorem uses_row (a : m.Action) (h : ↥H) :
    Sum.inr h ∈ m.uses a ↔ m.row a = h := by simp [uses, eq_comm]

theorem uses_col (a : m.Action) (x : ↥S) :
    Sum.inl x ∈ m.uses a ↔ x ∈ m.changed a := by simp [uses]

def capacity (q : Law ↥H) (D : ℝ) : ↥S ⊕ ↥H → ℝ
  | .inl _ => 1 / D
  | .inr h => if 0 < q.prob h then 32768 * q.prob h else 1

include m in
theorem capacity_pos (x : ↥S ⊕ ↥H) : 0 < capacity q D x := by
  cases x with
  | inl s => exact one_div_pos.mpr m.pos
  | inr h =>
    simp only [capacity]
    split
    · exact mul_pos (by norm_num) (by assumption)
    · exact zero_lt_one

theorem column_load (x : ↥S) : load m.uses m.weight (.inl x) ≤ ζ / D := by
  simp only [load, m.uses_col, changed, weight]
  rw [sum_coe_sort (actions inj P q m.π m.test)
    (fun a => if x ∈ changes inj P a then pairWeight q m.π a else 0)]
  exact action_load inj P q m.π m.test m.bound x

theorem row_load (h : ↥H) : load m.uses m.weight (.inr h) ≤ q.prob h := by
  simp only [load, m.uses_row, row, weight]
  rw [sum_coe_sort (actions inj P q m.π m.test)
    (fun a => if a.1 = h then pairWeight q m.π a else 0)]
  calc
    _ ≤ ∑ a : ↥H × Table S n, if a.1 = h then pairWeight q m.π a else 0 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => by
        split
        · exact mul_nonneg (q.nonneg _) (m.π.nonneg _)
        · exact le_rfl
    _ = q.prob h := by
      rw [Fintype.sum_prod_type_right]
      simp [pairWeight, ← mul_sum, m.π.total]

theorem relative_load (x : ↥S ⊕ ↥H) :
    load m.uses m.weight x ≤ 1 / 32768 * capacity q D x := by
  cases x with
  | inl s =>
    apply (m.column_load s).trans
    rw [capacity, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right m.small m.pos.le
  | inr h =>
    apply (m.row_load h).trans
    rw [capacity]
    split
    · exact le_of_eq (by ring)
    · linarith

abbrev Solution := Profile m.Action (↥S ⊕ ↥H) (Finset m.Action)

def probability (z : m.Solution) := Modes.prob m.index z.1
def quotes (z : m.Solution) := quote Modes.active m.weight z.1
def loss (z : m.Solution) := meanLoss m.uses Modes.active (m.probability z) z.1 z.2

structure Selected (z : m.Solution) : Prop where
  fixed : update m.uses Modes.active m.weight m.frequency (capacity q D) D (1 / 8)
    (fun r w => Modes.prob m.index r w) z = z
  box : InBox m.frequency D z
  nonneg : ∀ w, 0 ≤ m.probability z w
  normalized : ∑ w, m.probability z w = 1
  marginal : ∀ a, (∑ w, if Modes.active w a then m.probability z w else 0) = z.1 a

theorem select : ∃ z : m.Solution, m.Selected z := by
  obtain ⟨z, fixed, box, nn, norm, marginal⟩ :=
    Modes.select m.index m.positive m.width m.uses m.weight (capacity q D) (1 / 8)
  exact ⟨z, fixed, box, nn, norm, marginal⟩

namespace Selected

variable {m} {z : m.Solution} (sel : m.Selected z)

include sel

theorem price (w : Finset m.Action) :
    PriceFixed m.uses (m.quotes z w) (capacity q D) (z.2 w) :=
  (simultaneous m.width sel.fixed).1 w

theorem rate (a : m.Action) :
    D * m.frequency a ≤ z.1 a ∧ z.1 a ≤ 1 / 4 ∧
      (z.1 a = D * m.frequency a → m.loss z a ≤ 1 / 8) ∧
      (D * m.frequency a < z.1 a → z.1 a < 1 / 4 → m.loss z a = 1 / 8) ∧
      (z.1 a = 1 / 4 → 1 / 8 ≤ m.loss z a) :=
  rate_cases (m.width a) ((simultaneous m.width sel.fixed).2 a)

theorem positive_rate (a : m.Action) : 0 < z.1 a :=
  (m.positive a).trans_le (sel.box.1 a).1

theorem quote_nonneg (w : Finset m.Action) (a : m.Action) : 0 ≤ m.quotes z w a := by
  unfold quotes quote
  split
  · exact div_nonneg (m.weight_pos a).le (sel.positive_rate a).le
  · exact le_rfl

theorem expected : (∑ w, m.probability z w * ∑ a, m.quotes z w a) = ∑ a, m.weight a :=
  expected_quotes sel.positive_rate sel.marginal

theorem mode (w : Finset m.Action) :
    let u := retained m.uses (m.quotes z w) (z.2 w)
    (∀ x, 0 ≤ z.2 w x ∧ z.2 w x < 1) ∧
    (∀ x, load m.uses u x ≤ capacity q D x) ∧
    (∀ x, 0 < z.2 w x → load m.uses u x = capacity q D x) ∧
    4 * (∑ x, capacity q D x * z.2 w x) ≤ ∑ a, m.quotes z w a :=
  mode_conclusions m.positive m.width (fun a => (m.weight_pos a).le)
    m.capacity_pos sel.fixed w

theorem top :
    (∑ a with z.1 a = 1 / 4, m.weight a) ≤ (∑ a, m.weight a) / 4096 := by
  have h := top_mass m.positive m.width (fun a => (m.weight_pos a).le)
    m.capacity_pos (by norm_num : (0 : ℝ) ≤ 1 / 32768)
    m.relative_load sel.fixed sel.nonneg sel.marginal
  linarith only [h]

theorem away_from_top : 4095 / 32768 ≤ ∑ a with z.1 a ≠ 1 / 4, m.weight a := by
  have split := sum_filter_add_sum_filter_not (univ : Finset m.Action)
    (fun a => z.1 a = 1 / 4) m.weight
  linarith only [split, sel.top, m.total.1]

theorem null_price (w : Finset m.Action) (h : ↥H) (hz : q.prob h = 0) :
    z.2 w (.inr h) = 0 := by
  rcases ((sel.price w).range (.inr h)).1.eq_or_lt with he | hp
  · exact he.symm
  have sat := (sel.price w).saturated m.capacity_pos hp
  have empty (a : m.Action) : Sum.inr h ∉ m.uses a := by
    intro ha
    have pos := (m.spec a).1
    rw [(m.uses_row a h).mp ha, hz] at pos
    exact lt_irrefl _ pos
  simp [load, empty, capacity, hz] at sat

theorem column_capacity (w : Finset m.Action) (x : ↥S) :
    (∑ a, if x ∈ m.changed a then retained m.uses (m.quotes z w) (z.2 w) a else 0)
      ≤ 1 / D := by
  simpa only [load, m.uses_col, capacity] using (sel.mode w).2.1 (.inl x)

theorem row_capacity (w : Finset m.Action) (h : ↥H) :
    (∑ a, if m.row a = h then retained m.uses (m.quotes z w) (z.2 w) a else 0)
      ≤ 32768 * q.prob h := by
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    apply le_of_eq
    apply sum_eq_zero
    intro a _
    have ne : m.row a ≠ h := by
      intro he
      have pos := (m.spec a).1
      rw [he, ← hz] at pos
      exact lt_irrefl _ pos
    exact ite_eq_right ne
  · simpa only [load, m.uses_row, capacity, ite_eq_left hp] using (sel.mode w).2.1 (.inr h)

theorem quote_limit (w : Finset m.Action) (a : m.Action) :
    m.quotes z w a ≤ q.prob (m.row a) / D := by
  unfold quotes quote
  split
  · apply (div_le_div_iff₀ (sel.positive_rate a) m.pos).mpr
    change q.prob (m.row a) * m.frequency a * D ≤ _
    rw [mul_assoc, mul_comm (m.frequency a)]
    exact mul_le_mul_of_nonneg_left (sel.rate a).1 (q.nonneg _)
  · exact div_nonneg (q.nonneg _) m.pos.le

theorem spending (w : Finset m.Action) :
    4 * ((1 / D) * ∑ x : ↥S, z.2 w (.inl x) +
      32768 * ∑ h : ↥H, q.prob h * z.2 w (.inr h)) ≤ ∑ a, m.quotes z w a := by
  have h := (sel.mode w).2.2.2
  rw [Fintype.sum_sum_type] at h
  apply le_trans _ h
  apply le_of_eq
  congr 1
  rw [mul_sum, mul_sum]
  apply congrArg₂ (· + ·)
  · rfl
  · apply sum_congr rfl
    intro i _
    rcases (q.nonneg i).eq_or_lt with hz | hp
    · simp [capacity, ← hz, sel.null_price w i hz.symm]
    · simp only [capacity, ite_eq_left hp, mul_assoc]

theorem expected_spending :
    4 * (∑ w, m.probability z w *
      ((1 / D) * ∑ x : ↥S, z.2 w (.inl x) +
        32768 * ∑ h : ↥H, q.prob h * z.2 w (.inr h))) ≤ 1 := by
  apply le_trans _ (sel.expected.le.trans m.total.2)
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (sel.spending w) (sel.nonneg w)

theorem index_capacity (w : Finset m.Action) (i : Table S n) :
    (∑ a, if m.index a = i then m.quotes z w a else 0) ≤ 1 / D := by
  calc
    _ ≤ ∑ a, if m.index a = i then q.prob (m.row a) / D else 0 := by
      apply sum_le_sum
      intro a _
      split
      · exact sel.quote_limit _ _
      · exact le_rfl
    _ ≤ ∑ a : ↥H × Table S n, if a.2 = i then q.prob a.1 / D else 0 := by
      unfold index row
      rw [sum_coe_sort (actions inj P q m.π m.test)
        (fun a => if a.2 = i then q.prob a.1 / D else 0)]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro a _ _
      split
      · exact div_nonneg (q.nonneg _) m.pos.le
      · exact le_rfl
    _ = 1 / D := by
      rw [Fintype.sum_prod_type]
      simp [div_eq_mul_inv, ← sum_mul, q.total]

end Selected

theorem charge_split (v : ↥S ⊕ ↥H → ℝ) (a : m.Action) :
    charge m.uses v a = v (.inr (m.row a)) + ∑ x ∈ m.changed a, v (.inl x) := by
  have fresh : Sum.inr (m.row a) ∉ (m.changed a).image (Sum.inl : ↥S → ↥S ⊕ ↥H) := by
    simp
  unfold charge uses
  rw [sum_insert fresh, sum_image]
  exact Sum.inl_injective.injOn

def law {z : m.Solution} (sel : m.Selected z) : Law (Finset m.Action) :=
  ⟨m.probability z, sel.nonneg, sel.normalized⟩

end Data

theorem weighted_to_selected (hn : S.Nonempty) (hd : 0 < D) (hz : ζ ≤ 1 / 32768)
    (acc : (model H S).Accurate q (1 / 32)) (w : Weighted inj P q n (ζ / D)) :
    (∃ V : Finset ↥S, V.card ≤ n ∧ OnMenu H rank (P ∪ V)) ∨
      ∃ (m : Data inj P q n D ζ) (z : m.Solution), m.Selected z ∧
        (∑ a with z.1 a = 1 / 4, m.weight a) ≤ (∑ a, m.weight a) / 4096 ∧
        4095 / 32768 ≤ ∑ a with z.1 a ≠ 1 / 4, m.weight a := by
  rcases menu_or_actions inj P q hn acc w with good | ⟨π, test, bound, hit, _⟩
  · exact Or.inl good
  · let m : Data inj P q n D ζ := ⟨π, test, bound, hit, hd, hz⟩
    obtain ⟨z, sel⟩ := m.select
    exact Or.inr ⟨m, z, sel, sel.top, sel.away_from_top⟩

end
end SampleCompression.ActionMarket
