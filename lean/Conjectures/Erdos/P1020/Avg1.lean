import Conjectures.Erdos.P1020.Layer10
import Conjectures.Erdos.P1020.Found3

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Averages.Words
section
open Finset EMC
noncomputable section
namespace Erdos1020.Averages
open Checker.Moment (ins merge push bump)
variable {α : Type*} [DecidableEq α] (c : α → ℝ)
def M (a : ℕ) (X : Finset α) : ℝ := ∑ i ∈ X, c i ^ a
def word (w : List ℕ) (X : Finset α) : ℝ := (w.map fun a => M c a X).prod
def dsum : List ℕ → Finset α → ℝ
  | [], _ => 1
  | a :: h, S => ∑ i ∈ S, c i ^ a * dsum h (S.erase i)
theorem ins_perm (a : ℕ) (w : List ℕ) : (ins a w).Perm (a :: w) := by
  induction w with
  | nil => exact .refl _
  | cons b w ih =>
    rw [ins]
    cases Nat.ble a b with
    | true => exact .refl _
    | false => exact (ih.cons b).trans (.swap a b w)
theorem merge_perm (w v : List ℕ) : (merge w v).Perm (w ++ v) := by
  induction w with
  | nil => exact .refl _
  | cons a w ih => exact (ins_perm a _).trans (ih.cons a)
variable {c}
omit [DecidableEq α] in
theorem word_perm {w v : List ℕ} (h : w.Perm v) (X : Finset α) : word c w X = word c v X :=
  (h.map _).prod_eq
omit [DecidableEq α] in
@[simp] theorem word_nil (X : Finset α) : word c [] X = 1 := rfl
omit [DecidableEq α] in
@[simp] theorem word_cons (a : ℕ) (w : List ℕ) (X : Finset α) : word c (a :: w) X = M c a X * word c w X :=
  List.prod_cons
omit [DecidableEq α] in
@[simp] theorem word_ins (a : ℕ) (w : List ℕ) (X : Finset α) : word c (ins a w) X = M c a X * word c w X :=
  word_perm (ins_perm a w) X
omit [DecidableEq α] in
@[simp] theorem word_merge (w v : List ℕ) (X : Finset α) : word c (merge w v) X = word c w X * word c v X := by
  rw [word_perm (merge_perm w v), word, List.map_append, List.prod_append]; rfl
omit [DecidableEq α] in
theorem word_push {j : ℕ} (hj : j ≠ 0) (w : List ℕ) (X : Finset α) :
    word c (push j w) X = M c j X * word c w X := by
  have e : Nat.beq j 0 = false := by cases j <;> first | rfl | exact absurd rfl hj
  rw [push, e]
  exact word_ins j w X
@[simp] theorem push_zero (w : List ℕ) : push 0 w = w := rfl
theorem dsum_perm {h k : List ℕ} (p : h.Perm k) : ∀ S : Finset α, dsum c h S = dsum c k S := by
  induction p with
  | nil => intro S; rfl
  | cons a _ ih => intro S; exact sum_congr rfl fun i _ => by rw [ih]
  | swap a b h =>
    intro S
    simp only [dsum, mul_sum]
    rw [sum_comm' (t' := S) (s' := fun j => S.erase j) (by
      intro i j; simp only [mem_erase]; tauto)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [erase_right_comm]; ring
  | trans _ _ ih₁ ih₂ => intro S; exact (ih₁ S).trans (ih₂ S)
@[simp] theorem dsum_ins (a : ℕ) (h : List ℕ) (S : Finset α) : dsum c (ins a h) S = dsum c (a :: h) S :=
  dsum_perm (ins_perm a h) S
theorem M_erase {S : Finset α} {i : α} (hi : i ∈ S) (a : ℕ) : M c a S = c i ^ a + M c a (S.erase i) :=
  (add_sum_erase S (fun i => c i ^ a) hi).symm
theorem M_mul_dsum (a : ℕ) (h : List ℕ) : ∀ S : Finset α, M c a S * dsum c h S =
    dsum c (a :: h) S + ((bump a h).map fun z => dsum c z S).sum := by
  induction h with
  | nil => intro S; simp [dsum, bump, M]
  | cons b h ih =>
    intro S
    have e (i : α) (hi : i ∈ S) : M c a S * (c i ^ b * dsum c h (S.erase i)) =
        c i ^ (b + a) * dsum c h (S.erase i) + c i ^ b * dsum c (a :: h) (S.erase i) +
          ((bump a h).map fun z => c i ^ b * dsum c z (S.erase i)).sum := by
      rw [List.sum_map_mul_left, M_erase hi, pow_add]
      linear_combination c i ^ b * ih (S.erase i)
    have s (l : List (List ℕ)) : ∑ i ∈ S, (l.map fun z => c i ^ b * dsum c z (S.erase i)).sum =
        (l.map fun z => dsum c (ins b z) S).sum := by
      induction l with
      | nil => simp
      | cons z l il =>
        simp only [List.map_cons, List.sum_cons, sum_add_distrib, il, dsum_ins]
        rfl
    rw [show dsum c (b :: h) S = ∑ i ∈ S, c i ^ b * dsum c h (S.erase i) from rfl, mul_sum,
      sum_congr rfl e, sum_add_distrib, sum_add_distrib, s, bump, List.map_cons, List.sum_cons,
      List.map_map, dsum_ins, dsum_perm (.swap b a h)]
    change dsum c ((b + a) :: h) S + dsum c (b :: a :: h) S + _ = _
    rw [show Nat.add b a = b + a from rfl]
    simp only [Function.comp_def]
    ring
def prob (r s j : ℕ) : ℝ := ∏ i ∈ range j, ((r : ℝ) - i) / ((s : ℝ) - i)
theorem prob_succ' {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (j : ℕ) :
    prob r s (j + 1) = r / s * prob (r - 1) (s - 1) j := by
  rw [prob, prod_range_succ', mul_comm, prob]
  congr 1
  · simp
  · refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub hr, Nat.cast_sub hs]
    push_cast
    congr 1 <;> ring
theorem avg_sum_erase {S : Finset α} {r : ℕ} (hr : 1 ≤ r) (hS : r ≤ S.card) (φ : α → Finset α → ℝ) :
    avg (layer r S) (fun X => ∑ i ∈ X, φ i (X.erase i)) =
      (r : ℝ) / S.card * ∑ i ∈ S, avg (layer (r - 1) (S.erase i)) (φ i) := by
  have e : ∑ X ∈ layer r S, ∑ i ∈ X, φ i (X.erase i) =
      ∑ i ∈ S, ∑ Z ∈ layer (r - 1) (S.erase i), φ i Z := by
    simp only [sum_sigma']
    refine sum_nbij' (fun p => ⟨p.2, p.1.erase p.2⟩) (fun p => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨X, i⟩ h
      simp only [mem_sigma, mem_powersetCard] at h ⊢
      exact ⟨h.1.1 h.2, erase_subset_erase _ h.1.1, by rw [card_erase_of_mem h.2, h.1.2]⟩
    · rintro ⟨i, Z⟩ h
      simp only [mem_sigma, mem_powersetCard] at h ⊢
      have hi : i ∉ Z := fun hi => notMem_erase i S (h.2.1 hi)
      exact ⟨⟨insert_subset h.1 (h.2.1.trans (erase_subset _ _)), by
        rw [card_insert_of_notMem hi, h.2.2]; omega⟩, mem_insert_self _ _⟩
    · rintro ⟨X, i⟩ h
      simp only [mem_sigma] at h
      simp only [insert_erase h.2]
    · rintro ⟨i, Z⟩ h
      simp only [mem_sigma, mem_powersetCard] at h
      have hi : i ∉ Z := fun hi => notMem_erase i S (h.2.1 hi)
      simp only [erase_insert hi]
    · rintro ⟨X, i⟩ _; rfl
  have hc : ∀ i ∈ S, avg (layer (r - 1) (S.erase i)) (φ i) =
      (∑ Z ∈ layer (r - 1) (S.erase i), φ i Z) / ((S.card - 1).choose (r - 1) : ℕ) := by
    intro i hi
    rw [avg, card_powersetCard, card_erase_of_mem hi]
  rw [sum_congr rfl hc, ← sum_div, ← e, avg, card_powersetCard]
  have h := Nat.add_one_mul_choose_eq (S.card - 1) (r - 1)
  rw [Nat.sub_add_cancel hr,
    Nat.sub_add_cancel (hr.trans hS)] at h
  have h : (S.card : ℝ) * ((S.card - 1).choose (r - 1) : ℕ) = (S.card.choose r : ℕ) * r := by exact_mod_cast h
  have s0 : (S.card : ℝ) ≠ 0 := by have := hr.trans hS; positivity
  have r0 : (r : ℝ) ≠ 0 := by positivity
  have p₁ : ((S.card.choose r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hS).ne'
  have p₂ : (((S.card - 1).choose (r - 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.sub_le_sub_right hS 1)).ne'
  field_simp
  linear_combination (∑ X ∈ layer r S, ∑ i ∈ X, φ i (X.erase i)) * h
theorem avg_dsum (h : List ℕ) : ∀ {S : Finset α} {r : ℕ}, r ≤ S.card →
    avg (layer r S) (dsum c h) = prob r S.card h.length * dsum c h S := by
  induction h with
  | nil =>
    intro S r hS
    have ne : (layer r S).Nonempty := powersetCard_nonempty.2 hS
    simp only [dsum, List.length_nil, prob, range_zero, prod_empty, mul_one]
    exact avg_const ne 1
  | cons a h ih =>
    intro S r hS
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have : prob 0 S.card (a :: h).length = 0 := by
        rw [prob, List.length_cons, prod_range_succ']; simp
      rw [this, zero_mul, avg]; simp [layer, dsum]
    refine (avg_sum_erase hr hS fun i Z => c i ^ a * dsum c h Z).trans ?_
    rw [List.length_cons, prob_succ' hr (Nat.le_trans hr hS), mul_assoc, dsum, mul_sum _ _ (prob _ _ _)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hc : (S.erase i).card = S.card - 1 := card_erase_of_mem hi
    rw [avg_mul_left, ih (by rw [hc]; exact Nat.sub_le_sub_right hS 1), hc]
    ring
end Erdos1020.Averages
end
end

-- Averages.Deletions
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker.Moment (ins push)
variable {n m r : ℕ} {c : Fin n → ℝ} {F G : Row n → Row n → ℝ} {w v : List ℕ}
def del (c : Fin n → ℝ) (j : ℕ) (X Y : Row n) : ℝ := M c j X - M c j Y
def weight (r j : ℕ) : ℝ := if j = 0 then 1 else r
def ed (r : ℕ) (c : Fin n → ℝ) (F : Row n → Row n → ℝ) (w v : List ℕ) (j : ℕ) : ℝ :=
  weight r j * JointAvg r fun X Y => F X Y * word c w X * word c v Y * del c j X Y
theorem deletion {X Y : Row n} (hr : 1 ≤ r) (hX : X ∈ space r (Fin n)) (hY : Y ∈ layer (r - 1) X) :
    ∃ i ∈ X, Y = X.erase i := by
  obtain ⟨sub, sz⟩ := mem_powersetCard.1 hY
  have xz := (mem_powersetCard.1 hX).2
  obtain ⟨i, hi⟩ := card_eq_one.1 (show (X \ Y).card = 1 by rw [card_sdiff_of_subset sub]; omega)
  refine ⟨i, sdiff_subset (hi ▸ mem_singleton_self i), ?_⟩
  rw [← sdiff_singleton_eq_erase, ← hi, Finset.sdiff_sdiff_eq_self sub]
theorem del_erase {X : Row n} {i : Fin n} (hi : i ∈ X) (j : ℕ) : del c j X (X.erase i) = c i ^ j := by
  rw [del, M_erase hi]; ring
theorem joint_congr {F G : Row n → Row n → ℝ} (hr : 1 ≤ r)
    (h : ∀ X ∈ space r (Fin n), ∀ i ∈ X, F X (X.erase i) = G X (X.erase i)) :
    JointAvg r F = JointAvg r G :=
  avg_congr fun X hX => avg_congr fun Y hY => by
    obtain ⟨i, hi, rfl⟩ := deletion hr hX hY
    exact h X hX i hi
theorem joint_add (F G : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => F X Y + G X Y) = JointAvg r F + JointAvg r G := by
  simp only [JointAvg, avg_add]
theorem joint_smul (a : ℝ) (F : Row n → Row n → ℝ) :
    JointAvg r (fun X Y => a * F X Y) = a * JointAvg r F := by
  simp only [JointAvg, avg_mul_left]
theorem ed_congr (hr : 1 ≤ r) (h : ∀ X ∈ space r (Fin n), ∀ i ∈ X, F X (X.erase i) = G X (X.erase i))
    (j : ℕ) : ed r c F w v j = ed r c G w v j := by
  unfold ed
  congr 1
  exact joint_congr hr fun X hX i hi => by rw [h X hX i hi]
theorem ed_add (j : ℕ) : ed r c (fun X Y => F X Y + G X Y) w v j = ed r c F w v j + ed r c G w v j := by
  simp only [ed, ← mul_add, ← joint_add]
  congr 2; funext X Y; ring
theorem ed_smul (a : ℝ) (j : ℕ) : ed r c (fun X Y => a * F X Y) w v j = a * ed r c F w v j := by
  rw [ed, ed, show (fun X Y => a * F X Y * word c w X * word c v Y * del c j X Y) =
    fun X Y => a * (F X Y * word c w X * word c v Y * del c j X Y) by funext X Y; ring, joint_smul]
  ring
theorem ed_sub (j : ℕ) : ed r c (fun X Y => F X Y - G X Y) w v j = ed r c F w v j - ed r c G w v j := by
  have h := ed_add (r := r) (c := c) (F := F) (G := fun X Y => -1 * G X Y) (w := w) (v := v) j
  rw [ed_smul] at h
  rw [sub_eq_add_neg, ← neg_one_mul, ← h]
  congr 1; funext X Y; ring
def unit (r j : ℕ) : ℝ := if j = 0 then 1 / (r : ℝ) else 1
theorem weight_unit (hr : 1 ≤ r) {a : ℕ} (ha : a ≠ 0) (j : ℕ) : unit r j * weight r (j + a) = weight r j := by
  have : (r : ℝ) ≠ 0 := by positivity
  rcases eq_or_ne j 0 with rfl | hj
  · simp [unit, weight, ha, this]
  · simp [unit, weight, hj]
theorem ed_lower_letter (hr : 1 ≤ r) {a : ℕ} (ha : a ≠ 0) (j : ℕ) :
    ed r c F (a :: w) v j = ed r c F w (ins a v) j + unit r j * ed r c F w v (j + a) := by
  simp only [ed]
  rw [← mul_assoc, weight_unit hr ha, ← mul_add, ← joint_add]
  congr 1
  refine joint_congr hr fun X _ i hi => ?_
  rw [del_erase hi, del_erase hi, word_cons, word_ins, M_erase hi, pow_add]; ring
theorem ed_upper_letter (hr : 1 ≤ r) {a : ℕ} (ha : a ≠ 0) (j : ℕ) :
    ed r c F w (a :: v) j = ed r c F (ins a w) v j - unit r j * ed r c F w v (j + a) := by
  have h := ed_lower_letter (c := c) (F := F) (w := w) (v := v) hr ha j
  rw [show ed r c F (ins a w) v j = ed r c F (a :: w) v j by simp only [ed, word_ins, word_cons], h]
  rw [show ed r c F w (ins a v) j = ed r c F w (a :: v) j by simp only [ed, word_ins, word_cons]]
  ring
theorem ed_upper (hr : 1 ≤ r) (f : Row n → ℝ) (w : List ℕ) (j : ℕ) :
    ed r c (fun X _ => f X) w [] j = mean r fun X => f X * word c (push j w) X := by
  have r0 : (r : ℝ) ≠ 0 := by positivity
  rw [ed, JointAvg, ← avg_mul_left]
  refine avg_congr fun X hX => ?_
  have sz := (mem_powersetCard.1 hX).2
  have e : avg (layer (r - 1) X) (fun Y => del c j X Y) = M c j X / r := by
    have h := avg_sum_erase (S := X) (r := 1) le_rfl (by omega) (fun i _ => c i ^ j)
    have g : avg (layer (r - 1) X) (fun Y => del c j X Y) = avg (layer 1 X) (fun I => M c j I) := by
      rw [← complement (s := X) (r := r - 1) (t := 1) (by omega)]
      refine avg_congr fun Y hY => ?_
      rw [del, M, M, ← sum_sdiff (mem_powersetCard.1 hY).1]; simp [M]
    rw [g]
    refine h.trans ?_
    rw [sz, Nat.sub_self]
    have : ∑ i ∈ X, avg (layer 0 (X.erase i)) (fun _ => c i ^ j) = M c j X :=
      sum_congr rfl fun i _ => by rw [avg_const (powersetCard_nonempty.2 (Nat.zero_le _))]
    rw [this, Nat.cast_one, one_div, div_eq_inv_mul]
  simp only [word_nil, mul_one]
  rw [avg_mul_left, e]
  rcases eq_or_ne j 0 with rfl | hj
  · have : M c 0 X = r := by simp [M, sz]
    rw [this, push_zero, weight, ite_eq_left rfl]; field_simp
  · rw [word_push hj, weight, ite_eq_right hj]; field_simp
theorem ed_lower (hr : 1 ≤ r) (hn : r ≤ n) (f : Row n → ℝ) (v : List ℕ) :
    ed r c (fun _ Y => f Y) [] v 0 = mean (r - 1) fun Y => f Y * word c v Y := by
  rw [ed, couples hr hn, weight, ite_eq_left rfl, one_mul]
  refine avg_congr fun Y hY => ?_
  have room : 1 ≤ Yᶜ.card := by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hY).2]; omega
  rw [← extend_constant room (f Y * word c v Y)]
  refine avg_congr fun I hI => ?_
  obtain ⟨sub, sz⟩ := mem_powersetCard.1 hI
  have d : Disjoint Y I := subset_compl_iff_disjoint_left.1 sub
  have : del c 0 (Y ∪ I) Y = 1 := by
    simp [del, M, card_union_of_disjoint d, sz]
  change f Y * word c [] (Y ∪ I) * word c v Y * del c 0 (Y ∪ I) Y = f Y * word c v Y
  rw [this, word_nil]; ring
theorem ed_lower_power (hr : 1 ≤ r) (hm : 1 ≤ m) (pop : n = (m + 1) * r - 1) (f : Row n → ℝ)
    (v : List ℕ) {j : ℕ} (hj : j ≠ 0) :
    ed r c (fun _ Y => f Y) [] v j = M c j univ / m * (mean (r - 1) fun Y => f Y * word c v Y) -
      1 / m * mean (r - 1) fun Y => f Y * word c (ins j v) Y := by
  have hmr : 1 * r ≤ m * r := Nat.mul_le_mul_right r hm
  rw [Nat.add_mul, one_mul] at pop
  have hn : r ≤ n := by omega
  have r0 : (r : ℝ) ≠ 0 := by positivity
  have m0 : (m : ℝ) ≠ 0 := by positivity
  rw [ed, couples hr hn, weight, ite_eq_right hj, mean, mean, ← avg_mul_left, ← avg_mul_left, ← avg_mul_left,
    ← avg_sub]
  refine avg_congr fun Y hY => ?_
  have size : Yᶜ.card = m * r := by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hY).2]; omega
  have e : extend Y (fun X => f Y * word c [] X * word c v Y * del c j X Y) =
      f Y * word c v Y * (extend Y (lin fun i => c i ^ j) - M c j Y) := by
    have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.2 (by omega)
    unfold extend
    rw [← avg_const ne (M c j Y), ← avg_sub, ← avg_mul_left]
    exact avg_congr fun I _ => by simp [del, M, lin]
  rw [e, extend_lin (by omega), size, word_ins]
  have s : lin (fun i => c i ^ j) Yᶜ = M c j univ - M c j Y := sum_outside (fun i => c i ^ j) Y
  rw [s, show lin (fun i => c i ^ j) Y = M c j Y from rfl]
  push_cast
  field_simp
  ring
end Erdos1020.Averages
end
end

-- Averages.World
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
section
variable {κ : Type} (V : κ → ℝ)
@[simp] theorem value_key (k : κ) : (Rule.key k).value V = V k := rfl
@[simp] theorem value_add (a b : Rule κ) : (a + b).value V = a.value V + b.value V := rfl
@[simp] theorem value_mul (a b : Rule κ) : (a * b).value V = a.value V * b.value V := rfl
@[simp] theorem value_inv (a : Rule κ) : (Rule.inv a).value V = (a.value V)⁻¹ := rfl
@[simp] theorem value_nat (n : ℕ) : (Rule.nat n).value V = n := by simp [Rule.nat, Rule.value]
@[simp] theorem value_frac (n d : ℕ) : (Rule.frac n d).value V = n / d := by simp [Rule.frac, Rule.value]
@[simp] theorem value_one : (1 : Rule κ).value V = 1 := (value_nat V 1).trans Nat.cast_one
@[simp] theorem value_zero : (0 : Rule κ).value V = 0 := (value_nat V 0).trans Nat.cast_zero
@[simp] theorem value_ofNat (n : ℕ) [n.AtLeastTwo] : (ofNat(n) : Rule κ).value V = ofNat(n) :=
  value_nat V n
@[simp] theorem value_neg (a : Rule κ) : (-a).value V = -a.value V := by
  change ((-(1 : ℕ) : ℤ) : ℝ) / (1 : ℕ) * a.value V = _
  simp
@[simp] theorem value_sub (a b : Rule κ) : (a - b).value V = a.value V - b.value V := by
  change a.value V + (-b).value V = _
  rw [value_neg]; ring
@[simp] theorem value_sum {α : Type} (f : α → Rule κ) (l : List α) :
    (Rule.sumOf f l).value V = (l.map fun a => (f a).value V).sum := by
  induction l with
  | nil => exact value_zero V
  | cons a l ih => rw [Rule.sumOf, value_add, ih, List.map_cons, List.sum_cons]
theorem value_sel (b : Bool) (s t : Rule κ) : (sel b s t).value V = sel b (s.value V) (t.value V) := by
  cases b <;> rfl
end
structure World where
  n : ℕ
  m : ℕ
  r : ℕ
  G : Family n
  H : Row n → ℝ
  h : ℝ
  input : ℕ → ℝ
  hm : 2 ≤ m
  hr : 3 ≤ r
  pop : n = (m + 1) * r - 1
  pair : FixedLayer.Balanced (m + 1) r G H
  pos : 0 < h
namespace World
variable (w : World)
def P (X : Row w.n) : ℝ := FixedLayer.upFail w.G X
def Q (Y : Row w.n) : ℝ := FixedLayer.lowFail w.H Y
def T (X : Row w.n) : ℝ := FixedLayer.mix w.m w.r w.G w.H X
def S (X : Row w.n) : ℝ := FixedLayer.curve w.m w.r w.G w.H X
def gate (X : Row w.n) : ℝ := FixedLayer.gate w.m w.r w.G w.H X
def c (i : Fin w.n) : ℝ := FixedLayer.mark w.m w.r w.G w.H w.h i
def A : ℝ := upWeight w.m w.r
def B : ℝ := lowWeight w.m w.r
def x : ℝ := 1 / (w.m : ℝ)
def y : ℝ := 1 / (w.r : ℝ)
def N : ℝ := 1 + w.x - w.x * w.y
def d : ℝ := 1 - w.x * w.y
def lam : ℝ := w.h / kap w.n w.r
def tau : ℝ := FixedLayer.tail w.m w.r w.G w.H
def mu : ℝ := FixedLayer.middle w.m w.r w.G w.H
def e : ℝ := excess w.r w.G w.H
abbrev wd (v : Word) (X : Row w.n) : ℝ := word w.c v X
def two : Fn → Row w.n → Row w.n → ℝ
  | .H => fun _ Y => w.Q Y
  | .P => fun X _ => w.P X
  | .R => fun X Y => w.A * w.P X + w.B * w.Q Y
  | .one => fun _ _ => 1
  | .D => fun X Y => w.Q Y - w.P X
  | .h => fun _ Y => 1 - w.Q Y
def col (c : Col) (X : Row w.n) : ℝ :=
  avg (layer (w.r - 1) X) fun Y => w.two c.1 X Y * w.wd (upper c.1 c.2) X * w.wd (lower c.1 c.2) Y
def edge (k : Fn) (v u : Word) (j : ℕ) : ℝ := ed w.r w.c (w.two k) v u j
def edgeOf (g : Row w.n → ℝ) (k : Fn) (v u : Word) (j : ℕ) : ℝ :=
  ed w.r w.c (fun X Y => w.two k X Y * g X) v u j
def bent (X : Row w.n) : ℝ := w.T X - w.mu + w.lam * (M w.c 1 X - 1 / w.N)
def pr (z : ℝ) (j : ℕ) : ℝ := ∏ i ∈ range j, (1 - i * w.y) / (z - i * (w.x * w.y))
def size : ℕ → ℝ
  | 0 => w.N
  | 1 => w.d
  | _ => 1
def off (k : Fn) (h v : Word) : ℝ := w.x ^ h.length * match k with
  | .H => mean (w.r - 1) fun Y => w.Q Y * w.wd v Y * dsum w.c h (univ \ Y)
  | k => mean w.r fun X => w.col (k, v) X * dsum w.c h (univ \ X)
def far (k : Fn) (h u v : Word) : ℝ :=
  let g := fun Z => dsum w.c h Z * w.wd u Z
  match k with
  | .H => mean (w.r - 1) fun Y => w.Q Y * w.wd v Y * K w.r univ g Y
  | k => mean w.r fun X => w.col (k, v) X * K w.r univ g X
def left (z : Word) (X Y : Row w.n) : ℝ :=
  (z.map fun i => 2 * (w.x * M w.c i univ) - M w.c i X - M w.c i Y).prod
def apart (b : Bool) (v u z : Word) : ℝ :=
  mean w.r fun X => sel b (w.P X) 1 * w.wd v X * K w.r univ (nested (w.r - 1) fun Y =>
    w.Q Y * w.wd u Y * w.left z X Y) X
def pairs (s : ℕ) (g : Row w.n → ℝ) (v u : Word) (i j : ℕ) : ℝ :=
  mean s fun X => (∑ a ∈ X, ∑ b ∈ Xᶜ, g X * w.wd v (X.erase a) * w.wd u X * w.c a ^ i * w.c b ^ j) / w.n
def scalar : Sc → ℝ
  | .n => w.N
  | .R => 1 - w.y
  | .d => w.d
  | .theta => (w.m : ℝ) / w.n
  | .mean => 1 / w.N
  | .rho => rate w.n w.r
  | .B => w.B
  | .A => w.A
  | .b => lowWeight (w.m + 1) w.r
  | .e => w.e
  | .p => mean w.r w.P
  | .s => mean (w.r - 1) w.Q
  | .mu => w.mu
  | .tau => w.tau
  | .mass => w.m * w.h
  | .vm => w.m * kap w.n w.r
  | .lam => w.lam
  | .v1 => linearGram w.r w.T w.T
  | .a2 => FixedLayer.capTwo w.n w.r
  | .a3 => FixedLayer.capThree w.n w.r
  | .var => varLimit w.n w.m w.r w.e (mean (w.r - 1) w.H)
  | _ => 0
def V₀ : Key → ℝ
  | .inp i => w.input i
  | .sc i => w.scalar i
  | .W j => w.x * M w.c j univ
  | .u => w.e - w.y * w.input 2
  | .zp => mean w.r fun X => w.P X * w.S X ^ 2
  | .zg => w.edgeOf (fun X => w.S X ^ 2) .D [] [] 0
  | .P v => mean w.r fun X => w.P X * w.wd v X
  | .H v => mean (w.r - 1) fun Y => w.Q Y * w.wd v Y
  | .pr k j => w.pr (w.size k) j
  | .Du h => w.x ^ h.length * dsum w.c h univ
  | .Mx h v => mean w.r fun X => dsum w.c h X * w.wd v X
  | .ed f k v u j => sel f (w.edgeOf w.S k v u j) (w.edge k v u j)
  | .U k v u j => w.edgeOf w.gate k v u j
  | .C h v => w.x ^ h.length * (w.m : ℝ) ^ (2 - v.length) *
      mean w.r fun X => w.bent X * w.wd v X * dsum w.c h (univ \ X)
  | .Rs h v => mean w.r fun X => w.S X * (dsum w.c h X * w.wd v X)
  | .rP v => mean w.r fun X => w.P X * w.wd v X * w.S X
  | .rH v j => w.edgeOf w.S .H [] v j
  | .G a b => linearGram w.r (w.col a) (w.col b)
  | .F a b => FixedLayer.higherGram w.r (w.col a) (w.col b)
  | .ds a b => ip w.r (K w.r univ (w.col a)) (w.col b)
  | .sp k v u i j => match k with
    | .P => w.pairs w.r w.P v u i j
    | _ => w.pairs (w.r - 1) w.Q v u i j
  | .Of k h v => w.off k h v
  | .Sg k h u v => w.far k h u v
  | .Tr b v u z => w.apart b v u z
  | _ => 0
def first : Key → Bool
  | .sc .low | .sc .vol | .sc .ypos | .sc .cov | .sc .quad => true
  | .inn _ _ | .pj _ _ | .pw _ _ | .pv _ _ _ | .sw _ _ _ | .pt _ _ => true
  | _ => false
def second : Key → Bool
  | .sc .gpos | .tl _ _ => true
  | _ => false
def V₁ (far three : Bool) (k : Key) : ℝ := sel (first k) ((rule far three k).value w.V₀) (w.V₀ k)
def V (far three : Bool) (k : Key) : ℝ :=
  sel (second k) ((rule far three k).value (w.V₁ far three)) (w.V₁ far three k)
structure Fits (far : Bool) : Prop where
  x : w.input 0 = 1 / (w.m : ℝ)
  y : w.input 1 = 1 / (w.r : ℝ)
  low : lowWeight (w.m + 1) w.r = (1 - w.y) * w.input 2 * (1 - w.y * w.input 2)⁻¹
  low' : lowWeight w.m w.r = (1 - w.y) * w.input 3 * (1 - w.y * w.input 3)⁻¹
  change : w.x * w.input 4 = lowWeight w.m w.r - lowWeight (w.m + 1) w.r
  scale : w.m * w.h = w.input 2 * (w.A + w.B * w.d) * (1 + w.x)⁻¹ +
    sel far 0 (13 / 100 * w.x * w.input 4 * (1 + w.x)⁻¹)
end World
end Erdos1020.Averages
end
end

-- Averages.Scalars
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable (w : World) {far three : Bool}
theorem m1 : 1 ≤ w.m := le_trans (by norm_num) w.hm
theorem r1 : 1 ≤ w.r := le_trans (by norm_num) w.hr
theorem r2 : 2 ≤ w.r := le_trans (by norm_num) w.hr
theorem mpos : (0 : ℝ) < w.m := by exact_mod_cast w.m1
theorem rpos : (0 : ℝ) < w.r := by exact_mod_cast w.r1
theorem mr_pos : 6 ≤ w.m * w.r := by simpa using Nat.mul_le_mul w.hm w.hr
theorem n_eq : w.n + 1 = w.m * w.r + w.r := by
  have h := w.pop
  have k := w.mr_pos
  rw [Nat.add_mul, one_mul] at h
  omega
theorem rn : w.r < w.n := by have := w.n_eq; have := w.mr_pos; omega
theorem rn2 : 2 * w.r ≤ w.n := by
  have := w.n_eq; have := Nat.mul_le_mul_right w.r w.hm; have := w.hr; omega
theorem n_real : (w.n : ℝ) = w.m * w.r + w.r - 1 := by
  have h := w.n_eq
  have : (w.n : ℝ) + 1 = w.m * w.r + w.r := by exact_mod_cast h
  linarith
theorem npos : (0 : ℝ) < w.n := by exact_mod_cast (show 0 < w.n by have := w.rn; omega)
theorem n_scale : (w.n : ℝ) = w.N * (w.m * w.r) := by
  have := w.mpos.ne'; have := w.rpos.ne'
  rw [n_real, N, x, y]; field_simp
theorem N_pos : 0 < w.N := by
  have h := w.npos
  rw [n_scale] at h
  exact pos_of_mul_pos_left h (mul_pos w.mpos w.rpos).le
theorem off_scale : ((w.n - w.r : ℕ) : ℝ) = w.d * (w.m * w.r) := by
  have := w.mpos.ne'; have := w.rpos.ne'
  rw [Nat.cast_sub w.rn.le, n_real, d, x, y]; field_simp; ring
theorem d_pos : 0 < w.d := by
  have h : (0 : ℝ) < ((w.n - w.r : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt w.rn
  rw [off_scale] at h
  exact pos_of_mul_pos_left h (mul_pos w.mpos w.rpos).le
theorem x_pos : 0 < w.x := one_div_pos.2 w.mpos
theorem y_pos : 0 < w.y := one_div_pos.2 w.rpos
theorem mx : (w.m : ℝ) * w.x = 1 := mul_one_div_cancel w.mpos.ne'
theorem ry : (w.r : ℝ) * w.y = 1 := mul_one_div_cancel w.rpos.ne'
theorem rho_eq : rate w.n w.r = w.x / w.d := by
  have := w.mpos.ne'; have := w.rpos.ne'; have := w.d_pos.ne'
  rw [rate, off_scale, x]; field_simp
theorem rho_pos : 0 < rate w.n w.r := by rw [rho_eq]; exact div_pos w.x_pos w.d_pos
theorem mean_eq : (w.r : ℝ) * (w.m / w.n) = 1 / w.N := by
  have := w.mpos.ne'; have := w.rpos.ne'; have := w.N_pos.ne'
  rw [n_scale]; field_simp
theorem n_less : w.n - 1 = w.N * (w.m * w.r) - 1 := by rw [← n_scale]
theorem kap_eq : kap w.n w.r = w.x * (w.d / (w.N * (w.N - w.x * w.y))) := by
  have h : (w.n : ℝ) - w.r = w.d * (w.m * w.r) := by rw [← off_scale, Nat.cast_sub w.rn.le]
  have hm := w.mpos.ne'; have hr := w.rpos.ne'; have := w.N_pos.ne'
  have h₁ : (w.n : ℝ) - 1 = (w.N - w.x * w.y) * (w.m * w.r) := by
    rw [sub_mul, ← n_scale]
    linear_combination (w.m * w.x) * w.ry + w.mx
  have : 0 < (w.n : ℝ) - 1 := by
    have : (1 : ℝ) < w.n := by exact_mod_cast (show 1 < w.n by have := w.rn; have := w.hr; omega)
    linarith
  have h₂ : w.N - w.x * w.y ≠ 0 := fun e => by rw [h₁, e, zero_mul] at this; exact lt_irrefl _ this
  rw [kap, h, h₁, n_scale, x]
  field_simp
theorem kap_pos : 0 < kap w.n w.r := by
  have h₀ : (w.r : ℝ) < w.n := by exact_mod_cast w.rn
  have h₁ : (1 : ℝ) < w.n := by exact_mod_cast (show 1 < w.n by have := w.rn; have := w.hr; omega)
  exact div_pos (mul_pos w.rpos (sub_pos.2 h₀)) (mul_pos w.npos (sub_pos.2 h₁))
theorem lam_ne : w.lam ≠ 0 := (div_pos w.pos w.kap_pos).ne'
theorem A_ne : w.A ≠ 0 := (up_pos w.hm w.r2).ne'
theorem AB : w.A = 1 - w.B := rfl
theorem mean_one {s : ℕ} (hs : s ≤ w.n) (a : ℝ) : mean s (fun _ : Row w.n => a) = a :=
  avg_const (powersetCard_nonempty.2 (by simpa using hs)) a
theorem p_eq : mean w.r w.P = lowWeight (w.m + 1) w.r * (1 - w.e) := by
  have h : mean w.r w.P = 1 - mean w.r (ind w.G) := by
    rw [mean, mean, ← avg_const (powersetCard_nonempty.2 (by simpa using w.rn.le) :
      (space w.r (Fin w.n)).Nonempty) (1 : ℝ), ← avg_sub]; rfl
  rw [h, w.pair.densities.1, upWeight, e]; ring
theorem s_eq : mean (w.r - 1) w.Q =
    lowWeight (w.m + 1) w.r + (1 - lowWeight (w.m + 1) w.r) * w.e := by
  have h : mean (w.r - 1) w.Q = 1 - mean (w.r - 1) w.H := by
    have : w.r - 1 ≤ w.n := by have := w.rn; omega
    rw [mean, mean, ← avg_const (powersetCard_nonempty.2 (by simpa using this) :
      (space (w.r - 1) (Fin w.n)).Nonempty) (1 : ℝ), ← avg_sub]; rfl
  rw [h, w.pair.densities.2, upWeight, e]; ring
theorem lift_eq : liftFactor w.n w.r = (1 - w.y) * w.d := by
  have := w.mpos.ne'; have := w.rpos.ne'
  have h : ((w.n - (w.r - 1) : ℕ) : ℝ) = w.m * w.r := by
    have h := w.n_eq
    have := w.hr
    exact_mod_cast (show w.n - (w.r - 1) = w.m * w.r by omega)
  rw [liftFactor, h, off_scale, Nat.cast_sub w.r1, Nat.cast_one, y]
  field_simp
section
variable (i j k : ℕ) (a b : Col) (s u v z : Word) (f : Bool) (g : Fn)
@[simp] theorem V_inp : w.V far three (.inp i) = w.input i := rfl
@[simp] theorem V_n : w.V far three (.sc .n) = w.N := rfl
@[simp] theorem V_R : w.V far three (.sc .R) = 1 - w.y := rfl
@[simp] theorem V_d : w.V far three (.sc .d) = w.d := rfl
@[simp] theorem V_theta : w.V far three (.sc .theta) = (w.m : ℝ) / w.n := rfl
@[simp] theorem V_mean : w.V far three (.sc .mean) = 1 / w.N := rfl
@[simp] theorem V_rho : w.V far three (.sc .rho) = rate w.n w.r := rfl
@[simp] theorem V_B : w.V far three (.sc .B) = w.B := rfl
@[simp] theorem V_A : w.V far three (.sc .A) = w.A := rfl
@[simp] theorem V_b : w.V far three (.sc .b) = lowWeight (w.m + 1) w.r := rfl
@[simp] theorem V_e : w.V far three (.sc .e) = w.e := rfl
@[simp] theorem V_p : w.V far three (.sc .p) = mean w.r w.P := rfl
@[simp] theorem V_s : w.V far three (.sc .s) = mean (w.r - 1) w.Q := rfl
@[simp] theorem V_mu : w.V far three (.sc .mu) = w.mu := rfl
@[simp] theorem V_tau : w.V far three (.sc .tau) = w.tau := rfl
@[simp] theorem V_mass : w.V far three (.sc .mass) = w.m * w.h := rfl
@[simp] theorem V_vm : w.V far three (.sc .vm) = w.m * kap w.n w.r := rfl
@[simp] theorem V_lam : w.V far three (.sc .lam) = w.lam := rfl
@[simp] theorem V_v1 : w.V far three (.sc .v1) = linearGram w.r w.T w.T := rfl
@[simp] theorem V_a2 : w.V far three (.sc .a2) = FixedLayer.capTwo w.n w.r := rfl
@[simp] theorem V_a3 : w.V far three (.sc .a3) = FixedLayer.capThree w.n w.r := rfl
@[simp] theorem V_var : w.V far three (.sc .var) =
    varLimit w.n w.m w.r w.e (mean (w.r - 1) w.H) := rfl
@[simp] theorem V_W : w.V far three (.W j) = w.x * M w.c j univ := rfl
@[simp] theorem V_u : w.V far three .u = w.e - w.y * w.input 2 := rfl
@[simp] theorem V_P : w.V far three (.P v) = mean w.r fun X => w.P X * w.wd v X := rfl
@[simp] theorem V_H : w.V far three (.H v) = mean (w.r - 1) fun Y => w.Q Y * w.wd v Y := rfl
@[simp] theorem V_pr : w.V far three (.pr k j) = w.pr (w.size k) j := rfl
@[simp] theorem V_Du : w.V far three (.Du s) = w.x ^ s.length * dsum w.c s univ := rfl
@[simp] theorem V_Mx : w.V far three (.Mx s v) = mean w.r fun X => dsum w.c s X * w.wd v X := rfl
@[simp] theorem V_ed : w.V far three (.ed false g u v j) = w.edge g u v j := rfl
@[simp] theorem V_ef : w.V far three (.ed true g u v j) = w.edgeOf w.S g u v j := rfl
@[simp] theorem V_U : w.V far three (.U g u v j) = w.edgeOf w.gate g u v j := rfl
@[simp] theorem V_C : w.V far three (.C s v) = w.x ^ s.length * (w.m : ℝ) ^ (2 - v.length) *
    mean w.r fun X => w.bent X * w.wd v X * dsum w.c s (univ \ X) := rfl
@[simp] theorem V_Rs : w.V far three (.Rs s v) = mean w.r fun X => w.S X * (dsum w.c s X * w.wd v X) := rfl
@[simp] theorem V_rP : w.V far three (.rP v) = mean w.r fun X => w.P X * w.wd v X * w.S X := rfl
@[simp] theorem V_rH : w.V far three (.rH v j) = w.edgeOf w.S .H [] v j := rfl
@[simp] theorem V_G : w.V far three (.G a b) = linearGram w.r (w.col a) (w.col b) := rfl
@[simp] theorem V_F : w.V far three (.F a b) = FixedLayer.higherGram w.r (w.col a) (w.col b) := rfl
@[simp] theorem V_ds : w.V far three (.ds a b) = ip w.r (K w.r univ (w.col a)) (w.col b) := rfl
@[simp] theorem V_Of : w.V far three (.Of g s v) = w.off g s v := rfl
@[simp] theorem V_Sg : w.V far three (.Sg g s u v) = w.far g s u v := rfl
@[simp] theorem V_Tr : w.V far three (.Tr f u v z) = w.apart f u v z := rfl
end
theorem H_mean : mean (w.r - 1) w.H = 1 - mean (w.r - 1) w.Q := by
  rw [s_eq, w.pair.densities.2, upWeight, e]; ring
theorem scalar_rule (fit : w.Fits far) (i : Sc) (h₁ : first (.sc i) = false) (h₂ : second (.sc i) = false) :
    w.V far three (.sc i) = (rule far three (.sc i)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  have y0 : w.input 1 = w.y := fit.y
  have d0 := w.d_pos.ne'
  have N0 := w.N_pos.ne'
  have nd : w.N - w.x * w.y = (w.N - w.x * w.y) := rfl
  cases i <;> try first | exact Bool.noConfusion h₁ | exact Bool.noConfusion h₂
  all_goals simp only [rule, Checker.Moment.scalar, sc, inp, Checker.Moment.x, Checker.Moment.y,
    Checker.Moment.W, Checker.Moment.u, value_add, value_sub, value_mul, value_inv, value_one, value_ofNat, value_frac,
    value_key, value_sel, x0, y0, V_inp, V_n, V_R, V_d, V_theta, V_mean, V_rho, V_B, V_A, V_b, V_e, V_p, V_s,
    V_mu, V_tau, V_mass, V_vm, V_lam, V_v1, V_a2, V_a3, V_var, V_W, V_u]
  case n | d => rfl
  case theta =>
    have := w.mpos.ne'; have := w.rpos.ne'
    rw [n_scale, y]; field_simp
  case mean => exact one_div _
  case rho => rw [rho_eq, div_eq_mul_inv]
  case B => exact fit.low'
  case A => rfl
  case b => exact fit.low
  case e => ring
  case p => exact w.p_eq
  case s => exact w.s_eq
  case mu => rw [fit.change]; rfl
  case tau =>
    rw [tau, FixedLayer.tail, rho_eq, FixedLayer.middle, ← sub_sub]
    have := w.x_pos.ne'
    change (lowWeight w.m w.r - lowWeight (w.m + 1) w.r - (lowWeight w.m w.r - lowWeight (w.m + 1) w.r) * w.e) /
      (w.x / w.d) = _
    rw [← fit.change]; field_simp
  case mass => cases far <;> simpa using fit.scale
  case vm => rw [kap_eq, ← mul_assoc, mx, one_mul, div_eq_mul_inv]
  case lam =>
    have := w.mpos.ne'; have := w.kap_pos.ne'
    rw [lam]; field_simp
  case v1 =>
    have := w.mpos.ne'; have := w.kap_pos.ne'
    have h := FixedLayer.linear_energy (G := w.G) (H := w.H) w.hm w.r2 w.pop w.pos.ne'
    refine h.trans ?_
    rw [lam, show FixedLayer.moment w.m w.r w.G w.H w.h 2 = w.x * M w.c 2 univ from by
      rw [FixedLayer.moment, x, one_div_mul_eq_div]; rfl]
    field_simp
  case a2 =>
    refine (FixedLayer.capTwo_form w.hm w.hr w.pop).trans ?_
    rw [div_eq_mul_inv, ← mul_assoc 2]; rfl
  case a3 =>
    refine (FixedLayer.capThree_form w.hm w.hr w.pop).trans ?_
    rw [div_eq_mul_inv, ← mul_assoc 3, ← mul_assoc]; rfl
  case var =>
    rw [varLimit, lift_eq, H_mean, s_eq, p_eq, mu, FixedLayer.middle]
    change _ = _ - (lowWeight (w.m + 1) w.r + (lowWeight w.m w.r - lowWeight (w.m + 1) w.r) * w.e) *
      (lowWeight (w.m + 1) w.r + (lowWeight w.m w.r - lowWeight (w.m + 1) w.r) * w.e)
    rw [B]
    ring
end Erdos1020.Averages.World
end
end

-- Averages.Derived
section
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
def All {κ : Type} (p : κ → Prop) : Rule κ → Prop
  | .key k => p k
  | .num _ _ _ => True
  | .add a b => All p a ∧ All p b
  | .mul a b => All p a ∧ All p b
  | .inv a => All p a
section
variable {κ : Type} (p : κ → Prop)
@[simp] theorem all_key (k : κ) : All p (.key k) ↔ p k := .rfl
@[simp] theorem all_add (a b : Rule κ) : All p (a + b) ↔ All p a ∧ All p b := .rfl
@[simp] theorem all_mul (a b : Rule κ) : All p (a * b) ↔ All p a ∧ All p b := .rfl
@[simp] theorem all_inv (a : Rule κ) : All p (.inv a) ↔ All p a := .rfl
@[simp] theorem all_nat (n : ℕ) : All p (Rule.nat n) := trivial
@[simp] theorem all_frac (n d : ℕ) : All p (Rule.frac n d) := trivial
@[simp] theorem all_one : All p 1 := trivial
@[simp] theorem all_zero : All p 0 := trivial
@[simp] theorem all_ofNat (n : ℕ) [n.AtLeastTwo] : All p (ofNat(n) : Rule κ) := trivial
@[simp] theorem all_sub (a b : Rule κ) : All p (a - b) ↔ All p a ∧ All p b :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, trivial, h.2⟩⟩
@[simp] theorem all_neg (a : Rule κ) : All p (-a) ↔ All p a := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
theorem all_sel (b : Bool) {s t : Rule κ} (hs : All p s) (ht : All p t) : All p (sel b s t) := by
  cases b <;> assumption
theorem all_sum {α : Type} (f : α → Rule κ) (l : List α) (h : ∀ a, All p (f a)) : All p (Rule.sumOf f l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a, ih⟩
theorem imp_all {p q : κ → Prop} {a : Rule κ} (h : All p a) (i : ∀ k, p k → q k) : All q a := by
  induction a with
  | key k => exact i k h
  | num _ _ _ => trivial
  | add a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb => exact ⟨iha h.1, ihb h.2⟩
  | inv a ih => exact ih h
theorem value_all {V V' : κ → ℝ} (a : Rule κ) (h : All (fun k => V k = V' k) a) : a.value V = a.value V' := by
  induction a with
  | key k => exact h
  | num _ _ _ => rfl
  | add a b iha ihb => exact congrArg₂ (· + ·) (iha h.1) (ihb h.2)
  | mul a b iha ihb => exact congrArg₂ (· * ·) (iha h.1) (ihb h.2)
  | inv a ih => exact congrArg _ (ih h)
end
namespace World
variable (w : World) {far three : Bool}
theorem level₁ {k : Key} (h : first k = false) : w.V₁ far three k = w.V₀ k := by rw [V₁, h]; rfl
theorem level₂ {k : Key} (h : second k = false) : w.V far three k = w.V₁ far three k := by rw [V, h]; rfl
def Plain (k : Key) : Prop := first k = false ∧ second k = false
theorem edRule_plain (f : Bool) (k : Fn) (v u : Word) : ∀ j, All Plain (edRule f k v u j) := by
  intro j
  have q : ∀ i : ℕ, All Plain (Moment.unit i) := fun i => all_sel _ _ ⟨rfl, rfl⟩ trivial
  cases k with
  | R => exact ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  | D => exact ⟨⟨rfl, rfl⟩, trivial, ⟨rfl, rfl⟩⟩
  | h => exact ⟨⟨rfl, rfl⟩, trivial, ⟨rfl, rfl⟩⟩
  | H =>
    cases v with
    | nil => exact all_sel _ _ ⟨rfl, rfl⟩ (all_sel _ _ ⟨rfl, rfl⟩
        ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, trivial, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)
    | cons a v => exact all_sel _ _ ⟨rfl, rfl⟩ ⟨⟨rfl, rfl⟩, q j, ⟨rfl, rfl⟩⟩
  | P | one =>
    cases u with
    | nil => exact all_sel _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    | cons a v => exact all_sel _ _ ⟨rfl, rfl⟩ ⟨⟨rfl, rfl⟩, trivial, q j, ⟨rfl, rfl⟩⟩
theorem ed_plain (k : Fn) (v u : Word) (j : ℕ) : All Plain (Moment.ed k v u j) := ⟨rfl, rfl⟩
theorem ef_plain (k : Fn) (v u : Word) (j : ℕ) : All Plain (Moment.ef k v u j) := ⟨rfl, rfl⟩
theorem sorted_plain {f : Col → Col → Key} (h : ∀ c d, Plain (f c d)) (c d : Col) : Plain (sorted f c d) := by
  unfold sorted
  cases wordLe _ _
  · exact h d c
  · exact h c d
theorem sorted_second (c d : Col) : second (sorted .G c d) = false :=
  (sorted_plain (f := .G) (fun _ _ => ⟨rfl, rfl⟩) c d).2
theorem first_plain {k : Key} (h : first k = true) : All Plain (rule far three k) := by
  cases k with
  | sc i =>
    cases i <;> try exact Bool.noConfusion h
    · exact ⟨⟨rfl, rfl⟩, by cases three <;> trivial⟩
    · simp [rule, Moment.scalar, Plain, Moment.sc, Moment.x, Moment.inp, first, second]
    · simp [rule, Moment.scalar, Plain, Moment.sc, first, second]
    · simp [rule, Moment.scalar, Plain, Moment.sc, first, second]
    · simp [rule, Moment.scalar, Plain, Moment.sc, Moment.ef, first, second]
  | inn c d =>
    obtain ⟨c, v⟩ := c
    obtain ⟨d, u⟩ := d
    cases c <;> cases d <;>
      simp [rule, innRule, Plain, Moment.sc, Moment.ed, first, second]
  | pj v c => simp [rule, Plain, Moment.ed, avgCol, first, second]
  | pw v u => simp [rule, Plain, Moment.ed, first, second]
  | pv f v j =>
    refine all_sum _ _ _ fun q => ⟨trivial, ⟨all_sel _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩, ?_⟩, trivial,
      all_sel _ _ trivial ⟨rfl, rfl⟩, ?_⟩ <;> exact all_sel _ _ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  | sw k v j => exact all_sum _ _ _ fun q => ⟨trivial, ⟨rfl, rfl⟩, trivial, ⟨rfl, rfl⟩⟩
  | pt v u => simp [rule, Plain, first, second]
  | _ => exact Bool.noConfusion h
theorem first_rule {k : Key} (h : first k = true) (h' : second k = false) :
    w.V far three k = (rule far three k).value (w.V far three) := by
  rw [level₂ w h', V₁, h]
  refine value_all _ ?_
  have := first_plain (far := far) (three := three) h
  refine imp_all this fun a ha => ?_
  rw [level₂ w ha.2, level₁ w ha.1]
theorem second_rule {k : Key} (h : second k = true) :
    w.V far three k = (rule far three k).value (w.V far three) := by
  rw [V, h]
  refine value_all _ (imp_all (p := fun k => second k = false) ?_ fun a ha => (level₂ w ha).symm)
  cases k with
  | sc i =>
    cases i <;> try exact Bool.noConfusion h
    simp [rule, Moment.scalar, Moment.sc, Moment.inp, second]
  | tl c d => exact ⟨⟨rfl, trivial, ⟨rfl, rfl⟩⟩, trivial, sorted_second c d⟩
  | _ => exact Bool.noConfusion h
end World
end Erdos1020.Averages
end
end

-- Averages.Edges
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable (w : World) {far three : Bool} (g : Row w.n → ℝ) (v u : Word) (j : ℕ)
theorem edge_eq (k : Fn) : w.edge k v u j = w.edgeOf (fun _ => 1) k v u j := by
  rw [edge, edgeOf]; congr 1; funext X Y; rw [mul_one]
theorem edge_R : w.edgeOf g .R v u j = w.A * w.edgeOf g .P v u j + w.B * w.edgeOf g .H v u j := by
  rw [edgeOf, edgeOf, edgeOf, ← ed_smul, ← ed_smul, ← ed_add]
  congr 1; funext X Y; simp only [two]; ring
theorem edge_D : w.edgeOf g .D v u j = w.edgeOf g .H v u j - w.edgeOf g .P v u j := by
  rw [edgeOf, edgeOf, edgeOf, ← ed_sub]
  congr 1; funext X Y; simp only [two]; ring
theorem edge_h : w.edgeOf g .h v u j = w.edgeOf g .one v u j - w.edgeOf g .H v u j := by
  rw [edgeOf, edgeOf, edgeOf, ← ed_sub]
  congr 1; funext X Y; simp only [two]; ring
theorem sel_eq (a b : ℕ) {α : Type} (s t : α) : sel (Nat.beq a b) s t = if a = b then s else t := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl]; simp
  · have : Nat.beq a b = false := by
      cases e : Nat.beq a b
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) h
    rw [this, ite_eq_right h]; rfl
theorem unit_value (fit : w.Fits far) :
    (Moment.unit j).value (w.V far three) = Averages.unit w.r j := by
  rw [Moment.unit, value_sel, sel_eq, Averages.unit, value_one]
  congr 1
  exact fit.y
theorem ed_value (f : Bool) (k : Fn) : w.V far three (.ed f k v u j) =
    w.edgeOf (sel f w.S fun _ => 1) k v u j := by
  cases f
  · exact w.edge_eq v u j k
  · rfl
theorem edge_down {a : ℕ} (ha : a ≠ 0) (k : Fn) : w.edgeOf g k (a :: v) u j =
    w.edgeOf g k v (ins a u) j + Averages.unit w.r j * w.edgeOf g k v u (j + a) :=
  ed_lower_letter w.r1 ha j
theorem edge_up {a : ℕ} (ha : a ≠ 0) (k : Fn) : w.edgeOf g k v (a :: u) j =
    w.edgeOf g k (ins a v) u j - Averages.unit w.r j * w.edgeOf g k v u (j + a) :=
  ed_upper_letter w.r1 ha j
theorem edge_P : w.edgeOf g .P v [] j = mean w.r fun X => w.P X * g X * w.wd (push j v) X :=
  ed_upper w.r1 (fun X => w.P X * g X) v j
theorem edge_one : w.edgeOf g .one v [] j = mean w.r fun X => 1 * g X * w.wd (push j v) X :=
  ed_upper w.r1 (fun X => 1 * g X) v j
theorem edge_H : w.edge .H [] u 0 = mean (w.r - 1) fun Y => w.Q Y * w.wd u Y :=
  ed_lower w.r1 w.rn.le w.Q u
theorem edge_H_power {j : ℕ} (hj : j ≠ 0) : w.edge .H [] u j =
    w.x * M w.c j univ * (mean (w.r - 1) fun Y => w.Q Y * w.wd u Y) -
      w.x * mean (w.r - 1) fun Y => w.Q Y * w.wd (ins j u) Y := by
  rw [edge, show w.two .H = fun _ Y => w.Q Y from rfl, ed_lower_power w.r1 w.m1 w.pop w.Q u hj, x]
  ring
theorem ed_rule (fit : w.Fits far) (f : Bool) (k : Fn) :
    w.V far three (.ed f k v u j) = (edRule f k v u j).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  cases k with
  | R => simp only [edRule, value_add, value_mul, value_key, Moment.sc, V_A, V_B, ed_value, edge_R]
  | D => simp only [edRule, value_sub, value_key, ed_value, edge_D]
  | h => simp only [edRule, value_sub, value_key, ed_value, edge_h]
  | H =>
    cases v with
    | cons a v =>
      rw [edRule, value_sel, sel_eq]
      split_ifs with ha
      · rfl
      · simp only [value_add, value_mul, value_key, ed_value, unit_value w j fit]
        exact w.edge_down _ v u j ha .H
    | nil =>
      cases f with
      | true => rfl
      | false =>
        rw [edRule, sel_false, value_sel, sel_eq]
        split_ifs with hj
        · subst hj
          exact w.edge_H u
        · simp only [Moment.H, Moment.W, Moment.x, Moment.inp, value_sub, value_mul, value_key, V_inp, V_H,
            V_W, V_ed, x0]
          exact w.edge_H_power u hj
  | P =>
    cases u with
    | cons a u =>
      rw [edRule, value_sel, sel_eq]
      split_ifs with ha
      · rfl
      · simp only [value_sub, value_mul, value_key, ed_value, unit_value w j fit]
        exact w.edge_up _ v u j ha .P
    | nil =>
      rw [ed_value, edge_P]
      cases f with
      | true =>
        refine avg_congr fun X _ => ?_
        rw [sel_true]; ring
      | false =>
        refine avg_congr fun X _ => ?_
        rw [sel_false, mul_one]
  | one =>
    cases u with
    | cons a u =>
      rw [edRule, value_sel, sel_eq]
      split_ifs with ha
      · rfl
      · simp only [value_sub, value_mul, value_key, ed_value, unit_value w j fit]
        exact w.edge_up _ v u j ha .one
    | nil =>
      rw [ed_value, edge_one]
      cases f with
      | true =>
        refine avg_congr fun X _ => ?_
        rw [sel_true, dsum]; ring
      | false =>
        refine avg_congr fun X _ => ?_
        rw [sel_false, dsum]; ring
theorem line_eq {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) :
    FixedLayer.line w.m w.r w.G w.H w.lam X = M w.c 1 X - 1 / w.N := by
  have h := FixedLayer.line_mark (G := w.G) (H := w.H) (h := w.h) w.hm w.r2 w.pop hX
  rw [mean_eq] at h
  refine h.trans ?_
  congr 1
  exact sum_congr rfl fun i _ => (pow_one _).symm
theorem gate_eq {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) :
    w.gate X = w.lam * (M w.c 1 X - 1 / w.N) - w.tau + rate w.n w.r * w.S X := by
  rw [← line_eq w hX]
  exact FixedLayer.gate_split w.pair w.r2 w.rn w.lam_ne X
theorem U_rule (k : Fn) :
    w.V far three (.U k v u j) = (rule far three (.U k v u j)).value (w.V far three) := by
  simp only [rule, Moment.L, Moment.ed, Moment.ef, Moment.sc, value_add, value_sub, value_mul, value_key,
    V_lam, V_mean, V_rho, V_tau, V_ed, V_ef, V_U]
  have h : w.edgeOf w.gate k v u j = ed w.r w.c (fun X Y => w.lam * (w.two k X Y * M w.c 1 X) -
      w.lam * (1 / w.N) * w.two k X Y + rate w.n w.r * (w.two k X Y * w.S X) - w.tau * w.two k X Y) v u j :=
    ed_congr w.r1 (fun X hX i _ => by rw [gate_eq w hX]; ring) j
  have l : ed w.r w.c (fun X Y => w.two k X Y * M w.c 1 X) v u j = w.edge k (ins 1 v) u j := by
    simp only [edge, ed, word_ins]
    congr 2; funext X Y; ring
  rw [h, ed_sub, ed_add, ed_sub, ed_smul, ed_smul, ed_smul, ed_smul, l]
  simp only [edge, edgeOf]
  ring
theorem moment_one : w.x * M w.c 1 univ = 1 := by
  have h : M w.c 1 univ = w.m := by
    rw [M, ← FixedLayer.mark_sum (G := w.G) (H := w.H) (h := w.h) w.hm w.r2 w.pop]
    exact sum_congr rfl fun i _ => pow_one _
  rw [h, mul_comm, mx]
theorem W_rule : w.V far three (.W j) = (rule far three (.W j)).value (w.V far three) := by
  rw [rule, value_sel, sel_eq]
  split_ifs with h
  · rw [h, value_one]; exact w.moment_one
  · rfl
theorem T_mean : mean w.r w.T = w.mu := FixedLayer.mean_mix w.pair w.rn.le
theorem T_point (i : Fin w.n) : ip w.r w.T (FixedLayer.point i) =
    (w.r : ℝ) / w.n * w.mu - w.h * (w.c i - (w.m : ℝ) / w.n) := by
  have h := FixedLayer.coeff_point (r := w.r) w.T i
  have e := FixedLayer.mark_eq (G := w.G) (H := w.H) (h := w.h) w.hm w.r2 w.pop i
  have k := w.kap_pos.ne'
  have l := w.pos.ne'
  rw [T_mean] at h
  change w.c i = _ + -coeff w.r w.T i / (w.h / kap w.n w.r) at e
  rw [h] at e
  rw [e]
  field_simp
  ring
theorem T_lin (b : Fin w.n → ℝ) : ip w.r w.T (lin b) =
    (w.r : ℝ) / w.n * w.mu * (∑ i, b i) - w.h * (∑ i, b i * (w.c i - (w.m : ℝ) / w.n)) := by
  have h : ip w.r w.T (lin b) = ∑ i, b i * ip w.r w.T (FixedLayer.point i) := by
    refine (avg_mul_lin_sum w.r w.T b).trans (sum_congr rfl fun i _ => ?_)
    congr 1
    exact avg_congr fun X _ => by rw [FixedLayer.point_apply]
  rw [h, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [T_point]; ring
theorem T_power (j : ℕ) : (mean w.r fun X => w.T X * M w.c j X) = w.mu * (w.x * M w.c j univ) * (1 / w.N) -
    w.m * w.h * (w.x * M w.c (j + 1) univ - (w.m : ℝ) / w.n * (w.x * M w.c j univ)) := by
  have h := w.T_lin fun i => w.c i ^ j
  refine h.trans ?_
  have e : ∑ i, w.c i ^ j * (w.c i - (w.m : ℝ) / w.n) =
      M w.c (j + 1) univ - (w.m : ℝ) / w.n * M w.c j univ := by
    rw [M, M, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
  rw [e, show ∑ i, w.c i ^ j = M w.c j univ from rfl, ← mean_eq]
  have m := w.mx
  linear_combination (w.h * (M w.c (j + 1) univ - (w.m : ℝ) / w.n * M w.c j univ) -
    w.mu * M w.c j univ * (w.r / w.n)) * m
theorem T_split (b : Fin w.n → ℝ) : ip w.r w.T (lin b) = w.A * ip w.r w.P (lin b) +
    w.B * (w.d * ip (w.r - 1) w.Q (lin b) + w.x * w.y * (∑ i, b i) * mean (w.r - 1) w.Q) := by
  refine (FixedLayer.mix_lin (G := w.G) (H := w.H) w.hm w.r2 w.pop b).trans ?_
  have := w.mpos.ne'; have := w.rpos.ne'
  change w.A * ip w.r w.P (lin b) + w.B * (w.d * ip (w.r - 1) w.Q (lin b) +
    (∑ i, b i) / ((w.m : ℝ) * w.r) * mean (w.r - 1) w.Q) = _
  rw [x, y]
  field_simp
theorem M_lin (j : ℕ) (X : Row w.n) : M w.c j X = lin (fun i => w.c i ^ j) X := rfl
theorem wd_one (j : ℕ) (X : Row w.n) : w.wd [j] X = lin (fun i => w.c i ^ j) X := by
  rw [wd, word_cons, word_nil, mul_one, M_lin]
theorem P_rule (fit : w.Fits far) : w.V far three (.P v) = (rule far three (.P v)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  have y0 : w.input 1 = w.y := fit.y
  match v with
  | [] =>
    refine avg_congr fun X _ => ?_
    rw [wd, word_nil, mul_one]
  | [i] =>
    simp only [rule, Moment.sc, Moment.W, Moment.H, Moment.y, Moment.inp, value_add, value_sub, value_mul,
      value_inv, value_key, V_mu, V_W, V_mean, V_mass, V_theta, V_B, V_d, V_H, V_s, V_A, V_P, V_inp, y0]
    simp only [wd_one]
    rw [← div_eq_mul_inv, eq_div_iff w.A_ne]
    have h₁ := w.T_power i
    have h₂ := w.T_split fun a => w.c a ^ i
    have h₃ : (mean w.r fun X => w.T X * M w.c i X) = ip w.r w.T (lin fun a => w.c a ^ i) := rfl
    rw [h₃, h₂] at h₁
    change ip w.r w.P (lin fun a => w.c a ^ i) * w.A = _
    change _ = _ - w.B * (w.d * ip (w.r - 1) w.Q (lin fun a => w.c a ^ i) + _)
    rw [show M w.c i univ = ∑ a, w.c a ^ i from rfl] at h₁ ⊢
    linear_combination h₁
  | _ :: _ :: _ => rfl
theorem H_rule : w.V far three (.H v) = (rule far three (.H v)).value (w.V far three) := by
  cases v with
  | nil =>
    refine avg_congr fun X _ => ?_
    rw [wd, word_nil, mul_one]
  | cons _ _ => rfl
end Erdos1020.Averages.World
end
end

-- Averages.Columns
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
section
variable {n s : ℕ} (F G : Row n → ℝ)
theorem mean_zero : (mean s fun _ : Row n => (0 : ℝ)) = 0 := by simp [mean, EMC.avg]
theorem mean_smul (a : ℝ) : (mean s fun X => a * F X) = a * mean s F := avg_mul_left _ _ _
theorem mean_add : (mean s fun X => F X + G X) = mean s F + mean s G := avg_add _ _ _
theorem mean_sub : (mean s fun X => F X - G X) = mean s F - mean s G := avg_sub _ _ _
variable {F G}
theorem mean_congr (h : ∀ X ∈ space s (Fin n), F X = G X) : mean s F = mean s G := avg_congr h
theorem mean_sum {ι : Type} (l : List ι) (F : ι → Row n → ℝ) :
    (mean s fun X => (l.map fun z => F z X).sum) = (l.map fun z => mean s (F z)).sum := by
  induction l with
  | nil => simp [mean_zero]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    exact avg_add _ _ _
end
namespace World
variable (w : World) {far three : Bool} (g : Row w.n → ℝ) (v u : Word)
theorem sub_layer {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : (layer (w.r - 1) X).Nonempty :=
  powersetCard_nonempty.2 (by rw [(mem_powersetCard.1 hX).2]; omega)
theorem col_P {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : w.col (.P, v) X = w.P X * w.wd v X := by
  refine (avg_congr fun Y _ => ?_).trans (avg_const (w.sub_layer hX) _)
  exact mul_one (w.P X * w.wd v X)
theorem col_one {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : w.col (.one, v) X = w.wd v X := by
  refine (avg_congr fun Y _ => ?_).trans (avg_const (w.sub_layer hX) _)
  exact (mul_one (1 * w.wd v X)).trans (one_mul _)
theorem col_H (X : Row w.n) : w.col (.H, v) X = nested (w.r - 1) (fun Y => w.Q Y * w.wd v Y) X := by
  refine avg_congr fun Y _ => ?_
  change w.Q Y * 1 * w.wd v Y = _
  rw [mul_one]
theorem col_R {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : w.col (.R, v) X = w.T X * w.wd v X := by
  have e : w.T X = w.A * w.P X + w.B * nested (w.r - 1) w.Q X := FixedLayer.mix_eq w.r1 hX
  rw [e, nested, ← avg_const (w.sub_layer hX) (w.A * w.P X), ← avg_mul_left, ← avg_add, ← avg_mul_right]
  refine avg_congr fun Y _ => ?_
  exact mul_one ((w.A * w.P X + w.B * w.Q Y) * w.wd v X)
theorem col_mean (k : Fn) : w.edgeOf g k (upper k v) (lower k v) 0 = mean w.r fun X => w.col (k, v) X * g X := by
  rw [edgeOf, ed, weight, ite_eq_left rfl, one_mul]
  refine avg_congr fun X hX => ?_
  rw [col, ← avg_mul_right]
  refine avg_congr fun Y hY => ?_
  have : del w.c 0 X Y = 1 := by
    obtain ⟨i, hi, rfl⟩ := deletion w.r1 hX hY
    rw [del_erase hi, pow_zero]
  change _ * del w.c 0 X Y = _
  rw [this]; ring
theorem mean_col (k : Fn) : w.edge k (upper k v) (lower k v) 0 = mean w.r (w.col (k, v)) := by
  rw [edge_eq, col_mean]
  exact mean_congr fun X _ => mul_one _
theorem mean_R : w.edge .R v [] 0 = mean w.r fun X => w.T X * w.wd v X :=
  (w.mean_col v .R).trans (mean_congr fun _ hX => w.col_R v hX)
theorem mean_word : w.edge .one v [] 0 = mean w.r (w.wd v) :=
  (w.mean_col v .one).trans (mean_congr fun _ hX => w.col_one v hX)
theorem avgCol_value (c : Col) : (avgCol c).value (w.V far three) = mean w.r (w.col c) := w.mean_col c.2 c.1
end World
end Erdos1020.Averages
end
end

-- Averages.Distinct
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
theorem bump_length (a : ℕ) (h : Word) : ∀ z ∈ bump a h, z.length = h.length := by
  have e (b : ℕ) (v : Word) : (ins b v).length = v.length + 1 := (ins_perm b v).length_eq
  induction h with
  | nil => simp [bump]
  | cons b h ih =>
    intro z hz
    rw [bump, List.mem_cons, List.mem_map] at hz
    rcases hz with rfl | ⟨t, ht, rfl⟩
    · exact e _ _
    · rw [e, ih t ht]; rfl
namespace World
variable (w : World) {far three : Bool} (h v u : Word) (j : ℕ)
theorem pr_eq {s : ℕ} {z : ℝ} (hs : (s : ℝ) = z * (w.m * w.r)) (j : ℕ) :
    w.pr z j = (w.m : ℝ) ^ j * prob w.r s j := by
  have hm := w.mpos.ne'; have hr := w.rpos.ne'
  induction j with
  | zero => simp [pr, prob]
  | succ j ih =>
    rw [pr, prob] at ih
    rw [pr, prob, prod_range_succ, prod_range_succ, ih, pow_succ]
    have e : (1 - j * w.y) / (z - j * (w.x * w.y)) = w.m * ((w.r - j) / (s - j)) := by
      rw [← mul_div_assoc, show (s : ℝ) - j = w.m * w.r * (z - j * (w.x * w.y)) by
        rw [hs, x, y]; field_simp, show (w.m : ℝ) * (w.r - j) = w.m * w.r * (1 - j * w.y) by
        rw [y]; field_simp, mul_div_mul_left _ _ (mul_ne_zero hm hr)]
    rw [e]; ring
theorem pow_mx (k : ℕ) : w.x ^ k * (w.m : ℝ) ^ k = 1 := by rw [← mul_pow, mul_comm, mx, one_pow]
theorem pr_rule (fit : w.Fits far) (k : ℕ) :
    w.V far three (.pr k j) = (rule far three (.pr k j)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  have y0 : w.input 1 = w.y := fit.y
  cases j with
  | zero => simp [rule, pr]
  | succ j =>
    have hs : (sel (Nat.beq k 0) (Moment.sc .n) (sel (Nat.beq k 1) (Moment.sc .d) 1)).value (w.V far three) =
        w.size k := by
      rw [value_sel, value_sel, sel_eq, sel_eq, value_one]
      match k with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => rfl
    simp only [rule, value_mul, value_sub, value_inv, value_one, value_nat, value_key, hs, Moment.x, Moment.y,
      Moment.inp, V_inp, x0, y0, V_pr]
    rw [pr, prod_range_succ, div_eq_mul_inv, mul_assoc]; rfl
theorem Du_rule (fit : w.Fits far) : w.V far three (.Du h) = (rule far three (.Du h)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  cases h with
  | nil => simp [rule, dsum]
  | cons i h =>
    simp only [rule, Moment.x, Moment.W, Moment.inp, value_sub, value_mul, value_key, value_sum, V_W, V_Du, V_inp,
      x0]
    have e := M_mul_dsum (c := w.c) i h univ
    rw [List.map_congr_left (g := fun z => w.x ^ h.length * dsum w.c z univ) fun z hz => by
      rw [bump_length i h z hz], List.sum_map_mul_left, List.length_cons, pow_succ]
    linear_combination -w.x ^ h.length * w.x * e
theorem word_split (i : ℕ) (X : Row w.n) : dsum w.c h X * w.wd (i :: v) X =
    dsum w.c (ins i h) X * w.wd v X + ((bump i h).map fun z => dsum w.c z X * w.wd v X).sum := by
  rw [List.sum_map_mul_right, dsum_ins, wd, word_cons]
  linear_combination w.wd v X * M_mul_dsum (c := w.c) i h X
theorem Mx_rule : w.V far three (.Mx h v) = (rule far three (.Mx h v)).value (w.V far three) := by
  cases v with
  | nil =>
    simp only [rule, value_mul, value_key, V_pr, V_Du, V_Mx, wd, word_nil, mul_one]
    have e := avg_dsum (c := w.c) h (S := univ) (r := w.r) (by simpa using w.rn.le)
    rw [card_univ, Fintype.card_fin] at e
    refine e.trans ?_
    rw [show w.size 0 = w.N from rfl, w.pr_eq w.n_scale]
    linear_combination -prob w.r w.n h.length * dsum w.c h univ * w.pow_mx h.length
  | cons i v =>
    simp only [rule, value_add, value_key, value_sum, V_Mx]
    rw [← mean_sum (bump i h) fun z X => dsum w.c z X * w.wd v X, ← mean_add]
    exact mean_congr fun X _ => w.word_split h v i X
theorem M_off (i : ℕ) (X : Row w.n) : M w.c i (univ \ X) = M w.c i univ - M w.c i X := by
  rw [M, M, M, ← sum_sdiff (subset_univ X)]; ring
theorem off_split (i : ℕ) (X : Row w.n) : dsum w.c (i :: h) (univ \ X) =
    (M w.c i univ - M w.c i X) * dsum w.c h (univ \ X) -
      ((bump i h).map fun z => dsum w.c z (univ \ X)).sum := by
  rw [← M_off, M_mul_dsum]; ring
theorem mean_M (i : ℕ) : (mean w.r fun X => M w.c i X) = 1 / w.N * (w.x * M w.c i univ) := by
  have e := avg_dsum (c := w.c) [i] (S := univ) (r := w.r) (by simpa using w.rn.le)
  rw [card_univ, Fintype.card_fin] at e
  have f (X : Row w.n) : dsum w.c [i] X = M w.c i X := by simp [dsum, M]
  rw [f univ] at e
  have : (mean w.r fun X => M w.c i X) = avg (layer w.r univ) (dsum w.c [i]) :=
    avg_congr fun X _ => (f X).symm
  rw [this, e, ← mean_eq, prob]
  simp only [List.length_singleton, prod_range_one, CharP.cast_eq_zero, sub_zero]
  linear_combination -(w.r : ℝ) / w.n * M w.c i univ * w.mx
theorem mean_line (i : ℕ) : (mean w.r fun X => (M w.c 1 X - 1 / w.N) * M w.c i X) =
    kap w.n w.r * (M w.c (i + 1) univ - (w.m : ℝ) / w.n * M w.c i univ) := by
  have e := avg_dsum (c := w.c) [i, 1] (S := univ) (r := w.r) (by simpa using w.rn.le)
  rw [card_univ, Fintype.card_fin] at e
  have f (S : Row w.n) : dsum w.c [i, 1] S = M w.c i S * M w.c 1 S - M w.c (i + 1) S := by
    have h := M_mul_dsum (c := w.c) i [1] S
    have k : dsum w.c [1] S = M w.c 1 S := by simp [dsum, M]
    rw [k] at h
    rw [h]
    simp only [bump, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dsum_ins]
    have : dsum w.c [Nat.add 1 i] S = M w.c (i + 1) S := by
      rw [show Nat.add 1 i = i + 1 from Nat.add_comm 1 i]; simp [dsum, M]
    rw [this]; ring
  have g : avg (layer w.r univ) (dsum w.c [i, 1]) =
      (mean w.r fun X => M w.c i X * M w.c 1 X) - mean w.r fun X => M w.c (i + 1) X := by
    rw [← mean_sub]; exact avg_congr fun X _ => f X
  rw [g, mean_M, f] at e
  have one : M w.c 1 univ = w.m := by
    have := w.moment_one
    rw [x, one_div_mul_eq_div, div_eq_one_iff_eq w.mpos.ne'] at this
    exact this
  have k : (mean w.r fun X => (M w.c 1 X - 1 / w.N) * M w.c i X) =
      (mean w.r fun X => M w.c i X * M w.c 1 X) - 1 / w.N * mean w.r fun X => M w.c i X := by
    rw [← mean_smul, ← mean_sub]; exact mean_congr fun X _ => by ring
  rw [k, mean_M, eq_add_of_sub_eq e, one, ← mean_eq, prob, kap]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, prod_range_succ, range_zero, prod_empty,
    one_mul, CharP.cast_eq_zero, sub_zero, Nat.cast_one]
  have n0 := w.npos.ne'
  have n1 : (w.n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < w.n := by exact_mod_cast (show 1 < w.n by have := w.rn; have := w.hr; omega)
    linarith
  have m0 := w.mpos.ne'
  rw [x]
  field_simp
  ring
theorem bent_one : (mean w.r fun X => w.bent X) = 0 := by
  have e : (mean w.r fun X => w.bent X) = (mean w.r w.T) - (mean w.r fun _ : Row w.n => w.mu) +
      w.lam * ((mean w.r fun X => M w.c 1 X) - mean w.r fun _ : Row w.n => 1 / w.N) := by
    rw [← mean_sub, ← mean_sub, ← mean_smul, ← mean_add]; rfl
  rw [e, T_mean, mean_M, moment_one, mean_one _ w.rn.le, mean_one _ w.rn.le]; ring
theorem bent_power (i : ℕ) : (mean w.r fun X => w.bent X * M w.c i X) = 0 := by
  have e : (mean w.r fun X => w.bent X * M w.c i X) = (mean w.r fun X => w.T X * M w.c i X) -
      w.mu * (mean w.r fun X => M w.c i X) + w.lam * mean w.r fun X => (M w.c 1 X - 1 / w.N) * M w.c i X := by
    rw [← mean_smul, ← mean_smul, ← mean_sub, ← mean_add]
    exact mean_congr fun X _ => by rw [bent]; ring
  have k := w.kap_pos.ne'
  rw [e, T_power, mean_M, mean_line, lam, ← mul_assoc (w.h / _), div_mul_cancel₀ _ k]
  linear_combination -w.h * (M w.c (i + 1) univ - (w.m : ℝ) / w.n * M w.c i univ) * w.mx
theorem C_rule (fit : w.Fits far) : w.V far three (.C h v) = (rule far three (.C h v)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  cases h with
  | nil =>
    simp only [rule, value_sel, V_C, dsum, List.length_nil, pow_zero, one_mul, mul_one]
    match v with
    | [] =>
      have : (mean w.r fun X => w.bent X * w.wd [] X) = 0 :=
        (mean_congr fun X _ => by rw [wd, word_nil, mul_one]).trans w.bent_one
      rw [this, mul_zero]; exact (value_zero (w.V far three)).symm
    | [i] =>
      have : (mean w.r fun X => w.bent X * w.wd [i] X) = 0 :=
        (mean_congr fun X _ => by rw [wd, word_cons, word_nil, mul_one]).trans (w.bent_power i)
      rw [this, mul_zero]; exact (value_zero (w.V far three)).symm
    | a :: b :: v =>
      rw [show 2 - (a :: b :: v).length = 0 by simp [List.length_cons], pow_zero, one_mul]
      change _ = Rule.value _ _
      simp only [Moment.ed, Moment.L, Moment.sc, value_add, value_sub, value_mul, value_key, V_ed, V_mu, V_lam,
        V_mean, mean_R, mean_word]
      rw [← mean_smul, ← mean_smul, ← mean_sub, ← mean_sub, ← mean_smul, ← mean_add]
      exact mean_congr fun X _ => by rw [bent, wd, wd, word_ins]; ring
  | cons i h =>
    simp only [rule, Moment.x, Moment.W, Moment.inp, value_sub, value_mul, value_key, value_sum, value_sel, value_one,
      V_W, V_C, V_inp, x0]
    have e : (mean w.r fun X => w.bent X * w.wd v X * dsum w.c (i :: h) (univ \ X)) =
        M w.c i univ * (mean w.r fun X => w.bent X * w.wd v X * dsum w.c h (univ \ X)) -
        (mean w.r fun X => w.bent X * w.wd (ins i v) X * dsum w.c h (univ \ X)) -
        ((bump i h).map fun z => mean w.r fun X => w.bent X * w.wd v X * dsum w.c z (univ \ X)).sum := by
      rw [← mean_sum, ← mean_smul, ← mean_sub, ← mean_sub]
      refine mean_congr fun X _ => ?_
      rw [off_split, List.sum_map_mul_left, wd, wd, word_ins]; ring
    rw [List.map_congr_left (g := fun z => w.x ^ h.length * (w.m : ℝ) ^ (2 - v.length) *
      mean w.r fun X => w.bent X * w.wd v X * dsum w.c z (univ \ X)) fun z hz => by
        rw [bump_length i h z hz], List.sum_map_mul_left, List.length_cons, pow_succ, e]
    have l : (sel (Nat.ble 2 v.length) w.x 1) * (w.m : ℝ) ^ (2 - (ins i v).length) =
        w.x * (w.m : ℝ) ^ (2 - v.length) := by
      rw [(ins_perm i v).length_eq]
      match v with
      | [] => change 1 * (w.m : ℝ) ^ 1 = w.x * (w.m : ℝ) ^ 2; linear_combination -(w.m : ℝ) * w.mx
      | [_] => change 1 * (w.m : ℝ) ^ 0 = w.x * (w.m : ℝ) ^ 1; linear_combination -w.mx
      | a :: b :: v =>
        rw [show 2 - (i :: a :: b :: v).length = 0 by simp [List.length_cons],
          show 2 - (a :: b :: v).length = 0 by simp [List.length_cons]]
        rfl
    linear_combination w.x ^ h.length *
      (mean w.r fun X => w.bent X * w.wd (ins i v) X * dsum w.c h (univ \ X)) * l
theorem off_card {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : (univ \ X).card = w.n - w.r := by
  rw [card_sdiff_of_subset (subset_univ X), card_univ, Fintype.card_fin, (mem_powersetCard.1 hX).2]
theorem off_room : w.r ≤ w.n - w.r := by have := w.rn2; omega
theorem K_dsum {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : K w.r univ (dsum w.c h) X =
    prob w.r (w.n - w.r) h.length * dsum w.c h (univ \ X) := by
  have e := avg_dsum (c := w.c) h (S := univ \ X) (r := w.r) (by rw [w.off_card hX]; exact w.off_room)
  rw [w.off_card hX] at e
  exact e
theorem K_line {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) :
    K w.r univ (fun Z => M w.c 1 Z - 1 / w.N) X = -rate w.n w.r * (M w.c 1 X - 1 / w.N) := by
  have ne : (layer w.r (univ \ X)).Nonempty :=
    powersetCard_nonempty.2 (by rw [w.off_card hX]; exact w.off_room)
  have e : K w.r univ (fun Z => M w.c 1 Z - 1 / w.N) X = K w.r univ (dsum w.c [1]) X - 1 / w.N := by
    have f : K w.r univ (fun Z => M w.c 1 Z - 1 / w.N) X =
        EMC.avg (layer w.r (univ \ X)) (dsum w.c [1]) - EMC.avg (layer w.r (univ \ X)) fun _ => 1 / w.N := by
      rw [← avg_sub]; exact avg_congr fun Z _ => by simp [dsum, M]
    rw [f, avg_const ne]; rfl
  have one : M w.c 1 univ = w.m := by
    have := w.moment_one
    rw [x, one_div_mul_eq_div, div_eq_one_iff_eq w.mpos.ne'] at this
    exact this
  have k : dsum w.c [1] (univ \ X) = w.m - M w.c 1 X := by
    rw [← one, ← M_off]; simp [dsum, M]
  have o : ((w.n - w.r : ℕ) : ℝ) ≠ 0 := by
    have : 0 < w.n - w.r := Nat.sub_pos_of_lt w.rn
    exact_mod_cast this.ne'
  rw [e, w.K_dsum [1] hX, k, ← mean_eq, prob, rate]
  simp only [List.length_singleton, prod_range_one, CharP.cast_eq_zero, sub_zero]
  have n0 := w.npos.ne'
  have s : ((w.n - w.r : ℕ) : ℝ) = w.n - w.r := Nat.cast_sub w.rn.le
  rw [s] at o ⊢
  field_simp
  ring
theorem S_eq {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : rate w.n w.r ^ 2 * w.S X =
    K w.r univ w.T X - w.mu - rate w.n w.r * w.lam * (M w.c 1 X - 1 / w.N) := by
  have h := FixedLayer.K_split w.pair w.r2 w.rn w.lam_ne X
  rw [w.line_eq hX] at h
  change K w.r univ w.T X = w.mu + rate w.n w.r * w.lam * (M w.c 1 X - 1 / w.N) +
    rate w.n w.r ^ 2 * w.S X at h
  rw [h]; ring
theorem K_mean (f : Row w.n → ℝ) : mean w.r (K w.r univ f) = mean w.r f := by
  have h := FixedLayer.K_symm w.r f fun _ => 1
  have e : ip w.r (K w.r univ fun _ => 1) f = mean w.r f := by
    refine mean_congr fun X hX => ?_
    rw [K, avg_const (powersetCard_nonempty.2 (by rw [w.off_card hX]; exact w.off_room)), one_mul]
  rw [← e, ← h]
  exact mean_congr fun X _ => (mul_one _).symm
theorem S_dsum : rate w.n w.r ^ 2 * (mean w.r fun X => w.S X * dsum w.c h X) =
    prob w.r (w.n - w.r) h.length * mean w.r fun X => w.bent X * dsum w.c h (univ \ X) := by
  have a : (mean w.r fun X => K w.r univ w.T X * dsum w.c h X) =
      mean w.r fun X => w.T X * K w.r univ (dsum w.c h) X := by
    refine (FixedLayer.K_symm w.r w.T (dsum w.c h)).trans ?_
    exact mean_congr fun X _ => mul_comm _ _
  have b : (mean w.r fun X => -rate w.n w.r * ((M w.c 1 X - 1 / w.N) * dsum w.c h X)) =
      mean w.r fun X => (M w.c 1 X - 1 / w.N) * K w.r univ (dsum w.c h) X := by
    refine Eq.trans ?_ ((FixedLayer.K_symm w.r (fun Z => M w.c 1 Z - 1 / w.N) (dsum w.c h)).trans ?_)
    · exact mean_congr fun X hX => by rw [w.K_line hX]; ring
    · exact mean_congr fun X _ => mul_comm _ _
  have d := w.K_mean (dsum w.c h)
  have e : rate w.n w.r ^ 2 * (mean w.r fun X => w.S X * dsum w.c h X) =
      (mean w.r fun X => K w.r univ w.T X * dsum w.c h X) - w.mu * mean w.r (dsum w.c h) +
        w.lam * mean w.r fun X => -rate w.n w.r * ((M w.c 1 X - 1 / w.N) * dsum w.c h X) := by
    rw [← mean_smul, ← mean_smul, ← mean_smul, ← mean_sub, ← mean_add]
    exact mean_congr fun X hX => by rw [← mul_assoc, w.S_eq hX]; ring
  rw [e, a, b, ← d, ← mean_smul, ← mean_smul, ← mean_smul, ← mean_sub, ← mean_add]
  exact mean_congr fun X hX => by rw [w.K_dsum h hX, bent]; ring
theorem Rs_rule : w.V far three (.Rs h v) = (rule far three (.Rs h v)).value (w.V far three) := by
  cases v with
  | nil =>
    simp only [rule, Moment.sc, value_mul, value_key, V_pr, V_d, V_C, V_Rs, wd, word_nil, mul_one, List.length_nil]
    rw [show w.size 1 = w.d from rfl, w.pr_eq w.off_scale]
    have r0 := w.rho_pos.ne'
    have h₁ := w.S_dsum h
    have h₂ : w.d * w.d * (w.m : ℝ) ^ (2 - 0) * rate w.n w.r ^ 2 = 1 := by
      have := w.d_pos.ne'
      have m := w.mx
      rw [rho_eq, div_pow]
      field_simp
      linear_combination (w.m * w.x + 1) * m
    have p := w.pow_mx h.length
    generalize (mean w.r fun X => w.bent X * dsum w.c h (univ \ X)) = z at h₁ ⊢
    generalize (mean w.r fun X => w.S X * dsum w.c h X) = s at h₁ ⊢
    apply mul_left_cancel₀ (pow_ne_zero 2 r0)
    rw [h₁]
    linear_combination -(prob w.r (w.n - w.r) h.length * z) * (w.x ^ h.length * w.m ^ h.length) * h₂ -
      (prob w.r (w.n - w.r) h.length * z) * p
  | cons i v =>
    simp only [rule, value_add, value_key, value_sum, V_Rs]
    rw [← mean_sum (bump i h) fun z X => w.S X * (dsum w.c z X * w.wd v X), ← mean_add]
    refine mean_congr fun X _ => ?_
    rw [w.word_split h v i X, List.sum_map_mul_left]; ring
end World
end Erdos1020.Averages
end
end

-- Averages.Insert
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable (w : World) {far three : Bool} (v u : Word) (j : ℕ)
def low (v : Word) : ℝ := mean (w.r - 1) fun Y => w.Q Y * w.wd v Y
theorem low_swap (a b : ℕ) : w.low (ins a (ins b v)) = w.low (ins b (ins a v)) :=
  mean_congr fun X _ => by rw [wd, wd, word_ins, word_ins, word_ins, word_ins]; ring
theorem low_nil (i : ℕ) (hi : i ≠ 0) : w.edge .H [] v i =
    w.x * M w.c i univ * w.low v - w.x * w.low (ins i v) := w.edge_H_power v hi
theorem edge_M (k : Fn) : w.edgeOf (M w.c 1) k v u j = w.edge k (1 :: v) u j := by
  simp only [edgeOf, edge, ed, word_cons]
  congr 2; funext X Y; ring
theorem edge_line : w.edge .H [1] v j = w.edge .H [] (ins 1 v) j + Averages.unit w.r j * w.edge .H [] v (j + 1) := by
  rw [edge_eq, edge_eq, edge_eq, w.edge_down _ [] v j one_ne_zero .H]
theorem edge_KT : w.edgeOf (K w.r univ w.T) .H [] v j = w.mu * w.edge .H [] v j +
    rate w.n w.r * w.lam * (w.edge .H [1] v j - 1 / w.N * w.edge .H [] v j) +
      rate w.n w.r ^ 2 * w.edgeOf w.S .H [] v j := by
  have h : w.edgeOf (K w.r univ w.T) .H [] v j = ed w.r w.c (fun X Y => w.mu * w.two .H X Y +
      rate w.n w.r * w.lam * (w.two .H X Y * M w.c 1 X) - rate w.n w.r * w.lam * (1 / w.N) * w.two .H X Y +
        rate w.n w.r ^ 2 * (w.two .H X Y * w.S X)) [] v j := by
    refine ed_congr w.r1 (fun X hX i _ => ?_) j
    have := w.S_eq hX
    linear_combination -w.two .H X (X.erase i) * this
  rw [h, ed_add, ed_sub, ed_add, ed_smul, ed_smul, ed_smul, ed_smul]
  have := w.edge_M [] v j .H
  rw [edgeOf] at this
  rw [this]; simp only [edge, edgeOf]; ring
theorem ip_KT : ip w.r (nested (w.r - 1) fun Y => w.Q Y * w.wd v Y) (K w.r univ w.T) =
    w.edgeOf (K w.r univ w.T) .H [] v 0 := by
  refine Eq.trans ?_ (w.col_mean _ v .H).symm
  exact mean_congr fun X _ => by rw [col_H]
theorem low_zero : w.edge .H [] v 0 = w.low v := w.edge_H v
theorem ip_TM : ip w.r (nested (w.r - 1) fun Y => w.Q Y * w.wd v Y) (K w.r univ fun Z => w.T Z * M w.c j Z) =
    w.low v * (w.mu * (w.x * M w.c j univ) * (1 / w.N) -
      w.m * w.h * (w.x * M w.c (j + 1) univ - (w.m : ℝ) / w.n * (w.x * M w.c j univ))) -
    rate w.n w.r * linearGram w.r (w.col (.H, v)) (w.col (.R, [j])) +
      rate w.n w.r ^ 2 * FixedLayer.higherGram w.r (w.col (.H, v)) (w.col (.R, [j])) := by
  have e : ip w.r (nested (w.r - 1) fun Y => w.Q Y * w.wd v Y) (K w.r univ fun Z => w.T Z * M w.c j Z) =
      ip w.r (K w.r univ (w.col (.H, v))) (w.col (.R, [j])) := by
    have c : nested (w.r - 1) (fun Y => w.Q Y * w.wd v Y) = w.col (.H, v) := by
      funext X; rw [col_H]
    rw [c, FixedLayer.K_symm]
    refine (mean_congr fun X hX => ?_ : mean w.r _ = mean w.r _).trans (mean_congr fun X _ => mul_comm _ _)
    exact congrArg₂ _ rfl (avg_congr fun Z hZ => by
      have : Z ∈ space w.r (Fin w.n) :=
        mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hZ).2⟩
      rw [w.col_R _ this, wd, word_cons, word_nil, mul_one])
  rw [e, FixedLayer.disjoint_pair w.r2 w.rn]
  have a : mean w.r (w.col (.H, v)) = w.low v := by
    rw [← mean_col]; exact w.low_zero v
  have b : mean w.r (w.col (.R, [j])) = mean w.r fun X => w.T X * M w.c j X :=
    mean_congr fun X hX => by rw [w.col_R _ hX, wd, word_cons, word_nil, mul_one]
  rw [a, b, T_power]
theorem insert_eq (hj : j ≠ 0) : (1 - w.x) * w.edgeOf (K w.r univ w.T) .H [] v j =
    w.x * M w.c j univ * w.edgeOf (K w.r univ w.T) .H [] v 0 -
      w.x * w.edgeOf (K w.r univ w.T) .H [] (ins j v) 0 -
      w.x * (ip w.r (nested (w.r - 1) fun Y => w.Q Y * w.wd v Y) (K w.r univ fun Z => w.T Z * M w.c j Z)) := by
  have h := FixedLayer.delete_power (G := w.G) (H := w.H) w.hm w.r2 w.pop w.h j fun Y => w.Q Y * w.wd v Y
  have a : w.edgeOf (K w.r univ w.T) .H [] v j = w.r * JointAvg w.r fun X Y =>
      w.Q Y * w.wd v Y * (M w.c j X - M w.c j Y) * K w.r univ w.T X := by
    rw [edgeOf, ed, weight, ite_eq_right hj]
    congr 2; funext X Y
    change w.Q Y * _ * 1 * _ * _ = _
    rw [del]; ring
  have b : (nested (w.r - 1) fun Y => w.Q Y * w.wd (ins j v) Y) =
      nested (w.r - 1) fun Y => w.Q Y * w.wd v Y * M w.c j Y := by
    congr 1; funext Y; rw [wd, word_ins]; ring
  have m : FixedLayer.moment w.m w.r w.G w.H w.h j = w.x * M w.c j univ := by
    rw [FixedLayer.moment, x, one_div_mul_eq_div]; rfl
  rw [← ip_KT, ← ip_KT, a, b, ← m]
  rw [← mul_assoc]
  exact h
theorem rH_rule (fit : w.Fits far) :
    w.V far three (.rH v j) = (rule far three (.rH v j)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  have y0 : w.input 1 = w.y := fit.y
  rw [rule, value_sel]
  cases hc : (Nat.beq j 0 || Nat.blt 3 (Wsum j v)) with
  | true => rfl
  | false =>
    have hj : j ≠ 0 := by rintro rfl; simp at hc
    have hi : j + 1 ≠ 0 := Nat.succ_ne_zero j
    rw [sel_false]
    simp only [insertRule, Moment.sc, Moment.x, Moment.y, Moment.W, Moment.H, Moment.inp, value_add, value_sub,
      value_mul, value_neg, value_inv, value_one, value_ofNat, value_key, V_inp, x0, y0, V_W, V_rH, V_d, V_G, V_F,
      V_mu, V_R, V_n, V_H, V_lam]
    rw [show (Nat.succ j) = j + 1 from rfl]
    simp only [show ∀ z : Word, (mean (w.r - 1) fun Y => w.Q Y * w.wd z Y) = w.low z from fun _ => rfl]
    have h := w.insert_eq v j hj
    simp only [ip_TM, edge_KT, edge_line, low_zero, w.low_nil _ j hj, w.low_nil _ (j + 1) hi,
      low_nil _ _ (0 + 1) (by norm_num), Averages.unit, ite_eq_left, ite_eq_right hj, w.low_swap v j 1] at h
    rw [zero_add, moment_one] at h
    generalize linearGram w.r (w.col (.H, v)) (w.col (.R, [j])) = g at h ⊢
    generalize FixedLayer.higherGram w.r (w.col (.H, v)) (w.col (.R, [j])) = f at h ⊢
    generalize w.edgeOf w.S .H [] v j = s at h ⊢
    generalize w.edgeOf w.S .H [] v 0 = s₀ at h ⊢
    generalize w.edgeOf w.S .H [] (ins j v) 0 = s₁ at h ⊢
    generalize w.low (ins 1 (ins j v)) = l₃ at h ⊢
    generalize w.low (ins (j + 1) v) = l₄ at h ⊢
    generalize w.low (ins j v) = l₁ at h ⊢
    generalize w.low (ins 1 v) = l₂ at h ⊢
    generalize w.low v = l₀ at h ⊢
    have x1 : 1 - w.x ≠ 0 := by
      intro e
      have h₁ : w.x = 1 := by linarith
      have h₂ := w.mx
      have h₃ : (2 : ℝ) ≤ w.m := by exact_mod_cast w.hm
      rw [h₁, mul_one] at h₂
      linarith
    have mass : (w.m : ℝ) * w.h = w.lam * (w.d / (w.N * (w.N - w.x * w.y))) := by
      have k := w.kap_pos.ne'
      have q : w.d / (w.N * (w.N - w.x * w.y)) = w.m * kap w.n w.r := by
        rw [kap_eq, ← mul_assoc, mx, one_mul]
      rw [q, lam]; field_simp
    have th : (w.m : ℝ) / w.n = w.y / w.N := by
      have := w.mpos.ne'; have := w.rpos.ne'
      rw [n_scale, y]; field_simp
    rw [mass, th, rho_eq, show 1 / (w.r : ℝ) = w.y from rfl] at h
    rw [eq_mul_inv_iff_mul_eq₀ x1]
    have x2 := w.x_pos.ne'
    have d2 : 1 - w.x * w.y ≠ 0 := w.d_pos.ne'
    have N2 : 1 + w.x - w.x * w.y ≠ 0 := w.N_pos.ne'
    have N3 : 1 + w.x - w.x * w.y - w.x * w.y ≠ 0 := by
      intro e
      have k := w.kap_pos
      rw [kap_eq, N, e, mul_zero, div_zero, mul_zero] at k
      exact lt_irrefl _ k
    rw [N, d] at h ⊢
    generalize w.x * M w.c j univ = f₁ at h ⊢
    generalize w.x * M w.c (j + 1) univ = f₂ at h ⊢
    linear_combination (norm := skip) ((1 - w.x * w.y) / w.x) ^ 2 * h
    field_simp
    ring
end Erdos1020.Averages.World
end
end

-- Averages.Grams
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
section
variable {n r : ℕ} {f f' g g' : Row n → ℝ}
theorem ip_congr (hf : ∀ X ∈ space r (Fin n), f X = f' X) (hg : ∀ X ∈ space r (Fin n), g X = g' X) :
    ip r f g = ip r f' g' := avg_congr fun X hX => by rw [hf X hX, hg X hX]
theorem K_congr (hf : ∀ X ∈ space r (Fin n), f X = f' X) (X : Row n) : K r univ f X = K r univ f' X :=
  avg_congr fun Z hZ => hf Z (mem_powersetCard.2 ⟨subset_univ _, (mem_powersetCard.1 hZ).2⟩)
theorem coeff_congr (hf : ∀ X ∈ space r (Fin n), f X = f' X) : coeff r f = coeff r f' := by
  funext j
  rw [FixedLayer.coeff_point, FixedLayer.coeff_point, ip_congr hf fun _ _ => rfl, mean_congr hf]
theorem linear_congr (hf : ∀ X ∈ space r (Fin n), f X = f' X) (hg : ∀ X ∈ space r (Fin n), g X = g' X) :
    linearGram r f g = linearGram r f' g' := by
  simp only [linearGram, linPart, coeff_congr hf, coeff_congr hg]
theorem higher_congr (hf : ∀ X ∈ space r (Fin n), f X = f' X) (hg : ∀ X ∈ space r (Fin n), g X = g' X) :
    FixedLayer.higherGram r f g = FixedLayer.higherGram r f' g' := by
  rw [FixedLayer.higherGram, FixedLayer.higherGram, linear_congr hf hg]
  congr 2
  exact congrArg (· - _) (ip_congr (fun X _ => by rw [D, D, mean_congr hf, K_congr hf]) hg)
theorem K_add (X : Row n) : K r univ (fun X => f X + g X) X = K r univ f X + K r univ g X := avg_add _ _ _
theorem K_smul (a : ℝ) (X : Row n) : K r univ (fun X => a * f X) X = a * K r univ f X := avg_mul_left _ _ _
end
namespace World
variable (w : World) {far three : Bool} (c d : Col)
theorem isR_iff : isR c = true ↔ c = (.R, []) := by
  obtain ⟨k, v⟩ := c
  cases k <;> cases v <;> simp [isR, Fn.num, wordEq]
theorem isP_iff : isP c = true ↔ c = (.P, []) := by
  obtain ⟨k, v⟩ := c
  cases k <;> cases v <;> simp [isP, Fn.num, wordEq]
theorem col_T {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : w.col (.R, []) X = w.T X := by
  rw [w.col_R [] hX, wd, word_nil, mul_one]
theorem G_symm : linearGram w.r (w.col c) (w.col d) = linearGram w.r (w.col d) (w.col c) :=
  FixedLayer.linear_symm _ _ _
theorem F_symm : FixedLayer.higherGram w.r (w.col c) (w.col d) = FixedLayer.higherGram w.r (w.col d) (w.col c) :=
  FixedLayer.higher_symm w.r2 w.rn _ _
theorem V_sorted_G : w.V far three (sorted .G c d) = linearGram w.r (w.col c) (w.col d) := by
  unfold sorted
  cases wordLe _ _
  · exact w.G_symm d c
  · rfl
theorem V_sorted_F : w.V far three (sorted .F c d) = FixedLayer.higherGram w.r (w.col c) (w.col d) := by
  unfold sorted
  cases wordLe _ _
  · exact w.F_symm d c
  · rfl
theorem G_T : (-(Moment.sc .lam * Moment.L d.1 (upper d.1 d.2) (lower d.1 d.2) 0)).value (w.V far three) =
    linearGram w.r (w.col d) (w.col (.R, [])) := by
  have h := FixedLayer.linear_cross (m := w.m) (G := w.G) (H := w.H) w.r1 w.rn w.lam_ne (w.col d)
  rw [linear_congr (f' := w.col d) (g' := w.T) (fun _ _ => rfl) fun X hX => w.col_T hX]
  refine Eq.trans ?_ h.symm
  simp only [Moment.L, Moment.ed, Moment.sc, value_neg, value_mul, value_sub, value_key, V_lam, V_mean, V_ed]
  have a : ip w.r (w.col d) (FixedLayer.line w.m w.r w.G w.H w.lam) =
      (mean w.r fun X => w.col d X * M w.c 1 X) - 1 / w.N * mean w.r (w.col d) := by
    rw [← mean_smul, ← mean_sub]
    exact mean_congr fun X hX => by rw [w.line_eq hX]; ring
  have b : w.edge d.1 (ins 1 (upper d.1 d.2)) (lower d.1 d.2) 0 = mean w.r fun X => w.col d X * M w.c 1 X := by
    rw [← col_mean, edge_M]
    simp only [edge, ed, word_ins, word_cons]
  rw [a, b, mean_col]
theorem F_T : (Moment.ef d.1 (upper d.1 d.2) (lower d.1 d.2) 0).value (w.V far three) =
    FixedLayer.higherGram w.r (w.col d) (w.col (.R, [])) := by
  have h := FixedLayer.curve_cross w.pair w.r2 w.rn (w.col d)
  rw [higher_congr (f' := w.col d) (g' := w.T) (fun _ _ => rfl) fun X hX => w.col_T hX]
  exact (w.col_mean w.S d.2 d.1).trans h
theorem G_rule : w.V far three (.G c d) = (rule far three (.G c d)).value (w.V far three) := by
  rw [rule, value_sel, value_sel]
  cases hc : isR c with
  | true => rw [sel_true, G_T, (isR_iff c).1 hc]; exact w.G_symm _ _
  | false =>
    rw [sel_false]
    cases hd : isR d with
    | true => rw [sel_true, G_T, (isR_iff d).1 hd]; rfl
    | false => rfl
theorem F_rule : w.V far three (.F c d) = (rule far three (.F c d)).value (w.V far three) := by
  rw [rule, value_sel, value_sel]
  cases hc : isR c with
  | true => rw [sel_true, F_T, (isR_iff c).1 hc]; exact w.F_symm _ _
  | false =>
    rw [sel_false]
    cases hd : isR d with
    | true => rw [sel_true, F_T, (isR_iff d).1 hd]; rfl
    | false => rfl
theorem mix_col {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) :
    w.col (.R, []) X = w.A * w.col (.P, []) X + w.B * w.col (.H, []) X := by
  rw [w.col_T hX, w.col_P [] hX, w.col_H, wd, word_nil, mul_one]
  have e : w.T X = w.A * w.P X + w.B * nested (w.r - 1) w.Q X := FixedLayer.mix_eq w.r1 hX
  rw [e]
  congr 2
  exact avg_congr fun Y _ => by rw [wd, word_nil, mul_one]
def pair₂ (c d : Col) : ℝ := ip w.r (K w.r univ (w.col c)) (w.col d)
theorem pair₂_symm : w.pair₂ c d = w.pair₂ d c := FixedLayer.K_symm _ _ _
theorem pair₂_mix : w.pair₂ (.R, []) d = w.A * w.pair₂ (.P, []) d + w.B * w.pair₂ (.H, []) d := by
  have e (X : Row w.n) : K w.r univ (w.col (.R, [])) X =
      w.A * K w.r univ (w.col (.P, [])) X + w.B * K w.r univ (w.col (.H, [])) X := by
    rw [K_congr (fun X hX => w.mix_col hX), K_add, K_smul, K_smul]
  have h : w.pair₂ (.R, []) d = mean w.r fun X => w.A * (K w.r univ (w.col (.P, [])) X * w.col d X) +
      w.B * (K w.r univ (w.col (.H, [])) X * w.col d X) :=
    mean_congr fun X _ => by rw [e]; ring
  rw [h, mean_add, mean_smul, mean_smul]; rfl
theorem ds_rule : w.V far three (.ds c d) = (rule far three (.ds c d)).value (w.V far three) := by
  rw [rule, value_sel, value_sel]
  have a := w.A_ne
  cases hc : isP c with
  | true =>
    rw [sel_true, (isP_iff c).1 hc]
    simp only [Moment.sc, value_mul, value_sub, value_inv, value_key, V_ds, V_A, V_B]
    have h := w.pair₂_mix d
    rw [← div_eq_mul_inv, eq_div_iff a]
    simp only [pair₂] at h
    linear_combination -h
  | false =>
    rw [sel_false]
    cases hd : isP d with
    | true =>
      rw [sel_true, (isP_iff d).1 hd]
      simp only [Moment.sc, value_mul, value_sub, value_inv, value_key, V_ds, V_A, V_B]
      have h := w.pair₂_mix c
      rw [← div_eq_mul_inv, eq_div_iff a]
      rw [pair₂_symm, w.pair₂_symm (.P, []), w.pair₂_symm (.H, [])] at h
      simp only [pair₂] at h
      linear_combination -h
    | false =>
      rw [sel_false]
      simp only [Moment.sc, value_mul, value_add, value_sub, value_key, V_ds, V_rho, V_sorted_G, V_sorted_F,
        avgCol_value]
      rw [FixedLayer.disjoint_pair w.r2 w.rn]; ring
end World
end Erdos1020.Averages
end
end

-- Averages.Rows
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable (w : World) {far three : Bool} (h v u z : Word) (i j : ℕ)
theorem pairs_down (s : ℕ) (g : Row w.n → ℝ) (a : ℕ) : w.pairs s g (a :: v) u i j =
    w.pairs s g v (ins a u) i j - w.pairs s g v u (i + a) j := by
  rw [pairs, pairs, pairs, ← mean_sub]
  refine mean_congr fun X _ => ?_
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  simp only [wd, word_cons, word_ins, M_erase hp, pow_add]; ring
def plain (s : ℕ) (g : Row w.n → ℝ) (u : Word) : ℝ := mean s fun X => g X * w.wd u X
theorem plain_push (s : ℕ) (g : Row w.n → ℝ) {X : Row w.n} (hX : X ∈ space s (Fin w.n)) (hs : s ≠ 0) :
    g X * w.wd (push i u) X = (if i = 0 then 1 / (s : ℝ) else 1) * (M w.c i X * (g X * w.wd u X)) := by
  have c : (X.card : ℝ) = s := by rw [(mem_powersetCard.1 hX).2]
  split_ifs with hi
  · subst hi
    have : (s : ℝ) ≠ 0 := by exact_mod_cast hs
    rw [push_zero, show M w.c 0 X = s by simp [M, c]]; field_simp
  · rw [wd, word_push hi]; ring
theorem pairs_base {s : ℕ} (hn : s ≤ w.n) (g : Row w.n → ℝ) : w.pairs s g [] u i j =
    (mean s fun X => M w.c i X * (if j = 0 then (w.n : ℝ) - s else M w.c j univ - M w.c j X) *
      (g X * w.wd u X)) / w.n := by
  rw [pairs, div_eq_mul_inv, mul_comm, ← mean_smul]
  refine mean_congr fun X hX => ?_
  have e : M w.c j Xᶜ = if j = 0 then (w.n : ℝ) - s else M w.c j univ - M w.c j X := by
    split_ifs with hj
    · subst hj
      have : Xᶜ.card = w.n - s := by rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hX).2]
      simp only [M, pow_zero, sum_const, nsmul_eq_mul, mul_one, this, Nat.cast_sub hn]
    · rw [compl_eq_univ_sdiff, M_off]
  rw [← e, div_eq_mul_inv, mul_comm]
  congr 1
  rw [M, M, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [wd, word_nil]; ring
theorem pairs_zero {s : ℕ} (hn : s ≤ w.n) (g : Row w.n → ℝ) (_hi : i ≠ 0) : w.pairs s g [] u i 0 =
    (1 - s / w.n) * w.plain s g (ins i u) := by
  have n0 := w.npos.ne'
  rw [w.pairs_base u i 0 hn, plain, div_eq_mul_inv, mul_comm, ← mean_smul, ← mean_smul]
  refine mean_congr fun X _ => ?_
  rw [ite_eq_left rfl, wd, wd, word_ins]; field_simp
theorem pairs_power {s : ℕ} (hs : s ≠ 0) (hn : s ≤ w.n) (g : Row w.n → ℝ) (hj : j ≠ 0) :
    w.pairs s g [] u i j = (if i = 0 then (s : ℝ) else 1) / w.n *
      (M w.c j univ * w.plain s g (push i u) - w.plain s g (ins j (push i u))) := by
  have n0 := w.npos.ne'
  have s0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [w.pairs_base u i j hn, plain, plain, ← mean_smul, ← mean_sub, div_eq_mul_inv, mul_comm, ← mean_smul,
    ← mean_smul]
  refine mean_congr fun X hX => ?_
  have e := w.plain_push u i s g hX hs
  have f : g X * w.wd (ins j (push i u)) X = M w.c j X * (g X * w.wd (push i u) X) := by
    rw [wd, wd, word_ins]; ring
  rw [f, e, ite_eq_right hj]
  split_ifs with hi
  · field_simp
  · field_simp
theorem sp_rule (fit : w.Fits far) (k : Fn) :
    w.V far three (.sp k v u i j) = (rule far three (.sp k v u i j)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  have y0 : w.input 1 = w.y := fit.y
  obtain ⟨s, g, hs, hn, e, ow, fl⟩ : ∃ (s : ℕ) (g : Row w.n → ℝ), s ≠ 0 ∧ s ≤ w.n ∧
      (∀ v u i j, w.V far three (.sp k v u i j) = w.pairs s g v u i j) ∧
      (own k).value (w.V far three) * w.r = s ∧
      ∀ z, (Moment.fail k z).value (w.V far three) = w.plain s g z := by
    have hr := w.hr
    have := w.rn
    have r0 := w.ry
    have m0 := w.mx
    by_cases hk : k = .P
    · subst hk
      refine ⟨w.r, w.P, by omega, by omega, fun _ _ _ _ => rfl, ?_, fun _ => rfl⟩
      rw [own, value_one, one_mul]
    · refine ⟨w.r - 1, w.Q, by omega, by omega, ?_, ?_, ?_⟩
      · cases k <;> first | exact absurd rfl hk | exact fun _ _ _ _ => rfl
      · have : (own k).value (w.V far three) = 1 - w.y := by
          cases k <;> first | exact absurd rfl hk | rfl
        rw [this, Nat.cast_sub w.r1, Nat.cast_one]
        linear_combination -r0
      · cases k <;> first | exact absurd rfl hk | exact fun _ => rfl
  have xN : w.x * (1 / w.N) = w.r / w.n := by
    rw [← mean_eq]; linear_combination (w.r : ℝ) / w.n * w.mx
  cases v with
  | cons a v =>
    rw [rule, value_sel, sel_eq]
    split_ifs
    · rfl
    · simp only [value_sub, value_key, e]
      exact w.pairs_down v u i j s g a
  | nil =>
    rw [rule, value_sel, sel_eq]
    split_ifs with hj
    · subst hj
      rw [value_sel, sel_eq]
      split_ifs with hi
      · rfl
      · simp only [Moment.x, Moment.inp, Moment.sc, value_mul, value_sub, value_one, value_key, V_inp, V_mean, x0, e, fl]
        rw [w.pairs_zero u i hn g hi, ← ow]
        linear_combination w.plain s g (ins i u) * (own k).value (w.V far three) * xN
    · simp only [Moment.x, Moment.y, Moment.W, Moment.inp, Moment.sc, value_mul, value_sub, value_key, value_sel,
        V_inp, V_mean, V_W, x0, y0, e, fl]
      rw [w.pairs_power u i j hs hn g hj, ← ow, sel_eq]
      have r0 := w.ry
      split_ifs
      · linear_combination -(own k).value (w.V far three) * (M w.c j univ * w.plain s g (push i u) -
          w.plain s g (ins j (push i u))) * xN
      · linear_combination (M w.c j univ * w.plain s g (push i u) - w.plain s g (ins j (push i u))) *
          (-w.y * xN - 1 / (w.n : ℝ) * r0)
theorem off_sum (F : Row w.n → ℝ) (s : ℕ) (E : Row w.n → Row w.n) (hE : ∀ X, E X = univ \ X) :
    (mean s fun X => F X * dsum w.c (i :: h) (E X)) = M w.c i univ * (mean s fun X => F X * dsum w.c h (E X)) -
      (mean s fun X => M w.c i X * F X * dsum w.c h (E X)) -
      ((bump i h).map fun z => mean s fun X => F X * dsum w.c z (E X)).sum := by
  rw [← mean_sum, ← mean_smul, ← mean_sub, ← mean_sub]
  refine mean_congr fun X _ => ?_
  rw [hE, off_split, List.sum_map_mul_left]; ring
theorem col_ins (k : Fn) (hk : k ≠ .H) {X : Row w.n} : w.col (k, ins i v) X = M w.c i X * w.col (k, v) X := by
  rw [col, col, ← avg_mul_left]
  refine avg_congr fun Y _ => ?_
  cases k <;> first | exact absurd rfl hk | (simp only [upper, lower, wd, word_ins]; ring)
theorem off_low : w.off .H h v =
    w.x ^ h.length * mean (w.r - 1) fun Y => w.Q Y * w.wd v Y * dsum w.c h (univ \ Y) := rfl
theorem off_up {k : Fn} (hk : k ≠ .H) : w.off k h v =
    w.x ^ h.length * mean w.r fun X => w.col (k, v) X * dsum w.c h (univ \ X) := by
  cases k <;> first | exact absurd rfl hk | rfl
theorem Of_rule (fit : w.Fits far) (k : Fn) :
    w.V far three (.Of k h v) = (rule far three (.Of k h v)).value (w.V far three) := by
  have x0 : w.input 0 = w.x := fit.x
  cases h with
  | nil =>
    rw [V_Of]
    by_cases hk : k = .H
    · subst hk
      simp [rule, off, Moment.H, dsum]
    · have e : w.off k [] v = mean w.r (w.col (k, v)) := by
        cases k <;> first | exact absurd rfl hk | simp [off, dsum]
      have g : (rule far three (.Of k [] v)).value (w.V far three) = w.edge k v [] 0 := by
        cases k <;> first | exact absurd rfl hk | rfl
      have g' : w.edge k v [] 0 = w.edge k (upper k v) (lower k v) 0 := by
        cases k <;> first | exact absurd rfl hk | rfl
      rw [e, g, g', mean_col]
  | cons i h =>
    simp only [rule, Moment.x, Moment.W, Moment.inp, value_mul, value_sub, value_key, value_sum, V_inp, V_W, V_Of, x0]
    by_cases hk : k = .H
    · subst hk
      have e := w.off_sum h i (fun Y => w.Q Y * w.wd v Y) (w.r - 1) (univ \ ·) fun _ => rfl
      have e' : (mean (w.r - 1) fun Y => M w.c i Y * (w.Q Y * w.wd v Y) * dsum w.c h (univ \ Y)) =
          mean (w.r - 1) fun Y => w.Q Y * w.wd (ins i v) Y * dsum w.c h (univ \ Y) :=
        mean_congr fun Y _ => by simp only [wd, word_ins]; ring
      rw [e'] at e
      rw [List.map_congr_left (g := fun z => w.x ^ h.length * mean (w.r - 1) fun Y =>
        w.Q Y * w.wd v Y * dsum w.c z (univ \ Y)) fun z hz => by rw [off_low, bump_length i h z hz],
        List.sum_map_mul_left, off_low, off_low, off_low, List.length_cons, pow_succ, e]
      ring
    · have e := w.off_sum h i (w.col (k, v)) w.r (univ \ ·) fun _ => rfl
      have e' : (mean w.r fun Y => M w.c i Y * w.col (k, v) Y * dsum w.c h (univ \ Y)) =
          mean w.r fun Y => w.col (k, ins i v) Y * dsum w.c h (univ \ Y) :=
        mean_congr fun Y _ => by rw [w.col_ins v i k hk]
      rw [e'] at e
      rw [List.map_congr_left (g := fun z => w.x ^ h.length * mean w.r fun Y =>
        w.col (k, v) Y * dsum w.c z (univ \ Y)) fun z hz => by rw [w.off_up z v hk, bump_length i h z hz],
        List.sum_map_mul_left, w.off_up _ _ hk, w.off_up _ _ hk, w.off_up _ _ hk, List.length_cons, pow_succ, e]
      ring
theorem size_two {Y : Row w.n} (hY : Y ∈ space (w.r - 1) (Fin w.n)) : (univ \ Y).card = w.m * w.r := by
  rw [card_sdiff_of_subset (subset_univ Y), card_univ, Fintype.card_fin, (mem_powersetCard.1 hY).2]
  have := w.n_eq
  have := w.hr
  omega
theorem K_dsum_low {Y : Row w.n} (hY : Y ∈ space (w.r - 1) (Fin w.n)) : K w.r univ (dsum w.c h) Y =
    prob w.r (w.m * w.r) h.length * dsum w.c h (univ \ Y) := by
  have e := avg_dsum (c := w.c) h (S := univ \ Y) (r := w.r) (by
    rw [w.size_two hY]; exact Nat.le_mul_of_pos_left _ w.m1)
  rw [w.size_two hY] at e
  exact e
theorem far_low : w.far .H h u v = mean (w.r - 1) fun Y => w.Q Y * w.wd v Y *
    K w.r univ (fun Z => dsum w.c h Z * w.wd u Z) Y := rfl
theorem far_up {k : Fn} (hk : k ≠ .H) : w.far k h u v = mean w.r fun X => w.col (k, v) X *
    K w.r univ (fun Z => dsum w.c h Z * w.wd u Z) X := by
  cases k <;> first | exact absurd rfl hk | rfl
theorem K_word (X : Row w.n) : K w.r univ (fun Z => dsum w.c h Z * w.wd (i :: u) Z) X =
    K w.r univ (fun Z => dsum w.c (ins i h) Z * w.wd u Z) X +
      ((bump i h).map fun z => K w.r univ (fun Z => dsum w.c z Z * w.wd u Z) X).sum := by
  have l (l : List Word) : (l.map fun z => K w.r univ (fun Z => dsum w.c z Z * w.wd u Z) X).sum =
      K w.r univ (fun Z => (l.map fun z => dsum w.c z Z * w.wd u Z).sum) X := by
    induction l with
    | nil => simp [K, EMC.avg]
    | cons a l ih => rw [List.map_cons, List.sum_cons, ih, ← K_add]; rfl
  rw [l, ← K_add]
  exact avg_congr fun Z _ => w.word_split h u i Z
theorem Sg_rule (k : Fn) :
    w.V far three (.Sg k h u v) = (rule far three (.Sg k h u v)).value (w.V far three) := by
  cases u with
  | nil =>
    simp only [rule, value_mul, value_key, V_Sg, V_pr, V_Of, sel_eq]
    have p := w.pow_mx h.length
    by_cases hk : k = .H
    · subst hk
      rw [far_low, off_low, show w.size (if Fn.H.num = 0 then 2 else 1) = 1 from rfl,
        w.pr_eq (s := w.m * w.r) (by push_cast; ring), ← mean_smul, ← mean_smul]
      refine mean_congr fun Y hY => ?_
      simp only [wd, word_nil, mul_one]
      rw [show K w.r univ (fun Z => dsum w.c h Z) Y = _ from w.K_dsum_low h hY]
      linear_combination -(w.Q Y * word w.c v Y * prob w.r (w.m * w.r) h.length * dsum w.c h (univ \ Y)) * p
    · have hn : ¬ k.num = 0 := by cases k <;> first | exact absurd rfl hk | exact fun e => Nat.noConfusion e
      rw [w.far_up _ _ _ hk, w.off_up _ _ hk, ite_eq_right hn, show w.size 1 = w.d from rfl, w.pr_eq w.off_scale,
        ← mean_smul, ← mean_smul]
      refine mean_congr fun X hX => ?_
      simp only [wd, word_nil, mul_one]
      rw [show K w.r univ (fun Z => dsum w.c h Z) X = _ from w.K_dsum h hX]
      linear_combination -(w.col (k, v) X * prob w.r (w.n - w.r) h.length * dsum w.c h (univ \ X)) * p
  | cons i u =>
    simp only [rule, value_add, value_key, value_sum, V_Sg]
    by_cases hk : k = .H
    · subst hk
      simp only [far_low]
      rw [← mean_sum, ← mean_add]
      refine mean_congr fun Y _ => ?_
      rw [K_word, List.sum_map_mul_left]; ring
    · simp only [w.far_up _ _ _ hk]
      rw [← mean_sum, ← mean_add]
      refine mean_congr fun Y _ => ?_
      rw [K_word, List.sum_map_mul_left]; ring
theorem apart_low (f g : Row w.n → ℝ) : (mean w.r fun X => f X * K w.r univ (nested (w.r - 1) g) X) =
    mean (w.r - 1) fun Y => g Y * K w.r univ f Y := by
  have h : (mean w.r fun X => f X * K w.r univ (nested (w.r - 1) g) X) =
      ip w.r (nested (w.r - 1) g) (K w.r univ f) := by
    refine Eq.trans ?_ ((FixedLayer.K_symm w.r (nested (w.r - 1) g) f).trans ?_) <;>
      exact mean_congr fun X _ => mul_comm _ _
  rw [h, adj_extend w.r1 w.rn.le]
  refine mean_congr fun Y hY => ?_
  change g Y * extend Y (K w.r univ f) = _
  rw [extend_K]
  rw [compl_eq_univ_sdiff, w.size_two hY]
  have := Nat.mul_le_mul_right w.r w.hm
  have := w.hr
  omega
def beyond (g : Row w.n → ℝ) (X : Row w.n) : ℝ := K w.r univ (nested (w.r - 1) g) X
theorem beyond_sub (g f : Row w.n → ℝ) (a : ℝ) (X : Row w.n) :
    w.beyond (fun Y => a * g Y - f Y) X = a * w.beyond g X - w.beyond f X := by
  have e : nested (w.r - 1) (fun Y => a * g Y - f Y) = fun Z => a * nested (w.r - 1) g Z - nested (w.r - 1) f Z := by
    funext Z
    exact (avg_sub _ _ _).trans (congrArg (· - _) (avg_mul_left _ _ _))
  rw [beyond, e]
  exact (avg_sub _ _ _).trans (congrArg (· - _) (avg_mul_left _ _ _))
theorem apart_eq (b : Bool) : w.apart b v u z = mean w.r fun X => sel b (w.P X) 1 * w.wd v X *
    w.beyond (fun Y => w.Q Y * w.wd u Y * w.left z X Y) X := rfl
theorem apart_cons (b : Bool) : w.apart b v u (i :: z) = 2 * (w.x * M w.c i univ * w.apart b v u z) -
    w.apart b (ins i v) u z - w.apart b v (ins i u) z := by
  simp only [apart_eq]
  rw [← mean_smul, ← mean_smul, ← mean_sub, ← mean_sub]
  refine mean_congr fun X _ => ?_
  have e : (fun Y => w.Q Y * w.wd u Y * w.left (i :: z) X Y) = fun Y =>
      (2 * (w.x * M w.c i univ) - M w.c i X) * (w.Q Y * w.wd u Y * w.left z X Y) -
        w.Q Y * w.wd (ins i u) Y * w.left z X Y := by
    funext Y
    rw [left, List.map_cons, List.prod_cons, ← left, wd, wd, word_ins]; ring
  rw [e, beyond_sub]
  simp only [wd, word_ins]; ring
theorem Tr_rule (b : Bool) :
    w.V far three (.Tr b v u z) = (rule far three (.Tr b v u z)).value (w.V far three) := by
  cases z with
  | cons i z =>
    simp only [rule, Moment.W, value_mul, value_sub, value_ofNat, value_key, V_Tr, V_W]
    exact w.apart_cons v u z i b
  | nil =>
    rw [rule, V_Tr, apart_eq, value_sel]
    have e (X : Row w.n) : w.beyond (fun Y => w.Q Y * w.wd u Y * w.left [] X Y) X =
        w.beyond (fun Y => w.Q Y * w.wd u Y) X := by
      simp only [left, List.map_nil, List.prod_nil, mul_one]
    simp only [e]
    cases b with
    | true =>
      refine Eq.trans ?_ (w.pair₂_symm (.P, v) (.H, u)).symm
      refine mean_congr fun X hX => ?_
      rw [w.col_P v hX, sel_true, mul_comm]
      exact congrArg (· * _) (K_congr (fun Z _ => (w.col_H u Z).symm) X)
    | false =>
      refine (w.apart_low (fun X => 1 * w.wd v X) fun Y => w.Q Y * w.wd u Y).trans ?_
      simp only [one_mul]
      refine mean_congr fun Y _ => ?_
      exact congrArg _ (avg_congr fun Z _ => (one_mul _).symm)
theorem follows (fit : w.Fits far) (k : Key) : w.V far three k = (rule far three k).value (w.V far three) := by
  cases hs : second k with
  | true => exact w.second_rule hs
  | false =>
    cases hf : first k with
    | true => exact w.first_rule hf hs
    | false =>
      cases k with
      | inp _ | u | zp | zg | rP _ => rfl
      | sc i => exact w.scalar_rule fit i hf hs
      | W j => exact w.W_rule j
      | P v => exact w.P_rule v fit
      | H v => exact w.H_rule v
      | pr k j => exact w.pr_rule j fit k
      | Du h => exact w.Du_rule h fit
      | Mx h v => exact w.Mx_rule h v
      | ed f k v u j => exact w.ed_rule v u j fit f k
      | U k v u j => exact w.U_rule v u j k
      | C h v => exact w.C_rule h v fit
      | Rs h v => exact w.Rs_rule h v
      | rH v j => exact w.rH_rule v j fit
      | G c d => exact w.G_rule c d
      | F c d => exact w.F_rule c d
      | ds c d => exact w.ds_rule c d
      | sp k v u i j => exact w.sp_rule v u i j fit k
      | Of k h v => exact w.Of_rule h v fit k
      | Sg k h u v => exact w.Sg_rule h v u k
      | Tr b v u z => exact w.Tr_rule v u z b
      | _ => first | exact Bool.noConfusion hs | exact Bool.noConfusion hf
end Erdos1020.Averages.World
end
end

-- Averages.Pairs
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
theorem miss_prod (n j : ℕ) : ∀ k, k + j ≤ n →
    ((n - k).choose j : ℝ) / n.choose j = ∏ i ∈ range k, ((n : ℝ) - i - j) / (n - i) := by
  intro k
  induction k with
  | zero =>
    intro h
    rw [Nat.sub_zero, div_self (by exact_mod_cast (Nat.choose_pos (by omega)).ne'), prod_range_zero]
  | succ k ih =>
    intro h
    rw [prod_range_succ, ← ih (by omega)]
    obtain ⟨a, ha⟩ : ∃ a, n - k = a + 1 := ⟨n - k - 1, by omega⟩
    have hn : (n : ℝ) - k = a + 1 := by
      rw [← Nat.cast_sub (by omega), ha]; push_cast; ring
    have key := Nat.choose_mul_succ_eq a j
    have key' : (a.choose j : ℝ) * (a + 1) = (a + 1).choose j * ((a : ℝ) + 1 - j) := by
      have h₁ : ((a + 1 - j : ℕ) : ℝ) = (a : ℝ) + 1 - j := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← h₁]; exact_mod_cast key
    rw [show n - (k + 1) = a by omega, ha, hn, div_mul_div_comm, div_eq_div_iff]
    · linear_combination (n.choose j : ℝ) * key'
    · exact_mod_cast (Nat.choose_pos (by omega)).ne'
    · have : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos (by omega)
      positivity
theorem target_mass {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) : 1 - target (m + 1) r = mass m r := by
  rw [target_eq (n := (m + 1) * r - 1) (by omega) hr rfl]
  have hs : m * r + r = (m + 1) * r := by ring
  have hmr : m ≤ m * r := Nat.le_mul_of_pos_right _ (by omega)
  have h := miss_prod ((m + 1) * r - 1) (r - 1) m (by omega)
  rw [ChordCut.avoidance, show m + 1 - 1 = m from rfl]
  push_cast
  rw [h, sub_sub_cancel, mass]
  refine prod_congr rfl fun i _ => ?_
  have h₀ : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h₁ : (((m + 1) * r - 1 : ℕ) : ℝ) = (m + 1) * r - 1 := by
    rw [Nat.cast_sub (Nat.mul_pos (by omega) (by omega))]; push_cast; ring
  have h₂ : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h₁, h₂, show (m : ℝ) - i * (1 / r) = (m * r - i) / r by field_simp,
    show (m : ℝ) + 1 - (i + 1) * (1 / r) = ((m + 1) * r - 1 - i) / r by field_simp; ring,
    div_div_div_cancel_right₀ h₀.ne']
  congr 1; ring
theorem low_mass {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    lowWeight (m + 1) r = (1 - 1 / (r : ℝ)) * mass m r * (1 - 1 / (r : ℝ) * mass m r)⁻¹ := by
  have h := failure_ratio (k := m + 1) (by omega) hr
  rw [eMin, target_mass hm hr] at h
  rw [lowWeight, show failure (m + 1) r = (1 - 1 / (r : ℝ)) * mass m r by linear_combination -h,
    show target (m + 1) r = 1 - mass m r by rw [← target_mass hm hr]; ring, div_eq_mul_inv]
  congr 2; ring
theorem rest_pos {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) : 0 < 1 - 1 / (r : ℝ) * mass m r := by
  have h := failure_pos (k := m + 1) (by omega) hr
  have h' := target_pos (k := m + 1) (by omega) hr
  have e := failure_ratio (k := m + 1) (by omega) hr
  rw [eMin, target_mass hm hr] at e
  have t := target_mass hm hr
  linarith
section
variable {m r : ℕ} {G : Family ((m + 1) * r - 1)} {H : Row ((m + 1) * r - 1) → ℝ}
def markScale (far : Bool) (m r : ℕ) : ℝ :=
  (mass m r * (upWeight m r + lowWeight m r * FixedLayer.wide m r) +
    sel far 0 (13 / 100 * (lowWeight m r - lowWeight (m + 1) r))) / (m + 1)
def World.of (p : FixedLayer.Balanced (m + 1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r) {h : ℝ} (pos : 0 < h)
    (s : Scalars) : World where
  n := (m + 1) * r - 1
  m := m
  r := r
  G := G
  H := H
  h := h
  input i := (inputs m r s).getD i 0
  hm := hm
  hr := hr
  pop := rfl
  pair := p
  pos := pos
variable (p : FixedLayer.Balanced (m + 1) r G H) (hm : 2 ≤ m) (hr : 3 ≤ r)
theorem World.fits {far : Bool} (pos : 0 < markScale far m r) (s : Scalars) :
    (World.of p hm hr pos s).Fits far := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have b := low_mass (m := k + 1) (r := r) (by omega) (by omega)
  have B := low_mass (m := k) (r := r) (by omega) (by omega)
  have u := rest_pos (m := k + 1) (r := r) (by omega) (by omega)
  have v := rest_pos (m := k) (r := r) (by omega) (by omega)
  have hx : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have change : 1 / ((k + 1 : ℕ) : ℝ) * ((1 - 1 / (r : ℝ)) *
      ((mass k r - mass (k + 1) r) / (1 / ((k + 1 : ℕ) : ℝ))) *
        ((1 - 1 / (r : ℝ) * mass k r) * (1 - 1 / (r : ℝ) * mass (k + 1) r))⁻¹) =
      lowWeight (k + 1) r - lowWeight (k + 1 + 1) r := by
    rw [b, B]
    generalize 1 / (r : ℝ) = y at *
    generalize mass (k + 1) r = E at *
    generalize mass k r = F at *
    have := u.ne'; have := v.ne'
    field_simp
    ring
  refine ⟨rfl, rfl, b, B, change, ?_⟩
  have e : (1 + 1 / ((k + 1 : ℕ) : ℝ))⁻¹ = (k + 1 : ℕ) / ((k + 1 : ℕ) + 1) := by field_simp
  change ((k + 1 : ℕ) : ℝ) * markScale far (k + 1) r = mass (k + 1) r *
    (upWeight (k + 1) r + lowWeight (k + 1) r * FixedLayer.wide (k + 1) r) *
      (1 + 1 / ((k + 1 : ℕ) : ℝ))⁻¹ + sel far 0 (13 / 100 * (1 / ((k + 1 : ℕ) : ℝ)) *
        ((1 - 1 / (r : ℝ)) * ((mass k r - mass (k + 1) r) / (1 / ((k + 1 : ℕ) : ℝ))) *
          ((1 - 1 / (r : ℝ) * mass k r) * (1 - 1 / (r : ℝ) * mass (k + 1) r))⁻¹) *
            (1 + 1 / ((k + 1 : ℕ) : ℝ))⁻¹)
  rw [mul_assoc (13 / 100 : ℝ), change, e, markScale]
  cases far <;> simp only [sel_true, sel_false] <;> ring
end
end Erdos1020.Averages
end
end

-- Averages.Psd
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
structure Psd {α : Type} (φ : α → α → ℝ) : Prop where
  symm : ∀ a b, φ a b = φ b a
  pos : ∀ (n : ℕ) (a : Fin n → α), Slice.Positive fun i j => φ (a i) (a j)
namespace Psd
variable {α β ι : Type} {φ ψ : α → α → ℝ}
theorem form_add {n : ℕ} (a : Fin n → ℝ) (M N : Fin n → Fin n → ℝ) :
    form a a (fun i j => M i j + N i j) = form a a M + form a a N := by
  simp only [form, mul_add, sum_add_distrib]
theorem form_smul {n : ℕ} (a : Fin n → ℝ) (z : ℝ) (M : Fin n → Fin n → ℝ) :
    form a a (fun i j => z * M i j) = z * form a a M := by
  simp only [form, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem form_scale {n : ℕ} (a f : Fin n → ℝ) (M : Fin n → Fin n → ℝ) :
    form a a (fun i j => f i * f j * M i j) = form (fun i => a i * f i) (fun i => a i * f i) M := by
  simp only [form, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem add (h : Psd φ) (k : Psd ψ) : Psd fun a b => φ a b + ψ a b where
  symm a b := by rw [h.symm, k.symm]
  pos n a c := by rw [form_add]; exact add_nonneg (h.pos n a c) (k.pos n a c)
theorem smul {z : ℝ} (hz : 0 ≤ z) (h : Psd φ) : Psd fun a b => z * φ a b where
  symm a b := by rw [h.symm]
  pos n a c := by rw [form_smul]; exact mul_nonneg hz (h.pos n a c)
theorem comap (g : β → α) (h : Psd φ) : Psd fun a b => φ (g a) (g b) where
  symm a b := h.symm (g a) (g b)
  pos n a := h.pos n fun i => g (a i)
theorem scale (f : α → ℝ) (h : Psd φ) : Psd fun a b => f a * f b * φ a b where
  symm a b := by rw [h.symm, mul_comm (f a)]
  pos n a c := by
    rw [form_scale c (fun i => f (a i)) fun i j => φ (a i) (a j)]
    exact h.pos n a _
theorem congr (h : Psd φ) (e : ∀ a b, ψ a b = φ a b) : Psd ψ := by
  rwa [show ψ = φ from funext fun a => funext (e a)]
theorem square (f : α → ℝ) : Psd fun a b => f a * f b where
  symm a b := mul_comm _ _
  pos n a c := by
    have : form c c (fun i j => f (a i) * f (a j)) = (∑ i, c i * f (a i)) ^ 2 := by
      rw [form, sq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_assoc, mul_sum (a := f (a i))]
      exact congrArg _ (sum_congr rfl fun j _ => by ring)
    rw [this]; exact sq_nonneg _
theorem zero : Psd fun _ _ : α => 0 where
  symm _ _ := rfl
  pos n a c := by simp [form]
theorem sum (s : Finset ι) {φ : ι → α → α → ℝ} (h : ∀ i ∈ s, Psd (φ i)) :
    Psd fun a b => ∑ i ∈ s, φ i a b := by
  classical
  induction s using Finset.induction with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))
def blend (p : α → Bool) (t : ℝ) (φ : α → α → ℝ) (a b : α) : ℝ := if p a = p b then φ a b else t * φ a b
theorem blend_psd (p : α → Bool) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : Psd φ) : Psd (blend p t φ) := by
  refine ((h.smul t0).add (((h.scale fun a => if p a then 1 else 0).add
    (h.scale fun a => if p a then 0 else 1)).smul (sub_nonneg.2 t1))).congr fun a b => ?_
  rw [blend]
  cases p a <;> cases p b <;> simp <;> ring
end Psd
variable {α : Type} (V : Key → ℝ)
structure Good (M : Mat) : Prop where
  full : M.entries.length = M.size * (M.size + 1) / 2
  pos : PosSemi M.size (M.entries.map (·.value V))
theorem gramFrom_length (f : α → α → Expr) (cols : List α) : ∀ pre : List α,
    pre.length * (pre.length + 1) / 2 + (gramFrom f pre cols).length =
      (pre.length + cols.length) * (pre.length + cols.length + 1) / 2 := by
  induction cols with
  | nil => intro pre; simp [gramFrom]
  | cons b cols ih =>
    intro pre
    have h := ih (pre ++ [b])
    rw [List.length_append, List.length_singleton, tri_succ] at h
    rw [gramFrom, List.length_append, List.length_map, List.length_append, List.length_singleton,
      List.length_cons, show pre.length + (cols.length + 1) = pre.length + 1 + cols.length by ring, ← h]
    ring
theorem gramFrom_get (f : α → α → Expr) (cols : List α) : ∀ (pre : List α) (i j : ℕ) (a b : α),
    pre.length ≤ j → i ≤ j → (pre ++ cols)[i]? = some a → (pre ++ cols)[j]? = some b →
    (gramFrom f pre cols)[j * (j + 1) / 2 + i - pre.length * (pre.length + 1) / 2]? = some (f a b) := by
  induction cols with
  | nil =>
    intro pre i j a b hj _ _ hb
    rw [List.append_nil] at hb
    have := (List.getElem?_eq_some_iff.1 hb).1
    omega
  | cons c cols ih =>
    intro pre i j a b hj hi ha hb
    rcases Nat.eq_or_lt_of_le hj with e | hj
    · rw [← e, Nat.add_sub_cancel_left, gramFrom]
      have hc : c = b := by
        rw [← e, List.getElem?_append_right le_rfl, Nat.sub_self] at hb
        simpa using hb
      have hi' : i < (pre ++ [c]).length := by simp; omega
      have ha' : (pre ++ [c])[i]? = some a := by
        rw [← ha, ← List.singleton_append (l := cols), ← List.append_assoc, List.getElem?_append_left hi']
      rw [List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map, ha', hc]; rfl
    · have h := ih (pre ++ [c]) i j a b (by simp; omega) hi (by simpa using ha) (by simpa using hb)
      rw [List.length_append, List.length_singleton, tri_succ] at h
      have mono : (pre.length + 1) * (pre.length + 1 + 1) / 2 ≤ j * (j + 1) / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul hj (by omega))
      rw [tri_succ] at mono
      rw [gramFrom, List.getElem?_append_right (by simp; omega), ← h]
      congr 1
      simp
      omega
variable {V}
theorem gram_good {cols : List α} {f : α → α → Expr} {φ : α → α → ℝ} (h : Psd φ)
    (e : ∀ a ∈ cols, ∀ b ∈ cols, (f a b).value V = φ a b) : Good V (gram cols f) where
  full := by
    have h := gramFrom_length f cols []
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_div, Nat.zero_add] at h
    exact h
  pos := by
    intro c
    have entry : ∀ i j : Fin cols.length, ((gram cols f).entries.map (·.value V)).getD (tri i j) 0 =
        φ cols[i] cols[j] := by
      have low : ∀ i j : Fin cols.length, i ≤ j →
          ((gram cols f).entries.map (·.value V)).getD (j * (j + 1) / 2 + i) 0 = φ cols[i] cols[j] := by
        intro i j hij
        have := gramFrom_get f cols [] i j cols[i] cols[j] (Nat.zero_le _) hij (by simp) (by simp)
        simp only [List.length_nil, Nat.zero_mul, Nat.zero_div, Nat.sub_zero] at this
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, show (gram cols f).entries = gramFrom f [] cols from rfl,
          this]
        exact e _ (List.getElem_mem _) _ (List.getElem_mem _)
      intro i j
      rcases le_total i j with hij | hij
      · rw [tri, max_eq_right (by exact_mod_cast hij), min_eq_left (by exact_mod_cast hij), low i j hij]
      · rw [tri, max_eq_left (by exact_mod_cast hij), min_eq_right (by exact_mod_cast hij), low j i hij, h.symm]
    have := h.pos cols.length (fun i => cols[i]) fun i => c i
    refine this.trans_eq ?_
    change _ = ∑ i ∈ range cols.length, ∑ j ∈ range cols.length, _
    rw [form, ← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range cols.length, c i * c j *
      ((gram cols f).entries.map (·.value V)).getD (tri i j) 0)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => c i * c j *
      ((gram cols f).entries.map (·.value V)).getD (tri i j) 0), mul_sum]
    exact sum_congr rfl fun j _ => by rw [entry]; ring
theorem one_good {a : Expr} (h : 0 ≤ a.value V) : Good V ⟨1, [a]⟩ where
  full := by simp
  pos := by
    intro c
    simp only [sum_range_one, tri, max_self, min_self, List.map_cons, List.map_nil]
    exact mul_nonneg (mul_self_nonneg _) h
theorem tri_lt {i j n : ℕ} (hi : i < n) (hj : j < n) : tri i j < n * (n + 1) / 2 := by
  have h : max i j + 1 ≤ n := max_lt hi hj
  have := Nat.div_le_div_right (c := 2) (Nat.mul_le_mul h (Nat.succ_le_succ h))
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, tri_succ] at this
  have : min i j ≤ max i j := min_le_max
  rw [tri]; omega
theorem all_good (Ms : List Mat) (h : ∀ M ∈ Ms, Good V M) :
    AllPosSemi (Ms.map (·.size)) ((Ms.flatMap (·.entries)).map (·.value V)) := by
  induction Ms with
  | nil => trivial
  | cons M Ms ih =>
    have g := h M (List.mem_cons_self ..)
    have hl : (M.entries.map (·.value V)).length = M.size * (M.size + 1) / 2 := by
      rw [List.length_map, g.full]
    rw [List.flatMap_cons, List.map_append]
    refine ⟨fun c => ?_, ?_⟩
    · refine (g.pos c).trans_eq ?_
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      have : tri i j < (M.entries.map (·.value V)).length := by
        rw [hl]
        exact tri_lt (mem_range.1 hi) (mem_range.1 hj)
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left this]
    · rw [← hl, List.drop_left]
      exact ih fun M hM => h M (List.mem_cons_of_mem _ hM)
end Erdos1020.Averages
end
end

