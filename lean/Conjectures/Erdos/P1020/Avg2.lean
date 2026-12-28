import Conjectures.Erdos.P1020.Avg1

-- SPDX-License-Identifier: Apache-2.0
/- Adapted from Rasmus Hjulskov, erdos-1020-lean, for v4.36.
   Files combined, proof steps updated, certificate storage revised.
   Attribution and notices in this proof's entry file. -/
-- Averages.Deleted
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
variable {α : Type}
theorem joint_psd {n r : ℕ} {W : Row n → Row n → ℝ} (F : α → Row n → Row n → ℝ)
    (hW : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r - 1) X, 0 ≤ W X Y) :
    Psd fun a b => JointAvg r fun X Y => W X Y * (F a X Y * F b X Y) where
  symm a b := by simp only [mul_comm (F a _ _)]
  pos n a := FixedLayer.joint_positive W (fun i => F (a i)) hW
namespace World
variable (w : World) {far three : Bool}
def Weight (k : Fn) : Prop := k = .P ∨ k = .D ∨ k = .h
theorem two_nonneg {k : Fn} (hk : Weight k) {X Y : Row w.n} (hX : X ∈ space w.r (Fin w.n))
    (hY : Y ∈ layer (w.r - 1) X) : 0 ≤ w.two k X Y := by
  rcases hk with rfl | rfl | rfl
  · change 0 ≤ 1 - ind w.G X
    have : ind w.G X ≤ 1 := by unfold ind; split <;> norm_num
    linarith
  · exact sub_nonneg.2 (FixedLayer.fail_order w.pair.toPair w.r1 hX hY)
  · change 0 ≤ 1 - (1 - w.H Y)
    have := (w.pair.toPair.range Y).1
    linarith
def feature (V : Key → ℝ) (s : Row w.n → ℝ) (a : Column) (X Y : Row w.n) : ℝ :=
  match a with
  | none => s X
  | some p => p.z.value V * w.wd p.w X * del w.c p.j X Y
def heavy : Column → Bool
  | none => false
  | some p => !(Nat.beq p.j 0)
def root (a : Column) : ℝ := if heavy a then √(w.r : ℝ) else 1
def measure (V : Key → ℝ) (W : Row w.n → Row w.n → ℝ) : Column → Column → ℝ :=
  Psd.blend heavy (√(w.r : ℝ) * w.input 7) fun a b => w.root a * w.root b *
    JointAvg w.r fun X Y => W X Y * (w.feature V w.S a X Y * w.feature V w.S b X Y)
structure Sigma : Prop where
  nonneg : 0 ≤ w.input 7
  le : w.input 7 ^ 2 * w.r ≤ 1
variable {w} in
theorem Sigma.root (h : w.Sigma) : 0 ≤ √(w.r : ℝ) * w.input 7 ∧ √(w.r : ℝ) * w.input 7 ≤ 1 := by
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h.nonneg, ?_⟩
  have h₂ : (√(w.r : ℝ) * w.input 7) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_comm]
    exact h.le
  exact (pow_le_one_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h.nonneg) two_ne_zero).1 h₂
theorem measure_psd (σ : w.Sigma) (V : Key → ℝ) {W : Row w.n → Row w.n → ℝ}
    (hW : ∀ X ∈ space w.r (Fin w.n), ∀ Y ∈ layer (w.r - 1) X, 0 ≤ W X Y) : Psd (w.measure V W) := by
  have h : Psd fun a b => JointAvg w.r fun X Y => W X Y * (w.feature V w.S a X Y * w.feature V w.S b X Y) :=
    joint_psd (w.feature V w.S) hW
  have h₂ := h.scale w.root
  obtain ⟨t0, t1⟩ := σ.root
  rw [measure]
  exact Psd.blend_psd heavy t0 t1 h₂
theorem del_zero {X : Row w.n} {i : Fin w.n} (hi : i ∈ X) : del w.c 0 X (X.erase i) = 1 := by
  rw [del_erase hi, pow_zero]
theorem edge_pair (g : Row w.n → ℝ) (k : Fn) (v u : Word) (i j : ℕ) : w.edgeOf g k (merge v u) [] (i + j) =
    Averages.weight w.r (i + j) * JointAvg w.r fun X Y => w.two k X Y *
      (g X * (w.wd v X * del w.c i X Y) * (w.wd u X * del w.c j X Y)) := by
  rw [edgeOf, ed]
  congr 1
  refine joint_congr w.r1 fun X _ a ha => ?_
  simp only [del_erase ha, wd, word_merge, word_nil]
  ring
theorem weight_heavy (i : ℕ) (v : Word) (z : Expr) : Averages.weight w.r i = w.root (some ⟨v, i, z⟩) ^ 2 := by
  unfold Averages.weight root heavy
  cases i with
  | zero => simp
  | succ i =>
    have : (!(Nat.beq (i + 1) 0)) = true := rfl
    simp only [this, ite_true, Nat.succ_ne_zero, ite_false]
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
variable {w}
theorem cross (i j : ℕ) (v u : Word) (z z' : Expr) :
    Averages.weight w.r (i + j) * (sel (Nat.beq i 0) (sel (Nat.beq j 0) 1 Moment.σ)
      (sel (Nat.beq j 0) Moment.σ 1)).value (w.V far three) =
    if heavy (some ⟨v, i, z⟩) = heavy (some ⟨u, j, z'⟩) then
      w.root (some ⟨v, i, z⟩) * w.root (some ⟨u, j, z'⟩) else
        √(w.r : ℝ) * w.input 7 * (w.root (some ⟨v, i, z⟩) * w.root (some ⟨u, j, z'⟩)) := by
  have hr : √(w.r : ℝ) * √(w.r : ℝ) = w.r := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have σ : (Moment.σ).value (w.V far three) = w.input 7 := rfl
  have h (i : ℕ) : Nat.beq (i + 1) 0 = false := rfl
  have h₀ : Nat.beq 0 0 = true := rfl
  cases i <;> cases j <;> simp only [Averages.weight, root, heavy, h, h₀, σ, value_one, sel_true,
    sel_false, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, reduceCtorEq, ite_false,
    Nat.add_eq_zero_iff, Nat.succ_ne_zero, and_false, and_self]
  · linear_combination -w.input 7 * hr
  · linear_combination -w.input 7 * hr
  · linear_combination -hr
theorem feature_none (V : Key → ℝ) (s : Row w.n → ℝ) (X Y : Row w.n) : w.feature V s none X Y = s X := rfl
theorem edge_single (g : Row w.n → ℝ) (k : Fn) (u : Word) (j : ℕ) : w.edgeOf g k u [] j =
    Averages.weight w.r (0 + j) * JointAvg w.r fun X Y => w.two k X Y * (g X * (w.wd u X * del w.c j X Y)) := by
  rw [edgeOf, ed, Nat.zero_add]
  congr 1
  refine congrArg _ (funext fun X => funext fun Y => ?_)
  simp only [wd, word_nil]
  ring
variable (w) in
def energy (k : Fn) : ℝ := JointAvg w.r fun X Y => w.two k X Y * (w.S X * w.S X)
variable (w) in
def slack (far three : Bool) (k : Fn) : ℝ := (rest k).value (w.V far three) - w.energy k
def end₀ : Column → ℝ
  | none => 1
  | some _ => 0
theorem deletion_value (k : Fn) (a b : Column) : (Moment.deletion k a b).value (w.V far three) =
    w.measure (w.V far three) (w.two k) a b + w.slack far three k * (end₀ a * end₀ b) := by
  have join (z : ℝ) (F : Row w.n → Row w.n → ℝ) : JointAvg w.r (fun X Y => z * F X Y) = z * JointAvg w.r F :=
    joint_smul z F
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [Moment.deletion, measure, Psd.blend, root, heavy, ite_true, Bool.false_eq_true, ite_false, end₀, slack,
        feature_none, energy]
      ring
    | some b =>
      obtain ⟨u, j, z⟩ := b
      have h := cross (w := w) (far := far) (three := three) 0 j [] u z z
      have e := edge_single (w := w) w.S k u j
      have h₀ : heavy (some ⟨[], 0, z⟩) = heavy none := rfl
      have h₁ : w.root (some ⟨[], 0, z⟩) = w.root none := rfl
      rw [h₀, h₁, show Nat.beq 0 0 = true from rfl, sel_true] at h
      simp only [Moment.deletion, value_mul, value_key, Moment.ef, V_ef, e, end₀, measure, Psd.blend,
        mul_zero, add_zero]
      have J : (JointAvg w.r fun X Y => w.two k X Y * (w.feature (w.V far three) w.S none X Y *
          w.feature (w.V far three) w.S (some ⟨u, j, z⟩) X Y)) = z.value (w.V far three) *
          JointAvg w.r fun X Y => w.two k X Y * (w.S X * (w.wd u X * del w.c j X Y)) := by
        rw [← join]
        refine congrArg _ (funext fun X => funext fun Y => ?_)
        simp only [feature]; ring
      rw [J]
      generalize JointAvg w.r _ = t at *
      split_ifs at h ⊢ <;> linear_combination z.value (w.V far three) * t * h
  | some a =>
    obtain ⟨v, i, y⟩ := a
    cases b with
    | none =>
      have h := cross (w := w) (far := far) (three := three) i 0 v [] y y
      have e := edge_single (w := w) w.S k v i
      have h₀ : heavy (some ⟨[], 0, y⟩) = heavy none := rfl
      have h₁ : w.root (some ⟨[], 0, y⟩) = w.root none := rfl
      rw [h₀, h₁, show Nat.beq 0 0 = true from rfl, sel_true, sel_true, Nat.add_zero] at h
      rw [Nat.zero_add] at e
      simp only [Moment.deletion, value_mul, value_key, Moment.ef, V_ef, e, end₀, measure, Psd.blend, zero_mul]
      have J : (JointAvg w.r fun X Y => w.two k X Y * (w.feature (w.V far three) w.S (some ⟨v, i, y⟩) X Y *
          w.feature (w.V far three) w.S none X Y)) = y.value (w.V far three) *
          JointAvg w.r fun X Y => w.two k X Y * (w.S X * (w.wd v X * del w.c i X Y)) := by
        rw [← join]
        refine congrArg _ (funext fun X => funext fun Y => ?_)
        simp only [feature]; ring
      rw [J]
      generalize JointAvg w.r _ = t at *
      split_ifs at h ⊢ <;> linear_combination y.value (w.V far three) * t * h
    | some b =>
      obtain ⟨u, j, z⟩ := b
      have h := cross (w := w) (far := far) (three := three) i j v u y z
      have e := w.edge_pair (fun _ => 1) k v u i j
      simp only [Moment.deletion, value_mul, value_key, Moment.ed, V_ed, edge_eq, Nat.add_eq, e, end₀, measure,
        Psd.blend, mul_zero, add_zero]
      have J : (JointAvg w.r fun X Y => w.two k X Y * (w.feature (w.V far three) w.S (some ⟨v, i, y⟩) X Y *
          w.feature (w.V far three) w.S (some ⟨u, j, z⟩) X Y)) =
          y.value (w.V far three) * z.value (w.V far three) *
          JointAvg w.r fun X Y => w.two k X Y *
            (1 * (w.wd v X * del w.c i X Y) * (w.wd u X * del w.c j X Y)) := by
        rw [← join]
        refine congrArg _ (funext fun X => funext fun Y => ?_)
        simp only [feature]; ring
      rw [J]
      generalize JointAvg w.r _ = t at *
      split_ifs at h ⊢ <;> linear_combination y.value (w.V far three) * z.value (w.V far three) * t * h
theorem energy_eq (k : Fn) : w.energy k = w.edgeOf (fun X => w.S X ^ 2) k [] [] 0 := by
  rw [energy, edgeOf, ed, Averages.weight, ite_eq_left rfl, one_mul]
  refine joint_congr w.r1 fun X _ i hi => ?_
  rw [del_zero w hi, word_nil, word_nil]; ring
theorem half : 2 * w.r ≤ w.n := by
  have := w.n_eq
  have := Nat.mul_le_mul_right w.r w.hm
  have := w.hr
  omega
theorem slack_nonneg {k : Fn} (hk : Weight k) : 0 ≤ w.slack far three k := by
  rw [slack, energy_eq]
  have hP : (Moment.rest .P).value (w.V far three) = w.edgeOf (fun X => w.S X ^ 2) .P [] [] 0 := by
    rw [edge_P]
    exact mean_congr fun X _ => by
      rw [push_zero, wd, word_nil, mul_one]
  rcases hk with rfl | rfl | rfl
  · rw [hP, sub_self]
  · exact (sub_self _).ge
  · have hh : (Moment.rest .h).value (w.V far three) = w.V far three (.sc .quad) -
        (Moment.rest .P).value (w.V far three) - w.edgeOf (fun X => w.S X ^ 2) .D [] [] 0 := by
      rw [show Moment.rest .h = sc .quad - .key .zp - .key .zg from rfl, value_sub, value_sub]; rfl
    have hq : w.V far three (.sc .quad) = (FixedLayer.capTwo w.n w.r - FixedLayer.capThree w.n w.r) *
        w.edgeOf w.S .R [] [] 0 + FixedLayer.capTwo w.n w.r * FixedLayer.capThree w.n w.r *
          (varLimit w.n w.m w.r w.e (mean (w.r - 1) w.H) - linearGram w.r w.T w.T) := by
      rw [w.first_rule (k := .sc .quad) rfl rfl, rule, Moment.scalar]
      simp only [value_add, value_mul, value_sub, value_key, Moment.sc, Moment.ef, V_a2, V_a3, V_ef, V_var, V_v1]
    have hR : w.edgeOf w.S .R [] [] 0 = ip w.r w.T w.S := by
      rw [show w.edgeOf w.S .R [] [] 0 = _ from w.col_mean w.S [] .R]
      exact mean_congr fun X hX => by rw [w.col_T hX]
    have h1 : w.edgeOf (fun X => w.S X ^ 2) .one [] [] 0 = ip w.r w.S w.S := by
      rw [edge_one]
      exact mean_congr fun X _ => by
        rw [push_zero, wd, word_nil]; ring
    have b := FixedLayer.curve_bound w.pair w.hr half
    rw [hh, hP, hq, hR, edge_h, edge_D, h1]
    change ip w.r w.S w.S ≤ (FixedLayer.capTwo w.n w.r - FixedLayer.capThree w.n w.r) * ip w.r w.T w.S +
      FixedLayer.capTwo w.n w.r * FixedLayer.capThree w.n w.r *
        (varLimit w.n w.m w.r w.e (mean (w.r - 1) w.H) - linearGram w.r w.T w.T) at b
    linarith
theorem deletion_psd (σ : w.Sigma) {k : Fn} (hk : Weight k) :
    Psd fun a b => (Moment.deletion k a b).value (w.V far three) :=
  ((w.measure_psd σ _ fun _ hX _ hY => w.two_nonneg hk hX hY).add
    ((Psd.square end₀).smul (slack_nonneg hk))).congr (deletion_value k)
end World
end Erdos1020.Averages
end
end

-- Averages.Exchanges
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable {w : World} {far three : Bool}
theorem c_anti : Antitone w.c := FixedLayer.mark_antitone w.pair.toPair w.hm w.r2 w.pop w.pos.le
variable (w) in
abbrev Known : Prop := LSStatement w.m w.r
theorem gate_nonneg (ls : Known w) : ∀ X ∈ w.G, 0 ≤ w.gate X :=
  FixedLayer.gate_nonneg w.pair.toPair w.hm w.r2 w.pop ls
theorem gate_two (ls : Known w) {k : Fn} (hk : k = .D ∨ k = .h) {X Y : Row w.n}
    (hX : X ∈ space w.r (Fin w.n)) (hY : Y ∈ layer (w.r - 1) X) : 0 ≤ w.two k X Y * w.gate X := by
  by_cases h : X ∈ w.G
  · exact mul_nonneg (w.two_nonneg (hk.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h)) hX hY)
      (gate_nonneg ls X h)
  · have e : w.Q Y = 1 := by
      change 1 - w.H Y = 1
      rw [FixedLayer.lower_zero w.pair.toPair w.r1 hX h hY, sub_zero]
    have e' : w.P X = 1 := by
      change 1 - ind w.G X = 1
      rw [ind, ite_eq_right h, sub_zero]
    have : w.two k X Y = 0 := by
      rcases hk with rfl | rfl
      · change w.Q Y - w.P X = 0
        rw [e, e', sub_self]
      · change 1 - w.Q Y = 0
        rw [e, sub_self]
    rw [this, zero_mul]
theorem support_psd (ls : Known w) {k : Fn} (hk : k = .D ∨ k = .h) :
    Psd fun a b : Word × Expr => (a.2 * b.2 * .key (.U k (merge a.1 b.1) [] 0)).value (w.V far three) := by
  have hW : ∀ X ∈ space w.r (Fin w.n), ∀ Y ∈ layer (w.r - 1) X, 0 ≤ w.two k X Y * w.gate X :=
    fun X hX Y hY => gate_two ls hk hX hY
  have h := joint_psd (α := Word × Expr) (fun a (X _ : Row w.n) => w.wd a.1 X) hW
  refine (h.scale fun a => a.2.value (w.V far three)).congr fun a b => ?_
  rw [value_mul, value_mul, value_key, V_U, edgeOf, ed, Averages.weight, ite_eq_left rfl, one_mul]
  congr 1
  refine joint_congr w.r1 fun X _ i hi => ?_
  rw [del_zero w hi, word_nil, word_merge]; ring
theorem sum_rule {κ : Type} (V : κ → ℝ) (f : ℕ → Rule κ) (j : ℕ) :
    (Rule.sumOf f (List.range (Nat.succ j))).value V = ∑ q ∈ range (j + 1), (f q).value V := by
  rw [value_sum]; rfl
theorem edge_sum (g : Row w.n → ℝ) (v u : Word) (j : ℕ) : w.edgeOf g .H v u j =
    mean w.r fun X => (∑ i ∈ X, w.Q (X.erase i) * g X * w.wd v X *
      (Averages.weight w.r j * w.wd u (X.erase i) * w.c i ^ j)) / w.r := by
  rw [edgeOf, ed, JointAvg, ← avg_mul_left]
  refine avg_congr fun X hX => ?_
  rw [delete_avg w.r1 (mem_powersetCard.1 hX).2, mul_div_assoc', mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [del_erase hi]
  change _ * (w.Q _ * _ * _ * _ * _) = _
  ring
variable (w) in
def turn (a : Word × ℕ) (X : Row w.n) (i j : Fin w.n) : ℝ := w.wd a.1 X * (w.c i + w.c j) ^ a.2
theorem mean_range {n s : ℕ} (F : ℕ → Row n → ℝ) (j : ℕ) :
    ∑ q ∈ range j, mean s (F q) = mean s fun X => ∑ q ∈ range j, F q X :=
  (mean_sum (List.range j) F).symm
theorem pivot_sum (g : Row w.n → ℝ) (v : Word) (j : ℕ) :
    (mean w.r fun X => (∑ i ∈ X, ∑ k ∈ X, g X * (w.Q (X.erase i) * (w.c i - w.c k)) *
      (w.wd v X * (w.c i + w.c k) ^ j)) / w.r) =
    ∑ q ∈ range (j + 1), (j.choose q : ℝ) *
      ((if q = 0 then 1 - w.y else w.y) * w.edgeOf g .H v (push q []) (j - q + 1) -
        (if q = j then 1 else w.y) * w.edgeOf g .H v [q + 1] (j - q)) := by
  have hr : (w.r : ℝ) ≠ 0 := w.rpos.ne'
  simp only [edge_sum, ← mean_smul, ← mean_sub]
  rw [mean_range]
  refine mean_congr fun X hX => ?_
  have card : X.card = w.r := (mem_powersetCard.1 hX).2
  simp only [mul_div_assoc', ← sub_div, ← sum_div]
  congr 1
  simp only [mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ sum_comm
  refine sum_congr rfl fun i hi => ?_
  have h₁ : ∑ k ∈ X, g X * (w.Q (X.erase i) * (w.c i - w.c k)) * (w.wd v X * (w.c i + w.c k) ^ j) =
      w.Q (X.erase i) * g X * w.wd v X *
        ∑ k ∈ X.erase i, (w.c i - w.c k) * (w.c k + w.c i) ^ j := by
    rw [← add_sum_erase _ _ hi, sub_self, mul_sum]
    simp only [mul_zero, zero_mul, zero_add]
    exact sum_congr rfl fun k _ => by rw [add_comm (w.c k)]; ring
  have h₂ : ∑ k ∈ X.erase i, (w.c i - w.c k) * (w.c k + w.c i) ^ j = ∑ q ∈ range (j + 1),
      (j.choose q : ℝ) * (M w.c q (X.erase i) * w.c i ^ (j - q + 1) - M w.c (q + 1) (X.erase i) * w.c i ^ (j - q)) := by
    simp only [add_pow, mul_sum, M, sum_mul, ← sum_sub_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => sum_congr rfl fun k _ => ?_
    ring
  rw [h₁, h₂, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have hq : q ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hq)
  have a₁ : (if q = 0 then 1 - w.y else w.y) * (Averages.weight w.r (j - q + 1) * w.wd (push q []) (X.erase i)) =
      M w.c q (X.erase i) := by
    rw [Averages.weight, ite_eq_right (Nat.succ_ne_zero _)]
    split_ifs with h
    · subst h
      rw [push_zero, wd, word_nil, M]
      simp only [pow_zero, sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem hi, card,
        Nat.cast_sub w.r1, Nat.cast_one]
      linear_combination -w.ry
    · rw [wd, word_push h, word_nil]
      linear_combination M w.c q (X.erase i) * w.ry
  have a₂ : (if q = j then 1 else w.y) * (Averages.weight w.r (j - q) * w.wd [q + 1] (X.erase i)) =
      M w.c (q + 1) (X.erase i) := by
    rw [Averages.weight, wd, word_cons, word_nil]
    by_cases h : q = j
    · rw [ite_eq_left h, ite_eq_left (by omega)]; ring
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      linear_combination M w.c (q + 1) (X.erase i) * w.ry
  rw [← a₁, ← a₂]
  ring
variable (w) in
def door (f : Bool) : Row w.n → ℝ := sel f w.gate fun _ => 1
theorem pivot_value (fit : w.Fits far) (f : Bool) (a b : Word × ℕ) : (pivotOf f a b).value (w.V far three) =
    FixedLayer.pivot w.r w.Q w.c (w.door f) w.turn a b := by
  have e (v u : Word) (i : ℕ) : (sel f (.key (.U .H v u i)) (Moment.ed .H v u i)).value (w.V far three) =
      w.edgeOf (w.door f) .H v u i := by
    cases f with
    | true => rfl
    | false => exact (w.edge_eq v u i .H)
  have y0 : (Moment.y).value (w.V far three) = w.y := fit.y
  rw [pivotOf, value_key, w.first_rule rfl rfl, rule]
  simp only []
  rw [sum_rule]
  have h := pivot_sum (w := w) (w.door f) (merge a.1 b.1) (a.2 + b.2)
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine sum_congr rfl fun q _ => ?_
    simp only [value_mul, value_sub, value_nat, e, Moment.sc, sel_eq,
      apply_ite (Rule.value (w.V far three)), y0, value_one, value_key, V_R]
    rfl
  · refine mean_congr fun X _ => ?_
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    simp only [turn, wd, word_merge, pow_add]; ring
theorem pivot_psd (fit : w.Fits far) (ls : Known w) (f : Bool) :
    Psd fun a b => (pivotOf f a b).value (w.V far three) := by
  have hU : ∀ X ∈ w.G, 0 ≤ w.door f X := by
    cases f with
    | true => exact gate_nonneg ls
    | false => exact fun _ _ => zero_le_one
  have sym (a : Word × ℕ) : Slice.Sym (w.turn a) := fun X i j => by rw [turn, turn, add_comm]
  have h : Psd fun a b => FixedLayer.pivot w.r w.Q w.c (w.door f) w.turn a b := by
    refine ⟨fun a b => ?_, fun n a => ?_⟩
    · unfold FixedLayer.pivot
      simp only [mul_comm (w.turn a _ _ _)]
    · exact FixedLayer.pivot_measure w.pair.toPair c_anti hU (fun i => w.turn (a i)) fun i => sym (a i)
  exact h.congr (pivot_value fit f)
variable (w) in
def move (a : Point) (X : Row w.n) (i j : Fin w.n) : ℝ := w.wd a.w (X.erase i) * (w.c i + w.c j) ^ a.j
theorem swap_sum (s : ℕ) (g : Row w.n → ℝ) (v : Word) (j : ℕ) :
    FixedLayer.Swaps s (fun X a b => g X * (w.c b - w.c a) * (w.wd v (X.erase a) * (w.c a + w.c b) ^ j)) =
    ∑ q ∈ range (j + 1), (j.choose q : ℝ) *
      (w.pairs s g v [] q (j - q + 1) - w.pairs s g v [] (q + 1) (j - q)) := by
  simp only [pairs, ← mean_smul, ← mean_sub]
  rw [mean_range]
  refine mean_congr fun X _ => ?_
  simp only [mul_div_assoc', ← sub_div, ← sum_div]
  congr 1
  simp only [mul_sum, ← sum_sub_distrib]
  refine Eq.trans ?_ sum_comm
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ sum_comm
  refine sum_congr rfl fun b _ => ?_
  rw [add_pow, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [wd, wd, word_nil]; ring
def side : Fn → ℕ → ℕ
  | .P, r => r
  | _, r => r - 1
variable (w) in
def lost : Fn → Row w.n → ℝ
  | .P => w.P
  | _ => w.Q
theorem swap_value (k : Fn) (a b : Point) :
    (a.z * b.z * .key (.sw k (merge a.w b.w) (Nat.add a.j b.j))).value (w.V far three) =
    a.z.value (w.V far three) * b.z.value (w.V far three) *
      FixedLayer.Swaps (side k w.r) (fun X i j => w.lost k X * (w.c j - w.c i) *
        (w.move a X i j * w.move b X i j)) := by
  have e (i j : ℕ) : w.V far three (.sp k (merge a.w b.w) [] i j) =
      w.pairs (side k w.r) (w.lost k) (merge a.w b.w) [] i j := by cases k <;> rfl
  rw [value_mul, value_mul, value_key, w.first_rule rfl rfl, rule, sum_rule]
  congr 1
  refine Eq.trans ?_ ((swap_sum (w := w) (side k w.r) (w.lost k) (merge a.w b.w) (a.j + b.j)).symm.trans ?_)
  · refine sum_congr rfl fun q _ => ?_
    simp only [value_mul, value_sub, value_nat, value_key, e]
    rfl
  · refine FixedLayer.swaps_congr fun X _ i _ j _ => ?_
    simp only [move, wd, word_merge, pow_add]; ring
theorem swap_psd {k : Fn} (hk : k = .P ∨ k = .H) :
    Psd fun a b : Point => (a.z * b.z * .key (.sw k (merge a.w b.w) (Nat.add a.j b.j))).value (w.V far three) := by
  have inv (a : Point) (X : Row w.n) (i j : Fin w.n) (_ : i ∈ X) (hj : j ∉ X) :
      w.move a (FixedLayer.swap X i j) j i = w.move a X i j := by
    rw [move, move, FixedLayer.swap_erase hj, add_comm]
  have h : Psd fun a b => FixedLayer.Swaps (side k w.r) (fun X i j => w.lost k X * (w.c j - w.c i) *
      (w.move a X i j * w.move b X i j)) := by
    refine ⟨fun a b => ?_, fun n a => ?_⟩
    · simp only [mul_comm (w.move a _ _ _)]
    · rcases hk with rfl | rfl
      · exact FixedLayer.upper_swap w.pair.toPair c_anti (fun i => w.move (a i)) fun i => inv (a i)
      · exact FixedLayer.lower_swap w.pair.toPair c_anti (fun i => w.move (a i)) fun i => inv (a i)
  exact (h.scale fun a => a.z.value (w.V far three)).congr (swap_value k)
end Erdos1020.Averages.World
end
end

-- Averages.Bands
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
theorem linear_cov {n r : ℕ} (hr : 1 ≤ r) (hn : r < n) (c : Fin n → ℝ) (g : Row n → ℝ) :
    linearGram r (lin c) g = cov r (lin c) g := by
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set a := (∑ i, c i) / n with ha
  have zero : ∑ i, (c i - a) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ha, mul_div_cancel₀ _ npos.ne',
      sub_self]
  have split : ∀ X ∈ space r (Fin n), lin c X = lin (fun i => c i - a) X + r * a := by
    intro X hX
    simp only [lin, sum_sub_distrib, sum_const, (mem_powersetCard.1 hX).2, nsmul_eq_mul]
    ring
  have room : r ≤ Fintype.card (Fin n) := by simpa using hn.le
  have z₁ : mean r (linPart r g) = 0 := avg_lin room (sum_coeff r g)
  have z₂ : mean r (lin fun i => c i - a) = 0 := avg_lin room zero
  have e₁ : linearGram r (lin c) g = ip r (lin c) (linPart r g) :=
    FixedLayer.linear_moment hr hn (lin c) (sum_coeff r g)
  have e₂ (f : Row n → ℝ) : ip r (lin c) f = ip r f (lin fun i => c i - a) + r * a * mean r f := by
    rw [mean, ← avg_mul_left, ip, ip, Spec.dot, Spec.dot, ← avg_add]
    exact avg_congr fun X hX => by rw [split X hX]; ring
  have e₃ : mean r (lin c) = r * a := by
    have h := avg_congr split
    rw [avg_add, avg_const (powersetCard_nonempty.2 (by simpa using hn.le))] at h
    exact h.trans (by rw [show EMC.avg _ _ = 0 from z₂, zero_add])
  rw [e₁, e₂, FixedLayer.linear_moment hr hn g zero, z₁, cov, e₂, e₃]
  ring
namespace World
variable {w : World} {far three : Bool}
variable (w) in
def law (X : Row w.n) (t : Row w.n × Bool) : ℝ :=
  if t.1 ∈ layer (w.r - 1) X then (if t.2 then w.Q t.1 else 1 - w.Q t.1) / (layer (w.r - 1) X).card else 0
theorem law_expect {X : Row w.n} (f : Row w.n × Bool → ℝ) : Slice.expect (w.law X) f =
    EMC.avg (layer (w.r - 1) X) fun Y => w.Q Y * f (Y, true) + (1 - w.Q Y) * f (Y, false) := by
  rw [Slice.expect, Fintype.sum_prod_type, EMC.avg, sum_div]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ layer (w.r - 1) X), filter_mem_eq_inter, univ_inter, add_eq_left.2]
  · refine sum_congr rfl fun Y hY => ?_
    simp only [law, hY, ite_true, Fintype.sum_bool, Bool.false_eq_true, ite_false]
    ring
  · refine sum_eq_zero fun Y hY => ?_
    simp only [law, (mem_filter.1 hY).2, ite_false, zero_mul, Fintype.sum_bool, add_zero]
def bitTwo (k : Fn) (p q : ℝ) (A B : ℝ) : ℝ := match k with
  | .H => q
  | .P => p
  | .R => A * p + B * q
  | .one => 1
  | .D => q - p
  | .h => 1 - q
variable (w) in
def bitCol (c : Col) (X : Row w.n) (t : Row w.n × Bool) : ℝ :=
  bitTwo c.1 (w.P X) (if t.2 then 1 else 0) w.A w.B * w.wd (upper c.1 c.2) X * w.wd (lower c.1 c.2) t.1
theorem bit_mean (c : Col) (X : Row w.n) : Slice.cond w.law w.bitCol c X = w.col c X := by
  rw [Slice.cond, law_expect, col]
  refine avg_congr fun Y _ => ?_
  obtain ⟨k, v⟩ := c
  cases k <;> simp only [bitCol, bitTwo, two, ite_true, Bool.false_eq_true, ite_false] <;> ring
variable (w) in
def joint (c d : Col) : ℝ := jointR w.r w.law w.bitCol c d
theorem law_nonneg : ∀ X ∈ space w.r (Fin w.n), ∀ t, 0 ≤ w.law X t := by
  intro X _ t
  rw [law]
  have h := w.pair.toPair.range t.1
  have q : 0 ≤ w.Q t.1 ∧ w.Q t.1 ≤ 1 := by
    change 0 ≤ 1 - w.H t.1 ∧ 1 - w.H t.1 ≤ 1
    constructor <;> linarith
  split_ifs
  · exact div_nonneg q.1 (Nat.cast_nonneg _)
  · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · exact le_rfl
theorem law_one : ∀ X ∈ space w.r (Fin w.n), ∑ t, w.law X t = 1 := by
  intro X hX
  have h := law_expect (X := X) fun _ => 1
  rw [Slice.expect] at h
  simp only [mul_one] at h
  rw [h]
  have : (fun Y => w.Q Y + (1 - w.Q Y)) = fun _ => (1 : ℝ) := by funext Y; ring
  rw [this, avg_const (w.sub_layer hX)]
theorem band_psd : (Psd fun c d => FixedLayer.capTwo w.n w.r * w.joint c d -
      FixedLayer.higherGram w.r (w.col c) (w.col d)) ∧
    Psd fun c d => FixedLayer.capThree w.n w.r * w.joint c d +
      FixedLayer.higherGram w.r (w.col c) (w.col d) := by
  have sym (c d : Col) : w.joint c d = w.joint d c := by
    unfold joint jointR
    simp only [mul_comm (w.bitCol c _ _), mul_comm (mean w.r (Slice.cond w.law w.bitCol c))]
    rw [FixedLayer.linear_symm]
  have key (n : ℕ) (a : Fin n → Col) (z : Fin n → ℝ) :=
    FixedLayer.higher_joint w.hr half w.law (fun i => w.bitCol (a i)) law_nonneg law_one z
  have e (n : ℕ) (a : Fin n → Col) : (fun i j => FixedLayer.higherGram w.r
      (Slice.cond w.law (fun i => w.bitCol (a i)) i) (Slice.cond w.law (fun i => w.bitCol (a i)) j)) =
      fun i j => FixedLayer.higherGram w.r (w.col (a i)) (w.col (a j)) := by
    have : ∀ i, Slice.cond w.law (fun i => w.bitCol (a i)) i = w.col (a i) :=
      fun i => funext fun X => bit_mean (a i) X
    funext i j
    rw [this, this]
  constructor
  · refine ⟨fun c d => by rw [sym, F_symm], fun n a z => ?_⟩
    have h := (key n a z).2
    rw [e] at h
    have s : form z z (fun i j => FixedLayer.capTwo w.n w.r * w.joint (a i) (a j) +
        -1 * FixedLayer.higherGram w.r (w.col (a i)) (w.col (a j))) =
        FixedLayer.capTwo w.n w.r * form z z (fun i j => w.joint (a i) (a j)) +
          -1 * form z z (fun i j => FixedLayer.higherGram w.r (w.col (a i)) (w.col (a j))) := by
      rw [Psd.form_add, Psd.form_smul, Psd.form_smul]
    have t : (fun i j => FixedLayer.capTwo w.n w.r * w.joint (a i) (a j) -
        FixedLayer.higherGram w.r (w.col (a i)) (w.col (a j))) = fun i j =>
        FixedLayer.capTwo w.n w.r * w.joint (a i) (a j) +
          -1 * FixedLayer.higherGram w.r (w.col (a i)) (w.col (a j)) := by funext i j; ring
    rw [t, s, neg_one_mul]
    exact sub_nonneg.2 h
  · refine ⟨fun c d => by rw [sym, F_symm], fun n a z => ?_⟩
    have h := (key n a z).1
    rw [e] at h
    rw [Psd.form_add, Psd.form_smul]
    have : -FixedLayer.capThree w.n w.r * form z z (fun i j => w.joint (a i) (a j)) ≤ _ := h
    linarith
def Usual (k : Fn) : Prop := k = .P ∨ k = .H ∨ k = .R
theorem edge_two (k : Fn) (v v' u u' : Word) : w.edge k (merge v v') (merge u u') 0 = mean w.r fun X =>
    EMC.avg (layer (w.r - 1) X) fun Y => w.two k X Y * (w.wd v X * w.wd v' X) * (w.wd u Y * w.wd u' Y) := by
  rw [edge, ed, Averages.weight, ite_eq_left rfl, one_mul]
  refine joint_congr w.r1 fun X _ i hi => ?_
  rw [del_zero w hi, word_merge, word_merge, mul_one]
theorem lost_two {X Y : Row w.n} (hX : X ∈ space w.r (Fin w.n)) (hY : Y ∈ layer (w.r - 1) X) :
    w.P X * w.P X = w.P X ∧ w.P X * w.Q Y = w.P X := by
  have h := FixedLayer.fail_order w.pair.toPair w.r1 hX hY
  have h₁ := (w.pair.toPair.range Y).1
  by_cases hg : X ∈ w.G
  · have : w.P X = 0 := by
      change 1 - ind w.G X = 0
      rw [ind, ite_eq_left hg, sub_self]
    rw [this]; simp
  · have e : w.P X = 1 := by
      change 1 - ind w.G X = 1
      rw [ind, ite_eq_right hg, sub_zero]
    have e' : w.Q Y = 1 := by
      refine le_antisymm (by change 1 - w.H Y ≤ 1; linarith) ?_
      rw [← e]; exact h
    rw [e, e']; simp
theorem inn_value {c d : Col} (hc : Usual c.1) (hd : Usual d.1) : w.V far three (.inn c d) =
    mean w.r fun X => Slice.expect (w.law X) fun t => w.bitCol c X t * w.bitCol d X t := by
  have AB : w.A = 1 - w.B := rfl
  rw [w.first_rule rfl rfl, rule]
  obtain ⟨k, v⟩ := c
  obtain ⟨l, u⟩ := d
  have key (p : ℝ → ℝ → ℝ) (hp : ∀ X ∈ space w.r (Fin w.n), ∀ Y ∈ layer (w.r - 1) X, p (w.P X) (w.Q Y) =
      w.Q Y * (bitTwo k (w.P X) 1 w.A w.B * bitTwo l (w.P X) 1 w.A w.B) +
        (1 - w.Q Y) * (bitTwo k (w.P X) 0 w.A w.B * bitTwo l (w.P X) 0 w.A w.B)) :
      (mean w.r fun X => EMC.avg (layer (w.r - 1) X) fun Y => p (w.P X) (w.Q Y) *
        (w.wd (upper k v) X * w.wd (upper l u) X) * (w.wd (lower k v) Y * w.wd (lower l u) Y)) =
      mean w.r fun X => Slice.expect (w.law X) fun t => w.bitCol (k, v) X t * w.bitCol (l, u) X t := by
    refine mean_congr fun X hX => ?_
    rw [law_expect]
    refine avg_congr fun Y hY => ?_
    rw [hp X hX Y hY]
    simp only [bitCol, ite_true, Bool.false_eq_true, ite_false]
    ring
  have two (k : Fn) (v v' u u' : Word) := edge_two (w := w) k v v' u u'
  have join (a : ℝ) (F G : Row w.n → Row w.n → ℝ) : JointAvg w.r F + a * JointAvg w.r G =
      JointAvg w.r fun X Y => F X Y + a * G X Y := by rw [joint_add, joint_smul]
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> dsimp only [innRule] <;>
    simp only [Moment.ed, value_add, value_mul, value_key, V_ed, two, Moment.sc, V_B]
  · refine Eq.trans ?_ (key (fun p _ => p) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo]; linear_combination -(lost_two hX hY).1
  · refine Eq.trans ?_ (key (fun p _ => p) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo]; linear_combination -(lost_two hX hY).2
  · refine Eq.trans ?_ (key (fun p _ => p) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo, AB]; linear_combination -(1 - w.B) * (lost_two hX hY).1 - w.B * (lost_two hX hY).2
  · refine Eq.trans ?_ (key (fun p _ => p) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo]; linear_combination -(lost_two hX hY).2
  · refine Eq.trans ?_ (key (fun _ q => q) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo]; ring
  · refine Eq.trans ?_ (key (fun p q => w.A * p + w.B * q) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo, AB]; linear_combination -(1 - w.B) * (lost_two hX hY).2
  · refine Eq.trans ?_ (key (fun p _ => p) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo, AB]; linear_combination -(1 - w.B) * (lost_two hX hY).1 - w.B * (lost_two hX hY).2
  · refine Eq.trans ?_ (key (fun p q => w.A * p + w.B * q) fun X hX Y hY => ?_)
    · rfl
    · simp only [bitTwo, AB]; linear_combination -(1 - w.B) * (lost_two hX hY).2
  · refine Eq.trans ?_ (key (fun p q => p + w.B * w.B * (q - p)) fun X hX Y hY => ?_)
    · refine (join (w.B * w.B) _ _).trans ?_
      refine avg_congr fun X _ => avg_congr fun Y _ => ?_
      change _ + _ * ((w.Q Y - w.P X) * _ * _) = _
      change w.P X * _ * _ + _ = _
      ring
    · simp only [bitTwo, AB]
      linear_combination -(1 - w.B) ^ 2 * (lost_two hX hY).1 - 2 * (1 - w.B) * w.B * (lost_two hX hY).2
theorem tail_value {c d : Col} (hc : Usual c.1) (hd : Usual d.1) :
    w.V far three (.tl c d) = w.joint c d := by
  have e : ∀ c, Slice.cond w.law w.bitCol c = w.col c := fun c => funext (bit_mean c)
  rw [w.second_rule rfl, rule, value_sub, value_sub, value_mul, avgCol_value, avgCol_value, value_key, value_key,
    V_sorted_G, inn_value hc hd, joint, jointR]
  simp only [e]
  rfl
theorem tail_sorted {c d : Col} (hc : Usual c.1) (hd : Usual d.1) :
    w.V far three (sorted .tl c d) = w.joint c d := by
  have sym : w.joint c d = w.joint d c := by
    unfold joint jointR
    simp only [mul_comm (w.bitCol c _ _), mul_comm (mean w.r (Slice.cond w.law w.bitCol c))]
    rw [FixedLayer.linear_symm]
  rw [sorted]
  cases wordLe (c.1.num :: c.2) (d.1.num :: d.2)
  · rw [sel_false, tail_value hd hc, sym]
  · rw [sel_true, tail_value hc hd]
theorem usual_cols {three : Bool} : ∀ c ∈ cols three, Usual c.1 := by
  intro c hc
  unfold Usual
  cases three <;> simp [cols, sel] at hc <;> aesop
theorem above_value {c d : Col} (hc : Usual c.1) (hd : Usual d.1) : (above c d).value (w.V far three) =
    FixedLayer.capTwo w.n w.r * w.joint c d - FixedLayer.higherGram w.r (w.col c) (w.col d) := by
  rw [above, value_sub, value_mul, value_key, value_key, tail_sorted hc hd, V_sorted_F]; rfl
theorem below_value {c d : Col} (hc : Usual c.1) (hd : Usual d.1) : (below c d).value (w.V far three) =
    FixedLayer.capThree w.n w.r * w.joint c d + FixedLayer.higherGram w.r (w.col c) (w.col d) := by
  rw [below, value_add, value_mul, value_key, value_key, tail_sorted hc hd, V_sorted_F]; rfl
variable (w) in
def vec : Col ⊕ Word → Row w.n → ℝ
  | .inl c => w.col c
  | .inr v => w.wd v
theorem linear_psd : Psd fun a b : Col ⊕ Word => linearGram w.r (w.vec a) (w.vec b) :=
  ⟨fun _ _ => FixedLayer.linear_symm _ _ _, fun _ a => FixedLayer.linear_positive w.r fun i => w.vec (a i)⟩
def Flat : Col ⊕ Word → Prop
  | .inl _ => True
  | .inr v => ∃ i, v = [i]
theorem word_linear (i : ℕ) (g : Row w.n → ℝ) : linearGram w.r (w.wd [i]) g = cov w.r (w.wd [i]) g := by
  have : w.wd [i] = lin fun p => w.c p ^ i := funext (w.wd_one i)
  rw [this, linear_cov w.r1 w.rn]
theorem edge_merge (k : Fn) (v u z : Word) : w.edge k (merge z v) u 0 = w.edgeOf (w.wd z) k v u 0 := by
  rw [edge, edgeOf, ed, ed]
  congr 1
  refine congrArg _ (funext fun X => funext fun Y => ?_)
  rw [word_merge, wd]; ring
theorem linear_value {a b : Col ⊕ Word} (ha : Flat a) (hb : Flat b) : (linear a b).value (w.V far three) =
    linearGram w.r (w.vec a) (w.vec b) := by
  have half (i : ℕ) (d : Col) : w.V far three (.pj [i] d) = linearGram w.r (w.wd [i]) (w.col d) := by
    rw [w.first_rule rfl rfl, rule, value_sub, value_mul, avgCol_value, word_linear, cov]
    simp only [Moment.ed, value_key, V_ed]
    rw [edge_merge, mean_word]
    congr 1
    refine (w.col_mean (w.wd [i]) d.2 d.1).trans ?_
    exact mean_congr fun X _ => mul_comm _ _
  have both (i j : ℕ) : w.V far three (.pw [i] [j]) = linearGram w.r (w.wd [i]) (w.wd [j]) := by
    rw [w.first_rule rfl rfl, rule, value_sub, value_mul, word_linear, cov]
    simp only [Moment.ed, value_key, V_ed]
    rw [mean_word, mean_word, mean_word]
    congr 1
    exact mean_congr fun X _ => word_merge _ _ _
  cases a with
  | inl c =>
    cases b with
    | inl d => exact w.V_sorted_G c d
    | inr v =>
      obtain ⟨i, rfl⟩ := hb
      exact (half i c).trans (FixedLayer.linear_symm _ _ _)
  | inr v =>
    obtain ⟨i, rfl⟩ := ha
    cases b with
    | inl d => exact half i d
    | inr u =>
      obtain ⟨j, rfl⟩ := hb
      change w.V far three (sel (wordLe [i] [j]) (.pw [i] [j]) (.pw [j] [i])) = _
      cases wordLe [i] [j]
      · rw [sel_false, both, FixedLayer.linear_symm]; rfl
      · rw [sel_true, both]; rfl
end World
end Erdos1020.Averages
end
end

-- Averages.Floors
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
theorem coeff_one_sub {n r : ℕ} (hn : r ≤ n) (f : Row n → ℝ) : coeff r (fun X => 1 - f X) = -coeff r f := by
  funext i
  have pos : (space r (Fin n)).Nonempty := powersetCard_nonempty.2 (by simpa using hn)
  have k := avg_coord (α := Fin n) (k := r) (by simpa using hn) i
  rw [Pi.neg_apply]
  unfold coeff
  simp only [sub_mul, one_mul, avg_sub]
  unfold space at pos
  rw [k, avg_const pos]
  ring
theorem linear_one_sub {n r : ℕ} (hn : r ≤ n) (f g : Row n → ℝ) :
    linearGram r (fun X => 1 - f X) (fun X => 1 - g X) = linearGram r f g := by
  have e (h : Row n → ℝ) (X : Row n) : linPart r (fun X => 1 - h X) X = -linPart r h X := by
    rw [linPart, linPart, coeff_one_sub hn]
    simp only [lin, Pi.neg_apply, sum_neg_distrib]
  rw [linearGram, linearGram, ip, ip, Spec.dot, Spec.dot]
  exact avg_congr fun X _ => by rw [e, e, neg_mul_neg]
namespace World
variable {w : World} {far three : Bool}
theorem col_low {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) :
    w.col (.H, []) X = 1 - nested (w.r - 1) w.H X := by
  rw [w.col_H]
  simp only [word_nil, mul_one]
  change nested (w.r - 1) (fun Y => 1 - w.H Y) X = _
  rw [nested, avg_sub, avg_const (w.sub_layer hX), nested]
theorem col_up {X : Row w.n} (hX : X ∈ space w.r (Fin w.n)) : w.col (.P, []) X = 1 - ind w.G X := by
  rw [w.col_P [] hX]; exact mul_one _
theorem K_low (X : Row w.n) : K w.r univ (nested (w.r - 1) (FixedLayer.lowFail w.H)) X =
    K w.r univ (w.col (.H, [])) X := by
  have e : nested (w.r - 1) (FixedLayer.lowFail w.H) = w.col (.H, []) := by
    funext Z
    rw [w.col_H]
    simp only [word_nil, mul_one]
    rfl
  rw [e]
theorem mean_low : mean w.r (w.col (.H, [])) = mean (w.r - 1) w.Q := by
  have h := w.mean_col [] .H
  rw [← h]
  change w.edge .H [] [] 0 = _
  rw [w.edge_H]; simp only [word_nil, mul_one]
theorem cross_nonneg : 0 ≤ linearGram w.r (w.col (.H, [])) (w.col (.P, [])) := by
  rw [linear_congr (fun X hX => col_low hX) (fun X hX => col_up hX), linear_one_sub w.rn.le,
    FixedLayer.linear_symm]
  exact w.pair.toPair.cross w.r2 w.rn
theorem linear_mix (c : Col) : linearGram w.r (w.col c) (w.col (.R, [])) =
    w.A * linearGram w.r (w.col c) (w.col (.P, [])) + w.B * linearGram w.r (w.col c) (w.col (.H, [])) := by
  have s := fun d => FixedLayer.linear_moment w.r1 w.rn (w.col d) (sum_coeff w.r (w.col c))
  have t : ∀ d, linearGram w.r (w.col c) (w.col d) = ip w.r (w.col d) (linPart w.r (w.col c)) := fun d => by
    rw [FixedLayer.linear_symm]; exact s d
  rw [t, t, t, ip, ip, ip, Spec.dot, Spec.dot, Spec.dot, ← avg_mul_left, ← avg_mul_left, ← avg_add]
  exact avg_congr fun X hX => by rw [w.mix_col hX]; ring
theorem cov_value : w.V far three (.sc .cov) = w.A * linearGram w.r (w.col (.H, [])) (w.col (.P, [])) := by
  rw [w.first_rule rfl rfl]
  simp only [rule, Checker.Moment.scalar, sc, value_sub, value_mul, value_key, V_G, V_B]
  rw [linear_mix]; ring
theorem A_pos : 0 < w.A := up_pos w.hm w.r2
theorem cov_nonneg : 0 ≤ w.V far three (.sc .cov) := by
  rw [cov_value]; exact mul_nonneg A_pos.le cross_nonneg
theorem fail_input (fit : w.Fits far) : 1 - target w.m w.r = w.input 3 := by
  obtain ⟨m, hm⟩ : ∃ m, w.m = m + 1 := ⟨w.m - 1, by have := w.hm; omega⟩
  have m1 : 1 ≤ m := by have := w.hm; omega
  have h₁ := low_mass m1 w.r2
  have p₁ := rest_pos m1 w.r2
  have h₂ := fit.low'
  have b := low_pos w.hm w.r2
  rw [hm] at h₂ b ⊢
  rw [target_mass m1 w.r2]
  change _ = (1 - 1 / (w.r : ℝ)) * _ * (1 - 1 / (w.r : ℝ) * _)⁻¹ at h₂
  have p₂ : 1 - 1 / (w.r : ℝ) * w.input 3 ≠ 0 := by
    intro z
    rw [z, inv_zero, mul_zero] at h₂
    exact b.ne' h₂
  have y1 : 1 / (w.r : ℝ) < 1 := by
    rw [div_lt_one w.rpos]
    exact_mod_cast lt_of_lt_of_le (by norm_num) w.hr
  rw [← div_eq_mul_inv, eq_div_iff p₁.ne'] at h₁
  rw [← div_eq_mul_inv, eq_div_iff p₂] at h₂
  have y0 := w.y_pos
  change 0 < 1 / (w.r : ℝ) at y0
  generalize lowWeight (m + 1) w.r = B at *
  generalize 1 / (w.r : ℝ) = y at *
  have q : 0 < 1 - y + B * y := by nlinarith
  exact mul_left_cancel₀ q.ne' (by linear_combination -h₁ + h₂)
theorem gpos_nonneg (fit : w.Fits far) (ls : Known w) : 0 ≤ w.V far three (.sc .gpos) := by
  have lt := w.rn
  have h : 0 ≤ mean w.r fun X => ind w.G X * (K w.r univ (w.col (.H, [])) X - w.input 3) := by
    refine div_nonneg (sum_nonneg fun X hX => ?_) (Nat.cast_nonneg _)
    by_cases g : X ∈ w.G
    · refine mul_nonneg (ind_range w.G X).1 (sub_nonneg.2 ?_)
      have f := FixedLayer.fail_floor w.pair.toPair w.hm w.r2 w.pop ls X g
      rw [fail_input fit] at f
      exact f.trans_eq (K_low X)
    · rw [show ind w.G X = 0 by rw [ind, ite_eq_right g], zero_mul]
  have e₁ : (mean w.r fun X => ind w.G X * (K w.r univ (w.col (.H, [])) X - w.input 3)) =
      mean w.r (w.col (.H, [])) - w.input 3 - w.pair₂ (.H, []) (.P, []) + w.input 3 * mean w.r w.P := by
    have s : ∀ X ∈ space w.r (Fin w.n), ind w.G X * (K w.r univ (w.col (.H, [])) X - w.input 3) =
        (K w.r univ (w.col (.H, [])) X - K w.r univ (w.col (.H, [])) X * w.col (.P, []) X) -
          (w.input 3 - w.input 3 * w.P X) := fun X hX => by
      rw [col_up hX]
      change _ = _ - (_ - _ * (1 - ind w.G X)); ring
    rw [mean_congr s, mean_sub, mean_sub, mean_sub, mean_smul, w.mean_one lt.le, w.K_mean]
    change _ - w.pair₂ (.H, []) (.P, []) - _ = _
    ring
  have mH := mean_low (w := w)
  have hd (d : Col) : w.pair₂ (.H, []) d = mean w.r (w.col (.H, [])) * mean w.r (w.col d) -
      rate w.n w.r * linearGram w.r (w.col (.H, [])) (w.col d) +
      rate w.n w.r ^ 2 * FixedLayer.higherGram w.r (w.col (.H, [])) (w.col d) :=
    FixedLayer.disjoint_pair w.r2 lt _ _
  have mx : w.pair₂ (.H, []) (.R, []) = w.A * w.pair₂ (.H, []) (.P, []) + w.B * w.pair₂ (.H, []) (.H, []) := by
    rw [w.pair₂_symm, w.pair₂_mix, w.pair₂_symm (.P, [])]
  have mR : mean w.r (w.col (.R, [])) = w.A * mean w.r w.P + w.B * mean (w.r - 1) w.Q := by
    rw [mean_congr fun X hX => w.mix_col hX, mean_add, mean_smul, mean_smul, mH,
      mean_congr fun X hX => (w.col_P [] hX).trans (mul_one _)]
  have goal : w.V far three (.sc .gpos) = w.A * mean w.r fun X => ind w.G X *
      (K w.r univ (w.col (.H, [])) X - w.input 3) := by
    rw [w.second_rule rfl, e₁]
    simp only [rule, Checker.Moment.scalar, sc, inp, value_add, value_sub, value_mul, value_one, value_key, V_A, V_p,
      V_s, V_inp, V_rho, V_F, V_B]
    rw [w.first_rule (k := .sc .cov) rfl rfl]
    simp only [rule, Checker.Moment.scalar, sc, value_sub, value_mul, value_key, V_G, V_B]
    rw [hd (.R, []), hd (.H, []), mR, mH] at mx
    rw [mH]
    linear_combination -mx
  rw [goal]
  exact mul_nonneg A_pos.le h
theorem gate_mean : w.edgeOf w.gate .h [] [] 0 = ip w.r (nested (w.r - 1) w.H) w.gate := by
  rw [edgeOf, Averages.ed, Averages.weight, ite_eq_left rfl, one_mul, ip, Spec.dot, JointAvg]
  refine avg_congr fun X hX => ?_
  rw [nested, ← avg_mul_right]
  refine avg_congr fun Y hY => ?_
  have del0 : del w.c 0 X Y = 1 := by
    obtain ⟨i, hi, rfl⟩ := deletion w.r1 hX hY
    exact w.del_zero hi
  rw [del0, word_nil, word_nil]
  change (1 - (1 - w.H Y)) * w.gate X * 1 * 1 * 1 = _
  ring
theorem gate_point (ls : Known w) {Y : Row w.n} (hY : Y ∈ space (w.r - 1) (Fin w.n)) :
    w.H Y * (w.d * extend Y fun X => K w.r univ (w.col (.H, [])) X - w.B) ≤ w.H Y * extend Y w.gate := by
  rcases (w.pair.toPair.range Y).1.eq_or_lt with z | z
  · rw [← z, zero_mul, zero_mul]
  have a := FixedLayer.lower_gate w.pair.toPair w.hm w.r2 w.pop ls z
  have ne : (layer 1 Yᶜ).Nonempty := powersetCard_nonempty.2 (by
    have := (mem_powersetCard.1 hY).2
    have := w.rn
    rw [card_compl, Fintype.card_fin]; omega)
  have e : (extend Y fun X => K w.r univ (w.col (.H, [])) X - w.B) =
      extend Y (K w.r univ (nested (w.r - 1) (FixedLayer.lowFail w.H))) - w.B := by
    unfold extend
    rw [avg_sub, avg_const ne]
    exact congrArg (· - w.B) (avg_congr fun I _ => (K_low _).symm)
  rw [e]
  exact mul_le_mul_of_nonneg_left a z.le
theorem gate_floor (ls : Known w) :
    w.d * ip w.r (nested (w.r - 1) w.H) (fun X => K w.r univ (w.col (.H, [])) X - w.B) ≤
      ip w.r (nested (w.r - 1) w.H) w.gate := by
  rw [adj_extend w.r1 w.rn.le, adj_extend w.r1 w.rn.le, ip, ip, Spec.dot, Spec.dot, ← avg_mul_left]
  refine avg_mono fun Y hY => le_trans (le_of_eq ?_) (gate_point ls hY)
  ring
theorem low_pair : ip w.r (nested (w.r - 1) w.H) (fun X => K w.r univ (w.col (.H, [])) X - w.B) =
    mean w.r (w.col (.H, [])) - w.pair₂ (.H, []) (.H, []) - (w.B - w.B * mean w.r (w.col (.H, []))) := by
  have s : ∀ X ∈ space w.r (Fin w.n), nested (w.r - 1) w.H X * (K w.r univ (w.col (.H, [])) X - w.B) =
      (K w.r univ (w.col (.H, [])) X - K w.r univ (w.col (.H, [])) X * w.col (.H, []) X) -
        (w.B - w.B * w.col (.H, []) X) := fun X hX => by
    rw [show nested (w.r - 1) w.H X = 1 - w.col (.H, []) X by rw [col_low hX]; ring]
    ring
  have t := mean_congr s
  rw [mean_sub, mean_sub, mean_sub, mean_smul, w.mean_one w.rn.le, w.K_mean] at t
  exact t
theorem ypos_nonneg (ls : Known w) : 0 ≤ w.V far three (.sc .ypos) := by
  have hd := FixedLayer.disjoint_pair w.r2 w.rn (w.col (.H, [])) (w.col (.H, []))
  have low := gate_floor ls
  rw [w.first_rule rfl rfl]
  simp only [rule, Checker.Moment.scalar, sc, value_add, value_sub, value_mul, value_one, value_key, V_U, gate_mean,
    V_d, V_s, V_B, V_rho, V_G, V_F]
  rw [low_pair, World.pair₂, hd, mean_low] at low
  linear_combination low
theorem var_nonneg : 0 ≤ w.V far three (.sc .var) - w.V far three (.sc .v1) := by
  have h := FixedLayer.mix_variance w.pair w.r1 w.rn.le
  have k := FixedLayer.rest_positive w.r1 w.rn w.T
  rw [V_var, V_v1]
  exact sub_nonneg.2 (k.trans h)
theorem vol_nonneg (fit : w.Fits far) (ls : Known w) : 0 ≤ w.V far three (.sc .vol) := by
  have h := FixedLayer.Score.volume w.pair w.hm w.hr w.pop ls
  rw [w.first_rule rfl rfl]
  simp only [rule, Checker.Moment.scalar, sc, Checker.Moment.x, inp, value_add, value_sub, value_mul, value_inv,
    value_one, value_key, V_rho, V_a3, V_v1, V_var, V_d, V_A, V_a2, V_e, V_mu, V_tau, V_inp, fit.x]
  have p : FixedLayer.Score.push w.n w.m w.r = w.d * w.A * w.A *
      (1 - rate w.n w.r * rate w.n w.r * FixedLayer.capTwo w.n w.r) * (1 - 1 / (w.m : ℝ))⁻¹ := by
    rw [FixedLayer.Score.push, div_eq_mul_inv]
    change w.d * w.A ^ 2 * _ * _ = _
    ring
  rw [p] at h
  change w.d * w.A * w.A * _ * _ * (w.e * (1 - w.e)) + (1 - w.mu) * w.tau ≤
    (1 - rate w.n w.r * FixedLayer.capThree w.n w.r) * linearGram w.r w.T w.T +
      rate w.n w.r * FixedLayer.capThree w.n w.r * varLimit w.n w.m w.r w.e (mean (w.r - 1) w.H) at h
  linear_combination h
end World
end Erdos1020.Averages
end
end

-- Averages.Marks
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
section
variable {V : Key → ℝ} {α : Type}
theorem good_times {cols : List α} {f : α → α → Expr} {φ : α → α → ℝ} (h : Psd φ)
    (e : ∀ a ∈ cols, ∀ b ∈ cols, (f a b).value V = φ a b) {z : Expr} (hz : 0 ≤ z.value V) :
    Good V (gram cols fun a b => f a b * z) :=
  gram_good (h.smul hz) fun a ha b hb => by rw [value_mul, e a ha b hb, mul_comm]
theorem squares_good (cols : List Expr) {z : Expr} (hz : 0 ≤ z.value V) : Good V (squares z cols) :=
  good_times (f := fun a b => a * b) (Psd.square fun a : Expr => a.value V) (fun _ _ _ _ => value_mul _ _ _) hz
end
namespace World
variable (w : World)
def least (far three : Bool) : ℝ := sel far (-131 / 100) (sel three (-1 / 2) (-1))
def most (far : Bool) : ℝ := sel far (11 / 10) 1
structure Bounds (K : Case) (three : Bool) : Prop where
  range : ∀ i, least (Case.eq K .far) three ≤ w.c i ∧ w.c i ≤ most (Case.eq K .far)
  lowW : 0 ≤ (W 2 - sc .low).value (w.V (Case.eq K .far) three)
  highW : 0 ≤ (upperW - W 2).value (w.V (Case.eq K .far) three)
  lowU : 0 ≤ (u - lowU (Case.eq K .far)).value (w.V (Case.eq K .far) three)
  highU : 0 ≤ (highU (Case.eq K .far) - u).value (w.V (Case.eq K .far) three)
  cuts : ∀ z ∈ cuts K, 0 ≤ z.value (w.V (Case.eq K .far) three)
variable {w} {far three : Bool}
theorem W_value (j : ℕ) : (Moment.W j).value (w.V far three) = w.x * ∑ i, w.c i ^ j := rfl
theorem power_psd {q : Fin w.n → ℝ} (hq : ∀ i, 0 ≤ q i) :
    Psd fun a b : ℕ × Expr => a.2.value (w.V far three) * b.2.value (w.V far three) *
      (w.x * ∑ i, q i * w.c i ^ (a.1 + b.1)) := by
  have h : Psd fun a b : ℕ => ∑ i, w.x * q i * (w.c i ^ a * w.c i ^ b) :=
    Psd.sum univ fun i _ => (Psd.square fun a : ℕ => w.c i ^ a).smul (mul_nonneg w.x_pos.le (hq i))
  refine ((h.comap Prod.fst).scale fun a : ℕ × Expr => a.2.value (w.V far three)).congr fun a b => ?_
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring
theorem powers_good (zs : List Expr) (l : List ℕ) : Good (w.V far three)
    (gram (powers zs l) fun a b => a.2 * b.2 * Moment.W (Nat.add a.1 b.1)) :=
  gram_good (power_psd (w := w) (q := fun _ => 1) fun _ => zero_le_one) fun a _ b _ => by
    rw [value_mul, value_mul, W_value]
    simp only [one_mul]; rfl
theorem moments_psd : Psd fun a b : ℕ => (Moment.W (Nat.add a b)).value (w.V far three) := by
  have h := (power_psd (w := w) (far := far) (three := three) (q := fun _ => 1) fun _ => zero_le_one).comap
    fun a : ℕ => (a, (1 : Expr))
  refine h.congr fun a b => ?_
  rw [W_value]
  simp only [value_one, one_mul]; rfl
theorem capped_value (i : ℕ) : (capped far three i).value (w.V far three) =
    w.x * ∑ a, (most far - w.c a) * (w.c a - least far three) * w.c a ^ i := by
  have e : (capped far three i).value (w.V far three) = (most far + least far three) * (w.x * ∑ a, w.c a ^ (i + 1)) -
      w.x * (∑ a, w.c a ^ (i + 2)) - most far * least far three * (w.x * ∑ a, w.c a ^ i) := by
    cases far <;> cases three <;>
    · simp only [capped, sel, value_sub, W_value, value_frac, most, least, Rule.value]
      norm_num
  rw [e]
  simp only [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring
variable {K : Case}
theorem Bounds.between (b : w.Bounds K three) (i : Fin w.n) :
    0 ≤ (most (Case.eq K .far) - w.c i) * (w.c i - least (Case.eq K .far) three) :=
  mul_nonneg (sub_nonneg.2 (b.range i).2) (sub_nonneg.2 (b.range i).1)
theorem capped_good (b : w.Bounds K three) (zs : List Expr) (l : List ℕ) : Good (w.V (Case.eq K .far) three)
    (gram (powers zs l) fun a b => a.2 * b.2 * capped (Case.eq K .far) three (Nat.add a.1 b.1)) :=
  gram_good (power_psd (w := w) b.between) fun a _ b _ => by
    rw [value_mul, value_mul, capped_value]; rfl
theorem square_cap (b : w.Bounds K three) (i : Fin w.n) :
    w.c i ^ 2 ≤ (capSquare (Case.eq K .far)).value (w.V (Case.eq K .far) three) := by
  have h := b.range i
  revert h
  generalize Case.eq K .far = far
  intro h
  cases far <;> cases three <;>
  · simp only [least, most, sel] at h
    simp only [capSquare, sel, value_one, value_frac]
    push_cast
    nlinarith [h.1, h.2]
theorem fourth_nonneg : 0 ≤ (Moment.W 4).value (w.V far three) := by
  rw [W_value]
  exact mul_nonneg w.x_pos.le (sum_nonneg fun i _ => by positivity)
theorem fourth_cap (b : w.Bounds K three) :
    0 ≤ (capSquare (Case.eq K .far) * Moment.W 2 - Moment.W 4).value (w.V (Case.eq K .far) three) := by
  rw [value_sub, value_mul, W_value, W_value, mul_left_comm, ← mul_sub, mul_sum, ← sum_sub_distrib]
  refine mul_nonneg w.x_pos.le (sum_nonneg fun i _ => ?_)
  have h := mul_nonneg (sub_nonneg.2 (square_cap b i)) (sq_nonneg (w.c i))
  linarith only [h]
theorem scaled_good (σ : w.Sigma) {k : Fn} (hk : Weight k) (l : List (Column × Expr)) :
    Good (w.V far three) (gram l fun a b => a.2 * b.2 * Moment.deletion k a.1 b.1) :=
  gram_good (((deletion_psd σ hk).comap Prod.fst).scale fun a => a.2.value (w.V far three)) fun a _ b _ => by
    rw [value_mul, value_mul]
theorem localized_good (fit : w.Fits far) (σ : w.Sigma) (ls : Known w) {z : Expr}
    (hz : 0 ≤ z.value (w.V far three)) : ∀ M ∈ localized z, Good (w.V far three) M := by
  intro M hM
  simp only [localized, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false, or_assoc] at hM
  rcases hM with rfl | ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
  · exact squares_good _ hz
  · exact good_times (deletion_psd σ hk) (fun _ _ _ _ => rfl) hz
  · exact good_times moments_psd (fun _ _ _ _ => rfl) hz
  · refine one_good ?_
    rw [value_mul]
    refine mul_nonneg ?_ hz
    have h := (pivot_psd (three := three) fit ls true).pos 1 (fun _ => ([], 0)) fun _ => 1
    simpa [form] using h
  · have usual : ∀ c ∈ [(Fn.R, ([] : Word)), (Fn.H, [])], Usual c.1 := by simp [Usual]
    exact good_times (band_psd (w := w)).1 (fun a ha b hb => above_value (usual a ha) (usual b hb)) hz
  · exact good_times (pivot_psd (three := three) fit ls false) (fun _ _ _ _ => rfl) hz
end World
end Erdos1020.Averages
end
end

-- Averages.Sampling
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
variable {n : ℕ}
def Mid (φ : ℝ → ℝ) : Prop := ∀ s d, 2 * φ s ≤ φ (s - d) + φ (s + d)
theorem mid_abs (k : ℕ) : Mid fun t => |t| ^ k := by
  intro s d
  have h : |s| ≤ (|s - d| + |s + d|) / 2 := by
    have := abs_add_le (s - d) (s + d)
    rw [show s - d + (s + d) = 2 * s by ring, abs_mul, abs_two] at this
    linarith
  have h₁ := pow_le_pow_left₀ (abs_nonneg s) h k
  have h₂ : (|s - d| + |s + d|) ^ k ≤ 2 ^ (k - 1) * (|s - d| ^ k + |s + d| ^ k) := add_pow_le (abs_nonneg _) (abs_nonneg _) k
  dsimp only
  rcases k with _ | k
  · simp; norm_num
  rw [div_pow, le_div_iff₀ (by positivity)] at h₁
  rw [Nat.add_sub_cancel] at h₂
  have p : (0 : ℝ) < 2 ^ k := by positivity
  refine le_of_mul_le_mul_left ?_ p
  calc (2 : ℝ) ^ k * (2 * |s| ^ (k + 1)) = |s| ^ (k + 1) * 2 ^ (k + 1) := by ring
    _ ≤ _ := h₁.trans h₂
def draw (b : Fin n → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ := (∑ i, φ (t + b i)) / n
theorem Mid.draw {φ : ℝ → ℝ} (h : Mid φ) (b : Fin n → ℝ) : Mid (draw b φ) := by
  intro s d
  rw [Averages.draw, Averages.draw, Averages.draw, ← add_div, mul_div_assoc', ← sum_add_distrib, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  have := h (s + b i) d
  rwa [show s + b i - d = s - d + b i by ring, show s + b i + d = s + d + b i by ring] at this
theorem lin_erase {b : Fin n → ℝ} {Z : Row n} {k : Fin n} (hk : k ∈ Z) : lin b (Z.erase k) = lin b Z - b k := by
  have := add_sum_erase Z b hk
  unfold lin
  linarith
theorem draw_step {j : ℕ} (hj : j + 1 ≤ n) {φ : ℝ → ℝ} (h : Mid φ) (b : Fin n → ℝ) :
    mean (j + 1) (fun X => φ (lin b X)) ≤ mean j fun X => draw b φ (lin b X) := by
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have c := couples (n := n) (r := j + 1) (by omega) hj
  have ne : (space (j + 1) (Fin n)).Nonempty := powersetCard_nonempty.2 (by simpa using hj)
  have out : (mean j fun X => ∑ i ∈ Xᶜ, φ (lin b X + b i)) = (n - j) * mean (j + 1) fun X => φ (lin b X) := by
    have e := c fun X _ => φ (lin b X)
    have l : JointAvg (j + 1) (fun (X : Row n) _ => φ (lin b X)) = mean (j + 1) fun X => φ (lin b X) := by
      refine avg_congr fun X hX => avg_const ?_ _
      have := (mem_powersetCard.1 hX).2
      exact powersetCard_nonempty.2 (by omega)
    rw [l] at e
    rw [e]
    refine Eq.trans ?_ (mean_smul (s := j) _ _)
    refine mean_congr fun Y hY => ?_
    have sz : ((Yᶜ.card : ℕ) : ℝ) = n - j := by
      rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hY).2, Nat.cast_sub (by omega)]
    have pos : (0 : ℝ) < n - j := by
      have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
      push_cast at this; linarith
    change _ = _ * EMC.avg (layer 1 Yᶜ) _
    rw [EMC.avg, layer, powersetCard_one, sum_map, card_map, sz, mul_div_cancel₀ _ pos.ne']
    refine sum_congr rfl fun i hi => ?_
    have : i ∉ Y := mem_compl.1 hi
    have e' : lin b (insert i Y) = b i + lin b Y := sum_insert this
    rw [Function.Embedding.coeFn_mk, union_comm, ← insert_eq]
    change _ = φ (lin b (insert i Y))
    rw [e', add_comm]
  have old : (j : ℝ) * (mean (j + 1) fun X => φ (lin b X)) ≤ mean j fun X => ∑ i ∈ X, φ (lin b X + b i) := by
    have e := c fun _ Y => ∑ i ∈ Y, φ (lin b Y + b i)
    have l : (avg (space (j + 1 - 1) (Fin n)) fun Y => avg (layer 1 Yᶜ) fun _ => ∑ i ∈ Y, φ (lin b Y + b i)) =
        mean j fun X => ∑ i ∈ X, φ (lin b X + b i) := by
      refine avg_congr fun Y hY => avg_const ?_ _
      have := (mem_powersetCard.1 hY).2
      exact powersetCard_nonempty.2 (by rw [card_compl, Fintype.card_fin]; omega)
    rw [← l]
    refine le_trans ?_ e.le
    rw [← mean_smul]
    refine avg_mono fun Z hZ => ?_
    have sz : Z.card = j + 1 := (mem_powersetCard.1 hZ).2
    rw [delete_avg (by omega) sz]
    have in_ : ∀ k ∈ Z, ∑ i ∈ Z.erase k, φ (lin b (Z.erase k) + b i) =
        ∑ i ∈ Z, φ (lin b Z - b k + b i) - φ (lin b Z) := by
      intro k hk
      rw [lin_erase hk, ← add_sum_erase Z _ hk, sub_add_cancel, add_sub_cancel_left]
    rw [sum_congr rfl in_, sum_sub_distrib, sum_const, sz]
    have two : 2 * ((j + 1 : ℝ) * ((j + 1) * φ (lin b Z))) ≤
        2 * ∑ k ∈ Z, ∑ i ∈ Z, φ (lin b Z - b k + b i) := by
      have s : ∑ k ∈ Z, ∑ i ∈ Z, φ (lin b Z - b k + b i) = ∑ k ∈ Z, ∑ i ∈ Z, φ (lin b Z - b i + b k) := sum_comm
      rw [two_mul (∑ k ∈ Z, _)]
      nth_rw 2 [s]
      rw [← sum_add_distrib]
      calc 2 * ((j + 1 : ℝ) * ((j + 1) * φ (lin b Z))) = ∑ k ∈ Z, ∑ i ∈ Z, 2 * φ (lin b Z) := by
            simp only [sum_const, sz, nsmul_eq_mul]; push_cast; ring
        _ ≤ _ := sum_le_sum fun k _ => by
            rw [← sum_add_distrib]
            refine sum_le_sum fun i _ => ?_
            have := h (lin b Z) (b k - b i)
            rwa [show lin b Z - (b k - b i) = lin b Z - b k + b i by ring,
              show lin b Z + (b k - b i) = lin b Z - b i + b k by ring] at this
    have pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ pos, nsmul_eq_mul]
    push_cast
    linarith
  have total : (mean j fun X => draw b φ (lin b X)) =
      ((mean j fun X => ∑ i ∈ X, φ (lin b X + b i)) + mean j fun X => ∑ i ∈ Xᶜ, φ (lin b X + b i)) / n := by
    rw [← mean_add, div_eq_inv_mul, ← mean_smul]
    refine mean_congr fun X _ => ?_
    rw [sum_add_sum_compl, draw, div_eq_inv_mul]
  rw [total, out, le_div_iff₀ npos]
  linarith
def draws (b : Fin n → ℝ) (φ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => φ
  | l + 1 => draw b (draws b φ l)
theorem Mid.draws {φ : ℝ → ℝ} (h : Mid φ) (b : Fin n → ℝ) : ∀ l, Mid (draws b φ l)
  | 0 => h
  | l + 1 => (h.draws b l).draw b
theorem draws_le {φ : ℝ → ℝ} (h : Mid φ) (b : Fin n → ℝ) {l : ℕ} (hl : l ≤ n) :
    mean l (fun X => φ (lin b X)) ≤ draws b φ l 0 := by
  have key : ∀ i j, i + j = l → mean l (fun X => φ (lin b X)) ≤ mean j fun X => draws b φ i (lin b X) := by
    intro i
    induction i with
    | zero => intro j hj; rw [← hj, zero_add]; exact le_rfl
    | succ i ih =>
      intro j hj
      exact (ih (j + 1) (by omega)).trans (draw_step (by omega) (h.draws b i) b)
  refine (key l 0 (by omega)).trans_eq ?_
  rw [mean, space, layer, powersetCard_zero, EMC.avg, sum_singleton, card_singleton, Nat.cast_one, div_one]
  rfl
variable (b : Fin n → ℝ)
def power (l k : ℕ) (t : ℝ) : ℝ := draws b (fun s => s ^ k) l t
def mark (s : ℕ) : ℝ := (∑ i, b i ^ s) / n
theorem power_succ (l k : ℕ) (t : ℝ) : power b (l + 1) k t = (∑ i, power b l k (t + b i)) / n := rfl
theorem power_shift (l k : ℕ) : ∀ t u : ℝ, power b l k (t + u) =
    ∑ q ∈ range (k + 1), (k.choose q : ℝ) * u ^ q * power b l (k - q) t := by
  induction l with
  | zero =>
    intro t u
    change (t + u) ^ k = ∑ q ∈ range (k + 1), (k.choose q : ℝ) * u ^ q * t ^ (k - q)
    rw [add_comm, add_pow]
    exact sum_congr rfl fun q _ => by ring
  | succ l ih =>
    intro t u
    simp only [power_succ, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show t + u + b i = t + b i + u by ring, ih]
theorem power_mark (k l : ℕ) : ∀ t : ℝ, power b (l + 1) (k + 1) t =
    t * power b (l + 1) k t + (l + 1) * ((∑ i, b i * power b l k (t + b i)) / n) := by
  induction l with
  | zero =>
    intro t
    simp only [power_succ, Nat.cast_zero, zero_add, one_mul, mul_div_assoc', ← add_div, mul_sum, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    change (t + b i) ^ (k + 1) = t * (t + b i) ^ k + b i * (t + b i) ^ k
    ring
  | succ l ih =>
    intro t
    rw [power_succ]
    simp only [ih]
    have e : ∑ i, b i * power b (l + 1) k (t + b i) = ∑ i, ∑ a, b a * power b l k (t + b i + b a) / n := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [power_succ, mul_div_assoc', mul_sum, sum_div]
      exact sum_congr rfl fun i _ => by rw [show t + b a + b i = t + b i + b a by ring]
    have e₂ : ∑ i, (l + 1 : ℝ) * ((∑ a, b a * power b l k (t + b i + b a)) / n) =
        (l + 1) * ∑ i, b i * power b (l + 1) k (t + b i) := by
      rw [e, mul_sum]
      exact sum_congr rfl fun i _ => by rw [sum_div]
    rw [sum_add_distrib, e₂, power_succ b (l + 1) k t]
    simp only [add_mul, sum_add_distrib, ← mul_sum]
    push_cast
    ring
theorem power_rec (k l : ℕ) : power b (l + 1) (k + 1) 0 =
    ∑ q ∈ range (k + 1), (k.choose q : ℝ) * ((l + 1) * mark b (q + 1)) * power b l (k - q) 0 := by
  rw [power_mark, zero_mul, zero_add]
  simp only [power_shift b l k 0, mark, mul_sum, sum_div, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => ?_
  ring
theorem power_zero (npos : 0 < n) (l : ℕ) : ∀ t, power b l 0 t = 1 := by
  induction l with
  | zero => intro t; exact pow_zero t
  | succ l ih =>
    intro t
    have : (n : ℝ) ≠ 0 := by exact_mod_cast npos.ne'
    rw [power_succ]
    simp only [ih, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact div_self this
structure Bell (p B : ℕ → ℝ) (K : ℕ) : Prop where
  one : 1 ≤ B 0
  step : ∀ k < K, ∑ q ∈ range (k + 1), (k.choose q : ℝ) * p (q + 1) * B (k - q) ≤ B (k + 1)
variable {b} {p B : ℕ → ℝ} {K : ℕ}
theorem Bell.bound (h : Bell p B K) (npos : 0 < n) {L : ℕ} (hp : ∀ s, L * |mark b (s + 1)| ≤ p (s + 1)) :
    ∀ k ≤ K, 0 ≤ B k ∧ ∀ l ≤ L, |power b l k 0| ≤ B k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases k with _ | k
    · refine ⟨zero_le_one.trans h.one, fun l _ => ?_⟩
      rw [power_zero b npos, abs_one]; exact h.one
    have p0 : ∀ s, 0 ≤ p (s + 1) := fun s => (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)).trans (hp s)
    have B0 : 0 ≤ B (k + 1) := le_trans (sum_nonneg fun q hq =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p0 q)) (ih (k - q) (by omega) (by omega)).1) (h.step k hk)
    refine ⟨B0, fun l hl => ?_⟩
    rcases l with _ | l
    · change |(0 : ℝ) ^ (k + 1)| ≤ _
      rwa [zero_pow (Nat.succ_ne_zero _), abs_zero]
    rw [power_rec]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun q hq => ?_) (h.step k hk))
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ l + 1)]
    refine mul_le_mul ?_ ((ih (k - q) (by omega) (by omega)).2 l (by omega)) (abs_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (p0 q))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hp q)) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (abs_nonneg _)
theorem draws_congr {φ ψ : ℝ → ℝ} (P : ℝ → Prop) (hP : ∀ t, P t → ∀ i, P (t + b i)) (h : ∀ t, P t → φ t = ψ t) :
    ∀ l t, P t → draws b φ l t = draws b ψ l t := by
  intro l
  induction l with
  | zero => exact h
  | succ l ih =>
    intro t ht
    change (∑ i, _) / _ = (∑ i, _) / _
    rw [sum_congr rfl fun i _ => ih (t + b i) (hP t ht i)]
theorem even_moment (h : Bell p B K) (npos : 0 < n) {L : ℕ} (hp : ∀ s, L * |mark b (s + 1)| ≤ p (s + 1))
    {l k : ℕ} (hl : l ≤ L) (hn : l ≤ n) (hk : k ≤ K) (even : Even k) :
    mean l (fun X => |lin b X| ^ k) ≤ B k := by
  refine (draws_le (mid_abs k) b hn).trans ?_
  rw [draws_congr (b := b) (ψ := fun t => t ^ k) (fun _ => True) (fun _ _ _ => trivial)
    (fun t _ => even.pow_abs t) l 0 trivial]
  exact (le_abs_self _).trans ((h.bound npos hp k hk).2 l hl)
theorem positive_moment (h : Bell p B K) (npos : 0 < n) {L : ℕ} (hp : ∀ s, L * |mark b (s + 1)| ≤ p (s + 1))
    (hb : ∀ i, 0 ≤ b i) {l k : ℕ} (hl : l ≤ L) (hn : l ≤ n) (hk : k ≤ K) :
    mean l (fun X => |lin b X| ^ k) ≤ B k := by
  refine (draws_le (mid_abs k) b hn).trans ?_
  rw [draws_congr (b := b) (ψ := fun t => t ^ k) (fun t => 0 ≤ t) (fun t ht i => add_nonneg ht (hb i))
    (fun t ht => by rw [abs_of_nonneg ht]) l 0 le_rfl]
  exact (le_abs_self _).trans ((h.bound npos hp k hk).2 l hl)
end Erdos1020.Averages
end
end

-- Averages.Norms
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
theorem young {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : ℕ) :
    ((a : ℝ) + b) * (x ^ a * y ^ b) ≤ a * x ^ (a + b) + b * y ^ (a + b) := by
  rcases a with _ | a
  · simp
  rcases b with _ | b
  · simp
  have p₁ : ∀ k : ℕ, 0 ≤ ∑ i ∈ range k, x ^ i * y ^ (k - 1 - i) := fun k =>
    sum_nonneg fun i _ => by positivity
  have e₁ := Commute.geom_sum₂_mul (Commute.all x y) (b + 1)
  have e₂ := Commute.geom_sum₂_mul (Commute.all x y) (a + 1)
  have key : ((a + 1 : ℕ) : ℝ) * x ^ (a + 1 + (b + 1)) + ((b + 1 : ℕ) : ℝ) * y ^ (a + 1 + (b + 1)) -
      (((a + 1 : ℕ) : ℝ) + ((b + 1 : ℕ) : ℝ)) * (x ^ (a + 1) * y ^ (b + 1)) =
      (x - y) * (((a + 1 : ℕ) : ℝ) * x ^ (a + 1) * (∑ i ∈ range (b + 1), x ^ i * y ^ (b + 1 - 1 - i)) -
        ((b + 1 : ℕ) : ℝ) * y ^ (b + 1) * ∑ i ∈ range (a + 1), x ^ i * y ^ (a + 1 - 1 - i)) := by
    rw [pow_add, pow_add]
    linear_combination -((a + 1 : ℕ) : ℝ) * x ^ (a + 1) * e₁ + ((b + 1 : ℕ) : ℝ) * y ^ (b + 1) * e₂
  have count : ∀ k : ℕ, ∑ _i ∈ range (k + 1), x ^ k = (k + 1 : ℕ) * x ^ k := fun k => by simp
  have count' : ∀ k : ℕ, ∑ _i ∈ range (k + 1), y ^ k = (k + 1 : ℕ) * y ^ k := fun k => by simp
  have split : ∀ z : ℝ, ∀ k : ℕ, ∀ i ∈ range (k + 1), z ^ i * z ^ (k + 1 - 1 - i) = z ^ k := by
    intro z k i hi
    rw [← pow_add]; congr 1; have := mem_range.1 hi; omega
  rw [← sub_nonneg, key]
  have p : 0 ≤ x ^ a * y ^ b := by positivity
  rcases le_total y x with h | h
  · refine mul_nonneg (sub_nonneg.2 h) ?_
    have low : ((b + 1 : ℕ) : ℝ) * y ^ b ≤ ∑ i ∈ range (b + 1), x ^ i * y ^ (b + 1 - 1 - i) := by
      rw [← count' b]
      exact sum_le_sum fun i hi => by rw [← split y b i hi]; gcongr
    have high : ∑ i ∈ range (a + 1), x ^ i * y ^ (a + 1 - 1 - i) ≤ ((a + 1 : ℕ) : ℝ) * x ^ a := by
      rw [← count a]
      exact sum_le_sum fun i hi => by rw [← split x a i hi]; gcongr
    have l := mul_le_mul_of_nonneg_left low (show 0 ≤ ((a + 1 : ℕ) : ℝ) * x ^ (a + 1) by positivity)
    have u := mul_le_mul_of_nonneg_left high (show 0 ≤ ((b + 1 : ℕ) : ℝ) * y ^ (b + 1) by positivity)
    have q : 0 ≤ ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (x ^ a * y ^ b) * (x - y) :=
      mul_nonneg (by positivity) (sub_nonneg.2 h)
    have e : ((a + 1 : ℕ) : ℝ) * x ^ (a + 1) * (((b + 1 : ℕ) : ℝ) * y ^ b) -
        ((b + 1 : ℕ) : ℝ) * y ^ (b + 1) * (((a + 1 : ℕ) : ℝ) * x ^ a) =
        ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (x ^ a * y ^ b) * (x - y) := by
      rw [pow_succ x a, pow_succ y b]; ring
    linarith
  · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) ?_
    have low : ((a + 1 : ℕ) : ℝ) * x ^ a ≤ ∑ i ∈ range (a + 1), x ^ i * y ^ (a + 1 - 1 - i) := by
      rw [← count a]
      exact sum_le_sum fun i hi => by rw [← split x a i hi]; gcongr
    have high : ∑ i ∈ range (b + 1), x ^ i * y ^ (b + 1 - 1 - i) ≤ ((b + 1 : ℕ) : ℝ) * y ^ b := by
      rw [← count' b]
      exact sum_le_sum fun i hi => by rw [← split y b i hi]; gcongr
    have l := mul_le_mul_of_nonneg_left low (show 0 ≤ ((b + 1 : ℕ) : ℝ) * y ^ (b + 1) by positivity)
    have u := mul_le_mul_of_nonneg_left high (show 0 ≤ ((a + 1 : ℕ) : ℝ) * x ^ (a + 1) by positivity)
    have q : ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (x ^ a * y ^ b) * (x - y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 h)
    have e : ((a + 1 : ℕ) : ℝ) * x ^ (a + 1) * (((b + 1 : ℕ) : ℝ) * y ^ b) -
        ((b + 1 : ℕ) : ℝ) * y ^ (b + 1) * (((a + 1 : ℕ) : ℝ) * x ^ a) =
        ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ) * (x ^ a * y ^ b) * (x - y) := by
      rw [pow_succ x a, pow_succ y b]; ring
    linarith
theorem mean_mono {n s : ℕ} {F G : Row n → ℝ} (h : ∀ X ∈ space s (Fin n), F X ≤ G X) :
    mean s F ≤ mean s G := avg_mono h
theorem mean_nonneg {n s : ℕ} {F : Row n → ℝ} (h : ∀ X, 0 ≤ F X) : 0 ≤ mean s F :=
  div_nonneg (sum_nonneg fun X _ => h X) (Nat.cast_nonneg _)
theorem mean_abs {n s : ℕ} (F : Row n → ℝ) : |mean s F| ≤ mean s fun X => |F X| := by
  change |(∑ X ∈ _, F X) / _| ≤ (∑ X ∈ _, |F X|) / _
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
theorem mean_cauchy {n s : ℕ} (F G : Row n → ℝ) :
    (mean s fun X => F X * G X) ^ 2 ≤ (mean s fun X => F X ^ 2) * mean s fun X => G X ^ 2 := by
  have e : ∀ F : Row n → ℝ, (mean s fun X => F X ^ 2) = ip s F F := fun F =>
    mean_congr fun X _ => sq (F X)
  rw [e, e]
  exact Exterior.ip_cauchy s F G
theorem mean_product {n s : ℕ} {F G : Row n → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : (mean s fun X => F X ^ 2) ≤ a ^ 2) (hG : (mean s fun X => G X ^ 2) ≤ b ^ 2) :
    |mean s fun X => F X * G X| ≤ a * b := by
  refine abs_le_of_sq_le_sq ((mean_cauchy F G).trans ?_) (mul_nonneg ha hb)
  rw [mul_pow]
  exact mul_le_mul hF hG (mean_nonneg fun X => sq_nonneg _) (sq_nonneg _)
theorem root_pos (q : ℚ) : 0 < Radius.root q := by
  unfold Radius.root
  dsimp only
  generalize (List.foldl _ _ _ : ℕ) = a
  cases decide (q ≤ ((a + 1) ^ 2 : ℕ)) with
  | true => exact Nat.cast_pos.2 (Nat.succ_pos a)
  | false => exact add_pos_of_nonneg_of_pos (abs_nonneg q) one_pos
theorem root_spec (q : ℚ) : q ≤ Radius.root q ^ 2 := by
  unfold Radius.root
  dsimp only
  generalize (List.foldl _ _ _ : ℕ) = a
  cases h : decide (q ≤ ((a + 1) ^ 2 : ℕ)) with
  | true =>
    have := of_decide_eq_true h
    change q ≤ ((a + 1 : ℕ) : ℚ) ^ 2
    exact_mod_cast this
  | false =>
    change q ≤ (|q| + 1) ^ 2
    nlinarith [abs_nonneg q, le_abs_self q]
theorem root_real (q : ℚ) : (q : ℝ) ≤ (Radius.root q : ℝ) ^ 2 := by exact_mod_cast root_spec q
def costOne (far : Bool) (s : ℕ) : ℚ := if s ≤ 1 then 1 else 7 / 4 * Radius.cap far ^ (s - 2)
def costTwo (far : Bool) (s : ℕ) : ℚ := 7 / 4 * Radius.cap far ^ (2 * (s - 1))
theorem ones_step : ∀ far, 1 ≤ (Radius.ones far).getD 0 0 ∧ ∀ k < 10,
    ∑ q ∈ range (k + 1), (k.choose q : ℚ) * costOne far (q + 1) * (Radius.ones far).getD (k - q) 0 ≤
      (Radius.ones far).getD (k + 1) 0 := by decide +kernel
theorem twos_step : ∀ far, 1 ≤ (Radius.twos far).getD 0 0 ∧ ∀ k < 10,
    ∑ q ∈ range (k + 1), (k.choose q : ℚ) * costTwo far (q + 1) * (Radius.twos far).getD (k - q) 0 ≤
      (Radius.twos far).getD (k + 1) 0 := by decide +kernel
theorem ones_bell (far : Bool) : Bell (fun s => (costOne far s : ℝ))
    (fun k => ((Radius.ones far).getD k 0 : ℚ)) 10 where
  one := by exact_mod_cast (ones_step far).1
  step k hk := by have := (ones_step far).2 k hk; exact_mod_cast this
theorem twos_bell (far : Bool) : Bell (fun s => (costTwo far s : ℝ))
    (fun k => ((Radius.twos far).getD k 0 : ℚ)) 10 where
  one := by exact_mod_cast (twos_step far).1
  step k hk := by have := (twos_step far).2 k hk; exact_mod_cast this
theorem cap_one (far : Bool) : (1 : ℝ) ≤ Radius.cap far := by
  have : ∀ far, (1 : ℚ) ≤ Radius.cap far := by decide +kernel
  exact_mod_cast this far
namespace World
variable {w : World} {K : Case} {three : Bool}
theorem Bounds.cap (b : w.Bounds K three) (i : Fin w.n) : |w.c i| ≤ Radius.cap (Case.eq K .far) := by
  have h := b.range i
  rw [abs_le]
  generalize Case.eq K .far = far at h ⊢
  cases far <;> cases three <;>
    simp only [least, most, sel_true, sel_false, Radius.cap, Bool.cond_true, Bool.cond_false] at h ⊢ <;> push_cast <;>
    constructor <;> linarith [h.1, h.2]
theorem Bounds.second (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) : w.x * ∑ i, w.c i ^ 2 ≤ 7 / 4 := by
  have h := b.highW
  have e : (upperW - Moment.W 2).value (w.V (Case.eq K .far) three) =
      7 / 4 - 2 / 5 * w.x - w.y * (1 / 2) - w.x * ∑ i, w.c i ^ 2 := by
    rw [value_sub, W_value]
    simp only [upperW, value_sub, value_mul, Moment.x, Moment.y, Moment.inp, value_key, V_inp, fit.x, fit.y]
    simp [World.x, World.y]
  rw [e] at h
  linarith [w.x_pos, w.y_pos]
theorem Bounds.power (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (j : ℕ) :
    w.x * |∑ i, w.c i ^ (j + 2)| ≤ 7 / 4 * (Radius.cap (Case.eq K .far) : ℝ) ^ j := by
  have h := FixedLayer.power_abs univ w.c (fun i _ => b.cap i) j
  have k0 : 0 ≤ (Radius.cap (Case.eq K .far) : ℝ) ^ j := pow_nonneg (zero_le_one.trans (cap_one _)) j
  calc _ ≤ w.x * ((Radius.cap (Case.eq K .far) : ℝ) ^ j * ∑ i, w.c i ^ 2) :=
        mul_le_mul_of_nonneg_left h w.x_pos.le
    _ = (Radius.cap (Case.eq K .far) : ℝ) ^ j * (w.x * ∑ i, w.c i ^ 2) := by ring
    _ ≤ _ := by rw [mul_comm (7 / 4 : ℝ)]; exact mul_le_mul_of_nonneg_left (b.second fit) k0
theorem share : (w.r : ℝ) / w.n ≤ w.x := by
  rw [World.x, div_le_div_iff₀ w.npos w.mpos, one_mul, w.n_real]
  have : (1 : ℝ) ≤ w.r := by exact_mod_cast w.r1
  linarith
theorem mark_le (b : Fin w.n → ℝ) (s : ℕ) : (w.r : ℕ) * |mark b s| ≤ w.x * |∑ i, b i ^ s| := by
  rw [mark, abs_div, Nat.abs_cast, mul_div_assoc', mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right share (abs_nonneg _)
theorem Bounds.first (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (s : ℕ) :
    (w.r : ℕ) * |mark w.c (s + 1)| ≤ (costOne (Case.eq K .far) (s + 1) : ℝ) := by
  refine (mark_le _ _).trans ?_
  rcases s with _ | s
  · have h := w.moment_one
    have e : w.x * |∑ i, w.c i ^ (0 + 1)| = |w.x * M w.c 1 univ| := by
      rw [abs_mul, abs_of_pos w.x_pos]; rfl
    rw [e, h, abs_one]
    simp [costOne]
  · refine (b.power fit s).trans (le_of_eq ?_)
    rw [costOne, ite_eq_right (by omega), show s + 1 + 1 - 2 = s by omega]
    push_cast; rfl
theorem Bounds.square (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (s : ℕ) :
    (w.r : ℕ) * |mark (fun i => w.c i ^ 2) (s + 1)| ≤ (costTwo (Case.eq K .far) (s + 1) : ℝ) := by
  refine (mark_le _ _).trans ?_
  have e : ∑ i, (w.c i ^ 2) ^ (s + 1) = ∑ i, w.c i ^ (2 * s + 2) :=
    sum_congr rfl fun i _ => by rw [← pow_mul]; congr 1
  rw [e]
  refine (b.power fit (2 * s)).trans (le_of_eq ?_)
  rw [costTwo, show 2 * (s + 1 - 1) = 2 * s by omega]
  push_cast; rfl
variable {l k : ℕ}
theorem Bounds.even (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hl : l ≤ w.r) (hk : k ≤ 10)
    (e : Even k) : mean l (fun X : Row w.n => |M w.c 1 X| ^ k) ≤ ((Radius.ones (Case.eq K .far)).getD k 0 : ℚ) := by
  have h := even_moment (b := w.c) (ones_bell _) (by have := w.rn; omega) (b.first fit) hl
    (hl.trans w.rn.le) hk e
  refine le_trans (le_of_eq ?_) h
  exact mean_congr fun X _ => by simp only [M, lin, pow_one]
theorem Bounds.one (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hl : l ≤ w.r) (hk : k ≤ 10) :
    mean l (fun X : Row w.n => |M w.c 1 X| ^ k) ≤ (Radius.one (Case.eq K .far) k : ℝ) := by
  rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
  · rw [Radius.one, show (2 * q % 2 == 0) = true by simp, Bool.cond_true]
    exact b.even fit hl hk ⟨q, two_mul q⟩
  rw [Radius.one, show ((2 * q + 1) % 2 == 0) = false by simp, Bool.cond_false,
    show 2 * q + 1 - 1 = 2 * q by omega, show 2 * q + 1 + 1 = 2 * (q + 1) by ring]
  have h := mean_cauchy (s := l) (fun X : Row w.n => |M w.c 1 X| ^ q) (fun X => |M w.c 1 X| ^ (q + 1))
  simp only [← pow_mul, ← pow_add] at h
  rw [show q + (q + 1) = 2 * q + 1 by ring, mul_comm q 2, mul_comm (q + 1) 2] at h
  have h₁ := b.even (k := 2 * q) fit hl (by omega) ⟨q, two_mul q⟩
  have h₂ := b.even (k := 2 * (q + 1)) fit hl (by omega) ⟨q + 1, two_mul _⟩
  have p : ∀ j : ℕ, 0 ≤ mean l (fun X : Row w.n => |M w.c 1 X| ^ j) := fun j => mean_nonneg fun X => by positivity
  refine le_of_sq_le_sq (h.trans ((mul_le_mul h₁ h₂ (p _) ((p _).trans h₁)).trans ?_))
    (by exact_mod_cast (root_pos _).le)
  rw [← Rat.cast_mul]
  exact root_real _
theorem second_nonneg (X : Row w.n) : 0 ≤ M w.c 2 X := sum_nonneg fun _ _ => sq_nonneg _
theorem Bounds.two (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hl : l ≤ w.r) (hk : k ≤ 10) :
    mean l (fun X : Row w.n => M w.c 2 X ^ k) ≤ (Radius.two (Case.eq K .far) k : ℝ) := by
  have h := positive_moment (b := fun i => w.c i ^ 2) (twos_bell _) (by have := w.rn; omega) (b.square fit)
    (fun i => sq_nonneg _) hl (hl.trans w.rn.le) hk
  refine le_trans (le_of_eq ?_) h
  exact mean_congr fun X _ => by
    change _ = |M w.c 2 X| ^ k
    rw [abs_of_nonneg (w.second_nonneg X)]
theorem Bounds.letters (b : w.Bounds K three) (X : Row w.n) : ∀ v : Word, (∀ a ∈ v, 1 ≤ a) →
    |w.wd v X| ≤ (Radius.cap (Case.eq K .far) : ℝ) ^ Radius.cost v *
      (|M w.c 1 X| ^ Radius.count v * M w.c 2 X ^ (v.length - Radius.count v)) := by
  intro v
  induction v with
  | nil => intro _; simp [Radius.cost, Radius.count]
  | cons a v ih =>
    intro h
    have ih := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have cl : Radius.count v ≤ v.length := List.count_le_length
    have k1 := cap_one (Case.eq K .far)
    have s0 := w.second_nonneg X
    rw [show w.wd (a :: v) X = M w.c a X * w.wd v X from word_cons a v X, abs_mul]
    rcases eq_or_ne a 1 with rfl | ha
    · have e₁ : Radius.cost (1 :: v) = Radius.cost v := by simp [Radius.cost]
      have e₂ : Radius.count (1 :: v) = Radius.count v + 1 := by simp [Radius.count]
      rw [e₁, e₂, List.length_cons, show v.length + 1 - (Radius.count v + 1) = v.length - Radius.count v by omega,
        pow_succ]
      refine (mul_le_mul_of_nonneg_left ih (abs_nonneg _)).trans (le_of_eq (by ring))
    · have ha' := h a List.mem_cons_self
      obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
      have e₁ : Radius.cost ((j + 2) :: v) = j + Radius.cost v := by simp [Radius.cost]
      have e₂ : Radius.count ((j + 2) :: v) = Radius.count v := by simp [Radius.count]
      rw [e₁, e₂, List.length_cons, show v.length + 1 - Radius.count v = v.length - Radius.count v + 1 by omega,
        pow_succ, pow_add]
      have g : |M w.c (j + 2) X| ≤ (Radius.cap (Case.eq K .far) : ℝ) ^ j * M w.c 2 X :=
        FixedLayer.power_abs X w.c (fun i _ => b.cap i) j
      refine (mul_le_mul g ih (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
theorem Bounds.word (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hl : l ≤ w.r) {v : Word}
    (hv : ∀ a ∈ v, 1 ≤ a) (hk : v.length ≤ 10) :
    mean l (fun X : Row w.n => |w.wd v X|) ≤ (Radius.moment (Case.eq K .far) v : ℝ) := by
  rcases v with _ | ⟨a, v⟩
  · refine le_of_eq ((mean_congr fun X _ => ?_).trans (w.mean_one (hl.trans w.rn.le) 1)) |>.trans ?_
    · exact abs_one
    · simp [Radius.moment]
  generalize hu : a :: v = u at *
  have pos : 0 < u.length := by rw [← hu]; simp
  have ne : u.isEmpty = false := by rw [← hu]; rfl
  have cl : Radius.count u ≤ u.length := List.count_le_length
  have L : (0 : ℝ) < u.length := by exact_mod_cast pos
  have k0 : 0 ≤ (Radius.cap (Case.eq K .far) : ℝ) ^ Radius.cost u := pow_nonneg (zero_le_one.trans (cap_one _)) _
  have sz : Radius.count u + (u.length - Radius.count u) = u.length := by omega
  have cast : ((Radius.count u : ℕ) : ℝ) + ((u.length - Radius.count u : ℕ) : ℝ) = u.length := by
    exact_mod_cast sz
  have point : ∀ X ∈ space l (Fin w.n), |w.wd u X| ≤ (Radius.cap (Case.eq K .far) : ℝ) ^ Radius.cost u / u.length *
      (Radius.count u * |M w.c 1 X| ^ u.length + (u.length - Radius.count u : ℕ) * M w.c 2 X ^ u.length) := by
    intro X _
    have h := young (abs_nonneg (M w.c 1 X)) (w.second_nonneg X) (Radius.count u) (u.length - Radius.count u)
    rw [cast, sz] at h
    refine (b.letters X u hv).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ L, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) k0
  refine (mean_mono point).trans ?_
  rw [mean_smul, mean_add, mean_smul, mean_smul, Radius.moment, ne, Bool.cond_false]
  push_cast
  rw [mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg k0 L.le)
  · exact mul_le_mul_of_nonneg_left (b.one fit hl hk) (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (b.two fit hl hk) (Nat.cast_nonneg _)
theorem norm_pos (far : Bool) (v : Word) : (0 : ℝ) < Radius.norm far v := by exact_mod_cast root_pos _
theorem Bounds.norm (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hl : l ≤ w.r) {v : Word}
    (hv : ∀ a ∈ v, 1 ≤ a) (hk : v.length ≤ 5) :
    mean l (fun X : Row w.n => w.wd v X ^ 2) ≤ (Radius.norm (Case.eq K .far) v : ℝ) ^ 2 := by
  have h := b.word (v := v ++ v) fit hl (fun a ha => by simp at ha; exact hv a ha) (by simp; omega)
  refine le_trans (le_of_eq (mean_congr fun X _ => ?_)) (h.trans (root_real _))
  have e : w.wd (v ++ v) X = w.wd v X * w.wd v X := by
    change (List.map _ _).prod = (List.map _ _).prod * (List.map _ _).prod
    rw [List.map_append, List.prod_append]
  rw [e, ← sq, abs_of_nonneg (sq_nonneg _)]
end World
end Erdos1020.Averages
end
end

-- Averages.Residual
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages
open Checker Checker.Moment
section
variable {n r : ℕ} {Y : Row n}
theorem extend_sum (f : Row n → ℝ) : extend Y f = (∑ i ∈ Yᶜ, f (insert i Y)) / (Yᶜ.card : ℝ) := by
  rw [extend, EMC.avg, layer, powersetCard_one, card_map, sum_map]
  congr 1
  exact sum_congr rfl fun i _ => by
    change f (Y ∪ {i}) = _
    rw [union_comm]; rfl
theorem spread {A : Finset (Fin n)} (hA : (A.card : ℝ) ≠ 0) (f : Fin n → ℝ) :
    ∑ i ∈ A, ∑ j ∈ A, (f j - f i) ^ 2 =
      2 * A.card * ∑ i ∈ A, (f i - (∑ j ∈ A, f j) / A.card) ^ 2 := by
  have e₁ : ∑ i ∈ A, ∑ j ∈ A, (f j - f i) ^ 2 = 2 * A.card * ∑ i ∈ A, f i ^ 2 - 2 * (∑ i ∈ A, f i) ^ 2 := by
    have : ∀ i ∈ A, ∑ j ∈ A, (f j - f i) ^ 2 =
        ∑ j ∈ A, f j ^ 2 - 2 * (∑ j ∈ A, f j) * f i + A.card * f i ^ 2 := by
      intro i _
      rw [show ∀ s : ℝ, 2 * s * f i = s * (2 * f i) from fun s => by ring, sum_mul, ← sum_sub_distrib,
        ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    ring
  have e₂ : ∑ i ∈ A, (f i - (∑ j ∈ A, f j) / A.card) ^ 2 =
      ∑ i ∈ A, f i ^ 2 - (∑ i ∈ A, f i) ^ 2 / A.card := by
    have : ∀ i ∈ A, (f i - (∑ j ∈ A, f j) / A.card) ^ 2 =
        f i ^ 2 - 2 * ((∑ j ∈ A, f j) / A.card) * f i + ((∑ j ∈ A, f j) / A.card) ^ 2 := fun i _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    field_simp
    ring
  rw [e₁, e₂]
  field_simp
theorem joint_mono {F G : Row n → Row n → ℝ}
    (h : ∀ X ∈ space r (Fin n), ∀ Y ∈ layer (r - 1) X, F X Y ≤ G X Y) : JointAvg r F ≤ JointAvg r G :=
  avg_mono fun X hX => avg_mono (h X hX)
theorem joint_abs (F : Row n → Row n → ℝ) : |JointAvg r F| ≤ JointAvg r fun X Y => |F X Y| := by
  refine (mean_abs _).trans (avg_mono fun X _ => ?_)
  change |(∑ X ∈ _, _) / _| ≤ (∑ X ∈ _, _) / _
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
theorem joint_upper (hr : 1 ≤ r) (f : Row n → ℝ) : JointAvg r (fun X _ => f X) = mean r f := by
  refine avg_congr fun X hX => avg_const (powersetCard_nonempty.2 ?_) _
  rw [(mem_powersetCard.1 hX).2]; omega
theorem swaps_joint (hr : 1 ≤ r) (S : Row n → ℝ) :
    FixedLayer.Swaps r (fun X i j => (S (FixedLayer.swap X i j) - S X) * (S (FixedLayer.swap X i j) - S X)) =
      (r : ℝ) / n * JointAvg r fun X Y => ∑ j ∈ Yᶜ, (S (insert j Y) - S X) ^ 2 := by
  have r0 : (r : ℝ) ≠ 0 := by positivity
  rw [FixedLayer.Swaps, JointAvg, ← avg_mul_left]
  refine avg_congr fun X hX => ?_
  rw [delete_avg hr (mem_powersetCard.1 hX).2]
  have e : ∑ i ∈ X, ∑ j ∈ (X.erase i)ᶜ, (S (insert j (X.erase i)) - S X) ^ 2 =
      ∑ i ∈ X, ∑ j ∈ Xᶜ, (S (FixedLayer.swap X i j) - S X) * (S (FixedLayer.swap X i j) - S X) := by
    refine sum_congr rfl fun i hi => ?_
    rw [compl_erase, sum_insert (by simpa using hi), insert_erase hi, sub_self, sq, zero_mul, zero_add]
    exact sum_congr rfl fun j _ => by rw [sq]; rfl
  rw [e]
  field_simp
end
namespace World
variable {w : World} {K : Case} {three : Bool} {v : Word}
theorem off_lower {Y : Row w.n} (hY : Y ∈ space (w.r - 1) (Fin w.n)) : (Yᶜ.card : ℝ) = w.m * w.r := by
  have h := w.n_eq
  have := w.r1
  rw [card_compl, Fintype.card_fin, (mem_powersetCard.1 hY).2, ← Nat.cast_mul]
  congr 1; omega
theorem exchange_half : ip w.r (FixedLayer.exch w.S) w.S ≤ 1 / 2 := by
  obtain ⟨a0, b0, ab, -⟩ := FixedLayer.caps w.hm w.hr w.pop
  have h := FixedLayer.curve_exchange (G := w.G) (H := w.H) w.hm w.hr w.pop
  have a1 := FixedLayer.capTwo_one w.r2 w.half
  have up : ip w.r w.T w.S ≤ FixedLayer.capTwo w.n w.r * (cov w.r w.T w.T - linearGram w.r w.T w.T) := by
    have z := (FixedLayer.higher_band w.hr w.half (fun _ : Unit => w.T) (fun _ => 1)).2
    rw [show ip w.r w.T w.S = FixedLayer.higherGram w.r w.T w.T from
      FixedLayer.curve_cross w.pair w.r2 w.rn w.T]
    simpa [form, Slice.R] using z
  have R0 : 0 ≤ cov w.r w.T w.T - linearGram w.r w.T w.T :=
    sub_nonneg.2 (FixedLayer.rest_positive w.r1 w.rn w.T)
  have R1 : cov w.r w.T w.T - linearGram w.r w.T w.T ≤ 1 / 4 :=
    (sub_le_self _ (EMC.Spec.nonneg _ _)).trans (FixedLayer.mix_quarter w.pair.toPair w.hm w.r2)
  change ip w.r (FixedLayer.exch w.S) w.S ≤ _ at h
  change _ ≤ ((2 * FixedLayer.capTwo w.n w.r ^ 2 - 3 * FixedLayer.capThree w.n w.r ^ 2) * ip w.r w.T w.S +
    FixedLayer.capTwo w.n w.r * FixedLayer.capThree w.n w.r *
      (2 * FixedLayer.capTwo w.n w.r + 3 * FixedLayer.capThree w.n w.r) *
        (cov w.r w.T w.T - linearGram w.r w.T w.T)) / _ at h
  generalize FixedLayer.capTwo w.n w.r = a at *
  generalize FixedLayer.capThree w.n w.r = b at *
  generalize cov w.r w.T w.T - linearGram w.r w.T w.T = R at *
  generalize ip w.r w.T w.S = t at *
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have c : 0 ≤ 2 * a ^ 2 - 3 * b ^ 2 := by nlinarith
  have p := mul_le_mul_of_nonneg_left up c
  have q : a ^ 2 ≤ 1 := pow_le_one₀ a0.le a1
  have s : 2 * a ^ 2 * R ≤ 1 / 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right s (show 0 ≤ a + b by linarith)
  nlinarith
variable (w) in
def swing (X Y : Row w.n) : ℝ := w.S X - extend Y w.S
theorem swing_exchange : (w.m * w.r : ℝ) * JointAvg w.r (fun X Y => w.swing X Y ^ 2) =
    w.n / w.r * ip w.r (FixedLayer.exch w.S) w.S := by
  have r0 := w.rpos.ne'
  have n0 := w.npos.ne'
  have q0 : (w.m * w.r : ℝ) ≠ 0 := mul_ne_zero w.mpos.ne' r0
  rw [FixedLayer.exch_form, swaps_joint w.r1]
  have e : JointAvg w.r (fun X Y => ∑ j ∈ Yᶜ, (w.S (insert j Y) - w.S X) ^ 2) =
      2 * (w.m * w.r) * JointAvg w.r fun X Y => w.swing X Y ^ 2 := by
    rw [couples w.r1 w.rn.le, couples w.r1 w.rn.le, ← avg_mul_left]
    refine avg_congr fun Y hY => ?_
    have c := w.off_lower hY
    rw [extend_sum, extend_sum, spread (by rw [c]; exact q0)]
    simp only [swing, extend_sum w.S, c]
    ring
  rw [e]
  field_simp
theorem swing_le : w.r * JointAvg w.r (fun X Y => w.swing X Y ^ 2) ≤ 3 / 4 := by
  have h := w.swing_exchange
  have e := w.exchange_half
  have share : (w.n : ℝ) / w.r ≤ 3 / 2 * w.m := by
    rw [div_le_iff₀ w.rpos, w.n_real]
    have : (2 : ℝ) ≤ w.m := by exact_mod_cast w.hm
    have := w.rpos
    nlinarith
  have p : 0 ≤ (w.n : ℝ) / w.r := div_nonneg w.npos.le w.rpos.le
  have b : (w.m * w.r : ℝ) * JointAvg w.r (fun X Y => w.swing X Y ^ 2) ≤ w.m * (3 / 4) := by
    rw [h]
    refine (mul_le_mul_of_nonneg_left e p).trans ?_
    linarith
  rw [mul_assoc] at b
  exact le_of_mul_le_mul_left b w.mpos
theorem S_quarter : (mean w.r fun X => w.S X ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
  have h := FixedLayer.curve_quarter w.pair w.hm w.hr w.half
  refine le_trans (le_of_eq (mean_congr fun X _ => sq (w.S X))) (h.trans (by norm_num))
theorem extend_quarter : (mean (w.r - 1) fun Y => extend Y w.S ^ 2) ≤ (1 / 2 : ℝ) ^ 2 := by
  refine le_trans ?_ w.S_quarter
  rw [← joint_upper w.r1, couples w.r1 w.rn.le]
  refine avg_mono fun Y hY => ?_
  have c := w.off_lower hY
  have q : (0 : ℝ) < Yᶜ.card := by rw [c]; exact mul_pos w.mpos w.rpos
  rw [extend_sum, extend_sum, div_pow, div_le_div_iff₀ (by positivity) q]
  have h := sq_sum_le_card_mul_sum_sq (s := Yᶜ) (f := fun i => w.S (insert i Y))
  nlinarith
end World
end Erdos1020.Averages
end
end

-- Averages.Radii
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable {w : World} {K : Case} {three : Bool} {v : Word}
theorem Q_range (Y : Row w.n) : 0 ≤ w.Q Y ∧ w.Q Y ≤ 1 := by
  have h := w.pair.toPair.range Y
  change 0 ≤ 1 - w.H Y ∧ 1 - w.H Y ≤ 1
  constructor <;> linarith [h.1, h.2]
theorem P_range (X : Row w.n) : 0 ≤ w.P X ∧ w.P X ≤ 1 := by
  change 0 ≤ 1 - ind w.G X ∧ 1 - ind w.G X ≤ 1
  unfold ind
  split <;> norm_num
theorem damp {q a : ℝ} (h : 0 ≤ q ∧ q ≤ 1) : (q * a) ^ 2 ≤ a ^ 2 := by
  rw [mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h.1 h.2)
theorem damp_abs {q a : ℝ} (h : 0 ≤ q ∧ q ≤ 1) : |q * a| ≤ |a| := by
  rw [abs_mul, abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (abs_nonneg _) h.2
theorem last_power (f : Row w.n → ℝ) (v : Word) {j : ℕ} (hj : j ≠ 0) :
    ed w.r w.c (fun _ Y => f Y) [] v j =
      mean (w.r - 1) fun Y => f Y * w.wd v Y * (w.x * (M w.c j univ - M w.c j Y)) := by
  rw [ed_lower_power w.r1 w.m1 w.pop f v hj]
  have e : ∀ Y ∈ space (w.r - 1) (Fin w.n), f Y * w.wd v Y * (w.x * (M w.c j univ - M w.c j Y)) =
      M w.c j univ / w.m * (f Y * w.wd v Y) - 1 / w.m * (f Y * w.wd (ins j v) Y) := by
    intro Y _
    rw [show w.wd (ins j v) Y = M w.c j Y * w.wd v Y from word_ins j v Y, World.x]
    ring
  rw [mean_congr e, mean_sub, mean_smul, mean_smul]
theorem Bounds.tail (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (j : ℕ) (Y : Row w.n) :
    |w.x * (M w.c (j + 2) univ - M w.c (j + 2) Y)| ≤ 7 / 4 * (Radius.cap (Case.eq K .far) : ℝ) ^ j := by
  have k0 : 0 ≤ (Radius.cap (Case.eq K .far) : ℝ) ^ j := pow_nonneg (zero_le_one.trans (cap_one _)) j
  have e : M w.c (j + 2) univ - M w.c (j + 2) Y = ∑ i ∈ Yᶜ, w.c i ^ (j + 2) := by
    rw [M, M, ← sum_add_sum_compl Y]; ring
  have h := FixedLayer.power_abs Yᶜ w.c (fun i _ => b.cap i) j
  have up : ∑ i ∈ Yᶜ, w.c i ^ 2 ≤ ∑ i, w.c i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg _
  rw [e, abs_mul, abs_of_pos w.x_pos]
  calc _ ≤ w.x * ((Radius.cap (Case.eq K .far) : ℝ) ^ j * ∑ i, w.c i ^ 2) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left up k0)) w.x_pos.le
    _ = (Radius.cap (Case.eq K .far) : ℝ) ^ j * (w.x * ∑ i, w.c i ^ 2) := by ring
    _ ≤ _ := by rw [mul_comm (7 / 4 : ℝ)]; exact mul_le_mul_of_nonneg_left (b.second fit) k0
theorem low_parts (v : Word) {j : ℕ} (hj : j ≠ 0) : w.edgeOf w.S .H [] v j =
    w.r * JointAvg w.r (fun X Y => w.Q Y * w.wd v Y * del w.c j X Y * w.swing X Y) +
      mean (w.r - 1) fun Y => w.wd v Y * (w.Q Y * extend Y w.S * (w.x * (M w.c j univ - M w.c j Y))) := by
  have h := w.last_power (fun Y => w.Q Y * extend Y w.S) v hj
  have e : (mean (w.r - 1) fun Y => w.wd v Y * (w.Q Y * extend Y w.S * (w.x * (M w.c j univ - M w.c j Y)))) =
      w.r * JointAvg w.r fun X Y => w.Q Y * extend Y w.S * w.wd v Y * del w.c j X Y := by
    refine Eq.trans (mean_congr fun Y _ => by ring) (h.symm.trans ?_)
    rw [ed, Averages.weight, ite_eq_right hj]
    refine congrArg _ (congrArg _ (funext fun X => funext fun Y => ?_))
    rw [word_nil, mul_one]
  rw [e, ← mul_add, ← joint_add, edgeOf, ed, Averages.weight, ite_eq_right hj]
  refine congrArg _ (congrArg _ (funext fun X => funext fun Y => ?_))
  rw [word_nil, mul_one, swing]
  change w.Q Y * w.S X * w.wd v Y * del w.c j X Y = _
  ring
theorem Bounds.swing_part (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hv : ∀ a ∈ v, 1 ≤ a)
    (hk : v.length ≤ 5) (j : ℕ) :
    |w.r * JointAvg w.r (fun X Y => w.Q Y * w.wd v Y * del w.c (j + 1) X Y * w.swing X Y)| ≤
      5 / 4 * ((Radius.cap (Case.eq K .far) : ℝ) ^ j * Radius.norm (Case.eq K .far) v) := by
  have k0 : 0 < (Radius.cap (Case.eq K .far) : ℝ) ^ j := pow_pos (zero_lt_one.trans_le (cap_one _)) j
  have β := norm_pos (Case.eq K .far) v
  have sq₁ : w.r * JointAvg w.r (fun X Y => w.wd v Y * w.wd v Y * del w.c (2 * j + 2) X Y) ≤
      7 / 4 * ((Radius.cap (Case.eq K .far) : ℝ) ^ j * Radius.norm (Case.eq K .far) v) ^ 2 := by
    have h := w.last_power (fun Y => w.wd v Y) v (j := 2 * j + 2) (by omega)
    rw [ed, Averages.weight, ite_eq_right (by omega)] at h
    have e : (JointAvg w.r fun X Y => w.wd v Y * Averages.word w.c [] X * Averages.word w.c v Y * del w.c (2 * j + 2) X Y) =
        JointAvg w.r fun X Y => w.wd v Y * w.wd v Y * del w.c (2 * j + 2) X Y :=
      congrArg _ (funext fun X => funext fun Y => by rw [word_nil, mul_one])
    rw [← e, h]
    have n₁ := b.norm (l := w.r - 1) fit (Nat.sub_le _ _) hv hk
    calc _ ≤ mean (w.r - 1) fun Y => 7 / 4 * (Radius.cap (Case.eq K .far) : ℝ) ^ (2 * j) * w.wd v Y ^ 2 := by
          refine mean_mono fun Y _ => ?_
          rw [← sq, mul_comm]
          exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (b.tail fit (2 * j) Y)) (sq_nonneg _)
      _ ≤ _ := by
          rw [mean_smul]
          refine (mul_le_mul_of_nonneg_left n₁ (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans (cap_one _)) _))).trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul, mul_comm j 2]; ring
  have sq₂ := w.swing_le
  generalize hκ : (Radius.cap (Case.eq K .far) : ℝ) ^ j * Radius.norm (Case.eq K .far) v = κ at *
  have κ0 : 0 < κ := by rw [← hκ]; exact mul_pos k0 β
  rw [abs_mul, Nat.abs_cast]
  have point : JointAvg w.r (fun X Y => |w.Q Y * w.wd v Y * del w.c (j + 1) X Y * w.swing X Y|) ≤
      JointAvg w.r fun X Y => 1 / (2 * κ) * (w.wd v Y * w.wd v Y * del w.c (2 * j + 2) X Y) +
        κ / 2 * w.swing X Y ^ 2 := by
    refine joint_mono fun X hX Y hY => ?_
    obtain ⟨i, hi, rfl⟩ := deletion w.r1 hX hY
    rw [del_erase hi, del_erase hi]
    have q := damp_abs (a := w.wd v (X.erase i) * w.c i ^ (j + 1) * w.swing X (X.erase i)) (w.Q_range (X.erase i))
    have e : w.Q (X.erase i) * w.wd v (X.erase i) * w.c i ^ (j + 1) * w.swing X (X.erase i) =
        w.Q (X.erase i) * (w.wd v (X.erase i) * w.c i ^ (j + 1) * w.swing X (X.erase i)) := by ring
    rw [e]
    refine q.trans ?_
    have e₂ : w.c i ^ (2 * j + 2) = (w.c i ^ (j + 1)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [e₂]
    generalize w.wd v (X.erase i) = a
    generalize w.c i ^ (j + 1) = p
    generalize w.swing X (X.erase i) = s
    have h₁ : 1 / (2 * κ) * (a * a * p ^ 2) + κ / 2 * s ^ 2 - a * p * s = (a * p - κ * s) ^ 2 / (2 * κ) := by
      field_simp; ring
    have h₂ : 1 / (2 * κ) * (a * a * p ^ 2) + κ / 2 * s ^ 2 + a * p * s = (a * p + κ * s) ^ 2 / (2 * κ) := by
      field_simp; ring
    have p₁ : 0 ≤ (a * p - κ * s) ^ 2 / (2 * κ) := by positivity
    have p₂ : 0 ≤ (a * p + κ * s) ^ 2 / (2 * κ) := by positivity
    rw [abs_le]
    constructor <;> linarith
  rw [joint_add, joint_smul, joint_smul] at point
  have total := mul_le_mul_of_nonneg_left ((joint_abs _).trans point) w.rpos.le
  refine total.trans ?_
  have a₁ := mul_le_mul_of_nonneg_left sq₁ (show 0 ≤ 1 / (2 * κ) by positivity)
  have a₂ := mul_le_mul_of_nonneg_left sq₂ (show 0 ≤ κ / 2 by positivity)
  have e : 1 / (2 * κ) * (7 / 4 * κ ^ 2) = 7 / 8 * κ := by field_simp; ring
  rw [e] at a₁
  linarith
theorem lower_half : (mean (w.r - 1) fun Y => (w.Q Y * extend Y w.S) ^ 2) ≤ (1 / 2 : ℝ) ^ 2 :=
  (mean_mono fun Y _ => damp (w.Q_range Y)).trans w.extend_quarter
theorem Bounds.mixed (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hv : ∀ a ∈ v, 1 ≤ a)
    (hk : v.length ≤ 4) (j : ℕ) : |w.edgeOf w.S .H [] v (j + 1)| ≤
      (Radius.cap (Case.eq K .far) : ℝ) ^ j * (3 * Radius.norm (Case.eq K .far) v +
        if j = 0 then (Radius.norm (Case.eq K .far) (1 :: v) : ℝ) else 0) := by
  have k1 := cap_one (Case.eq K .far)
  have β := norm_pos (Case.eq K .far) v
  have n₁ := b.norm (l := w.r - 1) fit (Nat.sub_le _ _) hv (by omega)
  have first := b.swing_part fit hv (by omega) j
  rw [low_parts v (Nat.succ_ne_zero j)]
  refine (abs_add_le _ _).trans ((add_le_add_left first _).trans ?_)
  rcases j with _ | j
  · have n₂ := b.norm (l := w.r - 1) (v := 1 :: v) fit (Nat.sub_le _ _)
      (fun a ha => by rcases List.mem_cons.1 ha with rfl | h; exacts [le_rfl, hv a h]) (by simp; omega)
    have γ := norm_pos (Case.eq K .far) (1 :: v)
    have e : ∀ Y ∈ space (w.r - 1) (Fin w.n),
        w.wd v Y * (w.Q Y * extend Y w.S * (w.x * (M w.c (0 + 1) univ - M w.c (0 + 1) Y))) =
          w.wd v Y * (w.Q Y * extend Y w.S) - w.x * (w.wd (1 :: v) Y * (w.Q Y * extend Y w.S)) := by
      intro Y _
      rw [show w.wd (1 :: v) Y = M w.c 1 Y * w.wd v Y from word_cons 1 v Y]
      linear_combination w.wd v Y * (w.Q Y * extend Y w.S) * w.moment_one
    rw [mean_congr e, mean_sub, mean_smul]
    have a₁ := mean_product β.le (by norm_num) n₁ w.lower_half
    have a₂ := mean_product γ.le (by norm_num) n₂ w.lower_half
    have x1 : w.x ≤ 1 := by
      rw [World.x, div_le_one w.mpos]
      exact_mod_cast w.m1
    have a₃ := (abs_mul w.x _).le.trans (mul_le_mul_of_nonneg_left a₂ (abs_nonneg w.x))
    rw [abs_of_pos w.x_pos] at a₃
    have a₄ := mul_le_mul_of_nonneg_right x1 (mul_nonneg γ.le (show (0 : ℝ) ≤ 1 / 2 by norm_num))
    have s := abs_sub (mean (w.r - 1) fun Y => w.wd v Y * (w.Q Y * extend Y w.S))
      (w.x * mean (w.r - 1) fun Y => w.wd (1 :: v) Y * (w.Q Y * extend Y w.S))
    rw [pow_zero, one_mul, one_mul, ite_eq_left rfl]
    linarith
  · rw [ite_eq_right (Nat.succ_ne_zero j), add_zero]
    have k0 : 0 < (Radius.cap (Case.eq K .far) : ℝ) ^ j := pow_pos (zero_lt_one.trans_le k1) j
    have h : (mean (w.r - 1) fun Y => (w.Q Y * extend Y w.S * (w.x * (M w.c (j + 1 + 1) univ -
        M w.c (j + 1 + 1) Y))) ^ 2) ≤ (7 / 4 * (Radius.cap (Case.eq K .far) : ℝ) ^ j * (1 / 2)) ^ 2 := by
      calc _ ≤ mean (w.r - 1) fun Y => (7 / 4 * (Radius.cap (Case.eq K .far) : ℝ) ^ j) ^ 2 *
            (w.Q Y * extend Y w.S) ^ 2 := by
              refine mean_mono fun Y _ => ?_
              rw [mul_pow, mul_comm]
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (b.tail fit j Y) 2
        _ ≤ _ := by
              rw [mean_smul, mul_pow (7 / 4 * (Radius.cap (Case.eq K .far) : ℝ) ^ j)]
              exact mul_le_mul_of_nonneg_left w.lower_half (sq_nonneg _)
    have a₁ := mean_product β.le (by positivity) n₁ h
    refine (add_le_add_right a₁ _).trans ?_
    rw [pow_succ]
    have p : (Radius.cap (Case.eq K .far) : ℝ) ^ j * Radius.norm (Case.eq K .far) v ≤
        (Radius.cap (Case.eq K .far) : ℝ) ^ j * Radius.cap (Case.eq K .far) * Radius.norm (Case.eq K .far) v :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right k0.le k1) β.le
    have p₀ : 0 < (Radius.cap (Case.eq K .far) : ℝ) ^ j * Radius.norm (Case.eq K .far) v := mul_pos k0 β
    linarith
theorem Bounds.mixed_zero (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) (hv : ∀ a ∈ v, 1 ≤ a)
    (hk : v.length ≤ 5) : |w.edgeOf w.S .H [] v 0| ≤ Radius.norm (Case.eq K .far) v / 2 := by
  have e : w.edgeOf w.S .H [] v 0 = mean (w.r - 1) fun Y => w.wd v Y * (w.Q Y * extend Y w.S) := by
    rw [edgeOf, ed, couples w.r1 w.rn.le, Averages.weight, ite_eq_left rfl, one_mul]
    refine avg_congr fun Y _ => ?_
    have p : ∀ I ∈ layer 1 Yᶜ, w.two .H (Y ∪ I) Y * w.S (Y ∪ I) * Averages.word w.c [] (Y ∪ I) * Averages.word w.c v Y *
        del w.c 0 (Y ∪ I) Y = w.wd v Y * w.Q Y * w.S (Y ∪ I) := by
      intro I hI
      obtain ⟨sub, sz⟩ := mem_powersetCard.1 hI
      have d : Disjoint Y I := subset_compl_iff_disjoint_left.1 sub
      have : del w.c 0 (Y ∪ I) Y = 1 := by simp [del, M, card_union_of_disjoint d, sz]
      change w.Q Y * _ * _ * _ * _ = _
      rw [this, word_nil]; ring
    rw [extend, avg_congr p, avg_mul_left, extend]; ring
  rw [e, div_eq_mul_one_div]
  exact mean_product (norm_pos _ _).le (by norm_num) (b.norm fit (Nat.sub_le _ _) hv hk) w.lower_half
end Erdos1020.Averages.World
end
end

-- Averages.Atoms
section
open Finset EMC EMC.Spec Erdos1020.Slice
noncomputable section
namespace Erdos1020.Averages.World
open Checker Checker.Moment
variable {w : World} {K : Case} {three : Bool} {v : Word}
theorem short_spec {n : ℕ} {v : Word} (h : Radius.short n v = true) : (∀ a ∈ v, 1 ≤ a) ∧ v.length ≤ n := by
  simp only [Radius.short, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun a ha => Nat.le_of_ble_eq_true (h.1 a ha), Nat.le_of_ble_eq_true h.2⟩
theorem Bounds.col_norm (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) {c : Col}
    (hc : Radius.column c = true) :
    ip w.r (w.col c) (w.col c) ≤ (Radius.norm (Case.eq K .far) c.2 : ℝ) ^ 2 := by
  obtain ⟨k, v⟩ := c
  rw [Radius.column, Bool.and_eq_true] at hc
  obtain ⟨hv, hk⟩ := hc
  obtain ⟨hv, hl⟩ := short_spec hv
  have n₁ := b.norm (l := w.r) fit le_rfl hv hl
  have n₂ := b.norm (l := w.r - 1) fit (Nat.sub_le _ _) hv hl
  have point : ∀ (q : Row w.n → ℝ), (∀ X ∈ space w.r (Fin w.n), 0 ≤ q X ∧ q X ≤ 1) →
      (∀ X ∈ space w.r (Fin w.n), w.col (k, v) X = q X * w.wd v X) →
      ip w.r (w.col (k, v)) (w.col (k, v)) ≤ (Radius.norm (Case.eq K .far) v : ℝ) ^ 2 := by
    intro q hq e
    refine le_trans (avg_mono fun X hX => ?_) n₁
    rw [e X hX, ← sq]
    exact damp (hq X hX)
  cases k with
  | P => exact point w.P (fun X _ => w.P_range X) fun X hX => w.col_P v hX
  | R => exact point w.T (fun X hX => FixedLayer.mix_range w.pair.toPair w.hm w.r2 hX) fun X hX => w.col_R v hX
  | H =>
    have e : (mean w.r (nested (w.r - 1) fun Y => (w.Q Y * w.wd v Y) ^ 2)) =
        mean (w.r - 1) fun Y => (w.Q Y * w.wd v Y) ^ 2 := lower_identity w.rn.le _
    refine le_trans (avg_mono fun X hX => ?_) (e.le.trans ((mean_mono fun Y _ => damp (w.Q_range Y)).trans n₂))
    have ne : (0 : ℝ) < (layer (w.r - 1) X).card := by exact_mod_cast (w.sub_layer hX).card_pos
    rw [w.col_H v X, ← sq, nested, nested, EMC.avg, EMC.avg, div_pow, div_le_div_iff₀ (by positivity) ne]
    have h := sq_sum_le_card_mul_sum_sq (s := layer (w.r - 1) X) (f := fun Y => w.Q Y * w.wd v Y)
    nlinarith
  | one => cases hk
  | D => cases hk
  | h => cases hk
theorem S_square : (mean w.r fun X => w.S X ^ 2) ≤ 1 / 4 := w.S_quarter.trans (by norm_num)
theorem zp_abs : |mean w.r fun X => w.P X * w.S X ^ 2| ≤ 1 / 4 := by
  refine (mean_abs _).trans ((mean_mono fun X _ => ?_).trans w.S_square)
  exact (damp_abs (w.P_range X)).trans (abs_of_nonneg (sq_nonneg _)).le
theorem zg_abs : |w.edgeOf (fun X => w.S X ^ 2) .D [] [] 0| ≤ 1 / 4 := by
  rw [← w.energy_eq .D, energy]
  refine (joint_abs _).trans (le_trans (joint_mono fun X hX Y hY => ?_) ((joint_upper w.r1 fun X => w.S X ^ 2).le.trans w.S_square))
  have h : 0 ≤ w.two .D X Y ∧ w.two .D X Y ≤ 1 := by
    refine ⟨w.two_nonneg (.inr (.inl rfl)) hX hY, ?_⟩
    change w.Q Y - w.P X ≤ 1
    linarith [(w.Q_range Y).2, (w.P_range X).1]
  exact (damp_abs h).trans (by rw [abs_of_nonneg (mul_self_nonneg _), ← sq])
theorem Bounds.u_abs (b : w.Bounds K three) :
    |w.V (Case.eq K .far) three .u| ≤ (Radius.radius (Case.eq K .far) .u : ℝ) := by
  have l := b.lowU
  have h := b.highU
  rw [value_sub] at l h
  change 0 ≤ w.V (Case.eq K .far) three .u - _ at l
  change 0 ≤ _ - w.V (Case.eq K .far) three .u at h
  generalize w.V (Case.eq K .far) three .u = u at *
  rw [abs_le]
  generalize Case.eq K .far = far at *
  cases far <;> simp only [Moment.lowU, Moment.highU, sel_true, sel_false, Radius.radius, Bool.cond_true, Bool.cond_false] at l h ⊢ <;>
    simp at l h ⊢ <;> constructor <;> linarith
theorem Bounds.radius (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) {k : Key}
    (hk : Radius.known k = true) :
    |w.V (Case.eq K .far) three k| ≤ (Radius.radius (Case.eq K .far) k : ℝ) := by
  have n0 := norm_pos (Case.eq K .far)
  cases k with
  | u => exact b.u_abs
  | zp => exact w.zp_abs.trans (by simp [Radius.radius])
  | zg => exact w.zg_abs.trans (by simp [Radius.radius])
  | W j =>
    have hj := Nat.le_of_ble_eq_true hk
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
    change |w.x * ∑ i, w.c i ^ (j + 2)| ≤ _
    rw [abs_mul, abs_of_pos w.x_pos, Radius.radius, Nat.add_sub_cancel]
    refine (b.power fit j).trans (le_of_eq ?_)
    push_cast; rfl
  | P v =>
    obtain ⟨hv, hl⟩ := short_spec hk
    refine (mean_abs _).trans ((mean_mono fun X _ => damp_abs (w.P_range X)).trans ?_)
    exact b.word (l := w.r) fit le_rfl hv (by omega)
  | H v =>
    obtain ⟨hv, hl⟩ := short_spec hk
    refine (mean_abs _).trans ((mean_mono fun X _ => damp_abs (w.Q_range X)).trans ?_)
    exact b.word (l := w.r - 1) fit (Nat.sub_le _ _) hv (by omega)
  | rP v =>
    obtain ⟨hv, hl⟩ := short_spec hk
    change |mean w.r fun X => w.P X * w.wd v X * w.S X| ≤ _
    have h := mean_product (n0 v).le (by norm_num)
      ((mean_mono fun X _ => damp (a := w.wd v X) (w.P_range X)).trans (b.norm (l := w.r) fit le_rfl hv hl)) w.S_quarter
    refine h.trans (le_of_eq ?_)
    rw [Radius.radius]; push_cast; ring
  | rH v j =>
    obtain ⟨hv, hl⟩ := short_spec hk
    change |w.edgeOf w.S .H [] v j| ≤ _
    rcases j with _ | j
    · refine (b.mixed_zero fit hv (by omega)).trans (le_of_eq ?_)
      rw [Radius.radius, show ((0 : ℕ) == 0) = true from rfl, Bool.cond_true]
      push_cast; rfl
    · refine (b.mixed fit hv hl j).trans (le_of_eq ?_)
      rw [Radius.radius, show (j + 1 == 0) = false from rfl, Bool.cond_false, Nat.add_sub_cancel]
      rcases j with _ | j
      · rw [ite_eq_left rfl, show ((0 + 1 : ℕ) == 1) = true from rfl, Bool.cond_true]
        push_cast; rfl
      · rw [ite_eq_right (Nat.succ_ne_zero j), show (j + 1 + 1 == 1) = false from rfl, Bool.cond_false]
        push_cast; rfl
  | G c d =>
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.1 hk
    refine (FixedLayer.linear_abs w.r1 w.rn (n0 c.2).le (n0 d.2).le (b.col_norm fit hc) (b.col_norm fit hd)).trans
      (le_of_eq ?_)
    rw [Radius.radius]; push_cast; rfl
  | F c d =>
    obtain ⟨hc, hd⟩ := Bool.and_eq_true_iff.1 hk
    refine (FixedLayer.higher_abs w.hr w.half (n0 c.2).le (n0 d.2).le (b.col_norm fit hc) (b.col_norm fit hd)).trans
      (le_of_eq ?_)
    rw [Radius.radius]; push_cast; rfl
  | _ => cases hk
theorem product_spec {R : List (ℕ × ℕ)} {μ : ℕ → ℝ} (l : List ℕ)
    (h : ∀ i ∈ l, |μ i| * (R.getD i (0, 1)).2 ≤ (R.getD i (0, 1)).1) :
    |mono μ l| * (Radius.product R l).2 ≤ (Radius.product R l).1 := by
  induction l with
  | nil => simp [mono, Radius.product]
  | cons a l ih =>
    have ih := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have ha := h a List.mem_cons_self
    change |mono μ (a :: l)| * (((R.getD a (0, 1)).2 * (Radius.product R l).2 : ℕ) : ℝ) ≤
      (((R.getD a (0, 1)).1 * (Radius.product R l).1 : ℕ) : ℝ)
    rw [mono, List.map_cons, List.prod_cons, abs_mul]
    push_cast
    calc _ = |μ a| * (R.getD a (0, 1)).2 * (|mono μ l| * (Radius.product R l).2) := by rw [mono]; ring
      _ ≤ _ := mul_le_mul ha ih (by positivity) (Nat.cast_nonneg _)
theorem product_pos {R : List (ℕ × ℕ)} (l : List ℕ) (h : ∀ i ∈ l, 0 < (R.getD i (0, 1)).2) :
    0 < (Radius.product R l).2 := by
  induction l with
  | nil => exact one_pos
  | cons a l ih => exact Nat.mul_pos (h a List.mem_cons_self) (ih fun i hi => h i (List.mem_cons_of_mem _ hi))
theorem Bounds.monomials (b : w.Bounds K three) (fit : w.Fits (Case.eq K .far)) {R : List (ℕ × ℕ)}
    {T : Table Key} {S : Sys} (h : Radius.check (Case.eq K .far) R T S = true) (i : ℕ) (hi : i < S.mons.length) :
    |T.moments (w.V (Case.eq K .far) three) i| * S.unit ≤ S.mons[i].bound := by
  simp only [Radius.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨kn, rad⟩, len⟩, len'⟩, mons⟩ := h
  have len := Nat.eq_of_beq_eq_true len
  have len' := Nat.eq_of_beq_eq_true len'
  have atom : ∀ i < R.length, 0 < (R.getD i (0, 1)).2 ∧
      |T.unknown (w.V (Case.eq K .far) three) i| * (R.getD i (0, 1)).2 ≤ (R.getD i (0, 1)).1 := by
    intro i hi
    have hi' : i < T.atoms.length := by omega
    have m := rad (T.atoms[i], R[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    have e : R.getD i (0, 1) = R[i] := by simp [List.getD_eq_getElem?_getD, hi]
    have e' : T.unknown (w.V (Case.eq K .far) three) i = w.V (Case.eq K .far) three T.atoms[i] := by
      simp [Table.unknown, List.getD_eq_getElem?_getD, hi']
    rw [e, e']
    refine ⟨Nat.le_of_ble_eq_true m.2, ?_⟩
    have p := b.radius fit (kn _ (List.getElem_mem hi'))
    have q : (Radius.radius (Case.eq K .far) T.atoms[i] : ℝ) * (R[i].2 : ℝ) ≤ (R[i].1 : ℝ) := by
      exact_mod_cast m.1
    exact (mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)).trans q
  have hi' : i < T.names.length := by omega
  obtain ⟨h₁, h₂⟩ := mons (T.names[i], S.mons[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
  have inside : ∀ a ∈ T.names[i], a < R.length := fun a ha => Nat.le_of_ble_eq_true (h₂ a ha)
  have p := product_spec (μ := T.unknown (w.V (Case.eq K .far) three)) T.names[i] fun a ha => (atom a (inside a ha)).2
  have q : (0 : ℝ) < (Radius.product R T.names[i]).2 := by
    exact_mod_cast product_pos T.names[i] fun a ha => (atom a (inside a ha)).1
  have h₁ : ((Radius.product R T.names[i]).1 * S.unit : ℝ) ≤ S.mons[i].bound * (Radius.product R T.names[i]).2 := by
    exact_mod_cast Nat.le_of_ble_eq_true h₁
  rw [Table.moments, show T.names.getD i [] = T.names[i] by simp [List.getD_eq_getElem?_getD, hi']]
  refine le_of_mul_le_mul_right ?_ q
  calc _ = |mono (T.unknown (w.V (Case.eq K .far) three)) T.names[i]| * (Radius.product R T.names[i]).2 * S.unit := by ring
    _ ≤ (Radius.product R T.names[i]).1 * S.unit := mul_le_mul_of_nonneg_right p (Nat.cast_nonneg _)
    _ ≤ _ := h₁
end Erdos1020.Averages.World
end
end

