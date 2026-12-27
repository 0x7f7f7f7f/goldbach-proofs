import Conjectures.SampleCompression.QuadraticBound.ActionMarket
import Conjectures.SampleCompression.QuadraticBound.Design
import Conjectures.SampleCompression.QuadraticBound.Hit

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.ActionMarket

open Finset SampleCompression.Compactness SampleCompression.MenuSeed
open SampleCompression.Separation SampleCompression.Contraction
open SampleCompression.ActivationPrices
open scoped Classical

variable {X : Type} [Finite X] {H : Set (X → Bool)} [Fintype ↥H]
    {S : Sample X} {rank : (X → Bool) → ℕ}
    {inj : Set.InjOn rank H} {P : Finset ↥S} {q : Potential.Law ↥H}
    {n : ℕ} {D ζ : ℝ}

def representative (inj : Set.InjOn rank H) (P : Finset ↥S)
    (h : ↥H) : Option (Table S n) → ↥H
  | none => h
  | some i => first inj P i h

omit [Fintype ↥H] in
theorem representative_trace (h : ↥H) (i : Option (Table S n)) :
    trace P (representative inj P h i) = trace P h := by
  cases i with
  | none => rfl
  | some i =>
    funext x
    by_cases hx : x ∈ P
    · simp only [trace, truncate, ite_eq_left hx, representative]
      exact first_agrees inj P i h x (mem_union_left _ hx)
    · simp [trace, truncate, hx]

namespace Data

variable (m : Data inj P q n D ζ)

structure Feasible (w : m.Action → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ w a
  individual : ∀ a, w a ≤ q.prob (m.row a) / D
  row_bound : ∀ h, (∑ a, if m.row a = h then w a else 0) ≤ 32768 * q.prob h
  col_bound : ∀ x, (∑ a, if x ∈ m.changed a then w a else 0) ≤ 1 / D

def joint (w : m.Action → ℝ) (h : ↥H) (i : Table S n) : ℝ :=
  ∑ a, if m.row a = h ∧ m.index a = i then w a else 0

theorem joint_action (w : m.Action → ℝ) (a : m.Action) :
    m.joint w (m.row a) (m.index a) = w a := by
  unfold joint
  rw [sum_eq_single a]
  · simp
  · intro b _ ne
    exact ite_eq_right fun eq => ne (m.unique b a eq.1 eq.2)
  · simp

theorem joint_other (w : m.Action → ℝ) (h : ↥H) (i : Table S n)
    (absent : ¬ ∃ a, m.row a = h ∧ m.index a = i) :
    m.joint w h i = 0 := by
  exact sum_eq_zero fun a _ => ite_eq_right fun eq => absent ⟨a, eq⟩

theorem joint_row (w : m.Action → ℝ) (h : ↥H) :
    (∑ i, m.joint w h i) = ∑ a, if m.row a = h then w a else 0 := by
  unfold joint
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases he : m.row a = h <;> simp [he]

theorem joint_sum (w : m.Action → ℝ) (f : ↥H → Table S n → ℝ) :
    (∑ h, ∑ i, m.joint w h i * f h i) = ∑ a, w a * f (m.row a) (m.index a) := by
  simp only [joint, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset ↥H)) (t := (univ : Finset m.Action))]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_and]

private theorem collect_div {I : Type} [Fintype I] (f : I → ℝ) (d : ℝ) :
    (∑ i, f i / d) = (∑ i, f i) / d := by simp [div_eq_mul_inv, sum_mul]

namespace Feasible

variable {m} {w : m.Action → ℝ} (hw : m.Feasible w)

include hw

theorem joint_nonneg (h : ↥H) (i : Table S n) : 0 ≤ m.joint w h i :=
  sum_nonneg fun a _ => by split; exact hw.nonneg a; exact le_rfl

theorem joint_limit (h : ↥H) (i : Table S n) : m.joint w h i ≤ q.prob h / D := by
  by_cases ex : ∃ a, m.row a = h ∧ m.index a = i
  · obtain ⟨a, rfl, rfl⟩ := ex
    rw [m.joint_action]
    exact hw.individual a
  · rw [m.joint_other w h i ex]
    exact div_nonneg (q.nonneg _) m.pos.le

theorem row_sum (h : ↥H) : (∑ i, m.joint w h i / q.prob h / 65536) ≤ 1 / 2 := by
  rw [collect_div, collect_div, m.joint_row]
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 65536), div_le_iff₀ hp]
    linarith only [hw.row_bound h]

def law (h : ↥H) : Score.Law (Option (Table S n)) where
  prob
    | some i => m.joint w h i / q.prob h / 65536
    | none => 1 - ∑ i, m.joint w h i / q.prob h / 65536
  nonneg
    | some i => div_nonneg (div_nonneg (hw.joint_nonneg h i) (q.nonneg _)) (by norm_num)
    | none => sub_nonneg.mpr ((hw.row_sum h).trans (by norm_num))
  total := by rw [Fintype.sum_option]; exact sub_add_cancel _ _

theorem stay (h : ↥H) : 1 / 2 ≤ (hw.law h).prob none := by
  change 1 / 2 ≤ 1 - ∑ i, m.joint w h i / q.prob h / 65536
  linarith only [hw.row_sum h]

theorem null_stays (h : ↥H) (hz : q.prob h = 0) : (hw.law h).prob none = 1 := by
  simp [law, hz]

theorem small (h : ↥H) (i : Table S n) : (hw.law h).prob (some i) ≤ 1 / D := by
  change m.joint w h i / q.prob h / 65536 ≤ 1 / D
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · simpa only [← hz, div_zero, zero_div] using (one_div_pos.mpr m.pos).le
  · have bound : m.joint w h i / q.prob h ≤ 1 / D := by
      rw [div_le_iff₀ hp, div_mul_eq_mul_div, one_mul]
      exact hw.joint_limit h i
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 65536)]
    linarith only [bound, one_div_pos.mpr m.pos]

theorem moving (h : ↥H) (i : Table S n) :
    q.prob h * (hw.law h).prob (some i) = m.joint w h i / 65536 := by
  change q.prob h * (m.joint w h i / q.prob h / 65536) = _
  rcases (q.nonneg h).eq_or_lt with hz | hp
  · have hu := hw.joint_limit h i
    rw [← hz, zero_div] at hu
    rw [le_antisymm hu (hw.joint_nonneg _ _), ← hz]
    simp
  · rw [← mul_div_assoc, mul_div_cancel₀ _ hp.ne']

theorem action (a : m.Action) :
    q.prob (m.row a) * (hw.law (m.row a)).prob (some (m.index a)) = w a / 65536 := by
  rw [hw.moving, m.joint_action]

theorem action_sum (f : ↥H → Table S n → ℝ) :
    (∑ h, q.prob h * ∑ i, (hw.law h).prob (some i) * f h i) =
      (∑ a, w a * f (m.row a) (m.index a)) / 65536 := by
  simp only [mul_sum, ← mul_assoc, hw.moving, div_mul_eq_mul_div, collect_div, m.joint_sum]

theorem keep :
    Retains q (Design.transition hw.law (representative inj P)) (trace P) := by
  intro h g _ hp
  obtain ⟨i, _, eq⟩ := Score.push_support (hw.law h) (representative inj P h) g hp.ne'
  exact eq ▸ representative_trace h i

theorem movement_eq (x : ↥S) :
    movement q (Design.transition hw.law (representative inj P)) x =
      (∑ a, if x ∈ m.changed a then w a else 0) / 65536 := by
  let cost := fun (h g : ↥H) => if g.val x.val.1 = h.val x.val.1 then (0 : ℝ) else 1
  have eq (h : ↥H) :
      (∑ g, if g.val x.val.1 = h.val x.val.1 then 0
        else (Design.transition hw.law (representative inj P) h).prob g) =
        ∑ i, (hw.law h).prob (some i) * cost h (first inj P i h) := by
    have id := Potential.push_sum (hw.law h).prob (representative inj P h) (cost h)
    rw [Fintype.sum_option] at id
    simpa only [Design.transition, Design.asOutput, cost, representative, if_true,
      mul_ite, mul_zero, mul_one, zero_add] using id
  simp only [movement, eq]
  rw [hw.action_sum (fun h i => cost h (first inj P i h))]
  simp [cost, changed, changes, index, row, mul_ite]

theorem move (x : ↥S) :
    movement q (Design.transition hw.law (representative inj P)) x ≤ 1 / D := by
  rw [hw.movement_eq, div_le_iff₀ (by norm_num : (0:ℝ) < 65536)]
  linarith only [hw.col_bound x, one_div_pos.mpr m.pos]

omit hw in
theorem diff_eq_hit (a : m.Action) (T : Finset ↥S) :
    Design.diff (m.row a) (first inj P (m.index a) (m.row a)) T =
      Hit.hit (m.changed a) T := by
  unfold Design.diff Hit.hit
  apply decide_eq_decide.mpr
  simp only [changed, changes, index, row, mem_filter, mem_univ, true_and, and_comm]

theorem oneTest (b : Table S n → Bool) (T : Finset ↥S) :
    Design.oneTest q hw.law (representative inj P) b T =
      (∑ a, w a * bitScore (b (m.index a)) (Hit.hit (m.changed a) T)) / 65536 := by
  have id := hw.action_sum (fun h i => bitScore (b i) (Design.diff h (first inj P i h) T))
  simp only [diff_eq_hit] at id
  simpa only [Design.oneTest, avg, Design.asScore, Fintype.sum_option,
    representative, mul_zero, zero_add] using id

theorem discard (keep : m.Action → Bool) :
    m.Feasible fun a => if keep a then w a else 0 := by
  have le (a : m.Action) : (if keep a then w a else 0) ≤ w a := by
    split
    · exact le_rfl
    · exact hw.nonneg a
  refine ⟨fun a => ?_, fun a => (le a).trans (hw.individual a), ?_, ?_⟩
  · split
    · exact hw.nonneg a
    · exact le_rfl
  · intro h
    apply le_trans _ (hw.row_bound h)
    apply sum_le_sum
    intro a _
    split
    · exact le a
    · exact le_rfl
  · intro x
    apply le_trans _ (hw.col_bound x)
    apply sum_le_sum
    intro a _
    split
    · exact le a
    · exact le_rfl

omit hw in
theorem average {Ω : Type*} [Fintype Ω] (p : Score.Law Ω) (f : Ω → m.Action → ℝ)
    (ok : ∀ u, m.Feasible (f u)) : m.Feasible fun a => avg p fun u => f u a := by
  have eq (C : m.Action → Prop) [DecidablePred C] :
      (∑ a, if C a then avg p (fun u => f u a) else 0) =
        avg p (fun u => ∑ a, if C a then f u a else 0) := by
    rw [avg_sum]
    apply sum_congr rfl
    intro a _
    by_cases he : C a <;> simp [he]
  refine ⟨fun a => le_avg p fun u => (ok u).nonneg a,
    fun a => avg_le p fun u => (ok u).individual a, ?_, ?_⟩
  · intro h
    rw [eq (fun a => m.row a = h)]
    exact avg_le p fun u => (ok u).row_bound h
  · intro x
    rw [eq (fun a => x ∈ m.changed a)]
    exact avg_le p fun u => (ok u).col_bound x

end Feasible

namespace Selected

variable {m} {z : m.Solution} (sel : m.Selected z)

include sel

theorem mode_feasible (u : Finset m.Action) :
    m.Feasible (retained m.uses (m.quotes z u) (z.2 u)) := by
  have bound := (sel.price u).retained_range (sel.quote_nonneg u)
  exact ⟨fun a => (bound a).1, fun a => (bound a).2.trans (sel.quote_limit u a),
    sel.row_capacity u, sel.column_capacity u⟩

theorem weights {Ω : Type*} [Fintype Ω] (p : Score.Law Ω)
    (mode : Ω → Finset m.Action) (keep : m.Action → Bool) (s t : m.Action → ℝ)
    (activation : ∀ a, avg p (fun u => Hit.bit (Modes.active (mode u) a)) = s a)
    (loss : ∀ a, avg p (fun u => Hit.bit (Modes.active (mode u) a) *
      rejection m.uses (z.2 (mode u)) a) = s a * t a) :
    m.Feasible fun a => Hit.weight (keep a) (m.weight a) (z.1 a) (s a) (t a) := by
  have fixed := Feasible.average p _ fun u => sel.mode_feasible (mode u)
  have eq (a : m.Action) :
      avg p (fun u => retained m.uses (m.quotes z (mode u)) (z.2 (mode u)) a) =
        m.weight a / z.1 a * Hit.gate (s a) (t a) := by
    have he (u : Ω) : retained m.uses (m.quotes z (mode u)) (z.2 (mode u)) a =
        m.weight a / z.1 a * (Hit.bit (Modes.active (mode u) a) -
          Hit.bit (Modes.active (mode u) a) * rejection m.uses (z.2 (mode u)) a) := by
      cases h : Modes.active (mode u) a <;> simp [retained, quotes, quote, Hit.bit, h]
    simp only [he, avg_mul, avg_sub, activation a, loss a, Hit.gate, mul_sub, mul_one]
  simp_rw [eq] at fixed
  exact fixed.discard keep

end Selected

end Data
end SampleCompression.ActionMarket
end
