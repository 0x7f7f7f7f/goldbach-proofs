import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitStationaryDensity
import Mathlib.Data.List.OfFn

open MeasureTheory Finset

namespace P61.Base
noncomputable section

def after (B : Base) : List Bool → ℝ → ℝ
  | [], x => x
  | a :: w, x => B.after w (B.advance a x)

structure BlockKernel (B : Base) where
  v : ℝ → ℝ
  p : Bool → ℝ → ℝ
  K : Bool → List Bool → ℝ → ℝ

namespace BlockKernel

variable {B : Base} (D : B.BlockKernel)

def path : List Bool → ℝ → ℝ
  | [], _ => 1
  | a :: w, x => D.p a x * path w (B.advance a x)

def F : List Bool → ℝ → ℝ
  | [], _ => 1
  | a :: w, x =>
    D.p a x * F w (B.advance a x) +
      ∑ j ∈ range w.length, D.K a (w.take (j+1)) x *
        F (w.drop (j+1)) (B.after (w.take (j+1)) (B.advance a x))
termination_by w _ => w.length
decreasing_by all_goals simp

def density : WordDensity := fun _ w x => D.v x * D.F (List.ofFn w) x

structure Deletes : Prop where
  prob : ∀ x, (∑ a, D.p a x) = 1
  initial : ∀ y, (∑ a, D.v (B.prestate a y) * D.p a (B.prestate a y)) = B.q * D.v y
  final : ∀ a u x, (∑ b : Bool, D.K a (u ++ [b]) x) = 0
  first : ∀ u : List Bool, u ≠ [] → ∀ y,
    (∑ a : Bool, D.v (B.prestate a y) * D.K a u (B.prestate a y)) = 0

def term (a : Bool) (w : List Bool) (x : ℝ) (j : ℕ) : ℝ :=
  D.K a (w.take (j+1)) x * D.F (w.drop (j+1)) (B.after (w.take (j+1)) (B.advance a x))

theorem F_cons (a : Bool) (w : List Bool) (x : ℝ) :
    D.F (a :: w) x = D.p a x * D.F w (B.advance a x) + ∑ j ∈ range w.length, D.term a w x j := by
  rw [F]
  rfl

theorem listInduction {motive : List Bool → Prop} (w : List Bool)
    (step : ∀ w, (∀ t : List Bool, t.length < w.length → motive t) → motive w) :
    motive w :=
  (measure List.length).wf.induction w step

variable {D}

theorem Deletes.left (h : D.Deletes) (w : List Bool) (y : ℝ) :
    (∑ a : Bool, D.v (B.prestate a y) * D.F (a :: w) (B.prestate a y)) =
      B.q * (D.v y * D.F w y) := by
  simp only [F_cons, mul_add, Finset.mul_sum, term, B.advance_prestate, ← mul_assoc]
  rw [sum_add_distrib, ← sum_mul, h.initial, sum_comm]
  have hz : ∀ j ∈ range w.length, w.take (j+1) ≠ [] := by
    intro j hj he
    have he' := congrArg List.length he
    rw [List.length_take, List.length_nil] at he'
    have := mem_range.mp hj
    omega
  simp only [← sum_mul]
  rw [sum_eq_zero (fun j hj => by rw [h.first _ (hz j hj), zero_mul]), add_zero]

theorem Deletes.right (h : D.Deletes) (w : List Bool) (x : ℝ) :
    (∑ b : Bool, D.F (w ++ [b]) x) = D.F w x := by
  induction w using listInduction generalizing x with
  | _ w ih =>
    cases w with
    | nil =>
      simp only [List.nil_append, F_cons, List.length_nil, range_zero, sum_empty, add_zero]
      simp only [F, mul_one, h.prob]
    | cons a w =>
      simp only [List.cons_append, F_cons, List.length_append, List.length_singleton, sum_range_succ]
      rw [sum_add_distrib, ← mul_sum, ih w (by simp), sum_add_distrib, sum_comm]
      have hend : (∑ b : Bool, D.term a (w ++ [b]) x w.length) = 0 := by
        have he (b : Bool) : D.term a (w ++ [b]) x w.length = D.K a (w ++ [b]) x := by
          have hlen : w.length + 1 = (w ++ [b]).length := by simp
          rw [term, hlen, List.take_length, List.drop_length, F, mul_one]
        simp only [he, h.final]
      rw [hend, add_zero]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have hj' : j + 1 ≤ w.length := mem_range.mp hj
      simp only [term, List.take_append_of_le_length hj', List.drop_append_of_le_length hj']
      rw [← mul_sum, ih (w.drop (j+1)) (by simp)]

theorem Deletes.density_left (h : D.Deletes) {n : ℕ} (w : Word n) (y : ℝ) :
    (∑ a : Bool, D.density (n+1) (Word.cons a w) (B.prestate a y)) = B.q * D.density n w y := by
  simpa only [density, Word.cons, List.ofFn_cons] using h.left (List.ofFn w) y

theorem Deletes.density_right (h : D.Deletes) {n : ℕ} (w : Word n) (x : ℝ) :
    (∑ b : Bool, D.density (n+1) (w.snoc b) x) = D.density n w x := by
  have he (b : Bool) : List.ofFn (w.snoc b) = List.ofFn w ++ [b] := by
    rw [Word.snoc, List.ofFn_succ', List.concat_eq_append]
    simp
  simp only [density, he, ← mul_sum, h.right]

end BlockKernel
end
end P61.Base
