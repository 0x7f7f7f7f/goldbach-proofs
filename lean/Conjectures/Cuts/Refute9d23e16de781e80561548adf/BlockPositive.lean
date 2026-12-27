import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockKernel

open Finset

namespace P61.Base.BlockKernel

variable {B : Base} (D : B.BlockKernel)

structure Controlled (ω : ℕ → ℝ) : Prop where
  prob : ∀ a x, 0 ≤ D.p a x
  nonneg : ∀ n : ℕ, 0 ≤ ω n
  budget : ∀ n : ℕ, (∑ j ∈ range n, ω (j+1) * 2 ^ (j+1)) ≤ 1 / 2
  relative : ∀ a (u : List Bool), u ≠ [] → ∀ x,
    |D.K a u x| ≤ ω u.length * (D.p a x * D.path u (B.advance a x))

private def Good (w : List Bool) : Prop :=
  (∀ x, 0 ≤ D.F w x) ∧ ∀ a t, w = a :: t → ∀ x,
    D.p a x * D.F t (B.advance a x) ≤ 2 * D.F w x

variable {D} {ω : ℕ → ℝ}

namespace Controlled

private theorem path_bound (h : D.Controlled ω) {d : ℕ}
    (ih : ∀ v : List Bool, v.length < d → D.Good v)
    (u v : List Bool) (z : ℝ) (hl : (u ++ v).length < d) :
    D.path u z * D.F v (B.after u z) ≤ 2 ^ u.length * D.F (u ++ v) z := by
  induction u generalizing z with
  | nil => simp [path, after]
  | cons a u hu =>
    rw [List.cons_append, List.length_cons, pow_succ, path, after, mul_assoc]
    calc
      _ ≤ D.p a z * (2 ^ u.length * D.F (u ++ v) (B.advance a z)) :=
        mul_le_mul_of_nonneg_left (hu _ (by simp at hl ⊢; omega)) (h.prob a z)
      _ = 2 ^ u.length * (D.p a z * D.F (u ++ v) (B.advance a z)) := by ring
      _ ≤ 2 ^ u.length * (2 * D.F (a :: (u ++ v)) z) :=
        mul_le_mul_of_nonneg_left ((ih _ hl).2 a (u ++ v) rfl z) (by positivity)
      _ = _ := by ring

private theorem term_bound (h : D.Controlled ω) (a : Bool) (w : List Bool)
    (ih : ∀ v : List Bool, v.length < (a :: w).length → D.Good v)
    (x : ℝ) (j : ℕ) (hj : j ∈ range w.length) :
    |D.term a w x j| ≤ ω (j+1) * 2 ^ (j+1) * (D.p a x * D.F w (B.advance a x)) := by
  let u := w.take (j+1)
  let v := w.drop (j+1)
  let z := B.advance a x
  have hu : u.length = j + 1 := by
    rw [show u = w.take (j+1) from rfl, List.length_take, min_eq_left (mem_range.mp hj)]
  have hne : u ≠ [] := by intro he; rw [he, List.length_nil] at hu; omega
  have he : u ++ v = w := List.take_append_drop _ _
  have hf := (ih v (by simp [v])).1 (B.after u z)
  have hb := h.path_bound ih u v z (by rw [he]; simp)
  rw [hu, he] at hb
  have hK := h.relative a u hne x
  rw [hu] at hK
  change |D.K a u x * D.F v (B.after u z)| ≤ _
  rw [abs_mul, abs_of_nonneg hf]
  calc
    _ ≤ (ω (j+1) * (D.p a x * D.path u z)) * D.F v (B.after u z) :=
      mul_le_mul_of_nonneg_right hK hf
    _ = ω (j+1) * D.p a x * (D.path u z * D.F v (B.after u z)) := by ring
    _ ≤ ω (j+1) * D.p a x * (2 ^ (j+1) * D.F w z) :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg (h.nonneg _) (h.prob _ _))
    _ = _ := by unfold z; ring

private theorem good (h : D.Controlled ω) (w : List Bool) : D.Good w := by
  induction w using listInduction with
  | step w ih =>
    cases w with
    | nil => simp [Good, F]
    | cons a w =>
      have he (x : ℝ) : D.p a x * D.F w (B.advance a x) ≤ 2 * D.F (a :: w) x := by
        have hp := mul_nonneg (h.prob a x) ((ih w (by simp)).1 (B.advance a x))
        have hs := (Finset.abs_sum_le_sum_abs (fun j => D.term a w x j) (range w.length)).trans
          (sum_le_sum (h.term_bound a w ih x))
        rw [← sum_mul] at hs
        have hb := hs.trans (mul_le_mul_of_nonneg_right (h.budget w.length) hp)
        rw [F_cons]
        linarith [(abs_le.mp hb).1]
      constructor
      · intro x
        have hp := mul_nonneg (h.prob a x) ((ih w (by simp)).1 (B.advance a x))
        linarith [he x]
      · intro b t heq
        cases heq
        exact he

theorem nonneg_F (h : D.Controlled ω) (w : List Bool) (x : ℝ) : 0 ≤ D.F w x :=
  (h.good w).1 x

theorem lower (h : D.Controlled ω) (a : Bool) (w : List Bool) (x : ℝ) :
    D.p a x * D.F w (B.advance a x) ≤ 2 * D.F (a :: w) x :=
  (h.good _).2 a w rfl x

theorem path_le (h : D.Controlled ω) (w : List Bool) (x : ℝ) :
    D.path w x ≤ 2 ^ w.length * D.F w x := by
  simpa only [List.append_nil, F, mul_one] using
    h.path_bound (d := w.length + 1) (fun v _ => h.good v) w [] x (by simp)

end Controlled

end P61.Base.BlockKernel
