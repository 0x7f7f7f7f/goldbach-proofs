import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockCoefficients
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTail
import Mathlib.Logic.Equiv.Fin.Basic

open MeasureTheory Finset

namespace P61
noncomputable section

def futureList (r : ℝ) : List Bool → ℝ
  | [] => 0
  | a :: w => (1-r) * bit a + r * futureList r w

theorem futureList_append (r : ℝ) (u w : List Bool) :
    futureList r (u ++ w) = futureList r u + r ^ u.length * futureList r w := by
  induction u with
  | nil => simp [futureList]
  | cons a u ih =>
    rw [List.cons_append, futureList, ih, futureList, List.length_cons, pow_succ]
    ring

theorem futureList_ofFn (r : ℝ) {l : ℕ} (w : Word l) :
    futureList r (List.ofFn w) = futureN r w.read 0 l := by
  induction l with
  | zero => simp [futureList, futureN]
  | succ l ih =>
    have hc (a : Bool) (u : Word l) :
        futureList r (List.ofFn (Word.cons a u)) = futureN r (Word.cons a u).read 0 (l+1) := by
      have he : List.ofFn (Word.cons a u) = a :: List.ofFn u := List.ofFn_cons a u
      rw [he, futureList, ih, futureN_step, Word.read_cons_zero]
      have hf : futureN r (Word.cons a u).read (0+1) l = futureN r u.read 0 l := by
        unfold futureN
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [show 0 + 1 + j = 0 + j + 1 by omega, Word.read_cons_succ]
      rw [hf]
    simpa only [Word.cons, Fin.cons_self_tail] using hc (w 0) (Fin.tail w)

namespace Word

theorem sum_append_list {E : Type*} [AddCommMonoid E] (m n : ℕ) (f : List Bool → E) :
    (∑ w : Word (m+n), f (List.ofFn w)) =
      ∑ u : Word m, ∑ v : Word n, f (List.ofFn u ++ List.ofFn v) := by
  rw [← (Fin.appendEquiv (α := Bool) m n).sum_comp (fun w => f (List.ofFn w)),
    Fintype.sum_prod_type]
  simp [Fin.appendEquiv]

theorem sum_cons_list {E : Type*} [AddCommMonoid E] (n : ℕ) (f : List Bool → E) :
    (∑ w : Word (n+1), f (List.ofFn w)) = ∑ a : Bool, ∑ v : Word n, f (a :: List.ofFn v) := by
  rw [Word.sum_cons, sum_comm]
  simp only [Word.cons, List.ofFn_cons]

theorem sum_split_list {E : Type*} [AddCommMonoid E] (k j d : ℕ) (f : List Bool → E) :
    (∑ w : Word (k + (j + (d+1) + 1)), f (List.ofFn w)) =
      ∑ u : Word k, ∑ a : Bool, ∑ v : Word j, ∑ b : Bool, ∑ t : Word d,
        f (List.ofFn u ++ a :: (List.ofFn v ++ b :: List.ofFn t)) := by
  rw [Word.sum_append_list]
  refine sum_congr rfl fun u _ => ?_
  rw [Word.sum_cons_list _ (fun w => f (List.ofFn u ++ w))]
  refine sum_congr rfl fun a _ => ?_
  rw [Word.sum_append_list _ _ (fun w => f (List.ofFn u ++ a :: w))]
  exact sum_congr rfl fun v _ =>
    Word.sum_cons_list _ (fun w => f (List.ofFn u ++ a :: (List.ofFn v ++ w)))

end Word

namespace Base.BlockKernel

variable {B : Base} (D : B.BlockKernel)

def piece (k j : ℕ) (i : ℕ × ℤ) (w : List Bool) (x : ℝ) : ℂ :=
  (D.v x * D.firstLong w k j x) • e (B.lam i * x + B.mu i * futureList B.α⁻¹ w)

theorem piece_ofFn {l : ℕ} (w : Word l) (k j : ℕ) (i : ℕ × ℤ) :
    D.piece k j i (List.ofFn w) = D.contribution w k j i := by
  funext x
  rw [piece, contribution, phase, state, futureList_ofFn]

theorem group_split (k j d : ℕ) (i : ℕ × ℤ) :
    D.group (k+j+2+d) k j i =
      ∑ u : Word k, ∑ a : Bool, ∑ v : Word j, ∑ b : Bool, ∑ t : Word d, ∫ x,
        D.piece k j i (List.ofFn u ++ a :: (List.ofFn v ++ b :: List.ofFn t)) x := by
  rw [show k+j+2+d = k + (j + (d+1) + 1) by omega]
  simp only [group, ← D.piece_ofFn]
  exact Word.sum_split_list k j d (fun w => ∫ x, D.piece k j i w x)

variable {D} {ω : ℕ → ℝ}

theorem integrable_piece (r : D.Regular) (h : D.Deletes) (c : D.Controlled ω)
    (k j : ℕ) (i : ℕ × ℤ) (w : List Bool) (hl : k+j+2 ≤ w.length) :
    Integrable (D.piece k j i w) := by
  have hm := integrable_contribution r h c w.get k j i (mem_range.mpr (by omega))
  rw [← D.piece_ofFn, List.ofFn_get] at hm
  exact hm

end Base.BlockKernel

namespace Base

open Blocks

theorem group_ones (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ) (H : ℕ → ℝ → ℝ)
    (k j d : ℕ) (i : ℕ × ℤ) :
    (B.alternating v p H).group (k+j+2+d) k j i =
      ∑ u : Word k, ∑ a : Bool, ∑ b : Bool, ∑ t : Word d, ∫ x,
        (B.alternating v p H).piece k j i
          (List.ofFn u ++ a :: (List.replicate j true ++ b :: List.ofFn t)) x := by
  let D := B.alternating v p H
  rw [D.group_split]
  refine sum_congr rfl fun u _ => sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (fun _ : Fin j => true)]
  · rw [List.ofFn_const]
  · intro w _ hw
    have hz : ¬ ∀ c ∈ List.ofFn w, c = true := by
      intro he
      exact hw (funext (List.forall_mem_ofFn_iff.mp he))
    refine sum_eq_zero fun b _ => sum_eq_zero fun t _ => ?_
    have he (x : ℝ) :
        D.firstLong (List.ofFn u ++ a :: (List.ofFn w ++ b :: List.ofFn t)) k j x = 0 := by
      have hs := D.firstLong_split (List.ofFn u) a (List.ofFn w) b (List.ofFn t) x
      simp only [List.length_ofFn] at hs
      rw [hs]
      simp only [D, alternating, mask_append, ite_eq_right hz, mul_zero, zero_mul]
    simp only [BlockKernel.piece, he, mul_zero, zero_smul, integral_zero]
  · simp

end Base
end
end P61
