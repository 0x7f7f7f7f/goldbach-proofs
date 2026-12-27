import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTail

open Finset

namespace P61.Base
noncomputable section

abbrev SizeBound := (ℝ → ℂ) → ℝ → Prop

structure SumBounds (S : SizeBound) : Prop where
  zero : S (fun _ => 0) 0
  add : ∀ {f g : ℝ → ℂ} {a b : ℝ}, S f a → S g b → S (fun x => f x + g x) (a+b)
  scale : ∀ {f : ℝ → ℂ} {a : ℝ}, S f a → ∀ z : ℂ, S (fun x => f x * z) (a * ‖z‖)
  mono : ∀ {f : ℝ → ℂ} {a b : ℝ}, S f a → a ≤ b → S f b

structure ProductBounds (B : Base) (S : SizeBound) : Prop extends SumBounds S where
  one : S (fun _ => 1) 1
  mul : ∀ {f g : ℝ → ℂ} {a b : ℝ}, S f a → S g b → S (fun x => f x * g x) (a*b)
  step : ∀ {f : ℝ → ℂ} {b : ℝ}, S f b → ∀ a : Bool, S (fun x => f (B.advance a x)) b

variable {B : Base} {S : SizeBound} {C : ℝ}

theorem SumBounds.sum (s : SumBounds S) {I : Type} (E : Finset I) (f : I → ℝ → ℂ) (b : I → ℝ)
    (h : ∀ i ∈ E, S (f i) (b i)) :
    S (fun x => ∑ i ∈ E, f i x) (∑ i ∈ E, b i) := by
  classical
  induction E using Finset.induction_on with
  | empty => simpa only [sum_empty] using s.zero
  | @insert i E hi ih =>
    simp only [sum_insert hi]
    exact s.add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem ProductBounds.after (s : B.ProductBounds S) {f : ℝ → ℂ} {b : ℝ}
    (hf : S f b) (w : List Bool) : S (fun x => f (B.after w x)) b := by
  induction w with
  | nil => exact hf
  | cons a w ih => exact s.step ih a

namespace BlockKernel

variable (D : B.BlockKernel)

structure FactorBounds (S : SizeBound) (C : ℝ) : Prop where
  pos : 0 < C
  single : ∀ a, S (fun x => (D.p a x : ℂ)) C
  long : ∀ a u, u ≠ [] → S (fun x => (D.K a u x : ℂ)) (C ^ (u.length+1))

variable {D}

private theorem geom_blocks (hC : 0 < C) (n : ℕ) :
    (∑ j ∈ range n, C ^ (j+2) * (2*C) ^ (n-(j+1))) ≤ C * (2*C) ^ n := by
  induction n with
  | zero => simp [hC.le]
  | succ n ih =>
    rw [sum_range_succ']
    have he (j : ℕ) : C ^ (j+1+2) * (2*C) ^ (n+1-(j+1+1)) =
        C * (C ^ (j+2) * (2*C) ^ (n-(j+1))) := by
      rw [Nat.succ_sub_succ_eq_sub, ← mul_assoc, ← pow_succ']
    simp only [he, ← mul_sum, Nat.add_sub_cancel, Nat.zero_add, pow_succ _ n]
    nlinarith only [mul_le_mul_of_nonneg_left ih hC.le]

theorem FactorBounds.partitions (s : B.ProductBounds S) (h : D.FactorBounds S C)
    (w : List Bool) : S (fun x => (D.F w x : ℂ)) ((2*C) ^ w.length) := by
  induction w using listInduction with
  | step w ih =>
    cases w with
    | nil => simpa only [F, Complex.ofReal_one, List.length_nil, pow_zero] using s.one
    | cons a w =>
      have hs := s.mul (h.single a) (s.step (ih w (by simp)) a)
      have hl : S (fun x => ∑ j ∈ range w.length, (D.term a w x j : ℂ))
          (∑ j ∈ range w.length, C ^ (j+2) * (2*C) ^ (w.length-(j+1))) := by
        refine s.toSumBounds.sum (range w.length) (fun j x => (D.term a w x j : ℂ)) _ ?_
        intro j hj
        have ht : (w.take (j+1)).length = j+1 :=
          (List.length_take).trans (min_eq_left (mem_range.mp hj))
        have hne : w.take (j+1) ≠ [] := by intro he; rw [he, List.length_nil] at ht; omega
        have hk := h.long a _ hne
        rw [ht] at hk
        have hf := ih (w.drop (j+1)) (by simp)
        rw [List.length_drop] at hf
        simp only [term, Complex.ofReal_mul]
        exact s.mul hk (s.step (s.after hf (w.take (j+1))) a)
      simp only [F_cons, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum, List.length_cons]
      apply s.mono (s.add hs hl)
      rw [pow_succ]
      linarith [geom_blocks h.pos w.length]

end BlockKernel
end
end P61.Base
