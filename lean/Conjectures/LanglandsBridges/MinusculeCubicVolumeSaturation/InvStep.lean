import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.SimpleMatrix
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Tensor

noncomputable section
open scoped Classical
open Polynomial

namespace MCV

namespace TensorStep

variable {K : Type} [Field K] {a b : ℕ}

private def curve (A : Mat K) : Mat (Polynomial K) :=
  1 + (Polynomial.X : Polynomial K) • A.map C

private theorem curve_eval (A : Mat K) (t : K) :
    (curve A).map (evalRingHom t) = 1 + t • A := by
  ext r j
  change eval t (curve A r j) = _
  by_cases h : r = j <;> simp [curve, h] <;> exact mul_comm _ _

private theorem curve_deriv (A : Mat K) (hA : A * A = 0) (r j : I) :
    derivative (curve A r j) = ∑ t : I, curve A r t * C (A t j) := by
  have he : curve A * A.map C = A.map C := by
    rw [curve, add_mul, one_mul, Matrix.smul_mul, ← Matrix.map_mul, hA,
      Matrix.map_zero C (map_zero C), smul_zero, add_zero]
  change derivative (curve A r j) = (curve A * A.map C) r j
  rw [he]
  by_cases h : r = j <;> simp [curve, h, derivative_mul]

private theorem lift_update {R : Type} [CommRing R] (A : Mat R) (r x : Word a)
    (j : Fin a) (t : I) :
    liftMat A r (Function.update x j t) =
      (∏ k ∈ Finset.univ.erase j, A (r k) (x k)) * A (r j) t := by
  rw [liftMat, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k hk
  rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]

private theorem lift_deriv (A : Mat K) (hA : A * A = 0) (r x : Word a) :
    derivative (liftMat (curve A) r x) =
      ∑ j : Fin a, ∑ t : I, C (A t (x j)) * liftMat (curve A) r (Function.update x j t) := by
  rw [liftMat, derivative_prod_finset]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [curve_deriv A hA, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro t _
  rw [lift_update]
  ring

private theorem exchange (j : Fin a) (f : Word a → I → Polynomial K) :
    (∑ x, ∑ t, f x t) = ∑ x, ∑ t, f (Function.update x j t) (x j) := by
  let σ : Word a × I → Word a × I := fun p => (Function.update p.1 j p.2, p.1 j)
  have hi : Function.Involutive σ := by
    rintro ⟨x,t⟩
    simp [σ]
  have h := Equiv.sum_comp (Function.Involutive.toPerm _ hi) (fun p => f p.1 p.2)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.symm

private def slots (A : Mat K) (f : Word a → K) (x : Word a) : K :=
  ∑ j : Fin a, ∑ t : I, A (x j) t * f (Function.update x j t)

private theorem contract (A : Mat K) (hA : A * A = 0) (f : Word a → K) (r : Word a) :
    (∑ x, C (f x) * derivative (liftMat (curve A) r x)) =
    ∑ x, C (slots A f x) * liftMat (curve A) r x := by
  simp only [slots, lift_deriv A hA, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [exchange j (fun x t =>
    C (A (x j) t) * C (f (Function.update x j t)) * liftMat (curve A) r x)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  rw [Function.update_self, Function.update_idem, Function.update_eq_self]
  ring

private theorem contract_left (A : Mat K) (hA : A * A = 0) (F : Ten K a b)
    (r : Word a) (g : Word b → Polynomial K) :
    (∑ x, ∑ y, C (F x y) * derivative (liftMat (curve A) r x) * g y) =
    ∑ x, ∑ y, C (slots A (fun w => F w y) x) * liftMat (curve A) r x * g y := by
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  rw [← Finset.sum_mul, ← Finset.sum_mul, contract A hA (fun x => F x y)]

private theorem contract_right (B : Mat K) (hB : B * B = 0) (F : Ten K a b)
    (s : Word b) (g : Word a → Polynomial K) :
    (∑ x, ∑ y, C (F x y) * g x * derivative (liftMat (curve B) s y)) =
    ∑ x, ∑ y, C (slots B (F x) y) * g x * liftMat (curve B) s y := by
  refine Finset.sum_congr rfl ?_
  intro x _
  simp_rw [mul_right_comm _ (g x)]
  rw [← Finset.sum_mul, ← Finset.sum_mul, contract B hB (F x)]

private theorem act_deriv (A B : Mat K) (hA : A * A = 0) (hB : B * B = 0)
    (F : Ten K a b) (hF : ∀ x y, slots A (fun w => F w y) x + slots B (F x) y = 0)
    (r : Word a) (s : Word b) :
    derivative (act (curve A) (curve B) (fun x y => C (F x y)) r s) = 0 := by
  simp only [act, map_sum, derivative_mul, derivative_C, zero_mul, zero_add,
    Finset.sum_add_distrib]
  rw [contract_left A hA F r (liftMat (curve B) s),
    contract_right B hB F s (liftMat (curve A) r), ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro y _
  rw [← add_mul, ← add_mul, ← map_add, hF, map_zero, zero_mul, zero_mul]

private theorem act_eval (A B : Mat K) (F : Ten K a b)
    (r : Word a) (s : Word b) (t : K) :
    eval t (act (curve A) (curve B) (fun x y => C (F x y)) r s) =
      act (1 + t • A) (1 + t • B) F r s := by
  have h := act_map (evalRingHom t) (curve A) (curve B) (fun x y => C (F x y)) r s
  rw [curve_eval, curve_eval] at h
  have he : (fun x y => evalRingHom t (C (F x y))) = F := by
    funext x y
    exact eval_C
  rw [he] at h
  exact h

private theorem fixed [CharZero K] (A B : Mat K) (hA : A * A = 0) (hB : B * B = 0)
    (F : Ten K a b) (hF : ∀ x y, slots A (fun w => F w y) x + slots B (F x) y = 0)
    (t : K) : act (1 + t • A) (1 + t • B) F = F := by
  funext r s
  have h := eq_C_of_derivative_eq_zero (act_deriv A B hA hB F hF r s)
  calc
    _ = eval t (act (curve A) (curve B) (fun x y => C (F x y)) r s) :=
      (act_eval A B F r s t).symm
    _ = eval 0 (act (curve A) (curve B) (fun x y => C (F x y)) r s) := by
      rw [h, eval_C, eval_C]
    _ = F r s := by simp [act_eval, act_one]

private theorem slots_zero [CharZero K] (A : Mat K) (hA : A * A = 0)
    (c : Cub K) (h : ∀ t : K, push (1 + t • A) c = c) (r : Word 3) :
    slots A c r = 0 := by
  have hp : push (curve A) (fun x => C (c x)) r = C (c r) := by
    apply Polynomial.funext
    intro t
    have he := push_map (evalRingHom t) (curve A) (fun x => C (c x)) r
    have hc : (fun x => evalRingHom t (C (c x))) = c := by
      funext x
      exact eval_C
    rw [curve_eval, hc, h] at he
    rw [eval_C]
    exact he
  have hd := congrArg derivative hp
  simp only [push, map_sum, derivative_mul, derivative_C, zero_mul, zero_add] at hd
  rw [contract A hA c r] at hd
  have hz := congrArg (evalRingHom (0 : K)) hd
  have he (x : K) : evalRingHom (0 : K) (C x) = x := eval_C
  simp only [map_sum, map_mul, map_zero, liftMat_map, he, curve_eval, zero_smul, add_zero,
    liftMat_one] at hz
  simpa [mul_ite] using hz

end TensorStep

open TensorStep in
theorem inv_step {K : Type} [Field K] [CharZero K] {a b : ℕ} {F : Ten K a b}
    (hF : Inv wt F) (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : K) :
    act (1 + t • op K wt i s) (1 - t • (op K wt i s).transpose) F = F := by
  have hA := Geo.op_mul_self K i hs
  have hB : (-(op K wt i s).transpose) * (-(op K wt i s).transpose) = 0 := by
    rw [neg_mul_neg, ← Matrix.transpose_mul, hA, Matrix.transpose_zero]
  rw [sub_eq_add_neg, ← smul_neg]
  apply fixed _ _ hA hB F _ t
  intro x y
  simp only [slots, Matrix.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
  exact (hF i s hs x y) ▸ add_neg_cancel _

open TensorStep in
theorem cubInv_of_step {K : Type} [Field K] [CharZero K] {c : Cub K}
    (h : ∀ (i : J) (s : ℤ), s = 1 ∨ s = -1 → ∀ t : K, push (1 + t • op K wt i s) c = c) :
    CubInv c := by
  intro i s hs x y
  conv_rhs => rw [Fintype.sum_empty]
  exact slots_zero _ (Geo.op_mul_self K i hs) c (h i s hs) x

end MCV
