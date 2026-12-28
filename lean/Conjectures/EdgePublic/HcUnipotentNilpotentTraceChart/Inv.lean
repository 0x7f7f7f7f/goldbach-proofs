import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilChart

open MvPolynomial

private theorem evalSubst {K : Type} [Field K] {n : ℕ} (x : Fin n → K)
    (g : Fin n → MvPolynomial (Fin n) K) (p : MvPolynomial (Fin n) K) :
    eval x (bind₁ g p) = eval (fun i => eval x (g i)) p := by
  simpa only [aeval_eq_eval] using aeval_bind₁ x g p

private def approxInv {K : Type} [Field K] {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) K) : ℕ → Fin n → MvPolynomial (Fin n) K
  | 0 => fun _ => 0
  | k + 1 => fun i => X i - (bind₁ (approxInv P k) (P i) - approxInv P k i)

theorem inverse {K:Type} [Field K] {n:ℕ} (P:Fin n → MvPolynomial (Fin n) K)
    (ht:∃ Q:∀ i:Fin n,MvPolynomial (Fin i.val) K,∀ i,
      P i=MvPolynomial.X i+MvPolynomial.rename
        (fun j:Fin i.val => (⟨j.val,lt_trans j.isLt i.isLt⟩:Fin n)) (Q i)) :
    let f := fun x i => MvPolynomial.eval x (P i)
    let face := fun A:Finset (Fin n) => {x:Fin n → K | ∀ i,i∉A → x i=0}
    (∃ Q:Fin n → MvPolynomial (Fin n) K,∀ x:Fin n → K,
     (∀ i,MvPolynomial.eval (f x) (Q i)=x i) ∧ f (fun i => MvPolynomial.eval x (Q i))=x) ∧
    ∀ A : Finset (Fin n), Set.MapsTo f (face A) (face A) → Set.BijOn f (face A) (face A) := by
  intro f face
  obtain ⟨Q, hQ⟩ := ht
  let u := fun (k : ℕ) (x : Fin n → K) (i : Fin n) => eval x (approxInv P k i)
  have step (k : ℕ) (x : Fin n → K) (i : Fin n) :
      u (k+1) x i = x i - (f (u k x) i - u k x i) := by
    simp only [u, f, approxInv, map_sub, eval_X, evalSubst]
  have dep (i : Fin n) (x y : Fin n → K) (h : ∀ j : Fin n, j.val < i.val → x j = y j) :
      f x i - x i = f y i - y i := by
    simp only [f, hQ i, map_add, eval_X, eval_rename, add_sub_cancel_left]
    have he : (x ∘ fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin n)) =
        (y ∘ fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin n)) := by
      funext j
      exact h _ j.isLt
    rw [he]
  have left (x : Fin n → K) (k : ℕ) (i : Fin n) (hi : i.val < k) : u k (f x) i = x i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [step, dep i (u k (f x)) x (fun j hj => ih j (by omega))]
      abel
  have stable (x : Fin n → K) (k : ℕ) (i : Fin n) (hi : i.val < k) :
      u k x i = u (k+1) x i := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      rw [step k x i, step (k+1), dep i (u k x) (u (k+1) x) (fun j hj => ih j (by omega))]
  have right (x : Fin n → K) : f (u n x) = x := by
    funext i
    have h := stable x n i i.isLt
    rw [step] at h
    linear_combination h
  have hl : Function.LeftInverse (u n) f := fun x => funext fun i => left x n i i.isLt
  refine ⟨⟨approxInv P n, fun x => ⟨fun i => left x n i i.isLt, right x⟩⟩, ?_⟩
  intro A hA
  refine Set.BijOn.mk hA hl.injective.injOn ?_
  intro x hx
  have mem (k : ℕ) : u k x ∈ face A := by
    induction k with
    | zero =>
      intro i _
      simp only [u, approxInv, map_zero]
    | succ k ih =>
      intro i hi
      rw [step, hx i hi, hA ih i hi, ih i hi, sub_zero, sub_zero]
  exact ⟨u n x, mem n, right x⟩

end NilChart
