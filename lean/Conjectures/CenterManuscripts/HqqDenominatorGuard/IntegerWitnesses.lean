import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace HqqWitness

open MvPolynomial

def IntegerTest : Prop :=
  ∃ m : ℕ, ∃ P : MvPolynomial (Fin (m+1)) ℤ, ∀ q : ℚ,
    (∃ u : Fin m → ℚ, aeval (Fin.cons q u : Fin (m+1) → ℚ) P = 0) ↔
      ∃ z : ℤ, (z : ℚ) = q

theorem eval_cast {α : Type} (z : α → ℤ) (P : MvPolynomial α ℤ) :
    aeval (fun j => (z j : ℚ)) P = (eval z P : ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, Int.cast_add]
  | mul_X p i h => simp only [map_mul, h, aeval_X, eval_X, Int.cast_mul]

/-- One independent block for every integer-valued coordinate. -/
theorem restrict (hZ : IntegerTest) {α I : Type} [Fintype I]
    (F : MvPolynomial (α ⊕ I) ℤ) :
    ∃ B : Type, Finite B ∧ ∃ P : MvPolynomial (α ⊕ B) ℤ, ∀ x : α → ℚ,
      (∃ w : B → ℚ, aeval (Sum.elim x w) P = 0) ↔
      ∃ z : I → ℤ, aeval (Sum.elim x (fun i => (z i : ℚ))) F = 0 := by
  classical
  obtain ⟨m, G, hg⟩ := hZ
  let B := I × Fin (m+1)
  let head : α ⊕ I → α ⊕ B := Sum.map id (fun i => (i,0))
  let block : I → Fin (m+1) → α ⊕ B := fun i j => Sum.inr (i,j)
  let P := (rename head F) ^ 2 + ∑ i : I, (rename (block i) G) ^ 2
  refine ⟨B, inferInstance, P, fun x => ?_⟩
  have key (w : B → ℚ) : aeval (Sum.elim x w) P = 0 ↔
      aeval (Sum.elim x (fun i => w (i,0))) F = 0 ∧
      ∀ i, aeval (fun j => w (i,j)) G = 0 := by
    have eh : (Sum.elim x w) ∘ head = Sum.elim x (fun i => w (i,0)) := by
      funext t
      cases t <;> rfl
    simp only [P, map_add, map_sum, map_pow, aeval_rename, eh]
    rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      sq_eq_zero_iff, Finset.sum_sq_eq_zero_iff]
    simp only [Finset.mem_univ, forall_const]
    rfl
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hF, hG⟩ := (key w).mp hw
    have integers (i : I) : ∃ z : ℤ, (z : ℚ) = w (i,0) := by
      apply (hg _).mp
      let v := fun j : Fin (m+1) => w (i,j)
      refine ⟨Fin.tail v, ?_⟩
      change aeval (Fin.cons (v 0) (Fin.tail v)) G = 0
      rw [Fin.cons_self_tail]
      exact hG i
    choose z hz using integers
    exact ⟨z, by simpa only [hz] using hF⟩
  · rintro ⟨z, hz⟩
    choose u hu using fun i => (hg (z i)).mpr ⟨z i, rfl⟩
    let w : B → ℚ := fun t => (Fin.cons (z t.1 : ℚ) (u t.1) : Fin (m+1) → ℚ) t.2
    exact ⟨w, (key w).mpr ⟨hz, hu⟩⟩

/-- Convert any finite block of witnesses to the first-coordinate convention. -/
theorem first {B : Type} [Finite B] (P : MvPolynomial (Fin 1 ⊕ B) ℤ) :
    ∃ k : ℕ, ∃ Q : MvPolynomial (Fin (k+1)) ℤ, ∀ q : ℚ,
      (∃ w : Fin k → ℚ, aeval (Fin.cons q w : Fin (k+1) → ℚ) Q = 0) ↔
      ∃ w : B → ℚ, aeval (Sum.elim (fun _ => q) w) P = 0 := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  let f : Fin 1 ⊕ B → Fin (k+1) := Sum.elim (fun _ => 0) (fun i => (e i).succ)
  refine ⟨k, rename f P, fun q => ?_⟩
  have he (w : Fin k → ℚ) : (Fin.cons q w : Fin (k+1) → ℚ) ∘ f =
      Sum.elim (fun _ => q) (w ∘ e) := by
    funext i
    cases i <;> simp [f]
  constructor
  · rintro ⟨w, hw⟩
    rw [aeval_rename, he] at hw
    exact ⟨w ∘ e, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨w ∘ e.symm, ?_⟩
    rw [aeval_rename, he, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    exact hw

end HqqWitness
