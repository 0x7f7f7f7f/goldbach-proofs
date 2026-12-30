import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LanglandsBridges.DanusCubicCollinearity : (by
  classical
  exact
    ∀ (k : Type) [Field k] (n : ℕ) (T : Module.End k (Fin n → k)),
      (∀ (x : Fin n → k) (i j : Fin n), x i * T x j = x j * T x i) →
      ∃ c : k, ∀ x, T x = c • x) := by
  classical
  intro k _ n T h
  cases isEmpty_or_nonempty (Fin n) with
  | inl he =>
    exact ⟨0,fun x => funext fun i => (he.false i).elim⟩
  | inr hn =>
    obtain ⟨i⟩ := hn
    let e : Fin n → k := fun j => if i = j then 1 else 0
    have ei : e i = 1 := by simp [e]
    have zero (y : Fin n → k) (hy : y i = 0) : T y i = 0 := by
      by_contra ht
      have hz : y = 0 := by
        funext j
        exact (mul_eq_zero.mp ((h y j i).trans (by rw [hy,zero_mul]))).resolve_right ht
      exact ht (by rw [hz,map_zero];rfl)
    have coeff (x : Fin n → k) : T x i = x i * T e i := by
      have q := zero (x - x i • e) (by simp [ei])
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_zero] at q
      exact q
    refine ⟨T e i,fun x => ?_⟩
    funext j
    have a := h (x + e) i j
    rw [map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.add_apply,ei] at a
    have b := h x i j
    have d := h e i j
    rw [ei] at d
    rw [Pi.smul_apply,smul_eq_mul]
    linear_combination a - b - (1 + x i) * d + e j * (coeff x)
