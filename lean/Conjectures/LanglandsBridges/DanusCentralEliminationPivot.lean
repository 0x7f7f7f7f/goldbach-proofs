import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusCentralEliminationPivot : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (p g : k) (l : ℕ)
      (F : Finset (Polynomial k)), p ≠ 0 →
      let clear := fun h : Polynomial k =>
        ∑ i ∈ Finset.range (h.natDegree+1), h.coeff i * p^((h.natDegree-i)*l) * g^i
      ((∃! x : k, x * p^l + g = 0 ∧ ∀ h ∈ F, h.eval x = 0) ↔
        (∀ h ∈ F, clear h = 0))) := by
  classical
  intro k _ _ p g l F hp
  dsimp only
  have two : (2 : k) = 0 := by simpa using (CharP.cast_eq_zero k 2)
  have gg : g + g = 0 := by rw [← two_mul,two,zero_mul]
  have nz := pow_ne_zero l hp
  have test (x : k) (hx : x * p^l + g = 0) (h : Polynomial k) :
      (∑ i ∈ Finset.range (h.natDegree+1), h.coeff i * p^((h.natDegree-i)*l) * g^i) =
      h.eval x * p^(h.natDegree*l) := by
    have e : g = x * p^l := add_right_cancel (gg.trans hx.symm)
    rw [Polynomial.eval_eq_sum_range,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have pw : p^(h.natDegree*l) = p^((h.natDegree-i)*l) * (p^l)^i := by
      rw [← pow_mul,← pow_add,Nat.mul_comm l i,← Nat.add_mul,Nat.sub_add_cancel le]
    rw [e,mul_pow,pw]
    ring
  constructor
  · rintro ⟨x,⟨hx,hf⟩,_⟩ h hh
    rw [test x hx h,hf h hh,zero_mul]
  intro h
  have t : g / p^l * p^l + g = 0 := by rw [div_mul_cancel₀ _ nz,gg]
  refine ⟨g / p^l,⟨t,?_⟩,?_⟩
  · intro f hf
    have a := h f hf
    rw [test _ t f] at a
    exact (mul_eq_zero.mp a).resolve_right (pow_ne_zero _ hp)
  · intro y hy
    exact (eq_div_iff nz).mpr (add_right_cancel (hy.1.trans gg.symm))
