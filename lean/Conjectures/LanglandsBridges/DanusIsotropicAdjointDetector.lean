import Mathlib

set_option maxHeartbeats 1250000 in
theorem Conjectures.LanglandsBridges.DanusIsotropicAdjointDetector : (by
  classical
  exact
    ∀ (k U V : Type) [Field k] [CharZero k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V] (a : U →ₗ[k] Module.End k V)
      (B : U →ₗ[k] Module.Dual k U) (x y : U) (z : k) (w : V) (r : k),
      Function.Injective a → LinearIndependent k ![x,y] →
      B x y = 0 → B y x = 0 → B x x = B y y → z ^ 2 = -1 →
      w ≠ 0 → r ≠ 0 → a (x + z • y) w = r • w →
      let u := x + z • y
      u ≠ 0 ∧ B u u = 0 ∧
      ∃ l : Module.Dual k (Module.End k V),
        (∀ v, l (a v) = B u v) ∧ l (a u) = 0 ∧
        ∀ n : ℕ, (n.factorial : k) • ((-a u)^n) ≠ 0) := by
  classical
  intro k U V _ _ _ _ _ _ a B x y z w r ha _ hxy hyx hxx hz hw hr he u
  have hu : a u w = r • w := he
  have hn : u ≠ 0 := by
    intro h
    rw [h,map_zero,LinearMap.zero_apply] at hu
    exact smul_ne_zero hr hw hu.symm
  have hB : B u u = 0 := by
    simp [u,map_add,map_smul,hxy,hyx,hxx]
    linear_combination B y y * hz
  obtain ⟨b,hb⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  have hba (v : U) : b (a v) = v := LinearMap.congr_fun hb v
  refine ⟨hn,hB,(B u).comp b,fun v => by simp [hba],by simp [hba,hB],?_⟩
  intro n
  have hh : ((-a u)^n) w = (-r)^n • w := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_apply_eq_comp,ih,map_smul,LinearMap.neg_apply,hu,pow_succ,mul_smul,neg_smul]
  apply smul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero : (n.factorial:k) ≠ 0)
  intro hh'
  rw [hh',LinearMap.zero_apply] at hh
  exact smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hr)) hw hh.symm
