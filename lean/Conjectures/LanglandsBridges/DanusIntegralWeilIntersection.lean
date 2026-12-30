import Mathlib

theorem Conjectures.LanglandsBridges.DanusIntegralWeilIntersection : (by
  classical
  exact
    ∀ (a : ℕ) (x : ∀ n : ℕ, ZMod n) (d : ℤ),
      0 < a →
      (∀ n m : ℕ, 0 < n → ∀ h : n ∣ m, ZMod.castHom h (ZMod n) (x m) = x n) →
      (∀ n : ℕ, 0 < n → (a : ZMod n) * x n = (d : ZMod n)) →
      ∃! e : ℤ, d = (a : ℤ) * e ∧ ∀ n : ℕ, 0 < n → x n = (e : ZMod n)) := by
  intro a x d ha hcomp hx
  have : NeZero a := ⟨ha.ne'⟩
  have hdvd : (a : ℤ) ∣ d := by
    have := hx a ha
    rw [ZMod.natCast_self, zero_mul, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact this
  obtain ⟨e, he⟩ := hdvd
  refine ⟨e, ⟨he, fun n hn => ?_⟩, fun e' ⟨he', _⟩ => ?_⟩
  · have hm : 0 < a * n := Nat.mul_pos ha hn
    have : NeZero (a * n) := ⟨hm.ne'⟩
    have h := hx (a * n) hm
    rw [he] at h
    obtain ⟨y, hy⟩ : ∃ y : ℤ, (y : ZMod (a * n)) = x (a * n) := ⟨(x (a * n)).val, by simp⟩
    rw [← hy] at h
    have h' : (((a : ℤ) * (y - e) : ℤ) : ZMod (a * n)) = 0 := by
      push_cast at h ⊢
      rw [mul_sub, h, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul] at h'
    have h'' : (n : ℤ) ∣ y - e := (mul_dvd_mul_iff_left (by exact_mod_cast ha.ne')).1 h'
    rw [← hcomp n (a * n) hn (dvd_mul_left n a), ← hy, map_intCast]
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact h''
  · exact mul_left_cancel₀ (by exact_mod_cast ha.ne') (he'.symm.trans he)
