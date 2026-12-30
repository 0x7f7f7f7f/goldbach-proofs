import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusWeightedConeFibres : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2],
      let F := fun p r u : k => (![p^2,p*r,u,r^2] : Fin 4 → k)
      (∀ x : Fin 4 → k, (x 0 * x 3 = x 1 ^ 2 ↔ (∃ p r u, F p r u = x))) ∧
      ∀ p r u a b c : k, ∀ t : kˣ,
        (F a b c = (t : k) • F p r u ↔
          (∃! s : kˣ, s^2 = t ∧ a = s.val*p ∧ b = s.val*r ∧ c = t.val*u))) := by
  classical
  intro k _ _ _
  dsimp only
  let F : k → k → k → Fin 4 → k := fun p r u => ![p^2, p*r, u, r^2]
  have hsq_inj : ∀ {x y : k}, x ^ 2 = y ^ 2 → x = y := by
    intro x y h
    have hsub : (x - y) ^ 2 = 0 := by
      have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
      calc (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y := by ring
        _ = x ^ 2 + y ^ 2 - 0 * x * y := by rw [h2]
        _ = x ^ 2 + y ^ 2 := by ring
        _ = y ^ 2 + y ^ 2 := by rw [h]
        _ = 0 := CharTwo.add_self_eq_zero (y ^ 2)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  have hsq_ex : ∀ a : k, ∃ s : k, s ^ 2 = a := fun a =>
    IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
  constructor
  · intro x
    constructor
    · intro hx
      obtain ⟨p, hp⟩ := hsq_ex (x 0)
      obtain ⟨r, hr⟩ := hsq_ex (x 3)
      have hpr : p * r = x 1 := by
        apply hsq_inj
        calc (p * r) ^ 2 = p ^ 2 * r ^ 2 := by ring
          _ = x 0 * x 3 := by rw [hp, hr]
          _ = x 1 ^ 2 := hx
      refine ⟨p, r, x 2, ?_⟩
      ext i
      fin_cases i
      · exact hp
      · exact hpr
      · rfl
      · exact hr
    · rintro ⟨p, r, u, rfl⟩
      change p ^ 2 * r ^ 2 = (p * r) ^ 2
      ring
  · intro p r u a b c t
    constructor
    · intro hEq
      obtain ⟨s0, hs0⟩ := hsq_ex (t : k)
      have hs0_ne : s0 ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by norm_num : 2 ≠ 0)] at hs0
        exact t.ne_zero hs0.symm
      let s : kˣ := Units.mk0 s0 hs0_ne
      have hs2 : s ^ 2 = t := by
        apply Units.ext
        simpa [s, sq] using hs0
      have h0 : a ^ 2 = (t : k) * p ^ 2 := by
        have e := congr_fun hEq 0
        simpa [F] using e
      have h2 : c = (t : k) * u := by
        have e := congr_fun hEq 2
        simpa [F] using e
      have h3 : b ^ 2 = (t : k) * r ^ 2 := by
        have e := congr_fun hEq 3
        simpa [F] using e
      have ha : a = s.val * p := by
        apply hsq_inj
        calc a ^ 2 = (t : k) * p ^ 2 := h0
          _ = s0 ^ 2 * p ^ 2 := by rw [← hs0]
          _ = (s.val * p) ^ 2 := by simp [s]; ring
      have hb : b = s.val * r := by
        apply hsq_inj
        calc b ^ 2 = (t : k) * r ^ 2 := h3
          _ = s0 ^ 2 * r ^ 2 := by rw [← hs0]
          _ = (s.val * r) ^ 2 := by simp [s]; ring
      refine ⟨s, ⟨hs2, ha, hb, h2⟩, ?_⟩
      rintro s' ⟨hs'2, _, _, _⟩
      apply Units.ext
      apply hsq_inj
      have h1 : (s'.val) ^ 2 = (t : k) := by
        have := congr_arg Units.val hs'2
        simpa [sq] using this
      have h2' : (s.val) ^ 2 = (t : k) := by
        have := congr_arg Units.val hs2
        simpa [sq] using this
      rw [h1, h2']
    · rintro ⟨s, ⟨hs2, ha, hb, hc⟩, _⟩
      have hst : (s.val) ^ 2 = (t : k) := by
        have := congr_arg Units.val hs2
        simpa [sq] using this
      ext i
      fin_cases i
      · change a ^ 2 = (t : k) * p ^ 2
        rw [ha, ← hst]; ring
      · change a * b = (t : k) * (p * r)
        rw [ha, hb, ← hst]; ring
      · exact hc
      · change b ^ 2 = (t : k) * r ^ 2
        rw [hb, ← hst]; ring
