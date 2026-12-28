import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Reg

theorem dim {A C : Type} [Fintype A] [Fintype C] [DecidableEq A]
    (o:C) (dual : A → A) (d : A → ℕ) (N:ℕ) (w : C → ℕ) (χ : A → C → ℂ)
    (T : A → A → A → ℕ) (hn : 0 < N)
    (hdeg : ∀ a, χ a o = d a) (hd : ∀ a c, χ (dual a) c = star (χ a c))
    (ho : ∀ a b, (∑ c, (w c : ℂ) * χ a c * star (χ b c)) =
        if a = b then (N : ℂ) else 0)
    (ht : ∀ a b c, χ a c * χ b c = ∑ u, (T a b u : ℂ) * χ u c) :
    ∀ a u, (∑ h, d h*T a h u) = d a*d u := by
  have coeff (a b u : A) :
      (∑ c, (w c : ℂ) * (χ a c * χ b c) * star (χ u c)) = (T a b u : ℂ) * N := by
    calc
      _ = ∑ c, ∑ h, (T a b h : ℂ) * ((w c : ℂ) * χ h c * star (χ u c)) := by
        refine sum_congr rfl fun c _ => ?_
        rw [ht, mul_sum, sum_mul]
        exact sum_congr rfl fun h _ => by ring
      _ = ∑ h, (T a b h : ℂ) * (if h = u then (N : ℂ) else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun h _ => ?_
        rw [← mul_sum, ho]
      _ = _ := by simp
  have recip (a h u : A) : (T a h u : ℂ) = T (dual a) u h := by
    apply mul_right_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hn.ne')
    rw [← coeff]
    have e := congrArg star (coeff (dual a) u h)
    simp only [star_sum, star_mul, star_natCast, hd, star_star] at e
    rw [mul_comm (T (dual a) u h : ℂ), ← e]
    exact sum_congr rfl fun c _ => by ring
  intro a u
  have key : (∑ h, (d h : ℂ) * T a h u) = (d a : ℂ) * d u := by
    calc
      _ = ∑ h, (T (dual a) u h : ℂ) * χ h o := by
        refine sum_congr rfl fun h _ => ?_
        rw [recip, hdeg, mul_comm]
      _ = _ := by rw [← ht, hd, hdeg, hdeg, star_natCast]
  exact_mod_cast key

end Reg
