import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Count
import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Bare
import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Recover
import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Wilson


noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

private lemma injlt {x y : ℕ} (hx : x < p) (hy : y < p) (h : x ≠ y) :
    (x : ZMod p) ≠ y := by
  intro he
  apply h
  have := congrArg ZMod.val he
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem solve (ho : Odd p) :
    (∀ b : ℕ, 2 ≤ b → b ≤ p-2 → lifts p (cod b) = 0) ∧
    lifts p (cod (p-1)) = lifts p dom ∧
    (-2 * lifts p dom) ≡ (1 : ℤ) [ZMOD (p : ℤ)] := by
  have hp : 2 < p := lt_of_le_of_ne (Fact.out (p := p.Prime)).two_le
    (by rintro rfl; norm_num at ho)
  have hlast : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hne : (1 : ZMod p) ≠ -1 := by
    rw [← hlast]
    simpa using (injlt (by omega : 1 < p) (by omega : p-1 < p) (by omega))
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have a : amp p = 2 * (p : ℂ) * (lifts p dom : ℂ) := by
    obtain ⟨e,_,he,_,hh⟩ := count ho 1 le_rfl (by omega)
    have hc : (cod (p := p) 1) = dom := by
      funext i
      simp [cod, dom]
    rw [he rfl, hc, Nat.cast_one] at hh
    have u := recover ho bare (1 : ZMod p)
    rw [hh] at u
    simp [hne] at u
    linear_combination -u
  refine ⟨?_,?_,wilson ho _ a⟩
  · intro b hb hb'
    obtain ⟨e,he,_,_,hh⟩ := count ho b (by omega) (by omega)
    have ne : (b : ZMod p) ≠ 1 := by
      simpa using injlt (by omega : b < p) (by omega : 1 < p) (by omega)
    have nm : (b : ZMod p) ≠ -1 := by
      rw [← hlast]
      exact injlt (by omega) (by omega) (by omega)
    have u := recover ho bare (b : ZMod p)
    rw [hh] at u
    simpa [ne,nm,hp0,he] using u
  · obtain ⟨e,_,_,he,hh⟩ := count ho (p-1) (by omega) (by omega)
    have u := recover ho bare ((p-1 : ℕ) : ZMod p)
    rw [hh, he rfl, a] at u
    simp [hlast, hne.symm] at u
    have v : (lifts p (cod (p-1)) : ℂ) = (lifts p dom : ℂ) := by
      apply mul_left_cancel₀ (show (2 : ℂ)*p ≠ 0 by exact mul_ne_zero two_ne_zero hp0)
      linear_combination u
    exact_mod_cast v
