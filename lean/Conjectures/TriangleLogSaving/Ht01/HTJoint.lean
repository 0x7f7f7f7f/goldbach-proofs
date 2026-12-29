import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTStop
import Conjectures.TriangleLogSaving.Ht01.HTMedian
import Conjectures.TriangleLogSaving.Ht01.HTReady

open Finset
open scoped Classical

/-! The joint case of the main induction. -/
namespace HT01.Lift

open Finset
open scoped Classical

/-- The central split at width 2p has no optional donor. -/
private theorem central_block {p : ℕ} (h : 0 < p) :
    Sol (2*p) ((p : ℤ)-1) (level (2*p) ((p : ℤ)-1+1)) ∅ ∅ := by
  have hc := P_central h
  have hn : p &&& p ≠ 0 := by rw [Nat.and_self]; omega
  dsimp only [P] at hc
  rw [pool_complete (Or.inl rfl),ite_eq_right hn] at hc
  rw [two_mul,sub_add_cancel]
  simpa only [Nat.sub_zero,Nat.cast_zero,sub_zero] using hc

/-- The two admissible children have a common power of two. Use the
vacancy of the shorter tail and glue the complete central split. -/
theorem P_joint {δ x y p k : ℕ} (hp : p = 2^k) (hx : 2*p ∣ x)
    (hy : 2*p ∣ y) (hs : x &&& y = 0) (hgap : y+2*p ≤ x)
    (hd : δ = 0 ∨ (δ = 4 ∧ 12 ≤ x))
    (main : ∀ a b, PDomain δ a b → a+b < x+p+(y+p) → P δ a b)
    (vac : G δ x y) : P δ (x+p) (y+p) := by
  let t := x+y-δ
  have ht : t = x+y-δ := rfl
  have hδ : δ ≤ x := by omega
  have hpos : 0 < p := hp.symm ▸ Nat.two_pow_pos k
  have hxy : PDomain δ x y := by unfold PDomain; omega
  have ih : ∀ a b, PDomain δ a b → a+b-δ < t+2*p → P δ a b :=
    fun a b hab hlt => main a b hab (by omega)
  have htSol := main x y hxy (by omega)
  obtain ⟨hv,hw⟩ := P.word_spec htSol hs ht
  have ready := ready_block (L := 2*p) (i := (p : ℤ)-1) hp hx hy hs hgap hd ht
    (by omega) (by omega) (by omega) (by omega) ih vac
  have result := ready.glue hv (central_block hpos)
  rw [hw] at result
  simp only [liftCol,image_empty] at result
  dsimp only [P]
  rw [ite_eq_right (same_high_clash hp hx hy),
    show x+p+(y+p)-δ = t+2*p by omega,
    show ((x+p : ℕ) : ℤ)-δ-1 = (x : ℤ)-δ+((p : ℤ)-1) by omega,
    show ((x+p : ℕ) : ℤ)-δ = (x : ℤ)-δ+((p : ℤ)-1)+1 by omega]
  exact result


end HT01.Lift
