import Mathlib
import Conjectures.TriangleLogSaving.Ht01.HTStop
import Conjectures.TriangleLogSaving.Ht01.HTReady

open Finset
open scoped Classical

/-! Auxiliary gluing at an aligned power-of-two block. -/
namespace HT01.Lift

/-- Lift the optional vacancy on a short power-of-two block through its common tail. -/
theorem G_block {δ x y p z k : ℕ} (hp : p = 2^k) (hz : z+2 ≤ p)
    (hx : 2*p ∣ x) (hy : 2*p ∣ y) (hs : x &&& y = 0) (hgap : y+2*p ≤ x)
    (hd : δ = 0 ∨ (δ = 4 ∧ 12 ≤ x))
    (main : ∀ a b, PDomain δ a b → a+b < x+p+(y+z) → P δ a b)
    (vac : G δ x y) (pref : G 0 p z) : G δ (x+p) (y+z) := by
  let t := x+y-δ
  have hn : x+p+(y+z)-δ = t+(p+z) := by unfold t; omega
  have hxy : PDomain δ x y := by unfold PDomain; omega
  obtain ⟨hv, hw⟩ := P.word_spec (main x y hxy (by omega)) hs (show t = x+y-δ from rfl)
  have hmain : ∀ a b, PDomain δ a b → a+b-δ < t+(p+z) → P δ a b :=
    fun a b h hlt => main a b h (by omega)
  have hg := ready_block (t := t) (L := p+z) (i := (p : ℤ)) hp hx hy hs hgap hd rfl
    (by omega) (by omega) (by omega) (by omega) hmain vac
  have lz : z < p := by omega
  have hpref : Sol (p+z) p (level (p+z) ((p : ℤ)+1)) ∅ {2^z * onesWord p} := by
    have e := word_power (Nat.zero_le p) hp lz
    simp only [Nat.sub_zero] at e
    simpa only [G, Nat.sub_zero, Nat.cast_zero, sub_zero, pool_complete (Or.inl rfl), e]
      using pref
  have h := hg.glue hv hpref
  rw [hw] at h
  dsimp only [G]
  rw [hn, word_block hp lz hx hy hs, show ((x+p : ℕ) : ℤ)-δ = (x : ℤ)-δ+p by omega]
  simpa only [liftCol, Finset.image_empty, Finset.image_singleton] using h

end HT01.Lift
