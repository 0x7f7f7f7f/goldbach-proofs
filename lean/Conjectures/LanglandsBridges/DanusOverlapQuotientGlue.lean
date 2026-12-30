import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Abel

theorem Conjectures.LanglandsBridges.DanusOverlapQuotientGlue : (∀ (R : Type) [CommRing R] (I J : Ideal R) (x y : R),
    x - y ∈ I ⊔ J →
    ∃! z : R ⧸ (I ⊓ J : Ideal R), Ideal.Quotient.factor (show I ⊓ J ≤ I from inf_le_left) z =
      Ideal.Quotient.mk I x ∧ Ideal.Quotient.factor (show I ⊓ J ≤ J from inf_le_right) z =
      Ideal.Quotient.mk J y) := by
  classical
  intro R _ I J x y h
  obtain ⟨i, hi, j, hj, hij⟩ := Submodule.mem_sup.mp h
  have hx : Ideal.Quotient.mk I (x-i) = Ideal.Quotient.mk I x := by
    apply Ideal.Quotient.eq.mpr
    rw [show x-i-x = -i by abel]
    exact I.neg_mem hi
  have hy : Ideal.Quotient.mk J (x-i) = Ideal.Quotient.mk J y := by
    apply Ideal.Quotient.eq.mpr
    rw [show x-i-y = j by
      calc
        x-i-y = x-y-i := by abel
        _ = j := by rw [← hij]; abel]
    exact hj
  refine ⟨Ideal.Quotient.mk (I ⊓ J) (x-i), ⟨?_, ?_⟩, ?_⟩
  · simpa only [Ideal.Quotient.factor_mk] using hx
  · simpa only [Ideal.Quotient.factor_mk] using hy
  · intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    simp only [Ideal.Quotient.factor_mk] at hz
    apply Ideal.Quotient.eq.mpr
    exact ⟨Ideal.Quotient.eq.mp (hz.1.trans hx.symm),
      Ideal.Quotient.eq.mp (hz.2.trans hy.symm)⟩
