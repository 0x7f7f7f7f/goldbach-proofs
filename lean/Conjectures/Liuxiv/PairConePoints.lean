import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Reduced


theorem Conjectures.Liuxiv.PairConePoints : (by
  classical
  exact ∀ {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] (x y z : K), (x ^ 2 = y * z ↔ ∃! u : K × K, x = u.1 * u.2 ∧ y = u.1 ^ 2 ∧ z = u.2 ^ 2)) := by
  intro K inst ch alg x y z
  have inj : Function.Injective (fun a : K => a^2) := frobenius_inj K 2
  constructor
  · intro h
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by decide)
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq z (n := 2) (by decide)
    refine ⟨(a,b), ⟨inj (show x ^ 2 = (a * b) ^ 2 by rw [h, mul_pow, ha, hb]), ha.symm, hb.symm⟩, ?_⟩
    intro v hv
    exact Prod.ext (inj (hv.2.1.symm.trans ha.symm)) (inj (hv.2.2.symm.trans hb.symm))
  · rintro ⟨u, ⟨h,hy,hz⟩, _⟩
    rw [h,hy,hz,mul_pow]
