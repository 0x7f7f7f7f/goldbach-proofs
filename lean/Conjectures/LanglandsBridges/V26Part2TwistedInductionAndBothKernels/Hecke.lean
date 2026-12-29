import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.HeckeScale
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.HeckeReps

/-! The dominant Iwahori averages act triangularly in pivot order. -/

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [LocallyCompactSpace k] [Group H]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n}

/-- Each surviving summand acts by the same character times a nonnegative
real factor. The identity representative contributes a strictly positive factor. -/
theorem hecke_calc (s : Scale k q ord π) (hg : model g) (he : Eliminates s g) (hd : HasDiag g) :
    Calc s g := by
  intro d hdom
  obtain ⟨t, ht⟩ := Hecke.has_scale s hd d
  obtain ⟨m, a, hm, ha, ⟨i₀, hi₀⟩, hfix⟩ := Hecke.reps s hg (Hecke.scale_ne s d) ht
  refine ⟨m, fun i => a i*t, hm, ?_⟩
  intro α _ u hu hf
  refine ⟨hfix u hf, ?_⟩
  intro w h hw hh hz
  have hterm (i : Fin m) : ∃ c : ℝ, 0 ≤ c ∧ (i = i₀ → 0 < c) ∧
      u (h*(a i*t)) = (c:ℂ) * spec α w d * u h := by
    by_cases hi : i = i₀
    · subst i
      rw [hi₀, one_mul]
      obtain ⟨c, hc, e⟩ := Hecke.eval_identity s hg hw hh hu ht
      exact ⟨c, hc.le, fun _ => hc, e⟩
    · obtain ⟨c, hc, e⟩ := Hecke.eval_coset s hg he hw hh hu hf hz hdom ht (ha i)
      exact ⟨c, hc, fun h => (hi h).elim, e⟩
  choose c hc using hterm
  have hsum : 0 < ∑ i, c i := Finset.sum_pos' (fun i _ => (hc i).1)
    ⟨i₀, Finset.mem_univ _, (hc i₀).2.1 rfl⟩
  refine ⟨(m:ℝ)⁻¹ * ∑ i, c i, mul_pos (inv_pos.mpr (by exact_mod_cast hm)) hsum, ?_⟩
  simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, rt, fun i => (hc i).2.2,
    ← Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_sum, mul_assoc]

end LiuSplit
