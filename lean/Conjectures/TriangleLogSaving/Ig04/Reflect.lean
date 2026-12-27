import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z35Agree

/- Reflection sends the formal degree variable X to -X before it is
   expanded by tick.  It preserves the absolute action estimates. -/
noncomputable section
namespace Weave
open Shape PowerSeries Finset MeasureTheory
open scoped Classical

def reflect : PS →ₐ[Wave] PS where
  toRingHom := PowerSeries.rescale (-1 : Wave)
  commutes' := by
    intro f
    change PowerSeries.rescale (-1 : Wave) (C f) = C f
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0 <;> simp [coeff_C, hn]

lemma reflect_coeff_pow (P : PS) (j : ℕ) :
    PowerSeries.coeff j (reflect P) = (-1 : Wave)^j * PowerSeries.coeff j P :=
  coeff_rescale P (-1 : Wave) j

lemma reflect_coeff (P : PS) (j : ℕ) :
    PowerSeries.coeff j (reflect P) =
      if Odd j then -PowerSeries.coeff j P else PowerSeries.coeff j P := by
  rw [reflect_coeff_pow]
  by_cases h : Odd j
  · rw [if_pos h,h.neg_one_pow,neg_one_mul]
  · rw [if_neg h,(Nat.not_odd_iff_even.mp h).neg_one_pow,one_mul]

lemma reflect_const (P : PS) : constantCoeff (reflect P) = constantCoeff P := by
  rw [←coeff_zero_eq_constantCoeff,reflect_coeff_pow,pow_zero,one_mul]

lemma reflect_mon (j : ℕ) (f : Wave) :
    reflect (mon j f) = mon j (if Odd j then -f else f) := by
  apply PowerSeries.ext
  intro n
  rw [reflect_coeff,read_mon,read_mon]
  by_cases hn : n = j
  · subst n
    simp
  · simp [hn]

lemma reflect_subst {P : PS} (hz : constantCoeff P = 0) (Q : PS) :
    reflect (Q.subst P) = Q.subst (reflect P) := by
  apply PowerSeries.ext
  intro n
  rw [reflect_coeff_pow,subst_short hz _ (le_refl n),
    subst_short ((reflect_const P).trans hz) _ (le_refl n),Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [←map_pow reflect P d,reflect_coeff_pow]
  exact mul_left_comm ..

lemma reflect_ex {P : PS} (hz : constantCoeff P = 0) :
    reflect (ex P) = ex (reflect P) := reflect_subst hz (PowerSeries.exp Wave)

lemma reflect_lg {P : PS} (hz : constantCoeff P = 0) :
    reflect (lg P) = lg (reflect P) := reflect_subst hz (PowerSeries.log Wave)

lemma reflect_same {M : ℕ} {P Q : PS} (h : Same M P Q) :
    Same M (reflect P) (reflect Q) := by
  intro n hn
  rw [reflect_coeff_pow,reflect_coeff_pow,h n hn]

lemma reflect_strip {l u : ℝ} {P : PS} (h : Strip l u P) :
    Strip l u (reflect P) := by
  intro n
  rw [reflect_coeff]
  split
  · exact (h n).neg
  · exact h n

lemma reflect_norm_act (j : ℕ) (f g ψ : Wave) :
    ‖act ((if Odd j then -f else f) * g) ψ‖ = ‖act (f * g) ψ‖ := by
  by_cases h : Odd j
  · rw [if_pos h,neg_mul]
    simp only [act,Pi.neg_apply,neg_mul,integral_neg,norm_neg]
  · rw [if_neg h]

end Weave
end
