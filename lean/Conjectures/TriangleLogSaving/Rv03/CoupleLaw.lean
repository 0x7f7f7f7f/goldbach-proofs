import Conjectures.TriangleLogSaving.Rv03.CoupleUpper

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows Finset
open scoped Classical

def wrap (x : ℝ) : ℝ :=
  (AddCircle.equivIoc (1:ℝ) 0 ((2:ℤ) • (x : AddCircle (1:ℝ)))).val

lemma wrap_mp : MeasurePreserving wrap Osc.unitLaw Osc.unitLaw := by
  have he : Osc.unitLaw = volume.restrict (Set.Ioc (0:ℝ) (0+1)) := by
    rw [Osc.unitLaw,zero_add,restrict_Ioc_eq_restrict_Icc]
  have hm := AddCircle.measurePreserving_mk (1:ℝ) 0
  have ht := Measure.measurePreserving_zsmul (volume : Measure (AddCircle (1:ℝ)))
    (show (2:ℤ) ≠ 0 by decide)
  have hx := AddCircle.measurePreserving_equivIoc (1:ℝ) (a:=0)
  have hv : MeasurePreserving (Subtype.val : Set.Ioc (0:ℝ) (0+1) → ℝ)
      (Measure.comap Subtype.val volume) (volume.restrict (Set.Ioc 0 (0+1))) :=
    ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_Ioc _⟩
  rw [he]
  exact hv.comp (hx.comp (ht.comp hm))

lemma wrap_eq (x : ℝ) : ∃ m : ℤ, 2*x = wrap x + m := by
  have hh : ((wrap x : ℝ) : AddCircle (1:ℝ)) = (2:ℤ) • (x : AddCircle (1:ℝ)) :=
    AddCircle.coe_equivIoc
  have h0 : (((2:ℤ) • x - wrap x : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,AddCircle.coe_zsmul,hh,sub_self]
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨m,hm⟩ := h0
  simp only [zsmul_eq_mul,mul_one,Int.cast_ofNat] at hm
  exact ⟨m,by linarith⟩

def twice {K : ℕ} (p : ℕ) (x : X K) : X K :=
  fun j => if j = ix K (p^2) then wrap (x j) else x j

lemma twice_mp (K p : ℕ) : MeasurePreserving (twice (K:=K) p) (μ K) (μ K) := by
  rw [cube_law]
  let f := fun (j : Fin (K+1)) (x : ℝ) => if j = ix K (p^2) then wrap x else x
  have hf (j : Fin (K+1)) : MeasurePreserving (f j) Osc.unitLaw Osc.unitLaw := by
    by_cases h : j = ix K (p^2)
    · simpa only [f,ite_eq_left h] using wrap_mp
    have he : f j = id := funext fun _ => ite_eq_right h
    rw [he]
    exact MeasurePreserving.id _
  exact measurePreserving_pi (fun _ => Osc.unitLaw) (fun _ => Osc.unitLaw) hf

lemma shift_mean {K : ℕ} {f : X K → ℝ} {T : X K → X K}
    (h : MeasurePreserving T (μ K) (μ K)) (hf : Integrable f (μ K)) :
    (∫ x, f (T x) ∂μ K) = ∫ x, f x ∂μ K := by
  conv_rhs => rw [←h.map_eq,integral_map h.measurable.aemeasurable
    (by rw [h.map_eq];exact hf.aestronglyMeasurable)]

end TriangleRv03
end
