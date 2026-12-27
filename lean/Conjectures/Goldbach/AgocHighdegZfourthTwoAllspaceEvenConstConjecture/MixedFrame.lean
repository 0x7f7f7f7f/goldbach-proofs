import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.PhaseData

/-!
## The real dual

Use the real part of the complex product to pair phases. Using the
squared modulus here would lose the additive action. The normalization
by two on the complex coordinates appears in the inverse chart.
-/

section
noncomputable section
open Qrt2.Rank
namespace Qrt2.Fejer
variable {t : ℝ}

def readOut (t : ℝ) (s : Dyn.Space) : Triple →+ ℝ where
  toFun v := ev t v * s.1 0 + ev (-t) v * s.1 1 + (imPlace t v * s.2).re
  map_zero' := by simp
  map_add' x y := by simp only [map_add,add_mul,Complex.add_re]; ring

lemma readOut_apply (t : ℝ) (s : Dyn.Space) (v : Triple) :
    readOut t s v = ev t v * s.1 0 + ev (-t) v * s.1 1 + (imPlace t v * s.2).re := rfl

def display (t : ℝ) (s : Dyn.Space) (i : Fin 4) := readOut t s (axisVec i)

def reconstruct (t : ℝ) (x : Fin 4 → ℝ) : Dyn.Space :=
  (![(x 0+x 1/t+x 2/t^2+x 3/t^3)/4, (x 0-x 1/t+x 2/t^2-x 3/t^3)/4],
   ⟨(x 0-x 2/t^2)/2,(x 3/t^3-x 1/t)/2⟩)

lemma display_eq (t : ℝ) (s : Dyn.Space) :
    display t s =
      ![s.1 0 + s.1 1 + s.2.re,
        t*(s.1 0 - s.1 1 - s.2.im),
        t^2*(s.1 0 + s.1 1 - s.2.re),
        t^3*(s.1 0 - s.1 1 + s.2.im)] := by
  funext i
  fin_cases i <;> norm_num [display,readOut_apply,axisVec,ev_def,im_def,Complex.mul_re] <;> ring

set_option maxHeartbeats 700000 in
lemma Root.reconstruct_display (h : Root t) (s : Dyn.Space) :
    reconstruct t (display t s) = s := by
  have ht : t ≠ 0 := (zero_lt_one.trans h.lo).ne'
  rw [display_eq]
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num [reconstruct] <;> field_simp <;> ring
  · apply Complex.ext <;> norm_num [reconstruct] <;> field_simp <;> ring

set_option maxHeartbeats 700000 in
lemma Root.display_reconstruct (h : Root t) (x : Fin 4 → ℝ) :
    display t (reconstruct t x) = x := by
  have ht : t ≠ 0 := (zero_lt_one.trans h.lo).ne'
  rw [display_eq]
  funext i
  fin_cases i <;> norm_num [reconstruct] <;> field_simp <;> ring

def Root.chart (h : Root t) : Dyn.Space ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := display t
    invFun := reconstruct t
    left_inv := h.reconstruct_display
    right_inv := h.display_reconstruct
    map_add' := by
      intro a b
      funext i
      simp only [display,Pi.add_apply,readOut_apply,Prod.fst_add,Prod.snd_add,mul_add,Complex.add_re]
      ring
    map_smul' := by
      intro r a
      funext i
      simp [display,readOut_apply,Complex.mul_re]
      ring }

def dualRow (g : Expo) (i : Fin 4) : Fin 4 → ℤ := entries (act g (axisVec i))

lemma Root.shift_readOut (h : Root t) (g : Expo) (a : Dyn.Space) (x : Triple) :
    readOut t (h.phase g * a) x = readOut t a (act g x) := by
  change ev t x * (ev t (unitVec g) * a.1 0) +
      ev (-t) x * (ev (-t) (unitVec g) * a.1 1) +
      (imPlace t x * (imPlace t (unitVec g) * a.2)).re = _
  rw [readOut_apply,act_apply,ev_mul h.cubic,
    ev_mul (t:=-t) ((show (-t)^4 = t^4 by ring).trans h.cubic),im_mul h.cubic]
  rw [← mul_assoc (imPlace t x),mul_comm (imPlace t x) (imPlace t (unitVec g))]
  ring

lemma Root.frame_commute (h : Root t) (g : Expo) (a : Dyn.Space) (i : Fin 4) :
    h.chart (h.phase g * a) i = ∑ j, (dualRow g i j : ℝ) * h.chart a j := by
  change readOut t (h.phase g * a) (axisVec i) =
    ∑ j, (entries (act g (axisVec i)) j : ℝ) * readOut t a (axisVec j)
  rw [h.shift_readOut]
  have e := congrArg (readOut t a) (entries_expand (act g (axisVec i)))
  simp only [map_sum,map_zsmul] at e
  simpa only [zsmul_eq_mul] using e.symm

def Root.frame (h : Root t) : Frame Expo where
  C := h.chart
  row := dualRow
  α := h.phase
  commute := h.frame_commute
  expand := h.phase_drive
  separate := h.phase_sep

lemma Root.frame_α (h : Root t) (g : Expo) (i : Fin 2) :
    h.frame.model.α g i = place t g i.castSucc := rfl


lemma pairing_axis (x : Torus) (i : Fin 4) : pairing x (axisVec i) = x i := by
  fin_cases i <;> simp [pairing_coord,axisVec]

lemma Root.op_axis (h : Root t) (g : Expo) (x : Torus) (i : Fin 4) :
    h.frame.model.op g x i = pairing x (act g (axisVec i)) := rfl

lemma Root.pairing_act (h : Root t) (g : Expo) (x : Torus) (v : Triple) :
    pairing (h.frame.model.op g x) v = pairing x (act g v) := by
  have he := congrArg (pairing x) (congrArg (act g) (entries_expand v))
  rw [pairing_apply (h.frame.model.op g x)]
  simp only [h.op_axis]
  simpa only [map_sum,map_zsmul] using he

lemma Root.chi_act (h : Root t) (g : Expo) (x : Torus) (v : Triple) :
    chi (h.frame.model.op g x) v = chi x (act g v) := by
  rw [chi_apply,h.pairing_act,chi_apply]

lemma Root.op_nsmul (h : Root t) (g : Expo) (n : ℕ) (x : Torus) :
    h.frame.model.op g (n • x) = n • h.frame.model.op g x :=
  torusOp_nsmul _ n x


lemma Root.frame_along (h : Root t) (i : Fin 2) (r : ℝ) (j : Fin 4) :
    h.frame.C (Dyn.along i r) j = realPlaces t i (axisVec j) * r := by
  change readOut t (Dyn.along i r) (axisVec j) = _
  fin_cases i <;> norm_num [readOut_apply,Dyn.along,Dyn.glue,realPlaces]

lemma Root.pairing_along (h : Root t) (i : Fin 2) (r : ℝ) (v : Triple) :
    pairing (h.frame.model.π (Dyn.along i r)) v =
      ((realPlaces t i v * r : ℝ) : AddCircle (1 : ℝ)) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change ∑ j, entries v j • q (h.frame.C (Dyn.along i r) j) = q (realPlaces t i v * r)
  rw [← eval_expand t v i,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h.frame_along,mul_assoc,← zsmul_eq_mul,map_zsmul]

lemma Root.chi_half (h : Root t) (i : Fin 2) {v : Triple} (hv : v ≠ 0) :
    ∃ r : ℝ, chi (h.frame.model.π (Dyn.along i r)) v = -1 := by
  have hn : realPlaces t i v ≠ 0 := by
    rw [← map_zero (realPlaces t i)]
    exact (h.places_inj i).ne hv
  refine ⟨(1/2) / realPlaces t i v,?_⟩
  rw [chi_apply,h.pairing_along,mul_div_cancel₀ _ hn,AddCircle.toCircle_apply_mk,div_one]
  rw [show 2*Real.pi*(1/2) = Real.pi by ring,Circle.coe_exp,Complex.exp_pi_mul_I]

lemma Root.chi_lipschitz (h : Root t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : Fin 4, ∀ a b : Dyn.Space,
      ‖chi (h.frame.model.π a) (axisVec j) - chi (h.frame.model.π b) (axisVec j)‖ ≤
        K * ‖a-b‖ := by
  let C := h.frame.C.toContinuousLinearMap
  refine ⟨2*Real.pi*‖C‖,by positivity,fun j a b => ?_⟩
  rw [chi_apply,chi_apply,pairing_axis,pairing_axis,Frame.model_proj,Frame.model_proj,mul_assoc]
  apply (chi_lift_sub (C a j) (C b j)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_le_pi_norm (C a - C b) j).trans (by rw [← map_sub]; exact C.le_opNorm _)

end Qrt2.Fejer

end
end
