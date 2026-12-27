import Mathlib
import Conjectures.Erdos.P89.TrialBound

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SplitGraphs -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

structure FieldAxes (K β : Type) [RCLike K] [Fintype β] where
  map : Coord β ≃ₗ[ℝ] K
  vol : MeasurePreserving map
  up : ∀ x, ‖map x‖ ≤ 2*‖x‖
  lo : ∀ x, ‖x‖ ≤ ‖map x‖
  size : Fintype.card β ≤ 2

namespace FieldAxes

variable (a : FieldAxes K β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def double : Coord (β ⊕ β) ≃ₗ[ℝ] Row K :=
  (LinearEquiv.sumPiEquivProdPi ℝ β β (fun _ => ℝ)).trans (a.map.prodCongr a.map)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_apply (x : Coord (β ⊕ β)) :
    a.double x = (a.map (x ∘ Sum.inl),a.map (x ∘ Sum.inr)) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_vol : MeasurePreserving a.double :=
  (a.vol.prod a.vol).comp (volume_measurePreserving_sumPiEquivProdPi (fun _ : β ⊕ β => ℝ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_up (x : Coord (β ⊕ β)) : ‖a.double x‖ ≤ 2*‖x‖ := by
  have hh (e : β → β ⊕ β) : ‖x ∘ e‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (e i)
  rw [double_apply,Prod.norm_def]
  exact max_le ((a.up _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))
    ((a.up _).trans (mul_le_mul_of_nonneg_left (hh _) (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_lo (x : Coord (β ⊕ β)) : ‖x‖ ≤ ‖a.double x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  rintro (j|j)
  · exact (norm_le_pi_norm (x ∘ Sum.inl) j).trans ((a.lo _).trans (norm_fst_le (a.double x)))
  exact (norm_le_pi_norm (x ∘ Sum.inr) j).trans ((a.lo _).trans (norm_snd_le (a.double x)))

end FieldAxes

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def axisR : FieldAxes ℝ Unit where
  map := LinearEquiv.piUnique ℝ (fun _ => ℝ)
  vol := volume_preserving_piUnique (fun _ : Unit => ℝ)
  up x := (norm_le_pi_norm x default).trans (by linarith [norm_nonneg x])
  lo x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  size := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def splitBool : Bool ≃ Unit ⊕ Unit where
  toFun b := if b then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => true) (fun _ => false)
  left_inv b := by cases b <;> rfl
  right_inv s := by cases s <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def axisPair : Coord Bool ≃ₗ[ℝ] Row ℝ :=
  (LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) splitBool).trans axisR.double

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem axisPair_apply (x : Coord Bool) : axisPair x = (x true,x false) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_vol : MeasurePreserving axisPair :=
  axisR.double_vol.comp (volume_measurePreserving_piCongrLeft (fun _ => ℝ) splitBool)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_norm (x : Coord Bool) : ‖axisPair x‖ = ‖x‖ := by
  rw [axisPair_apply,Prod.norm_def]
  apply le_antisymm (max_le (norm_le_pi_norm x true) (norm_le_pi_norm x false))
  apply (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr
  intro i
  cases i
  · exact le_max_right _ _
  exact le_max_left _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def axisC : FieldAxes ℂ Bool where
  map := axisPair.trans Complex.equivRealProdCLM.symm.toLinearEquiv
  vol := (MeasurePreserving.symm Complex.measurableEquivRealProd
    Complex.volume_preserving_equiv_real_prod).comp pair_vol
  up x := by
    let y := Complex.equivRealProdCLM.symm (axisPair x)
    change ‖y‖ ≤ _
    refine (Complex.norm_le_abs_re_add_abs_im y).trans ?_
    have he : (y.re,y.im) = axisPair x := Complex.equivRealProdCLM.apply_symm_apply _
    rw [← pair_norm,← he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  lo x := by
    let y := Complex.equivRealProdCLM.symm (axisPair x)
    change ‖x‖ ≤ ‖y‖
    have he : (y.re,y.im) = axisPair x := Complex.equivRealProdCLM.apply_symm_apply _
    rw [← pair_norm,← he,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (Complex.abs_re_le_norm y) (Complex.abs_im_le_norm y)
  size := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem axisC_apply (x : Coord Bool) :
    axisC.map x = (x true:ℂ) + (x false:ℂ) * Complex.I :=
  Complex.equivRealProdCLM_symm_apply (x true,x false)

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def trade : Mat K →ₗ[ℝ] Mat K where
  toFun z := ((z.1.1,z.2.2),(z.2.1,z.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trade_self (z : Mat K) : trade (trade z) = z := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trade_vol : MeasurePreserving (trade (K:=K)) := by
  let T := trade (K:=K)
  have he : T ∘ₗ T = LinearMap.id := LinearMap.ext trade_self
  have hd := congrArg LinearMap.det he
  rw [LinearMap.det_comp,LinearMap.det_id] at hd
  have hu : |T.det| = 1 := by
    rcases mul_self_eq_one_iff.mp hd with h|h <;> rw [h] <;> simp
  have hn : T.det ≠ 0 := fun h => by simp [h] at hu
  refine ⟨T.continuous_of_finiteDimensional.measurable,?_⟩
  change volume.map T = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hu]
  simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem trade_norm (z : Mat K) : ‖trade z‖ = ‖z‖ := by
  change ‖((z.1.1,z.2.2),(z.2.1,z.1.2))‖ = ‖z‖
  simp only [Prod.norm_def]
  exact le_antisymm (max_le (max_le (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) (max_le
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))))
    (max_le (max_le (le_max_of_le_left (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))) (max_le
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))))

namespace FieldAxes
variable (a : FieldAxes K β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def swapped : Block (β ⊕ β) ≃ₗ[ℝ] Mat K :=
  (a.double.prodCongr a.double).trans (LinearEquiv.ofInvolutive trade trade_self)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem swapped_apply (z : Block (β ⊕ β)) :
    a.swapped z = (((a.double z.1).1, (a.double z.2).2),
      ((a.double z.2).1,(a.double z.1).2)) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem swapped_norm (z : Block (β ⊕ β)) :
    ‖z‖ ≤ ‖a.swapped z‖ ∧ ‖a.swapped z‖ ≤ 2*‖z‖ := by
  change ‖z‖ ≤ ‖trade (a.double z.1,a.double z.2)‖ ∧
    ‖trade (a.double z.1,a.double z.2)‖ ≤ _
  rw [trade_norm,Prod.norm_def,Prod.norm_def]
  exact ⟨max_le_max (a.double_lo _) (a.double_lo _),
    max_le ((a.double_up _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
      ((a.double_up _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def grid : ChartGrid K (β ⊕ β) where
  axes := a.double
  frame := a.swapped
  avol := a.double_vol
  fvol := trade_vol.comp (a.double_vol.prod a.double_vol)
  aup x := (a.double_up x).trans (by linarith [norm_nonneg x])
  alo x := by
    have h := a.double_lo (a.double.symm x)
    rw [a.double.apply_symm_apply] at h
    linarith [norm_nonneg x]
  fup x := (a.swapped_norm x).2.trans (by linarith [norm_nonneg x])
  flo x := by
    have h := (a.swapped_norm (a.swapped.symm x)).1
    rw [a.swapped.apply_symm_apply] at h
    linarith [norm_nonneg x]
  size := by rw [Fintype.card_sum]; have := a.size; omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem normal_grid (u : K) (z : Block (β ⊕ β)) :
    normal u (a.grid.frame z) =
      ((a.double z.2).1-u*(a.double z.1).1,(a.double z.1).2-u*(a.double z.2).2) := rfl

end FieldAxes

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace FieldAxes
variable (a : FieldAxes K β) {D : Widths} {u : K}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grid_regular (hu : ‖u‖ ≤ D.L) (hl : 1 ≤ exp (D.k/100)*‖u‖) :
    a.grid.Regular D u := by
  have hp : 1 ≤ exp (D.k/100) := one_le_exp_iff.mpr (by linarith [D.kp])
  have h₁ (x : K) : ‖x‖ ≤ exp (D.k/100) * ‖x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) hp
  have h₂ (x : K) : ‖x‖ ≤ exp (D.k/100) * (‖u‖ * ‖x‖) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) hl
  refine ⟨hu,?_⟩
  rintro ⟨x,y⟩ (he|he)
  · change x = 0 at he
    subst x
    rw [a.normal_grid]
    simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,mul_zero,
      sub_zero,zero_sub,norm_neg,norm_mul,max_eq_right (norm_nonneg _)]
    apply (a.double_lo y).trans
    rw [Prod.norm_def]
    exact max_le ((h₁ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le))
      ((h₂ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le))
  change y = 0 at he
  subst y
  rw [a.normal_grid]
  simp only [Prod.norm_def,norm_zero,map_zero,Prod.fst_zero,Prod.snd_zero,mul_zero,
    sub_zero,zero_sub,norm_neg,norm_mul,max_eq_left (norm_nonneg _)]
  apply (a.double_lo x).trans
  rw [Prod.norm_def]
  exact max_le ((h₂ _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le))
    ((h₁ _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (exp_pos _).le))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grid_residual (x y : Coord (β ⊕ β)) (u : K)
    (h : ‖(a.double y).1 - u*(a.double x).1‖ ≤ 1)
    (h' : ‖(a.double x).2 - u*(a.double y).2‖ ≤ 1) :
    ‖normal u (a.grid.frame (x,y))‖ ≤ 1 := by
  rw [a.normal_grid,Prod.norm_def]
  exact max_le h h'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grid_exact {x y : Coord (β ⊕ β)} (hu : u ≠ 0)
    (h : a.double y = (u*(a.double x).1,u⁻¹*(a.double x).2)) :
    normal u (a.grid.frame (x,y)) = 0 := by
  rw [a.normal_grid]
  simp only [h,sub_self,mul_inv_cancel_left₀ hu,Prod.mk_zero_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem grid_approx {x y y' : Coord (β ⊕ β)} (hu : ‖u‖ ≤ D.L)
    (h : normal u (a.grid.frame (x,y')) = 0) (he : ‖y-y'‖ ≤ exp (-4*D.k)) :
    ‖normal u (a.grid.frame (x,y))‖ ≤ 1 := by
  rw [← sub_zero (normal u _),← h,← map_sub,← map_sub]
  have hb : ‖(x,y)-(x,y')‖ ≤ exp (-4*D.k) := by
    rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (exp_pos _).le he
  refine (normal_bound _ _).trans ((mul_le_mul (add_le_add_right hu _)
    (((a.grid).fup _).trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
    (norm_nonneg _) (by unfold Widths.L; positivity)).trans ?_)
  unfold Widths.L
  apply le_trans _ exp_zero.le
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right D.kp.le]
  linarith [D.big]

end FieldAxes

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem stair_slice {o : γ → ℕ} {G : Motion → Prop} {M : Motion → Module.End ℝ (γ × β → ℝ)}
    {B : γ → Motion → β → β → ℂ}
    (h : Large n q C) (hs : Stair o G B M (exp (-level q 140)))
    {g : Motion} (hg : G g) (i : γ) (x : γ × β → ℝ)
    (hh : ∀ j, o j < o i → ‖Layers.part x j‖ ≤ exp (level q 30)) :
    ‖Layers.part (M g x) i - matrix (B i g) (Layers.part x i)‖ ≤ exp (-level q 130) := by
  let y : γ × β → ℝ := fun p => if o p.1 < o i then x p else 0
  have hy : ‖y‖ ≤ exp (level q 30) := by
    apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
    rintro ⟨j,k⟩
    by_cases hji : o j < o i
    · exact (show y (j,k) = Layers.part x j k by simp [y,Layers.part,hji]) ▸
        ((norm_le_pi_norm (Layers.part x j) k).trans (hh j hji))
    simp [y,hji,(exp_pos _).le]
  have hn : ∀ j, o j < o i → Layers.part (x-y) j = 0 := by
    intro j hj
    ext1 k; simp [y,hj,Layers.part]
  have he := hs.lower g hg i (x-y) hn
  have hi : Layers.part y i = 0 := by ext1 k; simp [Layers.part,y]
  have hm : ∀ u v : γ × β → ℝ, Layers.part (u-v) i = Layers.part u i - Layers.part v i := fun _ _ => rfl
  rw [map_sub,hm,hm,hi,sub_zero] at he
  have hc := hs.close g hg i y
  rw [hi,map_zero,sub_zero] at hc
  rw [← he,sub_sub_cancel]
  refine hc.trans ((mul_le_mul_of_nonneg_left hy (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith [h.step (show (130:ℝ)+1 ≤ 140 by norm_num),
    h.level_mono (show (30:ℝ) ≤ 130 by norm_num),level_pos q 130]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem blocks_first (b d : β → β → ℂ) (x : Coord (β ⊕ β)) :
    matrix (blocks b d) x ∘ Sum.inl = matrix b (x ∘ Sum.inl) := by
  ext1 i
  simp [matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem blocks_second (b d : β → β → ℂ) (x : Coord (β ⊕ β)) :
    matrix (blocks b d) x ∘ Sum.inr = matrix d (x ∘ Sum.inr) := by
  ext1 i
  simp [matrix_apply,readings_apply,Fintype.sum_sum_type,blocks]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_blocks (a : FieldAxes K β) (b d : β → β → ℂ) (x : Coord (β ⊕ β)) :
    a.double (matrix (blocks b d) x) =
      (a.map (matrix b (x ∘ Sum.inl)),a.map (matrix d (x ∘ Sum.inr))) := by
  rw [a.double_apply,blocks_first,blocks_second]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem plane_apply (c : ℂ) (x : Coord Bool) :
    axisC.map (matrix (plane c) x) = c * axisC.map x := by
  rw [axisC_apply,axisC_apply]
  apply Complex.ext <;>
    simp [matrix_apply,readings_apply,plane,two] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem line_apply (c : ℂ) (x : Coord Unit) :
    axisR.map (matrix (line c) x) = c.re * axisR.map x := by
  change matrix (line c) x () = c.re * x ()
  simp [matrix_apply,readings_apply,line]

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Moderate (q : ℝ) (u : K) :=
  ‖u‖ ≤ exp (level q 10) ∧ 1 ≤ exp (level q 10/100)*‖u‖

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem moderate_ne {u : K} (h : Moderate q u) : u ≠ 0 := by
  rintro rfl
  have := h.2
  simp at this
  norm_num at this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem moderate_grid (a : FieldAxes K β) (h : Large n q C)
    {u : K} (hu : Moderate q u) : a.grid.Regular h.widths u :=
  a.grid_regular hu.1 hu.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem band_upper (h : Large n q C) {c : ℂ} (hb : Band q c) :
    ‖c‖ ≤ exp (level q 10/1000) := by
  apply hb.1.trans
  rw [exp_le_exp]
  linarith [h.first_small,h.step (show (1:ℝ)+1 ≤ 10 by norm_num),level_pos q 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem band_lower (h : Large n q C) {c : ℂ} (hb : Band q c) :
    exp (-(level q 10/1000)) ≤ ‖c‖ := by
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  apply hb.2.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [exp_le_exp]
  linarith [h.first_small,h.step (show (1:ℝ)+1 ≤ 10 by norm_num),level_pos q 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem band_moderate (h : Large n q C) {c : ℂ} (hb : Band q c) : Moderate q c := by
  constructor
  · exact (band_upper h hb).trans (exp_le_exp.mpr (by linarith [level_pos q 10]))
  apply le_trans _ (mul_le_mul_of_nonneg_left (band_lower h hb) (exp_pos _).le)
  rw [← exp_add,one_le_exp_iff]
  linarith [level_pos q 10]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem real_band (h : Large n q C) {c : ℂ} (hb : Band q c)
    (hi : |c.im| ≤ exp (-level q 1000)) : Moderate q c.re := by
  constructor
  · exact (Complex.abs_re_le_norm c).trans (band_moderate h hb).1
  have he : 2*exp (-level q 1000) ≤ exp (-(level q 10/1000)) := by
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (10:ℝ)+1 ≤ 1000 by norm_num),h.tall (show (1:ℝ) ≤ 10 by norm_num)]
  have hn : exp (-(level q 10/1000))/2 ≤ ‖c.re‖ := by
    rw [Real.norm_eq_abs]
    linarith [Complex.norm_le_abs_re_add_abs_im c,band_lower h hb]
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (exp_pos _).le)
  rw [← mul_div_assoc,← exp_add,le_div_iff₀ (by norm_num)]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.tall (show (1:ℝ) ≤ 10 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tiny_stair (h : Large n q C) : exp (-level q 130) ≤ exp (-4*h.widths.k) := by
  change _ ≤ exp (-4*level q 10)
  rw [exp_le_exp]
  linarith [h.step (show (10:ℝ)+1 ≤ 130 by norm_num),level_pos q 10]

variable {o : γ → ℕ} {G : Motion → Prop} {g : Motion} {T : ℝ}
    {c d : γ → Motion → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem real_graph (h : Large n q C)
    {M : Motion → Module.End ℝ (γ × (Unit ⊕ Unit) → ℝ)}
    (hs : Stair o G (fun i g => blocks (line (c i g)) (line (d i g))) M
      (exp (-level q 140))) (hg : G g)
    (hb : ∀ i, Band q (c i g)) (hinv : ∀ i, d i g = (c i g)⁻¹)
    (hr : ∀ i, (c i g).im = 0) :
    GraphChart axisR.grid h.widths o (Equiv.refl _) T (fun i => (c i g).re) (M g) := by
  have hu (i) := real_band h (hb i) (by rw [hr,abs_zero]; exact (exp_pos _).le)
  refine ⟨fun i => moderate_grid _ h (hu i),?_⟩
  intro x _ i hp
  have he := (stair_slice h hs hg i x hp).trans (tiny_stair h)
  apply axisR.grid_approx (D:=h.widths) (hu i).1 _ he
  apply axisR.grid_exact (moderate_ne (hu i))
  have hc : ((c i g).re:ℂ) = c i g := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (hr i))
  have hd : (d i g).re = (c i g).re⁻¹ := by
    rw [hinv,← hc,← Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_re]
  rw [double_blocks,line_apply,line_apply,hd,FieldAxes.double_apply]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem separated_graph (h : Large n q C)
    {M : Motion → Module.End ℝ (γ × (Bool ⊕ Bool) → ℝ)}
    (hs : Stair o G (fun i g => blocks (plane (c i g)) (plane (d i g))) M
      (exp (-level q 140))) (hg : G g)
    (hb : ∀ i, Band q (c i g)) (hinv : ∀ i, d i g = (c i g)⁻¹) :
    GraphChart axisC.grid h.widths o (Equiv.refl _) T (fun i => c i g) (M g) := by
  have hu (i) := band_moderate h (hb i)
  refine ⟨fun i => moderate_grid _ h (hu i),?_⟩
  intro x _ i hp
  have he := (stair_slice h hs hg i x hp).trans (tiny_stair h)
  apply axisC.grid_approx (D:=h.widths) (hu i).1 _ he
  apply axisC.grid_exact (moderate_ne (hu i))
  rw [double_blocks,plane_apply,plane_apply,hinv,FieldAxes.double_apply]
  rfl

end Charts

end Erdos89.Scale

end
end


/- NearGraph -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem real_distance {c : ℂ} :
    ‖c - (c.re:ℂ)‖ = |c.im| := by
  rw [show c - (c.re:ℂ) = c.im * Complex.I by
    exact sub_eq_iff_eq_add'.mpr (Complex.re_add_im c).symm,
    norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inverse_bound {u : K} (h : Moderate q u) : ‖u⁻¹‖ ≤ exp (level q 10/100) := by
  rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (moderate_ne h))]
  exact h.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inverse_distance (h : Large n q C) {c : ℂ} (hb : Band q c)
    (hi : |c.im| ≤ exp (-level q 1000)) :
    ‖c⁻¹ - (↑(c.re⁻¹) : ℂ)‖ ≤ exp (-level q 790) := by
  have hu := real_band h hb hi
  have hc := band_moderate h hb
  rw [Complex.ofReal_inv,inv_sub_inv' (moderate_ne hc)
    (Complex.ofReal_ne_zero.mpr (moderate_ne hu)),norm_mul,norm_mul,norm_sub_rev,
    real_distance,← Complex.ofReal_inv,Complex.norm_real]
  apply le_trans (mul_le_mul (mul_le_mul (inverse_bound hc) hi (abs_nonneg _) (exp_pos _).le)
    (inverse_bound hu) (norm_nonneg _) (by positivity))
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.step (show (790:ℝ)+1 ≤ 1000 by norm_num), level_pos q 790,
    h.level_mono (show (10:ℝ) ≤ 790 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bool_row (B : Bool → Bool → ℂ) (x : Coord Bool) (j : Bool) :
    matrix B x j = (B j j).re * x j + (B j (!j)).re * x (!j) := by
  cases j <;> simp [matrix_apply,readings_apply,add_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem near_component (h : Large n q C) {c : ℂ} {u : ℝ} {B : Bool → Bool → ℂ}
    (hB : Near q c B) (hu : ‖c-(u:ℂ)‖ ≤ exp (-level q 790))
    (j : Bool) (x : Coord Bool)
    (hx : ∀ l, ‖x l‖ ≤ exp (3*level q 450))
    (hp : j = false → ‖x true‖ ≤ exp (level q 30)) :
    ‖matrix B x j - u*x j‖ ≤ exp (-level q 100) := by
  have hd : ‖(B j j).re-u‖ ≤ exp (-level q 780) := by
    have hz := Complex.abs_re_le_norm (B j j-(u:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at hz
    rw [Real.norm_eq_abs]
    apply hz.trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    apply le_trans (add_le_add (hB.diag j) hu)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_right (by linarith [h.level_mono (show (790:ℝ) ≤ 800 by norm_num)])]
    linarith [h.step (show (780:ℝ)+1 ≤ 790 by norm_num),h.tall (show (1:ℝ) ≤ 780 by norm_num)]
  have he : ‖(B j j).re - u‖ * ‖x j‖ ≤ exp (-level q 110) := by
    apply le_trans (mul_le_mul hd (hx _) (norm_nonneg _) (exp_pos _).le)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (450:ℝ)+1 ≤ 780 by norm_num),level_pos q 450,
      h.level_mono (show (110:ℝ) ≤ 450 by norm_num)]
  have hf : ‖(B j (!j)).re‖ * ‖x (!j)‖ ≤ exp (-level q 110) := by
    rw [Real.norm_eq_abs]
    apply le_trans (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg _))
    cases j
    · apply le_trans (mul_le_mul hB.bot (hp rfl) (norm_nonneg _) (exp_pos _).le)
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith [h.step (show (110:ℝ)+1 ≤ 115 by norm_num), level_pos q 110,
        h.level_mono (show (30:ℝ) ≤ 110 by norm_num)]
    apply le_trans (mul_le_mul hB.top (hx false) (norm_nonneg _) (exp_pos _).le)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (450:ℝ)+1 ≤ 800 by norm_num),level_pos q 450,
      h.level_mono (show (110:ℝ) ≤ 450 by norm_num)]
  rw [bool_row,add_sub_right_comm,← sub_mul]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply le_trans (add_le_add he hf)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self]
  linarith [h.step (show (100:ℝ)+1 ≤ 110 by norm_num),h.tall (show (1:ℝ) ≤ 100 by norm_num)]

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def refineOrder (o : γ → ℕ) (i : γ × Bool) := 2*o i.1 + if i.2 then 0 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def refineAxes (γ : Type) :
    ((γ × Bool) × (Unit ⊕ Unit)) ≃ (γ × (Bool ⊕ Bool)) where
  toFun z := (z.1.1, Sum.elim (fun _ => Sum.inl z.1.2) (fun _ => Sum.inr z.1.2) z.2)
  invFun z := Sum.elim (fun j => ((z.1,j), Sum.inl ())) (fun j => ((z.1,j), Sum.inr ())) z.2
  left_inv := by rintro ⟨⟨i,j⟩,_|_⟩ <;> rfl
  right_inv := by rintro ⟨i,_|_⟩ <;> rfl

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem refine_inj {o : γ → ℕ} (ho : Function.Injective o) :
    Function.Injective (refineOrder o) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  simp only [refineOrder] at h
  have he : o x = o y := by split_ifs at h <;> omega
  have hb : a = b := by cases a <;> cases b <;> simp_all
  exact Prod.ext (ho he) hb

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem refine_lt {o : γ → ℕ} {i k : γ} (h : o k < o i) (j l : Bool) :
    refineOrder o (k,l) < refineOrder o (i,j) := by
  simp only [refineOrder]
  split_ifs <;> omega

omit [Fintype γ] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem earlier_row {o : γ → ℕ} {x : γ × (Bool ⊕ Bool) → ℝ} {i : γ} {j : Bool} {w : ℝ}
    (hp : ∀ k, refineOrder o k < refineOrder o (i,j) →
      ‖rowAt (refineAxes γ) x k‖ ≤ exp w)
    (k : γ) (h : o k < o i) : ‖Layers.part x k‖ ≤ exp w := by
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  rintro (l|l)
  · exact (norm_le_pi_norm (rowAt (refineAxes γ) x (k,l)) (Sum.inl ())).trans
      (hp _ (refine_lt h j l))
  exact (norm_le_pi_norm (rowAt (refineAxes γ) x (k,l)) (Sum.inr ())).trans
    (hp _ (refine_lt h j l))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def swapTarget (u : ℝ) (x : Coord (Unit ⊕ Unit)) : Coord (Unit ⊕ Unit) :=
  Sum.elim (fun j => u * x (.inl j)) (fun j => u⁻¹ * x (.inr j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem swapTarget_eq (u : ℝ) (x : Coord (Unit ⊕ Unit)) :
    axisR.double (swapTarget u x) = (u*(axisR.double x).1,u⁻¹*(axisR.double x).2) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tiny_sum (h : Large n q C) {x y z : ℝ}
    (h₁ : ‖x-y‖ ≤ exp (-level q 130)) (h₂ : ‖y-z‖ ≤ exp (-level q 100)) :
    ‖x-z‖ ≤ exp (-4*h.widths.k) := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ y _).trans
  apply le_trans (add_le_add h₁ h₂)
  change _ ≤ exp (-4*level q 10)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right (by linarith [h.level_mono (show (100:ℝ) ≤ 130 by norm_num)])]
  linarith [h.step (show (10:ℝ)+1 ≤ 100 by norm_num),h.tall (show (1:ℝ) ≤ 10 by norm_num)]

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem near_graph {o : γ → ℕ} {G : Motion → Prop} {g : Motion}
    {c d : γ → Motion → ℂ} {B : γ → Motion → Bool ⊕ Bool → Bool ⊕ Bool → ℂ}
    {M : Motion → Module.End ℝ (γ × (Bool ⊕ Bool) → ℝ)}
    (h : Large n q C) (hs : Stair o G B M (exp (-level q 140))) (hg : G g)
    (hb : ∀ i, Band q (c i g)) (hinv : ∀ i, d i g = (c i g)⁻¹)
    (hr : ∀ i, |(c i g).im| ≤ exp (-level q 1000) ∧
      AlmostReal q (c i g) (d i g) (B i g)) :
    GraphChart axisR.grid h.widths (refineOrder o) (refineAxes γ)
      (level q 450) (fun i => (c i.1 g).re) (M g) := by
  have hu (i) := real_band h (hb i) (hr i).1
  refine ⟨fun i => moderate_grid _ h (hu i.1),?_⟩
  rintro x hx ⟨i,j⟩ hp
  let a := Layers.part x i
  let u := (c i g).re
  have hh : ‖Layers.part (M g x) i - matrix (B i g) a‖ ≤ exp (-level q 130) :=
    stair_slice h hs hg i x (earlier_row hp)
  obtain ⟨hi,b,d',h₁,h₂,he⟩ := hr i
  rw [he] at hh
  have hwide (k) : ‖a k‖ ≤ exp (3*level q 450) :=
    (norm_le_pi_norm a k).trans ((Layers.part_norm x i).trans hx)
  have hpast (hj : j = false) :
      ‖rowAt (refineAxes γ) x (i,true)‖ ≤ exp (level q 30) := by
    apply hp
    rw [hj]
    simp [refineOrder]
  have hd : ‖d i g - (↑(u⁻¹) : ℂ)‖ ≤ exp (-level q 790) := by
    rw [hinv]
    exact inverse_distance h (hb i) hi
  have hc : ‖c i g - (u:ℂ)‖ ≤ exp (-level q 790) := by
    rw [show u = _ from rfl,real_distance]
    exact hi.trans (exp_le_exp.mpr (by linarith [h.level_mono (show (790:ℝ) ≤ 1000 by norm_num)]))
  apply axisR.grid_approx (D:=h.widths) (y':=swapTarget u (rowAt (refineAxes γ) x (i,j))) (hu i).1
  · exact axisR.grid_exact (moderate_ne (hu i)) (swapTarget_eq _ _)
  apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
  rintro (⟨⟩|⟨⟩)
  · have ha := (norm_le_pi_norm _ (Sum.inl j)).trans hh
    rw [Pi.sub_apply,show matrix (blocks b d') a (.inl j) =
        matrix b (a ∘ Sum.inl) j from congrFun (blocks_first b d' a) j] at ha
    exact tiny_sum h ha (near_component h h₁ hc j (a ∘ Sum.inl)
      (fun k => hwide _) (fun hj =>
        (norm_le_pi_norm (rowAt (refineAxes γ) x (i,true)) (.inl ())).trans (hpast hj)))
  have ha := (norm_le_pi_norm _ (Sum.inr j)).trans hh
  rw [Pi.sub_apply,show matrix (blocks b d') a (.inr j) =
      matrix d' (a ∘ Sum.inr) j from congrFun (blocks_second b d' a) j] at ha
  exact tiny_sum h ha (near_component h h₂ hd j (a ∘ Sum.inr)
    (fun k => hwide _) (fun hj =>
      (norm_le_pi_norm (rowAt (refineAxes γ) x (i,true)) (.inr ())).trans (hpast hj)))

end Charts

end Erdos89.Scale

end
end


/- CompactGraph -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace Cayley
open Complex (I)
variable {h : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def low (a x : ℂ) := I/2 * (a-x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def high (h : ℝ) (a x : ℂ) := a+x+h*low a x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pair (h : ℝ) : Row ℂ →ₗ[ℝ] Row ℂ where
  toFun z := (high h z.1 z.2,low z.1 z.2)
  map_add' z w := by ext1 <;> simp [high,low] <;> ring
  map_smul' r z := by ext1 <;> simp [high,low,Complex.real_smul] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_preserves (h : ℝ) : MeasurePreserving (pair h) := by
  let u : ℂ := I/2
  have he : ⇑(pair h) = block (E:=ℂ) (1+h*u) (1-h*u) u (-u) := by
    funext z
    change (high h z.1 z.2,low z.1 z.2) = _
    ext1 <;> simp only [block,smul_eq_mul,high,low,u] <;> ring
  rw [he]
  apply blockVolume (n:=dim ℂ) (fun x hx => mul_preserves x hx)
  rw [show (1+h*u)*(-u) - (1-h*u)*u = -I by unfold u; ring,norm_neg,Complex.norm_I]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem solve_left (h : ℝ) (a x : ℂ) :
    a = (high h a x - h * low a x)/2 - I * low a x := by
  rw [high,add_sub_cancel_right,low,← mul_assoc I,show I*(I/2) = -1/2 by
    rw [← mul_div_assoc,Complex.I_mul_I]]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem solve_right (h : ℝ) (a x : ℂ) :
    x = (high h a x - h * low a x)/2 + I * low a x := by
  rw [high,add_sub_cancel_right,low,← mul_assoc I,show I*(I/2) = -1/2 by
    rw [← mul_div_assoc,Complex.I_mul_I]]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def turn (h : ℝ) : Row ℂ ≃ₗ[ℝ] Row ℂ :=
  LinearEquiv.ofInjectiveEndo (pair h) (by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    change (high h a x,low a x) = (high h b y,low b y) at he
    obtain ⟨hu,hv⟩ := Prod.mk.inj he
    exact Prod.ext ((solve_left h a x).trans (by rw [hu,hv,← solve_left]))
      ((solve_right h a x).trans (by rw [hu,hv,← solve_right])))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem low_norm (a x : ℂ) : ‖low a x‖ = 1/2*‖a-x‖ := by
  rw [low,norm_mul,norm_div,Complex.norm_I]
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem turn_up (hh : |h| ≤ 1) (z : Row ℂ) : ‖turn h z‖ ≤ 3*‖z‖ := by
  have h₁ : ‖low z.1 z.2‖ ≤ ‖z‖ := by
    rw [low_norm]
    linarith [norm_sub_le_of_le (norm_fst_le z) (norm_snd_le z)]
  have h₂ : ‖(h:ℂ) * low z.1 z.2‖ ≤ ‖z‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hh h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  change ‖(high h z.1 z.2,low z.1 z.2)‖ ≤ _
  rw [Prod.norm_def,high]
  refine max_le ((norm_add_le _ _).trans ?_) (by linarith [norm_nonneg z])
  linarith [norm_add_le z.1 z.2,norm_fst_le z,norm_snd_le z]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem turn_lo (hh : |h| ≤ 1) (z : Row ℂ) : ‖z‖ ≤ 2*‖turn h z‖ := by
  let r := ‖turn h z‖
  have h₁ : ‖low z.1 z.2‖ ≤ r := norm_snd_le (turn h z)
  have h₂ : ‖high h z.1 z.2‖ ≤ r := norm_fst_le (turn h z)
  have h₃ : ‖(h:ℂ) * low z.1 z.2‖ ≤ r := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul hh h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h₄ : ‖(high h z.1 z.2 - h*low z.1 z.2)/2‖ ≤ r := by
    rw [norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith only [norm_sub_le_of_le h₂ h₃]
  have h₅ : ‖I*low z.1 z.2‖ ≤ r := by rw [norm_mul,Complex.norm_I,one_mul]; exact h₁
  rw [Prod.norm_def,two_mul]
  apply max_le
  · exact (congrArg norm (solve_left h z.1 z.2)).le.trans (norm_sub_le_of_le h₄ h₅)
  exact (congrArg norm (solve_right h z.1 z.2)).le.trans
    ((norm_add_le _ _).trans (add_le_add h₄ h₅))

end Cayley

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace Cayley
open Complex (I)
variable {h : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def toRow : ℂ ≃ₗ[ℝ] Row ℝ := Complex.equivRealProdCLM.toLinearEquiv
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def readPair : Block Bool ≃ₗ[ℝ] Row ℂ := axisC.map.prodCongr axisC.map
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def writePair : Row ℂ ≃ₗ[ℝ] Mat ℝ := toRow.prodCongr toRow
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def frame (h : ℝ) : Block Bool ≃ₗ[ℝ] Mat ℝ := (readPair.trans (turn h)).trans writePair

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem row_up (x : ℂ) : ‖toRow x‖ ≤ ‖x‖ := by
  change ‖(x.re,x.im)‖ ≤ _
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem row_lo (x : ℂ) : ‖x‖ ≤ 2*‖toRow x‖ := by
  change _ ≤ 2*‖(x.re,x.im)‖
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (le_max_left _ _) (le_max_right _ _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem read_up (z : Block Bool) : ‖readPair z‖ ≤ 2*‖z‖ := by
  rw [Prod.norm_def]
  exact max_le ((axisC.up z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le _) (by norm_num)))
    ((axisC.up z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le _) (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem read_lo (z : Block Bool) : ‖z‖ ≤ ‖readPair z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (axisC.lo _) (axisC.lo _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem write_up (z : Row ℂ) : ‖writePair z‖ ≤ ‖z‖ := by
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le_max (row_up _) (row_up _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem write_lo (z : Row ℂ) : ‖z‖ ≤ 2*‖writePair z‖ := by
  rw [Prod.norm_def]
  exact max_le ((row_lo z.1).trans (mul_le_mul_of_nonneg_left
    (norm_fst_le (writePair z)) (by norm_num)))
    ((row_lo z.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le (writePair z)) (by norm_num)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem frame_lo (hh : |h| ≤ 1) (z : Block Bool) : ‖z‖ ≤ 4*‖frame h z‖ := by
  change _ ≤ 4*‖writePair (turn h (readPair z))‖
  linarith only [read_lo z,turn_lo hh (readPair z),write_lo (turn h (readPair z))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def grid (hh : |h| ≤ 1) : ChartGrid ℝ Bool where
  axes := axisPair
  frame := frame h
  avol := pair_vol
  fvol := (Complex.volume_preserving_equiv_real_prod.prod
    Complex.volume_preserving_equiv_real_prod).comp
    ((pair_preserves h).comp (axisC.vol.prod axisC.vol))
  aup x := by rw [pair_norm]; linarith [norm_nonneg x]
  alo x := by
    have he := pair_norm (axisPair.symm x)
    rw [axisPair.apply_symm_apply] at he
    linarith [norm_nonneg x]
  fup x := by
    change ‖writePair (turn h (readPair x))‖ ≤ _
    linarith only [write_up (turn h (readPair x)),turn_up hh (readPair x),
      read_up x,norm_nonneg x]
  flo x := by
    have hu := frame_lo hh ((frame h).symm x)
    rw [LinearEquiv.apply_symm_apply] at hu
    linarith [norm_nonneg x]
  size := by simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem offset_formula (hh : |h| ≤ 1) (t : ℝ) (x y : Coord Bool) :
    normal t ((grid hh).frame (x,y)) =
      toRow (low (axisC.map x) (axisC.map y) -
        t * high h (axisC.map x) (axisC.map y)) := by
  rw [← Complex.real_smul,map_sub,map_smul]
  rfl

end Cayley

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace Cayley
open Complex (I)
variable {h : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def coeff (h t : ℝ) : ℂ := I/2 - t*(1+h*(I/2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coeff_lower (hh : |h| ≤ 1) (t : ℝ) : 1 ≤ 3*‖coeff h t‖ := by
  have hr := Complex.abs_re_le_norm (coeff h t)
  have hi := Complex.abs_im_le_norm (coeff h t)
  simp [coeff] at hr hi
  unfold coeff
  have hx := (abs_mul t h).le.trans (mul_le_mul_of_nonneg_left hh (abs_nonneg _))
  have hb := (le_abs_self _).trans hi
  linarith [le_abs_self (t*h)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coeff_left (h t : ℝ) (a : ℂ) :
    low a 0 - t*high h a 0 = coeff h t * a := by unfold coeff high low; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coeff_right (h t : ℝ) (x : ℂ) :
    low 0 x - t*high h 0 x = conj (coeff h t) * x := by
  simp [coeff,high,low,map_ofNat]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem offset_endpoint (hh : |h| ≤ 1) (t : ℝ) (z : Block Bool) (hz : z.1 = 0 ∨ z.2 = 0) :
    ‖z‖ ≤ 6*‖normal t ((grid hh).frame z)‖ := by
  obtain ⟨x,y⟩ := z
  rw [offset_formula]
  apply (read_lo _).trans
  rw [show (6:ℝ) = 3*2 by norm_num,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_lo _) (by norm_num : (0:ℝ) ≤ 3))
  change ‖(axisC.map x,axisC.map y)‖ ≤ _
  rcases hz with hz|hz
  · change x = 0 at hz
    subst x
    rw [map_zero,coeff_right,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
      norm_mul,RCLike.norm_conj,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (coeff_lower hh t)
  change y = 0 at hz
  subst y
  rw [map_zero,coeff_left,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
    norm_mul,← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (coeff_lower hh t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem regular (hh : |h| ≤ 1) {D : Widths} {t : ℝ} (ht : ‖t‖ ≤ D.L) :
    (grid hh).Regular D t := by
  refine ⟨ht,fun z hz => (offset_endpoint hh t z hz).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [D.high]

end Cayley

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace Cayley
open Complex (I)
variable {h : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def safe (q h : ℝ) (c : ℂ) := exp (-level q 5) ≤ ‖high h 1 c‖
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slope (h : ℝ) (c : ℂ) := (low 1 c / high h 1 c).re

variable {c : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem safe.nz (hs : safe q h c) : high h 1 c ≠ 0 :=
  norm_pos_iff.mp ((exp_pos _).trans_le hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small_rotation (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖c‖ ≤ 2 := by
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (level_pos q 1000).le)
  linarith [(abs_le.mp hc).2]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem safe.slope_bound (hs : safe q h c) (hn : Large n q C)
    (hc : |‖c‖-1| ≤ exp (-level q 1000)) : ‖slope h c‖ ≤ hn.widths.L := by
  rw [slope,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div]
  have h₁ : ‖low 1 c‖ ≤ 2 := by
    rw [low_norm]
    linarith [norm_sub_le (1:ℂ) c,norm_one (α:=ℂ),small_rotation hc]
  apply le_trans (div_le_div₀ (by norm_num) h₁ (exp_pos _) hs)
  change _ ≤ exp (level q 10)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hn.step (show (5:ℝ)+1 ≤ 10 by norm_num),hn.tall (show (1:ℝ) ≤ 5 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem area (h : ℝ) (c : ℂ) :
    (low 1 c).im * (high h 1 c).re - (low 1 c).re * (high h 1 c).im =
      (1-‖c‖^2)/2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [low,high]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem safe.residual_eq (hs : safe q h c) :
    ‖low 1 c - slope h c * high h 1 c‖ = |1-‖c‖^2|/2/‖high h 1 c‖ := by
  have hp := norm_pos_iff.mpr hs.nz
  rw [show low 1 c - slope h c * high h 1 c =
      (low 1 c / high h 1 c - ↑(slope h c)) * high h 1 c by
        rw [sub_mul,div_mul_cancel₀ _ hs.nz],
    norm_mul,slope,real_distance,Complex.div_im,← sub_div,area,Complex.normSq_eq_norm_sq,
    abs_div,abs_div,abs_of_nonneg (sq_nonneg ‖high h 1 c‖),abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem safe.residual (hs : safe q h c) (hn : Large n q C)
    (hc : |‖c‖-1| ≤ exp (-level q 1000)) :
    ‖low 1 c - slope h c * high h 1 c‖ ≤ exp (-level q 900) := by
  have h₁ : |1-‖c‖^2| ≤ exp (-level q 1000)*3 := by
    rw [abs_sub_comm,show ‖c‖^2-1 = (‖c‖-1)*(‖c‖+1) by ring,abs_mul,
      abs_of_pos (by positivity : 0 < ‖c‖+1)]
    exact mul_le_mul hc (by linarith [small_rotation hc]) (by positivity) (exp_pos _).le
  rw [hs.residual_eq]
  apply le_trans (div_le_div₀ (by positivity) (le_trans (half_le_self (abs_nonneg _)) h₁)
    (exp_pos _) hs)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hn.step (show (900:ℝ)+1 ≤ 1000 by norm_num),
    hn.level_mono (show (5:ℝ) ≤ 900 by norm_num),hn.tall (show (1:ℝ) ≤ 900 by norm_num)]

end Cayley

end Charts

end Erdos89.Scale

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology ComplexConjugate

namespace Erdos89.Scale

open Real Pencil Law Motion

variable {P E : Finset ℂ} {q C : ℝ} {n : ℕ}
    {K : Type} [RCLike K] {γ ι β : Type} [Fintype γ] [Fintype ι] [Fintype β]
    {R : Finset Comparison} {A : Finset Motion}

namespace Charts
open Layers

namespace Cayley
open Complex (I)
variable {h : ℝ}

variable {c : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem safe.action (hs : safe q h c) (hn : Large n q C) (hh : |h| ≤ 1)
    (hc : |‖c‖-1| ≤ exp (-level q 1000))
    {x : Coord Bool} (hx : ‖x‖ ≤ exp (3*level q 450)) :
    ‖normal (slope h c) ((grid hh).frame (x,matrix (plane c) x))‖ ≤ 1/2 := by
  rw [offset_formula,plane_apply]
  apply (row_up _).trans
  have he (a : ℂ) : low a (c*a) - slope h c * high h a (c*a) =
      (low 1 c - slope h c * high h 1 c)*a := by unfold high low; ring
  rw [he,norm_mul]
  apply le_trans (mul_le_mul (hs.residual hn hc)
    ((axisC.up x).trans (mul_le_mul_of_nonneg_left hx (by norm_num))) (norm_nonneg _) (exp_pos _).le)
  rw [le_div_iff₀ (by norm_num)]
  apply le_trans _ exp_zero.le
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [hn.step (show (450:ℝ)+1 ≤ 900 by norm_num),hn.tall (show (1:ℝ) ≤ 450 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem safe.shift (hs : safe q h c) (hn : Large n q C) (hh : |h| ≤ 1)
    (hc : |‖c‖-1| ≤ exp (-level q 1000))
    {x y : Coord Bool} (hx : ‖x‖ ≤ exp (3*level q 450))
    (hy : ‖y - matrix (plane c) x‖ ≤ exp (-level q 130)) :
    ‖normal (slope h c) ((grid hh).frame (x,y))‖ ≤ 1 := by
  let z := (x,matrix (plane c) x)
  have hz : ‖z - (x,y)‖ ≤ exp (-level q 130) := by
    rw [norm_sub_rev,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero]
    exact max_le (exp_pos _).le hy
  have hb : ‖slope h c‖ ≤ exp (level q 10) := hs.slope_bound hn hc
  apply (norm_le_insert (normal (slope h c) ((grid hh).frame z)) _).trans
  rw [← map_sub,← map_sub]
  refine (add_le_add (hs.action hn hh hc hx) ((normal_bound _ _).trans
    (mul_le_mul (add_le_add_right hb _) (((grid hh).fup _).trans
      (mul_le_mul_of_nonneg_left hz (by norm_num))) (norm_nonneg _) (by positivity)))).trans ?_
  suffices he : (1 + exp (level q 10)) * (100 * exp (-level q 130)) * 2 ≤ 1 by linarith
  apply le_trans _ exp_zero.le
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_eq_right (level_pos q 10).le]
  linarith [hn.step (show (10:ℝ)+1 ≤ 130 by norm_num),hn.tall (show (1:ℝ) ≤ 10 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compact_graph {o : γ → ℕ} {G : Motion → Prop} {g : Motion}
    {c : γ → Motion → ℂ} {M : Motion → Module.End ℝ (γ × Bool → ℝ)}
    (hn : Large n q C) (hs : Stair o G (fun i g => plane (c i g)) M (exp (-level q 140)))
    (hg : G g) (hh : |h| ≤ 1)
    (hr : ∀ i, |‖c i g‖-1| ≤ exp (-level q 1000))
    (hu : ∀ i, safe q h (c i g)) :
    GraphChart (grid hh) hn.widths o (Equiv.refl _) (level q 450)
      (fun i => slope h (c i g)) (M g) := by
  refine ⟨fun i => regular hh ((hu i).slope_bound hn (hr i)),?_⟩
  intro x hx i hp
  exact (hu i).shift hn hh (hr i) ((Layers.part_norm x i).trans hx) (stair_slice hn hs hg i x hp)

end Cayley

end Charts

end Erdos89.Scale

end
end
