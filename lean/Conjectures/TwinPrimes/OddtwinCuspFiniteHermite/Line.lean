import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Core

/- We use quietsmile's DSWBlock plane action and regularity lemmas
for the congruence condition in wuyichao71's CGU setting. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm
variable {K R : Type} [Field K] [CommRing R]

private def axis (R : Type) [CommRing R] : Vec R :=
  WithLp.toLp 2 fun z => if IsUnit z.1 ∧ z.2 = 0 then 1 else 0

private theorem axis_eval (x y : R) :
    axis R (x,y) = if IsUnit x ∧ y = 0 then 1 else 0 := rfl

private theorem axis_regular : Regular (axis R) where
  scale := by
    intro u x y
    have h : (u : R) * y = 0 ↔ y = 0 :=
      ⟨fun e => u.isUnit.mul_left_cancel (e.trans (mul_zero _).symm), by rintro rfl; simp⟩
    simp only [axis_eval, IsUnit.mul_iff, u.isUnit, true_and, h]
  vanish := by
    intro x y hn
    exact ite_eq_right (fun h => hn (regular_unit h.1).symm)

def line (π : K[X] →+* R) (U : Arr K[X]) : Vec R := op π U (axis R)

theorem line_regular (π : K[X] →+* R) (U : Arr K[X]) : Regular (line π U) :=
  axis_regular.op π U

variable [Fintype R]

private theorem axis_total : total (axis R) = (copies R : ℂ) := by
  rw [DSWBlock.Plane.total_def, Fintype.sum_prod_type]
  simp only [axis_eval, ite_and]
  simp [copies]

theorem line_total (π : K[X] →+* R) {U : Arr K[X]} (hu : U.det = 1) :
    total (line π U) = (copies R : ℂ) := by
  rw [line, total_op π (by rw [hu, map_one]; exact isUnit_one), axis_total]

private theorem axis_inner (π : K[X] →+* R) (B : Arr K[X]) (hb : IsUnit (π B.det)) :
    ⟪line π B, axis R⟫_ℂ = if π B.c = 0 then (copies R : ℂ) else 0 := by
  have ev : line π B (1,0) = if π B.c = 0 then 1 else 0 := by
    simp only [line, op_eval, mul_one, mul_zero, add_zero, axis_eval]
    by_cases hc : π B.c = 0
    · simp only [Arr.det, map_sub, map_mul, hc, mul_zero, sub_zero, IsUnit.mul_iff] at hb
      simp [hc, hb.1]
    · simp [hc]
  have he : ⟪line π B, axis R⟫_ℂ =
      total (axis R) * starRingEnd ℂ (line π B (1,0)) := by
    rw [PiLp.inner_apply, DSWBlock.Plane.total_def, sum_mul]
    refine sum_congr rfl fun ⟨x,y⟩ _ => ?_
    rw [RCLike.inner_apply]
    by_cases h : IsUnit x ∧ y = 0
    · obtain ⟨hx,rfl⟩ := h
      rw [show line π B (x,0) = line π B (1,0) by
        simpa using (line_regular π B).scale.scaled hx 1 0]
    · simp [axis_eval, h]
  rw [he, axis_total, ev]
  split <;> simp

omit [CommRing R] in
private theorem pull_both (e : R × R ≃ R × R) (F G : Vec R) :
    ⟪pull e F,pull e G⟫_ℂ = ⟪F,G⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Fintype.sum_equiv e _ _ (by intro z; rfl)

private theorem both (π : K[X] →+* R) (T : Arr K[X])
    (ht : IsUnit (π T.det)) (F G : Vec R) :
    ⟪op π T F, op π T G⟫_ℂ = ⟪F,G⟫_ℂ :=
  pull_both ((T.map π).perm (by rwa [Arr.det_map])) F G

private theorem moved_inner (π : K[X] →+* R) {U V M : Arr K[X]}
    (hu : U.det = 1) (hv : V.det = 1) (hm : IsUnit (π M.det)) :
    ⟪op π M (line π U), line π V⟫_ℂ =
    if π (U*M*V.adj).c = 0 then (copies R : ℂ) else 0 := by
  have hc : op π V.adj (line π V) = axis _ := by
    rw [line, ← op_mul, Arr.mul_adj, hv, Arr.scalar_one]
    refine PiLp.ext fun z => ?_
    simp [op, Arr.act_one]
  have ht : IsUnit (π V.adj.det) := by rw [Arr.det_adj, hv, map_one]; exact isUnit_one
  rw [← both π V.adj ht, hc]
  have hl : op π V.adj (op π M (line π U)) = line π (U*M*V.adj) := by
    simp only [line, op_mul]
  rw [hl]
  exact axis_inner π (U*M*V.adj) (by simpa [hu,hv] using hm)

theorem line_inner {Q : K[X]} [Fintype (AdjoinRoot Q)] {U V M : Arr K[X]}
    (hu : U.det = 1) (hv : V.det = 1) (hm : IsCoprime Q M.det) :
    ⟪op (AdjoinRoot.mk Q) M (line (AdjoinRoot.mk Q) U), line (AdjoinRoot.mk Q) V⟫_ℂ =
    if Q ∣ (U*M*V.adj).c then (copies (AdjoinRoot Q) : ℂ) else 0 := by
  simpa only [AdjoinRoot.mk_eq_zero] using
    moved_inner (AdjoinRoot.mk Q) (M := M) hu hv (unit_mk hm)

private def constPrim (R : Type) [CommRing R] : Vec R :=
  WithLp.toLp 2 fun z => if prim z then 1 else 0

omit [Fintype R] in
private theorem const_eval (z : R × R) :
    constPrim R z = if prim z then 1 else 0 := rfl

omit [Fintype R] in
private theorem const_reg : Regular (constPrim R) where
  scale := by
    intro u x y
    simp only [const_eval, prim, prim_scale u.isUnit]
    by_cases h : IsCoprime x y <;> simp [h]
  vanish := by
    intro x y hn
    simp [const_eval, prim, hn]

private theorem const_inner {F : Vec R} (hf : Regular F) :
    ⟪constPrim R,F⟫_ℂ = total F := by
  rw [PiLp.inner_apply, DSWBlock.Plane.total_def]
  refine sum_congr rfl fun ⟨x,y⟩ _ => ?_
  rw [RCLike.inner_apply, const_eval]
  by_cases h : IsCoprime x y
  · simp [prim,h]
  · simp [hf.vanish x y h]

private theorem const_total : total (constPrim R) = (primCount R : ℂ) := by
  rw [DSWBlock.Plane.total_def]
  simp only [const_eval, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, primCount]

private theorem preserve (π : K[X] →+* R) {M : Arr K[X]} (hm : IsUnit (π M.det)) :
    op π M (constPrim R) = constPrim R := by
  have hi : ⟪constPrim R, op π M (constPrim R)⟫_ℂ = ⟪constPrim R, constPrim R⟫_ℂ := by
    rw [const_inner (const_reg.op π M), total_op π hm, const_inner const_reg]
  have hn : ‖constPrim R - op π M (constPrim R)‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hi, op_norm π hm, inner_self_eq_norm_sq]
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm

def projC (R : Type) [CommRing R] [Fintype R] : ℝ := (primCount R : ℝ)⁻¹

theorem centered (π : K[X] →+* R) {F G : Vec R} (hF : Regular F) (hG : Regular G) :
    ∃ f : Vec R, Regular f ∧ total f = 0 ∧ ‖f‖ ≤ ‖F‖ ∧
    ‖(projC R : ℂ) * starRingEnd ℂ (total F) * total G‖ ≤ ‖F‖*‖G‖ ∧
    ∀ M : Arr K[X], IsUnit (π M.det) →
      ⟪op π M F,G⟫_ℂ = ⟪op π M f,G⟫_ℂ + (projC R : ℂ) * starRingEnd ℂ (total F) * total G := by
  let t := (projC R : ℂ) * total F
  let p := t • constPrim R
  let f := F - p
  have hf : Regular f := hF.sub (const_reg.smul t)
  have h0 : total f = 0 := by
    have hn : (primCount R : ℂ) ≠ 0 := by exact_mod_cast (primCount_pos R).ne'
    rw [show f = F - t • constPrim R from rfl, map_sub, map_smul, const_total, smul_eq_mul]
    simp only [t, projC, Complex.ofReal_inv, Complex.ofReal_natCast]
    field_simp
    ring
  have he : p + f = F := add_sub_cancel _ _
  have ho : ⟪p,f⟫_ℂ = 0 := by
    rw [show p = t • constPrim R from rfl, inner_smul_left, const_inner hf, h0, mul_zero]
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p f ho
  rw [he] at hs
  have hp : ‖p‖ ≤ ‖F‖ := by nlinarith [norm_nonneg F, sq_nonneg ‖f‖]
  have hi : ⟪p,G⟫_ℂ = (projC R : ℂ) * starRingEnd ℂ (total F) * total G := by
    rw [show p = t • constPrim R from rfl, inner_smul_left, const_inner hG]
    simp [t]
  refine ⟨f,hf,h0,?_,?_,?_⟩
  · nlinarith [norm_nonneg F, sq_nonneg ‖p‖]
  · rw [← hi]
    exact (norm_inner_le_norm p G).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  · intro M hm
    have hmp : op π M p = p := by
      unfold p
      rw [map_smul, preserve π hm]
    rw [← hi, ← he, map_add, hmp, inner_add_left, add_comm]

end Herm
end
