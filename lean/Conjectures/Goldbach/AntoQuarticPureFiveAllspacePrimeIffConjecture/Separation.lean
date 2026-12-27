import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TileSeparation
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
section

/-! Separation of two real places by squares of units. The first coordinate
of a log-lattice vector can approach zero while the second goes to infinity.
A difference of two distant terms of a convergent subsequence of fractional
parts works uniformly, including a rational slope. -/

noncomputable section
open Filter
open scoped Topology

namespace Quartic5.Fejer
open Rank

lemma lattice_near (τ : ℝ) : ∃ a b : ℕ → ℤ,
    Tendsto (fun n => (a n : ℝ)) atTop atTop ∧
    Tendsto (fun n => (a n : ℝ) * τ + (b n : ℝ)) atTop (𝓝 0) := by
  let u (n : ℕ) := Int.fract ((n : ℝ) * τ)
  have hu (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  obtain ⟨x,_,φ,hφ,hx⟩ := isCompact_Icc.tendsto_subseq hu
  let r (n : ℕ) := φ n + n
  let ψ (n : ℕ) := φ (r n)
  let a (n : ℕ) : ℤ := ψ n - (φ n : ℤ)
  let b (n : ℕ) : ℤ := ⌊(φ n : ℝ) * τ⌋ - ⌊(ψ n : ℝ) * τ⌋
  refine ⟨a,b,?_,?_⟩
  · refine tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ)) (fun n => ?_)
      tendsto_natCast_atTop_atTop
    have hp : φ n + n ≤ ψ n := hφ.id_le (r n)
    have hp' : (φ n : ℝ) + n ≤ (ψ n : ℝ) := by exact_mod_cast hp
    simp only [a,Int.cast_sub,Int.cast_natCast]
    linarith
  · have hr : Tendsto r atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n => Nat.le_add_left _ _) tendsto_id
    have hy : Tendsto (fun n => u (ψ n) - u (φ n)) atTop (𝓝 (x-x)) :=
      (hx.comp hr).sub hx
    rw [sub_self] at hy
    refine hy.congr' (Eventually.of_forall fun n => ?_)
    simp only [u,Int.fract,a,b,Int.cast_sub,Int.cast_natCast]
    ring

lemma lattice_up (τ C D : ℝ) (hp : 0 < C - τ * D) :
    ∃ a b : ℕ → ℤ, Tendsto (fun n => (a n : ℝ) * τ + b n) atTop (𝓝 0) ∧
      Tendsto (fun n => (a n : ℝ) * C + (b n : ℝ) * D) atTop atTop := by
  obtain ⟨a,b,ha,hb⟩ := lattice_near τ
  refine ⟨a,b,hb,?_⟩
  have hy := hb.mul_const D
  rw [zero_mul] at hy
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-1)
    (ha.atTop_mul_const hp))
  filter_upwards [hy.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with n hn
  linarith

lemma lattice_axis (A B C D : ℝ) (hB : B ≠ 0) (h : A*D-C*B ≠ 0) :
    ∃ a b : ℕ → ℤ, Tendsto (fun n => (a n : ℝ) * A + (b n : ℝ) * B) atTop (𝓝 0) ∧
      Tendsto (fun n => (a n : ℝ) * C + (b n : ℝ) * D) atTop atTop := by
  have hne : C - A / B * D ≠ 0 := by
    intro h0
    apply h
    field_simp at h0
    linarith
  have first {a b : ℕ → ℤ}
      (ht : Tendsto (fun n => (a n : ℝ) * (A / B) + (b n : ℝ)) atTop (𝓝 0)) :
      Tendsto (fun n => (a n : ℝ) * A + (b n : ℝ) * B) atTop (𝓝 0) := by
    have ht' := ht.mul_const B
    rw [zero_mul] at ht'
    refine ht'.congr' (Eventually.of_forall fun n => ?_)
    field_simp
  rcases hne.lt_or_gt with hl|hl
  · obtain ⟨a,b,ha,hb⟩ := lattice_up (A / B) (-C) (-D) (by linarith)
    refine ⟨fun n => -a n,fun n => -b n,?_,?_⟩
    · have hn := (first ha).neg
      rw [neg_zero] at hn
      refine hn.congr' (Eventually.of_forall fun n => ?_)
      simp only [Int.cast_neg]
      ring
    · refine hb.congr' (Eventually.of_forall fun n => ?_)
      simp only [Int.cast_neg]
      ring
  · obtain ⟨a,b,ha,hb⟩ := lattice_up (A / B) C D hl
    exact ⟨a,b,first ha,hb⟩

variable {t : ℝ}

lemma Root.log_turn1 (h : Root t) : logPlace t turn 1 < 0 := by
  have hs := h.place_sum turn
  rw [Fin.sum_univ_three] at hs
  linarith [h.log_turn0,h.log_turn2]

lemma Root.log_turn_ne (h : Root t) (i : Axis) : logPlace t turn i ≠ 0 := by
  fin_cases i
  · exact h.log_turn0.ne'
  · exact h.log_turn1.ne
  · exact h.log_turn2.ne'

lemma Root.det_ne (h : Root t) (i j : Axis) (hij : i ≠ j) :
    logPlace t grow i * logPlace t turn j - logPlace t grow j * logPlace t turn i ≠ 0 := by
  have hg := h.place_sum grow
  have hu := h.place_sum turn
  rw [Fin.sum_univ_three] at hg hu
  have hg1 : logPlace t grow 1 = -(logPlace t grow 0 + logPlace t grow 2) := by linarith
  have hu1 : logPlace t turn 1 = -(logPlace t turn 0 + logPlace t turn 2) := by linarith
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    norm_num
    first | linarith only [h.det_pos] | simp only [hg1,hu1]; linarith only [h.det_pos]


lemma Root.separate_aux (h : Root t) (i j : Axis) (hij : i ≠ j)
    (hi₀ : mult i = 1) (hj₀ : mult j = 1) :
    ∃ g : ℕ → Expo, Tendsto (fun n => place t (g n) i) atTop (𝓝 1) ∧
      Tendsto (fun n => |place t (g n) j|) atTop atTop := by
  obtain ⟨a,b,ha,hb⟩ := lattice_axis _ _ _ _ (h.log_turn_ne i) (h.det_ne i j hij)
  let x (n : ℕ) := expo (a n) (b n) 0
  have hi : Tendsto (fun n => logPlace t (x n) i) atTop (𝓝 0) := by
    simp only [x,h.log_expo]
    exact ha
  have hj : Tendsto (fun n => logPlace t (x n) j) atTop atTop := by
    simp only [x,h.log_expo]
    exact hb
  refine ⟨fun n => x n * x n,?_,?_⟩
  · have hi' := Real.continuous_exp.continuousAt.tendsto.comp (hi.add hi)
    rw [add_zero,Real.exp_zero] at hi'
    refine hi'.congr' (Eventually.of_forall fun n => ?_)
    change Real.exp (logPlace t (x n) i + logPlace t (x n) i) = place t (x n * x n) i
    rw [← h.log_mul,logPlace_mult,hi₀,Nat.cast_one,one_mul,Real.exp_log (abs_pos.mpr (h.place_ne _ _)),h.place_mul,
      abs_of_nonneg (mul_self_nonneg _)]
  · have hj' := Real.tendsto_exp_atTop.comp (hj.atTop_mul_const (by norm_num : (0 : ℝ) < 2))
    refine hj'.congr' (Eventually.of_forall fun n => ?_)
    change Real.exp (logPlace t (x n) j * 2) = _
    rw [mul_two,← h.log_mul,logPlace_mult,hj₀,Nat.cast_one,one_mul,Real.exp_log (abs_pos.mpr (h.place_ne _ _))]

lemma Root.place_inv (h : Root t) (x : Expo) (i : Axis) :
    place t x⁻¹ i = (place t x i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h.place_mul,inv_mul_cancel,place_one]


lemma Root.separate (h : Root t) (i j : RayAxis) (hij : i ≠ j) :
    ∃ g : ℕ → Expo, Tendsto (fun n => (diag t (g n)).1 i) atTop (𝓝 1) ∧
      Tendsto (fun n => |(diag t (g n)).1 j|) atTop atTop := by
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h.separate_aux 0 1 (by decide) rfl rfl
  · exact h.separate_aux 1 0 (by decide) rfl rfl
  · exact (hij rfl).elim

lemma Root.expands_one (h : Root t) : Expands (diag t turn⁻¹) 1 := by
  refine ⟨?_,?_⟩
  · change 1 < |place t turn⁻¹ 1|
    rw [h.place_inv,abs_inv]
    exact one_lt_inv₀ (abs_pos.mpr (h.place_ne _ _)) |>.mpr
      (abs_lt.mpr ⟨by linarith [h.turn1_bounds.1],h.turn1_bounds.2⟩)
  · rw [cut,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    constructor
    · change |place t turn⁻¹ 0| < 1
      rw [h.place_inv,abs_inv]
      exact inv_lt_one_of_one_lt₀ (h.turn0.trans_le (le_abs_self _))
    · change place t turn⁻¹ 2 < 1
      apply (le_abs_self _).trans_lt
      rw [h.place_inv,abs_inv]
      exact inv_lt_one_of_one_lt₀ h.turn2

lemma Root.expand (h : Root t) (i : RayAxis) : ∃ g, Expands (diag t g) i := by
  fin_cases i
  · exact ⟨_,h.expands⟩
  · exact ⟨_,h.expands_one⟩

end Quartic5.Fejer

end
end

section


/-! A mixed real and complex quotient with dual integer coordinates. -/

noncomputable section
open Filter
open scoped Topology

namespace Quartic5.Rank

abbrev Torus := Coord → AddCircle (1 : ℝ)

def torusOp (r : Coord → Coord → ℤ) (x : Torus) (i : Coord) : AddCircle (1 : ℝ) :=
  ∑ j, r i j • x j

lemma torusOp_cont (r : Coord → Coord → ℤ) : Continuous (torusOp r) :=
  continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
    (continuous_apply j).zsmul (r i j)

lemma torusOp_add (r : Coord → Coord → ℤ) (x y : Torus) :
    torusOp r (x+y) = torusOp r x + torusOp r y := by
  funext i
  simp only [torusOp,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma torusOp_nsmul (r : Coord → Coord → ℤ) (n : ℕ) (x : Torus) :
    torusOp r (n • x) = n • torusOp r x := by
  funext i
  simp only [torusOp,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

def torusProj (C : Space ≃L[ℝ] (Coord → ℝ)) : Space →+ Torus where
  toFun a i := ((C a i : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by funext i; rw [map_zero]; rfl
  map_add' a b := by funext i; rw [map_add]; rfl

lemma torusProj_quotient (C : Space ≃L[ℝ] (Coord → ℝ)) : IsOpenQuotientMap (torusProj C) := by
  let f := fun (_ : Coord) (x : ℝ) => (x : AddCircle (1 : ℝ))
  have hf : ∀ i, IsOpenQuotientMap (f i) := fun _ =>
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap hf).comp C.toHomeomorph.isOpenQuotientMap

lemma torusProj_gap (C : Space ≃L[ℝ] (Coord → ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Space, torusProj C a = 0 → ‖a‖ < δ → a = 0 := by
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff.mp (C.continuous.continuousAt (x := 0)))
    1 zero_lt_one
  refine ⟨δ,hδ,fun a ha h => C.injective ?_⟩
  have hca := hd (x := a) (by rwa [dist_zero_right])
  rw [map_zero,dist_zero_right] at hca
  rw [map_zero]
  funext i
  have hi : ((C a i : ℝ) : AddCircle (1 : ℝ)) = 0 := congrFun ha i
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hi
  rw [zsmul_eq_mul,mul_one] at hn
  have hni := (norm_le_pi_norm (C a) i).trans_lt hca
  rw [← hn,Real.norm_eq_abs] at hni
  have hni' : |n| < 1 := by exact_mod_cast hni
  rw [abs_lt] at hni'
  have hn0 : n = 0 := by omega
  rw [← hn,hn0,Int.cast_zero]
  rfl

structure Frame (G : Type) [CommGroup G] where
  C : Space ≃L[ℝ] (Coord → ℝ)
  row : G → Coord → Coord → ℤ
  α : G → Space
  α_one : α 1 = 1
  α_mul : ∀ g h, α (g*h) = α g * α h
  commute : ∀ g a i, C (α g * a) i = ∑ j, (row g i j : ℝ) * C a j
  expand : ∀ i, ∃ g, Expands (α g) i
  separate : ∀ i j, i ≠ j → ∃ g : ℕ → G,
    Tendsto (fun n => (α (g n)).1 i) atTop (𝓝 1) ∧
    Tendsto (fun n => |(α (g n)).1 j|) atTop atTop

namespace Frame
variable {G : Type} [CommGroup G] (F : Frame G)

lemma equiv (g : G) (a : Space) :
    torusProj F.C (F.α g * a) = torusOp (F.row g) (torusProj F.C a) := by
  funext i
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change q (F.C (F.α g * a) i) = ∑ j, F.row g i j • q (F.C a j)
  simp only [F.commute,map_sum,← zsmul_eq_mul,map_zsmul]

lemma op_one (x : Torus) : torusOp (F.row 1) x = x := by
  obtain ⟨a,rfl⟩ := (torusProj_quotient F.C).surjective x
  rw [← F.equiv,show F.α 1 = 1 from F.α_one,one_mul]

lemma op_mul (g h : G) (x : Torus) :
    torusOp (F.row (g*h)) x = torusOp (F.row g) (torusOp (F.row h) x) := by
  obtain ⟨a,rfl⟩ := (torusProj_quotient F.C).surjective x
  rw [← F.equiv,← F.equiv,← F.equiv,show F.α (g*h) = F.α g * F.α h from F.α_mul g h,
    mul_assoc]

def homeo (g : G) : Torus ≃ₜ Torus where
  toFun := torusOp (F.row g)
  invFun := torusOp (F.row g⁻¹)
  left_inv x := by rw [← F.op_mul,inv_mul_cancel,F.op_one]
  right_inv x := by rw [← F.op_mul,mul_inv_cancel,F.op_one]
  continuous_toFun := torusOp_cont _
  continuous_invFun := torusOp_cont _

def model : Model G Torus where
  op := F.homeo
  op_one := F.op_one
  op_mul := F.op_mul
  α := F.α
  diag_one := F.α_one
  diag_mul := F.α_mul
  π := torusProj F.C
  cont := (torusProj_quotient F.C).continuous
  isOpen := (torusProj_quotient F.C).isOpenMap
  onto := (torusProj_quotient F.C).surjective
  gap := (torusProj_gap F.C).choose
  gap_pos := (torusProj_gap F.C).choose_spec.1
  isolated := (torusProj_gap F.C).choose_spec.2
  equiv := F.equiv
  expand := F.expand
  separate := F.separate

lemma model_op (g : G) (x : Torus) (i : Coord) :
    F.model.op g x i = ∑ j, F.row g i j • x j := rfl

lemma model_proj (a : Space) (i : Coord) :
    F.model.π a i = ((F.C a i : ℝ) : AddCircle (1 : ℝ)) := rfl

end Frame
end Quartic5.Rank

end
end

section

/-! Positive Fourier convention on the dual of the order. -/

noncomputable section
open MeasureTheory
open scoped ComplexConjugate

namespace Quartic5.Fejer
open Rank

def entries (v : Quad) : Coord → ℤ := ![v.1,v.2.1,v.2.2.1,v.2.2.2]

lemma entries_add (v w : Quad) (i : Coord) : entries (v+w) i = entries v i + entries w i := by
  fin_cases i <;> rfl

lemma entries_zero (i : Coord) : entries 0 i = 0 := by
  fin_cases i <;> rfl

def pairing (x : Torus) : Quad →+ AddCircle (1 : ℝ) where
  toFun v := ∑ i, entries v i • x i
  map_zero' := by simp [entries_zero]
  map_add' v w := by simp only [entries_add,add_smul,Finset.sum_add_distrib]

lemma pairing_apply (x : Torus) (v : Quad) :
    pairing x v = ∑ i, entries v i • x i := rfl

lemma pairing_coord (x : Torus) (v : Quad) :
    pairing x v = v.1 • x 0 + v.2.1 • x 1 + v.2.2.1 • x 2 + v.2.2.2 • x 3 := by
  rw [pairing_apply,Fin.sum_univ_four]
  rfl

lemma pairing_add (x y : Torus) (v : Quad) : pairing (x+y) v = pairing x v + pairing y v := by
  simp only [pairing_apply,Pi.add_apply,smul_add,Finset.sum_add_distrib]

lemma pairing_nsmul (n : ℕ) (x : Torus) (v : Quad) : pairing (n • x) v = pairing x (n • v) := by
  rw [map_nsmul]
  simp only [pairing_apply,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

lemma continuous_pairing (v : Quad) : Continuous (fun x => pairing x v) :=
  continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).zsmul (entries v i)

def chi (x : Torus) : AddChar Quad ℂ where
  toFun v := (AddCircle.toCircle (pairing x v) : ℂ)
  map_zero_eq_one' := by rw [map_zero,AddCircle.toCircle_zero,Circle.coe_one]
  map_add_eq_mul' v w := by rw [map_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma chi_apply (x : Torus) (v : Quad) :
    chi x v = (AddCircle.toCircle (pairing x v) : ℂ) := rfl

lemma chi_norm (x : Torus) (v : Quad) : ‖chi x v‖ = 1 := Circle.norm_coe _

lemma chi_add (x y : Torus) (v : Quad) : chi (x+y) v = chi x v * chi y v := by
  simp only [chi_apply,pairing_add,AddCircle.toCircle_add,Circle.coe_mul]

lemma chi_nsmul (n : ℕ) (x : Torus) (v : Quad) : chi (n • x) v = chi x (n • v) := by
  rw [chi_apply,pairing_nsmul,chi_apply]

lemma chi_sub (x : Torus) (v w : Quad) : chi x (v-w) = chi x v * conj (chi x w) := by
  rw [sub_eq_add_neg,AddChar.map_add_eq_mul]
  simp only [chi_apply,map_neg,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]

lemma continuous_chi (v : Quad) : Continuous (fun x => chi x v) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_pairing v))

lemma chi_lift_sub (a b : ℝ) :
    ‖(AddCircle.toCircle (a : AddCircle (1 : ℝ)) : ℂ) -
      (AddCircle.toCircle (b : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 2*Real.pi*‖a-b‖ := by
  rw [AddCircle.toCircle_apply_mk,AddCircle.toCircle_apply_mk,div_one]
  have he : Circle.exp (2*Real.pi*a) =
      Circle.exp (2*Real.pi*(a-b)) * Circle.exp (2*Real.pi*b) := by
    rw [← Circle.exp_add]
    congr 1
    ring
  rw [he,Circle.coe_mul,← sub_one_mul,norm_mul,Circle.norm_coe,mul_one,Circle.coe_exp,
    mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity)]

end Quartic5.Fejer

end
end

section

/-! Dual torus for the quartic order, using its real and complex embeddings. -/

noncomputable section
open MeasureTheory

namespace Quartic5.Fejer
open Rank

lemma entries_expand (v : Quad) : ∑ j, entries v j • axisVec j = v := by
  rcases v with ⟨a,b,c,d⟩
  rw [Fin.sum_univ_four]
  change a • ((1,0,0,0) : Quad) + b • ((0,1,0,0) : Quad) + c • ((0,0,1,0) : Quad) + d • ((0,0,0,1) : Quad) = _
  ext <;> simp


def tracePair (t : ℝ) (a : Space) : Quad →+ ℝ where
  toFun v := ev t v * a.1 0 + ev (-t) v * a.1 1 + (complexPlace t v * a.2).re
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [map_add,add_mul,Complex.add_re]
    ring

lemma tracePair_def (t : ℝ) (a : Space) (v : Quad) :
    tracePair t a v = ev t v * a.1 0 + ev (-t) v * a.1 1 + (complexPlace t v * a.2).re := rfl

def traceMap (t : ℝ) : Space →ₗ[ℝ] (Coord → ℝ) where
  toFun a j := tracePair t a (axisVec j)
  map_add' := by
    intro x y
    funext j
    simp only [tracePair_def,Prod.fst_add,Prod.snd_add, Pi.add_apply,mul_add, Complex.add_re]
    ring
  map_smul' := by
    intro c x
    funext j
    simp only [tracePair_def,Prod.smul_fst,Prod.smul_snd, Pi.smul_apply,RingHom.id_apply,
      mul_smul_comm, Complex.smul_re, smul_eq_mul]
    ring

variable {t : ℝ}

lemma traceMap_apply (t : ℝ) (a : Space) (j : Coord) : traceMap t a j =
    tracePair t a (axisVec j) := rfl

lemma Root.traceMap_inj (h : Root t) : Function.Injective (traceMap t) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  have e (j : Coord) : tracePair t a (axisVec j) = 0 := congrFun ha j
  have h0 : a.1 0 + a.1 1 + a.2.re = 0 := by
    simpa [tracePair_def,axisVec,ev,evalQ_def,Complex.mul_re,complexPlace_re,complexPlace_im] using e 0
  have ht : 0 < t := zero_lt_one.trans h.lo
  have h1 : a.1 0 - a.1 1 - a.2.im = 0 := by
    apply mul_left_cancel₀ ht.ne'
    rw [mul_zero]
    have hh := e 1
    simp [tracePair_def,axisVec,ev,evalQ_def,Complex.mul_re,complexPlace_re,complexPlace_im] at hh
    linarith
  have h2 : a.1 0 + a.1 1 - a.2.re = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht.ne')
    rw [mul_zero]
    have hh := e 2
    simp [tracePair_def,axisVec,ev,evalQ_def,Complex.mul_re,complexPlace_re,complexPlace_im] at hh
    linear_combination 2*hh-h0
  have h3 : a.1 0 - a.1 1 + a.2.im = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 ht.ne')
    rw [mul_zero]
    have hh := e 3
    simp [tracePair_def,axisVec,ev,evalQ_def,Complex.mul_re,complexPlace_re,complexPlace_im] at hh
    linear_combination 2*hh-t*h1
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num <;> linarith
  · apply Complex.ext <;> simp <;> linarith

def Root.traceEquiv (h : Root t) : Space ≃L[ℝ] (Coord → ℝ) :=
  (LinearEquiv.ofBijective (traceMap t) ⟨h.traceMap_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Space,Coord,RayAxis,Module.finrank_prod])).mp h.traceMap_inj⟩).toContinuousLinearEquiv

lemma Root.trace_mul (h : Root t) (a : Space) (g : Expo) (v : Quad) :
    tracePair t (diag t g * a) v = tracePair t a (act g v) := by
  have hn : (-t)^4=5 := by rw [Even.neg_pow (show Even 4 from ⟨2,rfl⟩),h.quart]
  simp only [tracePair_def, diag, mixed, Prod.fst_mul,Prod.snd_mul, Pi.mul_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one, act_apply,ev_mul h.quart,ev_mul hn,complexPlace_mul h.quart]
  rw [mul_left_comm (complexPlace t v),← mul_assoc (complexPlace t (unitVec g))]
  ring

def dualRow (g : Expo) (i : Coord) : Coord → ℤ := entries (act g (axisVec i))

lemma Root.frame_commute (h : Root t) (g : Expo) (a : Space) (i : Coord) :
    h.traceEquiv (diag t g * a) i = ∑ j, (dualRow g i j : ℝ) * h.traceEquiv a j := by
  change tracePair t (diag t g * a) (axisVec i) =
    ∑ j, (dualRow g i j : ℝ) * tracePair t a (axisVec j)
  rw [h.trace_mul]
  have he := congrArg (tracePair t a) (entries_expand (act g (axisVec i)))
  simp only [map_sum,map_zsmul] at he
  simpa only [zsmul_eq_mul,dualRow] using he.symm

def Root.frame (h : Root t) : Frame Expo where
  C := h.traceEquiv
  row := dualRow
  α := diag t
  α_one := diag_one t
  α_mul := h.diag_mul
  commute := h.frame_commute
  expand := h.expand
  separate := h.separate

lemma Root.frame_α (h : Root t) : h.frame.model.α = diag t := rfl

lemma pairing_axis (x : Torus) (i : Coord) : pairing x (axisVec i) = x i := by
  fin_cases i <;> simp [pairing_coord,axisVec]

lemma Root.op_axis (h : Root t) (g : Expo) (x : Torus) (i : Coord) :
    h.frame.model.op g x i = pairing x (act g (axisVec i)) := rfl

lemma Root.pairing_act (h : Root t) (g : Expo) (x : Torus) (v : Quad) :
    pairing (h.frame.model.op g x) v = pairing x (act g v) := by
  have he := congrArg (pairing x) (congrArg (act g) (entries_expand v))
  rw [pairing_apply (h.frame.model.op g x)]
  simp only [h.op_axis]
  simpa only [map_sum,map_zsmul] using he

lemma Root.chi_act (h : Root t) (g : Expo) (x : Torus) (v : Quad) :
    chi (h.frame.model.op g x) v = chi x (act g v) := by
  rw [chi_apply,h.pairing_act,chi_apply]

lemma Root.op_nsmul (h : Root t) (g : Expo) (n : ℕ) (x : Torus) :
    h.frame.model.op g (n • x) = n • h.frame.model.op g x :=
  torusOp_nsmul _ n x


lemma Root.frame_along (h : Root t) (i : RayAxis) (r : ℝ) (j : Coord) :
    h.frame.C (along i r) j = realPlaces t i.castSucc (axisVec j) * r := by
  change tracePair t (along i r) (axisVec j) = _
  fin_cases i <;> simp [tracePair_def,along,glue,realPlaces,Fin.castSucc]

lemma Root.pairing_along (h : Root t) (i : RayAxis) (r : ℝ) (v : Quad) :
    pairing (h.frame.model.π (along i r)) v =
      ((realPlaces t i.castSucc v * r : ℝ) : AddCircle (1 : ℝ)) := by
  let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  change ∑ j, entries v j • q (h.frame.C (along i r) j) = q (realPlaces t i.castSucc v * r)
  have he := congrArg (realPlaces t i.castSucc) (entries_expand v)
  simp only [map_sum,map_zsmul] at he
  simp only [zsmul_eq_mul] at he
  rw [← he,Finset.sum_mul,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [h.frame_along,mul_assoc,← zsmul_eq_mul,map_zsmul]

lemma Root.chi_half (h : Root t) (i : RayAxis) {v : Quad} (hv : v ≠ 0) :
    ∃ r : ℝ, chi (h.frame.model.π (along i r)) v = -1 := by
  have hn : realPlaces t i.castSucc v ≠ 0 := by
    rw [← map_zero (realPlaces t i.castSucc)]
    exact (h.places_inj i.castSucc).ne hv
  refine ⟨(1/2) / realPlaces t i.castSucc v,?_⟩
  rw [chi_apply,h.pairing_along,mul_div_cancel₀ _ hn,AddCircle.toCircle_apply_mk,div_one]
  rw [show 2*Real.pi*(1/2) = Real.pi by ring,Circle.coe_exp,Complex.exp_pi_mul_I]

lemma Root.chi_lipschitz (h : Root t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : Coord, ∀ a b : Space,
      ‖chi (h.frame.model.π a) (axisVec j) - chi (h.frame.model.π b) (axisVec j)‖ ≤
        K * ‖a-b‖ := by
  let C := h.frame.C.toContinuousLinearMap
  refine ⟨2*Real.pi*‖C‖,by positivity,fun j a b => ?_⟩
  rw [chi_apply,chi_apply,pairing_axis,pairing_axis,Frame.model_proj,Frame.model_proj,mul_assoc]
  apply (chi_lift_sub (C a j) (C b j)).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (norm_le_pi_norm (C a - C b) j).trans (by rw [← map_sub]; exact C.le_opNorm _)

end Quartic5.Fejer

end
end
