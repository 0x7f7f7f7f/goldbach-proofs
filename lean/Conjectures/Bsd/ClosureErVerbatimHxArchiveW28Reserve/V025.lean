import Conjectures.Bsd.ClosureErVerbatimHxArchiveW28Reserve.V024

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Explicit proof terms adapted from cadamcat/tate-shafarevich-finiteness-lean4
   at 7f684fc5d47bc2c0db67b59a84d9485c237994bf. -/
open OAI.NumberTheory.RankCircuits.NSA.Pin21

-- OAI.NumberTheory.RankCircuits.Frames.Packing
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n]


omit [DecidableEq n] in
def cube (a b : ℝ) : Set (n → ℝ) := Set.univ.pi fun _ => Set.Ico a b

section
omit [DecidableEq n]

omit [Fintype n] in
theorem mem_cube {a b : ℝ} {x : n → ℝ} :
    x ∈ cube a b ↔ ∀ i, a ≤ x i ∧ x i < b := by simp [cube, Set.mem_pi]

theorem measurable_cube (a b : ℝ) : MeasurableSet (cube (n := n) a b) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cube (a b : ℝ) :
    volume (cube (n := n) a b) = ENNReal.ofReal (b-a) ^ Fintype.card n := by
  simpa [cube] using (Real.volume_pi_Ico (a := fun _ : n => a) (b := fun _ => b))

omit [Fintype n] in
theorem mem_unit (x : n → ℝ) (z : n → ℤ) :
    x - zv z ∈ cube 0 1 ↔ (fun i => ⌊x i⌋) = z := by
  simp [mem_cube, funext_iff, Int.floor_eq_iff, sub_lt_iff_lt_add', sub_nonneg]

omit [Fintype n] in
theorem pack_unit_cover (x : n → ℝ) : ∃ z, x - zv z ∈ cube 0 1 :=
  ⟨_, (mem_unit ..).mpr rfl⟩

theorem volume_le_of_pack {S : Set (n → ℝ)} (hS : MeasurableSet S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z, x - y = zv z → z = 0) :
    volume S ≤ 1 := by
  let f (z : n → ℤ) := {x | x ∈ S ∧ x - zv z ∈ cube 0 1}
  let g z := (· + zv z) ⁻¹' f z
  have cover : S ⊆ ⋃ z, f z := by
    intro x hx
    obtain ⟨z,hz⟩ := pack_unit_cover x
    exact Set.mem_iUnion.mpr ⟨z, hx,hz⟩
  have disj : Pairwise (Function.onFun Disjoint g) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    have e := h (x + zv z) hz.1 (x + zv w) hw.1 (z-w) (by simp)
    exact ne (sub_eq_zero.mp e)
  have meas (z) : MeasurableSet (g z) :=
    (hS.inter ((measurable_cube ..).preimage (measurable_id.sub_const _))).preimage
      (measurable_id.add_const _)
  calc
    _ ≤ ∑' z, volume (f z) := (measure_mono cover).trans (measure_iUnion_le _)
    _ = ∑' z, volume (g z) := tsum_congr fun z => (measure_preimage_add_right ..).symm
    _ = volume (⋃ z, g z) := (measure_iUnion disj meas).symm
    _ ≤ volume (cube (n := n) 0 1) := measure_mono (Set.iUnion_subset fun z x hx => by
      have h' : (x + zv z) - zv z ∈ cube 0 1 := hx.2
      simpa using h')
    _ = 1 := by simp [volume_cube]
end

def box (g : GL n ℝ) (a b : ℝ) := (g.val *ᵥ ·) ⁻¹' cube a b

theorem measurable_box (g : GL n ℝ) (a b : ℝ) : MeasurableSet (box g a b) :=
  (measurable_cube ..).preimage (by fun_prop)

theorem volume_box (g : GL n ℝ) {a b : ℝ} (h : a ≤ b) :
    volume (box g a b) = ENNReal.ofReal ((b-a)^Fintype.card n / |g.val.det|) := by
  change volume ((toLin' g.val) ⁻¹' cube a b) = _
  rw [← Measure.map_apply _ (measurable_cube ..),
    Real.map_matrix_volume_pi_eq_smul_volume_pi (GeneralLinearGroup.det_ne_zero g),
    Measure.smul_apply, volume_cube, smul_eq_mul, div_eq_mul_inv,
    ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr h) _), ENNReal.ofReal_pow (sub_nonneg.mpr h),
    abs_inv, mul_comm]
  fun_prop

/-- Form represented by a frame. -/
def gram (g : GL n ℝ) : SPD n := (1 : SPD n).pull g

theorem eval_gram (g : GL n ℝ) (x : n → ℝ) :
    (gram g).eval x = (g.val *ᵥ x) ⬝ᵥ (g.val *ᵥ x) := by simp [gram, eval_pull]

theorem mat_gram (g : GL n ℝ) : (gram g).mat = g.valᵀ * g.val := by simp [gram, mat_pull]

theorem det_gram (g : GL n ℝ) : (gram g).mat.det = g.val.det^2 := by
  simp [mat_gram, det_mul, sq]

theorem pull_gram (g k : GL n ℝ) : (gram g).pull k = gram (g*k) := pull_pull ..

theorem inv_gram (g : GL n ℝ) : (gram g)⁻¹ = gram (star g⁻¹) := by
  rw [gram, inv_pull, gram, show (1 : SPD n)⁻¹ = 1 from gl_injective (by simp)]

theorem minkowski [Nonempty n] (p : SPD n) :
    (minSq p / Fintype.card n) ^ Fintype.card n ≤ p.mat.det := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  let c : ℝ := Fintype.card n
  have cp : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let t := √(minSq (gram g) / c)
  have tp : 0 < t := Real.sqrt_pos.2 (div_pos (minSq_pos _) cp)
  have e : t^2 = minSq (gram g) / c := Real.sq_sqrt (div_pos (minSq_pos _) cp).le
  have v : volume (box g 0 t) ≤ 1 := by
    apply volume_le_of_pack (measurable_box ..)
    intro x hx y hy z h
    by_contra ne
    have lower := minSq_le (gram g) ne
    rw [← h, eval_gram, mulVec_sub] at lower
    apply lower.not_gt
    calc
      _ < ∑ _ : n, t^2 := by
        unfold dotProduct
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have X := mem_cube.mp hx i
        have Y := mem_cube.mp hy i
        rw [Pi.sub_apply, ← sq, sq_lt_sq, abs_of_pos tp, abs_lt]
        constructor <;> linarith
      _ = _ := by
        simp [e]; exact mul_div_cancel₀ _ cp.ne'
  rw [volume_box g tp.le, sub_zero, ENNReal.ofReal_le_one,
    div_le_one (abs_pos.mpr (GeneralLinearGroup.det_ne_zero _))] at v
  change (minSq (gram g) / c)^_ ≤ _
  rw [← e, pow_right_comm, det_gram, ← sq_abs g.val.det]
  exact pow_le_pow_left₀ (pow_nonneg tp.le _) v _

theorem minSq_mul_dual [Nonempty n] (p : SPD n) :
    minSq p * minSq p⁻¹ ≤ (Fintype.card n : ℝ)^2 := by
  have c : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h := mul_le_mul (minkowski p) (minkowski p⁻¹)
    (pow_nonneg (div_nonneg (minSq_pos _).le c.le) _) p.det_pos.le
  rw [← mul_pow, div_mul_div_comm, ← sq, mat_inv, det_nonsing_inv,
    Ring.inverse_eq_inv, mul_inv_cancel₀ p.det_pos.ne'] at h
  rw [← div_le_one (by positivity)]
  by_contra! gt
  exact (one_lt_pow₀ gt (Fintype.card_pos (α := n)).ne').not_ge h

def ballPts (g : GL n ℝ) (R : ℝ) : Set (n → ℤ) :=
  {z | ‖g.val *ᵥ zv z‖ ≤ R}

theorem finite_ballPts (g : GL n ℝ) (R : ℝ) : (ballPts g R).Finite := by
  refine (finite_z_sublevel (gram g) (Fintype.card n * R^2)).subset ?_
  intro z hz
  change (_ : ℝ) ≤ _
  rw [eval_gram]
  exact (dot_le_sup_sq _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hz _) (Nat.cast_nonneg _))

open Filter in
theorem card_ballPts (g : GL n ℝ) : ∀ᶠ R in atTop,
    (Nat.card (ballPts g R) : ℝ) ≤ (4*R)^Fintype.card n / |g.val.det| := by
  obtain ⟨K,hK⟩ := (isCompact_closedBall (0 : n → ℝ) 1).bddAbove_image
    (show ContinuousOn (fun x => ‖g.val *ᵥ x‖) _ by fun_prop)
  filter_upwards [eventually_gt_atTop K, eventually_ge_atTop 0] with R hR hR0
  let := (finite_ballPts g R).fintype
  let f (z : ballPts g R) := (· - zv z.val) ⁻¹' cube 0 1
  have m z : MeasurableSet (f z) := (measurable_cube ..).preimage (by fun_prop)
  have v z : volume (f z) = 1 := by
    unfold f
    simp [sub_eq_add_neg, measure_preimage_add_right, volume_cube]
  have d : Pairwise (Function.onFun Disjoint f) := by
    intro z w ne
    apply Set.disjoint_left.mpr
    intro x hz hw
    exact ne (Subtype.ext (((mem_unit x z.val).mp hz).symm.trans ((mem_unit x w.val).mp hw)))
  have sub : (⋃ z, f z) ⊆ box g (-(2*R)) (2*R) := by
    apply Set.iUnion_subset
    intro z x hx
    have b : ‖g.val *ᵥ (x - zv z.val)‖ ≤ K := by
      apply hK
      refine ⟨_, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h := mem_cube.mp hx i
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2.le
    have t : ‖g.val *ᵥ x‖ < 2*R := by
      rw [← sub_add_cancel x (zv z.val), mulVec_add, two_mul]
      exact (norm_add_le ..).trans_lt (add_lt_add_of_lt_of_le (b.trans_lt hR) z.property)
    apply mem_cube.mpr
    intro i
    have h := (norm_le_pi_norm _ i).trans_lt t
    rw [Real.norm_eq_abs, abs_lt] at h
    exact ⟨h.1.le, h.2⟩
  have bound := measure_mono (μ := volume) sub
  rw [measure_iUnion d m, tsum_fintype, volume_box g (by linarith),
    show 2*R - -(2*R) = 4*R by ring] at bound
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  simpa [v, Nat.card_eq_fintype_card] using bound

end OAI.NumberTheory.RankCircuits.Frames
end
end
-- OAI.NumberTheory.RankCircuits.Frames.Split
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]


private theorem rank_det (p s : SPD n) (v t : n → ℝ) (k : ℝ)
    (h : ∀ x, s.eval x = p.eval (x + (v ⬝ᵥ x) • t) + (v ⬝ᵥ x)^2 * k) :
    s.mat.det = p.mat.det * ((1 + v ⬝ᵥ t)^2 + p⁻¹.eval v * k) := by
  let a := p.mat *ᵥ t
  let b := p.mat⁻¹ *ᵥ v
  let c := a + (p.eval t + k) • v
  let X : Matrix n (Fin 2) ℝ := Matrix.of fun i => ![t i, b i]
  let Y : Matrix (Fin 2) n ℝ := Matrix.of ![v,c]
  have h0 (i) : (p.mat * X) i 0 = a i := rfl
  have h1 (i) : (p.mat * X) i 1 = v i := by
    change (p.mat *ᵥ p.mat⁻¹ *ᵥ v) i = _
    rw [mulVec_mulVec, mat_mul_inv, one_mulVec]
  have e : s.mat = p.mat * (1 + X * Y) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc]
    ext i j
    rw [entry_eq_eval, h, h, h, Matrix.add_apply, Matrix.mul_apply,
      Fin.sum_univ_two, h0, h1]
    change _ = p.mat i j + (a i * v j + v i * c j)
    simp [eval_add, eval_smul, c, a, dotProduct_add, add_dotProduct, mulVec_smul]
    ring
  rw [e, det_mul, det_one_add_mul_comm]
  congr 1
  rw [det_fin_two]
  simp only [Matrix.add_apply]
  change (1 + v ⬝ᵥ t)*(1 + c ⬝ᵥ b) - (0 + v ⬝ᵥ b)*(0 + c ⬝ᵥ t)
    = (1 + v ⬝ᵥ t)^2 + (v ⬝ᵥ b)*k
  have ab : a ⬝ᵥ b = v ⬝ᵥ t := by
    unfold a b
    rw [dotProduct_comm, dot_swap p, mulVec_mulVec, mat_mul_inv, one_mulVec, dotProduct_comm]
  have at' : a ⬝ᵥ t = p.eval t := dotProduct_comm ..
  simp only [c, add_dotProduct, smul_dotProduct, smul_eq_mul, ab, at']
  ring

omit [DecidableEq n] in
private theorem rank_mulVec {m : Type*} (u : m → ℝ) (v x : n → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  rw [vecMulVec_mulVec]
  ext
  exact mul_comm ..

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem exchange_det (p : SPD n) (q : SPD m) (C U : Matrix n m ℝ)
    (v : n → ℝ) (y : m → ℝ) :
    ((p.upper q C).pull (upperGL U * lowerGL (vecMulVec y v))).first.mat.det =
      p.mat.det * ((1 + v ⬝ᵥ ((C+U) *ᵥ y))^2 + p⁻¹.eval v * q.eval y) := by
  apply rank_det
  intro x
  rw [eval_first, ← pull_pull, pull_upper_upper, eval_pull]
  simp [val_lowerGL, fromBlocks_mulVec, Function.comp_def, rank_mulVec, eval_upper,
    show (fun _ : m => (0:ℝ)) = 0 from rfl, mulVec_smul, eval_smul]

def SmallFirst (E : SPD (n ⊕ m)) : Prop :=
  ∀ g : GL (n ⊕ m) ℤ, E.first.mat.det ≤ 2 * (E.pull (zg g)).first.mat.det

variable [Nonempty n]

theorem exists_smallFirst (E : SPD (n ⊕ m)) :
    ∃ g : GL (n ⊕ m) ℤ, SmallFirst (E.pull (zg g)) := by
  let f := fun g : GL (n ⊕ m) ℤ => (E.pull (zg g)).first.mat.det
  let b := (minSq E / Fintype.card n) ^ Fintype.card n
  have cp : 0 < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pos := div_pos (minSq_pos E) cp
  have bound (g) : b ≤ f g := by
    apply le_trans _ (minkowski _)
    refine pow_le_pow_left₀ pos.le (div_le_div_of_nonneg_right ?_ cp.le) _
    exact le_trans (minSq_pull_zg E g).symm.le (minSq_le_first _)
  have infpos : 0 < ⨅ g, f g := (pow_pos pos _).trans_le (le_ciInf bound)
  obtain ⟨g,h⟩ := exists_lt_of_ciInf_lt (show (⨅ g, f g) < 2 * ⨅ g, f g by linarith)
  refine ⟨g, fun k => h.le.trans ?_⟩
  rw [pull_pull, ← map_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact ciInf_le (f := f) ⟨b, Set.forall_mem_range.mpr bound⟩ _

variable [Nonempty m]

theorem exchange (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) : 1 ≤ 4 * (minSq p⁻¹ * minSq q) := by
  obtain ⟨v,⟨u,hu⟩,hv⟩ := exists_prim_min p⁻¹
  obtain ⟨y,⟨w,hw⟩,hy⟩ := exists_prim_min q
  let x := 1 + zv v ⬝ᵥ (C *ᵥ zv y)
  let U := vecMulVec ((-round x) • u) w
  have k := h (upperGL U * lowerGL (vecMulVec y v))
  rw [first_upper, map_mul, zg_upperGL, zg_lowerGL, zm_vecMulVec y v,
    exchange_det, hv, hy] at k
  have e : 1 + zv v ⬝ᵥ ((C + zm U) *ᵥ zv y) = x - round x := by
    unfold U
    rw [add_mulVec, dotProduct_add, zm_vecMulVec, rank_mulVec, dot_zv,
      dotProduct_comm w y, hw, Int.cast_one, one_smul, zv_zsmul, dotProduct_smul,
      dot_zv, hu, Int.cast_one, smul_eq_mul, mul_one, Int.cast_neg]
    simp [x, sub_eq_add_neg, add_assoc]
  rw [e, mul_left_comm] at k
  have k' := (le_of_mul_le_mul_left (le_trans (mul_one _).le k) p.det_pos)
  have sq : (x - round x)^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round x) _
  linarith

theorem minSq_upper_bounds (p : SPD n) (q : SPD m) (C : Matrix n m ℝ)
    (h : SmallFirst (p.upper q C)) :
    minSq (p.upper q C) ≤ minSq p ∧
    minSq ((p.upper q C)⁻¹) ≤ minSq q⁻¹ ∧
    minSq (p.upper q C) ≤ 4 * (Fintype.card n : ℝ)^2 * minSq q ∧
    minSq ((p.upper q C)⁻¹) ≤ 4 * (Fintype.card m : ℝ)^2 * minSq p⁻¹ := by
  have e := minSq_le_first (p.upper q C)
  have f := minSq_le_second ((p.upper q C)⁻¹)
  rw [first_upper] at e
  rw [second_upper_inv] at f
  refine ⟨e, f, e.trans ?_, f.trans ?_⟩
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos p).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual p) (minSq_pos q).le
    linear_combination a + 4*b
  · have a := mul_le_mul_of_nonneg_left (exchange p q C h) (minSq_pos q⁻¹).le
    have b := mul_le_mul_of_nonneg_right (minSq_mul_dual q) (minSq_pos p⁻¹).le
    linear_combination a + 4*b

end OAI.NumberTheory.RankCircuits.Frames
end
end
-- OAI.NumberTheory.RankCircuits.Frames.Basis
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frames
open SPD Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Frobenius

theorem trace_gram (g : GL n ℝ) : (gram g).mat.trace = ‖g.val‖^2 := by
  rw [mat_gram, trace_mul_comm, frob_sq_trace]

theorem trace_inv_gram (g : GL n ℝ) : (gram g)⁻¹.mat.trace = ‖g⁻¹.val‖^2 := by
  rw [inv_gram, trace_gram, val_star, frobenius_norm_transpose]

theorem trace_pull_le (p : SPD n) (h : GL n ℝ) :
    (p.pull h).mat.trace ≤ p.mat.trace * ‖h.val‖^2 := by
  obtain ⟨g,(rfl : p = gram g)⟩ := exists_pull_one p
  rw [pull_gram, trace_gram, trace_gram, Units.val_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul ..) _

omit [DecidableEq n] in
theorem trace_nonneg (p : SPD n) : 0 ≤ p.mat.trace :=
  p.posDef.posSemidef.trace_nonneg

private def Good (n : Type*) [Fintype n] [DecidableEq n] (B : ℝ) : Prop :=
  ∀ E : SPD n, ∃ k, minSq E⁻¹ * (E.pull (zg k)).mat.trace ≤ B ∧
    minSq E * (E.pull (zg k))⁻¹.mat.trace ≤ B

theorem frob_sq_le_of_entry (A : Matrix n n ℝ) (h : ∀ i j, |A i j| ≤ 1) :
    ‖A‖^2 ≤ (Fintype.card n : ℝ)^2 := by
  rw [frob_sq]
  calc
    _ ≤ ∑ _ : n, ∑ _ : n, (1:ℝ)^2 := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
    _ = _ := by simp [sq]

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem upper_bounds {D : ℝ} (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (p : SPD n) (q : SPD m) (C : Matrix n m ℝ) (hC : ∀ i j, |C i j| ≤ 1) :
    (p.upper q C).mat.trace ≤ (p.mat.trace + q.mat.trace) * D^2 ∧
    (p.upper q C)⁻¹.mat.trace ≤ (p⁻¹.mat.trace + q⁻¹.mat.trace) * D^2 := by
  have f (C : Matrix n m ℝ) (h : ∀ i j, |C i j| ≤ 1) : ‖(upperGL C).val‖^2 ≤ D^2 := by
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg _) hD _)
    rw [val_upperGL]
    apply frob_sq_le_of_entry
    rintro (i|i) (j|j) <;> simp [h, Matrix.one_apply] <;> split <;> simp
  have t (p : SPD n) (q : SPD m) : p.mat.trace + q.mat.trace = (p.block q).mat.trace := by
    simp [mat_block, trace]
  rw [upper, inv_pull, inv_block, inv_upperGL, t, t]
  constructor
  · exact (trace_pull_le ..).trans (mul_le_mul_of_nonneg_left (f C hC) (trace_nonneg _))
  · apply (trace_pull_le ..).trans
    apply mul_le_mul_of_nonneg_left _ (trace_nonneg _)
    rw [val_star, frobenius_norm_transpose]
    exact f _ (by simpa)

private theorem combine {D B x r s u v t : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ 4 * D^2 * r) (hb : x ≤ 4 * D^2 * s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : r*u ≤ B) (k : s*v ≤ B)
    (ht : t ≤ (u+v)*D^2) :
    x*t ≤ (8 * D^4)*B := by
  have a := mul_le_mul_of_nonneg_right ha hu
  have b := mul_le_mul_of_nonneg_right hb hv
  have c := add_le_add h k
  calc
    _ ≤ x*((u+v)*D^2) := mul_le_mul_of_nonneg_left ht hx
    _ ≤ _ := by
      have d := mul_le_mul_of_nonneg_right (add_le_add a b) (sq_nonneg D)
      have e := mul_le_mul_of_nonneg_right c (show 0 ≤ D^4 by positivity)
      linear_combination d + 4*e

variable [Nonempty n] [Nonempty m]

private theorem good_sum {D B : ℝ} (h1 : 1 ≤ D) (hD : (Fintype.card (n ⊕ m) : ℝ) ≤ D)
    (hn : Good n B) (hm : Good m B) :
    Good (n ⊕ m) ((8 * D^4)*B) := by
  intro E
  obtain ⟨l,hl⟩ := exists_smallFirst E
  obtain ⟨p,q,C,he⟩ := exists_upper (E.pull (zg l))
  rw [he] at hl
  obtain ⟨hpa,hqa,hqb,hpb⟩ := minSq_upper_bounds p q C hl
  obtain ⟨a,ap,ap'⟩ := hn p
  obtain ⟨b,bq,bq'⟩ := hm q
  let F := (zg a)⁻¹.val * C * (zg b).val
  let Z := Matrix.of fun i j => -round (F i j)
  have small (i) (j) : |(F+zm Z) i j| ≤ 1 := by
    simp [Z, ← sub_eq_add_neg]
    exact (abs_sub_round _).trans (by norm_num)
  obtain ⟨t,u⟩ := upper_bounds hD (p.pull (zg a)) (q.pull (zg b)) _ small
  refine ⟨l * glBlock a b * upperGL Z, ?_⟩
  rw [← minSq_inv_pull_zg E l, ← minSq_pull_zg E l, map_mul, map_mul, ← pull_pull, ← pull_pull,
    he, zg_glBlock, zg_upperGL, pull_upper_block, pull_upper_upper]
  rw [Fintype.card_sum, Nat.cast_add] at hD
  have dn := le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hD
  have dm := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) hD
  have one : 1 ≤ 4 * D^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  constructor
  · refine combine (minSq_pos _).le (hpb.trans ?_) (hqa.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap bq t
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr
    · exact le_mul_of_one_le_left (minSq_pos _).le one
  · refine combine (minSq_pos _).le (hpa.trans ?_) (hqb.trans ?_)
      (trace_nonneg _) (trace_nonneg _) ap' bq' u
    · exact le_mul_of_one_le_left (minSq_pos _).le one
    · apply mul_le_mul_of_nonneg_right _ (minSq_pos _).le
      gcongr

omit [Nonempty n] [Nonempty m] [DecidableEq n] [DecidableEq m] in
theorem trace_relabel (p : SPD n) (e : n ≃ m) :
    (p.relabel e).mat.trace = p.mat.trace := by
  simp only [trace, diag_apply, mat_relabel, submatrix_apply]
  rw [← e.sum_comp]; simp

private theorem good_equiv (e : n ≃ m) {B : ℝ} (h : Good m B) : Good n B := by
  intro p
  obtain ⟨k,hk⟩ := h (p.relabel e)
  obtain ⟨j,rfl⟩ := (glReindex e).surjective k
  use j
  simpa only [zg_glReindex, ← relabel_pull, inv_relabel, minSq_relabel, trace_relabel] using hk

omit [Nonempty n] in
private theorem good_unique [Unique n] {B : ℝ} (hb : 1 ≤ B) : Good n B := by
  have bound (p : SPD n) : minSq p⁻¹ * p.mat.trace ≤ B := by
    have k := minSq_le p⁻¹ (x := 1) one_ne_zero
    have e : p⁻¹.mat default default * p.mat default default = 1 := by
      have h : p⁻¹.mat * p.mat = 1 := p.inv_mul_mat
      simpa [Matrix.mul_apply] using congr($h default default)
    calc
      _ ≤ p⁻¹.eval (zv 1) * p.mat.trace := mul_le_mul_of_nonneg_right k (trace_nonneg _)
      _ = 1 := by simpa [trace, eval, dotProduct, mulVec] using e
      _ ≤ _ := hb
  intro p
  use 1
  rw [map_one, pull_one]
  exact ⟨bound p, by simpa using bound p⁻¹⟩

private theorem good_fin (D : ℝ) (hd : 1 ≤ D) (k N : ℕ) (hN : 0 < N)
    (hk : N ≤ 2^k) (hD : (N : ℝ) ≤ D) :
    Good (Fin N) ((8 * D^4)^k) := by
  induction k generalizing N with
  | zero =>
    have e : N = 1 := by rw [pow_zero] at hk; omega
    subst N
    exact good_unique (by simp)
  | succ k ih =>
    by_cases e : N = 1
    · subst N
      exact good_unique (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)))
    let a := N / 2
    let b := (N+1) / 2
    have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    have : Nonempty (Fin a) := ⟨⟨0,by omega⟩⟩
    have : Nonempty (Fin b) := ⟨⟨0,by omega⟩⟩
    have size : Fintype.card (Fin a ⊕ Fin b) = N := by simp; omega
    rw [pow_succ] at hk
    apply good_equiv (Fintype.equivFinOfCardEq size).symm
    rw [pow_succ']
    exact good_sum hd (by rw [size]; exact hD)
      (ih a (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))
      (ih b (by omega) (by omega) (le_trans (Nat.cast_le.mpr (by omega)) hD))

def basisFactor (d : ℕ) : ℝ := (8 * (d:ℝ)^4)^Nat.clog 2 d

theorem one_le_basisFactor {d : ℕ} (hd : 0 < d) : 1 ≤ basisFactor d :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by exact_mod_cast hd)))

theorem basis_spd (p : SPD n) :
    ∃ k, minSq p⁻¹ * (p.pull (zg k)).mat.trace ≤ basisFactor (Fintype.card n) ∧
         minSq p * (p.pull (zg k))⁻¹.mat.trace ≤ basisFactor (Fintype.card n) := by
  have c : 0 < Fintype.card n := Fintype.card_pos
  exact good_equiv (Fintype.equivFin n)
    (good_fin _ (by exact_mod_cast c) _ _ c (Nat.le_pow_clog (by decide) _) le_rfl) p

/-- A unimodular basis change making the sum of squared lengths of the basis vectors
times the squared dual minimum at most `basisFactor n`, and likewise with roles reversed. -/
theorem basis (g : GL n ℝ) :
    ∃ k : GL n ℤ,
      minSq (gram (star g⁻¹)) * ‖(g * zg k).val‖^2 ≤ basisFactor (Fintype.card n) ∧
      minSq (gram g) * ‖(g * zg k)⁻¹.val‖^2 ≤ basisFactor (Fintype.card n) := by
  obtain ⟨k,h,h'⟩ := basis_spd (gram g)
  rw [pull_gram, inv_gram, trace_gram] at h
  rw [pull_gram, trace_inv_gram] at h'
  exact ⟨k,h,h'⟩

end OAI.NumberTheory.RankCircuits.Frames
end
end
noncomputable section
namespace OAI.NumberTheory.RankCircuits
-- OAI.NumberTheory.RankCircuits.Frames.Ambient
namespace Frames
open SPD Matrix MeasureTheory Topology
variable {n:Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Frobenius
namespace Borel
scoped instance:MeasurableSpace (GL n ℝ):=borel _
scoped instance:BorelSpace (GL n ℝ):=⟨rfl⟩
end Borel
open scoped Borel
lemma openEmbedding_val:IsOpenEmbedding (fun g:GL n ℝ=>g.val):=
 Units.isOpenEmbedding_val
def ambientVec (g:GL n ℝ):n × n→ℝ:=fun i=>g.val i.2 i.1
lemma openEmbedding_ambientVec:IsOpenEmbedding (ambientVec (n:=n)):=by
 let f:Matrix n n ℝ →ₗ[ℝ] n × n→ℝ:=
   { toFun:=Matrix.vec,map_add':=vec_add,map_smul':=vec_smul }
 let e:=LinearEquiv.ofBijective f vec_bijective
 exact e.toContinuousLinearEquiv.toHomeomorph.isOpenEmbedding.comp openEmbedding_val
namespace Borel
scoped instance:SecondCountableTopology (GL n ℝ):=
 openEmbedding_ambientVec.isInducing.secondCountableTopology
scoped instance:Countable (GL n ℤ):=
 (show Function.Injective (fun g:GL n ℤ=>Matrix.vec g.val) from
   vec_bijective.injective.comp Units.val_injective).countable
end Borel
def abdet (g:GL n ℝ):= |g.val.det|
lemma continuous_abdet:Continuous (abdet (n:=n)):=
 openEmbedding_val.continuous.matrix_det.abs
@[simp] theorem abdet_one:abdet (1:GL n ℝ)=1:=by simp [abdet]
lemma abdet_mul (g k:GL n ℝ):abdet (g*k)=abdet g*abdet k:=by
 simp [abdet,det_mul,abs_mul]
@[simp] theorem abdet_star (g:GL n ℝ):abdet (star g)=abdet g:=by
 simp only [abdet,val_star,det_transpose]
@[simp] theorem abdet_inv (g:GL n ℝ):abdet g⁻¹=(abdet g)⁻¹:=
 eq_inv_of_mul_eq_one_left (by rw [← abdet_mul];simp)
@[simp] theorem abdet_zg (γ:GL n ℤ):abdet (zg γ)=1:=det_zg _
def band:Set (GL n ℝ):=abdet ⁻¹' Set.Icc (1/2) 2
lemma measurable_band:MeasurableSet (band (n:=n)):=
 continuous_abdet.measurable measurableSet_Icc
lemma band_inv {g:GL n ℝ} (hg:g ∈ band):g⁻¹ ∈ band:=by
 change abdet g⁻¹ ∈ Set.Icc _ _
 rw [abdet_inv]
 have p:0 < abdet g:=lt_of_lt_of_le (by norm_num) hg.1
 constructor
 · rw [one_div]
   exact (inv_le_inv₀ (by norm_num) p).mpr hg.2
 · simpa using (inv_le_inv₀ p (by norm_num)).mpr hg.1
def vol:Measure (GL n ℝ):=Measure.comap ambientVec volume
lemma vol_apply (s:Set (GL n ℝ)):vol s=volume (ambientVec '' s):=
 openEmbedding_ambientVec.measurableEmbedding.comap_apply _ _
open scoped Kronecker in
lemma vol_preimage {a b:GL n ℝ} (ha:abdet a=1) (hb:abdet b=1)
   {s:Set (GL n ℝ)} (hs:MeasurableSet s):
   vol ((fun x=>a*x*b) ⁻¹' s)=vol s:=by
 let A:=b.valᵀ ⊗ₖ a.val
 have d: |A.det| = 1:=by
   unfold abdet at *
   simp [A,det_kronecker,abs_mul,abs_pow,ha,hb]
 have ne:A.det ≠ 0:=by intro e;simp [e] at d
 let f:=toLin' A
 have inj:Function.Injective f:=
   mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr ne))
 have app x:f (ambientVec x)=ambientVec (a*x*b):=by
   have h:=kronecker_mulVec_vec a.val x.val b.valᵀ
   rw [transpose_transpose] at h
   exact h
 have pre:ambientVec '' ((fun x=>a*x*b) ⁻¹' s)=f ⁻¹' (ambientVec '' s):=by
   ext v
   constructor
   · rintro ⟨x,hx,rfl⟩
     exact ⟨_,hx,(app _).symm⟩
   · rintro ⟨y,hy,e⟩
     obtain ⟨x,rfl⟩: ∃ x,y=a*x*b:=⟨a⁻¹*y*b⁻¹,by simp [← mul_assoc]⟩
     exact ⟨x,hy,inj ((app x).trans e)⟩
 rw [vol_apply,vol_apply,pre,← Measure.map_apply
   f.continuous_of_finiteDimensional.measurable
   (openEmbedding_ambientVec.measurableEmbedding.measurableSet_image' hs)]
 unfold f
 rw [Real.map_matrix_volume_pi_eq_smul_volume_pi ne,abs_inv,d]
 simp
lemma vol_band_pos:0 < vol (band (n:=n)):=by
 let U:=(abdet (n:=n)) ⁻¹' Set.Ioo (1/2) 2
 have ne:U.Nonempty:=⟨1,by norm_num [U]⟩
 have op:IsOpen U:=isOpen_Ioo.preimage continuous_abdet
 have sub:U ⊆ band:=Set.preimage_mono Set.Ioo_subset_Icc_self
 apply lt_of_lt_of_le _ (measure_mono sub)
 rw [vol_apply]
 exact (openEmbedding_ambientVec.isOpenMap _ op).measure_pos _ (ne.image _)
lemma vol_norm_le_lt_top (R:ℝ):vol {g:GL n ℝ | ‖g.val‖ ≤ R} < ⊤ :=by
 rw [vol_apply]
 let f:Matrix n n ℝ→n × n→ℝ:=fun A i=>A i.2 i.1
 have cf:Continuous f:=by unfold f;fun_prop
 apply lt_of_le_of_lt (measure_mono _) (((isCompact_closedBall 0 R).image cf).measure_lt_top)
 rintro _ ⟨g,h,rfl⟩
 exact ⟨g.val,by rw [Metric.mem_closedBall,dist_zero_right];exact h,rfl⟩
end Frames
-- OAI.NumberTheory.RankCircuits.Frames.Domain
namespace Frames
open SPD Matrix MeasureTheory Topology
variable {n:Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Frobenius Borel
def dual (g:GL n ℝ):=star g⁻¹
lemma dual_mul (g k:GL n ℝ):dual (g*k)=dual g*dual k:=by simp [dual]
@[simp] theorem dual_dual (g:GL n ℝ):dual (dual g)=g:=by simp [dual]
@[simp] theorem abdet_dual (g:GL n ℝ):abdet (dual g)=(abdet g)⁻¹:=by simp [dual]
def thick (g:GL n ℝ):=minSq (gram g)
lemma measurable_dual:Measurable (dual (n:=n)):=
 continuous_id.inv.star.measurable
lemma measurable_thick:Measurable (thick (n:=n)):=by
 unfold thick minSq
 apply Measurable.iInf
 intro x
 simp_rw [eval_gram]
 apply Continuous.measurable
 fun_prop
variable [Nonempty n]
lemma thick_zg (g:GL n ℝ) (γ:GL n ℤ):thick (g*zg γ)=thick g:=by
 simp [thick,← pull_gram]
lemma thick_dual_zg (g:GL n ℝ) (γ:GL n ℤ):
   thick (dual (g*zg γ))=thick (dual g):=by
 rw [dual_mul,show dual (zg γ)=zg (star γ⁻¹) from by rw [dual,zg_star,map_inv],thick_zg]
def eligible:Set (GL n ℝ):=
 {g | thick (dual g) * ‖g.val‖^2≤basisFactor (Fintype.card n) ∧
      thick g * ‖g⁻¹.val‖^2≤basisFactor (Fintype.card n)}
lemma exists_eligible (g:GL n ℝ): ∃ γ,g*zg γ ∈ eligible:=by
 obtain ⟨γ,h⟩ :=basis g
 refine ⟨γ,?_⟩
 simpa only [eligible,Set.mem_ofPred_eq,thick_zg,thick_dual_zg]
section
omit [Nonempty n]
lemma measurable_eligible:MeasurableSet (eligible (n:=n)):=by
 have nm:=openEmbedding_val (n:=n) |>.continuous.norm.measurable
 exact (measurableSet_le ((measurable_thick.comp measurable_dual).mul (nm.pow_const 2))
   measurable_const).inter (measurableSet_le (measurable_thick.mul
     ((nm.comp measurable_inv).pow_const 2)) measurable_const)
def Separated (s:Set (GL n ℝ)):Prop:=
 ∀ g ∈ s,∀ γ,g*zg γ ∈ s→γ=1
lemma exists_windows:
   ∃ U:ℕ→Set (GL n ℝ),
     (∀ i,IsOpen (U i))∧(∀ i,Separated (U i)) ∧ ∀ g,∃ i,g ∈ U i:=by
 obtain ⟨V,o,pre⟩ :=closedEmbedding_zg.isInducing.isOpen_iff.mp
   (isOpen_discrete ({1}:Set (GL n ℤ)))
 have one:1 ∈ V:=by
   have:(1:GL n ℤ) ∈ zg ⁻¹' V:=pre.symm ▸ Set.mem_singleton _
   simpa using this
 have loc (g:GL n ℝ): ∃ U,IsOpen U∧Separated U∧g ∈ U:=by
   obtain ⟨u,v,ou,ov,gu,gv,sub⟩ :=isOpen_prod_iff.mp
     (o.preimage (continuous_fst.inv.mul continuous_snd)) g g (by simpa)
   refine ⟨_,ou.inter ov,?_,gu,gv⟩
   intro x hx γ h
   have mem:x⁻¹*(x*zg γ) ∈ V:= @sub (x,x*zg γ) ⟨hx.1,h.2⟩
   have:γ ∈ zg ⁻¹' V:=by simpa using mem
   rwa [pre,Set.mem_singleton_iff] at this
 choose W o s m using loc
 obtain ⟨f,c⟩ :=isLindelof_univ.indexed_countable_subcover W o
   (fun x _=>Set.mem_iUnion.mpr ⟨_,m x⟩)
 exact ⟨W ∘ f,fun _=>o _,fun _=>s _,fun g=>Set.mem_iUnion.mp (c (Set.mem_univ g))⟩
end
structure IsRegion (s:Set (GL n ℝ)):Prop where
 measurable:MeasurableSet s
 sub:s ⊆ eligible
 sep:Separated s
 cover (g:GL n ℝ): ∃ γ,g*zg γ ∈ s
lemma exists_region: ∃ s:Set (GL n ℝ),IsRegion s:=by
 classical
 obtain ⟨U,o,sep,c⟩ :=exists_windows (n:=n)
 let V i:=U i ∩ eligible
 have m i:MeasurableSet (V i):=(o i).measurableSet.inter measurable_eligible
 refine ⟨⋃ i,(V i ∩ {g | ∀ j,∀ γ,g*zg γ ∈ V j→i≤j}),?_,?_,?_,?_⟩
 · refine MeasurableSet.iUnion fun i=>(m i).inter ?_
   rw [Set.ofPred_forall]
   refine MeasurableSet.iInter fun j=>?_
   rw [Set.ofPred_forall]
   refine MeasurableSet.iInter fun γ=>?_
   by_cases h:i≤j
   · simp [h]
   simp only [h]
   exact ((m j).preimage (measurable_id.mul_const (zg γ))).compl
 · exact Set.iUnion_subset fun i _ h=>h.1.2
 · intro g hg γ h
   obtain ⟨i,vi,mi⟩ :=Set.mem_iUnion.mp hg
   obtain ⟨j,vj,mj⟩ :=Set.mem_iUnion.mp h
   obtain rfl:=le_antisymm (mi _ _ vj) (mj i γ⁻¹ (by simpa))
   exact sep _ g vi.1 γ vj.1
 · intro g
   have ex: ∃ i,∃ γ,g*zg γ ∈ V i:=by
     obtain ⟨γ,h⟩ :=exists_eligible g
     obtain ⟨i,hi⟩ :=c (g*zg γ)
     exact ⟨i,γ,hi,h⟩
   obtain ⟨γ,h⟩ :=Nat.find_spec ex
   refine ⟨γ,Set.mem_iUnion.mpr ⟨_,h,?_⟩⟩
   intro j k h'
   exact Nat.find_min' ex (show ∃ δ,g*zg δ ∈ V j from ⟨γ*k,by simpa [← mul_assoc]⟩)
def region:Set (GL n ℝ):=exists_region.choose
lemma isRegion:IsRegion (region (n:=n)):=exists_region.choose_spec
def body:Set (GL n ℝ):=region ∩ band
lemma measurable_body:MeasurableSet (body (n:=n)):=
 isRegion.measurable.inter measurable_band
def μ:Measure (GL n ℝ):=vol.restrict body
lemma μ_apply (s:Set (GL n ℝ)):μ s=vol (s ∩ body):=
 Measure.restrict_apply' measurable_body
lemma μ_supported: ∀ᵐ g ∂μ,g ∈ body (n:=n):=
 ae_restrict_mem measurable_body
def adjust (g:GL n ℝ):=(isRegion.cover g).choose
def returnTo (g:GL n ℝ):=g*zg (adjust g)
lemma return_eq (g:GL n ℝ):returnTo g=g*zg (adjust g):=rfl
lemma return_mem (g:GL n ℝ):returnTo g ∈ region:=(isRegion.cover g).choose_spec
lemma unique {g:GL n ℝ} {γ δ} (hγ:g*zg γ ∈ region) (hδ:g*zg δ ∈ region):
   γ=δ:=
 inv_mul_eq_one.mp (isRegion.sep _ hγ (γ⁻¹*δ) (by simpa [mul_assoc]))
lemma return_of_mem {g:GL n ℝ} {γ} (h:g*zg γ ∈ region):
   returnTo g=g*zg γ:=by rw [return_eq,unique (return_mem g) h]
@[simp] theorem abdet_return (g:GL n ℝ):abdet (returnTo g)=abdet g:=by
 simp [return_eq,abdet_mul]
lemma return_body {g:GL n ℝ} (h:g ∈ band):returnTo g ∈ body:=
 ⟨return_mem _,by simpa [band] using h⟩
lemma return_preimage (s:Set (GL n ℝ)):
   returnTo ⁻¹' s = ⋃ γ,(· * zg γ) ⁻¹' (s ∩ region):=by
 ext g
 rw [Set.mem_iUnion,Set.mem_preimage]
 constructor
 · exact fun h=>⟨adjust g,h,return_mem g⟩
 · rintro ⟨γ,h⟩
   rw [return_of_mem h.2]
   exact h.1
lemma measurable_return:Measurable (returnTo (n:=n)):=by
 intro s hs
 rw [return_preimage]
 exact MeasurableSet.iUnion fun γ =>
   (hs.inter isRegion.measurable).preimage (measurable_id.mul_const _)
lemma μ_pos:0 < μ (Set.univ:Set (GL n ℝ)):=by
 rw [μ_apply,Set.univ_inter]
 by_contra! h
 apply (vol_band_pos (n:=n)).ne'
 have sub:band ⊆ ⋃ γ:GL n ℤ,(fun g=>1*g*zg γ) ⁻¹' body:=by
   simp only [one_mul]
   exact fun g hg=>Set.mem_iUnion.mpr ⟨adjust g,return_body hg⟩
 refine measure_mono_null sub (measure_iUnion_null fun γ=>?_)
 rw [vol_preimage abdet_one (abdet_zg _) measurable_body]
 exact nonpos_iff_eq_zero.mp h
lemma preserving {a:GL n ℝ} (ha:abdet a=1):
   MeasurePreserving (fun g=>returnTo (a*g)) μ μ:=by
 have m:Measurable (fun g=>returnTo (a*g)):=measurable_return.comp (measurable_id.const_mul a)
 refine ⟨m,?_⟩
 ext s hs
 rw [Measure.map_apply m hs,μ_apply,μ_apply]
 let F γ (g:GL n ℝ):=a*g*zg γ
 let G γ (g:GL n ℝ):=a⁻¹*g*zg γ⁻¹
 let T γ:=(s ∩ body) ∩ G γ ⁻¹' body
 let S γ:=F γ ⁻¹' T γ
 have em γ g:g ∈ S γ↔F γ g ∈ s ∩ body∧g ∈ body:=by
   have:G γ (F γ g)=g:=by simp [G,F,← mul_assoc]
   exact and_congr Iff.rfl (show G γ (F γ g) ∈ body↔_ from by rw [this])
 have e:(fun g=>returnTo (a*g)) ⁻¹' s ∩ body = ⋃ γ,S γ:=by
   ext g
   rw [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_preimage]
   simp only [em]
   constructor
   · rintro ⟨h,hg⟩
     have b:a*g ∈ band:=by simpa [band,abdet_mul,ha] using hg.2
     exact ⟨adjust (a*g),⟨h,return_body b⟩,hg⟩
   · rintro ⟨γ,⟨h,h'⟩,hg⟩
     rw [return_of_mem h'.1]
     exact ⟨h,hg⟩
 have e':s ∩ body = ⋃ γ,T γ:=by
   refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun _ _ h=>h.1)
   intro g hg
   have b:a⁻¹*g ∈ band:=by simpa [band,abdet_mul,ha] using hg.2.2
   refine Set.mem_iUnion.mpr ⟨(adjust (a⁻¹*g))⁻¹,hg,?_⟩
   rw [Set.mem_preimage]
   unfold G
   rw [inv_inv]
   exact return_body b
 have mt γ:MeasurableSet (T γ):=
   (hs.inter measurable_body).inter (measurable_body.preimage (by unfold G;fun_prop))
 have ms γ:MeasurableSet (S γ):=(mt γ).preimage (by unfold F;fun_prop)
 have dt:Pairwise (Function.onFun Disjoint T):=fun _ _ ne =>
   Set.disjoint_left.mpr fun _ h k=>ne (inv_injective (unique h.2.1 k.2.1))
 have ds:Pairwise (Function.onFun Disjoint S):=fun _ _ ne =>
   Set.disjoint_left.mpr fun _ h k=>ne (unique h.1.2.1 k.1.2.1)
 rw [e,e',measure_iUnion ds ms,measure_iUnion dt mt]
 exact tsum_congr fun γ=>vol_preimage ha (abdet_zg γ) (mt γ)
end Frames
-- OAI.NumberTheory.RankCircuits.Frames.Expand
namespace Frames
open SPD Matrix Filter
variable {n:Type*} [Fintype n] [DecidableEq n]
namespace Blow
def N (n:Type*) [Fintype n] (t:ℕ):ℕ:=(t+1)^Fintype.card n
omit [DecidableEq n] in
lemma N_pos (t:ℕ):0 < N n t:=by unfold N;positivity
abbrev Sample (n:Type*) [Fintype n] (t:ℕ):=n→Fin (N n t)
instance {t:ℕ}:NeZero (N n t):=⟨(N_pos t).ne'⟩
variable {t:ℕ}
def r (s:Sample n t) (j:n):ℝ:=N n t+((s j).val:ℝ)
section
omit [DecidableEq n]
lemma N_ge (t:ℕ):1≤(N n t:ℝ):=by exact_mod_cast N_pos t
lemma r_lower (s:Sample n t) (j):(N n t:ℝ)≤r s j:=by simp [r]
lemma r_pos (s:Sample n t) (j):0 < r s j:=
 lt_of_lt_of_le zero_lt_one ((N_ge _).trans (r_lower ..))
lemma r_upper (s:Sample n t) (j):r s j≤2*(N n t:ℝ):=by
 rw [r,two_mul]
 exact add_le_add le_rfl (Nat.cast_le.mpr (s j).isLt.le)
end
def raw (i:n) (s:Sample n t):Matrix n n ℝ:=
 (1:Matrix ..).updateRow i (((N n t:ℝ) / r s i) • r s)
def mat (i:n) (s:Sample n t):=
 ((t:ℝ)+1)⁻¹ • raw i s
lemma det (i:n) (s:Sample n t):(mat i s).det=1:=by
 have e (x:n→ℝ):((1:Matrix ..).updateRow i x).det=x i:=by
   have h:=det_updateRow_sum 1 i x
   simpa [show (∑ k,x k • (1:Matrix n n ℝ) k)=x from by
     ext;simp [Matrix.one_apply]] using h
 rw [mat,raw,det_smul,e,Pi.smul_apply,smul_eq_mul,
   div_mul_cancel₀ _ (r_pos s i).ne',inv_pow]
 unfold N
 push_cast
 exact inv_mul_cancel₀ (by positivity)
def A (i:n) (s:Sample n t):GL n ℝ:=
 ((isUnit_iff_isUnit_det _).mpr (show IsUnit (mat i s).det from by rw [det];simp)).unit
lemma abdet_A (i:n) (s:Sample n t):abdet (A i s)=1:=by
 change |(mat i s).det| = 1
 rw [det,abs_one]
private lemma raw_bounds {i:n} {s:Sample n t} {v:n→ℝ} {D:ℝ}
   (h: ‖raw i s *ᵥ v‖ ≤ D):
   |r s ⬝ᵥ v| ≤ 2*D ∧ ‖v‖ ≤ (2*Fintype.card n+2)*D:=by
 have D0:=(norm_nonneg _).trans h
 rw [pi_norm_le_iff_of_nonneg D0] at h
 simp only [mulVec,raw,Real.norm_eq_abs] at h
 have N0:=N_ge (n:=n) t
 have off j (ne:j ≠ i): |v j| ≤ D:=by
   have a:=h j
   rw [updateRow_ne ne] at a
   rwa [← one_mulVec v]
 have dot: |r s ⬝ᵥ v| ≤ 2*D:=by
   have a:=h i
   rw [updateRow_self,smul_dotProduct,smul_eq_mul,abs_mul,
     abs_of_pos (div_pos (by linarith) (r_pos ..)),div_mul_eq_mul_div,
     div_le_iff₀ (r_pos ..)] at a
   apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one N0)
   exact a.trans ((mul_le_mul_of_nonneg_left (r_upper ..) D0).trans_eq (by ring))
 refine ⟨dot,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
 intro j
 rw [Real.norm_eq_abs]
 by_cases ne:j ≠ i
 · exact (off _ ne).trans (le_mul_of_one_le_left D0
     (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card n)]))
 obtain rfl:i=j:=(not_ne_iff.mp ne).symm
 let S:=Finset.univ.erase i
 have est: |∑ k ∈ S,r s k*v k| ≤ Fintype.card n*(2*r s i*D):=by
   apply (Finset.abs_sum_le_sum_abs ..).trans
   apply (Finset.sum_le_card_nsmul _ _ (2*r s i*D) ?_).trans
   · rw [nsmul_eq_mul]
     gcongr
     · exact mul_nonneg (mul_nonneg (by norm_num) (r_pos ..).le) D0
     · exact Finset.card_le_univ _
   · intro k hk
     rw [abs_mul,abs_of_pos (r_pos ..)]
     exact mul_le_mul ((r_upper ..).trans (by gcongr;exact r_lower ..))
       (off _ (Finset.mem_erase.mp hk).1) (abs_nonneg _) (by have:=r_pos s i;positivity)
 apply le_of_mul_le_mul_left _ (r_pos s i)
 rw [← abs_of_pos (r_pos s i),← abs_mul,abs_of_pos (r_pos ..)]
 unfold dotProduct at dot
 rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at dot
 apply abs_le.mpr
 have big:=mul_le_mul_of_nonneg_right (N0.trans (r_lower s i)) D0
 rw [abs_le] at dot est
 unfold S at est
 constructor <;> linarith
variable [Nonempty n]
private lemma ticket {i:n} {s:Sample n t} {g:GL n ℝ} {δ:ℝ} (δ0:0 < δ)
   (bad:thick (A i s*g) < δ^2):
   ∃ x:n→ℤ,∃ d:ℤ,Prim x∧0 < d ∧
     d • x ∈ ballPts g ((2*Fintype.card n+6)*δ*(t+1)) ∧
       let v:=g.val *ᵥ zv x
       r s ⬝ᵥ v+2*((t+1)*δ) ∈ Set.Ico (((d:ℝ)-1)*‖v‖) (d*‖v‖):=by
 unfold thick at bad
 obtain ⟨x,px,e⟩ :=exists_prim_min (gram (A i s*g))
 let v:=g.val *ᵥ zv x
 have v0:0 < ‖v‖ :=by
   rw [norm_pos_iff]
   intro h
   apply px.ne_zero
   rw [← zv_eq_zero]
   exact mulVec_injective_iff_isUnit.mpr g.isUnit (by rw [mulVec_zero];exact h)
 let T:ℝ:=t+1
 have T0:0 < T:=by unfold T;positivity
 let D:=T*δ
 have b: ‖raw i s *ᵥ v‖ ≤ D:=by
   rw [← e,eval_gram] at bad
   have h:=(sup_sq_le_dot _).trans bad.le
   have a:=le_of_sq_le_sq h δ0.le
   rw [Units.val_mul,← mulVec_mulVec] at a
   change ‖(T⁻¹ • raw i s) *ᵥ v‖ ≤ _ at a
   rwa [smul_mulVec,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos T0,
     inv_mul_le_iff₀ T0] at a
 obtain ⟨dot,norm⟩ :=raw_bounds b
 rw [abs_le] at dot
 let w:=(r s ⬝ᵥ v+2*D) / ‖v‖
 let d:= ⌊w⌋+1
 have d0:0 < d:=add_pos_of_nonneg_of_pos (Int.floor_nonneg.mpr (div_nonneg (by linarith) v0.le)) zero_lt_one
 have dl:((d:ℝ)-1)*‖v‖ ≤ r s ⬝ᵥ v+2*D:=by
   rw [← le_div_iff₀ v0]
   simpa [d,w] using Int.floor_le w
 refine ⟨x,d,px,d0,?_,dl,?_⟩
 · unfold ballPts
   rw [Set.mem_ofPred_eq,zv_zsmul,mulVec_smul,norm_smul,
     Real.norm_eq_abs,abs_of_pos (Int.cast_pos.mpr d0)]
   change (d:ℝ)*‖v‖ ≤ _*T
   unfold D at *
   linarith
 · rw [← div_lt_iff₀ v0]
   unfold d;push_cast;exact Int.lt_floor_add_one w
omit [DecidableEq n] in
private lemma max_coord (v:n→ℝ): ∃ j,|v j| = ‖v‖ :=by
 obtain ⟨j,_,h⟩ :=Finset.exists_max_image _ (fun i=>‖v i‖) Finset.univ_nonempty
 exact ⟨j,(norm_le_pi_norm v j).antisymm
   ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k=>h k (Finset.mem_univ k))⟩
omit [Nonempty n] in
private lemma recover {s s':Sample n t} {j:n} {a b}
   (e:Function.update s j a=Function.update s' j b) (v:n→ℝ)
   (hj: |v j| = ‖v‖) (h: |r s ⬝ᵥ v - r s' ⬝ᵥ v| < ‖v‖):s=s' ∧ a=b:=by
 have off k (ne:k ≠ j):s k=s' k:=by simpa [ne] using congrFun e k
 rw [← sub_dotProduct] at h
 unfold dotProduct at h
 rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
     intro k _ ne
     simp [r,off k ne]),
   abs_mul,hj,Pi.sub_apply] at h
 refine ⟨?_,by simpa using congrFun e j⟩
 funext k
 by_cases ne:k ≠ j
 · exact off k ne
 rw [not_ne_iff] at ne
 subst k
 have close: |r s j - r s' j| < 1:=by
   by_contra! ge
   exact h.not_ge (le_mul_of_one_le_left (norm_nonneg _) ge)
 simp only [r,add_sub_add_left_eq_sub,abs_lt,sub_lt_iff_lt_add] at close
 rw [lt_sub_iff_add_lt,neg_add_eq_sub,sub_lt_iff_lt_add] at close
 norm_cast at close
 exact Fin.ext (by omega)
def Bad (g:GL n ℝ) (δ:ℝ) (i:n) (t:ℕ):Set (Sample n t):=
 {s | thick (A i s*g) < δ^2}
lemma counting (g:GL n ℝ) {δ:ℝ} (δ0:0 < δ) (i:n) (t:ℕ):
   Nat.card (Bad g δ i t)*N n t ≤
     Nat.card (Sample n t)*Nat.card (ballPts g ((2*Fintype.card n+6)*δ*(t+1))):=by
 let P:=ballPts g ((2*Fintype.card n+6)*δ*(t+1))
 have:Finite P:=finite_ballPts ..
 choose x d p d0 mem key using fun s:Bad g δ i t=>ticket δ0 s.property
 choose j mj using max_coord (n:=n)
 let v s:=g.val *ᵥ zv (x s)
 let f:Bad g δ i t × Fin (N n t)→Sample n t × P
   | (s,a)=>(Function.update s.val (j (v s)) a,⟨_,mem s⟩)
 have inj:Function.Injective f:=by
   rintro ⟨s,a⟩ ⟨s',a'⟩ e
   have eq:Function.update s.val (j (v s)) a=Function.update s'.val (j (v s')) a':=
     congrArg Prod.fst e
   obtain ⟨ed,ex⟩ :=prim_smul_unique (p s) (p s') (d0 s) (d0 s')
     (congrArg Subtype.val (congrArg Prod.snd e))
   rw [show v s=v s' by unfold v;rw [ex]] at eq
   have close: |r s.val ⬝ᵥ v s' - r s'.val ⬝ᵥ v s'| < ‖v s'‖ :=by
     have h:=key s
     rw [ed,ex] at h
     obtain ⟨l,u⟩ :=h
     obtain ⟨l',u'⟩ :=key s'
     unfold v
     rw [abs_lt]
     constructor <;> linarith
   obtain ⟨es,ea⟩ :=recover eq _ (mj _) close
   exact Prod.ext (Subtype.ext es) ea
 simpa [Nat.card_prod,P] using Nat.card_le_card_of_injective f inj
end Blow
def threshold (d:ℕ):ℝ:=(2048*(2*d+6:ℝ))⁻¹
lemma threshold_pos (d):0 < threshold d:=by unfold threshold;positivity
def error (d:ℕ):ℝ:=(1/256:ℝ)^d
lemma error_pos (d):0 < error d:=by unfold error;positivity
lemma error_le {d} (hd:0 < d):error d≤1/256:=
 pow_le_of_le_one (by norm_num) (by norm_num) hd.ne'
namespace Blow
variable [Nonempty n]
lemma rarely {g:GL n ℝ} (hg:g ∈ band) (i:n):
   ∀ᶠ t in atTop,
     (Nat.card (Bad g (threshold (Fintype.card n)) i t):ℝ) ≤
       Fintype.card (Sample n t)*error (Fintype.card n):=by
 let d:=Fintype.card n
 let C:=(2*d+6:ℝ)
 let δ:=threshold d
 have δ0:0 < δ:=threshold_pos d
 have C0:0 < C:=by unfold C;positivity
 have lim:Tendsto (fun t:ℕ=>C*δ*(t+1:ℝ)) atTop atTop:=
   Tendsto.const_mul_atTop (mul_pos C0 δ0) (tendsto_atTop_add_const_right _ _
     tendsto_natCast_atTop_atTop)
 filter_upwards [lim.eventually (card_ballPts g)] with t ht
 let R:=C*δ*(t+1:ℝ)
 have eq:4*R=((1/2)*(1/256))*(t+1:ℝ):=by
   change 4*(C*(2048*C)⁻¹*_)=_
   field_simp
   ring
 apply le_of_mul_le_mul_right _ (Nat.cast_pos (α:=ℝ) |>.mpr (N_pos (n:=n) t))
 rw [← @Nat.card_eq_fintype_card (Sample n t),mul_assoc]
 have bound:(Nat.card (ballPts g R):ℝ)≤error d*N n t:=by
   apply ht.trans
   change (4*R)^_ / abdet g≤_
   rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hg.1),eq,mul_pow,mul_pow,mul_assoc]
   unfold N
   push_cast
   rw [mul_comm (error d*_)]
   exact mul_le_mul_of_nonneg_right
     ((pow_le_of_le_one (by norm_num) (by norm_num) Fintype.card_pos.ne').trans hg.1)
     (by positivity)
 apply le_trans _ (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
 rw [← Nat.cast_mul,← Nat.cast_mul,Nat.cast_le]
 exact counting g δ0 i t
end Blow
end Frames
-- OAI.NumberTheory.RankCircuits.Frames.Volume
namespace Frames
open SPD Matrix MeasureTheory Filter
variable {n:Type*} [Fintype n] [DecidableEq n]
open scoped Borel ENNReal Matrix.Norms.Frobenius
private lemma fatou_count {X:Type*} [MeasurableSpace X] (m:Measure X)
   {I:ℕ→Type*} [∀ t,Fintype (I t)] [∀ t,Nonempty (I t)]
   (S:(t:ℕ)→I t→Set X) (hS: ∀ t i,MeasurableSet (S t i))
   (v:ℝ≥0∞) (h: ∀ t i,m (S t i)=v)
   (e:ℝ) (b: ∀ᵐ x ∂m,∀ᶠ t in atTop,
     (Nat.card {i:I t // x ∉ S t i}:ℝ)≤Fintype.card (I t)*e):
   ENNReal.ofReal (1-e)*m Set.univ≤v:=by
 classical
 let w t:=ENNReal.ofReal (Fintype.card (I t):ℝ)⁻¹
 let g t i:=(S t i).indicator (fun _=>w t)
 let f t x:= ∑ i,g t i x
 have mg t i:Measurable (g t i):=measurable_const.indicator (hS ..)
 have mf t:Measurable (f t):=Finset.measurable_fun_sum _ (fun i _=>mg t i)
 have pos t:(0:ℝ) < Fintype.card (I t):=Nat.cast_pos.mpr Fintype.card_pos
 have int t: ∫⁻ x,f t x ∂m=v:=by
   unfold f
   rw [lintegral_finsetSum _ (fun i _=>mg t i)]
   simp_rw [g,lintegral_indicator_const (hS ..),h]
   rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
     ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (pos t).le,
     mul_inv_cancel₀ (pos t).ne',ENNReal.ofReal_one,one_mul]
 rw [← lintegral_const]
 have lim:=lintegral_liminf_le (μ:=m) (u:=atTop) mf
 simp_rw [int,liminf_const] at lim
 refine le_trans (lintegral_mono_ae ?_) lim
 filter_upwards [b] with x bx
 refine le_liminf_of_le (h:= ?_)
 filter_upwards [bx] with t ht
 rw [Nat.card_eq_fintype_card] at ht
 let p i:=x ∈ S t i
 change ENNReal.ofReal (1-e) ≤ ∑ i,g t i x
 rw [← Fintype.sum_subtype_add_sum_subtype p]
 apply le_add_right
 have eqw (i:Subtype p):g t i.1 x=w t:=by unfold g;rw [Set.indicator_of_mem i.2]
 simp_rw [eqw]
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
   ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
 apply ENNReal.ofReal_le_ofReal
 rw [← div_eq_mul_inv,le_div_iff₀ (pos t)]
 have eq:=Fintype.sum_subtype_add_sum_subtype p (fun _=>(1:ℝ))
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at eq
 unfold p at *
 linarith
def twist:Bool→GL n ℝ→GL n ℝ
 | false=>id
 | true=>dual

def zone (b:Bool):Set (GL n ℝ):=
 {g | threshold (Fintype.card n)^2≤thick (twist b g)}
lemma measurable_zone (b):MeasurableSet (zone (n:=n) b):=
 measurableSet_le measurable_const (measurable_thick.comp
   (by cases b;exact measurable_id;exact measurable_dual))
variable [Nonempty n]
lemma zone_bound (b:Bool):
   ENNReal.ofReal (1-error (Fintype.card n))*μ (n:=n) Set.univ≤μ (zone (n:=n) b):=by
 let i:n:=Classical.arbitrary _
 let S t (r:Blow.Sample n t):=
   {g | threshold (Fintype.card n)^2≤thick (Blow.A i r*twist b g)}
 have act t (r:Blow.Sample n t):=
   preserving (a:=twist b (Blow.A i r)) (by cases b <;> simp [twist,Blow.abdet_A])
 have eq t (r:Blow.Sample n t):
     S t r=(fun g=>returnTo (twist b (Blow.A i r)*g)) ⁻¹' zone b:=by
   ext g
   cases b
   · simp [S,zone,return_eq,twist,thick_zg]
   · simp only [S,zone,return_eq,twist,Set.mem_ofPred_eq,Set.mem_preimage,thick_dual_zg]
     rw [dual_mul,dual_dual]
 apply fatou_count μ S
 · intro t r
   rw [eq]
   exact (measurable_zone _).preimage (act ..).measurable
 · intro t r
   rw [eq]
   exact (act ..).measure_preimage (measurable_zone _).nullMeasurableSet
 · filter_upwards [μ_supported] with g hg
   have h:twist b g ∈ band:=by
     cases b
     · exact hg.2
     · simpa [band,twist] using band_inv hg.2
   simp only [S,Set.mem_ofPred_eq,not_le]
   exact Blow.rarely h i
lemma radius_eq (d):(radius d:ℝ)=basisFactor d / threshold d:=by
 rw [threshold,div_inv_eq_mul];simp [radius,basisFactor]
private lemma via_radius {d} (hd:0 < d) {t x:ℝ}
   (lo:threshold d ^ 2≤t) (hi:t*x ^ 2≤basisFactor d):x≤radius d:=by
 rw [radius_eq,le_div_iff₀ (threshold_pos d),mul_comm]
 have b:=one_le_basisFactor hd
 apply le_of_sq_le_sq _ (by linarith)
 rw [mul_pow]
 exact (mul_le_mul_of_nonneg_right lo (sq_nonneg x)).trans (hi.trans (by nlinarith))
lemma norm_bound {g:GL n ℝ} (h:g ∈ zone true) (h':g ∈ body):
   ‖g.val‖ ≤ radius (Fintype.card n):=
 via_radius Fintype.card_pos h (isRegion.sub h'.1).1
lemma norm_inv_bound {g:GL n ℝ} (h:g ∈ zone false) (h':g ∈ body):
   ‖g⁻¹.val‖ ≤ radius (Fintype.card n):=
 via_radius Fintype.card_pos h (isRegion.sub h'.1).2
instance:IsFiniteMeasure (μ (n:=n)):=by
 constructor
 have h:=zone_bound (n:=n) true
 rw [μ_apply (zone _)] at h
 have lt:=h.trans_lt ((measure_mono (fun (g:GL n ℝ) (hg:g ∈ zone true ∩ body)=>norm_bound hg.1 hg.2)).trans_lt
   (vol_norm_le_lt_top _))
 have p:0 < 1-error (Fintype.card n):=by
   linarith [error_le (Fintype.card_pos (α:=n))]
 by_contra! ge
 rw [top_le_iff.mp ge,ENNReal.mul_top (ENNReal.ofReal_pos.mpr p).ne'] at lt
 exact lt.false
def core:Set (GL n ℝ):=zone false ∩ zone true ∩ body
lemma measurable_core:MeasurableSet (core (n:=n)):=
 ((measurable_zone _).inter (measurable_zone _)).inter measurable_body
lemma μ_real_pos:0 < (μ (n:=n)).real Set.univ:=
 ENNReal.toReal_pos μ_pos.ne' (measure_ne_top _ _)
lemma inter_high {X:Type*} [MeasurableSpace X] {m:Measure X} [IsFiniteMeasure m]
   {s t:Set X} {e:ℝ} (hs:MeasurableSet s)
   (h:(1-e)*m.real Set.univ≤m.real s)
   (h':(1-e)*m.real Set.univ≤m.real t):
   (1-2*e)*m.real Set.univ≤m.real (s ∩ t):=by
 linarith [measureReal_union_add_inter' (μ:=m) (t:=t) hs,
   measureReal_mono (μ:=m) (Set.subset_univ (s ∪ t))]
lemma core_bound:
   (1-2*error (Fintype.card n))*(μ (n:=n)).real Set.univ ≤
     (μ (n:=n)).real core:=by
 have hi b:(1-error (Fintype.card n))*(μ (n:=n)).real Set.univ ≤
     (μ (n:=n)).real (zone b):=by
   have h:=ENNReal.toReal_mono (measure_ne_top _ _) (zone_bound (n:=n) b)
   rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal
     (by linarith [error_le (Fintype.card_pos (α:=n))])] at h
   exact h
 apply (inter_high (measurable_zone false) (hi false) (hi true)).trans_eq
 simp [Measure.real,μ_apply,core,Set.inter_assoc]
end Frames
-- OAI.NumberTheory.RankCircuits.Frames.Round
namespace Frames
open SPD Matrix MeasureTheory
namespace Round
variable {X I:Type*} [MeasurableSpace X] [Fintype I]
variable (m:Measure X) (c:ℝ)
private def amt (S:Set X):= ⌊c*m.real S⌋₊
private abbrev tickets (S:I→Set X):=(i:I) × Fin (amt m c (S i))
omit [Fintype I] in
private lemma witness {S:I→Set X} (t:tickets m c S):(S t.1).Nonempty:=by
 by_contra h
 have lt:=t.2.isLt
 simp [amt,Set.not_nonempty_iff_eq_empty.mp h] at lt
variable [IsFiniteMeasure m]
private lemma count_upper (hc:0≤c) {S:I→Set X} (hs: ∀ i,MeasurableSet (S i))
   (d:Pairwise (Function.onFun Disjoint S)):
   (Fintype.card (tickets m c S):ℝ)≤c*m.real (⋃ i,S i):=by
 rw [measureReal_iUnion_fintype d hs,Finset.mul_sum,Fintype.card_sigma]
 simp only [Fintype.card_fin,Nat.cast_sum]
 exact Finset.sum_le_sum fun _ _=>Nat.floor_le (mul_nonneg hc measureReal_nonneg)
private lemma count_lower {S:I→Set X} (hs: ∀ i,MeasurableSet (S i))
   (d:Pairwise (Function.onFun Disjoint S)):
   c*m.real (⋃ i,S i) - Fintype.card I≤Fintype.card (tickets m c S):=by
 rw [measureReal_iUnion_fintype d hs,Finset.mul_sum,Fintype.card_sigma]
 simp only [Fintype.card_fin,Nat.cast_sum]
 rw [show (Fintype.card I:ℝ) = ∑ _:I,(1:ℝ) from by simp,← Finset.sum_sub_distrib]
 exact Finset.sum_le_sum fun _ _=>(Nat.sub_one_lt_floor _).le
omit [Fintype I] in
private lemma pack (hc:0≤c) {S:I→Set X} (hs: ∀ i,MeasurableSet (S i))
   {J:Type*} [Fintype J] {B:J→Set X} (hb: ∀ j,MeasurableSet (B j))
   (d:Pairwise (Function.onFun Disjoint B)) (p:J→I)
   {T:X→X} (hT:MeasurePreserving T m m) (sub: ∀ j,B j ⊆ T ⁻¹' S (p j)):
   ∃ f:tickets m c B ↪ tickets m c S,∀ t,(f t).1=p t.1:=by
 classical
 let block i (j: {j // p j=i}):=B j
 have packs i:Nonempty (tickets m c (block i) ↪ Fin (amt m c (S i))):=by
   apply Function.Embedding.nonempty_of_card_le
   rw [Fintype.card_fin]
   apply Nat.le_floor
   apply (count_upper m c hc (S:=block i) (fun _=>hb _)
     (fun _ _ ne=>d (fun e=>ne (Subtype.ext e)))).trans
   apply mul_le_mul_of_nonneg_left _ hc
   rw [← hT.measureReal_preimage (hs i).nullMeasurableSet]
   exact measureReal_mono (Set.iUnion_subset fun j=>by simpa [j.property] using sub j)
 let packAll:((i:I) × tickets m c (block i)) ↪ tickets m c S:=
   ⟨fun t=>⟨t.1,(packs t.1).some t.2⟩,by
     rintro ⟨i,x⟩ ⟨j,y⟩ e
     obtain ⟨rfl,he⟩ :=Sigma.mk.inj_iff.mp e
     exact Sigma.mk.inj_iff.mpr ⟨rfl,heq_of_eq ((packs i).some.injective (eq_of_heq he))⟩⟩
 let forget:((i:I) × tickets m c (block i))→tickets m c B:=
   fun t=>⟨t.2.1.val,t.2.2⟩
 let lift:tickets m c B ↪ ((i:I) × tickets m c (block i)):=
   ⟨fun t=>⟨p t.1,⟨t.1,rfl⟩,t.2⟩,fun _ _ e=>congrArg forget e⟩
 exact ⟨lift.trans packAll,fun _=>rfl⟩
lemma sample {D:Set X} {S:I→Set X} (hs: ∀ i,MeasurableSet (S i))
   (d:Pairwise (Function.onFun Disjoint S)) (cover:(⋃ i,S i)=D)
   (pos:0 < m.real Set.univ) (e:ℝ) (lt:e < 1)
   (high:(1-e)*m.real Set.univ≤m.real D) (N:ℕ):
   ∃ f:Fin N→X,(∀ k,f k ∈ D) ∧ ∀ T:X→X,MeasurePreserving T m m →
     ∃ σ:Equiv.Perm (Fin N),∃ good:Set (Fin N),
       (1-2*e)*N - (Fintype.card I:ℝ)^2≤Nat.card good ∧
       ∀ k ∈ good,∃ x i j,x ∈ S i∧f k ∈ S i∧T x ∈ S j∧f (σ k) ∈ S j:=by
 classical
 let c:=N / m.real Set.univ
 have hc:0≤c:=by unfold c;positivity
 have norm:c*m.real Set.univ=N:=div_mul_cancel₀ _ pos.ne'
 obtain ⟨slot⟩:Nonempty (tickets m c S ↪ Fin N):=by
   apply Function.Embedding.nonempty_of_card_le
   rw [Fintype.card_fin,← Nat.cast_le (α:=ℝ)]
   exact (count_upper m c hc hs d).trans
     ((mul_le_mul_of_nonneg_left (measureReal_mono (Set.subset_univ _)) hc).trans_eq norm)
 have ne:D.Nonempty:=by
   by_contra no
   rw [Set.not_nonempty_iff_eq_empty.mp no,measureReal_empty] at high
   exact (mul_pos (sub_pos.mpr lt) pos).not_ge high
 have assign (t:tickets m c S): ∃ x:D,x.val ∈ S t.1:=by
   obtain ⟨x,h⟩ :=witness m c t
   exact ⟨⟨x,cover ▸ Set.mem_iUnion.mpr ⟨_,h⟩⟩,h⟩
 choose g mem using assign
 let f:Fin N→D:=Function.extend slot g (fun _=>⟨_,ne.choose_spec⟩)
 have fm t:(f (slot t)).val ∈ S t.1:=by
   unfold f;rw [slot.injective.extend_apply];exact mem t
 refine ⟨fun k=>f k,fun k=>(f k).property,?_⟩
 intro T hT
 let B (p:I × I):=S p.1 ∩ T ⁻¹' S p.2
 have hb p:MeasurableSet (B p):=(hs _).inter ((hs _).preimage hT.measurable)
 have uniq {i j} {x} (hi:x ∈ S i) (hj:x ∈ S j):i=j:=
   Classical.byContradiction fun hij=>Set.disjoint_left.mp (d hij) hi hj
 have dj:Pairwise (Function.onFun Disjoint B):=fun _ _ n =>
   Set.disjoint_left.mpr fun _ h k=>n (Prod.ext (uniq h.1 k.1) (uniq h.2 k.2))
 obtain ⟨a,ea⟩ :=pack m c hc hs hb dj Prod.fst (.id m) (fun _=>Set.inter_subset_left)
 obtain ⟨b,eb⟩ :=pack m c hc hs hb dj Prod.snd hT (fun _=>Set.inter_subset_right)
 obtain ⟨σ,hσ⟩ :=Equiv.Perm.exists_extending_pair _ _
   (slot.injective.comp a.injective) (slot.injective.comp b.injective)
 refine ⟨σ,Set.range (a.trans slot),?_,?_⟩
 · have mD:MeasurableSet D:=cover ▸ MeasurableSet.iUnion hs
   have sub:D ∩ T ⁻¹' D ⊆ ⋃ p,B p:=by
     rw [← cover]
     rintro x ⟨h,k⟩
     obtain ⟨i,hi⟩ :=Set.mem_iUnion.mp h
     obtain ⟨j,hj⟩ :=Set.mem_iUnion.mp k
     exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
   have bound:(1-2*e)*N≤c*m.real (⋃ p,B p):=by
     rw [← norm,mul_left_comm]
     apply mul_le_mul_of_nonneg_left _ hc
     apply le_trans _ (measureReal_mono sub)
     apply inter_high mD high
     rwa [hT.measureReal_preimage mD.nullMeasurableSet]
   rw [← Nat.card_congr (Equiv.ofInjective _ (a.trans slot).injective),Nat.card_eq_fintype_card]
   apply le_trans _ (count_lower m c hb dj)
   rw [Fintype.card_prod,Nat.cast_mul,sq]
   exact sub_le_sub bound le_rfl
 · rintro _ ⟨t,rfl⟩
   obtain ⟨x,h⟩ :=witness m c t
   have step:σ (a.trans slot t)=slot (b t):=hσ t
   refine ⟨x,t.1.1,t.1.2,h.1,?_,h.2,?_⟩
   · rw [← ea t];exact fm (a t)
   · rw [step,← eb t];exact fm _
end Round
end Frames
-- OAI.NumberTheory.RankCircuits.Frames.Ensemble
namespace Frames
open SPD Matrix MeasureTheory
variable {n:Type*} [Fintype n] [DecidableEq n]
open scoped Matrix.Norms.Frobenius
def Bounded (g:GL n ℝ):Prop:=
 ‖g.val‖ ≤ radius (Fintype.card n) ∧
 ‖g⁻¹.val‖ ≤ radius (Fintype.card n) ∧
 1/2 ≤ |g.val.det| ∧ |g.val.det| ≤ 2
def slack (d:ℕ):ℝ:=
 d*error d*(1+(radius d:ℝ)^2)
def Follows (a g h:GL n ℝ) (u:GL n ℤ):Prop:=
 ‖(a*g).val - (h*zg u).val‖ ≤ ‖a.val‖ * slack (Fintype.card n) ∧
 ‖(zg u).val‖ ≤ ‖a.val‖ * (radius (Fintype.card n):ℝ)^2
def Ensemble (f:Fin (length (Fintype.card n))→GL n ℝ):Prop:=
 (∀ k,Bounded (f k)) ∧ ∀ a:GL n ℝ,|a.val.det| = 1 →
   ∃ σ:Equiv.Perm (Fin (length (Fintype.card n))),
     ∃ good:Set (Fin (length (Fintype.card n))),
       (1-5*error (Fintype.card n))*length (Fintype.card n)≤Nat.card good ∧
       ∀ k ∈ good,∃ u,Follows a (f k) (f (σ k)) u∧Follows a⁻¹ (f (σ k)) (f k) u⁻¹
private lemma follows_of_close {a g h x y:GL n ℝ} {u:GL n ℤ}
   (hx:Bounded x) (hy:Bounded y)
   (gx: ‖g.val - x.val‖ ≤ (Fintype.card n)*error (Fintype.card n)) (hy': ‖h.val - y.val‖ ≤ (Fintype.card n)*error (Fintype.card n))
   (eq:a*x=y*zg u):
   Follows a g h u:=by
 have e0:=error_pos (Fintype.card n)
 have q: ‖(zg u).val‖ ≤ ‖a.val‖ * (radius (Fintype.card n):ℝ)^2:=by
   rw [← show y⁻¹*(a*x)=zg u by rw [eq];simp,
     Units.val_mul,Units.val_mul]
   calc
     _≤_:=norm_mul_le ..
     _≤radius (Fintype.card n)*(‖a.val‖ * radius (Fintype.card n)):=by
       gcongr
       · exact hy.2.1
       · apply (norm_mul_le ..).trans
         gcongr
         exact hx.1
     _=_:=by ring
 refine ⟨?_,q⟩
 have e:(a*g).val - (h*zg u).val =
     a.val*(g.val - x.val) - (h.val - y.val)*(zg u).val:=by
   rw [mul_sub,sub_mul,← Units.val_mul,← Units.val_mul,eq]
   simp only [Units.val_mul]
   abel
 rw [e]
 calc
   _≤_:=norm_sub_le ..
   _≤_:=add_le_add (norm_mul_le ..) (norm_mul_le ..)
   _ ≤ ‖a.val‖ * ((Fintype.card n)*error (Fintype.card n))+((Fintype.card n)*error (Fintype.card n))*(‖a.val‖ * (radius (Fintype.card n):ℝ)^2):=by
     gcongr
   _=_:=by unfold slack;ring
lemma entry_bound (A:Matrix n n ℝ) (i j:n): |A i j| ≤ ‖A‖ :=by
 apply le_of_sq_le_sq _ (norm_nonneg _)
 rw [sq_abs,frob_sq]
 apply le_trans _ (Finset.single_le_sum _ (Finset.mem_univ i))
 · exact Finset.single_le_sum (fun _ _=>sq_nonneg _) (Finset.mem_univ j)
 · exact fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _
open scoped Borel
variable [Nonempty n]
private lemma bounded {x:GL n ℝ} (h:x ∈ core):Bounded x:=
 ⟨norm_bound h.1.2 h.2,norm_inv_bound h.1.1 h.2,h.2.2⟩
private abbrev Idx (n:Type*) [Fintype n]:=n→n→Fin (bins (Fintype.card n))
private def scaleEntry (g:GL n ℝ) (i j:n):=
 (g.val i j+radius (Fintype.card n)) / error (Fintype.card n)
private def cell (p:Idx n):Set (GL n ℝ):=
 core ∩ {g | ∀ i j,⌊scaleEntry g i j⌋ = ((p i j).val:ℤ)}
private lemma measurable_cell (p:Idx n):MeasurableSet (cell p):=by
 apply measurable_core.inter
 simp only [Int.floor_eq_iff,Set.ofPred_forall]
 refine MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>?_
 apply measurableSet_Ico.preimage (f:=fun g=>scaleEntry g i j)
 apply Continuous.measurable
 unfold scaleEntry
 exact (((continuous_apply (j,i)).comp openEmbedding_ambientVec.continuous).add
   continuous_const).div_const _
private lemma cells_disjoint:Pairwise (Function.onFun Disjoint (cell (n:=n))):=by
 intro p q ne
 apply Set.disjoint_left.mpr
 intro g hp hq
 apply ne
 funext i j
 exact Fin.ext (Int.ofNat_inj.mp ((hp.2 i j).symm.trans (hq.2 i j)))
private lemma cells_union:(⋃ p:Idx n,cell p)=core:=by
 apply (Set.iUnion_subset (fun p=>Set.inter_subset_left)).antisymm
 intro g hg
 have ex (i j:n): ∃ k:Fin (bins (Fintype.card n)),⌊scaleEntry g i j⌋ = (k.val:ℤ):=by
   have e0:=error_pos (Fintype.card n)
   have b:=abs_le.mp ((entry_bound g.val i j).trans (bounded hg).1)
   have low:0 ≤ ⌊scaleEntry g i j⌋:=
     Int.floor_nonneg.mpr (div_nonneg (by linarith) e0.le)
   have high: ⌊scaleEntry g i j⌋ < (bins (Fintype.card n):ℤ):=by
     rw [Int.floor_lt,scaleEntry,div_lt_iff₀ e0,bins]
     push_cast
     have key:(256:ℝ)^(Fintype.card n)*error (Fintype.card n)=1:=by
       rw [error,← mul_pow];norm_num
     rw [add_mul,mul_assoc (2*_),key]
     linarith
   exact ⟨⟨⌊scaleEntry g i j⌋.toNat,by omega⟩,(Int.toNat_of_nonneg low).symm⟩
 choose p h using ex
 exact Set.mem_iUnion.mpr ⟨p,hg,h⟩
private lemma close {p:Idx n} {x y:GL n ℝ} (hx:x ∈ cell p) (hy:y ∈ cell p):
   ‖x.val - y.val‖ ≤ (Fintype.card n)*error (Fintype.card n):=by
 have e0:=error_pos (Fintype.card n)
 apply le_of_sq_le_sq _ (by positivity)
 rw [frob_sq]
 calc
   _ ≤ ∑ _:n,∑ _:n,error (Fintype.card n) ^ 2:=by
     refine Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>?_
     rw [Matrix.sub_apply,sq_le_sq,abs_of_pos e0,abs_le]
     have a:=Int.floor_eq_iff.mp (hx.2 i j)
     have b:=Int.floor_eq_iff.mp (hy.2 i j)
     rw [scaleEntry,le_div_iff₀ e0,div_lt_iff₀ e0] at a b
     constructor <;> linarith
   _=_:=by simp;ring
lemma exists_ensemble: ∃ f:Fin (length (Fintype.card n))→GL n ℝ,Ensemble f:=by
 obtain ⟨f,hf,h⟩ :=Round.sample μ measurable_cell cells_disjoint cells_union μ_real_pos
   (2*error (Fintype.card n)) (by linarith [error_le (Fintype.card_pos (α:=n))]) core_bound (length (Fintype.card n))
 refine ⟨f,fun k=>bounded (hf k),?_⟩
 intro a ha
 obtain ⟨σ,good,mass,wit⟩ :=h _ (preserving (a:=a) ha)
 refine ⟨σ,good,?_,?_⟩
 · have ex:(Fintype.card (Idx n):ℝ)^2=error (Fintype.card n)*length (Fintype.card n):=by
     simp [Idx,← pow_mul,length]
     rw [mul_left_comm,error,← mul_pow]
     norm_num
   rw [ex] at mass
   linarith
 · intro k hk
   obtain ⟨x,i,j,hx,hg,hy,hh⟩ :=wit k hk
   refine ⟨(adjust (a*x))⁻¹,
     follows_of_close (bounded hx.1) (bounded hy.1) (close hg hx) (close hh hy) ?_,
     follows_of_close (bounded hy.1) (bounded hx.1) (close hh hy) (close hg hx) ?_⟩
   · simp [return_eq]
   · simp [return_eq,mul_assoc]
end Frames
-- OAI.NumberTheory.RankCircuits.Grid.Norm
namespace Grid
open Matrix
universe u v w
open scoped Matrix.Norms.Frobenius
variable {n m:Type*} [Fintype n] [Fintype m]
def vnorm (x:n→ℝ):= √(x ⬝ᵥ x)
lemma vnorm_nonneg (x:n→ℝ):0≤vnorm x:=Real.sqrt_nonneg _
lemma vnorm_sq (x:n→ℝ):vnorm x ^ 2=x ⬝ᵥ x:=
 Real.sq_sqrt (Finset.sum_nonneg fun _ _=>mul_self_nonneg _)
lemma dot_le (x y:n→ℝ):x ⬝ᵥ y≤vnorm x*vnorm y:=by
 simpa [vnorm,dotProduct,sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
lemma vnorm_frob (x:n→ℝ):vnorm x = ‖replicateCol Unit x‖ :=by
 apply (sq_eq_sq₀ (vnorm_nonneg _) (norm_nonneg _)).mp
 rw [vnorm_sq,SPD.frob_sq]
 simp [dotProduct,sq]
lemma vnorm_mulVec (A:Matrix m n ℝ) (x:n→ℝ):vnorm (A *ᵥ x) ≤ ‖A‖ * vnorm x:=by
 rw [vnorm_frob,vnorm_frob,replicateCol_mulVec]
 exact frobenius_norm_mul ..
lemma vnorm_neg (x:n→ℝ):vnorm (-x)=vnorm x:=by simp [vnorm]
lemma abs_dot_le (x y:n→ℝ): |x ⬝ᵥ y| ≤ vnorm x*vnorm y:=by
 refine abs_le'.mpr ⟨dot_le ..,?_⟩
 simpa [vnorm_neg] using dot_le (-x) y
lemma vnorm_add (x y:n→ℝ):vnorm (x+y)≤vnorm x+vnorm y:=by
 simp only [vnorm_frob]
 exact norm_add_le ..
lemma vnorm_smul (a:ℝ) (x:n→ℝ):vnorm (a • x) = |a| * vnorm x:=by
 simp only [vnorm_frob]
 exact norm_smul a (replicateCol Unit x)
lemma vnorm_euclidean (x:n→ℝ):vnorm x = ‖WithLp.toLp 2 x‖ :=by
 simpa using vnorm_frob x
lemma vnorm_single [DecidableEq n] (i:n) (a:ℝ):vnorm (Pi.single i a) = |a| :=by
 simp [vnorm,← sq,Real.sqrt_sq_eq_abs]
lemma entry_le_vnorm (x:n→ℝ) (i:n): |x i| ≤ vnorm x:=by
 classical
 simpa [vnorm_single] using abs_dot_le x (Pi.single i 1)
lemma row_le_frob (A:Matrix m n ℝ) (i:m):vnorm (A i) ≤ ‖A‖ :=by
 apply le_of_sq_le_sq _ (norm_nonneg _)
 rw [vnorm_sq,SPD.frob_sq]
 simp only [dotProduct,← sq]
 exact Finset.single_le_sum (fun _ _=>Finset.sum_nonneg fun _ _=>sq_nonneg _)
   (Finset.mem_univ i)
lemma entry_le_frob (A:Matrix m n ℝ) (i:m) (j:n): |A i j| ≤ ‖A‖:=
 (entry_le_vnorm _ _).trans (row_le_frob ..)
lemma vnorm_bound (x:n→ℝ) (b:ℝ) (hb:0≤b) (h: ∀ i,|x i| ≤ b):
   vnorm x ≤ √(Fintype.card n)*b:=by
 apply le_of_sq_le_sq _ (by positivity)
 rw [vnorm_sq,mul_pow,Real.sq_sqrt (by positivity)]
 calc
   _ ≤ ∑ _:n,b^2:=Finset.sum_le_sum fun i _=>by
     rw [← sq];exact sq_le_sq.mpr ((h i).trans (le_abs_self _))
   _=_:=by simp
lemma frob_bound (A:Matrix m n ℝ) (b:ℝ) (hb:0≤b) (h: ∀ i j,|A i j| ≤ b):
   ‖A‖ ≤ √(Fintype.card m)*√(Fintype.card n)*b:=by
 apply le_of_sq_le_sq _ (by positivity)
 rw [SPD.frob_sq,mul_pow,mul_pow,
   Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
 calc
   _ ≤ ∑ _:m,∑ _:n,b^2:=Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _ =>
     sq_le_sq.mpr ((h i j).trans (le_abs_self _))
   _=_:=by simp [mul_assoc]
lemma frob_one [DecidableEq n]: ‖(1:Matrix n n ℝ)‖ = √(Fintype.card n):=by
 apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
 rw [SPD.frob_sq_trace,Real.sq_sqrt (by positivity)]
 simp
end Grid
-- OAI.NumberTheory.RankCircuits.Grid.Real
namespace NSA
open Matrix
universe u v w
variable {I J K:Obj}
def hzv (x:(Arr I (fixed ℤ))):(Arr I (fixed ℝ)):=(by refine (im (ad (ad start I) x) _).pick ?_;rintro ⟨⟨_,I⟩,x⟩;exact Frames.zv x)
def hzm (A:HMatrix I J ℤ):HMatrix I J ℝ:=(by refine (im (ad (ad (ad start I) J) A) _).pick ?_;rintro ⟨⟨⟨_,I⟩,J⟩,A⟩;exact Frames.zm A)
section Cast
@[simp] theorem hzv_apply (x:(Arr I (fixed ℤ))) (i:I):hzv x i=(x i:(fixed ℝ)):=by
 refine (ask (ad (ad (ad start I) x) i) _).use ?_;rintro ⟨⟨⟨_,I⟩,x⟩,i⟩;rfl
@[simp] theorem hzm_apply (A:HMatrix I J ℤ) (i:I) (j:J):
   hzm A i j=(A i j:(fixed ℝ)):=by refine (ask (ad (ad (ad (ad (ad start I) J) A) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,J⟩,A⟩,i⟩,j⟩;rfl
@[simp] theorem hzv_zero:hzv (0:(Arr I (fixed ℤ)))=0:=by
 apply arr_ext;intro i;rw [hzv_apply,Arr.zero_apply,Arr.zero_apply]
 refine (ask start _).use ?_;intro;exact Int.cast_zero
@[simp] theorem hzv_add (x y:(Arr I (fixed ℤ))):hzv (x+y)=hzv x+hzv y:=by
 apply arr_ext;intro i
 rw [hzv_apply,Arr.add_apply,Arr.add_apply,hzv_apply,hzv_apply]
 generalize x i=a;generalize y i=b
 refine (ask (ad (ad start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩;exact Int.cast_add a b
@[simp] theorem hzv_sub (x y:(Arr I (fixed ℤ))):hzv (x-y)=hzv x - hzv y:=by
 apply arr_ext;intro i
 rw [hzv_apply,Arr.sub_apply,Arr.sub_apply,hzv_apply,hzv_apply]
 generalize x i=a;generalize y i=b
 refine (ask (ad (ad start a) b) _).use ?_;rintro ⟨⟨_,a⟩,b⟩;exact Int.cast_sub a b
@[simp] theorem hzv_smul (x:(Arr I (fixed ℤ))) (k:(fixed ℤ)):hzv (k • x)=(k:(fixed ℝ)) • hzv x:=by
 apply arr_ext;intro i;rw [hzv_apply,Arr.smul_apply,Arr.smul_apply,hzv_apply]
 generalize x i=a
 refine (ask (ad (ad start k) a) _).use ?_;rintro ⟨⟨_,k⟩,a⟩;exact Int.cast_mul k a
set_option maxHeartbeats 640000 in
lemma hzv_hmvec [HIdx J] (A:HMatrix I J ℤ) (x:(Arr J (fixed ℤ))):
   hzv (hmvec A x)=hmvec (hzm A) (hzv x):=by refine (askM (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) (idxFin (I:=J)) (HMatrix.finImage here)) (idxDec (I:=J)) (HMatrix.decImage here1)) A (HMatrix.matImage ℤ (prev here2) here2)) x (HMatrix.vecImage ℤ (prev here2))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiJ⟩,deJ⟩,A⟩,x⟩;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;change Matrix I J ℤ at A;change J→ℤ at x;exact Frames.zv_mulVec A x
set_option maxHeartbeats 640000 in
lemma hzm_mul [HIdx J] (A:HMatrix I J ℤ) (B:HMatrix J K ℤ):
   hzm (A*B)=hzm A*hzm B:=by
 refine (askM (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) K ⟨_,constV⟩) (idxFin (I:=J)) (HMatrix.finImage here1)) (idxDec (I:=J)) (HMatrix.decImage here2)) A (HMatrix.matImage ℤ (prev (prev here2)) (prev here2))) B (HMatrix.matImage ℤ (prev (prev here2)) (prev here2))) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,fiJ⟩,deJ⟩,A⟩,B⟩;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;change Matrix I J ℤ at A;change Matrix J K ℤ at B;change Frames.zm (A*B)=Frames.zm A*Frames.zm B;ext;simp [Matrix.mul_apply]
variable [HIdx I]
set_option maxHeartbeats 640000 in
def hzg (g:HGL I ℤ):HGL I ℝ:=(by refine (im (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℤ here2 here1 here)) _ (glImage24 ℝ (prev here2) here2 here1)).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,g⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change GL I ℤ at g;change GL I ℝ;exact Frames.zg g)
set_option maxHeartbeats 640000 in
lemma hm_hzg (g:HGL I ℤ):hm (hzg g)=hzm (hm g):=by refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℤ here2 here1 here)) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,g⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;rfl
set_option maxHeartbeats 640000 in
lemma hzg_mul (g k:HGL I ℤ):hzg (g*k)=hzg g*hzg k:=by refine (askM (ad (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℤ here2 here1 here)) k (glImage24 ℤ (prev here2) here2 here1)) _).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,g⟩,k⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change GL I ℤ at g k;exact map_mul Frames.zg g k
set_option maxHeartbeats 640000 in
@[simp] theorem hzg_inv (g:HGL I ℤ):hzg g⁻¹=(hzg g)⁻¹:=by refine (askM (ad (ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage here1)) g (glImage24 ℤ here2 here1 here)) _).use ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,g⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change GL I ℤ at g;exact map_inv Frames.zg g
end Cast
open ShelfModel Transfer Transfer.Prog
private lemma liftVec25 {Γ:Type u} {D:Context Γ} {S:Obj.{v}} {s:Γ→Type v}
   {A B E:Type} {op:A→B→E} {x:Arr S (fixed A)} {y:Arr S (fixed B)}
   {f:∀ t,s t→A} {g:∀ t,s t→B}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→A) f) (hy:Val D y (a:=fun t=>s t→B) g):
   Val D (arrLift op x y) (a:=fun t=>s t→E) (fun t i=>op (f t i) (g t i)):=
 ⟨fun h=>rep_arrLift (hs.get h) op (hx.get h) (hy.get h)⟩
private lemma le25 {Γ:Type u} {D:Context Γ} {x y:Hy ℝ} {f g:Γ→ℝ}
   (hx:Val D x (a:=fun _=>ℝ) f) (hy:Val D y (a:=fun _=>ℝ) g):
   Rel D (x≤y) (fun t=>f t≤g t):=⟨fun h=>ple (hx.get h) (hy.get h)⟩
private lemma fill25 {Γ:Type u} {D:Context Γ} {S:Obj.{v}} {s:Γ→Type v}
   {x:Hy ℝ} {f:Γ→ℝ} (hs:Val D S s) (hx:Val D x (a:=fun _=>ℝ) f):
   Val D (iconst S x) (a:=fun t=>s t→ℝ) (fun t _=>f t):=
 ⟨fun h=>rep_iconst (hs.get h) (rep_std _ ℝ) (hx.get h)⟩
private lemma mag25 {Γ:Type u} {D:Context Γ} {x:Hy ℝ} {f:Γ→ℝ}
   (h:Val D x (a:=fun _=>ℝ) f):
   Val D |x| (a:=fun _=>ℝ) (fun t=>|f t|):=
 ⟨fun w=>pmax (h.get w) (pn (h.get w))⟩
private lemma index25 {Γ:Type u} {D:Context Γ} {S:Obj.{v}} {s:Γ→Type v}
   {x:Arr S (fixed ℝ)} {i:S} {f:∀ t,s t→ℝ} {g:∀ t,s t}
   (hs:Val D S s) (hx:Val D x (a:=fun t=>s t→ℝ) f) (hi:Val D i (a:=s) g):
   Val D (x i) (a:=fun _=>ℝ) (fun t=>f t (g t)):=
 ⟨fun h=>rep_ieval (hs.get h) (rep_std _ ℝ) (hx.get h) (hi.get h)⟩
private lemma cell25 {Γ:Type u} {D:Context Γ} {S:Obj.{v}} {T:Obj.{w}} {s:Γ→Type v} {t:Γ→Type w}
   {A:HMatrix S T ℝ} {i:S} {j:T} {F:∀ z,Matrix (s z) (t z) ℝ} {g:∀ z,s z} {h:∀ z,t z}
   (hs:Val D S s) (ht:Val D T t) (ha:Val D A (a:=fun z=>Matrix (s z) (t z) ℝ) F)
   (hi:Val D i (a:=s) g) (hj:Val D j (a:=t) h):
   Val D (A i j) (a:=fun _=>ℝ) (fun z=>F z (g z) (h z)):=
 dataV (pushV (pushV (pushV (pushV (pushV emptyV hs) ht) ha) hi) hj)
private lemma table25 {Γ:Type u} {D:Context Γ} {S:Obj.{v}} {T:Obj.{w}} {s:Γ→Type v} {t:Γ→Type w}
   {A:HMatrix S T ℝ} {b:Hy ℝ} {F:∀ z,Matrix (s z) (t z) ℝ} {c:Γ→ℝ}
   (hs:Val D S s) (ht:Val D T t) (ha:Val D A (a:=fun z=>Matrix (s z) (t z) ℝ) F)
   (hb:Val D b (a:=fun _=>ℝ) c):Rel D (∀ i j,|A i j|≤b) (fun z=>∀ i j,|F z i j|≤c z):=
 everyV (q:=fun z=>∀ j,|F z.1 z.2 j|≤c z.1) hs fun i=>
 everyV (q:=fun z=>|F z.1.1 z.1.2 z.2|≤c z.1.1) (prev ht) fun j=>
  le25 (mag25 (cell25 (prev (prev hs)) (prev (prev ht)) (prev (prev ha)) here1 here)) (prev (prev hb))
open OAI.NumberTheory.RankCircuits.NSA.Pin21 renaming prev→w5,pushV→p5,here2→j5,here1→h5,emptyV→e5
private abbrev vx25 (I:Obj) [HIdx I]:=ad (ad (ad start I ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here)) (idxDec (I:=I)) (HMatrix.decImage h5)
private abbrev mm25 (I J:Obj) [HIdx I] [HIdx J]:=ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage h5)) (idxDec (I:=I)) (HMatrix.decImage j5)) (idxFin (I:=J)) (HMatrix.finImage j5)) (idxDec (I:=J)) (HMatrix.decImage (w5 j5))
variable [HIdx I] [HIdx J] [HIdx K]
open scoped Matrix.Norms.Frobenius
def hfrob (A:HMatrix I J ℝ):(fixed ℝ):=(by refine (im (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) _ ⟨_,constV⟩).pick ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;change Matrix I J ℝ at A;exact ‖A‖)
def hvnorm (x:(Arr I (fixed ℝ))):(fixed ℝ):=(by refine (im (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) _ ⟨_,constV⟩).pick ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change I→ℝ at x;exact Grid.vnorm x)
set_option maxHeartbeats 780000 in
lemma hfrob_nonneg (A:HMatrix I J ℝ):0≤hfrob A:=by refine (askM (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) _ (by constructor;apply le25;exact constV;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact norm_nonneg _
set_option maxHeartbeats 780000 in
lemma hvnorm_nonneg (x:(Arr I (fixed ℝ))):0≤hvnorm x:=by
 refine (askM (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) _ (by constructor;apply le25;exact constV;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 j5)) j5) h5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.vnorm_nonneg _
set_option maxHeartbeats 780000 in
@[simp] theorem hfrob_zero:hfrob (0:HMatrix I J ℝ)=0:=by refine (askM (mm25 I J) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5) here;apply dataD;exact p5 (p5 e5 (w5 (w5 (w5 j5)))) (w5 (w5 j5));rfl;rfl;rfl;rfl;exact constV)).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;simp
set_option maxHeartbeats 780000 in
@[simp] theorem hvnorm_zero:hvnorm (0:(Arr I (fixed ℝ)))=0:=by
 refine (askM (vx25 I) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 e5 j5) h5) here;apply fill25;exact j5;exact constV;rfl;rfl;exact constV)).use ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change Grid.vnorm (0:I→ℝ)=0;simp [Grid.vnorm]
set_option maxHeartbeats 780000 in
@[simp] theorem hfrob_neg (A:HMatrix I J ℝ):hfrob (-A)=hfrob A:=by refine (askM (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5;apply dataD;exact p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) here;rfl;rfl;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;simp
set_option maxHeartbeats 780000 in
@[simp] theorem hvnorm_neg (x:(Arr I (fixed ℝ))):hvnorm (-x)=hvnorm x:=by
 refine (askM (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 j5)) j5) h5;apply liftVec25;exact (w5 j5);exact here;exact here;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 j5)) j5) h5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.vnorm_neg x
set_option maxHeartbeats 780000 in
lemma hvnorm_add (x y:(Arr I (fixed ℝ))):hvnorm (x+y)≤hvnorm x+hvnorm y:=by
 refine (askM (ad (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) y (HMatrix.vecImage ℝ (w5 j5))) _ (by constructor;apply le25;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5;apply liftVec25;exact (w5 (w5 j5));exact h5;exact here;rfl;rfl;apply mapV₂;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.vnorm_add x y
set_option maxHeartbeats 780000 in
@[simp] theorem hfrob_htrans (A:HMatrix I J ℝ):hfrob (htrans A)=hfrob A:=by
 refine (askM (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 j5)))) (w5 (w5 (w5 (w5 j5))))) j5) h5) (w5 (w5 j5))) (w5 j5);apply dataD;exact p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) here;rfl;rfl;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact frobenius_norm_transpose _
set_option maxHeartbeats 780000 in
lemma hfrob_add (A B:HMatrix I J ℝ):hfrob (A+B)≤hfrob A+hfrob B:=by
 refine (askM (ad (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) B (HMatrix.matImage ℝ (w5 (w5 (w5 (w5 j5)))) (w5 (w5 (w5 j5))))) _ (by constructor;apply le25;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) h5) here;rfl;rfl;rfl;rfl;apply mapV₂;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩,B⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact norm_add_le ..
set_option maxHeartbeats 780000 in
lemma hfrob_smul (a:(fixed ℝ)) (A:HMatrix I J ℝ):
   hfrob (a • A) = |a| * hfrob A:=by refine (askM (ad (ad (mm25 I J) a ⟨_,constV⟩) A (HMatrix.matImage ℝ (w5 (w5 (w5 (w5 j5)))) (w5 (w5 (w5 j5))))) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) h5) here;rfl;rfl;rfl;rfl;apply mapV₂;apply mag25;exact h5;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,a⟩,A⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact norm_smul ..
set_option maxHeartbeats 780000 in
lemma hvnorm_smul (a:(fixed ℝ)) (x:(Arr I (fixed ℝ))):
   hvnorm (a • x) = |a| * hvnorm x:=by refine (askM (ad (ad (vx25 I) a ⟨_,constV⟩) x (HMatrix.vecImage ℝ (w5 j5))) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5;apply liftVec25;exact (w5 (w5 j5));apply fill25;exact (w5 (w5 j5));exact h5;exact here;rfl;rfl;apply mapV₂;apply mag25;exact h5;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,a⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.vnorm_smul a x
set_option maxHeartbeats 780000 in
lemma hfrob_mul (A:HMatrix I J ℝ) (B:HMatrix J K ℝ):
   hfrob (A*B)≤hfrob A*hfrob B:=by refine (askM (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) K ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage j5)) (idxDec (I:=I)) (HMatrix.decImage (w5 j5))) (idxFin (I:=J)) (HMatrix.finImage (w5 j5))) (idxDec (I:=J)) (HMatrix.decImage (w5 (w5 j5)))) (idxFin (I:=K)) (HMatrix.finImage (w5 (w5 j5)))) (idxDec (I:=K)) (HMatrix.decImage (w5 (w5 (w5 j5))))) A (HMatrix.matImage ℝ (w5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 (w5 j5))))))) B (HMatrix.matImage ℝ (w5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 (w5 j5))))))) _ (by constructor;apply le25;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 j5))))))))) (w5 (w5 (w5 (w5 (w5 (w5 j5))))))) (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 j5)) j5;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 j5))))))))) (w5 (w5 (w5 (w5 (w5 (w5 (w5 j5)))))))) (w5 (w5 (w5 (w5 (w5 (w5 j5))))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) h5) here;rfl;rfl;rfl;rfl;apply mapV₂;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 j5))))))))) (w5 (w5 (w5 (w5 (w5 (w5 (w5 j5)))))))) (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) h5;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 (w5 (w5 j5)))))))) (w5 (w5 (w5 (w5 (w5 (w5 j5))))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,K⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,fiK⟩,deK⟩,A⟩,B⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;letI:Fintype K:=fiK;letI:DecidableEq K:=deK;exact frobenius_norm_mul ..
set_option maxHeartbeats 780000 in
lemma hvnorm_hmvec (A:HMatrix I J ℝ) (x:(Arr J (fixed ℝ))):
   hvnorm (hmvec A x)≤hfrob A*hvnorm x:=by
 refine (askM (ad (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) x (HMatrix.vecImage ℝ (w5 (w5 (w5 j5))))) _ (by constructor;apply le25;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5));apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 j5)) j5) h5) here;rfl;rfl;rfl;rfl;apply mapV₂;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact Grid.vnorm_mulVec ..
set_option maxHeartbeats 780000 in
lemma hvnorm_sq (x:(Arr I (fixed ℝ))):
   hvnorm x ^ 2=hdot x x:=by refine (askM (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) _ (by constructor;apply eqV;apply mapV;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 j5)) j5) h5) here;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 e5 (w5 j5)) j5) h5) here) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.vnorm_sq _
set_option maxHeartbeats 780000 in
lemma abs_hdot_le (x y:(Arr I (fixed ℝ))): |hdot x y| ≤ hvnorm x*hvnorm y:=by
 refine (askM (ad (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) y (HMatrix.vecImage ℝ (w5 j5))) _ (by constructor;apply le25;apply mag25;apply dataD;exact p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) h5) here;rfl;rfl;apply mapV₂;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) here;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,y⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.abs_dot_le ..
set_option maxHeartbeats 780000 in
lemma hvnorm_hrow (A:HMatrix I J ℝ) (i:I):hvnorm (hrow A i)≤hfrob A:=by
 refine (askM (ad (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) i ⟨_,(w5 (w5 (w5 (w5 j5))))⟩) _ (by constructor;apply le25;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 j5))))) (w5 j5)) j5;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) h5) here;rfl;rfl;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩,i⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact Grid.row_le_frob ..
set_option maxHeartbeats 780000 in
lemma hvnorm_hcol (A:HMatrix I J ℝ) (j:J):hvnorm (hcol A j)≤hfrob A:=by
 refine (askM (ad (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) j ⟨_,(w5 (w5 (w5 j5)))⟩) _ (by constructor;apply le25;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5));apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) h5) here;rfl;rfl;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩,j⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact (Grid.row_le_frob Aᵀ j).trans_eq (frobenius_norm_transpose _)
set_option maxHeartbeats 780000 in
lemma entry_le_hfrob (A:HMatrix I J ℝ) (i:I) (j:J): |A i j| ≤ hfrob A:=by
 refine (askM (ad (ad (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) i ⟨_,(w5 (w5 (w5 (w5 j5))))⟩) j ⟨_,(w5 (w5 (w5 (w5 j5))))⟩) _ (by constructor;apply le25;apply mag25;apply dataD;exact p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 (w5 j5))))))) (w5 (w5 (w5 (w5 (w5 j5)))))) j5) h5) here;rfl;rfl;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 (w5 j5))))))) (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩,i⟩,j⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;exact Grid.entry_le_frob ..
set_option maxHeartbeats 780000 in
lemma entry_le_hvnorm (x:(Arr I (fixed ℝ))) (i:I): |x i| ≤ hvnorm x:=by
 refine (askM (ad (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) i ⟨_,(w5 j5)⟩) _ (by constructor;apply le25;apply mag25;apply index25;exact (w5 (w5 j5));exact h5;exact here;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl)).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,i⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.entry_le_vnorm ..
set_option maxHeartbeats 780000 in
lemma hvnorm_hsingle (i:I) (a:(fixed ℝ)):hvnorm (hsingle i a) = |a| :=by
 refine (askM (ad (ad (vx25 I) i ⟨_,j5⟩) a ⟨_,constV⟩) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5;apply dataD;exact p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) h5) here;rfl;rfl;rfl;rfl;apply mag25;exact here)).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,i⟩,a⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;exact Grid.vnorm_single ..
set_option maxHeartbeats 780000 in
lemma hfrob_one:hfrob (1:HMatrix I I ℝ)=hsqrt (hcard I):=by
 refine (askM (vx25 I) _ (by constructor;apply eqV;apply dataD;apply p5;exact p5 (p5 (p5 (p5 (p5 (p5 e5 j5) j5) h5) here) h5) here;apply dataD;exact p5 (p5 (p5 e5 j5) h5) here;rfl;rfl;rfl;rfl;apply dataD;apply p5;apply e5;apply mapV;apply dataD;exact p5 e5 j5;rfl;rfl;rfl;rfl)).use ?_;rintro ⟨⟨⟨_,I⟩,fiI⟩,deI⟩;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change ‖(1:Matrix I I ℝ)‖=Real.sqrt (Nat.card I)
 rw [Grid.frob_one,Nat.card_eq_fintype_card]
set_option maxHeartbeats 780000 in
lemma hvnorm_bound (x:(Arr I (fixed ℝ))) {b:(fixed ℝ)} (hb:0≤b) (h: ∀ i,|x i| ≤ b):
   hvnorm x≤hsqrt (hcard I)*b:=by
 revert hb;revert h;refine (askM (ad (ad (vx25 I) x (HMatrix.vecImage ℝ j5)) b ⟨_,constV⟩) _ (by constructor;apply impV;apply everyV (p:=fun i:I=>|x i|≤b) (w5 (w5 j5));intro i;apply laterV;apply le25;apply mag25;apply index25;exact (w5 (w5 (w5 j5)));exact j5;exact here;exact h5;rfl;apply impV;apply le25;exact constV;exact here;apply le25;apply dataD;exact p5 (p5 (p5 (p5 e5 (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl;apply mapV₂;apply dataD;apply p5;apply e5;apply mapV;apply dataD;exact p5 e5 (w5 (w5 j5));rfl;rfl;rfl;rfl;exact here)).use ?_;rintro ⟨⟨⟨⟨⟨_,I⟩,fiI⟩,deI⟩,x⟩,b⟩ h hb;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;change Grid.vnorm x≤Real.sqrt (Nat.card I)*b
 rw [Nat.card_eq_fintype_card]
 exact Grid.vnorm_bound _ _ hb h
set_option maxHeartbeats 1700000 in
lemma hfrob_bound (A:HMatrix I J ℝ) {b:(fixed ℝ)} (hb:0≤b) (h: ∀ i j,|A i j| ≤ b):
   hfrob A≤hsqrt (hcard I)*hsqrt (hcard J)*b:=by
 revert hb;revert h;refine (askM (ad (ad (mm25 I J) A (HMatrix.matImage ℝ (w5 (w5 (w5 j5))) (w5 (w5 j5)))) b ⟨_,constV⟩) _ (by constructor;apply impV;apply table25;exact (w5 (w5 (w5 (w5 (w5 j5)))));exact (w5 (w5 (w5 (w5 j5))));exact h5;exact here;apply impV;apply le25;exact constV;exact here;apply le25;apply dataD;exact p5 (p5 (p5 (p5 (p5 (p5 (p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))))) (w5 (w5 (w5 (w5 j5))))) (w5 (w5 (w5 j5)))) (w5 (w5 j5))) (w5 j5)) j5) h5;rfl;rfl;apply mapV₂;apply mapV₂;apply dataD;apply p5;apply e5;apply mapV;apply dataD;exact p5 e5 (w5 (w5 (w5 (w5 (w5 j5)))));rfl;rfl;rfl;rfl;apply dataD;apply p5;apply e5;apply mapV;apply dataD;exact p5 e5 (w5 (w5 (w5 (w5 j5))));rfl;rfl;rfl;rfl;exact here)).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩,b⟩ h hb;letI:Fintype I:=fiI;letI:DecidableEq I:=deI;letI:Fintype J:=fiJ;letI:DecidableEq J:=deJ;change Matrix I J ℝ at A;change ‖A‖ ≤ Real.sqrt (Nat.card I)*Real.sqrt (Nat.card J)*b
 rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
 exact Grid.frob_bound _ _ hb h
end NSA
-- OAI.NumberTheory.RankCircuits.Freeze.Frames
namespace Igneous
open NSA Growth ScaleSeq
open Matrix
open scoped Matrix.Norms.Frobenius
namespace Rack
variable (r:Rack)
open Classical Frames
private lemma hasFrame (p:0 < r.markers):
   ∃ f:r.Tile→GL r.Marker ℝ,Ensemble f:=by
 have:Nonempty r.Marker:=⟨⟨0,p⟩⟩
 exact exists_ensemble
def frame:r.Tile→GL r.Marker ℝ:=
 if p:0 < r.markers then (r.hasFrame p).choose else fun _=>1
private lemma frame_spec (p:0 < r.markers):Ensemble r.frame:=by
 rw [frame,dite_eq_left p];exact (r.hasFrame p).choose_spec
private def ShiftOk (a:GL r.Marker ℝ) (perm:Equiv.Perm r.Tile)
   (good:Set r.Tile) (u:r.Tile→GL r.Marker ℤ):Prop:=
 (1-5*error (Fintype.card r.Marker))*r.tileCount≤Nat.card good ∧
 ∀ k,if k ∈ good then
     Follows a (r.frame k) (r.frame (perm k)) (u k) ∧
     Follows a⁻¹ (r.frame (perm k)) (r.frame k) (u k)⁻¹
   else u k=1
private lemma exists_shift (a:GL r.Marker ℝ):
   ∃ perm good u,0 < r.markers → |a.val.det| = 1→ShiftOk r a perm good u:=by
 by_cases h:0 < r.markers ∧ |a.val.det| = 1
 · obtain ⟨perm,good,dens,hu⟩:=(frame_spec r h.1).2 a h.2
   change Set r.Tile at good
   change Equiv.Perm r.Tile at perm
   change ∀ k:r.Tile,k ∈ good→_ at hu
   refine ⟨perm,good,(fun k=>if hk:k ∈ good then (hu k hk).choose else 1),
     fun _ _=>⟨dens,fun k=>?_⟩⟩
   dsimp only
   by_cases hk:k ∈ good
   · rw [ite_eq_left hk,dite_eq_left hk];exact (hu k hk).choose_spec
   · rw [ite_eq_right hk,dite_eq_right hk]
 · exact ⟨1,∅,fun _=>1,fun p q=>(h ⟨p,q⟩).elim⟩
def framePerm (a:GL r.Marker ℝ):Equiv.Perm r.Tile:=
 (r.exists_shift a).choose
def frameGood (a:GL r.Marker ℝ):Set r.Tile:=
 (r.exists_shift a).choose_spec.choose
def frameU (a:GL r.Marker ℝ):r.Tile→GL r.Marker ℤ:=
 (r.exists_shift a).choose_spec.choose_spec.choose
private lemma shift_ok {a:GL r.Marker ℝ} (p:0 < r.markers) (det: |a.val.det| = 1):
   ShiftOk r a (r.framePerm a) (r.frameGood a) (r.frameU a):=
 (r.exists_shift a).choose_spec.choose_spec.choose_spec p det
end Rack
section
def frame:(Arr Tile (HGL Marker ℝ)):=(by refine (im (ad start rack) _).pick ?_;rintro ⟨_,rk⟩;exact rk.frame)
def framePerm (a:HGL Marker ℝ):HPerm Tile:=
 (by refine (im (ad (ad start rack) a) _).pick ?_;rintro ⟨⟨_,rk⟩,a⟩;exact rk.framePerm a)
def frameGood (a:HGL Marker ℝ):IPred Tile:=
 (by refine (im (ad (ad start rack) a) _).pick ?_;rintro ⟨⟨_,rk⟩,a⟩;exact fun k=>k∈rk.frameGood a)
def frameU (a:HGL Marker ℝ):(Arr Tile (HGL Marker ℤ)):=
 (by refine (im (ad (ad start rack) a) _).pick ?_;rintro ⟨⟨_,rk⟩,a⟩;exact rk.frameU a)
def framePrecision:(fixed ℝ):=hexp m
end
lemma framePrecision_lower:
   0 < framePrecision∧OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (expJ 10000) (1) (framePrecision):=by
 unfold framePrecision expJ
 rw [show 10000+1=10001 from rfl]
 have mp:0 < m:=pow_pos (Q_pos _) _
 have a:Q 500≤m:=le_self_pow₀ (qlow _) (by decide)
 have b:Much 2 1 m:=(Q_large 500).2.trans_grow (bn (Q_pos _).le a)
 have c:Much 2 (J ^ 10001) m:=by
   intro h
   exact Q_gap (by decide:200 < 500)
     (((bn (Q_pos 500).le a).trans (Grow.weaken h)).trans ((selfB J).power 10001))
 exact ⟨(bigExp mp b).1,expGap c mp b⟩
lemma frame_bounds (k:Tile):
   hfrob (hm (frame k))≤frameRadius ∧
   hfrob (hm (frame k)⁻¹)≤frameRadius ∧
   1/2 ≤ |hdet (hm (frame k))| ∧ |hdet (hm (frame k))| ≤ 2:=by
 have p:=markerCount_pos
 revert p;refine (ask (ad (ad start rack) k) _).use ?_;rintro ⟨⟨_,rk⟩,k⟩ p
 have h:=(Rack.frame_spec _ p).1 k
 unfold Frames.Bounded Rack.Marker at h
 rw [Fintype.card_fin] at h
 exact h
private def ferr:(fixed ℝ):=(by refine (im (ad start markerCount) _).pick ?_;rintro ⟨_,mrk⟩;exact Frames.error mrk)
private def fslack:(fixed ℝ):=(by refine (im (ad start markerCount) _).pick ?_;rintro ⟨_,mrk⟩;exact Frames.slack mrk)
private lemma ferr_bound:0≤ferr∧ferr≤framePrecision⁻¹ ^ 2:=by
 rw [framePrecision,←markerCount_cast]
 have l:=hlog_two.1
 revert l;refine (ask (ad start markerCount) _).use ?_;rintro ⟨_,mrk⟩ l
 constructor
 · exact (Frames.error_pos _).le
 · change Frames.error mrk≤(Real.exp (mrk:ℝ))⁻¹ ^ 2
   rw [Frames.error,show ∀ k:ℕ,Real.exp k=Real.exp 1 ^ k from
     fun k=>by rw [←Real.exp_nat_mul,mul_one],←inv_pow,pow_right_comm]
   gcongr
   rw [one_div,inv_pow]
   apply inv_anti₀ (by positivity)
   norm_cast at l
   have a:Real.exp 1≤2*2:=by
     rw [←Real.le_log_iff_exp_le (by norm_num),Real.log_mul (by norm_num) (by norm_num)]
     linarith
   have:=pow_le_pow_left₀ (Real.exp_pos 1).le a 2
   linarith
private lemma fslack_bound:fslack≤framePrecision⁻¹:=by
 have:fslack=markerCount*ferr*(1+frameRadius ^ 2):=by
   refine (ask (ad start markerCount) _).use ?_;rintro ⟨_,mrk⟩;rfl
 rw [this,markerCount_cast]
 have p:=framePrecision_lower.1
 have z:Bnd (expJ 10000) frameRadius:=
   (pu 501 _).down (zero_le_one.trans frameRadius_bound.1) frameRadius_bound.2
 have u:Bnd (expJ 10000) 1:=Grow.rfl
 have b:m*(1+frameRadius ^ 2)≤framePrecision:=
   ((((pu 500 _).power 1000).times (u.plus (z.power 2))).drop p framePrecision_lower.2).le
 calc
   _=m*(1+frameRadius ^ 2)*ferr:=by ring
   _≤framePrecision*(framePrecision⁻¹ ^ 2):=mul_le_mul b ferr_bound.2 ferr_bound.1 p.le
   _=_:=by field_simp
variable {a:HGL Marker ℝ}
lemma frame_volume (det: |hdet (hm a)| = 1):
   (1 - framePrecision⁻¹)*tileCount≤hcard (ISub (frameGood a)):=by
 apply le_trans (b:=(1 - 5*ferr)*tileCount)
 · have:(0:(fixed ℝ))≤tileCount:=by refine (ask (ad start tileCount) _).use ?_;rintro ⟨_,nTl⟩;positivity
   have b:Bnd (expJ 10000) 5:=by simpa using smallNat _ 5
   have f:=framePrecision_lower
   apply mul_le_mul_of_nonneg_right _ this
   apply sub_le_sub_left
   calc
     _≤framePrecision*(framePrecision⁻¹ ^ 2):=
       mul_le_mul (b.drop f.1 f.2).le ferr_bound.2 ferr_bound.1 f.1.le
     _=_:=by have:0 < framePrecision:=f.1;field_simp
 · have p:=markerCount_pos
   revert p det;refine (ask (ad (ad start rack) a) _).use ?_;rintro ⟨⟨_,rk⟩,a⟩ det p
   have h:=(Rack.shift_ok rk (a:=a) p det).1
   unfold Rack.Marker at h
   rw [Fintype.card_fin] at h
   exact h
lemma frameU_bad (det: |hdet (hm a)| = 1) {k:Tile} (hk:k ∉ frameGood a):
   frameU a k=1:=by
 have p:=markerCount_pos
 revert p det hk;refine (ask (ad (ad (ad start rack) a) k) _).use ?_;rintro ⟨⟨⟨_,rk⟩,a⟩,k⟩ det hk p
 have h:=(Rack.shift_ok rk (a:=a) p det).2 k
 rw [ite_eq_right] at h
 swap;exact hk
 exact h
def FrameClose (a:HGL Marker ℝ) (k k':Tile) (u:HGL Marker ℤ):Prop:=
 hfrob (hm (a*frame k) - hm (frame k' * hzg u)) ≤
   hfrob (hm a)*framePrecision⁻¹ ∧
 hfrob (hm (hzg u))≤hfrob (hm a)*frameRadius ^ 2
private def fd25 (a g h:HGL Marker ℝ) (u:HGL Marker ℤ):Prop:=
 pred (ad (ad (ad (ad (ad start markerCount) a) g) h) u)
 (by rintro ⟨⟨⟨⟨⟨_,n⟩,a⟩,g⟩,h⟩,u⟩;exact Frames.Follows a g h u)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 420000 in
private lemma fb25 {g h:HGL Marker ℝ} {u:HGL Marker ℤ} (f:fd25 a g h u):
   hfrob (hm (a*g)-hm (h*hzg u))≤hfrob (hm a)*fslack ∧
   hfrob (hm (hzg u))≤hfrob (hm a)*frameRadius^2:=by
 revert f
 refine (askM (ad (ad (ad (ad (ad start markerCount) a) g) h) u) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,n⟩,a⟩,g⟩,h⟩,u⟩ f
 change Frames.Follows (n:=Fin n) a g h u at f
 unfold Frames.Follows at f
 rw [Fintype.card_fin] at f
 exact f
private lemma fc25 {k l:Tile} {u:HGL Marker ℤ}
   (f:fd25 a (frame k) (frame l) u):FrameClose a k l u:=
 ⟨(fb25 f).1.trans (mul_le_mul_of_nonneg_left fslack_bound (hfrob_nonneg _)),(fb25 f).2⟩
set_option maxHeartbeats 350000 in
lemma frameClose (det: |hdet (hm a)| = 1) {k:Tile} (hk:k ∈ frameGood a):
   FrameClose a k (framePerm a k) (frameU a k) ∧
   FrameClose a⁻¹ (framePerm a k) k (frameU a k)⁻¹:=by
 suffices fd25 a (frame k) (frame (framePerm a k)) (frameU a k) ∧
   fd25 a⁻¹ (frame (framePerm a k)) (frame k) (frameU a k)⁻¹ from ⟨fc25 this.1,fc25 this.2⟩
 have p:=markerCount_pos
 revert det hk p;refine (askM (ad (ad (ad start rack) a) k) _).use ?_
 rintro ⟨⟨⟨_,rk⟩,a⟩,k⟩ det hk p
 have h:=(Rack.shift_ok rk (a:=a) p det).2 k
 rw [ite_eq_left hk] at h
 exact h
lemma frameU_bounds (det: |hdet (hm a)| = 1) (k:Tile):
   hfrob (hm (hzg (frameU a k)))≤hfrob (hm a)*frameRadius ^ 2+m ∧
   hfrob (hm (hzg (frameU a k)⁻¹))≤hfrob (hm a⁻¹)*frameRadius ^ 2+m:=by
 by_cases hk:k ∈ frameGood a
 · have p:0≤m:=(pow_pos (Q_pos _) _).le
   exact ⟨(frameClose det hk).1.2.trans (le_add_of_nonneg_right p),
     (frameClose det hk).2.2.trans (le_add_of_nonneg_right p)⟩
 rw [frameU_bad det hk,inv_one,show hzg (1:HGL Marker ℤ)=1 by refine (ask (ad start markerCount) _).use ?_;rintro ⟨_,mrk⟩;simp,
   hm_one,hfrob_one]
 have b:hsqrt (hcard Marker)≤m:=by
   rw [←markerCount_cast]
   have p:=markerCount_pos
   revert p;refine (ask (ad start markerCount) _).use ?_;rintro ⟨_,mrk⟩ p
   rw [Nat.card_fin]
   rw [Real.sqrt_le_iff]
   have u:(1:ℝ)≤mrk:=by exact_mod_cast (show 1≤mrk from p)
   exact ⟨by positivity,le_self_pow₀ u (by decide)⟩
 exact ⟨b.trans (le_add_of_nonneg_left (mul_nonneg (hfrob_nonneg _) (sq_nonneg _))),
   b.trans (le_add_of_nonneg_left (mul_nonneg (hfrob_nonneg _) (sq_nonneg _)))⟩
end Igneous
-- OAI.NumberTheory.RankCircuits.Marker.Magnitude
namespace NSA
open Growth
open Matrix hiding mul_inv_rev
namespace MatTrop
variable {I J:Obj} [HIdx I] [HIdx J]
lemma hfrob_onegl:hfrob (hm (1:HGL I ℝ))=hsqrt (hcard I):=by
 rw [hm_one,hfrob_one]
lemma hfrob_mulgl (g k:HGL I ℝ):
   hfrob (hm (g*k))≤hfrob (hm g)*hfrob (hm k):=by
 rw [hm_mul];exact hfrob_mul ..
lemma hfrob_sub (A B:HMatrix I J ℝ):
   hfrob (A-B)≤hfrob A+hfrob B:=by
 rw [sub_eq_add_neg]
 exact (hfrob_add ..).trans_eq (by rw [hfrob_neg])
lemma hvnorm_sub (x y:(Arr I (fixed ℝ))):hvnorm (x-y)≤hvnorm x+hvnorm y:=by
 rw [sub_eq_add_neg]
 exact (hvnorm_add ..).trans_eq (by rw [hvnorm_neg])
end MatTrop
open MatTrop
variable {I:Obj} [HIdx I]
def Mild (G:Scale) (g:HGL I ℝ):Prop:=
 G.Mod (hfrob (hm g))∧G.Mod (hfrob (hm g⁻¹))
variable {G:Scale} {g k:HGL I ℝ}
open Igneous
lemma Scale.Mod.smaller24 {x y:(fixed ℝ)} (h:G.Mod y) (p:0≤x) (b:x≤y):
   G.Mod x:=Bnd.down h p b
lemma Scale.Tiny.smaller24 {x y:(fixed ℝ)} (h:G.Tiny y) (p:0≤x) (b:x≤y):
   G.Tiny x:=Grow.trans_much (bn p b) h
lemma Scale.Mod.entry24 {x y:(fixed ℝ)} (h:G.Mod y) (b: |x| ≤ y):G.Mod x:=
 (Grow.of_abs_le (b.trans (le_abs_self _))).trans h
lemma Scale.Tiny.entry24 {x y:(fixed ℝ)} (h:G.Tiny y) (b: |x| ≤ y):G.Tiny x:=
 (Grow.of_abs_le (b.trans (le_abs_self _))).trans_much h
lemma Scale.Mod.root24 {x:(fixed ℝ)} (h:G.Mod x):G.Mod (hsqrt x):=by
 have a:=trop_hsqrt x
 have b:G.Mod ((hsqrt x)^2):=by rw [a.2];exact h.max G.mod_zero
 rcases le_total (hsqrt x) 1 with r|r
 · exact G.mod_one.smaller24 a.1 r
 · exact b.smaller24 a.1 (le_self_pow₀ r (by decide))
lemma Scale.Mod.prod24 {J K:Obj} [HIdx J] [HIdx K]
   {A:HMatrix I J ℝ} {B:HMatrix J K ℝ}
   (a:G.Mod (hfrob A)) (b:G.Mod (hfrob B)):G.Mod (hfrob (A*B)):=
 (a.mul b).smaller24 (hfrob_nonneg _) (hfrob_mul ..)
lemma mild_one (h:G.Mod (hcard I)):Mild G (1:HGL I ℝ):=by
 unfold Mild
 rw [inv_one,hfrob_onegl];exact ⟨h.root24,h.root24⟩
lemma Mild.inv (h:Mild G g):Mild G (g⁻¹):=
 ⟨h.2,by rw [inv_inv];exact h.1⟩
lemma Mild.mul (h:Mild G g) (h' :Mild G k):Mild G (g*k):=by
 unfold Mild
 rw [mul_inv_rev]
 exact ⟨(h.1.mul h'.1).smaller24 (hfrob_nonneg _) (hfrob_mulgl ..),
   (h'.2.mul h.2).smaller24 (hfrob_nonneg _) (hfrob_mulgl ..)⟩
def HardNear (G:Scale) (g k:HGL I ℝ):Prop:=
 G.Tiny (hfrob (hm g - hm k))
lemma HardNear.refl (g:HGL I ℝ):HardNear G g g:=by
 unfold HardNear;rw [sub_self,hfrob_zero];exact G.tiny_zero
lemma HardNear.symm (h:HardNear G g k):HardNear G k g:=by
 unfold HardNear;rw [← neg_sub,hfrob_neg];exact h
lemma HardNear.trans {l:HGL I ℝ} (h:HardNear G g k) (h' :HardNear G k l):
   HardNear G g l:=by
 unfold HardNear
 rw [← sub_add_sub_cancel _ (hm k) _]
 exact (Scale.Tiny.add h h').smaller24 (hfrob_nonneg _) (hfrob_add ..)
lemma HardNear.mul {g' k' :HGL I ℝ} (h:HardNear G g k) (h' :HardNear G g' k')
   (hg' :Mild G g') (hk:Mild G k):
   HardNear G (g*g') (k*k'):=by
 unfold HardNear
 rw [hm_mul,hm_mul,← sub_add_sub_cancel _ (hm k*hm g') _,← sub_mul,← mul_sub]
 refine Scale.Tiny.smaller24 (Scale.Tiny.add ?_ ?_) (hfrob_nonneg _) (hfrob_add ..)
 · exact (Scale.Tiny.mul_mod h hg'.1).smaller24 (hfrob_nonneg _) (hfrob_mul ..)
 · apply Scale.Tiny.smaller24 _ (hfrob_nonneg _) (hfrob_mul ..)
   rw [mul_comm];exact Scale.Tiny.mul_mod h' hk.1
lemma HardNear.inv (h:HardNear G g k) (hg:Mild G g) (hk:Mild G k):
   HardNear G g⁻¹ k⁻¹:=by
 have hh:=((HardNear.refl g⁻¹).mul h hg hg.inv).mul
   (HardNear.refl k⁻¹) hk.inv (hg.inv.mul hk)
 rw [inv_mul_cancel,one_mul,mul_assoc,mul_inv_cancel,mul_one] at hh
 exact hh.symm
variable {J:Obj} [HIdx J]
universe u v w
open ShelfModel Transfer Transfer.Prog
private lemma reach25 {Γ:Type*} {D:Context Γ} {S T:Obj} {s:Γ→Type*} {t:Γ→Type*}
   {A:HMatrix S T ℝ} {b:Hy ℝ} {F:∀ z,Matrix (s z) (t z) ℝ} {c:Γ→ℝ}
   (hs:Val D S s) (ht:Val D T t) (ha:Val D A (a:=fun z=>Matrix (s z) (t z) ℝ) F)
   (hb:Val D b (a:=fun _=>ℝ) c):Rel D (∃ i j,b=|A i j|) (fun z=>∃ i j,c z=|F z i j|):=
 someV (q:=fun z=>∃ j,c z.1=|F z.1 z.2 j|) hs fun i=>
 someV (q:=fun z=>c z.1.1=|F z.1.1 z.1.2 z.2|) (prev ht) fun j=>
  eqV (prev (prev hb)) (mag25 (cell25 (prev (prev hs)) (prev (prev ht)) (prev (prev ha)) here1 here))
private lemma top25 {Γ:Type*} {D:Context Γ} {S T:Obj} {s:Γ→Type*} {t:Γ→Type*}
   {A:HMatrix S T ℝ} {F:∀ z,Matrix (s z) (t z) ℝ}
   (hs:Val D S s) (ht:Val D T t) (ha:Val D A (a:=fun z=>Matrix (s z) (t z) ℝ) F):
   Rel D (∃ b:Hy ℝ,0≤b∧(∀ i j,|A i j|≤b)∧(b=0 ∨ ∃ i j,b=|A i j|))
         (fun z=>∃ b:ℝ,0≤b∧(∀ i j,|F z i j|≤b)∧(b=0 ∨ ∃ i j,b=|F z i j|)):=
 someV (a:=fun _=>ℝ) (q:=fun z=>0≤z.2∧(∀ i j,|F z.1 i j|≤z.2)∧(z.2=0 ∨ ∃ i j,z.2=|F z.1 i j|))
  (constV (x:=ℝ)) fun b=>
   andV (le25 constV here) (andV (table25 (prev hs) (prev ht) (prev ha) here)
    (orV (eqV here constV) (reach25 (prev hs) (prev ht) (prev ha) here)))
private lemma topStd25 {I J:Type*} [Fintype I] [Fintype J] (A:Matrix I J ℝ):
   ∃ b:ℝ,(0≤b)∧(∀ i j,|A i j| ≤ b) ∧
     (b=0 ∨ ∃ i j,b = |A i j|):=by
 rcases isEmpty_or_nonempty I with h | h
 · exact ⟨0,le_rfl,fun i=>isEmptyElim i,Or.inl rfl⟩
 rcases isEmpty_or_nonempty J with h | h
 · exact ⟨0,le_rfl,fun _ j=>isEmptyElim j,Or.inl rfl⟩
 obtain ⟨⟨i,j⟩,mx⟩:=Finite.exists_max (fun p:I × J=>|A p.1 p.2|)
 exact ⟨|A i j|,abs_nonneg _,fun i' j'=>mx (i',j'),Or.inr ⟨i,j,rfl⟩⟩
set_option maxHeartbeats 1700000 in
private lemma peak_entry (A:HMatrix I J ℝ):
   ∃ b:(fixed ℝ),(0≤b)∧(∀ i j,|A i j| ≤ b) ∧
     (b=0 ∨ ∃ i j,b = |A i j|):=by
 refine (askM (ad (ad (ad (ad (ad (ad (ad start I ⟨_,constV⟩) J ⟨_,constV⟩) (idxFin (I:=I)) (HMatrix.finImage here1)) (idxDec (I:=I)) (HMatrix.decImage here2)) (idxFin (I:=J)) (HMatrix.finImage here2)) (idxDec (I:=J)) (HMatrix.decImage (prev here2))) A (HMatrix.matImage ℝ (prev (prev (prev here2))) (prev (prev here2)))) _ (by
   constructor
   exact top25 (prev (prev (prev (prev here2)))) (prev (prev (prev here2))) here)).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,I⟩,J⟩,fiI⟩,deI⟩,fiJ⟩,deJ⟩,A⟩
 letI:Fintype I:=fiI
 letI:DecidableEq I:=deI
 letI:Fintype J:=fiJ
 letI:DecidableEq J:=deJ
 change Matrix I J ℝ at A
 exact topStd25 A
lemma hfrob_mod {A:HMatrix I J ℝ} (hi:G.Mod (hcard I)) (hj:G.Mod (hcard J))
   (h: ∀ i j,G.Mod (A i j)):G.Mod (hfrob A):=by
 obtain ⟨b,hb,mx,e⟩:=peak_entry A
 have mod:G.Mod b:=by
   rcases e with rfl | ⟨i,j,rfl⟩
   · exact G.mod_zero
   · exact (h i j).abs
 exact ((hi.root24.mul hj.root24).mul mod).smaller24 (hfrob_nonneg _) (hfrob_bound A hb mx)
lemma hfrob_tiny {A:HMatrix I J ℝ} (hi:G.Mod (hcard I)) (hj:G.Mod (hcard J))
   (h: ∀ i j,G.Tiny (A i j)):G.Tiny (hfrob A):=by
 obtain ⟨b,hb,mx,e⟩:=peak_entry A
 have mod:G.Tiny b:=by
   rcases e with rfl | ⟨i,j,rfl⟩
   · exact G.tiny_zero
   · exact (h i j).abs
 apply Scale.Tiny.smaller24 _ (hfrob_nonneg _) (hfrob_bound A hb mx)
 rw [mul_comm];exact mod.mul_mod (hi.root24.mul hj.root24)
end NSA
-- OAI.NumberTheory.RankCircuits.Marker.Panels
namespace Igneous
open Matrix
variable {R I K:Type*} [Ring R] [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
structure Payload (I K:Type*) [Fintype I] [DecidableEq I] where
 bend:GL I ℤ
 delta:Matrix I K ℤ
section
variable (a:GL I R) (b:Matrix I K R) (c:GL K R)
def panels:GL (I ⊕ K) R where
 val:=fromBlocks a.val b 0 c.val
 inv:=fromBlocks (a⁻¹).val (-((a⁻¹).val*b*(c⁻¹).val)) 0 (c⁻¹).val
 val_inv:=by
   simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_neg,add_zero,zero_add,neg_zero,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul,
     neg_add_cancel,fromBlocks_one]
 inv_val:=by
   simp only [fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,Matrix.neg_mul,add_zero,zero_add,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one,add_neg_cancel,
     fromBlocks_one]
lemma panels_val:
   (panels a b c).val=fromBlocks a.val b 0 c.val:=rfl
lemma panels_mul (a':GL I R) (b':Matrix I K R) (c':GL K R):
   panels a b c*panels a' b' c' =
     panels (a*a') (a.val*b' + b*c'.val) (c*c'):=by
 apply Units.ext
 simp [panels_val,fromBlocks_multiply]
lemma panels_inv:
   (panels a b c)⁻¹=panels a⁻¹ (-((a⁻¹).val*b*(c⁻¹).val)) c⁻¹:=Units.ext rfl
@[simp] theorem panels_one:(panels 1 0 1:GL (I ⊕ K) R)=1:=
 Units.ext fromBlocks_one
end
namespace Payload
variable (s t:Payload I K)
def mat:GL (I ⊕ K) ℤ:=panels s.bend s.delta 1
omit [Fintype K] [DecidableEq K] in
lemma ext {s t:Payload I K} (ha:s.bend=t.bend) (hd:s.delta=t.delta):
   s=t:=by cases s;cases t;congr
instance:One (Payload I K):=⟨⟨1,0⟩⟩
instance:Mul (Payload I K):=
 ⟨fun s t=>⟨s.bend*t.bend,s.bend.val*t.delta+s.delta⟩⟩
instance:Inv (Payload I K):=
 ⟨fun s=>⟨s.bend⁻¹,-((s.bend⁻¹).val*s.delta)⟩⟩
lemma mat_val:s.mat.val=fromBlocks s.bend.val s.delta 0 1:=rfl
@[simp] theorem mat_one:(1:Payload I K).mat=1:=panels_one
lemma mat_mul:(s*t).mat=s.mat*t.mat:=by
 simp [mat,panels_mul]
 rfl
@[simp] theorem mat_inv:(s⁻¹).mat=s.mat⁻¹:=by
 rw [mat,mat,panels_inv,inv_one,Units.val_one,Matrix.mul_one]
 rfl
lemma mat_injective:Function.Injective (mat (I:=I) (K:=K)):=by
 intro s t h
 have H (x y:I ⊕ K):s.mat.val x y=t.mat.val x y:=by rw [h]
 exact ext (Units.ext (Matrix.ext fun i j=>H (.inl i) (.inl j)))
   (Matrix.ext fun i k=>H (.inl i) (.inr k))
instance:Group (Payload I K) where
 mul_assoc _ _ _:=mat_injective (by simp only [mat_mul,mul_assoc])
 mul_one _:=mat_injective (by simp [mat_mul])
 one_mul _:=mat_injective (by simp [mat_mul])
 inv_mul_cancel _:=mat_injective (by simp [mat_mul])
end Payload
end Igneous
-- OAI.NumberTheory.RankCircuits.Marker.Plumb
namespace Igneous
open EC NSA Growth ScaleSeq
open Matrix
open MatTrop
open NSA.ShelfModel NSA.Transfer NSA.Transfer.Prog
section
variable {Γ:Type*} {C:Context Γ} {S:Obj} [HIdx S] {s:Γ→Type}
private lemma fi25 (h:Val C S s) (f:∀ t,Fintype (s t)):
   Val C (idxFin (I:=S)) (a:=fun t=>Fintype (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_FintObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxFin (I:=S):=congrArg (@HIdx.idxFin S) (Subsingleton.elim (α:=HIdx S) ⟨x,idxDec⟩ inferInstance)
 exact e ▸ hx
private lemma de25 (h:Val C S s) (f:∀ t,DecidableEq (s t)):
   Val C (idxDec (I:=S)) (a:=fun t=>DecidableEq (s t)) f:=by
 constructor
 intro j p w
 obtain ⟨x,hx⟩:=(rep_DecEqObj (h.get w)).exists_represented (fun i=>f (p i))
 have e:x=idxDec (I:=S):=congrArg (@HIdx.idxDec S) (Subsingleton.elim (α:=HIdx S) ⟨idxFin,x⟩ inferInstance)
 exact e ▸ hx
end
private abbrev rk25:=ad start rack
private lemma bi25:Val rk25 Bit (fun t=>t.2.Bit):=(im rk25 Bit).val
private lemma bf25:Val rk25 (idxFin (I:=Bit)) (a:=fun t=>Fintype t.2.Bit) (fun _=>inferInstance):=fi25 bi25 _
private lemma bd25:Val rk25 (idxDec (I:=Bit)) (a:=fun t=>DecidableEq t.2.Bit) (fun _=>inferInstance):=de25 bi25 _
private lemma mi25:Val rk25 Marker (fun t=>t.2.Marker):=(im rk25 Marker).val
private lemma mf25:Val rk25 (idxFin (I:=Marker)) (a:=fun t=>Fintype t.2.Marker) (fun _=>inferInstance):=fi25 mi25 _
private lemma md25:Val rk25 (idxDec (I:=Marker)) (a:=fun t=>DecidableEq t.2.Marker) (fun _=>inferInstance):=de25 mi25 _
private lemma ci25:Val rk25 Col (fun t=>t.2.Col):=(im rk25 Col).val
private lemma cf25:Val rk25 (idxFin (I:=Col)) (a:=fun t=>Fintype t.2.Col) (fun _=>inferInstance):=fi25 ci25 _
private lemma cd25:Val rk25 (idxDec (I:=Col)) (a:=fun t=>DecidableEq t.2.Col) (fun _=>inferInstance):=de25 ci25 _
lemma card_marker:
   (hcard Marker:(fixed ℝ))=m:=by
 rw [← markerCount_cast];refine (ask (ad start markerCount) _).use ?_;rintro ⟨_,mrk⟩;change (Nat.card (Fin mrk):ℝ)=(mrk:ℝ);rw [Nat.card_fin]
lemma card_col:
   0≤(hcard Col:(fixed ℝ))∧(hcard Col:(fixed ℝ)) < Q 501:=
 ⟨by refine (ask (ad start (hcard Col)) _).use ?_;rintro ⟨_,cA⟩;positivity,col_card_bound⟩
lemma card_bit:
   0≤(hcard Bit:(fixed ℝ))∧(hcard Bit:(fixed ℝ)) < Q 501:=by
 refine ⟨by refine (ask (ad start (hcard Bit)) _).use ?_;rintro ⟨_,cB⟩;positivity,lt_of_le_of_lt ?_ col_card_bound⟩
 refine (ask (ad start rack) _).use ?_;rintro ⟨_,rk⟩
 change (Nat.card rk.Bit:ℝ)≤(Nat.card rk.Col:ℝ)
 exact_mod_cast Nat.card_le_card_of_injective (Sum.inr:rk.Bit → rk.Col) Sum.inr_injective
private lemma cardG24:gS.Mod (hcard Col):=
 Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_col.1 card_col.2.le
private lemma bitG24:gS.Mod (hcard Bit):=
 Bnd.down (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2) card_bit.1 card_bit.2.le
private lemma expU24:BelowHorizon (expU 1024):=(uJ 1024 1000000).gap horizon_beyond
private lemma up24:gS≤Scale.of (expU 1024) expU24:=
 Scale.le_def.mpr (Bnd.base (Bnd.base (QS_cmp 1000000).1 (qU 1000000 1024))
   (Scale.v_of _ expU24).2)
section
variable (a:HGL Marker ℝ) (d:HMatrix Marker Bit ℝ) (c:HGL Bit ℝ)
private abbrev blk25:=ad (ad (ad rk25 a (glImage24 ℝ mi25 mf25 md25)) d
 (HMatrix.matImage ℝ (prev mi25) (prev bi25))) c
 (glImage24 ℝ (prev (prev bi25)) (prev (prev bf25)) (prev (prev bd25)))
set_option maxHeartbeats 1400000 in
def blockGL:HGL Col ℝ:=by
 refine (glImage24 ℝ (C:=blk25 a d c) (prev (prev (prev ci25))) (prev (prev (prev cf25)))
   (prev (prev (prev cd25)))).pick ?_
 rintro ⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩
 exact panels a d c
private abbrev q25 {Γ:Type*} (C:Context Γ) (p:Prop)
 (d:Claim C p:=by
  constructor
  apply eqV
  repeat' first
    | apply pushV | apply emptyV
    | apply here | apply here1 | apply here2
    | (solve | repeat' first | apply hereD | exact here | exact bi25 | exact bf25 | exact bd25 | exact mi25 | exact mf25 | exact md25 | exact ci25 | exact cf25 | exact cd25 | apply backV | rfl)
    | apply constV | apply dataD | rfl):=d
private abbrev bb25 (a':HGL Marker ℝ) (d':HMatrix Marker Bit ℝ) (c':HGL Bit ℝ):=
 ad (ad (ad (blk25 a d c) a' (glImage24 ℝ (prev (prev (prev mi25))) (prev (prev (prev mf25))) (prev (prev (prev md25))))) d'
 (HMatrix.matImage ℝ (prev (prev (prev (prev mi25)))) (prev (prev (prev (prev bi25)))))) c' (glImage24 ℝ (prev (prev (prev (prev (prev bi25))))) (prev (prev (prev (prev (prev bf25))))) (prev (prev (prev (prev (prev bd25))))))
@[simp] theorem blockGL_one:blockGL 1 0 1=1:=by refine (q25 rk25 _).use ?_;rintro ⟨_,rk⟩;exact panels_one
set_option maxHeartbeats 2900000 in
lemma blockGL_mul (a':HGL Marker ℝ) (d':HMatrix Marker Bit ℝ)
   (c':HGL Bit ℝ):
   blockGL a d c*blockGL a' d' c' =
     blockGL (a*a') (hm a*d' + d*hm c') (c*c'):=by
 refine (q25 (bb25 a d c a' d' c') _).use ?_;rintro ⟨⟨⟨⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩,a'⟩,d'⟩,c'⟩;exact panels_mul ..
set_option maxHeartbeats 2900000 in
lemma blockGL_inv:
   (blockGL a d c)⁻¹=blockGL a⁻¹ (-(hm a⁻¹*d*hm c⁻¹)) c⁻¹:=by
 refine (q25 (blk25 a d c) _).use ?_;rintro ⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩;exact panels_inv ..
@[simp] theorem blockGL_mm (i:Marker) (j:Marker):
   hm (blockGL a d c) (markCol i) (markCol j)=hm a i j:=by
 refine (q25 (ad (ad (blk25 a d c) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩,i⟩,j⟩;rfl
@[simp] theorem blockGL_mb (i:Marker) (j:Bit):
   hm (blockGL a d c) (markCol i) (bitCol j)=d i j:=by
 refine (q25 (ad (ad (blk25 a d c) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩,i⟩,j⟩;rfl
@[simp] theorem blockGL_bm (i:Bit) (j:Marker):
   hm (blockGL a d c) (bitCol i) (markCol j)=0:=by
 refine (q25 (ad (ad (blk25 a d c) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩,i⟩,j⟩;rfl
@[simp] theorem blockGL_bb (i:Bit) (j:Bit):
   hm (blockGL a d c) (bitCol i) (bitCol j)=hm c i j:=by
 refine (q25 (ad (ad (blk25 a d c) i) j) _).use ?_;rintro ⟨⟨⟨⟨⟨⟨_,rk⟩,a⟩,d⟩,c⟩,i⟩,j⟩;rfl
private lemma columnInv25 (r:Rack) (a:GL r.Marker ℝ) (c:GL r.Bit ℝ):
   (panels a 0 c)⁻¹=panels a⁻¹ 0 c⁻¹:=by
 rw [panels_inv,Matrix.mul_zero,Matrix.zero_mul,neg_zero]
private lemma columnProd25 (r:Rack) (a b:GL r.Marker ℝ):
   panels (a*b) 0 (1:GL r.Bit ℝ)=panels a 0 (1:GL r.Bit ℝ)*panels b 0 (1:GL r.Bit ℝ):=by
 rw [panels_mul,Matrix.mul_zero,Matrix.zero_mul,add_zero,one_mul]
set_option maxHeartbeats 1900000 in
lemma blockGL_inv_zero:(blockGL a 0 c)⁻¹=blockGL a⁻¹ 0 c⁻¹:=by
 refine (q25 (ad (ad rk25 a (glImage24 ℝ mi25 mf25 md25)) c (glImage24 ℝ (prev bi25) (prev bf25) (prev bd25))) _).use ?_;rintro ⟨⟨⟨_,rk⟩,a⟩,c⟩;exact columnInv25 rk a c
def wide:HGL Col ℝ:=blockGL a 0 1
@[simp] theorem wide_one:wide 1=1:=blockGL_one
set_option maxHeartbeats 1900000 in
lemma wide_mul (a':HGL Marker ℝ):wide (a*a')=wide a*wide a':=by
 refine (q25 (ad (ad rk25 a (glImage24 ℝ mi25 mf25 md25)) a' (glImage24 ℝ (prev mi25) (prev mf25) (prev md25))) _).use ?_;rintro ⟨⟨⟨_,rk⟩,a⟩,a'⟩;exact columnProd25 rk a a'
@[simp] theorem wide_inv:wide a⁻¹=(wide a)⁻¹:=by
 unfold wide;rw [blockGL_inv_zero,inv_one]
variable {G:Scale} {a d c}
lemma blockGL_mod (hc:G.Mod (hcard Col))
   (ha:G.Mod (hfrob (hm a))) (hd:G.Mod (hfrob d)) (hb:G.Mod (hfrob (hm c))):
   G.Mod (hfrob (hm (blockGL a d c))):=by
 refine hfrob_mod hc hc fun i j=>?_
 rcases col_cases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
   rcases col_cases j with ⟨_,rfl⟩ | ⟨_,rfl⟩
 all_goals simp only [blockGL_mm,blockGL_mb,blockGL_bm,blockGL_bb]
 · exact ha.entry24 (entry_le_hfrob ..)
 · exact hd.entry24 (entry_le_hfrob ..)
 · exact G.mod_zero
 · exact hb.entry24 (entry_le_hfrob ..)
lemma blockGL_mild (hc:G.Mod (hcard Col))
   (ha:Mild G a) (hd:G.Mod (hfrob d)) (hb:Mild G c):
   Mild G (blockGL a d c):=by
 refine ⟨blockGL_mod hc ha.1 hd hb.1,?_⟩
 rw [blockGL_inv]
 exact blockGL_mod hc ha.2 (by rw [hfrob_neg];exact (ha.2.prod24 hd).prod24 hb.2) hb.2
lemma wide_mild (h:Mild gS a):Mild gS (wide a):=
 blockGL_mild cardG24 h (by rw [hfrob_zero];exact gS.mod_zero) (mild_one bitG24)
lemma blockGL_near (hc:G.Mod (hcard Col)) {a':HGL Marker ℝ} {d':HMatrix Marker Bit ℝ}
   {c':HGL Bit ℝ} (ha:HardNear G a a') (hd:G.Tiny (hfrob (d-d')))
   (hb:HardNear G c c'):HardNear G (blockGL a d c) (blockGL a' d' c'):=by
 refine hfrob_tiny hc hc fun i j=>?_
 rw [HMatrix.sub_apply]
 rcases col_cases i with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
   rcases col_cases j with ⟨_,rfl⟩ | ⟨_,rfl⟩
 all_goals
   simp only [blockGL_mm,blockGL_mb,blockGL_bm,blockGL_bb,← HMatrix.sub_apply]
 · exact Scale.Tiny.entry24 ha (entry_le_hfrob ..)
 · exact hd.entry24 (entry_le_hfrob ..)
 · rw [sub_self];exact G.tiny_zero
 · exact Scale.Tiny.entry24 hb (entry_le_hfrob ..)
end
def bitPlumb:HGL Bit ℝ:=
 (by refine (glImage24 ℝ (C:=ad (ad rk25 W) noiseCut) (prev (prev bi25)) (prev (prev bf25)) (prev (prev bd25))).pick ?_;rintro ⟨⟨⟨_,rk⟩,W⟩,noiseCut⟩;exact 
     (let l:rk.Bit→ℝ:=fun b=>(5*W+((b.1.val:ℝ) - 1) - noiseCut) / 2
      { val:=diagonal (fun b=>Real.exp (l b))
        inv:=diagonal (fun b=>(Real.exp (l b))⁻¹)
        val_inv:=by simp [Real.exp_ne_zero]
        inv_val:=by simp [Real.exp_ne_zero] }))
private abbrev bn25:=ad (ad rk25 W) noiseCut
private abbrev bs25 (rk:Rack) (w n:ℝ) (b:rk.Bit):=Real.exp ((5*w+((b.1.val:ℝ)-1)-n)/2)
private abbrev be25 (i:Bit):=ad bn25 i ⟨_,prev (prev bi25)⟩
private lemma scale25 (i:Bit):Val (be25 i) (colScale (bitCol i)) (a:=fun _=>ℝ)
  (fun t=>bs25 _ t.1.1.2 t.1.2 t.2):=by
 apply dataD
 · apply pushV
   · exact pushV (pushV (pushV emptyV (prev here2)) here2) here1
   · apply dataD
     · apply pushV
       · exact pushV emptyV (prev here2)
       · apply hereD <;> rfl
     all_goals rfl
 all_goals rfl
private abbrev BV25 (A:HMatrix Bit Bit ℝ) (f:ℝ→ℝ):=
 Val bn25 A (a:=fun t=>Matrix t.1.1.2.Bit t.1.1.2.Bit ℝ)
   (fun t=>diagonal (fun b=>f (bs25 _ t.1.2 t.2 b)))
open Classical in
set_option maxHeartbeats 1000000 in
private lemma diag25 {A:HMatrix Bit Bit ℝ} (f:ℝ→ℝ) (h:BV25 A f) (i j:Bit):
 A i j=if i=j then Lift.map f (colScale (bitCol i)) else 0:=by
 by_cases e:i=j
 · subst j
   rw [if_pos rfl]
   refine (ask (be25 i) _ (by
     constructor
     apply eqV (a:=fun _=>ℝ)
     · apply dataD
       · exact pushV (pushV (pushV (pushV (pushV emptyV (prev (prev (prev bi25)))) (prev (prev (prev bi25)))) (prev h)) here) here
       all_goals rfl
     · exact mapV (scale25 i))).use ?_
   rintro ⟨⟨⟨⟨_,rk⟩,W⟩,noiseCut⟩,i⟩
   exact diagonal_apply_eq _ _
 · rw [if_neg e]
   revert e
   refine (ask (ad (be25 i) j ⟨_,prev (prev (prev bi25))⟩) _ (by
     constructor
     apply impV
     · exact negV (eqV here1 here)
     · apply eqV (a:=fun _=>ℝ)
       · apply dataD
         · exact pushV (pushV (pushV (pushV (pushV emptyV (prev (prev (prev (prev bi25))))) (prev (prev (prev (prev bi25))))) (prev (prev h))) here1) here
         all_goals rfl
       · exact constV)).use ?_
   rintro ⟨⟨⟨⟨⟨_,rk⟩,W⟩,noiseCut⟩,i⟩,j⟩ e
   exact diagonal_apply_ne _ e
open Classical in
lemma bitPlumb_entry (i j:Bit):
   hm bitPlumb i j=if i=j then slotScale (bitSlot i) else 0:=by
 have h:BV25 (hm bitPlumb) id:=by
   apply dataD
   · apply pushV
     · exact pushV (pushV (pushV emptyV (prev (prev bi25))) (prev (prev bf25))) (prev (prev bd25))
     · apply dataD
       · exact pushV (pushV (pushV emptyV here2) here1) here
       all_goals rfl
   all_goals rfl
 rw [diag25 id h,colScale_bit]
 have e (x:Hy ℝ):Lift.map id x=x:=by refine (ask (ad start x) _).use ?_;intro;rfl
 rw [e]
open Classical in
lemma bitPlumb_inv_entry (i j:Bit):
   hm bitPlumb⁻¹ i j=if i=j then (slotScale (bitSlot i))⁻¹ else 0:=by
 have h:BV25 (hm bitPlumb⁻¹) (fun x=>x⁻¹):=by
   apply dataD
   · apply pushV
     · exact pushV (pushV (pushV emptyV (prev (prev bi25))) (prev (prev bf25))) (prev (prev bd25))
     · apply dataD
       · apply pushV
         · exact pushV (pushV (pushV emptyV (prev (prev bi25))) (prev (prev bf25))) (prev (prev bd25))
         · apply dataD
           · exact pushV (pushV (pushV emptyV here2) here1) here
           all_goals rfl
       all_goals rfl
   all_goals rfl
 rw [diag25 _ h,colScale_bit]
 rfl
lemma bitPlumb_mod:
   (Scale.of (expU 1024) expU24).Mod (hfrob (hm bitPlumb)):=by
 refine hfrob_mod (bitG24.mono up24) (bitG24.mono up24) fun i j=>?_
 rw [bitPlumb_entry];split
 · have z:=slotScale_size (bitSlot i)
   exact Bnd.down (Scale.v_of _ expU24).2 z.1.le
     ((selfB _).drop (epU _) z.2.2).le
 · exact Scale.mod_zero _
lemma bitPlumb_inv_tiny:gS.Tiny (hfrob (hm bitPlumb⁻¹)):=by
 refine hfrob_tiny bitG24 bitG24 fun i j=>?_
 rw [bitPlumb_inv_entry];split
 · have z:=slotScale_size (bitSlot i)
   intro h
   have v:Bnd gS.v (slotScale (bitSlot i)):=by
     simpa only [one_mul,inv_mul_cancel₀ z.1.ne'] using (Grow.mul h
       (Grow.refl (g:=gS.v) (slotScale (bitSlot i))))
   exact z.2.1 (v.base (Bnd.base (QS_cmp 1000000).1 (qU _ _)))
 · exact gS.tiny_zero
lemma frame_mild (b:Tile):Mild gS (frame b):=by
 have f:gS.Mod frameRadius:=Bnd.down
   (Bnd.base (qB (by decide:501≤1000000)) (QS_cmp _).2)
   (zero_le_one.trans frameRadius_bound.1) frameRadius_bound.2
 exact ⟨f.smaller24 (hfrob_nonneg _) (frame_bounds b).1,
   f.smaller24 (hfrob_nonneg _) (frame_bounds b).2.1⟩
def plumb (b:Tile):HGL Col ℝ:=blockGL (frame b) 0 bitPlumb
lemma plumb_mod (b:Tile):(Scale.of (expU 1024) expU24).Mod (hfrob (hm (plumb b))):=
 blockGL_mod (cardG24.mono up24) ((frame_mild b).1.mono up24)
   (by rw [hfrob_zero];exact Scale.mod_zero _) bitPlumb_mod
lemma plumb_inv_mod (b:Tile):gS.Mod (hfrob (hm ((plumb b)⁻¹))):=by
 rw [plumb,blockGL_inv_zero]
 exact blockGL_mod cardG24 (frame_mild b).2
   (by rw [hfrob_zero];exact gS.mod_zero) bitPlumb_inv_tiny.mod
lemma plumb_entry (b:Tile) (i j:Col):
   hm (plumb b) i j=colScale j*hm (wide (frame b)) i j:=by
 classical
 rcases col_cases i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
   rcases col_cases j with ⟨j,rfl⟩ | ⟨j,rfl⟩
 all_goals simp [plumb,wide]
 rw [bitPlumb_entry]
 have v:BV25 (1:HMatrix Bit Bit ℝ) (fun _=>1):=by
   apply dataD
   · exact pushV (pushV (pushV emptyV (prev (prev bi25))) (prev (prev bf25))) (prev (prev bd25))
   all_goals rfl
 rw [diag25 _ v]
 have u (x:Hy ℝ):Lift.map (fun _=> (1:ℝ)) x=1:=by refine (ask (ad start x) _).use ?_;intro;rfl
 rw [u]
 by_cases h:i=j <;> simp [h]
end Igneous
-- OAI.NumberTheory.RankCircuits.Archive.Bands
namespace Igneous
open Igneous NSA Growth ScaleSeq Square
inductive Camp | main
 deriving DecidableEq

namespace Camp
abbrev rank (_:Camp):=Q
abbrev rankN (_:Camp):=QN
abbrev rankS (_:Camp):=QS
variable (s:Camp)
abbrev roof:=s.rank 100000000
abbrev u:=s.rankS 200000000
abbrev r:=s.rankS 300000000
abbrev h:=s.rankS 400000000
abbrev G (_:Camp):=SlackS 600000000
abbrev sharp (_:Camp):=EjS 54
abbrev T:(fixed ℕ):=s.rankN 700000000
abbrev n:(fixed ℕ):=s.rankN 1000000000
def primes (s:Camp):HFinset hPrimes:=
 (by refine (im (ad start s.roof) _).pick ?_;rintro ⟨_,rooft⟩;exact (Finset.range (⌊rooft⌋₊+1)).subtype Nat.Prime)
lemma mem_primes (p:HPrime):p ∈ s.primes↔p.num≤s.roof:=by
 have h:0≤s.roof:=(Q_pos _).le
 unfold primes
 revert h;refine (ask (ad (ad start s.roof) p) _).use ?_;rintro ⟨⟨_,rooft⟩,p⟩ h
 unfold Nat.Primes at *
 rw [Finset.mem_subtype,Finset.mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h]
instance:s.u.Light s.primes:=by
 constructor
 have h:0≤s.roof:=(Q_pos _).le
 have p:0≤(HFinset.card s.primes:(fixed ℝ)) ∧
     (HFinset.card s.primes:(fixed ℝ))≤s.roof+1:=by
   unfold primes
   revert h;refine (ask (ad start s.roof) _).use ?_;rintro ⟨_,rooft⟩ h
   constructor
   · positivity
   unfold Nat.Primes
   rw [Finset.card_subtype]
   refine (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans ?_
   rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
   gcongr;exact Nat.floor_le h
 have q:s.u.Mod s.roof:=
   Bnd.base (qB (by decide:100000000≤200000000)) (QS_cmp _).2
 exact (q.add s.u.mod_one).smaller24 p.1 p.2
lemma standard_mem (p:Nat.Primes):std p ∈ s.primes:=by
 rw [s.mem_primes]
 have h:HPrime.num (std p)=std (p.val:ℝ):=by refine (ask start _).use ?_;rintro _;rfl
 rw [h];exact (Bnd.drop (grow_std _) (Q_pos _) (Q_large _).2).le
private lemma sharp_bound24:Bnd (Q 510000001) s.sharp.v:=
 Bnd.base (EjS_cmp 54).1 ((selfB _).down (zero_le_two.trans (Ej_two_le _))
   ((selfB _).drop (Q_pos _) (Ej_trigger _).2.2).le)
private lemma gap24:s.h < s.G:=by
 apply Scale.lt_def.mpr
 intro e
 have a:=Bnd.base (SlackS_cmp 600000000).2 e
 exact Q_Slack_gap 600000000 (Bnd.base a (Bnd.base (QS_cmp 400000000).1
   (qB (by decide:400000000≤509999999))))
abbrev settings (E:EC.Env) (L:Obj.{0}) [HFinite L] [Nonempty L]:Settings where
 G:=s.G
 sharp:=s.sharp
 sharp_ge:=by
   apply Scale.le_def.mpr
   have k:Slack 600000000≤Ej 54:=
     (Slack_growth 600000000).2.2.1.trans
       (Slack_zero.le.trans (Ej_zero.ge.trans (Ej_trigger 54).1))
   exact Bnd.base (SlackS_cmp _).1 (Bnd.down (EjS_cmp _).2 (Slack_positive _).le k)
 h:=s.h
 r:=s.r
 bar:=s.r.v
 u:=s.u
 gaps:=by
   exact ⟨lt_of_le_of_lt bot_le (QS_strictMono (by decide:0 < 200000000)),
     Scale.lt_def.mp (QS_strictMono (by decide:200000000 < 300000000)),
     zero_lt_two.trans_le s.r.two_le,selfB s.r.v,
     QS_strictMono (by decide:300000000 < 400000000),s.gap24⟩
 n:=s.n
 T:=s.T
 bounds:=by
   have a:Bnd (Q 700000000) s.sharp.v:=
     s.sharp_bound24.base (qB (by decide:510000001≤700000000))
   refine ⟨s.sharp_bound24.gap (Q_gap (by decide:510000001 < 700000000)),?_⟩
   intro e
   apply Q_gap (by decide:700000000 < 1000000000)
   have h:Bnd (Q 700000000) (scale s.sharp.v):=by
     unfold scale
     rw [abs_of_nonneg (zero_le_two.trans s.sharp.two_le),max_eq_right s.sharp.two_le]
     exact a
   exact (Grow.mono_scale e h).trans ((selfB (Q 700000000)).power 4)
 L:=L
 primes:=s.primes
 log_mod p hp:=by
   have:=(s.mem_primes p).mp hp
   have q:s.u.Mod s.roof:=
     Bnd.base (qB (by decide:100000000≤200000000)) (QS_cmp _).2
   exact q.smaller24 p.log_pos.le (p.log_bounds.2.trans this)
 q:=std E.ell
 q_mem:=s.standard_mem _
lemma bad_mem (E:EC.Env) (p:HPrime) (hp:(pred (ad start p) (by rintro ⟨_,p⟩;exact p ∈ E.bad))):p ∈ s.primes:=by
 have b:p.num≤std (E.C:ℝ):=by
   revert hp;refine (ask (ad start p) _).use ?_;rintro ⟨_,p⟩ hp
   exact_mod_cast E.bad_le p hp
 rw [s.mem_primes]
 exact b.trans (Bnd.drop (grow_std _) (Q_pos _) (Q_large _).2).le
lemma main_n:main.n=pencilWidthN:=rfl
end Camp
end Igneous

end OAI.NumberTheory.RankCircuits
end
