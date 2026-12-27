import Conjectures.Cuts.Refute025d488ae07d3ea9798f9e75.Flags

/- Orthogonal frames from stationary log-volume and the limiting spectral filtration. -/

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

/-- At the identity all nontrivial permutations have two vanishing factors. -/
theorem det_velocity {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℝ) (B : Matrix ι ι ℝ) (h : A 0 = 1)
    (d : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => (A t).det) (∑ i, B i i) 0 := by
  let term (σ : Equiv.Perm ι) (i : ι) :=
    (∏ j ∈ Finset.univ.erase i, A 0 (σ j) j) * B (σ i) i
  have aux (σ : Equiv.Perm ι) :
      HasDerivAt (fun t => ∏ i, A t (σ i) i) (∑ i, term σ i) 0 :=
    HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => d (σ i) i
  simp_rw [Matrix.det_apply']
  convert! HasDerivAt.fun_sum (u := Finset.univ) (fun σ _ =>
    (aux σ).const_mul ((σ.sign : ℤ) : ℝ)) using 1
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp [term, h, Matrix.one_apply]
  · intro σ _ hσ
    have hm : ∃ j, σ j ≠ j := by
      by_contra! he
      exact hσ (Equiv.ext he)
    obtain ⟨j, hj⟩ := hm
    apply mul_eq_zero_of_right
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨k, hk, he⟩ : ∃ k, k ≠ i ∧ σ k ≠ k := by
      by_cases e : j = i
      · subst i
        exact ⟨σ j, hj, fun h' => hj (σ.injective h')⟩
      exact ⟨j, e, hj⟩
    unfold term
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.mpr
      ⟨hk, Finset.mem_univ k⟩) (by simp [h, he])) _
  · simp

def volume (U : Sub n) (g : Operator n) : ℝ :=
  Real.log (g.domRestrict U).normDet

theorem normDet_ne (U : Sub n) {g : Operator n} (hg : Function.Injective g) :
    (g.domRestrict U).normDet ≠ 0 := by
  rw [Ne, LinearMap.normDet_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
  exact fun _ _ h => Subtype.ext (hg h)

theorem gram_volume (U : Sub n) (g : Operator n) {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ U) :
    (Matrix.gram ℝ (fun i => g (b i : Eu n))).det = (g.domRestrict U).normDet ^ 2 :=
  ((g.domRestrict U).normDet_sq_eq_det_gram b).symm

theorem volume_comp (U : Sub n) {f g : Operator n} (hf : Function.Injective f)
    (hg : Function.Injective g) :
    volume U (f.comp g) = volume (U.map g) f + volume U g := by
  unfold volume
  change Real.log (f.comp (g.domRestrict U)).normDet = _
  rw [LinearMap.normDet_comp, Real.log_mul (normDet_ne _ hf) (normDet_ne _ hg)]
  change volume (g.domRestrict U).range f + _ = _
  rw [LinearMap.range_domRestrict]
  rfl

theorem volume_velocity_id (U : Sub n) (p : ℝ → Operator n)
    (b : Eu n → Eu n) (h0 : p 0 = LinearMap.id)
    (hp : ∀ y, HasDerivAt (fun t => p t y) (b y) 0)
    (x z : Eu n) (a : ℝ)
    (hb : ∀ y, ⟪b y, y⟫ = a * (⟪y, x⟫ * ⟪y, z⟫)) :
    HasDerivAt (fun t => volume U (p t)) (a * ⟪pr U x, z⟫) 0 := by
  let e := stdOrthonormalBasis ℝ U
  let v := fun i => (e i : Eu n)
  let A := fun t => Matrix.gram ℝ (fun i => p t (v i))
  let B := Matrix.of fun i j => ⟪v i, b (v j)⟫ + ⟪b (v i), v j⟫
  have hA : A 0 = 1 := by
    ext i j
    simp only [A, Matrix.gram_apply, h0, LinearMap.id_apply, Matrix.one_apply]
    exact orthonormal_iff_ite.mp e.orthonormal i j
  have hd (i j) : HasDerivAt (fun t => A t i j) (B i j) 0 := by
    simpa only [h0, LinearMap.id_apply] using! (hp (v i)).inner ℝ (hp (v j))
  have hv (t) : volume U (p t) = Real.log (A t).det / 2 := by
    unfold A v volume
    rw [gram_volume U _ e, Real.log_pow]
    push_cast
    ring
  simp_rw [hv]
  convert! ((det_velocity A B hA hd).log (by rw [hA, Matrix.det_one]; norm_num)).div_const 2 using 1
  rw [hA, Matrix.det_one, div_one]
  change a * ⟪U.starProjection x, z⟫ = _
  rw [Submodule.starProjection_apply, e.orthogonalProjectionOnto_apply_eq_sum,
    Submodule.coe_sum, sum_inner, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Submodule.coe_smul_of_tower, real_inner_smul_left, B, Matrix.of_apply, v]
  rw [real_inner_comm (b _) _, hb]
  ring

def energy (F : Profile n) (g : Operator n) : ℝ :=
  F.sum fun U c => c * volume U g

/-- Log-volume differentiation at an arbitrary invertible map, reduced to
the identity on the moving subspace. -/
theorem energy_velocity (F : Profile n) (g : Frame n) (p : ℝ → Operator n)
    (hi : ∀ t, Function.Injective (p t)) (h0 : p 0 = g.toLinearMap)
    (b : Eu n → Eu n) (hp : ∀ y, HasDerivAt (fun t => p t y) (b (g y)) 0)
    (x z : Eu n) (a : ℝ) (hb : ∀ y, ⟪b y, y⟫ = a * (⟪y, x⟫ * ⟪y, z⟫)) :
    HasDerivAt (fun t => energy F (p t)) (a * ⟪op g F x, z⟫) 0 := by
  let q (t : ℝ) := (p t).comp g.symm.toLinearMap
  have hq : q 0 = LinearMap.id := by ext y; simp [q, h0]
  have dq (y : Eu n) : HasDerivAt (fun t => q t y) (b y) 0 := by
    simpa only [g.apply_symm_apply] using! hp (g.symm y)
  have hv (U : Sub n) : HasDerivAt (fun t => volume U (p t))
      (a * ⟪pr (U.map g.toLinearMap) x, z⟫) 0 := by
    have he (t : ℝ) : volume U (p t) =
        volume (U.map g.toLinearMap) (q t) + volume U g.toLinearMap := by
      have qi : Function.Injective (q t) := (hi t).comp g.symm.injective
      rw [← volume_comp U qi (show Function.Injective g.toLinearMap from g.injective)]
      congr 1
      ext y
      simp [q]
    simp_rw [he]
    exact (volume_velocity_id _ q b hq dq x z a hb).add_const _
  unfold energy op Finsupp.sum
  rw [LinearMap.sum_apply, sum_inner, Finset.mul_sum]
  convert! HasDerivAt.fun_sum (u := F.support) (fun U _ => (hv U).const_mul (F U)) using 1
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [LinearMap.smul_apply, real_inner_smul_left]
  ring

end PositionProof
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

abbrev Spin (n : ℕ) := Eu n ≃ₗᵢ[ℝ] Eu n
abbrev Action (n : ℕ) := Eu n →L[ℝ] Eu n
abbrev axis (i : Fin n) : Eu n := EuclideanSpace.single i 1

theorem axis_coord (i j : Fin n) : axis i j = if i = j then 1 else 0 := by
  simp [axis, eq_comm]

theorem inner_axis (x : Eu n) (i : Fin n) : ⟪x, axis i⟫ = x i := by
  simp [axis, EuclideanSpace.inner_single_right]

theorem axis_inner (i : Fin n) (x : Eu n) : ⟪axis i, x⟫ = x i := by
  rw [real_inner_comm, inner_axis]

def stretch (r : Fin n → ℝ) : Frame n where
  toFun x := WithLp.toLp 2 (fun i => Real.exp (r i) * x i)
  invFun x := WithLp.toLp 2 (fun i => (Real.exp (r i))⁻¹ * x i)
  left_inv x := by
    ext i
    exact inv_mul_cancel_left₀ (Real.exp_ne_zero (r i)) _
  right_inv x := by
    ext i
    exact mul_inv_cancel_left₀ (Real.exp_ne_zero (r i)) _
  map_add' x y := by
    ext i
    exact mul_add (Real.exp (r i)) (x i) (y i)
  map_smul' c x := by
    ext i
    exact mul_left_comm (Real.exp (r i)) c (x i)

def chart (r : Fin n → ℝ) (q : Spin n) : Frame n :=
  q.toLinearEquiv.trans (stretch r)

theorem stretch_apply (r : Fin n → ℝ) (x : Eu n) (i : Fin n) :
    stretch r x i = Real.exp (r i) * x i := rfl

theorem chart_apply (r : Fin n → ℝ) (q : Spin n) (x : Eu n) (i : Fin n) :
    chart r q x i = Real.exp (r i) * q x i := rfl

theorem stretch_axis (r : Fin n → ℝ) (i : Fin n) :
    stretch r (axis i) = Real.exp (r i) • axis i := by
  ext j
  rw [stretch_apply, PiLp.smul_apply, axis_coord]
  split <;> simp_all

end PositionProof
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

def action (q : Spin n) : Action n := q.toLinearIsometry.toContinuousLinearMap

theorem compact_actions (n : ℕ) : IsCompact (Set.range (action (n := n))) := by
  have he : Set.range (action (n := n)) = {q : Action n | ∀ x, ‖q x‖ = ‖x‖} := by
    ext q
    constructor
    · rintro ⟨q, rfl⟩
      exact q.norm_map
    · intro h
      let u : Eu n →ₗᵢ[ℝ] Eu n := ⟨q.toLinearMap, h⟩
      exact ⟨u.toLinearIsometryEquiv rfl, rfl⟩
  rw [he]
  have hc : IsClosed {q : Action n | ∀ x, ‖q x‖ = ‖x‖} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  refine (isCompact_closedBall (0 : Action n) 1).of_isClosed_subset hc ?_
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right]
  exact q.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact (hq x).le

def penalty (t : ℝ) (r : Fin n → ℝ) : ℝ := (∑ i, (r i)^2) / (2*t)

def objective (F : Profile n) (t : ℝ) (r : Fin n → ℝ) (q : Spin n) : ℝ :=
  energy F (chart r q).toLinearMap + penalty t r

def Minimizes (F : Profile n) (t R : ℝ) (r : Fin n → ℝ) (q : Spin n) : Prop :=
  (∀ i, |r i| ≤ R) ∧ ∀ s : Fin n → ℝ, (∀ i, |s i| ≤ R) →
    ∀ p : Spin n, objective F t r q ≤ objective F t s p

theorem energy_continuous {X : Type} [TopologicalSpace X] (F : Profile n)
    (g : X → Operator n) (hg : ∀ v, Continuous (fun x => g x v))
    {x : X} (hi : Function.Injective (g x)) : ContinuousAt (fun y => energy F (g y)) x := by
  unfold energy Finsupp.sum
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun U _ => ?_
  change ContinuousAt (fun y => F U * volume U (g y)) x
  let e := stdOrthonormalBasis ℝ U
  let A := fun y => Matrix.gram ℝ (fun i => g y (e i : Eu n))
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    exact (hg _).inner (hg _)
  have hv (y) : volume U (g y) = Real.log (A y).det / 2 := by
    unfold volume A
    rw [gram_volume U _ e, Real.log_pow]
    push_cast
    ring
  simp_rw [hv]
  refine continuousAt_const.mul ?_
  exact (hA.matrix_det.continuousAt.log (by
    unfold A
    rw [gram_volume U _ e]
    exact pow_ne_zero _ (normDet_ne U hi))).div_const _

def move (p : (Fin n → ℝ) × Action n) : Operator n :=
  (stretch p.1).toLinearMap.comp p.2.toLinearMap

theorem move_continuous (v : Eu n) : Continuous (fun p => move p v) := by
  let f (p : (Fin n → ℝ) × Action n) (i : Fin n) := Real.exp (p.1 i) * (p.2 v) i
  have h : Continuous f := by
    apply continuous_pi
    intro i
    have hv : Continuous (fun p : (Fin n → ℝ) × Action n => p.2 v) := by fun_prop
    exact (by fun_prop : Continuous (fun p : (Fin n → ℝ) × Action n => Real.exp (p.1 i))).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hv)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp h

def box (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-R) R

theorem mem_box {r : Fin n → ℝ} {R : ℝ} : r ∈ box n R ↔ ∀ i, |r i| ≤ R :=
  ⟨fun h i => abs_le.mpr (h i (Set.mem_univ _)), fun h i _ => abs_le.mp (h i)⟩

def extended (F : Profile n) (t : ℝ) (p : (Fin n → ℝ) × Action n) :=
  energy F (move p) + penalty t p.1

theorem extended_chart (F : Profile n) (t : ℝ) (s : Fin n → ℝ) (q : Spin n) :
    extended F t (s, action q) = objective F t s q := rfl

theorem extended_continuous (F : Profile n) (t : ℝ) (s : Fin n → ℝ) (q : Spin n) :
    ContinuousAt (extended F t) (s, action q) := by
  have hinj : Function.Injective (move (s, action q)) := (chart s q).injective
  have hp : Continuous (fun z : (Fin n → ℝ) × Action n => penalty t z.1) := by
    unfold penalty
    fun_prop
  exact (energy_continuous F move move_continuous hinj).add hp.continuousAt

theorem box_minimum (F : Profile n) (t R : ℝ) (hR : 0 ≤ R) :
    ∃ r q, Minimizes F t R r q := by
  let K := box n R ×ˢ Set.range (action (n := n))
  have hc : IsCompact (box n R) := isCompact_univ_pi fun _ => isCompact_Icc
  have hK : IsCompact K := hc.prod (compact_actions n)
  let e := LinearIsometryEquiv.refl ℝ (Eu n)
  have hn : K.Nonempty := ⟨(0, action e), mem_box.mpr (by simpa using fun _ : Fin n => hR), e, rfl⟩
  have hl : ContinuousOn (extended F t) K := by
    intro p hp
    obtain ⟨s, u⟩ := p
    obtain ⟨q, eq⟩ := hp.2
    change action q = u at eq
    subst u
    exact (extended_continuous F t s q).continuousWithinAt
  obtain ⟨⟨r, u⟩, hp, hmin⟩ := hK.exists_isMinOn hn hl
  obtain ⟨q, eq⟩ := hp.2
  change action q = u at eq
  subst u
  refine ⟨r, q, mem_box.mp hp.1, ?_⟩
  intro s hs p
  rw [← extended_chart, ← extended_chart]
  exact hmin (show (s, action p) ∈ K from ⟨mem_box.mpr hs, p, rfl⟩)

end PositionProof
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

def radius (F : Profile n) (t : ℝ) := t * ∑ U ∈ F.support, |F U|

theorem diag_bound (g : Frame n) (F : Profile n) (t : ℝ) (ht : 0 < t) (i : Fin n) :
    |-t * ⟪op g F (axis i), axis i⟫| ≤ radius F t := by
  rw [abs_mul, abs_neg, abs_of_pos ht, radius]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  unfold op Finsupp.sum
  rw [LinearMap.sum_apply, sum_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U _ => ?_)
  rw [LinearMap.smul_apply, real_inner_smul_left, abs_mul]
  have h : ‖axis i‖ = 1 := by simp [axis]
  refine mul_le_of_le_one_right (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans ?_)
  rw [h, mul_one]
  exact (Submodule.norm_starProjection_apply_le _ (axis i)).trans h.le

/-- Vary a single logarithmic singular value. -/
def step (r : Fin n → ℝ) (i : Fin n) (s : ℝ) := Function.update r i (r i + s)

theorem step_zero (r : Fin n → ℝ) (i : Fin n) : step r i 0 = r := by
  simp [step]

theorem step_action (r : Fin n → ℝ) (q : Spin n) (i : Fin n) (s : ℝ) (x : Eu n) :
    chart (step r i s) q x = chart r q x +
      ((Real.exp s - 1) * (chart r q x i)) • axis i := by
  ext j
  simp only [chart_apply, PiLp.add_apply, PiLp.smul_apply, axis_coord, smul_eq_mul]
  by_cases h : i = j
  · subst j
    simp only [step, Function.update_self, Real.exp_add, ite_true]
    ring
  simp [step, h, Ne.symm h]

theorem energy_step (F : Profile n) (r : Fin n → ℝ) (q : Spin n) (i : Fin n) :
    HasDerivAt (fun s => energy F (chart (step r i s) q).toLinearMap)
      ⟪op (chart r q) F (axis i), axis i⟫ 0 := by
  let b := fun x : Eu n => x i • axis i
  have hp (y : Eu n) :
      HasDerivAt (fun s => chart (step r i s) q y) (b (chart r q y)) 0 := by
    simp_rw [step_action]
    apply HasDerivAt.const_add
    simpa only [b, Real.exp_zero, one_mul] using!
      ((((Real.hasDerivAt_exp 0).sub_const 1).mul_const (chart r q y i)).smul_const (axis i))
  have hb (y : Eu n) : ⟪b y, y⟫ = 1 * (⟪y, axis i⟫ * ⟪y, axis i⟫) := by
    simp only [b, real_inner_smul_left, axis_inner, inner_axis, one_mul]
  simpa only [one_mul] using! energy_velocity F (chart r q)
    (fun s => (chart (step r i s) q).toLinearMap)
    (fun _ => (chart _ _).injective) (by rw [step_zero]) b hp _ _ 1 hb

theorem penalty_step (t : ℝ) (r : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun s => penalty t (step r i s)) (r i / t) 0 := by
  let c := ∑ j ∈ Finset.univ.erase i, (r j)^2
  have h (s : ℝ) : penalty t (step r i s) = (c + (r i + s)^2) / (2 * t) := by
    unfold penalty
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 2
    · exact Finset.sum_congr rfl fun j hj => by simp [step, (Finset.mem_erase.mp hj).1]
    · simp [step]
  simp_rw [h]
  convert! ((((hasDerivAt_id' (0 : ℝ)).const_add (r i)).pow 2).const_add c).div_const (2*t) using 1
  ring

theorem diag_eq {F : Profile n} {t : ℝ} (ht : 0 < t)
    {r : Fin n → ℝ} {q : Spin n} (hm : Minimizes F t (radius F t) r q) (i : Fin n) :
    r i = -t * ⟪op (chart r q) F (axis i), axis i⟫ := by
  let a := ⟪op (chart r q) F (axis i), axis i⟫
  let s := Set.Icc (-radius F t - r i) (radius F t - r i)
  have hmin : IsMinOn (fun u => objective F t (step r i u) q) s 0 := by
    intro u hu
    change objective F t (step r i 0) q ≤ objective F t (step r i u) q
    rw [step_zero]
    apply hm.2
    intro j
    by_cases h : j = i
    · subst j
      rw [step, Function.update_self, abs_le]
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · simpa [step, h] using hm.1 j
  have hy : -t * a - r i ∈ s := by
    obtain ⟨hl, hu⟩ := abs_le.mp (diag_bound (chart r q) F t ht i)
    exact ⟨sub_le_sub hl le_rfl, sub_le_sub hu le_rfl⟩
  have hz : (0 : ℝ) ∈ s := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hm.1 i)
    exact ⟨by linarith, by linarith⟩
  have hd : HasDerivAt (fun u => objective F t (step r i u) q) (a + r i / t) 0 :=
    (energy_step F r q i).add (penalty_step t r i)
  have hk : 0 ≤ (-t * a - r i) * (a + r i / t) := by
    have hcone := sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (𝕜 := ℝ) _ _).segment_subset hz hy)
    simpa only [sub_zero, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      using! hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasDerivWithinAt hcone
  change r i = -t * a
  have hmul := mul_nonneg ht.le hk
  field_simp at hmul
  nlinarith [sq_nonneg (t * a + r i)]

end PositionProof
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

/-- A plane rotation encoded by the two coordinates that it changes. -/
def plane (i j : Fin n) (c s : ℝ) (x : Eu n) : Eu n :=
  x + ((c - 1) * x i - s * x j) • axis i + (s * x i + (c - 1) * x j) • axis j

theorem plane_norm {i j : Fin n} (hij : i ≠ j) (c s : ℝ)
    (hcs : c^2 + s^2 = 1) (x : Eu n) : ‖plane i j c s x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [plane, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, axis_inner, inner_axis, axis_coord, hij, Ne.symm hij,
    ite_false, ite_true]
  linear_combination (x i ^ 2 + x j ^ 2) * hcs

def turn {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (hcs : c^2 + s^2 = 1) : Spin n :=
  let u : Eu n →ₗᵢ[ℝ] Eu n :=
    { toFun := plane i j c s
      map_add' := by
        intro x y
        simp only [plane, PiLp.add_apply]
        module
      map_smul' := by
        intro a x
        simp only [plane, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        module
      norm_map' := plane_norm hij c s hcs }
  u.toLinearIsometryEquiv rfl

theorem turn_apply {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (hcs : c^2 + s^2 = 1) (x : Eu n) :
    turn hij c s hcs x = plane i j c s x := rfl

theorem turn_comm {r : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (he : r i = r j) (c s : ℝ) (hcs : c^2 + s^2 = 1) (x : Eu n) :
    stretch r (turn hij c s hcs x) = turn hij c s hcs (stretch r x) := by
  simp only [turn_apply, plane, map_add, map_smul, stretch_axis, stretch_apply, he]
  module

theorem turn_back {i j : Fin n} (hij : i ≠ j) (c s : ℝ) (hcs : c^2 + s^2 = 1) :
    turn hij c s hcs (c • axis i - s • axis j) = axis i := by
  rw [turn_apply]
  simp only [plane, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, axis_coord,
    hij, Ne.symm hij, ite_false, ite_true]
  calc
    _ = (c^2 + s^2) • axis i := by module
    _ = axis i := by rw [hcs, one_smul]

def orbit {i j : Fin n} (hij : i ≠ j) (q : Spin n) (t : ℝ) : Spin n :=
  q.trans (turn hij (Real.cos t) (Real.sin t) (Real.cos_sq_add_sin_sq t))

theorem orbit_zero {i j : Fin n} (hij : i ≠ j) (q : Spin n) : orbit hij q 0 = q := by
  ext x
  simp [orbit, turn_apply, plane]

theorem orbit_velocity {i j : Fin n} (hij : i ≠ j) (q : Spin n) (r : Fin n → ℝ) (y : Eu n) :
    HasDerivAt (fun t => chart r (orbit hij q t) y)
      ((-(q y j) * Real.exp (r i)) • axis i + (q y i * Real.exp (r j)) • axis j) 0 := by
  have he (t : ℝ) : chart r (orbit hij q t) y =
      stretch r (q y) +
        ((Real.cos t - 1) * q y i - Real.sin t * q y j) • (Real.exp (r i) • axis i) +
        (Real.sin t * q y i + (Real.cos t - 1) * q y j) • (Real.exp (r j) • axis j) := by
    change stretch r (plane i j (Real.cos t) (Real.sin t) (q y)) = _
    rw [plane, map_add, map_add, map_smul, map_smul, stretch_axis, stretch_axis]
  simp_rw [he]
  have hc := (Real.hasDerivAt_cos 0).sub_const 1
  have hs := Real.hasDerivAt_sin 0
  have hi := ((hc.mul_const (q y i)).sub (hs.mul_const (q y j))).smul_const
    (Real.exp (r i) • axis i)
  have hj := ((hs.mul_const (q y i)).add (hc.mul_const (q y j))).smul_const
    (Real.exp (r j) • axis j)
  simpa only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_sub, add_zero, smul_smul] using! (hi.const_add (stretch r (q y))).add hj

end PositionProof
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

/-- The angular derivative measures a mixed entry of the weighted projection. -/
theorem mixed_eq {F : Profile n} {t R : ℝ} {r : Fin n → ℝ} {q : Spin n}
    (hm : Minimizes F t R r q) {i j : Fin n} (hij : i ≠ j) (h : r i ≠ r j) :
    ⟪op (chart r q) F (axis i), axis j⟫ = 0 := by
  let c := Real.exp (r j) / Real.exp (r i)
  let s := Real.exp (r i) / Real.exp (r j)
  let b (y : Eu n) := (-s * y j) • axis i + (c * y i) • axis j
  have dh (y : Eu n) :
      HasDerivAt (fun u => chart r (orbit hij q u) y) (b (chart r q y)) 0 := by
    have e : b (chart r q y) =
        (-q y j * Real.exp (r i)) • axis i + (q y i * Real.exp (r j)) • axis j := by
      unfold b s c
      rw [chart_apply, chart_apply]
      congr 2 <;> field_simp
    rw [e]
    exact orbit_velocity hij q r y
  have hb (y : Eu n) : ⟪b y, y⟫ = (c-s) * (⟪y, axis i⟫ * ⟪y, axis j⟫) := by
    simp only [b, inner_add_left, real_inner_smul_left, inner_axis, axis_inner]
    ring
  have hd := energy_velocity F (chart r q)
    (fun u => (chart r (orbit hij q u)).toLinearMap)
    (fun u => (chart r (orbit hij q u)).injective)
    (by rw [orbit_zero]) b dh _ _ _ hb
  have hmin : IsLocalMin (fun u => objective F t r (orbit hij q u)) 0 := by
    apply Eventually.of_forall
    intro u
    change objective F t r (orbit hij q 0) ≤ _
    rw [orbit_zero]
    exact hm.2 r hm.1 _
  have hz := hmin.hasDerivAt_eq_zero (hd.add_const (penalty t r))
  have ne : c - s ≠ 0 := by
    refine sub_ne_zero.mpr fun he => h ?_
    have ht := (div_eq_div_iff (Real.exp_ne_zero _) (Real.exp_ne_zero _)).mp he
    apply Real.exp_injective
    nlinarith [Real.exp_pos (r i), Real.exp_pos (r j)]
  exact (mul_eq_zero.mp hz).resolve_left ne

theorem energy_rotate (F : Profile n) (g : Frame n) (u : Spin n) :
    energy F (g.trans u.toLinearEquiv).toLinearMap = energy F g.toLinearMap := by
  unfold energy Finsupp.sum
  refine Finset.sum_congr rfl fun U _ => ?_
  change F U * volume U (u.toLinearEquiv.toLinearMap.comp g.toLinearMap) = _
  rw [volume_comp U u.injective g.injective]
  let v := u.toLinearIsometry.comp (U.map g.toLinearMap).subtypeₗᵢ
  have he : volume (U.map g.toLinearMap) u.toLinearEquiv.toLinearMap = 0 := by
    change Real.log v.toLinearMap.normDet = 0
    rw [LinearIsometry.normDet_eq_one, Real.log_one]
  rw [he, zero_add]

theorem op_rotate (F : Profile n) (g : Frame n) (u : Spin n) (x : Eu n) :
    op (g.trans u.toLinearEquiv) F (u x) = u (op g F x) := by
  unfold op Finsupp.sum
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
  change F U • pr (U.map (u.toLinearEquiv.toLinearMap.comp g.toLinearMap)) (u x) =
    F U • u (pr (U.map g.toLinearMap) x)
  rw [Submodule.map_comp]
  have he := Submodule.starProjection_map_apply u (U.map g.toLinearMap) (u x)
  rw [u.symm_apply_apply] at he
  exact congrArg (fun y : Eu n => F U • y) he

theorem op_symm (g : Frame n) (F : Profile n) (x y : Eu n) :
    ⟪op g F x, y⟫ = ⟪op g F y, x⟫ := by
  unfold op Finsupp.sum
  rw [LinearMap.sum_apply, LinearMap.sum_apply, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_left]
  congr 1
  exact (Submodule.inner_starProjection_left_eq_right _ x y).trans (real_inner_comm _ _)

end PositionProof
end ReefObstruction
end

noncomputable section
namespace ReefObstruction

open scoped Classical RealInnerProductSpace
open Module Filter Topology

namespace PositionProof

variable {n : ℕ}

theorem turn_chart {r : Fin n → ℝ} {i j : Fin n} (hij : i ≠ j)
    (he : r i = r j) (q : Spin n) (c s : ℝ) (hcs : c^2 + s^2 = 1) :
    chart r (q.trans (turn hij c s hcs)) =
      (chart r q).trans (turn hij c s hcs).toLinearEquiv :=
  LinearEquiv.ext fun x => turn_comm hij he c s hcs (q x)

/-- A repeated logarithmic singular value leaves the minimizer invariant
under rotations of that plane. Test its diagonal in a second basis. -/
theorem repeated_eq {F : Profile n} {t : ℝ} (ht : 0 < t)
    {r : Fin n → ℝ} {q : Spin n} (hm : Minimizes F t (radius F t) r q)
    {i j : Fin n} (hij : i ≠ j) (he : r i = r j) :
    ⟪op (chart r q) F (axis i), axis j⟫ = 0 := by
  have hcs : (3/5 : ℝ)^2 + (4/5 : ℝ)^2 = 1 := by norm_num
  let u := turn hij (3/5) (4/5) hcs
  have eq : chart r (q.trans u) = (chart r q).trans u.toLinearEquiv :=
    turn_chart hij he q (3/5) (4/5) hcs
  have ho : objective F t r (q.trans u) = objective F t r q := by
    unfold objective
    rw [eq, energy_rotate]
  have hmin : Minimizes F t (radius F t) r (q.trans u) :=
    ⟨hm.1, fun s hs p => ho.le.trans (hm.2 s hs p)⟩
  let v := (3/5 : ℝ) • axis i - (4/5 : ℝ) • axis j
  have hv : u v = axis i := turn_back hij (3/5) (4/5) hcs
  have hq := diag_eq ht hmin i
  rw [eq, ← hv, op_rotate, u.inner_map_map] at hq
  have hi := diag_eq ht hm i
  have hj := diag_eq ht hm j
  unfold v at hq
  rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    op_symm _ _ (axis j) (axis i)] at hq
  apply (mul_eq_zero.mp (show t * ⟪op (chart r q) F (axis i), axis j⟫ = 0 by
    linarith only [hi, hj, he, hq])).resolve_left ht.ne'

theorem eigen {F : Profile n} {t : ℝ} (ht : 0 < t)
    {r : Fin n → ℝ} {q : Spin n} (hm : Minimizes F t (radius F t) r q) (i : Fin n) :
    op (chart r q) F (axis i) = ⟪op (chart r q) F (axis i), axis i⟫ • axis i := by
  ext j
  rw [PiLp.smul_apply, axis_coord, smul_eq_mul, ← inner_axis]
  by_cases h : i = j
  · subst j
    simp
  rw [ite_eq_right h, mul_zero]
  by_cases he : r i = r j
  · exact repeated_eq ht hm h he
  exact mixed_eq hm h he

end PositionProof

open PositionProof in
theorem positioned (n : ℕ) : Positioned n := by
  intro F _ t ht
  have hR : 0 ≤ radius F t := mul_nonneg ht.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  obtain ⟨r, q, hm⟩ := box_minimum F t (radius F t) hR
  let v := EuclideanSpace.basisFun (Fin n) ℝ
  have ve (i : Fin n) : v i = axis i := EuclideanSpace.basisFun_apply _ _ _
  let a := fun i => ⟪op (chart r q) F (axis i), axis i⟫
  refine ⟨chart r q, v.map q.symm, v, a, ?_, ?_⟩
  · intro i
    rw [OrthonormalBasis.map_apply, ve]
    change stretch r (q (q.symm (axis i))) = Real.exp (-t * a i) • axis i
    rw [q.apply_symm_apply, stretch_axis, show -t * a i = r i from (diag_eq ht hm i).symm]
  · intro i
    rw [ve]
    exact eigen ht hm i

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}
open Finset
abbrev Axes (n : ℕ) := OrthonormalBasis (Fin n) ℝ (Eu n)

namespace Spectrum

variable (a : Fin n → ℝ) (u : Axes n)

def levels : Finset ℝ := univ.image a
def above (r : ℝ) := univ.filter fun i => r ≤ a i

theorem stair (s : Finset ℝ) :
    ∃ w : ℝ → ℝ, (∀ r ∈ s, (∃ p ∈ s, p < r) → 0 ≤ w r) ∧
      ∀ p ∈ s, ∑ r ∈ s, (if r ≤ p then w r else 0) = p := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert t s ht ih =>
    have hts : t ∉ s := fun h => lt_irrefl t (ht t h)
    by_cases ne : s.Nonempty
    · obtain ⟨w, hp, hs⟩ := ih
      let m := s.max' ne
      have hmem : m ∈ s := max'_mem _ _
      let v (r : ℝ) := if r = t then t - m else w r
      have hkeep (r) (hr : r ∈ s) : v r = w r := ite_eq_right (ht r hr).ne
      refine ⟨v, ?_, ?_⟩
      · intro r hr hmin
        rcases mem_insert.mp hr with rfl | hr
        · simpa only [v, ite_true] using sub_nonneg.mpr (ht m hmem).le
        · rw [hkeep r hr]
          apply hp r hr
          obtain ⟨p,hp',hlt⟩ := hmin
          rcases mem_insert.mp hp' with h | h
          · exact (hlt.not_ge (h.symm ▸ (ht r hr).le)).elim
          · exact ⟨p,h,hlt⟩
      · intro p hp'
        rw [sum_insert hts]
        have tr : (∑ r ∈ s, if r ≤ p then v r else 0) =
            ∑ r ∈ s, if r ≤ p then w r else 0 := by
          exact sum_congr rfl fun r h => by rw [hkeep _ h]
        rw [tr]
        rcases mem_insert.mp hp' with rfl | h
        · have hv := hs m hmem
          rw [show (∑ r ∈ s, if r ≤ m then w r else 0) =
              ∑ r ∈ s, w r from sum_congr rfl fun r h => ite_eq_left (le_max' s r h)] at hv
          rw [show (∑ r ∈ s, if r ≤ p then w r else 0) =
              ∑ r ∈ s, w r from sum_congr rfl fun r h => ite_eq_left (ht r h).le]
          simp [v,hv]
        · rw [hs p h, ite_eq_right (ht p h).not_ge, zero_add]
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨id, by simp⟩

def hull (s : Finset (Fin n)) : Sub n :=
  Submodule.span ℝ (Set.range (fun i : ↥s => u i.val))

theorem hull_mono : Monotone (hull u) := by
  intro s t h
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨⟨i.val,h i.property⟩,rfl⟩

theorem hull_univ : hull u univ = ⊤ := by
  have b : Set.range (fun i : ↥(univ : Finset (Fin n)) => u i.val) = Set.range u := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩;exact ⟨i.val,rfl⟩,by rintro ⟨i,rfl⟩;exact ⟨⟨i,mem_univ _⟩,rfl⟩⟩
  rw [hull,b]
  simpa only [OrthonormalBasis.coe_toBasis] using u.toBasis.span_eq

theorem hull_dim (s : Finset (Fin n)) : finrank ℝ (hull u s) = s.card := by
  have h : LinearIndependent ℝ (fun i : ↥s => u i.val) :=
    u.orthonormal.linearIndependent.comp _ Subtype.val_injective
  rw [hull,finrank_span_eq_card h,Fintype.card_coe]

theorem above_antitone : Antitone (above a) := by
  intro r t h i hi
  exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hi).2⟩

theorem above_chain (r t : ℝ) : above a r ≤ above a t ∨ above a t ≤ above a r :=
  (le_total t r).imp (fun h => above_antitone a h) (fun h => above_antitone a h)

theorem above_min {r : ℝ} (h : ¬∃ p ∈ levels a, p < r) : above a r = univ :=
  eq_univ_of_forall fun i => mem_filter.mpr ⟨mem_univ _, le_of_not_gt
    (fun lt => h ⟨_, mem_image_of_mem a (mem_univ i), lt⟩)⟩

def lift (w : ℝ → ℝ) : Profile n :=
  ∑ r ∈ levels a, Finsupp.single (hull u (above a r)) (w r)

variable {a u}
theorem lift_pos (w : ℝ → ℝ) (hp : ∀ r ∈ levels a, (∃ p ∈ levels a, p < r) → 0 ≤ w r) :
    admissible (lift a u w) := by
  intro U hU
  unfold lift
  rw [Finsupp.finsetSum_apply]
  refine sum_nonneg fun r hr => ?_
  rw [Finsupp.single_apply]
  split
  · rename_i e
    apply hp r hr
    by_contra h
    rw [above_min a h,hull_univ] at e
    exact hU e.symm
  · exact le_rfl

theorem lift_chain (a : Fin n → ℝ) (u : Axes n) (w : ℝ → ℝ) : nested (lift a u w) := by
  have origin (X) (h : X ∈ (lift a u w).support) : ∃ t, hull u (above a t) = X := by
    by_contra! hn
    apply Finsupp.mem_support_iff.mp h
    simp [lift,Finsupp.finsetSum_apply,hn]
  intro U hu V hv
  obtain ⟨r,rfl⟩ := origin U hu
  obtain ⟨s,rfl⟩ := origin V hv
  exact (above_chain a r s).imp (fun h => hull_mono u h) (fun h => hull_mono u h)

theorem layer_pair (a : Fin n → ℝ) (u : Axes n) (w : ℝ → ℝ) (F : Profile n) :
    pairing F (lift a u w) = ∑ r ∈ levels a, w r * mass F (hull u (above a r)) := by
  unfold lift
  induction levels a using Finset.induction_on with
  | empty => simp
  | @insert t s h ih =>
    rw [sum_insert h,sum_insert h,pairing_add_right,pairing_single_right,ih]

theorem layer_mass (a : Fin n → ℝ) (u : Axes n) (w : ℝ → ℝ) (U : Sub n) :
    mass (lift a u w) U =
      ∑ r ∈ levels a, w r * (finrank ℝ (hull u (above a r) ⊓ U : Sub n) : ℝ) := by
  unfold lift
  induction levels a using Finset.induction_on with
  | empty => simp
  | @insert t s h ih =>
    rw [sum_insert h,sum_insert h,mass_add_left,mass_single,ih]

theorem layer_identity {w : ℝ → ℝ}
    (hw : ∀ p ∈ levels a, ∑ r ∈ levels a, (if r ≤ p then w r else 0) = p)
    (p : Fin n → ℝ) :
    ∑ r ∈ levels a, w r * ∑ i ∈ above a r, p i = ∑ i, a i * p i := by
  simp_rw [above, sum_filter, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => lhs; rw [← hw (a i) (mem_image_of_mem a (mem_univ i))]
  simp only [sum_mul,ite_mul,mul_ite,mul_zero,zero_mul]

theorem hull_inter (a : Fin n → ℝ) (u : Axes n) (r s : ℝ) :
    finrank ℝ (hull u (above a r) ⊓ hull u (above a s) : Sub n) =
        ((above a r) ∩ (above a s)).card := by
  rcases above_chain a r s with h|h
  · rw [inf_eq_left.mpr (hull_mono u h),inter_eq_left.mpr h,hull_dim]
  · rw [inf_eq_right.mpr (hull_mono u h),inter_eq_right.mpr h,hull_dim]

theorem layer_norm (u : Axes n) {w : ℝ → ℝ}
    (hw : ∀ p ∈ levels a, ∑ r ∈ levels a, (if r ≤ p then w r else 0) = p) :
    normSq (lift a u w) = ∑ i, a i ^ 2 := by
  have step (s : ℝ) : mass (lift a u w) (hull u (above a s)) = ∑ i ∈ above a s, a i := by
    rw [layer_mass]
    simp_rw [hull_inter]
    have aux := layer_identity hw (fun i => if i ∈ above a s then (1 : ℝ) else 0)
    simpa only [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one,
      mul_ite, mul_zero, filter_mem_eq_inter, univ_inter] using aux
  rw [normSq,layer_pair]
  simp_rw [step]
  simpa only [pow_two] using layer_identity hw a

end Spectrum

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}
open Filter Topology Finset
open scoped RealInnerProductSpace

namespace Spectrum

/-- Singular directions and their logarithmic rates at successive minima. -/
structure Drift (n : ℕ) where
  g : ℕ → Frame n
  u : ℕ → Axes n
  v : ℕ → Axes n
  a : ℕ → Fin n → ℝ
  time : ℕ → ℝ
  limit : Axes n
  rate : Fin n → ℝ
  singular (k) (i) : g k (u k i) = Real.exp (-time k * a k i) • v k i
  late : Tendsto time atTop atTop
  moving (i) : Tendsto (fun k => u k i) atTop (𝓝 (limit i))
  converge (i) : Tendsto (fun k => a k i) atTop (𝓝 (rate i))

namespace Drift
variable (d : Drift n)

theorem coord (k : ℕ) (i : Fin n) (x : Eu n) :
    ⟪d.v k i, d.g k x⟫ =
      Real.exp (-d.time k * d.a k i) * ⟪d.u k i, x⟫ := by
  have h := (d.u k).sum_repr x
  conv_lhs => rw [← h, map_sum, inner_sum]
  rw [sum_eq_single i]
  · rw [map_smul, d.singular, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, (d.v k).orthonormal.1 i, (d.u k).repr_apply_apply]
    ring
  · intro j _ hij
    rw [map_smul, d.singular, real_inner_smul_right, real_inner_smul_right,
      (d.v k).orthonormal.2 hij.symm, mul_zero, mul_zero]
  · simp

theorem ratio {i j : Fin n} (h : d.rate j < d.rate i) :
    Tendsto (fun k => Real.exp (-d.time k * d.a k i) / Real.exp (-d.time k * d.a k j))
      atTop (𝓝 0) := by
  have z := d.late.atTop_mul_pos (sub_pos.mpr h) ((d.converge i).sub (d.converge j))
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp z)
  refine ht.congr fun k => ?_
  simp only [Function.comp_apply, ← Real.exp_sub]
  congr 1
  ring

theorem vanish_aux (k : ℕ) (x : Eu n) (h : ‖d.g k x‖ ≤ 1) (i j : Fin n)
    {ε : ℝ} (he : 0 < ε) (hi : ε ≤ |⟪d.v k i, d.g k x⟫|) :
    ε * |⟪d.u k j, ‖x‖⁻¹ • x⟫| ≤
      Real.exp (-d.time k * d.a k i) / Real.exp (-d.time k * d.a k j) := by
  have bd (l : Fin n) (y : Eu n) (p : Axes n) : |⟪p l, y⟫| ≤ ‖y‖ := by
    simpa only [p.orthonormal.1 l,one_mul] using abs_real_inner_le_norm (p l) y
  have hj := (bd j _ (d.v k)).trans h
  rw [coord, abs_mul, Real.abs_exp] at hi hj
  have hx : ε ≤ Real.exp (-d.time k * d.a k i) * ‖x‖ :=
    hi.trans (mul_le_mul_of_nonneg_left (bd _ _ _) (Real.exp_pos _).le)
  have hn : 0 < ‖x‖ := pos_of_mul_pos_right (he.trans_le hx) (Real.exp_pos _).le
  rw [real_inner_smul_right, abs_mul,abs_of_pos (inv_pos.mpr hn)]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ Real.exp (-d.time k * d.a k i) * ‖x‖ *
          (‖x‖⁻¹ * |⟪d.u k j, x⟫|) * Real.exp (-d.time k * d.a k j) := by gcongr
    _ = Real.exp (-d.time k * d.a k i) *
          (Real.exp (-d.time k * d.a k j) * |⟪d.u k j, x⟫|) := by
        field_simp
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le hj

theorem scatter (L : Sub n) (r : ℝ)
    (h : Disjoint L (hull d.limit (above d.rate r))) (i : Fin n) (hi : r ≤ d.rate i) :
    Tendsto (fun k => ‖pr (L.map (d.g k).toLinearMap) (d.v k i)‖ ^ 2) atTop (𝓝 0) := by
  let z (k : ℕ) := pr (L.map (d.g k).toLinearMap) (d.v k i)
  have hz (k) : ‖z k‖ ≤ 1 := (pr_norm_le ..).trans (d.v k |>.orthonormal.1 i).le
  have mem (k) : z k ∈ L.map (d.g k).toLinearMap := pr_mem _ _
  choose x hx ex using mem
  change ∀ k, d.g k (x k) = z k at ex
  by_contra hn
  obtain ⟨ε,he,hne⟩ : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ k in atTop, ε ≤ ‖z k‖ ^ 2 := by
    by_contra! no
    apply hn
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hh : ∀ᶠ k in atTop, ‖z k‖ ^ 2 < ε := by simpa only [not_frequently,not_le] using no ε he
    filter_upwards [hh] with k hk
    change dist (‖z k‖ ^ 2) 0 < ε
    rwa [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖z k‖))]
  obtain ⟨φ,hφ,b⟩ := exists_seq_forall_of_frequently hne
  let y (k : ℕ) := ‖x (φ k)‖⁻¹ • x (φ k)
  have ny (k) : ‖y k‖ = 1 := by
    have q : x (φ k) ≠ 0 := by
      intro e
      have aux := b k
      rw [← ex,e,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at aux
      exact he.not_ge aux
    simp [y,norm_smul,q]
  obtain ⟨w,hw,ψ,hψ,lim⟩ := (isCompact_sphere (0 : Eu n) 1).tendsto_subseq
    (x := y) (fun k => by simpa using ny k)
  have lw : w ∈ L := L.isClosed_of_finiteDimensional.mem_of_tendsto lim
    (Eventually.of_forall fun k => L.smul_mem _ (hx _))
  have lt : Tendsto (φ ∘ ψ) atTop atTop := hφ.comp hψ.tendsto_atTop
  have vanish (j : Fin n) (hj : j ∉ above d.rate r) : ⟪d.limit j,w⟫ = 0 := by
    have less : d.rate j < r := by simpa [above] using hj
    have a := ((d.moving j).comp lt).inner (𝕜 := ℝ) lim
    have bound := le_of_tendsto_of_tendsto (a.abs.const_mul ε)
      ((d.ratio (less.trans_le hi)).comp lt) (Eventually.of_forall fun k => by
        apply d.vanish_aux (φ (ψ k)) (x (φ (ψ k))) _ i j he
        · rw [ex,show ⟪d.v (φ (ψ k)) i, z (φ (ψ k))⟫ = ‖z (φ (ψ k))‖ ^ 2 from pr_inner ..,
            abs_of_nonneg (sq_nonneg _)]
          exact b _
        · rw [ex]
          exact hz _)
    by_contra neq
    exact (mul_pos he (abs_pos.mpr neq)).not_ge bound
  have hw' : w ∈ hull d.limit (above d.rate r) := by
    rw [← d.limit.sum_repr w]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j ∈ above d.rate r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩)
    · rw [d.limit.repr_apply_apply,vanish j hj,zero_smul]
      exact Submodule.zero_mem _
  have we := Submodule.disjoint_def.mp h w lw hw'
  simp [we] at hw
end Drift
end Spectrum

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}
open Filter Topology Finset
open scoped RealInnerProductSpace

namespace Spectrum

theorem outside (U H : Sub n) :
    ∃ L : Sub n, L ≤ U ∧ Disjoint L H ∧
      finrank ℝ U = finrank ℝ (H ⊓ U : Sub n) + finrank ℝ L := by
  obtain ⟨K,hK⟩ := (H ⊓ U : Sub n).exists_isCompl
  let L := K ⊓ U
  have h : (H ⊓ U) ⊔ L = U := by
    rw [show L = K ⊓ U from rfl, ← sup_inf_assoc_of_le K (inf_le_right : H ⊓ U ≤ U),
      hK.sup_eq_top, top_inf_eq]
  have h' : (H ⊓ U) ⊓ L = ⊥ :=
    (hK.disjoint.mono_right inf_le_left).eq_bot
  refine ⟨L,inf_le_right,?_,?_⟩
  · rw [disjoint_iff]
    rw [show L ⊓ H = (H ⊓ U) ⊓ L by
      rw [inf_assoc H U L,inf_eq_right.mpr (show L ≤ U from inf_le_right),inf_comm],h']
  · have eq := Submodule.finrank_sup_add_finrank_inf_eq (H ⊓ U) L
    rwa [h,h',finrank_bot,add_zero] at eq

namespace Drift
variable (d : Drift n)

def weight (U : Sub n) (k : ℕ) (i : Fin n) :=
  ‖pr (U.map (d.g k).toLinearMap) (d.v k i)‖ ^ 2

theorem weight_bound (U : Sub n) (k : ℕ) (i : Fin n) : d.weight U k i ∈ Set.Icc 0 1 := by
  have l : ‖pr (U.map (d.g k).toLinearMap) (d.v k i)‖ ≤ 1 :=
    (pr_norm_le ..).trans ((d.v k).orthonormal.1 i).le
  exact ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) l⟩

theorem weight_sum (U : Sub n) (k : ℕ) : ∑ i, d.weight U k i = finrank ℝ U := by
  have h := pr_trace (U.map (d.g k).toLinearMap)
  rw [tr,LinearMap.trace_eq_sum_inner _ (d.v k),
    ← (Submodule.equivMapOfInjective _ (d.g k).injective U).finrank_eq] at h
  simpa only [pr_inner,weight] using h

theorem partial_bound {L U : Sub n} (le : L ≤ U) (s : Finset (Fin n)) (k : ℕ) :
    ∑ i ∈ s, d.weight U k i - ∑ i ∈ s, d.weight L k i ≤
      (finrank ℝ U : ℝ) - finrank ℝ L := by
  rw [← d.weight_sum U k,← d.weight_sum L k,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => sub_nonneg.mpr ?_
  exact pow_le_pow_left₀ (norm_nonneg _) (pr_norm_mono (Submodule.map_mono le) _) 2

theorem weight_limit (U : Sub n) {p : Fin n → ℝ}
    (hp : ∀ i, Tendsto (fun k => d.weight U k i) atTop (𝓝 (p i))) (r : ℝ) :
    ∑ i ∈ above d.rate r, p i ≤ (finrank ℝ (hull d.limit (above d.rate r) ⊓ U : Sub n) : ℝ) := by
  obtain ⟨L,le,h,hd⟩ := outside U (hull d.limit (above d.rate r))
  have ht : Tendsto (fun k => ∑ i ∈ above d.rate r, d.weight U k i) atTop
      (𝓝 (∑ i ∈ above d.rate r, p i)) := tendsto_finsetSum _ fun i _ => hp i
  have hz : Tendsto (fun k => ∑ i ∈ above d.rate r, d.weight L k i) atTop (𝓝 0) := by
    simpa only [sum_const_zero,weight] using (tendsto_finsetSum (above d.rate r)
      fun i hi => d.scatter L r h i (mem_filter.mp hi).2)
  have hb := le_of_tendsto (ht.sub hz) (Eventually.of_forall (d.partial_bound le _))
  rwa [sub_zero,hd,Nat.cast_add,add_sub_cancel_right] at hb

theorem average_bound (U : Sub n) {p : Fin n → ℝ} {w : ℝ → ℝ}
    (hp : ∀ i, Tendsto (fun k => d.weight U k i) atTop (𝓝 (p i)))
    (hw : ∀ c ∈ levels d.rate, (∃ p ∈ levels d.rate, p < c) → 0 ≤ w c)
    (he : ∀ c ∈ levels d.rate, ∑ r ∈ levels d.rate, (if r ≤ c then w r else 0) = c) :
    ∑ i, d.rate i * p i ≤ mass (lift d.rate d.limit w) U := by
  rw [← layer_identity he, layer_mass]
  refine sum_le_sum fun r hr => ?_
  by_cases h : ∃ p ∈ levels d.rate, p < r
  · exact mul_le_mul_of_nonneg_left (d.weight_limit U hp r) (hw r hr h)
  · have ht : Tendsto (fun k => ∑ i, d.weight U k i) atTop (𝓝 (∑ i, p i)) :=
      tendsto_finsetSum _ fun i _ => hp i
    simp_rw [d.weight_sum] at ht
    rw [above_min d.rate h,hull_univ,top_inf_eq,tendsto_nhds_unique ht tendsto_const_nhds]

end Drift
end Spectrum

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}
open Filter Topology Finset
open scoped RealInnerProductSpace

namespace Spectrum

theorem axes_limit (u : ℕ → Axes n) (x : Fin n → Eu n)
    (hx : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i))) :
    ∃ b : Axes n, ∀ i, b i = x i := by
  have on : Orthonormal ℝ x := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := (hx i).inner (𝕜 := ℝ) (hx j)
    apply tendsto_nhds_unique h
    simp_rw [fun k => orthonormal_iff_ite.mp (u k).orthonormal]
    exact tendsto_const_nhds
  have sp : Submodule.span ℝ (Set.range x) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card on.linearIndependent]
    simp [Eu]
  exact ⟨OrthonormalBasis.mk on sp.ge,fun i => by rw [OrthonormalBasis.coe_mk]⟩

def diag (g : Frame n) (v : Axes n) (U : Sub n) (i : Fin n) :=
  ‖pr (U.map g.toLinearMap) (v i)‖ ^ 2

theorem diag_bound (g : Frame n) (v : Axes n) (U : Sub n) (i : Fin n) :
    |diag g v U i| ≤ 1 := by
  rw [diag,abs_of_nonneg (sq_nonneg (‖pr (U.map g.toLinearMap) (v i)‖))]
  exact pow_le_one₀ (norm_nonneg _) ((pr_norm_le _ _).trans (v.orthonormal.1 i).le)

theorem diagonal_value (g : Frame n) (v : Axes n) (F : Profile n) (i : Fin n) {c : ℝ}
    (h : op g F (v i) = c • v i) : ∑ U ∈ F.support, F U * diag g v U i = c := by
  have e := congrArg (fun x => ⟪v i,x⟫) h
  simp only [op,Finsupp.sum,LinearMap.sum_apply,inner_sum,LinearMap.smul_apply,
    real_inner_smul_right, pr_inner,real_inner_self_eq_norm_sq,v.orthonormal.1 i,
    one_pow,mul_one] at e
  exact e

theorem eigen_square (g : Frame n) (v : Axes n) (F : Profile n) (a : Fin n → ℝ)
    (h : ∀ i, op g F (v i) = a i • v i) : sq (op g F) = ∑ i, a i ^ 2 := by
  rw [sq,dot,tr,LinearMap.trace_eq_sum_inner _ v]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_apply_eq_comp,h,map_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq,v.orthonormal.1 i, mul_one,pow_two]

/-- Simultaneous convergence on the finitely many spaces of the input. -/
theorem select (F : Profile n) (g : ℕ → Frame n) (u v : ℕ → Axes n) :
    ∃ (φ : ℕ → ℕ) (u₀ : Axes n) (p : Sub n → Fin n → ℝ), StrictMono φ ∧
      (∀ i, Tendsto (fun k => u (φ k) i) atTop (𝓝 (u₀ i))) ∧
      ∀ U ∈ F.support, ∀ i,
        Tendsto (fun k => diag (g (φ k)) (v (φ k)) U i) atTop (𝓝 (p U i)) := by
  let point (k : ℕ) : (Fin n → Eu n) × (↥F.support → Fin n → ℝ) :=
    (u k, fun U => diag (g k) (v k) U.val)
  have bound (k) : point k ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    constructor
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      exact fun i => (u k |>.orthonormal.1 i).le
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun U =>
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      exact diag_bound _ _ _ _
  obtain ⟨z,_,φ,mono,lim⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have lim₁ := lim.fst_nhds
  have lim₂ := lim.snd_nhds
  have hx (i : Fin n) : Tendsto (fun k => u (φ k) i) atTop (𝓝 (z.1 i)) := by
    exact tendsto_pi_nhds.mp lim₁ i
  obtain ⟨u₀,e⟩ := axes_limit (fun k => u (φ k)) z.1 hx
  refine ⟨φ,u₀, fun U => if h : U ∈ F.support then z.2 ⟨U,h⟩ else 0, mono,
    fun i => by rw [e]; exact hx i, ?_⟩
  intro U h i
  simp only [dite_eq_left h]
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim₂ ⟨U,h⟩) i

theorem feasible (F : Profile n) (hF : admissible F) (pos : Positioned n) :
    ∃ (d : Drift n) (p : Sub n → Fin n → ℝ),
      (∀ U ∈ F.support, ∀ i, Tendsto (fun k => d.weight U k i) atTop (𝓝 (p U i))) ∧
      (∀ i, ∑ U ∈ F.support, F U * p U i = d.rate i) ∧
      (∀ k, sq (op (d.g k) F) = ∑ i, d.a k i ^ 2) := by
  choose g u v a hg hv using fun k : ℕ => pos F hF (k+1) (by positivity)
  obtain ⟨φ,u₀,p,hφ,hu,hp⟩ := select F g u v
  let d : Drift n :=
    { g := g ∘ φ
      u := u ∘ φ
      v := v ∘ φ
      a := a ∘ φ
      time := fun k => (φ k : ℝ) + 1
      limit := u₀
      rate := fun i => ∑ U ∈ F.support, F U * p U i
      singular := fun k => hg (φ k)
      late := tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
      moving := hu
      converge := by
        intro i
        have hh := tendsto_finsetSum F.support fun U h => (hp U h i).const_mul (F U)
        refine hh.congr fun k => ?_
        exact diagonal_value _ _ _ i (hv _ _) }
  exact ⟨d,p,hp,fun _ => rfl,fun k => eigen_square _ _ _ _ (hv (φ k))⟩

end Spectrum

end ReefObstruction
end

noncomputable section
namespace ReefObstruction
open scoped Classical
open Module

variable {n : ℕ}
open Filter Topology Finset

namespace Spectrum
namespace Drift

variable (d : Drift n)

theorem upper (F : Profile n) (hF : admissible F) (U : Sub n)
    {p : Fin n → ℝ} {w : ℝ → ℝ}
    (hp : ∀ i, Tendsto (fun k => d.weight U k i) atTop (𝓝 (p i)))
    (hw : ∀ c ∈ levels d.rate, (∃ p ∈ levels d.rate, p < c) → 0 ≤ w c)
    (he : ∀ c ∈ levels d.rate, ∑ r ∈ levels d.rate, (if r ≤ c then w r else 0) = c) :
    F U * (∑ i, d.rate i * p i) ≤ F U * mass (lift d.rate d.limit w) U := by
  by_cases ht : U = ⊤
  · subst U
    have h (i) : p i = 1 := by
      refine tendsto_nhds_unique (hp i) ?_
      have e (k) : d.weight ⊤ k i = 1 := by
        have top : (⊤ : Sub n).map (d.g k).toLinearMap = ⊤ :=
          (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr (d.g k).surjective)
        rw [weight,top,pr_fix (Submodule.mem_top), (d.v k).orthonormal.1,one_pow]
      simp_rw [e]
      exact tendsto_const_nhds
    rw [← layer_identity he p, layer_mass]
    have hr (r : ℝ) : finrank ℝ (hull d.limit (above d.rate r) ⊓ ⊤ : Sub n) =
        (above d.rate r).card := by rw [inf_top_eq, hull_dim]
    simp only [h,sum_const,nsmul_eq_mul,mul_one,hr,le_refl]
  · exact mul_le_mul_of_nonneg_left (d.average_bound U hp hw he) (hF U ht)

theorem control (F : Profile n) (hF : admissible F) (p : Sub n → Fin n → ℝ)
    (hp : ∀ U ∈ F.support, ∀ i, Tendsto (fun k => d.weight U k i) atTop (𝓝 (p U i)))
    (ha : ∀ i, ∑ U ∈ F.support, F U * p U i = d.rate i)
    {c : ℝ} (test : ∀ H : Profile n, admissible H → nested H →
      2 * pairing F H ≤ c + normSq H) :
    (∑ i, d.rate i ^ 2) ≤ c := by
  obtain ⟨w,hw,he⟩ := stair (levels d.rate)
  let H := lift d.rate d.limit w
  have heq : normSq H = ∑ i, d.rate i ^ 2 := layer_norm _ he
  have hn : normSq H ≤ pairing F H := by
    rw [heq,pairing_comm,pairing,Finsupp.sum]
    refine le_trans (b := ∑ U ∈ F.support, F U * ∑ i, d.rate i * p U i) ?_
      (sum_le_sum fun U hu => d.upper F hF U (hp U hu) hw he)
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [pow_two]
    conv_lhs => rhs; rw [← ha i]
    rw [Finset.mul_sum]
    exact sum_congr rfl fun U _ => mul_left_comm _ _ _
  have h := test H (lift_pos w hw) (lift_chain d.rate d.limit w)
  rw [← heq]
  linarith

end Drift
end Spectrum

/-- A common frame with small quadratic energy, from the flag tests. -/
theorem balance_of_positioned (pos : Positioned n) : Balance n := by
  intro F hF c test ε hε
  obtain ⟨d,p,hp,ha,hs⟩ := Spectrum.feasible F hF pos
  have h : (∑ i, d.rate i ^ 2) ≤ c := d.control F hF p hp ha test
  have ht : Tendsto (fun k => ∑ i, d.a k i ^ 2) atTop (𝓝 (∑ i, d.rate i ^ 2)) :=
    tendsto_finsetSum _ fun i _ => (d.converge i).pow 2
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (h.trans_lt (lt_add_of_pos_right c hε)))).exists
  exact ⟨d.g k, (hs k).le.trans hk.le⟩

end ReefObstruction
end
