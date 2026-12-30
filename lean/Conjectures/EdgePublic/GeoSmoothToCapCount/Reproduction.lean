import Conjectures.EdgePublic.GeoSmoothToCapCount.Inversion

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def radialMean (d : ℕ) (f : ℝ → ℝ) := ∫ y, f (dist y (e0 d)) ∂sigma d
lemma radialEq (f : ℝ → ℝ) (x : S d) : (∫ y, f (dist y x) ∂sigma d) = radialMean d f := by
  let T := householderIso x
  have hmp := measurePreserving_sphereIsoEquiv_sigma T
  rw [← hmp.integral_comp (sphereIsoEquiv T).measurableEmbedding (fun y => f (dist y x))]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => congrArg f ?_
  change dist (T y.val) x.val = dist y.val (e0 d).val
  rw [← householderIso_apply_e0 x]
  exact T.isometry.dist_eq _ _

lemma singleZero (hd : 2 ≤ d) (x : S d) : sigma d {x} = 0 := by
  have he : {x} = {y : S d | dist y.val x.val ≤ 0} := by
    ext y
    change y = x ↔ dist y x ≤ 0
    simp
  rw [he,sigma_closedCap hd x le_rfl (by norm_num)]
  simp [Afunc]
lemma Kmeas (s : ℝ) : Measurable (K s) := by
  unfold K
  split_ifs <;> fun_prop

lemma power_pull (hd : 2 ≤ d) (M : Mirror d) (x : S d) (p : ℝ) :
    (∫ y, M.J y ^ ((d:ℝ)-p) * (dist y x)^(-(2*p)) ∂sigma d) =
      M.J x ^ p * radialMean d (fun r => r^(-(2*p))) := by
  let f := fun y => dist y (M.T x) ^ (-(2*p))
  rw [← radialEq _ (M.T x), ← M.push hd f (by unfold f; fun_prop), ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  unfold f
  have hp := M.pos x
  have hq := M.pos y
  dsimp only
  rw [M.distEq, Real.mul_rpow (by positivity) dist_nonneg, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show 1 / (2:ℝ) * -(2 * p) = -p by ring,
    Real.mul_rpow hq.le hp.le, Real.rpow_sub hq, Real.rpow_natCast,
    Real.rpow_neg hq.le, Real.rpow_neg hp.le]
  have hn := (Real.rpow_pos_of_pos hp p).ne'
  field_simp
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


lemma distPowerInt (hd : 2 ≤ d) (x : S d) (p : ℝ) (hp : -(d:ℝ) < p) :
    Integrable (fun y => dist y x ^ p) (sigma d) := by
  have hm : Measurable (fun r : ℝ => r^p) := by fun_prop
  refine ⟨(hm.comp (continuous_id.dist continuous_const).measurable).aestronglyMeasurable,?_⟩
  have hpos : 0 ≤ᵐ[sigma d] fun y => dist y x ^ p :=
    Eventually.of_forall fun _ => Real.rpow_nonneg dist_nonneg _
  rw [hasFiniteIntegral_iff_ofReal hpos]
  change ∫⁻ y : S d, ENNReal.ofReal (dist y.val x.val ^ p) ∂sigma d < ⊤
  rw [lintegral_dist_sphere hd x hm.ennreal_ofReal]
  have ha := Afunc_pos hd (by norm_num : (0:ℝ) < 2) le_rfl
  apply ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr ha))
  let q := p + ((d-1:ℕ):ℝ)
  have hq : -1 < q := by
    unfold q
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    linarith
  have hi : IntegrableOn (fun r : ℝ => r^q) (Set.Ioo 0 2) :=
    (intervalIntegral.intervalIntegrable_rpow' hq).1.mono_set Set.Ioo_subset_Ioc_self
  apply lt_of_le_of_lt _ hi.lintegral_lt_top
  refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr => ?_)
  have ht : 0 < r := hr.1
  change ENNReal.ofReal (r^p) * ENNReal.ofReal (Adens d r) ≤ ENNReal.ofReal (r^q)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  apply ENNReal.ofReal_le_ofReal
  unfold q
  rw [Real.rpow_add ht, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (Adens_le_pow hd ht.le hr.2.le) (by positivity)

lemma logInt (hd : 2 ≤ d) (x : S d) : Integrable (fun y => Real.log (dist y x)) (sigma d) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hi := (distPowerInt hd x 1 (by linarith)).add (distPowerInt hd x (-1) (by linarith))
  apply hi.mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, Real.rpow_one, Real.rpow_neg_one]
  by_cases hy : y = x
  · simp [hy]
  have hp := dist_pos.mpr hy
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  rw [abs_le]
  constructor <;> linarith [inv_pos.mpr hp]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


lemma continuousTimes {g f : S d → ℝ} (hg : Continuous g) (hf : Integrable f (sigma d)) :
    Integrable (fun x => g x * f x) (sigma d) := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hf.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall fun x => hC x (Set.mem_univ _))

lemma Kint (hd : 2 ≤ d) (x : S d) (hs : s < d) : Integrable (fun y => K s (dist y x)) (sigma d) := by
  unfold K
  split_ifs
  · exact distPowerInt hd x (-s) (by linarith)
  · exact (logInt hd x).neg
  · exact (distPowerInt hd x (-s) (by linarith)).neg

lemma ae_ne_sphere (hd : 2 ≤ d) (x : S d) : ∀ᵐ y ∂sigma d, y ≠ x :=
  compl_mem_ae_iff.mpr (singleZero hd x)

lemma log_pull (hd : 2 ≤ d) (M : Mirror d) (x : S d) :
    (∫ y, M.J y ^ d * K 0 (dist y x) ∂sigma d) =
      radialMean d (K 0) + (∫ y, M.J y ^ d * (Real.log (M.J y) / 2) ∂sigma d) +
      Real.log (M.J x) / 2 := by
  have ht := M.push hd (fun y => K 0 (dist y (M.T x)))
    ((Kmeas 0).comp (continuous_id.dist continuous_const).measurable)
  rw [radialEq] at ht
  have hr : (∫ y, M.J y ^ d ∂sigma d) = 1 := by
    simpa using M.push hd (fun _ => 1) measurable_const
  let f := fun y => M.J y ^ d * K 0 (dist y x)
  let g := fun y => M.J y ^ d * (Real.log (M.J y) / 2)
  let h := fun y => M.J y ^ d * (Real.log (M.J x) / 2)
  have hi : Integrable f (sigma d) := continuousTimes (M.cont.pow d) (Kint hd x (by positivity))
  have hg : Continuous g := (M.cont.pow d).mul ((M.cont.log (fun y => (M.pos y).ne')).div_const 2)
  have hh : Continuous h := (M.cont.pow d).mul continuous_const
  have he : (fun y => M.J y ^ d * K 0 (dist (M.T y) (M.T x))) =ᵐ[sigma d]
      (fun y => f y - g y - h y) := by
    filter_upwards [ae_ne_sphere hd x] with y hy
    unfold f g h K
    simp only [lt_self_iff_false, ite_false, ite_true]
    rw [M.distEq, Real.log_mul (Real.sqrt_pos.mpr (mul_pos (M.pos y) (M.pos x))).ne'
      (dist_pos.mpr hy).ne', Real.log_sqrt (mul_pos (M.pos y) (M.pos x)).le,
      Real.log_mul (M.pos y).ne' (M.pos x).ne']
    ring
  rw [integral_congr_ae he, integral_sub (f:=fun y => f y - g y) (hi.sub (hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))) (hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_sub hi (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at ht
  unfold h at ht
  rw [integral_mul_const, hr, one_mul] at ht
  unfold f g at ht
  linarith only [ht]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def scaleI (d : ℕ) (p : ℝ) := radialMean d (fun r => r^(-(2*p)))
def P (p t : ℝ) (z y : S d) :=
  (jac t)^((d:ℝ)-2*p) / scaleI d p * powK t (d-p) y z
lemma scaleI_pos (hd : 2 ≤ d) (hp : 2*p < d) : 0 < scaleI d p := by
  have hi := distPowerInt hd (e0 d) (-(2*p)) (by linarith)
  have he : ∀ᵐ x ∂sigma d, 0 < dist x (e0 d)^(-(2*p)) :=
    (ae_ne_sphere hd (e0 d)).mono fun x hx => Real.rpow_pos_of_pos (dist_pos.mpr hx) _
  apply (integral_pos_iff_support_of_nonneg_ae (μ:=sigma d) (f:=fun x => dist x (e0 d)^(-(2*p)))
    (he.mono fun _ hx => hx.le) hi).mpr
  have hs : Function.support (fun x => dist x (e0 d)^(-(2*p))) =ᵐ[sigma d] Set.univ :=
    he.mono fun x hx => (iff_of_true hx.ne' (Set.mem_univ _))
  rw [measure_congr hs, measure_univ]
  norm_num

lemma Ppos (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (z y : S d) : 0 < P p t z y := by
  have hj := jac_pos ht
  have hi := scaleI_pos hd hp
  unfold P powK
  positivity

lemma Pcont (p : ℝ) (ht : 0 < t) (z : S d) : Continuous (P p t z) := by
  unfold P
  unfold powK
  apply Continuous.mul continuous_const
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))

lemma Pjac (p : ℝ) (ht : 0 < t) (z y : S d) (M : Mirror d)
    (hm : ∀ x, M.J x = jac t / (t^2 + dist x z^2)) :
    P p t z y = (jac t ^ (-p) / scaleI d p) * M.J y ^ ((d:ℝ)-p) := by
  have hj := jac_pos ht
  have hy : 0 < t^2 + dist y z ^ 2 := by positivity
  unfold P powK
  rw [hm, Real.div_rpow hj.le hy.le, show (d:ℝ)-2*p = -p+(d-p) by ring, Real.rpow_add hj, Real.rpow_neg hy.le]
  ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


lemma convolvePower (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (z x : S d) :
    (∫ y, P p t z y * dist y x ^ (-(2*p)) ∂sigma d) = powK t p x z := by
  obtain ⟨M,hm⟩ := mirrorBy ht z
  simp_rw [Pjac p ht z _ M hm, mul_assoc]
  rw [integral_const_mul, power_pull hd M x p, hm]
  change jac t ^ (-p) / scaleI d p * ((jac t / (t^2 + dist x z^2)) ^ p * scaleI d p) = _
  have hj := jac_pos ht
  have hp' := scaleI_pos hd hp
  have hy : 0 < t^2 + dist x z ^ 2 := by positivity
  unfold powK
  rw [Real.div_rpow hj.le hy.le, Real.rpow_neg hj.le, Real.rpow_neg hy.le]
  have hn := Real.rpow_pos_of_pos hj p
  field_simp

lemma convolveLog (hd : 2 ≤ d) (ht : 0 < t) (z : S d) :
    ∃ a : ℝ, ∀ x : S d, (∫ y, P 0 t z y * K 0 (dist y x) ∂sigma d) =
      regularK 0 0 t x z + a := by
  obtain ⟨M,hm⟩ := mirrorBy ht z
  have hi : scaleI d 0 = 1 := by simp [scaleI, radialMean]
  have he (y : S d) : P 0 t z y = M.J y ^ d := by
    rw [Pjac 0 ht z y M hm, hi]
    simp
  refine ⟨radialMean d (K 0) + (∫ y, M.J y ^ d * (Real.log (M.J y) / 2) ∂sigma d) +
    Real.log (jac t) / 2,?_⟩
  intro x
  simp_rw [he]
  rw [log_pull hd M x, hm, Real.log_div (jac_pos ht).ne' (by positivity)]
  simp only [regularK,regular,basic,lt_self_iff_false,ite_false,ite_true]
  ring

theorem convolve (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (z : S d) :
    ∃ a : ℝ, ∀ x : S d, (∫ y, P p t z y * K (2*p) (dist y x) ∂sigma d) =
      regularK p 0 t x z + a := by
  by_cases he : p = 0
  · subst p
    rw [mul_zero]
    exact convolveLog hd ht z
  refine ⟨0,?_⟩
  intro x
  by_cases h : 0 < p
  · simp only [K,regularK,regular,basic,h,show 0 < 2*p by positivity,ite_true,add_zero]
    exact convolvePower hd hp ht z x
  have hn : 2*p < 0 := by linarith [lt_of_le_of_ne (le_of_not_gt h) he]
  simp only [K,regularK,regular,basic,h,not_lt.mpr hn.le,hn.ne,he,ite_false,add_zero,mul_neg,
    integral_neg,convolvePower hd hp ht z x]
  rfl
end CapScale
end
