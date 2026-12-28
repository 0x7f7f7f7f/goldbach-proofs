import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesPair

/-! Integrate homogeneous quadratic majorants over simplex cones. -/
namespace AdjacentPair.Shares
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
namespace Cone

variable {d k : ℕ}

def split (x : Fin (d+1) → ℝ) : (Fin d → ℝ) × ℝ :=
  (fun i => x i.castSucc, ∑ i, x i)

theorem preserving : MeasurePreserving (split (d := d)) := by
  have h₁ : MeasurePreserving
      (fun x : Fin (d+1) → ℝ => ((fun i : Fin d => x i.castSucc), x (Fin.last d))) := by
    convert (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin d → ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) (Fin.last d)) using 1
    funext x
    change (_,_) = ((fun i => x ((Fin.last d).succAbove i)), x (Fin.last d))
    simp
  have h₂ : MeasurePreserving (fun p : (Fin d → ℝ) × ℝ => (p.1,(∑ i, p.1 i)+p.2)) :=
    MeasurePreserving.skew_product (g := fun (x : Fin d → ℝ) (y : ℝ) => (∑ i, x i) + y)
      (MeasurePreserving.id volume) (by unfold Function.uncurry; fun_prop)
      (Eventually.of_forall fun x => (measurePreserving_add_left volume (∑ i, x i)).map_eq)
  convert h₂.comp h₁ using 1
  funext x
  simp [split,Fin.sum_univ_castSucc]

def kernel (m : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.exp (-x) * x^m else 0

theorem integral_kernel (m : ℕ) : ∫ x, kernel m x = (m.factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity),
    Measure.restrict_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  simp [kernel,Set.indicator]

theorem integrable_kernel (m : ℕ) : Integrable (kernel m) := by
  by_contra h
  have h' := integral_kernel m
  rw [integral_undef h] at h'
  exact (by positivity : 0 < (m.factorial : ℝ)).ne h'

def ray (m : ℕ) (f : (Fin d → ℝ) → ℝ) (p : (Fin d → ℝ) × ℝ) : ℝ :=
  kernel m p.2 * f (p.2⁻¹ • p.1)

theorem integral_ray (m : ℕ) {f : (Fin d → ℝ) → ℝ} (h : Integrable (ray m f)) :
    ∫ p, ray m f p = ((d+m).factorial : ℝ) * ∫ z, f z := by
  rw [← integral_kernel, ← integral_mul_const, Measure.volume_eq_prod, integral_prod_symm _ h]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : 0 ≤ t
  · simp only [ray]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume f ht]
    simp [kernel, ht, pow_add]
    ring
  · simp [ray, kernel, ht]


theorem measurable_kernel (m : ℕ) : Measurable (kernel m) := by
  unfold kernel
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

theorem radial_bound (m : ℕ) {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hn : ∀ z, 0 ≤ f z) {B : (Fin (d+1) → ℝ) → ℝ} (hb : Integrable B)
    (h : ∀ᵐ x, ray m f (split x) ≤ B x) :
    ((d+m).factorial : ℝ) * ∫ z, f z ≤ ∫ x, B x := by
  have hm : Measurable (ray m f) :=
    ((measurable_kernel m).comp measurable_snd).mul
      (hf.comp (measurable_snd.inv.smul measurable_fst))
  have hpos (p) : 0 ≤ ray m f p := by
    refine mul_nonneg ?_ (hn _)
    unfold kernel
    split <;> positivity
  have hgi : Integrable (ray m f ∘ split) := by
    refine hb.mono' (hm.comp preserving.measurable).aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (hpos _)] using hx
  have h' := (preserving.integrable_comp hm.aestronglyMeasurable).mp hgi
  rw [← integral_ray m h']
  refine le_trans (le_of_eq ?_) (integral_mono_ae hgi hb h)
  change (∫ p, ray m f p) = ∫ x, ray m f (split x)
  have hmap := (preserving (d := d)).map_eq
  rw [← integral_map preserving.measurable.aemeasurable, hmap]
  rw [hmap]
  exact hm.aestronglyMeasurable

def monomial (e : Fin k → ℕ) (t : Fin k → ℝ) := ∏ i, kernel (e i) (t i)

theorem integral_monomial (e : Fin k → ℕ) :
    ∫ t, monomial e t = ∏ i, ((e i).factorial : ℝ) := by
  unfold monomial
  rw [integral_fintype_prod_volume_eq_prod (fun i => kernel (e i))]
  simp_rw [integral_kernel]

theorem integrable_monomial (e : Fin k → ℕ) : Integrable (monomial e) := by
  by_contra h
  have h' := integral_monomial e
  rw [integral_undef h] at h'
  exact (by positivity : 0 < ∏ i, ((e i).factorial : ℝ)).ne h'

theorem monomial_eval (e : Fin k → ℕ) {t : Fin k → ℝ} (ht : ∀ i, 0 ≤ t i) :
    monomial e t = Real.exp (-(∑ i, t i)) * ∏ i, (t i)^(e i) := by
  simp only [monomial, kernel, ht, ite_true, prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib]

def expo (i j : Fin k) (l : Fin k) := (if i = l then 1 else 0) + (if j = l then 1 else 0)

theorem monomial_expo {t : Fin k → ℝ} (ht : ∀ l, 0 ≤ t l) (i j : Fin k) :
    monomial (expo i j) t = Real.exp (-(∑ l, t l)) * (t i * t j) := by
  rw [monomial_eval _ ht]
  simp only [expo,pow_add,prod_mul_distrib]
  congr 2
  · rw [prod_eq_single i] <;> simp_all; grind
  · rw [prod_eq_single j] <;> simp_all; grind

theorem integral_expo (i j : Fin k) :
    ∫ t, monomial (expo i j) t = 1 + if i = j then 1 else 0 := by
  rw [integral_monomial, prod_eq_single i]
  · by_cases h : i = j
    · subst j
      norm_num [expo,Nat.factorial]
    · norm_num [expo,h,Ne.symm h,Nat.factorial]
  · intro l _ hl
    by_cases h : j = l <;> simp [expo,hl.symm,h]
  · simp

def quad (a b : Fin k → ℝ) (t : Fin k → ℝ) :=
  ∑ i, ∑ j, a i * b j * monomial (expo i j) t

theorem integrable_quad (a b : Fin k → ℝ) : Integrable (quad a b) := by
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_monomial _).const_mul _

theorem quad_eval {t : Fin k → ℝ} (ht : ∀ l, 0 ≤ t l) (a b : Fin k → ℝ) :
    quad a b t = Real.exp (-(∑ l, t l)) * (∑ i, t i * a i) * (∑ j, t j * b j) := by
  simp only [quad, monomial_expo ht, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem quad_nonneg {a b : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (t : Fin k → ℝ) : 0 ≤ quad a b t := by
  refine sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (ha i) (hb j)) (prod_nonneg fun l _ => ?_)
  unfold kernel
  split <;> positivity

theorem integral_quad (a b : Fin k → ℝ) :
    ∫ t, quad a b t = ∑ i, a i * ((∑ j, b j) + b i) := by
  unfold quad
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _
      fun _ _ => (integrable_monomial _).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun _ _ => (integrable_monomial _).const_mul _]
  simp_rw [integral_const_mul, integral_expo, mul_add, mul_one]
  simp [mul_ite,Finset.sum_add_distrib, Finset.mul_sum]

structure Simplex (k : ℕ) where
  v : Matrix (Fin k) (Fin k) ℝ
  q : Matrix (Fin k) (Fin k) ℝ
  inv : q * v = 1
  sums : ∀ i, ∑ j, v j i = 1

def Simplex.cap (T : Simplex k) (a b : Fin k → ℝ) (x : Fin k → ℝ) :=
  quad a b (T.q.toLin' x)

theorem Simplex.map (T : Simplex k) :
    Measure.map T.q.toLin' volume = ENNReal.ofReal |T.v.det| • volume := by
  have he : T.q.det * T.v.det = 1 := by rw [← Matrix.det_mul,T.inv, Matrix.det_one]
  have hq : T.q.det ≠ 0 := left_ne_zero_of_mul_eq_one he
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hq,inv_eq_of_mul_eq_one_right he]

theorem Simplex.cap_integrable (T : Simplex k) (a b : Fin k → ℝ) :
    Integrable (T.cap a b) := by
  have h : Integrable (quad a b) (Measure.map T.q.toLin' volume) := by
    rw [T.map]
    exact (integrable_quad a b).smul_measure ENNReal.ofReal_ne_top
  exact (integrable_map_measure h.aestronglyMeasurable
    T.q.toLin'.continuous_of_finiteDimensional.measurable.aemeasurable).mp h

theorem Simplex.cap_integral (T : Simplex k) (a b : Fin k → ℝ) :
    ∫ x, T.cap a b x = |T.v.det| * ∑ i, a i * ((∑ j, b j) + b i) := by
  have h : Integrable (quad a b) (Measure.map T.q.toLin' volume) := by
    rw [T.map]
    exact (integrable_quad a b).smul_measure ENNReal.ofReal_ne_top
  unfold cap
  rw [← integral_map T.q.toLin'.continuous_of_finiteDimensional.measurable.aemeasurable
    h.aestronglyMeasurable, T.map, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, integral_quad]

def Simplex.vertexWeight (T : Simplex k) (i : Fin k) := (∏ j, T.v j i)⁻¹

theorem Simplex.jensen (T : Simplex k) (hv : ∀ j i, 0 < T.v j i)
    {w : Fin k → ℝ} (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1) :
    (∏ j, ∑ i, w i * T.v j i)⁻¹ ≤ ∑ i, w i * T.vertexWeight i := by
  have hP : 0 < ∏ j, ∏ i, (T.v j i) ^ w i :=
    prod_pos fun j _ => prod_pos fun i _ => Real.rpow_pos_of_pos (hv j i) _
  refine le_trans (inv_anti₀ hP (prod_le_prod₀
    (fun j _ => (prod_pos fun i _ => Real.rpow_pos_of_pos (hv j i) (w i)).le)
    (fun j _ => Real.geom_mean_le_arith_mean_weighted _ w (T.v j)
      (fun i _ => hw i) hw' (fun i _ => (hv j i).le)))) ?_
  rw [Finset.prod_comm, ← prod_inv_distrib]
  have hwv (i : Fin k) : 0 < ∏ j, T.v j i := prod_pos fun j _ => hv j i
  convert Real.geom_mean_le_arith_mean_weighted univ w T.vertexWeight
    (fun i _ => hw i) hw' (fun i _ => (inv_pos.mpr (hwv i)).le) using 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.finsetProd_rpow _ _ (fun j _ => (hv j i).le), vertexWeight,
    Real.inv_rpow (hwv i).le]

theorem Simplex.cap_bound (T : Simplex k) (hv : ∀ j i, 0 < T.v j i)
    {a w z : Fin k → ℝ} (_ha : ∀ i, 0 ≤ a i)
    (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (hz : ∀ j, z j = ∑ i, w i * T.v j i) {F : ℝ} (hF : |F| ≤ ∑ i, w i * a i)
    {r : ℝ} (hr : 0 < r) :
    kernel 2 r * (|F| / ∏ j, z j) ≤ T.cap a T.vertexWeight (r • z) := by
  have he : z = T.v.toLin' w := by
    funext j
    rw [hz, Matrix.toLin'_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have ht : T.q.toLin' (r • z) = r • w := by
    rw [map_smul, he, Matrix.toLin'_apply, Matrix.toLin'_apply,
      Matrix.mulVec_mulVec, T.inv, Matrix.one_mulVec]
  have hj : (∏ j, z j)⁻¹ ≤ ∑ i, w i * T.vertexWeight i := by
    simp_rw [hz]
    exact T.jensen hv hw hw'
  have hn : 0 ≤ kernel 2 r := by simp [kernel,hr.le]; positivity
  have hN : 0 ≤ (∏ j, z j)⁻¹ := by
    simp_rw [hz]
    exact inv_nonneg.mpr (prod_nonneg fun j _ =>
      sum_nonneg fun i _ => mul_nonneg (hw i) (hv j i).le)
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hF hj hN ((abs_nonneg _).trans hF)) hn).trans ?_
  rw [cap, ht, quad_eval (t := r • w) (fun i => mul_nonneg hr.le (hw i))]
  simp only [kernel, hr.le, ite_true, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
    hw', mul_one]
  exact le_of_eq (by ring)

structure Patch (k : ℕ) where
  shape : Simplex k
  a : Fin k → ℝ
  ha : ∀ i, 0 ≤ a i
  hv : ∀ j i, 0 < shape.v j i

def Patch.bound (T : Patch k) := T.shape.cap T.a T.shape.vertexWeight

def Patch.price (T : Patch k) :=
  |T.shape.v.det| * ∑ i, T.a i * ((∑ j, T.shape.vertexWeight j) + T.shape.vertexWeight i)

def Patch.covers (T : Patch k) (z : Fin k → ℝ) (F : ℝ) : Prop :=
  ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∀ j, z j = ∑ i, w i * T.shape.v j i) ∧ |F| ≤ ∑ i, w i * T.a i

theorem Patch.nonneg (T : Patch k) (x : Fin k → ℝ) : 0 ≤ T.bound x :=
  quad_nonneg T.ha (fun i => inv_nonneg.mpr
    (prod_nonneg (fun j _ => (T.hv j i).le))) _

theorem Patch.integrable (T : Patch k) : Integrable T.bound := T.shape.cap_integrable _ _

theorem Patch.integral (T : Patch k) : ∫ x, T.bound x = T.price := T.shape.cap_integral _ _

theorem unsplit {x : Fin (d+1) → ℝ} (hr : 0 < (split x).2) :
    x = (split x).2 • complete ((split x).2⁻¹ • (split x).1) := by
  let r := (split x).2
  let z := (split x).1
  have h : r = ∑ i, z i + x (Fin.last d) := by
    exact Fin.sum_univ_castSucc x
  change x = r • complete (r⁻¹ • z)
  funext i
  induction i using Fin.lastCases with
  | cast i =>
    rw [Pi.smul_apply, complete, Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul,mul_inv_cancel_left₀ hr.ne']
    rfl
  | last =>
    simp only [Pi.smul_apply, complete, Fin.snoc_last, smul_eq_mul, ← Finset.mul_sum]
    have hr' : r ≠ 0 := hr.ne'
    field_simp
    linarith

theorem ae_norm {P : (Fin d → ℝ) → Prop} (h : ∀ᵐ z, P z) :
    ∀ᵐ x : Fin (d+1) → ℝ, 0 < (split x).2 → P ((split x).2⁻¹ • (split x).1) := by
  let s := {z | ¬ P z}
  let e := toMeasurable volume s
  have he : MeasurableSet e := measurableSet_toMeasurable _ _
  have hz : volume e = 0 := (measure_toMeasurable s).trans (ae_iff.mp h)
  have hp : ∀ᵐ p : ℝ × (Fin d → ℝ), ¬ (0 < p.1 ∧ p.1⁻¹ • p.2 ∈ e) := by
    rw [Measure.volume_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : 0 < t
      · have hx : ∀ᵐ z : Fin d → ℝ, z ∉ e := by simpa [ae_iff] using hz
        have hy := (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ht.ne')).ae hx
        exact hy.mono fun z h' h'' => h' h''.2
      · exact Eventually.of_forall fun _ h' => ht h'.1
    · change MeasurableSet ({p : ℝ × (Fin d → ℝ) | 0 < p.1 ∧ p.1⁻¹ • p.2 ∈ e}ᶜ)
      rw [Set.ofPred_and]
      refine MeasurableSet.compl ((measurableSet_lt measurable_const measurable_fst).inter ?_)
      exact he.preimage (show Measurable (fun p : ℝ × (Fin d → ℝ) => p.1⁻¹ • p.2) by fun_prop)
  have hm : MeasurePreserving (fun x : Fin (d+1) → ℝ => (split x).swap) :=
    Measure.measurePreserving_swap.comp preserving
  filter_upwards [hm.quasiMeasurePreserving.ae hp] with x hx
  intro ht
  by_contra h'
  exact hx ⟨ht,subset_toMeasurable volume s h'⟩

def value (d : ℕ) (z : Fin d → ℝ) : ℝ := (fiveMarks + 1) (d+1) (complete z)

def integrand (d : ℕ) : (Fin d → ℝ) → ℝ :=
    (domain (1/9) d).indicator fun z => |value d z| / ∏ i, complete z i

theorem measurable_integrand (d : ℕ) : Measurable (integrand d) := by
  have h := (realizable_fiveMarks.1.add (bounded_const 1) (d+1)).1
  refine Measurable.indicator ?_ (measurableSet_domain _ _)
  refine (h.comp continuous_complete.measurable).abs.div ?_
  exact Finset.measurable_fun_prod _ fun i _ =>
    ((continuous_apply i).comp continuous_complete).measurable

theorem integrand_nonneg (z : Fin d → ℝ) : 0 ≤ integrand d z := by
  unfold integrand
  by_cases h : z ∈ domain (1/9) d
  · rw [Set.indicator_of_mem h]
    exact div_nonneg (abs_nonneg _) (le_trans (by positivity)
      (prod_lower (by norm_num : (0:ℝ) < 1/9) h))
  · rw [Set.indicator_of_notMem h]

theorem patch_bound {ι : Type*} (s : Finset ι) (T : ι → Patch (d+1))
    (hc : ∀ᵐ z, z ∈ domain (1/9) d → value d z ≠ 0 →
      ∃ i ∈ s, (T i).covers (complete z) (value d z)) :
    ((d+2).factorial : ℝ) * part d ≤ ∑ i ∈ s, (T i).price := by
  have hb : Integrable (fun x => ∑ i ∈ s, (T i).bound x) :=
    integrable_finsetSum s fun i _ => (T i).integrable
  have he : part d = ∫ z, integrand d z :=
    (integral_indicator (measurableSet_domain _ _)).symm
  rw [he]
  have hi : (∫ x, ∑ i ∈ s, (T i).bound x) = ∑ i ∈ s, (T i).price := by
    rw [integral_finsetSum _ (fun i _ => (T i).integrable)]
    exact sum_congr rfl fun i _ => (T i).integral
  rw [← hi]
  refine radial_bound 2 (measurable_integrand d) integrand_nonneg hb ?_
  filter_upwards [ae_norm hc] with x hx
  let r := (split x).2
  let z := r⁻¹ • (split x).1
  have hn : 0 ≤ ∑ i ∈ s, (T i).bound x := sum_nonneg fun i _ => (T i).nonneg _
  change kernel 2 r * integrand d z ≤ _
  by_cases hr : 0 < r
  swap
  · have hk : kernel 2 r = 0 := by
      rcases (le_of_not_gt hr).eq_or_lt with h | h
      · simp [kernel,h]
      · simp [kernel,h.not_ge]
    simpa only [hk,zero_mul] using hn
  by_cases hz : z ∈ domain (1/9) d
  swap
  · rw [integrand,Set.indicator_of_notMem hz,mul_zero]
    exact hn
  rw [integrand,Set.indicator_of_mem hz]
  by_cases hv : value d z = 0
  · rw [hv,abs_zero,zero_div,mul_zero]
    exact hn
  obtain ⟨i, hi, w, hw, hw', hwz, hwv⟩ := hx hr hz hv
  refine le_trans ?_ (single_le_sum (f := fun j => (T j).bound x)
    (fun j _ => (T j).nonneg _) hi)
  have hxr : x = r • complete z := unsplit hr
  rw [hxr]
  exact (T i).shape.cap_bound (T i).hv (T i).ha hw hw' hwz hwv hr

end Cone
end
end AdjacentPair.Shares
