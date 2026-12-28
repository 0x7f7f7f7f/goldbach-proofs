import Mathlib
import Conjectures.TriangleLogSaving.Zz05

import Conjectures.TriangleLogSaving.Zh02
import Conjectures.TriangleLogSaving.Zy02
import Conjectures.TriangleLogSaving.SM12.Slices
import Conjectures.TriangleLogSaving.SM12.XSq

/- Reuse of my independently verified ZZ04 analysis, recorded locally before a public
module was available. We use the published torus normalization and weak Fourier identity of Zy02,
the weighted L² and Parseval lemmas of Zh02 and the slice estimates of SM12.
The projection argument below applies to arbitrary finite vectors of L² fields. -/
open MeasureTheory Filter UnitAddTorus Finset Function
open Dyadic (Rn Tor Ix B liftF πT rep rep_eq rep_int lift_mem Weak per D τ ω weak_coeff)

noncomputable section
namespace RemovalSpectrum

variable {d : ℕ}

def radius (k : Ix d) : ℝ := Real.sqrt (∑ p, (k p : ℝ)^2)

def proj (k : Ix d) (z : Fin d → ℂ) : ℂ :=
  (∑ p, (k p : ℂ) * z p) / radius k

lemma radius_sq (k : Ix d) : radius k ^ 2 = ∑ p, (k p : ℝ)^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma contract (k : Ix d) (z : Fin d → ℂ) :
    ‖proj k z‖ ^ 2 ≤ ∑ p, ‖z p‖ ^ 2 := by
  by_cases hk : radius k = 0
  · simpa [proj, hk] using (sum_nonneg fun p (_ : p ∈ univ) => sq_nonneg ‖z p‖)
  rw [proj, norm_div, Complex.norm_real, div_pow, Real.norm_eq_abs, sq_abs,
    div_le_iff₀ (sq_pos_of_ne_zero hk), radius_sq, mul_comm]
  calc
    _ ≤ (∑ p, ‖(k p : ℂ) * z p‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ p, |(k p : ℝ)| * ‖z p‖)^2 := by simp
    _ ≤ _ := by
      simpa only [sq_abs] using
        sum_mul_sq_le_sq_mul_sq univ (fun p => |(k p : ℝ)|) (fun p => ‖z p‖)

lemma on_line (k : Ix d) (c : ℂ) :
    proj k (fun p => (k p : ℂ) * c) = radius k * c ∧
    ‖proj k (fun p => (k p : ℂ) * c)‖^2 = ∑ p, ‖(k p : ℂ) * c‖^2 := by
  have h : proj k (fun p => (k p : ℂ) * c) = radius k * c := by
    have hs : ∑ p, (k p : ℂ)^2 = (radius k : ℂ)^2 := by
      exact_mod_cast (radius_sq k).symm
    have ee : (∑ p, (k p : ℂ) * ((k p : ℂ) * c)) = (radius k : ℂ)^2 * c := by
      rw [← hs, sum_mul]
      exact sum_congr rfl fun p _ => by ring
    unfold proj
    rw [ee]
    by_cases e : (radius k : ℂ) = 0
    · simp [e]
    field_simp
  refine ⟨h, ?_⟩
  rw [h, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, radius_sq, sum_mul]
  exact sum_congr rfl fun p _ => by simp [mul_pow]

abbrev boxVol (d : ℕ) := volume.restrict (B d)
abbrev L2 (f : Rn d → ℝ) := MemLp f 2 (boxVol d)

def χ (k : Ix d) (x : Rn d) : ℂ :=
  Complex.exp (Complex.I * ((-2 * Real.pi * (∑ p, (k p : ℝ)*x p) : ℝ) : ℂ))

def hat (f : Rn d → ℝ) (k : Ix d) := mFourierCoeff (liftF f) k

lemma hat_integral (f : Rn d → ℝ) (k : Ix d) :
    hat f k = ∫ x in B d, (f x : ℂ) * χ k x := by
  rw [← rep_int]
  unfold hat mFourierCoeff
  apply integral_congr_ae
  filter_upwards with t
  change mFourier (-k) t * (f (rep t) : ℂ) = _
  have e : mFourier (-k) (πT (rep t)) = χ k (rep t) := ZH02.phase k _
  rw [rep_eq] at e
  rw [e, mul_comm]

lemma hat_lin {ι : Type} (J : Finset ι) (f : ι → Rn d → ℝ)
    (hf : ∀ j ∈ J, L2 (f j)) (a : ι → ℝ) (k : Ix d) :
    hat (fun x => ∑ j ∈ J, a j * f j x) k = ∑ j ∈ J, (a j : ℂ) * hat (f j) k := by
  unfold hat mFourierCoeff
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum J (fun j hj =>
    (ZH02.mul_int (lift_mem (hf j hj)) k).const_mul (a j : ℂ))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [liftF, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma hat_series {f : Rn d → ℝ} (hf : L2 f) :
    HasSum (fun k => ‖hat f k‖^2) (∫ x in B d, f x ^ 2) := by
  rw [← rep_int]
  simpa only [hat, liftF, Complex.norm_real, Real.norm_eq_abs, sq_abs] using ZH02.parseval (lift_mem hf)

def mode (V : Fin d → Rn d → ℝ) (k : Ix d) := proj k (fun p => hat (V p) k)

lemma mode_integral {V : Fin d → Rn d → ℝ} (hV : ∀ p, L2 (V p)) (k : Ix d) :
    mode V k = ∫ x in B d, (((∑ p, (k p : ℝ) * V p x) / radius k : ℝ) : ℂ) * χ k x := by
  have h := hat_lin univ V (fun p _ => hV p) (fun p => (k p : ℝ) / radius k) k
  rw [hat_integral] at h
  simp only [div_mul_eq_mul_div, ← sum_div, Complex.ofReal_div, Complex.ofReal_intCast] at h
  simp only [mode, proj, Complex.ofReal_div, div_mul_eq_mul_div]
  exact h.symm

lemma mode_sum {ι : Type} (J : Finset ι) (V : ι → Fin d → Rn d → ℝ)
    (hV : ∀ j ∈ J, ∀ p, L2 (V j p)) (k : Ix d) :
    mode (fun p x => ∑ j ∈ J, V j p x) k = ∑ j ∈ J, mode (V j) k := by
  have h (p : Fin d) : hat (fun x => ∑ j ∈ J, V j p x) k =
      ∑ j ∈ J, hat (V j p) k := by
    simpa only [one_mul, Complex.ofReal_one] using
      hat_lin J (fun j => V j p) (fun j hj => hV j hj p) (fun _ => 1) k
  simp only [mode, proj, h, mul_sum, ← sum_div]
  rw [sum_comm]

def spectrum (V : Fin d → Rn d → ℝ) (k : Ix d) : ℝ :=
  ∑ p, ‖hat (V p) k‖^2

lemma spectrum_sum {V : Fin d → Rn d → ℝ} (hV : ∀ p, L2 (V p)) :
    HasSum (spectrum V) (∫ x in B d, ∑ p, (V p x)^2) := by
  rw [integral_finsetSum _ (fun p _ => (hV p).integrable_sq)]
  exact hasSum_sum (fun p _ => hat_series (hV p))

lemma longitudinal {V : Fin d → Rn d → ℝ} {f : Rn d → ℝ}
    (h : ∀ p, Weak p f (V p)) (k : Ix d) :
    mode V k = ((2 * Real.pi * radius k : ℝ) : ℂ) * Complex.I * hat f k ∧
    ‖mode V k‖^2 = spectrum V k := by
  let c := ((2 * Real.pi : ℝ) : ℂ) * Complex.I * hat f k
  have e : (fun p => hat (V p) k) = fun p => (k p : ℂ) * c := by
    funext p
    unfold hat
    rw [weak_coeff (h p) k]
    simp only [ω, Pi.neg_apply, Int.cast_neg, c, hat]
    push_cast
    ring
  have hs := on_line k c
  unfold mode spectrum
  rw [e]
  refine ⟨hs.1.trans ?_, ?_⟩
  · unfold c
    push_cast
    ring
  · simpa only [show ∀ p, hat (V p) k = (k p : ℂ) * c from fun p => congrFun e p] using hs.2

lemma zero_integral {f u : Rn d → ℝ} {p : Fin d} (h : Weak p f u) :
    (∫ x in B d, u x) = 0 := by
  have e := h.2.2.2 (fun _ => 1) contDiff_const (fun _ _ => rfl)
  simpa [D] using e.symm

lemma l2_sum {ι : Type} {J : Finset ι} {V : ι → Rn d → ℝ}
    (hV : ∀ j ∈ J, L2 (V j)) : L2 (fun x => ∑ j ∈ J, V j x) := by
  have hz : L2 (0 : Rn d → ℝ) := Mesh12.cont_mem2 continuous_zero.continuousOn
  have hh := sum_induction V L2 (fun _ _ ha hb => ha.add hb) hz hV
  rw [show (fun x => ∑ j ∈ J, V j x) = ∑ j ∈ J, V j by
    funext x; exact (Finset.sum_apply x J V).symm]
  exact hh

lemma diagonal {ι : Type} {J : Finset ι} {V : ι → Fin d → Rn d → ℝ} {P : Prop}
    (hV : ∀ j ∈ J, ∀ p, L2 (V j p))
    (hP : P → ∀ j ∈ J, ∃ f, ∀ p, Weak p f (V j p)) :
    ∃ a : ℝ, HasSum (fun k => ∑ j ∈ J, ‖mode (V j) k‖^2) a ∧
      a ≤ ∫ x in B d, ∑ j ∈ J, ∑ p, (V j p x)^2 ∧
      (P → a = ∫ x in B d, ∑ j ∈ J, ∑ p, (V j p x)^2) := by
  have ht : HasSum (fun k => ∑ j ∈ J, spectrum (V j) k)
      (∫ x in B d, ∑ j ∈ J, ∑ p, (V j p x)^2) := by
    rw [integral_finsetSum J (fun j hj =>
      integrable_finsetSum _ (fun p _ => (hV j hj p).integrable_sq))]
    exact hasSum_sum (fun j hj => spectrum_sum (hV j hj))
  have hle (k : Ix d) : (∑ j ∈ J, ‖mode (V j) k‖^2) ≤ ∑ j ∈ J, spectrum (V j) k :=
    sum_le_sum fun j _ => contract k (fun p => hat (V j p) k)
  have ha := (Summable.of_nonneg_of_le
    (fun k => sum_nonneg fun _ _ => sq_nonneg _) hle ht.summable).hasSum
  refine ⟨_, ha, hasSum_le hle ha ht, fun h => ha.unique (ht.congr_fun ?_)⟩
  intro k
  refine sum_congr rfl (fun j hj => ?_)
  obtain ⟨_,hw⟩ := hP h j hj
  exact (longitudinal hw k).2

/-- The finite sum is taken before changing dependent variable. No regularity of
coordinate derivatives beyond the sliced AC hypotheses is needed. -/
lemma slice_chain {ι : Type} {J : Finset ι} {F : ι → ℝ → ℝ} {G W : ℝ → ℝ}
    (hF : ∀ j ∈ J, AbsolutelyContinuousOnInterval (F j) 0 1)
    (hG : ContDiff ℝ 1 G) (hW : ∀ x, HasDerivAt G (W x) x) :
    let S := fun t => ∑ j ∈ J, F j t
    AbsolutelyContinuousOnInterval (G ∘ S) 0 1 ∧
    ∀ᵐ t ∂volume.restrict Mesh12.unitSeg,
      deriv (G ∘ S) t = W (S t) * (∑ j ∈ J, deriv (F j) t) := by
  intro S
  have hs : AbsolutelyContinuousOnInterval S 0 1 := by
    have hz : AbsolutelyContinuousOnInterval (0 : ℝ → ℝ) 0 1 :=
      (show ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval
    rw [show S = ∑ j ∈ J, F j by funext t; exact (Finset.sum_apply t J F).symm]
    exact sum_induction F (fun f => AbsolutelyContinuousOnInterval f 0 1)
      (fun _ _ ha hb => ha.add hb) hz hF
  constructor
  · obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn hs.continuousOn
    obtain ⟨C,hC⟩ := hG.contDiffOn.exists_lipschitzOnWith (by decide)
      (convex_Icc (-M) M) isCompact_Icc
    apply hC.comp_absolutelyContinuousOnInterval _ hs
    intro t ht
    exact abs_le.mp (hM t ht)
  · have ha : ∀ᵐ t : ℝ, ∀ j ∈ J, t ∈ Set.uIcc (0 : ℝ) 1 →
        DifferentiableAt ℝ (F j) t :=
      (eventually_all_finset J).2 fun j hj => (hF j hj).ae_differentiableAt
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [ha] with t ht hu
    have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := Set.Icc_subset_uIcc hu
    exact ((hW (S t)).comp t (HasDerivAt.fun_sum fun j hj =>
      (ht j hj ht').hasDerivAt)).deriv

lemma weak_chain {ι : Type} {J : Finset ι} {X : ι → Rn d → ℝ} {p : Fin d} {G W : ℝ → ℝ}
    (hc : ∀ j ∈ J, ContinuousOn (X j) (B d))
    (hp : ∀ j ∈ J, per (X j))
    (hac : ∀ j ∈ J, ∀ᵐ x ∂boxVol d,
      AbsolutelyContinuousOnInterval (fun u => X j (update x p u)) 0 1)
    (hG : ContDiff ℝ 1 G) (hW : ∀ t, HasDerivAt G (W t) t)
    (hm : L2 (fun x => W (∑ j ∈ J, X j x) * ∑ j ∈ J, D p (X j) x)) :
    Weak p (fun x => G (∑ j ∈ J, X j x))
      (fun x => W (∑ j ∈ J, X j x) * ∑ j ∈ J, D p (X j) x) := by
  let Y := fun x => G (∑ j ∈ J, X j x)
  let V := fun x => W (∑ j ∈ J, X j x) * ∑ j ∈ J, D p (X j) x
  have hY : L2 Y := Mesh12.cont_mem2 (hG.continuous.comp_continuousOn
    (continuousOn_finsetSum J hc))
  have py : per Y := fun x q => congrArg G (sum_congr rfl fun j hj => hp j hj x q)
  refine ⟨py, hY, hm, ?_⟩
  intro H hH ph
  have hi := hY.integrable_mul (Mesh12.cont_mem2 (Mesh12.partial_cont hH p).continuousOn)
  have hj := hm.integrable_mul (Mesh12.cont_mem2 hH.continuous.continuousOn)
  change (∫ x in Mesh12.cube (Fin d), Y x * D p H x) =
    -(∫ x in Mesh12.cube (Fin d), V x * H x)
  rw [Mesh12.cube_integral_slices (fun x => Y x * D p H x) hi p,
      Mesh12.cube_integral_slices (fun x => V x * H x) hj p, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [(eventually_all_finset J).2 hac] with x hx
  let A := fun u => Y (update x p u)
  let T := fun u => H (update x p u)
  obtain ⟨ac,der⟩ := slice_chain hx hG hW
  have acA : AbsolutelyContinuousOnInterval A 0 1 := ac
  have acT : AbsolutelyContinuousOnInterval T 0 1 :=
    (hH.comp (contDiff_update _ x p)).contDiffOn.absolutelyContinuousOnInterval
  have pA : A 1 = A 0 := by simpa [τ, A] using py (update x p 0) p
  have pT : T 1 = T 0 := by simpa [τ, T] using ph (update x p 0) p
  have e : (∫ u in Mesh12.unitSeg, A u * deriv T u) =
      -(∫ u in Mesh12.unitSeg, deriv A u * T u) := by
    unfold Mesh12.unitSeg
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
      acA.integral_mul_deriv_eq_deriv_mul acT, pA, pT, sub_self, zero_sub]
  simp only [V, D, update_idem, update_self]
  refine e.trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [der] with u hu
  exact congrArg (fun z => z * T u) hu

def prim (s u : ℝ) := if s = 0 then u else 2*(Real.exp (s*u/2)-1)/s

lemma prim_smooth (s : ℝ) : ContDiff ℝ 1 (prim s) := by
  unfold prim
  by_cases e : s = 0
  · simp [e]
    exact contDiff_id
  simp only [ite_eq_right e]
  fun_prop

lemma prim_deriv (s u : ℝ) : HasDerivAt (prim s) (Real.exp (s*u/2)) u := by
  unfold prim
  by_cases e : s = 0
  · simpa [e] using hasDerivAt_id' u
  simp only [ite_eq_right e]
  convert ((((((hasDerivAt_id' u).const_mul s).div_const 2).exp).sub_const 1).const_mul
    2).div_const s using 1
  field_simp

def signal (s : ℝ) (Φ : Rn d → ℝ) (U : Rn d → Fin d → ℝ) (k : Ix d) :=
  ∫ x in B d, ((Real.exp (s * Φ x / 2) * (∑ p, (k p : ℝ) * U x p) / radius k : ℝ) : ℂ)
    * χ k x

lemma tilt_sq (b t : ℝ) : (Real.exp (b / 2) * t)^2 = t^2 * Real.exp b := by
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves, mul_comm]

def ACslices (f : Rn d → ℝ) :=
  ∀ p : Fin d, ∀ᵐ x ∂boxVol d,
    AbsolutelyContinuousOnInterval (fun u => f (update x p u)) 0 1

/-- For every nonnegative tilt, projection retains the entire coherent energy.
The diagonal can lose transverse energy, but does not lose any at zero tilt. -/
theorem identities {ι : Type} (J : Finset ι) (X : ι → Rn d → ℝ)
    (hc : ∀ j ∈ J, ContinuousOn (X j) (B d))
    (hac : ∀ j ∈ J, ACslices (X j))
    (hw : ∀ j ∈ J, ∀ p : Fin d, Weak p (X j) (D p (X j))) {s : ℝ} (hs : 0 ≤ s) :
    let Φ := fun x => ∑ j ∈ J, X j x
    let U := fun j x p => D p (X j) x
    let coeff := fun k j => signal s Φ (U j) k
    (∀ p : Fin d, (∫ x in B d, Real.exp (s*Φ x/2)*(∑ j ∈ J, U j x p)) = 0) ∧
    (∀ k : Ix d, (∑ j ∈ J, coeff k j) =
      ((2 * Real.pi * radius k : ℝ) : ℂ) * Complex.I *
        (∫ x in B d, (prim s (Φ x) : ℂ) * χ k x)) ∧
    HasSum (fun k => ‖∑ j ∈ J, coeff k j‖^2)
      (∫ x in B d, (∑ p, (∑ j ∈ J, U j x p)^2) * Real.exp (s*Φ x)) ∧
    (∃ a : ℝ, HasSum (fun k => ∑ j ∈ J, ‖coeff k j‖^2) a ∧
      a ≤ (∫ x in B d, (∑ j ∈ J, ∑ p, (U j x p)^2) * Real.exp (s*Φ x)) ∧
      (s = 0 → a = ∫ x in B d, (∑ j ∈ J, ∑ p, (U j x p)^2) * Real.exp (s*Φ x))) := by
  intro Φ U coeff
  have cf : ContinuousOn Φ (B d) := continuousOn_finsetSum J hc
  obtain ⟨M,hM⟩ := (show IsCompact (B d) from isCompact_Icc).exists_bound_of_continuousOn cf
  have hB : ∀ᵐ x ∂boxVol d, Φ x ≤ M := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := B d) measurableSet_Icc] with x hx
    exact (le_abs_self _).trans (hM x hx)
  have mΦ := (Mesh12.cont_mem2 cf).aestronglyMeasurable
  let V := fun j p x => Real.exp (s*Φ x/2) * U j x p
  let Z := fun p x => Real.exp (s*Φ x/2) * (∑ j ∈ J, U j x p)
  have hV (j) (hj : j ∈ J) (p) : L2 (V j p) :=
    ZH02.weighted hs mΦ hB (hw j hj p).2.2.1
  have hv (k) (j) (hj : j ∈ J) : coeff k j = mode (V j) k := by
    rw [mode_integral (hV j hj)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [V]
    rw [mul_sum]
    congr 3
    exact sum_congr rfl fun p _ => by ring
  have he (k) : (∑ j ∈ J, coeff k j) = mode Z k := by
    rw [show Z = fun p x => ∑ j ∈ J, V j p x by
      funext p x; exact mul_sum _ _ _, mode_sum J V hV]
    exact sum_congr rfl (hv k)
  have hz (p) : Weak p (fun x => prim s (Φ x)) (Z p) := by
    apply weak_chain hc (fun j hj => (hw j hj p).1) (fun j hj => hac j hj p)
      (prim_smooth s) (prim_deriv s)
    exact ZH02.weighted hs mΦ hB (l2_sum (fun j hj => (hw j hj p).2.2.1))
  refine ⟨fun p => zero_integral (hz p), fun k => ?_, ?_, ?_⟩
  · rw [he, (longitudinal hz k).1, hat_integral]
  · have h := spectrum_sum (V := Z) fun p => (hz p).2.2.1
    simp only [Z, tilt_sq, ← sum_mul] at h
    exact h.congr_fun fun k => by rw [he]; exact (longitudinal hz k).2
  · have heq (e : s = 0) (j) (hj : j ∈ J) : ∃ f, ∀ p, Weak p f (V j p) := by
      refine ⟨X j, fun p => ?_⟩
      simpa only [V, U, e, zero_mul, zero_div, Real.exp_zero, one_mul] using hw j hj p
    obtain ⟨a,ha,hb,hc'⟩ := diagonal hV heq
    simp only [V, tilt_sq, ← sum_mul] at hb hc'
    refine ⟨a, ha.congr_fun ?_, hb, hc'⟩
    exact fun k => sum_congr rfl fun j hj => congrArg (fun z : ℂ => ‖z‖^2) (hv k j hj)

/-- Compactly supported zero traces give AC representatives on almost every
coordinate section, simultaneously with continuity on the whole cube. -/
lemma trace_slices {D₀ V : Set ℂ} {Y : Rn d → ℂ → ℂ} {w : ℂ → ℂ}
    (hD : IsCompact D₀) (hi : D₀ ⊆ interior V) (hr : Mesh12.Regular V Y)
    (hs : Mesh12.Small D₀ Y) (hw : Mesh12.Jensen.Test D₀ w) :
    let X := fun x => ‖Mesh12.Jensen.trace D₀ w (Y x)‖^2
    ContinuousOn X (B d) ∧ ACslices X := by
  intro X
  obtain ⟨hc,M,S,hm,_,ha,hxy⟩ := Mesh12.Jensen.trace_control hD hi hr hs hw
  obtain ⟨N,hn,hl⟩ := Mesh12.Jensen.squash _ hc M hm S hxy
  have hx : ContinuousOn X (B d) := hc.norm.pow 2
  exact ⟨hx, fun p => (Mesh12.sliced_control hx hn ha hl p).2⟩

end RemovalSpectrum

open RemovalSpectrum

private theorem RemovalSpectrum.parseval_all : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let Φ : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, X x j
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let D : ((Fin (K+1) → ℝ) → ℝ) → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun H x p =>
  deriv (fun u : ℝ => H (Function.update x p u)) (x p)
let U : ℕ → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun j => D (fun x => X x j)
let weak : Prop := ∀ j ∈ J,
  MeasureTheory.MemLp (fun x => X x j) 2 (MeasureTheory.volume.restrict B) ∧
  ∀ p : Fin (K+1),
    MeasureTheory.MemLp (fun x => U j x p) 2 (MeasureTheory.volume.restrict B) ∧
    ∀ H : (Fin (K+1) → ℝ) → ℝ, ContDiff ℝ 1 H →
      (∀ x : (Fin (K+1) → ℝ), ∀ q : Fin (K+1), H (Function.update x q (x q+1)) = H x) →
      (∫ x in B, X x j * D H x p) = -(∫ x in B, U j x p * H x)
let A : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, ∑ p : Fin (K+1), (U j x p)^2
let H : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ p : Fin (K+1), (∑ j ∈ J, U j x p)^2
let T := fun (s : ℝ) (V : (Fin (K+1) → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let size := fun k : Fin (K+1) → ℤ => Real.sqrt (∑ p, (k p:ℝ)^2)
let phase := fun (k : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) =>
  e (-2*Real.pi*(∑ p, (k p:ℝ)*x p))
let coeff := fun (s : ℝ) (k : Fin (K+1) → ℤ) (j : ℕ) =>
  ∫ x in B, ((Real.exp (s*Φ x/2) * (∑ p, (k p:ℝ)*U j x p) / size k : ℝ) : ℂ) * phase k x
let mass := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ∑ j ∈ J, ‖coeff s k j‖^2
let power := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ‖∑ j ∈ J, coeff s k j‖^2
let prim := fun (s u : ℝ) => if s = 0 then u else 2*(Real.exp (s*u/2)-1)/s
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
  (∀ p : Fin (K+1), (∫ x in B, Real.exp (s*Φ x/2)*(∑ j ∈ J, U j x p)) = 0) ∧
  (∀ k : Fin (K+1) → ℤ, k ≠ 0 →
    (∑ j ∈ J, coeff s k j) =
      ((2*Real.pi*size k:ℝ):ℂ) * Complex.I *
        (∫ x in B, (prim s (Φ x):ℂ) * phase k x)) ∧
  HasSum (power s) (T s H) ∧
  (∃ d : ℝ, HasSum (mass s) d ∧ d ≤ T s A ∧ (s = 0 → d = T s A))) := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (Mesh12.setup.and Mesh12.big_primes)
  refine ⟨max k 1000, by omega, ?_⟩
  intro K t hK ht l hwin G h0 hG θ v a R e F Y g L J c h w W X Φ B D U weak
    A H T size phase coeff mass power prim hw s hs _
  have level : 1000 ≤ K := by omega
  obtain ⟨setup,primes⟩ := hk K (by omega)
  have hg : SM23.IsLogGamma G := ⟨h0,hG⟩
  obtain ⟨ha,hL,⟨V,hV,hi,hd⟩,hc⟩ := setup t ht hwin G hg
  have hreg := Mesh12.regular K level G hg V hV hd
  obtain ⟨b,hb,hell⟩ := Mesh12.ellipses K level primes G
  have hsmall : Mesh12.Small (Mesh12.box t l) (Mesh12.Y G K) :=
    Mesh12.ellipse_small hb (Mesh12.ellipse_characteristic b hb) (fun z _ => hell z)
  have slices (j) (hj : j ∈ J) :
      ContinuousOn (fun x => X x j) B ∧ ACslices (fun x => X x j) := by
    obtain ⟨hbox,test,eq⟩ := Mesh12.window ha hL (hc j hj).1 (hc j hj).2
    have ex : (fun x => X x j) =
        fun x => ‖Mesh12.Jensen.trace (Mesh12.box t l) (Mesh12.w a (c j) L)
          (Mesh12.Y G K x)‖^2 := by
      funext x
      exact congrArg (fun z : ℂ => ‖z‖^2) (eq (Mesh12.Y G K x))
    rw [ex]
    exact trace_slices hbox hi hreg hsmall test
  have periodic (j : ℕ) : Dyadic.per (fun x => X x j) := by
    intro x q
    let y := update x q (x q + 1)
    have ef : F y = F x := by
      funext z
      refine sum_congr rfl (fun n _ => ?_)
      exact congrArg (fun z' : ℂ => z' * (n:ℂ)^(-1/2-Complex.I*z))
        (Dyadic.primePhase K n x q)
    have ey : Y y = Y x := by
      funext z
      dsimp only [Y]
      rw [ef]
    change ‖W (Y y) j‖^2 = ‖W (Y x) j‖^2
    rw [ey]
  obtain ⟨hm,hc',ht',hd'⟩ := identities J (fun j x => X x j)
    (fun j hj => (slices j hj).1) (fun j hj => (slices j hj).2)
    (fun j hj p => ⟨periodic j, (hw j hj).1, (hw j hj).2 p⟩) hs
  exact ⟨hm, fun k _ => hc' k, ht', hd'⟩

/- The published scalar estimate Zz05 applies separately in each dyadic packet.
We index packets so that even their *full* diagonal supports are disjoint. -/
open Finset Function Filter MeasureTheory

noncomputable section
namespace DyadicRemoval

abbrev F (K : ℕ) := Fin (K+1)
abbrev Mode (K : ℕ) := F K → ℤ
variable {K : ℕ}

structure Packet (K : ℕ) where
  r : ℕ
  h : Mode K
  u : ℤ
  sign : u = 1 ∨ u = -1

def scale (t : Packet K) : ℕ := 2 ^ t.r

def band (P : ℕ) (h : Mode K) (q : F K) : Prop :=
  P ≤ q.val ∧ q.val < 2*P ∧
    (q.val.Prime ∧ K < q.val^2) ∧ ∀ i : F K, q.val ≤ i.val → h i = 0

open scoped Classical

def slots (t : Packet K) := univ.filter (band (scale t) t.h)
def tip (t : Packet K) (p : F K) : Mode K := update t.h p t.u
def block (t : Packet K) := (slots t).image (tip t)

lemma bounds {t : Packet K} {p : F K} (hp : p ∈ slots t) :
    band (scale t) t.h p := (mem_filter.mp hp).2

lemma top_le {t b : Packet K} {p q : F K} (hq : q ∈ slots b)
    (e : tip t p = tip b q) : p.val ≤ q.val := by
  by_contra! hn
  have neq : p ≠ q := fun h => (ne_of_gt hn) (congrArg Fin.val h)
  have h := congrFun e p
  rw [tip, tip, update_self, update_of_ne neq, (bounds hq).2.2.2 p hn.le] at h
  rcases t.sign with he|he <;> omega

lemma unique_tip {t b : Packet K} {p q : F K} (hp : p ∈ slots t) (hq : q ∈ slots b)
    (e : tip t p = tip b q) : p = q ∧ t = b := by
  have ep : p = q := Fin.ext (le_antisymm (top_le hq e) (top_le hp e.symm))
  subst q
  have eu : t.u = b.u := by simpa only [tip, update_self] using congrFun e p
  have eh : t.h = b.h := by
    funext i
    by_cases hi : i = p
    · subst i
      rw [(bounds hp).2.2.2 p le_rfl, (bounds hq).2.2.2 p le_rfl]
    simpa only [tip, update_of_ne hi] using congrFun e i
  have mono (s w : Packet K) (hs : p ∈ slots s) (hw : p ∈ slots w) : s.r ≤ w.r := by
    by_contra! hn
    have h : 2 * scale w ≤ scale s := by
      rw [scale, scale, mul_comm, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) hn
    exact (not_lt_of_ge (h.trans (bounds hs).1)) (bounds hw).2.1
  have er := le_antisymm (mono t b hp hq) (mono b t hq hp)
  refine ⟨rfl, ?_⟩
  cases t
  cases b
  simp_all only

lemma separate (T : Finset (Packet K)) : (T : Set (Packet K)).PairwiseDisjoint block := by
  intro t _ b _ hne
  refine Finset.disjoint_left.mpr ?_
  intro k h₁ h₂
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
  obtain ⟨q,hq,e⟩ := mem_image.mp h₂
  exact hne (unique_tip hp hq e.symm).2

/-- Charge arbitrary subfamilies to the full block masses, without multiplicity loss. -/
lemma packing {S : Packet K → Finset (F K)} {X Y : Mode K → ℝ} {D M : ℝ}
    (hD : 0 ≤ D) (hx : ∀ k, 0 ≤ X k) (hy : ∀ k, 0 ≤ Y k) (hm : HasSum Y M)
    (hS : ∀ t, S t ⊆ slots t)
    (h : ∀ t, (∑ p ∈ S t, X (tip t p)) ≤ D * ∑ k ∈ block t, Y k)
    (W : Finset (Mode K)) (hw : ∀ k ∈ W, ∃ t, k ∈ (S t).image (tip t)) :
    ∑ k ∈ W, X k ≤ D * M := by
  let good := fun t => (S t).image (tip t)
  have sub (t) : good t ⊆ block t := image_mono (tip t) (hS t)
  choose label covers using (show ∀ k : W, ∃ t, k.val ∈ good t from fun k => hw _ k.property)
  let T := W.attach.image label
  have cover : W ⊆ T.biUnion good := by
    intro k hk
    let w : W := ⟨k,hk⟩
    exact mem_biUnion.mpr ⟨label w, mem_image_of_mem _ (mem_attach _ w), covers w⟩
  have hd : (T : Set (Packet K)).PairwiseDisjoint good :=
    fun t ht b hb hne => Disjoint.mono (sub t) (sub b) (separate T ht hb hne)
  calc
    _ ≤ ∑ k ∈ T.biUnion good, X k :=
      sum_le_sum_of_subset_of_nonneg cover (fun k _ _ => hx k)
    _ ≤ D * ∑ k ∈ T.biUnion block, Y k := by
      rw [sum_biUnion hd, sum_biUnion (separate T), mul_sum]
      refine sum_le_sum fun t _ => ?_
      have hi : Set.InjOn (tip t) (S t) := fun _ hp _ hq e =>
        (unique_tip (hS t hp) (hS t hq) e).1
      unfold good
      rw [sum_image hi]
      exact h t
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun k _ => hy k) hm) hD

def mass (Y : Mode K → ℝ) (t : Packet K) : ℝ := ∑ k ∈ block t, Y k

lemma mass_eq (Y : Mode K → ℝ) (t : Packet K) :
    mass Y t = ∑ p : F K, if band (scale t) t.h p then Y (tip t p) else 0 := by
  have hi : Set.InjOn (tip t) (slots t) := fun _ hp _ hq e => (unique_tip hp hq e).1
  rw [mass, block, sum_image hi, slots, sum_filter]

def dot (k : Mode K) := ∑ i, (k i : ℝ) * Real.log (i.val : ℝ)
def rot (a : ℝ) (k : Mode K) := Complex.exp (Complex.I * ((-a * dot k : ℝ) : ℂ))

lemma dot_tip (t : Packet K) {p : F K} (hp : p ∈ slots t) :
    dot (tip t p) = dot t.h + (t.u : ℝ) * Real.log (p.val : ℝ) := by
  have h : t.h p = 0 := (bounds hp).2.2.2 _ le_rfl
  unfold dot
  rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ (fun i => (t.h i : ℝ) * _) (mem_univ p)]
  have e : ∑ i ∈ univ.erase p, ((tip t p) i : ℝ) * Real.log (i.val : ℝ) =
      ∑ i ∈ univ.erase p, (t.h i : ℝ) * Real.log (i.val : ℝ) :=
    sum_congr rfl fun i hi => by rw [tip, update_of_ne (mem_erase.mp hi).1]
  rw [e, tip, update_self, h, Int.cast_zero, zero_mul, zero_add, add_comm]

def drift (n : ℕ) (z : ℂ) (v : ℕ → ℂ) :=
  ‖v 1‖ + ‖v n‖ + ∑ j ∈ Ico 1 n, ‖v (j+1) - z*v j‖

def power (n : ℕ) (v : Mode K → ℕ → ℂ) (k : Mode K) :=
  ‖∑ j ∈ Icc 1 n, v k j‖^2

def test (a B : ℝ) (n : ℕ) (v : Mode K → ℕ → ℂ) (Y : Mode K → ℝ)
    (t : Packet K) (k : Mode K) :=
  1 ≤ (4:ℝ)*scale t*‖1-rot a k‖ ∧
    (scale t:ℝ)^2 * (drift n (rot a k) (v k))^2 ≤ B * mass Y t

def clean (a B : ℝ) (n : ℕ) (v : Mode K → ℕ → ℂ) (Y : Mode K → ℝ) (k : Mode K) :=
  ∃ t p, p ∈ slots t ∧ tip t p = k ∧ test a B n v Y t k

theorem remove : ∃ C : ℝ, 0 < C ∧
    ∀ (K n : ℕ), 1 ≤ n → ∀ (a B M : ℝ), 4 ≤ a → a ≤ 6 → 0 ≤ B →
    ∀ (v : Mode K → ℕ → ℂ) (Y : Mode K → ℝ), (∀ k, 0 ≤ Y k) → HasSum Y M →
    ∀ W : Finset (Mode K), (∀ k ∈ W, clean a B n v Y k) →
      (∑ k ∈ W, power n v k) ≤ C * B * M := by
  obtain ⟨C,hC,scalar⟩ := Conjectures.TriangleLogSaving.Zz05
  refine ⟨C,hC,?_⟩
  intro K n hn a B M ha ha' hB v Y hy hm W hw
  let S := fun t : Packet K => (slots t).filter fun p => test a B n v Y t (tip t p)
  refine packing (S := S) (by positivity) (fun k => sq_nonneg _) hy hm
    (fun t => filter_subset _ _) ?_ W ?_
  swap
  · intro k hk
    obtain ⟨t,p,hp,rfl,hq⟩ := hw k hk
    exact ⟨t, mem_image.mpr ⟨p, mem_filter.mpr ⟨hp,hq⟩, rfl⟩⟩
  intro t
  let P := scale t
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by decide)
  have hP' : 0 < (P : ℝ) := by exact_mod_cast hP
  let b := -a * dot t.h
  let c := -a * (t.u : ℝ)
  let z := fun q : ℕ => Complex.exp (Complex.I * ((b+c*Real.log q:ℝ):ℂ))
  have hc : |c| = a := by
    have ha0 : 0 ≤ a := by linarith
    rcases t.sign with h|h <;> simp [c, h, abs_of_nonneg ha0]
  have hz (p : F K) (hp : p ∈ S t) : z p.val = rot a (tip t p) := by
    rw [rot, dot_tip t (mem_filter.mp hp).1]
    dsimp only [z, b, c]
    ring_nf
  let f := Function.extend Fin.val (fun p : F K => v (tip t p)) (fun _ => 0)
  have hf (p : F K) : f p.val = v (tip t p) := Fin.val_injective.extend_apply _ _ _
  let L := B * mass Y t / (P : ℝ)^2
  have hL : 0 ≤ L := div_nonneg
    (mul_nonneg hB (sum_nonneg fun k _ => hy k)) (sq_nonneg _)
  have hs := (scalar P n hP hn c b (hc.symm ▸ ha) (hc.symm ▸ ha')).2
    L ((S t).image Fin.val) f hL
  have sub : (S t).image Fin.val ⊆ Ico P (2*P) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    have hb := bounds (mem_filter.mp hp).1
    exact mem_Ico.mpr ⟨hb.1,hb.2.1⟩
  have he := hs sub (by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hne,hd⟩ := (mem_filter.mp hp).2
    change ¬ (4:ℝ)*P*‖1-z p.val‖ < 1 ∧ (drift n (z p.val) (f p.val))^2 ≤ L
    rw [hz p hp, hf]
    exact ⟨not_lt.mpr hne, (le_div_iff₀ (sq_pos_of_pos hP')).mpr
      (by rw [mul_comm]; exact hd)⟩)
  rw [sum_image Fin.val_injective.injOn] at he
  simp only [hf] at he
  calc
    _ ≤ C*(P:ℝ)^2*L := he
    _ = _ := by
      change _ = C*B*mass Y t
      unfold L
      field_simp

lemma residual {ι : Type} {Q : ι → ℝ} {U A B D : ℝ} {P : ι → Prop}
    (h : HasSum Q U) (h₁ : ∀ W : Finset ι, (∀ k ∈ W, P k) → W.sum Q ≤ B*A)
    (h₂ : ∀ W : Finset ι, (∀ k ∈ W, ¬P k) → W.sum Q ≤ D*A) :
    U ≤ (D+B)*A := by
  rw [add_mul, add_comm]
  apply hasSum_le_of_sum_le h
  intro W
  rw [← sum_filter_add_sum_filter_not W P]
  exact add_le_add (h₁ _ fun _ hk => (mem_filter.mp hk).2)
    (h₂ _ fun _ hk => (mem_filter.mp hk).2)

end DyadicRemoval

theorem Conjectures.TriangleLogSaving.Zz06 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let Φ : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, X x j
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let D : ((Fin (K+1) → ℝ) → ℝ) → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun H x p =>
  deriv (fun u : ℝ => H (Function.update x p u)) (x p)
let U : ℕ → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun j => D (fun x => X x j)
let weak : Prop := ∀ j ∈ J,
  MeasureTheory.MemLp (fun x => X x j) 2 (MeasureTheory.volume.restrict B) ∧
  ∀ p : Fin (K+1),
    MeasureTheory.MemLp (fun x => U j x p) 2 (MeasureTheory.volume.restrict B) ∧
    ∀ H : (Fin (K+1) → ℝ) → ℝ, ContDiff ℝ 1 H →
      (∀ x : (Fin (K+1) → ℝ), ∀ q : Fin (K+1), H (Function.update x q (x q+1)) = H x) →
      (∫ x in B, X x j * D H x p) = -(∫ x in B, U j x p * H x)
let A : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, ∑ p : Fin (K+1), (U j x p)^2
let H : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ p : Fin (K+1), (∑ j ∈ J, U j x p)^2
let T := fun (s : ℝ) (V : (Fin (K+1) → ℝ) → ℝ) => ∫ x in B, V x * Real.exp (s*Φ x)
let size := fun k : Fin (K+1) → ℤ => Real.sqrt (∑ p, (k p:ℝ)^2)
let phase := fun (k : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) =>
  e (-2*Real.pi*(∑ p, (k p:ℝ)*x p))
let coeff := fun (s : ℝ) (k : Fin (K+1) → ℤ) (j : ℕ) =>
  ∫ x in B, ((Real.exp (s*Φ x/2) * (∑ p, (k p:ℝ)*U j x p) / size k : ℝ) : ℂ) * phase k x
let mass := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ∑ j ∈ J, ‖coeff s k j‖^2
let power := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ‖∑ j ∈ J, coeff s k j‖^2
let drift := fun (n : ℕ) (z : ℂ) (v : ℕ → ℂ) =>
  ‖v 1‖ + ‖v n‖ + ∑ j ∈ Finset.Ico 1 n, ‖v (j+1) - z*v j‖
let rot := fun k : Fin (K+1) → ℤ =>
  e (-a*∑ p : Fin (K+1), (k p:ℝ)*Real.log (p.val:ℝ))
let elig := fun p : Fin (K+1) => p.val.Prime ∧ K < p.val^2
let front := fun (h : Fin (K+1) → ℤ) (p : Fin (K+1)) =>
  elig p ∧ ∀ i : Fin (K+1), p.val ≤ i.val → h i = 0
let band := fun (P : ℕ) (h : Fin (K+1) → ℤ) (q : Fin (K+1)) =>
  P ≤ q.val ∧ q.val < 2*P ∧ front h q
let fam := fun (s : ℝ) (P : ℕ) (h : Fin (K+1) → ℤ) (u : ℤ) =>
  ∑ q : Fin (K+1), @ite ℝ (band P h q) (Classical.propDecidable _)
    (mass s (Function.update h q u)) 0
let clean := fun (s B₀ : ℝ) (k : Fin (K+1) → ℤ) =>
  ∃ (p : Fin (K+1)) (r : ℕ),
    let h := Function.update k p (0:ℤ)
    let P := 2^r
    (k p = 1 ∨ k p = -1) ∧ band P h p ∧
    1 ≤ (4:ℝ)*P*‖1-rot k‖ ∧
    (P:ℝ)^2 * (drift (K-2) (rot k) (coeff s k))^2 ≤ B₀ * fam s P h (k p)
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
  ∀ B₀ : ℝ, 0 ≤ B₀ →
    (∀ W : Finset (Fin (K+1) → ℤ), (∀ k ∈ W, clean s B₀ k) →
      (∑ k ∈ W, power s k) ≤ C*B₀*T s A) ∧
    ∀ D : ℝ, 0 ≤ D →
      (∀ W : Finset (Fin (K+1) → ℤ), (∀ k ∈ W, ¬ clean s B₀ k) →
        (∑ k ∈ W, power s k) ≤ D*T s A) →
      T s H ≤ (D+C*B₀)*T s A) := by
  obtain ⟨C,hC,remove⟩ := DyadicRemoval.remove
  obtain ⟨K₀,_,hz⟩ := RemovalSpectrum.parseval_all
  refine ⟨C,hC,max K₀ 1000, by omega, ?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c h w W X Φ B D U weak
    A H T size phase coeff mass power drift rot elig front band fam clean hw s hs hs' B₀ hB₀
  have hab : 4 ≤ a ∧ a ≤ 6 :=
    Mesh24.scale_a (by omega : 1000 ≤ K) ht (hwin t ⟨le_rfl, by
      unfold l
      exact le_add_of_nonneg_right (by positivity)⟩)
  obtain ⟨_,_,hpow,m,hm,hm',_⟩ := hz K t (by omega) ht hwin G hg₀ hg hw s hs hs'
  have hclean (k) (hk : clean s B₀ k) :
      DyadicRemoval.clean a B₀ (K-2) (coeff s) (mass s) k := by
    classical
    obtain ⟨p,r,hsign,hband,hfar,hbd⟩ := hk
    let f : DyadicRemoval.Packet K := ⟨r, update k p 0, k p, hsign⟩
    refine ⟨f,p, mem_filter.mpr ⟨mem_univ _,hband⟩, ?_, hfar, ?_⟩
    · change update (update k p 0) p (k p) = k
      rw [update_idem, update_eq_self]
    · rw [DyadicRemoval.mass_eq]
      exact hbd
  have main (S : Finset (Fin (K+1) → ℤ)) (hsS : ∀ k ∈ S, clean s B₀ k) :
      ∑ k ∈ S, power s k ≤ C*B₀*T s A := by
    have hnn (k) : 0 ≤ mass s k := sum_nonneg fun j _ => sq_nonneg _
    exact (remove K (K-2) (by omega) a B₀ m hab.1 hab.2 hB₀ (coeff s) (mass s) hnn hm
      S (fun k hk => hclean k (hsS k hk))).trans
        (mul_le_mul_of_nonneg_left hm' (by positivity))
  exact ⟨main, fun _ _ hr => DyadicRemoval.residual hpow main hr⟩
