import Mathlib

open MeasureTheory Filter UnitAddTorus Finset
open scoped ComplexConjugate Topology
noncomputable section
namespace Dyadic
local instance dyCircle : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance dyHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance dyProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {d : ℕ}
abbrev Rn (d : ℕ) := Fin d → ℝ
abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)
abbrev Ix (d : ℕ) := Fin d → ℤ
def B (d : ℕ) := Set.Icc (0 : Rn d) 1
def πT (x : Rn d) : Tor d := fun i => (x i : UnitAddCircle)
def rep (t : Tor d) : Rn d := (measurableEquivPiIoc (0 : Rn d) t).val
def τ (p : Fin d) (a : ℝ) (x : Rn d) := Function.update x p (x p + a)
def per (f : Rn d → ℝ) := ∀ x i, f (τ i 1 x) = f x
def liftF (f : Rn d → ℝ) (t : Tor d) : ℂ := f (rep t)

lemma rep_mp : MeasurePreserving (rep (d := d)) volume (volume.restrict (B d)) := by
  have hev := measurePreserving_equivPiIoc (0 : Rn d)
  have hmeas : MeasurableSet {x : Rn d | ∀ i, x i ∈ Set.Ioc ((0 : Rn d) i) ((0 : Rn d) i + 1)} :=
    MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
  have h := (measurePreserving_subtype_coe hmeas).comp hev
  have heq : {x : Rn d | ∀ i, x i ∈ Set.Ioc ((0 : Rn d) i) ((0 : Rn d) i + 1)} =
      Set.univ.pi (fun i => Set.Ioc ((0 : Rn d) i) ((1 : Rn d) i)) := by
    ext x
    simp [Set.mem_pi]
  have hm := Measure.restrict_congr_set
    (μ := (volume : Measure (Rn d))) (s := Set.univ.pi
      (fun i => Set.Ioc ((0 : Rn d) i) ((1 : Rn d) i))) (t := B d)
    (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin d => (volume : Measure ℝ))
      (f := (0 : Rn d)) (g := (1 : Rn d)))
  rw [← hm, ← heq]
  exact h

lemma rep_embed : MeasurableEmbedding (rep (d := d)) := by
  have hmeas : MeasurableSet {x : Rn d | ∀ i, x i ∈ Set.Ioc ((0 : Rn d) i) ((0 : Rn d) i + 1)} :=
    MeasurableSet.univ_pi' (fun i => measurableSet_Ioc)
  exact (MeasurableEmbedding.subtype_coe hmeas).comp
    (measurableEquivPiIoc (0 : Rn d)).measurableEmbedding

lemma rep_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Rn d → E) :
    (∫ t : Tor d, g (rep t)) = ∫ x in B d, g x :=
  rep_mp.integral_comp rep_embed g

lemma rep_eq (t : Tor d) : πT (rep t) = t := by
  exact (measurableEquivPiIoc (0 : Rn d)).symm_apply_apply t

lemma lift_mem {f : Rn d → ℝ} (hf : MemLp f 2 (volume.restrict (B d))) :
    MemLp (liftF f) 2 volume :=
  (hf.ofReal (K := ℂ)).comp_measurePreserving rep_mp

def eT (p : Fin d) (a : ℝ) : Tor d := Pi.single p (a : UnitAddCircle)

lemma lift_shift {f : Rn d → ℝ} (hf : per f) (t : Tor d) (p : Fin d) (a : ℝ) :
    liftF f (t + eT p a) = (f (τ p a (rep t)) : ℂ) := by
  let g := fun u : ℝ => f (Function.update (rep t) p u)
  have hg : Function.Periodic g 1 := by
    intro u
    simpa only [g, τ, Function.update_self, Function.update_idem] using
      hf (Function.update (rep t) p u) p
  have h1 : rep (t + eT p a) = Function.update (rep t) p (rep (t + eT p a) p) := by
    funext i
    by_cases hi : i = p
    · subst i; rw [Function.update_self]
    · rw [Function.update_of_ne hi]
      change (AddCircle.equivIoc 1 0 ((t + eT p a) i)).val =
        (AddCircle.equivIoc 1 0 (t i)).val
      simp [eT, hi]
  have h2 : (rep (t + eT p a) p : UnitAddCircle) = ((rep t p + a : ℝ) : UnitAddCircle) := by
    have h3 : (rep t p : UnitAddCircle) = t p := congrFun (rep_eq t) p
    have h4 : (rep (t + eT p a) p : UnitAddCircle) = (t+eT p a) p :=
      congrFun (rep_eq _) p
    rw [h4, QuotientAddGroup.mk_add, h3]
    simp [eT]
  have h3 := congrArg (hg.lift) h2
  rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe] at h3
  unfold liftF
  rw [h1]
  exact congrArg Complex.ofReal h3


def ω (p : Fin d) (n : Ix d) : ℝ := 2 * Real.pi * (n p : ℝ)
def phase (b x : ℝ) : ℂ := Complex.exp ((b*x:ℝ) * Complex.I)
def h (r : ℕ) : ℝ := 1 / (2:ℝ)^r
def mlt (b : ℝ) (r : ℕ) : ℂ := (phase b (h (r+1)) - 1)^2

lemma phase_add (b x y : ℝ) : phase b (x+y) = phase b x * phase b y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_zero (b : ℝ) : phase b 0 = 1 := by simp [phase]
lemma phase_unit (b t : ℝ) : ‖phase b t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
lemma phase_one (p : Fin d) (n : Ix d) : phase (ω p n) 1 = 1 := by
  unfold phase ω
  convert Complex.exp_int_mul_two_pi_mul_I (n p) using 2
  push_cast
  ring
lemma phase_diff (b : ℝ) : HasDerivAt (phase b) ((b:ℂ) * Complex.I) 0 := by
  have hc := (((hasDerivAt_id' (0:ℝ)).const_mul b).ofReal_comp.mul_const Complex.I).cexp
  unfold phase
  simpa [Function.comp_def] using hc
lemma step_id (z : ℂ) (hz : ‖z‖ = 1) :
    ‖(z-1)^2‖^2 = 4*‖z-1‖^2 - ‖z*z-1‖^2 := by
  have ha : ‖z+1‖^2 + ‖z-1‖^2 = 4 := by
    have h0 := Complex.normSq_eq_norm_sq z
    rw [hz] at h0
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, Complex.sub_re, Complex.sub_im] at *
    nlinarith
  rw [show z*z-1 = (z+1)*(z-1) by ring, norm_mul, norm_pow, mul_pow]
  nlinarith [congrArg (fun t : ℝ => t * ‖z - 1‖^2) ha]

lemma scalar (p : Fin d) (n : Ix d) :
    HasSum (fun r => (4:ℝ)^r * ‖mlt (ω p n) r‖^2) (ω p n ^ 2) := by
  let b := ω p n
  have H (r : ℕ) : (∑ j ∈ range r, (4:ℝ)^j * ‖mlt b j‖^2) =
      (4:ℝ)^r * ‖phase b (h r) - 1‖^2 := by
    induction r with
    | zero => simp [b, h, phase_one]
    | succ r ih =>
      have he : phase b (h r) = phase b (h (r+1)) * phase b (h (r+1)) := by
        rw [← phase_add]
        congr 1
        unfold h
        rw [pow_succ]
        field_simp
        ring
      rw [sum_range_succ, ih, he, pow_succ]
      unfold mlt
      rw [step_id _ (phase_unit _ _)]
      ring
  have ht : Tendsto h atTop (𝓝[≠] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · unfold h
      simpa [one_div] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1))
    · exact Eventually.of_forall fun i => show h i ≠ 0 by unfold h; positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg (by intro i; positivity)]
  change Tendsto (fun r => ∑ j ∈ range r, (4:ℝ)^j * ‖mlt b j‖^2) atTop (𝓝 (b^2))
  simp_rw [H]
  have hi := (((phase_diff b).tendsto_slope_zero.comp ht).norm.pow 2)
  have hk : ‖(b:ℂ) * Complex.I‖^2 = b^2 := by simp
  rw [hk] at hi
  apply hi.congr'
  filter_upwards with r
  simp only [Function.comp_apply, zero_add, phase_zero, norm_smul, h, one_div, inv_inv,
    norm_pow, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), mul_pow]
  rw [← pow_mul, Nat.mul_comm r 2, pow_mul]
  norm_num


def angle (n : Ix d) (x : Rn d) : ℝ := ∑ i, ω i n * x i
lemma angle_update (n : Ix d) (p : Fin d) (x : Rn d) (a : ℝ) :
    angle n (Function.update x p a) = angle n x + ω p n * (a - x p) := by
  unfold angle
  rw [← sum_erase_add _ _ (mem_univ p), ← sum_erase_add _ (fun i => ω i n * x i) (mem_univ p)]
  have hh : (∑ i ∈ univ.erase p, ω i n * Function.update x p a i) =
      ∑ i ∈ univ.erase p, ω i n * x i := by
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [hh, Function.update_self]
  ring

lemma angle_shift (n : Ix d) (p : Fin d) (x : Rn d) (a : ℝ) :
    angle n (τ p a x) = angle n x + ω p n * a := by
  rw [τ, angle_update]
  ring

lemma unit_shift (n : Ix d) (p : Fin d) (x : Rn d) :
    angle n (τ p 1 x) = angle n x + (n p : ℝ) * (2 * Real.pi) := by
  rw [angle_shift, ω]
  ring

lemma char_eq (n : Ix d) (x : Rn d) : mFourier n (πT x) =
    Complex.exp ((angle n x : ℂ) * Complex.I) := by
  unfold angle
  rw [Complex.ofReal_sum, sum_mul, Complex.exp_sum]
  simp only [mFourier, ContinuousMap.coe_mk]
  apply prod_congr rfl
  intro i _
  rw [show (πT x) i = (x i : UnitAddCircle) by rfl, fourier_coe_apply]
  unfold ω
  push_cast
  congr 1
  ring

lemma char_translate (n : Ix d) (t : Tor d) (p : Fin d) (a : ℝ) :
    mFourier n (t + eT p a) = mFourier n t * phase (ω p n) a := by
  have heq : πT (τ p a (rep t)) = t + eT p a := by
    funext i
    have h0 : (rep t i : UnitAddCircle) = t i := congrFun (rep_eq t) i
    by_cases hi : i = p
    · subst i
      simp only [πT, τ, Function.update_self, QuotientAddGroup.mk_add,
        h0, Pi.add_apply, eT, Pi.single_eq_same]
    · simp [πT, τ, hi, eT, h0]
  rw [← heq, char_eq, angle_shift, Complex.ofReal_add,
    show ((angle n (rep t) : ℂ) + (↑(ω p n * a) : ℂ)) * Complex.I =
      ↑(angle n (rep t)) * Complex.I + ↑(ω p n * a)*Complex.I by ring, Complex.exp_add]
  have hh := char_eq n (rep t)
  rw [rep_eq] at hh
  rw [hh]
  rfl

lemma fourier_translate (F : Tor d → ℂ) (n : Ix d) (p : Fin d) (a : ℝ) :
    mFourierCoeff (fun t => F (t + eT p a)) n =
      phase (ω p n) a * mFourierCoeff F n := by
  change (∫ t, mFourier (-n) t * F (t + eT p a)) =
    phase (ω p n) a * (∫ t, mFourier (-n) t * F t)
  rw [← integral_add_right_eq_self (fun t => mFourier (-n) t * F t) (eT p a),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [char_translate]
  have eh : phase (ω p n) a * phase (ω p (-n)) a = 1 := by
    unfold phase ω
    rw [← Complex.exp_add]
    apply (congrArg Complex.exp _).trans Complex.exp_zero
    simp only [Pi.neg_apply, Int.cast_neg, Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  linear_combination -mFourier (-n) t * F (t + eT p a) * eh

def D (p : Fin d) (f : Rn d → ℝ) (x : Rn d) : ℝ :=
  deriv (fun u => f (Function.update x p u)) (x p)

lemma angle_deriv (n : Ix d) (p : Fin d) (x : Rn d) :
    HasDerivAt (fun z => angle n (Function.update x p z)) (ω p n) (x p) := by
  simp_rw [angle_update]
  simpa using (((hasDerivAt_id' (x p)).sub_const (x p)).const_mul (ω p n)).const_add (angle n x)

lemma angle_smooth (n : Ix d) : ContDiff ℝ 1 (angle n) := by unfold angle; fun_prop


def Weak (p : Fin d) (f u : Rn d → ℝ) : Prop :=
  per f ∧ MemLp f 2 (volume.restrict (B d)) ∧ MemLp u 2 (volume.restrict (B d)) ∧
  ∀ test : Rn d → ℝ, ContDiff ℝ 1 test → per test →
    (∫ x in B d, f x * D p test x) = -(∫ x in B d, u x * test x)

lemma coeff_parts (n : Ix d) {f : Rn d → ℝ} (hf : MemLp f 2 (volume.restrict (B d))) :
    (mFourierCoeff (liftF f) n).re = (∫ x in B d, f x * Real.cos (angle (-n) x)) ∧
    (mFourierCoeff (liftF f) n).im = (∫ x in B d, f x * Real.sin (angle (-n) x)) := by
  let J := fun x : Rn d => Complex.exp ((angle (-n) x : ℂ) * Complex.I) * (f x : ℂ)
  have hbox : IsCompact (B d) := isCompact_Icc
  have : IsFiniteMeasure (volume.restrict (B d)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbox.measure_lt_top⟩
  have hJ : IntegrableOn J (B d) := by
    have h0 := (hf.ofReal (K := ℂ)).integrable (by norm_num)
    have hh : Continuous (fun x => Complex.exp ((angle (-n) x : ℂ) * Complex.I)) :=
      ((Complex.continuous_ofReal.comp (angle_smooth (-n)).continuous).mul continuous_const).cexp
    exact IntegrableOn.continuousOn_mul hh.continuousOn h0 hbox
  have he : mFourierCoeff (liftF f) n = ∫ x in B d, J x := by
    rw [← rep_int]
    unfold mFourierCoeff
    apply integral_congr_ae
    filter_upwards with t
    change mFourier (-n) t * (f (rep t) : ℂ) = _
    unfold J
    rw [← char_eq, rep_eq]
  rw [he]
  constructor
  · change RCLike.re (∫ x in B d, J x) = _
    rw [← integral_re hJ]
    apply integral_congr_ae
    filter_upwards with x
    change (J x).re = _
    simp [J, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    ring
  · change RCLike.im (∫ x in B d, J x) = _
    rw [← integral_im hJ]
    apply integral_congr_ae
    filter_upwards with x
    change (J x).im = _
    simp [J, Complex.mul_im, Complex.exp_ofReal_mul_I_im]
    ring

lemma weak_coeff {p : Fin d} {f u : Rn d → ℝ} (hf : Weak p f u) (n : Ix d) :
    mFourierCoeff (liftF u) n =
      -((ω p (-n):ℝ) : ℂ) * Complex.I * mFourierCoeff (liftF f) n := by
  let k := -n
  have hcos : per (fun x => Real.cos (angle k x)) := by
    intro x j
    dsimp only
    rw [unit_shift]
    exact Real.cos_add_int_mul_two_pi _ _
  have hsin : per (fun x => Real.sin (angle k x)) := by
    intro x j
    dsimp only
    rw [unit_shift]
    exact Real.sin_add_int_mul_two_pi _ _
  have a := hf.2.2.2 _ (angle_smooth k).cos hcos
  have b := hf.2.2.2 _ (angle_smooth k).sin hsin
  have h1 (x : Rn d) : f x * D p (fun y => Real.cos (angle k y)) x =
      -(ω p k) * (f x * Real.sin (angle k x)) := by
    rw [D, (angle_deriv k p x).cos.deriv, Function.update_eq_self]
    ring
  have h2 (x : Rn d) : f x * D p (fun y => Real.sin (angle k y)) x =
      (ω p k) * (f x * Real.cos (angle k x)) := by
    rw [D, (angle_deriv k p x).sin.deriv, Function.update_eq_self]
    ring
  simp_rw [h1] at a
  simp_rw [h2] at b
  rw [integral_const_mul] at a b
  obtain ⟨afr,afi⟩ := coeff_parts n hf.2.1
  obtain ⟨aur,aui⟩ := coeff_parts n hf.2.2.1
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, aur, afr, afi]
    dsimp [k] at a
    linarith
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, aui, afr, afi]
    dsimp [k] at b
    linarith


def Δ (f : Rn d → ℝ) (p : Fin d) (r : ℕ) (x : Rn d) :=
  f (τ p (2*h (r+1)) x) - 2*f (τ p (h (r+1)) x) + f x
def shift (F : Tor d → ℂ) (p : Fin d) (a : ℝ) (t : Tor d) := F (t+eT p a)
def diff (F : Tor d → ℂ) (p : Fin d) (r : ℕ) (t : Tor d) :=
  shift F p (2*h (r+1)) t - 2 * shift F p (h (r+1)) t + F t

lemma shift_mem {F : Tor d → ℂ} (hF : MemLp F 2 volume) (p : Fin d) (a : ℝ) :
    MemLp (shift F p a) 2 volume := hF.comp_measurePreserving (measurePreserving_add_right volume _)

lemma diff_mem {F : Tor d → ℂ} (hF : MemLp F 2 volume) (p : Fin d) (r : ℕ) :
    MemLp (diff F p r) 2 volume :=
  ((shift_mem hF _ _).sub ((shift_mem hF _ _).const_mul 2)).add hF

lemma char_int {F : Tor d → ℂ} (hF : MemLp F 2 volume) (n : Ix d) :
    Integrable (fun t => mFourier (-n) t * F t) volume := by
  have hm : MemLp (fun t => mFourier (-n) t) 2 volume :=
    ContinuousMap.memLp volume ℂ _
  exact hm.integrable_mul hF

lemma coeff_diff {F : Tor d → ℂ} (hF : MemLp F 2 volume) (p : Fin d) (r : ℕ) (n : Ix d) :
    mFourierCoeff (diff F p r) n = mlt (ω p n) r * mFourierCoeff F n := by
  let a := h (r+1)
  have he : mFourierCoeff (diff F p r) n = mFourierCoeff (shift F p (2*a)) n -
      2 * mFourierCoeff (shift F p a) n + mFourierCoeff F n := by
    unfold mFourierCoeff
    simp only [smul_eq_mul]
    have hsub : Integrable (fun t => mFourier (-n) t * shift F p (2*a) t -
        2 * (mFourier (-n) t * shift F p a t)) volume :=
      (char_int (shift_mem hF p (2*a)) n).sub ((char_int (shift_mem hF p a) n).const_mul (2:ℂ))
    rw [← integral_const_mul, ← integral_sub (char_int (shift_mem hF p (2*a)) n)
      ((char_int (shift_mem hF p a) n).const_mul (2:ℂ)),
      ← integral_add hsub (char_int hF n)]
    apply integral_congr_ae
    filter_upwards with t
    dsimp [diff, a]
    ring
  rw [he]
  have htr (x : ℝ) : mFourierCoeff (shift F p x) n =
      phase (ω p n) x * mFourierCoeff F n := fourier_translate _ _ _ _
  rw [htr, htr, two_mul, phase_add]
  unfold mlt a
  ring

lemma diff_rep {f : Rn d → ℝ} (hf : per f) (p : Fin d) (r : ℕ) (t : Tor d) :
    diff (liftF f) p r t = (Δ f p r (rep t) : ℂ) := by
  unfold diff shift Δ
  rw [lift_shift hf, lift_shift hf]
  push_cast
  rfl

lemma parseval {F G : Tor d → ℂ} (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    HasSum (fun n : Ix d => conj (mFourierCoeff F n) * mFourierCoeff G n)
      (∫ t, conj (F t) * G t) := by
  have aux {U : Tor d → ℂ} (hu : MemLp U 2 volume) (n : Ix d) :
      mFourierCoeff (hu.toLp U) n = mFourierCoeff U n := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp] with t ht
    rw [ht]
  have hp := hasSum_prod_mFourierCoeff (hF.toLp F) (hG.toLp G)
  have he : (∫ t, conj (hF.toLp F t) * hG.toLp G t) = (∫ t, conj (F t) * G t) := by
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with t ht hs
    rw [ht, hs]
  rw [he] at hp
  exact hp.congr_fun fun n => by rw [aux hF, aux hG]

lemma realprod (f g : Rn d → ℝ) :
    (∫ t, conj (liftF f t) * liftF g t) = Complex.ofReal (∫ x in B d, f x * g x) := by
  rw [← integral_complex_ofReal, ← rep_int]
  simp [liftF]


lemma swap_sum {ι : Type} (w : ℕ → ι → ℝ) (q : ι → ℝ) (c : ι → ℂ)
    (X : ℕ → ℂ) (Y : ℂ)
    (hn : ∀ j i, 0 ≤ w j i)
    (hs : ∀ i, HasSum (fun j => w j i) (q i))
    (hc : HasSum (fun i => (q i : ℂ)*c i) Y)
    (hx : ∀ j, HasSum (fun i => (w j i : ℂ)*c i) (X j)) : HasSum X Y := by
  let v := fun i j => (w j i : ℂ)*c i
  have hv (i : ι) : HasSum (v i) ((q i : ℂ)*c i) := by
    exact (Complex.hasSum_ofReal.mpr (hs i)).mul_right _
  have hab (i : ι) : HasSum (fun j => ‖v i j‖) ‖(q i : ℂ)*c i‖ := by
    have hq : 0 ≤ q i := (hs i).nonneg (fun j => hn j i)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    apply ((hs i).mul_right ‖c i‖).congr_fun
    intro j
    simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn j i)]
  have hvab : Summable (fun z : ι × ℕ => ‖v z.1 z.2‖) := by
    rw [summable_prod_of_nonneg (fun z => norm_nonneg _)]
    exact ⟨fun i => (hab i).summable, hc.summable.norm.congr fun i => (hab i).tsum_eq.symm⟩
  have hsum : Summable (Function.uncurry v) := hvab.of_norm
  have summ : Summable X :=
    hsum.prod_symm.prod.congr fun j => (hx j).tsum_eq
  rw [summ.hasSum_iff]
  calc
    _ = ∑' j, ∑' i, v i j := tsum_congr fun j => (hx j).tsum_eq.symm
    _ = ∑' i, ∑' j, v i j := hsum.tsum_comm
    _ = ∑' i, (q i : ℂ)*c i := tsum_congr fun i => (hv i).tsum_eq
    _ = Y := hc.tsum_eq

lemma cancel (z a b : ℂ) :
    conj (z*a) * (z*b) = (‖z‖ ^ 2 : ℝ) * (conj a * b) := by
  have he : z * conj z = ((‖z‖^2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [map_mul, ← he]
  ring

lemma energy {p : Fin d} {f u g v : Rn d → ℝ} (hf : Weak p f u) (hg : Weak p g v) :
    HasSum (fun r => (4:ℝ)^r * ∫ x in B d, Δ f p r x * Δ g p r x)
      (∫ x in B d, u x * v x) := by
  let c := fun n : Ix d => conj (mFourierCoeff (liftF f) n) * mFourierCoeff (liftF g) n
  let q := fun n : Ix d => ω p n ^ 2
  let w := fun r n => (4:ℝ)^r * ‖mlt (ω p n) r‖^2
  have hc : HasSum (fun n => (q n : ℂ)*c n) (Complex.ofReal (∫ x in B d, u x * v x)) := by
    rw [← realprod]
    apply (parseval (lift_mem hf.2.2.1) (lift_mem hg.2.2.1)).congr_fun
    intro n
    rw [weak_coeff hf, weak_coeff hg, cancel]
    have he : ω p (-n) = -ω p n := by simp [ω]
    simp [he, q, c]
  have hx (r : ℕ) : HasSum (fun n => (w r n : ℂ)*c n)
      (((4:ℝ)^r * ∫ x in B d, Δ f p r x * Δ g p r x : ℝ) : ℂ) := by
    have hu := lift_mem hf.2.1
    have hv := lift_mem hg.2.1
    have h0 := parseval (diff_mem hu p r) (diff_mem hv p r)
    have he : (∫ t, conj (diff (liftF f) p r t) * diff (liftF g) p r t) =
        Complex.ofReal (∫ x in B d, Δ f p r x * Δ g p r x) := by
      rw [← realprod]
      apply integral_congr_ae
      filter_upwards with t
      rw [diff_rep hf.1, diff_rep hg.1]
      rfl
    rw [he] at h0
    rw [Complex.ofReal_mul]
    apply (h0.mul_left _).congr_fun
    intro n
    rw [coeff_diff hu, coeff_diff hv, cancel]
    unfold w c
    rw [Complex.ofReal_mul]
    ring
  exact Complex.hasSum_ofReal.mp
    (swap_sum w q c _ _ (by intro r n; unfold w; positivity) (scalar p) hc hx)

end Dyadic
end

namespace Dyadic
noncomputable section

lemma primePhase (K n : ℕ) (x : Rn (K+1)) (q : Fin (K+1)) :
    let phaseAt := fun z : Rn (K+1) =>
      ∑ p : Fin (K+1), (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*z p else 0)
    Complex.exp (Complex.I * (phaseAt (Function.update x q (x q + 1)) : ℂ)) =
      Complex.exp (Complex.I * (phaseAt x : ℂ)) := by
  intro phaseAt
  unfold phaseAt
  rw [Complex.ofReal_sum, Complex.ofReal_sum, mul_sum, mul_sum,
    Complex.exp_sum, Complex.exp_sum]
  apply prod_congr rfl
  intro p _
  by_cases h : p = q
  · subst p
    rw [Function.update_self]
    split_ifs
    · let m := n.factorization q.val
      have he := Complex.exp_int_mul_two_pi_mul_I (m : ℤ)
      push_cast at he
      have ht :
          Complex.I * ↑((n.factorization q.val : ℝ) * (2 * Real.pi * (x q + 1))) =
          Complex.I * ↑((n.factorization q.val : ℝ) * (2 * Real.pi * x q)) +
            (m:ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [m]
        push_cast
        ring
      rw [ht, Complex.exp_add, he]
      simp
    · rfl
  · rw [Function.update_of_ne h]

end
end Dyadic

namespace Dyadic
noncomputable section
variable {d : ℕ}

def diagJ (J : Finset ℕ) (u : ℕ → Rn d → Fin d → ℝ) : ℝ :=
  ∫ x in B d, ∑ j ∈ J, ∑ p : Fin d, (u j x p)^2

def pairTerm (f : ℕ → Rn d → ℝ) (j k r : ℕ) : ℝ :=
  (4:ℝ)^r * ∑ p : Fin d, ∫ x in B d, Δ (f j) p r x * Δ (f k) p r x

def cut (f : ℕ → Rn d → ℝ) (j k R : ℕ) : ℝ :=
  ∑ r ∈ range R, pairTerm f j k r

def diagCut (J : Finset ℕ) (f : ℕ → Rn d → ℝ) (R : ℕ) : ℝ :=
  ∑ j ∈ J, cut f j j R

lemma diagPos (f : ℕ → Rn d → ℝ) (j r : ℕ) : 0 ≤ pairTerm f j j r := by
  unfold pairTerm
  exact mul_nonneg (by positivity) (sum_nonneg fun i _ => integral_nonneg fun x => mul_self_nonneg _)

lemma pairSum {f : ℕ → Rn d → ℝ} {u : ℕ → Rn d → Fin d → ℝ} {j k : ℕ}
    (hj : ∀ p, Weak p (f j) (fun x => u j x p))
    (hk : ∀ p, Weak p (f k) (fun x => u k x p)) :
    HasSum (pairTerm f j k)
      (∫ x in B d, ∑ p : Fin d, u j x p * u k x p) := by
  have hmem (p : Fin d) (_ : p ∈ univ) :
      Integrable (fun x => u j x p * u k x p) (volume.restrict (B d)) :=
    (hj p).2.2.1.integrable_mul (hk p).2.2.1
  rw [integral_finsetSum _ hmem]
  have ha := hasSum_sum (s := (univ : Finset (Fin d)))
    (fun p _ => energy (hj p) (hk p))
  apply ha.congr_fun
  intro r
  unfold pairTerm
  rw [mul_sum]

lemma diagLim {J : Finset ℕ} {f : ℕ → Rn d → ℝ} {u : ℕ → Rn d → Fin d → ℝ}
    (hw : ∀ j ∈ J, ∀ p, Weak p (f j) (fun x => u j x p)) :
    Tendsto (diagCut J f) atTop (𝓝 (diagJ J u)) := by
  have hi (j : ℕ) (hj : j ∈ J) :
      Integrable (fun x => ∑ p : Fin d, (u j x p)^2) (volume.restrict (B d)) :=
    integrable_finsetSum _ fun p _ => (hw j hj p).2.2.1.integrable_sq
  unfold diagJ
  rw [integral_finsetSum J hi]
  unfold diagCut
  apply tendsto_finsetSum
  intro j hj
  simp only [sq]
  exact (pairSum (hw j hj) (hw j hj)).tendsto_sum_nat

lemma diagMono (J : Finset ℕ) (f : ℕ → Rn d → ℝ) : Monotone (diagCut J f) := by
  intro i k hik
  exact sum_le_sum fun j _ =>
    sum_le_sum_of_subset_of_nonneg (range_mono hik) fun r _ _ => diagPos f j r

lemma diagBound {J : Finset ℕ} {f : ℕ → Rn d → ℝ} {u : ℕ → Rn d → Fin d → ℝ}
    (hw : ∀ j ∈ J, ∀ p, Weak p (f j) (fun x => u j x p)) (z : ℝ) :
    diagJ J u ≤ z ↔ ∀ R, diagCut J f R ≤ z := by
  have ht := diagLim hw
  constructor
  · intro hz R
    exact (ge_of_tendsto ht (by
      filter_upwards [eventually_ge_atTop R] with i hi
      exact diagMono J f hi)).trans hz
  · intro hz
    exact le_of_tendsto ht (Eventually.of_forall hz)

end
end Dyadic

theorem Conjectures.TriangleLogSaving.Zy02 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let τ := fun (p : Fin (K+1)) (a : ℝ) (x : Fin (K+1) → ℝ) => Function.update x p (x p+a)
let Δ := fun (f : (Fin (K+1) → ℝ) → ℝ) (p : Fin (K+1)) (r : ℕ) (x : Fin (K+1) → ℝ) =>
  let u := 1/(2:ℝ)^(r+1)
  f (τ p (2*u) x) - 2*f (τ p u x) + f x
let Q := fun (R j k : ℕ) =>
  ∑ r ∈ Finset.range R, (4:ℝ)^r * ∑ p : Fin (K+1),
    ∫ x in B, Δ (fun y => X y j) p r x * Δ (fun y => X y k) p r x
let E := fun R => ∑ j ∈ J, Q R j j
weak → ∀ C : ℝ, 0 ≤ C →
  ((∫ x in B, A x) ≤ C*Real.log K^2*(∫ x in B, Φ x) ↔
   ∀ R : ℕ, E R ≤ C*Real.log K^2*(∫ x in B, Φ x))) := by
  refine ⟨100, le_rfl, ?_⟩
  intro K t _ _ l _ G _ _ θ v a R e F Y g L J c h w W X Φ B D U weak A τ Δ Q E hw C _
  have hF (x : Fin (K+1) → ℝ) (q : Fin (K+1)) :
      F (Function.update x q (x q+1)) = F x := by
    funext z
    apply sum_congr rfl
    intro n _
    exact congrArg (fun b : ℂ => b * (n:ℂ)^(-1/2-Complex.I*z)) (Dyadic.primePhase K n x q)
  have hX (j : ℕ) : Dyadic.per (fun x => X x j) := by
    intro x q
    have he : Y (Function.update x q (x q+1)) = Y x := by
      funext z
      dsimp only [Y]
      rw [hF]
    change ‖W (Y (Function.update x q (x q+1))) j‖^2 = ‖W (Y x) j‖^2
    rw [he]
  have hall : ∀ j ∈ J, ∀ p, Dyadic.Weak p (fun x => X x j) (fun x => U j x p) :=
    fun j hj p => ⟨hX j, (hw j hj).1, (hw j hj).2 p⟩
  exact Dyadic.diagBound (f := fun j x => X x j) (u := U) hall
    (C*Real.log K^2*(∫ x in B, Φ x))
