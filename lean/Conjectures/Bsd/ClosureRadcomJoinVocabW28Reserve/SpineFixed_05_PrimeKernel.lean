import Conjectures.Bsd.LfunctionRational.Part65
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib
import Conjectures.Bsd.ClosureExportErAnalyticCut
import Conjectures.Bsd.ClosureHwKernelPatchMass
import Conjectures.Bsd.ClosureHwKernelLapZ

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
RankCircuits/Analytic/Zeta/{Split,FreeEuler,Pr}, adapted using ClosureErZetaXiFormulaTheory. -/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta

namespace Conjectures.Bsd.SpineP677.Zeta

open NumberField
variable (K : Type*) [Field K] [NumberField K]

def bp (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

def efac (p : Nat.Primes) := (bp p).ramificationIdxIn (𝓞 K)
def ffac (p : Nat.Primes) := (bp p).inertiaDegIn (𝓞 K)
def gfac (p : Nat.Primes) := ((bp p).primesOver (𝓞 K)).ncard

instance bp_prime (p : Nat.Primes) : (bp p).IsPrime := by
  have h := Nat.prime_iff_prime_int.mp p.property
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

lemma bp_nonzero (p : Nat.Primes) : bp p ≠ ⊥ := by
  rw [bp, Ne, Ideal.span_singleton_eq_bot]
  exact (Nat.prime_iff_prime_int.mp p.property).ne_zero

variable [IsGalois ℚ K] (p : Nat.Primes)

lemma factor_count : efac K p * (ffac K p * gfac K p) = Module.finrank ℚ K := by
  rw [← mul_assoc, mul_comm]
  exact (Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    (bp p) (𝓞 K) Gal(K/ℚ)).trans (IsGalois.card_aut_eq_finrank ℚ K)

private lemma pos : 0 < efac K p ∧ 0 < ffac K p ∧ 0 < gfac K p := by
  simp only [Nat.pos_iff_ne_zero, ← mul_ne_zero_iff, factor_count]
  exact Module.finrank_pos.ne'

lemma efac_pos : 0 < efac K p := (pos K p).1
lemma ffac_pos : 0 < ffac K p := (pos K p).2.1
lemma gfac_pos : 0 < gfac K p := (pos K p).2.2

abbrev Over := (bp p).primesOver (𝓞 K)
lemma finite_over : Finite (Over K p) := by
  exact (Set.finite_of_ncard_ne_zero (gfac_pos K p).ne').to_subtype

lemma norm_over (P : Over K p) : Ideal.absNorm P.1 = p.val ^ ffac K p := by
  rw [ffac, Ideal.inertiaDegIn_eq_inertiaDeg (bp p) P.1 Gal(K/ℚ)]
  have : P.1.LiesOver (Ideal.span {(p.val : ℤ)}) := P.property.2
  exact (Ideal.pow_inertiaDeg p.val P.1).symm

lemma ratGal : @IsGalois ℚ _ ℚ _ (DivisionRing.toRatAlgebra) := by
  exact IsGalois.self ℚ

local instance ratGalInst : IsGalois ℚ ℚ := ratGal

private lemma fac_rat : efac ℚ p = 1 ∧ ffac ℚ p = 1 ∧ gfac ℚ p = 1 := by
  simpa using factor_count ℚ p

lemma efac_rat : efac ℚ p = 1 := (fac_rat p).1
lemma ffac_rat : ffac ℚ p = 1 := (fac_rat p).2.1
lemma gfac_rat : gfac ℚ p = 1 := (fac_rat p).2.2

end Conjectures.Bsd.SpineP677.Zeta

namespace Conjectures.Bsd.SpineP677.FreeEuler

open Set Filter
open scoped ENNReal

variable {I A : Type*} [CancelCommMonoid A]

structure Atoms (I A : Type*) [CancelCommMonoid A] where
  g : I → A
  clean : I → A → Prop
  base (i) : clean i 1
  avoid (i j) : i ≠ j → ∀ a, clean i a → clean i (g j * a)
  dirty (i a) : ¬ clean i (g i * a)
  gen (p : A → Prop) : p 1 → (∀ i a, p a → p (g i * a)) → ∀ a, p a

namespace Atoms

variable (S : Atoms I A)

lemma cancel (i) {a b} (ha : S.clean i a) (hb : S.clean i b) (n m : ℕ)
    (h : S.g i ^ n * a = S.g i ^ m * b) : n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, one_mul] at h
    cases m with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ m =>
      rw [pow_succ', mul_assoc] at h
      exact (S.dirty i _ (h ▸ ha)).elim
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    cases m with
    | zero =>
      rw [pow_zero, one_mul] at h
      exact (S.dirty i _ (h.symm ▸ hb)).elim
    | succ m =>
      rw [pow_succ', mul_assoc (S.g i) _ b] at h
      simpa using ih m (mul_left_cancel h)

lemma piece (χ : A →* ℝ≥0∞) (s : Finset I) :
    ∃ U : Set A, 1 ∈ U ∧
      (∀ i ∈ s, ∀ a ∈ U, S.g i * a ∈ U) ∧
      (∀ i ∉ s, ∀ a ∈ U, S.clean i a) ∧
      (∑' a : U, χ a) = ∏ i ∈ s, ∑' n : ℕ, (χ (S.g i))^n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{1}, by simp [S.base]⟩
  | @insert i s hi ih =>
    obtain ⟨U,h1,hg,hc,he⟩ := ih
    let e (p : ℕ × U) := S.g i ^ p.1 * p.2.val
    have hinj : Function.Injective e := by
      rintro ⟨m,a⟩ ⟨n,b⟩ h
      obtain ⟨hm,ha⟩ := S.cancel i (hc i hi _ a.property) (hc i hi _ b.property) m n h
      exact Prod.ext hm (Subtype.ext ha)
    refine ⟨range e, ⟨⟨0,⟨1,h1⟩⟩, by simp [e]⟩, ?_, ?_, ?_⟩
    · rintro j hj _ ⟨⟨n,a⟩,rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨⟨n+1,a⟩, by simp [e, pow_succ', mul_assoc]⟩
      · exact ⟨⟨n,⟨_,hg _ hj _ a.property⟩⟩, mul_left_comm ..⟩
    · rintro j hj _ ⟨⟨n,a⟩,rfl⟩
      simp only [Finset.mem_insert, not_or] at hj
      change S.clean j (S.g i ^ n * a.val)
      induction n with
      | zero => simpa using hc _ hj.2 _ a.property
      | succ n ihn =>
        rw [pow_succ', mul_assoc]
        exact S.avoid j i hj.1 _ ihn
    · rw [← (Equiv.ofInjective e hinj).tsum_eq, Finset.prod_insert hi, ← he]
      change (∑' p : ℕ × U, χ (S.g i ^ p.1 * p.2.val)) = _
      simp_rw [map_mul, map_pow, ENNReal.tsum_prod
        (f := fun (m : ℕ) (a : U) ↦ χ (S.g i)^m * χ a), ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right]

lemma euler (χ : A →* ℝ≥0∞) :
    HasProd (fun i ↦ ∑' n : ℕ, (χ (S.g i))^n) (∑' a, χ a) := by
  classical
  choose U h1 hg _ he using S.piece χ
  have h (a : A) : ∀ᶠ s in atTop, a ∈ U s := by
    refine S.gen (fun b ↦ ∀ᶠ s in atTop, b ∈ U s) (Eventually.of_forall h1) ?_ a
    intro i b hb
    filter_upwards [eventually_finset_mem_atTop i, hb] with s hi hb' using hg s _ hi _ hb'
  apply tendsto_order.2
  constructor
  · intro x hx
    rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hx
    obtain ⟨s,hs⟩ := hx
    filter_upwards [s.eventually_all.2 (fun a _ ↦ h a)] with t ht
    rw [← he, tsum_subtype]
    refine hs.trans_le (le_trans ?_ (ENNReal.sum_le_tsum (s := s)))
    exact Finset.sum_le_sum fun a ha ↦ by rw [indicator_of_mem (ht a ha)]
  · intro x hx
    filter_upwards with s
    rw [← he, tsum_subtype]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun a ↦ ?_)) hx
    by_cases ha : a ∈ U s <;> simp [ha]

end Atoms

end Conjectures.Bsd.SpineP677.FreeEuler

namespace Conjectures.Bsd.SpineP677.Zeta

open NumberField

variable (K : Type*) [Field K] [NumberField K]

abbrev Pr := Σ p : Nat.Primes, Over K p

variable {K}

namespace Pr
variable (i : Pr K)

abbrev prime : Ideal (𝓞 K) := i.2.val

omit [NumberField K] in lemma isp : i.prime.IsPrime := inferInstance

lemma nz : i.prime ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (bp_nonzero i.1) _

lemma max : i.prime.IsMaximal := i.isp.isMaximal i.nz

def atom : II K :=
  ⟨i.prime, mem_nonZeroDivisors_of_ne_zero i.nz⟩

omit [NumberField K] in
lemma ext {i j : Pr K} (h : i.prime = j.prime) : i = j := by
  have hb : bp i.1 = bp j.1 := by
    rw [Ideal.over_def i.prime (bp i.1), h, ← Ideal.over_def _ (bp j.1)]
  apply_fun Ideal.absNorm at hb
  have hp : i.1 = j.1 := Subtype.ext (by simpa [bp, Ideal.absNorm_span_natCast] using hb)
  obtain ⟨p,i⟩ := i
  obtain ⟨q,j⟩ := j
  obtain rfl : p = q := hp
  congr 1
  exact Subtype.ext h

omit [NumberField K] in
lemma of_max (P : Ideal (𝓞 K)) (hP : P.IsMaximal) :
    ∃ i : Pr K, i.prime = P := by
  let I := P.under ℤ
  have h : I.IsMaximal := inferInstance
  have hp : Prime I := (Ideal.prime_iff_isPrime h.ne_bot_of_isIntegral_int).mpr h.isPrime
  let p : Nat.Primes := ⟨_, (Int.prime_absNorm I).mpr hp⟩
  exact ⟨⟨p, ⟨P, hP.isPrime, ⟨Int.ideal_span_absNorm_eq_self I⟩⟩⟩, rfl⟩

end Pr

abbrev iiCancel : CancelCommMonoid (II K) where
  mul_left_cancel _ _ _ := mul_left_cancel

local instance : CancelCommMonoid (II K) := iiCancel

variable (K)

def factorization : FreeEuler.Atoms (Pr K) (II K) where
  g := Pr.atom
  clean i a := ¬ a.val ≤ i.prime
  base i h := i.isp.ne_top (top_le_iff.mp ((Ideal.one_eq_top.ge).trans h))
  avoid i j hn a ha h := by
    have hle := (i.isp.mul_le.mp h).resolve_right ha
    exact hn (Pr.ext (j.max.eq_of_le i.isp.ne_top hle).symm)
  dirty i a h := h Ideal.mul_le_left
  gen p hp step := by
    have wf : WellFounded (fun a b : II K => a.val > b.val) :=
      InvImage.wf _ wellFounded_gt
    intro a
    induction a using wf.induction with
    | h a ih =>
      by_cases ha : a.val = ⊤
      · exact (show a = 1 from Subtype.ext (ha.trans Ideal.one_eq_top.symm)) ▸ hp
      obtain ⟨P,hP,h⟩ := Ideal.exists_le_maximal _ ha
      obtain ⟨i,rfl⟩ := Pr.of_max P hP
      obtain ⟨b,hb⟩ := Ideal.dvd_iff_le.mpr h
      have ha0 := mem_nonZeroDivisors_iff_ne_zero.mp a.property
      rw [hb] at ha0
      let j : II K := ⟨b,mem_nonZeroDivisors_of_ne_zero (right_ne_zero_of_mul ha0)⟩
      obtain rfl : a = i.atom * j := Subtype.ext hb
      apply step _ _ (ih _ ?_)
      refine lt_of_le_of_ne Ideal.mul_le_right ?_
      intro he
      have h1 : i.atom * j = 1 * j := by rw [one_mul]; exact Subtype.ext he
      exact hP.ne_top ((congrArg Subtype.val (mul_right_cancel h1)).trans Ideal.one_eq_top)

end Conjectures.Bsd.SpineP677.Zeta
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
RankCircuits/Analytic/Zeta/{Euler,Formula}, adapted using ClosureErZetaXiFormulaTheory. -/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta

namespace Conjectures.Bsd.SpineP677.Zeta

open DirSeries PNT NumberField Real
open scoped ENNReal

variable (K : Type*) [Field K]

def coeff (q : PP) : ℝ :=
  if ffac K q.p ∣ q.k then ffac K q.p * (gfac K q.p : ℝ) else 0

def von (q : PP) := coeff K q * logp q.p
def lc (q : PP) := coeff K q / q.k

def logits := total (fun q ↦ (lc K q : ℂ))
def pitch := total (fun q ↦ (von K q : ℂ))

lemma coeff_nonneg (q : PP) : 0 ≤ coeff K q := by unfold coeff; split <;> positivity
lemma von_nonneg (q : PP) : 0 ≤ von K q := mul_nonneg (coeff_nonneg K q) (logp_pos _).le
lemma lc_nonneg (q : PP) : 0 ≤ lc K q := div_nonneg (coeff_nonneg K q) (by positivity)

local instance : IsGalois ℚ ℚ := ratGal

lemma coeff_rat (q : PP) : coeff ℚ q = 1 := by simp [coeff, ffac_rat, gfac_rat]

lemma diff_lc :
    DirSeries.diff (fun q ↦ (lc K q : ℂ)) = fun q ↦ (von K q : ℂ) := by
  funext q
  rw [DirSeries.diff, ← Complex.ofReal_mul]
  congr 1
  unfold von lc PP.y
  rw [← mul_assoc, div_mul_cancel₀ _ (by exact_mod_cast q.k_pos.ne')]

variable [NumberField K] [IsGalois ℚ K] {σ : ℝ}

lemma coeff_le (q : PP) : coeff K q ≤ d K := by
  unfold coeff
  split
  · unfold d
    rw [← factor_count K q.p]
    exact_mod_cast Nat.le_mul_of_pos_left _ (efac_pos K q.p)
  exact (d_pos K).le

lemma abs_lc (hs : 1 < σ) : Abs (fun q ↦ (lc K q : ℂ)) σ :=
  abs_of_bound hs _ (d_pos K).le fun q ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (lc_nonneg K q)]
    exact (div_le_self (coeff_nonneg K q) (by exact_mod_cast q.k_pos : (1:ℝ) ≤ q.k)).trans
      (coeff_le K q)

lemma abs_von (hs : 1 < σ) : Abs (fun q ↦ (von K q : ℂ)) σ := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [← diff_lc]
  exact (abs_lc K hτ).diff hτ'

lemma deriv_logits {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (logits K) (-pitch K s) s := by
  obtain ⟨τ,hτ,hτ'⟩ := exists_between hs
  rw [pitch, ← diff_lc]
  exact (abs_lc K hτ).hasDerivAt hτ'

lemma sum_real_logits (hs : 1 < σ) :
    HasSum (fun q ↦ lc K q * exp (-σ * q.y)) (logits K σ).re ∧
      ((logits K σ).re : ℂ) = logits K σ := by
  have hσ : 1 < (σ : ℂ).re := hs
  have h : HasSum (fun q ↦ ((lc K q * exp (-σ * q.y) : ℝ) : ℂ)) (logits K σ) := by
    push_cast
    exact (abs_lc K hσ).hasSum
  have hr := Complex.hasSum_re h
  simp only [Complex.ofReal_re] at hr
  exact ⟨hr, (Complex.hasSum_ofReal.mpr hr).unique h⟩

lemma logits_anti {τ : ℝ} (hs : 1 < σ) (hle : σ ≤ τ) :
    (logits K τ).re ≤ (logits K σ).re := by
  refine hasSum_le (fun q ↦ ?_) (sum_real_logits K (hs.trans_le hle)).1 (sum_real_logits K hs).1
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [q.y_pos])) (lc_nonneg K q)

private def weight (σ : ℝ) (p : Nat.Primes) := exp (-σ * (ffac K p * logp p))

private lemma weight_lt (hs : 1 < σ) (p : Nat.Primes) : weight K σ p < 1 :=
  exp_lt_one_iff.mpr (by
    exact mul_neg_of_neg_of_pos (by linarith) (mul_pos
      (by exact_mod_cast ffac_pos K p) (logp_pos p)))

private lemma atom_logits (hs : 1 < σ) (p : Nat.Primes) :
    HasSum (fun n : ℕ+ ↦ lc K (p,n) * exp (-σ * PP.y (p,n)))
      (gfac K p * -log (1-weight K σ p)) := by
  have hf := ffac_pos K p
  let i (n : ℕ) : ℕ+ := ⟨ffac K p * (n+1), by positivity⟩
  have hi : Function.Injective i := by
    intro n m h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hf (congrArg Subtype.val h))
  simp only [lc, coeff, PP.y, PP.p, PP.k]
  apply (hi.hasSum_iff (fun x hx ↦ ?_)).mp
  · have hlt : |weight K σ p| < 1 := by
      rw [weight, abs_of_pos (exp_pos _)]
      exact weight_lt K hs p
    refine ((hasSum_pow_div_log_of_abs_lt_one hlt).mul_left _).congr_fun fun n ↦ ?_
    simp only [Function.comp_apply]
    simp [i, weight, ← exp_nat_mul]
    field_simp
  · rw [ite_eq_right, zero_div, zero_mul]
    rintro ⟨(_|n), h⟩
    · simp at h
    · exact hx ⟨n, Subtype.ext h.symm⟩

private lemma pr_logits (hs : 1 < σ) :
    HasSum (fun i : Pr K ↦ -log (1-weight K σ i.1)) (logits K σ).re := by
  have := finite_over K
  have h : HasSum (fun p ↦ ∑' _ : Over K p, -log (1-weight K σ p)) (logits K σ).re := by
    refine (sum_real_logits K hs).1.prod_fiberwise fun p ↦ ?_
    rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
    exact atom_logits K hs p
  have hsum : Summable (fun i : Pr K ↦ -log (1-weight K σ i.1)) := by
    refine (summable_sigma_of_nonneg (fun i ↦ ?_)).mpr
      ⟨fun _ ↦ summable_of_hasFiniteSupport (Set.toFinite _), h.summable⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (weight_lt K hs i.1).le)
      (sub_le_self _ (exp_pos _).le))
  rw [← h.tsum_eq, ← hsum.tsum_sigma]
  exact hsum.hasSum

local instance : CancelCommMonoid (II K) := iiCancel

lemma moment_form (hs : 1 < σ) :
    moment K σ = ENNReal.ofReal (infFactor K σ * exp (logits K σ).re) := by
  have hs' := lt_trans zero_lt_one hs
  rw [moment_mellin K hs', ENNReal.ofReal_mul (infFactor_pos K hs').le]
  have nz (i : II K) : (Ideal.absNorm i.val : ℝ) ≠ 0 := by
    rw [Ne, Nat.cast_eq_zero, Ideal.absNorm_eq_zero_iff]
    exact mem_nonZeroDivisors_iff_ne_zero.mp i.property
  let χ : II K →* ℝ≥0∞ := {
    toFun i := ep (-σ * log (Ideal.absNorm i.val))
    map_one' := by simp [ep]
    map_mul' i j := by
      rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, log_mul (nz i) (nz j), mul_add, ep_add]
  }
  congr 1
  apply ((factorization K).euler χ).unique
  have h := (pr_logits K hs).rexp
  unfold HasProd at *
  refine ((ENNReal.continuous_ofReal.tendsto _).comp h).congr' ?_
  filter_upwards with s
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hw : χ ((factorization K).g i) = ENNReal.ofReal (weight K σ i.1) := by
    change ep (-σ * log (Ideal.absNorm i.2.val)) = _
    rw [norm_over K, Nat.cast_pow, log_pow]
    rfl
  have hl := weight_lt K hs i.1
  have hp : 0 ≤ weight K σ i.1 := (exp_pos _).le
  have hg := hasSum_geometric_of_lt_one hp hl
  rw [exp_neg, exp_log (sub_pos.mpr hl), ← hg.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg hp _) hg.summable]
  simp_rw [hw, ENNReal.ofReal_pow hp]

end Conjectures.Bsd.SpineP677.Zeta

namespace Conjectures.Bsd.SpineP677.Zeta

open Complex Filter Set
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

lemma moments : FinMoments K := by
  intro s hs; rw [moment_form K hs]; exact ENNReal.ofReal_lt_top

lemma moment_pos {s : ℝ} (hs : 1 < s) : 0 < moment K s := by
  rw [moment_form K hs]
  exact ENNReal.ofReal_pos.mpr
    (mul_pos (infFactor_pos K (by linarith)) (Real.exp_pos _))

lemma moment_real {s : ℝ} (hs : 1 < s) :
    (moment K s).toReal = infFactor K s * Real.exp (logits K s).re := by
  rw [moment_form K hs, ENNReal.toReal_ofReal]
  exact mul_nonneg (infFactor_pos K (by linarith)).le (Real.exp_pos _).le

lemma pole_positive : 0 < pole K :=
  pole_pos K (moments K 2 (by norm_num)) (moment_pos K (by norm_num))

lemma xi_entire : Differentiable ℂ (xi K) := entire_xi K (moments K)

structure Jet (f : ℂ → ℂ) (v s : ℂ) : Prop where
  nz : f s ≠ 0
  hd : HasDerivAt f (f s * v) s

namespace Jet
variable {f g : ℂ → ℂ} {s a b : ℂ}

lemma mul (hf : Jet f a s) (hg : Jet g b s) : Jet (fun z ↦ f z * g z) (a+b) s :=
  ⟨mul_ne_zero hf.nz hg.nz, (hf.hd.mul hg.hd).congr_deriv (by ring)⟩

lemma const (c : ℂ) (hc : c ≠ 0) : Jet (fun _ ↦ c) 0 s :=
  ⟨hc, (hasDerivAt_const s c).congr_deriv (by simp)⟩

lemma pow (hf : Jet f a s) (n : ℕ) : Jet (fun z ↦ f z ^ n) (n * a) s := by
  induction n with
  | zero => simpa using const (s := s) _ one_ne_zero
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hf

lemma of_exp (hf : HasDerivAt f a s) : Jet (fun z ↦ exp (f z)) a s :=
  ⟨exp_ne_zero _, hf.cexp⟩

lemma of_deriv (hf : HasDerivAt f a s) (hne : f s ≠ 0) : Jet f (a / f s) s :=
  ⟨hne, hf.congr_deriv (by field_simp)⟩

lemma congr (hf : Jet f a s) (e : g =ᶠ[𝓝 s] f) : Jet g a s :=
  ⟨e.self_of_nhds.trans_ne hf.nz, by rw [e.self_of_nhds]; exact hf.hd.congr_of_eventuallyEq e⟩

lemma logDeriv_eq (hf : Jet f a s) : logDeriv f s = a := by
  rw [logDeriv_apply, hf.hd.deriv, div_eq_iff hf.nz, mul_comm]

end Jet

def regular (s : ℂ) :=
  s * (exp (C K * s) * (Gamma (s / k K) / 2)^copies K)

variable {s : ℂ}

lemma regular_jet (hs : 0 < s.re) :
    Jet (regular K) (1/s + (C K + d K / 2 * digamma (s/k K))) s := by
  have hsn : s ≠ 0 := fun e ↦ (by simp [e] at hs)
  have hsk : 0 < (s/(k K : ℂ)).re := by
    simp
    exact div_pos hs (k_pos K)
  refine (Jet.of_deriv (hasDerivAt_id' s) hsn).mul (Jet.mul ?_ ?_)
  · exact Jet.of_exp (((hasDerivAt_id' s).const_mul _).congr_deriv (mul_one _))
  have hd := differentiableAt_Gamma (s/k K) fun m e ↦ by
    rw [e, neg_re, natCast_re] at hsk
    linarith [(Nat.cast_nonneg (α := ℝ) m)]
  have hn := Gamma_ne_zero_of_re_pos hsk
  have h := hd.hasDerivAt.comp s ((hasDerivAt_id' s).div_const (k K : ℂ))
  have hk : (k K : ℂ) ≠ 0 := by exact_mod_cast (k_pos K).ne'
  have hc := congrArg ofReal (copies_eq K)
  push_cast at hc
  convert! (Jet.of_deriv (h.div_const 2) (div_ne_zero hn (by norm_num))).pow (copies K) using 1
  rw [digamma_def, logDeriv_apply, hc]
  simp only [Function.comp_apply]
  field_simp

def form (s : ℂ) :=
  regular K s * (s - 1) * exp (logits K s)

def formGrad (s : ℂ) :=
  1/s + (C K + d K / 2 * digamma (s/k K)) + 1/(s-1) - pitch K s

lemma form_jet (hs : 1 < s.re) :
    Jet (form K) (formGrad K s) s := by
  have hne : s ≠ 1 := fun e ↦ (by simp [e] at hs)
  exact ((regular_jet K (by linarith)).mul (Jet.of_deriv
    ((hasDerivAt_id' s).sub_const 1) (sub_ne_zero.mpr hne))).mul (Jet.of_exp (deriv_logits K hs))

lemma axis_freq (P : ℂ → Prop) (x : ℝ) (h : ∀ y : ℝ, x < y → P y) :
    ∃ᶠ s in 𝓝[≠] (x : ℂ), P s := by
  have ht : Tendsto ofReal (𝓝[>] x) (𝓝[≠] (x : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,
        (eventually_mem_nhdsWithin).mono (fun _ hy ↦ ofReal_injective.ne (ne_of_gt hy))⟩
  intro hn
  obtain ⟨y, hy, hny⟩ := ((eventually_mem_nhdsWithin).and (ht.eventually hn)).exists
  exact hny (h y hy)

lemma formula (hs : 1 < s.re) : xi K s = form K s := by
  have hd : DifferentiableOn ℂ (form K) {z | 1 < z.re} :=
    fun z hz ↦ (form_jet K hz).hd.differentiableAt.differentiableWithinAt
  have h2 : 1 < ((2 : ℝ) : ℂ).re := by norm_num
  refine ((xi_entire K).differentiableOn.analyticOnNhd
    (DirSeries.half_open 1)).eqOn_of_preconnected_of_frequently_eq
      (hd.analyticOnNhd (DirSeries.half_open 1)) (DirSeries.half_conn 1)
      (z₀ := ((2 : ℝ) : ℂ)) h2 (axis_freq _ 2 ?_) hs
  intro y hy
  have hy' : 1 < y := by linarith
  rw [xi_real K (moments K) hy', moment_real K hy', infFactor, form, regular]
  push_cast
  rw [(sum_real_logits K hy').2, ← Gamma_ofReal]
  push_cast
  ac_rfl

lemma xi_jet (hs : 1 < s.re) : Jet (xi K) (formGrad K s) s :=
  (form_jet K hs).congr (by
    filter_upwards [(DirSeries.half_open 1).mem_nhds hs] with z hz using formula K hz)

end Conjectures.Bsd.SpineP677.Zeta
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
RankCircuits/Analytic/Zeta/{Edge,Growth}, using ClosureErZetaZeroFreeTheory. -/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta

namespace Conjectures.Bsd.SpineP677.Zeta

open Complex Filter OAI.NumberTheory.RankCircuits.DirSeries
open scoped Topology

variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

private def raw (s : ℂ) := exp (logits K s)

private lemma log_sum (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun q ↦ lc K q * Real.exp (-s.re * q.y) * Real.cos (s.im * q.y))
      (logits K s).re :=
  (Complex.hasSum_re (abs_lc K hs).hasSum).congr_fun (fun q ↦ by
    simp [term, Complex.exp_re, mul_assoc])

private lemma three (x : ℝ) (hx : 0 < x) (z : ℂ) (hz : z.re = 1) :
    1 ≤ ‖raw K (1+x)‖ ^ 3 * ‖raw K (z+x)‖ ^ 4 * ‖raw K (2*z-1+x)‖ := by
  have hp : 1 < 1 + x := by linarith
  have hz' : (2*z-1).re = 1 := by norm_num [hz]
  have h := (((log_sum K (1+x) (by simpa)).mul_left 3).add
    ((log_sum K (z+x) (by simpa [hz])).mul_left 4)).add
    (log_sum K (2*z-1+x) (by rwa [add_re, hz', ofReal_re]))
  simp only [raw, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.one_le_exp_iff, Nat.cast_ofNat]
  refine hasSum_le ?_ hasSum_zero h
  intro q
  simp only [add_re, hz', hz, one_re, ofReal_re]
  simp
  rw [mul_assoc (2 : ℝ), Real.cos_two_mul]
  nlinarith [mul_nonneg (mul_nonneg (lc_nonneg K q) (Real.exp_pos ((-x + -1) * q.y)).le)
    (sq_nonneg (1 + Real.cos (z.im*q.y)))]

private def filled (s : ℂ) := xi K s / regular K s

private lemma filled_diff {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (filled K) s :=
  (xi_entire K s).div (regular_jet K hs).hd.differentiableAt (regular_jet K hs).nz

private lemma filled_val {s : ℂ} (hs : 1 < s.re) :
    filled K s = (s-1) * raw K s := by
  rw [filled, formula K hs, form, mul_assoc,
    mul_div_cancel_left₀ _ (regular_jet K (by linarith)).nz]
  rfl

lemma edge_nonzero {z : ℂ} (hz : z.re = 1) : xi K z ≠ 0 := by
  intro hz0
  let w := 2*z-1
  have hw : w.re = 1 := by norm_num [w,hz]
  have hn : z-1 ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e, xi_one] at hz0
    exact (pole_positive K).ne' (by exact_mod_cast hz0)
  have hn' : w-1 ≠ 0 := by
    rw [show w-1 = 2*(z-1) by unfold w; ring]
    exact mul_ne_zero (by norm_num) hn
  have ht : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht' : Tendsto ofReal (𝓝[>] 0) (𝓝 0) := by simpa using ht.ofReal
  have ht'' : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ofReal_ne_zero.mpr hx.ne'
  have ha (u : ℂ) : Tendsto (fun x : ℝ ↦ u+x) (𝓝[>] 0) (𝓝 u) :=
    by simpa using ht'.const_add u
  have slope := hasDerivAt_iff_tendsto_slope_zero.mp
    (filled_diff K (s := z) (by rw [hz]; norm_num)).hasDerivAt
  simp only [show filled K z = 0 by simp [filled,hz0], sub_zero, smul_eq_mul] at slope
  have left := (((ha z).sub_const 1).norm.pow 4).mul ((ha w).sub_const 1).norm
  have hb (u : ℂ) (hu : 0 < u.re) :=
    ((filled_diff K hu).continuousAt.tendsto.comp (ha u)).norm
  have right := ht.mul ((((hb 1 (by simp)).pow 3).mul ((slope.comp ht'').norm.pow 4)).mul
    (hb w (by rw [hw]; norm_num)))
  rw [zero_mul] at right
  have hp : 0 < ‖z-1‖ ^ 4 * ‖w-1‖ := by positivity
  refine hp.not_ge (le_of_tendsto_of_tendsto left right ?_)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  simp only [Function.comp_apply]
  have hv (u : ℂ) (hu : u.re = 1) :=
    filled_val K (s := u+x) (by simpa [hu])
  rw [hv z hz, hv w hw, hv 1 one_re, add_sub_cancel_left]
  simp only [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hx.le]
  exact (le_mul_of_one_le_right (by positivity) (three K x hx z hz)).trans
    (le_of_eq (by unfold w; field_simp))

lemma zeros_strip {z : ℂ} (hz : xi K z = 0) : z.re ∈ Set.Ioo (0 : ℝ) 1 := by
  have h {s : ℂ} (hs : xi K s = 0) : s.re < 1 := by
    by_contra! hn
    rcases hn.eq_or_lt with he | hl
    · exact edge_nonzero K he.symm hs
    · exact (xi_jet K hl).nz hs
  have h' := h ((xi_symm K z).trans hz)
  rw [sub_re, one_re] at h'
  exact ⟨by linarith, h hz⟩

lemma core_bound (s : ℂ) {x : ℝ} (hx : 1 < x) (hs : s.re ≤ x) (hs' : 1-s.re ≤ x) :
    ‖xi K s - pole K‖ ≤ ‖s‖ * ‖s-1‖ * ((moment K x).toReal + (moment K x).toReal) := by
  rw [xi, add_sub_cancel_left, norm_mul, norm_mul]
  gcongr
  exact (norm_add_le ..).trans (add_le_add (ray_bound K hs (moments K x hx))
    (ray_bound K (by simpa using hs') (moments K x hx)))

local instance : IsGalois ℚ ℚ := ratGal

lemma d_rat : d ℚ = 1 := by simp [d]

lemma rdLog_rat : rdLog ℚ = 0 := by simp [rdLog]

private lemma ratio :
    Real.pi * (moment ℚ 4).toReal ≤ (moment ℚ 2).toReal := by
  have := ratGal
  rw [moment_real ℚ (s := 4) (by norm_num), moment_real ℚ (s := 2) (by norm_num),
    ← mul_assoc]
  apply mul_le_mul _ (Real.exp_le_exp.mpr (logits_anti ℚ (by norm_num) (by norm_num)))
    (Real.exp_pos _).le (infFactor_pos ℚ (by norm_num)).le
  have he : Real.pi * Real.exp (C ℚ * 4) = Real.exp (C ℚ * 2) := by
    nth_rw 1 [← Real.exp_log Real.pi_pos]
    rw [← Real.exp_add]
    congr 1
    simp [C, d_rat, k_rat, rdLog_rat]
    ring
  rw [infFactor, infFactor, ← mul_assoc, he]
  norm_num [k_rat, Real.Gamma_two]

lemma no_real_zero (s : ℝ) : xi ℚ s ≠ 0 := by
  have := ratGal
  intro h
  obtain ⟨hs : 0 < s, hs' : s < 1⟩ := zeros_strip ℚ h
  have hx : (1 : ℝ) < 4 := by norm_num
  have h₁ := core_bound ℚ s hx (by rw [ofReal_re]; linarith) (by rw [ofReal_re]; linarith)
  rw [h, zero_sub, norm_neg, ← ofReal_one, ← ofReal_sub] at h₁
  simp only [norm_real, Real.norm_eq_abs] at h₁
  have h₂ := core_bound ℚ ((2 : ℝ) : ℂ) hx (by norm_num) (by norm_num)
  rw [xi_real ℚ (moments ℚ) (by norm_num), ← ofReal_one, ← ofReal_sub, ← ofReal_sub] at h₂
  simp only [norm_real, Real.norm_eq_abs] at h₂
  have : |s| * |s-1| ≤ 1 := by
    rw [abs_of_pos hs, abs_of_neg (by linarith)]
    nlinarith
  have hpos : 0 < (moment ℚ 4).toReal :=
    ENNReal.toReal_pos (moment_pos ℚ hx).ne' (moments ℚ 4 hx).ne
  replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right this (add_nonneg hpos.le hpos.le))
  norm_num at h₂
  nlinarith [ratio, Real.pi_gt_three, h₁, h₂, hpos, abs_le.mp h₂, abs_le.mp h₁]


end Conjectures.Bsd.SpineP677.Zeta

namespace Conjectures.Bsd.SpineP677.Zeta


open Real
variable (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K]

def bill (j : ℕ) : ℝ := (j+1 : ℝ) * 2^j

lemma le_bill (j : ℕ) : (2 : ℝ)^j ≤ bill j := by
  unfold bill
  exact le_mul_of_one_le_left (by positivity) (by simp)

lemma one_le_bill (j : ℕ) : 1 ≤ bill j :=
  (one_le_pow₀ (by norm_num)).trans (le_bill j)

private lemma fac (j : ℕ) :
    Gamma (((2 : ℝ)^(j+2)) + 1) ≤ exp (8 * bill j) := by
  let n := 2^(j+2)
  have hn : (n : ℝ) = 2^(j+2) := by simp [n]
  rw [← hn, Gamma_nat_eq_factorial]
  calc
    _ ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ exp (j+2) ^ n := by
      gcongr
      rw [hn, ← Nat.cast_ofNat (R := ℝ) (n := 2)]
      simpa [← exp_nat_mul] using
        pow_le_pow_left₀ (show (0:ℝ) ≤ 2 by norm_num)
          (show 2 ≤ exp 1 by linarith [Real.add_one_le_exp 1]) (j+2)
    _ ≤ _ := by
      rw [← exp_nat_mul, hn, exp_le_exp, pow_add, bill]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (show 0 ≤ (2:ℝ)^j by positivity)]

private lemma moment_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, ∃ x : ℝ, 4 * 2^j + 1 ≤ x ∧
      (moment K x).toReal ≤ exp (A * bill j) := by
  refine ⟨|C K| * 10 + copies K * 8 + |(logits K 2).re|, by positivity, fun j ↦ ?_⟩
  have hj : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
  let x := ((2 : ℝ)^(j+2) + 1) * k K
  have hlo : 4 * 2^j + 1 ≤ x := by
    unfold x
    rw [pow_add]
    rcases k_cases K with e|e <;> rw [e] <;> push_cast <;> linarith
  have hhi : x ≤ 10 * bill j := by
    unfold x
    rw [pow_add]
    rcases k_cases K with e|e <;> rw [e] <;> push_cast <;> linarith [le_bill j]
  refine ⟨x,hlo,?_⟩
  rw [moment_real K (by linarith), infFactor,
    show x / k K = 2^(j+2)+1 from mul_div_cancel_right₀ _ (k_pos K).ne']
  have hp : 0 < Gamma (((2 : ℝ)^(j+2)) + 1) := Gamma_pos_of_pos (by positivity)
  calc
    _ ≤ exp (|C K| * (10 * bill j)) * exp (8 * bill j)^copies K *
        exp (|(logits K 2).re| * bill j) := by
      have hx : 0 ≤ x := by linarith
      have h := logits_anti K (by norm_num) (show 2 ≤ x by linarith)
      norm_num at h
      have e : C K * x ≤ |C K| * (10 * bill j) :=
        mul_le_mul (le_abs_self _) hhi hx (abs_nonneg _)
      have g : (logits K (x : ℂ)).re ≤ |(logits K 2).re| * bill j :=
        h.trans ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_bill j)))
      have hΓ : Gamma ((2 : ℝ)^(j+2) + 1) / 2 ≤ exp (8 * bill j) :=
        (half_le_self hp.le).trans (fac j)
      exact mul_le_mul (mul_le_mul (exp_le_exp.mpr e) (pow_le_pow_left₀ (by positivity) hΓ _)
        (by positivity) (by positivity)) (exp_le_exp.mpr g) (by positivity) (by positivity)
    _ ≤ _ := by rw [← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp]; exact le_of_eq (by ring)

lemma growth : ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (s : ℂ), ‖s‖ ≤ 4 * 2^j →
    ‖xi K s‖ ≤ exp (C * bill j) := by
  obtain ⟨A,hA,h⟩ := moment_bound K
  have hp := pole_positive K
  refine ⟨A + 8 + (pole K + 2), by positivity, fun j s hs ↦ ?_⟩
  obtain ⟨x,hx,hm⟩ := h j
  have hj := one_le_bill j
  have hi := le_bill j
  have hs' : ‖s-1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s 1
  have hB := Real.add_one_le_exp (4*bill j)
  have he := core_bound K s (x := x) (by linarith [show 0 < (2 : ℝ)^j by positivity])
    (by linarith [Complex.re_le_norm s]) (by linarith [(abs_le.mp (Complex.abs_re_le_norm s)).1])
  have he' : ‖xi K s - pole K‖ ≤ 2 * exp ((A+8)*bill j) := by
    calc
      _ ≤ exp (4*bill j) * exp (4*bill j) * (exp (A*bill j) + exp (A*bill j)) :=
        he.trans (by gcongr <;> linarith)
      _ = _ := by rw [← two_mul, mul_left_comm _ 2, ← exp_add, ← exp_add]; ring_nf
  have h1 : 1 ≤ exp ((A+8)*bill j) := Real.one_le_exp_iff.mpr (by positivity)
  have h2 : pole K + 2 ≤ exp ((pole K + 2) * bill j) := by
    nlinarith [Real.add_one_le_exp ((pole K + 2) * bill j)]
  have ht := norm_add_le (xi K s - pole K) (pole K)
  rw [sub_add_cancel, Complex.norm_real, Real.norm_of_nonneg hp.le] at ht
  rw [add_mul, exp_add]
  refine ht.trans ((add_le_add he' le_rfl).trans ?_)
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_left h1 hp.le] :
    2 * exp ((A+8)*bill j) + pole K ≤ exp ((A+8)*bill j) * (pole K + 2))
    (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)

end Conjectures.Bsd.SpineP677.Zeta
end
end

section
/-
Adapted from OpenAI/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Based on the Goldbach community's Conjectures.Bsd.ClosureHwKernelFactsCofinite
(66e7a1e979fd713572eb880cc133fe8794dbdecc9e3fe1152643039d8f7598b3), retaining the smoothing, prime-square and finite-exclusion arguments.
Changes by wswaq: pass the effective log-prime bound explicitly through
all three estimates. Identify the finite prime sum with PNT.W directly.
The argument needs no hypothesis about Dirichlet L-functions.
-/

noncomputable section

namespace Conjectures.Bsd.SpineP677.EffectiveKernel

open Conjectures.Bsd.SeedTests.Window MeasureTheory Set Real

open Conjectures.Bsd.ErAnalyticCut

private lemma mem_patch (S : Set Nat.Primes) {d : ℝ} {q : PPIdx} :
    q ∈ patch S d ↔ q.1 ∈ S ∧ |d - shift q| ≤ 1 :=
  Set.Finite.mem_toFinset _

private lemma tent_eq_zero {x : ℝ} (h : width ≤ |x|) : tent x = 0 := by
  simp [tent, sub_nonpos.mpr h]

private lemma patch_mem_of_small (S : Set Nat.Primes) {d : ℝ} {q : PPIdx}
    (hp : q.1 ∈ S) (h : |d - shift q| < width) : q ∈ patch S d :=
  (mem_patch S).mpr ⟨hp, by linarith [width_lt_half]⟩

private lemma kernel_eq_sum (S : Set Nat.Primes) (f : PPIdx → ℝ) (d : ℝ) (s : Finset PPIdx)
    (hs : ∀ q ∈ s, q.1 ∈ S)
    (hs' : ∀ q : PPIdx, q.1 ∈ S → |d - shift q| < width → q ∈ s) :
    kernel S f d = ∑ q ∈ s, weight q * tent (d - shift q) * f q := by
  refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (hs' q ((mem_patch S).mp hm).1) hn))]
    simp
  · intro q hm hn
    rw [tent_eq_zero (not_lt.mp (mt (patch_mem_of_small S (hs q hm)) hn))]
    simp

private def primesLE (x : ℝ) : Finset Nat.Primes :=
  (finite_logp_le x).toFinset

private lemma mem_primesLE {x : ℝ} {p : Nat.Primes} :
    p ∈ primesLE x ↔ logp p ≤ x :=
  Set.Finite.mem_toFinset _

private lemma sum_primesLE_eq_W (x : ℝ) :
    ∑ p ∈ primesLE x, logp p = PNT.W x := by
  classical
  change _ = ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0
  rw [tsum_eq_sum (s := primesLE x)]
  · exact Finset.sum_congr rfl fun p hp => (if_pos (mem_primesLE.mp hp)).symm
  · intro p hp
    exact if_neg (fun h => hp (mem_primesLE.mpr h))

private def cut (S : Set Nat.Primes) (x : ℝ) : Finset PPIdx :=
  ((finite_shift_le x).subset
    (show {i : PPIdx | i.1 ∈ S ∧ shift i ≤ x} ⊆ _ from
      fun _ hi => hi.2)).toFinset

private lemma mem_cut (S : Set Nat.Primes) {x : ℝ} {i : PPIdx} :
    i ∈ cut S x ↔ i.1 ∈ S ∧ shift i ≤ x :=
  Set.Finite.mem_toFinset _

private lemma cut_sum (S : Set Nat.Primes) {x y : ℝ} (h : x ≤ y) (a : PPIdx → ℝ) :
    ∑ i ∈ cut S x, a i =
      ∑ i ∈ cut S y, if shift i ≤ x then a i else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_cut]
  exact ⟨fun ⟨hi, hl⟩ => ⟨⟨hi, hl.trans h⟩, hl⟩,
    fun ⟨⟨hi, _⟩, hl⟩ => ⟨hi, hl⟩⟩

private def mass (S : Set Nat.Primes) (x : ℝ) : ℝ :=
  ∑ i ∈ cut S x, weight i

private def raw (S : Set Nat.Primes) (x : ℝ) : ℝ :=
  ∑ i ∈ cut S x, logp i.1

private lemma cut_mono (S : Set Nat.Primes) {x y : ℝ} (h : x ≤ y) :
    cut S x ⊆ cut S y := by
  intro i hi
  rw [mem_cut] at *
  exact ⟨hi.1, hi.2.trans h⟩

private lemma mass_mono (S : Set Nat.Primes) : Monotone (mass S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (cut_mono S h) (fun i _ _ => (weight_pos i).le)

private lemma raw_mono (S : Set Nat.Primes) : Monotone (raw S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg
    (cut_mono S h) (fun i _ _ => (logp_pos i.1).le)

private lemma raw_all (x : ℝ) :
    raw univ x = PNT.W x + PNT.W (x / 2) := by
  classical
  let u := (primesLE x) ×ˢ ({false} : Finset Bool)
  let v := (primesLE (x / 2)) ×ˢ ({true} : Finset Bool)
  have e : cut univ x = u ∪ v := by
    ext ⟨p, b⟩
    cases b <;> simp [mem_cut, mem_primesLE, ppow, shift, u, v]
    exact (le_div_iff₀' (by norm_num)).symm
  have hd : Disjoint u v := Finset.disjoint_left.mpr fun i hi hj => by
    simp [u, v] at hi hj
    grind
  rw [raw, e, Finset.sum_union hd, ← sum_primesLE_eq_W x, ← sum_primesLE_eq_W (x / 2)]
  simp [u, v]

private lemma raw_gap (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    ∃ B, 0 ≤ B ∧ ∀ x, |raw univ x - raw S x| ≤ B := by
  classical
  refine ⟨∑ i ∈ hS.toFinset ×ˢ Finset.univ, logp (i : PPIdx).1,
    Finset.sum_nonneg (fun i _ => (logp_pos _).le), fun x => ?_⟩
  have hsub : cut S x ⊆ cut univ x := fun i hi => by
    rw [mem_cut] at *
    exact ⟨trivial, hi.2⟩
  unfold raw
  rw [← Finset.sum_sdiff_eq_sub hsub,
    abs_of_nonneg (Finset.sum_nonneg (fun i _ => (logp_pos _).le))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun i _ _ => (logp_pos _).le)
  intro i hi
  simp [mem_cut] at hi ⊢
  exact fun h => (hi.2 h).not_ge hi.1

private lemma raw_est (heff : PNT.Effective) (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ x →
      |raw S x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2 := by
  obtain ⟨A, hA, h⟩ := heff
  obtain ⟨B, hB, h'⟩ := raw_gap S hS
  refine ⟨2 * A + 1 + B, by linarith, fun x hx => ?_⟩
  have h1 := h' x
  rw [raw_all] at h1
  have h1' := abs_le.mp h1
  have hx' := abs_le.mp (h x hx)
  have hh' := abs_le.mp (h (x / 2) (by linarith))
  have he : |raw S x - exp x| ≤
      B + A * exp (x / 2) * (1 + x) ^ 2 +
        (exp (x / 2) + A * exp (x / 2 / 2) * (1 + x / 2) ^ 2) := by
    apply abs_le.mpr
    constructor <;> linarith [h1'.1, h1'.2, hx'.1, hx'.2, hh'.1, hh'.2, (exp_pos (x / 2)).le]
  have he' : exp (x / 2 / 2) ≤ exp (x / 2) :=
    exp_le_exp.mpr (by linarith)
  have hs' : (1 + x / 2) ^ 2 ≤ (1 + x) ^ 2 := by
    nlinarith [sq_nonneg x]
  have h2 : A * exp (x / 2 / 2) * (1 + x / 2) ^ 2 ≤ A * exp (x / 2) * (1 + x) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left he' hA.le) hs'
      (sq_nonneg _) (mul_nonneg hA.le (exp_pos _).le)
  have hex : 1 ≤ exp (x / 2) := one_le_exp (by linarith)
  have hsq : 1 ≤ (1 + x) ^ 2 := by nlinarith [sq_nonneg x]
  have hB' := le_mul_of_one_le_right hB
    (one_le_mul_of_one_le_of_one_le hex hsq)
  have hE' := le_mul_of_one_le_right (exp_pos (x / 2)).le hsq
  exact he.trans (by nlinarith only [h2, hB', hE'])

private lemma int_weight (i : PPIdx) (x : ℝ)
    (hi : shift i ≤ x) :
    (∫ t in Ioc 0 x,
      (if shift i ≤ t then logp i.1 else 0) * (exp (-t / 2) / 2)) =
      weight i - logp i.1 * exp (-x / 2) := by
  have he (t : ℝ) :
      (if shift i ≤ t then logp i.1 else 0) * (exp (-t / 2) / 2) =
      (Ici (shift i)).indicator
        (fun t => logp i.1 * (exp (-t / 2) / 2)) t := by
    simp [indicator, ite_mul]
  have hlo := width_pos.trans (width_lt_shift i)
  have hi' : Ioc 0 x ∩ Ici (shift i) = Icc (shift i) x := by
    ext t
    exact ⟨fun h => ⟨h.2, h.1.2⟩,
      fun h => ⟨⟨hlo.trans_le h.1, h.2⟩, h.1⟩⟩
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ici, hi',
    integral_Icc_eq_integral_Ioc, integral_const_mul,
    ← intervalIntegral.integral_of_le hi]
  have hd (t : ℝ) :
      HasDerivAt (fun y => -exp (-y / 2)) (exp (-t / 2) / 2) t :=
    ((hasDerivAt_id' t).neg.div_const 2).exp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold weight
  ring

private lemma mass_int (S : Set Nat.Primes) (x : ℝ) :
    (∫ t in Ioc 0 x, raw S t * (exp (-t / 2) / 2)) =
      mass S x - raw S x * exp (-x / 2) := by
  unfold raw mass
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have he : ∀ t ∈ Ioc 0 x,
      (∑ i ∈ cut S t, logp i.1) * (exp (-t / 2) / 2) =
      ∑ i ∈ cut S x,
        (if shift i ≤ t then logp i.1 else 0) * (exp (-t / 2) / 2) := by
    intro t ht
    rw [cut_sum S ht.2, Finset.sum_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_finsetSum]
  · exact Finset.sum_congr rfl
      (fun i hi => int_weight i x ((mem_cut S).mp hi).2)
  · intro i _
    have hmono :
        Monotone (fun t => if shift i ≤ t then logp i.1 else 0) := by
      intro t u h
      dsimp
      split_ifs <;> linarith [logp_pos i.1]
    exact (hmono.intervalIntegrable.mul_continuousOn
      (g := fun t => exp (-t / 2) / 2) (by fun_prop)).1

private lemma mass_est (heff : PNT.Effective) (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    ∃ C, 0 < C ∧ ∀ x,
      |mass S x - 2 * exp (x / 2)| ≤ C * (1 + max x 0) ^ 3 := by
  obtain ⟨A, hA, h⟩ := raw_est heff S hS
  refine ⟨A + 2, by linarith, fun x => ?_⟩
  rcases le_total x 0 with hx | hx
  · have hc : cut S x = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => (width_pos.trans (width_lt_shift i)).not_ge
        (((mem_cut S).mp hi).2.trans hx))
    rw [mass, hc, Finset.sum_empty, max_eq_right hx]
    simp only [add_zero, one_pow, mul_one, zero_sub, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 * exp (x / 2))]
    linarith [exp_le_one_iff.mpr (show x / 2 ≤ 0 by linarith)]
  rw [max_eq_left hx]
  have hrt (t : ℝ) (ht : 0 ≤ t) :
      |raw S t * exp (-t / 2) - exp (t / 2)| ≤ A * (1 + t) ^ 2 := by
    have hmul : exp t * exp (-t / 2) = exp (t / 2) := by
      rw [← exp_add]
      congr 1
      ring
    have hcan : exp (t / 2) * exp (-t / 2) = 1 := by
      rw [← exp_add, show t / 2 + -t / 2 = 0 by ring, exp_zero]
    calc
      _ = |raw S t - exp t| * exp (-t / 2) := by
        rw [← hmul, ← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
      _ ≤ A * exp (t / 2) * (1 + t) ^ 2 * exp (-t / 2) :=
        mul_le_mul_of_nonneg_right (h t ht) (exp_pos _).le
      _ = _ := by
        rw [show A * exp (t / 2) * (1 + t) ^ 2 * exp (-t / 2) =
          A * (1 + t) ^ 2 * (exp (t / 2) * exp (-t / 2)) by ring, hcan, mul_one]
  have hd (t : ℝ) :
      HasDerivAt (fun t => exp (t / 2)) (exp (t / 2) / 2) t :=
    ((hasDerivAt_id' t).div_const 2).exp.congr_deriv (by ring)
  have hc : Continuous (fun t => exp (t / 2) / 2) := by fun_prop
  have hn (t : ℝ) (ht : t ∈ Ioc 0 x) :
      ‖raw S t * (exp (-t / 2) / 2) - exp (t / 2) / 2‖ ≤ A * (1 + x) ^ 2 := by
    have hle : A * (1 + t) ^ 2 ≤ A * (1 + x) ^ 2 := by
      have := ht.1
      gcongr
      exact ht.2
    rw [Real.norm_eq_abs,
      show raw S t * (exp (-t / 2) / 2) - exp (t / 2) / 2 =
        (raw S t * exp (-t / 2) - exp (t / 2)) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hp' : 0 ≤ A * (1 + t) ^ 2 := by positivity
    linarith [hrt t ht.1.le, hle]
  have hi := norm_setIntegral_le_of_norm_le_const
    (μ := volume) measure_Ioc_lt_top hn
  rw [integral_sub
      (((raw_mono S).intervalIntegrable.mul_continuousOn
        (by fun_prop)).1)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    mass_int, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hc.intervalIntegrable 0 x),
    zero_div, exp_zero, Real.norm_eq_abs,
    volume_real_Ioc_of_le hx, sub_zero] at hi
  have hi' := abs_le.mp hi
  have hx' := abs_le.mp (hrt x hx)
  have h3 : 1 ≤ (1 + x) ^ 3 :=
    one_le_pow₀ (show 1 ≤ 1 + x by linarith)
  have hfin :
      A * (1 + x) ^ 2 * x + A * (1 + x) ^ 2 + 1 ≤ (A + 2) * (1 + x) ^ 3 := by
    calc
      _ = A * (1 + x) ^ 3 + 1 := by ring
      _ ≤ _ := by nlinarith only [h3]
  exact abs_le.mpr
    ⟨by linarith [hi'.1, hi'.2, hx'.1, hx'.2, hfin],
      by linarith [hi'.1, hi'.2, hx'.1, hx'.2, hfin]⟩

private def massSlice (x y c u : ℝ) : ℝ :=
  if x + u - width < y ∧ y ≤ x + u then c else 0

private lemma massSlice_eq (x y c : ℝ) :
    massSlice x y c = (Ico (y - x) (y - x + width)).indicator (fun _ => c) := by
  funext u
  have he : (x + u - width < y ∧ y ≤ x + u) ↔ u ∈ Ico (y - x) (y - x + width) := by
    change (x + u - width < y ∧ y ≤ x + u) ↔ (y - x ≤ u ∧ u < y - x + width)
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
  simp only [massSlice, indicator, he]

private lemma massSlice_integrable (x y c : ℝ) :
    IntegrableOn (massSlice x y c) (Ico 0 width) := by
  rw [massSlice_eq]
  exact (integrable_const (μ := volume.restrict (Ico (0 : ℝ) width)) c).indicator
    measurableSet_Ico

private lemma massSlice_integral (x y c : ℝ) :
    (∫ u in Ico 0 width, massSlice x y c u) = tent (x - y) • c := by
  rw [massSlice_eq, setIntegral_indicator measurableSet_Ico, Ico_inter_Ico,
    setIntegral_const, Real.volume_real_Ico]
  congr 1
  change max (min width (y - x + width) - max 0 (y - x)) 0 = max (width - |x - y|) 0
  rcases le_total x y with h | h
  · rw [min_eq_left (show width ≤ y - x + width by linarith),
      max_eq_right (sub_nonneg.mpr h), abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1; ring
  · rw [min_eq_right (show y - x + width ≤ width by linarith),
      max_eq_left (sub_nonpos.mpr h), abs_of_nonneg (sub_nonneg.mpr h)]
    congr 1; ring

private lemma ker_mass (S : Set Nat.Primes) (x : ℝ) :
    Conjectures.Bsd.SeedTests.Window.kernel S (fun _ => 1) x =
      ∫ u in Set.Ico 0 Conjectures.Bsd.SeedTests.Window.width,
        mass S (x + u) - mass S (x + u - Conjectures.Bsd.SeedTests.Window.width) := by
  rw [kernel_eq_sum S (fun _ => 1) x (cut S (x + width))
    (fun i hi => ((mem_cut S).mp hi).1)
    (fun i hi he => (mem_cut S).mpr ⟨hi, by linarith [(abs_lt.mp he).1]⟩)]
  have h (u : ℝ) (hu : u ∈ Ico 0 width) : mass S (x + u) - mass S (x + u - width) =
      ∑ i ∈ cut S (x + width), massSlice x (shift i) (weight i) u := by
    unfold mass
    rw [cut_sum S (show x + u ≤ x + width by linarith [hu.2]),
      cut_sum S (show x + u - width ≤ x + width by linarith [hu.2, width_pos]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : shift i ≤ x + u
    · by_cases hb : shift i ≤ x + u - width
      · simp [massSlice, ha, hb, not_lt_of_ge hb]
      · have hc : x + u - width < shift i := lt_of_not_ge hb
        simp [massSlice, ha, hb, hc]
    · have hb : ¬ shift i ≤ x + u - width :=
        fun hj => ha (hj.trans (by linarith [width_pos]))
      simp [massSlice, ha, hb]
  rw [setIntegral_congr_fun measurableSet_Ico h,
    integral_finsetSum _ (fun i _ => massSlice_integrable _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [massSlice_integral, smul_eq_mul]
  ring

private def massBox (a : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..width, Real.exp (a * x)

private def massMomentR (a : ℝ) : ℝ := massBox a * massBox (-a)

private lemma massTentMoment_eq : tentMoment = massMomentR (1 / 2) := by
  simp [tentMoment, massMomentR, massBox, intervalIntegral.integral_of_le width_pos.le,
    div_eq_mul_inv, mul_comm]

private lemma pole_int (x : ℝ) :
    (∫ u in Ico 0 width, 2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2)) =
      tentMoment * exp (x / 2) := by
  have hd (u : ℝ) : HasDerivAt (fun t => -2 * exp (-(1 / 2) * t))
      (exp (-(1 / 2) * u)) u :=
    (((hasDerivAt_id' u).const_mul (-(1 / 2) : ℝ)).exp.const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hb : massBox (-(1 / 2)) = 2 - 2 * exp (-(1 / 2) * width) := by
    rw [massBox, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, exp_zero]
    ring
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le,
    massTentMoment_eq, massMomentR, hb, massBox, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show (x + u - width) / 2 = (x + u) / 2 + -(1 / 2) * width by ring,
    show (x + u) / 2 = x / 2 + (1 / 2) * u by ring, exp_add, exp_add, exp_add]
  ring

theorem z_poly (heff : PNT.Effective) (S : Set Nat.Primes) (hS : Sᶜ.Finite) :
    Conjectures.Bsd.SeedTests.Window.polyBound (Conjectures.Bsd.SeedTests.Window.Z S) := by
  obtain ⟨A, hA, h⟩ := mass_est heff S hS
  refine ⟨16 * A + |tentMoment|, 3, by positivity, fun x hx => ?_⟩
  have ht (t : ℝ) (hle : t ≤ x + width) : |mass S t - 2 * exp (t / 2)| ≤ 8 * A * (1 + x) ^ 3 := by
    have hmax : max t 0 ≤ x + width := max_le hle (by linarith [width_pos])
    have hbase : 1 + max t 0 ≤ 2 * (1 + x) := by linarith [width_lt_half]
    have hb0 : 0 ≤ 1 + max t 0 := by linarith [le_max_right t 0]
    calc
      _ ≤ A * (1 + max t 0) ^ 3 := h t
      _ ≤ A * (2 * (1 + x)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbase 3) hA.le
      _ = _ := by ring
  have hb (u : ℝ) (hu : u ∈ Ico 0 width) :
      ‖mass S (x + u) - mass S (x + u - width) -
        (2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2))‖ ≤ 16 * A * (1 + x) ^ 3 := by
    rw [Real.norm_eq_abs,
      show mass S (x + u) - mass S (x + u - width) -
          (2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2)) =
        (mass S (x + u) - 2 * exp ((x + u) / 2)) -
          (mass S (x + u - width) - 2 * exp ((x + u - width) / 2)) by ring]
    refine (abs_sub _ _).trans ?_
    calc
      _ ≤ 8 * A * (1 + x) ^ 3 + 8 * A * (1 + x) ^ 3 := add_le_add
        (ht (x + u) (by linarith [hu.2]))
        (ht (x + u - width) (by linarith [hu.2, width_pos]))
      _ = _ := by ring
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ico_lt_top hb
  have hm : Monotone (fun u => mass S (x + u)) := fun a b h => mass_mono S (by linarith)
  have hm' : Monotone (fun u => mass S (x + u - width)) := fun a b h => mass_mono S (by linarith)
  have hi₁ : IntegrableOn (fun u => mass S (x + u) - mass S (x + u - width)) (Ico 0 width) :=
    ((hm.intervalIntegrable (a := -1) (b := width)).sub hm'.intervalIntegrable).1.mono_set
      (fun u hu => ⟨by linarith [hu.1], hu.2.le⟩)
  have hi₂ : IntegrableOn (fun u => 2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2)) (Ico 0 width) :=
    (by fun_prop : Continuous (fun u => 2 * exp ((x + u) / 2) - 2 * exp ((x + u - width) / 2))).integrableOn_Icc.mono_set
      Ico_subset_Icc_self
  rw [integral_sub hi₁ hi₂, ← ker_mass, pole_int, Real.norm_eq_abs,
    volume_real_Ico_of_le width_pos.le, sub_zero] at hi
  have hmain : |kernel S (fun _ => 1) x - tentMoment * exp (x / 2)| ≤ 16 * A * (1 + x) ^ 3 :=
    hi.trans (mul_le_of_le_one_right (by positivity) (by linarith [width_lt_half]))
  rw [Z, mul_add, ← sub_sub, add_mul]
  refine (abs_sub _ _).trans (add_le_add hmain ?_)
  rw [abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by linarith)).trans
    (one_le_pow₀ (by linarith))) (abs_nonneg _)

end Conjectures.Bsd.SpineP677.EffectiveKernel
end
end
