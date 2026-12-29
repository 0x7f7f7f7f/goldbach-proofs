import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B001
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.NumberTheory.RankCircuits.Analytic.RMS
section
namespace OAI.NumberTheory.RankCircuits

variable {I J E : Type*} [Fintype I] [Fintype J] [SeminormedAddCommGroup E]

structure RMS (x : I → E) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound : ∑ i, ‖x i‖ ^ 2 ≤ (Fintype.card I : ℝ) * r ^ 2

namespace RMS

open WithLp Real

variable {x y : I → E} {r s : ℝ}

lemma mono (h : RMS x r) (hrs : r ≤ s) : RMS x s :=
  ⟨h.nonneg.trans hrs, h.bound.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.nonneg hrs _) (by positivity))⟩

lemma of_forall (hr : 0 ≤ r) (h : ∀ i, ‖x i‖ ≤ r) : RMS x r :=
  ⟨hr, (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans
    (by simp)⟩

lemma iff_norm (hr : 0 ≤ r) :
    RMS x r ↔ ‖toLp 2 x‖ ≤ √(Fintype.card I) * r := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), PiLp.norm_sq_eq_of_L2, mul_pow,
    Real.sq_sqrt (by positivity)]
  exact ⟨fun h ↦ h.bound, fun h ↦ ⟨hr, h⟩⟩

lemma pointwise (h : RMS x r) (i) : ‖x i‖ ≤ √(Fintype.card I) * r :=
  (PiLp.norm_apply_le (toLp 2 x) i).trans ((iff_norm h.nonneg).mp h)

lemma add (hx : RMS x r) (hy : RMS y s) : RMS (fun i ↦ x i + y i) (r+s) := by
  change RMS (x+y) _
  rw [iff_norm (add_nonneg hx.nonneg hy.nonneg), toLp_add, mul_add]
  exact (norm_add_le ..).trans (add_le_add ((iff_norm hx.nonneg).mp hx) ((iff_norm hy.nonneg).mp hy))

lemma neg (h : RMS x r) : RMS (fun i ↦ -x i) r :=
  ⟨h.nonneg, by simpa using h.bound⟩

lemma of_sub (hx : RMS x r) (hy : RMS (fun i ↦ y i - x i) s) :
    RMS y (r+s) := by simpa using hx.add hy

lemma close (hx : RMS x r) (hs : 0 ≤ s) (hy : ∀ i, ‖y i - x i‖ ≤ s) : RMS y (r+s) :=
  hx.of_sub (of_forall hs hy)

lemma equiv (h : RMS x r) (e : J ≃ I) : RMS (fun j ↦ x (e j)) r :=
  ⟨h.nonneg, by rw [Fintype.card_congr e, e.sum_comp (fun i ↦ ‖x i‖^2)]; exact h.bound⟩

lemma of_le_mul {F : Type*} [SeminormedAddCommGroup F] {z : I → F}
    (hx : RMS x r) (hs : 0 ≤ s) (h : ∀ i, ‖z i‖ ≤ s * ‖x i‖) : RMS z (s*r) := by
  refine ⟨mul_nonneg hs hx.nonneg,
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_⟩
  simp only [mul_pow, ← Finset.mul_sum]
  rw [mul_left_comm (Fintype.card I : ℝ)]
  exact mul_le_mul_of_nonneg_left hx.bound (sq_nonneg _)

lemma prod {z : I × J → E} (hr : 0 ≤ r) (h : ∀ i, RMS (fun j ↦ z (i, j)) r) : RMS z r := by
  refine ⟨hr, ?_⟩
  rw [Fintype.sum_prod_type]
  exact (Finset.sum_le_sum fun i _ ↦ (h i).bound).trans (by simp [mul_assoc])

end RMS

end OAI.NumberTheory.RankCircuits
end

-- OAI.NumberTheory.RankCircuits.Analytic.Shuffle
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open MeasureTheory Set

variable {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]

lemma vol_uncurry (s : Set (I × J → ℝ)) :
    volume ((fun (x : I → J → ℝ) ij ↦ x ij.1 ij.2) ⁻¹' s) = volume s := by
  let f := (MeasurableEquiv.curry I J ℝ).symm
  have h : MeasurePreserving f := by
    refine ⟨f.measurable, Eq.symm (Measure.pi_eq ?_)⟩
    intro u hu
    have heq : f ⁻¹' univ.pi u = univ.pi (fun i ↦ univ.pi fun j ↦ u (i,j)) := by
      ext
      simp only [mem_preimage, mem_univ_pi, Prod.forall]
      rfl
    rw [Measure.map_apply f.measurable (MeasurableSet.univ_pi hu), heq, Fintype.prod_prod_type]
    simp only [volume_pi, Measure.pi_pi]
  exact h.measure_preimage_emb f.measurableEmbedding s

lemma vol_curry (e : I × J ≃ L) (s : Set (I → J → ℝ)) :
    volume ((fun (x : L → ℝ) i j ↦ x (e (i,j))) ⁻¹' s) = volume s := by
  have he := volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id _)
  let t : Set (I × J → ℝ) := (fun x i j ↦ x (i,j)) ⁻¹' s
  exact (he.measure_preimage_emb (MeasurableEquiv.measurableEmbedding _) t).trans
    (vol_uncurry t).symm

lemma vol_flip (s : Set (I → J → ℝ)) :
    volume ((fun (x : J → I → ℝ) i j ↦ x j i) ⁻¹' s) = volume s := by
  refine Eq.trans ?_ (vol_curry (Equiv.prodComm I J) s)
  exact vol_uncurry ((fun (x : J × I → ℝ) i j ↦ x (j,i)) ⁻¹' s)

end OAI.NumberTheory.RankCircuits.HR
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Tiling

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Bessel

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.FreeEuler
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.FreeEuler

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

end OAI.NumberTheory.RankCircuits.FreeEuler
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Split
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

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

local instance cabLaunchInst0342x1 : (fun {t : Sort _} (_ : t) => t) (@ratGal) := @ratGal

private lemma fac_rat : efac ℚ p = 1 ∧ ffac ℚ p = 1 ∧ gfac ℚ p = 1 := by
  simpa using factor_count ℚ p

lemma efac_rat : efac ℚ p = 1 := (fac_rat p).1
lemma ffac_rat : ffac ℚ p = 1 := (fac_rat p).2.1
lemma gfac_rat : gfac ℚ p = 1 := (fac_rat p).2.2

end OAI.NumberTheory.RankCircuits.Zeta
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Payload.Places
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

abbrev Row := InfinitePlace

def row (σ : Arch K) : Row K := InfinitePlace.mk σ

lemma row_star (σ : Arch K) : row (star σ) = row σ :=
  InfinitePlace.mk_conjugate_eq _

variable [NumberField K]

def dim (K : Type) [Field K] [NumberField K] : ℝ := finrank ℚ K

lemma dim_ge : 1 ≤ dim K := by
  unfold dim
  exact_mod_cast (finrank_pos (R := ℚ) (M := K))

lemma arch_count : (Fintype.card (Arch K) : ℝ) = dim K := by
  rw [dim, Embeddings.card]

lemma row_count : (Fintype.card (Row K) : ℝ) ≤ dim K := by
  rw [← arch_count]
  exact_mod_cast Fintype.card_le_of_injective _ (InfinitePlace.embedding_injective K)

open scoped Classical in
lemma row_filter [IsTotallyComplex K] (v : Row K) :
    (Finset.univ.filter (fun σ => row σ = v)).card = 2 :=
  (InfinitePlace.card_filter_mk_eq v).trans
    (InfinitePlace.mult_isComplex ⟨_, IsTotallyComplex.isComplex v⟩)

lemma row_pair [IsTotallyComplex K] (v : Row K) :
    Nat.card {σ // row σ = v} = 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, row_filter]

lemma tiny_zero (x : 𝓞 K) (h : ∀ σ : Arch K, ‖σ x‖ < 1) : (x : K) = 0 := by
  by_contra hx
  obtain ⟨n, hn, he⟩ := Embeddings.pow_eq_one_of_norm_le_one K ℂ hx x.prop (fun σ => (h σ).le)
  obtain ⟨σ⟩ := (inferInstance : Nonempty (Arch K))
  have ht := pow_lt_one₀ (norm_nonneg _) (h σ) hn.ne'
  rw [← norm_pow, ← map_pow, he, map_one, norm_one] at ht
  exact lt_irrefl _ ht

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Zoom
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open NumberField Real

variable {K : Type} [Field K]

def Half (x : K) : Prop :=
  ∃ n : ℕ, ∃ y : 𝓞 K, (2:K)^n * x = y

inductive Zoom (K : Type) [Field K] where
  | wide
  | focus (σ : Arch K)

namespace Zoom

def integral (z : Zoom K) (x : K) : Prop :=
  match z with
  | wide => ∃ y : 𝓞 K, x = y
  | focus _ => Half x

def active (z : Zoom K) (τ : Arch K) : Prop :=
  match z with
  | wide => True
  | focus σ => τ = σ

structure Bound (z : Zoom K) (w : ℝ) (x : K) : Prop where
  integral : z.integral x
  norm (σ : Arch K) : z.active σ → ‖σ x‖ ≤ exp w

end Zoom

structure Digits (z : Zoom K) (H D w : ℝ) (s : Finset K) where
  I : Type
  [finite : Fintype I]
  bit : I → K → ℤ
  bits i x : bit i x = 0 ∨ bit i x = 1
  coeff : I → K
  integral i : z.integral (coeff i)
  repr x : x ∈ s → z.Bound w x → ∑ i, coeff i * bit i x = x
  cost : I → ℝ
  nonneg i : 0 ≤ cost i
  total : ∑ i, exp (-cost i) ≤ 1
  weighted σ : z.active σ → (∑ i, ‖σ (coeff i)‖ * exp (H * cost i)) ≤ exp (D + w)

instance cabLaunchInst0680x1 : (fun {t : Sort _} (_ : t) => t) (@Digits.finite) := @Digits.finite

def Digitizes (z : Zoom K) (H D : ℝ) : Prop :=
  ∀ w s, Nonempty (Digits z H D w s)

def DigitSupply : Prop :=
  ∀ H : ℝ, 1 ≤ H → ∃ D : ℝ, 1 ≤ D ∧
    ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K],
    (∀ σ : Arch K, Digitizes (.focus σ) H D) ∧
    (∃ D' : ℝ, 1 ≤ D' ∧ Digitizes (.wide (K := K)) H D')

end Encoder
end OAI.NumberTheory.RankCircuits.Sharp
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Box

-- OAI.NumberTheory.RankCircuits.Analytic.RMSVol
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

open Real MeasureTheory

variable {I : Type*} [Fintype I]

def gaussianVol := (1 + log (2*π))/2

private theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    log n.factorial ≤ n * (log n - 1) + log n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Real.log_mul (by positivity) (by positivity)]
    have h := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    field_simp at h
    linarith

private theorem log_factorial_lower {n : ℕ} (hn : 0 < n) :
    n * (log n - 1) ≤ log n.factorial := by
  have h := Real.log_le_log (by positivity)
    (Real.pow_div_factorial_le_exp (n : ℝ) (by positivity) n)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp] at h
  linarith

private theorem vol_even [Nonempty I] {n : ℕ} (hn : Fintype.card I = 2*n)
    {r : ℝ} (hr : 0 < r) :
    volume {x : I → ℝ | RMS x r} =
      ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol) +
        (n * (log n - 1) - log n.factorial))) := by
  have e : {x : I → ℝ | RMS x r} = WithLp.toLp 2 ⁻¹'
      Metric.closedBall (0 : EuclideanSpace ℝ I) (√(Fintype.card I)*r) := by
    ext
    simp [RMS.iff_norm hr.le]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ I) = 2*n := by simp [hn]
  have hn' : 0 < n := by have := Fintype.card_pos (α := I); omega
  rw [e, (PiLp.volume_preserving_toLp I).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even hd, hd, hn,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  apply Real.log_injOn_pos (by rw [Set.mem_Ioi]; positivity) (Set.mem_Ioi.mpr (exp_pos _))
  rw [Real.log_exp, Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) hr.ne', Real.log_sqrt (by positivity)]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), gaussianVol,
    Real.log_mul (by positivity) (by positivity)]
  ring

theorem rms_volume_lower [Nonempty I] {n : ℕ} (hn : Fintype.card I = 2*n)
    {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol) - (log n + 1))) ≤
      volume {x : I → ℝ | RMS x r} := by
  rw [vol_even hn hr]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have : 0 < n := by have := Fintype.card_pos (α := I); omega
  linarith [log_factorial_upper this]

theorem rms_volume_upper [Nonempty I] {r : ℝ} (hr : 0 < r) :
    volume {x : I → ℝ | RMS x r} ≤
      ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol))) := by
  suffices (volume {x : I → ℝ | RMS x r}) ^ 2 ≤
      (ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol)))) ^ 2 by
    exact (ENNReal.pow_right_strictMono (by decide : 2 ≠ 0)).le_iff_le.mp this
  calc
    _ = volume (Set.univ.pi fun _ : Fin 2 ↦ {x : I → ℝ | RMS x r}) := by
      simp [volume_pi, Measure.pi_pi]
    _ ≤ volume {x : Fin 2 × I → ℝ | RMS x r} := by
      rw [← vol_uncurry]
      exact measure_mono fun x hx ↦ RMS.prod hr.le (fun i ↦ hx i trivial)
    _ ≤ _ := by
      have hn : Fintype.card (Fin 2 × I) = 2 * Fintype.card I := by simp
      rw [vol_even hn hr, hn, ← ENNReal.ofReal_pow (by positivity), ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply exp_le_exp.mpr
      push_cast
      rw [mul_assoc]
      exact add_le_of_nonpos_right (sub_nonpos.mpr (log_factorial_lower Fintype.card_pos))

def spanN (g : ℝ) : ℕ := 2 * ⌈(exp g)^2 / 4⌉₊

lemma spanN_pos (g : ℝ) : 0 < spanN g := by unfold spanN; positivity

lemma sqrt_spanN_le {g : ℝ} (hg : 10 ≤ g) : √(spanN g) ≤ exp g := by
  rw [Real.sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  rw [spanN, Nat.cast_mul, Nat.cast_ofNat]
  nlinarith [Real.add_one_le_exp g, Nat.ceil_lt_add_one (by positivity : 0 ≤ (exp g)^2 / 4)]

private theorem spanN_vol {g r : ℝ} (hg : 10 ≤ g) (hr : 0 < r) :
    ENNReal.ofReal (exp (spanN g * (log r + gaussianVol - 4 * exp (-g)))) ≤
      volume {x : Fin (spanN g) → ℝ | RMS x r} := by
  let n := ⌈(exp g)^2 / 4⌉₊
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have : NeZero (spanN g) := ⟨(spanN_pos _).ne'⟩
  refine le_trans ?_ (rms_volume_lower (n := n) (Fintype.card_fin (spanN g)) hr)
  apply ENNReal.ofReal_le_ofReal
  rw [exp_le_exp, mul_sub, Fintype.card_fin]
  refine sub_le_sub_left ?_ _
  have hi := sqrt_spanN_le hg
  rw [Real.sqrt_le_iff, spanN, Nat.cast_mul, Nat.cast_ofNat] at hi
  have hl := Real.log_le_log hn (show (n : ℝ) ≤ (exp g)^2 by linarith [hi.2])
  rw [Real.log_pow, Real.log_exp, Nat.cast_ofNat] at hl
  calc
    _ ≤ 2 * exp g := by linarith [Real.add_one_le_exp g]
    _ = (2 * ((exp g)^2 / 4)) * (4 * exp (-g)) := by
      rw [Real.exp_neg]; field_simp
    _ ≤ _ := by
      rw [spanN, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact Nat.le_ceil _

theorem clipped_vol {g r : ℝ} (hg : 10 ≤ g) (hr : 0 < r)
    (hdvd : spanN g ∣ Fintype.card I) :
    ENNReal.ofReal (exp (Fintype.card I * (log r + gaussianVol - 4 * exp (-g)))) ≤
      volume {x : I → ℝ | RMS x r ∧ ∀ i, |x i| ≤ r * exp g} := by
  obtain ⟨m, hm⟩ := hdvd
  rw [mul_comm] at hm
  let e : Fin m × Fin (spanN g) ≃ I := Fintype.equivOfCardEq (by simp [hm])
  let s := Set.univ.pi fun _ : Fin m ↦ {x : Fin (spanN g) → ℝ | RMS x r}
  refine le_trans (b := volume s) ?_ ?_
  · rw [hm, Nat.cast_mul, mul_assoc, Real.exp_nat_mul,
      ENNReal.ofReal_pow (by positivity), volume_pi, Measure.pi_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ bot_le (spanN_vol hg hr) _
  · rw [← vol_curry e]
    refine measure_mono fun x hx ↦ ?_
    have hrms (i) : RMS (fun j ↦ x (e (i,j))) r := hx i trivial
    have h : RMS (fun ij ↦ x (e ij)) r := RMS.prod hr.le hrms
    refine ⟨by simpa using h.equiv e.symm, ?_⟩
    rintro k
    obtain ⟨⟨i,j⟩, rfl⟩ := e.surjective k
    refine ((hrms i).pointwise j).trans ?_
    rw [Fintype.card_fin, mul_comm r]
    gcongr
    exact sqrt_spanN_le hg

end OAI.NumberTheory.RankCircuits.HR
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Period

-- OAI.NumberTheory.RankCircuits.Sharp.Half
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Encoder

open NumberField

variable {K : Type} [Field K] {x y : K}

namespace Half

lemma integral (x : 𝓞 K) : Half (x : K) :=
  ⟨0, x, by simp⟩

lemma zero : Half (0 : K) :=
  integral (0 : 𝓞 K)

lemma one : Half (1 : K) :=
  integral (1 : 𝓞 K)

lemma add (hx : Half x) (hy : Half y) : Half (x+y) := by
  obtain ⟨m,u,hu⟩ := hx
  obtain ⟨n,v,hv⟩ := hy
  refine ⟨m+n, 2^n*u + 2^m*v, ?_⟩
  push_cast
  change _ = (2:K)^n*(u:K)+2^m*(v:K)
  rw [← hu, ← hv, pow_add]; ring

lemma neg (hx : Half x) : Half (-x) := by
  obtain ⟨m,u,hu⟩ := hx
  exact ⟨m,-u, by rw [mul_neg,hu]; rfl⟩

lemma mul (hx : Half x) (hy : Half y) : Half (x*y) := by
  obtain ⟨m,u,hu⟩ := hx
  obtain ⟨n,v,hv⟩ := hy
  exact ⟨m+n,u*v, by rw [pow_add,mul_mul_mul_comm, hu,hv]; rfl⟩

def ring (K : Type) [Field K] : Subring K := {
  carrier := {x | Half x}
  zero_mem' := zero
, add_mem' := add
  neg_mem' := neg
  one_mem' := one
  mul_mem' := mul }

lemma mem_ring : x ∈ ring K ↔ Half x := Iff.rfl

lemma sub (hx : Half x) (hy : Half y) : Half (x-y) :=
  (ring K).sub_mem hx hy

lemma sum {I : Type*} {f : I → K} {s : Finset I} (h : ∀ i ∈ s, Half (f i)) :
    Half (∑ i ∈ s, f i) :=
  (ring K).sum_mem h

lemma pow (hx : Half x) (n : ℕ) : Half (x^n) :=
  (ring K).pow_mem hx n

lemma intCast (n : ℤ) : Half (n : K) :=
  intCast_mem (ring K) n

lemma natCast (n : ℕ) : Half (n : K) :=
  natCast_mem (ring K) n

lemma inv_two : Half (2⁻¹ : K) := by
  by_cases h : (2 : K) = 0
  · rw [h, inv_zero]
    exact zero
  exact ⟨1, 1, by rw [pow_one,mul_inv_cancel₀ h]; rfl⟩

lemma div_two (hx : Half x) : Half (x / 2) := by
  rw [div_eq_mul_inv]; exact hx.mul inv_two

lemma zpow_two (n : ℤ) : Half ((2:K)^n) := by
  have h : Half (2 : K) := natCast 2
  cases n with
  | ofNat n => simpa using h.pow n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact inv_two.pow _

lemma eventually (h : Half x) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ y : 𝓞 K, (2:K)^n * x = y := by
  obtain ⟨m,u,e⟩ := h
  filter_upwards [Filter.eventually_ge_atTop m] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨2^k*u, ?_⟩
  rw [add_comm m k, pow_add, mul_assoc,e]
  push_cast
  rfl

end Half

end Encoder

end OAI.NumberTheory.RankCircuits.Sharp
end
end

-- OAI.NumberTheory.RankCircuits.W.Adic
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.W

open Filter Topology Real

variable {p : Nat.Primes} {A : Type*} [NormedCommRing A] [WBase A]
  [NormedAlgebra (Cp p) A]

lemma q_gt (p : Nat.Primes) : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
lemma q_pos (p : Nat.Primes) : 0 < (p.val : ℝ) := one_pos.trans (q_gt p)
lemma log_pos (p : Nat.Primes) : 0 < log (p.val : ℝ) := Real.log_pos (q_gt p)

lemma regular : IsRegular ((p.val : W p A)) := by
  rw [Commute.isRegular_iff (Commute.all _)]
  intro x y h
  apply W.ext; intro i
  exact (p_unit_alg p A).mul_right_inj.mp (by simpa using congrArg (ghost i) h)

omit [WBase A] in
lemma norm_p_mul (x : A) :
    ‖(p.val : A) * x‖ = ((p.val : ℝ))⁻¹ * ‖x‖ := by
  rw [← map_natCast (algebraMap (Cp p) A), ← Algebra.smul_def, norm_smul, cp_norm_p]

lemma norm_ghost_le_of_dvd {x : W p A} {n : ℕ} (h : ((p.val : W p A)) ^ n ∣ x) (i : ℤ) :
    ‖ghost i x‖ ≤ ((p.val : ℝ))⁻¹ ^ n := by
  obtain ⟨y,rfl⟩ := h
  rw [map_mul, map_pow, map_natCast, ← map_natCast (algebraMap (Cp p) A), ← map_pow,
    ← Algebra.smul_def, norm_smul, norm_pow, cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (norm_ghost_le _ _)

lemma inv_pow_tendsto (p : Nat.Primes) :
    Tendsto (fun n : ℕ => (p.val : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (q_gt p))

lemma separated (x : W p A) (h : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ x) : x = 0 := by
  apply W.ext; intro i
  rw [map_zero, ← norm_le_zero_iff]
  exact ge_of_tendsto' (inv_pow_tendsto p) fun n => norm_ghost_le_of_dvd (h n) i

omit [WBase A] in
private lemma continuous_delta : Continuous (delta p (A := A)) := by
  unfold delta
  refine continuous_pi fun i => ?_
  show Continuous fun x : ℤ → A => (p.val : Cp p)⁻¹ • (x i - x (i + -1)^ p.val)
  fun_prop

private lemma ghost_limit (f : ℕ → W p A)
    (hf : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ f (n+1) - f n) :
    ∃ x : W p A, ∀ i, Tendsto (fun n => ghost i (f n)) atTop (𝓝 (ghost i x)) := by
  have h (i : ℤ) : CauchySeq fun n => ghost i (f n) := by
    apply cauchySeq_of_le_geometric ((p.val : ℝ))⁻¹ 1 (inv_lt_one_of_one_lt₀ (q_gt p))
    intro n
    rw [dist_comm, dist_eq_norm_sub, ← map_sub, one_mul]
    exact norm_ghost_le_of_dvd (hf n) _
  choose x hx using fun i => cauchySeq_tendsto_of_complete (h i)
  have ht : Tendsto (fun n => seq (f n)) atTop (𝓝 x) := by
    simpa only [tendsto_pi_nhds, ← ghost_eq] using hx
  have hv (n : ℕ) : Valid p n x := by
    intro i hi j
    have hd := ((continuous_apply j).comp (continuous_delta (p:=p) (A:=A) |>.iterate i)).norm
    exact le_of_tendsto' ((hd.tendsto x).comp ht) fun m => valid (f m) n i hi j
  exact ⟨mk x hv, by simpa using hx⟩

lemma complete (f : ℕ → W p A)
    (hf : ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ f (n+1) - f n) :
    ∃ x, ∀ n : ℕ, ((p.val : W p A)) ^ n ∣ x - f n := by
  obtain ⟨x,hx⟩ := ghost_limit f hf
  refine ⟨x,fun n => ?_⟩
  have hd (m : ℕ) : ((p.val : W p A)) ^ n ∣ f (n+m) - f n := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← sub_add_sub_cancel _ (f (n+m))]
      exact dvd_add ((pow_dvd_pow ((p.val : W p A)) (Nat.le_add_right n m)).trans (hf _)) ih
  choose g hg using hd
  obtain ⟨y,hy⟩ := ghost_limit g (by
    intro m
    obtain ⟨a,ha⟩ := hf (n+m)
    refine ⟨a, (regular.pow n).left ?_⟩
    beta_reduce
    rw [mul_sub, ← hg, ← hg, sub_sub_sub_cancel_right,
      ← mul_assoc, ← pow_add]
    exact ha)
  refine ⟨y, ?_⟩
  apply W.ext; intro i
  rw [map_sub, map_mul]
  have ht : Tendsto (fun m => n+m) atTop atTop := tendsto_atTop_mono (fun _ => Nat.le_add_left ..) tendsto_id
  apply tendsto_nhds_unique (((hx i).comp ht).sub_const _)
  apply ((hy i).const_mul (ghost i (((p.val : W p A)) ^ n))).congr'
  filter_upwards with m
  rw [← map_mul, ← hg, map_sub]
  rfl

lemma fixed (F : W p A → W p A)
    (hF : ∀ (x y) (n : ℕ), ((p.val : W p A)) ^ (n+1) ∣ x-y → ((p.val : W p A)) ^ (n+1+1) ∣ F x - F y)
    (x : W p A) (hx : ((p.val : W p A)) ∣ F x - x) :
    ∃ y, F y = y ∧ ((p.val : W p A)) ∣ y - x := by
  have h (n : ℕ) : ((p.val : W p A)) ^ (n+1) ∣ F (F^[n] x) - F^[n] x := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hF _ _ _ ih
  obtain ⟨y,hy⟩ := complete (fun n => F^[n] x) (by
    intro n
    rw [Function.iterate_succ_apply']
    exact (pow_dvd_pow _ n.le_succ).trans (h n))

  refine ⟨y, sub_eq_zero.mp (separated _ ?_), ?_⟩
  · intro n
    refine (pow_dvd_pow _ (Nat.le_add_right n 2)).trans ?_
    have e := hF _ _ _ (hy (n+1))
    have e' := hy (n+1+1)
    rw [Function.iterate_succ_apply'] at e'
    simpa using dvd_sub e e'
  · rw [← sub_add_sub_cancel _ (F x)]
    exact dvd_add (by simpa using hy 1) hx

lemma unit_one_add {x : W p A} (h : ((p.val : W p A)) ∣ x) : IsUnit (1 + x) := by
  obtain ⟨y,e,_⟩ := fixed (fun y => 1 - x*y) (by
    intro a b n hn
    rw [sub_sub_sub_cancel_left, ← mul_sub, ← neg_sub a, pow_succ']
    exact mul_dvd_mul h (dvd_neg.mpr hn))
    1 (by simpa using h)
  exact isUnit_iff_exists_inv.mpr ⟨y, by rw [add_mul, one_mul]; linear_combination -e⟩

@[simp] lemma D_zero : D (0 : W p A) = 0 := by
  apply seq_inj
  rw [seq_D, map_zero, delta_zero]

lemma D_add (x y : W p A) :
    D (x + y) = D x + D y -
      phi (-1) (∑ i ∈ Finset.Ioo 0 p.val,
        x ^ i * y ^ (p.val - i) * ((p.val.choose i / p.val : ℕ) : W p A)) := by
  apply seq_inj
  simp [seq_D, delta_add, seq_phi]

lemma D_mul (x y : W p A) :
    D (x * y) = D x * y + phi (-1) x ^ p.val * D y := by
  apply seq_inj
  simp [seq_D, delta_mul, seq_phi]

@[simp] lemma D_phi (x : W p A) (i : ℤ) :
    D (phi i x) = phi i (D x) := by
  apply seq_inj
  simp only [seq_D, seq_phi, delta_shift]

@[simp] lemma phi_zero (x : W p A) : phi 0 x = x := by apply W.ext; intro j; simp

lemma phi_phi (x : W p A) (i j : ℤ) : phi i (phi j x) = phi (i+j) x := by
  apply W.ext; intro j; simp [add_assoc]

lemma D_p_mul (x : W p A) :
    D (((p.val : W p A)) * x) = x - ((p.val : W p A)) ^ (p.val-1) * phi (-1) x ^ p.val := by
  apply regular.left
  beta_reduce
  rw [D_spec, map_mul, map_natCast, mul_pow, mul_sub, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel p.prop.pos]

lemma IsTeich.iff {x : W p A} :
    IsTeich x ↔ phi (-1) x ^ p.val = x := by
  rw [IsTeich, ← regular.left.eq_iff, mul_zero, D_spec, sub_eq_zero]
  exact eq_comm

lemma IsTeich.ghost {x : W p A} (h : IsTeich x) (i : ℤ) :
    W.ghost (i+1) x = W.ghost i x ^ p.val := by
  simpa using congrArg (W.ghost (i+1)) (iff.mp h).symm

lemma IsTeich.D_mul {x : W p A} (h : IsTeich x) (y : W p A) :
    D (x*y) = x * D y := by
  rw [W.D_mul, iff.mp h, h, zero_mul, zero_add]

lemma IsTeich.phi {x : W p A} (h : IsTeich x) (i : ℤ) : IsTeich (phi i x) := by
  rw [IsTeich, D_phi, h, map_zero]

lemma IsTeich.zero : IsTeich (0 : W p A) := D_zero
lemma IsTeich.one : IsTeich (1 : W p A) := by simp [iff]

lemma IsTeich.mul {x y : W p A} (hx : IsTeich x) (hy : IsTeich y) : IsTeich (x*y) := by
  rw [IsTeich, hx.D_mul, hy, mul_zero]

lemma IsTeich.power {x : W p A} (h : IsTeich x) (n : ℕ) : IsTeich (x ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

lemma phi_scalar (x : Ainf p) (i : ℤ) :
    phi i (scalar A x) = scalar A (phi i x) := by apply W.ext; intro j; simp

lemma IsTeich.scalar {x : Ainf p} (h : IsTeich x) : IsTeich (scalar A x) := by
  rw [iff, phi_scalar, ← map_pow, iff.mp h]

private lemma contract (x y : W p A) (n : ℕ) (h : ((p.val : W p A)) ^ (n+1) ∣ x-y) :
    ((p.val : W p A)) ^ (n+1+1) ∣ phi (-1) x ^ p.val - phi (-1) y ^ p.val := by
  rw [← map_pow, ← map_pow, ← map_sub, ← map_natCast (phi (-1) (p:=p) (A:=A)),
    ← map_pow]
  apply map_dvd
  nth_rw 1 [← sub_add_cancel x y]
  apply p.prop.dvd_add_pow_sub_pow_of_dvd
  · exact (pow_dvd_pow _ (show n+1+1 ≤ (n+1)*p.val by
      nlinarith [p.prop.two_le])).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd h _)
  · rw [pow_succ']; exact mul_dvd_mul_left _ h

private lemma exists_head (x : W p A) : ∃ y, IsTeich y ∧ ((p.val : W p A)) ∣ x - y := by
  obtain ⟨y,e,h⟩ := fixed _ contract x
    (dvd_sub_comm.mpr (by rw [← D_spec]; simp))
  exact ⟨y, IsTeich.iff.mpr e, dvd_sub_comm.mpr h⟩

def head (x : W p A) := (exists_head x).choose

lemma head_teich (x : W p A) : IsTeich (head x) := (exists_head x).choose_spec.1

lemma head_dvd (x : W p A) : ((p.val : W p A)) ∣ x - head x := (exists_head x).choose_spec.2

lemma IsTeich.eq {x y : W p A} (hx : IsTeich x) (hy : IsTeich y)
    (h : ((p.val : W p A)) ∣ x-y) : x = y := by
  apply sub_eq_zero.mp (separated _ ?_)
  rintro (_|n)
  · simp
  induction n with
  | zero => simpa using h
  | succ n ih => simpa only [iff.mp hx, iff.mp hy] using contract _ _ _ ih

lemma head_eq {x y : W p A} (hy : IsTeich y) (h : ((p.val : W p A)) ∣ x-y) : head x = y :=
  (head_teich x).eq hy ((sub_add_sub_cancel _ x _) ▸
    dvd_add (dvd_sub_comm.mpr (head_dvd _)) h)

lemma IsTeich.head {x : W p A} (h : IsTeich x) : W.head x = x := head_eq h (by simp)

@[simp] lemma head_zero : head (0 : W p A) = 0 := IsTeich.zero.head
@[simp] lemma head_one : head (1 : W p A) = 1 := IsTeich.one.head

@[simp] lemma head_mul (x y : W p A) : head (x*y) = head x * head y := by
  apply head_eq ((head_teich x).mul (head_teich y))
  rw [← sub_add_sub_cancel _ (x * head y), ← mul_sub, ← sub_mul]
  exact dvd_add (dvd_mul_of_dvd_right (head_dvd _) _) (dvd_mul_of_dvd_left (head_dvd _) _)

lemma head_eq_zero {x : W p A} : head x = 0 ↔ ((p.val : W p A)) ∣ x := by
  constructor
  · intro h
    simpa [h] using head_dvd x
  · exact fun h => head_eq .zero (by simpa)

@[simp] lemma head_phi (i) (x : W p A) : head (phi i x) = phi i (head x) :=
  head_eq ((head_teich x).phi i) (by simpa using map_dvd (phi i) (head_dvd x))

lemma ghost_head_le (x : W p A) (i) :
    ‖ghost i x - ghost i (head x)‖ ≤ ((p.val : ℝ))⁻¹ := by
  rw [← map_sub]
  simpa using norm_ghost_le_of_dvd (n:=1) (x:=x-head x) (by simpa using head_dvd x) i

lemma IsTeich.eq_zero_of_ghost {x : W p A} (h : IsTeich x) (i : ℤ) (hi : W.ghost i x = 0) :
    x = 0 := by
  apply W.ext; intro j
  rw [map_zero]
  induction j using (Int.inductionOn' (b:=i)) with
  | zero => exact hi
  | succ j _ e => rw [h.ghost, e, zero_pow p.prop.ne_zero]
  | pred j _ e =>
    have h' := congrArg norm (h.ghost (j-1))
    rw [sub_add_cancel, e, norm_zero, WBase.norm_pow _ _ p.prop.ne_zero] at h'
    simpa [p.prop.ne_zero] using h'.symm

lemma teich_div {t : Ainf p} {x : W p A} (ht : IsTeich t) (hx : IsTeich x)
    (h : ‖ghost 0 x‖ ≤ ‖ghost 0 t‖) :
    ∃ y, IsTeich y ∧ x = scalar A t * y := by
  by_cases ht0 : t = 0
  · exact ⟨0,.zero, by rw [mul_zero]; exact hx.eq_zero_of_ghost 0 (by simpa [ht0] using h)⟩

  have hne i : ghost i t ≠ 0 := fun h => ht0 (ht.eq_zero_of_ghost i h)
  obtain ⟨y,hy,e⟩ := Teich_exists_of_seq (p:=p)
    (fun i => (ghost i t)⁻¹ • ghost i x)
    (by intro i; rw [ht.ghost, hx.ghost, ← inv_pow, smul_pow])
    (by rw [norm_smul, norm_inv]; exact (inv_mul_le_one₀ (norm_pos_iff.mpr (hne _))).mpr h)
  refine ⟨y,hy,?_⟩
  apply W.ext; intro i
  rw [map_mul, ghost_scalar, ← Algebra.smul_def, ghost_eq i y, e]
  exact (smul_inv_smul₀ (hne i) _).symm

end OAI.NumberTheory.RankCircuits.W
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Alphabet
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HR

section Balance

variable {A G B : Type*} [AddCommGroup G] [AddCommGroup B]

def Balanced (f : A → B) : Prop :=
  ∀ b, ∃ e : Equiv.Perm A, ∀ x, f (e x) = f x + b

lemma Balanced.card {f : A → B} (hf : Balanced f) (a b : B) :
    Nat.card {x // f x = a} = Nat.card {x // f x = b} := by
  obtain ⟨e, he⟩ := hf (b - a)
  refine Nat.card_congr (e.subtypeEquiv fun x ↦ ?_)
  rw [he, ← eq_sub_iff_add_eq]
  simp

lemma copies [Fintype B] (ρ : G →+ B) (rep : B → G) (hr : ∀ b, ρ (rep b) = b)
    (s : Finset G) (a : B) (hs : ∀ x ∈ s, ρ x = a) :
    ∃ t : Finset G, t.card = s.card * Fintype.card B ∧
      Balanced (fun x : t ↦ ρ x) ∧
      ∀ y ∈ t, ∃ x ∈ s, ∃ b, y = x + rep b := by
  let f (p : s × B) := (p.1 : G) + rep p.2
  have hf (p) : ρ (f p) = a + p.2 := by unfold f; rw [map_add, hs p.1 p.1.property, hr]
  have hi : Function.Injective f := by
    intro p q h
    have : p.2 = q.2 := add_left_cancel ((hf p).symm.trans (h.symm ▸ hf q))
    unfold f at h
    rw [this] at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) this
  let t := (Set.finite_range f).toFinset
  have hm {y} : y ∈ t ↔ ∃ p, f p = y := Set.Finite.mem_toFinset _
  let e : s × B ≃ t := Equiv.ofBijective
    (fun p ↦ ⟨f p, hm.mpr ⟨p,rfl⟩⟩)
    ⟨fun _ _ h ↦ hi (congrArg Subtype.val h), fun y ↦
      (hm.mp y.property).imp fun _ h ↦ Subtype.ext h⟩
  refine ⟨t, by simpa using (Fintype.card_congr e).symm, ?_, ?_⟩
  · intro b
    let k := Equiv.prodCongr (Equiv.refl (↥s)) (Equiv.addRight b)
    refine ⟨(e.symm.trans k).trans e, ?_⟩
    intro y
    obtain ⟨p,rfl⟩ := e.surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change ρ (f (k p)) = ρ (f p) + b
    rw [hf, hf, add_assoc]
    rfl
  · intro y hy
    obtain ⟨p, rfl⟩ := hm.mp hy
    exact ⟨p.1, p.1.property, p.2, rfl⟩

lemma balance [Fintype B] (ρ : G →+ B) (rep : B → G) (hr : ∀ b, ρ (rep b) = b)
    (s : Finset G) :
    ∃ t : Finset G, s.card ≤ t.card ∧
      Balanced (fun x : t ↦ ρ x) ∧
      ∀ y ∈ t, ∃ x ∈ s, ∃ b, y = x + rep b := by
  classical
  let S a := s.filter (ρ · = a)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a ↦ (S a).card)
    Finset.univ_nonempty
  obtain ⟨t, hc, hb, ht⟩ := copies ρ rep hr (S a) a (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
  refine ⟨t, ?_, hb, fun y hy ↦ ?_⟩
  · calc
      _ = ∑ b : B, (S b).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      _ ≤ ∑ _ : B, (S a).card := Finset.sum_le_sum ha
      _ = _ := by simp [hc, mul_comm]
  · obtain ⟨x, hx, h⟩ := ht y hy
    exact ⟨x, (Finset.mem_filter.mp hx).1, h⟩

end Balance

open Real NumberField Module MeasureTheory

variable {K : Type*} [Field K] [NumberField K] {L : Type*} [Fintype L]

def vol (K : Type*) [Field K] [NumberField K] (w : ℝ) :=
  finrank ℚ K * (w + gaussianVol - rdLog K / 2)

private def wind (a : Arch K → Set (L → ℝ)) : Set (L → Arch K → ℝ) :=
  (fun x σ i ↦ x i σ) ⁻¹' Set.univ.pi a

private lemma wind_vol (a : Arch K → Set (L → ℝ)) :
    volume (wind a) = ∏ σ, volume (a σ) := by
  rw [wind, vol_flip, volume_pi, Measure.pi_pi]

theorem rms_upper [Nonempty L] (s : Finset (L → 𝓞 K)) (hne : s.Nonempty)
    (r w : Arch K → ℝ)
    (hr : ∀ x ∈ s, ∀ σ, RMS (fun i ↦ har σ (x i)) (r σ))
    (hw : ∀ σ, r σ + rad K ≤ exp (w σ)) :
    log s.card ≤ Fintype.card L * ∑ σ, (w σ + gaussianVol - rdLog K / 2) := by
  rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_const, Finset.card_univ,
    Embeddings.card, nsmul_eq_mul, ← mul_div_assoc _ (rdLog K), le_sub_iff_add_le]
  refine ((tiles K).power L).log_upper s hne
    (wind (fun σ ↦ {z | RMS z (exp (w σ))})) ?_ _ ?_
  · intro x hx y hy σ _
    refine ((hr x hx σ).close (rad_pos K).le (fun i ↦ ?_)).mono (hw σ)
    exact (norm_le_pi_norm _ σ).trans ((norm_le_pi_norm (y - _) i).trans hy)
  · rw [wind_vol, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
    exact Finset.prod_le_prod fun σ _ ↦ by simpa using rms_volume_upper (I := L) (exp_pos (w σ))

def Cut (x : L → ℝ) (r g : ℝ) :=
  RMS x r ∧ ∀ i, |x i| ≤ r * exp g

lemma Cut.close {x y : L → ℝ} {r g R s : ℝ}
    (hx : Cut x r g) (hg : 0 ≤ g) (hs : 0 ≤ s) (hy : ∀ i, |y i - x i| ≤ s)
    (hR : r + s ≤ R) :
    Cut y R g := by
  refine ⟨(hx.1.close hs hy).mono hR, fun i ↦ ?_⟩
  calc
    _ ≤ s + r * exp g := by
      rw [← sub_add_cancel (y i) (x i)]
      exact (abs_add_le ..).trans (add_le_add (hy i) (hx.2 i))
    _ ≤ _ := by nlinarith [one_le_exp_iff.mpr hg, exp_pos g]

private lemma raw (w g : Arch K → ℝ)
    (hg : ∀ σ, 10 ≤ g σ) (hd : ∀ σ, spanN (g σ) ∣ Fintype.card L) :
    ∃ s : Finset (L → 𝓞 K), s.Nonempty ∧
      Fintype.card L * ∑ σ, (w σ + gaussianVol - 4 * exp (-g σ) - rdLog K / 2)
        ≤ log s.card ∧
      ∀ x ∈ s, ∀ σ, Cut (fun i ↦ har σ (x i)) (exp (w σ) + rad K) (g σ) := by
  let S := {x : L → 𝓞 K |
    ∀ σ, Cut (fun i ↦ har σ (x i)) (exp (w σ) + rad K) (g σ)}
  have hf : S.Finite := by
    refine (Set.Finite.pi' (fun _ ↦ box_finite 0
      (fun σ ↦ (exp (w σ) + rad K) * exp (g σ) * 2))).subset ?_
    intro x hx i σ
    simpa using (hx σ).2 i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Embeddings.card,
    nsmul_eq_mul, ← mul_div_assoc, mul_sub]
  let b := wind fun σ ↦ {x : L → ℝ | Cut x (exp (w σ)) (g σ)}
  have hu : ∀ y ∈ b, ∀ x : L → 𝓞 K, ‖y - fun i σ ↦ har σ (x i)‖ ≤ rad K → x ∈ hf.toFinset := by
    intro y hy x hx
    rw [Set.Finite.mem_toFinset]
    intro σ
    refine Cut.close (x := fun i ↦ y i σ) (hy σ trivial)
      (by linarith [hg σ]) (rad_pos K).le (fun i ↦ ?_) le_rfl
    rw [abs_sub_comm]
    exact (norm_le_pi_norm _ σ).trans ((norm_le_pi_norm (y - _) i).trans hx)
  have hl : ENNReal.ofReal
      (exp (Fintype.card L * ∑ σ, (w σ + gaussianVol - 4 * exp (-g σ)))) ≤ volume b := by
    unfold b
    rw [wind_vol, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]
    exact Finset.prod_le_prod fun σ _ ↦ by
      simpa [Cut] using clipped_vol (hg σ) (exp_pos (w σ)) (hd σ)
  obtain ⟨hne,h⟩ := ((tiles K).power L).log_lower _ b hu _ hl
  exact ⟨_, hne, sub_le_iff_le_add.mpr h, fun _ hx ↦ hf.mem_toFinset.mp hx⟩

structure Alphabet (w : ℝ) (g : Arch K → ℝ) (s : Finset (L → 𝓞 K)) : Prop where
  nonempty : s.Nonempty
  size : Fintype.card L * (vol K w - 5 * ∑ σ, exp (-g σ)) ≤ log s.card
  rms {x} : x ∈ s → ∀ σ, RMS (fun i ↦ har σ (x i)) (exp w)
  bound {x} : x ∈ s → ∀ σ i, |har σ (x i)| ≤ exp (w + g σ)

lemma Alphabet.rms_norm {w : ℝ} {g : Arch K → ℝ} {s : Finset (L → 𝓞 K)}
    (hs : Alphabet w g s) {x} (hx : x ∈ s) (σ : Arch K) :
    RMS (fun i ↦ σ (x i)) (exp w) := by
  refine ⟨(exp_pos _).le, ?_⟩
  simp only [norm_sq_har, ← Finset.sum_div, Finset.sum_add_distrib]
  have h (τ) := (hs.rms hx τ).bound
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith [h σ, h (star σ)]

lemma Alphabet.bound_norm {w : ℝ} {g : Arch K → ℝ} {s : Finset (L → 𝓞 K)}
    (hs : Alphabet w g s) {x} (hx : x ∈ s) (σ : Arch K) (hg : g (star σ) = g σ) (i) :
    ‖σ (x i)‖ ≤ exp (w + g σ) :=
  norm_le_har (hs.bound hx σ i) (hg ▸ hs.bound hx (star σ) i)

variable {q : ℕ} [NeZero q]

def digits (b : L → ZMod q) (i : L) : 𝓞 K := (b i).val

def reads (ρ : 𝓞 K →+* ZMod q) : (L → 𝓞 K) →+ (L → ZMod q) where
  toFun x i := ρ (x i)
  map_zero' := by funext; simp
  map_add' := by intros; funext; simp

omit [NumberField K] [Fintype L] in
lemma reads_digits (ρ : 𝓞 K →+* ZMod q) (b : L → ZMod q) :
    reads ρ (digits b) = b := by
  funext i
  simp [reads, digits]

omit [NumberField K] [Fintype L] in
lemma digits_bound (b : L → ZMod q) (σ : Arch K) (i : L) :
    |har σ (digits b i)| ≤ q := by
  have h (n : ℕ) : |har σ n| = n := by simp [har_def, hart_def]
  rw [digits, h]
  exact_mod_cast (b i).val_lt.le

private lemma pay {w g r : ℝ} (hg : 0 ≤ g)
    (hr : 2*r ≤ exp (w-g)) :
    exp (w - exp (-g)) + r ≤ exp w := by
  have h : exp (-(exp (-g))) ≤ 1 - exp (-g) / 2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hg)
    nlinarith [Real.add_one_le_exp (exp (-g)), exp_pos (-g)]
  rw [sub_eq_add_neg, exp_add]
  rw [sub_eq_add_neg, exp_add] at hr
  nlinarith [mul_le_mul_of_nonneg_left h (exp_pos w).le]

theorem exists_alphabet (ρ : 𝓞 K →+* ZMod q) (w : ℝ) (g : Arch K → ℝ)
    (hg : ∀ σ, 10 ≤ g σ) (hd : ∀ σ, spanN (g σ) ∣ Fintype.card L)
    (hw : ∀ σ, 2 * (rad K + q) ≤ exp (w - g σ)) :
    ∃ s : Finset (L → 𝓞 K), Alphabet w g s ∧ Balanced (fun x : s ↦ reads ρ x.val) := by
  classical
  obtain ⟨s, hn, hs, hc⟩ := raw (fun σ ↦ w - exp (-g σ)) g hg hd
  obtain ⟨t, ht, hb, ha⟩ := balance (reads ρ) digits (reads_digits ρ) s
  have hcut (x) (hx : x ∈ t) (σ) : Cut (fun i ↦ har σ (x i)) (exp w) (g σ) := by
    obtain ⟨y, hy, b, rfl⟩ := ha x hx
    have h0 : 0 ≤ g σ := by linarith [hg σ]
    refine (hc y hy σ).close h0 (Nat.cast_nonneg q) (fun i ↦ ?_) ?_
    · simpa using digits_bound b σ i
    · rw [add_assoc]
      exact pay h0 (hw σ)
  refine ⟨t, ⟨Finset.card_pos.mp (hn.card_pos.trans_le ht), ?_,
    fun hx σ ↦ (hcut _ hx σ).1,
    fun hx σ i ↦ by rw [exp_add]; exact (hcut _ hx σ).2 i⟩, hb⟩
  refine le_trans ?_ (hs.trans (Real.log_le_log (by exact_mod_cast hn.card_pos) (by exact_mod_cast ht)))
  simp only [vol, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Embeddings.card, nsmul_eq_mul, ← Finset.mul_sum]
  exact le_of_eq (by ring)

end OAI.NumberTheory.RankCircuits.HR
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Ideals

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Poisson
section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Zeta
namespace OAI_S2Pin.NumberTheory.RankCircuits.Zeta
open Real Set MeasureTheory
open scoped ComplexConjugate
variable {ι : Type*} [Fintype ι]
lemma integral_gau (a : ℝ) :
    (∫ x : ι → ℝ, gau a x) = (√(1/a))^(Fintype.card ι) :=
  OAI.NumberTheory.RankCircuits.Zeta.integral_gau (ι := ι) a

lemma integral_corr (y : ι → ℝ) :
    (∫ x, gau 2 (x+y) * gau 2 x) = (1/2 : ℝ)^Fintype.card ι * gau 1 y :=
  OAI.NumberTheory.RankCircuits.Zeta.integral_corr y

variable {G : Type*} [AddCommGroup G] [Countable G] {e : G →+ (ι → ℝ)} {v : ℝ}
variable (T : HR.Tiling e v)
include T in
lemma bounded {a : ℝ} (ha : 0 < a) :
    ∃ C, ∀ x, Summable (fun g ↦ gau a (x + e g)) ∧ (∑' g, gau a (x + e g)) ≤ C :=
  OAI.NumberTheory.RankCircuits.Zeta.bounded T ha

include T
theorem poisson_ge {I : Type*} (y : I → ι → ℝ) (hy : Function.Injective y)
    (pairing : ∀ i g, ∃ n : ℤ, y i ⬝ᵥ e g = n) :
    ∑' i, gau 1 (y i) ≤ exp v * theta e :=
  OAI.NumberTheory.RankCircuits.Zeta.poisson_ge T y hy pairing

end OAI_S2Pin.NumberTheory.RankCircuits.Zeta
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Payload.Beacon
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

variable [NumberField K]

open scoped Topology

lemma beacon (v : Row K) (h W q : ℝ) :
    ∃ (w : ℝ) (u : 𝓞 K) (c : K),
      W ≤ w ∧ v u = exp (w+h) ∧ Half c ∧ c * u = 1 ∧ 2 ∣ u ∧
      (∀ σ : Arch K, row σ ≠ v → ‖σ u‖ ≤ exp (w-q)) := by
  obtain ⟨e, he⟩ := NumberField.Units.dirichletUnitTheorem.exists_unit K v
  let x : K := (e.val : K)
  have ne : x ≠ 0 := fun h => e.ne_zero (Subtype.ext h)
  have off (σ : Arch K) (hσ : row σ ≠ v) : ‖σ x‖ < 1 :=
    (log_neg_iff (InfinitePlace.pos_iff.mpr ne)).mp (he (row σ) hσ)
  have high : 1 ≤ v x := by
    by_contra! hh
    refine ne (tiny_zero e.val fun σ => ?_)
    by_cases hσ : row σ = v
    · rw [← hσ] at hh; exact hh
    exact off σ hσ
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (exp (W+h)) (show (1:ℝ) < 2 by norm_num)
  let f (n : ℕ) : 𝓞 K := 2^(k+1) * e.val^n
  have image n (σ : Arch K) : ‖σ (f n)‖ = 2^(k+1) * ‖σ x‖^n := by
    change ‖σ (2^(k+1) * x^n)‖ = _
    simp [map_ofNat]
  have far : ∀ᶠ n in atTop, ∀ σ : Arch K, row σ ≠ v → ‖σ (f n)‖ ≤ exp (W-q) := by
    refine eventually_all.mpr fun σ => eventually_all.mpr fun hσ => ?_
    have ht : Tendsto (fun n => ‖σ (f n)‖) atTop (𝓝 0) := by
      simpa [image] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (norm_nonneg _) (off σ hσ)).const_mul ((2:ℝ)^(k+1))
    exact ht.eventually (ge_mem_nhds (exp_pos _))
  obtain ⟨n, hn⟩ := far.exists
  have big : exp (W+h) ≤ v (f n) := by
    rw [← InfinitePlace.norm_embedding_eq, image, InfinitePlace.norm_embedding_eq]
    exact hk.le.trans ((pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ high)))
  let w := log (v (f n)) - h
  have hit : v (f n) = exp (w+h) := by
    rw [show w+h = log (v (f n)) by dsimp [w]; ring, exp_log ((exp_pos _).trans_le big)]
  rw [hit, exp_le_exp] at big
  let y : K := e⁻¹.val
  refine ⟨w, f n, 2⁻¹^(k+1) * y^n, by linarith, hit,
    (Half.inv_two.pow _).mul ((Half.integral _).pow _), ?_, ?_, ?_⟩
  · have hy : y * x = 1 := congrArg (fun u : 𝓞 K => (u : K)) e.inv_val
    change _ * (2^(k+1)*x^n) = _
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hy, inv_mul_cancel₀ (by norm_num)]
    simp
  · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  · exact fun σ hσ => (hn σ hσ).trans (exp_le_exp.mpr (by linarith))

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Payload.Peel
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

structure Chips where
  C : Type
  [finite : Fintype C]
  bucket : ℝ → ℂ → C
  close {w x y} (hx : ‖x‖ ≤ exp w) (hy : ‖y‖ ≤ exp w)
    (e : bucket w x = bucket w y) : ‖x-y‖ ≤ exp (w-1)

instance cabLaunchInst0735x1 : (fun {t : Sort _} (_ : t) => t) (@Chips.finite) := @Chips.finite

lemma has_chips : Nonempty Chips := by
  classical
  obtain ⟨s, -, hs, hall⟩ := (isCompact_closedBall (0 : ℂ) 1).finite_cover_balls
    (show 0 < exp (-1)/2 by positivity)
  simp only [Set.subset_def, Metric.mem_closedBall, dist_zero_right,
    Set.mem_iUnion, exists_prop, Metric.mem_ball] at hall
  obtain ⟨c₀, hc₀, -⟩ := hall 0 (by simp)
  have h (w : ℝ) (x : ℂ) :
      ∃ c : s, ‖x‖ ≤ exp w → dist ((exp w)⁻¹ • x) c < exp (-1)/2 := by
    by_cases hx : ‖x‖ ≤ exp w
    · obtain ⟨c, h, h'⟩ := hall ((exp w)⁻¹ • x) (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (exp_pos _), mul_one]
        exact hx)
      exact ⟨⟨c, h⟩, fun _ => h'⟩
    · exact ⟨⟨c₀, hc₀⟩, fun h => False.elim (hx h)⟩
  choose f hf using h
  let := hs.fintype
  refine ⟨⟨s, f, ?_⟩⟩
  intro w x y hx hy e
  rw [sub_eq_add_neg w, exp_add, ← inv_mul_le_iff₀ (exp_pos _)]
  have hh := dist_triangle_right ((exp w)⁻¹ • x) ((exp w)⁻¹ • y) (f w y)
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at hh
  apply hh.trans
  have := hf w x hx
  rw [e] at this
  exact (add_le_add this.le (hf w y hy).le).trans_eq (add_halves _)

def chips := has_chips.some

def Chip (z : Zoom K) := Bool × Bool × ({σ : Arch K // z.active σ} → chips.C)

noncomputable instance [NumberField K] (z : Zoom K) : Fintype (Chip z) := by unfold Chip; exact Fintype.ofFinite _

lemma focus_count [NumberField K] (σ : Arch K) :
    Fintype.card (Chip (.focus σ)) = 4 * Fintype.card chips.C := by
  classical
  rw [← Nat.card_eq_fintype_card]
  simp [Chip, Zoom.active, Nat.card_eq_fintype_card]
  ring

lemma zoom_sub {z : Zoom K} {x y : K}
    (hx : z.integral x) (hy : z.integral y) : z.integral (x-y) := by
  cases z with
  | focus => exact Half.sub hx hy
  | wide =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x'-y', rfl⟩

lemma zoom_zero (z : Zoom K) (w : ℝ) : z.Bound w 0 := by
  constructor
  · cases z
    · exact ⟨0, rfl⟩
    · exact Half.zero
  · intros
    rw [map_zero, norm_zero]
    exact (exp_pos _).le

lemma peel_one (z : Zoom K) (w : ℝ) (p : K) :
    ∃ (tag : K → Chip z) (c : Chip z → K),
      (∀ i, z.Bound w (c i)) ∧
      ∀ x, z.Bound w x →
        z.Bound (w-1) (x - c (tag x)) ∧
        (x = 0 ∨ x = p → x - c (tag x) = 0) := by
  classical
  let tag : K → Chip z := fun x =>
    (decide (x = 0), decide (x = p), fun σ => chips.bucket w (σ.1 x))
  have h i : ∃ y, z.Bound w y ∧ ((∃ x, z.Bound w x ∧ tag x = i) → tag y = i) := by
    by_cases h : ∃ x, z.Bound w x ∧ tag x = i
    · obtain ⟨x,bx,tx⟩ := h
      exact ⟨x, bx, fun _ => tx⟩
    · exact ⟨0, zoom_zero .., fun a => False.elim (h a)⟩
  choose c hc ht using h
  refine ⟨tag, c, hc, ?_⟩
  intro x hx
  let y := c (tag x)
  have hy : z.Bound w y := hc _
  have e : tag x = tag y := (ht _ ⟨x, hx, rfl⟩).symm
  simp only [tag, Chip, Prod.mk.injEq, decide_eq_decide] at e
  refine ⟨⟨zoom_sub hx.integral hy.integral, fun σ hσ => ?_⟩, ?_⟩
  · rw [map_sub]
    exact chips.close (hx.norm σ hσ) (hy.norm σ hσ) (congrFun e.2.2 ⟨σ,hσ⟩)
  · rw [sub_eq_zero]
    rintro (h|h)
    · exact h.trans (e.1.mp h).symm
    · exact h.trans (e.2.1.mp h).symm

structure Strip (z : Zoom K) (n : ℕ) (w : ℝ) where
  c : Fin n → Chip z → K
  tag : Fin n → K → Chip z
  size i j : z.Bound (w-i.val) (c i j)

namespace Strip

variable {z : Zoom K} {w : ℝ} {n : ℕ}

def error (s : Strip z n w) (x : K) : K :=
  x - ∑ i, s.c i (s.tag i x)

lemma peel (z : Zoom K) (w : ℝ) (p : Fin n → K) :
    ∃ s : Strip z n w, ∀ x, z.Bound w x →
      z.Bound (w-n) (s.error x) ∧ (∀ i, x = p i → s.error x = 0) := by
  induction n with
  | zero =>
    let s : Strip z 0 w := ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩
    exact ⟨s, fun x hx => ⟨by simpa [error], fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (fun i => p i.castSucc)
    obtain ⟨t,c,hc,ht⟩ := peel_one z (w-n) (s.error (p (Fin.last n)))
    let s' : Strip z (n+1) w :=
      { c := Fin.lastCases c s.c
        tag := Fin.lastCases (t ∘ s.error) s.tag
        size := by
          intro i j
          induction i using Fin.lastCases
          · simpa using hc j
          · simpa using s.size _ j }
    refine ⟨s', fun x hx => ?_⟩
    have : s'.error x = s.error x - c (t (s.error x)) := by
      rw [error, Fin.sum_univ_castSucc, ← sub_sub]
      simp [s', error]
    rw [this, Nat.cast_succ, ← sub_sub]
    obtain ⟨b,e⟩ := hs x hx
    obtain ⟨b',e'⟩ := ht _ b
    refine ⟨b', fun i => ?_⟩
    induction i using Fin.lastCases
    · exact fun h => e' (.inr (congrArg _ h))
    · exact fun h => e' (.inl (e _ h))

open scoped Classical in
def bit (s : Strip z n w) (i : Fin n) (j : Chip z) (x : K) : ℤ :=
  if j = s.tag i x then 1 else 0

lemma bits (s : Strip z n w) (i j x) : s.bit i j x = 0 ∨ s.bit i j x = 1 := by
  unfold bit
  split <;> simp

lemma repr [NumberField K] (s : Strip z n w) {x : K} (h : s.error x = 0) :
    ∑ i, ∑ j, s.c i j * s.bit i j x = x := by
  classical
  rw [error, sub_eq_zero] at h
  simpa [bit] using h.symm

end Strip

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Payload.Residue
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

variable [NumberField K]

omit [NumberField K] in
lemma har_pow (σ : Arch K) (k : ℕ) (x : 𝓞 K) :
    har σ (2^k * x) = (2:ℝ)^k * har σ x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, two_mul, map_add, ih, pow_succ]; ring

def residues (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  Ideal.span ({2^k} : Set (𝓞 K))

def Parcel (K : Type) [Field K] [NumberField K] (k : ℕ) :=
  𝓞 K ⧸ residues K k

namespace Parcel

variable {k : ℕ}

lemma count : Nat.card (Parcel K k) = (2^k)^(finrank ℚ K) := by
  change Submodule.cardQuot (residues K k) = _
  rw [← Ideal.absNorm_apply]
  simpa [residues, RingOfIntegers.rank] using
    Ideal.absNorm_span_natCast (S := 𝓞 K) (2^k)

instance : Finite (Parcel K k) := Nat.finite_of_card_ne_zero (by rw [count]; positivity)
instance : Nonempty (Parcel K k) := by unfold Parcel; infer_instance

lemma small (s : Parcel K k) :
    ∃ p : 𝓞 K, Ideal.Quotient.mk (residues K k) p = s ∧
      ∀ σ : Arch K, ‖σ p‖ ≤ 2^k * HR.rad K := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨y, hy⟩ := HR.exists_har_close (fun σ => har σ x / 2^k)
  refine ⟨x - 2^k*y, Eq.trans ?_ hx, ?_⟩
  · apply Ideal.Quotient.eq.mpr
    rw [residues, Ideal.mem_span_singleton]
    exact ⟨-y, by ring⟩
  suffices h : ∀ σ, |har σ (x - 2^k*y)| ≤ 2^k * HR.rad K from
    fun σ => norm_le_har (h σ) (h _)
  intro σ
  rw [map_sub, har_pow, abs_sub_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hy σ) (by positivity))
  field_simp
  rw [abs_div, abs_of_pos (show 0 < (2:ℝ)^k by positivity),
    mul_div_cancel₀ _ (by positivity)]

def val (s : Parcel K k) := (small s).choose

lemma size (s : Parcel K k) :
    ∀ σ : Arch K, ‖σ s.val‖ ≤ 2^k * HR.rad K :=
  (small s).choose_spec.2

lemma recover (s t : Parcel K k) (h : 2^k ∣ s.val - t.val) : s = t :=
  (small s).choose_spec.1.symm.trans ((Ideal.Quotient.eq.mpr
    (Ideal.mem_span_singleton.mpr h)).trans (small t).choose_spec.1)

end Parcel

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Lattice

-- OAI.NumberTheory.RankCircuits.Analytic.Zeta.Pr
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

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

local instance cabLaunchInst0343x1 : (fun {t : Sort _} (_ : t) => t) (@iiCancel) := @iiCancel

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

end OAI.NumberTheory.RankCircuits.Zeta
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Payload.Mix
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

variable [NumberField K]

open scoped Topology Classical

lemma pulse (v : Row K) :
    ∃ h : ℕ → K, (∀ n, Half (h n)) ∧ ∀ σ : Arch K,
      Tendsto (fun n => σ (h n)) atTop (𝓝 (if row σ = v then 1 else 0)) := by
  let target (n : ℕ) (σ) := if row σ = v then (2:ℝ)^n else 0
  let y (n : ℕ) : 𝓞 K := HR.approx (target n)
  refine ⟨fun n => y n / (2:K)^n, fun n => ⟨n, y n, mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num))⟩, ?_⟩
  intro σ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℝ) by norm_num)).const_div_atTop (HR.rad K))
  intro n
  let z : 𝓞 K := if row σ = v then 1 else 0
  have bound (τ : Arch K) (ht : row τ = row σ) :
      |har τ (y n - 2^n*z)| ≤ HR.rad K := by
    have e : (2:ℝ)^n * har τ z = target n τ := by
      dsimp [z, target]
      rw [ht]
      split <;> simp [har_def, hart_def]
    rw [map_sub, har_pow, e]
    exact HR.approx_close _ _
  have h := norm_le_har (bound σ rfl) (bound _ (row_star _))
  have e : σ z = if row σ = v then 1 else 0 := by
    unfold z
    split <;> simp
  rw [← e, map_div₀, map_pow, map_ofNat, div_sub' (pow_ne_zero _ (by norm_num)), norm_div,
    norm_pow, Complex.norm_ofNat]
  gcongr
  change ‖σ ((y n : K) - 2^n*z)‖ ≤ _ at h
  simpa [map_ofNat] using h

lemma partition :
    ∃ h : ℕ → Row K → K, (∀ n, ∑ v, h n v = 1) ∧ (∀ n v, Half (h n v)) ∧
      ∀ (σ : Arch K) v, Tendsto (fun n => σ (h n v)) atTop (𝓝 (if row σ = v then 1 else 0)) := by
  choose p hp ht using (pulse (K := K))
  obtain ⟨r⟩ := (inferInstance : Nonempty (Row K))
  let fixup n := 1 - ∑ v, p v n
  have hfix n : Half (fixup n) := Half.one.sub (Half.sum (fun v _ => hp v n))
  refine ⟨fun n v => p v n + if v = r then fixup n else 0, fun n => ?_, fun n v => ?_, ?_⟩
  · simp [Finset.sum_add_distrib, fixup]
  · apply (hp v n).add
    split
    · exact hfix n
    · exact Half.zero
  intro σ v
  have hlim : Tendsto (fun n => σ (fixup n)) atTop (𝓝 0) := by
    simpa [fixup] using
      (tendsto_finsetSum Finset.univ (fun v _ => ht v σ)).const_sub 1
  by_cases hv : v = r
  · simpa [hv] using (ht v σ).add hlim
  · simpa [hv] using ht v σ

lemma mix {I : Type} [Finite I] (x : I → Row K → K)
    (hx : ∀ i v, Half (x i v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Row K → K, ∑ v, h v = 1 ∧
      (∀ i (σ : Arch K), ‖σ (∑ v, h v * x i v)‖ ≤ ‖σ (x i (row σ))‖ + ε) ∧
      ∀ᶠ k : ℕ in atTop, ∀ i, ∃ y : 𝓞 K, 2^k * (∑ v, h v * x i v) = (y : K) := by
  obtain ⟨h, sum, half, ht⟩ := partition (K := K)
  have good : ∀ᶠ n in atTop, ∀ i (σ : Arch K),
      ‖σ (∑ v, h n v * x i v)‖ ≤ ‖σ (x i (row σ))‖ + ε := by
    refine eventually_all.mpr (fun i => eventually_all.mpr fun σ => ?_)
    have hl : Tendsto (fun n => σ (∑ v, h n v * x i v)) atTop (𝓝 (σ (x i (row σ)))) := by
      simpa using tendsto_finsetSum Finset.univ (fun v _ => (ht σ v).mul_const (σ (x i v)))
    exact hl.norm.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))
  obtain ⟨n, hn⟩ := good.exists
  exact ⟨h n, sum n, hn, eventually_all.mpr fun i =>
    (Half.sum (fun v _ => (half n v).mul (hx i v))).eventually⟩

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end

-- OAI.NumberTheory.RankCircuits.Sharp.Payload.Supply
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]

lemma geometric (n : ℕ) (b : ℝ) {h : ℝ} (hh : 0 < h) :
    ∑ i : Fin n, exp (b - i.val / h) ≤ (1+h) * exp b := by
  induction n generalizing b with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_div, sub_zero, add_mul, one_mul]
    refine add_le_add le_rfl (le_trans ?_ ((ih (b-1/h)).trans ?_))
    · exact (Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring_nf).le
    rw [exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _), mul_right_comm h]
    gcongr
    have := Real.add_one_le_exp (1/h)
    field_simp at this
    linarith

def charge (H : ℝ) (N : ℕ) : ℝ :=
  1 + (H+1) * (N * (1+(H+1)))

lemma charged {H : ℝ} (hH : 0 < H) (N) : 1 ≤ charge H N :=
  le_add_of_nonneg_right (by positivity)

lemma supply [NumberField K] {H : ℝ} (hH : 0 < H) (z : Zoom K) :
    Digitizes z H (charge H (Fintype.card (Chip z))) := by
  intro w S
  let e := (Fintype.equivFin S).symm
  let n := Fintype.card S
  obtain ⟨s, hs⟩ := Strip.peel z w (fun i => e i)
  let N := Fintype.card (Chip z)
  let p : ℝ := N * (1+(H+1))
  let fee (x : Fin n × Chip z) := p + x.1.val / (H+1)
  have total : ∑ x, exp (-fee x) ≤ 1 := by
    simp only [Fintype.sum_prod_type, fee, neg_add, ← sub_eq_add_neg, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (geometric n (-p) (show 0 < H+1 by positivity))
      (Nat.cast_nonneg N)).trans
    rw [← mul_assoc, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p)
  refine ⟨{
    I := Fin n × Chip z
    bit := fun x => s.bit x.1 x.2
    bits := fun _ => s.bits _ _
    coeff := fun x => s.c x.1 x.2
    integral := fun _ => (s.size ..).integral
    repr := ?_
    cost := fee
    nonneg := fun _ => by dsimp [fee,p]; positivity
    total := total
    weighted := ?_ }⟩
  · intro x hx hb
    rw [Fintype.sum_prod_type]
    apply s.repr
    apply (hs x hb).2 (e.symm ⟨x, hx⟩)
    simp
  · intro σ hσ
    apply le_trans _ (mul_le_of_le_one_right (exp_pos _).le total)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply (mul_le_mul_of_nonneg_right ((s.size x.1 x.2).norm σ hσ) (exp_pos _).le).trans
    rw [← exp_add, ← exp_add, exp_le_exp]
    change _ ≤ 1 + (H+1)*p + w + -fee x
    unfold fee
    field_simp
    linarith

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder

open Payload

theorem digitSupply : DigitSupply := by
  intro H hH
  have hH' : 0 < H := by linarith
  refine ⟨charge H (4 * Fintype.card chips.C), charged hH' _, ?_⟩
  intro K _ _ _ _
  refine ⟨fun σ => ?_, ⟨_, charged hH' _, supply hH' .wide⟩⟩
  rw [← focus_count σ]
  exact supply hH' (.focus σ)

end OAI.NumberTheory.RankCircuits.Sharp.Encoder
end
end
