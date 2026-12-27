import Mathlib

/-!
# Recovering binary factors from rational divisor scores

A sufficient criterion for the questions of Sil (MathOverflow 339137)
and Letac, also formulated in Green problem 28. For related approaches
see Ghidelli, arXiv:2209.09843, Theorem 1.2, Schubr, Theorem 7.2,
DOI 10.5281/zenodo.25139223, and Iansen, Theorems 5, 6 and 24,
DOI 10.5281/zenodo.25336237. The argument below does not assume
any result of these papers or any particular Galois group.
-/

/-!
# Additive tests for allocating polynomial factors

For P built out of factors of C, its logarithmic derivative times XC
is a polynomial. We keep this as an identity of polynomials, avoiding
formal expansions. A single coefficient gives an additive functional
for which complementary extremizers must be coprime.
-/

namespace DiceLift

open Polynomial

/-- Both monic factors have coefficients in the same finite Galois extension. -/
theorem lift_factors {C : ℚ[X]} {A B : ℝ[X]} (hC : C.Monic) (hA : A.Monic)
    (hB : B.Monic) (h : A * B = C.map (algebraMap ℚ ℝ)) :
    ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      ∃ P Q : L[X], P.map (algebraMap L ℂ) = A.map (algebraMap ℝ ℂ) ∧
        Q.map (algebraMap L ℂ) = B.map (algebraMap ℝ ℂ) := by
  let L := IntermediateField.adjoin ℚ (C.rootSet ℂ)
  have : IsSplittingField ℚ L C :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L C
  have hG : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField C⟩
  have lift (T : ℝ[X]) (ht : T.Monic) (hd : T ∣ A * B) :
      ∃ P : L[X], P.map (algebraMap L ℂ) = T.map (algebraMap ℝ ℂ) := by
    have hd' := Polynomial.map_dvd (algebraMap ℝ ℂ) hd
    rw [h, map_map, ← IsScalarTower.algebraMap_eq] at hd'
    rw [← mem_lifts]
    apply (IsAlgClosed.splits _).mem_lift_of_roots_mem_range (ht.map _)
    intro z hz
    have hz' : z ∈ C.rootSet ℂ := by
      rw [mem_rootSet, ← mem_aroots]
      exact Multiset.mem_of_le (roots.le_of_dvd (hC.map _).ne_zero hd') hz
    exact ⟨⟨z, IntermediateField.subset_adjoin ℚ _ hz'⟩, rfl⟩
  obtain ⟨P, hP⟩ := lift A hA (dvd_mul_right _ _)
  obtain ⟨Q, hQ⟩ := lift B hB (dvd_mul_left _ _)
  exact ⟨L, inferInstance, hG, P, Q, hP, hQ⟩

/-- A Galois-invariant polynomial descends coefficientwise to the rationals. -/
theorem descend {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (P : L[X]) (h : ∀ σ : L ≃ₐ[ℚ] L, P.map σ.toAlgHom.toRingHom = P) :
    ∃ R : ℚ[X], R.map (algebraMap ℚ L) = P := by
  rw [← mem_lifts, lifts_iff_coeff_lifts]
  intro n
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  exact (coeff_map σ.toAlgHom.toRingHom n (p := P)).symm.trans
    (congrArg (fun Q : L[X] => Q.coeff n) (h σ))

end DiceLift

namespace DiceScore
open Polynomial
variable {K : Type*} [Field K]

def Has (C P : Polynomial K) (d : ℕ) (z : K) : Prop :=
  ∃ H : Polynomial K, H * P = X * derivative P * C ∧ H.coeff d = z

variable {C P Q : Polynomial K} {d : ℕ} {a b : K}

theorem Has.unique (ha : Has C P d a) (hb : Has C P d b) (hp : P ≠ 0) : a = b := by
  obtain ⟨F,hF,rfl⟩ := ha
  obtain ⟨G,hG,rfl⟩ := hb
  rw [mul_right_cancel₀ hp (hF.trans hG.symm)]

theorem pair (h : P * Q = C) (d : ℕ) : Has C P d ((X * derivative P * Q).coeff d) := by
  refine ⟨_, ?_, rfl⟩
  rw [← h]
  ring

lemma pair_weight (h : P * Q = C) (T : Polynomial K) (d : ℕ) :
    Has (C*T) P d ((X * derivative P * Q * T).coeff d) := by
  rw [mul_assoc (X * _) Q T]
  exact pair (by rw [← mul_assoc, h]) d

theorem Has.mul (ha : Has C P d a) (hb : Has C Q d b) : Has C (P*Q) d (a+b) := by
  obtain ⟨F,hF,rfl⟩ := ha
  obtain ⟨G,hG,rfl⟩ := hb
  refine ⟨F+G,?_,coeff_add ..⟩
  rw [derivative_mul]
  linear_combination Q*hF + P*hG

theorem Has.map {L : Type*} [Field L] (ha : Has C P d a) (f : K →+* L) :
    Has (C.map f) (P.map f) d (f a) := by
  obtain ⟨F,hF,rfl⟩ := ha
  refine ⟨F.map f, ?_, coeff_map ..⟩
  rw [← Polynomial.map_mul, hF, Polynomial.map_mul, Polynomial.map_mul, map_X,
    derivative_map]

theorem one (C : Polynomial K) (d : ℕ) : Has C 1 d 0 :=
  ⟨0, by simp, by simp⟩

theorem aggregate {ι : Type*} (s : Finset ι) (F : ι → Polynomial K) (f : ι → K)
    (h : ∀ i ∈ s, Has C (F i) d (f i)) :
    Has C (∏ i ∈ s, F i) d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one C d
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

def Test (R W : Polynomial ℚ) (d : ℕ) : Prop :=
  ∀ F H : Polynomial ℚ, F.Monic → Irreducible F → F * H = R →
    (X * derivative F * H * W).coeff d ∈ Set.Icc 0 (F.natDegree : ℚ)

variable {R W U V : Polynomial ℚ} {n : ℕ}

lemma score_prime (ht : Test R W d) (hm : U.Monic) (hi : Irreducible U) (hu : U ∣ R^n) :
    ∃ a : ℚ, Has (R * W) U d a ∧ a ∈ Set.Icc 0 (U.natDegree : ℚ) := by
  obtain ⟨H,hH⟩ := hi.prime.dvd_of_dvd_pow hu
  exact ⟨_, pair_weight hH.symm W d, ht U H hm hi hH.symm⟩

/-- A local check on the irreducible divisors extends to every divisor of
every power, even when the same irreducible occurs many times. -/
theorem bounds {U : Polynomial ℚ} (ht : Test R W d) (hm : U.Monic) (hu : U ∣ R^n) :
    ∃ a : ℚ, Has (R * W) U d a ∧ a ∈ Set.Icc 0 (U.natDegree : ℚ) := by
  by_cases he : IsUnit U
  · rw [hm.isUnit_iff.mp he]
    exact ⟨0, one (R*W) d, by simp⟩
  obtain ⟨F,hF,hI,hFU⟩ := exists_monic_irreducible_factor U he
  obtain ⟨a,ha,h₁,h₂⟩ := score_prime ht hF hI (hFU.trans hu)
  obtain ⟨T,rfl⟩ := hFU
  have hT := hF.of_mul_monic_left hm
  have hd : 0 < F.natDegree := hF.natDegree_pos.mpr
    fun h => hI.not_isUnit (hF.isUnit_iff.mpr h)
  have hsmall : T.natDegree < (F*T).natDegree := by rw [hF.natDegree_mul hT]; omega
  obtain ⟨b,hb,h₃,h₄⟩ := bounds ht hT ((dvd_mul_left T F).trans hu)
  refine ⟨a+b, ha.mul hb, add_nonneg h₁ h₃, ?_⟩
  rw [hF.natDegree_mul hT,Nat.cast_add]
  exact add_le_add h₂ h₄
termination_by U.natDegree

/-- Complementary extreme scores force coprimality over the ground field. -/
theorem disjoint (ht : Test R W d) (hu : U ∣ R^n) (hv : V ∣ R^n)
    (hm : U.Monic) (hn : V.Monic) (top : Has (R * W) U d (U.natDegree : ℚ))
    (bot : Has (R * W) V d 0) : IsCoprime U V := by
  apply IsRelPrime.isCoprime
  intro W wu wv
  by_contra hw
  obtain ⟨F,hF,hI,fw⟩ := exists_monic_irreducible_factor W hw
  obtain ⟨a,ha,lo,hi⟩ := score_prime ht hF hI ((fw.trans wu).trans hu)
  obtain ⟨Y,rfl⟩ := fw.trans wu
  obtain ⟨Z,rfl⟩ := fw.trans wv
  have hY := hF.of_mul_monic_left hm
  have hZ := hF.of_mul_monic_left hn
  obtain ⟨b,hb,_,hy⟩ := bounds ht hY ((dvd_mul_left Y F).trans hu)
  obtain ⟨c,hc,hz,_⟩ := bounds ht hZ ((dvd_mul_left Z F).trans hv)
  have htop := top.unique (ha.mul hb) hm.ne_zero
  have hbot := bot.unique (ha.mul hc) hn.ne_zero
  rw [hF.natDegree_mul hY,Nat.cast_add] at htop
  have hd := hF.natDegree_pos.mpr (fun h => hI.not_isUnit (hF.isUnit_iff.mpr h))
  have hp : 0 < (F.natDegree : ℚ) := by exact_mod_cast hd
  linarith

variable {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]

open scoped Classical

noncomputable def orbit (A : L[X]) : L[X] :=
  ∏ σ : (L ≃ₐ[ℚ] L), A.map σ.toAlgHom.toRingHom

omit [FiniteDimensional ℚ L] in
lemma rat_fixed (σ : (L ≃ₐ[ℚ] L)) (T : ℚ[X]) : (T.map (algebraMap ℚ L)).map σ.toAlgHom.toRingHom = T.map (algebraMap ℚ L) := by
  ext j
  rw [coeff_map, coeff_map]
  exact σ.commutes _

lemma orbit_fixed (A : L[X]) (σ : (L ≃ₐ[ℚ] L)) :
    (orbit A).map σ.toAlgHom.toRingHom = orbit A := by
  unfold orbit
  rw [Polynomial.map_prod]
  apply Fintype.prod_equiv (Equiv.mulLeft σ)
  intro τ
  rw [map_map]
  rfl

lemma orbit_monic {A : L[X]} (ha : A.Monic) : (orbit A).Monic :=
  monic_prod_of_monic _ _ fun _ _ => ha.map _

lemma conjugate_dvd (A : L[X]) (σ : (L ≃ₐ[ℚ] L)) : A.map σ.toAlgHom.toRingHom ∣ orbit A :=
  Finset.dvd_prod_of_mem (fun τ : (L ≃ₐ[ℚ] L) => A.map τ.toAlgHom.toRingHom) (Finset.mem_univ σ)

lemma self_dvd (A : L[X]) : A ∣ orbit A := by
  have h := conjugate_dvd A 1
  convert h using 1
  ext
  rw [coeff_map]
  rfl

variable {A B : L[X]}

lemma orbit_pair (h : A*B = R.map (algebraMap ℚ L)) :
    orbit A * orbit B = (R.map (algebraMap ℚ L))^Fintype.card (L ≃ₐ[ℚ] L) := by
  unfold orbit
  rw [← Finset.prod_mul_distrib]
  simp_rw [← Polynomial.map_mul, h, rat_fixed]
  simp

lemma orbit_top (ha : A.Monic) (h : Has (R.map (algebraMap ℚ L)) A d (A.natDegree : L)) :
    Has (R.map (algebraMap ℚ L)) (orbit A) d ((orbit A).natDegree : L) := by
  unfold orbit
  rw [natDegree_prod_of_monic _ _ (fun _ _ => ha.map _), Nat.cast_sum]
  apply aggregate
  intro σ _
  rw [ha.natDegree_map]
  have hs := h.map σ.toAlgHom.toRingHom
  rwa [rat_fixed, map_natCast] at hs

lemma orbit_bot (h : Has (R.map (algebraMap ℚ L)) B d 0) : Has (R.map (algebraMap ℚ L)) (orbit B) d 0 := by
  have hb : ∀ σ : (L ≃ₐ[ℚ] L), Has (R.map (algebraMap ℚ L)) (B.map σ.toAlgHom.toRingHom) d 0 := by
    intro σ
    have hs := h.map σ.toAlgHom.toRingHom
    rwa [rat_fixed, map_zero] at hs
  simpa [orbit] using aggregate Finset.univ (fun σ : (L ≃ₐ[ℚ] L) => B.map σ.toAlgHom.toRingHom)
    (fun _ => (0 : L)) (fun σ _ => hb σ)

variable [IsGalois ℚ L]

theorem separated (ht : Test R W d) (ha : A.Monic) (hb : B.Monic)
    (h : A * B = R.map (algebraMap ℚ L)) (top : Has ((R * W).map (algebraMap ℚ L)) A d (A.natDegree : L))
    (bot : Has ((R * W).map (algebraMap ℚ L)) B d 0) : IsCoprime (orbit A) (orbit B) := by
  obtain ⟨U,hU⟩ := DiceLift.descend (orbit A) (orbit_fixed A)
  obtain ⟨V,hV⟩ := DiceLift.descend (orbit B) (orbit_fixed B)
  have huv : U * V = R^Fintype.card (L ≃ₐ[ℚ] L) := by
    apply Polynomial.map_injective (algebraMap ℚ L) (algebraMap ℚ L).injective
    rw [Polynomial.map_mul, Polynomial.map_pow, hU, hV, orbit_pair h]
  have hm : U.Monic := (monic_map_iff (f := (algebraMap ℚ L))).mp (hU.symm ▸ orbit_monic ha)
  have hn : V.Monic := (monic_map_iff (f := (algebraMap ℚ L))).mp (hV.symm ▸ orbit_monic hb)
  have hu : U ∣ R^Fintype.card (L ≃ₐ[ℚ] L) := ⟨V, huv.symm⟩
  have hv : V ∣ R^Fintype.card (L ≃ₐ[ℚ] L) := ⟨U, by rw [← huv, mul_comm]⟩
  obtain ⟨a,ha',_⟩ := bounds ht hm hu
  obtain ⟨b,hb',_⟩ := bounds ht hn hv
  have haU := ha'.map (algebraMap ℚ L)
  have hbV := hb'.map (algebraMap ℚ L)
  rw [hU] at haU
  rw [hV] at hbV
  have ea : a = (U.natDegree : ℚ) := by
    apply (algebraMap ℚ L).injective
    rw [map_natCast, ← hm.natDegree_map (algebraMap ℚ L), hU]
    exact haU.unique (orbit_top ha top) (orbit_monic ha).ne_zero
  have eb : b = 0 := by
    apply (algebraMap ℚ L).injective
    rw [map_zero]
    exact hbV.unique (orbit_bot bot) (orbit_monic hb).ne_zero
  rw [ea] at ha'
  rw [eb] at hb'
  rw [← hU, ← hV]
  exact (disjoint ht hu hv hm hn ha' hb').map (mapRingHom (algebraMap ℚ L))

omit [IsGalois ℚ L] in
lemma fixed_of_separated (ha : A.Monic) (h : A * B = R.map (algebraMap ℚ L))
    (hc : IsCoprime (orbit A) (orbit B)) (σ : (L ≃ₐ[ℚ] L)) : A.map σ.toAlgHom.toRingHom = A := by
  have hx : A.map σ.toAlgHom.toRingHom * B.map σ.toAlgHom.toRingHom = A * B := by
    rw [← Polynomial.map_mul, h, rat_fixed]
  apply eq_of_monic_of_associated (ha.map _) ha
  apply dvd_dvd_iff_associated.mp
  constructor
  · have h₁ := (hc.of_isCoprime_of_dvd_left (conjugate_dvd A σ)).of_isCoprime_of_dvd_right
      (self_dvd B)
    apply h₁.dvd_of_dvd_mul_right
    rw [← hx]
    exact dvd_mul_right _ _
  · have h₂ := (hc.of_isCoprime_of_dvd_left (self_dvd A)).of_isCoprime_of_dvd_right
      (conjugate_dvd B σ)
    apply h₂.dvd_of_dvd_mul_right
    rw [hx]
    exact dvd_mul_right _ _

/-- Descent by one extremal coefficient. No positivity, separability of the
product polynomial or disjointness of splitting fields is required. -/
theorem descend_pair (ht : Test R W d) (ha : A.Monic) (hb : B.Monic)
    (h : A * B = R.map (algebraMap ℚ L)) (top : Has ((R * W).map (algebraMap ℚ L)) A d (A.natDegree : L))
    (bot : Has ((R * W).map (algebraMap ℚ L)) B d 0) :
    (∃ U : ℚ[X], U.map (algebraMap ℚ L) = A) ∧ (∃ V : ℚ[X], V.map (algebraMap ℚ L) = B) := by
  have hc := separated ht ha hb h top bot
  exact ⟨DiceLift.descend A (fixed_of_separated ha h hc),
    DiceLift.descend B (fixed_of_separated hb ((mul_comm _ _).trans h) hc.symm)⟩

end DiceScore

namespace DiceEndpoint

open Polynomial

variable {P Q : ℝ[X]}

/-- Multiplying the derivative by X weights each coefficient by its own index. -/
lemma coeff_weight (P : ℝ[X]) (i : ℕ) :
    (X * derivative P).coeff i = (i : ℝ) * P.coeff i := by
  cases i with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma weight_nonneg (hp : ∀ i, 0 ≤ P.coeff i) (i : ℕ) :
    0 ≤ (X * derivative P).coeff i := by
  rw [coeff_weight]
  exact mul_nonneg (Nat.cast_nonneg _) (hp i)

private lemma coeff_le_prod (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (h0 : Q.coeff 0 = 1) (k : ℕ) : P.coeff k ≤ (P * Q).coeff k := by
  rw [coeff_mul]
  have h := Finset.single_le_sum
    (f := fun x : ℕ × ℕ => P.coeff x.1 * Q.coeff x.2)
    (fun x _ => mul_nonneg (hp _) (hq _))
    (show (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k from
      Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero k))
  simpa only [h0, mul_one] using h

private lemma prod_le_one (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (k : ℕ) : (P * Q).coeff k ≤ 1 := by
  rcases hb k with h | h <;> simp [h]

/-- Every weighted convolution is bounded by the degree of the weighted factor. -/
theorem bounds (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) (k : ℕ) :
    0 ≤ (X * derivative P * Q).coeff k ∧
      (X * derivative P * Q).coeff k ≤ (P.natDegree : ℝ) := by
  constructor
  · rw [coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (weight_nonneg hp _) (hq _)
  calc
    _ ≤ (P.natDegree : ℝ) * (P * Q).coeff k := by
      rw [coeff_mul, coeff_mul P Q, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      rw [coeff_weight, mul_assoc]
      by_cases h : x.1 ≤ P.natDegree
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (mul_nonneg (hp _) (hq _))
      · simp [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)]
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (prod_le_one hb k)

/-- The monic endpoint uses the entire weight available at that coefficient. -/
theorem endpoint (hm : P.Monic) (h0 : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) :
    (X * derivative P * Q).coeff P.natDegree = (P.natDegree : ℝ) ∧
      (X * derivative Q * P).coeff P.natDegree = 0 := by
  have ha := coeff_le_prod (weight_nonneg hp) hq h0 P.natDegree
  rw [coeff_weight, hm.coeff_natDegree, mul_one] at ha
  have he := le_antisymm (bounds hp hq hb P.natDegree).2 ha
  refine ⟨he, ?_⟩
  have hs : X * derivative P * Q + X * derivative Q * P = X * derivative (P * Q) := by
    rw [derivative_mul]
    ring
  have hc := congrArg (fun R : ℝ[X] => R.coeff P.natDegree) hs
  rw [coeff_add, coeff_weight, he] at hc
  have hn := (bounds hq hp (by simpa only [mul_comm Q P] using hb) P.natDegree).1
  have hu := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) P.natDegree)
    (prod_le_one hb P.natDegree)
  linarith

/-- A monic rational factor of a binary monic polynomial has integer coefficients. -/
private lemma integer_coeff_of_rat (hm : P.Monic) (hn : Q.Monic)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (rp : ∃ p : ℚ[X], p.map (algebraMap ℚ ℝ) = P)
    (rq : ∃ q : ℚ[X], q.map (algebraMap ℚ ℝ) = Q) :
    ∀ i, ∃ z : ℤ, (z : ℝ) = P.coeff i := by
  obtain ⟨p, rfl⟩ := rp
  obtain ⟨q, rfl⟩ := rq
  have hp : p.Monic := monic_map_iff.mp hm
  have hq : q.Monic := monic_map_iff.mp hn
  have hv : p * q ∈ lifts (algebraMap ℤ ℚ) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    have hi := hb i
    rw [← Polynomial.map_mul, coeff_map] at hi
    rcases hi with h | h
    · exact ⟨0, (algebraMap ℚ ℝ).injective (by rw [map_zero, map_zero, h])⟩
    · exact ⟨1, (algebraMap ℚ ℝ).injective (by rw [map_one, map_one, h])⟩
  obtain ⟨f, hf⟩ := (mem_lifts _).mp hv
  have hfmon : f.Monic := by
    apply IsFractionRing.injective ℤ ℚ
    rw [← leadingCoeff_map_of_injective (IsFractionRing.injective ℤ ℚ), hf, map_one]
    exact (hp.mul hq).leadingCoeff
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hfmon
    (show p ∣ f.map (algebraMap ℤ ℚ) by rw [hf]; exact dvd_mul_right p q)
  rw [hp.leadingCoeff, C_1, mul_one] at hg
  intro i
  refine ⟨g.coeff i, ?_⟩
  rw [← hg, coeff_map, coeff_map]
  simp

private lemma binary_factor (hm : P.Monic) (hn : Q.Monic) (hQ : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (rp : ∃ p : ℚ[X], p.map (algebraMap ℚ ℝ) = P)
    (rq : ∃ q : ℚ[X], q.map (algebraMap ℚ ℝ) = Q) (i : ℕ) :
    P.coeff i = 0 ∨ P.coeff i = 1 := by
  obtain ⟨z, hz⟩ := integer_coeff_of_rat hm hn hb rp rq i
  have hlo : 0 ≤ z := by exact_mod_cast hz.symm ▸ hp i
  have hhi : z ≤ 1 := by
    have hz' : (z : ℝ) ≤ 1 := hz.le.trans
      ((coeff_le_prod hp hq hQ i).trans (prod_le_one hb i))
    exact_mod_cast hz'
  rw [← hz]
  exact_mod_cast (show z = 0 ∨ z = 1 by omega)

/-- For rational factors the Gauss lemma and positivity force both factors to be binary. -/
theorem binary_of_rat (hm : P.Monic) (hn : Q.Monic)
    (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1)
    (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (rp : ∃ p : ℚ[X], p.map (algebraMap ℚ ℝ) = P)
    (rq : ∃ q : ℚ[X], q.map (algebraMap ℚ ℝ) = Q) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧ (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) := by
  exact ⟨binary_factor hm hn hQ hp hq hb rp rq,
    binary_factor hn hm hP hq hp (by simpa only [mul_comm Q P] using hb) rq rp⟩

end DiceEndpoint

namespace DiceScore
open Polynomial
variable {R W : ℚ[X]} {P Q : ℝ[X]} {d : ℕ}

lemma rational_via {L : IntermediateField ℚ ℂ} {A : L[X]}
    (ha : A.map (algebraMap L ℂ) = P.map (algebraMap ℝ ℂ))
    (hu : ∃ U : ℚ[X], U.map (algebraMap ℚ L) = A) :
    ∃ U : ℚ[X], U.map (algebraMap ℚ ℝ) = P := by
  obtain ⟨U,rfl⟩ := hu
  refine ⟨U, Polynomial.map_injective _ (algebraMap ℝ ℂ).injective ?_⟩
  rw [map_map, ← IsScalarTower.algebraMap_eq]
  rwa [map_map, ← IsScalarTower.algebraMap_eq] at ha

lemma moment_via {L : IntermediateField ℚ ℂ} {A B : L[X]} {z : ℚ}
    (ha : A.map (algebraMap L ℂ) = P.map (algebraMap ℝ ℂ))
    (hb : B.map (algebraMap L ℂ) = Q.map (algebraMap ℝ ℂ))
    (hm : (X * derivative P * Q * W.map (algebraMap ℚ ℝ)).coeff d = algebraMap ℚ ℝ z) :
    (X * derivative A * B * W.map (algebraMap ℚ L)).coeff d = algebraMap ℚ L z := by
  apply (algebraMap L ℂ).injective
  rw [← coeff_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_X, ← derivative_map,
    ha, hb, derivative_map, ← map_X (algebraMap ℝ ℂ), ← Polynomial.map_mul,
    ← Polynomial.map_mul, map_map, ← IsScalarTower.algebraMap_eq,
    IsScalarTower.algebraMap_eq ℚ ℝ ℂ, ← map_map, ← Polynomial.map_mul, coeff_map, hm, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

theorem rational_of_endpoints (ht : Test R W d) (hm : P.Monic)
    (hn : Q.Monic) (h : P * Q = R.map (algebraMap ℚ ℝ))
    (top : (X * derivative P * Q * W.map (algebraMap ℚ ℝ)).coeff d = (P.natDegree : ℝ))
    (bot : (X * derivative Q * P * W.map (algebraMap ℚ ℝ)).coeff d = 0) :
    (∃ U : ℚ[X], U.map (algebraMap ℚ ℝ) = P) ∧
      (∃ V : ℚ[X], V.map (algebraMap ℚ ℝ) = Q) := by
  have hr : R.Monic := (monic_map_iff (f := algebraMap ℚ ℝ)).mp (h ▸ hm.mul hn)
  obtain ⟨L,hfin,hgal,A,B,hA,hB⟩ := DiceLift.lift_factors hr hm hn h
  have ha : A.Monic := (monic_map_iff (f := algebraMap L ℂ)).mp (hA.symm ▸ hm.map _)
  have hb : B.Monic := (monic_map_iff (f := algebraMap L ℂ)).mp (hB.symm ▸ hn.map _)
  have eqd : A.natDegree = P.natDegree := by
    rw [← ha.natDegree_map (algebraMap L ℂ), hA, hm.natDegree_map]
  have he : A * B = R.map (algebraMap ℚ L) := by
    apply Polynomial.map_injective _ (algebraMap L ℂ).injective
    rw [Polynomial.map_mul, hA, hB, ← Polynomial.map_mul, h, map_map, map_map,
      ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  have ta := pair_weight he (W.map (algebraMap ℚ L)) d
  have tb := pair_weight ((mul_comm _ _).trans he) (W.map (algebraMap ℚ L)) d
  rw [← Polynomial.map_mul, moment_via (W := W) (z := (P.natDegree : ℚ)) hA hB (by rwa [map_natCast]), map_natCast] at ta
  rw [← Polynomial.map_mul, moment_via (W := W) (z := 0) hB hA (by rwa [map_zero]), map_zero] at tb
  obtain ⟨a,b⟩ := descend_pair ht ha hb he (by rwa [eqd]) tb
  exact ⟨rational_via hA a, rational_via hB b⟩

/-- A polynomial supported in the missing rows of the product can be
added to either endpoint computation with no effect. -/
def Mask (R Z : ℚ[X]) (N : ℕ) : Prop :=
  ∀ i j : ℕ, i + j = N → R.coeff i = 0 ∨ Z.coeff j = 0

/-- An affine combination of the two endpoints, with an arbitrary mask. -/
noncomputable def probe (d b : ℕ) (t : ℚ) (Z : ℚ[X]) : ℚ[X] :=
  X^b * C (1-t) - X^d * C t + C t + Z

variable {Z : ℚ[X]} {N : ℕ}

lemma mask_zero (hz : Mask R Z N) (h0 : ∀ i, R.coeff i = 0 → P.coeff i = 0) :
    (P * Z.map (algebraMap ℚ ℝ)).coeff N = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  obtain h|h := hz _ _ (Finset.HasAntidiagonal.mem_antidiagonal.mp hx)
  · rw [h0 _ h, zero_mul]
  · rw [coeff_map, h, map_zero, mul_zero]

lemma balance (P Q : ℝ[X]) (k : ℕ) :
    (X * derivative P * Q).coeff k + (X * derivative Q * P).coeff k =
      (k : ℝ) * (P * Q).coeff k := by
  rw [← coeff_add, ← DiceEndpoint.coeff_weight, derivative_mul]
  exact congrArg (fun T : ℝ[X] => T.coeff k) (by ring)

lemma row_values (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hm : P.Monic) (hn : Q.Monic)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (h : P * Q = R.map (algebraMap ℚ ℝ)) :
    (∀ i, R.coeff i = 0 → (X * derivative P * Q).coeff i = 0) ∧
    (X * derivative P * Q).coeff (P.natDegree + Q.natDegree) = (P.natDegree : ℝ) := by
  have h₁ := DiceEndpoint.bounds hp hq hb
  have h₂ := DiceEndpoint.bounds hq hp (by simpa only [mul_comm Q P] using hb)
  constructor
  · intro i hi
    have e := balance P Q i
    rw [h, coeff_map, hi, map_zero, mul_zero] at e
    linarith [(h₁ i).1, (h₂ i).1]
  · let k := P.natDegree + Q.natDegree
    have e := balance P Q k
    have ec : (P*Q).coeff k = 1 := by
      rw [show k = (P*Q).natDegree from (hm.natDegree_mul hn).symm, (hm.mul hn).coeff_natDegree]
    rw [ec, mul_one, show (k : ℝ) = (P.natDegree : ℝ) + (Q.natDegree : ℝ) from Nat.cast_add ..] at e
    change (X * derivative P * Q).coeff k = _
    linarith [(h₁ k).2, (h₂ k).2]

lemma probe_value (t : ℚ) {d b : ℕ} (hz : Mask R Z (d+b))
    (h0 : ∀ i, R.coeff i = 0 → P.coeff i = 0) :
    (P * (probe d b t Z).map (algebraMap ℚ ℝ)).coeff (d+b) =
      P.coeff d * (1 - t) - P.coeff b * t + P.coeff (d+b) * t := by
  simp only [probe, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, map_sub, map_one, mul_add, mul_sub,
    coeff_add, coeff_sub, mask_zero hz h0, add_zero, ← mul_assoc, coeff_mul_C]
  rw [coeff_mul_X_pow, add_comm d b, coeff_mul_X_pow]
  simp [add_comm]

variable {A B U V : ℚ[X]}

/-- The extremal scores recover the full divisor lattice on each side,
including multiplicities. No choice of irreducible factorization is needed. -/
lemma locate (ht : Test R W d) (h : A*B = R)
    (ha : A.Monic) (hb : B.Monic) (hu : U.Monic) (hf : U * V = R)
    (ta : Has (R*W) A d (A.natDegree : ℚ)) (tb : Has (R*W) B d 0) :
    (U ∣ A ↔ (X * derivative U * V * W).coeff d = (U.natDegree : ℚ)) ∧
    (U ∣ B ↔ (X * derivative U * V * W).coeff d = 0) := by
  have ha₁ : A ∣ R^1 := ⟨B, by rw [pow_one, h]⟩
  have hb₁ : B ∣ R^1 := ⟨A, by rw [pow_one, mul_comm, h]⟩
  have hu₁ : U ∣ R^1 := ⟨V, by rw [pow_one, hf]⟩
  have hud : U ∣ A*B := ⟨V, h.trans hf.symm⟩
  have tu := pair_weight hf W d
  obtain ⟨a,haa,hl,hh⟩ := bounds ht hu hu₁
  have e := tu.unique haa hu.ne_zero
  constructor
  · constructor
    · rintro ⟨Y,rfl⟩
      have hy := hu.of_mul_monic_left ha
      obtain ⟨b,hb',_,bt⟩ := bounds ht hy ((dvd_mul_left Y U).trans ha₁)
      have hx := ta.unique (haa.mul hb') ha.ne_zero
      rw [hu.natDegree_mul hy, Nat.cast_add] at hx
      linarith
    · intro he
      rw [he] at tu
      exact (disjoint ht hu₁ hb₁ hu hb tu tb).dvd_of_dvd_mul_right hud
  · constructor
    · rintro ⟨Y,rfl⟩
      have hy := hu.of_mul_monic_left hb
      obtain ⟨b,hb',bt,_⟩ := bounds ht hy ((dvd_mul_left Y U).trans hb₁)
      have hx := tb.unique (haa.mul hb') hb.ne_zero
      linarith
    · intro he
      rw [he] at tu
      exact (disjoint ht ha₁ hu₁ ha hu ta tu).symm.dvd_of_dvd_mul_left hud

def Recovery (R W : ℚ[X]) (d : ℕ) (P Q : ℝ[X]) : Prop :=
  ∀ U V : ℚ[X], U.Monic → U * V = R →
    (U.map (algebraMap ℚ ℝ) ∣ P ↔ (X * derivative U * V * W).coeff d = (U.natDegree : ℚ)) ∧
    (U.map (algebraMap ℚ ℝ) ∣ Q ↔ (X * derivative U * V * W).coeff d = 0)

lemma locate_real (ht : Test R W d) (hm : P.Monic) (hn : Q.Monic)
    (h : P * Q = R.map (algebraMap ℚ ℝ))
    (rp : ∃ U : ℚ[X], U.map (algebraMap ℚ ℝ) = P)
    (rq : ∃ V : ℚ[X], V.map (algebraMap ℚ ℝ) = Q)
    (top : (X * derivative P * Q * W.map (algebraMap ℚ ℝ)).coeff d = (P.natDegree : ℝ))
    (bot : (X * derivative Q * P * W.map (algebraMap ℚ ℝ)).coeff d = 0) :
    Recovery R W d P Q := by
  obtain ⟨A,rfl⟩ := rp
  obtain ⟨B,rfl⟩ := rq
  have he : A * B = R := by
    apply Polynomial.map_injective _ (algebraMap ℚ ℝ).injective
    rwa [Polynomial.map_mul]
  have ea : (X * derivative A * B * W).coeff d = (A.natDegree : ℚ) := by
    apply (algebraMap ℚ ℝ).injective
    rw [← coeff_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_X,
      ← derivative_map, map_natCast]
    rwa [natDegree_map] at top
  have eb : (X * derivative B * A * W).coeff d = 0 := by
    apply (algebraMap ℚ ℝ).injective
    rw [← coeff_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, map_X,
      ← derivative_map, map_zero]
    exact bot
  have ta := pair_weight he W d
  have tb := pair_weight ((mul_comm _ _).trans he) W d
  rw [ea] at ta
  rw [eb] at tb
  intro U V hu hf
  rw [map_dvd_map _ (algebraMap ℚ ℝ).injective hu, map_dvd_map _ (algebraMap ℚ ℝ).injective hu]
  exact locate ht he (monic_map_iff.mp hm) (monic_map_iff.mp hn) hu hf ta tb

/-- A rational first-moment certificate for binary factors. This includes
tests with signed rational irreducibles and arbitrary multiplicities. -/
theorem fair (hp : ∀ i, 0 ≤ P.coeff i) (hq : ∀ i, 0 ≤ Q.coeff i)
    (hm : P.Monic) (hn : Q.Monic) (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1)
    (hb : ∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1)
    (h : P * Q = R.map (algebraMap ℚ ℝ)) (t : ℚ)
    (hz : Mask R Z (P.natDegree + Q.natDegree))
    (ht : Test R (probe P.natDegree Q.natDegree t Z) (P.natDegree + Q.natDegree)) :
    (∀ i, P.coeff i = 0 ∨ P.coeff i = 1) ∧ (∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1) ∧
    Recovery R (probe P.natDegree Q.natDegree t Z) (P.natDegree + Q.natDegree) P Q := by
  have hb' : ∀ i, (Q * P).coeff i = 0 ∨ (Q * P).coeff i = 1 := by
    simpa only [mul_comm Q P] using hb
  obtain ⟨h₁,h₂⟩ := DiceEndpoint.endpoint hm hq0 hp hq hb
  obtain ⟨h₃,h₄⟩ := DiceEndpoint.endpoint hn hp0 hq hp hb'
  obtain ⟨mp,ep⟩ := row_values hp hq hm hn hb h
  obtain ⟨mq,eq⟩ := row_values hq hp hn hm hb' ((mul_comm _ _).trans h)
  rw [add_comm] at eq
  let W := probe P.natDegree Q.natDegree t Z
  let D := P.natDegree + Q.natDegree
  have top : (X * derivative P * Q * W.map (algebraMap ℚ ℝ)).coeff D = (P.natDegree : ℝ) := by
    unfold D W
    rw [probe_value t hz mp, h₁, h₄, ep]
    ring
  have bot : (X * derivative Q * P * W.map (algebraMap ℚ ℝ)).coeff D = 0 := by
    unfold D W
    rw [probe_value t hz mq, h₂, h₃, eq]
    ring
  obtain ⟨rp,rq⟩ := rational_of_endpoints ht hm hn h top bot
  obtain ⟨bp,bq⟩ := DiceEndpoint.binary_of_rat hm hn hp0 hq0 hp hq hb rp rq
  exact ⟨bp,bq,locate_real ht hm hn h rp rq top bot⟩

end DiceScore

theorem Conjectures.Mathoverflow.BinaryDivisorRecovery : (by
  classical
  exact
    ∀ (P Q : Polynomial ℝ) (R : Polynomial ℚ) (t : ℚ) (Z : Polynomial ℚ),
      let a := P.natDegree
      let b := Q.natDegree
      let D := a + b
      let W : Polynomial ℚ := Polynomial.X ^ b * Polynomial.C (1 - t) -
        Polynomial.X ^ a * Polynomial.C t + Polynomial.C t + Z
      let s := fun U V : Polynomial ℚ =>
        (Polynomial.X * Polynomial.derivative U * V * W).coeff D
      let binary := fun T : Polynomial ℝ => ∀ i, T.coeff i = 0 ∨ T.coeff i = 1
      (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
      P.Monic → Q.Monic → P.coeff 0 = 1 → Q.coeff 0 = 1 →
      binary (P * Q) → P * Q = R.map (algebraMap ℚ ℝ) →
      (∀ i j : ℕ, i + j = D → R.coeff i = 0 ∨ Z.coeff j = 0) →
      (∀ F H : Polynomial ℚ, F.Monic → Irreducible F → F * H = R →
        s F H ∈ Set.Icc 0 (F.natDegree : ℚ)) →
      binary P ∧ binary Q ∧
      ∀ U V : Polynomial ℚ, U.Monic → U * V = R →
        (U.map (algebraMap ℚ ℝ) ∣ P ↔ s U V = (U.natDegree : ℚ)) ∧
        (U.map (algebraMap ℚ ℝ) ∣ Q ↔ s U V = 0)) := by
  intro P Q R t Z a b D W s binary hp hq hm hn cp cq hb h hz ht
  exact DiceScore.fair hp hq hm hn cp cq hb h t hz ht
