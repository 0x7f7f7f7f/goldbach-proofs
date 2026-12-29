import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.PrincipalParts in the Goldbach archive (Apache-2.0).

section PrincipalPart

/-!
Integral one-pole polynomials at two expansions, ArithmeticForms §5.2.
Only the pole orders (1,p) and (p,1) and the integrality of the two
expansions are used. The source ring need not be a function field.
-/

noncomputable section

open scoped LaurentSeries

namespace PrincipalPart

variable {R : Type*} [CommRing R] {f g : R⸨X⸩} {m n : ℕ}

/-- At most a pole of order n. The zero series is allowed. -/
def PoleLE (f : R⸨X⸩) (n : ℕ) : Prop :=
  ∀ z : ℤ, z < -(n : ℤ) → f.coeff z = 0

theorem poleLE_iff : PoleLE f n ↔ (-(n : ℤ) : ℤ) ≤ f.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  simp only [PoleLE, WithTop.coe_lt_coe]

/-- Both fields after integrality match LaurentSeries.StartsWith in M009. -/
structure IntegralPole (f : R⸨X⸩) (n : ℕ) : Prop where
  integral : ∀ z : ℤ, f.coeff z ∈ (⊥ : Subring R)
  lower : PoleLE f n
  leading : f.coeff (-(n : ℤ)) = 1

namespace IntegralPole

theorem one : IntegralPole (1 : R⸨X⸩) 0 := by
  refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
  · rw [HahnSeries.coeff_one]
    split <;> simp
  · rw [HahnSeries.coeff_one, if_neg (by omega)]
  · simp [HahnSeries.coeff_one]

variable [Nontrivial R]

theorem order_eq (hf : IntegralPole f n) : f.order = -(n : ℤ) := by
  have hne := hf.leading.trans_ne one_ne_zero
  exact (HahnSeries.order_le_of_coeff_ne_zero hne).antisymm
    ((HahnSeries.le_order_iff_forall (HahnSeries.ne_zero_of_coeff_ne_zero hne)).2 hf.lower)

theorem leadingCoeff_eq (hf : IntegralPole f n) : f.leadingCoeff = 1 := by
  rw [HahnSeries.leadingCoeff_eq, hf.order_eq, hf.leading]

theorem mul (hf : IntegralPole f m) (hg : IntegralPole g n) :
    IntegralPole (f * g) (m + n) := by
  have he : -((m + n : ℕ) : ℤ) = f.order + g.order := by
    rw [hf.order_eq, hg.order_eq]
    omega
  refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
  · rw [HahnSeries.coeff_mul]
    exact (⊥ : Subring R).sum_mem fun ij _ => mul_mem (hf.integral ij.1) (hg.integral ij.2)
  · apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul_of_ne_zero (by rw [hf.leadingCoeff_eq, hg.leadingCoeff_eq]; simp), ← he]
    exact hz
  · rw [he, HahnSeries.coeff_mul_order_add_order, hf.leadingCoeff_eq, hg.leadingCoeff_eq, one_mul]

theorem pow (hf : IntegralPole f n) (k : ℕ) : IntegralPole (f ^ k) (n * k) := by
  induction k with
  | zero => simpa using (one (R := R))
  | succ k ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hf

end IntegralPole

/-- The correcting monomial of second order p*a+b has strictly smaller
first pole than the starting monomial, even at j = p. -/
theorem correction_lt {p i j a b : ℕ} (hp : 2 ≤ p) (hj : p ≤ j)
    (hb : b < p) (hm : p * a + b ≤ p * i + j) : a + p * b < i + p * j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hp0 : 0 < p := by omega
  have hpp : p < p * p := by nlinarith
  have hkb := Nat.le_mul_of_pos_left k (Nat.mul_pos hp0 hp0)
  have hprod := Nat.mul_le_mul_left (p * p) (show b + 1 ≤ p from hb)
  have hpa : p * a ≤ p * i + (p + k) := le_trans (Nat.le_add_right _ _) hm
  by_contra! h
  linarith only [hpp, hkb, hprod, hpa, Nat.mul_le_mul_left p h]

section Elimination

variable {A : Type*} [CommRing A] (e e' : A →+* R⸨X⸩)

private theorem coeff_sub_multiple (f g : A) (c z : ℤ) :
    (e (f - c • g)).coeff z = (e f).coeff z - c • (e g).coeff z := by
  rw [map_sub, map_zsmul, HahnSeries.coeff_sub, HahnSeries.coeff_smul]

/-- Cancel poles in descending order, always using the current coefficient. -/
private theorem eliminate (S : Subring A) {bound : ℕ}
    (steps : ∀ m : ℕ, m ≤ bound →
      ∃ g ∈ S, ∃ k < n, IntegralPole (e g) k ∧ IntegralPole (e' g) m)
    (r : ℕ) (hr : r ≤ bound) (f : A) (hf : f ∈ S) (hfirst : IntegralPole (e f) n)
    (hint : ∀ z : ℤ, (e' f).coeff z ∈ (⊥ : Subring R)) (hsecond : PoleLE (e' f) r) :
    ∃ F ∈ S, IntegralPole (e F) n ∧ PoleLE (e' F) 0 ∧
      ∀ z : ℤ, (e' F).coeff z ∈ (⊥ : Subring R) := by
  induction r generalizing f with
  | zero => exact ⟨f, hf, hfirst, hsecond, hint⟩
  | succ r ih =>
    obtain ⟨g, hg, k, hk, h₁, h₂⟩ := steps (r + 1) hr
    obtain ⟨c, hc⟩ := Subring.mem_bot.mp (hint (-((r + 1 : ℕ) : ℤ)))
    refine ih (by omega) (f - c • g) (S.sub_mem hf (S.zsmul_mem hg c)) ?_ ?_ ?_
    · refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
      · rw [coeff_sub_multiple]
        exact sub_mem (hfirst.integral z) ((⊥ : Subring R).zsmul_mem (h₁.integral z) c)
      · rw [coeff_sub_multiple, hfirst.lower z hz, h₁.lower z (by omega), smul_zero, sub_zero]
      · rw [coeff_sub_multiple, hfirst.leading, h₁.lower _ (by omega), smul_zero, sub_zero]
    · intro z
      rw [coeff_sub_multiple]
      exact sub_mem (hint z) ((⊥ : Subring R).zsmul_mem (h₂.integral z) c)
    · intro z hz
      rw [coeff_sub_multiple]
      by_cases he : z = -((r + 1 : ℕ) : ℤ)
      · rw [he, h₂.leading, zsmul_eq_mul, mul_one, hc, sub_self]
      · have hlt : z < -((r + 1 : ℕ) : ℤ) := by omega
        rw [hsecond z hlt, h₂.lower z hlt, smul_zero, sub_zero]

variable [Nontrivial R]

/-- The witness belongs to ℤ[J,Y] in the original source ring. -/
theorem monic_one_pole (J Y : A) {p n : ℕ} (hp : 2 ≤ p) (hn : p ^ 2 ≤ n)
    (hJ : IntegralPole (e J) 1) (hY : IntegralPole (e Y) p)
    (hJ' : IntegralPole (e' J) p) (hY' : IntegralPole (e' Y) 1) :
    ∃ F ∈ Subring.closure ({J, Y} : Set A),
      IntegralPole (e F) n ∧ PoleLE (e' F) 0 ∧
        ∀ z : ℤ, (e' F).coeff z ∈ (⊥ : Subring R) := by
  let S := Subring.closure ({J, Y} : Set A)
  have hJmem : J ∈ S := Subring.subset_closure (by simp)
  have hYmem : Y ∈ S := Subring.subset_closure (by simp)
  have mon (a b : ℕ) : J ^ a * Y ^ b ∈ S ∧
      IntegralPole (e (J ^ a * Y ^ b)) (a + p * b) ∧
      IntegralPole (e' (J ^ a * Y ^ b)) (p * a + b) := by
    refine ⟨S.mul_mem (S.pow_mem hJmem a) (S.pow_mem hYmem b), ?_, ?_⟩
    · rw [map_mul, map_pow, map_pow]
      simpa only [one_mul] using (hJ.pow a).mul (hY.pow b)
    · rw [map_mul, map_pow, map_pow]
      simpa only [one_mul] using (hJ'.pow a).mul (hY'.pow b)
  let i := n % p
  let j := n / p
  have hp0 : 0 < p := by omega
  have hj : p ≤ j := (Nat.le_div_iff_mul_le hp0).2 (by simpa [pow_two] using hn)
  have hij : i + p * j = n := Nat.mod_add_div n p
  obtain ⟨hmem, h₁, h₂⟩ := mon i j
  rw [hij] at h₁
  refine eliminate e e' S (bound := p * i + j) ?_ (p * i + j) le_rfl _
    hmem h₁ h₂.integral h₂.lower
  intro m hm
  obtain ⟨hg, hg₁, hg₂⟩ := mon (m / p) (m % p)
  rw [Nat.div_add_mod] at hg₂
  refine ⟨_, hg, _, ?_, hg₁, hg₂⟩
  have hbound : p * (m / p) + m % p ≤ p * i + j := by
    rw [Nat.div_add_mod]
    exact hm
  exact (correction_lt hp hj (Nat.mod_lt m hp0) hbound).trans_eq hij

end Elimination

section Series

/-- Same exponent embedding as M009's LaurentSeries.substXPow. -/
def dilate (p : ℕ) [NeZero p] : R⸨X⸩ →+* R⸨X⸩ :=
  HahnSeries.embDomainRingHom (.mulLeft (p : ℤ)) (mul_right_injective₀ (NeZero.ne _))
    fun _ _ => mul_le_mul_iff_right₀ (mod_cast NeZero.pos p)

theorem coeff_dilate (p : ℕ) [NeZero p] (f : R⸨X⸩) (z : ℤ) :
    (dilate p f).coeff ((p : ℤ) * z) = f.coeff z :=
  HahnSeries.embDomain_coeff

theorem coeff_dilate_zero {p : ℕ} [NeZero p] {z : ℤ} (h : ¬ (p : ℤ) ∣ z) :
    (dilate p f).coeff z = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨m, he⟩ => h ⟨m, he.symm⟩

theorem IntegralPole.dilate (hf : IntegralPole f 1) (p : ℕ) [NeZero p] :
    IntegralPole (PrincipalPart.dilate p f) p := by
  refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
  · by_cases h : (p : ℤ) ∣ z
    · obtain ⟨k, rfl⟩ := h
      rw [coeff_dilate]
      exact hf.integral k
    · rw [coeff_dilate_zero h]
      exact zero_mem _
  · by_cases h : (p : ℤ) ∣ z
    · obtain ⟨k, rfl⟩ := h
      rw [coeff_dilate]
      apply hf.lower
      apply (mul_lt_mul_iff_right₀ (show 0 < (p : ℤ) by exact_mod_cast NeZero.pos p)).mp
      simpa using hz
    · exact coeff_dilate_zero h
  · simpa using (coeff_dilate p f (-((1 : ℕ) : ℤ))).trans hf.leading

/-- A concrete bivariate polynomial, with coefficients in ℤ. -/
def evalPair (J Y : R⸨X⸩) : MvPolynomial (Fin 2) ℤ →+* R⸨X⸩ :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![J, Y]

theorem monic_one_pole_series [Nontrivial R] (J : R⸨X⸩) (hJ : IntegralPole J 1)
    {p n : ℕ} [NeZero p] (hp : 2 ≤ p) (hn : p ^ 2 ≤ n) :
    ∃ P : MvPolynomial (Fin 2) ℤ,
      IntegralPole (evalPair J (dilate p J) P) n ∧ PoleLE (evalPair (dilate p J) J P) 0 ∧
        ∀ z : ℤ, (evalPair (dilate p J) J P).coeff z ∈ (⊥ : Subring R) := by
  have hx (x y : R⸨X⸩) : evalPair x y (MvPolynomial.X 0) = x :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hy (x y : R⸨X⸩) : evalPair x y (MvPolynomial.X 1) = y :=
    MvPolynomial.eval₂Hom_X' _ _ _
  obtain ⟨P, _, hP⟩ := monic_one_pole (evalPair J (dilate p J)) (evalPair (dilate p J) J)
    (MvPolynomial.X 0) (MvPolynomial.X 1) hp hn
    (by rw [hx]; exact hJ) (by rw [hy]; exact hJ.dilate p)
    (by rw [hx]; exact hJ.dilate p) (by rw [hy]; exact hJ)
  exact ⟨P, hP⟩

end Series

end PrincipalPart

end
end PrincipalPart

section PrincipalPartDual

/-!
Principal parts and their orthogonal sequences, ArithmeticForms §5.2.
Index i pairs [T^(-i-1)] f with [T^i] of the coefficient of dT.
A test family can contain arbitrary further rational Laurent series.
-/

noncomputable section

open scoped LaurentSeries

namespace PrincipalPart

/-- A linear principal part map with no slot for the constant coefficient. -/
def pp : ℚ⸨X⸩ →ₗ[ℚ] (ℕ →₀ ℚ) where
  toFun f := Finsupp.onFinset (Finset.range (-f.order).toNat)
    (fun i : ℕ => f.coeff (-((i + 1 : ℕ) : ℤ))) (by
      intro i hi
      have h := HahnSeries.order_le_of_coeff_ne_zero hi
      apply Finset.mem_range.mpr
      omega)
  map_add' f g := by
    apply Finsupp.ext
    intro i
    exact HahnSeries.coeff_add
  map_smul' r f := by
    apply Finsupp.ext
    intro i
    exact HahnSeries.coeff_smul

@[simp] theorem pp_apply (f : ℚ⸨X⸩) (i : ℕ) :
    pp f i = f.coeff (-((i + 1 : ℕ) : ℤ)) := rfl

theorem pp_support {f : ℚ⸨X⸩} {n : ℕ} (hf : PoleLE f n) :
    (pp f).support ⊆ Finset.range n := by
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! hn
  exact (Finsupp.mem_support_iff.mp hi) (hf _ (by omega))

/-- c counts the initial, potentially free, coefficients. -/
def HasPoles (F : Set ℚ⸨X⸩) (c : ℕ) : Prop :=
  ∀ i : ℕ, c ≤ i → ∃ f ∈ F, IntegralPole f (i + 1)

variable {F G : Set ℚ⸨X⸩} {c : ℕ}

theorem HasPoles.mono (hF : HasPoles F c) (h : F ⊆ G) : HasPoles G c := by
  intro i hi
  obtain ⟨f, hf, hlead⟩ := hF i hi
  exact ⟨f, h hf, hlead⟩

/-- Use with the image of an affine ring under the first expansion.
Only polynomials regular at the second expansion need to be admitted. -/
theorem hasPoles_of_expansions {A : Type*} [CommRing A] (e e' : A →+* ℚ⸨X⸩)
    (J Y : A) {p : ℕ} (hp : 2 ≤ p)
    (hJ : IntegralPole (e J) 1) (hY : IntegralPole (e Y) p)
    (hJ' : IntegralPole (e' J) p) (hY' : IntegralPole (e' Y) 1)
    (hmem : ∀ f ∈ Subring.closure ({J, Y} : Set A), PoleLE (e' f) 0 → e f ∈ F) :
    HasPoles F (p ^ 2 - 1) := by
  intro i hi
  have hn : p ^ 2 ≤ i + 1 := by omega
  obtain ⟨f, hf, h₁, h₂, _⟩ := monic_one_pole e e' J Y hp hn hJ hY hJ' hY'
  exact ⟨e f, hmem f hf h₂, h₁⟩

/-- Minimal family of polynomial tests for a single integral Laurent series J. -/
def seriesTests (J : ℚ⸨X⸩) (p : ℕ) [NeZero p] : Set ℚ⸨X⸩ :=
  {f | ∃ P : MvPolynomial (Fin 2) ℤ,
    evalPair J (dilate p J) P = f ∧ PoleLE (evalPair (dilate p J) J P) 0}

theorem hasPoles_series {J : ℚ⸨X⸩} (hJ : IntegralPole J 1) {p : ℕ} [NeZero p]
    (hp : 2 ≤ p) : HasPoles (seriesTests J p) (p ^ 2 - 1) := by
  intro i hi
  have hn : p ^ 2 ≤ i + 1 := by omega
  obtain ⟨P, h₁, h₂, _⟩ := monic_one_pole_series J hJ hp hn
  exact ⟨_, ⟨P, rfl, h₂⟩, h₁⟩

section Orthogonal

variable {K : Type*} [Field K] [CharZero K]

def pair (f : ℚ⸨X⸩) (a : ℕ → K) : K :=
  (pp f).sum fun i b => (b : K) * a i

omit [CharZero K] in
theorem pair_eq_sum {f : ℚ⸨X⸩} {n : ℕ} (hf : PoleLE f n) (a : ℕ → K) :
    pair f a = ∑ i ∈ Finset.range n, (pp f i : K) * a i :=
  Finsupp.sum_of_support_subset (pp f) (pp_support hf) (fun i b => (b : K) * a i)
    (by simp)

def orthogonal (F : Set ℚ⸨X⸩) (K : Type*) [Field K] [CharZero K] : Submodule K (ℕ → K) :=
  { carrier := {a | ∀ f ∈ F, pair f a = 0}, add_mem' := by
      intro a b ha hb f hf
      have h : pair f (a + b) = pair f a + pair f b := by
        simp [pair, Finsupp.sum, mul_add, Finset.sum_add_distrib]
      exact h.trans (by rw [ha f hf, hb f hf, add_zero])
    zero_mem' := by simp [pair]
    smul_mem' := by
      intro r a ha f hf
      have h : pair f (r • a) = r * pair f a := by
        simp only [pair, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      exact h.trans (by rw [ha f hf, mul_zero]) }

variable {a : ℕ → K}

theorem mem_orthogonal : a ∈ orthogonal F K ↔ ∀ f ∈ F, pair f a = 0 := Iff.rfl

/-- The monic relation has coefficient 1 at exactly the last slot. -/
theorem recurrence (ha : a ∈ orthogonal F K) {f : ℚ⸨X⸩} (hf : f ∈ F)
    {i : ℕ} (hi : IntegralPole f (i + 1)) :
    a i = -∑ j ∈ Finset.range i, (pp f j : K) * a j := by
  have h := mem_orthogonal.mp ha f hf
  have hlast : pp f i = 1 := hi.leading
  rw [pair_eq_sum hi.lower, Finset.sum_range_succ, hlast, Rat.cast_one, one_mul] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)

/-- All coefficients lie in the integer span of the initial c coefficients,
even over a field strictly larger than ℚ. -/
theorem HasPoles.mem_span (hF : HasPoles F c) (ha : a ∈ orthogonal F K) (i : ℕ) :
    a i ∈ Submodule.span ℤ (Set.range fun j : Fin c => a j) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < c
    · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨f, hf, hlead⟩ := hF i (le_of_not_gt hi)
    rw [recurrence ha hf hlead]
    apply Submodule.neg_mem
    refine Submodule.sum_mem _ fun j hj => ?_
    have hint : pp f j ∈ (⊥ : Subring ℚ) := hlead.integral _
    obtain ⟨z, hz⟩ := Subring.mem_bot.mp hint
    rw [← hz, Rat.cast_intCast, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ z (ih j (Finset.mem_range.mp hj))

theorem HasPoles.propagate (hF : HasPoles F c) (ha : a ∈ orthogonal F K)
    (P : K → Prop) (hzero : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (z : ℤ) x, P x → P (z • x))
    (hinit : ∀ j < c, P (a j)) (i : ℕ) : P (a i) := by
  have hspan (x : K) (hx : x ∈ Submodule.span ℤ (Set.range fun j : Fin c => a j)) :
      P x := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hinit j j.isLt
    | zero => exact hzero
    | add y z _ _ hy hz => exact hadd y z hy hz
    | smul z y _ hy => exact hsmul z y hy
  exact hspan _ (hF.mem_span ha i)

theorem HasPoles.eq_zero (hF : HasPoles F c) (ha : a ∈ orthogonal F K)
    (hinit : ∀ j < c, a j = 0) : a = 0 := by
  funext i
  exact hF.propagate ha (· = 0) rfl (fun _ _ hx hy => by rw [hx, hy, add_zero])
    (fun _ _ hx => by rw [hx, smul_zero]) hinit i

/-- For HeckeDual.ActionSystem.ofCoefficients take first = coeff F ℚ 0. -/
def coeff (F : Set ℚ⸨X⸩) (K : Type*) [Field K] [CharZero K] (i : ℕ) :
    Module.Dual K (orthogonal F K) where
  toFun a := a.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem detect (a : orthogonal F K) (h : ∀ i, coeff F K i a = 0) : a = 0 := by
  apply Subtype.ext
  exact funext h

def restrictCoeffs (F : Set ℚ⸨X⸩) (K : Type*) [Field K] [CharZero K] (c : ℕ) :
    orthogonal F K →ₗ[K] (Fin c → K) where
  toFun a i := a.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (K)

theorem HasPoles.restrict_injective (hF : HasPoles F c) :
    Function.Injective (restrictCoeffs F K c) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  apply Subtype.ext
  exact hF.eq_zero a.property (fun j hj => congrFun ha ⟨j, hj⟩)

theorem HasPoles.finiteDimensional (hF : HasPoles F c) :
    FiniteDimensional K (orthogonal F K) :=
  FiniteDimensional.of_injective (restrictCoeffs F K c) (hF.restrict_injective K)

theorem HasPoles.finrank_le (hF : HasPoles F c) :
    Module.finrank K (orthogonal F K) ≤ c := by
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective (hF.restrict_injective K)

end Orthogonal

/-- One explicit denominator. For an empty initial segment this is 1. -/
def denominator (a : ℕ → ℚ) (c : ℕ) : ℕ :=
  (Finset.range c).lcm fun i => (a i).den

theorem denominator_ne_zero (a : ℕ → ℚ) (c : ℕ) : denominator a c ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_nz _

theorem HasPoles.clear_denominator (hF : HasPoles F c) {a : ℕ → ℚ}
    (ha : a ∈ orthogonal F ℚ) (i : ℕ) :
    (denominator a c : ℚ) * a i ∈ (⊥ : Subring ℚ) := by
  let d := denominator a c
  have hd : (d : ℚ) • a ∈ orthogonal F ℚ := (orthogonal F ℚ).smul_mem _ ha
  refine hF.propagate hd (· ∈ (⊥ : Subring ℚ)) (zero_mem _)
    (fun _ _ => add_mem) (fun z _ hx => (⊥ : Subring ℚ).zsmul_mem hx z) ?_ i
  intro j hj
  change (d : ℚ) * a j ∈ (⊥ : Subring ℚ)
  have hdiv : (a j).den ∣ d :=
    Finset.dvd_lcm (f := fun i => (a i).den) (Finset.mem_range.mpr hj)
  obtain ⟨k, hk⟩ := hdiv
  rw [hk, Nat.cast_mul, mul_comm _ (a j), ← mul_assoc, Rat.mul_den_eq_num]
  exact mul_mem (intCast_mem _ _) (natCast_mem _ _)

theorem HasPoles.common_denominator (hF : HasPoles F c) {a : ℕ → ℚ}
    (ha : a ∈ orthogonal F ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * a i :=
  ⟨denominator a c, Nat.pos_of_ne_zero (denominator_ne_zero a c),
    fun i => Subring.mem_bot.mp (hF.clear_denominator ha i)⟩

end PrincipalPart

end
end PrincipalPartDual

section PrincipalPartResidue

/-!
Exact index changes for the principal-part pairing, the two differential
conventions and the formal primitive. All products here are formal.
-/

noncomputable section

open scoped LaurentSeries PowerSeries

namespace PrincipalPart

variable {K : Type*} [Field K] [CharZero K]

/-- D(T) in D(T) dT, viewed as a Laurent series. -/
def differential (a : ℕ → K) : K⸨X⸩ := (PowerSeries.mk a : K⟦X⟧)

@[simp] theorem differential_coeff (a : ℕ → K) (i : ℕ) :
    (differential a).coeff (i : ℤ) = a i :=
  (LaurentSeries.coeff_coe_powerSeries (PowerSeries.mk a) i).trans (PowerSeries.coeff_mk i a)

theorem differential_regular (a : ℕ → K) : PoleLE (differential a) 0 := by
  intro z hz
  rw [differential, PowerSeries.coeff_coe, if_pos (by omega)]

/-- A coefficientwise interface also usable with M004's mapRingHom.
Only the negative coefficients of g need to agree with f. -/
theorem pair_eq_residue_of_coeff (f : ℚ⸨X⸩) (g : K⸨X⸩)
    (hg : ∀ i : ℕ, g.coeff (-((i + 1 : ℕ) : ℤ)) = (pp f i : K)) (a : ℕ → K) :
    pair f a = (g * differential a).coeff (-1) := by
  rw [pair, Finsupp.sum, HahnSeries.coeff_mul]
  refine Finset.sum_bij_ne_zero (fun i _ _ => (-((i + 1 : ℕ) : ℤ), (i : ℤ))) ?_ ?_ ?_ ?_
  · intro i _ hne
    apply Finset.mem_antidiagonal.mpr
    change g.coeff (-((i + 1 : ℕ) : ℤ)) ≠ 0 ∧ (differential a).coeff (i : ℤ) ≠ 0 ∧
      -((i + 1 : ℕ) : ℤ) + i = -1
    refine ⟨?_, ?_, ?_⟩
    · rw [hg]
      exact left_ne_zero_of_mul hne
    · rw [differential_coeff]
      exact right_ne_zero_of_mul hne
    · omega
  · intro i _ _ j _ _ h
    have hv : (i : ℤ) = j := congrArg Prod.snd h
    exact_mod_cast hv
  · rintro ⟨u, v⟩ huv hne
    have hsum : u + v = -1 := (Finset.mem_antidiagonal.mp huv).2.2
    change g.coeff u * (differential a).coeff v ≠ 0 at hne
    have hv : 0 ≤ v := by
      by_contra! h
      exact right_ne_zero_of_mul hne (differential_regular a v (by omega))
    lift v to ℕ using hv
    have hu : u = -((v + 1 : ℕ) : ℤ) := by omega
    subst u
    rw [hg, differential_coeff] at hne
    exact ⟨v, Finsupp.mem_support_iff.mpr (Rat.cast_ne_zero.mp (left_ne_zero_of_mul hne)),
      hne, rfl⟩
  · intro i _ _
    change _ = g.coeff (-((i + 1 : ℕ) : ℤ)) * (differential a).coeff (i : ℤ)
    rw [hg, differential_coeff]

theorem pair_eq_residue (f : ℚ⸨X⸩) (a : ℕ → K) :
    pair f a = (f.map (Rat.castHom K) * differential a).coeff (-1) :=
  pair_eq_residue_of_coeff f _ (fun _ => rfl) a

/-- H(T) = T D(T) in H(T) dT/T. -/
def logSeries (a : ℕ → K) : K⟦X⟧ :=
  PowerSeries.mk a * PowerSeries.X

@[simp] theorem logSeries_coeff_zero (a : ℕ → K) :
    PowerSeries.coeff 0 (logSeries a) = 0 := by
  simp [logSeries, PowerSeries.coeff_zero_eq_constantCoeff]

@[simp] theorem logSeries_coeff_succ (a : ℕ → K) (i : ℕ) :
    PowerSeries.coeff (i + 1) (logSeries a) = a i := by
  simpa only [logSeries, pow_one, PowerSeries.coeff_mk] using
    PowerSeries.coeff_mul_X_pow (PowerSeries.mk a) 1 i

theorem pair_eq_constant (f : ℚ⸨X⸩) (a : ℕ → K) :
    pair f a = (f.map (Rat.castHom K) * (logSeries a : K⸨X⸩)).coeff 0 := by
  rw [pair_eq_residue, differential, logSeries, PowerSeries.coe_mul, PowerSeries.coe_X,
    ← mul_assoc, HahnSeries.coeff_mul_single, zero_sub, mul_one]

theorem mem_orthogonal_iff_residue {F : Set ℚ⸨X⸩} {a : ℕ → K} :
    a ∈ orthogonal F K ↔
      ∀ f ∈ F, (f.map (Rat.castHom K) * differential a).coeff (-1) = 0 := by
  simp only [mem_orthogonal, pair_eq_residue]

/-- Formal integration with zero constant coefficient. -/
def formalPrimitive (a : ℕ → K) : K⟦X⟧ :=
  logSeries fun i => a i / ((i : K) + 1)

@[simp] theorem formalPrimitive_coeff_zero (a : ℕ → K) :
    PowerSeries.coeff 0 (formalPrimitive a) = 0 := logSeries_coeff_zero _

@[simp] theorem formalPrimitive_coeff_succ (a : ℕ → K) (i : ℕ) :
    PowerSeries.coeff (i + 1) (formalPrimitive a) = a i / ((i : K) + 1) :=
  logSeries_coeff_succ _ i

theorem derivative_formalPrimitive (a : ℕ → K) :
    PowerSeries.derivative (formalPrimitive a) = PowerSeries.mk a := by
  apply PowerSeries.ext
  intro i
  have hne : (i : K) + 1 ≠ 0 := by
    rw [← Nat.cast_add_one]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  rw [PowerSeries.coeff_derivative, formalPrimitive_coeff_succ, div_mul_cancel₀ _ hne,
    PowerSeries.coeff_mk]

/-- The right hand side is definitionally OddPrimitive.term a T i over ℚ_[ℓ]. -/
theorem formalPrimitive_term (a : ℕ → K) (T : K) (i : ℕ) :
    PowerSeries.coeff (i + 1) (formalPrimitive a) * T ^ (i + 1) =
      a i * T ^ (i + 1) / ((i : K) + 1) := by
  rw [formalPrimitive_coeff_succ, div_mul_eq_mul_div]

end PrincipalPart

end
end PrincipalPartResidue

section PrincipalPartExtension

/-!
The second cusp in ArithmeticForms §6.1. Integer triangular elimination
gives a section on principal parts. This fixes the second sequence uniquely
and preserves the common denominator of the first sequence.
-/

noncomputable section

open scoped LaurentSeries

namespace PrincipalPart

theorem pp_eq_zero_iff (f : ℚ⸨X⸩) : pp f = 0 ↔ PoleLE f 0 := by
  constructor
  · intro h z hz
    let i := (-z - 1).toNat
    have he : z = -((i + 1 : ℕ) : ℤ) := by dsimp [i]; omega
    rw [he]
    change pp f i = 0
    rw [h, Finsupp.zero_apply]
  · intro h
    apply Finsupp.ext
    intro i
    exact h (-((i + 1 : ℕ) : ℤ)) (by omega)

theorem pair_eq_linearCombination {K : Type*} [Field K] [CharZero K]
    (f : ℚ⸨X⸩) (a : ℕ → K) :
    pair f a = Finsupp.linearCombination ℚ a (pp f) := by
  simp only [Finsupp.linearCombination_apply, Rat.smul_def, pair]

theorem pair_single {K : Type*} [Field K] [CharZero K] {f : ℚ⸨X⸩} {i : ℕ}
    (hf : pp f = Finsupp.single i 1) (a : ℕ → K) : pair f a = a i := by
  rw [pair_eq_linearCombination, hf, Finsupp.linearCombination_single, one_smul]

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {e e' : V →ₗ[ℚ] ℚ⸨X⸩}

/-- V is the rational test space before imposing regularity at the second cusp. -/
def HasSecondMonomials (e e' : V →ₗ[ℚ] ℚ⸨X⸩) : Prop :=
  ∀ i : ℕ, ∃ f : V, (∀ z : ℤ, (e f).coeff z ∈ (⊥ : Subring ℚ)) ∧
    IntegralPole (e' f) (i + 1)

/-- Use the coefficientwise rational module on Hahn series, as in pp. -/
def expansionLinear {A : Type*} [CommRing A] [Module ℚ A] (j : A →+* ℚ⸨X⸩) :
    A →ₗ[ℚ] ℚ⸨X⸩ :=
  j.toAddMonoidHom.toRatLinearMap

theorem hasSecondMonomials_of_powers {A : Type*} [CommRing A] [Module ℚ A]
    (j j' : A →+* ℚ⸨X⸩) {Y : A} {p : ℕ}
    (hY : IntegralPole (j Y) p) (hY' : IntegralPole (j' Y) 1) :
    HasSecondMonomials (expansionLinear j) (expansionLinear j') := by
  intro i
  refine ⟨Y ^ (i + 1), ?_, ?_⟩
  · change ∀ z : ℤ, (j (Y ^ (i + 1))).coeff z ∈ (⊥ : Subring ℚ)
    rw [map_pow]
    exact (hY.pow (i + 1)).integral
  · change IntegralPole (j' (Y ^ (i + 1))) (i + 1)
    rw [map_pow]
    simpa only [one_mul] using hY'.pow (i + 1)

private theorem integral_sub (e : V →ₗ[ℚ] ℚ⸨X⸩) {x y : V}
    (hx : ∀ z : ℤ, (e x).coeff z ∈ (⊥ : Subring ℚ))
    (hy : ∀ z : ℤ, (e y).coeff z ∈ (⊥ : Subring ℚ)) (c : ℤ) :
    ∀ z : ℤ, (e (x - c • y)).coeff z ∈ (⊥ : Subring ℚ) := by
  intro z
  rw [map_sub, map_zsmul, HahnSeries.coeff_sub, HahnSeries.coeff_smul]
  exact sub_mem (hx z) ((⊥ : Subring ℚ).zsmul_mem (hy z) c)

/-- The second principal part is exactly T^(-i-1), including at i = 0. -/
theorem HasSecondMonomials.exists_single (hm : HasSecondMonomials e e') (i : ℕ) :
    ∃ g : V, (∀ z : ℤ, (e g).coeff z ∈ (⊥ : Subring ℚ)) ∧
      pp (e' g) = Finsupp.single i 1 := by
  have reduce (r : ℕ) (hr : r ≤ i) (x : V)
      (hx : ∀ z : ℤ, (e x).coeff z ∈ (⊥ : Subring ℚ))
      (hx' : ∀ z : ℤ, (e' x).coeff z ∈ (⊥ : Subring ℚ))
      (h : ∀ j ≥ r, pp (e' x) j = Finsupp.single i (1 : ℚ) j) :
      ∃ g : V, (∀ z : ℤ, (e g).coeff z ∈ (⊥ : Subring ℚ)) ∧
        pp (e' g) = Finsupp.single i 1 := by
    induction r generalizing x with
    | zero => exact ⟨x, hx, Finsupp.ext fun j => h j (Nat.zero_le _)⟩
    | succ r ih =>
      obtain ⟨y, hy, hy'⟩ := hm r
      have hmem : pp (e' x) r ∈ (⊥ : Subring ℚ) := hx' _
      obtain ⟨c, hc⟩ := Subring.mem_bot.mp hmem
      refine ih (by omega) (x - c • y) (integral_sub e hx hy c)
        (integral_sub e' hx' hy'.integral c) ?_
      intro j hj
      simp only [map_sub, map_zsmul, Finsupp.sub_apply, Finsupp.smul_apply]
      rcases hj.eq_or_lt with he | hlt
      · subst j
        have hlead : pp (e' y) r = 1 := hy'.leading
        rw [hlead, zsmul_eq_mul, mul_one, hc, sub_self,
          Finsupp.single_eq_of_ne (show r ≠ i by omega)]
      · have hz : pp (e' y) j = 0 := hy'.lower (-((j + 1 : ℕ) : ℤ)) (by omega)
        rw [hz, smul_zero, sub_zero, h j hlt]
  obtain ⟨x, hx, hx'⟩ := hm i
  refine reduce i le_rfl x hx hx'.integral ?_
  intro j hj
  rcases hj.eq_or_lt with he | hlt
  · subst j
    rw [Finsupp.single_eq_same]
    exact hx'.leading
  · rw [Finsupp.single_eq_of_ne hlt.ne']
    exact hx'.lower (-((j + 1 : ℕ) : ℤ)) (by omega)

variable {K : Type*} [Field K] [CharZero K] {a b : ℕ → K}

/-- The rational span of the tests regular at the second cusp. -/
def regularTests (e e' : V →ₗ[ℚ] ℚ⸨X⸩) : Set ℚ⸨X⸩ :=
  {f | ∃ x : V, e x = f ∧ PoleLE (e' x) 0}

/-- Replace an abstract extension of a functional by a section on the
standard basis. In particular, b i = -pair (e (g i)) a. -/
theorem HasSecondMonomials.extend_unique (hm : HasSecondMonomials e e')
    (ha : a ∈ orthogonal (regularTests e e') K) :
    ∃! b : ℕ → K, ∀ x : V, pair (e x) a + pair (e' x) b = 0 := by
  choose g hg₀ using hm.exists_single
  have hg (i : ℕ) : pp (e' (g i)) = Finsupp.single i 1 := (hg₀ i).2
  let s := Finsupp.linearCombination ℚ g
  let L := (Finsupp.linearCombination ℚ a).comp (pp.comp e)
  have hL (x : V) : pair (e x) a = L x := pair_eq_linearCombination _ _
  have hs : (pp.comp e').comp s = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro i r
    change pp (e' (Finsupp.linearCombination ℚ g (Finsupp.single i r))) = Finsupp.single i r
    rw [Finsupp.linearCombination_single, map_smul, map_smul, hg, Finsupp.smul_single,
      smul_eq_mul, mul_one]
  let b : ℕ → K := fun i => -L (g i)
  have hb : Finsupp.linearCombination ℚ b = -(L.comp s) := by
    apply Finsupp.lhom_ext
    intro i r
    change Finsupp.linearCombination ℚ b (Finsupp.single i r) =
      -L (Finsupp.linearCombination ℚ g (Finsupp.single i r))
    rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
    exact smul_neg r (L (g i))
  refine ⟨b, ?_, ?_⟩
  · intro x
    let v := pp (e' x)
    have hsec : pp (e' (s v)) = v := LinearMap.congr_fun hs v
    have hreg : PoleLE (e' (x - s v)) 0 := by
      rw [← pp_eq_zero_iff, map_sub, map_sub, hsec]
      exact sub_self v
    have hz := mem_orthogonal.mp ha (e (x - s v)) ⟨x - s v, rfl, hreg⟩
    rw [hL, map_sub] at hz
    rw [hL, pair_eq_linearCombination, hb]
    change L x + -L (s v) = 0
    rwa [← sub_eq_add_neg]
  · intro d hd
    funext i
    have h := hd (g i)
    rw [pair_single (hg i), hL] at h
    exact eq_neg_of_add_eq_zero_right h

/-- This is precisely the two-constant-term identity before applying
the width factor 1/p at the second cusp. -/
theorem HasSecondMonomials.extend_constant (hm : HasSecondMonomials e e')
    (ha : a ∈ orthogonal (regularTests e e') K) :
    ∃ b : ℕ → K, ∀ x : V,
      ((e x).map (Rat.castHom K) * (logSeries a : K⸨X⸩)).coeff 0 +
      ((e' x).map (Rat.castHom K) * (logSeries b : K⸨X⸩)).coeff 0 = 0 := by
  obtain ⟨b, hb, _⟩ := hm.extend_unique ha
  exact ⟨b, fun x => by simpa only [pair_eq_constant] using hb x⟩

theorem HasSecondMonomials.mem_span (hm : HasSecondMonomials e e')
    (hab : ∀ x : V, pair (e x) a + pair (e' x) b = 0)
    {S : Submodule ℤ K} (ha : ∀ j, a j ∈ S) (i : ℕ) : b i ∈ S := by
  obtain ⟨x, hx, hx'⟩ := hm.exists_single i
  have h := hab x
  rw [pair_single hx'] at h
  rw [eq_neg_of_add_eq_zero_right h]
  apply S.neg_mem
  unfold pair Finsupp.sum
  refine S.sum_mem fun j _ => ?_
  change (pp (e x) j : K) * a j ∈ S
  have hint : pp (e x) j ∈ (⊥ : Subring ℚ) := hx _
  obtain ⟨z, hz⟩ := Subring.mem_bot.mp hint
  rw [← hz, Rat.cast_intCast, ← zsmul_eq_mul]
  exact S.smul_mem z (ha j)

/-- No additional denominator is needed for the second sequence G. -/
theorem HasSecondMonomials.clear_both (hm : HasSecondMonomials e e')
    {F : Set ℚ⸨X⸩} {c : ℕ} (hF : HasPoles F c) {a b : ℕ → ℚ}
    (ha : a ∈ orthogonal F ℚ) (hab : ∀ x : V, pair (e x) a + pair (e' x) b = 0)
    (i : ℕ) : (denominator a c : ℚ) * a i ∈ (⊥ : Subring ℚ) ∧
      (denominator a c : ℚ) * b i ∈ (⊥ : Subring ℚ) := by
  refine ⟨hF.clear_denominator ha i, ?_⟩
  obtain ⟨x, hx, hx'⟩ := hm.exists_single i
  have h := hab x
  rw [pair_single hx'] at h
  rw [eq_neg_of_add_eq_zero_right h, mul_neg, pair, Finsupp.sum, Finset.mul_sum]
  apply neg_mem
  refine (⊥ : Subring ℚ).sum_mem fun j _ => ?_
  have hj : pp (e x) j ∈ (⊥ : Subring ℚ) := hx _
  rw [Rat.cast_id, mul_left_comm]
  exact mul_mem hj (hF.clear_denominator ha j)

end PrincipalPart

end
end PrincipalPartExtension

section PrincipalPartCusp

/-!
The second sequence in §6.1 is explicitly -U_p a. The proof uses paired
principal parts in a common ring. Even the integral polynomial test ring
suffices. Neither primality nor the modular polynomial is required.
-/

noncomputable section

open scoped LaurentSeries

namespace PrincipalPart

def upIndex (p i : ℕ) : ℕ := p * (i + 1) - 1

def up {K : Type*} (p : ℕ) (a : ℕ → K) (i : ℕ) : K := a (upIndex p i)

/-- The left side specializes definitionally to OddPrimitive.hecke p a (p-1) i. -/
theorem hecke_level_apply {K : Type*} [AddCommMonoid K] {p : ℕ} (hp : p.Prime)
    (a : ℕ → K) (i : ℕ) :
    (∑ d ∈ (Nat.gcd (p - 1 + 1) (i + 1)).divisors.filter (fun d => ¬ p ∣ d),
      d • a ((p - 1 + 1) * (i + 1) / d ^ 2 - 1)) = up p a i := by
  rw [Nat.sub_add_cancel hp.pos]
  have h : (Nat.gcd p (i + 1)).divisors.filter (fun d => ¬ p ∣ d) = {1} := by
    ext d
    rw [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd, _⟩, hn⟩
      rcases (Nat.dvd_prime hp).mp (dvd_trans hd (Nat.gcd_dvd_left _ _)) with h | h
      · exact h
      · exact (hn (dvd_of_eq h.symm)).elim
    · rintro rfl
      exact ⟨⟨one_dvd _, (Nat.gcd_pos_of_pos_left _ hp.pos).ne'⟩, hp.not_dvd_one⟩
  simp only [h, Finset.sum_singleton, one_pow, Nat.div_one, one_smul, up, upIndex]

theorem upIndex_succ (p : ℕ) [NeZero p] (i : ℕ) :
    upIndex p i + 1 = p * (i + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (NeZero.pos p) (Nat.succ_pos i))

theorem upIndex_injective (p : ℕ) [NeZero p] : Function.Injective (upIndex p) := by
  intro i j h
  have he : p * (i + 1) = p * (j + 1) := by rw [← upIndex_succ, ← upIndex_succ, h]
  exact Nat.succ.inj (mul_left_cancel₀ (NeZero.ne p) he)

theorem pp_dilate_upIndex (p : ℕ) [NeZero p] (f : ℚ⸨X⸩) (i : ℕ) :
    pp (dilate p f) (upIndex p i) = pp f i := by
  rw [pp_apply, pp_apply, upIndex_succ, Nat.cast_mul, ← mul_neg, coeff_dilate]

theorem pp_dilate_single (p : ℕ) [NeZero p] {f : ℚ⸨X⸩} {i : ℕ}
    (hf : pp f = Finsupp.single i 1) :
    pp (dilate p f) = Finsupp.single (upIndex p i) 1 := by
  apply Finsupp.ext
  intro j
  by_cases h : p ∣ j + 1
  · obtain ⟨k, hk⟩ := h
    cases k with
    | zero => simp at hk
    | succ k =>
      have hj : j = upIndex p k := Nat.succ.inj (hk.trans (upIndex_succ p k).symm)
      simp only [hj, pp_dilate_upIndex, hf, Finsupp.single_apply, (upIndex_injective p).eq_iff]
  · have hj : j ≠ upIndex p i := by
      intro he
      exact h ⟨i + 1, by rw [he, upIndex_succ]⟩
    rw [Finsupp.single_eq_of_ne hj, pp_apply]
    exact coeff_dilate_zero (by simpa only [dvd_neg, Int.natCast_dvd_natCast] using h)

/-- An additive group containing the rows of all powers of J already
contains every integral basis row. -/
private theorem single_mem_of_powers (B : AddSubgroup (ℕ →₀ ℚ)) {J : ℚ⸨X⸩}
    (hJ : IntegralPole J 1) (hp : ∀ i : ℕ, pp (J ^ (i + 1)) ∈ B) (i : ℕ) :
    Finsupp.single i (1 : ℚ) ∈ B := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let u := pp (J ^ (i + 1))
    have hu : IntegralPole (J ^ (i + 1)) (i + 1) := by
      simpa only [one_mul] using hJ.pow (i + 1)
    have htop : u i = 1 := hu.leading
    have hlow : (∑ j ∈ Finset.range i, Finsupp.single j (u j)) ∈ B := by
      refine B.sum_mem fun j hj => ?_
      have hint : u j ∈ (⊥ : Subring ℚ) := hu.integral _
      obtain ⟨z, hz⟩ := Subring.mem_bot.mp hint
      have h := B.zsmul_mem (ih j (Finset.mem_range.mp hj)) z
      rwa [Finsupp.smul_single, zsmul_eq_mul, mul_one, hz] at h
    have hsum := Finsupp.sum_single u
    rw [Finsupp.sum_of_support_subset u (pp_support hu.lower) Finsupp.single (by simp),
      Finset.sum_range_succ, htop] at hsum
    have hmem : u ∈ B := hp i
    rw [← hsum] at hmem
    simpa only [add_sub_cancel_left] using B.sub_mem hmem hlow

variable {A : Type*} [CommRing A] {p : ℕ} [NeZero p]
variable {K : Type*} [Field K] [CharZero K] {a : ℕ → K}

/-- Restrict to the equalizer before eliminating. This preserves the
relation between the two entire expansions at every subtraction. -/
theorem paired_single (e e' : A →+* ℚ⸨X⸩) {Y : A} (hY : IntegralPole (e' Y) 1)
    (hd : e Y = dilate p (e' Y)) (i : ℕ) :
    ∃ x : A, pp (e x) = Finsupp.single (upIndex p i) 1 ∧
      pp (e' x) = Finsupp.single i 1 := by
  let S := e.eqLocus ((dilate p).comp e')
  let y : S := ⟨Y, hd⟩
  let φ : S →+ (ℕ →₀ ℚ) := pp.toAddMonoidHom.comp (e'.comp S.subtype).toAddMonoidHom
  have hp (j : ℕ) : pp (e' Y ^ (j + 1)) ∈ φ.range := by
    refine ⟨y ^ (j + 1), ?_⟩
    exact congrArg pp (map_pow (e'.comp S.subtype) y (j + 1))
  obtain ⟨x, hx⟩ := single_mem_of_powers φ.range hY hp i
  have h₁ : e x.val = dilate p (e' x.val) := x.property
  have h₂ : pp (e' x.val) = Finsupp.single i 1 := hx
  exact ⟨x.val, by rw [h₁]; exact pp_dilate_single p h₂, h₂⟩

/-- For an additive test space, clear one rational denominator at each
step. This also works for tests which do not form a ℚ-vector space. -/
private theorem vanish_of_singles (π : A →+ (ℕ →₀ ℚ)) (d : A →+ K)
    (hzero : ∀ x, π x = 0 → d x = 0)
    (hs : ∀ i, ∃ g, π g = Finsupp.single i 1 ∧ d g = 0) (x : A) : d x = 0 := by
  have reduce (m : ℕ) (y : A) (hy : ∀ j ≥ m, π y j = 0) : d y = 0 := by
    induction m generalizing y with
    | zero => exact hzero y (Finsupp.ext fun j => hy j (Nat.zero_le _))
    | succ m ih =>
      obtain ⟨g, hg, hd⟩ := hs m
      let q := π y m
      have hz : d ((q.den : ℤ) • y - q.num • g) = 0 := by
        apply ih
        intro j hj
        simp only [map_sub, map_zsmul, hg, Finsupp.sub_apply, Finsupp.smul_apply]
        rcases hj.eq_or_lt with he | hlt
        · subst j
          rw [Finsupp.single_eq_same, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, mul_one]
          change (q.den : ℚ) * q - (q.num : ℚ) = 0
          rw [mul_comm, Rat.mul_den_eq_num, sub_self]
        · rw [hy j hlt, Finsupp.single_eq_of_ne hlt.ne', smul_zero, smul_zero, sub_zero]
      rw [map_sub, map_zsmul, map_zsmul, hd, smul_zero, sub_zero, zsmul_eq_mul,
        Int.cast_natCast] at hz
      exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr q.den_nz)
  refine reduce ((π x).support.sup id + 1) x ?_
  intro j hj
  by_contra hne
  exact (not_lt_of_ge hj) (Finset.mem_range.mp
    ((π x).support.subset_range_sup_succ (Finsupp.mem_support_iff.mpr hne)))

/-- Thus the second sequence in the sum-of-residues convention is -U_p a. -/
theorem pair_up (e e' : A →+* ℚ⸨X⸩) {Y : A} (hY : IntegralPole (e' Y) 1)
    (hd : e Y = dilate p (e' Y))
    (ha : ∀ x, PoleLE (e' x) 0 → pair (e x) a = 0) (x : A) :
    pair (e x) a = pair (e' x) (up p a) := by
  let π := pp.toAddMonoidHom.comp e'.toAddMonoidHom
  let d := (Finsupp.linearCombination ℚ a).toAddMonoidHom.comp
    (pp.toAddMonoidHom.comp e.toAddMonoidHom) -
    (Finsupp.linearCombination ℚ (up p a)).toAddMonoidHom.comp π
  have hd₀ (y : A) : d y = pair (e y) a - pair (e' y) (up p a) := by
    rw [pair_eq_linearCombination, pair_eq_linearCombination] <;> rfl
  rw [← sub_eq_zero, ← hd₀]
  refine vanish_of_singles π d ?_ ?_ x
  · intro y hy
    change pp (e' y) = 0 at hy
    rw [hd₀, ha y ((pp_eq_zero_iff _).mp hy), pair_eq_linearCombination, hy, map_zero, sub_zero]
  · intro i
    obtain ⟨g, h₁, h₂⟩ := paired_single e e' hY hd i
    refine ⟨g, h₂, ?_⟩
    rw [hd₀, pair_single h₁, pair_single h₂, up, sub_self]

theorem up_up (e e' : A →+* ℚ⸨X⸩) {J Y : A} (hY : IntegralPole (e' Y) 1)
    (hdY : e Y = dilate p (e' Y)) (hJ : IntegralPole (e J) 1)
    (hdJ : e' J = dilate p (e J))
    (ha : ∀ x, PoleLE (e' x) 0 → pair (e x) a = 0) : up p (up p a) = a := by
  funext i
  obtain ⟨x, h₁, h₂⟩ := paired_single e' e hJ hdJ i
  have h := pair_up e e' hY hdY ha x
  rw [pair_single h₂, pair_single h₁] at h
  exact h.symm

theorem up_mem_of_swap (e e' : A →+* ℚ⸨X⸩) {Y : A} (hY : IntegralPole (e' Y) 1)
    (hd : e Y = dilate p (e' Y)) (ha : ∀ x, PoleLE (e' x) 0 → pair (e x) a = 0)
    {F : Set ℚ⸨X⸩} (hswap : ∀ f ∈ F, ∃ x, e' x = f ∧ PoleLE (e x) 0) :
    up p a ∈ orthogonal F K := by
  refine mem_orthogonal.mpr fun f hf => ?_
  obtain ⟨x, rfl, hx⟩ := hswap f hf
  rw [← pair_up e e' hY hd ha, pair_eq_linearCombination, (pp_eq_zero_iff _).mpr hx, map_zero]

private theorem eval_swap (J Y : ℚ⸨X⸩) (P : MvPolynomial (Fin 2) ℤ) :
    evalPair J Y (MvPolynomial.rename ![(1 : Fin 2), 0] P) = evalPair Y J P := by
  have h : ![J, Y] ∘ ![(1 : Fin 2), 0] = ![Y, J] := by
    funext i
    fin_cases i <;> rfl
  simp only [evalPair, MvPolynomial.eval₂Hom_rename, h]

/-- The polynomial tests themselves have the swap symmetry for every J. -/
theorem up_seriesTests {J : ℚ⸨X⸩} (hJ : IntegralPole J 1)
    (ha : a ∈ orthogonal (seriesTests J p) K) :
    up p a ∈ orthogonal (seriesTests J p) K ∧ up p (up p a) = a := by
  let Y := dilate p J
  let e := evalPair J Y
  let e' := evalPair Y J
  have hx : e (MvPolynomial.X 0) = J := MvPolynomial.eval₂Hom_X' _ _ _
  have hy : e' (MvPolynomial.X 1) = J := MvPolynomial.eval₂Hom_X' _ _ _
  have hx' : e' (MvPolynomial.X 0) = Y := MvPolynomial.eval₂Hom_X' _ _ _
  have hy' : e (MvPolynomial.X 1) = Y := MvPolynomial.eval₂Hom_X' _ _ _
  have hreg : ∀ x, PoleLE (e' x) 0 → pair (e x) a = 0 :=
    fun x h => mem_orthogonal.mp ha (e x) ⟨x, rfl, h⟩
  have hY : IntegralPole (e' (MvPolynomial.X 1)) 1 := by rw [hy]; exact hJ
  have hdY : e (MvPolynomial.X 1) = dilate p (e' (MvPolynomial.X 1)) := by rw [hy', hy]
  refine ⟨up_mem_of_swap e e' hY hdY hreg ?_, up_up e e' hY hdY
    (J := MvPolynomial.X 0) (by rw [hx]; exact hJ) (by rw [hx', hx]) hreg⟩
  rintro f ⟨P, rfl, hP⟩
  refine ⟨MvPolynomial.rename ![(1 : Fin 2), 0] P, eval_swap Y J P, ?_⟩
  change PoleLE (evalPair J Y _) 0
  rw [eval_swap]
  exact hP

end PrincipalPart

end
end PrincipalPartCusp

section PrincipalPartBaseChange

/-!
Scalar extension for the orthogonal space of rational principal parts.
The initial segment bound ensures that only finitely many rational coordinates of
the coefficient field are required for any given orthogonal sequence.
-/

noncomputable section

open scoped LaurentSeries TensorProduct

namespace PrincipalPart

variable {F : Set ℚ⸨X⸩} {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

theorem map_orthogonal (φ : K →ₗ[ℚ] L) {a : ℕ → K} (ha : a ∈ orthogonal F K) :
    (fun i => φ (a i)) ∈ orthogonal F L := by
  refine mem_orthogonal.mpr fun f hf => ?_
  have h := congrArg φ (mem_orthogonal.mp ha f hf)
  simp only [pair, Finsupp.sum, ← Rat.smul_def, map_sum, map_smul, map_zero] at h ⊢
  exact h

/-- Rational coefficient functionals preserve all the tests simultaneously. -/
def mapCoeffs (F : Set ℚ⸨X⸩) (φ : K →ₗ[ℚ] L) :
    orthogonal F K →ₗ[ℚ] orthogonal F L where
  toFun a := ⟨fun i => φ (a.val i), map_orthogonal φ a.property⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact map_add φ (a.val i) (b.val i)
  map_smul' q a := by
    apply Subtype.ext
    funext i
    exact map_smul φ q (a.val i)

def baseChange (F : Set ℚ⸨X⸩) (K : Type*) [Field K] [CharZero K] :
    K ⊗[ℚ] (orthogonal F ℚ) →ₗ[K] orthogonal F K :=
  (mapCoeffs F (Algebra.linearMap ℚ K)).liftBaseChange K

@[simp] theorem coeff_baseChange_tmul (r : K) (a : orthogonal F ℚ) (i : ℕ) :
    coeff F K i (baseChange F K (r ⊗ₜ[ℚ] a)) = r * (coeff F ℚ i a : K) := rfl

/-- Coordinate j in a rational basis of K commutes with evaluation at i. -/
theorem coeff_tensor_coord {ι : Type*} [DecidableEq ι] (B : Module.Basis ι ℚ K)
    (t : K ⊗[ℚ] (orthogonal F ℚ)) (i : ℕ) (j : ι) :
    coeff F ℚ i (TensorProduct.equivFinsuppOfBasisLeft B t j) =
      B.coord j (coeff F K i (baseChange F K t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul r a =>
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul,
      coeff_baseChange_tmul, mul_comm r, ← Rat.smul_def, map_smul]
    exact mul_comm _ _
  | add x y hx hy =>
    simp only [map_add, Finsupp.add_apply, hx, hy]

theorem baseChange_injective (F : Set ℚ⸨X⸩) (K : Type*) [Field K] [CharZero K] :
    Function.Injective (baseChange F K) := by
  classical
  let B := Module.Free.chooseBasis ℚ K
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  apply (TensorProduct.equivFinsuppOfBasisLeft (N := ↥(orthogonal F ℚ)) B).injective
  rw [map_zero]
  apply Finsupp.ext
  intro j
  rw [Finsupp.zero_apply]
  apply detect
  intro i
  rw [coeff_tensor_coord, ht, map_zero, map_zero]

variable {c : ℕ} (K)

/-- Recover a tensor by taking just the basis coordinates occurring in
the first c coefficients. The remaining equalities follow by injectivity. -/
theorem HasPoles.baseChange_surjective (hF : HasPoles F c) :
    Function.Surjective (baseChange F K) := by
  classical
  intro a
  let B := Module.Free.chooseBasis ℚ K
  let s := (Finset.range c).biUnion fun i => (B.repr (a.val i)).support
  let w := fun j => mapCoeffs F (B.coord j) a
  refine ⟨∑ j ∈ s, B j ⊗ₜ[ℚ] w j, ?_⟩
  apply hF.restrict_injective K
  funext i
  change coeff F K i (baseChange F K (∑ j ∈ s, B j ⊗ₜ[ℚ] w j)) = a.val i
  rw [map_sum, map_sum]
  have hs : (B.repr (a.val i)).support ⊆ s :=
    fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr i.isLt, hj⟩
  have h := B.linearCombination_repr (a.val i)
  rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)] at h
  refine (Finset.sum_congr rfl fun j _ => ?_).trans h
  rw [coeff_baseChange_tmul, Rat.smul_def]
  exact mul_comm _ _

/-- The tensor space used by HeckeDual can be evaluated as sequences. -/
def HasPoles.baseChangeEquiv (hF : HasPoles F c) :
    K ⊗[ℚ] (orthogonal F ℚ) ≃ₗ[K] orthogonal F K :=
  LinearEquiv.ofBijective (baseChange F K)
    ⟨baseChange_injective F K, hF.baseChange_surjective K⟩

theorem HasPoles.finrank_eq (hF : HasPoles F c) :
    Module.finrank K (orthogonal F K) = Module.finrank ℚ (orthogonal F ℚ) := by
  rw [← (hF.baseChangeEquiv K).finrank_eq, Module.finrank_baseChange]

end PrincipalPart

end
end PrincipalPartBaseChange
