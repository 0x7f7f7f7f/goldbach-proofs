import Conjectures.TriangleLogSaving.Dy03LowSieve.Dy03Part01
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Periodic
import Mathlib.NumberTheory.Chebyshev

-- Dy03Width
/-! 整数和素数两种抽样的许可格数完全相同。已在模数中固定的素因子必须从筛积中删除。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def freePrimes (z d : ℕ) := (primes z).filter fun p => ¬p ∣ d

def SmoothAt (z d : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ z

variable {x y d e D z : ℕ}

theorem smooth_of_le (hd : 0 < d) (hle : d ≤ z) : SmoothAt z d :=
  fun _ _ h => (Nat.le_of_dvd hd h).trans hle

theorem SmoothAt.mono (h : SmoothAt D d) (hle : D ≤ z) : SmoothAt z d :=
  fun p hp hpd => (h p hp hpd).trans hle

theorem SmoothAt.lcm (he : SmoothAt z e) (hd : SmoothAt z d) : SmoothAt z (Nat.lcm e d) := by
  intro p hp hl
  rcases hp.dvd_mul.mp (hl.trans (Nat.lcm_dvd_mul e d)) with h | h
  · exact he p hp h
  · exact hd p hp h

theorem free_spec {p : ℕ} :
    p ∈ freePrimes z d ↔ (Nat.Prime p ∧ p ≤ z) ∧ ¬p ∣ d := by
  simp only [freePrimes,mem_filter,mem_primes]

theorem free_coprime {p : ℕ} (hp : p ∈ freePrimes z d) : d.Coprime p :=
  ((free_spec.mp hp).1.1.coprime_iff_not_dvd.mpr (free_spec.mp hp).2).symm

theorem factor_split (hd : 0 < d) (hs : SmoothAt z d) (α : Mass) :
    factor (freePrimes z d) α * factor d.primeFactors α = factor (primes z) α := by
  have hu : freePrimes z d ∪ d.primeFactors = primes z := by
    ext p
    rw [mem_union,free_spec,Nat.mem_primeFactors,mem_primes]
    constructor
    · rintro (h|h)
      · exact h.1
      · exact ⟨h.1,hs p h.1 h.2.1⟩
    · intro h
      by_cases hpd : p ∣ d
      · exact Or.inr ⟨h.1,hpd,hd.ne'⟩
      · exact Or.inl ⟨h,hpd⟩
  have hj : Disjoint (freePrimes z d) d.primeFactors :=
    disjoint_left.mpr fun _ h h' => (free_spec.mp h).2 (Nat.mem_primeFactors.mp h').2.1
  unfold factor
  rw [← prod_union hj,hu]

theorem totient_real (d : ℕ) :
    (d.totient:ℝ) = d * ∏ p ∈ d.primeFactors, (1 - 1/(p:ℝ)) := by
  have h := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at h
  simpa only [one_div] using h

theorem width_totient (y d : ℕ) :
    width y d = d.totient * factor d.primeFactors (loss y) := by
  simp only [width, factor,combined,sub_sub_cancel,totient_real,prod_mul_distrib,mul_assoc]

theorem width_gcd_lcm (y : ℕ) (he : 0 < e) (hd : 0 < d) :
    width y (Nat.gcd e d) * width y (Nat.lcm e d) = width y e * width y d := by
  have hl := Nat.lcm_pos he hd
  have hp : (Nat.lcm e d).primeFactors = e.primeFactors ∪ d.primeFactors := by
    apply Subset.antisymm
    · rw [← Nat.primeFactors_mul he.ne' hd.ne']
      exact Nat.primeFactors_mono (Nat.lcm_dvd_mul e d) (Nat.mul_pos he hd).ne'
    · exact union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left e d) hl.ne')
        (Nat.primeFactors_mono (Nat.dvd_lcm_right e d) hl.ne')
  unfold width factor
  rw [hp,Nat.primeFactors_gcd he.ne' hd.ne',mul_mul_mul_comm,← Nat.cast_mul,
    Nat.gcd_mul_lcm,Nat.cast_mul,mul_comm (∏ p ∈ e.primeFactors ∩ d.primeFactors, _),
    prod_union_inter,mul_mul_mul_comm]

theorem saving_extend (h : y ≤ z) :
    factor (primes z) (loss y) = saving y := by
  refine (prod_subset (primes_mono h) ?_).symm
  intro p hp hpy
  have hn : ¬(2 < p ∧ p ≤ y) :=
    fun hh => hpy (mem_primes.mpr ⟨(mem_primes.mp hp).1,hh.2⟩)
  simp only [loss,ite_eq_right hn,sub_zero]

theorem combined_total (h : y ≤ z) :
    factor (primes z) (combined y) = wheel z * saving y := by
  rw [← saving_extend h]
  simp only [factor,combined,sub_sub_cancel,prod_mul_distrib,wheel]

theorem prime_main (hd : 0 < d) (hs : SmoothAt z d) (hy : y ≤ z) (M : ℝ) :
    M / d.totient * factor (freePrimes z d) (loss y) = M * saving y / width y d := by
  have ha : (d.totient:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd).ne'
  have hb : 0 < factor d.primeFactors (loss y) :=
    factor_pos fun _ h => (loss_bounds y (Nat.mem_primeFactors.mp h).1).2.1
  rw [← saving_extend hy, ← factor_split hd hs, width_totient]
  field_simp

theorem plain_main (hd : 0 < d) (hs : SmoothAt z d) (hy : y ≤ z) (M : ℝ) :
    M / d * factor (freePrimes z d) (combined y) = M * (wheel z * saving y) / width y d := by
  have ha : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hb : 0 < factor d.primeFactors (combined y) :=
    factor_pos fun _ h => (combined_bounds y (Nat.mem_primeFactors.mp h).1).2.1
  rw [← combined_total hy, ← factor_split hd hs, width]
  field_simp

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Data
/-! 把普通区间和素数区间的原始余类估计接入相同的截断筛。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def PlainEstimate (S : Finset ℕ) (M : ℝ) (Q : ℕ) (E : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ Q → ∀ a : ℕ, |((cell S d a).card:ℝ) - M / d| ≤ E

def PrimeEstimate (S : Finset ℕ) (M : ℝ) (Q : ℕ) (E : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ Q → ∀ a : ℕ, a.Coprime d →
    |((cell S d a).card:ℝ) - M / d.totient| ≤ E

def primeRate (p : ℕ) := 1 / ((p:ℝ) - 1)
def plainRate (p : ℕ) := 1 / (p:ℝ)

variable {S : Finset ℕ} {M E : ℝ} {X y D z Q d a p i : ℕ}

theorem pure.extend (hX : pure X) (hp : Nat.Prime p) (hd : d.Coprime p)
    (ha : a.Coprime d) (hi : i ∈ primeBad X y p) :
    (joinClass d p a i).Coprime (d*p) := by
  obtain ⟨hp2,_,hi⟩ := primeBad_spec.mp hi
  have hc := (hp.coprime_iff_not_dvd.mpr (hX.2 p hp hp2)).symm
  have hix : i ≡ X [MOD p] := by rw [hi]; exact Nat.mod_mod _ _
  rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,
    (join_left hd a i).gcd_eq,((join_right hd a i).trans hix).gcd_eq]
  exact ⟨ha,hc⟩

theorem PrimeEstimate.data (h : PrimeEstimate S M Q E) (hX : pure X)
    (hM : 0 ≤ M) (he : 0 ≤ E) (hz : 1 ≤ z) (y : ℕ) :
    SieveData S (primes z) (primeBad X y) (fun d => M / d.totient) primeRate
      (fun d a => a.Coprime d) z Q E := by
  refine ⟨he,hz,fun _ _ => div_nonneg hM (Nat.cast_nonneg _), h,
    fun _ hp => (mem_primes.mp hp).1,fun _ hp => (mem_primes.mp hp).2,
    fun p _ => (primeBad_small X y p).trans (by decide),?_,?_,?_,?_⟩
  · intro p hp i hi
    rw [(primeBad_spec.mp hi).2.2]
    exact Nat.mod_lt _ (mem_primes.mp hp).1.pos
  · intro p hp
    have hl := loss_bounds y (mem_primes.mp hp).1
    rw [show localLoss (primeBad X y) primeRate p = loss y p from loss_primeBad _ _ _]
    exact ⟨hl.1,hl.2.1.le⟩
  · intro p hp d _ hd
    have hpr := (mem_primes.mp hp).1
    rw [Nat.totient_mul hd,Nat.totient_prime hpr,Nat.cast_mul,Nat.cast_sub hpr.one_le,
      Nat.cast_one,primeRate,div_mul_eq_div_div,one_div,div_eq_mul_inv (M / _)]
  · intro p hp d _ hd a ha i hi
    exact hX.extend (mem_primes.mp hp).1 hd ha hi

theorem PlainEstimate.data (h : PlainEstimate S M Q E) (hX : pure X)
    (hM : 0 ≤ M) (he : 0 ≤ E) (hz : 1 ≤ z) (hy : y ≤ D) :
    SieveData S (primes z) (plainBad X y D) (fun d => M / d) plainRate
      (fun _ _ => True) z Q E := by
  refine ⟨he,hz,fun _ _ => div_nonneg hM (Nat.cast_nonneg _),fun d hd hq a _ => h d hd hq a,
    fun _ hp => (mem_primes.mp hp).1,fun _ hp => (mem_primes.mp hp).2,
    fun p _ => plainBad_small _ _ _ p,?_,?_,?_,fun _ _ _ _ _ _ _ _ _ => trivial⟩
  · exact fun p hp _ hi => plainBad_lt X y D (mem_primes.mp hp).1 hi
  · intro p hp
    have hl := combined_bounds y (mem_primes.mp hp).1
    rw [show localLoss (plainBad X y D) plainRate p = combined y p from
      loss_plainBad hX hy (mem_primes.mp hp).1]
    exact ⟨hl.1,hl.2.1.le⟩
  · intro p _ d _ _
    rw [Nat.cast_mul,plainRate,div_mul_eq_div_div,one_div,div_eq_mul_inv (M / _)]

theorem cell_skip {b : Exclusions}
    (ha : ∀ p ∈ primes z, p ∣ d → a % p ∉ b p) :
    cell (keep S b (primes z)) d a = cell (keep S b (freePrimes z d)) d a := by
  ext n
  simp only [mem_cell,mem_keep,freePrimes,mem_filter]
  constructor
  · exact fun h => ⟨⟨h.1.1, fun p hp => h.1.2 p hp.1⟩,h.2⟩
  · rintro ⟨⟨hn,hp⟩,he⟩
    refine ⟨⟨hn,?_⟩,he⟩
    intro p hmem
    by_cases hpd : p ∣ d
    · rw [show n % p = a % p from Nat.ModEq.of_dvd hpd he]
      exact ha p hmem hpd
    · exact hp p ⟨hmem,hpd⟩

theorem budget_congr {P : Finset ℕ} {α β : Mass} (h : ∀ p ∈ P, α p = β p)
    (E T M : ℝ) (k : ℕ) :
    budget P α E T M k = budget P β E T M k := by
  have he : tilt P α T = tilt P β T := prod_congr rfl fun p hp => by rw [h p hp]
  rw [budget,he,budget]

theorem factor_congr {P : Finset ℕ} {α β : Mass} (h : ∀ p ∈ P, α p = β p) :
    factor P α = factor P β := prod_congr rfl fun p hp => by rw [h p hp]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Permit
/-! 许可条件按素数而不是按模数列举。两格相容时，合并后的代表元仍许可。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def Permit (X y D d a : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∣ d → p ≤ D ∧ a % p ∉ plainBad X y D p

def Safe (X y D a : ℕ) : Prop :=
  ∀ p ∈ primes D, a % p ∉ plainBad X y D p

def fromPrimes (S : Finset ℕ) (X y D : ℕ) := keep S (primeBad X y) (primes D)

def band (I : Finset ℕ) (X y D z : ℕ) := keep I (plainBad X y D) (primes z)

def reserve (I : Finset ℕ) (X y D : ℕ) := band I X y D D \ band I X y D (D^2)

variable {S I : Finset ℕ} {X y D d e a m n z : ℕ}

theorem Safe.permit (h : Safe X y D a) (hd : d ∈ Icc 1 D) :
    Permit X y D d a := by
  intro p hp hp'
  have hle := (Nat.le_of_dvd (mem_Icc.mp hd).1 hp').trans (mem_Icc.mp hd).2
  exact ⟨hle,h p (mem_primes.mpr ⟨hp,hle⟩)⟩

theorem Permit.smooth (h : Permit X y D d a) : SmoothAt D d :=
  fun p hp hpd => (h p hp hpd).1

theorem Permit.coprime (h : Permit X y D d a) : a.Coprime d := by
  apply Nat.coprime_of_dvd'
  intro p hp hpa hpd
  obtain ⟨hle,ha⟩ := h p hp hpd
  rw [plainBad,ite_eq_left hle,Nat.mod_eq_zero_of_dvd hpa] at ha
  exact False.elim (ha (mem_insert_self _ _))

theorem Permit.join (he : Permit X y D e m) (hd : Permit X y D d n)
    (ham : a ≡ m [MOD e]) (han : a ≡ n [MOD d]) : Permit X y D (Nat.lcm e d) a := by
  intro p hp hl
  rcases hp.dvd_mul.mp (hl.trans (Nat.lcm_dvd_mul e d)) with h | h
  · rw [show a % p = m % p from ham.of_dvd h]
    exact he p hp h
  · rw [show a % p = n % p from han.of_dvd h]
    exact hd p hp h

theorem Permit.prime (h : Permit X y D d a) :
    ∀ p ∈ primes D, p ∣ d → a % p ∉ primeBad X y p := by
  intro p hp hpd
  obtain ⟨hle,ha⟩ := h p (mem_primes.mp hp).1 hpd
  rw [plainBad,ite_eq_left hle] at ha
  exact fun hi => ha (mem_insert_of_mem hi)

theorem Permit.plain (h : Permit X y D d a) :
    ∀ p ∈ primes z, p ∣ d → a % p ∉ plainBad X y D p :=
  fun p hp hpd => (h p (mem_primes.mp hp).1 hpd).2

theorem safe_prime (hs : ∀ q ∈ S, Nat.Prime q ∧ D < q)
    (h : a ∈ fromPrimes S X y D) : Safe X y D a := by
  obtain ⟨ha,hb⟩ := mem_keep.mp h
  obtain ⟨hp,hgt⟩ := hs a ha
  intro p hpr
  obtain ⟨hprime,hle⟩ := mem_primes.mp hpr
  rw [plainBad,ite_eq_left hle]
  intro hi
  rcases mem_insert.mp hi with h0 | hi
  · have hpd := Nat.dvd_of_mod_eq_zero h0
    have he := (Nat.dvd_prime hp).mp hpd
    exact he.elim hprime.ne_one (fun eq => (not_le.mpr hgt) (eq ▸ hle))
  · exact hb p hpr hi

theorem safe_reserve (h : a ∈ reserve I X y D) : Safe X y D a :=
  (mem_keep.mp (mem_sdiff.mp h).1).2

theorem band_subset (I : Finset ℕ) (X y D : ℕ) :
    band I X y D (D^2) ⊆ band I X y D D := by
  intro a h
  obtain ⟨ha,hp⟩ := mem_keep.mp h
  have hd : D ≤ D^2 := Nat.le_self_pow (by decide) D
  exact mem_keep.mpr ⟨ha,fun p h => hp p (primes_mono hd h)⟩

theorem reserve_cell (I : Finset ℕ) (X y D d a : ℕ) :
    ((cell (reserve I X y D) d a).card:ℝ) =
      (cell (band I X y D D) d a).card - (cell (band I X y D (D^2)) d a).card := by
  have hs : cell (band I X y D (D^2)) d a ⊆ cell (band I X y D D) d a :=
    filter_subset_filter _ (band_subset I X y D)
  have he : cell (reserve I X y D) d a =
      cell (band I X y D D) d a \ cell (band I X y D (D^2)) d a := by
    ext m
    simp only [mem_cell,reserve,mem_sdiff]
    tauto
  rw [he,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Estimates
/-! 统一控制素数端、整数端以及两个筛集之差的单格误差。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

def harmonic (z : ℕ) := ∑ p ∈ primes z, 1 / (p:ℝ)

def ceilingError (Z : ℕ) (E T N : ℝ) (k : ℕ) :=
  (1 + 2 * ((Z:ℝ) + 1))^k * E + (T⁻¹)^k * exp (2*T*harmonic Z) * N

variable {P I S : Finset ℕ} {X y D z Z Q d a k : ℕ} {E T N M R : ℝ} {α : Mass}

theorem tilt_cap (hp : P ⊆ primes Z)
    (hα : ∀ p ∈ P, 0 ≤ α p ∧ α p ≤ 2 / (p:ℝ)) (ht : 0 < T) :
    tilt P α T ≤ exp (2*T*harmonic Z) := by
  calc
    _ ≤ ∏ p ∈ P, exp (2*T*(1/(p:ℝ))) := by
      apply prod_le_prod₀
      · exact fun p h => add_nonneg zero_le_one (mul_nonneg ht.le (hα p h).1)
      · intro p h
        apply le_trans _ (add_one_le_exp _)
        rw [add_comm 1,add_le_add_iff_right]
        convert mul_le_mul_of_nonneg_left (hα p h).2 ht.le using 1
        ring
    _ ≤ _ := by
      rw [← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum_of_subset_of_nonneg hp fun _ _ _ => by positivity

theorem budget_cap (hp : P ⊆ primes Z)
    (hα : ∀ p ∈ P, 0 ≤ α p ∧ α p ≤ 2 / (p:ℝ)) (ht : 0 < T)
    (he : 0 ≤ E) (hm : 0 ≤ M) (hm' : M ≤ N) (k : ℕ) :
    budget P α E T M k ≤ ceilingError Z E T N k := by
  have hc : (P.card:ℝ) ≤ (Z:ℝ) + 1 := by
    have hc' := card_le_card (hp.trans (filter_subset _ _))
    rw [card_range] at hc'
    exact_mod_cast hc'
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k) he
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (tilt_cap hp hα ht)
      (by positivity)) hm' hm (by positivity)

structure Room (D Q : ℕ) (E N R : ℝ) (k : ℕ) (T : ℝ) : Prop where
  range : 1 ≤ D
  error : 0 ≤ E
  param : 0 < T
  size : D^2 * (D^2)^k ≤ Q
  cap : ceilingError (D^2) E T N k ≤ R

theorem Room.bound (h : Room D Q E N R k T) (hd : d ≤ D^2) (hz : z ≤ D^2) :
    d * z^k ≤ Q := (Nat.mul_le_mul hd (Nat.pow_le_pow_left hz _)).trans h.size

theorem Room.primes (h : Room D Q E N R k T)
    (est : PrimeEstimate S M Q E) (hX : pure X) (hy : y ≤ D) (hm : 0 ≤ M) (hm' : M ≤ N)
    (hd : 0 < d) (hd' : d ≤ D^2) (ha : Permit X y D d a) :
    |((cell (fromPrimes S X y D) d a).card:ℝ) - M * saving y / width y d| ≤ R := by
  have hD := Nat.le_self_pow (n := 2) (by decide) D
  have hp := (est.data hX hm h.error h.range y).sieve h.param
    (show freePrimes D d ⊆ Dy03LowSieve.primes D from filter_subset _ _) hd ha.coprime
    (fun _ hh => free_coprime hh) (h.bound hd' hD)
  have ha' : ∀ p ∈ freePrimes D d, localLoss (primeBad X y) primeRate p = loss y p :=
    fun p _ => loss_primeBad _ _ _
  rw [factor_congr ha',budget_congr ha',prime_main hd ha.smooth hy] at hp
  rw [fromPrimes,cell_skip ha.prime]
  apply hp.trans
  refine (budget_cap ((filter_subset _ _).trans (primes_mono hD)) ?_
    h.param h.error (by positivity) ((div_le_self hm
      (Nat.one_le_cast.mpr (Nat.totient_pos.mpr hd))).trans hm') k).trans h.cap
  intro p hh
  have hl := loss_bounds y (free_spec.mp hh).1.1
  exact ⟨hl.1, hl.2.2⟩

theorem Room.plain (h : Room D Q E N R k T)
    (est : PlainEstimate I M Q E) (hX : pure X) (hy : y ≤ D) (hm : 0 ≤ M) (hm' : M ≤ N)
    (hz : D ≤ z) (hz' : z ≤ D^2)
    (hd : 0 < d) (hd' : d ≤ D^2) (ha : Permit X y D d a) :
    |((cell (band I X y D z) d a).card:ℝ) - M * (wheel z * saving y) / width y d| ≤ R := by
  have hp := (est.data hX hm h.error (h.range.trans hz) hy).sieve h.param
    (show freePrimes z d ⊆ Dy03LowSieve.primes z from filter_subset _ _) hd (a := a) trivial
    (fun _ hh => free_coprime hh) (h.bound hd' hz')
  have ha' : ∀ p ∈ freePrimes z d,
      localLoss (plainBad X y D) plainRate p = combined y p :=
    fun _ hh => loss_plainBad hX hy (free_spec.mp hh).1.1
  rw [factor_congr ha',budget_congr ha',plain_main hd (ha.smooth.mono hz) (hy.trans hz)] at hp
  rw [band,cell_skip ha.plain]
  apply hp.trans
  refine (budget_cap ((filter_subset _ _).trans (primes_mono hz')) ?_
    h.param h.error (by positivity) ((div_le_self hm
      (Nat.one_le_cast.mpr hd)).trans hm') k).trans h.cap
  intro p hh
  have hl := combined_bounds y (free_spec.mp hh).1.1
  exact ⟨hl.1, hl.2.2⟩

def surplus (D : ℕ) : ℝ := wheel D - wheel (D^2)

theorem Room.reserve_est (h : Room D Q E N R k T)
    (est : PlainEstimate I M Q E) (hX : pure X) (hy : y ≤ D) (hm : 0 ≤ M) (hm' : M ≤ N)
    (hd : 0 < d) (hd' : d ≤ D^2) (ha : Permit X y D d a) :
    |((cell (reserve I X y D) d a).card:ℝ) - M * surplus D * saving y / width y d| ≤ 2*R := by
  have hD := Nat.le_self_pow (n := 2) (by decide) D
  have h1 := h.plain est hX hy hm hm' le_rfl hD hd hd' ha
  have h2 := h.plain est hX hy hm hm' hD le_rfl hd hd' ha
  rw [reserve_cell,surplus,mul_sub,sub_mul,sub_div,mul_assoc,mul_assoc (M:ℝ) (wheel (D^2)),
    sub_sub_sub_comm,two_mul]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Balance
/-! 把单格的绝对误差和总量之比变成同时覆盖所有带符号检验的严格余量。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def model (y : ℕ) (U : ℝ) : Mass := fun d => 2 * U / width y d

variable {X y D d e Q k : ℕ} {P B H M E T N U V R : ℝ} {S I : Finset ℕ}

theorem model_pos (y : ℕ) (hu : 0 < U) (hd : 0 < d) : 0 < model y U d :=
  div_pos (by positivity) (width_pos _ hd)

theorem model_joint (y : ℕ) (hu : 0 < U) (he : 0 < e) (hd : 0 < d) :
    model y U d / model y U (Nat.gcd e d) * model y U e =
      model y U (Nat.lcm e d) := by
  have h1 := width_pos y hd
  have h2 := width_pos y he
  have h3 := width_pos y (Nat.gcd_pos_of_pos_left d he)
  have h4 := width_pos y (Nat.lcm_pos he hd)
  unfold model
  field_simp
  nlinarith only [width_gcd_lcm y he hd]

theorem model_min (y : ℕ) (hr : 0 ≤ R) (h : 4*(D:ℝ)^4 * R ≤ U)
    (hd : d ∈ Icc 1 D) :
    2*R ≤ (4*(D:ℝ)^3)⁻¹ * model y U d := by
  obtain ⟨hd,hd'⟩ := mem_Icc.mp hd
  have h1 := width_pos y hd
  have h2 : width y d ≤ (D:ℝ) := (width_le _ _).trans (Nat.cast_le.mpr hd')
  have h3 : 0 < (D:ℝ) := by exact_mod_cast (show 0 < D from hd.trans hd')
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),model,le_div_iff₀ h1]
  linarith only [h,mul_le_mul_of_nonneg_left h2
    (show 0 ≤ 2*R*(4*(D:ℝ)^3) by positivity)]

theorem model_scale (y : ℕ) (hu : 0 < U) (hv : 4*U ≤ V)
    (hr : 0 ≤ R) (h : |P - V / width y d| ≤ 2*R) :
    |2*U/V * P - model y U d| ≤ 2*R := by
  have hv' : 0 < V := by linarith
  have hw : 2*U / V ≤ 1 := (div_le_one hv').mpr (by linarith)
  have he : 2*U/V * P - model y U d = 2*U/V * (P - V / width y d) := by
    rw [model,mul_sub,← mul_div_assoc,div_mul_cancel₀ _ hv'.ne']
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ 2*U/V by positivity)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans
    (mul_le_of_le_one_left (by positivity) hw)

theorem balanced {A C : Finset ℕ} (hD : 1 ≤ D)
    (hs : ∀ a ∈ A ∪ C, Safe X y D a)
    (hu : 0 < U) (hv : 4*U ≤ V) (hr : 0 ≤ R) (hsize : 4*(D:ℝ)^4 * R ≤ U)
    (hA : ∀ d : ℕ, 0 < d → d ≤ D^2 → ∀ a : ℕ, Permit X y D d a →
      |((cell A d a).card:ℝ) - U / width y d| ≤ R)
    (hC : ∀ d : ℕ, 0 < d → d ≤ D^2 → ∀ a : ℕ, Permit X y D d a →
      |((cell C d a).card:ℝ) - V / width y d| ≤ 2*R) :
    Slack D A C 2 := by
  have hdp : (0:ℝ) < D := by exact_mod_cast hD
  have hv' : 0 < V := by linarith
  have hle := Nat.le_self_pow (n := 2) (by decide) D
  have hf : Fits D A C (model y U) 2 (2*U/V) (4*(D:ℝ)^3)⁻¹ := by
    refine ⟨fun _ hd => model_pos y hu (mem_Icc.mp hd).1,?_,?_,?_⟩
    · intro d hd m hm
      have h := hA d (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hle) m ((hs m hm).permit hd)
      refine le_trans ?_ (model_min y hr hsize hd)
      rw [model,mul_div_assoc,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    · intro d hd m hm
      exact (model_scale y hu hv hr (hC d (mem_Icc.mp hd).1
        ((mem_Icc.mp hd).2.trans hle) m ((hs m hm).permit hd))).trans (model_min y hr hsize hd)
    · intro e he m hm d hd n hn hnm
      obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder' (show m ≡ n [MOD Nat.gcd e d] from hnm.symm)
      have hp := ((hs m hm).permit he).join ((hs n hn).permit hd) ha hb
      have he' := mem_Icc.mp he
      have hd' := mem_Icc.mp hd
      have hl : Nat.lcm e d ≤ D^2 := (Nat.lcm_le_mul he'.1 hd'.1).trans
        (by rw [sq]; exact Nat.mul_le_mul he'.2 hd'.2)
      rw [joint_lcm ha hb,model_joint y hu he'.1 hd'.1]
      exact (model_scale y hu hv hr
        (hC _ (Nat.lcm_pos he'.1 hd'.1) hl a hp)).trans (model_min y hr hsize he)
  apply hf.slack hD (by positivity) _ (by positivity)
  · exact le_of_eq (mul_inv_cancel₀ (by positivity))
  · rw [← mul_div_assoc,div_le_one hv']
    linarith only [hv]

theorem Room.matching (h : Room D Q E N R k T)
    (es : PrimeEstimate S H Q E) (ei : PlainEstimate I M Q E)
    (hs : ∀ q ∈ S, Nat.Prime q ∧ D < q) (hX : pure X) (hy : y ≤ D)
    (hh : 0 < H) (hh' : H ≤ N) (hm : 0 ≤ M) (hm' : M ≤ N)
    (hv : 4*H ≤ M * surplus D) (hr : 0 ≤ R)
    (hsize : 4*(D:ℝ)^4 * R ≤ H * saving y) :
    Slack D (fromPrimes S X y D) (reserve I X y D) 2 := by
  apply balanced (X := X) (y := y) (U := H * saving y) (V := M * surplus D * saving y)
    h.range _ (mul_pos hh (saving_pos y)) _ hr hsize
  · exact fun _ hd hd' _ ha => h.primes es hX hy hh.le hh' hd hd' ha
  · exact fun _ hd hd' _ ha => h.reserve_est ei hX hy hm hm' hd hd' ha
  · intro a ha
    exact (mem_union.mp ha).elim (safe_prime hs) safe_reserve
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (saving_pos _).le

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Reflect
/-! 在反射坐标 q = X−m 上做解析计数，返回冻结题面的 m 坐标时保持全部余类检验。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset
noncomputable section

def lower (X : ℕ) := X - 5*X/8
def upper (X : ℕ) := X - 3*X/8
def interval (X : ℕ) := Icc (lower X) (upper X)
def primePoints (X : ℕ) := (interval X).filter Nat.Prime
def marked (X : ℕ) [SieveScale X] (D : ℕ) := fromPrimes (primePoints X) X (cutoff X) D
open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve in
def stock (X D : ℕ) := reserve (interval X) X (cutoff X) D
def mirror (X : ℕ) (A : Finset ℕ) := A.image fun q => X-q
def reflectTable (X : ℕ) (u : Weights) : Weights := fun d a => u d ((X-a) % d)

variable {X D q m : ℕ}

theorem interval_spec (hq : q ∈ interval X) :
    q ≤ X ∧ X-q ∈ window X ∧ 3*X/8 ≤ q := by
  simp only [interval,mem_Icc,lower,upper,window] at *
  omega

theorem window_spec (hm : m ∈ window X) : m ≤ X ∧ X-m ∈ interval X := by
  simp only [interval,mem_Icc,lower,upper,window] at *
  omega

theorem prime_above (hd : D^2 < 3*X/8) (hq : q ∈ primePoints X) :
    Nat.Prime q ∧ D < q := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hq
  exact ⟨h2,(Nat.le_self_pow (n := 2) (by decide) D).trans_lt
    (hd.trans_le (interval_spec h1).2.2)⟩

theorem marked_subset (X : ℕ) [SieveScale X] (D : ℕ) : marked X D ⊆ interval X :=
  fun _ h => (mem_filter.mp (mem_keep.mp h).1).1

theorem stock_subset (X D : ℕ) : stock X D ⊆ interval X :=
  fun _ h => (mem_keep.mp (mem_sdiff.mp h).1).1

theorem marked_source [SieveScale X] (hX : pure X) (hD : 2 ≤ D) (hy : cutoff X ≤ D)
    (hd : D^2 < 3*X/8) (hq : q ∈ marked X D) : X-q ∈ source X := by
  have hs := safe_prime (fun _ => prime_above hd) hq
  obtain ⟨hp,hgt⟩ := prime_above hd (mem_keep.mp hq).1
  obtain ⟨hx,hw,_⟩ := interval_spec (marked_subset X D hq)
  rw [mem_source,Nat.sub_sub_self hx,hp.minFac_eq]
  refine ⟨hw,?_,hy.trans_lt hgt,hp⟩
  by_contra! he
  let p := (X-q).minFac
  have hmin := (mem_Icc.mp hw).1
  have h2D := hD.trans (Nat.le_self_pow (n := 2) (by decide) D)
  have hp' : Nat.Prime p := Nat.minFac_prime (by omega)
  have hle : p ≤ D := he.trans hy
  have hbad := hs p (mem_primes.mpr ⟨hp',hle⟩)
  have hmod : q ≡ X [MOD p] := (Nat.modEq_iff_dvd' hx).mpr (Nat.minFac_dvd _)
  rw [plainBad,ite_eq_left hle,show q % p = X % p from hmod] at hbad
  apply hbad
  by_cases h2 : 2 < p
  · exact mem_insert_of_mem (primeBad_spec.mpr ⟨h2,he,rfl⟩)
  · have heq : p = 2 := by have := hp'.two_le; omega
    rw [heq,Nat.mod_eq_zero_of_dvd hX.1]
    exact mem_insert_self _ _

theorem source_marked [SieveScale X] (D : ℕ) (hm : m ∈ source X) : X-m ∈ marked X D := by
  obtain ⟨hw,hmin,_,hp⟩ := mem_source.mp hm
  obtain ⟨hx,hq⟩ := window_spec hw
  refine mem_keep.mpr ⟨mem_filter.mpr ⟨hq,hp⟩,?_⟩
  intro p hpr he
  obtain ⟨_,hle,hmod⟩ := primeBad_spec.mp he
  have hd : p ∣ X-(X-m) := (Nat.modEq_iff_dvd' (Nat.sub_le X m)).mp hmod
  rw [Nat.sub_sub_self hx] at hd
  exact (not_lt.mpr ((Nat.minFac_le_of_dvd (mem_primes.mp hpr).1.two_le hd).trans hle)) hmin

theorem marked_eq [SieveScale X] (hX : pure X) (hD : 2 ≤ D) (hy : cutoff X ≤ D)
    (hd : D^2 < 3*X/8) : mirror X (marked X D) = source X := by
  ext m
  rw [mirror,mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact marked_source hX hD hy hd hq
  · intro hm
    exact ⟨_,source_marked D hm,Nat.sub_sub_self (window_spec (mem_source.mp hm).1).1⟩

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

theorem stock_factor (hq : q ∈ stock X D) :
    ∃ p : ℕ, Nat.Prime p ∧ D < p ∧ p ≤ D^2 ∧ p ∣ X-q := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hq
  obtain ⟨hi,hp⟩ := mem_keep.mp h1
  rw [band,mem_keep,not_and] at h2
  have hn := h2 hi
  push Not at hn
  obtain ⟨p,hp',he⟩ := hn
  obtain ⟨hpr,hle⟩ := mem_primes.mp hp'
  have hgt : D < p := lt_of_not_ge fun h => hp p (mem_primes.mpr ⟨hpr,h⟩) he
  rw [plainBad,ite_eq_right hgt.not_ge,mem_singleton] at he
  exact ⟨p,hpr,hgt,hle,(Nat.modEq_iff_dvd' (interval_spec hi).1).mp he⟩

theorem stock_supply (hd : D^2 < 3*X/8) : mirror X (stock X D) ⊆ supply X := by
  intro m hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  have hw := (interval_spec (stock_subset X D hq)).2.1
  refine mem_filter.mpr ⟨hw,?_⟩
  intro hprime
  obtain ⟨p,hp,_,hle,hdiv⟩ := stock_factor hq
  have he := (Nat.dvd_prime hprime).mp hdiv
  exact (ne_of_lt (hle.trans_lt (hd.trans_le (mem_Icc.mp hw).1))) (he.resolve_left hp.ne_one)

theorem score_reflect (D : ℕ) (u : Weights) (hx : q ≤ X) :
    score D (reflectTable X u) q = score D u (X-q) := by
  apply sum_congr rfl
  intro d _
  have he : X-(q % d) ≡ X-q [MOD d] :=
    Nat.ModEq.sub_left ((Nat.mod_le q d).trans hx) hx (Nat.mod_mod q d)
  exact congrArg (u d) he

theorem mirror_sum {A : Finset ℕ} (h : A ⊆ interval X) (f : ℕ → ℝ) :
    (∑ m ∈ mirror X A, f m) = ∑ q ∈ A, f (X-q) := by
  apply sum_image
  intro m hm n hn he
  have hm' := (interval_spec (h hm)).1
  have hn' := (interval_spec (h hn)).1
  change X-m = X-n at he
  omega

theorem return_slack (hX : pure X) (hx : 12 ≤ X) (hD : 2 ≤ D) (hy : cutoff X ≤ D)
    (hd : D^2 < 3*X/8) {c : ℝ} (h : Slack D (marked X D) (stock X D) c) :
    Slack D (source X) (pool X D) c := by
  rw [pool_iff_supply hx hy,← marked_eq hX hD hy hd]
  apply Slack.enlarge _ (stock_supply hd)
  intro u
  rw [mirror_sum (marked_subset X D),mirror_sum (stock_subset X D)]
  have he (q : ℕ) (hq : q ∈ interval X) := score_reflect D u (interval_spec hq).1
  have ht := h (reflectTable X u)
  rw [sum_congr rfl (fun q hq => he q (marked_subset X D hq)),
    sum_congr (rfl : stock X D = stock X D)
      (fun q hq => congrArg (fun x : ℝ => max x 0) (he q (stock_subset X D hq)))] at ht
  exact ht

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Plain
/-! 任意起点的连续整段中，每个余类在每个完整周期内恰出现一次。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

variable {X d l b Q : ℕ} {E : ℝ}

theorem one_period (hd : 0 < d) (l a : ℕ) :
    (cell (Ico l (l+d)) d a).card = 1 := by
  have hp : Function.Periodic (fun q : ℕ => q % d = a % d) d :=
    fun q => by simp only [Nat.add_mod_right]
  have he : (range d).filter (fun q => q % d = a % d) = {a % d} := by
    ext q
    rw [mem_filter,mem_range,mem_singleton]
    refine ⟨fun h => (Nat.mod_eq_of_lt h.1).symm.trans h.2,?_⟩
    rintro rfl
    exact ⟨Nat.mod_lt _ hd,Nat.mod_mod _ _⟩
  rw [cell,fiber,Nat.filter_Ico_card_eq_of_periodic _ _ _ hp,Nat.count_eq_card_filter_range,
    he,card_singleton]

theorem full_periods (hd : 0 < d) (l a n : ℕ) :
    (cell (Ico l (l+d*n)) d a).card = n := by
  induction n with
  | zero => simp [cell,fiber]
  | succ n ih =>
    rw [Nat.mul_succ,← add_assoc,← Ico_union_Ico_eq_Ico (Nat.le_add_right l (d*n))
      (Nat.le_add_right _ d),cell,fiber,filter_union,card_union_of_disjoint]
    · exact congrArg₂ Nat.add ih (one_period hd (l+d*n) a)
    · exact Disjoint.mono (filter_subset ..) (filter_subset ..)
        (Ico_disjoint_Ico_consecutive ..)

theorem partial_period (hd : 0 < d) (l a n : ℕ) :
    |((cell (Ico l (l+n)) d a).card:ℝ) - (n:ℝ)/d| ≤ 1 := by
  have h1 := Nat.mul_div_le n d
  have h2 : n ≤ d*(n/d+1) := by
    rw [Nat.mul_succ]
    have := Nat.mod_add_div n d
    have := Nat.mod_lt n hd
    omega
  have h3 := card_le_card (filter_subset_filter (fun q => q % d = a % d)
    (Ico_subset_Ico_right (a := l) (Nat.add_le_add_left h1 l)))
  have h4 := card_le_card (filter_subset_filter (fun q => q % d = a % d)
    (Ico_subset_Ico_right (a := l) (Nat.add_le_add_left h2 l)))
  change (cell (Ico l _) d a).card ≤ (cell (Ico l _) d a).card at h3 h4
  rw [full_periods hd] at h3 h4
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlo : ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
    rw [le_div_iff₀ hd',mul_comm]
    exact_mod_cast h1
  have hhi : (n:ℝ)/d ≤ ((n/d:ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hd',mul_comm]
    exact_mod_cast h2
  have h3' := Nat.cast_le (α := ℝ) |>.mpr h3
  have h4' := Nat.cast_le (α := ℝ) |>.mpr h4
  push_cast at h4'
  exact abs_sub_le_iff.mpr ⟨by linarith only [h4',hlo],by linarith only [h3',hhi]⟩

theorem interval_order (X : ℕ) : lower X ≤ upper X := by
  unfold lower upper
  omega

theorem plain_estimate (X Q : ℕ) (he : 1 ≤ E) :
    PlainEstimate (interval X) (interval X).card Q E := by
  intro d hd _ a
  have h1 : lower X + (interval X).card = upper X + 1 := by
    rw [interval,Nat.card_Icc]
    have := interval_order X
    omega
  have h2 : Ico (lower X) (upper X+1) = interval X := by
    ext m
    simp [interval]
  have h := partial_period hd (lower X) a (interval X).card
  rw [h1,h2] at h
  exact h.trans he

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Abel
/-! 离散分部求和保留区间内的对数权。主项取对数倒数的实际有限和。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

variable {l b X d a : ℕ} {w f : ℕ → ℝ} {E u : ℝ}

theorem decreasing_sum (hl : l ≤ b)
    (hw : ∀ i j : ℕ, l ≤ i → i ≤ j → j ≤ b → w j ≤ w i)
    (hf : ∀ j ∈ Icc l b, |∑ i ∈ Icc l j, f i| ≤ E)
    (hu : u ≤ w b) :
    |∑ i ∈ Icc l b, (w i-u) * f i| ≤ (w l-u) * E := by
  induction b, hl using Nat.le_induction generalizing u with
  | base =>
    have h := hf l (mem_Icc.mpr ⟨le_rfl,le_rfl⟩)
    simp only [Icc_self,sum_singleton] at h ⊢
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)
  | succ n hn ih =>
    have he : Icc l (n+1) = insert (n+1) (Icc l n) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    have hu' := hw n (n+1) hn (Nat.le_succ n) le_rfl
    have h1 := ih (fun i j h h' h'' => hw i j h h' (h''.trans (Nat.le_succ _)))
      (fun j hj => hf j (Icc_subset_Icc_right (Nat.le_succ _) hj)) hu'
    have h2 := hf (n+1) (mem_Icc.mpr ⟨hn.trans (Nat.le_succ _),le_rfl⟩)
    have heq : (∑ i ∈ Icc l (n+1), (w i-u)*f i) =
        (∑ i ∈ Icc l n, (w i-w (n+1))*f i) +
          (w (n+1)-u)*(∑ i ∈ Icc l (n+1), f i) := by
      have hz : (∑ i ∈ Icc l (n+1), (w i-w (n+1))*f i) =
          ∑ i ∈ Icc l n, (w i-w (n+1))*f i := by
        rw [he,sum_insert (by simp)]
        simp
      rw [← hz,Finset.mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [heq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu)]

def primeLog (d a n : ℕ) : ℝ :=
  if n.Prime ∧ n % d = a % d then log n else 0

def PrefixEstimate (X : ℕ) (E : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ X → ∀ a : ℕ, a.Coprime d → ∀ b : ℕ, 2 ≤ b → b ≤ X →
    |(∑ n ∈ range (b+1), primeLog d a n) - (b:ℝ) / d.totient| ≤ E

def invLog (n : ℕ) := 1 / log n
def logMass (X : ℕ) := ∑ n ∈ interval X, invLog n

theorem PrefixEstimate.slice (h : PrefixEstimate X E) (hd : 0 < d) (hd' : d ≤ X)
    (ha : a.Coprime d) (hl : 3 ≤ l) (hb : l ≤ b) (hb' : b ≤ X) :
    |∑ n ∈ Icc l b, (primeLog d a n - 1 / (d.totient:ℝ))| ≤ 2*E := by
  have h1 := h d hd hd' a ha b (by omega) hb'
  have h2 := h d hd hd' a ha (l-1) (by omega) (by omega)
  have he : range (b+1) = range (l-1+1) ∪ Icc l b := by
    ext i
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have hj : Disjoint (range (l-1+1)) (Icc l b) := by
    apply disjoint_left.mpr
    intro n hn hn'
    rw [mem_range] at hn
    rw [mem_Icc] at hn'
    omega
  rw [he,sum_union hj] at h1
  have hc : ((Icc l b).card:ℝ) = (b:ℝ) - ((l-1:ℕ):ℝ) := by
    rw [Nat.card_Icc,show b+1-l = b-(l-1) by omega,Nat.cast_sub (by omega : l-1 ≤ b)]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hc,← mul_div_assoc,mul_one,sub_div]
  apply abs_sub_le_iff.mpr
  constructor <;> linarith only [(abs_sub_le_iff.mp h1).1,(abs_sub_le_iff.mp h1).2,
    (abs_sub_le_iff.mp h2).1,(abs_sub_le_iff.mp h2).2]

theorem logMass_identity (hlo : 3 ≤ lower X) (d a : ℕ) :
    ((cell (primePoints X) d a).card:ℝ) - logMass X / d.totient =
      ∑ n ∈ interval X, invLog n * (primeLog d a n - 1 / (d.totient:ℝ)) := by
  have hs : cell (primePoints X) d a =
      (interval X).filter (fun n => n.Prime ∧ n % d = a % d) := by
    rw [primePoints,cell,fiber,filter_filter]
  rw [hs,← mul_one (((interval X).filter _).card:ℝ),← nsmul_eq_mul,← sum_const,
    sum_filter,logMass,Dy03LowSieve.sum_div,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro n hn
  have hl : (1:ℝ) < n := by exact_mod_cast (show 1 < n from
    lt_of_lt_of_le (by omega : 1 < lower X) (mem_Icc.mp hn).1)
  have hne := (log_pos hl).ne'
  rw [mul_sub,← mul_div_assoc,mul_one,primeLog,invLog]
  split <;> simp [hne]

theorem PrefixEstimate.unweight (h : PrefixEstimate X E) (he : 0 ≤ E)
    (hlo : 3 ≤ lower X) (hlog : 1 ≤ log (lower X)) :
    PrimeEstimate (primePoints X) (logMass X) X (2*E) := by
  intro d hd hd' a ha
  have hpos (i : ℕ) (hi : lower X ≤ i) : (1:ℝ) < i := by
    exact_mod_cast (show 1 < i by omega)
  have hw (i j : ℕ) (hi : lower X ≤ i) (hij : i ≤ j) (_ : j ≤ upper X) :
      invLog j ≤ invLog i :=
    one_div_le_one_div_of_le (log_pos (hpos i hi))
      (log_le_log (zero_lt_one.trans (hpos i hi)) (Nat.cast_le.mpr hij))
  have hf (j : ℕ) (hj : j ∈ Icc (lower X) (upper X)) :=
    h.slice hd hd' ha hlo (mem_Icc.mp hj).1 ((mem_Icc.mp hj).2.trans (Nat.sub_le _ _))
  have hu : 0 ≤ invLog (upper X) :=
    one_div_nonneg.mpr (log_pos (hpos _ (interval_order X))).le
  have hs := decreasing_sum (interval_order X) hw hf hu
  simp only [sub_zero] at hs
  rw [logMass_identity hlo]
  exact hs.trans (mul_le_of_le_one_left (by positivity)
    ((div_le_one (zero_lt_one.trans_le hlog)).mpr hlog))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Mass
/-! 只在比较总质量时将对数权上下界化。单格逼近仍以 logMass 为精确主项。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
noncomputable section

open scoped GoldbachResearch.Dy03LowSieve.FrozenSieve

variable {X D n : ℕ} {R : ℝ}

theorem interval_size (hx : 16 ≤ X) :
    (X:ℝ)/8 ≤ (interval X).card ∧ ((interval X).card:ℝ) ≤ X := by
  rw [interval,Nat.card_Icc,lower,upper,div_le_iff₀ (by norm_num : (0:ℝ) < 8)]
  constructor <;> exact_mod_cast (by omega)

theorem lower_size (hx : 16 ≤ X) : 3 ≤ lower X ∧ X ≤ (lower X)^2 := by
  have h1 : 4 ≤ lower X := by unfold lower; omega
  have h2 : X ≤ 4 * lower X := by unfold lower; omega
  exact ⟨by omega,h2.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h1)⟩

theorem log_lower (hx : 16 ≤ X) : log X ≤ 2 * log (lower X) := by
  have h1 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h2 : (X:ℝ) ≤ (lower X:ℝ)^2 := by exact_mod_cast (lower_size hx).2
  have h := log_le_log h1 h2
  rwa [Real.log_pow,Nat.cast_ofNat] at h

theorem invLog_range (hx : 16 ≤ X) (hn : n ∈ interval X) :
    1 / log X ≤ invLog n ∧ invLog n ≤ 2 / log X := by
  have hn' := (mem_Icc.mp hn).1
  have h1 : (1:ℝ) < lower X := by exact_mod_cast (show 1 < lower X from
    lt_of_lt_of_le (by decide : 1 < 3) (lower_size hx).1)
  have h2 : (lower X:ℝ) ≤ n := Nat.cast_le.mpr hn'
  have h3 : (n:ℝ) ≤ X := Nat.cast_le.mpr (interval_spec hn).1
  have hn1 := h1.trans_le h2
  have hn0 := log_pos hn1
  constructor
  · exact one_div_le_one_div_of_le hn0 (log_le_log (zero_lt_one.trans hn1) h3)
  · rw [invLog,div_le_div_iff₀ hn0 (log_pos (hn1.trans_le h3)),one_mul]
    exact (log_lower hx).trans (mul_le_mul_of_nonneg_left
      (log_le_log (zero_lt_one.trans h1) h2) (by norm_num))

theorem mass_range (hx : 16 ≤ X) :
    ((interval X).card:ℝ) / log X ≤ logMass X ∧
      logMass X ≤ 2 * ((interval X).card:ℝ) / log X := by
  have h1 := sum_le_sum (s := interval X) fun n hn => (invLog_range hx hn).1
  have h2 := sum_le_sum (s := interval X) fun n hn => (invLog_range hx hn).2
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h1
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_comm _ (2:ℝ)] at h2
  exact ⟨h1,h2⟩

theorem mass_pos (hx : 16 ≤ X) : 0 < logMass X := by
  have h1 : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  exact lt_of_lt_of_le (div_pos (lt_of_lt_of_le (by linarith) (interval_size hx).1)
    (log_pos h1)) (mass_range hx).1

theorem mass_le (hx : 16 ≤ X) (hlog : 2 ≤ log X) : logMass X ≤ (X:ℝ) := by
  apply (mass_range hx).2.trans
  rw [div_le_iff₀ (by linarith : 0 < log X)]
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul (interval_size hx).2 hlog (by norm_num) (by positivity)

theorem enough_stock (hx : 16 ≤ X) (hs : 8 ≤ log X * surplus D) :
    4 * logMass X ≤ (interval X).card * surplus D := by
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  apply (mul_le_mul_of_nonneg_left (mass_range hx).2 (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [← mul_div_assoc,div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) (interval X).card)]

theorem enough_mass (hx : 16 ≤ X) (hlog : log X ≤ (D:ℝ))
    (hd : 4 ≤ D) (hy : 1 ≤ (D:ℝ) * saving (cutoff X)) :
    4*(D:ℝ)^4 * ((X:ℝ) / (D:ℝ)^10) ≤ logMass X * saving (cutoff X) := by
  have hd' : (4:ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0:ℝ) < D := by linarith
  have hl : 0 < log X := log_pos (by exact_mod_cast (show 1 < X by omega))
  have h1 : (X:ℝ)/8 / D ≤ logMass X :=
    (div_le_div₀ (Nat.cast_nonneg _) (interval_size hx).1 hl hlog).trans (mass_range hx).1
  have h2 : 1/(D:ℝ) ≤ saving (cutoff X) := (div_le_iff₀' hd0).mpr hy
  apply le_trans _ (mul_le_mul h1 h2 (by positivity) (mass_pos hx).le)
  have h4 := pow_le_pow_left₀ (by norm_num) hd' 4
  have h5 : (32:ℝ) ≤ (D:ℝ)^4 := by linarith
  have hx' : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  field_simp
  linarith

end
end GoldbachResearch.Dy03LowSieve

-- Dy03AP
/-! 从等差数列的冯·曼戈尔特和得到区间内不带权的素数余类计数。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
noncomputable section

def Progression (C : ℝ) : Prop :=
  ∀ d a n : ℕ, 0 < d → a.Coprime d → 2 ≤ n →
    |(∑ i ∈ cell (range (n+1)) d a, vonMangoldt i) - (n:ℝ) / d.totient| ≤
      C * sqrt n * (log (2 * (d:ℝ) * (n:ℝ))) ^ 2

def extra (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

def PowerEstimate (K : ℝ) : Prop :=
  ∀ n : ℕ, (∑ i ∈ range (n+1), extra i) ≤ K * sqrt n

theorem extra_nonneg (n : ℕ) : 0 ≤ extra n := by
  unfold extra
  split
  · exact le_rfl
  · exact vonMangoldt_nonneg

theorem power_estimate : ∃ K : ℝ, 0 < K ∧ PowerEstimate K := by
  obtain ⟨K,hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max 1 K,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro n
  have h : ∑ i ∈ range (n+1), extra i = Chebyshev.psi n - Chebyshev.theta n := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
    have he : range (n+1) = insert 0 (Ioc 0 n) := by ext; simp
    rw [he,sum_insert (by simp)]
    simp only [extra,Nat.not_prime_zero,ite_false,ArithmeticFunction.map_zero,zero_add]
    exact sum_congr rfl fun i _ => by by_cases hp : i.Prime <;> simp [hp]
  exact h.trans_le ((hK n).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sqrt_nonneg _)))

variable {X d n : ℕ} {C K : ℝ}

theorem PowerEstimate.drop (h : PowerEstimate K) (n d a : ℕ) :
    |(∑ i ∈ range (n+1), primeLog d a i) -
      (∑ i ∈ cell (range (n+1)) d a, vonMangoldt i)| ≤ K * sqrt n := by
  have he : (∑ i ∈ cell (range (n+1)) d a, vonMangoldt i) -
      (∑ i ∈ range (n+1), primeLog d a i) =
      ∑ i ∈ cell (range (n+1)) d a, extra i := by
    rw [cell,fiber,sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases hi : i.Prime <;> by_cases hmod : i % d = a % d <;>
      simp [primeLog,extra,hi,hmod,vonMangoldt_apply_prime]
  rw [abs_sub_comm,he,abs_of_nonneg (sum_nonneg fun i _ => extra_nonneg i)]
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun i _ _ => extra_nonneg i)).trans (h n)

theorem log_argument (hd : 0 < d) (hdx : d ≤ X) (hn : 2 ≤ n) (hnx : n ≤ X) :
    (log (2 * (d:ℝ) * (n:ℝ)))^2 ≤ (3 * log X)^2 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (d:ℝ) ≤ X := by exact_mod_cast hdx
  have hn' : (n:ℝ) ≤ X := by exact_mod_cast hnx
  have hx : (2:ℝ) ≤ X := hn2.trans hn'
  have h1 : 1 ≤ 2 * (d:ℝ) * (n:ℝ) := by
    have hh := mul_le_mul hd1 hn2 (by norm_num) (by positivity)
    linarith
  have h2 : 2 * (d:ℝ) * (n:ℝ) ≤ (X:ℝ)^3 := by
    rw [show (X:ℝ)^3 = (X:ℝ)*X*X by ring]
    exact mul_le_mul (mul_le_mul hx hd' (by positivity) (by positivity)) hn'
      (by positivity) (by positivity)
  have h3 := log_le_log (zero_lt_one.trans_le h1) h2
  rw [Real.log_pow,Nat.cast_ofNat] at h3
  exact pow_le_pow_left₀ (log_nonneg h1) h3 _

def scale (X : ℕ) : ℝ := sqrt X * (log X)^2

theorem Progression.initialSegment (hc : Progression C) (hc' : 0 < C)
    (hk : PowerEstimate K) (hk' : 0 < K) (hl : 1 ≤ log X) :
    PrefixEstimate X ((K+9*C)*scale X) := by
  intro d hd hdx a ha n hn hnx
  have he := hc d a n hd ha hn
  have hp := hk.drop n d a
  have hs : sqrt n ≤ sqrt X := sqrt_le_sqrt (Nat.cast_le.mpr hnx)
  have h1 := hp.trans (mul_le_mul_of_nonneg_left hs hk'.le)
  have h2 := he.trans (mul_le_mul (mul_le_mul_of_nonneg_left hs hc'.le)
    (log_argument hd hdx hn hnx) (by positivity) (by positivity))
  apply (abs_sub_le _ (∑ i ∈ cell (range (n+1)) d a, vonMangoldt i) _).trans
  apply (add_le_add h1 h2).trans
  unfold scale
  have h3 : 1 ≤ (log X)^2 := one_le_pow₀ hl
  linarith only [mul_le_mul_of_nonneg_left h3 (show 0 ≤ K*sqrt X by positivity)]

theorem Progression.unweighted (hc : Progression C) (hc' : 0 < C) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ X : ℕ, 3 ≤ lower X → 1 ≤ log (lower X) → 1 ≤ log X →
      PrimeEstimate (primePoints X) (logMass X) X (A * scale X) := by
  obtain ⟨K,hk,h⟩ := power_estimate
  refine ⟨max 1 (2*(K+9*C)),le_max_left _ _,?_⟩
  intro X hlo hlog hl
  have hs : 0 ≤ scale X := by unfold scale; positivity
  have h' := (hc.initialSegment hc' h hk hl).unweight (by positivity) hlo hlog
  intro d hd hd' a ha
  refine (h' d hd hd' a ha).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) hs

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Wheel
/-! 用同一个 Mertens 乘积估计控制筛集之差、筛余密度与倒素数和。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real Filter Topology
noncomputable section

def WheelLimit (c : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log ((n:ℝ)+1) * wheel n) atTop (𝓝 c)

variable {c : ℝ} {y z D p : ℕ}

theorem natLog_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem saving_local (y : ℕ) (hp : Nat.Prime p) :
    (1 - 1/(p:ℝ))^2 ≤ 1 - loss y p := by
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h0 : (0:ℝ) < p := by linarith
  unfold loss
  split
  · next h =>
      have hp3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from h.1)
      have h1 : 0 < (p:ℝ)-1 := by linarith
      field_simp
      nlinarith
  · field_simp
    nlinarith

theorem saving_lower (hy : y ≤ D) : (wheel D)^2 ≤ saving y := by
  rw [← saving_extend hy,wheel,← Finset.prod_pow]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _)
    fun _ h => saving_local y (mem_primes.mp h).1

theorem wheel_harmonic (z : ℕ) : wheel z ≤ exp (-harmonic z) := by
  rw [harmonic,← Finset.sum_neg_distrib,Real.exp_sum]
  apply prod_le_prod₀
  · intro p hp
    have hh : (1:ℝ) < p := by exact_mod_cast (mem_primes.mp hp).1.one_lt
    exact sub_nonneg.mpr (div_le_one (zero_lt_one.trans hh) |>.mpr hh.le)
  · intro p _
    linarith only [add_one_le_exp (-(1/(p:ℝ)))]

theorem WheelLimit.bounds (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, 3*c/4 ≤ log D * wheel D ∧ log D * wheel D ≤ 11*c/10 := by
  filter_upwards [natLog_top.eventually_ge_atTop 5,eventually_ge_atTop (1:ℕ),
    hw.eventually (lt_mem_nhds (show 9*c/10 < c by linarith)),
    hw.eventually (gt_mem_nhds (show c < 11*c/10 by linarith))] with D hl hd h1 h2
  change 9*c/10 < log ((D:ℝ)+1)*wheel D at h1
  change log ((D:ℝ)+1)*wheel D < 11*c/10 at h2
  have hd1 : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0:ℝ) < D := zero_lt_one.trans_le hd1
  have hu : log ((D:ℝ)+1) ≤ 6/5 * log D := by
    have ht := log_le_log (show 0 < (D:ℝ)+1 by positivity)
      (show (D:ℝ)+1 ≤ 2*D by linarith)
    rw [Real.log_mul (by norm_num) hd0.ne'] at ht
    linarith only [hl,ht,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hv : log D ≤ log ((D:ℝ)+1) := log_le_log hd0 (by linarith)
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_right hu (wheel_pos D).le]
  · exact (mul_le_mul_of_nonneg_right hv (wheel_pos D).le).trans h2.le

theorem natSq_top : Tendsto (fun n : ℕ => n^2) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_self_pow (by decide) n) tendsto_id

theorem WheelLimit.surplus (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, c/5 ≤ log D * Dy03LowSieve.surplus D := by
  filter_upwards [hw.bounds hc,natSq_top.eventually (hw.bounds hc)] with D h1 h2
  have hh : log ((D^2:ℕ):ℝ) * wheel (D^2) ≤ 11*c/10 := h2.2
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
  rw [Dy03LowSieve.surplus,mul_sub]
  linarith only [h1.1,hh]

theorem WheelLimit.harmonic (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, Dy03LowSieve.harmonic (D^2) ≤ 2 * log (log D) := by
  filter_upwards [natSq_top.eventually (hw.bounds hc),natLog_top.eventually_ge_atTop (3/c),
    natLog_top.eventually_ge_atTop 1] with D h1 h2 h3
  have hh : 3*c/4 ≤ log ((D^2:ℕ):ℝ) * wheel (D^2) := h1.1
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hh
  have hl : 0 < log D := zero_lt_one.trans_le h3
  have he : 1 ≤ (log D)^2 * wheel (D^2) := by
    have h4 : 3 ≤ log D * c := (div_le_iff₀ hc).mp h2
    linarith only [h4,mul_le_mul_of_nonneg_left hh hl.le]
  have hi := he.trans (mul_le_mul_of_nonneg_left (wheel_harmonic (D^2))
    (sq_nonneg _))
  have hv := log_le_log zero_lt_one hi
  rw [Real.log_one,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Nat.cast_ofNat,Real.log_exp] at hv
  linarith only [hv]

theorem WheelLimit.saving (hw : WheelLimit c) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, ∀ y ≤ D, 1 ≤ (D:ℝ) * Dy03LowSieve.saving y := by
  have ht : ∀ᶠ D : ℕ in atTop, ‖log D‖ ≤ 3*c/4 * ‖(D:ℝ)^((1:ℝ)/2)‖ :=
    tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_atTop
      (by norm_num : (0:ℝ) < 1/2)).bound (by positivity : (0:ℝ) < 3*c/4))
  filter_upwards [hw.bounds hc,ht,natLog_top.eventually_ge_atTop 1] with D hb hl h1 y hy
  have hpos : 0 < log D := zero_lt_one.trans_le h1
  rw [← Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hpos,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hl
  have hm : 1 ≤ sqrt D * wheel D := by
    apply le_of_mul_le_mul_left _ hpos
    rw [mul_one,mul_left_comm]
    exact hl.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hb.1 (sqrt_nonneg _))
  have hs := one_le_pow₀ (n := 2) hm
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (saving_lower hy) (Nat.cast_nonneg _))

end
end GoldbachResearch.Dy03LowSieve

-- Dy03Costs
/-! 以 log D 为单位控制截断阶、周期总量和截断余项，最后把两项误差并入 X / D^10。 -/

namespace GoldbachResearch.Dy03LowSieve
open Finset Real Filter
noncomputable section

def depth (D : ℕ) := ⌈24 * log D / log (log D)⌉₊
def tiltParam (D : ℕ) := sqrt (log D)
def tolerance (X D : ℕ) := (X:ℝ) / (D:ℝ)^10

variable {D X k : ℕ} {A : ℝ}

theorem depth_range (h : 1 < log D) :
    24*log D ≤ (depth D:ℝ)*log (log D) ∧
      (depth D:ℝ)*log (log D) ≤ 25*log D := by
  have hl := log_pos h
  have hd := zero_lt_one.trans h
  have he : (depth D:ℝ) < 24*log D / log (log D) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  refine ⟨(div_le_iff₀ hl).mp (Nat.le_ceil _),?_⟩
  have ht := mul_lt_mul_of_pos_right he hl
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at ht
  linarith only [ht,log_le_sub_one_of_pos hd]

theorem length_cost (h : 1 < log D) (h1 : 448 * log D ≤ log X)
    (h2 : 2 * log (log X) ≤ 5 * log (log D))
    (h3 : 400 * (log D)^2 ≤ log X * log (log X)) :
    (6 * (depth D:ℝ) + 28) * log D ≤ log X := by
  have hd := zero_lt_one.trans h
  have hx : 0 < log X := by linarith
  have hh := (depth_range h).2
  have hp := log_pos h
  apply le_of_mul_le_mul_right _ hp
  linarith only [mul_le_mul_of_nonneg_right hh hd.le,mul_le_mul_of_nonneg_left h2 hx.le,
    mul_le_mul_of_nonneg_right h1 hp.le,h3]

theorem length_power (hx : 0 < X) (hd : 4 ≤ D)
    (hl : (6 * (k:ℝ) + 28) * log D ≤ log X) : D^(6*k+28) ≤ X := by
  have hd' : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr hx
  have h : (D:ℝ)^(6*k+28) ≤ X := by
    rw [← Real.log_le_log_iff (by positivity) hx',Real.log_pow]
    push_cast
    exact hl
  exact_mod_cast h

theorem size_bound (hd : 4 ≤ D) (h : D^(6*k+28) ≤ X) :
    D^2 * (D^2)^k ≤ X := by
  rw [← pow_mul,← pow_add]
  exact (Nat.pow_le_pow_right (show 0 < D by omega) (by omega : 2+2*k ≤ 6*k+28)).trans h

theorem cost_initial (hd : 4 ≤ D) (h : D^(6*k+28) ≤ X)
    (ha : 0 ≤ A) (ha' : A ≤ (D:ℝ)) (hl : 0 ≤ log X) (hl' : log X ≤ (D:ℝ)) :
    (1 + 2 * (((D^2:ℕ):ℝ) + 1))^k * (A * scale X) ≤ (X:ℝ) / (D:ℝ)^11 := by
  have hd' : (4:ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0:ℝ) < D := by linarith
  have h4 : 1 + 2 * (((D^2:ℕ):ℝ) + 1) ≤ (D:ℝ)^3 := by
    rw [Nat.cast_pow]
    nlinarith [mul_le_mul_of_nonneg_right hd' (sq_nonneg (D:ℝ))]
  have h5 : (D:ℝ)^(3*k+14) ≤ sqrt X := by
    rw [Real.le_sqrt (by positivity) (by positivity),← pow_mul,
      show (3*k+14)*2 = 6*k+28 by omega]
    exact_mod_cast h
  have h6 : A * scale X ≤ (D:ℝ) * (sqrt X * (D:ℝ)^2) :=
    mul_le_mul ha' (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hl' _) (sqrt_nonneg _))
      (by unfold scale; positivity) (by positivity)
  apply le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) h4 k) h6
    (by unfold scale; positivity) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (D:ℝ)^(3*k+14) * sqrt X := by rw [pow_add,pow_mul]; ring
    _ ≤ sqrt X * sqrt X := mul_le_mul_of_nonneg_right h5 (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt (by positivity)

theorem cost_tail (hd : 0 < D) (hl : 1 < log D)
    (hz : harmonic (D^2) ≤ 2*log (log D))
    (ht : 4 * log (log D) ≤ sqrt (log D)) :
    ((tiltParam D)⁻¹)^(depth D) * exp (2*tiltParam D*harmonic (D^2)) ≤
      ((D:ℝ)^11)⁻¹ := by
  have hl' := zero_lt_one.trans hl
  have ht' : 0 < tiltParam D := sqrt_pos.mpr hl'
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have ht'' : 2*tiltParam D*harmonic (D^2) ≤ log D := by
    unfold tiltParam
    have h1 := mul_le_mul_of_nonneg_left hz (sqrt_nonneg (log D))
    have h2 := mul_le_mul_of_nonneg_left ht (sqrt_nonneg (log D))
    linarith only [h1,h2,Real.mul_self_sqrt hl'.le]
  have he : log (tiltParam D) = log (log D) / 2 := Real.log_sqrt hl'.le
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_inv,he,Real.log_inv,Real.log_pow,Nat.cast_ofNat]
  linarith only [ht'',(depth_range hl).1]

theorem volume_room (hx : 0 < X) (hd : 4 ≤ D) (hl : 1 < log D)
    (h : D^(6*depth D+28) ≤ X) (ha : 0 ≤ A) (ha' : A ≤ (D:ℝ))
    (hlx : 0 ≤ log X) (hlx' : log X ≤ (D:ℝ))
    (hz : harmonic (D^2) ≤ 2*log (log D))
    (ht : 4 * log (log D) ≤ sqrt (log D)) :
    Room D X (A * scale X) X (tolerance X D) (depth D) (tiltParam D) := by
  have hd' : (4:ℝ) ≤ D := by exact_mod_cast hd
  have hd0 : (0:ℝ) < D := by linarith
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  refine ⟨by omega,by unfold scale; positivity,sqrt_pos.mpr (zero_lt_one.trans hl),
    size_bound hd h,?_⟩
  unfold ceilingError tolerance
  apply (add_le_add (cost_initial hd h ha ha' hlx hlx')
    (mul_le_mul_of_nonneg_right (cost_tail (by omega) hl hz ht) hx'.le)).trans
  rw [inv_mul_eq_div,← add_div]
  field_simp
  linarith

end
end GoldbachResearch.Dy03LowSieve
