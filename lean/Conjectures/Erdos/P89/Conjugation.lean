import Mathlib
import Conjectures.Erdos.P89.Sieve

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- PrimeLog -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primeNZ_inj : Function.Injective (@primeNZ K _ _) := by
  intro p q h
  exact IsDedekindDomain.HeightOneSpectrum.ext (congrArg Subtype.val h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_places_le (B : Finset (Place K)) {X : ℝ} (h : ∀ p ∈ B, primeSize p ≤ X) :
    B.card ≤ (ideals K X).card :=
  card_le_card_of_injOn primeNZ (fun p hp => mem_ideals.mpr (h p hp)) primeNZ_inj.injOn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finite_places (K : Type) [Field K] [NumberField K] (X : ℝ) :
    {p : Place K | primeSize p ≤ X}.Finite :=
  (finite_ideals K X).preimage primeNZ_inj.injOn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def places (K : Type) [Field K] [NumberField K] (X : ℝ) := (finite_places K X).toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_places {X : ℝ} {p : Place K} : p ∈ places K X ↔ primeSize p ≤ X :=
  Set.Finite.mem_toFinset _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_log_primes_dvd (I : NZ K) (B : Finset (Place K)) :
    (∑ p ∈ B with p.asIdeal ∣ I.val, Real.log (primeSize p)) ≤ Real.log (sizeI I) := by
  let S := B.filter (fun p => p.asIdeal ∣ I.val)
  have hd : (∏ p ∈ S, p.asIdeal) ∣ I.val :=
    prod_dvd_of_coprime (fun p _ q _ hpq => p.isCoprime_of_ne q hpq)
      (fun _ h => (mem_filter.mp h).2)
  have he := Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors I) (map_dvd Ideal.absNorm hd)
  have hh : (∏ p ∈ S, primeSize p) ≤ sizeI I := by
    rw [map_prod] at he
    unfold primeSize sizeI
    exact_mod_cast he
  rw [← Real.log_prod (fun p _ => (primeSize_pos p).ne')]
  exact Real.log_le_log (prod_pos fun p _ => primeSize_pos p) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem many_multiples (p : Place K) (X : ℝ) :
    (ideals K (X/primeSize p)).card ≤
      ((ideals K X).filter fun I => p.asIdeal ∣ I.val).card := by
  apply card_le_card_of_injOn (fun J => primeNZ p * J)
  · intro J hJ
    refine mem_filter.mpr ⟨mem_ideals.mpr ?_, dvd_mul_right _ _⟩
    rw [sizeI_mul,sizeI_primeNZ,mul_comm]
    exact (le_div_iff₀ (primeSize_pos p)).mp (mem_ideals.mp hJ)
  · exact fun _ _ _ _ h => mul_left_cancel h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sum_log_div_primeSize (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 0 ≤ Y → ∀ B : Finset (Place K),
      (∀ p ∈ B, Real.log (primeSize p) ≤ Y) →
      ∑ p ∈ B, Real.log (primeSize p) / primeSize p ≤ C * Y := by
  obtain ⟨a,b,ha,hb,h⟩ := ideal_bounds K
  have hb' := one_pos.trans_le hb
  refine ⟨b/a, by positivity, ?_⟩
  intro Y hy B hB
  let X := Real.exp Y
  have hx : 0 < X := Real.exp_pos _
  have hx' : 1 ≤ X := Real.one_le_exp_iff.mpr hy
  let T := ideals K X
  have hsum : a * X * (∑ p ∈ B, Real.log (primeSize p) / primeSize p) ≤
      b * X * Y := by
    calc
      _ ≤ ∑ p ∈ B, ∑ I ∈ T, if p.asIdeal ∣ I.val then Real.log (primeSize p) else 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro p hp
        have hp' := (Real.log_le_iff_le_exp (primeSize_pos p)).mp (hB p hp)
        have hct := (h (X/primeSize p) ((one_le_div (primeSize_pos p)).mpr hp')).1.trans
          (Nat.cast_le.mpr (many_multiples p X))
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        convert mul_le_mul_of_nonneg_right hct (Real.log_nonneg (one_lt_primeSize p).le) using 1
        ring
      _ ≤ ∑ _I ∈ T, Y := by
        rw [sum_comm]
        apply sum_le_sum
        intro I hi
        rw [← sum_filter]
        exact (sum_log_primes_dvd I B).trans
          ((Real.log_le_iff_le_exp (sizeI_pos I)).mpr (mem_ideals.mp hi))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (h X hx').2 hy
  apply (mul_le_mul_iff_right₀ (mul_pos ha hx)).mp
  exact hsum.trans_eq (by field_simp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem primeSize_le_normQ {e : Place K → ℕ} (p : Place K) (hp : 0 < e p) :
    primeSize p ≤ normQ e p := by
  rw [normQ_eq]
  simpa using pow_le_pow_right₀ (one_lt_primeSize p).le (show 1 ≤ e p from hp)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log_div_power (x : ℝ) (hx : 2 ≤ x) (m : ℕ) (hm : 0 < m) :
    Real.log (x^m) / x^m ≤ Real.log x / x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hx' : 0 < x := by linarith
  have hn : ((n+1:ℕ):ℝ) ≤ x^n := by
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hx n)
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  rw [Real.log_pow,pow_succ,div_le_div_iff₀ (by positivity) hx',mul_left_comm (Real.log x), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hn (Real.log_nonneg (show 1 ≤ x by linarith))) hx'.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def weight (e : Place K → ℕ) (p : Place K) : ℝ := 1 / (normQ e p - 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weight_pos {e : Place K → ℕ} (he : ∀ p, 0 < e p) (p : Place K) : 0 < weight e p :=
  one_div_pos.mpr (sub_pos.mpr ((one_lt_primeSize p).trans_le (primeSize_le_normQ p (he p))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_bound (K : Type) [Field K] [NumberField K] :
    ∃ M : ℝ, 0 < M ∧ ∀ (e : Place K → ℕ), (∀ p, 0 < e p) → ∀ B,
      MassBound (fun p => Real.log (normQ e p)) (weight e) B M := by
  obtain ⟨C,hC,h⟩ := sum_log_div_primeSize K
  refine ⟨4*C,by positivity,?_⟩
  intro e he B Y hy S _ hs
  have hb := h Y hy.le S (fun p hp => (Real.log_le_log (primeSize_pos p)
    (primeSize_le_normQ p (he p))).trans (hs p hp).2)
  apply (mul_le_mul_iff_right₀ hy).mp
  calc
    _ ≤ 4 * (∑ p ∈ S, Real.log (primeSize p) / primeSize p) := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p hp
      have hq := (two_le_primeSize p).trans (primeSize_le_normQ p (he p))
      have hl := log_div_power _ (two_le_primeSize p) _ (he p)
      rw [← normQ_eq] at hl
      apply le_trans _ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 4))
      have htt : weight e p ≤ 2 / normQ e p := by
        rw [weight,div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact (mul_le_mul_of_nonneg_left htt hy.le).trans (by
        rw [← mul_div_assoc,← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (normQ_pos e p).le
        linarith [(hs p hp).1])
    _ ≤ 4 * (C * Y) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring

end Erdos89.Lattice
end
end


/- Harmonic -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ideal_shell {b : ℝ} (hb : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card:ℝ) ≤ b*X)
    {T : Finset (NZ K)} {X Y : ℝ} (hx : 0 < X) (hy : 1 ≤ Y)
    (h : ∀ I ∈ T, X ≤ sizeI I ∧ sizeI I ≤ Y) (k : ℕ) :
    (∑ I ∈ T, 1 / sizeI I ^ k) ≤ b*Y / X^k := by
  have hct : (T.card : ℝ) ≤ b*Y :=
    (Nat.cast_le.mpr (card_le_card (show T ⊆ ideals K Y from
      fun I hi => mem_ideals.mpr (h I hi).2))).trans (hb Y hy)
  have hh := sum_le_card_nsmul T (fun I => 1 / sizeI I ^ k) (1 / X^k)
    (fun I hi => one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hx.le (h I hi).1 k))
  rw [nsmul_eq_mul,← mul_div_assoc,mul_one] at hh
  exact hh.trans (div_le_div_of_nonneg_right hct (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem harmonic_dyadic {b : ℝ} (hb : ∀ X : ℝ, 1 ≤ X → ((ideals K X).card:ℝ) ≤ b*X)
    (m : ℕ) :
    (∑ I ∈ ideals K (2^m), 1 / sizeI I) ≤ b + 2*b*m ∧
    (∑ I ∈ ideals K (2^m), 1 / sizeI I ^ 2) ≤ 5*b - 4*b/2^m := by
  induction m with
  | zero =>
    have h (k) := ideal_shell hb one_pos (le_refl 1)
      (T := ideals K 1) (fun I hi => ⟨one_le_sizeI I, mem_ideals.mp hi⟩) k
    constructor
    · simpa using h 1
    · simpa [show 5*b-4*b=b by ring] using h 2
  | succ m ih =>
    have ht : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
    have ht' : (1:ℝ) ≤ 2^(m+1) := one_le_pow₀ (by norm_num)
    have hsub := ideals_mono K (show (2:ℝ)^m ≤ 2^(m+1) by rw [pow_succ]; linarith)
    have h (k) := ideal_shell hb (one_pos.trans_le ht) ht'
      (T := ideals K (2^(m+1)) \ ideals K (2^m)) (fun I hi =>
        ⟨le_of_not_ge (fun hc => (mem_sdiff.mp hi).2 (mem_ideals.mpr hc)),
          mem_ideals.mp (mem_sdiff.mp hi).1⟩) k
    constructor
    · have hh := h 1
      simp only [pow_one] at hh
      rw [← sum_sdiff hsub]
      apply (add_le_add hh ih.1).trans_eq
      rw [pow_succ,Nat.cast_succ]
      field_simp
      ring
    · rw [← sum_sdiff hsub]
      apply (add_le_add (h 2) ih.2).trans_eq
      rw [pow_succ]
      field_simp
      ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem harmonic (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 0 ≤ Y →
      (∑ I ∈ ideals K (Real.exp Y), 1 / sizeI I) ≤ D * (1 + Y) ∧
      (∑ I ∈ ideals K (Real.exp Y), 1 / sizeI I ^ 2) ≤ D := by
  obtain ⟨a,b,-,hb,h⟩ := ideal_bounds K
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hb' := one_pos.trans_le hb
  refine ⟨5*b + 2*b/Real.log 2, by positivity,?_⟩
  intro Y hy
  let m := ⌈Y/Real.log 2⌉₊
  have hm : Y ≤ m * Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hsub : ideals K (Real.exp Y) ⊆ ideals K (2^m) := by
    apply ideals_mono
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp,Real.log_pow]
    exact hm
  obtain ⟨h₁,h₂⟩ := harmonic_dyadic (fun X hx => (h X hx).2) m
  constructor
  · apply (sum_le_sum_of_subset_of_nonneg hsub
      (fun I _ _ => (one_div_pos.mpr (sizeI_pos I)).le)).trans
    have hm' : (m:ℝ) ≤ Y/Real.log 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    apply h₁.trans
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*b))).trans
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hb'.le hl.le) hy]
  · apply (sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => by positivity)).trans
    exact h₂.trans ((sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end Erdos89.Lattice
end
end


/- Euler -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem weighted_support {α : Type} (w v : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ v i)
    (B : Finset α) :
    ∑ S ∈ B.powerset, (∏ p ∈ S, v p) * (∑ p ∈ S, w p) ≤
      (∏ p ∈ B, (1 + v p)) * (∑ p ∈ B, v p * w p) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert p B hp ih =>
    have hS : ∀ S ∈ B.powerset, p ∉ S := fun S hs hh => hp (mem_powerset.mp hs hh)
    have he : (∑ S ∈ B.powerset, (∏ i ∈ insert p S, v i) * (∑ i ∈ insert p S, w i)) =
        v p*w p*(∏ i ∈ B, (1+v i)) +
        v p*(∑ S ∈ B.powerset, (∏ i ∈ S, v i) * (∑ i ∈ S, w i)) := by
      rw [prod_one_add,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro S hs
      rw [prod_insert (hS S hs),sum_insert (hS S hs)]
      ring
    rw [sum_powerset_insert hp,prod_insert hp,sum_insert hp,he]
    have hB : 0 ≤ ∏ i ∈ B, (1+v i) := prod_nonneg fun i _ => add_nonneg zero_le_one (hv i)
    have hh := mul_nonneg (mul_nonneg (sq_nonneg (v p)) (hw p)) hB
    linarith only [ih,mul_le_mul_of_nonneg_left ih (hv p),hh]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def sf (S : Finset (Place K)) := code (fun _ => 1) S

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sf_injective : Function.Injective (@sf K _ _) := code_injective (fun _ => by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sf_weight (S : Finset (Place K)) :
    1 / sizeI (sf S) = ∏ p ∈ S, 1 / primeSize p := by
  simp [sf,sizeI_code,normQ_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sf_log (S : Finset (Place K)) :
    Real.log (sizeI (sf S)) = ∑ p ∈ S, Real.log (primeSize p) := by
  simp [sf,log_sizeI_code,normQ_eq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sf_moment (B : Finset (Place K)) :
    (∑ S ∈ B.powerset, 1 / sizeI (sf S) * Real.log (sizeI (sf S))) ≤
      (∑ S ∈ B.powerset, 1 / sizeI (sf S)) * (∑ p ∈ B, Real.log (primeSize p) / primeSize p) := by
  simp_rw [sf_weight,sf_log]
  have h := weighted_support (fun p => Real.log (primeSize p)) (fun p => 1 / primeSize p)
    (fun p => Real.log_nonneg (one_lt_primeSize p).le)
    (fun p => (one_div_pos.mpr (primeSize_pos p)).le) B
  simpa only [prod_one_add,one_div,inv_mul_eq_div] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sf_light (B : Finset (Place K)) {L : ℝ} (hl : 0 < L)
    (h : ∑ p ∈ B, Real.log (primeSize p) / primeSize p ≤ L) :
    ∏ p ∈ B, (1 + 1 / primeSize p) ≤ 2 * ∑ I ∈ ideals K (Real.exp (2*L)), 1 / sizeI I := by
  let W (S : Finset (Place K)) := 1 / sizeI (sf S)
  have hw (S) : 0 ≤ W S := (one_div_pos.mpr (sizeI_pos _)).le
  let T := B.powerset.filter fun S => sizeI (sf S) ≤ Real.exp (2*L)
  have hT : T.image sf ⊆ ideals K (Real.exp (2*L)) := by
    intro I hi
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
    exact mem_ideals.mpr (mem_filter.mp hs).2
  have hshort : ∑ S ∈ T, W S ≤ ∑ I ∈ ideals K (Real.exp (2*L)), 1 / sizeI I := by
    have ha := sum_le_sum_of_subset_of_nonneg (f := fun I => 1 / sizeI I) hT
      (fun I _ _ => (one_div_pos.mpr (sizeI_pos _)).le)
    rw [sum_image sf_injective.injOn] at ha
    exact ha
  have hm := (sf_moment B).trans (mul_le_mul_of_nonneg_left h (sum_nonneg (fun S _ => hw S)))
  have htail : (∑ S ∈ B.powerset, W S) * (2*L) ≤
      (∑ S ∈ T, W S) * (2*L) + (∑ S ∈ B.powerset, W S * Real.log (sizeI (sf S))) := by
    unfold T
    rw [sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro S _
    split
    · exact le_add_of_nonneg_right (mul_nonneg (hw S) (Real.log_nonneg (one_le_sizeI _)))
    · rename_i he
      rw [zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (le_of_not_ge (fun hlog =>
        he ((Real.log_le_iff_le_exp (sizeI_pos _)).mp hlog))) (hw S)
  rw [prod_one_add]
  simp_rw [← sf_weight]
  apply le_trans _ (mul_le_mul_of_nonneg_left hshort (by norm_num : (0:ℝ) ≤ 2))
  apply (mul_le_mul_iff_left₀ hl).mp
  unfold W at *
  linarith only [htail,hm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem correction {q : ℝ} (hq : 2 ≤ q) :
    1 + 1 / (q-1) ≤ (1 + 1/q) * Real.exp (2*(1/q^2)) := by
  have hq' : 0 < q := by linarith
  have hq'' : 0 < q-1 := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (by positivity : 0 ≤ 1 + 1/q))
  field_simp
  nlinarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem euler (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ B : Finset (Place K),
      (∀ p ∈ B, Real.log (primeSize p) ≤ Y) →
      (∏ p ∈ B, (1 + 1 / (primeSize p - 1))) ≤ D * Y := by
  obtain ⟨C,hC,h⟩ := sum_log_div_primeSize K
  obtain ⟨b,hb,hb'⟩ := harmonic K
  refine ⟨2*b*(1+2*C)*Real.exp (2*b), by positivity,?_⟩
  intro Y hY B hB
  have hy := one_pos.trans_le hY
  have h1 := (sf_light B (mul_pos hC hy) (h Y hy.le B hB)).trans
    (mul_le_mul_of_nonneg_left (hb' (2*(C*Y)) (by positivity)).1 (by norm_num))
  have h2 : (∑ p ∈ B, 1 / primeSize p ^ 2) ≤ b := by
    have hsub : B.image primeNZ ⊆ ideals K (Real.exp Y) := by
      intro I hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_ideals.mpr ((Real.log_le_iff_le_exp (primeSize_pos p)).mp (hB p hp))
    have ha := sum_le_sum_of_subset_of_nonneg (f := fun I => 1 / sizeI I ^ 2) hsub
      (fun I _ _ => by positivity)
    rw [sum_image primeNZ_inj.injOn] at ha
    exact ha.trans (hb' Y hy.le).2
  calc
    _ ≤ ∏ p ∈ B, (1 + 1 / primeSize p) * Real.exp (2 * (1 / primeSize p ^ 2)) := by
      apply prod_le_prod₀ _ (fun p _ => correction (two_le_primeSize p))
      intro p _
      have hp := sub_pos.mpr (one_lt_primeSize p)
      positivity
    _ = (∏ p ∈ B, (1 + 1 / primeSize p)) *
        Real.exp (2 * (∑ p ∈ B, 1 / primeSize p ^ 2)) := by
      rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
    _ ≤ 2 * (b * (1 + 2 * (C * Y))) * Real.exp (2*b) :=
      mul_le_mul h1 (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm _ (Real.exp _)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hY hb.le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem half_euler (K : Type) [Field K] [NumberField K] :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ (B T : Finset (Place K)), Disjoint B T →
      (∀ p ∈ B ∪ T, Real.log (primeSize p) ≤ Y) →
      (∏ p ∈ B, (1 + 1 / (primeSize p - 1))) = (∏ p ∈ T, (1 + 1 / (primeSize p - 1))) →
      ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      (∏ p ∈ B, (1 + weight e p)) ≤ D * Real.sqrt Y := by
  obtain ⟨D,hD,h⟩ := euler K
  refine ⟨Real.sqrt D,Real.sqrt_pos.mpr hD,?_⟩
  intro Y hy B T ht hb he e hp
  specialize h Y hy _ hb
  rw [prod_union ht,← he,← sq] at h
  apply le_trans _ ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul hD.le _))
  rw [Real.sqrt_sq_eq_abs]
  apply le_trans _ (le_abs_self _)
  exact prod_le_prod₀ (fun p _ => add_nonneg zero_le_one (weight_pos hp p).le)
    fun p _ => add_le_add le_rfl (one_div_le_one_div_of_le (sub_pos.mpr (one_lt_primeSize p))
      (sub_le_sub (primeSize_le_normQ p (hp p)) le_rfl))

end Erdos89.Lattice
end
end


/- CrossCount -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Clean (e : Place K → ℕ) (B : Finset (Place K)) (v : 𝓞 K) : Prop :=
  ∀ p ∈ B, ¬p.asIdeal ^ e p ∣ Ideal.span {v}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def kept (e : Place K → ℕ) (B : Finset (Place K)) (A T : Finset (𝓞 K)) :=
  (A ×ˢ T).filter fun a => Clean e B (a.1 - a.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_kept {e : Place K → ℕ} {B : Finset (Place K)} {A T : Finset (𝓞 K)}
    {a : 𝓞 K × 𝓞 K} : a ∈ kept e B A T ↔ a.1 ∈ A ∧ a.2 ∈ T ∧ Clean e B (a.1-a.2) := by
  simp [kept,and_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def signal (e : Place K → ℕ) (p : Place K) (a : 𝓞 K × 𝓞 K) :=
  2 * weight e p * kernel (residue e) p a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem signal_val {e : Place K → ℕ} (he : ∀ p, 0 < e p)
    (p : Place K) (a : 𝓞 K × 𝓞 K) :
    signal e p a = if p.asIdeal ^ e p ∣ Ideal.span {a.1-a.2} then 2 else -2 * weight e p := by
  have hh : residue e p a.2 = residue e p a.1 ↔ p.asIdeal ^ e p ∣ Ideal.span {a.1-a.2} := by
    rw [eq_comm,Ideal.dvd_span_singleton]
    exact Ideal.Quotient.eq
  unfold signal kernel center
  rw [hh,card_res]
  split
  · have hp := sub_pos.mpr ((one_lt_primeSize p).trans_le (primeSize_le_normQ p (he p)))
    unfold weight
    field_simp
  · ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pass_val {e : Place K → ℕ} (he : ∀ p, 0 < e p)
    (B : Finset (Place K)) (a : 𝓞 K × 𝓞 K) :
    Sieve.pass B (signal e) a =
      if Clean e B (a.1-a.2) then ∏ p ∈ B, (1 + weight e p) else 0 := by
  unfold Sieve.pass
  split
  · rename_i h
    apply prod_congr rfl
    intro p hp
    rw [signal_val he,if_neg (h p hp)]
    ring
  · rename_i h
    unfold Clean at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    apply prod_eq_zero hp
    rw [signal_val he,if_pos hd]
    norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem count_pass {e : Place K → ℕ} (he : ∀ p, 0 < e p)
    (B : Finset (Place K)) (A T : Finset (𝓞 K)) :
    ∑ a ∈ A ×ˢ T, Sieve.pass B (signal e) a =
      ((kept e B A T).card : ℝ) * ∏ p ∈ B, (1 + weight e p) := by
  simp_rw [pass_val he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exp_level {d n : ℕ} (hd : 0 < d) (hn : 0 < n) {L : ℝ}
    (h : 6 * d * L ≤ Real.log n) : Real.exp L ^ 6 ≤ scale d n := by
  rw [← pow_le_pow_iff_left₀ (by positivity) (scale_pos d hn).le hd.ne',
    scale_pow hd,← pow_mul,← Real.exp_nat_mul]
  rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity),Real.log_exp]
  push_cast
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cross_count (K : Type) [Field K] [NumberField K] {C : ℝ} (hc : 0 ≤ C) :
    ∃ D L : ℝ, 1 ≤ D ∧ 1 ≤ L ∧
    ∀ {n : ℕ}, 0 < n → ∀ {Y : ℝ}, 0 ≤ Y → L*Y ≤ Real.log n →
    ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
    ∀ (e : Place K → ℕ), (∀ p, 0 < e p) → (∀ p, 2 * weight e p ≤ δ) →
    ∀ B : Finset (Place K), (∀ p ∈ B, Real.log (normQ e p) ≤ Y) →
    ∀ A T : Finset (𝓞 K), Disjoint A T → (A ∪ T).card ≤ n →
    A ∪ T ⊆ box K (C * scale (Module.finrank ℚ K) n) →
    (A.card:ℝ) * T.card / 2 - 3 * (δ * (D * n^2)) ≤
      ((kept e B A T).card : ℝ) * ∏ p ∈ B, (1 + weight e p) := by
  obtain ⟨D,hD,hls⟩ := large_sieve K hc
  obtain ⟨M,-,hm⟩ := mass_bound K
  obtain ⟨k,hk,hk'⟩ := choose_cutoff M
  let d := Module.finrank ℚ K
  have hd : 0 < d := Module.finrank_pos
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨D,6*d*(2*((k:ℝ)+1)),hD,?_,?_⟩
  · nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  intro n hn Y hy hl δ hδ hδ' e he hwe B hB A T hat hn' hsub
  let Z := 2*((k:ℝ)+1)*Y
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hq := Real.one_le_exp_iff.mpr hz
  have hs := exp_level hd hn (show 6*d*Z ≤ Real.log n by unfold Z; linarith)
  have hz' : ∀ p ∈ B, ∀ x, signal e p x = 2 ∨ signal e p x = -2*weight e p := by
    intro p _ x
    rw [signal_val he]
    split <;> simp
  have h1 := (sieve_average (fun p => (weight_pos he p).le) hz' (hm e he B)
    hy (fun p hp => ⟨Real.log_pos ((one_lt_primeSize p).trans_le (primeSize_le_normQ p (he p))),
      hB p hp⟩) hk hk' (show Z ≤ Real.log (Real.exp Z) by rw [Real.log_exp]) (A ×ˢ T)).1
  rw [count_pass he,card_product,Nat.cast_mul] at h1
  apply le_trans _ h1
  apply sub_le_sub le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  exact (moments_scale (t := weight e) (fun p _ =>
    ⟨mul_nonneg (by norm_num) (weight_pos he p).le,hwe p⟩) hδ hδ'
    (kernel (residue e)) _ _ _).trans
    (mul_le_mul_of_nonneg_left (hls hn hq hs e he B A T hat hn' hsub) hδ)

end Erdos89.Lattice
end
end


/- Exchange -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

structure Exchange (K : Type) [Field K] [NumberField K] where
  act : Place K → Place K
  inv : Function.Involutive act
  size : ∀ p, primeSize (act p) = primeSize p

namespace Exchange

variable (τ : Exchange K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def side (Y : ℝ) := (places K (Real.exp Y)).filter (fun p => WellOrderingRel p (τ.act p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_side {Y : ℝ} {p : Place K} :
    p ∈ τ.side Y ↔ Real.log (primeSize p) ≤ Y ∧ WellOrderingRel p (τ.act p) := by
  rw [side,mem_filter,mem_places,Real.log_le_iff_le_exp (primeSize_pos _)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cases {Y : ℝ} {p : Place K} (h : Real.log (primeSize p) ≤ Y) :
    p ∈ τ.side Y ∨ τ.act p = p ∨ τ.act p ∈ τ.side Y := by
  rcases trichotomous_of WellOrderingRel p (τ.act p) with h₁|h₁|h₁
  · exact .inl ((τ.mem_side).mpr ⟨h,h₁⟩)
  · exact .inr (.inl h₁.symm)
  · exact .inr (.inr ((τ.mem_side).mpr ⟨by rwa [τ.size],by rwa [τ.inv p]⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem disjoint (Y : ℝ) : Disjoint (τ.side Y) ((τ.side Y).image τ.act) := by
  apply disjoint_left.mpr
  intro p hp hp'
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp'
  have hh := (τ.mem_side.mp hp).2
  rw [τ.inv q] at hh
  exact asymm hh (τ.mem_side.mp hq).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem product :
    ∃ D : ℝ, 0 < D ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ (e : Place K → ℕ), (∀ p, 0 < e p) →
      (∏ p ∈ τ.side Y, (1 + weight e p)) ≤ D * Real.sqrt Y := by
  obtain ⟨D,hD,h⟩ := half_euler K
  refine ⟨D,hD,?_⟩
  intro Y hy
  apply h _ hy _ _ (τ.disjoint Y)
  · intro p hp
    rcases mem_union.mp hp with hp|hp
    · exact (τ.mem_side.mp hp).1
    · obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      rw [τ.size]
      exact (τ.mem_side.mp hq).1
  · rw [prod_image τ.inv.injective.injOn]
    simp only [τ.size]

end Exchange

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def powers (E : ℕ) (p : Place K) : ℕ := if primeSize p ≤ 2^E then E else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem powers_pos {E : ℕ} (he : 0 < E) (p : Place K) : 0 < powers E p := by
  unfold powers
  split <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem powers_ge (E : ℕ) (p : Place K) : (2:ℝ)^E ≤ normQ (powers E) p := by
  rw [normQ_eq,powers]
  split
  · exact pow_le_pow_left₀ (by norm_num) (two_le_primeSize p) E
  · rw [pow_one]
    exact le_of_not_ge (by assumption)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem powers_le (E : ℕ) (p : Place K) {Y : ℝ}
    (hy : E * Real.log ((2:ℝ)^E) ≤ Y) (h : Real.log (primeSize p) ≤ Y) :
    Real.log (normQ (powers E) p) ≤ Y := by
  rw [normQ_eq,powers]
  split
  · rename_i hp
    rw [Real.log_pow]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (primeSize_pos p) hp)
      (Nat.cast_nonneg _)).trans hy
  · rwa [pow_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small_weights (K : Type) [Field K] [NumberField K] {δ : ℝ} (hd : 0 < δ) :
    ∃ E : ℕ, 0 < E ∧ ∀ p : Place K, 2 * weight (powers E) p ≤ δ := by
  obtain ⟨E,hE⟩ := pow_unbounded_of_one_lt (1+2/δ) (show (1:ℝ)<2 by norm_num)
  have hp : 0 < 2/δ := by positivity
  refine ⟨E, Nat.pos_of_ne_zero ?_,?_⟩
  · intro h
    rw [h,pow_zero] at hE
    linarith
  intro p
  have hh : 2/δ ≤ normQ (powers E) p - 1 := by linarith [powers_ge E p]
  rw [weight,← mul_div_assoc,mul_one,div_le_iff₀ (hp.trans_le hh),mul_comm]
  exact (div_le_iff₀ hd).mp hh

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def height (L : ℝ) (n : ℕ) : ℝ := Real.log n / L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem height_top {L : ℝ} (hL : 0 < L) : Tendsto (height L) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hL

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem survivors (τ : Exchange K) {C α : ℝ} (hc : 0 ≤ C) (ha : 0 < α) :
    ∃ (E : ℕ) (L c : ℝ), 0 < E ∧ 1 ≤ L ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ A T : Finset (𝓞 K), Disjoint A T → (A ∪ T).card ≤ n →
    A ∪ T ⊆ box K (C * scale (Module.finrank ℚ K) n) →
    α * n^2 ≤ (A.card:ℝ) * T.card →
    c * n^2 ≤ ((kept (powers E) (τ.side (height L n)) A T).card:ℝ) * Real.sqrt (Real.log n) := by
  obtain ⟨D,L,hD,hL,h⟩ := cross_count K hc
  obtain ⟨b,hb,hb'⟩ := τ.product
  have hd := one_pos.trans_le hD
  have hl := one_pos.trans_le hL
  let δ := min 1 (α/(12*D))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left ..
  have hδ'' : δ * (12*D) ≤ α := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨E,hE,hwe⟩ := small_weights K hδ
  refine ⟨E,L,α/4/b,hE,hL,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), (height_top hl).eventually_ge_atTop 1,
    (height_top hl).eventually_ge_atTop (E * Real.log ((2:ℝ)^E))]
    with n hn hy hy' A T hat hn' hsub hsize
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hle : L * height L n ≤ Real.log n := (mul_div_cancel₀ _ hl.ne').le
  have hcalc := h hn (one_pos.le.trans hy) hle hδ.le hδ' _ (powers_pos hE) hwe
    (τ.side _) (fun p hp => powers_le E p hy' (τ.mem_side.mp hp).1) A T hat hn' hsub
  have hprod := (hb' _ hy _ (powers_pos hE)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_self hlog hL)) hb.le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hb,mul_assoc,mul_comm _ b]
  apply le_trans _ (hcalc.trans (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)))
  linarith only [hsize,mul_le_mul_of_nonneg_right hδ'' (sq_nonneg (n:ℝ))]

end Erdos89.Lattice
end
end


/- Principal -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

open scoped nonZeroDivisors

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def principal (v : 𝓞 K) : Ideal (𝓞 K) := Ideal.span {v}

omit [NumberField K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem principal_ne {v : 𝓞 K} : principal v ≠ 0 ↔ v ≠ 0 :=
  not_congr Ideal.span_singleton_eq_bot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem integral_norm (v : 𝓞 K) :
    (Ideal.absNorm (principal v) : ℝ) = ∏ σ : K →+* ℂ, ‖emb σ v‖ := by
  have he : (Algebra.norm ℚ) (v:K) = algebraMap ℤ ℚ ((Algebra.norm ℤ) v) :=
    Algebra.norm_localization (Rₘ := ℚ) (Sₘ := K) ℤ ℤ⁰ v
  rw [principal,Ideal.absNorm_span_singleton,← radius_product]
  · have h : ∀ w : InfinitePlace K, ‖emb w.embedding v‖ = w v :=
      fun w => InfinitePlace.norm_embedding_eq w _
    simp_rw [h]
    rw [InfinitePlace.prod_eq_abs_norm,he]
    simp
  · intro σ τ h
    change ‖σ v‖ = ‖τ v‖
    rw [h]
    simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem principal_bound {R : ℝ} {v : 𝓞 K} (h : v ∈ box K R) :
    (Ideal.absNorm (principal v) : ℝ) ≤ R ^ Module.finrank ℚ K := by
  rw [integral_norm]
  apply (prod_le_prod₀ (fun σ _ => norm_nonneg _) (fun σ _ => mem_box.mp h σ)).trans_eq
  rw [prod_const,card_univ,Embeddings.card]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem few_generators {V : Finset (𝓞 K)} {R C ρ : ℝ} (hr : 0 < R)
    (hρ : 0 < ρ) (hs : ∀ v ∈ V, v ∈ box K (C*R) ∧ Away (ρ*R) v)
    (he : ∀ v ∈ V, ∀ w ∈ V, principal v = principal w) :
    V.card ≤ (box K (C/ρ)).card := by
  obtain hV|⟨v,hv⟩ := V.eq_empty_or_nonempty
  · simp [hV]
  have hsub : V ⊆ (box K (C/ρ)).image (v * ·) := by
    intro w hw
    have hd : v ∣ w := by
      rw [← Ideal.mem_span_singleton,← principal,he v hv w hw]
      exact Ideal.subset_span (by simp)
    obtain ⟨x,rfl⟩ := hd
    refine mem_image.mpr ⟨x,mem_box.mpr fun σ => ?_,rfl⟩
    have hle := mem_box.mp (hs _ hw).1 σ
    rw [map_mul,norm_mul] at hle
    have hh := (mul_le_mul_of_nonneg_right ((hs v hv).2 σ) (norm_nonneg _)).trans hle
    rw [le_div_iff₀ hρ, ← mul_le_mul_iff_left₀ hr]
    linarith only [hh]
  exact (card_le_card hsub).trans card_image_le

end Erdos89.Lattice
end
end


/- Conjugation -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem map_size (f : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map f I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv I (Ideal.map f I) f rfl).symm.toEquiv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mapped (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) : Place K where
  asIdeal := Ideal.map f p.asIdeal
  isPrime := by
    have := p.isPrime
    exact Ideal.map_isPrime_of_equiv f
  ne_bot := fun h => p.ne_bot ((Ideal.map_eq_bot_iff_of_injective f.injective).mp h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mapped_twice {f : 𝓞 K ≃+* 𝓞 K} (hf : Function.Involutive f) :
    Function.Involutive (mapped f) := by
  have h : f.toRingHom.comp f.toRingHom = RingHom.id _ := RingHom.ext fun x => hf x
  intro p
  apply IsDedekindDomain.HeightOneSpectrum.ext
  change Ideal.map f.toRingHom (Ideal.map f.toRingHom p.asIdeal) = _
  rw [Ideal.map_map,h,Ideal.map_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def ord (p : Place K) (I : Ideal (𝓞 K)) := multiplicity p.asIdeal I

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ord_ge (p : Place K) {I : Ideal (𝓞 K)} (hi : I ≠ 0) {m : ℕ} :
    m ≤ ord p I ↔ p.asIdeal ^ m ∣ I :=
  (FiniteMultiplicity.of_prime_left p.prime hi).pow_dvd_iff_le_multiplicity.symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ord_mul (p : Place K) {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) :
    ord p (I*J) = ord p I + ord p J :=
  multiplicity_mul p.prime (FiniteMultiplicity.of_prime_left p.prime (mul_ne_zero hi hj))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ord_span_map (f : 𝓞 K ≃+* 𝓞 K) (p : Place K) {v : 𝓞 K} (hv : v ≠ 0) :
    ord (mapped f p) (principal (f v)) = ord p (principal v) := by
  have hfv := f.map_ne_zero_iff.mpr hv
  have h (m : ℕ) : m ≤ ord (mapped f p) (principal (f v)) ↔ m ≤ ord p (principal v) := by
    rw [ord_ge _ (principal_ne.mpr hfv),ord_ge _ (principal_ne.mpr hv),
      principal,principal,Ideal.dvd_span_singleton,Ideal.dvd_span_singleton]
    change f v ∈ Ideal.map f p.asIdeal ^ m ↔ _
    rw [← Ideal.map_pow,Ideal.mem_map_iff_of_surjective f f.surjective]
    simp only [f.injective.eq_iff,exists_eq_right]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

end Erdos89.Lattice

open Erdos89.Lattice

namespace Erdos89.StableField

variable (F : StableField)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def conjHom : F.K →+* F.K := (starRingEnd ℂ |>.comp F.K.subtype).codRestrict F.K
  (fun z => F.stable z z.property)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem conjHom_inv : Function.Involutive F.conjHom := by
  intro z
  exact Subtype.ext (Complex.conj_conj (z : ℂ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def flip : 𝓞 F.K ≃+* 𝓞 F.K := RingOfIntegers.mapRingEquiv
  (RingEquiv.ofBijective F.conjHom F.conjHom_inv.bijective)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem eval_flip (v : 𝓞 F.K) : F.evalC (F.flip v) = starRingEnd ℂ (F.evalC v) := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem flip_inv : Function.Involutive F.flip := by
  intro v
  apply F.evalC_injective
  rw [eval_flip,eval_flip,Complex.conj_conj]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def mirror : Exchange F.K where
  act := mapped F.flip
  inv := mapped_twice F.flip_inv
  size p := congrArg Nat.cast (map_size F.flip p.asIdeal)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def lengthIdeal (v : 𝓞 F.K) := principal v * principal (F.flip v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lengthIdeal_ne {v : 𝓞 F.K} (hv : v ≠ 0) : F.lengthIdeal v ≠ 0 :=
  mul_ne_zero (principal_ne.mpr hv) (principal_ne.mpr (F.flip.map_ne_zero_iff.mpr hv))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lengthIdeal_eq {v w : 𝓞 F.K} (h : ‖F.evalC v‖ = ‖F.evalC w‖) :
    F.lengthIdeal v = F.lengthIdeal w := by
  have he : v * F.flip v = w * F.flip w := by
    apply F.evalC_injective
    simp only [map_mul,eval_flip,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
  simp only [lengthIdeal,principal,Ideal.span_singleton_mul_span_singleton,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ord_lengthIdeal {v : 𝓞 F.K} (hv : v ≠ 0) (p : Place F.K) :
    ord p (F.lengthIdeal v) = ord p (principal v) + ord (F.mirror.act p) (principal v) := by
  have hh := ord_span_map F.flip (mapped F.flip p) hv
  rw [mapped_twice F.flip_inv p] at hh
  rw [lengthIdeal,ord_mul p (principal_ne.mpr hv)
    (principal_ne.mpr (F.flip.map_ne_zero_iff.mpr hv)),hh]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lengthIdeal_size (v : 𝓞 F.K) :
    (Ideal.absNorm (F.lengthIdeal v) : ℝ) = (Ideal.absNorm (principal v) : ℝ)^2 := by
  have h : principal (F.flip v) = Ideal.map F.flip (principal v) := by
    simp only [principal,Ideal.map_span,Set.image_singleton]
  rw [lengthIdeal,h,map_mul,map_size,Nat.cast_mul,sq]

end Erdos89.StableField
end
end


/- Exponents -/
section
noncomputable section
open Finset NumberField Erdos89.Sieve
open scoped Classical

namespace Erdos89.Lattice

variable {K : Type} [Field K] [NumberField K]

open scoped nonZeroDivisors

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sizeI_of_dvd {J : NZ K} {I : Ideal (𝓞 K)} (hd : I ∣ J.val) :
    (Ideal.absNorm I : ℝ) ≤ sizeI J :=
  Nat.cast_le.mpr (Nat.le_of_dvd (Ideal.absNorm_pos_of_nonZeroDivisors J)
    (map_dvd Ideal.absNorm hd))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ord_log_le (J : NZ K) (p : Place K) :
    (ord p J.val:ℝ) * Real.log (primeSize p) ≤ Real.log (sizeI J) := by
  have hh := sizeI_of_dvd (J := J) (pow_multiplicity_dvd p.asIdeal J.val)
  rw [map_pow,Nat.cast_pow] at hh
  rw [← Real.log_pow]
  exact Real.log_le_log (pow_pos (primeSize_pos _) _) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ord_ext {I J : Ideal (𝓞 K)} (hi : I ≠ 0) (hj : J ≠ 0) (h : ∀ p, ord p I = ord p J) :
    I = J := by
  refine (Ideal.finprod_heightOneSpectrum_pow_multiplicity hi).symm.trans
    (Eq.trans ?_ (Ideal.finprod_heightOneSpectrum_pow_multiplicity hj))
  exact finprod_congr (fun p => congrArg (p.asIdeal ^ ·) (h p))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def large (J : NZ K) (Y : ℝ) := (places K (sizeI J)).filter
  (fun p => Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mem_large {p : Place K} {J : NZ K} {Y : ℝ} :
    p ∈ large J Y ↔ Y < Real.log (primeSize p) ∧ p.asIdeal ∣ J.val := by
  rw [large,mem_filter,mem_places]
  exact ⟨And.right,fun h => ⟨sizeI_of_dvd h.2,h⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_large {J : NZ K} {Y : ℝ} {m : ℕ} (hy : 0 < Y)
    (h : Real.log (sizeI J) ≤ m * Y) : (large J Y).card ≤ m := by
  have hf : (large J Y).filter (fun p => p.asIdeal ∣ J.val) = large J Y :=
    filter_true_of_mem (fun p hp => (mem_large.mp hp).2)
  have hh := sum_log_primes_dvd J (large J Y)
  rw [hf] at hh
  have ha := sum_le_sum (s := large J Y) (fun p hp => (mem_large.mp hp).1.le)
  rw [sum_const,nsmul_eq_mul] at ha
  exact Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp ((ha.trans hh).trans h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def markers (τ : Exchange K) (E : ℕ) (J : NZ K) (Y : ℝ) :=
  large J Y ∪ (τ.side Y ∩ places K (2^E))

structure Compatible (τ : Exchange K) (E : ℕ) (J : NZ K) (Y : ℝ)
    (I : Ideal (𝓞 K)) : Prop where
  nz : I ≠ 0
  ord_eq : ∀ p, ord p J.val = ord p I + ord (τ.act p) I
  clean : ∀ p ∈ τ.side Y, ord p I < powers E p

variable {τ : Exchange K} {E : ℕ} {J : NZ K} {Y : ℝ} {I I' : Ideal (𝓞 K)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Compatible.bound (hi : Compatible τ E J Y I) {m : ℕ} (hy : 0 < Y)
    (h : Real.log (sizeI J) ≤ m * Y) (p) (hp : p ∈ markers τ E J Y) :
    ord p I < m+E+1 := by
  rcases mem_union.mp hp with hp|hp
  · have hh : (ord p J.val:ℝ) * Y ≤ m * Y :=
      ((mul_le_mul_of_nonneg_left (mem_large.mp hp).1.le
        (Nat.cast_nonneg _)).trans (ord_log_le J p)).trans h
    have h1 := Nat.cast_le (α:=ℝ) |>.mp ((mul_le_mul_iff_left₀ hy).mp hh)
    rw [hi.ord_eq] at h1
    omega
  · obtain ⟨hs,hx⟩ := mem_inter.mp hp
    have hh := hi.clean p hs
    rw [powers,if_pos (mem_places.mp hx)] at hh
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Compatible.unique (hi : Compatible τ E J Y I) (hi' : Compatible τ E J Y I')
    (hs : ∀ p ∈ markers τ E J Y, ord p I = ord p I') : I = I' := by
  have he (p) (hp : p ∈ τ.side Y) : ord p I = ord p I' := by
    by_cases h : primeSize p ≤ 2^E
    · exact hs p (mem_union_right _ (mem_inter.mpr ⟨hp,mem_places.mpr h⟩))
    have ha := hi.clean p hp
    have hb := hi'.clean p hp
    rw [powers,if_neg h] at ha hb
    omega
  apply ord_ext hi.nz hi'.nz
  intro p
  have ha := hi.ord_eq p
  have hb := hi'.ord_eq p
  by_cases hp : Real.log (primeSize p) ≤ Y
  · rcases τ.cases hp with h|h|h
    · exact he p h
    · rw [h] at ha hb
      omega
    · have hh := he _ h
      omega
  · by_cases hd : p.asIdeal ∣ J.val
    · exact hs p (mem_union_left _ (mem_large.mpr ⟨lt_of_not_ge hp,hd⟩))
    have hz : ord p J.val = 0 := multiplicity_eq_zero_of_not_dvd hd
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def possibilities (K : Type) [Field K] [NumberField K] (m E : ℕ) :=
  (m+E+1)^(m+(places K (2^E)).card)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem card_compatible {m : ℕ} (hy : 0 < Y) (h : Real.log (sizeI J) ≤ m * Y)
    {S : Finset (Ideal (𝓞 K))} (hs : ∀ I ∈ S, Compatible τ E J Y I) :
    S.card ≤ possibilities K m E := by
  let T := markers τ E J Y
  let f : S → T → Fin (m+E+1) := fun I p =>
    ⟨ord p.val I.val,(hs _ I.property).bound hy h _ p.property⟩
  have hf : Function.Injective f := by
    intro I I' he
    exact Subtype.ext ((hs _ I.property).unique (hs _ I'.property)
      (fun p hp => congrArg Fin.val (congrFun he ⟨p,hp⟩)))
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hh
  have ht : T.card ≤ m+(places K (2^E)).card :=
    (card_union_le ..).trans (Nat.add_le_add (card_large hy h) (card_le_card inter_subset_right))
  exact hh.trans (Nat.pow_le_pow_right (Nat.succ_pos _) ht)

end Erdos89.Lattice
end
end
