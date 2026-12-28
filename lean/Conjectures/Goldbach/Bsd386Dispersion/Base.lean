import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ProgressionAuxWeights
import Conjectures.Goldbach.Bsd386Hasse
import Conjectures.EmberEdisonNumberTheory.FrontierSubrootSharp
import Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.Goldbach.ProgressionSqrtAuxFourier
import Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.Goldbach.ProgressionAuxModelCount
import Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.Goldbach.ProgressionAuxSingular
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.Defs2
import Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.Goldbach.ProgressionSqrtAuxModel
import Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.Goldbach.ProgressionAuxRational

section
/- BXEuler. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

def rate (n m : ℕ) : ℝ :=
  if m.Coprime n then ((m.totient:ℝ))⁻¹ else 0

theorem rate_mul (n : ℕ) {a b : ℕ} (hab : a.Coprime b) :
    rate n (a*b) = rate n a * rate n b := by
  unfold rate
  rw [Nat.totient_mul hab,Nat.cast_mul,mul_inv]
  split_ifs with h hab₁ hab₂ <;> simp_all only [Nat.coprime_mul_iff_left,
    zero_mul,mul_zero,not_true_eq_false,true_and,and_true,and_false,false_and] <;> tauto

def rateA (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨rate n,by simp [rate]⟩

def kA (n : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun m => (m:ℝ)*rate n m,by simp⟩

theorem rate_mult (n : ℕ) : (rateA n).IsMultiplicative := by
  refine ⟨?_,fun {a b} h => rate_mul n h⟩
  change rate n 1 = 1
  simp [rate]

theorem k_mult (n : ℕ) : (kA n).IsMultiplicative := by
  refine ⟨?_,?_⟩
  · change (1:ℕ) * rate n 1 = (1:ℝ)
    simp [rate]
  · intro a b hab
    change (↑(a*b:ℕ):ℝ) * rate n (a*b) = (a:ℝ)*rate n a*((b:ℝ)*rate n b)
    rw [Nat.cast_mul,rate_mul n hab]
    ring

def factor (n d : ℕ) : ℝ :=
  rowScale d * ∑ e ∈ d.divisors, muR e * rate n e

lemma dprod {d : ℕ} (hd : 0 < d) :
    rowScale d = ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹ := by
  have he : (d.totient:ℝ) = (d:ℝ) * ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹) := by
    have he0 := congrArg (fun a : ℚ => (a:ℝ)) (Nat.totient_eq_mul_prod_factors d)
    push_cast at he0
    exact he0
  unfold rowScale
  rw [he,prod_inv_distrib,div_eq_mul_inv,mul_inv,← mul_assoc,
      mul_inv_cancel₀ (by positivity : (d:ℝ) ≠ 0),one_mul]

lemma factor_prod (n : ℕ) {d : ℕ} (hd : 0 < d) :
    factor n d = ∏ p ∈ d.primeFactors, (1 - (p:ℝ)⁻¹)⁻¹ * (1-rate n p) := by
  have he : (∏ p ∈ d.primeFactors, (1 - rate n p)) =
      ∑ e ∈ d.divisors, muR e * rate n e :=
    (rate_mult n).prodPrimeFactors_one_sub (rateA n) hd.ne'
  rw [factor, ← he, dprod hd,prod_mul_distrib]

theorem mu_mul {a b : ℕ} (h : a.Coprime b) : muR (a*b) = muR a * muR b := by
  unfold muR
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,Int.cast_mul]

theorem mu_sq {a : ℕ} (ha : Squarefree a) : (muR a)^2 = 1 := by
  unfold muR
  have he : |(ArithmeticFunction.moebius a : ℤ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree ha, abs_pow]
    simp
  calc
    _ = |((ArithmeticFunction.moebius a : ℤ):ℝ)|^2 := by rw [sq_abs]
    _ = 1 := by rw [← Int.cast_abs,he]; norm_num

theorem prime_local {p n : ℕ} (hp : p.Prime) :
    1 - p * rate n p =
    if p ∣ n then (1:ℝ) else -((p.totient:ℝ))⁻¹ := by
  by_cases hd : p ∣ n
  · simp [rate,hp.coprime_iff_not_dvd,hd]
  have ha : (p:ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [rate,ite_eq_left (hp.coprime_iff_not_dvd.mpr hd),ite_eq_right hd,
    Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  field_simp
  <;> ring

lemma product_k (n : ℕ) {v : ℕ} (hs : Squarefree v) (hv : v.Coprime n) :
    (∏ p ∈ v.primeFactors, (1 - p * rate n p)) = muR v / (v.totient:ℝ) := by
  have hmul : (∏ p ∈ v.primeFactors, muR p) = muR v := by
    have hs0 : v.primeFactors.card = v.primeFactorsList.length :=
      List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)
    calc
      _ = ∏ _p ∈ v.primeFactors, (-1:ℝ) := by
        refine prod_congr rfl fun p hp => ?_
        simp [muR, ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
      _ = _ := by
        rw [prod_const,hs0,muR,ArithmeticFunction.moebius_apply_of_squarefree hs,
          ArithmeticFunction.cardFactors_apply]
        push_cast
        <;> rfl
  rw [← hmul,ModelCount.totient_eq_prod_of_squarefree _ hs,
    Nat.cast_prod,← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have pr := Nat.prime_of_mem_primeFactors hp
  have hpn := pr.coprime_iff_not_dvd.mp (hv.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  rw [prime_local pr,ite_eq_right hpn,Nat.totient_prime pr,muR,
    ArithmeticFunction.moebius_apply_prime pr]
  simp [div_eq_mul_inv]

end BX.Fast
end
end

section
/- BXShort. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ProgressionSqrtAuxReduction (v0.2.0).
Adapted for Goldbach Proofs.
Modified here for a shorter step bound and a local set of hits.
Original file in CGandGameEngineLearner/goldbach-proofs, commit bdbce83bbbcf2c97526d481ae319cba8f1c789b3
Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.Goldbach.ProgressionSqrtAuxReduction.
-/

namespace BX.Short
open Finset
open scoped Classical

def hits (E : Finset ℕ) (n₀ d H : ℕ) : Finset ℕ :=
  (range H).filter fun j => n₀ + d * j ∈ E

theorem log_scale_ge_one {X : ℕ} (hx : 3 ≤ X) : 1 ≤ Real.log (2 * (X : ℝ)) := by
  have h : (3:ℝ) ≤ X := by exact_mod_cast hx
  rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < 2 * (X:ℝ))]
  linarith [Real.exp_one_lt_d9]

theorem addEnergy_image_eq (A : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f (A : Set ℕ))
    (hsum : ∀ ⦃a b c d : ℕ⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      (f a + f c = f b + f d ↔ a + c = b + d)) :
    addEnergy (A.image f) (A.image f) = addEnergy A A := by
  let Q := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let F := Prod.map (Prod.map f f) (Prod.map f f)
  have hprod : Q.image F = ((A.image f ×ˢ A.image f) ×ˢ (A.image f ×ˢ A.image f)) := by
    simp only [Q, F, prodMap_image_product]
  have hF : Set.InjOn F (Q : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    rintro ⟨⟨a,b⟩,c,d⟩ h₁ ⟨⟨a',b'⟩,c',d'⟩ h₂ h
    simp only [Q, mem_coe, mem_product] at h₁ h₂
    simp only [F, Prod.map_apply, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (hf h₁.1.1 h₂.1.1 h.1.1) (hf h₁.1.2 h₂.1.2 h.1.2))
      (Prod.ext (hf h₁.2.1 h₂.2.1 h.2.1) (hf h₁.2.2 h₂.2.2 h.2.2))
  have hp : (Q.filter fun p => (F p).1.1 + (F p).2.1 = (F p).1.2 + (F p).2.2) =
      Q.filter (fun p => p.1.1 + p.2.1 = p.1.2 + p.2.2) := by
    refine filter_congr ?_
    rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [Q, mem_product] at h
    exact hsum h.1.1 h.1.2 h.2.1 h.2.2
  unfold addEnergy
  rw [← hprod, filter_image, hp, card_image_of_injOn (hF.mono (filter_subset _ _))]

theorem addEnergy_le_card_cube (A : Finset ℕ) : addEnergy A A ≤ A.card ^ 3 := by
  have hcard : (A ×ˢ A ×ˢ A).card = A.card ^ 3 := by simp only [card_product]; ring
  rw [← hcard, addEnergy]
  refine card_le_card_of_injOn (fun p : (ℕ × ℕ) × ℕ × ℕ => (p.1.1, p.1.2, p.2.1)) ?_ ?_
  · rintro ⟨⟨a,b⟩,c,d⟩ h
    simp only [mem_coe, mem_filter, mem_product] at h ⊢
    exact ⟨h.1.1.1, h.1.1.2, h.1.2.1⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ h₁ ⟨⟨a',b'⟩,c',d'⟩ h₂ h
    simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1, h.2.1⟩, h.2.2, by omega⟩

theorem card_pow_four_of_card_le {X H N : ℕ} (hX : 3 ≤ X) (hH : 0 < H)
    (A : Finset ℕ) (hA : A.card ≤ N) (B : ℕ) :
    (A.card : ℝ) ^ 4 ≤
      (N : ℝ) ^ 2 * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ) := by
  have hE : (A.card : ℝ) ^ 2 ≤ (addEnergy A A : ℝ) := by exact_mod_cast le_addEnergy_self (s := A)
  have hC : (A.card : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hA) 2
  have hs : 1 ≤ Real.sqrt (H : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ H from hH))
  have hl : 1 ≤ Real.log (2 * (X : ℝ)) ^ B := one_le_pow₀ (log_scale_ge_one hX)
  calc
    _ = (A.card : ℝ) ^ 2 * (A.card : ℝ) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * (addEnergy A A : ℝ) := mul_le_mul hC hE (sq_nonneg _) (sq_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact (le_mul_of_one_le_right (sq_nonneg _) hs).trans
        (le_mul_of_one_le_right (by positivity) hl)

theorem reduce_energy_to_short {E : ℕ → Finset ℕ} (hE : ∀ X, E X ⊆ Icc X (2 * X))
    {C : ℝ} {B : ℕ} (hC : 1 ≤ C)
    (hshort : ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d → 0 < H → 10000 * (d * H) ≤ X →
      X ≤ n₀ → n₀ ≤ 2 * X → A ⊆ hits (E X) n₀ d H →
      (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ)) :
    ∀ (X n₀ d H : ℕ) (A : Finset ℕ), 3 ≤ X → 0 < d → A ⊆ hits (E X) n₀ d H →
      (A.card : ℝ) ^ 4 ≤ (20000 : ℝ) ^ 4 * C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B *
        (addEnergy A A : ℝ) := by
  intro X n₀ d H A hX hd hsub
  let L := Real.log (2 * (X : ℝ))
  have hL : 1 ≤ L := log_scale_ge_one hX
  rcases A.eq_empty_or_nonempty with rfl | hA₀
  · simp
  have hA (j : ℕ) (hj : j ∈ A) : j < H ∧ X ≤ n₀ + d * j ∧ n₀ + d * j ≤ 2 * X := by
    have h := mem_filter.mp (hsub hj)
    exact ⟨mem_range.mp h.1, mem_Icc.mp (hE X h.2)⟩
  let j₀ := A.min' hA₀
  have hj₀ : j₀ ∈ A := min'_mem _ _
  have hH : 0 < H := (Nat.zero_le j₀).trans_lt (hA j₀ hj₀).1
  have hgap (j : ℕ) (hj : j ∈ A) : d * (j - j₀) ≤ X := by
    have hmin : j₀ ≤ j := min'_le _ _ hj
    have hbound := (hA j hj).2.2
    have hstart := (hA j₀ hj₀).2.1
    rw [Nat.mul_sub_left_distrib]
    omega
  let K := X / (10000 * d)
  have hdiv : X < 10000 * d * (K + 1) := Nat.lt_mul_div_succ X (Nat.mul_pos (by decide) hd)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have hsmall : X < 10000 * d := by simpa [hK] using hdiv
    have hcard : A.card ≤ 10000 := by
      rw [← card_range 10000]
      apply card_le_card_of_injOn (fun j => j - j₀)
      · intro j hj
        apply mem_range.mpr
        have hm : d * (j - j₀) < d * 10000 := by
          simpa [Nat.mul_comm d 10000] using (hgap j hj).trans_lt hsmall
        exact Nat.lt_of_mul_lt_mul_left hm
      · intro i hi j hj hij
        have hi' : j₀ ≤ i := min'_le _ _ hi
        have hj' : j₀ ≤ j := min'_le _ _ hj
        change i - j₀ = j - j₀ at hij
        omega
    have hc : (10000 : ℝ) ^ 2 ≤ (20000 : ℝ) ^ 4 * C := by
      calc
        _ ≤ (20000 : ℝ) ^ 4 := by norm_num
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hC
    exact (card_pow_four_of_card_le hX hH A hcard B).trans (by
      gcongr
      simpa only [Nat.cast_ofNat] using hc)
  let bucket (j : ℕ) := (j - j₀) / K
  let piece (k : ℕ) := A.filter (fun j => bucket j = k)
  have hmem (j : ℕ) (hj : j ∈ A) : bucket j ∈ range 20000 := by
    apply mem_range.mpr
    have hKK : K + 1 ≤ 2 * K := by omega
    have hb : X < d * (20000 * K) := hdiv.trans_le (by
      calc
        10000 * d * (K + 1) ≤ 10000 * d * (2 * K) := Nat.mul_le_mul_left _ hKK
        _ = _ := by ring)
    have h := Nat.lt_of_mul_lt_mul_left ((hgap j hj).trans_lt hb)
    exact (Nat.div_lt_iff_lt_mul hK).mpr (by simpa [Nat.mul_comm K 20000] using h)
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range 20000) (fun k => (piece k).card) ⟨0, mem_range.mpr (by decide)⟩
  let D := piece k
  have hcount : A.card ≤ 20000 * D.card := by
    calc
      A.card = ∑ l ∈ range 20000, (piece l).card := card_eq_sum_card_fiberwise hmem
      _ ≤ ∑ _l ∈ range 20000, D.card := sum_le_sum fun l hl => hmax l hl
      _ = _ := by simp
  have hD : D.Nonempty := card_pos.mp (by have := hA₀.card_pos; omega)
  let i := D.min' hD
  have hi : i ∈ D := min'_mem _ _
  have hiA := (mem_filter.mp hi).1
  have hiH := (hA i hiA).1
  have hij₀ : j₀ ≤ i := min'_le _ _ hiA
  let J := min H K
  have hJ : 0 < J := lt_min hH hK
  have hdJ : 10000 * (d * J) ≤ X := by
    calc
      10000 * (d * J) ≤ 10000 * (d * K) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (min_le_right _ _))
      _ = X / (10000 * d) * (10000 * d) := by dsimp [K]; ring
      _ ≤ X := Nat.div_mul_le_self _ _
  let A' := D.image (fun j => j - i)
  have hsub' : A' ⊆ hits (E X) (n₀ + d * i) d J := by
    rintro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    have hjA := (mem_filter.mp hj).1
    have hjH := (hA j hjA).1
    have hij : i ≤ j := min'_le _ _ hj
    have hj₀' : j₀ ≤ j := min'_le _ _ hjA
    have hlow : k * K ≤ i - j₀ := by
      apply (Nat.le_div_iff_mul_le hK).mp
      exact le_of_eq (mem_filter.mp hi).2.symm
    have hhigh : j - j₀ < (k + 1) * K := by
      apply (Nat.div_lt_iff_lt_mul hK).mp
      exact (mem_filter.mp hj).2 ▸ Nat.lt_succ_self k
    have hlt : j - i < J := by
      apply lt_min
      · omega
      · rw [Nat.add_mul, Nat.one_mul] at hhigh
        omega
    have htarget : n₀ + d * i + d * (j - i) = n₀ + d * j := by
      rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le hij]
    exact mem_filter.mpr ⟨mem_range.mpr hlt, htarget ▸ (mem_filter.mp (hsub hjA)).2⟩
  have hinj : Set.InjOn (fun j => j - i) (D : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : i ≤ x := min'_le _ _ hx
    have hy' : i ≤ y := min'_le _ _ hy
    change x - i = y - i at hxy
    omega
  have hcard' : A'.card = D.card := card_image_of_injOn hinj
  have hEnergy : addEnergy A' A' ≤ addEnergy A A := by
    have he := addEnergy_image_eq D (fun j => j - i) hinj (by
      intro a b c e ha hb hc he
      have ha' : i ≤ a := min'_le _ _ ha
      have hb' : i ≤ b := min'_le _ _ hb
      have hc' : i ≤ c := min'_le _ _ hc
      have he' : i ≤ e := min'_le _ _ he
      omega)
    exact he.le.trans (addEnergy_mono (filter_subset _ _) (filter_subset _ _))
  have hp := hshort X (n₀ + d * i) d J A' hX hd hJ hdJ (hA i hiA).2.1 (hA i hiA).2.2 hsub'
  rw [hcard'] at hp
  have hcast : (A.card : ℝ) ≤ 20000 * (D.card : ℝ) := by exact_mod_cast hcount
  have hlen : Real.sqrt (J : ℝ) ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt (Nat.cast_le.mpr (min_le_left _ _))
  have henergy : (addEnergy A' A' : ℝ) ≤ (addEnergy A A : ℝ) := Nat.cast_le.mpr hEnergy
  have hp' : (D.card : ℝ) ^ 4 ≤ C * Real.sqrt H * L ^ B * (addEnergy A A : ℝ) :=
    hp.trans (by gcongr)
  calc
    _ ≤ (20000 * (D.card : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 4
    _ = (20000 : ℝ) ^ 4 * (D.card : ℝ) ^ 4 := by rw [mul_pow]
    _ ≤ (20000 : ℝ) ^ 4 * (C * Real.sqrt H * L ^ B * (addEnergy A A : ℝ)) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by ring

end BX.Short
end

section
/- BXOne. Only the results needed here are retained. -/
open Finset
noncomputable section
namespace BX

def A (p : ℕ) : ℤ := (p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ)
def t (p : ℕ) := (A p:ℝ)/(2*Real.sqrt p)
def z (p : ℕ) := (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
def B (p k : ℕ) := 2*((z p)^k).re
def U (m : ℕ) : ℝ := if IsPrimePow m ∧ 23 < m.minFac then
    (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
def conv (f g : ℕ → ℝ) (n : ℕ) := ∑ m ∈ Finset.Icc 1 (n-1), f m*g (n-m)
def R : ℕ → ℝ := conv U U
def hasse : Prop := ∀ p : ℕ, p.Prime → 23 < p → |(A p:ℝ)| ≤ 2*Real.sqrt p
def wt (p : ℕ) := if p.Prime ∧ 23 < p then Real.log p else 0
def arg (p : ℕ) := if p.Prime ∧ 23 < p then (2*t p)^2 else 0

theorem conv_symm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  refine sum_bij' (fun m _ => n-m) (fun m _ => n-m) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [mem_Icc] at *; omega
  · intro m hm; simp only [mem_Icc] at *; omega
  · intro m hm; simp only [mem_Icc] at *; omega
  · intro m hm; simp only [mem_Icc] at *; omega
  · intro m hm
    rw [Nat.sub_sub_self (show m ≤ n by simp only [mem_Icc] at hm; omega), mul_comm]

theorem arg_bounds (H : hasse) (p : ℕ) : 0 ≤ arg p ∧ arg p ≤ 4 := by
  unfold arg
  split
  · rename_i hp
    have ht : |t p| ≤ 1 := by
      unfold t
      have hpos : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
      have hd : 0 < 2 * Real.sqrt p := by positivity
      rw [abs_div,abs_of_pos hd,div_le_iff₀ hd,one_mul]
      exact H p hp.1 hp.2
    obtain ⟨hl,hu⟩ := abs_le.mp ht
    exact ⟨sq_nonneg _, by nlinarith⟩
  · norm_num

theorem wt_le_U (m : ℕ) : arg m * wt m ≤ U m := by
  by_cases hp : m.Prime ∧ 23 < m
  · have he : B m 1 = 2*t m := by simp [B,z]
    simp only [wt,arg,if_pos hp,U,hp.1.minFac_eq,hp.1.factorization_self,
      if_pos (And.intro hp.1.isPrimePow hp.2),he,le_refl]
  · simp only [wt,if_neg hp,mul_zero,U]
    split
    · rename_i h
      exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast
        (show 1 ≤ m.minFac by omega)))
    · exact le_rfl

end BX
end
end

section
/- BXClose. Only the results needed here are retained. -/
noncomputable section
namespace BX

theorem Hasse : hasse := Conjectures.Goldbach.Bsd386Hasse

abbrev target : Prop := (by
  classical
  exact
    let A := fun p : ℕ => ((p:ℤ) - (((Finset.range p ×ˢ Finset.range p).filter fun v =>
      (v.2^2+v.1) % p=(v.1^3+1) % p).card:ℤ))
    let t := fun p : ℕ => (A p:ℝ)/(2*Real.sqrt p)
    let z := fun p : ℕ => (t p:ℂ)+(Real.sqrt (1-(t p)^2):ℂ)*Complex.I
    let B := fun p k : ℕ => 2*((z p)^k).re
    let U := fun m : ℕ => if IsPrimePow m ∧ 23 < m.minFac then
      (B m.minFac (m.factorization m.minFac))^2*Real.log m.minFac else 0
    let R := fun n : ℕ => ∑ m ∈ Finset.Icc 1 (n-1), U m*U (n-m)
    ∃ M : ℕ, ∀ X : ℕ, M≤X →
     (((Finset.Icc X (2*X)).filter fun n => Even n ∧ R n < (n:ℝ)/8).card)^2 ≤ X)

def small (X : ℕ) (A : Finset ℕ) : Prop := 4 * A.card ^ 2 ≤ X

end BX
end
end

section
/- BXFlow. Only the results needed here are retained. -/
open Finset Filter
noncomputable section

namespace BX

def Local (S : Finset ℕ) (X : ℕ) (C : ℝ) (B : ℕ) : Prop :=
  ∀ (n₀ d H : ℕ) (A : Finset ℕ), 0 < d → 0 < H → 10000 * (d * H) ≤ X →
    X ≤ n₀ → n₀ ≤ 2 * X → A ⊆ Short.hits S n₀ d H →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ)

def Full (S : Finset ℕ) (X : ℕ) (C : ℝ) (B : ℕ) : Prop :=
  ∀ (n₀ d H : ℕ) (A : Finset ℕ), 0 < d → A ⊆ Short.hits S n₀ d H →
    (A.card : ℝ) ^ 4 ≤ C * Real.sqrt H * Real.log (2 * (X : ℝ)) ^ B * (addEnergy A A : ℝ)

theorem local_empty (X : ℕ) (C : ℝ) (B : ℕ) : Local ∅ X C B := by
  intro n₀ d H A _ _ _ _ _ hs
  have hem : A = ∅ := by simpa [Short.hits] using hs
  simp [hem, addEnergy]

theorem flow {E : ℕ → Finset ℕ} (hs : ∀ X, E X ⊆ Icc X (2*X))
    {C : ℝ} {B : ℕ} (hc : 1 ≤ C)
    (h : ∀ X, 3 ≤ X → Local (E X) X C B) :
    ∀ X, 3 ≤ X → Full (E X) X (20000^4*C) B := by
  intro X hx n d H A hd ha
  exact Short.reduce_energy_to_short hs (B := B) hc
    (fun X n₀ d H A hX => h X hX n₀ d H A) X n d H A hx hd ha

theorem bound_full {S : Finset ℕ} {X : ℕ} {C : ℝ} {B : ℕ}
    (hx : 3 ≤ X) (hc : 0 < C) (hs : S ⊆ Icc X (2*X)) (h : Full S X C B) :
    (S.card : ℝ) ^ 4 ≤ 2 * C * Real.sqrt X * Real.log (2 * (X : ℝ)) ^ B * (addEnergy S S : ℝ) := by
  have hsub : S ⊆ Short.hits S 0 1 (2*X+1) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (hs hi)).2), by simpa using hi⟩
  have hr : Real.sqrt ((2 * X + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt X := by
    have hx1 : (3 : ℝ) ≤ X := by exact_mod_cast hx
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ X)]
    push_cast
    linarith
  have hl := Short.log_scale_ge_one hx
  calc
    _ ≤ _ := h 0 1 (2*X+1) S one_pos hsub
    _ ≤ C * (2 * Real.sqrt X) * Real.log (2 * (X : ℝ)) ^ B * (addEnergy S S : ℝ) := by gcongr
    _ = _ := by ring

theorem bound_ap {S : Finset ℕ} {X : ℕ} {C : ℝ} {B : ℕ}
    (hx : 3 ≤ X) (hc : 0 < C) (h : Full S X C B)
    (n₀ d H : ℕ) (hd : 0 < d) :
    ((Short.hits S n₀ d H).card : ℝ) ≤ C * (H : ℝ) ^ (2 / 3 : ℝ) * Real.log (2 * (X : ℝ)) ^ B := by
  let A := Short.hits S n₀ d H
  have hl : 0 ≤ Real.log (2 * (X : ℝ)) := zero_le_one.trans (Short.log_scale_ge_one hx)
  change (A.card : ℝ) ≤ _
  rcases A.eq_empty_or_nonempty with he|he
  · rw [he, card_empty, Nat.cast_zero]
    positivity
  have hn : 0 < (A.card : ℝ) := Nat.cast_pos.mpr he.card_pos
  have hH : 1 ≤ (H:ℝ) := by
    obtain ⟨i,hi⟩ := he
    exact_mod_cast (show 1 ≤ H from lt_of_le_of_lt (Nat.zero_le i) (mem_range.mp (mem_filter.mp hi).1))
  have hr : Real.sqrt H ≤ (H : ℝ) ^ (2/3:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hH (by norm_num)
  have h3 : (addEnergy A A : ℝ) ≤ (A.card : ℝ)^3 := by exact_mod_cast Short.addEnergy_le_card_cube A
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  rw [← pow_succ']
  exact (h n₀ d H A hd (Subset.refl A)).trans (by gcongr)

end BX
end
end

section
/- BXSparse. Only the results needed here are retained. -/
open Finset Filter
open scoped Topology
noncomputable section
namespace BX

/-
Shape of the public theorem FrontierSubrootSharp.
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
The statement is kept separate from its instantiation in BXBridge.
-/
abbrev AbstractSharp : Prop := (by
  classical
  exact
    ∀ (E : ℕ → Finset ℕ), (∀ X, E X ⊆ Finset.Icc X (2 * X)) →
      (∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((E X).card : ℝ) ^ 4 ≤
          C * Real.sqrt X * (Real.log (2 * X)) ^ B * (Finset.addEnergy (E X) (E X) : ℝ)) →
      (∃ (C : ℝ) (B : ℕ), 0 < C ∧ ∀ (X n₀ d H : ℕ), 3 ≤ X → 0 < d →
        (((Finset.range H).filter (fun j => n₀ + d * j ∈ E X)).card : ℝ) ≤
          C * (H : ℝ) ^ (2 / 3 : ℝ) * (Real.log (2 * X)) ^ B) →
      ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
        ((E X).card : ℝ) ≤ C * Real.sqrt X * Real.exp (-(Real.log X) ^ η))

theorem apply_sharp (sharp : AbstractSharp) {E : ℕ → Finset ℕ} (hs : ∀ X, E X ⊆ Icc X (2*X))
    {C : ℝ} {B : ℕ} (hc : 1 ≤ C) (h : ∀ X, 3 ≤ X → Local (E X) X C B) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 3 ≤ X →
      ((E X).card : ℝ) ≤ K * Real.sqrt X * Real.exp (-(Real.log X) ^ (1/8:ℝ)) := by
  have hf := flow hs hc h
  have hp : 0 < (20000 : ℝ)^4 * C := by have := zero_lt_one.trans_le hc; positivity
  refine sharp E hs ⟨_,B,mul_pos (by norm_num : (0:ℝ) < 2) hp,?_⟩
    ⟨_,B,hp,?_⟩ (1/8) (by norm_num) (by norm_num)
  · intro X hx
    exact bound_full hx hp (hs X) (hf X hx)
  · intro X n₀ d H hx hd
    exact bound_ap hx hp (hf X hx) n₀ d H hd

theorem small_of_real {X : ℕ} {S : Finset ℕ} (h : 2 * (S.card:ℝ) ≤ Real.sqrt X) :
    small X S := by
  have hv := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hv
  norm_num at hv
  unfold small
  exact_mod_cast hv

theorem small_of_sharp (sharp : AbstractSharp) {E : ℕ → Finset ℕ} (hs : ∀ X, E X ⊆ Icc X (2*X))
    {C : ℝ} {B : ℕ} (hc : 1 ≤ C) (h : ∀ᶠ X in atTop, Local (E X) X C B) :
    ∀ᶠ X in atTop, small X (E X) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let T := fun X => if N ≤ X then E X else ∅
  have ht : ∀ X, T X ⊆ Icc X (2*X) := by
    intro X
    dsimp [T]
    split
    · exact hs X
    · exact empty_subset _
  have hl : ∀ X, 3 ≤ X → Local (T X) X C B := by
    intro X _
    dsimp [T]
    split
    · rename_i he
      exact hN X he
    · exact local_empty X C B
  obtain ⟨K,hk,hg⟩ := apply_sharp sharp ht hc hl
  have htend : Tendsto (fun X : ℕ => Real.exp (-(Real.log X) ^ (1/8:ℝ))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 3,
    htend.eventually (gt_mem_nhds (by positivity : 0 < 1/(2*K)))] with X hX hx hlittle
  have hd := hg X hx
  dsimp [T] at hd
  rw [if_pos hX] at hd
  apply small_of_real
  have he := (lt_div_iff₀ (by positivity : 0 < 2*K)).mp hlittle
  calc
    _ ≤ 2 * (K * Real.sqrt X * Real.exp (-(Real.log X) ^ (1/8:ℝ))) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    _ = (Real.exp (-(Real.log X) ^ (1/8:ℝ)) * (2*K)) * Real.sqrt X := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.sqrt_nonneg X) he.le

end BX
end
end

section
/- BXBridge. Only the results needed here are retained. -/
open Finset Filter
noncomputable section
namespace BX

theorem concrete : AbstractSharp := Conjectures.EmberEdisonNumberTheory.FrontierSubrootSharp

def bad (X : ℕ) : Finset ℕ :=
  (Icc X (2*X)).filter fun n => Even n ∧ R n < (n:ℝ)/8

theorem bad_mem {X n : ℕ} :
    n ∈ bad X ↔ n ∈ Icc X (2*X) ∧ Even n ∧ R n < (n:ℝ)/8 := mem_filter

theorem actual {C : ℝ} {B : ℕ} (hc : 1 ≤ C)
    (h : ∀ᶠ X in atTop, Local (bad X) X C B) : target := by
  have hw := small_of_sharp concrete (E:=bad) (fun X n hn => (bad_mem.mp hn).1) hc h
  obtain ⟨M,hM⟩ := eventually_atTop.1 hw
  refine ⟨M,?_⟩
  intro X hx
  have hh := hM X hx
  unfold small at hh
  change (bad X).card ^ 2 ≤ X
  omega

end BX
end
end

section
/- BXEdge. Only the results needed here are retained. -/
open Finset
noncomputable section
namespace BX
open scoped ArithmeticFunction

def lam (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m

theorem lam_pos (m : ℕ) : 0 ≤ lam m := by
  exact ArithmeticFunction.vonMangoldt_nonneg

theorem arg_lam_le (m : ℕ) : arg m * lam m ≤ U m := by
  by_cases hp : m.Prime ∧ 23 < m
  · have eqw : lam m = wt m := by
      rw [wt, if_pos hp, lam, ArithmeticFunction.vonMangoldt_apply_prime hp.1]
    rw [eqw]
    exact wt_le_U m
  · have g : arg m = 0 := by simp [arg,hp]
    simpa only [g,zero_mul] using wt_le_U m

end BX
end
end

section
/- BXBoost. Only the results needed here are retained. -/
noncomputable section
namespace BX.Fast
open Finset

def h (a : ℝ) : ℝ := (a^3-8*a^2+20*a-8)/11

theorem bounds {a : ℝ} (ha : 0 ≤ a) (hh : a ≤ 4) :
    -(8/11:ℝ) ≤ h a ∧ h a ≤ 8/11 := by
  unfold h
  constructor
  · linarith only [mul_nonneg ha (sq_nonneg (a-4)),ha]
  · linarith only [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (a-2))]

theorem pointwise {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 4) (hb : 0 ≤ b) (hb' : b ≤ 4) :
    h a + h b ≤ a*b := by
  let s := a+b
  have hs : 0 ≤ s := add_nonneg ha hb
  have ht : s ≤ 8 := by dsimp [s]; linarith
  have he : 11*(a*b-(h a + h b)) = (4-s)*(s-2)^2+(3*s-5)*(a*b) := by
    unfold h; dsimp [s]; ring
  have hp := mul_nonneg ha hb
  by_cases h1 : 3*s ≤ 5
  · have hq : 4*a*b ≤ s^2 := by dsimp [s]; nlinarith only [sq_nonneg (a-b)]
    have hu := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hq)
    have hv := mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg s)
    have hw := sq_nonneg (19*s-30)
    linarith only [he,hu,hv,hw]
  by_cases h2 : s ≤ 4
  · linarith only [he,mul_nonneg (sub_nonneg.mpr h2) (sq_nonneg (s-2)),
      mul_nonneg (show 0 ≤ 3*s-5 by linarith) hp]
  · have hc : 4*(s-4) ≤ a*b := by
      dsimp [s]
      linarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
    have hd : 0 ≤ 4*(3*s-5)-(s-2)^2 := by
      linarith only [mul_nonneg (show 0 ≤ s-4 by linarith) (sub_nonneg.mpr ht),h2]
    have hu := mul_nonneg (show 0 ≤ s-4 by linarith) hd
    have hv := mul_le_mul_of_nonneg_left hc (show 0 ≤ 3*s-5 by linarith)
    linarith only [he,hu,hv]

def gate (l r w m : ℕ) : ℝ :=
  if l ≤ m ∧ m ≤ r then
    if m < l+w then -(8/11:ℝ) else h (arg m)
  else 0

def edge (l r w m : ℕ) : ℝ := gate l r w m * lam m

theorem gate_abs (l r w m : ℕ) : |gate l r w m| ≤ 1 := by
  have hb := bounds (arg_bounds Hasse m).1 (arg_bounds Hasse m).2
  rw [gate]
  split
  · split <;> rw [abs_le] <;> constructor <;> linarith
  · norm_num

theorem edge_abs (l r w m : ℕ) : |edge l r w m| ≤ lam m := by
  rw [edge, abs_mul, abs_of_nonneg (lam_pos m)]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (gate_abs l r w m) (lam_pos m)

theorem edge_support {l r w m : ℕ} (hm : edge l r w m ≠ 0) : l ≤ m ∧ m ≤ r := by
  by_contra h
  exact hm (by simp [edge,gate,h])

theorem gate_pair {l r w x y : ℕ} (hn : l+r ≤ x+y) (hn' : x+y ≤ l+r+w) :
    gate l r w x + gate l r w y ≤ arg x * arg y := by
  have hx := arg_bounds Hasse x
  have hy := arg_bounds Hasse y
  have p := pointwise hx.1 hx.2 hy.1 hy.2
  obtain ⟨u0,u⟩ := bounds hx.1 hx.2
  obtain ⟨v0,v⟩ := bounds hy.1 hy.2
  have z := mul_nonneg hx.1 hy.1
  by_cases ax : l ≤ x ∧ x ≤ r
  · by_cases ay : l ≤ y ∧ y ≤ r
    · rw [gate,gate,ite_eq_left ax,ite_eq_left ay]
      split <;> split <;> linarith
    · have hcut : x < l+w := by omega
      rw [gate,gate,ite_eq_left ax,ite_eq_right ay,ite_eq_left hcut]
      linarith
  · by_cases ay : l ≤ y ∧ y ≤ r
    · have hcut : y < l+w := by omega
      rw [gate,gate,ite_eq_right ax,ite_eq_left ay,ite_eq_left hcut]
      linarith
    · rw [gate,gate,ite_eq_right ax,ite_eq_right ay,zero_add]
      exact z

theorem gated_lower {l r w n : ℕ} (hl : l+r ≤ n) (hu : n ≤ l+r+w) :
    2 * conv lam (edge l r w) n ≤ R n := by
  rw [two_mul]
  conv_lhs => rhs; rw [conv_symm]
  unfold R conv
  rw [← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have m_le : m ≤ n := by have := mem_Icc.mp hm; omega
  have hxy := gate_pair (l:=l) (r:=r) (w:=w) (x:=m) (y:=n-m) (by omega) (by omega)
  have hpos (k : ℕ) := mul_nonneg (arg_bounds Hasse k).1 (lam_pos k)
  refine le_trans ?_ (mul_le_mul (arg_lam_le m) (arg_lam_le (n-m))
    (hpos _) ((hpos _).trans (arg_lam_le m)))
  have hr := mul_le_mul_of_nonneg_right hxy (mul_nonneg (lam_pos m) (lam_pos (n-m)))
  unfold edge
  linarith only [hr]

end BX.Fast
end
end

section
/- BXFastRows. Only the results needed here are retained. -/
open Finset Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

structure Frame (X n₀ d H : ℕ) : Prop where
  hd : 0 < d
  hH : 0 < H
  short : 10000*(d*H) ≤ X
  hx : X ≤ n₀
  hy : n₀ ≤ 2*X

def lcut (X : ℕ) : ℕ := (13*X+99)/100
def weight (X n₀ d H : ℕ) := edge (lcut X) (n₀-lcut X) (d*H)
def starts (X d H : ℕ) := Icc (X/8) (3*X-d*(4*H))
def block (X d H : ℕ) := starts X d H ×ˢ range d
def row (d : ℕ) (F : ℕ → ℝ) (i : ℕ × ℕ) (t : ℕ) : ℂ :=
  (F (point i.1 d i.2 t) : ℂ)
def takePos (n₀ d H : ℕ) (i : ℕ × ℕ) (t : ℕ) : ℕ :=
  n₀ + d*t - (i.1+1+i.2+d*(4*H-1))
def back (X n₀ d H : ℕ) (i : ℕ × ℕ) (t : ℕ) : ℂ :=
  (weight X n₀ d H (takePos n₀ d H i t) : ℂ)

variable {X n₀ d H j b t : ℕ}

lemma Frame.large (c : Frame X n₀ d H) : 10000 ≤ X := by
  have hh := Nat.mul_pos c.hd c.hH
  have := c.short
  omega

theorem Frame.low (c : Frame X n₀ d H) (hj : j < H)
    (hbad : n₀+d*j ∈ bad X) :
    conv lam (weight X n₀ d H) (n₀+d*j) < (↑(n₀+d*j:ℕ):ℝ)/16 := by
  have hle : lcut X ≤ n₀ := by have := c.hx; have := c.large; unfold lcut; omega
  have hi := (bad_mem.mp hbad).2.2
  have hjd := Nat.mul_le_mul_left d hj.le
  have hw : 2 * conv lam (weight X n₀ d H) (n₀+d*j) ≤ R (n₀+d*j) :=
    gated_lower (l:=lcut X) (r:=n₀-lcut X) (w:=d*H) (by omega) (by omega)
  linarith

theorem support_row (c : Frame X n₀ d H)
    (hn : n₀+d*j ≤ 2*X) (hb : b < d) (ht : t < 4*H)
    {k : ℕ} (hk : weight X n₀ d H (n₀+d*j-k) ≠ 0) :
    k ∈ Icc 1 (n₀+d*j-1) ∧ k ∈ (starts X d H).image (fun s => point s d b t) := by
  obtain ⟨h1,h2⟩ := edge_support hk
  unfold lcut at h1 h2
  have hx := c.hx
  have h0 := c.large
  have hs := c.short
  have h4 : d*(4*H) = 4*(d*H) := by ring
  have he := (point_lt_in_window (s:=0) hb ht).2
  unfold point at he
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_image.mpr ?_⟩
  refine ⟨k-(1+b+d*t),mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  unfold point
  omega

theorem slide (c : Frame X n₀ d H)
    (hn : n₀+d*j ≤ 2*X) (hb : b < d) (ht : t < 4*H) (F : ℕ → ℝ) :
    (∑ s ∈ starts X d H, F (point s d b t) *
        weight X n₀ d H (n₀+d*j-point s d b t)) =
    conv F (weight X n₀ d H) (n₀+d*j) := by
  let J := Icc 1 (n₀ + d*j-1)
  let e := fun s => point s d b t
  let I := (starts X d H).image e
  let f := fun k => F k * weight X n₀ d H (n₀ + d*j-k)
  have hi : Set.InjOn e (starts X d H : Set ℕ) := by
    intro x _ y _ hxy
    dsimp [e,point] at hxy
    omega
  have hz : ∀ k, f k ≠ 0 → k ∈ J ∧ k ∈ I := by
    intro k hk
    exact support_row c hn hb ht (right_ne_zero_of_mul hk)
  change (∑ s ∈ starts X d H, f (e s)) = ∑ k ∈ J, f k
  rw [← sum_image hi]
  calc
    (∑ k ∈ I, f k) = ∑ k ∈ I ∪ J, f k :=
      sum_subset subset_union_left fun k _ h => Classical.byContradiction fun hh => h (hz k hh).2
    _ = ∑ k ∈ J, f k :=
      (sum_subset subset_union_right fun k _ h => Classical.byContradiction fun hh => h (hz k hh).1).symm

theorem rewind (_c : Frame X n₀ d H) (s : ℕ)
    (ht : t < 4*H) :
    takePos n₀ d H (s,b) (4*H-1+j-t) = n₀+d*j-point s d b t := by
  unfold takePos point
  have hk : t ≤ 4*H-1+j := by omega
  rw [Nat.mul_sub, Nat.mul_add]
  have hm := Nat.mul_le_mul_left d hk
  rw [Nat.mul_add] at hm
  dsimp
  omega

theorem fold_exact (c : Frame X n₀ d H) (hj : j < H)
    (hn : n₀+d*j ≤ 2*X) (F : ℕ → ℝ) :
    (∑ i ∈ block X d H,
      Goldbach.Progression.convolution (row d F i) (back X n₀ d H i) (4*H) (4*H-1+j)) =
    (d:ℂ) * ((4*H-j:ℕ):ℂ) * (conv F (weight X n₀ d H) (n₀+d*j) : ℂ) := by
  have he : (range (4*H)).filter (fun t => t ≤ 4*H-1+j ∧ 4*H-1+j-t < 4*H) =
      Ico j (4*H) := by
    ext; simp only [mem_filter,mem_range,mem_Ico]; omega
  rw [block,sum_product,sum_comm,mul_assoc]
  have inner (b : ℕ) (hb : b ∈ range d) :
      (∑ s ∈ starts X d H, Goldbach.Progression.convolution (row d F (s,b)) (back X n₀ d H (s,b))
      (4*H) (4*H-1+j)) =
      ((4*H-j:ℕ):ℂ) * (conv F (weight X n₀ d H) (n₀+d*j) : ℂ) := by
    unfold Goldbach.Progression.convolution
    simp_rw [he]
    rw [sum_comm]
    calc
      _ = ∑ _t ∈ Ico j (4*H), (conv F (weight X n₀ d H) (n₀+d*j) : ℂ) := by
        refine sum_congr rfl fun t ht => ?_
        have ht' := (mem_Ico.mp ht).2
        rw [← slide c hn (mem_range.mp hb) ht' F, Complex.ofReal_sum]
        refine sum_congr rfl fun s _ => ?_
        rw [row,back,rewind c s ht', Complex.ofReal_mul]
      _ = _ := by rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  exact (sum_congr rfl inner).trans (by rw [sum_const,nsmul_eq_mul,card_range])

end BX.Fast
end
end

section
/- BXFastData. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H : ℕ}

theorem Frame.basic (c : Frame X n₀ d H) : 3 ≤ X ∧ d*(4*H) ≤ X := by
  have := c.large
  have he : d * (4*H) = 4*(d*H) := by ring
  have hs := c.short
  omega

theorem lam_small (hX : 3 ≤ X) {k : ℕ} (hk : k ≤ 4*X) :
    lam k ≤ 2 * Real.log (2*(X:ℝ)) := by
  by_cases hz : k = 0
  · replace hz : lam k ≤ 0 := by simpa only [lam,hz, Nat.cast_zero, Real.log_zero] using (ArithmeticFunction.vonMangoldt_le_log (n:=k))
    exact hz.trans (by linarith [Short.log_scale_ge_one hX])
  exact (ArithmeticFunction.vonMangoldt_le_log (n:=k)).trans
    ((Real.log_le_log (Nat.cast_pos.mpr (show 0<k by omega)) (by exact_mod_cast hk)).trans
      (Energy.log_four_mul_le X hX))

theorem pointwise_square (c : Frame X n₀ d H) (i : ℕ × ℕ) (hi : i ∈ block X d H)
    (t : ℕ) (ht : t ∈ range (4*H)) :
    ‖row d lam i t‖ ^ 2 ≤ 4 * Real.log (2 * (X:ℝ))^2 ∧
      ‖back X n₀ d H i t‖^2 ≤ 4 * Real.log (2 * (X:ℝ))^2 := by
  obtain ⟨hs,hb⟩ := mem_product.mp hi
  have hu := (mem_Icc.mp hs).2
  have hd := point_lt_in_window (s:=i.1) (mem_range.mp hb) (mem_range.mp ht)
  have hx := c.hy
  have hk := c.basic.2
  have hh := Nat.mul_le_mul_left d (mem_range.mp ht).le
  have hl : takePos n₀ d H i t ≤ 4*X := by unfold takePos; omega
  have hw : point i.1 d i.2 t ≤ 4*X := by omega
  simp only [row,back,Complex.norm_real,Real.norm_eq_abs]
  constructor
  · rw [abs_of_nonneg (lam_pos _)]
    exact (pow_le_pow_left₀ (lam_pos _) (lam_small c.basic.1 hw) 2).trans_eq (by ring)
  · have ha := (edge_abs (lcut X) (n₀-lcut X) (d*H) _).trans (lam_small c.basic.1 hl)
    exact (pow_le_pow_left₀ (abs_nonneg _) ha 2).trans_eq (by ring)

def model_square (X d H : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ i ∈ block X d H, (∑ t ∈ range (4*H), ‖row d M i t‖^2) ≤
    6048 * (H:ℝ) * Real.log (2*(X:ℝ))^3

theorem mass_one (c : Frame X n₀ d H) (M : ℕ → ℝ) (hm : model_square X d H M)
    (i : ℕ × ℕ) (hi : i ∈ block X d H) :
    (∑ t ∈ range (4*H), (‖row d lam i t‖^2 + ‖back X n₀ d H i t‖^2 +
      ‖row d M i t‖^2 + ‖back X n₀ d H i t‖^2)) ≤
      6096 * (H:ℝ) * Real.log (2*(X:ℝ))^3 := by
  let L := Real.log (2*(X:ℝ))
  have hL : 1 ≤ L := Short.log_scale_ge_one c.basic.1
  have hl : L^2 ≤ L^3 := pow_le_pow_right₀ hL (by decide)
  calc
    _ ≤ ∑ t ∈ range (4*H), (12*L^3 + ‖row d M i t‖^2) := by
      refine sum_le_sum fun t ht => ?_
      obtain ⟨ha,hb⟩ := pointwise_square c i hi t ht
      dsimp [L] at *
      linarith only [ha,hb,hl]
    _ = ((4*H:ℕ):ℝ) * (12*L^3) + ∑ t ∈ range (4*H), ‖row d M i t‖^2 := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
    _ ≤ _ := by
      push_cast
      dsimp [L]
      linarith only [hm i hi]

theorem mass_all (c : Frame X n₀ d H) (M : ℕ → ℝ) (hm : model_square X d H M) :
    (∑ i ∈ block X d H, ∑ t ∈ range (4*H), (‖row d lam i t‖^2 + ‖back X n₀ d H i t‖^2 +
      ‖row d M i t‖^2 + ‖back X n₀ d H i t‖^2)) ≤
      24384 * (X:ℝ) * d * H * Real.log (2*(X:ℝ))^3 := by
  have hub : ((block X d H).card:ℝ) ≤ 4 * (X:ℝ) * d := by
    rw [block,card_product,card_range,starts,Nat.card_Icc]
    have := c.large
    exact_mod_cast Nat.mul_le_mul_right d (show 3*X-d*(4*H)+1-X/8 ≤ 4*X by omega)
  have hl := Short.log_scale_ge_one c.basic.1
  refine (sum_le_sum (s:=block X d H) (mass_one c M hm)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hub (by
    have : 0 ≤ Real.log (2*(X:ℝ)) := by linarith
    positivity)).trans_eq (by ring)

end BX.Fast
end

open Finset
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H j : ℕ}
def modelFloor (X n₀ d H : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, j < H → n₀+d*j ≤ 2*X → Even (n₀+d*j) →
    (↑(n₀+d*j:ℕ):ℝ)/16 + (X:ℝ)/4000 ≤ conv M (weight X n₀ d H) (n₀+d*j)

def deg (H j : ℕ) := 4*H-1+j
def cf (X n₀ d H : ℕ) (F : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ block X d H, Goldbach.Progression.convolution (row d F i) (back X n₀ d H i) (4*H) k

theorem degree_map (H : ℕ) (A : Finset ℕ) :
    addEnergy (A.image (deg H)) (A.image (deg H)) = addEnergy A A := by
  refine Short.addEnergy_image_eq A (deg H) ?_ ?_
  · intro x _ y _ he
    unfold deg at he
    omega
  · intro a b c d _ _ _ _
    unfold deg
    omega

theorem degree_le {A : Finset ℕ} (ha : A ⊆ Short.hits (bad X) n₀ d H) :
    A.image (deg H) ⊆ range (2*(4*H)) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := mem_range.mp (mem_filter.mp (ha hj)).1
  rw [mem_range,deg]
  omega

end BX.Fast
end
end

section
/- BXMagnitude. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

def level (X : ℕ) : ℝ := 1 + Real.log X

lemma level_one (X : ℕ) : 1 ≤ level X := by
  exact le_add_of_nonneg_right (Real.log_natCast_nonneg X)

lemma level_pos (X : ℕ) : 0 < level X := zero_lt_one.trans_le (level_one X)

lemma level_mono {X Y : ℕ} (hx : 0 < X) (hy : X ≤ Y) : level X ≤ level Y := by
  exact add_le_add_right (Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr hy)) _

lemma row_le {X q : ℕ} (hq : 0 < q) (hx : q ≤ X) :
    rowScale q ≤ 3 * level X :=
  (rowScale_le q hq).trans (mul_le_mul_of_nonneg_left (level_mono hq hx) (by norm_num))

lemma inv_le {X q : ℕ} (hq : 0 < q) (hx : q ≤ X) :
    ((q.totient:ℝ))⁻¹ ≤ 3 * level X * (q:ℝ)⁻¹ := by
  have hu : ((q.totient:ℝ))⁻¹ = rowScale q * (q:ℝ)⁻¹ := by
    unfold rowScale
    rw [div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]
  rw [hu]
  exact mul_le_mul_of_nonneg_right (row_le hq hx) (by positivity)

lemma inv_model {R d X : ℕ} (hx : 0 < X) (hR : R ≤ X) :
    (∑ u ∈ modelDivisors R d, (u:ℝ)⁻¹) ≤ level X := by
  have hD : modelDivisors R d ⊆ (Icc 1 X).filter (fun q => 1 ∣ q) := by
    intro q hq
    obtain ⟨h1,h2,_⟩ := mem_modelDivisors.mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h1,h2.trans hR⟩,one_dvd q⟩
  refine (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => by positivity)).trans ?_
  simpa [level] using ModelCount.sum_inv_multiples_le X 1 (by decide) hx

lemma Frame.long_le {X n₀ d H : ℕ} (c : Frame X n₀ d H) :
    d*H ≤ X ∧ d ≤ X ∧ H ≤ X ∧ Nat.nthRoot 4 H ≤ H := by
  have h1 := Nat.le_mul_of_pos_right d c.hH
  have h2 := Nat.le_mul_of_pos_left H c.hd
  have h3 := c.short
  have h4 : (Nat.nthRoot 4 H)^4 ≤ H := Nat.pow_nthRoot_le (Or.inl (by decide))
  have h5 := Nat.le_self_pow (by decide : 4 ≠ 0) (Nat.nthRoot 4 H)
  omega

lemma weight_log {X n₀ d H k : ℕ} (c : Frame X n₀ d H) (hk : k ≤ 2*X) :
    |weight X n₀ d H k| ≤ 2 * level X := by
  refine (edge_abs _ _ _ _).trans ((lam_small (X:=X) (by have := c.large; omega)
    (by omega : k ≤ 4*X)).trans ?_)
  have hx : (X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := c.large; omega)
  rw [level,Real.log_mul (by norm_num) hx]
  linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]

end BX.Fast
end
end

section
/- BXGramCS. Only the results needed here are retained. -/
open Finset
open scoped Classical
noncomputable section
namespace BX.Fast.Gram

variable {X J : ℕ} {A : Finset ℕ} {f : ℕ → ℕ → ℝ}

lemma gram_sum (A : Finset ℕ) (J : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ t ∈ range J, (∑ j ∈ A, f j t)^2 =
      ∑ i ∈ A, ∑ j ∈ A, ∑ t ∈ range J, f i t * f j t := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma gram_many (hz : level X ^ 9 ≤ (A.card:ℝ))
    (hdiag : ∀ i ∈ A, ∑ t ∈ range J, f i t * f i t ≤ 9 * X * level X)
    (hpair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      level X ^ 8 * (∑ t ∈ range J, f i t * f j t) ≤ 3 * X) :
    level X ^ 8 * (∑ t ∈ range J, (∑ j ∈ A, f j t)^2) ≤
      12 * X * (A.card:ℝ)^2 := by
  have hl := level_pos X
  rw [gram_sum, mul_sum]
  have row (i : ℕ) (hi : i ∈ A) :
      level X ^ 8 * (∑ j ∈ A, ∑ t ∈ range J, f i t * f j t) ≤
        12 * X * (A.card:ℝ) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ j ∈ A, ((3:ℝ)*X + if j = i then 9 * X * level X ^ 9 else 0) := by
        refine sum_le_sum fun j hj => ?_
        by_cases e : j = i
        · rw [if_pos e,e]
          have h := mul_le_mul_of_nonneg_left (hdiag i hi) (pow_nonneg hl.le 8)
          linarith only [h,Nat.cast_nonneg (α:=ℝ) X]
        · rw [if_neg e,add_zero]
          exact hpair i hi j hj (Ne.symm e)
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        simp only [sum_ite_eq',hi,if_true]
        linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) X)]
  refine (sum_le_sum row).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

theorem gram_dual (hL : 1000 ≤ level X) (hj : J ≤ 2 * X)
    (hz : level X ^ 9 ≤ (A.card:ℝ))
    (hdiag : ∀ i ∈ A, ∑ t ∈ range J, f i t * f i t ≤ 9 * X * level X)
    (hpair : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      level X ^ 8 * (∑ t ∈ range J, f i t * f j t) ≤ 3 * X)
    (b : ℕ → ℝ) (hb : ∀ t ∈ range J, |b t| ≤ 6 * level X^2) :
    |∑ j ∈ A, ∑ t ∈ range J, b t * f j t| ≤ (A.card:ℝ) * X / 8000 := by
  have hl := level_pos X
  have hJ : (J:ℝ) ≤ 2 * X := by exact_mod_cast hj
  have bb : (∑ t ∈ range J, b t ^ 2) ≤ 72 * X * level X^4 := by
    have hp (t : ℕ) (ht : t ∈ range J) : b t ^ 2 ≤ (6 * level X ^ 2)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb t ht) 2
    refine (sum_le_sum hp).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hJ (sq_nonneg _)).trans_eq (by ring)
  rw [sum_comm]
  simp_rw [← mul_sum]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (range J) b (fun t => ∑ j ∈ A, f j t)
  refine cs.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < level X ^ 8 by positivity)
  rw [mul_left_comm]
  refine (mul_le_mul bb (gram_many hz hdiag hpair) (by positivity) (by positivity)).trans ?_
  have hh : (864:ℝ)*8000^2 ≤ level X ^ 4 :=
    le_trans (by norm_num : (864:ℝ)*8000^2 ≤ (1000:ℝ)^4)
      (pow_le_pow_left₀ (by norm_num) hL 4)
  have hh' := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ (X:ℝ)^2 * (A.card:ℝ)^2 * level X^4 by positivity)
  linarith only [hh']

end BX.Fast.Gram
end
end

section
/- BXGramPair. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Sources Goldbach.ProgressionAuxSingular and Goldbach.ProgressionAuxModelCount (v0.2.0),
as adapted for Goldbach Proofs in Conjectures.EmberEdisonNumberTheory.FrontierProgressionEnergy.
Here progression_singular_eq is extended to arbitrary weights on one divisor set,
and model_row_pair_approx is adapted to the difference of two cutoffs with unit step.
-/

open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast.Gram

def tail (R Y d x : ℕ) : ℝ := progressionModel R d x - progressionModel Y d x

private def wt (R Y d l : ℕ) : ℝ := progressionWeight R d l - progressionWeight Y d l

private lemma incl {R Y : ℕ} (hy : Y ≤ R) (d : ℕ) :
    modelDivisors Y d ⊆ modelDivisors R d := by
  intro l hl
  obtain ⟨hp, hb, hc⟩ := mem_modelDivisors.mp hl
  exact mem_modelDivisors.mpr ⟨hp, hb.trans hy, hc⟩

private lemma weight_zero {Y d l : ℕ} (h : l ∉ modelDivisors Y d) :
    progressionWeight Y d l = 0 := by
  have he : (modelDivisors Y d).filter (fun r => l ∣ r) = ∅ := by
    refine filter_eq_empty_iff.mpr ?_
    intro r hr hl
    obtain ⟨hp, hb, hc⟩ := mem_modelDivisors.mp hr
    exact h (mem_modelDivisors.mpr ⟨Nat.pos_of_dvd_of_pos hl hp,
      (Nat.le_of_dvd hp hl).trans hb, hc.coprime_dvd_left hl⟩)
  simp only [progressionWeight, he, sum_empty, mul_zero]

private lemma expand {R Y : ℕ} (hy : Y ≤ R) (d x : ℕ) :
    tail R Y d x = ∑ l ∈ (modelDivisors R d).filter (fun l => l ∣ x), wt R Y d l := by
  simp only [tail, progressionModel, wt, sum_sub_distrib]
  congr 1
  refine sum_subset (filter_subset_filter _ (incl hy d)) fun l hl h => weight_zero ?_
  exact fun hm => h (mem_filter.mpr ⟨hm, (mem_filter.mp hl).2⟩)

private lemma mass {R Y : ℕ} (hy : Y ≤ R) (d : ℕ) :
    (∑ l ∈ modelDivisors R d, |wt R Y d l|) ≤ weightMass R d + weightMass Y d := by
  have he : weightMass Y d = ∑ l ∈ modelDivisors R d, |progressionWeight Y d l| := by
    refine sum_subset (incl hy d) fun l _ h => ?_
    rw [weight_zero h, abs_zero]
  rw [he, weightMass, ← sum_add_distrib]
  exact sum_le_sum fun l _ => abs_sub _ _

private def coeff (R d : ℕ) (w : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ l ∈ (modelDivisors R d).filter (fun l => q ∣ l), w l / (l : ℝ)

private lemma key {R Y : ℕ} (hy : Y ≤ R) (d q : ℕ) (hq : 0 < q) :
    coeff R d (progressionWeight Y d) q =
      if q ∈ modelDivisors Y d then muR q / (q.totient : ℝ) else 0 := by
  rw [← progression_weight_key Y d q hq]
  symm
  refine sum_subset (filter_subset_filter _ (incl hy d)) fun l hl h => ?_
  have he : l ∉ modelDivisors Y d := fun hm => h (mem_filter.mpr ⟨hm, (mem_filter.mp hl).2⟩)
  rw [weight_zero he, zero_div]

private lemma diagonal (R d n : ℕ) (w : ℕ → ℝ) :
    (∑ l ∈ modelDivisors R d, ∑ m ∈ modelDivisors R d,
      w l * w m * ModelCount.gterm l m n) =
    ∑ q ∈ modelDivisors R d, coeff R d w q ^ 2 * ModelCount.ram q n := by
  let D := modelDivisors R d
  let b := fun q l => if q ∣ l then w l / (l : ℝ) else 0
  have hterm (l : ℕ) (hl : l ∈ D) (m : ℕ) (_hm : m ∈ D) :
      w l * w m * ModelCount.gterm l m n =
        ∑ q ∈ D, ModelCount.ram q n * (b q l * b q m) := by
    have hl0 := (mem_modelDivisors.mp hl).1
    have hg : 0 < l.gcd m := Nat.gcd_pos_of_pos_left m hl0
    have hset : (l.gcd m).divisors = D.filter (fun q => q ∣ l ∧ q ∣ m) := by
      ext q
      rw [mem_filter]
      simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, D, mem_modelDivisors]
      refine ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hl0,
        (Nat.le_of_dvd hl0 h.1.1).trans (mem_modelDivisors.mp hl).2.1,
        Nat.Coprime.coprime_dvd_left h.1.1 (mem_modelDivisors.mp hl).2.2⟩, h.1⟩,
        fun h => ⟨h.2, hg.ne'⟩⟩
    unfold ModelCount.gterm
    rw [← ModelCount.sum_ram_divisors n _ hg, hset, sum_filter, sum_div, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    by_cases hq₁ : q ∣ l <;> by_cases hq₂ : q ∣ m <;> simp [b, hq₁, hq₂] <;> ring
  change ∑ l ∈ D, ∑ m ∈ D, w l * w m * ModelCount.gterm l m n = _
  calc
    _ = ∑ l ∈ D, ∑ m ∈ D, ∑ q ∈ D, ModelCount.ram q n * (b q l * b q m) :=
      sum_congr rfl fun l hl => sum_congr rfl fun m hm => hterm l hl m hm
    _ = ∑ q ∈ D, ∑ l ∈ D, ∑ m ∈ D, ModelCount.ram q n * (b q l * b q m) := by
      simp_rw [sum_comm (s := D) (t := D)
        (f := fun m q => ModelCount.ram q n * (b q _ * b q m))]
      exact sum_comm
    _ = _ := by
      refine sum_congr rfl fun q _ => ?_
      have he : coeff R d w q = ∑ l ∈ D, b q l := sum_filter ..
      rw [he, pow_two, sum_mul_sum, mul_comm _ (ModelCount.ram q n), mul_sum]
      exact sum_congr rfl fun l _ => (mul_sum ..).symm

private lemma main_term {R Y : ℕ} (hy : Y ≤ R) (d n : ℕ) :
    (∑ l ∈ modelDivisors R d, ∑ m ∈ modelDivisors R d,
      wt R Y d l * wt R Y d m * ModelCount.gterm l m n) =
    progressionSingular R d n - progressionSingular Y d n := by
  rw [← progression_singular_eq R d n, ← progression_singular_eq Y d n,
    diagonal, diagonal, diagonal]
  have he : (∑ q ∈ modelDivisors Y d,
      coeff Y d (progressionWeight Y d) q ^ 2 * ModelCount.ram q n) =
      ∑ q ∈ modelDivisors R d, coeff Y d (progressionWeight Y d) q ^ 2 * ModelCount.ram q n := by
    refine sum_subset (incl hy d) fun q hq h => ?_
    rw [key le_rfl d q (mem_modelDivisors.mp hq).1, if_neg h]
    simp
  rw [he, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  have hd : coeff R d (wt R Y d) q =
      coeff R d (progressionWeight R d) q - coeff R d (progressionWeight Y d) q := by
    simp only [coeff, wt, sub_div, sum_sub_distrib]
  have hq0 := (mem_modelDivisors.mp hq).1
  rw [hd, key le_rfl d q hq0, key hy d q hq0, key le_rfl d q hq0, if_pos hq]
  split_ifs <;> ring

theorem pair {R Y : ℕ} (hy : Y ≤ R) (d c n J : ℕ) :
    |(∑ t ∈ Finset.range J, tail R Y d (c+t) * tail R Y d (c+t+n)) -
      (J:ℝ) * (progressionSingular R d n - progressionSingular Y d n)| ≤
      (weightMass R d + weightMass Y d)^2 := by
  let D := modelDivisors R d
  let x := fun t : ℕ => c + t
  let y := fun t : ℕ => c + t + n
  let N := fun l m : ℕ => (((range J).filter (fun t => l ∣ x t ∧ m ∣ y t)).card : ℝ)
  have hN (l : ℕ) (hl : l ∈ D) (m : ℕ) (hm : m ∈ D) :
      |N l m - (J : ℝ) * ModelCount.gterm l m n| ≤ 1 := by
    simpa only [N, x, y, one_mul, secondAt] using
      (pair_row_count .difference (d := 1) (c := c) (n := n) (J := J)
        (mem_modelDivisors.mp hl).1 (mem_modelDivisors.mp hm).1
        (by simp) (by simp) (by intro _ _ h; cases h))
  simp_rw [expand hy d]
  rw [ModelCount.pair_expand (range J) D x y (wt R Y d), ← main_term hy d n]
  refine (ModelCount.quad_error D (wt R Y d) N (fun l m => ModelCount.gterm l m n)
    J 1 hN).trans ?_
  rw [one_mul]
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) (mass hy d) 2

end BX.Fast.Gram
end
end

section
/- BXGramConv. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast.Gram

variable {X n₀ d H : ℕ}

/-- Reflect the common interval once, before varying j. -/
def common (X n₀ d H t : ℕ) : ℝ :=
  if t.Coprime d then weight X n₀ d H (n₀-t) * rowScale d else 0

lemma common_bound (c : Frame X n₀ d H) (t : ℕ) :
    |common X n₀ d H t| ≤ 6 * level X ^ 2 := by
  unfold common
  split
  · rw [abs_mul,abs_of_nonneg (rowScale_nonneg d)]
    exact (mul_le_mul (weight_log c ((Nat.sub_le _ _).trans c.hy))
      (row_le c.hd c.long_le.2.1) (rowScale_nonneg _) (by have := level_pos X; positivity)).trans_eq
        (by ring)
  · rw [abs_zero]
    positivity

lemma cutoff (c : Frame X n₀ d H) {k : ℕ} (hk : n₀ ≤ k) :
    weight X n₀ d H k = 0 := by
  by_contra hn
  have h := (edge_support hn).2
  have hx := c.hx
  have hd := c.large
  unfold lcut at h
  omega

theorem reflect (c : Frame X n₀ d H) (R j : ℕ) :
    conv (rowModel R d) (weight X n₀ d H) (n₀+d*j) =
      ∑ t ∈ range n₀, common X n₀ d H t * progressionModel R d (t+d*j) := by
  rw [conv_symm,conv]
  let g := fun k => weight X n₀ d H k * rowModel R d (n₀ + d*j - k)
  have hx := c.hx
  have hd := c.large
  have truncate (b : ℕ) (hb : n₀-1 ≤ b) :
      ∑ k ∈ Icc 1 (n₀-1), g k = ∑ k ∈ Icc 1 b, g k := by
    refine sum_subset (Icc_subset_Icc le_rfl hb) ?_
    intro k h1 h2
    simp only [mem_Icc] at h1 h2
    unfold g
    rw [cutoff c (by omega : n₀ ≤ k),zero_mul]
  refine (truncate (n₀+d*j-1) (by omega)).symm.trans ((truncate n₀ (by omega)).trans ?_)
  refine sum_bij' (fun k _ => n₀-k) (fun t _ => n₀-t) ?_ ?_ ?_ ?_ ?_
  · intro k h; simp only [mem_range,mem_Icc] at *; omega
  · intro k h; simp only [mem_range,mem_Icc] at *; omega
  · intro k h; exact Nat.sub_sub_self (mem_Icc.mp h).2
  · intro t h; exact Nat.sub_sub_self (mem_range.mp h).le
  · intro k hk
    have h := (mem_Icc.mp hk).2
    unfold g common rowModel
    rw [Nat.sub_sub_self h,show n₀+d*j-k = n₀-k+d*j by omega]
    simp only [Nat.coprime_add_mul_left_left]
    split <;> ring

lemma mass_bound (R d X : ℕ) (hR : R ≤ X) :
    weightMass R d ≤ 3 * (R:ℝ) * level X ^ 2 := by
  by_cases h : R = 0
  · simp [weightMass,modelDivisors,h]
  have hRp := Nat.pos_of_ne_zero h
  exact (weight_mass_le R d).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (level_pos R).le (level_mono hRp hR) 2) (by positivity))

end BX.Fast.Gram
end
end

section
/- BXVRam. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

lemma complement_filter (n : ℕ) {q : ℕ} (hs : Squarefree q) :
    q.divisors.filter (fun u => u.Coprime n) = (q/q.gcd n).divisors := by
  have hv := Nat.coprime_div_gcd_of_squarefree (n:=n) hs
  have hd := Nat.gcd_dvd_left q n
  have hde := Nat.mul_div_cancel' hd
  have hv0 : q / q.gcd n ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hde
    exact hs.ne_zero hde.symm
  ext u
  rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hu,_⟩,hc⟩
    refine ⟨(hc.coprime_dvd_right (Nat.gcd_dvd_right q n)).dvd_of_dvd_mul_left ?_,hv0⟩
    rw [hde]
    exact hu
  · rintro ⟨hu,_⟩
    exact ⟨⟨hu.trans (Nat.div_dvd_of_dvd hd),hs.ne_zero⟩,hv.coprime_dvd_left hu⟩

lemma dir_count (q n : ℕ) (hs : Squarefree q) :
    ∑ u ∈ q.divisors, muR u * ((u:ℝ)*rate n u) =
    muR (q / q.gcd n) / ((q / q.gcd n).totient:ℝ) := by
  have he : (∑ u ∈ q.divisors, muR u * ((u:ℝ)*rate n u)) =
      ∑ u ∈ q.divisors.filter (fun u => u.Coprime n), muR u * ((u:ℝ)*rate n u) := by
    symm
    refine sum_subset (filter_subset _ _) fun u hu h => ?_
    have hn : ¬ u.Coprime n := fun hc => h (mem_filter.mpr ⟨hu,hc⟩)
    rw [rate,ite_eq_right hn,mul_zero,mul_zero]
  rw [he,complement_filter n hs]
  have hsq := hs.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q n))
  rw [← product_k n hsq (Nat.coprime_div_gcd_of_squarefree hs)]
  exact ((k_mult n).prodPrimeFactors_one_sub (kA n) hsq.ne_zero).symm

lemma mu_pair {q u : ℕ} (hs : Squarefree q) (hu : u ∣ q) :
    muR q * muR (q/u) = muR u := by
  have hm := Nat.mul_div_cancel' hu
  have hc : Squarefree (u*(q/u)) := by rwa [hm]
  have hv := mu_sq (hs.squarefree_of_dvd (Nat.div_dvd_of_dvd hu))
  have he := mu_mul (Nat.coprime_of_squarefree_mul hc)
  rw [hm] at he
  rw [he,mul_assoc,← sq,hv,mul_one]

theorem divisor_main (n q : ℕ) :
    (∑ u ∈ q.divisors, (u:ℝ) * (muR q / q.totient * muR (q/u)) * rate n u) =
      (muR q / (q.totient:ℝ))^2 * ModelCount.ram q n := by
  by_cases hs : Squarefree q
  · have hg := Nat.gcd_dvd_left q n
    have hh := Nat.mul_div_cancel' hg
    have hc : Squarefree (q.gcd n * (q/q.gcd n)) := by rwa [hh]
    have ht := ModelCount.term_mul (q.gcd n) (q/q.gcd n) n hc (by rw [hh])
    rw [hh] at ht
    calc
      _ = (∑ u ∈ q.divisors, muR u * ((u:ℝ)*rate n u)) / (q.totient:ℝ) := by
        rw [sum_div]
        refine sum_congr rfl fun u hu => ?_
        conv_rhs => rw [← mu_pair hs (Nat.dvd_of_mem_divisors hu)]
        ring
      _ = _ := by
        rw [dir_count q n hs]
        refine Eq.trans ?_ ht.symm
        have hφ := Nat.totient_mul (Nat.coprime_of_squarefree_mul hc)
        rw [hh] at hφ
        rw [hφ,Nat.cast_mul]
        unfold muR
        simp only [div_eq_mul_inv,mul_inv,pow_two]
        ring
  · have h0 : muR q = 0 := by simp [muR,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    simp [h0]

theorem weighted_main (R d n : ℕ) :
    (∑ u ∈ modelDivisors R d, progressionWeight R d u * rate n u) =
       progressionSingular R d n := by
  let D := modelDivisors R d
  let b (q u : ℕ) := (u:ℝ) * (muR q / q.totient * muR (q/u)) * rate n u
  have row (u : ℕ) : progressionWeight R d u * rate n u =
      ∑ q ∈ D, if u ∣ q then b q u else 0 := by
    rw [← sum_filter,progressionWeight,mul_sum,sum_mul]
  have row' (q : ℕ) (hq : q ∈ D) :
      D.filter (fun u => u ∣ q) = q.divisors := by
    obtain ⟨ha,hb,hc⟩ := mem_modelDivisors.mp hq
    ext u
    simp only [D,mem_filter,mem_modelDivisors,Nat.mem_divisors]
    exact ⟨fun he => ⟨he.2,by omega⟩,fun he => ⟨⟨Nat.pos_of_dvd_of_pos he.1 ha,
      (Nat.le_of_dvd ha he.1).trans hb,hc.coprime_dvd_left he.1⟩,he.1⟩⟩
  change (∑ u ∈ D, progressionWeight R d u * rate n u) = _
  simp_rw [row]
  rw [sum_comm]
  unfold progressionSingular
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter,row' q hq]
  exact divisor_main n q

end BX.Fast
end
end

section
/- BXLocalize. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

def onClass (f : ℕ → ℝ) (n m : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 (n-1), if m ∣ (n-k) then f k else 0

def delta (f : ℕ → ℝ) (K : ℝ) (n m : ℕ) : ℝ :=
  onClass f n m - K * rate n m

lemma filter_units {d : ℕ} (hd : 0 < d) (x : ℕ) :
    (∑ e ∈ d.divisors, if e ∣ x then muR e else 0) =
      if x.Coprime d then 1 else 0 := by
  have hn := Nat.gcd_pos_of_pos_right x hd
  have hs : d.divisors.filter (fun e => e ∣ x) = (x.gcd d).divisors := by
    ext e
    simp only [mem_filter,Nat.mem_divisors,Nat.dvd_gcd_iff,hn.ne',hd.ne']
    exact ⟨fun h => ⟨⟨h.2,h.1.1⟩,hn.ne'⟩,fun h => ⟨⟨h.1.2,hd.ne'⟩,h.1.1⟩⟩
  rw [← sum_filter,hs]
  simpa only [Nat.coprime_iff_gcd_eq_one,muR] using ModelCount.sum_moebius_divisors_real (x.gcd d)

lemma compatible {e u d R : ℕ} (he : e ∈ d.divisors) (hu : u ∈ modelDivisors R d) :
    e.Coprime u :=
  (mem_modelDivisors.mp hu).2.2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors he)

theorem row_divisors {d : ℕ} (hd : 0 < d) (R x : ℕ) (z : ℝ) :
    z * rowModel R d x = rowScale d * ∑ e ∈ d.divisors, ∑ u ∈ modelDivisors R d,
      muR e * progressionWeight R d u * (if e*u ∣ x then z else 0) := by
  let a (e : ℕ) := if e ∣ x then muR e else 0
  let b (u : ℕ) := if u ∣ x then progressionWeight R d u else 0
  calc
    _ = rowScale d * ((∑ e ∈ d.divisors, a e) * (∑ u ∈ modelDivisors R d, b u) * z) := by
      dsimp only [a,b]
      rw [filter_units hd,← sum_filter,rowModel,progressionModel]
      split <;> ring
    _ = _ := by
      rw [sum_mul_sum,sum_mul]
      congr 1
      refine sum_congr rfl fun e he => ?_
      rw [sum_mul]
      refine sum_congr rfl fun u hu => ?_
      have h : e*u ∣ x ↔ e ∣ x ∧ u ∣ x := by
        exact ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
          fun h => (compatible he hu).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      dsimp only [a,b]
      simp only [h]
      split_ifs <;> simp_all only [and_self, true_and, false_and, and_false,
        and_true,zero_mul,mul_zero,not_true_eq_false]

theorem conv_divisors {d : ℕ} (hd : 0 < d) (R n : ℕ) (f : ℕ → ℝ) :
    conv (rowModel R d) f n =
      rowScale d * ∑ e ∈ d.divisors, ∑ u ∈ modelDivisors R d,
        muR e * progressionWeight R d u * onClass f n (e*u) := by
  rw [conv_symm,conv]
  simp_rw [row_divisors hd,← mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [onClass,mul_sum]

theorem main_exact {d : ℕ} (R n : ℕ) (K : ℝ) :
    K * (factor n d * progressionSingular R d n) =
      rowScale d * ∑ e ∈ d.divisors, ∑ u ∈ modelDivisors R d,
        muR e * progressionWeight R d u * (K * rate n (e*u)) := by
  rw [factor,← weighted_main,mul_assoc,← mul_assoc K,mul_comm K (rowScale d),
    mul_assoc, sum_mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun e he => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [rate_mul _ (compatible he hu)]
  ring

end BX.Fast
end
end

section
/- BXSmall. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H : ℕ}

def cutoff (X : ℕ) : ℝ := (X:ℝ)^(1/100:ℝ)
def moduli (X : ℕ) : Finset ℕ := Icc 1 ⌊(X:ℝ)^(13/50:ℝ)⌋₊
def front (d X : ℕ) : Finset ℕ := d.divisors.filter (fun e => (e:ℝ) ≤ cutoff X)
def rest (d X : ℕ) : Finset ℕ := d.divisors.filter (fun e => ¬(e:ℝ) ≤ cutoff X)

theorem root_le (c : Frame X n₀ d H) :
    ((Nat.nthRoot 4 H:ℕ):ℝ) ≤ (X:ℝ)^(1/4:ℝ) := by
  let R := Nat.nthRoot 4 H
  have h : (R:ℝ)^4 ≤ (X:ℝ) := by
    have hs : R^4 ≤ H := Nat.pow_nthRoot_le (Or.inl (by decide))
    exact_mod_cast hs.trans c.long_le.2.2.1
  calc
    (R:ℝ) = ((R:ℝ)^4)^(1/4:ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) h (by norm_num)

lemma front_modulus (c : Frame X n₀ d H) {e u : ℕ}
    (he : e ∈ front d X) (hu : u ∈ modelDivisors (Nat.nthRoot 4 H) d) :
    e*u ∈ moduli X := by
  obtain ⟨hd,hcut⟩ := mem_filter.mp he
  have he' := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) c.hd
  obtain ⟨hu',hR,_⟩ := mem_modelDivisors.mp hu
  refine mem_Icc.mpr ⟨Nat.mul_pos he' hu',Nat.le_floor ?_⟩
  rw [Nat.cast_mul,show (13/50:ℝ) = 1/100+1/4 by norm_num,Real.rpow_add
    (show 0 < (X:ℝ) by exact_mod_cast (lt_of_lt_of_le c.hH c.long_le.2.2.1))]
  exact mul_le_mul hcut ((Nat.cast_le.mpr hR).trans (root_le c)) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg e).trans hcut)

lemma front_dvd {e f u v R : ℕ} (he : e ∈ front d X) (hv : v ∈ modelDivisors R d)
    (h : e*u=f*v) : e ∣ f := by
  have hc := compatible (mem_filter.mp he).1 hv
  exact hc.dvd_of_dvd_mul_right (h ▸ dvd_mul_right e u : e ∣ f*v)

theorem front_le (c : Frame X n₀ d H) (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m) :
    (∑ e ∈ front d X, ∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d, E (e*u))
       ≤ ∑ m ∈ moduli X, E m := by
  let S := front d X ×ˢ modelDivisors (Nat.nthRoot 4 H) d
  let k (z : ℕ × ℕ) := z.1 * z.2
  have hsub : S.image k ⊆ moduli X := by
    intro m hm
    obtain ⟨⟨e,u⟩,hz,rfl⟩ := mem_image.mp hm
    exact front_modulus c (mem_product.mp hz).1 (mem_product.mp hz).2
  have hinj : Set.InjOn k (S : Set (ℕ × ℕ)) := by
    rintro ⟨e,u⟩ he ⟨f,v⟩ hf (h : e*u=f*v)
    obtain ⟨he,hu⟩ := mem_product.mp he
    obtain ⟨hf,hv⟩ := mem_product.mp hf
    have heq : e = f := Nat.dvd_antisymm (front_dvd he hv h) (front_dvd hf hu h.symm)
    have hep := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp he).1) c.hd
    change 0 < e at hep
    subst f
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hep h)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=E) hsub (fun m _ _ => hE m))
  rw [sum_image hinj]
  unfold S
  rw [sum_product]

end BX.Fast
end
end

section
/- BXSave. Only the results needed here are retained. -/
open Filter Goldbach
noncomputable section
namespace BX.Fast

theorem logs_small (C : ℝ) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, C * level X ^ k ≤ (X:ℝ) ^ a := by
  obtain ⟨X₀,h₃,h⟩ := ps_log_budget_of C a k ha
  filter_upwards [eventually_ge_atTop X₀] with X hX
  have hx : (0:ℝ) < X := Nat.cast_pos.mpr (by omega)
  have hl : level X ≤ L X := by
    unfold level L x
    exact add_le_add_right (Real.log_le_log hx (by linarith)) _
  refine le_trans ?_ (h X hX)
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (level_pos X).le hl k)
    (pow_nonneg (level_pos X).le _) (abs_nonneg _)

theorem card_sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ {X d : ℕ}, 0 < d → d ≤ X →
      (d.divisors.card:ℝ) ≤ C * (X:ℝ)^(1/200:ℝ) := by
  obtain ⟨A,hA,h⟩ := card_divisors_pow_le 200
  refine ⟨A^(1/200:ℝ),by positivity,?_⟩
  intro X d hd hdX
  calc
    _ = ((d.divisors.card:ℝ)^200)^(1/200:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ (A * (X:ℝ))^(1/200:ℝ) := by
      exact Real.rpow_le_rpow (by positivity) ((h d hd.ne').trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdX) hA.le)) (by norm_num)
    _ = _ := Real.mul_rpow hA.le (Nat.cast_nonneg _)

theorem rest_small :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ X →
      31500 * level X ^ 5 * (d.divisors.card:ℝ) ≤ cutoff X := by
  obtain ⟨C,hC,hu⟩ := card_sharp
  filter_upwards [logs_small (31500*C) 5 (by norm_num : (0:ℝ) < 1/200),
    eventually_ge_atTop 1] with X h hx
  intro d hd hdX
  have hl := level_pos X
  calc
    _ ≤ 31500 * level X ^ 5 * (C*(X:ℝ)^(1/200:ℝ)) :=
      mul_le_mul_of_nonneg_left (hu hd hdX) (by positivity)
    _ = ((31500*C) * level X ^ 5) * (X:ℝ)^(1/200:ℝ) := by ring
    _ ≤ (X:ℝ)^(1/200:ℝ)*(X:ℝ)^(1/200:ℝ) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr (show 0 < X from hx)),cutoff]
      norm_num

end BX.Fast
end
end

section
/- BXGramTail. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Upstream definitions and estimates used below:
Goldbach.ProgressionAuxSingular, Copyright 2026 the Goldbach Frontier authors.
Goldbach.ModelCount.ram, sum_inv_multiples_le, selbergG_le and Goldbach.card_divisors_pow_le
in Conjectures.Cuts.Taskd7633dd858178f9bdbc49612, Andrew D. Droll and contributors.
Copyright 2026 the authors of goldbach-frontier.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

open Finset Filter Goldbach Goldbach.Progression
open scoped Classical
noncomputable section

namespace BX.Fast.Gram

variable {X R Y d n q : ℕ}

/-- At zero either cutoff gives a nonnegative subsum of the Selberg mass. -/
theorem singular_diag_three (hR : R ≤ X) (hY : Y ≤ X) :
    |progressionSingular R d 0 - progressionSingular Y d 0| ≤ 3 * level X := by
  have hb (T : ℕ) (ht : T ≤ X) :
      0 ≤ progressionSingular T d 0 ∧ progressionSingular T d 0 ≤ 3 * level X := by
    constructor
    · unfold progressionSingular
      refine sum_nonneg fun q hq => ?_
      rw [ModelCount.ram_zero q (mem_modelDivisors.mp hq).1]
      positivity
    · rcases Nat.eq_zero_or_pos T with rfl|hp
      · have hL := level_pos X
        have hz : progressionSingular 0 d 0 = 0 := by
          simp [progressionSingular,modelDivisors]
        rw [hz]
        positivity
      · exact ((singular_zero_le T d).trans (ModelCount.selbergG_le T hp)).trans
          (mul_le_mul_of_nonneg_left (level_mono hp ht) (by norm_num))
  obtain ⟨hr₀,hr⟩ := hb R hR
  obtain ⟨hy₀,hy⟩ := hb Y hY
  exact abs_le.mpr ⟨by linarith only [hr₀,hy],by linarith only [hy₀,hr]⟩

theorem singular_diag (hR : R ≤ X) (hY : Y ≤ R) :
    |progressionSingular R d 0 - progressionSingular Y d 0| ≤ 4 * level X :=
  (singular_diag_three hR (hY.trans hR)).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (level_pos X).le)

end BX.Fast.Gram
end
end

section
/- BXGramScore. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Gram

variable {X n₀ d H r : ℕ}

lemma mass_error (c : Frame X n₀ d H) (hy : r ≤ Nat.nthRoot 4 H)
    (hx : 36 * level X ^ 12 ≤ (X:ℝ)^(1/2:ℝ)) :
    level X ^ 8 * (weightMass (Nat.nthRoot 4 H) d + weightMass r d)^2 ≤ X := by
  let R := Nat.nthRoot 4 H
  have hR : R ≤ X := c.long_le.2.2.2.trans c.long_le.2.2.1
  have hm := add_le_add (mass_bound R d X hR) (mass_bound r d X (hy.trans hR))
  have hb : weightMass R d + weightMass r d ≤ 6 * (R:ℝ) * level X^2 := by
    linarith only [hm,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy : (r:ℝ) ≤ R)
      (sq_nonneg (level X))]
  have hr : (R:ℝ)^2 ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    have h4 : R^4 ≤ H := Nat.pow_nthRoot_le (Or.inl (by decide))
    exact_mod_cast (show R^(2*2) ≤ X from h4.trans c.long_le.2.2.1)
  rw [← Real.sqrt_eq_rpow] at hx
  calc
    _ ≤ level X ^ 8 * (6 * (R:ℝ) * level X^2)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg (weightMass_nonneg R d) (weightMass_nonneg r d)) hb 2) (by positivity)
    _ = 36 * level X ^ 12 * (R:ℝ)^2 := by ring
    _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul hx hr (by positivity) (by positivity)
    _ = (X:ℝ) := Real.mul_self_sqrt (by positivity)

lemma levels_large : ∀ᶠ X : ℕ in atTop, 1000 ≤ level X := by
  filter_upwards [((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (999:ℝ)) : ∀ᶠ X : ℕ in atTop, 999 ≤ Real.log (X:ℝ))] with X h
  change 999 ≤ Real.log (X:ℝ) at h
  unfold level
  linarith

theorem score (c : Frame X n₀ d H) (hy : r ≤ Nat.nthRoot 4 H)
    (hL : 1000 ≤ level X) (hx : 36 * level X ^ 12 ≤ (X:ℝ)^(1/2:ℝ))
    (hs : ∀ n : ℕ, 0 < n → n ≤ 2*X →
      level X ^ 8 * |progressionSingular (Nat.nthRoot 4 H) d n -
        progressionSingular r d n| ≤ 1)
    (A : Finset ℕ) (ha : A ⊆ range H) (hz : level X ^ 9 ≤ (A.card:ℝ)) :
    |∑ j ∈ A, ∑ t ∈ range n₀, common X n₀ d H t *
       tail (Nat.nthRoot 4 H) r d (t+d*j)| ≤ (A.card:ℝ)*X/8000 := by
  let R := Nat.nthRoot 4 H
  let f := fun j t : ℕ => tail R r d (t+d*j)
  have hR : R ≤ X := c.long_le.2.2.2.trans c.long_le.2.2.1
  have hm := mass_error c hy hx
  have hJ : (n₀:ℝ) ≤ 2 * X := by exact_mod_cast c.hy
  have hl := level_pos X
  have h8 : 0 ≤ level X ^ 8 := by positivity
  have diag (i : ℕ) (_hi : i ∈ A) :
      ∑ t ∈ range n₀, f i t * f i t ≤ 9 * X * level X := by
    have hp := (abs_le.mp (pair hy d (d*i) 0 n₀)).2
    simp only [Nat.add_zero, Nat.add_comm (d*i)] at hp
    have hsing := (abs_le.mp (singular_diag hR hy (d:=d))).2
    have he : (weightMass R d + weightMass r d)^2 ≤ (X:ℝ)*level X :=
      (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (level_one X) (n:=8))).trans
        (hm.trans (le_mul_of_one_le_right (by positivity) (level_one X)))
    unfold f R
    unfold R at he hsing
    linarith only [hp,he,mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α:=ℝ) n₀),
      mul_le_mul_of_nonneg_right hJ hl.le]
  have cross (i j : ℕ) (hij : i < j) (hj : j ∈ A) :
      level X ^ 8 * (∑ t ∈ range n₀, f i t * f j t) ≤ 3 * X := by
    let n := d*j-d*i
    have hi := Nat.mul_lt_mul_of_pos_left hij c.hd
    have hn : 0 < n := Nat.sub_pos_of_lt hi
    have hnX : n ≤ 2 * X := by
      have h := (Nat.mul_le_mul_left d (mem_range.mp (ha hj)).le).trans c.long_le.1
      unfold n
      omega
    have hshift (t : ℕ) : d*i+t+n=t+d*j := by unfold n; omega
    have hp := (abs_le.mp (pair hy d (d*i) n n₀)).2
    simp_rw [hshift] at hp
    simp only [Nat.add_comm (d*i)] at hp
    have hsg := (mul_le_mul_of_nonneg_left (le_abs_self _) h8).trans (hs n hn hnX)
    unfold f R
    linarith only [mul_le_mul_of_nonneg_left hp h8,
      mul_le_mul_of_nonneg_left hsg (Nat.cast_nonneg (α:=ℝ) n₀),hm,hJ]
  refine gram_dual (f:=f) hL c.hy hz diag ?_ _ (fun t _ => common_bound c t)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact cross i j h hj
  · have hswap : (∑ t ∈ range n₀, f i t * f j t) =
        ∑ t ∈ range n₀, f j t * f i t := sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hswap]
    exact cross j i h hi

end BX.Fast.Gram
end
end

section
/- BXWindow. Only the results needed here are retained. -/
open Finset Goldbach SqrtBandGRH
open scoped Classical

noncomputable section
namespace BX

theorem tw_short {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s h : ℕ) :
    ((∑ n ∈ Ioc s (s+h), vM n * χ (n : ZMod q)) - (if χ = 1 then (h : ℂ) else 0)) =
       errTw χ ((s+h:ℕ) : ℝ) - errTw χ (((s+h:ℕ):ℝ) - (h : ℝ)) := by
  rw [← ms_vonMangoldt_aux1 χ (s+h) h (s+h) (by omega) le_rfl]
  have ht : Icc (s+h+1-h) (min (s+h) (s+h)) = Ioc s (s+h) := by
    ext m; rw [mem_Icc,mem_Ioc]; omega
  rw [ht,winErr,Nat.card_Ioc,Nat.add_sub_cancel_left]
  rfl

theorem early_windows :
    ∃ C : ℝ, 0 < C ∧ ∀ (X q h : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    3 ≤ X → q ≤ 4*X^2 → 1 ≤ h → h ≤ X →
    ∀ s : ℕ, s ≤ 3*X →
    ‖errTw χ ((s+h:ℕ) : ℝ) - errTw χ (((s+h:ℕ):ℝ) - (h : ℝ))‖^2 ≤
      C * X * Real.log (2 * (X:ℝ)) ^ 4 := by
  obtain ⟨K,hK,hk⟩ := GoldbachGRHCharacter.twistedMangoldtInterval SqrtBandGRH.grh
  refine ⟨4 * 5^4 * K^2,by positivity,?_⟩
  intro X q h _ χ hX hq hh hH s hs
  have hi := hk q χ (4*X) (s+1) (s+h) (by omega) (by omega) (by omega)
  have he : Icc (s+1) (s+h) = Ioc s (s+h) := by ext; rw [mem_Icc,mem_Ioc]; omega
  rw [he,Nat.card_Ioc,Nat.add_sub_cancel_left] at hi
  have hqR : (q : ℝ) ≤ 4 * (X:ℝ)^2 := by exact_mod_cast hq
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have h2 : 3 ≤ (X:ℝ) := by exact_mod_cast hX
  have hp : 1 ≤ 2*(q:ℝ)*((4*X:ℕ):ℝ) := by
    push_cast
    nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
  have hl : Real.log (2*(q:ℝ)*((4*X:ℕ):ℝ)) ≤ 5 * Real.log (2*(X:ℝ)) := by
    have hw : 2*(q:ℝ)*((4*X:ℕ):ℝ) ≤ (2*(X:ℝ))^5 := by
      push_cast
      calc
        _ ≤ 2 * (4*(X:ℝ)^2) * (4*(X:ℝ)) := by gcongr
        _ = 32 * (X:ℝ)^3 := by ring
        _ ≤ 32 * (X:ℝ)^5 := by gcongr; linarith; norm_num
        _ = _ := by ring
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith : 0 < 2*(q:ℝ)*((4*X:ℕ):ℝ)) hw
  rw [← tw_short]
  have hbound := hi.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_nonneg hp) hl 2) (by positivity))
  refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
  rw [mul_pow, mul_pow K,Real.sq_sqrt (by positivity : (0:ℝ) ≤ ((4*X:ℕ):ℝ))]
  push_cast
  exact le_of_eq (by ring)

theorem moving : Goldbach.MovingWindowBound := by
  obtain ⟨C,hC,hc⟩ := early_windows
  obtain ⟨K,hK,hk⟩ := SqrtBandGRH.ms_interior
  refine ⟨9*C+192*K,4,by positivity,?_⟩
  intro X q h _ χ hX hq hh hH
  let f (m : ℕ) := ‖errTw χ (m : ℝ) - errTw χ ((m:ℝ)-(h:ℝ))‖^2
  let D := Icc (X/8) (3*X)
  let L : ℝ := Real.log (2 * (X:ℝ))
  have hn : 4*X ≤ 4*X^2 := by nlinarith
  have hD : (D.image (· + h)) ⊆ Icc 0 (4*X) := by
    rintro m hm
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hm
    exact mem_Icc.mpr ⟨Nat.zero_le _, by have := (mem_Icc.mp hs).2; omega⟩
  have hc1 : (∑ m ∈ (D.image (· + h)).filter (fun m => m ≤ 8*h), f m) ≤
      9*C*X*h*L^4 := by
    let S := (D.image (· + h)).filter (fun m => m ≤ 8*h)
    have hs : S ⊆ Icc 0 (8*h) :=
      fun m hm => mem_Icc.mpr ⟨Nat.zero_le _, (mem_filter.mp hm).2⟩
    have hs' : (S.card:ℝ) ≤ 9 * (h:ℝ) := by
      have h0 := card_le_card hs
      rw [Nat.card_Icc] at h0
      exact_mod_cast (show S.card ≤ 9*h by omega)
    calc
      _ ≤ ∑ _m ∈ S, C * (X:ℝ) * L^4 := by
        apply sum_le_sum
        intro m hm
        obtain ⟨s,hs0,rfl⟩ := mem_image.mp (mem_filter.mp hm).1
        exact hc X q h χ hX hq hh hH s (mem_Icc.mp hs0).2
      _ = S.card * (C * (X:ℝ) * L^4) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ 9*(h:ℝ)*(C * X * L^4) := mul_le_mul_of_nonneg_right hs' (by positivity)
      _ = _ := by ring
  have hk1 : (∑ m ∈ (D.image (· + h)).filter (fun m => ¬ m ≤ 8*h), f m) ≤
      192*K*X*h*L^4 := by
    have hs : ((D.image (· + h)).filter (fun m => ¬ m ≤ 8*h)) ⊆ Ioc (8*h) (4*X) :=
      fun m hm => mem_Ioc.mpr ⟨lt_of_not_ge (mem_filter.mp hm).2,
        (mem_Icc.mp (hD (mem_filter.mp hm).1)).2⟩
    have hlog : Real.log ((4*X^2:ℕ):ℝ) = 2*L := by
      rw [show ((4*X^2:ℕ):ℝ)=(2*(X:ℝ))^2 by push_cast; ring,Real.log_pow]
      simp [L]
    refine (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => sq_nonneg _)).trans ?_
    refine (SqrtBandGRH.dyadic_sum_le f (fun m => sq_nonneg _)
      (K * h * (2*L)^4) (by positivity) (8*h) (4*X) (by omega) ?_).trans ?_
    · intro Y hY hY'
      have ht := hk (4*X^2) q χ h Y (by omega) hq hh hY (hY'.trans hn)
      rw [hlog] at ht
      exact ht.trans (le_of_eq (by ring))
    · push_cast
      exact le_of_eq (by ring)
  simp_rw [tw_short]
  change (∑ s ∈ D, f (s+h)) ≤ _
  rw [← sum_image (f:=f) (g:=fun s => s+h) (by intro x _ y _ he; exact Nat.add_right_cancel he)]
  have hfull := add_le_add hc1 hk1
  rw [sum_filter_add_sum_filter_not] at hfull
  change _ ≤ (9*C+192*K)*X*h*L^4
  exact hfull.trans (le_of_eq (by ring))

end BX
end
end

section
/- BXPower. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Arguments adapted in part from the Goldbach Frontier authors (2026).
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ProgressionSqrtAuxAssembly. The argument below uses
a common signed back row and an exact lower threshold for both coefficients.
-/

open Finset Goldbach Goldbach.Progression Goldbach.ProgressionSqrt Filter
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H : ℕ}

def Approx (C : ℝ) (B X d H : ℕ) (M : ℕ → ℝ) : Prop :=
  ∀ α : ℝ, (∑ i ∈ block X d H, ‖rowSum (row d lam i) (4*H) α -
      rowSum (row d M i) (4*H) α‖^2) ≤
    C * (X:ℝ) * d * H * ((Nat.nthRoot 4 H:ℕ):ℝ)^2 * Real.log (2*(X:ℝ)) ^ B

end BX.Fast
end
end

section
/- BXEndpoint. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Goldbach.ProgressionSqrt
open scoped Classical
noncomputable section
namespace BX.Fast

def model (d H : ℕ) := rowModel (Nat.nthRoot 4 H) d

theorem square_ready {X n₀ d H : ℕ} (c : Frame X n₀ d H) : model_square X d H (model d H) := by
  intro i _
  have hr : 1 ≤ Nat.nthRoot 4 H :=
    (Nat.le_nthRoot_iff (by decide : 4 ≠ 0)).mpr (by rw [one_pow]; exact Nat.succ_le_of_lt c.hH)
  have hu : (Nat.nthRoot 4 H)^4 ≤ H := Nat.pow_nthRoot_le (Or.inl (by decide))
  simpa only [row,model,point,← add_assoc,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    model_row_second_moment (i.1+1+i.2) c.basic.1 c.hd c.hH c.basic.2 hr hu

theorem approx_ready : ∃ C : ℝ, ∃ B : ℕ, 0 < C ∧
    ∀ {X n₀ d H}, Frame X n₀ d H → Approx C B X d H (model d H) := by
  obtain ⟨C,B,hC,h⟩ := row_approximation BX.moving model_rational_bound
  refine ⟨C,B,hC,?_⟩
  intro X n₀ d H s α
  exact h X d H (starts X d H) s.basic.1 s.hd s.hH s.basic.2 (Subset.refl _) α

end BX.Fast
end
end

section
/- BXGramGoal. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
Arguments adapted in part from the Goldbach Frontier authors (2026).
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ProgressionSqrtAuxAssembly. The argument below uses
a common signed back row and an averaged lower bound for one convolution.
-/

open Finset Goldbach Goldbach.Progression Goldbach.ProgressionSqrt Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Gram

variable {X n₀ d H : ℕ} {A : Finset ℕ} {M N : ℕ → ℝ}

def deltaRow (X n₀ d H : ℕ) (M N : ℕ → ℝ) (j : ℕ) : ℝ :=
  conv M (weight X n₀ d H) (n₀+d*j) - conv N (weight X n₀ d H) (n₀+d*j)

lemma line_gap (c : Frame X n₀ d H)
    (hf : modelFloor X n₀ d H N)
    {j : ℕ} (hj : j ∈ Short.hits (bad X) n₀ d H) :
    (d:ℝ)*H*((X:ℝ)/4000 + deltaRow X n₀ d H M N j) ≤
      ‖cf X n₀ d H lam (deg H j) - cf X n₀ d H M (deg H j)‖ := by
  obtain ⟨hj0,hbad⟩ := mem_filter.mp hj
  have hjh := mem_range.mp hj0
  obtain ⟨hx,he,_⟩ := bad_mem.mp hbad
  have hu := (mem_Icc.mp hx).2
  have hp := hf j hjh hu he
  have hq := c.low hjh hbad
  have hh : (H:ℝ) ≤ ((4*H-j:ℕ):ℝ) := by exact_mod_cast (show H ≤ 4*H-j by omega)
  by_cases hneg : (X:ℝ)/4000 + deltaRow X n₀ d H M N j ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg).trans (norm_nonneg _)
  rw [norm_sub_rev]
  refine le_trans ?_ (Complex.re_le_norm _)
  unfold cf deg
  rw [fold_exact c hjh hu,fold_exact c hjh hu]
  rw [show (d:ℂ) * ((4*H-j:ℕ):ℂ) * (conv M (weight X n₀ d H) (n₀+d*j) : ℂ) -
       (d:ℂ) * ((4*H-j:ℕ):ℂ) * (conv lam (weight X n₀ d H) (n₀+d*j) : ℂ) =
       (((d:ℝ) * ((4*H-j:ℕ):ℝ) * (conv M (weight X n₀ d H) (n₀+d*j) -
        conv lam (weight X n₀ d H) (n₀+d*j)) : ℝ):ℂ) by
          rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_natCast,
            Complex.ofReal_natCast,mul_sub],Complex.ofReal_re]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
    (le_of_not_ge hneg) (by positivity)
  unfold deltaRow
  linarith only [hp,hq]

theorem sum_gap (c : Frame X n₀ d H) (hf : modelFloor X n₀ d H N)
    (ha : A ⊆ Short.hits (bad X) n₀ d H)
    (hs : |∑ j ∈ A, deltaRow X n₀ d H M N j| ≤ (A.card:ℝ)*X/8000) :
    (A.card:ℝ) * ((X:ℝ)*d*H/8000) ≤
      ∑ i ∈ A.image (deg H), ‖cf X n₀ d H lam i - cf X n₀ d H M i‖ := by
  have hi : Set.InjOn (deg H) (A : Set ℕ) := by
    intro i _ j _ h
    unfold deg at h
    omega
  rw [sum_image hi]
  refine le_trans ?_ (sum_le_sum (s:=A) (fun j hj => line_gap (M:=M) c hf (ha hj)))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hs).1 (by positivity : 0 ≤ (d:ℝ)*H)]

def expense (C : ℝ) : ℝ := (8000:ℝ)^4 * 8 * C * (24384:ℝ)^3

theorem from_average (s : Frame X n₀ d H) {C : ℝ} {B : ℕ} (hc : 0 < C)
    {M : ℕ → ℝ} (hm : model_square X d H M)
    (hp : Approx C B X d H M) {A : Finset ℕ} (ha : A ⊆ Short.hits (bad X) n₀ d H)
    (hg : (A.card:ℝ) * ((X:ℝ)*d*H/8000) ≤
      ∑ i ∈ A.image (deg H), ‖cf X n₀ d H lam i - cf X n₀ d H M i‖) :
    (A.card:ℝ)^4 ≤ expense C * Real.sqrt H * Real.log (2 * (X:ℝ)) ^ (B+9) *
      (addEnergy A A:ℝ) := by
  let L := Real.log (2*(X:ℝ))
  let r := Nat.nthRoot 4 H
  let W := C * (X:ℝ) * d * H * (r:ℝ)^2 * L^B
  have hl : 0 ≤ L := zero_le_one.trans (Short.log_scale_ge_one s.basic.1)
  have hw : 0 ≤ W := by unfold W; positivity
  have hk := folded_fourth_moment (block X d H) (row d lam) (back X n₀ d H)
    (row d M) (back X n₀ d H) (4*H) (A.image (deg H)) (degree_le ha)
    hw (fun α => by simpa only [sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
                    using hp α) (mass_all s M hm)
  rw [degree_map] at hk
  have ht := (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (A.card:ℝ) * (X*d*H/8000:ℝ)) hg 4).trans hk
  have hx := s.large
  have hd := s.hd
  have hh := s.hH
  have hp0 : 0 < X := by omega
  have hdiv : (A.card:ℝ)^4 ≤ expense C * (r:ℝ)^2 * L^(B+9) * (addEnergy A A:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < ((X:ℝ)*d*H/8000)^4 by positivity)
    unfold W at ht
    convert ht using 1
    · ring
    · unfold expense L
      rw [pow_add]
      ring
  have hr : (r:ℝ)^2 ≤ Real.sqrt H := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    have h0 : r^4 ≤ H := Nat.pow_nthRoot_le (Or.inl (by decide))
    exact_mod_cast h0
  have htr : 0 ≤ expense C := by unfold expense; positivity
  change _ ≤ expense C * Real.sqrt H * L^(B+9) * _
  exact hdiv.trans (by gcongr)

theorem cheap (c : Frame X n₀ d H) (B : ℕ)
    (hz : (A.card:ℝ) ≤ 16 * level X ^ 9) :
    (A.card:ℝ)^4 ≤ ((16*2^9:ℝ)^2) * Real.sqrt H *
      Real.log (2*(X:ℝ))^(B+18) * (addEnergy A A:ℝ) := by
  have he : (A.card:ℝ)^2 ≤ (addEnergy A A:ℝ) := by exact_mod_cast le_addEnergy_self (s:=A)
  have hs : 1 ≤ Real.sqrt (H:ℝ) := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr c.hH)
  have hl := Short.log_scale_ge_one c.basic.1
  have hlog : level X ≤ 2 * Real.log (2*(X:ℝ)) := by
    have hx : (0:ℝ) < X := Nat.cast_pos.mpr (by have := c.large; omega)
    have ha := Real.log_le_log hx (show (X:ℝ) ≤ 2 * X by linarith only [hx])
    unfold level
    linarith only [ha,hl]
  have hz' : (A.card:ℝ) ≤ 16 * (2*Real.log (2*(X:ℝ))) ^ 9 := by
    exact hz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (level_pos _).le hlog 9) (by norm_num))
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) hz' 2
  have hgood : 0 ≤ Real.log (2*(X:ℝ)) := zero_le_one.trans hl
  rw [show (A.card:ℝ)^4 = (A.card:ℝ)^2 * (A.card:ℝ)^2 by ring]
  refine mul_le_mul ?_ he (sq_nonneg _) (by positivity)
  calc
    _ ≤ _ := hp
    _ = (16*2^9:ℝ)^2 * 1 * Real.log (2*(X:ℝ))^18 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
       (pow_le_pow_right₀ hl (by omega)) (by positivity) (by positivity)

theorem average_finish (cut : ℕ → ℕ → ℕ)
    (hlo : ∀ᶠ X : ℕ in atTop, ∀ n₀ d H : ℕ, Frame X n₀ d H → 2 ≤ Nat.nthRoot 4 H →
      modelFloor X n₀ d H (rowModel (cut X H) d))
    (htail : ∀ᶠ X : ℕ in atTop, ∀ n₀ d H : ℕ, Frame X n₀ d H →
      ∀ A ⊆ Short.hits (bad X) n₀ d H, level X ^ 9 ≤ (A.card:ℝ) →
        |∑ j ∈ A, deltaRow X n₀ d H (model d H) (rowModel (cut X H) d) j| ≤
          (A.card:ℝ)*X/8000) : target := by
  obtain ⟨C,B,hc,hA⟩ := approx_ready
  have hpos : 0 < expense C := by unfold expense; positivity
  apply actual (C:=(16*2^9:ℝ)^2+expense C) (B:=B+18) (by linarith only [hpos])
  filter_upwards [hlo,htail] with X hx ht
  intro n₀ d H A hd hh hshort hx1 hx2 hsub
  let s : Frame X n₀ d H := ⟨hd,hh,hshort,hx1,hx2⟩
  have hl := Short.log_scale_ge_one s.basic.1
  have hl0 := zero_le_one.trans hl
  have hLV := level_pos X
  by_cases hz : (A.card:ℝ) ≤ 16 * level X ^ 9
  · exact (cheap s B hz).trans (by gcongr; linarith only [hpos])
  have hz' : level X ^ 9 ≤ (A.card:ℝ) :=
    (le_mul_of_one_le_left (by positivity : 0 ≤ level X ^ 9) (by norm_num : (1:ℝ) ≤ 16)).trans
      (le_of_not_ge hz)
  have hR : 2 ≤ Nat.nthRoot 4 H := by
    by_contra hr
    have hN : H < 2^4 := (Nat.nthRoot_lt_iff (by decide : 4 ≠ 0)).mp (lt_of_not_ge hr)
    have hsize : (A.card:ℝ) ≤ 16 := by
      have he : A ⊆ range H := fun _ h => (mem_filter.mp (hsub h)).1
      have hi := card_le_card he
      rw [card_range] at hi
      exact_mod_cast (show A.card ≤ 16 by omega)
    exact hz (hsize.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (level_one X))))
  have hgs := sum_gap s (hx n₀ d H s hR) hsub (ht n₀ d H s A hsub hz')
  have key := from_average s hc (square_ready s) (hA s) hsub hgs
  exact key.trans (by gcongr <;> first | linarith only [hpos,hl] | omega)

end BX.Fast.Gram
end
end

section
/- BXOrdinary. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

def ap (F : ℕ → ℝ) (i j m n : ℕ) :=
  ∑ k ∈ (Ioc i j).filter (fun k => k ≡ n [MOD m]), F k

def regular (K : ℝ) : Prop :=
  ∀ (X i j m n : ℕ), 3 ≤ X → i ≤ j → j ≤ 2*X → 1 ≤ m → m ≤ X →
    |ap lam i j m n - (↑(j-i:ℕ):ℝ) * rate n m| ≤ K * Real.sqrt X * level X ^ 2

lemma ordinary_exact (i j m n : ℕ) :
    |ap lam i j m n - (↑(j-i:ℕ):ℝ) * rate n m| =
      ‖classSum vM i j m n - ((j-i:ℕ):ℂ) * dens m n‖ := by
  have h : ((rate n m:ℝ):ℂ) = dens m n := by
    unfold rate Goldbach.dens
    by_cases h : m.Coprime n
    · rw [if_pos h,if_pos h.symm,one_div,Complex.ofReal_inv,Complex.ofReal_natCast]
    · rw [if_neg h,if_neg (mt Nat.Coprime.symm h),Complex.ofReal_zero]
  have h1 : ((ap lam i j m n:ℝ):ℂ) = classSum vM i j m n := by
    rw [ap,Complex.ofReal_sum]
    rfl
  rw [← h,← h1,← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]

theorem regular_exists : ∃ K : ℝ, 0 < K ∧ regular K := by
  obtain ⟨C,hC,h⟩ := ps_prime_class_of SqrtBandGRH.grh
  refine ⟨4*C,by positivity,?_⟩
  intro X i j m n hX h₁ h₂ hm hmX
  rw [ordinary_exact]
  refine (h X m n i j hX hm hmX h₁ h₂).trans ?_
  have hL : L X ≤ 2 * level X := by
    have hx : (X:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [L,x,level,Real.log_mul (by norm_num) hx]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_natCast_nonneg X]
  have hL₀ : 0 ≤ L X := by
    unfold L x
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ 2*X by exact_mod_cast (show 1 ≤ 2*X by omega))
    linarith
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL₀ hL 2)
    (by positivity : 0 ≤ C * Real.sqrt (X:ℝ))).trans (le_of_eq (by ring))

theorem powers (X : ℕ) (hx : 1 ≤ X) :
    ∑ k ∈ (Ioc 0 (2*X)).filter (fun k => ¬ k.Prime), lam k ≤
      4 * Real.sqrt X * level X := by
  have h : (1:ℝ) ≤ ((2*X:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*X by omega)
  have ht := Chebyshev.psi_sub_theta_le h
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,Nat.cast_mul,Nat.cast_ofNat] at ht
  refine ht.trans ?_
  have h₁ : Real.sqrt (2*(X:ℝ)) ≤ 2*Real.sqrt X := by
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2 ≤ 2) (by positivity)
  have h₂ : Real.log (2*(X:ℝ)) ≤ level X := by
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega)),level]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have h₃ : 0 ≤ Real.log (2*(X:ℝ)) := Real.log_nonneg (by push_cast at h; exact h)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)) h₂ h₃
    (by positivity)).trans (le_of_eq ?_)
  ring

end BX.Fast
end
end

section
/- BXLoss. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Based in part on the Goldbach Frontier authors (2026).
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ModelCountAux4 and Goldbach.ProgressionAuxUnits.
The two sets of divisors below are disjoint, even before any limiting step.
-/
open Finset Goldbach Goldbach.Progression
open scoped Classical

noncomputable section
namespace BX.Fast

def invsq (b : ℕ) : ℝ := ((b.totient:ℝ)^2)⁻¹
def ps (d : ℕ) := d.primeFactors.erase 2
def loss (d : ℕ) : ℝ := ∑ p ∈ ps d, invsq p
def clean (n d Y : ℕ) := (Icc 1 Y).filter (fun b => Squarefree b ∧ b.Coprime n ∧ b.Coprime d)
def alt (n d Y : ℕ) := ∑ b ∈ clean n d Y, muR b * invsq b

theorem loss_nonneg (d : ℕ) : 0 ≤ loss d :=
  sum_nonneg fun i _ => by unfold invsq; positivity

theorem clean_one {n d Y : ℕ} (hY : 1 ≤ Y) : 1 ∈ clean n d Y := by
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hY⟩,squarefree_one,Nat.coprime_one_left _,
    Nat.coprime_one_left _⟩

theorem loss_joint {n d : ℕ} (hd : 0 < d) (hne : Even n) (Y : ℕ) :
    loss d + ∑ b ∈ clean n d Y, invsq b ≤ 3 / 2 := by
  have dis : Disjoint (ps d) (clean n d Y) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp he
    have hpr := Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
    have hdiv := Nat.dvd_of_mem_primeFactors (mem_erase.mp hp).2
    exact hpr.coprime_iff_not_dvd.mp (mem_filter.mp he).2.2.2 hdiv
  rw [loss,← sum_union dis]
  refine (sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => show 0 ≤ invsq b by
    unfold invsq; positivity)).trans (ModelCount.sum_inv_totient_sq_odd_le (max d Y))
  intro b hb
  rcases mem_union.mp hb with h | h
  · obtain ⟨h2,hb'⟩ := mem_erase.mp h
    have pr := Nat.prime_of_mem_primeFactors hb'
    have he := Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hb')
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.one_lt.le, he.trans (le_max_left _ _)⟩,pr.squarefree,
      fun hw => h2 ((pr.eq_one_or_self_of_dvd 2 hw).resolve_left (by decide)).symm⟩
  · obtain ⟨hb',hs,hc,_⟩ := mem_filter.mp h
    obtain ⟨hp,hup⟩ := mem_Icc.mp hb'
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,hup.trans (le_max_right _ _)⟩,hs,?_⟩
    intro ht
    have h2 := Nat.dvd_gcd ht (even_iff_two_dvd.mp hne)
    rw [hc.gcd_eq_one] at h2
    omega

theorem loss_le {d : ℕ} (hd : 0 < d) : loss d ≤ 1 / 2 := by
  have hu := loss_joint hd (show Even 2 by decide) 1
  have h1 : (1:ℝ) ≤ ∑ b ∈ clean 2 d 1, invsq b := by
    simpa only [invsq,Nat.totient_one,Nat.cast_one,one_pow,inv_one] using
      (single_le_sum (f:=invsq) (fun i _ => by unfold invsq; positivity)
        (clean_one (n:=2) (d:=d) (Y:=1) le_rfl))
  linarith

theorem alt_ge {n d Y : ℕ} (hd : 0 < d) (hne : Even n) (hy : 1 ≤ Y) :
    1 / 2 + loss d ≤ alt n d Y := by
  have hnn (r : ℕ) (_ : r ∈ clean n d Y) :
      0 ≤ (muR r + 1)*invsq r := by
    have he : (-1:ℤ) ≤ ArithmeticFunction.moebius r :=
      (abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n:=r))).1
    have ht : (-1:ℝ) ≤ muR r := by unfold muR; exact_mod_cast he
    exact mul_nonneg (by linarith) (by unfold invsq; positivity)
  have ha := single_le_sum hnn (clean_one hy)
  have h1 : (muR 1 + 1)*invsq 1 = 2 := by
    norm_num [muR,invsq,ArithmeticFunction.moebius_apply_one]
  rw [h1] at ha
  simp_rw [add_mul,one_mul] at ha
  rw [sum_add_distrib] at ha
  unfold alt
  linarith only [ha,loss_joint hd hne Y]

end BX.Fast
end
end

section
/- BXComp. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ProgressionAuxSingular, progression_singular_ge_half.
Adapts its finite regrouping at bdbce83bbbcf2c97526d481ae319cba8f1c789b3,
with two retained divisors in odd steps and compensation in the coprime sum.
-/

open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

theorem singular_compensated {R d n : ℕ} (hr2 : 2 ≤ R) (hd : 0 < d) (hn : 0 < n)
    (hne : Even n) :
    (if 2 ∣ d then (1:ℝ) else 2) * (1/2 + loss d) ≤ progressionSingular R d n := by
  have hR : 1 ≤ R := by omega
  let D := modelDivisors R d
  let U := D.filter (fun u => u ∣ n ∧ Squarefree u)
  let V := fun u => (Icc 1 (R / u)).filter (fun v => Squarefree v ∧ v.Coprime n ∧ v.Coprime d)
  let w := fun v => muR v * (((v.totient : ℝ)) ^ 2)⁻¹
  have hregroup :
      progressionSingular R d n =
        ∑ u ∈ U, ((u.totient : ℝ))⁻¹ * ∑ v ∈ V u, w v := by
    have hnon (q : ℕ) (_hq : q ∈ D) (h : ¬ Squarefree q) :
        (muR q / (q.totient : ℝ)) ^ 2 * ModelCount.ram q n = 0 := by
      have hμ := ArithmeticFunction.moebius_eq_zero_of_not_squarefree h
      simp [muR, hμ]
    unfold progressionSingular
    rw [← sum_filter_of_ne (p := Squarefree) (fun q hq hz => by
      by_contra h
      exact hz (hnon q hq h))]
    simp_rw [mul_sum]
    rw [sum_sigma' U V (fun u v => ((u.totient : ℝ))⁻¹ * w v)]
    refine sum_nbij' (fun q => (⟨q.gcd n, q / q.gcd n⟩ : (_ : ℕ) × ℕ))
      (fun uv => uv.1 * uv.2) ?_ ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqd, hsq⟩ := mem_filter.mp hq
      obtain ⟨hq0, hqR, hqc⟩ := mem_modelDivisors.mp hqd
      have hu := Nat.gcd_pos_of_pos_left n hq0
      have huq := Nat.gcd_dvd_left q n
      have hvq := Nat.div_dvd_of_dvd huq
      have hle := Nat.le_of_dvd hq0 huq
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_modelDivisors.mpr
        ⟨hu, hle.trans hqR, hqc.coprime_dvd_left huq⟩,
        Nat.gcd_dvd_right q n, hsq.squarefree_of_dvd huq⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hle hu, Nat.div_le_div_right hqR⟩,
          hsq.squarefree_of_dvd hvq, Nat.coprime_div_gcd_of_squarefree hsq,
          hqc.coprime_dvd_left hvq⟩⟩
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu, hv⟩ := mem_sigma.mp huv
      obtain ⟨hud, hun, husq⟩ := mem_filter.mp hu
      obtain ⟨hu0, huR, huc⟩ := mem_modelDivisors.mp hud
      obtain ⟨hvi, hvsq, hvn, hvc⟩ := mem_filter.mp hv
      obtain ⟨hv0, hvR⟩ := mem_Icc.mp hvi
      exact mem_filter.mpr ⟨mem_modelDivisors.mpr ⟨Nat.mul_pos hu0 hv0,
        (Nat.mul_le_mul_left u hvR).trans (Nat.mul_div_le _ _),
        (Nat.coprime_mul_iff_left).mpr ⟨huc,hvc⟩⟩,
        (ModelCount.mul_mem_facts n u v hun husq hvsq hvn).1⟩
    · intro q _
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    · rintro ⟨u,v⟩ huv
      obtain ⟨hu, hv⟩ := mem_sigma.mp huv
      obtain ⟨hud, hun, husq⟩ := mem_filter.mp hu
      obtain ⟨_, hvsq, hvn, _⟩ := mem_filter.mp hv
      have hu0 := (mem_modelDivisors.mp hud).1
      have hg := (ModelCount.mul_mem_facts n u v hun husq hvsq hvn).2
      change (⟨(u * v).gcd n, (u * v) / (u * v).gcd n⟩ : (_ : ℕ) × ℕ) = ⟨u, v⟩
      rw [hg, Nat.mul_div_cancel_left _ hu0]
    · intro q hq
      have hsq := (mem_filter.mp hq).2
      have hq' := Nat.mul_div_cancel' (Nat.gcd_dvd_left q n)
      have he := ModelCount.term_mul (q.gcd n) (q / q.gcd n) n
        (by rwa [hq']) (by rw [hq'])
      rw [hq'] at he
      exact he
  rw [hregroup]
  let term := fun u : ℕ => ((u.totient:ℝ))⁻¹ * ∑ v ∈ V u, w v
  change _ ≤ ∑ u ∈ U, term u
  have hlo (u : ℕ) (hu : u ∈ U) : 1/2 + loss d ≤ ∑ v ∈ V u, w v := by
    obtain ⟨hu0,huR,_⟩ := mem_modelDivisors.mp (mem_filter.mp hu).1
    exact alt_ge hd hne (Nat.div_pos huR hu0)
  have hp : 0 ≤ 1/2 + loss d := by have := loss_nonneg d; linarith
  have ht (u : ℕ) (hu : u ∈ U) : 0 ≤ term u :=
    mul_nonneg (by positivity) (hp.trans (hlo u hu))
  have hone : 1 ∈ U := mem_filter.mpr ⟨mem_modelDivisors.mpr
    ⟨le_rfl,hR,Nat.coprime_one_left _⟩,one_dvd n,squarefree_one⟩
  have h1 : (1:ℝ)/2 + loss d ≤ term 1 := by
    simpa only [term,Nat.totient_one,Nat.cast_one,inv_one,one_mul] using hlo 1 hone
  split
  · rw [one_mul]
    exact h1.trans (single_le_sum ht hone)
  · rename_i h2
    have htwo : 2 ∈ U := mem_filter.mpr ⟨mem_modelDivisors.mpr
      ⟨by decide,hr2,Nat.prime_two.coprime_iff_not_dvd.mpr h2⟩,even_iff_two_dvd.mp hne,
      Nat.prime_two.squarefree⟩
    have hk : (1:ℝ)/2 + loss d ≤ term 2 := by
      simpa only [term,Nat.totient_prime Nat.prime_two,show (2:ℕ)-1=1 by rfl,
        Nat.cast_one,inv_one,one_mul] using hlo 2 htwo
    have hs : ({1,2}:Finset ℕ) ⊆ U := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hone
      · exact htwo
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=term) hs (fun i hi _ => ht i hi))
    rw [sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),sum_singleton]
    linarith only [h1,hk]

end BX.Fast
end
end

section
/- BXFactor. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.ProgressionAuxUnits, one_sub_sum_le_prod.
Below we separate the local prime 2 and use the disjoint bound of BXLoss.
-/

open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast

private theorem one_sub_sum_le_prod {ι : Type*} (P : Finset ι) (f : ι → ℝ)
    (h₀ : ∀ i ∈ P, 0 ≤ f i) (h₁ : ∀ i ∈ P, f i ≤ 1) :
    1 - ∑ i ∈ P, f i ≤ ∏ i ∈ P, (1 - f i) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hf := h₀ i (mem_insert_self _ _)
    have hfi := sub_nonneg.mpr (h₁ i (mem_insert_self _ _))
    have hS : 0 ≤ ∑ j ∈ S, f j := sum_nonneg fun j hj => h₀ j (mem_insert_of_mem hj)
    have hprod := mul_le_mul_of_nonneg_left
      (ih (fun j hj => h₀ j (mem_insert_of_mem hj)) (fun j hj => h₁ j (mem_insert_of_mem hj))) hfi
    exact (by nlinarith only [mul_nonneg hf hS] :
      1 - (f i + ∑ j ∈ S, f j) ≤ (1 - f i) * (1 - ∑ j ∈ S, f j)).trans hprod

def singleFactor (n p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹ * (1-rate n p)

theorem prime_fact_le {p n : ℕ} (hp : p.Prime) :
    1 - invsq p ≤ singleFactor n p := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have ha : (0:ℝ) < 1 - (p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
  have he : 1 - invsq p =
      (1-(p:ℝ)⁻¹)⁻¹ * (1 - (p.totient:ℝ)⁻¹) := by
    have ht : (p:ℝ) ≠ 0 := by linarith
    have hne : (p:ℝ)-1 ≠ 0 := by linarith
    rw [invsq,Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
    field_simp
    ring
  rw [he,singleFactor]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (inv_nonneg.mpr ha.le)
  rw [rate]
  split <;> first | exact le_rfl | positivity

theorem invsq_le {p : ℕ} (hp : p.Prime) : invsq p ≤ 1 := by
  have he : 1 ≤ (p.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp.pos
  exact inv_le_one_of_one_le₀ (one_le_pow₀ he)

theorem factor_low {d n : ℕ} (hd : 0 < d) (hne : Even n) :
    (if 2 ∣ d then (2:ℝ) else 1) * (1-loss d) ≤ factor n d := by
  have h2 : singleFactor n 2 = 2 := by
    have hp := even_iff_two_dvd.mp hne
    norm_num [singleFactor,rate,Nat.prime_two.coprime_iff_not_dvd,hp]
  have hle : 1-loss d ≤ ∏ p ∈ ps d, singleFactor n p := by
    have hpr (p : ℕ) (hp : p ∈ ps d) :=
      Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2
    refine (one_sub_sum_le_prod (ps d) invsq (fun _ _ => by unfold invsq; positivity)
      (fun p hp => invsq_le (hpr p hp))).trans ?_
    exact prod_le_prod₀ (fun p hp => sub_nonneg.mpr (invsq_le (hpr p hp)))
      (fun p hp => prime_fact_le (hpr p hp))
  rw [factor_prod n hd]
  change _ ≤ ∏ p ∈ d.primeFactors, singleFactor n p
  by_cases h : 2 ∣ d
  · have hmem : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,hd.ne'⟩
    rw [ite_eq_left h,← mul_prod_erase _ _ hmem,h2]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  · have hmem : 2 ∉ d.primeFactors := fun hh => h (Nat.dvd_of_mem_primeFactors hh)
    rw [ite_eq_right h,one_mul]
    simpa only [ps,erase_eq_of_notMem hmem] using hle

theorem singular_lower {d n R : ℕ} (hd : 0 < d) (hn : 0 < n) (hne : Even n)
    (hr : 2 ≤ R) : (1:ℝ) ≤ factor n d * progressionSingular R d n := by
  have hl := loss_nonneg d
  have hh := loss_le hd
  have h1 := factor_low hd hne
  have h2 := singular_compensated hr hd hn hne
  have hf : 0 ≤ factor n d := le_trans (by split <;> linarith) h1
  refine le_trans ?_ (mul_le_mul h1 h2 (by split <;> linarith) hf)
  by_cases h : 2 ∣ d <;> simp only [h,ite_true,ite_false] <;>
    nlinarith only [mul_nonneg hl (show 0 ≤ 1-2*loss d by linarith)]

end BX.Fast
end
end

section
/- BXBudget. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H j : ℕ}

def budget (X n₀ d H : ℕ) : ℝ :=
  ((n₀:ℝ) - 2*lcut X + 1 - 9*(d*H:ℕ))/11

theorem Frame.lower_budget (c : Frame X n₀ d H) (hj : j < H) :
    ((n₀ + d*j:ℕ):ℝ)/16 + (X:ℝ)/4000 + (X:ℝ)/250 ≤ budget X n₀ d H := by
  have hl : 100*(lcut X:ℝ) ≤ 13*(X:ℝ)+99 := by
    exact_mod_cast (show 100*lcut X ≤ 13*X+99 from Nat.mul_div_le _ _)
  have hw : 10000*((d*H:ℕ):ℝ) ≤ (X:ℝ) := by exact_mod_cast c.short
  have hn : (X:ℝ) ≤ n₀ := Nat.cast_le.mpr c.hx
  have hs : (10000:ℝ) ≤ X := by exact_mod_cast c.large
  have ht : ((n₀+d*j:ℕ):ℝ) ≤ (n₀:ℝ)+((d*H:ℕ):ℝ) := by
    rw [Nat.cast_add]; exact add_le_add_right (Nat.cast_le.mpr (Nat.mul_le_mul_left d hj.le)) _
  unfold budget
  linarith only [hl,hw,hn,hs,ht]

theorem Frame.budget_nonneg (c : Frame X n₀ d H) : 0 ≤ budget X n₀ d H :=
  le_trans (by positivity) (c.lower_budget c.hH)

theorem Frame.budget_le (c : Frame X n₀ d H) :
    |budget X n₀ d H| ≤ (X:ℝ) := by
  rw [abs_of_nonneg c.budget_nonneg,budget]
  have hy : (n₀:ℝ) ≤ 2*X := by exact_mod_cast c.hy
  have hx : (10000:ℝ) ≤ X := by exact_mod_cast c.large
  linarith only [hy,hx,Nat.cast_nonneg (α:=ℝ) (lcut X),Nat.cast_nonneg (α:=ℝ) (d*H)]

end BX.Fast
end
end

section
/- BXInterval. Only the results needed here are retained. -/
open Finset Goldbach
open scoped Classical
noncomputable section
namespace BX.Fast

def lowI (X : ℕ) := lcut X - 1
def midI (X d H : ℕ) := lcut X + d*H - 1
def topI (X n₀ : ℕ) := n₀ - lcut X

def centered (k : ℕ) : ℝ := if k.Prime ∧ 23 < k then 11*h (arg k) - 1 else 0
def powOnly (k : ℕ) : ℝ := if k.Prime then 0 else lam k
def part (i j : ℕ) (F : ℕ → ℝ) (k : ℕ) := if i < k ∧ k ≤ j then F k else 0

variable {X n₀ d H n m i j : ℕ}

theorem Frame.edges (c : Frame X n₀ d H) :
    23 < lowI X ∧ lowI X ≤ midI X d H ∧ midI X d H ≤ topI X n₀ ∧ topI X n₀ < n₀ := by
  have h := c.hx
  have h₁ := c.short
  have h₂ := c.large
  unfold lowI midI topI lcut
  omega

lemma part_eq (F : ℕ → ℝ) (h : j < n) :
    onClass (part i j F) n m = ap F i j m n := by
  unfold onClass ap
  rw [← sum_filter]
  simp only [part]
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter,mem_Icc,mem_Ioc]
  by_cases he : k ≤ n
  · rw [← Nat.modEq_iff_dvd' he]
    constructor <;> intro h1 <;> obtain ⟨⟨h₁,h₂⟩,h₃⟩ := h1 <;> grind
  · grind

lemma centered_eq (k : ℕ) (hk : 23 < k) :
    11 * (h (arg k) * lam k) = lam k + centered k * Real.log k - 9 * powOnly k := by
  by_cases hp : k.Prime
  · rw [centered,if_pos ⟨hp,hk⟩,powOnly,if_pos hp,lam,ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  · simp only [arg,centered,powOnly,hp,false_and,ite_false,h]
    ring

theorem weight_components (c : Frame X n₀ d H) (k : ℕ) :
    11 * weight X n₀ d H k =
      -8 * part (lowI X) (midI X d H) lam k +
        part (midI X d H) (topI X n₀) lam k +
        part (midI X d H) (topI X n₀) (fun u => centered u * Real.log u) k -
        9 * part (midI X d H) (topI X n₀) powOnly k := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := c.edges
  have hl : lcut X > 0 := by unfold lowI at h₁; omega
  have hh : lcut X + d*H > 0 := by omega
  have hq : k ≤ topI X n₀ ↔ k ≤ n₀-lcut X := Iff.rfl
  have hleft : lowI X < k ↔ lcut X ≤ k := by unfold lowI; omega
  have hmid : midI X d H < k ↔ lcut X + d*H ≤ k := by unfold midI; omega
  have hr : k ≤ midI X d H ↔ k < lcut X+d*H := by unfold midI; omega
  unfold weight edge gate
  by_cases x : k < lcut X
  · rw [if_neg (by omega)]
    simp only [part,if_neg (by omega : ¬(lowI X < k ∧ k ≤ midI X d H)),
      if_neg (by omega : ¬(midI X d H < k ∧ k ≤ topI X n₀))]
    ring
  by_cases y : k ≤ midI X d H
  · rw [if_pos (by omega),if_pos (by omega)]
    simp only [part,if_pos (by omega : lowI X < k ∧ k ≤ midI X d H),
      if_neg (by omega : ¬(midI X d H < k ∧ k ≤ topI X n₀))]
    ring
  by_cases z : k ≤ topI X n₀
  · rw [if_pos (by omega),if_neg (by omega)]
    simp only [part,if_neg (by omega : ¬(lowI X < k ∧ k ≤ midI X d H)),
      if_pos (by omega : midI X d H < k ∧ k ≤ topI X n₀),mul_zero,zero_add]
    exact centered_eq k (by omega)
  · rw [if_neg (by omega)]
    simp only [part,if_neg (by omega : ¬(lowI X < k ∧ k ≤ midI X d H)),
      if_neg (by omega : ¬(midI X d H < k ∧ k ≤ topI X n₀))]
    ring

theorem split_ap (c : Frame X n₀ d H) (hn : n₀ ≤ n) (m : ℕ) :
    11 * onClass (weight X n₀ d H) n m =
      -8 * ap lam (lowI X) (midI X d H) m n +
      ap lam (midI X d H) (topI X n₀) m n +
      ap (fun u => centered u * Real.log u) (midI X d H) (topI X n₀) m n -
      9 * ap powOnly (midI X d H) (topI X n₀) m n := by
  obtain ⟨_,_,h₁,h₂⟩ := c.edges
  have h₃ := lt_of_lt_of_le h₂ hn
  rw [← part_eq lam (h₁.trans_lt h₃),← part_eq lam h₃,← part_eq _ h₃,← part_eq _ h₃]
  simp only [onClass,← sum_filter,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => weight_components c k

theorem budget_eq (c : Frame X n₀ d H) :
    11 * budget X n₀ d H =
      -8 * (↑(midI X d H - lowI X : ℕ):ℝ) + (↑(topI X n₀ - midI X d H : ℕ):ℝ) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := c.edges
  have hl : 1 ≤ lcut X := by unfold lowI at h₁; omega
  have hu : lcut X ≤ n₀ := by have := c.hx; have := c.large; unfold lcut; omega
  rw [Nat.cast_sub h₂,Nat.cast_sub h₃,lowI,midI,topI,Nat.cast_sub hl,Nat.cast_sub hu,
    Nat.cast_sub (by omega : 1 ≤ lcut X + d*H),Nat.cast_add,Nat.cast_one,budget]
  ring

end BX.Fast
end
end

section
/- BXMean. Only the results needed here are retained. -/
open Finset Goldbach Filter
open scoped Classical
noncomputable section
namespace BX.Fast

variable {X n₀ d H n m i j : ℕ} {K : ℝ}

lemma modulus_range (hx : 1 ≤ X) (hm : m ∈ moduli X) : 1 ≤ m ∧ m ≤ X := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hm
  refine ⟨h1,?_⟩
  have ht := (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ (X:ℝ)^(13/50:ℝ))).mp h2
  have hle := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx : (1:ℝ) ≤ X)
    (by norm_num : (13/50:ℝ) ≤ 1)
  rw [Real.rpow_one] at hle
  exact Nat.cast_le.mp (ht.trans hle)

theorem centered_trivial (k : ℕ) : |centered k * Real.log k| ≤ 9 * lam k := by
  rw [centered]
  split
  next hp =>
    have hl := bounds (arg_bounds Hasse k).1 (arg_bounds Hasse k).2
    rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg k),lam,
        ArithmeticFunction.vonMangoldt_apply_prime hp.1]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr (by constructor <;> linarith)) (Real.log_natCast_nonneg k)
  next =>
    rw [zero_mul,abs_zero]
    exact mul_nonneg (by norm_num) (lam_pos k)

theorem bad_class (hr : regular K) (hx : 3 ≤ X) (hij : i ≤ j) (hj : j ≤ 2*X)
    (hm : m ∈ moduli X) (hn : ¬ n.Coprime m) :
    |ap (fun k => centered k * Real.log k) i j m n| ≤ 9*(K*Real.sqrt X*level X^2) := by
  obtain ⟨hm₁,hm₂⟩ := modulus_range (by omega : 1 ≤ X) hm
  have h0 := hr X i j m n hx hij hj hm₁ hm₂
  rw [rate, if_neg (mt Nat.Coprime.symm hn),mul_zero,sub_zero] at h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h0)
    (by norm_num : (0:ℝ) ≤ 9))
  rw [ap,ap,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => centered_trivial k)

theorem powers_ap (hx : 1 ≤ X) (hj : j ≤ 2*X) (i m n : ℕ) :
    |ap powOnly i j m n| ≤ 4 * Real.sqrt X * level X ^ 2 := by
  have hl := level_one X
  have hu : level X ≤ level X ^ 2 := by nlinarith only [hl]
  have hb := (powers X hx).trans (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ 4 * Real.sqrt (X:ℝ)))
  rw [ap, abs_of_nonneg (sum_nonneg (fun k _ => by
    unfold powOnly; split; exact le_rfl; exact lam_pos _))]
  refine le_trans ?_ hb
  have he (k : ℕ) : powOnly k = if ¬ k.Prime then lam k else 0 := by simp [powOnly]
  simp_rw [he]
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => lam_pos _)
  intro k hk
  obtain ⟨hk,hp⟩ := mem_filter.mp hk
  obtain ⟨hi,hj'⟩ := mem_Ioc.mp (mem_filter.mp hk).1
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hj'.trans hj⟩,hp⟩

lemma split_delta (c : Frame X n₀ d H) (hn : n₀ ≤ n) (m : ℕ) :
    11*delta (weight X n₀ d H) (budget X n₀ d H) n m =
      -8 * (ap lam (lowI X) (midI X d H) m n -
        (↑(midI X d H - lowI X : ℕ):ℝ)*rate n m) +
      (ap lam (midI X d H) (topI X n₀) m n -
        (↑(topI X n₀ - midI X d H : ℕ):ℝ)*rate n m) +
      ap (fun u => centered u * Real.log u) (midI X d H) (topI X n₀) m n -
      9 * ap powOnly (midI X d H) (topI X n₀) m n := by
  rw [delta,mul_sub,split_ap c hn,← mul_assoc,budget_eq c]
  ring

theorem charge_one (c : Frame X n₀ d H) (hn : n₀ ≤ n) (hK : 0 < K) (hr : regular K)
    (hm : m ∈ moduli X) {D : ℝ} (hD : 0 ≤ D)
    (hbound : n.Coprime m → |ap (fun k => centered k * Real.log k)
        (midI X d H) (topI X n₀) m n| ≤ D) :
    |delta (weight X n₀ d H) (budget X n₀ d H) n m| ≤
      D + (2*K + 4)*Real.sqrt X*level X^2 := by
  have hx := c.basic.1
  obtain ⟨_,h₁,h₂,h₃⟩ := c.edges
  obtain ⟨hp,hq⟩ := modulus_range (by omega : 1 ≤ X) hm
  have ht := h₃.le.trans c.hy
  have ha := abs_le.mp (hr X _ _ _ n hx h₁ (h₂.trans ht) hp hq)
  have hb := abs_le.mp (hr X _ _ _ n hx h₂ ht hp hq)
  have hd := abs_le.mp (powers_ap (by omega : 1 ≤ X) ht (midI X d H) m n)
  have hg : |ap (fun k => centered k * Real.log k) (midI X d H) (topI X n₀) m n| ≤
      D + 9*(K*Real.sqrt X*level X^2) := by
    by_cases h : n.Coprime m
    · exact (hbound h).trans (le_add_of_nonneg_right (by positivity))
    · exact (bad_class hr hx h₂ ht hm h).trans (le_add_of_nonneg_left hD)
  have hg' := abs_le.mp hg
  have hy : 0 ≤ K*Real.sqrt X*level X^2 := by positivity
  have hz : 0 ≤ Real.sqrt X*level X^2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hd.1,hd.2,hg'.1,hg'.2,
    split_delta c hn m,hD,hy,hz]

end BX.Fast
end
end

section
/- BXCoarse. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H m n : ℕ}

lemma count_class (n : ℕ) (hm : 0 < m) :
    ((Icc 1 (n-1)).filter (fun k => m ∣ n-k)).card ≤ n/m := by
  let S := (Icc 1 (n-1)).filter (fun k => m ∣ n-k)
  have key (k : ℕ) (hk : k ∈ S) : m*((n-k)/m) = n-k :=
    Nat.mul_div_cancel' (mem_filter.mp hk).2
  have upper (k : ℕ) (hk : k ∈ S) : k ≤ n-1 := (mem_Icc.mp (mem_filter.mp hk).1).2
  refine le_trans (b:=(Icc 1 (n/m)).card) ?_ (by simp)
  refine card_le_card_of_injOn (fun k => (n-k)/m) ?_ ?_
  · intro k hk
    have h1 := key k hk
    have h2 := upper k hk
    have h3 := (mem_Icc.mp (mem_filter.mp hk).1).1
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by
      intro h; change (n-k)/m = 0 at h; rw [h,mul_zero] at h1; omega),Nat.div_le_div_right (Nat.sub_le n k)⟩
  · intro i hi j hj h
    have h1 := key i hi
    have h2 := key j hj
    change (n-i)/m = (n-j)/m at h
    rw [h] at h1
    have h3 := upper i hi
    have h4 := upper j hj
    have h5 := (mem_Icc.mp (mem_filter.mp hi).1).1
    omega

lemma class_coarse (c : Frame X n₀ d H) (hn : n ≤ 2*X) (hm : 0 < m) :
    |onClass (weight X n₀ d H) n m| ≤ 4*(X:ℝ)*level X*(m:ℝ)⁻¹ := by
  have hl := level_pos X
  have hc : (↑(((Icc 1 (n-1)).filter (fun k => m ∣ n-k)).card):ℝ) * (m:ℝ) ≤ 2*X := by
    exact_mod_cast ((Nat.mul_le_mul_right m (count_class n hm)).trans
      (show n/m*m ≤ n by rw [mul_comm]; exact Nat.mul_div_le _ _)).trans hn
  rw [onClass,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun k hk => weight_log c
    ((mem_Icc.mp (mem_filter.mp hk).1).2.trans (le_trans (Nat.sub_le n 1) hn)))).trans ?_
  rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hc hl.le]

theorem price_coarse (c : Frame X n₀ d H) (hn : n ≤ 2*X) (hm : 0 < m) (hmX : m ≤ X) :
    |delta (weight X n₀ d H) (budget X n₀ d H) n m| ≤ 7*(X:ℝ)*level X*(m:ℝ)⁻¹ := by
  have hl := level_pos X
  have ha : |rate n m| ≤ 3*level X*(m:ℝ)⁻¹ := by
    rw [rate]
    split
    · rw [abs_of_nonneg (by positivity)]
      exact inv_le hm hmX
    · rw [abs_zero]; positivity
  rw [delta]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add (class_coarse c hn hm)
    (mul_le_mul c.budget_le ha (abs_nonneg _) (Nat.cast_nonneg _))).trans (le_of_eq (by ring))

theorem price_row (c : Frame X n₀ d H) (hn : n ≤ 2*X)
    {e : ℕ} (he : e ∈ d.divisors) :
    (∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d,
      |delta (weight X n₀ d H) (budget X n₀ d H) n (e*u)|) ≤
      7*(X:ℝ)*level X^2*(e:ℝ)⁻¹ := by
  obtain ⟨hdH,hdX,hHX,hRH⟩ := c.long_le
  have he₀ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors he) c.hd
  have he₁ := Nat.le_of_dvd c.hd (Nat.dvd_of_mem_divisors he)
  have hl := level_pos X
  calc
    _ ≤ ∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d,
        (7*(X:ℝ)*level X*(e:ℝ)⁻¹)*(u:ℝ)⁻¹ := by
      refine sum_le_sum fun u hu => ?_
      obtain ⟨h₁,h₂,_⟩ := mem_modelDivisors.mp hu
      have h := price_coarse c hn (Nat.mul_pos he₀ h₁)
        ((Nat.mul_le_mul he₁ (h₂.trans hRH)).trans hdH)
      rw [Nat.cast_mul,mul_inv,← mul_assoc] at h
      exact h
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (inv_model (d:=d)
        (lt_of_lt_of_le c.hH hHX) (hRH.trans hHX)) (by positivity :
        0 ≤ 7*(X:ℝ)*level X*(e:ℝ)⁻¹)).trans (le_of_eq (by ring))

end BX.Fast
end
end

section
/- BXJoin. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast
variable {X n₀ d H n : ℕ}

theorem rest_price (c : Frame X n₀ d H) (hn : n ≤ 2*X)
    (hc : 31500 * level X^5 * (d.divisors.card:ℝ) ≤ cutoff X) :
    9 * level X^3 * (∑ e ∈ rest d X,
      ∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d,
      |delta (weight X n₀ d H) (budget X n₀ d H) n (e*u)|) ≤ (X:ℝ)/500 := by
  have hx : 0 < X := lt_of_lt_of_le c.hH c.long_le.2.2.1
  have hu : 0 < cutoff X := by unfold cutoff; positivity
  have hl := level_pos X
  let Y := 7 * (X:ℝ) * level X^2
  have hy : 0 ≤ Y := by unfold Y; positivity
  have ht (e : ℕ) (he : e ∈ rest d X) :
      (∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d,
      |delta (weight X n₀ d H) (budget X n₀ d H) n (e*u)|) ≤ Y / cutoff X := by
    obtain ⟨hd,hp⟩ := mem_filter.mp he
    exact (price_row c hn hd).trans (by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [one_div] using one_div_le_one_div_of_le hu (le_of_not_ge hp)) hy)
  have hsize : (↑(rest d X).card:ℝ) ≤ (d.divisors.card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum ht) (by positivity :
    0 ≤ 9 * level X^3)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize
    (show 0 ≤ Y/cutoff X by positivity)) (by positivity : 0 ≤ 9 * level X^3)).trans ?_
  unfold Y
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hu]
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) X)]

end BX.Fast
end
end

section
/- BXTotal. Only the results needed here are retained. -/
open Finset Goldbach Filter
open scoped Classical
noncomputable section
namespace BX.Fast

theorem card_moduli (X : ℕ) :
    ((moduli X).card:ℝ) ≤ (X:ℝ) ^ (13/50:ℝ) := by
  have h : (moduli X).card = ⌊(X:ℝ) ^ (13/50:ℝ)⌋₊ := by simp [moduli]
  rw [h]
  exact Nat.floor_le (by positivity)

theorem bulk {K : ℝ} (hK : 0 < K) {X : ℕ} (hx : 1 ≤ X)
    (h : 9000*(2*K + 4) * level X ^ 5 ≤ (X:ℝ) ^ (6/25:ℝ)) :
    9000 * level X^3 *
      ((moduli X).card * ((2*K+4)*Real.sqrt X*level X^2)) ≤ (X:ℝ) := by
  have hx0 : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hl := level_pos X
  calc
    _ = ((9000*(2*K + 4)) * level X ^ 5) * ((moduli X).card:ℝ) * (X:ℝ)^(1/2:ℝ) := by
      rw [Real.sqrt_eq_rpow]
      ring
    _ ≤ (X:ℝ) ^ (6/25:ℝ) * (X:ℝ) ^ (13/50:ℝ) * (X:ℝ)^(1/2:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul h (card_moduli X) (by positivity) (by positivity))
        (by positivity)
    _ = (X:ℝ) := by
      rw [← Real.rpow_add hx0,← Real.rpow_add hx0]; norm_num

end BX.Fast
end
end

section
/- BXScopeWeights. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Scope

variable {X n₀ d H u e n : ℕ} {B : ℝ}

theorem joint_weight (c : Frame X n₀ d H)
    (hu : u ∈ modelDivisors (Nat.nthRoot 4 H) d)
    (hB : 0 ≤ B) (hrow : ∀ q : ℕ, 0 < q → q ≤ X → rowScale q ≤ B) :
    rowScale d * |progressionWeight (Nat.nthRoot 4 H) d u| ≤ B * level X := by
  let R := Nat.nthRoot 4 H
  let D := (modelDivisors R d).filter (fun q => u ∣ q)
  have hd : 0 ≤ rowScale d := by unfold rowScale; positivity
  obtain ⟨hdH, _, hHX, hRH⟩ := c.long_le
  obtain ⟨hu0, huR, _⟩ := mem_modelDivisors.mp hu
  have huX := huR.trans (hRH.trans hHX)
  have hud : 0 < u := hu0
  have hsub : D ⊆ (Icc 1 X).filter (fun q => u ∣ q) := by
    intro q hq
    obtain ⟨h1,h2⟩ := mem_filter.mp hq
    obtain ⟨h3,h4,_⟩ := mem_modelDivisors.mp h1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h3,h4.trans (hRH.trans hHX)⟩,h2⟩
  have hq (q : ℕ) (hq : q ∈ D) :
      rowScale d * |muR q / q.totient * muR (q/u)| ≤ B * (q:ℝ)⁻¹ := by
    obtain ⟨hp,hR,hc⟩ := mem_modelDivisors.mp (mem_filter.mp hq).1
    have hp' : 0 < q := hp
    have hm : d*q ≤ X := (Nat.mul_le_mul_left d (hR.trans hRH)).trans hdH
    have hs : rowScale d * ((q.totient:ℝ))⁻¹ = rowScale (d*q) * (q:ℝ)⁻¹ := by
      unfold rowScale
      rw [Nat.totient_mul hc.symm, Nat.cast_mul, Nat.cast_mul, div_eq_mul_inv,
        div_eq_mul_inv, mul_inv]
      have hn : (q:ℝ) ≠ 0 := by positivity
      field_simp
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient)]
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (div_le_div_of_nonneg_right (abs_muR_le_one q)
        (Nat.cast_nonneg q.totient)) (abs_muR_le_one (q/u)) (abs_nonneg _)
        (by positivity)) hd) ?_
    rw [one_div, mul_one, hs]
    exact mul_le_mul_of_nonneg_right (hrow _ (Nat.mul_pos c.hd hp') hm) (by positivity)
  have hi : ∑ q ∈ D, ((q:ℝ))⁻¹ ≤ ((u:ℝ))⁻¹ * level X :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (ModelCount.sum_inv_multiples_le X u hud huX)
  rw [progressionWeight, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ D) hd) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum (a := rowScale d)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hq) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hB)
    (Nat.cast_nonneg _)).trans_eq ?_
  have hne : (u:ℝ) ≠ 0 := by positivity
  field_simp

def coef (d H e u : ℕ) : ℝ :=
  rowScale d * (muR e * progressionWeight (Nat.nthRoot 4 H) d u)

theorem coef_bound (c : Frame X n₀ d H)
    (hu : u ∈ modelDivisors (Nat.nthRoot 4 H) d) (e : ℕ)
    (hB : 0 ≤ B) (hrow : ∀ q : ℕ, 0 < q → q ≤ X → rowScale q ≤ B) :
    |coef d H e u| ≤ B * level X := by
  have hd : 0 ≤ rowScale d := by unfold rowScale; positivity
  rw [coef, abs_mul, abs_of_nonneg hd, abs_mul, mul_left_comm]
  exact (mul_le_of_le_one_left (mul_nonneg hd (abs_nonneg _)) (abs_muR_le_one e)).trans
    (joint_weight c hu hB hrow)

theorem coef_zero (he : e ∈ d.divisors) (hu : u ∈ modelDivisors (Nat.nthRoot 4 H) d)
    (hs : ¬ Squarefree (e*u)) : coef d H e u = 0 := by
  by_cases h : Squarefree e
  · have hnu : ¬ Squarefree u := fun hx => hs (Nat.squarefree_mul_iff.mpr ⟨compatible he hu,h,hx⟩)
    have hw : progressionWeight (Nat.nthRoot 4 H) d u = 0 := by
      rw [progressionWeight]
      apply mul_eq_zero_of_right
      refine sum_eq_zero fun q hq => ?_
      have hn : ¬ Squarefree q := fun hx => hnu (hx.squarefree_of_dvd (mem_filter.mp hq).2)
      simp [muR,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hn]
    simp [coef, hw]
  · simp [coef,muR,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

def pairs (X d H : ℕ) : Finset (ℕ × ℕ) :=
  front d X ×ˢ modelDivisors (Nat.nthRoot 4 H) d

def key (z : ℕ × ℕ) := z.1 * z.2

lemma key_injective (c : Frame X n₀ d H) :
    Set.InjOn key (pairs X d H : Set (ℕ × ℕ)) := by
  rintro ⟨e,u⟩ he ⟨f,v⟩ hf (h : e*u = f*v)
  obtain ⟨he,hu⟩ := mem_product.mp he
  obtain ⟨hf,hv⟩ := mem_product.mp hf
  have heq : e = f := Nat.dvd_antisymm (front_dvd he hv h) (front_dvd hf hu h.symm)
  have hep : 0 < e := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (mem_filter.mp he).1) c.hd
  subst f
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hep h)

end BX.Fast.Scope
end
end
