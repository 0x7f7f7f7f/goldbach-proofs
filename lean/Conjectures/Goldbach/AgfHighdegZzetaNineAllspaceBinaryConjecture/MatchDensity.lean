import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LiftCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.OrderLoss

section

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from LiftEstimate in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/- Tail primes in congruence classes of labels. The error can be
chosen after taking the strict saving from the detector. -/
open Finset NumberField CMGold Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
lemma extra_large {D R : ℕ} (hD : 0 < D) {I : Ideal O}
    (hI : I ∈ extra (mainModulus R) D) : (R : ℝ) < I.absNorm := by
  have hp := extra_prime hD _ hI
  have hl : R + 1 < I.absNorm := lt_of_not_ge (fun h =>
    (mem_sdiff.mp hI).2 (small_mem_primesAbove_mainModulus (Ideal.isPrime_of_prime hp) hp.ne_zero h))
  exact_mod_cast (show R < I.absNorm by omega)

private theorem exceptional_mass {b : ℝ} (hb : 0 < b) :
    ∀ᶠ R : ℕ in atTop, ∀ ζ : ℝ, Sieve.orderLoss R ζ b →
      ∀ D : ℕ, 0 < D →
      (∑ I ∈ (extra (mainModulus R) D).filter (fun I => ¬ Sieve.goodAt R ζ I),
        1 / (I.absNorm:ℝ)) ≤ 2*b := by
  filter_upwards [Sieve.higher_degree_tail hb] with R hsmall
  intro ζ hLoss D hD
  let A := (extra (mainModulus R) D).filter (fun I => ¬ Sieve.goodAt R ζ I)
  let degOne (I : Ideal O) := I.absNorm.Prime
  have h₁ := hLoss (A.filter degOne) (fun I hI => by
    obtain ⟨hIA, hd⟩ := mem_filter.mp hI
    obtain ⟨hI', hbad⟩ := mem_filter.mp hIA
    have hnot := (mem_sdiff.mp hI').2
    exact ⟨hd, hnot, lt_of_not_ge (fun h => hbad ⟨hd, hnot, h⟩)⟩)
  have h₂ := hsmall (A.filter (fun I => ¬ degOne I)) (fun I hI => by
    have hI' := (mem_filter.mp (mem_filter.mp hI).1).1
    exact ⟨extra_prime hD _ hI', (mem_filter.mp hI).2, by exact_mod_cast extra_large hD hI'⟩)
  change ∑ I ∈ A, 1 / (I.absNorm:ℝ) ≤ _
  rw [← sum_filter_add_sum_filter_not A degOne]
  linarith

private theorem good_overlap {u K ζ : ℝ} (hu : 0 < u) (hK : 0 ≤ K) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, ∀ A : Finset (Ideal O),
      (∀ I ∈ A, Prime I ∧ (R:ℝ) ≤ I.absNorm) →
      ∀ {W : Type*} (V : Finset W), V.Nonempty → ∀ p : Ideal O → W → Prop,
      (∀ I ∈ A, (𝔼 w ∈ V, hit (p I w)) ≤ (K+1) * (I.absNorm:ℝ)^(-(ζ/2))) →
      (𝔼 w ∈ V, ∏ I ∈ A, (1 + hit (p I w) * (2/(I.absNorm:ℝ)))) ≤ 1+u := by
  obtain ⟨J,hJ,hJb⟩ := Sieve.singular_power_bound (by norm_num : (0:ℝ) ≤ 2)
    (show 0 < ζ/8 by positivity)
  let B := 6 * ∑' n : ℕ, (n:ℝ)^(-1-ζ/4)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht := ((tendsto_rpow_neg_atTop (show 0 < ζ/8 by positivity)).const_mul
    ((K+1)*2*J*B)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hl : ∀ᶠ R : ℕ in atTop, (K+1)*2*J*B*(R:ℝ)^(-(ζ/8)) ≤ u := by
    simpa only [Function.comp_apply, mul_zero] using ht.eventually
      (ge_mem_nhds (by rw [mul_zero]; exact hu : (K+1)*2*J*B*0 < u))
  filter_upwards [eventually_ge_atTop (1:ℕ), hl] with R hR hsmall
  intro A hA W V hV p hp
  have hprime (I : Ideal O) (hI : I ∈ A) := (hA I hI).1
  refine (expect_le_expect (s := V) (fun w _ => Sieve.largest_prime hJb
    (fun I => hit (p I w) * (2/(I.absNorm:ℝ))) A hprime (fun I _ =>
      ⟨by positivity [hit_nonneg (p I w)],
        mul_le_of_le_one_left (by positivity) (hit_le_one (p I w))⟩))).trans ?_
  rw [expect_add_distrib, expect_const hV, expect_sum_comm]
  have hb : (∑ I ∈ A, (I.absNorm:ℝ)^(-1-ζ/4)) ≤ B :=
    Sieve.prime_power_sum_le (show -1-ζ/4 < -1 by linarith) hprime
  have he : (∑ I ∈ A, 𝔼 w ∈ V, hit (p I w) * (2/(I.absNorm:ℝ)) *
      (J * (I.absNorm:ℝ)^(ζ/8))) ≤ (K+1)*2*J*(R:ℝ)^(-(ζ/8))*B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by positivity))
    rw [mul_sum]
    refine sum_le_sum (fun I hI => ?_)
    rw [← expect_mul, ← expect_mul]
    have hn := Sieve.norm_pos (hprime I hI)
    have hfirst := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hp I hI) (by positivity : 0 ≤ 2/(I.absNorm:ℝ)))
      (by positivity : 0 ≤ J * (I.absNorm:ℝ)^(ζ/8))
    have hsplit : (I.absNorm:ℝ)^(-(ζ/2)) *
        (2/(I.absNorm:ℝ)) * (J * (I.absNorm:ℝ)^(ζ/8)) =
        2*J*((I.absNorm:ℝ)^(-(ζ/8)) * (I.absNorm:ℝ)^(-1-ζ/4)) := by
      let P : ℝ := I.absNorm
      change P^(-(ζ/2)) * (2/P) * (J * P^(ζ/8)) = 2*J*(P^(-(ζ/8)) * P^(-1-ζ/4))
      calc
        _ = 2*J*((P^(-(ζ/2)) * P^(ζ/8)) * P^(-1:ℝ)) := by rw [rpow_neg_one]; ring
        _ = _ := by rw [← rpow_add hn, ← rpow_add hn, ← rpow_add hn]; congr 2; ring
    refine hfirst.trans ?_
    have hcentral := congrArg ((K+1)*·) hsplit
    simp only [← mul_assoc] at hcentral
    simp only [← mul_assoc]
    rw [hcentral]
    have hpow := rpow_le_rpow_of_nonpos
      (by exact_mod_cast (show 0 < R by omega) : 0 < (R:ℝ))
      (hA I hI).2 (by linarith : -(ζ/8) ≤ 0)
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (by positivity : 0 ≤ (I.absNorm:ℝ)^(-1-ζ/4)))
      (by positivity : 0 ≤ (K+1)*2*J))
  linarith only [he,hsmall]

def correction (I : Ideal O) (p : Prop) := 1 + hit p * (2/(I.absNorm:ℝ))

lemma correction_nonneg (I : Ideal O) (p : Prop) : 0 ≤ correction I p := by
  unfold correction
  positivity [hit_nonneg p]

theorem averaged_correction {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∀ᶠ R : ℕ in atTop, ∀ D : ℕ, 0 < D →
      ∀ {W : Type} [Fintype W] [Nonempty W], ∀ p : Ideal O → W → Prop,
      (∀ I ∈ extra (mainModulus R) D, (𝔼 w, hit (p I w)) ≤
        (poweredOrder (exponent R) I : ℝ)⁻¹) →
      (𝔼 w, ∏ I ∈ extra (mainModulus R) D, correction I (p I w)) ≤ 1 + 3*e := by
  have hu : 0 < e/16 := by positivity
  obtain ⟨ζ,hζ,hord⟩ := mainModulus_order_loss hu
  filter_upwards [hord,exceptional_mass hu,good_overlap he (K:=0) le_rfl
    (show 0 < 2*ζ from mul_pos zero_lt_two hζ.1)] with R hR hbad hgood
  intro D hD W hf hn p hp
  let A := extra (mainModulus R) D
  let G := A.filter (Sieve.goodAt R ζ)
  let E := A.filter (fun I => ¬ Sieve.goodAt R ζ I)
  have hG : (𝔼 w : W, ∏ I ∈ G, correction I (p I w)) ≤ 1+e := by
    apply hgood G (fun I hI => ⟨extra_prime hD _ (mem_filter.mp hI).1,
      (extra_large hD (mem_filter.mp hI).1).le⟩) univ univ_nonempty
    intro I hI
    obtain ⟨hIA,_,_,hg⟩ := mem_filter.mp hI
    rw [zero_add,one_mul,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
      rpow_neg (by positivity)]
    apply (hp I hIA).trans
    exact inv_anti₀ (rpow_pos_of_pos (Sieve.norm_pos (extra_prime hD _ hIA)) _) hg
  have hE (w : W) : (∏ I ∈ E, correction I (p I w)) ≤ 1+e := by
    refine (prod_le_prod₀ (fun I _ => correction_nonneg I (p I w)) (fun I _ =>
      show correction I (p I w) ≤ 1 + 2/(I.absNorm:ℝ) from add_le_add le_rfl
          (mul_le_of_le_one_left (by positivity) (hit_le_one _)))).trans ?_
    refine (Sieve.singular_exp (by norm_num : (0:ℝ) ≤ 2) E).trans ?_
    refine (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbad ζ hR D hD) (by norm_num))).trans ?_
    apply (le_log_iff_exp_le (by positivity : 0 < 1+e)).mp
    have h := log_le_sub_one_of_pos (by positivity : 0 < (1+e)⁻¹)
    rw [log_inv] at h
    have hl : 1/(1+e) ≤ 1-e/4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [one_div] at hl
    linarith
  have hsplit (w : W) : (∏ I ∈ A, correction I (p I w)) ≤
      (1+e)*(∏ I ∈ G, correction I (p I w)) := by
    rw [← prod_filter_mul_prod_filter_not A (Sieve.goodAt R ζ), mul_comm]
    exact mul_le_mul_of_nonneg_right (hE w) (prod_nonneg (fun I _ => correction_nonneg _ _))
  refine (expect_le_expect (s:=univ) (fun w _ => hsplit w)).trans ?_
  rw [← mul_expect]
  exact (mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ 1+e)).trans (by nlinarith)

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Exact local moments for the translates of a unit fibre. The CRT
factorization adapts LiftEstimate from dhw1225's cubic discriminant
81 proof (Goldbach-Proofs, 2e79e8c715) under the Apache License,
Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

def three (b c : O ⧸ I) : ℝ :=
  1 - (excluded ![0,b,c] : ℝ) / (I.absNorm:ℝ)

lemma mean_three [Fintype (O ⧸ I)] (b c : O ⧸ I) :
    (𝔼 v : O ⧸ I, hit (v ≠ 0) * (hit (v+b ≠ 0) * hit (v+c ≠ 0))) = three b c := by
  have he (v : O ⧸ I) :
      (∀ i, v + ![0,b,c] i ≠ 0) ↔ v ≠ 0 ∧ v + b ≠ 0 ∧ v + c ≠ 0 := by
    simp [Fin.forall_fin_succ]
  simpa only [he,hit_and,quotient_norm,three] using avoid_mean ![0,b,c]

lemma three_nonneg (h : 4 ≤ I.absNorm) (b c : O ⧸ I) : 0 ≤ three b c := by
  have hh : excluded ![0,b,c] ≤ 3 := by simpa using excluded_le ![0,b,c]
  unfold three
  apply sub_nonneg.mpr
  have hi : 0 < I.absNorm := by omega
  exact (div_le_one (by positivity)).mpr (by exact_mod_cast (show excluded ![0,b,c] ≤ I.absNorm by omega))

lemma zero_mul_unit {A : Type} [CommRing A] (b : A) (u : Aˣ) :
    b * u.val = 0 ↔ b = 0 := by
  exact ⟨fun he => u.isUnit.mul_left_injective (by change b * u.val = 0 * u.val; rw [he,zero_mul]),fun he => by rw [he];simp⟩

lemma three_bound (hp : Prime I) (h : 4 ≤ I.absNorm) (z : O ⧸ I) (b c : (O ⧸ I)ˣ) :
    (1 - 1/(I.absNorm:ℝ)) * three (z*b.val) (z*c.val) ≤
      (if z = 0 then 1 - 1/(I.absNorm:ℝ) else 1 - 2/(I.absNorm:ℝ))^2 *
        correction I (b=c) := by
  let _ : I.IsPrime := Ideal.isPrime_of_prime hp
  have ht : (4:ℝ) ≤ I.absNorm := by exact_mod_cast h
  have hi := Sieve.norm_pos hp
  have hv : 1 ≤ correction I (b=c) :=
    le_add_of_nonneg_right (mul_nonneg (hit_nonneg _) (by positivity))
  by_cases hz : z = 0
  · rw [ite_eq_left hz,hz,zero_mul,zero_mul]
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hv)
    have hn : Set.range (![0,0,0] : Fin 3 → O ⧸ I) = {0} := by
      have he : (![0,0,0] : Fin 3 → O ⧸ I) = 0 := by funext i;fin_cases i <;> rfl
      simp [he]
    rw [three,excluded,hn]
    simp [sq]
  rw [ite_eq_right hz]
  have hb : z*b.val ≠ 0 := (zero_mul_unit z b).not.mpr hz
  have hc : z*c.val ≠ 0 := (zero_mul_unit z c).not.mpr hz
  have h₂ : 0 < 1 - 2/(I.absNorm:ℝ) := sub_pos.mpr ((div_lt_one hi).mpr (by linarith))
  by_cases he : b = c
  · subst c
    rw [correction,hit_yes rfl,one_mul]
    have hr : Set.range ![0,z*b.val,z*b.val] = Set.range ![0,z*b.val] := by
      ext v
      simp
    have hinj : Function.Injective ![0,z*b.val] := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hb,Ne.symm hb]
    have hcard : excluded ![0,z*b.val,z*b.val] = 2 := by
      rw [excluded,hr,← excluded,excluded_eq hinj]
      simp
    rw [three,hcard,Nat.cast_ofNat,sq (_:ℝ),mul_assoc,mul_comm (1-1/(I.absNorm:ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ h₂.le
    field_simp
    linarith
  have hne : z*b.val ≠ z*c.val := fun e => he (Units.ext (mul_left_cancel₀ hz e))
  have hinj : Function.Injective ![0,z*b.val,z*c.val] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hb,hc,Ne.symm hb,Ne.symm hc,hne,Ne.symm hne]
  refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) hv)
  rw [three,excluded_eq hinj,Fintype.card_fin]
  norm_num
  field_simp
  nlinarith

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Lifting translates at fixed residues. The expectation formula adapts
LiftEstimate from dhw1225's cubic discriminant 81 proof (Goldbach-Proofs,
2e79e8c715) under the Apache License, Version 2.0,
https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

def clear (M D : ℕ) (y : Residue.Ring D) : Prop :=
  ∀ I : ↥(extra M D), project D I.val y ≠ 0

def couple (M D : ℕ) (s : Residue.Ring D) : ℝ :=
  ∏ I ∈ extra M D, extraCost D s I

def triple (M D : ℕ) (s t : Residue.Ring D) : ℝ :=
  ∏ I ∈ extra M D, three (project D I s) (project D I t)

variable [Fintype (Residue.Ring D)]

lemma lifted_mean (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x)
    (g : ∀ I : Ideal O, (O ⧸ I) → ℝ) (m : Ideal O → ℝ)
    (hg : ∀ I ∈ extra M D, ∀ [Fintype (O ⧸ I)],
      (𝔼 v : O ⧸ I, hit (v ≠ 0) * g I v) = m I) :
    (𝔼 y : Residue.Ring D, hit (y ∈ lifts h x) *
      ∏ I ∈ extra M D, g I (project D I y)) =
        (∏ I ∈ extra M D, m I) / (M:ℝ)^6 := by
  let _ : NeZero M := ⟨(Nat.pos_of_dvd_of_pos h hd).ne'⟩
  let _ := Residue.finite M
  let _ := Fintype.ofFinite (Residue.Ring M)
  let _ : ∀ I : ↥(extra M D), Fintype (O ⧸ I.val) :=
    Sieve.residueFintype fun _ hi => extra_prime hd M hi
  let f := fun (I : ↥(extra M D)) (v : O ⧸ I.val) => hit (v ≠ 0) * g I.val v
  let F := fun z : Residue.Ring M × Residues (extra M D) =>
    hit (z.1 = x) * ∏ I, f I (z.2 I)
  have hh (y : Residue.Ring D) :
      hit (y ∈ lifts h x) * (∏ I ∈ extra M D, g I (project D I y)) = F (levels h y) := by
    change _ = hit (down h y = x) * ∏ I : ↥(extra M D), f I (project D I.val y)
    rw [mem_lifts,hit_and]
    by_cases hy : down h y = x
    · rw [hit_yes hy,one_mul,one_mul,extra_unit_iff hd h y (hy.symm ▸ hx),hit_all]
      unfold f
      rw [prod_mul_distrib,prod_coe_sort (extra M D) (fun I => g I (project D I y))]
    simp only [hit_no hy,zero_mul]
  simp_rw [hh]
  rw [mean_add_image (levels h) (levels_onto hd h) F,mean_prod]
  unfold F
  simp only [← mul_expect,← expect_mul]
  rw [mean_hit_eq_const x,← Nat.card_eq_fintype_card,Residue.ring_card,Nat.cast_pow,
    mean_pi f,div_eq_mul_inv,mul_comm]
  rw [← prod_coe_sort (extra M D) m]
  exact congrArg (· * _) (prod_congr rfl fun I _ => hg I.val I.property)

omit [Fintype (Residue.Ring D)] in
lemma clear_product (s y : Residue.Ring D) :
    hit (clear M D (y+s)) =
      ∏ I ∈ extra M D, hit (project D I y + project D I s ≠ 0) := by
  rw [clear,hit_all,← prod_coe_sort (extra M D)
    (fun I => hit (project D I y + project D I s ≠ 0))]
  exact prod_congr rfl fun I _ => by rw [map_add]

lemma first (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) (s : Residue.Ring D) :
    (𝔼 y, hit (y ∈ lifts h x) * hit (clear M D (y+s))) = couple M D s / (M:ℝ)^6 := by
  simp_rw [clear_product]
  exact lifted_mean hd h hx (fun I v => hit (v + project D I s ≠ 0)) (extraCost D s)
    (fun I _ _ => by simp only [← hit_and];exact extra_cost_mean _ _ _)

lemma second (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) (s t : Residue.Ring D) :
    (𝔼 y, hit (y ∈ lifts h x) * (hit (clear M D (y+s)) * hit (clear M D (y+t)))) =
      triple M D s t / (M:ℝ)^6 := by
  simp_rw [clear_product,← prod_mul_distrib]
  exact lifted_mean hd h hx
    (fun I v => hit (v+project D I s ≠ 0) * hit (v+project D I t ≠ 0))
    (fun I => three (project D I s) (project D I t)) (fun _ _ _ => mean_three _ _)

lemma zeroth (hd : 0 < D) (h : M ∣ D) (hx : IsUnit x) :
    (𝔼 y : Residue.Ring D, hit (y ∈ lifts h x)) = primeDensity (extra M D) / (M:ℝ)^6 := by
  let _ : NeZero D := ⟨hd.ne'⟩
  rw [mean_hit,← Nat.card_eq_fintype_card,Residue.ring_card,Nat.cast_pow]
  exact lifts_card_rate hd h hx

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Randomize a displacement by powers which preserve its residue
at the chosen coarser modulus. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer

theorem refines (R S : ℕ) (h : exponent R ∣ exponent S) :
    mainModulus R ∣ mainModulus S := by
  unfold Cubic81.Orders.mainModulus Cubic81.Orders.unitModulus
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hp,hp'⟩ := (Cubic81.Orders.mem_periodPrimes (exponent_pos R)).mp hp
  refine (Cubic81.Orders.mem_periodPrimes (exponent_pos S)).mpr ⟨hp,?_⟩
  rw [Cubic81.Orders.poweredOrder_eq_one_iff] at hp' ⊢
  intro u
  obtain ⟨a,ha⟩ := h
  rw [ha,pow_mul,map_pow,hp' u,one_pow]

theorem refines_late (R : ℕ) :
    ∀ᶠ S : ℕ in atTop, mainModulus R ∣ mainModulus S := by
  filter_upwards [eventually_ge_atTop (exponent R)] with S h
  exact refines R S (dvd_exponent (exponent_pos R) h)

lemma mean_mul_image {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B] (f : A →* B)
    (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 b, g b := by
  have h (b : B) : (𝔼 a, g (b * f a)) = 𝔼 a, g (f a) := by
    obtain ⟨x,rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.mulLeft x) _ _ fun a => by simp
  have k (a : A) : (𝔼 b, g (b * f a)) = 𝔼 b, g b :=
    Fintype.expect_equiv (Equiv.mulRight (f a)) _ _ fun _ => rfl
  calc
    _ = 𝔼 b, 𝔼 a, g (b * f a) := by simp only [h, Fintype.expect_const]
    _ = 𝔼 b, g b := by rw [expect_comm]; simp only [k, Fintype.expect_const]

lemma uniform_fibre {A B : Type} [Group A] [Group B] [Fintype A] (f : A →* B) (a : A) :
    (𝔼 b, hit (f a = f b)) = (Nat.card f.range:ℝ)⁻¹ := by
  let g : A →* f.range := f.rangeRestrict
  have hg : Function.Surjective g := by
    rintro ⟨_,b,rfl⟩
    exact ⟨b,rfl⟩
  let _ := Finite.of_surjective g hg
  let _ := Fintype.ofFinite f.range
  have he (b : A) : f a = f b ↔ g b = g a := by
    rw [eq_comm]
    exact ⟨fun hh => Subtype.ext hh,fun hh => congrArg Subtype.val hh⟩
  simp_rw [he]
  rw [mean_mul_image g hg (fun x => hit (x = g a)),mean_hit_eq_const,Nat.card_eq_fintype_card]

variable {E : ℕ} [NeZero E] (he : 2 ∣ E)
    (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)

def roll (n : ℕ) : Label E →* (Residue.Ring D)ˣ :=
  (labelUnit E he (modulus D) hd).comp (powMonoidHom n)

def rollAt (n : ℕ) (I : Ideal O) : Label E →* (O ⧸ I)ˣ :=
  (downLabel he hd I).comp (powMonoidHom n)

omit [NeZero E] in
theorem rollAt_apply (hi : modulus D ≤ I) (n : ℕ) (u : Expo) :
    rollAt he hd n I (labelMap E u) = poweredResidue n I u := by
  rw [rollAt,MonoidHom.comp_apply,powMonoidHom_apply,← map_pow,
    downLabel_apply he hd hi,poweredResidue_apply]

theorem rollAt_card (hi : modulus D ≤ I) (n : ℕ) (a : Label E) :
    (𝔼 b, hit (rollAt he hd n I a = rollAt he hd n I b)) = (poweredOrder n I:ℝ)⁻¹ := by
  have h : (rollAt he hd n I).range = (poweredResidue n I).range := by
    ext v
    constructor
    · rintro ⟨b,rfl⟩
      obtain ⟨u,rfl⟩ := labelMap_surjective E b
      exact ⟨u,(rollAt_apply he hd hi n u).symm⟩
    · rintro ⟨u,rfl⟩
      exact ⟨_,rollAt_apply he hd hi n u⟩
  rw [uniform_fibre,h,poweredOrder]

omit [NeZero E] in
theorem project_roll (hD : 0 < D) (hi : I ∈ primesAbove D) (n : ℕ) (s : Residue.Ring D)
    (a : Label E) :
    project D I (s * (roll he hd n a : Residue.Ring D)) =
      project D I s * (rollAt he hd n I a : O ⧸ I) := by
  rw [project_eq hD hi,project_eq hD hi,map_mul,rollAt,downLabel,dite_eq_left (above_le hD hi)]
  rfl

omit [NeZero E] in
theorem down_roll {R : ℕ} (h : mainModulus R ∣ D) (a : Label E) :
    down h (roll he hd (exponent R) a : Residue.Ring D) = 1 := by
  obtain ⟨u,rfl⟩ := labelMap_surjective E a
  rw [roll,MonoidHom.comp_apply,powMonoidHom_apply,← map_pow,labelUnit_apply,residueUnit_val,
    down,Ideal.Quotient.factor_mk,← residueUnit_val,powers R]
  rfl

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Normalize the second moment using the exact two-point factor.
The lower comparison with the square of the prime density adapts
UnitPrimes from dhw1225's cubic discriminant 81 proof (Goldbach-Proofs,
2e79e8c715) under the Apache License, Version 2.0,
https://www.apache.org/licenses/LICENSE-2.0 -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer

lemma couple_move (hD : 0 < D) (s : Residue.Ring D) (v : (Residue.Ring D)ˣ) :
    couple M D (s * v.val) = couple M D s := by
  apply prod_congr rfl
  intro I hi
  have hI := (mem_sdiff.mp hi).1
  have he : project D I (s*v.val) = 0 ↔ project D I s = 0 := by
    rw [project_eq hD hI,project_eq hD hI,map_mul]
    exact zero_mul_unit _ (Units.map (Ideal.Quotient.factor (above_le hD hI)).toMonoidHom v)
  unfold extraCost
  simp only [he]

lemma couple_neg (hD : 0 < D) (s : Residue.Ring D) :
    couple M D (-s) = couple M D s := by
  simpa using couple_move (M:=M) hD s (-1)

lemma extraCost_pos (hD : 0 < D) (s : Residue.Ring D) (hi : I ∈ extra M D) :
    0 < extraCost D s I := by
  have hp := extra_prime hD _ hi
  have ht : (3:ℝ) ≤ I.absNorm := by
    exact_mod_cast prime_absNorm_ge_three (Ideal.isPrime_of_prime hp) hp.ne_zero
  unfold extraCost
  split <;> apply sub_pos.mpr <;> apply (div_lt_one (Sieve.norm_pos hp)).mpr <;> linarith

lemma couple_pos (hD : 0 < D) (M : ℕ) (s : Residue.Ring D) : 0 < couple M D s :=
  prod_pos fun _ hi => extraCost_pos hD s hi

lemma couple_lower (hD : 0 < D) (M : ℕ) (s : Residue.Ring D) :
    primeDensity (extra M D)^2 / Real.exp (3 * squareCost) ≤ couple M D s := by
  have hp (I : Ideal O) (hi : I ∈ extra M D) := extra_prime hD M hi
  rw [primeDensity,← prod_pow,div_le_iff₀ (Real.exp_pos _)]
  have he : Real.exp (∑ I ∈ extra M D, 3 * (1/(I.absNorm:ℝ)^2)) ≤
      Real.exp (3 * squareCost) := by
    rw [← mul_sum]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (Sieve.prime_weight_inv_sq hp)
      (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (couple_pos hD M s).le)
  rw [couple,Real.exp_sum,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_
  intro I hi
  have ht : (3:ℝ) ≤ I.absNorm := by
    exact_mod_cast prime_absNorm_ge_three (Ideal.isPrime_of_prime (hp I hi)) (hp I hi).ne_zero
  unfold extraCost
  split <;> apply lower_two ht <;> norm_num

variable {R E : ℕ} (he : 2 ∣ E) (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)

def drift (n : ℕ) (s : Residue.Ring D) (a : Label E) := s * (roll he hd n a : Residue.Ring D)

lemma triple_le (hD : 0 < D) (hR : 4 ≤ R) (s : Residue.Ring D) (a b : Label E) :
    primeDensity (extra (mainModulus R) D) *
      triple (mainModulus R) D (drift he hd (exponent R) s a) (drift he hd (exponent R) s b) ≤
        couple (mainModulus R) D s ^ 2 *
          ∏ I ∈ extra (mainModulus R) D,
            correction I (rollAt he hd (exponent R) I a = rollAt he hd (exponent R) I b) := by
  have hsize (I : Ideal O) (hi : I ∈ extra (mainModulus R) D) : 4 ≤ I.absNorm := by
    exact hR.trans (Nat.cast_le (α:=ℝ) |>.mp (extra_large hD hi).le)
  rw [primeDensity,triple,couple,← prod_pow,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun I hi => mul_nonneg (Sieve.factor_pos (extra_prime hD _ hi)).le
      (three_nonneg (hsize I hi) _ _)
  intro I hi
  have hi' := (mem_sdiff.mp hi).1
  rw [drift,drift,project_roll he hd hD hi',project_roll he hd hD hi']
  exact three_bound (extra_prime hD _ hi) (hsize I hi) _ _ _

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Uniform comparison with the density on a coarse fibre. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer

lemma biased {Y : Type} [Fintype Y] (g F w : Y → ℝ)
    (hg : ∀ y, 0 ≤ g y) (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) 1)
    {q c b e : ℝ} (hq : 0 < q) (hc : 0 < c) (he : 0 < e)
    (h₀ : c * (𝔼 y, g y) = q*b) (h₁ : (𝔼 y, g y * F y) = b)
    (h₂ : q * (𝔼 y, g y * (F y)^2) ≤ (1+e^2)*c*b) :
    q * (𝔼 y, g y * w y * F y) ≤ c * (𝔼 y, g y * w y) + e*q*b := by
  have hs (y : Y) :
      2*e*c * (q*(g y*w y*F y) - c*(g y*w y)) ≤
        q*(q*(g y*(F y)^2)) - 2*c*q*(g y*F y) + (1+e^2)*c*(c*g y) := by
    have hv : (w y)^2 ≤ 1 := by nlinarith [(hw y).1,(hw y).2]
    linarith only [mul_nonneg (hg y) (sq_nonneg (q*F y-c-e*c*w y)),
      mul_nonneg (mul_nonneg (hg y) (sq_nonneg (e*c))) (sub_nonneg.mpr hv)]
  have hp := expect_le_expect (s:=univ) fun y _ => hs y
  simp only [← mul_expect,expect_add_distrib,expect_sub_distrib] at hp
  rw [h₀,h₁] at hp
  apply le_of_mul_le_mul_left _ (show 0 < 2*e*c by positivity)
  linarith only [hp,mul_le_mul_of_nonneg_left h₂ hq.le]

def Accurate (R : ℕ) (e : ℝ) : Prop :=
  4 ≤ R ∧ ∀ D : ℕ, 0 < D →
      ∀ {W : Type} [Fintype W] [Nonempty W], ∀ p : Ideal O → W → Prop,
      (∀ I ∈ extra (mainModulus R) D, (𝔼 w, hit (p I w)) ≤
        (poweredOrder (exponent R) I : ℝ)⁻¹) →
      (𝔼 w, ∏ I ∈ extra (mainModulus R) D, correction I (p I w)) ≤ 1 + e^2

theorem accurate_late {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    ∀ᶠ R : ℕ in atTop, Accurate R e := by
  filter_upwards [eventually_ge_atTop 4,
    averaged_correction (show 0 < e^2/3 by positivity) (by nlinarith)] with R hR h
  refine ⟨hR,?_⟩
  simpa only [mul_div_cancel₀ _ (by norm_num : (3:ℝ) ≠ 0)] using h

variable {R E : ℕ} [NeZero E] (he : 2 ∣ E)
  (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)
  {e : ℝ} {x₀ : Residue.Ring (mainModulus R)}

def exposure (R : ℕ) (s y : Residue.Ring D) : ℝ :=
  𝔼 a : Label E, hit (clear (mainModulus R) D (y+drift he hd (exponent R) s a))

variable [Fintype (Residue.Ring D)]

theorem exposure_mean (hD : 0 < D) (h : mainModulus R ∣ D) (hx : IsUnit x₀)
    (s : Residue.Ring D) :
    (𝔼 y, hit (y ∈ lifts h x₀) * exposure he hd R s y) =
      couple (mainModulus R) D s / (mainModulus R:ℝ)^6 := by
  unfold exposure
  simp only [mul_expect]
  rw [expect_comm]
  simp only [first hD h hx,drift,couple_move hD,Fintype.expect_const]

theorem second_identity (hD : 0 < D) (h : mainModulus R ∣ D) (hx : IsUnit x₀)
    (s : Residue.Ring D) :
    (𝔼 y, hit (y ∈ lifts h x₀) * (exposure he hd R s y)^2) =
      (𝔼 a, 𝔼 b, triple (mainModulus R) D (drift he hd (exponent R) s a)
        (drift he hd (exponent R) s b)) / (mainModulus R:ℝ)^6 := by
  unfold exposure
  simp only [sq (_:ℝ),mul_expect,expect_mul]
  rw [expect_comm]
  simp_rw [expect_comm (s:= (univ : Finset (Residue.Ring D))) (t:= (univ : Finset (Label E)))]
  simp only [second hD h hx,expect_div]
  rw [expect_comm]

theorem exposure_second (hD : 0 < D) (h : mainModulus R ∣ D) (hx : IsUnit x₀)
    (s : Residue.Ring D) (hacc : Accurate R e) :
    primeDensity (extra (mainModulus R) D) *
        (𝔼 y, hit (y ∈ lifts h x₀) * (exposure he hd R s y)^2) ≤
      (1+e^2)*couple (mainModulus R) D s*(couple (mainModulus R) D s / (mainModulus R:ℝ)^6) := by
  rw [second_identity he hd hD h hx,← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_expect]
  refine le_trans (expect_le_expect (g:=fun _ => (1+e^2)*couple (mainModulus R) D s*
    couple (mainModulus R) D s) ?_) (le_of_eq (Fintype.expect_const _))
  intro a _
  rw [mul_expect]
  refine (expect_le_expect (fun b _ => triple_le he hd hD hacc.1 s a b)).trans ?_
  rw [← mul_expect]
  have hp := hacc.2 D hD (fun I b =>
    rollAt he hd (exponent R) I a = rollAt he hd (exponent R) I b) (fun I hi =>
      (rollAt_card he hd (above_le hD (mem_sdiff.mp hi).1) _ a).le)
  exact (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_eq (by ring)

theorem exposure_bound (hD : 0 < D) (h : mainModulus R ∣ D) (hx : IsUnit x₀)
    (s : Residue.Ring D) (hacc : Accurate R e) (he₀ : 0 < e)
    (w : Residue.Ring D → ℝ) (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 y, hit (y ∈ lifts h x₀) * w y * exposure he hd R s y) ≤
      (couple (mainModulus R) D s / (mainModulus R:ℝ)^6) *
      ((𝔼 y ∈ lifts h x₀, w y) + e) := by
  let q := primeDensity (extra (mainModulus R) D)
  let c := couple (mainModulus R) D s
  have hq : 0 < q := Sieve.primeDensity_pos (fun _ hi => extra_prime hD _ hi)
  have hc : 0 < c := couple_pos hD _ _
  have hz := zeroth hD h hx
  have h₀ : c * (𝔼 y, hit (y ∈ lifts h x₀)) = q * (c / (mainModulus R:ℝ)^6) := by
    rw [hz]
    unfold q
    ring
  have hv := biased (fun y => hit (y ∈ lifts h x₀)) (exposure he hd R s) w
    (fun y => hit_nonneg _) hw hq hc he₀ h₀ (exposure_mean he hd hD h hx s)
    (exposure_second he hd hD h hx s hacc)
  have heq : (𝔼 y, hit (y ∈ lifts h x₀) * w y) =
      (𝔼 y, hit (y ∈ lifts h x₀)) * (𝔼 y ∈ lifts h x₀, w y) := by
    have hh : (0:ℝ) < (lifts h x₀).card := by
      exact_mod_cast (lifts_nonempty hD h hx).card_pos
    simp only [sum_hit,expect_eq_sum_div_card,card_univ,hit_mul,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    field_simp
  rw [heq,← mul_assoc,h₀] at hv
  apply le_of_mul_le_mul_left _ hq
  refine hv.trans_eq ?_
  dsimp [c]
  ring

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- A pair of coarse classes, split into unit classes at a finer level. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer

variable [Fintype (Residue.Ring D)] {x' : Residue.Ring M}

def vertices (h : M ∣ D) (x x' : Residue.Ring M) :=
  lifts h x ∪ lifts h x'

lemma vertices_mem {h : M ∣ D} {y : Residue.Ring D} :
    y ∈ vertices h x x' ↔ IsUnit y ∧ (down h y = x ∨ down h y = x') := by
  simp only [vertices,mem_union,mem_lifts]
  tauto

lemma vertices_unit {h : M ∣ D} {y : Residue.Ring D} (hy : y ∈ vertices h x x') :
    IsUnit y := (vertices_mem.mp hy).1

def flow (S : Finset (Residue.Ring D)) (s : Residue.Ring D) (w : Residue.Ring D → ℝ) :=
  𝔼 y, hit (y ∈ S) * w y * hit (y+s ∈ S)

def stream (h : M ∣ D) (x x' : Residue.Ring M) (s : Residue.Ring D)
    (w : Residue.Ring D → ℝ) :=
  hit (down h s = x'-x) * 𝔼 y, hit (y ∈ lifts h x) * w y * hit (clear M D (y+s))

lemma stream_eq (hD : 0 < D) (h : M ∣ D) (hx' : IsUnit x') (s : Residue.Ring D)
    (w : Residue.Ring D → ℝ) :
    stream h x x' s w = 𝔼 y, hit (y ∈ lifts h x) * w y * hit (y+s ∈ lifts h x') := by
  rw [stream,mul_expect]
  refine expect_congr rfl fun y _ => ?_
  by_cases hy : y ∈ lifts h x
  · have he : down h (y+s) = x' ↔ down h s = x'-x := by
      rw [map_add,(mem_lifts.mp hy).1,eq_sub_iff_add_eq,add_comm]
    by_cases hs : down h s = x'-x
    · have hl := he.mpr hs
      rw [mem_lifts (y:=y+s),and_iff_right hl,hit_yes hs,one_mul,
        extra_unit_iff hD h (y+s) (hl.symm ▸ hx')]
      rfl
    have hno : y+s ∉ lifts h x' := fun hu => hs (he.mp (mem_lifts.mp hu).1)
    rw [hit_no hs,hit_no hno,zero_mul,mul_zero]
  simp only [hit_no hy,zero_mul,mul_zero]

lemma flow_eq (hD : 0 < D) (h : M ∣ D) (hx : IsUnit x) (hx' : IsUnit x')
    (hne : x ≠ x') {s : Residue.Ring D} (hs : down h s ≠ 0) (w : Residue.Ring D → ℝ) :
    flow (vertices h x x') s w = stream h x x' s w + stream h x' x s w := by
  rw [flow,stream_eq hD h hx',stream_eq hD h hx,← expect_add_distrib]
  refine expect_congr rfl fun y _ => ?_
  have hself (b : Residue.Ring M) (hy : y ∈ lifts h b) : y+s ∉ lifts h b := by
    intro h'
    have he := (mem_lifts.mp h').1
    rw [map_add,(mem_lifts.mp hy).1] at he
    exact hs (add_eq_left.mp he)
  simp only [vertices,mem_union]
  by_cases hy : y ∈ lifts h x
  · have hn : y ∉ lifts h x' := fun h' =>
      hne ((mem_lifts.mp hy).1.symm.trans (mem_lifts.mp h').1)
    simp [hy,hn,hself x hy,hit]
  by_cases hy' : y ∈ lifts h x'
  · simp [hy,hy',hself x' hy',hit]
  simp [hy,hy',hit]

lemma flow_one (hD : 0 < D) (h : M ∣ D) (hx : IsUnit x) (hx' : IsUnit x')
    (hne : x ≠ x') {s : Residue.Ring D} (hs : down h s ≠ 0) :
    flow (vertices h x x') s 1 =
      (hit (down h s = x'-x)+hit (down h s = x-x')) * (couple M D s / (M:ℝ)^6) := by
  rw [flow_eq hD h hx hx' hne hs]
  simp only [stream,Pi.one_apply,mul_one,first hD h hx,first hD h hx',add_mul]

variable {R E : ℕ} [NeZero E] (he : 2 ∣ E)
  (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)
  {e : ℝ} {u v : Residue.Ring (mainModulus R)}

omit [NeZero E] [Fintype (Residue.Ring D)] in
lemma down_drift (h : mainModulus R ∣ D) (s : Residue.Ring D) (b : Label E) :
    down h (drift he hd (exponent R) s b) = down h s := by
  rw [drift,map_mul,down_roll he hd h,mul_one]

theorem stream_bound (hD : 0 < D) (h : mainModulus R ∣ D) (hu : IsUnit u)
    (v : Residue.Ring (mainModulus R)) (s : Residue.Ring D)
    (hacc : Accurate R e) (he₀ : 0 < e) (w : Residue.Ring D → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 b, stream h u v (drift he hd (exponent R) s b) w) ≤
      hit (down h s = v-u) * ((couple (mainModulus R) D s / (mainModulus R:ℝ)^6) *
        ((𝔼 y ∈ lifts h u, w y) + e)) := by
  simp only [stream,down_drift he hd h,← mul_expect]
  refine mul_le_mul_of_nonneg_left ?_ (hit_nonneg _)
  rw [expect_comm]
  simp_rw [← mul_expect]
  exact exposure_bound he hd hD h hu s hacc he₀ w hw

theorem balanced_flow (hD : 0 < D) (h : mainModulus R ∣ D) (hu : IsUnit u) (hv : IsUnit v)
    (hne : u ≠ v) {s : Residue.Ring D} (hs : down h s ≠ 0)
    (hacc : Accurate R e) (he₀ : 0 < e) (w : Residue.Ring D → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) 1) :
    (𝔼 b, (flow (vertices h u v) (drift he hd (exponent R) s b) w +
      flow (vertices h u v) (-(drift he hd (exponent R) s b)) w)) ≤
      flow (vertices h u v) s 1 *
        ((𝔼 y ∈ lifts h u, w y) + (𝔼 y ∈ lifts h v, w y) + 2*e) := by
  have hn : down h (-s) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr hs
  have ht (r : Residue.Ring D) (hr : down h r ≠ 0) (b : Label E) :
      down h (drift he hd (exponent R) r b) ≠ 0 := by rw [down_drift he hd h];exact hr
  have hneg (b : Label E) : -(drift he hd (exponent R) s b) = drift he hd (exponent R) (-s) b :=
    (neg_mul _ _).symm
  simp_rw [hneg,flow_eq hD h hu hv hne (ht s hs _),flow_eq hD h hu hv hne (ht (-s) hn _),
    expect_add_distrib]
  rw [flow_one hD h hu hv hne hs]
  refine (add_le_add
    (add_le_add (stream_bound he hd hD h hu v s hacc he₀ w hw)
      (stream_bound he hd hD h hv u s hacc he₀ w hw))
    (add_le_add (stream_bound he hd hD h hu v (-s) hacc he₀ w hw)
      (stream_bound he hd hD h hv u (-s) hacc he₀ w hw))).trans_eq ?_
  rw [map_neg,couple_neg hD,neg_eq_iff_eq_neg,neg_sub,neg_eq_iff_eq_neg,neg_sub]
  ring

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- Endpoint sums and the distribution of post owners. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer Net Net.Packing
variable [Fintype (Residue.Ring D)] [DecidableEq (Residue.Ring D)]

lemma flow_arcs (S : Finset (Residue.Ring D)) (s : Residue.Ring D) :
    Overlap.arcs S s = (Fintype.card (Residue.Ring D) : ℝ) * flow S s 1 := by
  have hh (y : Residue.Ring D) :
      hit (y ∈ S) * (1 : Residue.Ring D → ℝ) y * hit (y+s ∈ S) =
      hit (y ∈ Overlap.accept S s) := by
    simp only [Overlap.accept,mem_filter,Pi.one_apply,mul_one,hit_and]
  simp only [flow,hh,← mean_sum,sum_hit,Overlap.arcs]

lemma flow_pair (S : Finset (Residue.Ring D)) (s : Residue.Ring D) (w : Residue.Ring D → ℝ) :
    (Fintype.card (Residue.Ring D) : ℝ) * (flow S s w + flow S (-s) w) =
      ∑ y ∈ S, if y+s ∈ S then w y + w (y+s) else 0 := by
  have he : flow S (-s) w =
      𝔼 y, hit (y+s ∈ S) * w (y+s) * hit (y ∈ S) := by
    symm
    exact Fintype.expect_equiv (Equiv.addRight s) _ _ (fun y => by simp)
  rw [he, flow, ← expect_add_distrib, ← mean_sum]
  have hv (y : Residue.Ring D) :
      hit (y ∈ S) * w y * hit (y+s ∈ S) + hit (y+s ∈ S) * w (y+s) * hit (y ∈ S) =
      if y ∈ S then (if y+s ∈ S then w y + w (y+s) else 0) else 0 := by
    by_cases h : y ∈ S <;> by_cases h' : y+s ∈ S <;> simp [h,h',hit]
  simp only [hv,← sum_filter,filter_mem_eq_inter,univ_inter]

variable {H : Type} [Fintype H]

theorem total_flow (S : Finset (Residue.Ring D)) (u : H → Residue.Ring D) :
    degree S u = (Fintype.card (Residue.Ring D) : ℝ) * (𝔼 j, flow S (u j) 1) := by
  simp only [Overlap.degree_arcs,flow_arcs,mul_expect]

theorem post_flow (S : Finset (Residue.Ring D)) (u : H → Residue.Ring D)
    (w : Residue.Ring D → ℝ) :
    (∑ i ∈ posts S u, Net.Packing.share i * w (owner u i)) =
      (Fintype.card (Residue.Ring D) : ℝ) * (𝔼 j, (flow S (u j) w + flow S (-(u j)) w)) / 2 := by
  rw [mul_expect]
  simp_rw [flow_pair]
  rw [posts,sum_product,edges,sum_filter,sum_product,sum_comm,
    expect_eq_sum_div_card,card_univ,sum_div,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div,sum_div]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y+u j ∈ S
  · simp only [hy,ite_true,Fintype.sum_bool,Net.Packing.share,owner,endAt,Bool.false_eq_true,
      ite_false]
    ring
  · simp [hy]

variable {R E : ℕ} [NeZero E] (he : 2 ∣ E)
  (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)
  {e : ℝ} {u v : Residue.Ring (mainModulus R)}

omit [NeZero E] [Fintype (Residue.Ring D)] [DecidableEq (Residue.Ring D)] in
lemma displace_nonzero (h : mainModulus R ∣ D) {z : Triple}
    (hz : Residue.res (mainModulus R) z ≠ 0) (j : Label E) :
    down h (displace he hd z j) ≠ 0 := by
  rw [displace,map_mul,down_res]
  exact (zero_mul_unit _ (Units.map (down h).toMonoidHom
    (labelUnit E he (modulus D) hd j))).not.mpr hz

omit [Fintype (Residue.Ring D)] [DecidableEq (Residue.Ring D)] in
lemma roll_mean (f : Residue.Ring D → ℝ) (z : Triple) (n : ℕ) :
    (𝔼 j : Label E, 𝔼 b : Label E, f (drift he hd n (displace he hd z j) b)) =
    𝔼 j, f (displace he hd z j) := by
  rw [expect_comm]
  refine (expect_congr rfl (g:=fun _ => 𝔼 j, f (displace he hd z j)) ?_).trans
    (Fintype.expect_const _)
  intro b _
  refine Fintype.expect_equiv (Equiv.mulRight (b^n)) _ _ (fun j => ?_)
  simp [drift,displace,roll,mul_assoc]

theorem post_bound (hD : 0 < D) (h : mainModulus R ∣ D) (hu : IsUnit u) (hv : IsUnit v)
    (hne : u ≠ v) {z : Triple} (hz : Residue.res (mainModulus R) z ≠ 0)
    (hacc : Accurate R e) (he₀ : 0 < e) (w : Residue.Ring D → ℝ)
    (hw : ∀ y, w y ∈ Set.Icc (0:ℝ) 1) :
    (∑ i ∈ posts (vertices h u v) (displace he hd z),
      Net.Packing.share i * w (owner (displace he hd z) i)) ≤
      degree (vertices h u v) (displace he hd z) *
        (((𝔼 y ∈ lifts h u, w y) + (𝔼 y ∈ lifts h v, w y))/2 + e) := by
  rw [post_flow,total_flow]
  have hh := expect_le_expect (s:=univ) fun j _ =>
    balanced_flow he hd hD h hu hv hne (displace_nonzero he hd h hz j) hacc he₀ w hw
  rw [roll_mean he hd (fun s => flow (vertices h u v) s w + flow (vertices h u v) (-s) w) z,
    ← expect_mul] at hh
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Residue.Ring D)))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end NineCM.Matching
end

end

section

-- SPDX-License-Identifier: Apache-2.0
/- A fixed positive fraction for each chosen pair of coarse residues. -/

open Finset NumberField Filter Real
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Matching
open NineCM.Field Orders Supply Covers Semi
open Sieve (primeDensity Residues)
variable {D M : ℕ} {I : Ideal O} {x : Residue.Ring M}

open Fejer Net

def floorMass (M : ℕ) := (((M:ℝ)^6)^2 * Real.exp (3*squareCost) * proportion M ^ 2)⁻¹

lemma floorMass_pos (hm : 0 < M) : 0 < floorMass M := by
  have := proportion_pos hm
  unfold floorMass
  positivity

lemma couple_floor (hD : 0 < D) (h : M ∣ D) (s : Residue.Ring D) :
    floorMass M * proportion D ^ 2 ≤ ((M:ℝ)^6)⁻¹ * (couple M D s / (M:ℝ)^6) := by
  have hm := Nat.pos_of_dvd_of_pos h hD
  have hp := proportion_pos hm
  have he : proportion D = primeDensity (extra M D) * proportion M := phi_extra hD h
  rw [floorMass,he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (couple_lower hD M s) (by positivity)) (by positivity :
      0 ≤ ((M:ℝ)^6)⁻¹))
  apply le_of_eq
  field_simp

variable {E : ℕ} [NeZero E] (he : 2 ∣ E)
  (hd : ∀ a : Expo, residueUnit (modulus D) (a ^ E) = 1)

lemma label_match (hD : 0 < D) (h : M ∣ D) (z : Triple) (j : Label E) :
    ((M:ℝ)^6)⁻¹ ≤
      𝔼 a, hit (down h (displace he hd z a) = down h (displace he hd z j)) := by
  let _ : NeZero M := ⟨(Nat.pos_of_dvd_of_pos h hD).ne'⟩
  let _ := Residue.finite M
  let f : Label E →* (Residue.Ring M)ˣ :=
    (Units.map (down h).toMonoidHom).comp (labelUnit E he (modulus D) hd)
  have hf : Nat.card f.range ≤ M^6 := by
    rw [← Residue.ring_card M]
    exact Nat.card_le_card_of_injective (fun a : f.range => (a.val : Residue.Ring M))
      (fun _ _ he => Subtype.ext (Units.ext he))
  have hp : (0:ℝ) < Nat.card f.range := by exact_mod_cast Nat.card_pos
  refine (inv_anti₀ hp (show (Nat.card f.range:ℝ) ≤ (M:ℝ)^6 by exact_mod_cast hf)).trans ?_
  rw [← uniform_fibre f j]
  refine expect_le_expect fun a _ => hit_mono fun ha => ?_
  have ha' : down h (labelUnit E he (modulus D) hd j : Residue.Ring D) =
      down h (labelUnit E he (modulus D) hd a : Residue.Ring D) := congrArg Units.val ha
  rw [displace,displace,map_mul,map_mul,ha']

variable [Fintype (Residue.Ring D)] [DecidableEq (Residue.Ring D)] {x' : Residue.Ring M}

theorem degree_lower (hD : 0 < D) (h : M ∣ D) (hx : IsUnit x) (hx' : IsUnit x')
    (hne : x ≠ x') {z : Triple} (hz : Residue.res M z ≠ 0)
    (hh : ∃ j, down h (displace he hd z j) = x'-x) :
    floorMass M * (D:ℝ)^6 * proportion D ^ 2 ≤
      degree (vertices h x x') (displace he hd z) := by
  let _ : NeZero D := ⟨hD.ne'⟩
  obtain ⟨j,hj⟩ := hh
  rw [total_flow,← Nat.card_eq_fintype_card,Residue.ring_card,Nat.cast_pow,
    mul_comm (floorMass M),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv := label_match he hd hD h z j
  rw [hj] at hv
  refine (couple_floor hD h (Residue.res D z)).trans ?_
  refine (mul_le_mul_of_nonneg_right hv (div_nonneg
    (couple_pos hD M (Residue.res D z)).le (by positivity))).trans ?_
  rw [expect_mul]
  refine expect_le_expect fun a _ => ?_
  have hs : down h (displace he hd z a) ≠ 0 := by
    rw [displace,map_mul,down_res]
    exact (zero_mul_unit _ (Units.map (down h).toMonoidHom
      (labelUnit E he (modulus D) hd a))).not.mpr hz
  rw [flow_one hD h hx hx' hne hs,displace,couple_move hD]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hit_nonneg _))
    (div_nonneg (couple_pos hD _ _).le (by positivity))

end NineCM.Matching
end

end
