import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part012
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Ideal sums for the cubic field. The transfer argument and reciprocal bounds
are adapted from @zhengjieji, Seven.Part016–017, commit 108bb05fa, Apache-2.0.
-/

open NumberField CMGold Filter
open Seven (mertensCoeff mertens_nonprime_summable mertensCoeff_nonneg mertens_all_powers)
open scoped Classical
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field

lemma prime_weight_transfer {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ P ∈ A, f (Ideal.absNorm P)) ≤
      ∑ n ∈ A.image Ideal.absNorm, mertensCoeff K n * f n := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := Ideal.absNorm)
    (t := A.image Ideal.absNorm) (fun P h => Finset.mem_image_of_mem _ h)]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  obtain ⟨I,hI,hIn⟩ := Finset.mem_image.mp hn
  have h₂ : 2 ≤ n := hIn ▸ two_le_absNorm_of_prime (hp I hI)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [mertensCoeff, ite_eq_right (by omega : ¬n ≤ 1), le_div_iff₀ hl, ← nsmul_eq_mul,
    ← Finset.sum_const]
  let B := A.filter fun P => Ideal.absNorm P = n
  have hs : B ⊆ idealLayer K n := by
    intro P hP
    obtain ⟨hP,he⟩ := Finset.mem_filter.mp hP
    exact mem_idealLayer.mpr ⟨(hp P hP).ne_zero,he⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun P _ _ => vm_nonneg P))
  refine Finset.sum_le_sum fun P hP => ?_
  obtain ⟨hP,he⟩ := Finset.mem_filter.mp hP
  rw [vm_prime (hp P hP),he]

lemma prime_weight_inv_sq {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)^2) ≤ 4 * ∑' n : ℕ, 1/(n:ℝ)^2 := by
  apply (prime_weight_transfer hp (fun n => 1/(n:ℝ)^2) (by intros; positivity)).trans
  have hsum := (Real.summable_one_div_nat_pow.mpr (by decide : (1:ℕ)<2)).sum_le_tsum
    (A.image Ideal.absNorm) (fun _ _ => by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨I,hI,hIn⟩ := Finset.mem_image.mp hn
  have h₂ : 2 ≤ n := hIn ▸ two_le_absNorm_of_prime (hp I hI)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [mertensCoeff,ite_eq_right (by omega : ¬n ≤ 1),div_le_iff₀ hl]
  simpa only [deg_eq, Quartic5.Field.rank, Nat.cast_ofNat] using sum_idealLayer_vm_le (K := K) n

theorem higher_degree_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Y : ℕ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P ∧ ¬(Ideal.absNorm P).Prime ∧ Y < Ideal.absNorm P) →
      (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ ε := by
  let f : ℕ → ℝ := fun n => (if n.Prime then 0 else mertensCoeff K n) / n
  have hh : Summable f := mertens_nonprime_summable K
  have hf (n : ℕ) : 0 ≤ f n := by
    exact div_nonneg (by split; exact le_rfl; exact mertensCoeff_nonneg K n) (Nat.cast_nonneg _)
  have ht := hh.hasSum.tendsto_sum_nat
  filter_upwards [ht.eventually (lt_mem_nhds (show (∑' n,f n)-ε < ∑' n,f n by linarith))]
    with Y hY
  intro A hA
  apply (prime_weight_transfer (fun P h => (hA P h).1) (fun n => 1/(n:ℝ))
    (by intros; positivity)).trans
  let S := A.image Ideal.absNorm
  have hs (n : ℕ) (hn : n ∈ S) : ¬n.Prime ∧ Y < n := by
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    exact (hA P hP).2
  have hd : Disjoint (Finset.range Y) S := Finset.disjoint_left.mpr fun n h h' =>
    (not_lt.mpr (hs n h').2.le) (Finset.mem_range.mp h)
  have hb := hh.sum_le_tsum ((Finset.range Y) ∪ S) (fun n _ => hf n)
  rw [Finset.sum_union hd] at hb
  apply le_trans (b := ∑ n ∈ S, f n)
  · refine Finset.sum_le_sum fun n hn => ?_
    unfold f
    rw [ite_eq_right (hs n hn).1, ← mul_div_assoc, mul_one]
  · linarith

theorem prime_reciprocal_le :
    ∀ᶠ R : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ A, (Ideal.absNorm P:ℝ) ≤ Real.exp R) →
      (∑ P ∈ A, 1/(Ideal.absNorm P:ℝ)) ≤ 2 * Real.log R := by
  obtain ⟨C,_,hc⟩ := mertens_all_powers K
  filter_upwards [hc, Real.tendsto_log_atTop.eventually (eventually_ge_atTop C)]
    with R h hh
  intro A hp hA
  apply (prime_weight_transfer hp (fun n => 1/(n:ℝ)) (by intros; positivity)).trans
  have hs : A.image Ideal.absNorm ⊆ Finset.Icc 1 ⌊Real.exp R⌋₊ := by
    intro n hn
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨absNorm_pos (hp P hP).ne_zero,Nat.le_floor (hA P hP)⟩
  simp only [← mul_div_assoc,mul_one]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun n _ _ => div_nonneg (mertensCoeff_nonneg K n) (Nat.cast_nonneg _))).trans
  linarith [(abs_le.mp h).2]

end Quartic5.Sieve

end
end

section

/-!
Exact Selberg weights on the cubic field. Adapted from @zhengjieji,
Seven.Part017 (RaySelberg), commit 108bb05fa, Apache-2.0.
-/

open NumberField CMGold Filter
open scoped Classical
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field

def ballReciprocal (D : ℕ) := ∑ I ∈ idealBall K D, 1 / (Ideal.absNorm I : ℝ)

private lemma ballReciprocal_step (D : ℕ) :
    ballReciprocal (D+1) - ((idealBall K (D+1)).card : ℝ) / (D+1) =
    ballReciprocal D - ((idealBall K D).card:ℝ) / (D+1) := by
  have hs : idealBall K D ⊆ idealBall K (D+1) :=
    fun _ h => mem_idealBall.mpr ⟨(mem_idealBall.mp h).1,(mem_idealBall.mp h).2.trans
      (Nat.le_succ D)⟩
  have he (I : Ideal O) (h : I ∈ idealBall K (D+1) \ idealBall K D) :
      1/(Ideal.absNorm I:ℝ) = 1 / ((D:ℝ)+1) := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    obtain ⟨hne,hle⟩ := mem_idealBall.mp h₁
    have hlt : D < Ideal.absNorm I := lt_of_not_ge fun h => h₂ (mem_idealBall.mpr ⟨hne,h⟩)
    rw [show Ideal.absNorm I = D+1 by omega, Nat.cast_add,Nat.cast_one]
  have hc : ((idealBall K (D+1) \ idealBall K D).card:ℝ) + (idealBall K D).card =
      (idealBall K (D+1)).card := by exact_mod_cast Finset.card_sdiff_add_card_eq_card hs
  rw [ballReciprocal, ← Finset.sum_sdiff hs, Finset.sum_congr rfl he, Finset.sum_const,
    nsmul_eq_mul, ← hc, ballReciprocal]
  ring

theorem ballReciprocal_lower {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, c * Real.log D ≤ ballReciprocal D := by
  let a := (c+dedekindZeta_residue K)/2
  have ha : c < a := by unfold a; linarith
  have ha' : a < dedekindZeta_residue K := by unfold a; linarith
  obtain ⟨D₀,hD₀⟩ := eventually_atTop.mp ((tendsto_card_idealBall_div K).eventually
    (lt_mem_nhds ha') |>.and (eventually_gt_atTop 0))
  let C := a*harmonic D₀ + ((idealBall K D₀).card:ℝ)/D₀ - ballReciprocal D₀
  have hstep (D : ℕ) (h : D₀ ≤ D) :
      a*harmonic D - C ≤ ballReciprocal D - ((idealBall K D).card:ℝ)/D := by
    induction D, h using Nat.le_induction with
    | base => unfold C; linarith
    | succ D h ih =>
      obtain ⟨hd,hp⟩ := hD₀ D h
      change a < ((idealBall K D).card:ℝ)/D at hd
      have hp' : (0:ℝ) < D := Nat.cast_pos.mpr hp
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
        Nat.cast_one, ballReciprocal_step]
      have hh : a * ((D:ℝ)+1)⁻¹ ≤ ((idealBall K D).card:ℝ)/D -
          ((idealBall K D).card:ℝ)/(D+1) := by
        refine (mul_le_mul_of_nonneg_right hd.le (by positivity :
          (0:ℝ) ≤ ((D:ℝ)+1)⁻¹)).trans_eq ?_
        field_simp
        ring
      linarith
  filter_upwards [eventually_ge_atTop D₀, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (C/(a-c)))]
    with D hD hh
  have hb : C ≤ Real.log D * (a-c) := (div_le_iff₀ (sub_pos.mpr ha)).mp hh
  have hw := log_le_harmonic_floor (D:ℝ) (Nat.cast_nonneg _)
  rw [Nat.floor_natCast] at hw
  linarith [hstep D hD,mul_le_mul_of_nonneg_left hw (hc.trans ha).le,
    show 0 ≤ ((idealBall K D).card:ℝ)/D by positivity]

def primeDensity (A : Finset (Ideal O)) : ℝ :=
  ∏ P ∈ A, (1-1/(Ideal.absNorm P:ℝ))

lemma primeDensity_pos {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    0 < primeDensity A := by
  apply Finset.prod_pos
  intro P h
  have h₂ : (1:ℝ) < Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hp P h)
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℝ) < Ideal.absNorm P)).mpr (by linarith))

def smoothBall (A : Finset (Ideal O)) (D : ℕ) :=
  (idealBall K D).filter fun I => ∀ P : Ideal O, Prime P → P ∣ I → P ∈ A

private lemma smoothBall_divisor {A : Finset (Ideal O)} {D : ℕ} {I J : Ideal O}
    (h : I ∈ smoothBall A D) (hd : J ∣ I) : J ∈ smoothBall A D := by
  obtain ⟨hI,hf⟩ := Finset.mem_filter.mp h
  obtain ⟨hne,hn⟩ := mem_idealBall.mp hI
  exact Finset.mem_filter.mpr ⟨mem_idealBall.mpr
    ⟨ne_zero_of_dvd_ne_zero hne hd,(absNorm_le_of_dvd hne hd).trans hn⟩,
    fun P hp hP => hf P hp (hP.trans hd)⟩

private lemma sum_mult_smoothBall {A : Finset (Ideal O)} {D : ℕ} {M : Ideal O} (hm : M ≠ 0)
    {B : Finset (Ideal O)} (hs : B ⊆ smoothBall A D) (hd : ∀ I ∈ B, M ∣ I) :
    (∑ I ∈ B, 1/(Ideal.absNorm I:ℝ)) ≤
      1/(Ideal.absNorm M:ℝ) * ∑ I ∈ smoothBall A D, 1/(Ideal.absNorm I:ℝ) := by
  have hsub : B ⊆ (smoothBall A D).image (M * ·) := by
    intro I hI
    obtain ⟨J,hJ⟩ := hd I hI
    exact Finset.mem_image.mpr ⟨J,smoothBall_divisor (hs hI)
      (by rw [hJ]; exact dvd_mul_left _ _),hJ.symm⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hm h),Finset.mul_sum]
  exact Finset.sum_congr rfl fun I _ => by rw [map_mul,Nat.cast_mul,one_div_mul_one_div]

lemma smoothBall_density (A : Finset (Ideal O)) (hp : ∀ P ∈ A, Prime P) (D : ℕ) :
    primeDensity A * (∑ I ∈ smoothBall A D, 1/(Ideal.absNorm I:ℝ)) ≤ 1 := by
  induction A using Finset.induction_on with
  | empty =>
    have hs : smoothBall ∅ D ⊆ {(1:Ideal O)} := by
      intro I hI
      rw [Finset.mem_singleton, Ideal.one_eq_top, ← Ideal.isUnit_iff]
      by_contra hn
      obtain ⟨P,hP,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hn
        (mem_idealBall.mp (Finset.mem_filter.mp hI).1).1
      exact Finset.notMem_empty _ ((Finset.mem_filter.mp hI).2 P
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP) hdiv)
    rw [primeDensity,Finset.prod_empty,one_mul]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans_eq
      (by simp)
  | @insert P A hP ih =>
    have hA (J) (h : J ∈ A) := hp J (Finset.mem_insert_of_mem h)
    have h := hp P (Finset.mem_insert_self _ _)
    let S := smoothBall (insert P A) D
    have hs : S.filter (fun I => ¬P ∣ I) ⊆ smoothBall A D := by
      intro I hI
      obtain ⟨hI,hnd⟩ := Finset.mem_filter.mp hI
      obtain ⟨hi,hf⟩ := Finset.mem_filter.mp hI
      refine Finset.mem_filter.mpr ⟨hi,?_⟩
      intro Q hQ hd
      rcases Finset.mem_insert.mp (hf Q hQ hd) with he|he
      · exact (hnd (he ▸ hd)).elim
      · exact he
    have hsum := sum_mult_smoothBall h.ne_zero (B := S.filter (P ∣ ·))
      (Finset.filter_subset _ _) (fun _ hI => (Finset.mem_filter.mp hI).2)
    have hsum' := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun I _ _ => by positivity : ∀ I ∈ smoothBall A D, I ∉ S.filter (fun I => ¬P ∣ I) →
        0 ≤ 1/(Ideal.absNorm I:ℝ))
    have hb := Finset.sum_filter_add_sum_filter_not S (P ∣ ·) (fun I => 1/(Ideal.absNorm I:ℝ))
    rw [primeDensity,Finset.prod_insert hP,mul_comm _ (∏ Q ∈ A, _),mul_assoc]
    apply le_trans _ (ih hA)
    apply mul_le_mul_of_nonneg_left _ (primeDensity_pos hA).le
    unfold S at hb hsum hsum'
    linarith

def selCost (P : Ideal O) : ℝ := 1 / ((Ideal.absNorm P:ℝ) - 1)

def selPack (A : Finset (Ideal O)) (D : ℕ) :=
  A.powerset.filter fun s => (∏ P ∈ s, Ideal.absNorm P) ≤ D

def selG (A : Finset (Ideal O)) (D : ℕ) : ℝ :=
  ∑ s ∈ selPack A D, ∏ P ∈ s, selCost P

lemma selCost_pos {P : Ideal O} (hp : Prime P) : 0 < selCost P :=
  one_div_pos.mpr (sub_pos.mpr (by exact_mod_cast two_le_absNorm_of_prime hp))

lemma selG_ge_one {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) {D : ℕ} (hD : 1 ≤ D) :
    1 ≤ selG A D := by
  have hs : ∅ ∈ selPack A D := by simp [selPack,hD]
  have hn (s) (h : s ∈ selPack A D) : 0 ≤ ∏ P ∈ s, selCost P := Finset.prod_nonneg
    fun P hP => (selCost_pos (hp P ((Finset.mem_powerset.mp (Finset.mem_filter.mp h).1) hP))).le
  exact le_trans (le_of_eq (Finset.prod_empty (f := selCost)).symm) (Finset.single_le_sum hn hs)

private lemma prime_product_dvd {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) {I : Ideal O}
    (hd : ∀ P ∈ A, P ∣ I) : ∏ P ∈ A,P ∣ I := by
  have hc : (A : Set (Ideal O)).Pairwise IsCoprime := by
    intro P hP Q hQ h
    let _ := (Ideal.isPrime_of_prime (hp P hP)).isMaximal (hp P hP).ne_zero
    let _ := (Ideal.isPrime_of_prime (hp Q hQ)).isMaximal (hp Q hQ).ne_zero
    exact Ideal.isCoprime_of_isMaximal h
  rw [Ideal.dvd_iff_le,Ideal.prod_eq_iInf_of_pairwise_isCoprime hc]
  exact le_iInf fun P => le_iInf fun h => Ideal.dvd_iff_le.mp (hd P h)

private lemma selCost_density {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    (∏ P ∈ A, selCost P) * primeDensity A = 1 / (Ideal.absNorm (∏ P ∈ A,P) : ℝ) := by
  rw [primeDensity, ← Finset.prod_mul_distrib,map_prod,Nat.cast_prod,one_div,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun P hP => ?_
  have hn : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime (hp P hP)
  have h1 : (0:ℝ) < Ideal.absNorm P-1 := by linarith
  have h0 : (0:ℝ) < Ideal.absNorm P := by linarith
  unfold selCost
  field_simp

/-- S contains every prime omitted at the lower end, including every
    prime in the growing modulus. A is the actual set of large primes.
    Neither the cutoff nor the excluded set needs to be fixed. -/
theorem selG_lower {A S : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hs : ∀ P ∈ S, Prime P) (hdis : Disjoint S A) (D : ℕ)
    (hcover : ∀ P : Ideal O, Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) :
    primeDensity S * ballReciprocal D ≤ selG A D := by
  let supp := fun I : Ideal O => A.filter (· ∣ I)
  have hmap (I) (hI : I ∈ idealBall K D) : supp I ∈ selPack A D := by
    have hd : (∏ P ∈ supp I,P) ∣ I :=
      prime_product_dvd (fun P h => hp P (Finset.mem_filter.mp h).1)
        (fun _ h => (Finset.mem_filter.mp h).2)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),?_⟩
    have hh := (absNorm_le_of_dvd (mem_idealBall.mp hI).1 hd).trans (mem_idealBall.mp hI).2
    rwa [map_prod] at hh
  rw [ballReciprocal,← Finset.sum_fiberwise_of_maps_to hmap,Finset.mul_sum,selG]
  refine Finset.sum_le_sum fun s h => ?_
  have hsub : s ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hsp (P) (h : P ∈ s) := hp P (hsub h)
  have hunion (P) (h : P ∈ S ∪ s) : Prime P :=
    (Finset.mem_union.mp h).elim (hs P) (hsp P)
  have hM : (∏ P ∈ s,P) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P h => (hsp P h).ne_zero
  let B := (idealBall K D).filter fun I => supp I = s
  have hb : B ⊆ smoothBall (S ∪ s) D := by
    intro I hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    intro P hp' hd
    apply Finset.mem_union.mpr
    rcases hcover P hp' ((absNorm_le_of_dvd (mem_idealBall.mp hi).1 hd).trans
      (mem_idealBall.mp hi).2) with h|h
    · exact Or.inl h
    · exact Or.inr (he ▸ (show P ∈ supp I from Finset.mem_filter.mpr ⟨h,hd⟩))
  have hdiv (I) (hi : I ∈ B) : (∏ P ∈ s,P) ∣ I := by
    apply prime_product_dvd hsp
    intro P hP
    have hh : P ∈ supp I := (Finset.mem_filter.mp hi).2.symm ▸ hP
    exact (Finset.mem_filter.mp hh).2
  have hh := sum_mult_smoothBall hM hb hdiv
  have hnorm := smoothBall_density (S ∪ s) hunion D
  have he : primeDensity (S ∪ s) = primeDensity S * primeDensity s :=
    Finset.prod_union (Disjoint.mono_right hsub hdis)
  have hw : 0 ≤ ∏ P ∈ s,selCost P :=
    Finset.prod_nonneg fun P h => (selCost_pos (hsp P h)).le
  apply (mul_le_mul_of_nonneg_left hh (primeDensity_pos hs).le).trans
  rw [← selCost_density hsp,show ∀ x y z w : ℝ, x*(y*z*w) = y*(x*z*w) by intros; ring,
    ← he]
  exact mul_le_of_le_one_right hw hnorm

theorem selG_eventually {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A S : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ S, Prime P) → Disjoint S A →
      (∀ P : Ideal O, Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) →
      primeDensity S * (c * Real.log D) ≤ selG A D := by
  filter_upwards [ballReciprocal_lower hc hl] with D h
  intro A S hp hs hd hcover
  exact (mul_le_mul_of_nonneg_left h (primeDensity_pos hs).le).trans
    (selG_lower hp hs hd D hcover)

def selLaw (A B : Finset (Ideal O)) : ℝ :=
  (∏ P ∈ B, 1/(Ideal.absNorm P:ℝ)) * ∏ P ∈ A \ B, (1 - 1/(Ideal.absNorm P:ℝ))

def selMean (A : Finset (Ideal O)) (f : Finset (Ideal O) → ℝ) : ℝ :=
  ∑ B ∈ A.powerset, selLaw A B * f B

def selAtom (P : Ideal O) (B : Finset (Ideal O)) : ℝ :=
  if P ∈ B then -1 else selCost P

def selBasis (d B : Finset (Ideal O)) : ℝ := ∏ P ∈ d, selAtom P B

def selWeight (A : Finset (Ideal O)) (D : ℕ) (B : Finset (Ideal O)) : ℝ :=
  (∑ d ∈ selPack A D, selBasis d B) / selG A D

def selCov (A : Finset (Ideal O)) (D E : ℕ) : ℝ :=
  selMean A fun B => selWeight A D B * selWeight A E B

lemma selLaw_nonneg {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (B : Finset (Ideal O)) :
    0 ≤ selLaw A B :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (primeDensity_pos (A := A \ B) (fun P h => hp P (Finset.mem_sdiff.mp h).1)).le

lemma selMean_one (A : Finset (Ideal O)) : selMean A (fun _ => 1) = 1 := by
  simp only [selMean,selLaw,mul_one]
  rw [← Finset.prod_add]
  simp

lemma selMean_local (A : Finset (Ideal O)) (f g : Ideal O → ℝ) :
    (selMean A fun B => ∏ P ∈ A, if P ∈ B then f P else g P) =
      ∏ P ∈ A, (1/(Ideal.absNorm P:ℝ)*f P + (1-1/(Ideal.absNorm P:ℝ))*g P) := by
  rw [selMean,Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  have hs := Finset.mem_powerset.mp hB
  rw [selLaw,Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs,
    ← Finset.sdiff_eq_filter,Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  ring

lemma selCost_cancel {P : Ideal O} (hp : Prime P) :
    (1 - 1/(Ideal.absNorm P:ℝ))*selCost P = 1/(Ideal.absNorm P:ℝ) := by
  have hn : (2:ℝ) ≤ Ideal.absNorm P := by exact_mod_cast two_le_absNorm_of_prime hp
  have h1 : (0:ℝ) < Ideal.absNorm P-1 := by linarith
  have h0 : (0:ℝ) < Ideal.absNorm P := by linarith
  unfold selCost
  field_simp

private lemma selCost_variance {P : Ideal O} (hp : Prime P) :
    1/(Ideal.absNorm P:ℝ)*(-1 * -1) +
    (1 - 1/(Ideal.absNorm P:ℝ))*(selCost P * selCost P) = selCost P := by
  rw [← mul_assoc (1 - 1/(Ideal.absNorm P:ℝ)), selCost_cancel hp]
  linear_combination -(selCost_cancel hp)

lemma selBasis_orthogonal {A d e : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) (he : e ⊆ A) :
    (selMean A fun B => selBasis d B * selBasis e B) =
    if d = e then ∏ P ∈ d, selCost P else 0 := by
  let f (P : Ideal O) : ℝ := (if P ∈ d then -1 else 1) * (if P ∈ e then -1 else 1)
  let g (P : Ideal O) : ℝ :=
    (if P ∈ d then selCost P else 1) * (if P ∈ e then selCost P else 1)
  have hloc (B : Finset (Ideal O)) : selBasis d B * selBasis e B =
      ∏ P ∈ A, if P ∈ B then f P else g P := by
    rw [selBasis, selBasis, ← Finset.inter_eq_right.mpr hd, ← Finset.inter_eq_right.mpr he,
      ← Finset.prod_ite_mem, ← Finset.prod_ite_mem, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    unfold f g selAtom
    by_cases h : P ∈ B <;> simp [h]
  simp_rw [hloc]
  rw [selMean_local]
  split
  · rename_i hh
    subst e
    rw [← Finset.inter_eq_right.mpr hd, ← Finset.prod_ite_mem]
    refine Finset.prod_congr rfl fun P hP => ?_
    by_cases h : P ∈ d
    · simpa only [f,g,h,ite_true] using selCost_variance (hp P hP)
    · simp [f,g,h]
  · rename_i hh
    have hx : ∃ P ∈ A, (P ∈ d ∧ P ∉ e) ∨ (P ∈ e ∧ P ∉ d) := by
      by_contra! hs
      apply hh
      ext P
      exact ⟨fun h => (hs P (hd h)).1 h, fun h => (hs P (he h)).2 h⟩
    obtain ⟨P,hP,h⟩ := hx
    apply Finset.prod_eq_zero hP
    rcases h with ⟨h1,h2⟩|⟨h1,h2⟩ <;>
      simp only [f,g,h1,h2,ite_true,ite_false,one_mul,mul_one,selCost_cancel (hp P hP)] <;> ring

lemma selWeight_prime {A B : Finset (Ideal O)} {D : ℕ}
    (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) (hB : Disjoint A B) :
    selWeight A D B = 1 := by
  have hG : 0 < selG A D := zero_lt_one.trans_le (selG_ge_one hp hD)
  rw [selWeight, div_eq_iff hG.ne', one_mul, selG]
  refine Finset.sum_congr rfl fun d hd => Finset.prod_congr rfl fun P hP => ?_
  have hp' := Finset.mem_powerset.mp (Finset.mem_filter.mp hd).1 hP
  exact ite_eq_right (Finset.disjoint_left.mp hB hp')

theorem selCov_self {A : Finset (Ideal O)} {D : ℕ} (hp : ∀ P ∈ A, Prime P) (hD : 1 ≤ D) :
    selCov A D D = 1 / selG A D := by
  let g := selG A D
  have hg : 0 < g := zero_lt_one.trans_le (selG_ge_one hp hD)
  let S := selPack A D
  have hs (d) (h : d ∈ S) : d ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have he : selCov A D D =
      (∑ d ∈ S, ∑ e ∈ S, selMean A (fun B => selBasis d B * selBasis e B)) / (g*g) := by
    unfold selCov selWeight selMean
    simp only [div_mul_div_comm]
    simp only [← mul_div_assoc,← Finset.sum_div]
    congr 1
    simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
  have hdiag (d) (hd : d ∈ S) :
      (∑ e ∈ S, selMean A (fun B => selBasis d B * selBasis e B)) =
        ∏ P ∈ d, selCost P := by
    rw [Finset.sum_congr rfl (fun e h => selBasis_orthogonal hp (hs d hd) (hs e h)),
      Finset.sum_ite_eq, ite_eq_left hd]
  rw [he,Finset.sum_congr rfl hdiag]
  change g / (g*g) = 1/g
  field_simp

lemma selCov_abs_le_one {A : Finset (Ideal O)} {D E : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) (hE : 1 ≤ E) : |selCov A D E| ≤ 1 := by
  have diag (d) (h : 1 ≤ d) : selCov A d d ≤ 1 := by
    have h₁ := selG_ge_one hp h
    rw [selCov_self hp h]
    exact div_le_one_of_le₀ h₁ (zero_le_one.trans h₁)
  have hs : |selCov A D E| ≤ (selCov A D D + selCov A E E)/2 := by
    unfold selCov selMean
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun B _ => ?_
    rw [abs_mul,abs_of_nonneg (selLaw_nonneg hp _),← mul_add,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (selLaw_nonneg hp _)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (selWeight A D B + selWeight A E B)],
      by nlinarith [sq_nonneg (selWeight A D B - selWeight A E B)]⟩
  linarith [diag D hD,diag E hE]

theorem selCov_positive {ι : Type*} [Fintype ι] {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (D : ι → ℕ) (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * selCov A (D i) (D j) * x j := by
  have hs : 0 ≤ selMean A (fun B => (∑ i,x i * selWeight A (D i) B)^2) :=
    Finset.sum_nonneg fun B _ => mul_nonneg (selLaw_nonneg hp B) (sq_nonneg _)
  apply hs.trans_eq
  simp only [selCov,selMean,sq,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun B _ => ?_
  ring

theorem selCov_bound {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A S : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ S, Prime P) → Disjoint S A →
      (∀ P : Ideal O, Prime P → Ideal.absNorm P ≤ D → P ∈ S ∨ P ∈ A) →
      primeDensity S * (c * Real.log D) * selCov A D D ≤ 1 := by
  filter_upwards [selG_eventually hc hl, eventually_ge_atTop 1] with D h hD
  intro A S hp hs hd hcover
  rw [selCov_self hp hD,← mul_div_assoc,mul_one]
  exact div_le_one_of_le₀ (h A S hp hs hd hcover) (zero_le_one.trans (selG_ge_one hp hD))

end Quartic5.Sieve

end
end

section

/-!
Weighted Mertens estimates and the probability of avoiding a band of primes.
Here a band with endpoints r and s uses exp r < Np ≤ exp s.
-/

open NumberField CMGold Filter Finset Real
open Seven (oneDegreeBand mem_oneDegreeBand prime_of_prime_norm mertens_oneDegreeBand)
open scoped Classical
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field

lemma norm_two {P : Ideal O} (h : Prime P) : (2 : ℝ) ≤ P.absNorm := by
  exact_mod_cast two_le_absNorm_of_prime h

lemma norm_one {P : Ideal O} (h : Prime P) : (1 : ℝ) < P.absNorm := by
  exact_mod_cast two_le_absNorm_of_prime h

lemma norm_pos {P : Ideal O} (h : Prime P) : (0 : ℝ) < P.absNorm :=
  zero_lt_one.trans (norm_one h)

lemma factor_pos {P : Ideal O} (h : Prime P) : 0 < 1 - 1 / (P.absNorm : ℝ) :=
  sub_pos.mpr ((div_lt_iff₀ (norm_pos h)).mpr (by simpa using norm_one h))

lemma factor_le_one (P : Ideal O) : 1 - 1 / (P.absNorm : ℝ) ≤ 1 :=
  sub_le_self _ (by positivity)

lemma inv_le_cost {P : Ideal O} (h : Prime P) :
    1 / (P.absNorm : ℝ) ≤ selCost P := by
  rw [selCost]
  exact one_div_le_one_div_of_le (sub_pos.mpr (norm_one h)) (sub_le_self _ zero_le_one)

lemma cost_le_twice {P : Ideal O} (h : Prime P) :
    selCost P ≤ 2 / (P.absNorm : ℝ) := by
  rw [selCost,div_le_div_iff₀ (sub_pos.mpr (norm_one h)) (norm_pos h)]
  linarith [norm_two h]

lemma cost_error {P : Ideal O} (h : Prime P) :
    selCost P ≤ 1 / (P.absNorm : ℝ) + 2 * (1 / (P.absNorm : ℝ)^2) := by
  have hn := norm_pos h
  have h1 := sub_pos.mpr (norm_one h)
  rw [selCost]
  field_simp
  linarith [norm_two h]

lemma primeDensity_le_one {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    primeDensity A ≤ 1 :=
  prod_le_one₀ (fun P hP => (factor_pos (hp P hP)).le) (fun P _ => factor_le_one P)

lemma primeDensity_mono {A B : Finset (Ideal O)} (hp : ∀ P ∈ B, Prime P) (hs : A ⊆ B) :
    primeDensity B ≤ primeDensity A := by
  rw [primeDensity,← prod_sdiff hs]
  exact mul_le_of_le_one_left (primeDensity_pos (fun P h => hp P (hs h))).le
    (primeDensity_le_one (fun P h => hp P (mem_sdiff.mp h).1))

lemma density_log_bounds {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    (∑ P ∈ A, 1 / (P.absNorm : ℝ)) ≤ -log (primeDensity A) ∧
    -log (primeDensity A) ≤ ∑ P ∈ A, selCost P := by
  rw [primeDensity, Real.log_prod (fun P h => (factor_pos (hp P h)).ne'), ← sum_neg_distrib]
  constructor
  · refine sum_le_sum (fun P h => ?_)
    linarith [Real.log_le_sub_one_of_pos (factor_pos (hp P h))]
  refine sum_le_sum (fun P h => ?_)
  let v := 1 - 1 / (P.absNorm : ℝ)
  have hv : 0 < v := factor_pos (hp P h)
  have he : v⁻¹ - 1 = selCost P := by
    rw [sub_eq_iff_eq_add,← mul_right_inj' hv.ne',mul_inv_cancel₀ hv.ne',mul_add,mul_one]
    change 1 = (1 - 1 / (P.absNorm : ℝ)) * selCost P + v
    rw [selCost_cancel (hp P h)]
    unfold v
    ring
  rw [← Real.log_inv]
  exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hv)).trans_eq he

lemma density_lower {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    exp (-(2 * ∑ P ∈ A, 1 / (P.absNorm : ℝ))) ≤ primeDensity A := by
  apply (Real.le_log_iff_exp_le (primeDensity_pos hp)).mp
  rw [neg_le]
  refine (density_log_bounds hp).2.trans ?_
  rw [mul_sum]
  exact sum_le_sum fun P h => (cost_le_twice (hp P h)).trans_eq (by ring)

lemma density_lower_of_sum {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {B : ℝ} (hB : (∑ P ∈ A, 1 / (P.absNorm : ℝ)) ≤ B) :
    exp (-(2 * B)) ≤ primeDensity A :=
  le_trans (Real.exp_le_exp.mpr (by linarith)) (density_lower hp)

lemma band_prime {P : Ideal O} {r s : ℝ} (h : P ∈ oneDegreeBand K r s) : Prime P :=
  prime_of_prime_norm K ((mem_oneDegreeBand K).mp h).1

theorem mertens_selCost :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ s : ℝ, r ≤ s →
      |(∑ P ∈ oneDegreeBand K r s, 1 / ((P.absNorm : ℝ) - 1)) - log (s/r)| ≤ C := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  let b := ∑' n : ℕ, 1 / (n : ℝ)^2
  have hb : 0 ≤ b := tsum_nonneg (fun _ => by positivity)
  refine ⟨C + 8*b, by positivity, ?_⟩
  filter_upwards [h] with r hr
  intro s hrs
  let A := oneDegreeBand K r s
  have hp (P) (hP : P ∈ A) := band_prime hP
  have he := abs_le.mp (hr s hrs)
  have hl := sum_le_sum (s := A) (fun P hP => inv_le_cost (hp P hP))
  have hu := sum_le_sum (s := A) (fun P hP => cost_error (hp P hP))
  rw [sum_add_distrib,← mul_sum] at hu
  have hn := prime_weight_inv_sq hp
  change |(∑ P ∈ A, selCost P) - log (s/r)| ≤ C + 8*b
  change (∑ P ∈ A, 1/(P.absNorm : ℝ)^2) ≤ 4*b at hn
  unfold A at *
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem band_survival :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ s : ℝ, r ≤ s →
      ∀ B : ℝ, ∀ A : Finset (Ideal O), A ⊆ oneDegreeBand K r s →
        (∑ P ∈ oneDegreeBand K r s \ A, 1 / (P.absNorm : ℝ)) ≤ B →
        exp (-C) * (r/s) ≤ primeDensity A ∧
        primeDensity A ≤ exp (C+B) * (r/s) := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  obtain ⟨D,hD,hw⟩ := mertens_selCost
  refine ⟨C + D, by positivity, ?_⟩
  filter_upwards [h,hw,eventually_gt_atTop (0:ℝ)] with r hr hw' hr0
  intro s hrs B A hs hb
  have hs0 := hr0.trans_le hrs
  have hp (P) (hP : P ∈ A) := band_prime (hs hP)
  have hfull (P) (hP : P ∈ oneDegreeBand K r s) := band_prime hP
  have he := density_log_bounds hp
  rw [sum_sdiff_eq_sub hs] at hb
  have hu := (abs_le.mp (hw' s hrs)).2
  have hl := (abs_le.mp (hr s hrs)).1
  have hm := sum_le_sum_of_subset_of_nonneg hs
    (fun P hP _ => (selCost_pos (hfull P hP)).le)
  change (∑ P ∈ oneDegreeBand K r s, selCost P) - log (s/r) ≤ D at hu
  have hid : r / s = exp (-(log (s/r))) := by
    rw [exp_neg, exp_log (by positivity), inv_div]
  rw [hid,← exp_add,← exp_add]
  constructor
  · rw [← le_log_iff_exp_le (primeDensity_pos hp)]
    linarith
  rw [← log_le_iff_le_exp (primeDensity_pos hp)]
  linarith

lemma cost_sum_le {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    (∑ P ∈ A, selCost P) ≤ 2 * (∑ P ∈ A, 1 / (P.absNorm : ℝ)) := by
  rw [mul_sum]
  exact sum_le_sum fun P h => (cost_le_twice (hp P h)).trans_eq (by ring)

theorem prime_band_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P ∧ exp r < P.absNorm ∧ (P.absNorm : ℝ) ≤ exp (2*r)) →
      (∑ P ∈ A, selCost P) ≤ C := by
  obtain ⟨C,hC,h⟩ := mertens_oneDegreeBand K
  obtain ⟨N,hN⟩ := eventually_atTop.mp (higher_degree_tail zero_lt_one)
  refine ⟨2 * (C + log 2 + 1), by positivity, ?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (N:ℝ))] with r hr hr0 hN'
  intro A ha
  apply (cost_sum_le (fun P hP => (ha P hP).1)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_filter_add_sum_filter_not A (fun P => P.absNorm.Prime)]
  refine add_le_add ?_ (hN N le_rfl _ ?_)
  · have hs : A.filter (fun P => P.absNorm.Prime) ⊆ oneDegreeBand K r (2*r) := by
      intro P hP
      obtain ⟨hP,h⟩ := mem_filter.mp hP
      exact (mem_oneDegreeBand K).mpr ⟨h,(ha P hP).2⟩
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
    have hx := (abs_le.mp (hr (2*r) (by linarith))).2
    rw [mul_div_cancel_right₀ _ hr0.ne'] at hx
    linarith
  intro P hP
  obtain ⟨hP,h⟩ := mem_filter.mp hP
  exact ⟨(ha P hP).1,h,Nat.cast_lt.mp (hN'.trans_lt (ha P hP).2.1)⟩

private lemma log_sum_cut {A : Finset (Ideal O)} {r C : ℝ} (hr : 0 ≤ r)
    (ha : ∀ P ∈ A, Prime P ∧ (P.absNorm : ℝ) ≤ exp r)
    (hc : (∑ P ∈ A, selCost P) ≤ C) :
    (∑ P ∈ A, log P.absNorm / ((P.absNorm : ℝ) - 1)) ≤ C*r := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hr)
  rw [sum_mul]
  refine sum_le_sum (fun P h => ?_)
  rw [selCost,div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right
    ((log_le_iff_le_exp (norm_pos (ha P h).1)).mpr (ha P h).2)
    (sub_pos.mpr (norm_one (ha P h).1)).le

theorem prime_log_weight_le :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℝ in atTop, ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P ∧ (P.absNorm : ℝ) ≤ exp r) →
      (∑ P ∈ A, log P.absNorm / ((P.absNorm : ℝ) - 1)) ≤ C*r := by
  obtain ⟨C,hC,h⟩ := prime_band_bound
  obtain ⟨b,hb⟩ := eventually_atTop.mp ((h.and prime_reciprocal_le).and
    (eventually_gt_atTop (1:ℝ)))
  have hb1 := (hb b le_rfl).2
  have hlog := log_pos (show 1 < 2*b by linarith)
  let D := 2*C + 4 * log (2*b)
  have hd : 0 < D := by unfold D; positivity
  have aux (n : ℕ) (r : ℝ) (hr : b ≤ r) (hn : r ≤ 2^n*b)
      (A : Finset (Ideal O)) (ha : ∀ P ∈ A, Prime P ∧ (P.absNorm : ℝ) ≤ exp r) :
      (∑ P ∈ A, log P.absNorm / ((P.absNorm : ℝ) - 1)) ≤ D*r := by
    have hr0 : 0 < r := by linarith
    induction n generalizing r A with
    | zero =>
      rw [pow_zero,one_mul] at hn
      refine log_sum_cut hr0.le ha ?_
      refine (cost_sum_le (fun P hP => (ha P hP).1)).trans ?_
      have e := (hb (2*b) (by linarith)).1.2 A (fun P hP => (ha P hP).1)
        (fun P hP => (ha P hP).2.trans (exp_le_exp.mpr (by linarith)))
      unfold D
      linarith
    | succ n ih =>
      by_cases hsmall : r ≤ 2*b
      · refine log_sum_cut hr0.le ha ?_
        refine (cost_sum_le (fun P hP => (ha P hP).1)).trans ?_
        have e := (hb (2*b) (by linarith)).1.2 A (fun P hP => (ha P hP).1)
          (fun P hP => (ha P hP).2.trans (exp_le_exp.mpr hsmall))
        unfold D
        linarith
      have hmid : b ≤ r/2 := by linarith
      rw [pow_succ] at hn
      rw [← sum_filter_add_sum_filter_not A (fun P => (P.absNorm : ℝ) ≤ exp (r/2))]
      have hl : (∑ P ∈ A.filter (fun P => (P.absNorm : ℝ) ≤ exp (r/2)),
          log P.absNorm / ((P.absNorm : ℝ) - 1)) ≤ D*(r/2) := by
        apply ih _ hmid (by linarith)
        · intro P hP
          obtain ⟨hP,hx⟩ := mem_filter.mp hP
          exact ⟨(ha P hP).1,hx⟩
        · linarith
      have hu : (∑ P ∈ A.filter (fun P => ¬(P.absNorm : ℝ) ≤ exp (r/2)),
          log P.absNorm / ((P.absNorm : ℝ) - 1)) ≤ C*r := by
        refine log_sum_cut hr0.le (fun P hP => ha P (mem_filter.mp hP).1) ?_
        refine (hb _ hmid).1.1 _ ?_
        intro P hP
        obtain ⟨hP,hx⟩ := mem_filter.mp hP
        rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        exact ⟨(ha P hP).1,lt_of_not_ge hx,(ha P hP).2⟩
      refine (add_le_add hl hu).trans ?_
      unfold D
      nlinarith [mul_pos hlog hr0]
  refine ⟨D,hd,?_⟩
  filter_upwards [eventually_ge_atTop b] with r hr
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).atTop_mul_const (show 0 < b by linarith)).eventually
      (eventually_ge_atTop r) |>.exists
  exact aux n r hr hn


end Quartic5.Sieve

end
end

section

/-!
Uniform bounds for singular products. The largest norm among the
participating primes can be isolated without any independence assumption.
-/

open NumberField CMGold Filter Finset Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field

lemma prime_power_sum_le {α : ℝ} (hα : α < -1) {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) :
    (∑ P ∈ A, (P.absNorm:ℝ) ^ α) ≤ 4 * ∑' n : ℕ, (n:ℝ) ^ α := by
  apply (prime_weight_transfer hp (fun n => (n:ℝ)^α) (by intros; positivity)).trans
  have hsum := (Real.summable_nat_rpow.mpr hα).sum_le_tsum
    (A.image Ideal.absNorm) (fun _ _ => by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤4))
  rw [Finset.mul_sum]
  refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨I,hI,rfl⟩ := mem_image.mp hn
  have h₂ := two_le_absNorm_of_prime (hp I hI)
  rw [Seven.mertensCoeff,ite_eq_right (by omega : ¬I.absNorm ≤ 1),
    div_le_iff₀ (log_pos (norm_one (hp I hI)))]
  simpa only [deg_eq, Quartic5.Field.rank, Nat.cast_ofNat] using
    sum_idealLayer_vm_le (K := K) I.absNorm

lemma singular_exp {C : ℝ} (hC : 0 ≤ C) (A : Finset (Ideal O)) :
    (∏ P ∈ A, (1 + C / (P.absNorm:ℝ))) ≤ exp (C * ∑ P ∈ A, 1 / (P.absNorm:ℝ)) := by
  rw [mul_sum,exp_sum]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_
  rw [← mul_div_assoc,mul_one,add_comm]
  exact add_one_le_exp _

lemma singular_log_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ r : ℝ in atTop, ∀ A : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ A, (P.absNorm:ℝ) ≤ exp r) →
      (∏ P ∈ A, (1 + C / (P.absNorm:ℝ))) ≤ r ^ (2*C) := by
  filter_upwards [prime_reciprocal_le,eventually_gt_atTop (0:ℝ)] with r hr hr0
  intro A hp hA
  apply (singular_exp hC A).trans
  rw [rpow_def_of_pos hr0,exp_le_exp]
  exact (mul_le_mul_of_nonneg_left (hr A hp hA) hC).trans_eq (by ring)

theorem singular_power_bound {C κ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ Y : ℝ, 1 ≤ Y → ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ Y) →
      (∏ P ∈ A, (1 + C / (P.absNorm:ℝ))) ≤ K₀ * Y ^ κ := by
  have ht := isLittleO_log_id_atTop.tendsto_div_nhds_zero.mul_const (2*C)
  rw [zero_mul] at ht
  obtain ⟨r₀,h₀⟩ := eventually_atTop.mp
    (((singular_log_bound hC).and (eventually_gt_atTop (0:ℝ))).and
      (ht.eventually (gt_mem_nhds hκ)))
  refine ⟨exp (r₀*κ), exp_pos _, ?_⟩
  intro Y hY A hp hA
  have hy := zero_lt_one.trans_le hY
  let r := max r₀ (log Y)
  obtain ⟨⟨h,hp'⟩,hl⟩ := h₀ r (le_max_left _ _)
  change log r / r * (2*C) < κ at hl
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp'] at hl
  have hx : Y ≤ exp r := (log_le_iff_le_exp hy).mp (le_max_right _ _)
  refine (h A hp (fun P hP => (hA P hP).trans hx)).trans ?_
  rw [rpow_def_of_pos hp', rpow_def_of_pos hy, ← exp_add, exp_le_exp]
  have hl' : r ≤ r₀ + log Y := max_le
    (le_add_of_nonneg_right (log_nonneg hY))
    (le_add_of_nonneg_left (h₀ r₀ le_rfl).1.2.le)
  nlinarith [mul_le_mul_of_nonneg_left hl' hκ.le]

lemma largest_prime {C κ K₀ : ℝ}
    (h : ∀ Y : ℝ, 1 ≤ Y → ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → (∀ P ∈ A, (P.absNorm:ℝ) ≤ Y) →
      (∏ P ∈ A, (1 + C / (P.absNorm:ℝ))) ≤ K₀ * Y ^ κ)
    (f : Ideal O → ℝ) (A : Finset (Ideal O)) (hp : ∀ P ∈ A, Prime P)
    (hf : ∀ P ∈ A, 0 ≤ f P ∧ f P ≤ C / (P.absNorm:ℝ)) :
    (∏ P ∈ A, (1 + f P)) ≤ 1 + ∑ P ∈ A, f P * (K₀ * (P.absNorm:ℝ) ^ κ) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hA
    · simp
    obtain ⟨P,hP,hm⟩ := A.exists_max_image Ideal.absNorm hA
    have hs : A.erase P ⊆ A := erase_subset _ _
    have hs' : A.erase P ⊂ A := erase_ssubset hP
    have he := ih _ hs' (fun Q hQ => hp Q (hs hQ)) (fun Q hQ => hf Q (hs hQ))
    have hi : (∏ Q ∈ A.erase P, (1 + f Q)) ≤ K₀ * (P.absNorm:ℝ)^κ := by
      refine le_trans ?_ (h _ (norm_one (hp P hP)).le (A.erase P)
        (fun Q hQ => hp Q (hs hQ)) (fun Q hQ => Nat.cast_le.mpr (hm Q (hs hQ))))
      exact prod_le_prod₀
        (fun Q hQ => add_nonneg zero_le_one (hf Q (hs hQ)).1)
        (fun Q hQ => add_le_add le_rfl (hf Q (hs hQ)).2)
    rw [← prod_erase_mul _ _ hP,← sum_erase_add _ _ hP,mul_add,mul_one,
      mul_comm _ (f P),← add_assoc]
    exact add_le_add he (mul_le_mul_of_nonneg_left hi (hf P hP).1)

private lemma event_cost (C : ℝ) (P : Ideal O) {W : Type*} [Fintype W]
    (bad : Ideal O → W → Prop) :
    (𝔼 w : W, if bad P w then C / (P.absNorm:ℝ) else 0) =
    (𝔼 w : W, if bad P w then (1:ℝ) else 0) * (C / (P.absNorm:ℝ)) := by
  rw [expect_mul]
  apply expect_congr rfl
  intro w _
  split <;> simp

theorem singular_mean_core {C D ζ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hζ : 0 < ζ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {W : Type*} [Fintype W] [Nonempty W]
      (bad : Ideal O → W → Prop) (A : Finset (Ideal O)),
      (∀ P ∈ A, Prime P) →
      (∀ P ∈ A, (𝔼 w : W, if bad P w then (1:ℝ) else 0) ≤ D * (P.absNorm:ℝ)^(-ζ)) →
      (𝔼 w : W, ∏ P ∈ A, (1 + (if bad P w then C / (P.absNorm:ℝ) else 0))) ≤ K₀ := by
  obtain ⟨J,hJ,h⟩ := singular_power_bound hC (show 0 < ζ/2 by positivity)
  let b := ∑' n : ℕ, (n:ℝ) ^ (-1-ζ/2)
  have hb : 0 ≤ b := tsum_nonneg (fun _ => by positivity)
  refine ⟨1 + (D*C*J) * (4*b), by positivity, ?_⟩
  intro W _ _ bad A hp hbad
  let f (w : W) (P : Ideal O) := if bad P w then C / (P.absNorm:ℝ) else 0
  have hf (w : W) (P) (_ : P ∈ A) : 0 ≤ f w P ∧ f w P ≤ C / (P.absNorm:ℝ) := by
    unfold f
    split <;> constructor <;> first | exact le_rfl | positivity
  refine (expect_le_expect (s := univ) (fun w _ => largest_prime h (f w) A hp (hf w))).trans ?_
  rw [expect_add_distrib,expect_const univ_nonempty,expect_sum_comm]
  apply add_le_add le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (prime_power_sum_le (show -1-ζ/2 < -1 by linarith) hp) (show 0 ≤ D*C*J by positivity))
  rw [mul_sum]
  refine sum_le_sum fun P hP => ?_
  rw [← expect_mul, show (𝔼 w : W, f w P) = _ from event_cost C P bad]
  have hn := norm_pos (hp P hP)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hbad P hP) (by positivity : 0 ≤ C/(P.absNorm:ℝ)))
    (by positivity : 0 ≤ J * (P.absNorm:ℝ)^(ζ/2))).trans_eq ?_
  rw [show -1-ζ/2 = -ζ + ζ/2 - 1 by ring, rpow_sub hn, rpow_add hn, rpow_one]
  ring

theorem singular_mean_exception {B C D ζ : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hζ : 0 < ζ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {W : Type*} [Fintype W] [Nonempty W]
      (bad : Ideal O → W → Prop) (A E : Finset (Ideal O)),
      (∀ P ∈ A, Prime P) → (∑ P ∈ E, 1 / (P.absNorm:ℝ)) ≤ B →
      (∀ P ∈ A, P ∉ E → (𝔼 w : W, if bad P w then (1:ℝ) else 0) ≤
        D * (P.absNorm:ℝ)^(-ζ)) →
      (𝔼 w : W, ∏ P ∈ A, (1 + (if bad P w then C / (P.absNorm:ℝ) else 0))) ≤ K₀ := by
  obtain ⟨J,hJ,h⟩ := singular_mean_core hC hD hζ
  refine ⟨exp (C*B) * J, by positivity, ?_⟩
  intro W _ _ bad A E hp he hbad
  have hm := h bad (A \ E) (fun P hP => hp P (mem_sdiff.mp hP).1)
    (fun P hP => hbad P (mem_sdiff.mp hP).1 (mem_sdiff.mp hP).2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
  rw [mul_expect]
  refine expect_le_expect (fun w _ => ?_)
  let f (P : Ideal O) := 1 + (if bad P w then C / (P.absNorm:ℝ) else 0)
  change (∏ P ∈ A, f P) ≤ exp (C*B) * ∏ P ∈ A \ E, f P
  rw [← prod_sdiff (show A \ E ⊆ A from sdiff_subset)]
  have hf (P : Ideal O) (_ : P ∈ A) : 0 ≤ f P := by
    unfold f
    split <;> positivity
  refine mul_le_mul_of_nonneg_right ?_
    (prod_nonneg fun P hP => hf P (mem_sdiff.mp hP).1)
  have hs : A \ (A \ E) ⊆ E := by
    intro P hP
    obtain ⟨hP,hn⟩ := mem_sdiff.mp hP
    exact Classical.byContradiction fun h => hn (mem_sdiff.mpr ⟨hP,h⟩)
  refine le_trans ?_ ((singular_exp hC _).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans he) hC)))
  refine prod_le_prod₀ (fun P hP => hf P (mem_sdiff.mp hP).1) (fun P _ => ?_)
  unfold f
  split
  · exact le_rfl
  · exact add_le_add le_rfl (by positivity)

theorem singular_mean {B C D ζ : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hζ : 0 < ζ) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ {W : Type*} [Fintype W] [Nonempty W]
      (bad : Ideal O → W → Prop) (A E : Finset (Ideal O)) (δ Y : ℝ),
      (∀ P ∈ A, Prime P) → (∑ P ∈ E, 1 / (P.absNorm:ℝ)) ≤ B →
      1 ≤ Y → (∀ P ∈ A, (P.absNorm:ℝ) ≤ Y) → 0 ≤ δ → δ * Y^(ζ/2) ≤ 1 →
      (∀ P ∈ A, P ∉ E → (𝔼 w : W, if bad P w then (1:ℝ) else 0) ≤
        D * (P.absNorm:ℝ)^(-ζ) + δ) →
      (𝔼 w : W, ∏ P ∈ A, (1 + (if bad P w then C / (P.absNorm:ℝ) else 0))) ≤ K₀ := by
  obtain ⟨J,hJ,h⟩ := singular_mean_exception (B:=B) hC
    (show 0 ≤ D+1 by positivity) (show 0 < ζ/2 by positivity)
  refine ⟨J,hJ,?_⟩
  intro W _ _ bad A E δ Y hp he _ hy hd hδ hbad
  refine h bad A E hp he (fun P hP hne => (hbad P hP hne).trans ?_)
  have hn := norm_pos (hp P hP)
  have hx := (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hn.le (hy P hP) (show 0 ≤ ζ/2 by positivity)) hd).trans hδ
  rw [add_mul,one_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (norm_one (hp P hP)).le (by linarith)) hD) ?_
  rw [rpow_neg hn.le,← one_div]
  exact (le_div_iff₀ (by positivity)).mpr hx

lemma singular_pow_factor {x C : ℝ} (hx : 1 ≤ x) (hC : 0 ≤ C) (r : ℕ) :
    (1+C/x)^r ≤ 1 + ((1+C)^r - 1)/x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ 1+C/x)).trans ?_
    have hh := one_le_pow₀ (show 1 ≤ 1+C by linarith) (n:=r)
    have hs := mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) hC) (sub_nonneg.mpr hx)
    field_simp
    nlinarith only [hs]

lemma singular_prod_pow {C : ℝ} (hC : 0 ≤ C) (r : ℕ) (bad : Ideal O → Prop)
    (A : Finset (Ideal O)) (hp : ∀ P ∈ A, Prime P) :
    (∏ P ∈ A, (1 + (if bad P then C / (P.absNorm:ℝ) else 0)))^r ≤
      ∏ P ∈ A, (1 + (if bad P then ((1+C)^r-1) / (P.absNorm:ℝ) else 0)) := by
  rw [← prod_pow]
  refine prod_le_prod₀ (fun P _ => ?_) (fun P hP => ?_)
  · split <;> positivity
  split
  · exact singular_pow_factor (norm_one (hp P hP)).le hC r
  · simp

end Quartic5.Sieve

end
end

section

/-!
Uniform comparison of the power-basis box with products of ideal quotients.
-/

open NumberField Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply

lemma box_shift_sum (T D : ℕ) (h : Quad) (hh : ‖h‖ ≤ (D:ℝ))
    (f : Quad → ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |(∑ x ∈ box4 T, f (x+h)) - ∑ x ∈ box4 T, f x| ≤ 16 * (2*(T:ℝ)+1)^3 * D * C := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have he : (∑ x ∈ (box4 T).filter (fun x => x+h ∈ box4 T), f (x+h)) =
      ∑ y ∈ (box4 T).filter (fun y => y+(-h) ∈ box4 T), f y := by
    refine sum_bij' (fun x _ => x+h) (fun y _ => y+(-h)) ?_ ?_ ?_ ?_ (by intros; rfl)
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h₂, by simpa⟩
    · intro y hy
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h₂, by simpa⟩
    · intros; simp
    · intros; simp
  have hb (g : Quad → ℝ) (hg : ∀ x, |g x| ≤ C) (v : Quad) (hv : ‖v‖ ≤ (D:ℝ)) :
      |∑ x ∈ (box4 T).filter (fun x => x+v ∉ box4 T), g x| ≤
        8 * (2*(T:ℝ)+1)^3 * D * C := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hg x)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (box_escape T D v hv) hc
  rw [← sum_filter_add_sum_filter_not (box4 T) (fun x => x+h ∈ box4 T),
    ← sum_filter_add_sum_filter_not (box4 T) (fun x => x+(-h) ∈ box4 T) f,
    he,add_sub_add_left_eq_sub]
  refine (abs_sub _ _).trans ?_
  have h₁ := hb (fun x => f (x+h)) (fun x => hf _) h hh
  have h₂ := hb f hf (-h) (by simpa using hh)
  linarith only [h₁,h₂]

lemma small_lift {D : ℕ} (hD : 0 < D) (x : Quad) :
    ∃ y z : Quad, ‖y‖ ≤ (D:ℝ) ∧ y + D • z = x := by
  obtain ⟨a,b,c,d⟩ := x
  have hn : 0 < (D:ℤ) := by exact_mod_cast hD
  have ht (k : ℤ) : |((k % (D:ℤ) : ℤ) : ℝ)| ≤ (D:ℝ) := by
    rw [abs_of_nonneg (show (0:ℝ) ≤ ((k % (D:ℤ) : ℤ) : ℝ) by
      exact_mod_cast Int.emod_nonneg k hn.ne')]
    exact_mod_cast (Int.emod_lt_of_pos k hn).le
  refine ⟨(a % D,b % D,c % D,d % D),(a/D,b/D,c/D,d/D),height_iff.mpr ⟨ht a,ht b,ht c,ht d⟩,?_⟩
  ext <;> simp [Int.emod_add_mul_ediv]

theorem box_period_mean {G : Type*} [AddCommGroup G] [Fintype G]
    (τ : Quad →+ G) (hτ : Function.Surjective τ) {D : ℕ} (hD : 0 < D)
    (hper : ∀ g : G, D • g = 0) (T : ℕ) (f : G → ℝ) {C : ℝ} (hf : ∀ g, |f g| ≤ C) :
    |(∑ x ∈ box4 T, f (τ x)) - (2*(T:ℝ)+1)^4 * (𝔼 g : G, f g)| ≤
      16 * (2*(T:ℝ)+1)^3 * D * C := by
  have hb (g : G) :
      |(∑ x ∈ box4 T, f (τ x + g)) - ∑ x ∈ box4 T, f (τ x)| ≤
        16 * (2*(T:ℝ)+1)^3 * D * C := by
    obtain ⟨x,rfl⟩ := hτ g
    obtain ⟨y,z,hy,rfl⟩ := small_lift hD x
    simpa only [map_add,map_nsmul,hper,add_zero] using
      box_shift_sum T D y hy (fun x => f (τ x)) (fun x => hf _)
  have he (x : Quad) : (𝔼 g : G, f (τ x + g)) = 𝔼 g : G, f g :=
    Fintype.expect_equiv (Equiv.addLeft (τ x)) _ _ (by intro g; rfl)
  have hmean : (𝔼 g : G, ((∑ x ∈ box4 T, f (τ x + g)) - ∑ x ∈ box4 T, f (τ x))) =
      (2*(T:ℝ)+1)^4 * (𝔼 g : G, f g) - ∑ x ∈ box4 T, f (τ x) := by
    rw [expect_sub_distrib,expect_const univ_nonempty,expect_sum_comm]
    simp_rw [he]
    rw [sum_const,nsmul_eq_mul,cube_card]
  rw [abs_sub_comm,← hmean,abs_le]
  exact ⟨le_expect univ_nonempty (fun g _ => (abs_le.mp (hb g)).1),
    expect_le univ_nonempty (fun g _ => (abs_le.mp (hb g)).2)⟩

abbrev Residues (A : Finset (Ideal O)) := (P : A) → O ⧸ P.val
def period (A : Finset (Ideal O)) : ℕ := ∏ P ∈ A, P.absNorm

def reduce (A : Finset (Ideal O)) : Quad →+ Residues A where
  toFun x P := Ideal.Quotient.mk P.val (ofQuad x)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma period_pos {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) : 0 < period A := by
  exact Finset.prod_pos (fun P h => CMGold.absNorm_pos (hp P h).ne_zero)

lemma prime_coprime {P Q : Ideal O} (hp : Prime P) (hq : Prime Q) (hne : P ≠ Q) :
    IsCoprime P Q := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := (Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero
  exact Ideal.isCoprime_of_isMaximal hne

lemma coprime_of_not_dvd {P I : Ideal O} (hp : Prime P) (h : ¬P ∣ I) :
    IsCoprime P I := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra hn
  have he := ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le hn le_sup_left
  exact h (Ideal.dvd_iff_le.mpr (show I ≤ P from le_sup_right.trans_eq he.symm))

lemma reduce_surjective {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) :
    Function.Surjective (reduce A) := by
  intro y
  have hc : Pairwise (Function.onFun IsCoprime (fun P : A => P.val)) :=
    fun P Q h => prime_coprime (hp P P.property) (hp Q Q.property)
      (fun he => h (Subtype.ext he))
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hc y
  obtain ⟨u,rfl⟩ := ofQuad_onto x
  exact ⟨u,funext hx⟩

lemma residue_period (A : Finset (Ideal O)) (g : Residues A) :
    period A • g = 0 := by
  funext P
  have hd : (P.val.absNorm : O ⧸ P.val) ∣ (period A : O ⧸ P.val) :=
    Nat.cast_dvd_cast (dvd_prod_of_mem Ideal.absNorm P.property)
  have hz : (P.val.absNorm : O ⧸ P.val) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P.val)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem _)
  rw [hz,zero_dvd_iff] at hd
  change period A • (g P) = 0
  rw [nsmul_eq_mul,hd,zero_mul]

lemma residue_card (A : Finset (Ideal O)) [∀ P : A, Fintype (O ⧸ P.val)] :
    Fintype.card (Residues A) = period A := by
  rw [Fintype.card_pi,period,← prod_attach A Ideal.absNorm]
  refine prod_congr rfl fun P _ => ?_
  exact (Nat.card_eq_fintype_card).symm.trans (Ideal.absNorm_eq_natCard P.val).symm

abbrev residueFintype {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (P : A) :
    Fintype (O ⧸ P.val) := by
  let _ : Finite (O ⧸ P.val) :=
    P.val.finiteQuotientOfFreeOfNeBot (hp P P.property).ne_zero
  exact Fintype.ofFinite _

theorem box_residue_error (T : ℕ) {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (v : Residues A) :
    |(𝔼 x ∈ box4 T, if ∀ P : A, Ideal.Quotient.mk P.val (ofQuad x) = v P
      then (1:ℝ) else 0) - ∏ P ∈ A, 1 / (P.absNorm:ℝ)| ≤
      16 * (period A:ℝ) / (2*(T:ℝ)+1) := by
  let _ : ∀ P : A, Fintype (O ⧸ P.val) := residueFintype hp
  let f (g : Residues A) : ℝ := if ∀ P, g P = v P then 1 else 0
  have hf (g) : |f g| ≤ 1 := by unfold f; split <;> simp
  have he : (𝔼 g, f g) = ∏ P ∈ A, 1 / (P.absNorm:ℝ) := by
    have he' (g) : f g = if g = v then (1:ℝ) else 0 := by
      simp only [f,funext_iff]
    rw [expect_eq_sum_div_card,card_univ,residue_card,period, Nat.cast_prod,
      prod_div_distrib,prod_const_one]
    simp_rw [he']
    simp
  have hb := box_period_mean (reduce A) (reduce_surjective hp) (period_pos hp)
    (residue_period A) T f hf
  rw [mul_one,he] at hb
  change |(𝔼 x ∈ box4 T, f (reduce A x)) - _| ≤ _
  rw [expect_eq_sum_div_card,cube_card]
  have ht : 0 < 2*(T:ℝ)+1 := by positivity
  rw [div_sub' (pow_pos ht 4).ne',abs_div,abs_of_pos (pow_pos ht 4)]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by field_simp)

def levelReduce (M : Level) (A : Finset (Ideal O)) :
    Quad →+ (O ⧸ modulus M) × Residues A :=
  ((Ideal.Quotient.mk (modulus M)).toAddMonoidHom.comp ofQuad).prod (reduce A)

lemma level_surjective {M : Level} {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬P ∣ modulus M) :
    Function.Surjective (levelReduce M A) := by
  intro v
  let J : Option A → Ideal O
    | none => modulus M
    | some P => P.val
  have hc : Pairwise (Function.onFun IsCoprime J) := by
    intro i j hne
    cases i <;> cases j
    · exact (hne rfl).elim
    · rename_i P
      exact (coprime_of_not_dvd (hp P P.property) (ho P P.property)).symm
    · rename_i P
      exact coprime_of_not_dvd (hp P P.property) (ho P P.property)
    · rename_i P Q
      exact prime_coprime (hp P P.property) (hp Q Q.property)
        (fun he => hne (congrArg some (Subtype.ext he)))
  let w : (i : Option A) → O ⧸ J i
    | none => v.1
    | some P => v.2 P
  obtain ⟨x,hx⟩ := Ideal.pi_quotient_surjective hc w
  obtain ⟨y,rfl⟩ := ofQuad_onto x
  exact ⟨y,Prod.ext (hx none) (funext fun P => hx (some P))⟩

lemma level_period (M : Level) (A : Finset (Ideal O)) (v : (O ⧸ modulus M) × Residues A) :
    (idx M * period A) • v = 0 := by
  apply Prod.ext
  · change (idx M * period A) • v.1 = 0
    have hz : (idx M : O ⧸ modulus M) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk (modulus M))]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem M)
    rw [nsmul_eq_mul,Nat.cast_mul,hz,zero_mul,zero_mul]
  · change (idx M * period A) • v.2 = 0
    rw [mul_smul,residue_period,smul_zero]

lemma level_card (M : Level) [Fintype (O ⧸ modulus M)] :
    Fintype.card (O ⧸ modulus M) = idx M := by
  rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]

def classBox (T : ℕ) (M : Level) (x : O) : Finset Quad :=
  (box4 T).filter (fun y => ofQuad y - x ∈ modulus M)

theorem class_box_crt {M : Level} (hm : 0 < M) {A : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (ho : ∀ P ∈ A, ¬P ∣ modulus M)
    [∀ P : A, Fintype (O ⧸ P.val)] (T : ℕ) (x : O) (f : Residues A → ℝ)
    {C : ℝ} (hf : ∀ g, |f g| ≤ C) :
    |(∑ y ∈ classBox T M x, f (reduce A y)) -
      (2*(T:ℝ)+1)^4 / (idx M:ℝ) * (𝔼 g : Residues A, f g)| ≤
      16 * (2*(T:ℝ)+1)^3 * ((idx M:ℝ) * period A) * C := by
  let _ : Finite (O ⧸ modulus M) :=
    (modulus M).finiteQuotientOfFreeOfNeBot (modulus_ne hm)
  let _ := Fintype.ofFinite (O ⧸ modulus M)
  let z := Ideal.Quotient.mk (modulus M) x
  let g (v : (O ⧸ modulus M) × Residues A) := if v.1 = z then f v.2 else 0
  have hg (v) : |g v| ≤ C := by
    unfold g
    split
    · exact hf _
    rw [abs_zero]
    exact (abs_nonneg _).trans (hf 0)
  have he : (𝔼 v, g v) = (𝔼 v, f v) / (idx M:ℝ) := by
    rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,card_univ,
      Fintype.card_prod,level_card,Nat.cast_mul,Fintype.sum_prod_type]
    unfold g
    simp only
    rw [sum_comm]
    simp_rw [Fintype.sum_ite_eq']
    ring
  have hs : (∑ y ∈ box4 T, g (levelReduce M A y)) =
      ∑ y ∈ classBox T M x, f (reduce A y) := by
    rw [classBox,sum_filter]
    refine sum_congr rfl fun y _ => ?_
    change (if Ideal.Quotient.mk (modulus M) (ofQuad y) =
        Ideal.Quotient.mk (modulus M) x then f (reduce A y) else 0) = _
    rw [Ideal.Quotient.eq]
  have h := box_period_mean (levelReduce M A) (level_surjective hp ho)
    (Nat.mul_pos (idx_pos hm) (period_pos hp)) (level_period M A) T g hg
  rw [hs,he,Nat.cast_mul,mul_div_assoc',← div_mul_eq_mul_div] at h
  exact h


end Quartic5.Sieve

end
end

section

/-!
Ramanujan expansion of products of Selberg weights. On each local
quotient the centered factor has just two values. Expanding its square
directly controls the coefficient sum without a divisor inversion.
-/

open NumberField CMGold Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field Quartic5.Supply

lemma pack_mem {A d : Finset (Ideal O)} {D : ℕ} :
    d ∈ selPack A D ↔ d ⊆ A ∧ period d ≤ D := by
  simp only [selPack,mem_filter,mem_powerset,period]

lemma period_mono {A d : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (hd : d ⊆ A) :
    period d ≤ period A :=
  prod_le_prod_of_subset_of_one_le₀ hd (fun _ _ => Nat.zero_le _)
    (fun P hP _ => absNorm_pos (hp P hP).ne_zero)

lemma period_union_le {A d e : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hd : d ⊆ A) : period (d ∪ e) ≤ period d * period e := by
  have hi : 0 < period (d ∩ e) :=
    period_pos (fun P hP => hp P ((inter_subset_left.trans hd) hP))
  exact (Nat.le_mul_of_pos_right _ hi).trans_eq (prod_union_inter (f:=Ideal.absNorm))

lemma period_single_le {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {P : Ideal O} (hP : P ∈ A) : P.absNorm ≤ period A := by
  simpa [period] using period_mono hp (singleton_subset_iff.mpr hP)

lemma period_mem_le {D : ℕ} {A d : Finset (Ideal O)}
    (hp : ∀ P ∈ A, Prime P) (hd : d ∈ selPack A D)
    {P : Ideal O} (hP : P ∈ d) : P.absNorm ≤ D :=
  (period_single_le (fun P h => hp P ((pack_mem.mp hd).1 h)) hP).trans (pack_mem.mp hd).2

def hitPrimes (A : Finset (Ideal O)) (y : O) := A.filter fun P => y ∈ P

lemma norm_eq_of_prime_hit {P : Ideal O} (hp : Prime P) {y : Quad}
    (hy : good y) (hm : ofQuad y ∈ P) : P.absNorm = nval y := by
  have hd : P ∣ Ideal.span {ofQuad y} := Ideal.dvd_iff_le.mpr
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))
  have hn := map_dvd Ideal.absNorm hd
  rw [Ideal.absNorm_span_singleton,norm_eq] at hn
  exact (Nat.dvd_prime hy).mp hn |>.resolve_left (by have := two_le_absNorm_of_prime hp; omega)

lemma avoids_small_prime {P : Ideal O} (hp : Prime P) {y : Quad}
    (hy : good y) (hn : P.absNorm < nval y) : ofQuad y ∉ P :=
  fun h => hn.ne (norm_eq_of_prime_hit hp hy h)

lemma selWeight_large {A : Finset (Ideal O)} {D : ℕ} (hp : ∀ P ∈ A, Prime P)
    (hD : 1 ≤ D) {y : Quad} (hy : good y) (hn : D < nval y) :
    selWeight A D (hitPrimes A (ofQuad y)) = 1 := by
  have hG := zero_lt_one.trans_le (selG_ge_one hp hD)
  rw [selWeight,div_eq_iff hG.ne',one_mul,selG]
  refine sum_congr rfl (fun d hd => prod_congr rfl fun P hP => ?_)
  have hne := avoids_small_prime (hp P ((pack_mem.mp hd).1 hP)) hy
    ((period_mem_le hp hd hP).trans_lt hn)
  simp [selAtom,hitPrimes,hne]

def ramAtom (P : Ideal O) (B : Finset (Ideal O)) : ℝ :=
  (if P ∈ B then (P.absNorm : ℝ) else 0) - 1

def ram (q B : Finset (Ideal O)) : ℝ := ∏ P ∈ q, ramAtom P B

def ramValue (q : Finset (Ideal O)) (y : O) : ℝ :=
  ∏ P ∈ q, ((if y ∈ P then (P.absNorm : ℝ) else 0) - 1)

lemma ram_hit {A q : Finset (Ideal O)} (hq : q ⊆ A) (y : O) :
    ram q (hitPrimes A y) = ramValue q y := by
  refine prod_congr rfl fun P hP => ?_
  simp [ramAtom,hitPrimes,hq hP]

private def localCoeff (P : Ideal O) (x y z : Prop) : ℝ :=
  if z then
    if x then
      if y then (P.absNorm - (2:ℝ)) * (selCost P)^2 else -selCost P
    else if y then -selCost P else 0
  else if x then
    if y then selCost P else 0
  else if y then 0 else 1

private def pairCoeff (A d e q : Finset (Ideal O)) : ℝ :=
  ∏ P ∈ A, localCoeff P (P ∈ d) (P ∈ e) (P ∈ q)

def ramCoeff (A : Finset (Ideal O)) (D E : ℕ) (q : Finset (Ideal O)) : ℝ :=
  (∑ d ∈ selPack A D, ∑ e ∈ selPack A E, pairCoeff A d e q) / (selG A D * selG A E)

private lemma local_expansion {P : Ideal O} (hp : Prime P) (x y : Prop) [Decidable x] [Decidable y]
    (B : Finset (Ideal O)) :
    (if x then selAtom P B else 1) * (if y then selAtom P B else 1) =
    localCoeff P x y True * ramAtom P B + localCoeff P x y False := by
  have ht := sub_pos.mpr (norm_one hp)
  by_cases hx : x <;> by_cases hy : y <;> by_cases hb : P ∈ B <;>
    simp [hx,hy,hb,localCoeff,ramAtom,selAtom,selCost] <;> field_simp <;> ring

private lemma pair_expansion {A d e : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hd : d ⊆ A) (he : e ⊆ A) (B : Finset (Ideal O)) :
    selBasis d B * selBasis e B = ∑ q ∈ A.powerset, pairCoeff A d e q * ram q B := by
  let L (P : Ideal O) (z : Prop) := localCoeff P (P ∈ d) (P ∈ e) z
  have hx : selBasis d B * selBasis e B =
      ∏ P ∈ A, (L P True * ramAtom P B + L P False) := by
    rw [selBasis,selBasis,← inter_eq_right.mpr hd,← inter_eq_right.mpr he,
      ← prod_ite_mem,← prod_ite_mem,← prod_mul_distrib]
    exact prod_congr rfl fun P hP => local_expansion (hp P hP) (P ∈ d) (P ∈ e) B
  rw [hx,prod_add]
  refine sum_congr rfl fun q hq => ?_
  have hq' := mem_powerset.mp hq
  have hprod : pairCoeff A d e q = (∏ P ∈ q, L P True) * ∏ P ∈ A \ q, L P False := by
    calc
      pairCoeff A d e q = ∏ P ∈ A, (if P ∈ q then L P True else L P False) := by
        refine prod_congr rfl fun P _ => ?_
        by_cases hP : P ∈ q <;> simp [L,hP]
      _ = _ := by
        rw [prod_ite,filter_mem_eq_inter,inter_eq_right.mpr hq',← sdiff_eq_filter]
  rw [hprod,prod_mul_distrib,ram]
  ring

private lemma pair_empty {A d e : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hd : d ⊆ A) (he : e ⊆ A) :
    pairCoeff A d e ∅ = selMean A (fun B => selBasis d B * selBasis e B) := by
  rw [selBasis_orthogonal hp hd he]
  by_cases hh : d = e
  · subst e
    rw [ite_eq_left rfl,← inter_eq_right.mpr hd,← prod_ite_mem]
    refine prod_congr rfl fun P hA => ?_
    by_cases hP : P ∈ d <;> simp [hP,hA,localCoeff]
  rw [ite_eq_right hh]
  have hx : ∃ P ∈ A, (P ∈ d ∧ P ∉ e) ∨ (P ∈ e ∧ P ∉ d) := by
    by_contra! hs
    apply hh
    ext P
    exact ⟨fun h => (hs P (hd h)).1 h, fun h => (hs P (he h)).2 h⟩
  obtain ⟨P,hP,h⟩ := hx
  apply prod_eq_zero hP
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> simp [localCoeff,h1,h2]

private lemma pair_support {A d e q : Finset (Ideal O)} (hq : q ⊆ A)
    (h : pairCoeff A d e q ≠ 0) : q ⊆ d ∪ e := by
  intro P hP
  by_contra hn
  have hh := not_or.mp (mt mem_union.mpr hn)
  apply h
  apply prod_eq_zero (hq hP)
  simp [localCoeff,hP,hh.1,hh.2]

lemma ramCoeff_vanish {A q : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {D E : ℕ} (hq : q ⊆ A) (hbig : D*E < period q) : ramCoeff A D E q = 0 := by
  rw [ramCoeff]
  suffices (∑ d ∈ selPack A D, ∑ e ∈ selPack A E, pairCoeff A d e q) = 0 by
    rw [this,zero_div]
  refine sum_eq_zero fun d hd => sum_eq_zero fun e he => ?_
  obtain ⟨hd,hd'⟩ := pack_mem.mp hd
  obtain ⟨he,he'⟩ := pack_mem.mp he
  by_contra hn
  have hu : d ∪ e ⊆ A := union_subset hd he
  have hl := period_mono (fun P h => hp P (hu h)) (pair_support hq hn)
  exact hbig.not_ge (hl.trans ((period_union_le hp hd).trans (Nat.mul_le_mul hd' he')))

lemma powerset_products {ι : Type*} (A : Finset ι) (f : ι → Prop → ℝ) :
    (∑ d ∈ A.powerset, ∏ P ∈ A, f P (P ∈ d)) = ∏ P ∈ A, (f P True + f P False) := by
  rw [prod_add]
  refine sum_congr rfl fun d hd => ?_
  have h (P : ι) : f P (P ∈ d) = if P ∈ d then f P True else f P False := by
    by_cases hP : P ∈ d <;> simp [hP]
  rw [prod_congr rfl (fun P _ => h P),prod_ite,filter_mem_eq_inter,
    inter_eq_right.mpr (mem_powerset.mp hd),← sdiff_eq_filter]

lemma powerset_pair_products {ι : Type*} (A : Finset ι) (f : ι → Prop → Prop → ℝ) :
    (∑ d ∈ A.powerset, ∑ e ∈ A.powerset, ∏ P ∈ A, f P (P ∈ d) (P ∈ e)) =
      ∏ P ∈ A, ((f P True True + f P True False) + (f P False True + f P False False)) := by
  have h (d : Finset ι) := powerset_products A (fun P y => f P (P ∈ d) y)
  simp_rw [h]
  exact powerset_products A (fun P x => f P x True + f P x False)

private lemma local_coeff_bound {P : Ideal O} (hp : Prime P) (z : Prop) [Decidable z] :
    (|localCoeff P True True z| + |localCoeff P True False z|) +
      (|localCoeff P False True z| + |localCoeff P False False z|) ≤
      (if z then 3 / (P.absNorm:ℝ) else 1) * (1 + 3 / (P.absNorm:ℝ)) := by
  have hc := selCost_pos hp
  have hn := norm_pos hp
  have hl := norm_two hp
  have hcost : selCost P ≤ 3/(P.absNorm:ℝ) :=
    (cost_le_twice hp).trans (div_le_div_of_nonneg_right (by norm_num) hn.le)
  by_cases hz : z
  · have ht : (P.absNorm : ℝ) - 1 > 0 := sub_pos.mpr (norm_one hp)
    have hsq : ((P.absNorm:ℝ)-2) * (selCost P)^2 ≤ selCost P := by
      unfold selCost
      field_simp
      linarith
    have hnn := mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (selCost P))
    have he : 3 / (P.absNorm:ℝ) * (1 + selCost P) = 3 * selCost P := by
      unfold selCost
      field_simp
      ring
    simp only [hz,localCoeff,ite_true,ite_false,abs_zero,abs_neg,abs_of_pos hc,abs_of_nonneg hnn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcost)
      (by positivity : (0:ℝ) ≤ 3 / (P.absNorm:ℝ)))
    rw [he]
    linarith
  simp only [hz,localCoeff,ite_true,ite_false,abs_zero,abs_one,abs_of_pos hc]
  linarith

private lemma pairCoeff_bound {A q : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (hq : q ⊆ A) :
    (∑ d ∈ A.powerset, ∑ e ∈ A.powerset, |pairCoeff A d e q|) ≤
      3^q.card / (period q:ℝ) * ∏ P ∈ A, (1 + 3/(P.absNorm:ℝ)) := by
  simp only [pairCoeff,abs_prod]
  rw [powerset_pair_products A (fun P x y => |localCoeff P x y (P ∈ q)|)]
  refine (prod_le_prod₀ (fun P _ => by positivity)
    (fun P hP => local_coeff_bound (hp P hP) (P ∈ q))).trans_eq ?_
  rw [prod_mul_distrib,prod_ite_mem,inter_eq_right.mpr hq,
    prod_div_distrib,prod_const,period,Nat.cast_prod]

lemma ramCoeff_bound {A q : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {D E : ℕ} (hD : 1 ≤ D) (hE : 1 ≤ E) (hq : q ⊆ A) :
    |ramCoeff A D E q| ≤ 3^q.card / (period q:ℝ) * ∏ P ∈ A, (1 + 3/(P.absNorm:ℝ)) := by
  have hG : 1 ≤ selG A D * selG A E := one_le_mul_of_one_le_of_one_le
    (selG_ge_one hp hD) (selG_ge_one hp hE)
  rw [ramCoeff,abs_div,abs_of_pos (zero_lt_one.trans_le hG)]
  refine le_trans (div_le_self (abs_nonneg _) hG) ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (pairCoeff_bound hp hq)
  have hi : selPack A D ⊆ A.powerset := filter_subset _ _
  have hj : selPack A E ⊆ A.powerset := filter_subset _ _
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi
    (fun d _ _ => sum_nonneg (fun _ _ => abs_nonneg _)))
  exact sum_le_sum fun d _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum_of_subset_of_nonneg hj (fun _ _ _ => abs_nonneg _))

lemma ramCoeff_empty {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (D E : ℕ) :
    ramCoeff A D E ∅ = selCov A D E := by
  unfold ramCoeff selCov selWeight selMean
  simp only [div_mul_div_comm]
  simp only [← mul_div_assoc,← sum_div]
  congr 1
  simp_rw [sum_mul_sum,mul_sum]
  rw [sum_comm (s:=A.powerset)]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm (s:=A.powerset)]
  exact sum_congr rfl fun e he => pair_empty hp (pack_mem.mp hd).1 (pack_mem.mp he).1

lemma selWeight_expansion {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    (D E : ℕ) (B : Finset (Ideal O)) :
    selWeight A D B * selWeight A E B =
      ∑ q ∈ selPack A (D*E), ramCoeff A D E q * ram q B := by
  have hs : selPack A (D*E) ⊆ A.powerset := filter_subset _ _
  rw [sum_subset hs (fun q hq hn => mul_eq_zero_of_left
    (ramCoeff_vanish hp (mem_powerset.mp hq)
      (lt_of_not_ge (fun h => hn (pack_mem.mpr ⟨mem_powerset.mp hq,h⟩)))) _)]
  simp only [ramCoeff,selWeight,div_mul_div_comm]
  simp only [div_mul_eq_mul_div,← sum_div]
  congr 1
  simp_rw [sum_mul_sum,sum_mul]
  rw [sum_comm (s:=A.powerset)]
  refine sum_congr rfl fun d hd => ?_
  rw [sum_comm (s:=A.powerset)]
  exact sum_congr rfl fun e he => pair_expansion hp (pack_mem.mp hd).1 (pack_mem.mp he).1 B

theorem selWeight_product {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P)
    {D E : ℕ} (hD : 1 ≤ D) (hE : 1 ≤ E) (y : O) :
    selWeight A D (hitPrimes A y) * selWeight A E (hitPrimes A y) - selCov A D E =
      ∑ q ∈ (selPack A (D*E)).erase ∅, ramCoeff A D E q * ramValue q y := by
  have he : ∅ ∈ selPack A (D*E) := pack_mem.mpr
    ⟨empty_subset _,by simpa [period] using Nat.mul_le_mul hD hE⟩
  rw [sum_erase_eq_sub he,selWeight_expansion hp,ramCoeff_empty hp]
  simp only [ramValue,prod_empty,mul_one]
  congr 1
  exact sum_congr rfl fun q hq => congrArg (ramCoeff A D E q * ·)
    (ram_hit (pack_mem.mp hq).1 y)


end Quartic5.Sieve

end
end

section

/-!
Counting squarefree conductors and retaining the exact main constant in
the Selberg diagonal after removal of bad and small primes.
-/

open NumberField CMGold Finset Real Filter
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sieve
open Quartic5.Field

lemma mem_of_dvd_prime_prod {P : Ideal O} (hp : Prime P) {A : Finset (Ideal O)}
    (hA : ∀ Q ∈ A, Prime Q) (h : P ∣ ∏ Q ∈ A, Q) : P ∈ A := by
  induction A using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | @insert Q A hQ ih =>
    rw [prod_insert hQ] at h
    rcases hp.dvd_or_dvd h with h|h
    · have hq := hA Q (mem_insert_self ..)
      have he := ((Ideal.isPrime_of_prime hq).isMaximal hq.ne_zero).eq_of_le
        (mt Ideal.isUnit_iff.mpr hp.not_isUnit) (Ideal.dvd_iff_le.mp h)
      exact mem_insert.mpr (Or.inl he.symm)
    exact mem_insert_of_mem (ih (fun R hR => hA R (mem_insert_of_mem hR)) h)

lemma prime_prod_injective {A B : Finset (Ideal O)} (ha : ∀ P ∈ A, Prime P)
    (hb : ∀ P ∈ B, Prime P) (h : (∏ P ∈ A, P) = ∏ P ∈ B, P) : A = B := by
  ext P
  constructor
  · intro hP
    exact mem_of_dvd_prime_prod (ha P hP) hb (h ▸ dvd_prod_of_mem (fun Q => Q) hP)
  intro hP
  exact mem_of_dvd_prime_prod (hb P hP) ha (h.symm ▸ dvd_prod_of_mem (fun Q => Q) hP)

lemma pack_card_le {A : Finset (Ideal O)} (hp : ∀ P ∈ A, Prime P) (D : ℕ) :
    (selPack A D).card ≤ (idealBall K D).card := by
  have hd (d : Finset (Ideal O)) (h : d ∈ selPack A D) (P) (hP : P ∈ d) :=
    hp P ((pack_mem.mp h).1 hP)
  refine card_le_card_of_injOn (fun d => ∏ P ∈ d, P) ?_ ?_
  · intro d h
    refine mem_idealBall.mpr ⟨prod_ne_zero_iff.mpr fun P hP => (hd d h P hP).ne_zero,?_⟩
    rw [map_prod]
    exact (pack_mem.mp h).2
  exact fun d h e k => prime_prod_injective (hd d h) (hd e k)

theorem pack_card_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : ℕ), 1 ≤ D → ∀ A : Finset (Ideal O),
      (∀ P ∈ A, Prime P) → ((selPack A D).card:ℝ) ≤ C * D := by
  obtain ⟨C,h⟩ := (tendsto_card_idealBall_div K).bddAbove_range
  refine ⟨max C 1,le_max_right _ _,?_⟩
  intro D hD A hp
  refine (Nat.cast_le.mpr (pack_card_le hp D)).trans ?_
  exact (div_le_iff₀ (Nat.cast_pos.mpr hD)).mp
    ((h (Set.mem_range_self D)).trans (le_max_left ..))

lemma primeDensity_union {A B : Finset (Ideal O)} (ha : ∀ P ∈ A, Prime P)
    (hb : ∀ P ∈ B, Prime P) :
    primeDensity A * primeDensity B ≤ primeDensity (A ∪ B) := by
  have hp (P) (h : P ∈ A ∪ B) : Prime P := (mem_union.mp h).elim (ha P) (hb P)
  have he : primeDensity (A ∪ B) * primeDensity (A ∩ B) =
      primeDensity A * primeDensity B := prod_union_inter
  rw [← he]
  exact mul_le_of_le_one_right (primeDensity_pos hp).le
    (primeDensity_le_one (fun P h => ha P (mem_inter.mp h).1))

theorem selCov_omitted {c : ℝ} (hc : 0 < c) (hl : c < dedekindZeta_residue K) :
    ∀ᶠ D : ℕ in atTop, ∀ A F S B : Finset (Ideal O), (∀ P ∈ A, Prime P) →
      (∀ P ∈ F, Prime P) → (∀ P ∈ S, Prime P) → (∀ P ∈ B, Prime P) →
      (∀ P : Ideal O, Prime P → P.absNorm ≤ D → P ∈ A ∨ P ∈ F ∨ P ∈ S ∨ P ∈ B) →
      primeDensity F * primeDensity S * primeDensity B * (c * log D) *
        selCov A D D ≤ 1 := by
  filter_upwards [selCov_bound hc hl,eventually_ge_atTop 1] with D h hD
  intro A F S B hp hf hs hb hcov
  have hu (P) (h : P ∈ F ∪ S) : Prime P := (mem_union.mp h).elim (hf P) (hs P)
  have hv (P) (h : P ∈ F ∪ S ∪ B) : Prime P := (mem_union.mp h).elim (hu P) (hb P)
  have hm := (mul_le_mul_of_nonneg_right (primeDensity_union hf hs)
    (primeDensity_pos hb).le).trans (primeDensity_union hu hb)
  have hn := hm.trans (primeDensity_mono hv (show (F ∪ S ∪ B) \ A ⊆ _ from sdiff_subset))
  have hw : 0 ≤ selCov A D D := by
    rw [selCov_self hp hD]
    exact div_nonneg zero_le_one (zero_le_one.trans (selG_ge_one hp hD))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn
    (mul_nonneg hc.le (log_nonneg (by exact_mod_cast hD)))) hw).trans ?_
  refine h A _ hp (fun P hP => hv P (mem_sdiff.mp hP).1) sdiff_disjoint ?_
  intro P hP ht
  by_cases ha : P ∈ A
  · exact Or.inr ha
  exact Or.inl (mem_sdiff.mpr ⟨by
    simpa only [mem_union,or_assoc] using (hcov P hP ht).resolve_left ha,ha⟩)

lemma floor_exp_log_lower {v : ℝ} (hv : v < 1) :
    ∀ᶠ t : ℝ in atTop, v * t ≤ log ⌊exp t⌋₊ := by
  have ht : Tendsto (fun t : ℝ => t * (1-v)) atTop atTop :=
    tendsto_id.atTop_mul_const (sub_pos.mpr hv)
  filter_upwards [ht.eventually (eventually_ge_atTop (log 2)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop 2)] with t h1 h2
  have h3 : exp (v*t) ≤ exp t / 2 := by
    rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_sub,exp_le_exp]
    linarith
  have h4 : exp t / 2 ≤ (⌊exp t⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (exp t)]
  rw [le_log_iff_exp_le (lt_of_lt_of_le (by positivity) h4)]
  exact h3.trans h4

lemma sharp_budget {ε : ℝ} (he : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ (2+ε) * (exp (-(2*β)) * exp (-β) * exp (-β)) = 2 := by
  have h : 1 < 1+ε/2 := by linarith
  let β := log (1+ε/2) / 4
  refine ⟨β,div_pos (log_pos h) (by norm_num),?_⟩
  rw [← exp_add,← exp_add,show -(2*β) + -β + -β = -log (1+ε/2) by unfold β; ring,
    exp_neg,exp_log (zero_lt_one.trans h)]
  field_simp

theorem selCov_sharp {ε : ℝ} (he : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ ∀ a : ℝ, 0 < a → ∀ᶠ L : ℝ in atTop,
      let D := ⌊exp (a*L/2)⌋₊
      ∀ A F S B : Finset (Ideal O), (∀ P ∈ A, Prime P) →
        (∀ P ∈ F, Prime P) → (∀ P ∈ S, Prime P) → (∀ P ∈ B, Prime P) →
        (∀ P : Ideal O, Prime P → P.absNorm ≤ D → P ∈ A ∨ P ∈ F ∨ P ∈ S ∨ P ∈ B) →
        (∑ P ∈ B, 1 / (P.absNorm:ℝ)) ≤ β →
        a * selCov A D D * primeDensity S ≤
          (2+ε) / (dedekindZeta_residue K * primeDensity F * L) := by
  obtain ⟨β,hβ,heq⟩ := sharp_budget he
  refine ⟨β,hβ,?_⟩
  intro a ha
  have hk := dedekindZeta_residue_pos K
  let c := dedekindZeta_residue K * exp (-β)
  have hc : 0 < c := mul_pos hk (exp_pos _)
  have hu := exp_lt_one_iff.mpr (show -β < 0 by linarith)
  have hc' : c < dedekindZeta_residue K := mul_lt_of_lt_one_right hk hu
  have ht : Tendsto (fun L : ℝ => a*L/2) atTop atTop :=
    (tendsto_id.const_mul_atTop ha).atTop_div_const (by norm_num)
  have hd := tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp ht)
  filter_upwards [hd.eventually (selCov_omitted hc hc'),hd.eventually (eventually_ge_atTop 1),
    ht.eventually (floor_exp_log_lower hu),eventually_gt_atTop (0:ℝ)] with L h hD hu' hL
  intro D A F S B hp hf hs hb hcov hB
  change 1 ≤ D at hD
  have h₁ := h A F S B hp hf hs hb hcov
  change primeDensity F * primeDensity S * primeDensity B * (c * log D) *
      selCov A D D ≤ 1 at h₁
  have h₂ := density_lower_of_sum hb hB
  change exp (-β) * (a*L/2) ≤ log D at hu'
  have h₃ : 0 ≤ selCov A D D := by
    rw [selCov_self hp hD]
    exact div_nonneg zero_le_one (zero_le_one.trans (selG_ge_one hp hD))
  have h₄ := primeDensity_pos hf
  have h₅ := primeDensity_pos hs
  have h₇ := primeDensity_pos hb
  have h₆ : primeDensity F * primeDensity S * exp (-(2*β)) *
      (c * (exp (-β) * (a*L/2))) * selCov A D D ≤ 1 := by
    refine le_trans ?_ h₁
    gcongr
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (show (2+ε) * 1 ≤ 2+ε by simp)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 2+ε))
  unfold c
  exact le_of_eq (by
    linear_combination -(a * selCov A D D * primeDensity S *
      (dedekindZeta_residue K * primeDensity F * L)/2) * heq)

end Quartic5.Sieve

end
end
