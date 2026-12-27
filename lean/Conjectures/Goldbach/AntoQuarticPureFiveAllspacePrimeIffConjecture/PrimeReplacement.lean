import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.UpperMoments
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ConductorBounds
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SievePrelim
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LargeConductors
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SmallConductors
import Mathlib
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SampleSpread
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

section
/-!
A finite Taylor expansion in centered local factors. A total degree cutoff
allows the constant terms of two nested sieves to cancel exactly. The pointwise
remainder is controlled by one elementary symmetric function.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)


section Elementary

variable {ι : Type*} {P : Finset ι} {p : ι}

def early (P : Finset ι) (k : ℕ) : Finset (Finset ι) := P.powerset.filter (fun q => q.card < k)

def cut (P : Finset ι) (k : ℕ) (f : ι → ℝ) := ∑ q ∈ early P k, ∏ i ∈ q, f i

def layer (P : Finset ι) (k : ℕ) (f : ι → ℝ) :=
  ∑ q ∈ powersetCard k P, ∏ i ∈ q, |f i|

lemma layer_nn (P : Finset ι) (k : ℕ) (f : ι → ℝ) : 0 ≤ layer P k f := by
  unfold layer
  positivity

lemma cut_insert [DecidableEq ι] (hp : p ∉ P) (k : ℕ) (f : ι → ℝ) :
    cut (insert p P) (k+1) f = cut P (k+1) f + f p * cut P k f := by
  simp only [cut,early,sum_filter,sum_powerset_insert hp,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun q hq => ?_)
  have h : p ∉ q := fun hq' => hp (mem_powerset.mp hq hq')
  simp only [card_insert_of_notMem h,prod_insert h,Nat.succ_lt_succ_iff,mul_ite,mul_zero]

lemma layer_insert [DecidableEq ι] (hp : p ∉ P) (k : ℕ) (f : ι → ℝ) :
    layer (insert p P) (k+1) f = layer P (k+1) f + |f p| * layer P k f := by
  simp only [layer,powersetCard_eq_filter,sum_filter,sum_powerset_insert hp,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun q hq => ?_)
  have h : p ∉ q := fun hq' => hp (mem_powerset.mp hq hq')
  simp only [card_insert_of_notMem h,prod_insert h,Nat.succ.injEq,mul_ite,mul_zero]

lemma remainder (P : Finset ι) (k : ℕ) (f g : ι → ℝ) (hg : ∀ i ∈ P, 1 ≤ g i)
    (hf : ∀ i ∈ P, |1 + f i| ≤ g i) :
    |(∏ i ∈ P, (1 + f i)) - cut P k f| ≤ (∏ i ∈ P, g i) * layer P k f := by
  induction P using Finset.induction_on generalizing k with
  | empty =>
    cases k <;> simp [cut,early,layer,powersetCard_eq_filter,sum_filter]
  | @insert p P hp ih =>
    cases k with
    | zero =>
      simpa [cut,early,abs_prod,layer] using
        prod_le_prod₀ (fun i _ => abs_nonneg (1+f i)) hf
    | succ k =>
      have hg' (i) (hi : i ∈ P) := hg i (mem_insert_of_mem hi)
      have hf' (i) (hi : i ∈ P) := hf i (mem_insert_of_mem hi)
      let e (j : ℕ) := (∏ i ∈ P, (1+f i)) - cut P j f
      have h : (∏ i ∈ insert p P, (1+f i)) - cut (insert p P) (k+1) f =
          e (k+1) + f p * e k := by
        rw [prod_insert hp,cut_insert hp]
        unfold e
        ring
      rw [h,layer_insert hp,prod_insert hp]
      have h₁ := add_le_add (ih (k+1) hg' hf')
        (mul_le_mul_of_nonneg_left (ih k hg' hf') (abs_nonneg (f p)))
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      refine h₁.trans ?_
      have hn := prod_nonneg (fun i hi => zero_le_one.trans (hg' i hi))
      have h₂ := le_mul_of_one_le_left (mul_nonneg hn (layer_nn P (k+1) f))
        (hg p (mem_insert_self _ _))
      have h₃ := le_mul_of_one_le_left (mul_nonneg (abs_nonneg (f p))
        (mul_nonneg hn (layer_nn P k f))) (hg p (mem_insert_self _ _))
      linarith only [h₂,h₃]

end Elementary
end Quartic5.Desieve
end
end

section
/-!
The short polynomial for a difference of two normalized sieves. Every
conductor contains a new prime.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)


variable {P U q : Factors} {k : ℕ} {M : Level} {D : ℕ}

def loss (P : Factors) (C : ℝ) := ∏ p ∈ P, (1 + C/(p.absNorm:ℝ))

lemma loss_ge (P : Factors) {C : ℝ} (hC : 0 ≤ C) : 1 ≤ loss P C :=
  one_le_prod₀ (fun p _ => le_add_of_nonneg_right (by positivity))

lemma loss_nonneg (P : Factors) {C : ℝ} (hC : 0 ≤ C) : 0 ≤ loss P C :=
  zero_le_one.trans (loss_ge P hC)

lemma loss_mono (hu : U ⊆ P) {C : ℝ} (hC : 0 ≤ C) : loss U C ≤ loss P C := by
  have hn := loss_nonneg U hC
  have h := loss_ge (P \ U) hC
  unfold loss at *
  rw [← prod_sdiff hu]
  exact le_mul_of_one_le_left hn h

def packet (P U : Factors) (k : ℕ) := early P k \ early U k

def weight (q : Factors) : ℂ := ↑(∏ p ∈ q, -selCost p)

def approx (P U : Factors) (k : ℕ) (y : O) : ℝ :=
  cut P k (atom y) - cut U k (atom y)

def Fits (P : Factors) (k D : ℕ) : Prop := ∀ q ⊆ P, q.card ≤ k → period q ≤ D

lemma early_mem : q ∈ early P k ↔ q ⊆ P ∧ q.card < k := by
  simp only [early,mem_filter,mem_powerset]

lemma sub_early (hu : U ⊆ P) : early U k ⊆ early P k := by
  intro q h
  obtain ⟨hq,hk⟩ := early_mem.mp h
  exact early_mem.mpr ⟨hq.trans hu,hk⟩

lemma packet_mem : q ∈ packet P U k ↔ q ⊆ P ∧ q.card < k ∧ ¬q ⊆ U := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp h
    obtain ⟨h₃,h₄⟩ := early_mem.mp h₁
    exact ⟨h₃,h₄,fun hs => h₂ (early_mem.mpr ⟨hs,h₄⟩)⟩
  exact fun ⟨h₁,h₂,h₃⟩ => Finset.mem_sdiff.mpr
    ⟨early_mem.mpr ⟨h₁,h₂⟩,fun h => h₃ (early_mem.mp h).1⟩

lemma weight_norm (hp : ∀ p ∈ q, Prime p) : ‖weight q‖ = ∏ p ∈ q, selCost p := by
  simp only [weight,Complex.norm_real,Real.norm_eq_abs,abs_prod,abs_neg]
  exact prod_congr rfl fun p h => abs_of_pos (selCost_pos (hp p h))

lemma weight_bound (hp : ∀ p ∈ q, Prime p) : ‖weight q‖ * period q ≤ 2^q.card := by
  rw [weight_norm hp,period,Nat.cast_prod,← prod_mul_distrib,← prod_const]
  refine prod_le_prod₀ (fun p h => mul_nonneg (selCost_pos (hp p h)).le (by positivity))
    (fun p h => ?_)
  exact (le_div_iff₀ (Sieve.norm_pos (hp p h))).mp (cost_le_twice (hp p h))

lemma approx_expansion (hu : U ⊆ P) (k : ℕ) (y : O) :
    (approx P U k y : ℂ) = ∑ q ∈ packet P U k, weight q * ramValue q y := by
  have h := sum_sdiff (sub_early (k := k) hu) (f := fun q => ∏ p ∈ q, atom y p)
  have hh : approx P U k y = ∑ q ∈ packet P U k, ∏ p ∈ q, atom y p :=
    (eq_sub_of_add_eq h).symm
  rw [hh,Complex.ofReal_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [weight,ramValue,← Complex.ofReal_mul,← prod_mul_distrib]
  rfl

lemma approx_short (hp : ∀ p ∈ P, Prime p) (ho : ∀ p ∈ P, ¬p ∣ modulus M)
    (hd : Fits P k D) :
    Short M D P (P \ U) (packet P U k) weight 2 1 := by
  refine ⟨hp,ho,sdiff_subset,fun _ h => (packet_mem.mp h).1,?_,?_,by norm_num,by norm_num,?_⟩
  · intro q h
    obtain ⟨hq,_,hu⟩ := packet_mem.mp h
    obtain ⟨p,hpq,hpu⟩ := not_subset.mp hu
    exact ⟨p,mem_inter.mpr ⟨hpq,mem_sdiff.mpr ⟨hq hpq,hpu⟩⟩⟩
  · intro q h
    obtain ⟨hq,hk,_⟩ := packet_mem.mp h
    exact hd q hq hk.le
  intro q h
  rw [one_mul]
  exact weight_bound (fun p h' => hp p ((packet_mem.mp h).1 h'))

lemma weight_mass (hp : ∀ p ∈ P, Prime p) (U : Factors) (hd : Fits P k D) :
    ∑ q ∈ packet P U k, ‖weight q‖ * period q ≤ D * loss P 2 := by
  rw [mul_comm (D:ℝ),loss,prod_one_add,sum_mul]
  have hu : packet P U k ⊆ P.powerset :=
    fun _ h => mem_powerset.mpr (packet_mem.mp h).1
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (by intros; positivity))
  refine sum_le_sum fun q h => ?_
  obtain ⟨hq,hk,_⟩ := packet_mem.mp h
  have hp' (p) (h' : p ∈ q) := hp p (hq h')
  rw [weight_norm hp']
  exact mul_le_mul (prod_le_prod₀ (fun p h' => (selCost_pos (hp' p h')).le)
    (fun p h' => cost_le_twice (hp' p h'))) (Nat.cast_le.mpr (hd q hq hk.le))
    (by positivity) (by positivity)

lemma atom_small {p : Ideal O} (hp : Prime p) (y : O) :
    |1 + atom y p| ≤ 1 + 2 / (p.absNorm:ℝ) := by
  by_cases h : y ∈ p
  · rw [atom_hit hp h,add_neg_cancel,abs_zero]
    positivity
  rw [atom_miss h,abs_of_pos (add_pos zero_lt_one (selCost_pos hp))]
  exact add_le_add_right (cost_le_twice hp) _

lemma sieve_error (hp : ∀ p ∈ P, Prime p) (k : ℕ) (y : O) :
    |sigma P y - cut P k (atom y)| ≤ loss P 2 * layer P k (atom y) := by
  rw [sigma_prod hp]
  exact remainder _ _ _ _ (fun p _ => le_add_of_nonneg_right (by positivity))
    (fun p h => atom_small (hp p h) y)

lemma approx_error (hp : ∀ p ∈ P, Prime p) (hu : U ⊆ P) (k : ℕ) (y : O) :
    |(sigma P y - sigma U y) - approx P U k y| ≤
      2 * loss P 2 * layer P k (atom y) := by
  have h : layer U k (atom y) ≤ layer P k (atom y) :=
    sum_le_sum_of_subset_of_nonneg (powersetCard_mono hu) (by intros; positivity)
  rw [approx,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  have h' := sieve_error (fun p hp' => hp p (hu hp')) k y
  have h'' := h'.trans (mul_le_mul (loss_mono hu (by norm_num)) h
    (layer_nn _ _ _) (loss_nonneg _ (by norm_num)))
  linarith only [sieve_error hp k y,h'']

end Quartic5.Desieve
end
end

section
/-!
The square of the elementary symmetric remainder is estimated directly
in a single congruence class. At a repeated prime a single absolute local
factor dominates both. Its mean is exactly two over the norm.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)

variable {P q r : Factors} {p : Ideal O} {T : ℕ} {M : Level} {D : ℕ}

def residueCost (p : Ideal O) (z : O ⧸ p) : ℝ := if z = 0 then 1 else selCost p

lemma residue_bound (hp : Prime p) (z : O ⧸ p) : residueCost p z ∈ Set.Icc (0:ℝ) 1 := by
  unfold residueCost
  split
  · exact ⟨zero_le_one,le_rfl⟩
  exact ⟨(selCost_pos hp).le,(cost_le_twice hp).trans
    (div_le_one_of_le₀ (Sieve.norm_two hp) (Sieve.norm_pos hp).le)⟩

lemma residue_value (hp : Prime p) (y : O) :
    residueCost p (Ideal.Quotient.mk p y) = |atom y p| := by
  unfold residueCost
  simp only [Ideal.Quotient.eq_zero_iff_mem]
  split
  · rename_i h
    rw [atom_hit hp h,abs_neg,abs_one]
  rename_i h
  rw [atom_miss h,abs_of_pos (selCost_pos hp)]

lemma residue_mean (hp : Prime p) [Fintype (O ⧸ p)] :
    (𝔼 z : O ⧸ p, residueCost p z) = 2/(p.absNorm:ℝ) := by
  have he (z : O ⧸ p) : residueCost p z =
      (if z = 0 then 1-selCost p else 0) + selCost p := by
    unfold residueCost
    split <;> ring
  rw [expect_eq_sum_div_card]
  simp_rw [he]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',ite_eq_left (mem_univ _),
    card_univ,← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
  congr 1
  have h := sub_pos.mpr (Sieve.norm_one hp)
  rw [selCost]
  field_simp
  ring

lemma pair_dom (hp : ∀ p ∈ q ∪ r, Prime p) (y : O) :
    (∏ p ∈ q, |atom y p|) * (∏ p ∈ r, |atom y p|) ≤ ∏ p ∈ q ∪ r, |atom y p| := by
  rw [← prod_union_inter]
  refine mul_le_of_le_one_right (by positivity) (prod_le_one₀
    (fun _ _ => by positivity) (fun p h => ?_))
  have hp' := hp p (mem_union_left r (mem_inter.mp h).1)
  rw [← residue_value hp']
  exact (residue_bound hp' _).2

lemma crt_cost (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (T : ℕ) (x : O) :
    ∑ y ∈ classBox T M x, ∏ p ∈ P, |atom (ofQuad y) p| ≤
      boxVolume T M * (∏ p ∈ P, 2/(p.absNorm:ℝ)) +
        16*(2*(T:ℝ)+1)^3 * (idx M * (period P:ℝ)) := by
  let _ : ∀ p : P, Fintype (O ⧸ p.val) := residueFintype hp
  let f (g : Residues P) : ℝ := ∏ p : P, residueCost p.val (g p)
  have hv (y : Quad) : f (Sieve.reduce P y) = ∏ p ∈ P, |atom (ofQuad y) p| := by
    rw [← prod_attach]
    exact prod_congr rfl fun p _ => residue_value (hp p p.property) _
  have hf (g : Residues P) : |f g| ≤ 1 := by
    rw [show f g = _ from rfl,abs_prod]
    refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun p _ => ?_
    have h := residue_bound (hp p p.property) (g p)
    simpa only [abs_of_nonneg h.1] using h.2
  have ha : (𝔼 g, f g) = ∏ p ∈ P, 2/(p.absNorm:ℝ) := by
    rw [← prod_attach]
    exact (expect_pi_mul (fun p : P => residueCost p.val)).trans
      (prod_congr rfl fun p _ => residue_mean (hp p p.property))
  have hc := class_box_crt hM hp ho T x f hf
  simp_rw [hv,ha,mul_one] at hc
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hc)).trans_eq (add_comm _ _)

lemma period_inverse (P : Factors) :
    1/(period P:ℝ) ≤ ∏ p ∈ P, 2/(p.absNorm:ℝ) := by
  rw [period,Nat.cast_prod,prod_div_distrib]
  exact div_le_div_of_nonneg_right (one_le_prod₀ (fun _ _ => by norm_num)) (by positivity)

lemma edge_error (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (h : 16*(idx M:ℝ)^2 * (period P:ℝ)^2 ≤ 2*(T:ℝ)+1) :
    16*(2*(T:ℝ)+1)^3 * (idx M * (period P:ℝ)) ≤
      boxVolume T M * (∏ p ∈ P, 2/(p.absNorm:ℝ)) := by
  have hD := period_pos hp
  have hM0 := idx_pos hM
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (period_inverse P)
    (by unfold boxVolume; positivity))
  unfold boxVolume
  field_simp
  linarith only [h]

lemma pair_cost (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (hq : q ⊆ P) (hr : r ⊆ P)
    (hq' : period q ≤ D) (hr' : period r ≤ D)
    (h : 16*(idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*(T:ℝ)+1) (x : O) :
    ∑ y ∈ classBox T M x,
      (∏ p ∈ q, |atom (ofQuad y) p|) * (∏ p ∈ r, |atom (ofQuad y) p|) ≤
      2 * boxVolume T M * (∏ p ∈ q ∪ r, 2/(p.absNorm:ℝ)) := by
  have ht := union_subset hq hr
  have hp' (p) (h : p ∈ q ∪ r) := hp p (ht h)
  have he : (period (q ∪ r):ℝ) ≤ (D:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (period_union_le hp hq).trans (Nat.mul_le_mul hq' hr')
  have hb : 16*(idx M:ℝ)^2 * (period (q ∪ r):ℝ)^2 ≤ 2*(T:ℝ)+1 := by
    apply le_trans _ h
    rw [show (D:ℝ)^4 = ((D:ℝ)^2)^2 by ring]
    gcongr
  refine (sum_le_sum (fun _ _ => pair_dom hp' _)).trans ?_
  have hc := crt_cost hM hp' (fun p h => ho p (ht h)) T x
  linarith only [hc,edge_error hM hp' hb]

end Quartic5.Desieve
end
end

section
/-!
A generating function charges each selected prime twice. Its value at
these fixed arguments pays an exponential gain in the truncation degree,
without dependence on the size of the omitted set.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)


variable {P U q r : Factors} {k T : ℕ} {M : Level} {D : ℕ}

def tariff (p : Ideal O) (a b : Prop) : ℝ :=
  (if a then 2 else 1) * (if b then 2 else 1) *
    (if a ∨ b then 2/(p.absNorm:ℝ) else 1)

lemma tariff_eq (hq : q ⊆ P) (hr : r ⊆ P) :
    (∏ p ∈ P, tariff p (p ∈ q) (p ∈ r)) =
      2^q.card * 2^r.card * (∏ p ∈ q ∪ r, 2/(p.absNorm:ℝ)) := by
  have h : P.filter (fun p => p ∈ q ∨ p ∈ r) = q ∪ r := by
    simpa [mem_union] using (show P.filter (fun p => p ∈ q ∪ r) = q ∪ r from
      filter_mem_eq_inter.trans (inter_eq_right.mpr (union_subset hq hr)))
  have hh (p : Ideal O) : tariff p (p ∈ q) (p ∈ r) =
      (if p ∈ q then 2 else 1) * (if p ∈ r then 2 else 1) *
      (if p ∈ q ∨ p ∈ r then 2/(p.absNorm:ℝ) else 1) := by
    by_cases hq' : p ∈ q <;> by_cases hr' : p ∈ r <;> simp [tariff,hq',hr']
  simp only [hh,prod_mul_distrib,prod_ite,prod_const_one,mul_one,
    filter_mem_eq_inter,inter_eq_right.mpr hq,inter_eq_right.mpr hr,h,prod_const]

lemma tariff_sum (P : Factors) :
    (∑ q ∈ P.powerset, ∑ r ∈ P.powerset, ∏ p ∈ P, tariff p (p ∈ q) (p ∈ r)) =
      loss P 16 := by
  rw [powerset_pair_products P tariff,loss]
  refine prod_congr rfl fun p _ => ?_
  simp [tariff]
  ring

lemma pair_sum (P : Factors) (k : ℕ) :
    (∑ q ∈ powersetCard k P, ∑ r ∈ powersetCard k P, ∏ p ∈ q ∪ r, 2/(p.absNorm:ℝ)) ≤
      loss P 16 / 4^k := by
  have h : powersetCard k P ⊆ P.powerset :=
    fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
  have hn (q r : Factors) : 0 ≤ ∏ p ∈ P, tariff p (p ∈ q) (p ∈ r) := by
    refine prod_nonneg fun p _ => ?_
    unfold tariff
    split_ifs <;> positivity
  rw [le_div_iff₀ (by positivity),← tariff_sum P,sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => sum_nonneg fun r _ => hn q r))
  refine sum_le_sum fun q hq => ?_
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg h (fun r _ _ => hn q r))
  refine sum_le_sum fun r hr => ?_
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hq
  obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hr
  rw [tariff_eq h₁ h₃,h₂,h₄,← mul_pow, show (2:ℝ)*2 = 4 by norm_num,mul_comm]

lemma sum_layers (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (hd : Fits P k D)
    (h : 16*(idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*(T:ℝ)+1) (x : O) :
    ∑ y ∈ classBox T M x, (layer P k (atom (ofQuad y)))^2 ≤
      2 * boxVolume T M * (loss P 16 / 4^k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (pair_sum P k)
    (by unfold boxVolume; positivity : 0 ≤ 2 * boxVolume T M))
  simp only [layer,sq,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun q hq => ?_
  rw [sum_comm]
  refine sum_le_sum fun r hr => ?_
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hq
  obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp hr
  rw [union_comm]
  exact pair_cost hM hp ho h₃ h₁ (hd r h₃ h₄.le) (hd q h₁ h₂.le) h x

def error (P U : Factors) (k : ℕ) (y : O) : ℝ := sigma P y - sigma U y - approx P U k y

theorem error_square (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (hu : U ⊆ P) (hd : Fits P k D)
    (h : 16*(idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*(T:ℝ)+1) (x : O) :
    ∑ y ∈ classBox T M x, (error P U k (ofQuad y))^2 ≤
      boxVolume T M * (8 * (loss P 2)^2 * loss P 16 / 4^k) := by
  calc
    _ ≤ ∑ y ∈ classBox T M x, (2 * loss P 2 * layer P k (atom (ofQuad y)))^2 := by
      refine sum_le_sum fun y _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (approx_error hp hu k _) 2
    _ = (2 * loss P 2)^2 * ∑ y ∈ classBox T M x, (layer P k (atom (ofQuad y)))^2 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_pow _ _ _
    _ ≤ (2 * loss P 2)^2 * (2 * boxVolume T M * (loss P 16 / 4^k)) :=
      mul_le_mul_of_nonneg_left (sum_layers hM hp ho hd h x) (sq_nonneg _)
    _ = _ := by ring

end Quartic5.Desieve
end
end

section
/-!
Fourth-power estimates on the grid with an error supported in a single
residue class. The box comparison uses an injective lift only on its
small region of interest.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)

open Edge (Grid)
open Rect (shifted)

section Grid

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma shifted_fourth (A : Finset Γ) (F : Γ → ℂ) {β : Γ → ℂ}
    (hβ : ∀ i, ‖β i‖ = 1) :
    ∑ z, ‖shifted A β F z‖^4 ≤ ∑ z, ‖F z‖^4 := by
  calc
    _ ≤ ∑ z, 𝔼 i ∈ A, ‖F (z-i)‖^4 := by
      refine sum_le_sum fun z _ => ?_
      have h := Rect.avg_triangle A (fun i => β i * F (z-i))
      simp only [norm_mul,hβ,one_mul] at h
      have h' := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (Rect.avg_square A (fun i => ‖F (z-i)‖))
      simpa only [shifted,← pow_mul,show 2*2=4 by decide] using
        (pow_le_pow_left₀ (sq_nonneg _) h' 2).trans
          (Rect.avg_square A (fun i => ‖F (z-i)‖^2))
    _ ≤ _ := by
      rw [← expect_sum_comm]
      rcases A.eq_empty_or_nonempty with h|h
      · simp only [h,expect_empty]
        positivity
      exact expect_le h fun i _ => (Equiv.sum_comp (Equiv.subRight i) (fun z => ‖F z‖^4)).le

omit [AddCommGroup Γ] [Fintype Γ] in
lemma holder_fourth (L : Finset Γ) (K F G : Γ → ℂ) :
    ‖∑ z ∈ L, K z * F z * G z‖^4 ≤
      (∑ z ∈ L, ‖G z‖^4) * (∑ z ∈ L, ‖F z‖^4) * (∑ z ∈ L, ‖K z‖^2)^2 := by
  have ht := norm_sum_le L (fun z => K z * F z * G z)
  simp only [norm_mul,mul_assoc] at ht
  have h₁ := (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (sum_mul_sq_le_sq_mul_sq L (fun z => ‖K z‖) (fun z => ‖F z‖ * ‖G z‖))
  have h₂ := sum_mul_sq_le_sq_mul_sq L (fun z => ‖F z‖^2) (fun z => ‖G z‖^2)
  simp only [← pow_mul,show 2*2=4 by decide] at h₂
  have h₃ := pow_le_pow_left₀ (sq_nonneg _) h₁ 2
  simp only [← pow_mul,show 2*2=4 by decide,mul_pow] at h₃
  simp only [mul_assoc]
  exact h₃.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans_eq (by ring))

lemma shifted_holder (A B L : Finset Γ) (K F G : Γ → ℂ) {β γ : Γ → ℂ}
    (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) :
    ‖∑ z ∈ L, K z * shifted A β F z * shifted B γ G z‖^4 ≤
      (∑ z, ‖G z‖^4) * (∑ z, ‖F z‖^4) * (∑ z ∈ L, ‖K z‖^2)^2 := by
  refine (holder_fourth L K _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (sum_le_sum_of_subset_of_nonneg (subset_univ L)
      (by intros; positivity)).trans (shifted_fourth B G hγ)
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ L)
    (by intros; positivity)).trans (shifted_fourth A F hβ)

end Grid

variable {N T : ℕ} {M : Level} {D k : ℕ} {P U : Factors} {x : O}
  {A B : Finset (Grid N)} {F G K J β γ : Grid N → ℂ} {a b : Grid N → Quad}

def OnClass (T : ℕ) (M : Level) (x : O) (F : Grid N → ℂ) :=
  ∀ u, F u ≠ 0 → ∃ y ∈ classBox (2*T) M x, Edge.reduce N y = u

def Represents (T : ℕ) (M : Level) (x : O) (K : Grid N → ℂ) (g : O → ℝ) :=
  ∀ y ∈ classBox (3*T) M x, K (Edge.reduce N y) = ↑(g (ofQuad y))

lemma cell_support (hb : Lift T B b) (hb₀ : ∀ j ∈ B, ofQuad (b j) ∈ modulus M)
    (hg : OnClass T M x G) (γ : Grid N → ℂ) (u : Grid N) (hu : u ∉ cell N M T x) :
    shifted B γ G u = 0 := by
  refine expect_eq_zero fun j hj => mul_eq_zero_of_right _ ?_
  by_contra hne
  obtain ⟨y,hy,h⟩ := hg _ hne
  obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
  refine hu (mem_image.mpr ⟨y+b j,mem_filter.mpr ⟨?_,?_⟩,?_⟩)
  · rw [box_mem] at hy₁ ⊢
    push_cast at hy₁ ⊢
    exact (norm_add_le _ _).trans (by linarith [(hb j hj).2])
  · rw [map_add,add_sub_right_comm]
    exact (modulus M).add_mem hy₂ (hb₀ j hj)
  rw [map_add,h,(hb j hj).1,sub_add_cancel]

lemma class_small {y : Quad} (hy : y ∈ classBox (3*T) M x) : y ∈ box4 ((5:ℝ)*T) := by
  have hh := box_mem.mp (mem_filter.mp hy).1
  push_cast at hh
  exact box_mem.mpr (by linarith [Nat.cast_nonneg (α := ℝ) T])

lemma small_injective (hN : 32*T < N) :
    Set.InjOn (Edge.reduce N) (↑(box4 ((5:ℝ)*T)) : Set Quad) := by
  intro y hy z hz
  have ht := Nat.cast_nonneg (α := ℝ) T
  exact (lift_unique hN (by linarith [box_mem.mp hy]) (by linarith [box_mem.mp hz])).mp

lemma approx_exists (hN : 32*T < N) (hu : U ⊆ P) (k : ℕ) (M : Level) (x : O) :
    ∃ J : Grid N → ℂ, Matches T J (packet P U k) weight ∧
      Represents T M x J (approx P U k) := by
  let L := box4 ((5:ℝ)*T)
  let e (y : L) := Edge.reduce N y.val
  let f (y : L) : ℂ := ↑(approx P U k (ofQuad y.val))
  let J := Function.extend e f (fun _ => 0)
  have he : Function.Injective e := fun y z h =>
    Subtype.ext (small_injective hN y.property z.property h)
  have h (y) (hy : y ∈ L) : J (Edge.reduce N y) = ↑(approx P U k (ofQuad y)) :=
    he.extend_apply f (fun _ => 0) ⟨y,hy⟩
  exact ⟨J,fun y hy => (h y hy).trans (approx_expansion hu k _),fun y hy => h y (class_small hy)⟩

lemma class_error (hN : 32*T < N) (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (hu : U ⊆ P) (hd : Fits P k D)
    (h : 16*(idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*(T:ℝ)+1)
    (hK : Represents T M x K (fun y => sigma P y - sigma U y))
    (hJ : Represents T M x J (approx P U k)) :
    ∑ u ∈ cell N M T x, ‖(K-J) u‖^2 ≤
      share M (3*T) * (8 * (loss P 2)^2 * loss P 16 / 4^k) := by
  have hinj : Set.InjOn (Edge.reduce N) ↑(classBox (3*T) M x) :=
    (small_injective hN).mono (fun _ h => class_small h)
  rw [cell,sum_image hinj]
  have h' : 16*(idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*((3*T:ℕ):ℝ)+1 := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) T]
  refine le_trans (le_of_eq ?_) (error_square hM hp ho hu hd h' x)
  refine sum_congr rfl fun y hy => ?_
  rw [Pi.sub_apply,hK y hy,hJ y hy,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,error]

variable [NeZero N]

lemma error_shifted (hN : 32*T < N) (hM : 0 < M) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (hu : U ⊆ P) (hd : Fits P k D)
    (h : 16*(idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*(T:ℝ)+1)
    (hK : Represents T M x K (fun y => sigma P y - sigma U y))
    (hJ : Represents T M x J (approx P U k))
    (hb : Lift T B b) (hb₀ : ∀ j ∈ B, ofQuad (b j) ∈ modulus M)
    (hg : OnClass T M x G) (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) :
    ‖∑ u, (K-J) u * shifted A β F u * shifted B γ G u‖^4 ≤
      (∑ u, ‖G u‖^4) * (∑ u, ‖F u‖^4) *
        (share M (3*T) * (8 * (loss P 2)^2 * loss P 16 / 4^k))^2 := by
  rw [← sum_subset (subset_univ (cell N M T x))]
  · refine (shifted_holder _ _ _ _ _ _ hβ hγ).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (class_error hN hM hp ho hu hd h hK hJ) 2) (by positivity)
  intro u _ hu'
  rw [cell_support hb hb₀ hg γ u hu',mul_zero]

end Quartic5.Desieve
end
end

section
/-!
All short conductor and box errors are paid using a single room condition.
In particular no claim about the pointwise size of a truncated sieve is
needed.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)


variable {P U : Factors} {T : ℕ} {M : Level} {D k : ℕ} {A E δ : ℝ}

lemma loss_increasing (P : Factors) {C C' : ℝ} (h : 0 ≤ C) (h' : C ≤ C') :
    loss P C ≤ loss P C' :=
  prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => add_le_add_right (div_le_div_of_nonneg_right h' (by positivity)) _)

lemma sum_inv_loss (P : Factors) :
    (∑ p ∈ P, 1/(p.absNorm:ℝ)) ≤ loss P 1 := by
  induction P using Finset.induction_on with
  | empty => simp [loss]
  | @insert p P hp ih =>
    have h : loss (insert p P) 1 = (1+1/(p.absNorm:ℝ))*loss P 1 := by
      rw [loss,prod_insert hp,loss]
    rw [sum_insert hp,h]
    have hb := mul_le_mul_of_nonneg_left (loss_ge P (by norm_num : (0:ℝ)≤1))
      (show 0 ≤ 1/(p.absNorm:ℝ) by positivity)
    linarith only [ih,hb]

structure Room (T : ℕ) (M : Level) (D k : ℕ) (P U : Factors) (A E : ℝ) : Prop where
  level : 0 < M
  cap : 1 ≤ D
  nested : U ⊆ P
  primes : ∀ p ∈ P, Prime p
  away : ∀ p ∈ P, ¬p ∣ modulus M
  costs : loss P 4096 ≤ E
  lower : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ)
  big : 0 ≤ A
  fit : Fits P k D
  edge : 16 * (idx M:ℝ)^2 * (D:ℝ)^8 * exp A ≤ 2*(T:ℝ)+1

namespace Room
variable (w : Room T M D k P U A E)
include w

lemma one : 1 ≤ E := (loss_ge P (by norm_num)).trans w.costs
lemma epos : 0 < E := zero_lt_one.trans_le w.one
lemma loss₂ : loss P 2 ≤ E := (loss_increasing P (by norm_num) (by norm_num)).trans w.costs
lemma loss₁₆ : loss P 16 ≤ E := (loss_increasing P (by norm_num) (by norm_num)).trans w.costs

lemma prime_discount :
    (∑ p ∈ P \ U, 1/(p.absNorm:ℝ)^2) ≤ E * exp (-A) := by
  have h := (sum_inv_loss (P \ U)).trans ((loss_mono (sdiff_subset (s := P) (t := U))
    (by norm_num)).trans ((loss_increasing P (by norm_num) (by norm_num)).trans w.costs))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h₁ := w.lower p hp
  rw [sq,← one_div_mul_one_div,exp_neg,← one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (exp_pos _) h₁) (by positivity)

lemma edge₄ : 16 * (idx M:ℝ)^2 * (D:ℝ)^4 ≤ 2*(T:ℝ)+1 := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast w.cap
  have h := (le_mul_of_one_le_right (by positivity : 0 ≤ 16 * (idx M:ℝ)^2 * (D:ℝ)^8)
    (Real.one_le_exp_iff.mpr w.big)).trans w.edge
  exact le_trans (by gcongr; norm_num) h

lemma edge₀ : 16 * (idx M:ℝ)^2 ≤ 2*((3*T:ℕ):ℝ)+1 := by
  have hd : (1:ℝ) ≤ D := by exact_mod_cast w.cap
  have h := le_mul_of_one_le_right (by positivity : 0 ≤ 16 * (idx M:ℝ)^2)
    (one_le_pow₀ hd (n := 4))
  push_cast
  linarith only [h,w.edge₄,Nat.cast_nonneg (α:=ℝ) T]

lemma cell_card (N : ℕ) (x : O) : ((cell N M T x).card:ℝ) ≤ 2 * share M (3*T) := by
  have hp : ∀ p ∈ (∅ : Factors), Prime p := by simp
  have h : 16 * (idx M:ℝ)^2 * (period ∅:ℝ)^2 ≤ 2*((3*T:ℕ):ℝ)+1 := by
    simpa [period] using w.edge₀
  have hs := crt_cost w.level hp (by simp) (3*T) x
  have hb := edge_error w.level hp h
  simp only [prod_empty,sum_const,nsmul_eq_mul,mul_one] at hs hb
  apply (Nat.cast_le.mpr card_image_le).trans
  change ((classBox (3*T) M x).card:ℝ) ≤ 2 * boxVolume (3*T) M
  linarith only [hs,hb]

lemma boundary :
    16 * (6*(T:ℝ)+1)^3 * idx M * (D:ℝ)^4 *
      (∑ q ∈ packet P U k, ‖weight q‖ * period q)^4 ≤
      share M (3*T) * (E^4 * exp (-A)) := by
  have hM := w.level
  have hidx := idx_pos hM
  have hmass := (weight_mass w.primes U w.fit).trans
    (mul_le_mul_of_nonneg_left w.loss₂ (Nat.cast_nonneg _))
  have he := w.epos
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmass 4)
    (by positivity)) ?_
  rw [share,Supply.volume,exp_neg]
  push_cast
  rw [show 2*(3*(T:ℝ))+1 = 6*T+1 by ring]
  field_simp
  linarith only [w.edge,Nat.cast_nonneg (α:=ℝ) T]

lemma local_price (hδ : 0 ≤ δ) :
    productCost P 2 * localCost 2 *
      ((∑ p ∈ P \ U, 1/(p.absNorm:ℝ)^2) + 6*δ) ≤
      24576 * E^4 * (exp (-A)+δ) := by
  have hh : localCost 2 = 4096 := by norm_num [localCost]
  rw [productCost,hh]
  change loss P 4096 * 4096 * _ ≤ _
  have he := w.epos
  calc
    _ ≤ E * 4096 * (E*exp (-A) + 6*δ) := by
      have hp := loss_nonneg P (by norm_num : (0:ℝ) ≤ 4096)
      gcongr
      · exact w.costs
      exact w.prime_discount
    _ ≤ E * 4096 * (6*E*(exp (-A)+δ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right w.one hδ,mul_pos he (exp_pos (-A))]
    _ = 24576 * E^2 * (exp (-A)+δ) := by ring
    _ ≤ _ := by
      have h := w.one
      gcongr
      norm_num

lemma price (hδ : 0 ≤ δ) :
    shortPrice T M D P (P \ U) (packet P U k) weight 2 1 δ ≤
      share M (3*T) * (24577 * E^4 * (exp (-A)+δ)) := by
  have he := w.epos
  have hshare := share_pos w.level (3*T)
  have hs : (6*(T:ℝ)+1)^4 / (idx M:ℝ) = share M (3*T) := by
    rw [share,Supply.volume]
    push_cast
    ring
  rw [shortPrice,hs,one_pow,one_mul]
  linarith only [w.boundary,mul_le_mul_of_nonneg_left (w.local_price hδ) hshare.le,
    show 0 ≤ share M (3*T) * E^4 * δ by positivity]

end Room

end Quartic5.Desieve
end
end

section
/-!
Normalization by a single class volume. This is used on each side of an
arbitrary finite superposition of translated functions.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)


variable {T : ℕ} {M : Level} {D k : ℕ} {P U : Factors} {A E δ : ℝ}

lemma volume_three (M : Level) (T : ℕ) : share M (3*T) ≤ 81 * share M T := by
  rw [share,share,Supply.volume,Supply.volume,← mul_div_assoc]
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (81:ℝ)=3^4 by norm_num,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

lemma quarter_fourth {x : ℝ} (h : 0 ≤ x) : (x^(1/4:ℝ))^4 = x := by
  rw [← Real.rpow_mul_natCast h]
  norm_num

lemma exp_fourth (A : ℝ) : exp (-A/4)^4 = exp (-A) := by
  rw [← Real.exp_nat_mul]
  push_cast
  congr 1
  ring

lemma fourth_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^4+y^4 ≤ (x+y)^4 := by
  simpa only [Real.rpow_natCast] using Real.add_rpow_le_rpow_add hx hy
    (by norm_num : (1:ℝ) ≤ ((4:ℕ):ℝ))

lemma shrink (k : ℕ) : 1/(4:ℝ)^k ≤ exp (-(k:ℝ)) := by
  rw [exp_neg,← one_div,show (k:ℝ) = k * (1:ℝ) by ring,Real.exp_nat_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
    (exp_pos _).le (by linarith [Real.exp_one_lt_three]) _)

namespace Room
variable (w : Room T M D k P U A E)
include w

lemma four_main (hδ : 0 ≤ δ) (N : ℕ) (x : O) :
    (cell N M T x).card * shortPrice T M D P (P \ U) (packet P U k) weight 2 1 δ ≤
      (share M T)^2 * (200 * E^2 * (δ^(1/4:ℝ) + exp (-A/4)))^4 := by
  have hv := share_pos w.level T
  have hv' := share_pos w.level (3*T)
  have he := w.epos
  have hh := w.one
  have hh' : exp (-A)+δ ≤ (δ^(1/4:ℝ) + exp (-A/4))^4 := by
    have h := fourth_add (show 0 ≤ δ^(1/4:ℝ) by positivity) (exp_pos (-A/4)).le
    rw [quarter_fourth hδ,exp_fourth] at h
    rwa [add_comm]
  calc
    _ ≤ (cell N M T x).card * (share M (3*T) * (24577 * E^4 * (exp (-A)+δ))) :=
      mul_le_mul_of_nonneg_left (w.price hδ) (by positivity)
    _ ≤ 2*share M (3*T) * (share M (3*T) * (24577 * E^4 * (exp (-A)+δ))) :=
      mul_le_mul_of_nonneg_right (w.cell_card N x) (by positivity)
    _ = (share M (3*T))^2 * (49154 * E^4 * (exp (-A)+δ)) := by ring
    _ ≤ (81*share M T)^2 * (49154 * (E^2)^4 * (δ^(1/4:ℝ) + exp (-A/4))^4) := by
      have hl : E ≤ E^2 := le_self_pow₀ hh (by decide)
      gcongr
      exact volume_three M T
    _ ≤ _ := by
      rw [mul_pow (200 * E^2),mul_pow (200:ℝ)]
      linarith only [show 0 ≤ share M T ^ 2 * E^8 * (δ^(1/4:ℝ) + exp (-A/4))^4 by positivity]

lemma four_error :
    (share M (3*T) * (8 * (loss P 2)^2 * loss P 16 / 4^k))^2 ≤
      (share M T)^2 * (200 * E^2 * exp (-(k:ℝ)/4))^4 := by
  have hv := share_pos w.level T
  have hv' := share_pos w.level (3*T)
  have he := w.epos
  have hh := w.one
  have h₁ := loss_nonneg P (by norm_num : (0:ℝ) ≤ 2)
  have h₂ := loss_nonneg P (by norm_num : (0:ℝ) ≤ 16)
  have hn : (1/(4:ℝ)^k)^2 ≤ exp (-(k:ℝ)) := by
    refine (pow_le_pow_left₀ (by positivity) (shrink k) 2).trans ?_
    rw [sq]
    exact mul_le_of_le_one_right (exp_pos _).le (Real.exp_le_one_iff.mpr (by simp))
  calc
    _ ≤ (81 * share M T * (8*E^2*E / 4^k))^2 := by
      gcongr
      · exact volume_three M T
      · exact w.loss₂
      exact w.loss₁₆
    _ = share M T ^ 2 * ((81*8)^2 * E^6 * (1/4^k)^2) := by ring
    _ ≤ share M T ^ 2 * (200^4 * E^8 * exp (-(k:ℝ))) := by
      gcongr <;> norm_num
    _ = _ := by
      rw [mul_pow (200 * E^2),exp_fourth]
      ring

end Room

section Normal

variable {Γ : Type*} [Fintype Γ] {V d : ℝ}

def fourth (V : ℝ) (F : Γ → ℂ) := ((∑ u, ‖F u‖^4)/V)^(1/4:ℝ)

lemma fourth_nonneg (hV : 0 < V) (F : Γ → ℂ) : 0 ≤ fourth V F := by
  unfold fourth
  positivity

lemma fourth_pow (hV : 0 < V) (F : Γ → ℂ) :
    (fourth V F)^4 = (∑ u, ‖F u‖^4)/V := quarter_fourth (by positivity)

lemma normalize (hV : 0 < V) (hd : 0 ≤ d) (F G : Γ → ℂ) {z : ℂ}
    (h : ‖z‖^4 ≤ (∑ u, ‖G u‖^4)*(∑ u, ‖F u‖^4)*(V^2*d^4)) :
    ‖z‖ ≤ V*d*fourth V F*fourth V G := by
  have hf := fourth_nonneg hV F
  have hg := fourth_nonneg hV G
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp ?_
  apply h.trans_eq
  rw [mul_pow,mul_pow,mul_pow,fourth_pow hV,fourth_pow hV]
  field_simp

end Normal
end Quartic5.Desieve
end
end

section
/-! Combining the short polynomial and its error in physical space. -/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)

open Edge (Grid)
open Rect (shifted)

variable {N T : ℕ} {M : Level} {D k : ℕ} {P U : Factors} {x : O} {A E δ : ℝ}
  {s t : Finset (Grid N)} {F G K J β γ : Grid N → ℂ} {b : Grid N → Quad}
  [NeZero N]

theorem Room.wave (w : Room T M D k P U A E) (hδ : 0 ≤ δ)
    (hN : 32*T < N) (hK : Represents T M x K (fun y => sigma P y - sigma U y))
    (hb : Lift T t b) (hb₀ : ∀ j ∈ t, ofQuad (b j) ∈ modulus M)
    (hg : OnClass T M x G) (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1)
    (hshort : ∀ J : Grid N → ℂ, Matches T J (packet P U k) weight →
      ‖∑ u, J u * shifted s β F u * shifted t γ G u‖^4 ≤
        (∑ u, ‖G u‖^4) * (∑ u, ‖F u‖^4) * ((cell N M T x).card *
          shortPrice T M D P (P \ U) (packet P U k) weight 2 1 δ)) :
    ‖∑ u, K u * shifted s β F u * shifted t γ G u‖ ≤
      share M T * (200 * E^2 * (δ^(1/4:ℝ) + exp (-A/4) + exp (-(k:ℝ)/4))) *
        fourth (share M T) F * fourth (share M T) G := by
  obtain ⟨J,hm,hJ⟩ := approx_exists hN w.nested k M x
  have hv := share_pos w.level T
  have hn : 0 ≤ (∑ u, ‖G u‖^4) * (∑ u, ‖F u‖^4) := by positivity
  have h₁ := normalize hv (by positivity) F G <| (hshort J hm).trans
    (mul_le_mul_of_nonneg_left (w.four_main hδ N x) hn)
  have h₂ := normalize hv (by positivity) F G <|
    (error_shifted (A := s) hN w.level w.primes w.away w.nested w.fit w.edge₄
      hK hJ hb hb₀ hg hβ hγ).trans (mul_le_mul_of_nonneg_left w.four_error hn)
  let Z (K : Grid N → ℂ) := ∑ u, K u * shifted s β F u * shifted t γ G u
  have he : Z K = Z J + Z (K-J) := by
    unfold Z
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by simp only [Pi.sub_apply]; ring
  change ‖Z K‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Quartic5.Desieve
end
end

section
/-!
The cutoff is uniform for all log-norm scales up to the power 0.65
of the large box logarithm. Only the congruence level enters the lower
threshold on the size of the box.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)

open Fejer (logSize logSize_pos logSize_lim)

variable {T : ℕ} {M : Level} {P U : Factors} {A δ : ℝ}

def depth (A : ℝ) := ⌈A^(0.3:ℝ)⌉₊

def width (A : ℝ) := ⌊exp (depth A * (2*A))⌋₊

def Regular (A : ℝ) : Prop :=
  200 ≤ A ∧ ∀ P : Factors, (∀ p ∈ P, Prime p) →
    (∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A)) → loss P 4096 ≤ A^(16384:ℝ)

def Spacious (T : ℕ) (M : Level) : Prop :=
  ∀ A : ℝ, 1 ≤ A → A ≤ (logSize T)^(0.65:ℝ) →
    16*(idx M:ℝ)^2 * exp (100*A^(1.3:ℝ)) ≤ 2*(T:ℝ)+1

def price (A δ : ℝ) :=
  A^(32769:ℝ) * (δ^(1/4:ℝ) + exp (-A/4) + exp (-(A^(0.3:ℝ))/4))

theorem regular_late : ∀ᶠ A : ℝ in atTop, Regular A := by
  have ht : Tendsto (fun A : ℝ => 2*A) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (200:ℝ),ht.eventually
    (singular_log_bound (by norm_num : (0:ℝ) ≤ 4096))] with A ha he
  have hp : 0 < A := by linarith
  refine ⟨ha,fun P hP hq => (he P hP hq).trans ?_⟩
  calc
    (2*A)^(2*(4096:ℝ)) ≤ (A^2)^(2*(4096:ℝ)) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) (by norm_num)
    _ = A^(16384:ℝ) := by rw [← Real.rpow_natCast_mul hp.le]; norm_num

theorem spacious_late (M : Level) : ∀ᶠ T : ℕ in atTop, Spacious T M := by
  have ht : Tendsto (fun T => (logSize T)^(0.155:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.155)).comp logSize_lim
  have hv : Tendsto (fun T => logSize T/8) atTop atTop :=
    logSize_lim.atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ), ht.eventually (eventually_ge_atTop (800:ℝ)),
    hv.eventually (eventually_ge_atTop (16*(idx M:ℝ)^2))] with T hT ht' hv' A hA hA'
  have hl := logSize_pos hT
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have ha : 0 < A := zero_lt_one.trans_le hA
  have h₁ : 100*A^(1.3:ℝ) ≤ logSize T/8 := by
    calc
      _ ≤ 100*((logSize T)^(0.65:ℝ))^(1.3:ℝ) := by gcongr
      _ ≤ (logSize T)^(0.155:ℝ) / 8 * ((logSize T)^(0.65:ℝ))^(1.3:ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = logSize T / 8 := by
        rw [div_mul_eq_mul_div,← Real.rpow_mul hl.le,← Real.rpow_add hl]
        norm_num
  have h₂ : 16 * (idx M:ℝ)^2 ≤ exp (logSize T/8) :=
    by linarith only [hv',Real.add_one_le_exp (logSize T/8)]
  refine (mul_le_mul h₂ (exp_le_exp.mpr h₁) (exp_pos _).le (exp_pos _).le).trans ?_
  rw [← Real.exp_add, logSize, show 4*log (T:ℝ)/8 + 4*log (T:ℝ)/8 = log (T:ℝ) by ring,
    exp_log hT']
  linarith

lemma width_cap (hA : 0 ≤ A) : 1 ≤ width A := by
  apply Nat.le_floor
  rw [Nat.cast_one, Real.one_le_exp_iff]
  positivity

lemma width_fit (hA : 0 ≤ A) (hp : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A)) :
    Fits P (depth A) (width A) := by
  intro q hq hq'
  apply Nat.le_floor
  rw [period,Nat.cast_prod,Real.exp_nat_mul]
  have h : (∏ p ∈ q, (p.absNorm:ℝ)) ≤ ∏ _p ∈ q, exp (2*A) :=
    prod_le_prod₀ (by intros; positivity) (fun p h => hp p (hq h))
  refine h.trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ (Real.one_le_exp_iff.mpr (by positivity)) hq'

lemma width_edge (hA : 1 ≤ A) : (width A:ℝ)^8 * exp A ≤ exp (100*A^(1.3:ℝ)) := by
  have ha := zero_lt_one.trans_le hA
  have hh : 1 ≤ A^(0.3:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hd : (depth A:ℝ) ≤ 2*A^(0.3:ℝ) := by
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ A^(0.3:ℝ))).le.trans (by linarith)
  have hw : (width A:ℝ) ≤ exp (depth A * (2*A)) := Nat.floor_le (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 8)
    (exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,exp_le_exp,
    show (1.3:ℝ) = 0.3+1 by norm_num,Real.rpow_add ha,Real.rpow_one]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hd ha.le,mul_le_mul_of_nonneg_right hh ha.le,ha]

lemma room (hm : 0 < M) (hs : Spacious T M) (ha : Regular A)
    (hl : A ≤ (logSize T)^(0.65:ℝ)) (hu : U ⊆ P) (hp : ∀ p ∈ P, Prime p)
    (ho : ∀ p ∈ P, ¬p ∣ modulus M) (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hU : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ)) :
    Room T M (width A) (depth A) P U A (A^(16384:ℝ)) := by
  have hA : 1 ≤ A := by linarith only [ha.1]
  have hA' := zero_le_one.trans hA
  refine ⟨hm,width_cap hA',hu,hp,ho,ha.2 P hp hP,hU,hA',width_fit hA' hP,?_⟩
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (width_edge hA) (by positivity)).trans (hs A hA hl)

lemma price_le (ha : Regular A) (hδ : 0 ≤ δ) :
    200 * (A^(16384:ℝ))^2 * (δ^(1/4:ℝ) + exp (-A/4) + exp (-(depth A:ℝ)/4)) ≤
      price A δ := by
  have hA : 0 < A := by linarith only [ha.1]
  have he : 200 * (A^(16384:ℝ))^2 ≤ A^(32769:ℝ) := by
    refine (mul_le_mul_of_nonneg_right ha.1 (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_mul_natCast hA.le]
    rw [show (32769:ℝ) = 1 + 16384 * ((2:ℕ):ℝ) by norm_num,Real.rpow_add hA,Real.rpow_one]
  unfold price
  apply mul_le_mul he _ (by positivity) (by positivity)
  have hd : A^(0.3:ℝ) ≤ (depth A:ℝ) := Nat.le_ceil _
  gcongr

end Quartic5.Desieve
end
end

section
/-!
Uniform removal of a fresh band of prime ideals. The bias hypothesis can
come either from the single-residue distribution of a pool or from bounds
on the norm of each nonzero difference. Only the second translated function
needs a support condition.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)

open Edge (Grid)
open Rect (shifted)
open Fejer (logSize)

variable {N T : ℕ} {M : Level} {P U : Factors} {x : O} {A δ : ℝ}
  {s t : Finset (Grid N)} {F G K β γ : Grid N → ℂ} {a b : Grid N → Quad}
  [NeZero N]

theorem remove_band (hm : 0 < M) (hT : 0 < T) (hN : 32*T < N)
    (hs : Spacious T M) (hr : Regular A) (hl : A ≤ (logSize T)^(0.65:ℝ))
    (hu : U ⊆ P) (hp : ∀ p ∈ P, Prime p) (ho : ∀ p ∈ P, ¬p ∣ modulus M)
    (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hU : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ))
    (hK : Represents T M x K (fun y => sigma P y - sigma U y))
    (ha : Lift T s a) (hb : Lift T t b)
    (ha₀ : ∀ i ∈ s, ofQuad (a i) ∈ modulus M) (hb₀ : ∀ j ∈ t, ofQuad (b j) ∈ modulus M)
    (hδ : 0 ≤ δ) (h₁ : Bias (P \ U) T s a δ) (h₂ : Bias (P \ U) T t b δ)
    (hg : OnClass T M x G) (hβ : ∀ i, ‖β i‖ = 1) (hγ : ∀ i, ‖γ i‖ = 1) :
    ‖∑ u, K u * shifted s β F u * shifted t γ G u‖ ≤
      share M T * price A δ * fourth (share M T) F * fourth (share M T) G := by
  have w := room hm hs hr hl hu hp ho hP hU
  have hv := share_pos hm T
  refine le_trans (w.wave hδ hN hK hb hb₀ hg hβ hγ (fun J hJ =>
    short_shifted x hm hT hN ha hb hJ (approx_short hp ho w.fit) hδ h₁ h₂ hβ hγ ha₀ hg)) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (price_le hr hδ) hv.le) (fourth_nonneg hv F))
    (fourth_nonneg hv G)

end Quartic5.Desieve
end
end

end

section

section
/-!
Two choices of the short approximation. Parameters K, ζ and u are fixed
before the small primes and the residue level. The constants c and C in
errors which decay with the large box may depend on this level.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)


def degree (A : ℝ) := ⌈A^(0.011:ℝ)⌉₊

def work (K A : ℝ) := K * (1+(degree A:ℝ)^7)

def height (A : ℝ) := A^(0.22:ℝ)

def near (A L : ℝ) := A^(0.2:ℝ) ≤ log L

def nearBias (A L K ζ C : ℝ) :=
  A^(16384:ℝ) * (K * exp (-ζ*A/2) + C/L)

def farBias (A L u C : ℝ) :=
  A^(16384:ℝ) * C * (exp (-u*height A) + L*exp (-A))

def smooth (A L K c : ℝ) :=
  K * A^(32769:ℝ) * ((1/2:ℝ)^degree A + exp (-c*L^(0.35:ℝ)) + exp (-c*L))

def nearCost (A L K ζ c C : ℝ) :=
  smooth A L K c + K * price A (nearBias A L K ζ C) * (exp (work K A))^2

def farCost (A L K u c C κ : ℝ) :=
  smooth A L K c + K * A^(32769:ℝ) * exp (-c*height A) +
    C * L^2 * price A (farBias A L u C) * (exp (work K A + 2*κ*height A))^2

def cost (A L K ζ u c C κ : ℝ) :=
  if near A L then nearCost A L K ζ c C else farCost A L K u c C κ

variable {A L K ζ u c C κ : ℝ}

lemma nearBias_nonneg (ha : 0 ≤ A) (hl : 0 ≤ L) (hk : 0 ≤ K) (hc : 0 ≤ C) :
    0 ≤ nearBias A L K ζ C := by
  unfold nearBias
  positivity

lemma farBias_nonneg (ha : 0 ≤ A) (hl : 0 ≤ L) (hc : 0 ≤ C) :
    0 ≤ farBias A L u C := by
  unfold farBias
  positivity

lemma price_nonneg {δ : ℝ} (ha : 0 ≤ A) (hd : 0 ≤ δ) : 0 ≤ price A δ := by
  unfold price
  positivity

lemma work_limit (hk : 0 ≤ K) {a : ℝ} (ha : 0.077 < a) (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, work K A ≤ c * A^a := by
  filter_upwards [eventually_ge_atTop (1:ℝ), cost_power ha (129*K/c)]
    with A hA h
  have hA' := zero_lt_one.trans_le hA
  have hd := one_le_rpow hA (by norm_num : (0:ℝ) ≤ 0.011)
  have h' : (degree A:ℝ) ≤ 2 * A^(0.011:ℝ) := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ A^(0.011:ℝ))).le.trans ?_
    linarith
  have ht : (degree A:ℝ)^7 ≤ 128 * A^(0.077:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) h' 7).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hA'.le]
    norm_num
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at h
  unfold work
  have hp := one_le_rpow hA (by norm_num : (0:ℝ) ≤ 0.077)
  linarith only [h,mul_le_mul_of_nonneg_left ht hk,mul_le_mul_of_nonneg_left hp hk]

lemma power_limit {a b : ℝ} (h : a < b) (hc : 0 < c) (K : ℝ) :
    ∀ᶠ A : ℝ in atTop, K * A^a ≤ c * A^b := by
  filter_upwards [cost_power h (K/c)] with A hA
  rw [div_mul_eq_mul_div,div_le_iff₀ hc] at hA
  rwa [mul_comm c]

lemma log_limit {a : ℝ} (ha : 0 < a) (hc : 0 < c) (K C : ℝ) :
    ∀ᶠ A : ℝ in atTop, C + K * log A ≤ c * A^a := by
  filter_upwards [log_cost ha (half_pos hc) K,
    power_limit ha (half_pos hc) C] with A h₁ h₂
  rw [Real.rpow_zero,mul_one] at h₂
  linarith only [h₁,h₂]

lemma poly_limit {a : ℝ} (ha : 0 < a) (hc : 0 < c) (e : ℝ) (hk : 0 < K) :
    ∀ᶠ A : ℝ in atTop, K * A^e ≤ exp (c * A^a) := by
  filter_upwards [log_limit ha hc e (log K),eventually_gt_atTop (0:ℝ)] with A h hA
  rw [← log_le_iff_le_exp (by positivity),Real.log_mul hk.ne' (by positivity),
    Real.log_rpow hA]
  exact h

lemma pay {a : ℝ} (ha : 0 < a) (hc : 0 < c) (e : ℝ) (hk : 0 < K) :
    ∀ᶠ A : ℝ in atTop, K * A^e * exp (-c*A^a) ≤ 1/(10*A^2) := by
  filter_upwards [poly_limit ha hc (e+2) (mul_pos (by norm_num : (0:ℝ)<10) hk),
    eventually_gt_atTop (0:ℝ)] with A h hA
  rw [Real.rpow_add hA,Real.rpow_two] at h
  rw [neg_mul,exp_neg]
  field_simp
  linarith only [h]

end Quartic5.Desieve
end
end

section
/-! Common approximation errors and the small-scale range. -/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)


variable {A L K ζ u c C κ δ b : ℝ}

lemma price_discount (ha : 1 ≤ A) (hd : 0 ≤ δ) (he : δ ≤ exp (-b))
    (hb : b ≤ A^(0.3:ℝ)) :
    price A δ ≤ 3 * A^(32769:ℝ) * exp (-b/4) := by
  have ha' := zero_lt_one.trans_le ha
  have h₁ : δ^(1/4:ℝ) ≤ exp (-b/4) := by
    refine (pow_le_pow_iff_left₀ (by positivity) (exp_pos _).le
      (by decide : 4 ≠ 0)).mp ?_
    rwa [quarter_fourth hd,exp_fourth]
  have h₂ : exp (-A/4) ≤ exp (-b/4) := by
    have h : A^(0.3:ℝ) ≤ A := (rpow_le_rpow_of_exponent_le ha
      (show (0.3:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
    exact exp_le_exp.mpr (by linarith)
  have h₃ : exp (-(A^(0.3:ℝ))/4) ≤ exp (-b/4) := exp_le_exp.mpr (by linarith)
  rw [price,mul_right_comm (3:ℝ),mul_comm _ (A^(32769:ℝ))]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃]) (by positivity)

lemma smooth_first (hK : 1 ≤ K) :
    ∀ᶠ A : ℝ in atTop, K * A^(32769:ℝ) * (1/2:ℝ)^degree A ≤ 1/(10*A^2) := by
  have h := log_pos (show (1:ℝ) < 2 by norm_num)
  filter_upwards [pay (by norm_num : (0:ℝ) < 0.011) h 32769
    (zero_lt_one.trans_le hK),eventually_ge_atTop (1:ℝ)] with A he ha
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  have hh : (1/2:ℝ) = exp (-(log 2)) := by
    rw [exp_neg,exp_log (by norm_num),one_div]
  rw [hh,← Real.exp_nat_mul,exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonpos_left (Nat.le_ceil _) (neg_nonpos.mpr h.le)

lemma smooth_tail (hK : 1 ≤ K) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ L^(0.65:ℝ) →
      K * A^(32769:ℝ) * exp (-c*L^(0.35:ℝ)) ≤ 1/(10*A^2) ∧
      K * A^(32769:ℝ) * exp (-c*L) ≤ 1/(10*A^2) := by
  filter_upwards [pay (by norm_num : (0:ℝ) < 0.35) hc 32769 (zero_lt_one.trans_le hK),
    eventually_ge_atTop (1:ℝ)] with L h hL A hA hA'
  have hal := hA'.trans ((rpow_le_rpow_of_exponent_le hL
    (show (0.65:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _))
  have hl : L^(0.35:ℝ) ≤ L := (rpow_le_rpow_of_exponent_le hL
    (show (0.35:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have hh : K * A^(32769:ℝ) * exp (-c*L^(0.35:ℝ)) ≤ 1/(10*A^2) := by
    refine le_trans ?_ (h.trans ?_) <;> gcongr
  exact ⟨hh,(mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hl (by linarith))) (by positivity)).trans hh⟩

lemma near_bias_late (hK : 1 ≤ K) (hζ : 0 < ζ) :
    ∀ᶠ A : ℝ in atTop, ∀ L C : ℝ, near A L → 0 < L → C ≤ exp (log L/2) →
      nearBias A L K ζ C ≤ exp (-(A^(0.15:ℝ))) := by
  have hk := zero_lt_one.trans_le hK
  filter_upwards [eventually_ge_atTop (1:ℝ),
    poly_limit (by norm_num : (0:ℝ)<0.15) zero_lt_one 16384 (show 0 < 2*K by positivity),
    power_limit (show (0.15:ℝ)<1 by norm_num) hζ 4,
    cost_power (show (0.15:ℝ)<0.2 by norm_num) 4] with A ha hp he ht L C hn hl hc
  unfold near at hn
  rw [Real.rpow_one] at he
  have h₁ : exp (-ζ*A/2) ≤ exp (-2*A^(0.15:ℝ)) := exp_le_exp.mpr (by linarith only [he])
  have h₂ : C/L ≤ exp (-2*A^(0.15:ℝ)) := by
    rw [div_le_iff₀ hl]
    refine hc.trans ?_
    conv_rhs => rhs; rw [← exp_log hl]
    rw [← Real.exp_add,exp_le_exp]
    linarith only [ht,hn]
  have h₃ := le_mul_of_one_le_left (exp_pos (-2*A^(0.15:ℝ))).le hK
  unfold nearBias
  calc
    _ ≤ A^(16384:ℝ) * (K * exp (-2*A^(0.15:ℝ)) + K * exp (-2*A^(0.15:ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hk.le)
        (h₂.trans h₃)) (by positivity)
    _ = 2*K*A^(16384:ℝ) * exp (-2*A^(0.15:ℝ)) := by ring
    _ ≤ exp (1*A^(0.15:ℝ)) * exp (-2*A^(0.15:ℝ)) := mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma near_late (hK : 1 ≤ K) (hζ : 0 < ζ) :
    ∀ᶠ A : ℝ in atTop, ∀ L C : ℝ, near A L → 0 < L → 1 ≤ C → C ≤ exp (log L/2) →
      K * price A (nearBias A L K ζ C) * (exp (work K A))^2 ≤ 1/(10*A^2) := by
  have hk := zero_lt_one.trans_le hK
  filter_upwards [near_bias_late hK hζ, eventually_ge_atTop (1:ℝ),
    pay (by norm_num : (0:ℝ) < 0.15) (by norm_num : (0:ℝ)<1/8) 32769
      (show 0 < 3*K by positivity),
    work_limit hk.le (by norm_num : (0.077:ℝ) < 0.15) (by norm_num : (0:ℝ)<1/16)]
    with A hd ha hp hw L C hn hl hc hC
  have h := price_discount ha
    (nearBias_nonneg (zero_le_one.trans ha) hl.le hk.le (zero_le_one.trans hc))
    (hd L C hn hl hC) (rpow_le_rpow_of_exponent_le ha (by norm_num))
  refine le_trans ?_ hp
  calc
    _ ≤ K * (3*A^(32769:ℝ)*exp (-(A^(0.15:ℝ))/4)) * (exp (work K A))^2 := by
      gcongr
    _ = 3*K*A^(32769:ℝ)*exp (-(A^(0.15:ℝ))/4+2*work K A) := by
      rw [Real.exp_add,two_mul,Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hw])) (by positivity)

end Quartic5.Desieve
end
end

section
/-!
At scales with few exact repetitions the short observation may be retained.
A threshold here may depend on the modulus since the scales in this range
tend to infinity with the physical box.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)


variable {A L K ζ u c C κ : ℝ}

lemma far_bias_late (hu : 0 < u) (hu' : u ≤ 1) (hc : 1 ≤ C) :
    ∀ᶠ A : ℝ in atTop, ∀ L : ℝ, ¬near A L → 0 < L →
      farBias A L u C ≤ exp (-(u/2 * height A)) := by
  have hC := zero_lt_one.trans_le hc
  filter_upwards [eventually_ge_atTop (1:ℝ),
    poly_limit (by norm_num : (0:ℝ)<0.22) (half_pos hu) 16384 (show 0 < 2*C by positivity),
    cost_power (show (0.22:ℝ)<1 by norm_num) 2] with A ha hp he L hn hl
  have hn' := (lt_of_not_ge hn).le
  have ht : log L ≤ height A := hn'.trans (rpow_le_rpow_of_exponent_le ha
    (show (0.2:ℝ) ≤ 0.22 by norm_num))
  rw [Real.rpow_one] at he
  have hu₁ : u * height A ≤ height A :=
    mul_le_of_le_one_left (by unfold height; positivity) hu'
  have h₁ : L*exp (-A) ≤ exp (-u*height A) := by
    conv_lhs => lhs; rw [← exp_log hl]
    rw [← Real.exp_add,exp_le_exp]
    change 2 * height A ≤ A at he
    linarith only [ht,hu₁,he]
  unfold farBias
  calc
    _ ≤ A^(16384:ℝ) * C * (exp (-u*height A) + exp (-u*height A)) := by gcongr
    _ = 2*C*A^(16384:ℝ)*exp (-u*height A) := by ring
    _ ≤ exp (u/2 * height A) * exp (-u*height A) :=
      mul_le_mul_of_nonneg_right hp (exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma far_late (hk : 1 ≤ K) (hu : 0 < u) (hu' : u ≤ 1) (hc : 1 ≤ C)
    (hκ : κ ≤ u/100) :
    ∀ᶠ A : ℝ in atTop, ∀ L : ℝ, ¬near A L → 0 < L →
      C * L^2 * price A (farBias A L u C) * (exp (work K A + 2*κ*height A))^2 ≤
        1/(10*A^2) := by
  have hC := zero_lt_one.trans_le hc
  have hu₀ : 0 < u/100 := by positivity
  filter_upwards [eventually_ge_atTop (1:ℝ), far_bias_late hu hu' hc,
    work_limit (zero_le_one.trans hk) (by norm_num : (0.077:ℝ)<0.22) hu₀,
    power_limit (by norm_num : (0.2:ℝ)<0.22) hu₀ 1,
    pay (by norm_num : (0:ℝ)<0.22) (by positivity : 0 < u/25) 32769
      (show 0 < 3*C by positivity)] with A ha hb hw hh hp L hn hl
  have hA' : 0 < height A := by unfold height; positivity
  have hdiscount : u/2 * height A ≤ A^(0.3:ℝ) :=
    (mul_le_of_le_one_left hA'.le (by linarith)).trans
      (rpow_le_rpow_of_exponent_le ha (show (0.22:ℝ) ≤ 0.3 by norm_num))
  have hd := price_discount ha (farBias_nonneg (zero_le_one.trans ha) hl.le hC.le)
    (hb L hn hl) hdiscount
  have hL : log L ≤ u/100 * height A := by
    rw [one_mul] at hh
    exact (lt_of_not_ge hn).le.trans hh
  change work K A ≤ u/100 * height A at hw
  have he : 2*log L + -(u/2*height A)/4 + 2*(work K A + 2*κ*height A) ≤
      -(u/25)*height A := by
    linarith only [hL,hw,mul_le_mul_of_nonneg_right hκ hA'.le,mul_pos hu hA']
  apply le_trans _ hp
  calc
    _ ≤ C * L^2 * (3*A^(32769:ℝ)*exp (-(u/2*height A)/4)) *
        (exp (work K A + 2*κ*height A))^2 := by gcongr
    _ = 3*C*A^(32769:ℝ)*exp (2*log L + -(u/2*height A)/4 + 2*(work K A + 2*κ*height A)) := by
      conv_rhs =>
        rw [Real.exp_add,Real.exp_add,two_mul (log L),Real.exp_add,exp_log hl,
          two_mul (work K A + 2*κ*height A),Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity)

lemma far_smooth (hk : 1 ≤ K) (hc : 0 < c) :
    ∀ᶠ A : ℝ in atTop, K * A^(32769:ℝ) * exp (-c * height A) ≤ 1/(10*A^2) :=
  pay (by norm_num : (0:ℝ)<0.22) hc 32769 (zero_lt_one.trans_le hk)

lemma transport_far {p : ℝ → Prop} (h : ∀ᶠ A in atTop, p A) :
    ∀ᶠ L : ℝ in atTop, ∀ A : ℝ, 1 ≤ A → ¬near A L → p A := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop a)]
    with L hl A hA hn
  exact ha A ((hl.trans (lt_of_not_ge hn).le).trans
    ((rpow_le_rpow_of_exponent_le hA (show (0.2:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)))

lemma cost_late (hk : 1 ≤ K) (hζ : 0 < ζ) (hu : 0 < u) (hu' : u ≤ 1) :
    ∀ᶠ B : ℝ in atTop, ∀ c C κ : ℝ, 0 < c → 1 ≤ C → κ ≤ u/100 →
    ∀ᶠ L : ℝ in atTop, ∀ A : ℝ, B ≤ A → A ≤ L^(0.65:ℝ) →
      Regular A ∧ cost A L K ζ u c C κ ≤ 1/A^2 := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp ((regular_late.and (smooth_first hk)).and
    (near_late hk hζ))
  filter_upwards [eventually_ge_atTop a] with B hb c C κ hc hC hκ
  have ht : Tendsto (fun L : ℝ => exp (log L/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Real.tendsto_log_atTop.atTop_div_const (by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop C),
    transport_far (far_late hk hu hu' hC hκ),transport_far (far_smooth hk hc),
    smooth_tail hk hc] with L hl₀ hC₀ hfar hfar' hs A hA hA'
  obtain ⟨⟨hr,h₁⟩,hnear⟩ := ha A (hb.trans hA)
  have h₀ : 1 ≤ A := by linarith only [hr.1]
  have hl := zero_lt_one.trans_le hl₀
  obtain ⟨h₂,h₃⟩ := hs A h₀ hA'
  have hsm : smooth A L K c ≤ 3*(1/(10*A^2)) := by
    unfold smooth
    linarith only [h₁,h₂,h₃]
  refine ⟨hr,?_⟩
  have hnn : 0 ≤ 1/(10*A^2) := by positivity
  rw [cost,show 1/A^2 = 10*(1/(10*A^2)) by ring]
  split
  · rename_i hn
    rw [nearCost]
    linarith only [hnear L C hn hl hC hC₀,hsm,hnn]
  rename_i hn
  rw [farCost]
  linarith only [hsm,hfar' A h₀ hn,hfar A h₀ hn L hn hl,hnn]

end Quartic5.Desieve
end
end

section
/-!
A dyadic telescoping bound. The starting logarithm is chosen independently
of the level. The prime set is fixed throughout the telescoping argument,
so the final shell may be shorter.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)


variable {P : Factors} {A B Y X ε K ζ u : ℝ}

def through (P : Factors) (A : ℝ) := P.filter fun p => (p.absNorm:ℝ) ≤ exp A

lemma through_mono (h : B ≤ A) : through P B ⊆ through P A :=
  fun _ hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.trans
    (exp_le_exp.mpr h)⟩

lemma through_top (hp : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp Y) (h : Y ≤ A) :
    through P A = P := filter_true_of_mem (fun p h' => (hp p h').trans (exp_le_exp.mpr h))

lemma telescope (f : Factors → ℂ) (hb : 0 < B) (hx : 0 ≤ X)
    (hp : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp Y)
    (hstep : ∀ A : ℝ, B ≤ A → A ≤ Y →
      ‖f (through P (2*A)) - f (through P A)‖ ≤ 1/A^2 * X) :
    ‖f P - f (through P B)‖ ≤ 2/B^2 * X := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Y/B) (show (1:ℝ)<2 by norm_num)
  have ht : Y ≤ 2^n*B := ((div_lt_iff₀ hb).mp hn).le
  clear hn
  induction n generalizing B with
  | zero =>
    simp only [pow_zero,one_mul] at ht
    rw [through_top hp ht,sub_self,norm_zero]
    positivity
  | succ n ih =>
    by_cases h : Y ≤ B
    · rw [through_top hp h,sub_self,norm_zero]
      positivity
    have hl : B ≤ 2*B := by linarith
    rw [pow_succ,mul_assoc] at ht
    have hi := ih (show 0 < 2*B by positivity) (fun A ha => hstep A (hl.trans ha)) ht
    have hs := hstep B le_rfl (le_of_not_ge h)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f (through P (2*B))) _).trans
      ((add_le_add hi hs).trans ?_)
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ hx
    field_simp
    norm_num

lemma start_late (he : 0 < ε) : ∀ᶠ B : ℝ in atTop, 0 < B ∧ 2/B^2 ≤ ε := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2/ε)] with B h₁ h₂
  have h := zero_lt_one.trans_le h₁
  refine ⟨h,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).mp (h₂.trans (le_self_pow₀ h₁ (by decide)))

theorem remove_all (hk : 1 ≤ K) (hζ : 0 < ζ) (hu : 0 < u) (hu' : u ≤ 1) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ c C κ : ℝ, 0 < c → 1 ≤ C → 0 ≤ κ → κ ≤ u/100 →
    ∀ᶠ T : ℕ in atTop, ∀ {P : Factors} (f : Factors → ℂ) {X : ℝ}, 0 ≤ X →
      (∀ p ∈ P, (R:ℝ) < p.absNorm ∧ (p.absNorm:ℝ) ≤ exp ((logSize T)^(0.65:ℝ))) →
      (∀ A : ℝ, log R ≤ A → A ≤ (logSize T)^(0.65:ℝ) → Regular A →
        ∀ {V U : Factors}, U ⊆ V → V ⊆ P →
        (∀ p ∈ V, (p.absNorm:ℝ) ≤ exp (2*A)) →
        (∀ p ∈ V \ U, exp A ≤ (p.absNorm:ℝ)) →
        ‖f V - f U‖ ≤ cost A (logSize T) K ζ u c C κ * X) →
      ‖f P - f ∅‖ ≤ ε * X := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (start_late he),
    ht.eventually (cost_late hk hζ hu hu')] with R hR hs hb c C κ hc hC _ hκ
  filter_upwards [logSize_lim.eventually (hb c C κ hc hC hκ)] with T hT P f X hX hp h
  have hstart : through P (log R) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hh
    obtain ⟨hh,h'⟩ := mem_filter.mp hh
    rw [exp_log (by positivity : 0 < (R:ℝ))] at h'
    exact (hp p hh).1.not_ge h'
  rw [← hstart]
  refine le_trans (telescope f hs.1 hX (fun p h => (hp p h).2) ?_)
    (mul_le_mul_of_nonneg_right hs.2 hX)
  intro A ha ha'
  obtain ⟨hr,hc'⟩ := hT A ha ha'
  have hpos := hs.1.trans_le ha
  refine (h A ha ha' hr (through_mono (by linarith : A ≤ 2*A)) (filter_subset _ _)
    (fun p h => (mem_filter.mp h).2) ?_).trans (mul_le_mul_of_nonneg_right hc' hX)
  intro p h'
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h'
  exact le_of_not_ge fun hq => h₂ (mem_filter.mpr ⟨(mem_filter.mp h₁).1,hq⟩)

end Quartic5.Desieve
end
end

section
/-!
The two sources of cancellation. For a small scale an individual fibre
estimate suffices. For a large scale only the cardinality and a lift to the
physical box enter.
-/
open Finset NumberField Filter CMGold
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Desieve
open Quartic5.Field Sieve Band Supply
open Real (exp log sqrt exp_pos exp_le_exp exp_neg exp_log)
open Real (log_pos le_log_iff_exp_le log_le_iff_le_exp exp_le_one_iff
  rpow_nonneg one_le_rpow rpow_le_rpow_of_exponent_le)
open Fejer (logSize logSize_pos logSize_lim)

open Edge (Grid)

variable {P U : Factors} {T N R : ℕ} {A K ζ u C : ℝ}
  {s : Finset (Grid N)} {a : Grid N → Quad}

lemma harmonic_regular (hr : Regular A) (hp : ∀ p ∈ P, Prime p)
    (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A)) (U : Factors) :
    harmonicPrice (P \ U) ≤ A^(16384:ℝ) :=
  (sum_inv_loss _).trans ((loss_mono sdiff_subset (by norm_num)).trans
    ((loss_increasing P (by norm_num) (by norm_num)).trans (hr.2 P hp hP)))

lemma avg_of_count {ι : Type*} {s : Finset ι} {p : ι → Prop} [DecidablePred p]
    {b : ℝ} (hb : 0 ≤ b) (h : ((s.filter p).card:ℝ) ≤ b * s.card) :
    (𝔼 i ∈ s, if p i then (1:ℝ) else 0) ≤ b := by
  rw [expect_eq_sum_div_card,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rcases s.eq_empty_or_nonempty with he|he
  · simpa [he] using hb
  exact (div_le_iff₀ (by exact_mod_cast card_pos.mpr he : 0 < (s.card:ℝ))).mpr h

lemma inv_order {p : Ideal O} (hζ : 0 ≤ ζ) (hp : exp A ≤ (p.absNorm:ℝ)) :
    (p.absNorm:ℝ)^(-(ζ/2)) ≤ exp (-ζ*A/2) := by
  have hp' := (exp_pos _).trans_le hp
  rw [Real.rpow_def_of_pos hp',exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ((le_log_iff_exp_le hp').mpr hp) hζ]

theorem near_bias (hT : 2 ≤ T) (hr : Regular A)
    (hK : 0 ≤ K) (hζ : 0 ≤ ζ) (hc : 0 ≤ C)
    (hp : ∀ p ∈ P, goodAt R ζ p) (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hU : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ))
    (hf : ∀ p : Ideal O, goodAt R ζ p → ∀ v : O ⧸ p,
      ((s.filter fun i => Ideal.Quotient.mk p (ofQuad (a i)) = v).card:ℝ) ≤
        (K * (p.absNorm:ℝ)^(-(ζ/2)) + C/logSize T) * s.card) :
    Bias (P \ U) T s a (nearBias A (logSize T) K ζ C) := by
  let b := K * exp (-ζ*A/2) + C/logSize T
  have hl := logSize_pos hT
  have hb : 0 ≤ b := by unfold b; positivity
  have h := bias_of_quotient (T := T) (U := P \ U) (A := s) (a := a) (b := fun _ => b) <|
    fun p h v => avg_of_count hb ((hf p (hp p (mem_sdiff.mp h).1) v).trans
      (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left
        (inv_order hζ (hU p h)) hK) le_rfl) (Nat.cast_nonneg _)))
  intro z hz
  refine (h z hz).trans ?_
  have hsum := harmonic_regular hr (fun p h => (hp p h).prime) hP U
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsum hb)
  rw [harmonicPrice,sum_mul]
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)

def Tall (T : ℕ) : Prop := 2 ≤ T ∧ ∀ y : Quad, y ≠ 0 → ‖y‖ ≤ 2*((2*T:ℕ):ℝ) →
  log (mass y) ≤ 8*log (2*T:ℕ)

theorem tall_late : ∀ᶠ T : ℕ in atTop, Tall T := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp short_height
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop t] with T hT h
  exact ⟨hT,ht _ (by omega)⟩

lemma log_double (hT : 2 ≤ T) :
    8 * log (2*T:ℕ) ≤ 4 * logSize T := by
  have ht : 2 ≤ (T:ℝ) := by exact_mod_cast hT
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),logSize]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) ht]

theorem far_bias (ht : Tall T) (hr : Regular A) (hC : 1 ≤ C) (hC' : 4/log 2 ≤ C)
    (hp : ∀ p ∈ P, Prime p) (hP : ∀ p ∈ P, (p.absNorm:ℝ) ≤ exp (2*A))
    (hU : ∀ p ∈ P \ U, exp A ≤ (p.absNorm:ℝ))
    (ha : Lift T s a) (hs : exp (u*height A) ≤ (s.card:ℝ)) :
    Bias (P \ U) T s a (farBias A (logSize T) u C) := by
  have hT := ht.1
  have h := bias_large (exp_pos A) (fun p h => hp p (mem_sdiff.mp h).1)
    hU ha (by omega) ht.2
  have hv := harmonic_regular hr hp hP U
  have hA : 1 ≤ A := by linarith only [hr.1]
  have hm : 1 ≤ A^(16384:ℝ) := one_le_rpow hA (by norm_num)
  have hh : 1 ≤ A^(16384:ℝ) * C := one_le_mul_of_one_le_of_one_le hm hC
  have hs' := (exp_pos _).trans_le hs
  have hl := logSize_pos hT
  have hlog := log_pos (show (1:ℝ) < 2 by norm_num)
  intro z hz
  refine (h z hz).trans ?_
  rw [farBias,mul_add]
  apply add_le_add
  · rw [neg_mul,exp_neg,← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right
      (hv.trans (le_mul_of_one_le_right (zero_le_one.trans hm) hC)) hs'.le).trans
      (div_le_div_of_nonneg_left (zero_le_one.trans hh) (exp_pos _) hs)
  rw [exp_neg,← div_eq_mul_inv,← mul_div_assoc,← div_div]
  have h₁ := div_le_div_of_nonneg_right (log_double hT) hlog.le
  have h₂ := mul_le_mul_of_nonneg_right hC' hl.le
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  rw [div_mul_eq_mul_div] at h₂
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans hC) hm) hl.le)

end Quartic5.Desieve
end
end

end

section

/-!
Cauchy's inequality for a bounded physical multiplier, and its stability
when both entries of the corresponding sesquilinear form are approximated.
-/
open Finset
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Desieve

variable {ι : Type*} [Fintype ι]
  {W f g F G : ι → ℂ} {P V a b d e : ℝ}

lemma l2_form (hV : 0 ≤ V) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hw : ∀ i, ‖W i‖ ≤ P)
    (hf : ∑ i, ‖f i‖^2 ≤ V*a^2) (hg : ∑ i, ‖g i‖^2 ≤ V*b^2) :
    ‖∑ i, W i * f i * conj (g i)‖ ≤ V*P*(a*b) := by
  have hs : (∑ i, ‖f i‖ * ‖g i‖) ≤ V*(a*b) := by
    refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
    refine (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖f i‖) (fun i => ‖g i‖)).trans ?_
    exact (mul_le_mul hf hg (by positivity) (by positivity)).trans_eq (by ring)
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, P * (‖f i‖*‖g i‖) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_mul,RCLike.norm_conj,mul_assoc]
      exact mul_le_mul_of_nonneg_right (hw _) (by positivity)
    _ ≤ _ := by rw [← mul_sum]; exact (mul_le_mul_of_nonneg_left hs hP).trans_eq (by ring)

lemma l2_identity (W f g F G : ι → ℂ) :
    (∑ i, W i * f i * conj (g i)) - (∑ i, W i * F i * conj (G i)) =
    (∑ i, W i * f i * conj ((g-G) i)) + (∑ i, W i * (f-F) i * conj (g i)) -
      (∑ i, W i * (f-F) i * conj ((g-G) i)) := by
  rw [← sum_sub_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply,Pi.sub_apply,map_sub]
  ring

theorem l2_difference (hV : 0 ≤ V) (hP : 0 ≤ P)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : ∀ i, ‖W i‖ ≤ P)
    (hf : ∑ i, ‖f i‖^2 ≤ V*a^2) (hg : ∑ i, ‖g i‖^2 ≤ V*b^2)
    (hf' : ∑ i, ‖f i-F i‖^2 ≤ V*d^2) (hg' : ∑ i, ‖g i-G i‖^2 ≤ V*e^2) :
    ‖(∑ i, W i * f i * conj (g i)) - (∑ i, W i * F i * conj (G i))‖ ≤
      V*P*(a*e+d*b+d*e) := by
  have hf₀ : ∑ i, ‖(f-F) i‖^2 ≤ V*d^2 := hf'
  have hg₀ : ∑ i, ‖(g-G) i‖^2 ≤ V*e^2 := hg'
  rw [l2_identity]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add,mul_add]
  exact add_le_add ((norm_add_le _ _).trans (add_le_add (l2_form hV hP ha he hw hf hg₀)
    (l2_form hV hP hd hb hw hf₀ hg))) (l2_form hV hP hd he hw hf₀ hg₀)

end Quartic5.Desieve

end
end

section

/-! Linear combinations of translated physical averages. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

open Edge Quartic5.Field

variable {N : ℕ} [NeZero N]

/-- An atom includes a choice of lifts and an extra condition on those lifts. -/
def PhysicalAtom (T : ℕ) (M : Level) (x : O) (q : Finset (Grid N) → (Grid N → Quad) → Prop)
    (r : ℝ) (f : Grid N → ℂ) : Prop :=
  ∃ (A : Finset (Grid N)) (a : Grid N → Quad) (β G : Grid N → ℂ),
    Band.Lift T A a ∧ (∀ i ∈ A, ofQuad (a i) ∈ Supply.modulus M) ∧ q A a ∧
    (∀ i, ‖β i‖ = 1) ∧ Desieve.OnClass T M x G ∧ Desieve.fourth (Supply.share M T) G ≤ r ∧
    f = Rect.shifted A β G

abbrev Physical (T : ℕ) (M : Level) (x : O) (q : Finset (Grid N) → (Grid N → Quad) → Prop)
    (r : ℝ) (f : Grid N → ℂ) := Envelope (PhysicalAtom T M x q) r f

variable {T : ℕ} {M : Level} {x : O} {q q' : Finset (Grid N) → (Grid N → Quad) → Prop}
  {r s : ℝ} {f : Grid N → ℂ}

theorem PhysicalAtom.nonneg (h : PhysicalAtom T M x q r f) (hM : 0 < M) : 0 ≤ r := by
  obtain ⟨_,_,_,G,_,_,_,_,_,hg,_⟩ := h
  exact (Desieve.fourth_nonneg (Supply.share_pos hM T) G).trans hg

theorem Physical.nonneg (h : Physical T M x q r f) (hM : 0 < M) : 0 ≤ r :=
  Envelope.nonneg h fun _ _ he => PhysicalAtom.nonneg he hM

theorem Physical.weaken (h : Physical T M x q r f)
    (hw : ∀ A a, Band.Lift T A a → q A a → q' A a) (hr : r ≤ s) :
    Physical T M x q' s f := by
  apply Envelope.mono _ hr
  clear hr
  induction h with
  | atom h =>
    obtain ⟨A,a,β,G,ha,hM,hq,hβ,hg,hf,rfl⟩ := h
    exact .atom ⟨A,a,β,G,ha,hM,hw _ _ ha hq,hβ,hg,hf,rfl⟩
  | zero => exact .zero
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale c _ ih => exact .scale c ih
  | mono _ he ih => exact .mono ih he

end Quartic5.Fejer

end
end

section

/-!
Physical single-class indicators, their positive transforms, and the
transfer of the satellite fourth moment to an arbitrarily large grid.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Packet

open Edge Supply Quartic5.Field

def single (N : ℕ) (M : Level) (T : ℕ) [NeZero N] [DecidableEq (Residue.Ring M)]
    (x : Residue.Ring M) (u : Grid N) : ℂ :=
  if u ∈ (Cell.part (Residue.res M) (primeBox T) x).image (reduce N) then 1 else 0

variable {N : ℕ} {M : Level} {T : ℕ} [NeZero N] [DecidableEq (Residue.Ring M)]

lemma part_small {x : Residue.Ring M} {y : Quad}
    (hy : y ∈ Cell.part (Residue.res M) (primeBox T) x) : ‖y‖ ≤ (T:ℝ) :=
  (primeBox_mem.mp (mem_filter.mp hy).1).1

lemma single_support {x : Residue.Ring M} {u : Grid N} (h : single N M T x u ≠ 0) :
    ∃ y ∈ Cell.part (Residue.res M) (primeBox T) x, reduce N y = u := by
  unfold single at h
  split at h
  · exact mem_image.mp (by assumption)
  contradiction

lemma single_le (x : Residue.Ring M) (u : Grid N) : ‖single N M T x u‖ ≤ 1 := by
  unfold single
  split <;> simp

lemma single_mem (hN : 32*T < N) (x : Residue.Ring M) {y : Quad}
    (hy : ‖y‖ ≤ (5:ℝ)*T) :
    single N M T x (reduce N y) =
      if y ∈ Cell.part (Residue.res M) (primeBox T) x then 1 else 0 := by
  unfold single
  have hm : reduce N y ∈ (Cell.part (Residue.res M) (primeBox T) x).image (reduce N) ↔
      y ∈ Cell.part (Residue.res M) (primeBox T) x := by
    refine ⟨fun h => ?_,fun h => mem_image_of_mem _ h⟩
    obtain ⟨v,hv,he⟩ := mem_image.mp h
    have hb : v ∈ box4 (5*T:ℝ) := box_mem.mpr
      (by linarith [part_small hv,Nat.cast_nonneg (α:=ℝ) T])
    exact Desieve.small_injective hN hb (box_mem.mpr hy) he ▸ hv
  simp only [hm]

theorem single_wave (hN : 32*T < N) (x : Residue.Ring M) (ξ : Freq N) :
    Fejer.wave (single N M T x) ξ = wave (Cell.part (Residue.res M) (primeBox T) x) ξ := by
  have hinj : Set.InjOn (reduce N) ↑(Cell.part (Residue.res M) (primeBox T) x) := by
    refine (Desieve.small_injective hN).mono ?_
    intro y hy
    exact box_mem.mpr (by linarith [part_small hy,Nat.cast_nonneg (α:=ℝ) T])
  simp only [Fejer.wave,single,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_image hinj]
  rfl

theorem synth_slice (hN : 32*T < N) (x : Residue.Ring M) :
    Fejer.synth (fun ξ : Freq N => Cell.slice (Residue.res M) (primeBox T) ξ x) =
      single N M T x := by
  have h : (fun ξ : Freq N => Cell.slice (Residue.res M) (primeBox T) ξ x) =
      Fejer.wave (single N M T x) := funext fun ξ => (single_wave hN x ξ).symm
  rw [h]
  exact funext (Fejer.synth_wave _)

def slide (S : Finset Quad) (F : Grid N → ℂ) (u : Grid N) : ℂ :=
  𝔼 w ∈ S, F (u - reduce N w)

omit [NeZero N] in
lemma slide_support {S : Finset Quad} {F : Grid N → ℂ} {u : Grid N}
    (h : slide S F u ≠ 0) : ∃ w ∈ S, F (u - reduce N w) ≠ 0 := by
  by_contra! hn
  exact h (expect_eq_zero hn)

lemma slide_single_mem {S : Finset Quad} (hs : ∀ w ∈ S, ‖w‖ ≤ (T:ℝ))
    {x : Residue.Ring M} {u : Grid N} (hu : slide S (single N M T x) u ≠ 0) :
    u ∈ (box4 ((3*T:ℕ):ℝ)).image (reduce N) := by
  obtain ⟨w,hw,h⟩ := slide_support hu
  obtain ⟨v,hv,he⟩ := single_support h
  refine mem_image.mpr ⟨v+w,box_mem.mpr ?_,by rw [map_add,he,sub_add_cancel]⟩
  push_cast
  linarith [norm_add_le v w,hs w hw,part_small hv,Nat.cast_nonneg (α:=ℝ) T]

lemma slide_single_norm {S : Finset Quad} (hs : ∀ w ∈ S, ‖w‖ ≤ (T:ℝ))
    (hN : 32*T < N) (x : Residue.Ring M) {y : Quad} (hy : y ∈ box4 ((3*T:ℕ):ℝ)) :
    ‖slide S (single N M T x) (reduce N y)‖ =
      𝔼 w ∈ S, if y-w ∈ Cell.part (Residue.res M) (primeBox T) x then (1:ℝ) else 0 := by
  let f (w : Quad) : ℝ :=
    if y-w ∈ Cell.part (Residue.res M) (primeBox T) x then 1 else 0
  have he : slide S (single N M T x) (reduce N y) = ((𝔼 w ∈ S, f w : ℝ):ℂ) := by
    rw [Complex.ofReal_expect,slide]
    refine expect_congr rfl fun w hw => ?_
    have hn := box_mem.mp hy
    push_cast at hn
    rw [← map_sub,single_mem hN x
      (by linarith [norm_sub_le y w,hs w hw,Nat.cast_nonneg (α:=ℝ) T])]
    unfold f
    split <;> simp
  have hf : 0 ≤ 𝔼 w ∈ S, f w := expect_nonneg fun w _ => by unfold f; split <;> norm_num
  rw [he,Complex.norm_real,Real.norm_of_nonneg hf]

theorem slide_fourth {S : Finset Quad} (hs : ∀ w ∈ S, ‖w‖ ≤ (T:ℝ))
    (hN : 32*T < N) (x : Residue.Ring M) :
    (∑ u, ‖slide S (single N M T x) u‖^4) =
      ∑ y ∈ box4 ((3*T:ℕ):ℝ), (𝔼 w ∈ S,
        if y-w ∈ Cell.part (Residue.res M) (primeBox T) x then (1:ℝ) else 0)^4 := by
  have hi : Set.InjOn (reduce N) ↑(box4 ((3*T:ℕ):ℝ)) := by
    refine (Desieve.small_injective hN).mono ?_
    intro y hy
    have h := box_mem.mp hy
    push_cast at h
    exact box_mem.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) T])
  rw [← sum_subset (subset_univ ((box4 ((3*T:ℕ):ℝ)).image (reduce N))),sum_image hi]
  · exact sum_congr rfl fun y hy => congrArg (· ^ (4:ℕ)) (slide_single_norm hs hN x hy)
  intro u _ hu
  have h : slide S (single N M T x) u = 0 := by
    by_contra hn
    exact hu (slide_single_mem hs hn)
  simp [h]

end Quartic5.Packet

end
end

section

/-!
The normalized quadratic multiplier is the average of the shifted
satellite averages, with the exact ratios of the class sizes retained.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Packet

open Edge Supply Quartic5.Field
open Fejer Orders

variable {N : ℕ} {M : Level} {T E : ℕ} [NeZero N]

def doubleSlide (S : Finset Quad) (F : Grid N → ℂ) (x : Grid N) : ℂ :=
  𝔼 v ∈ S, slide S F (x + reduce N v)

def pairValue (S : Finset Quad) (ξ : Freq N) : ℂ :=
  ↑(‖𝔼 v ∈ S, ξ (reduce N v)‖^2 : ℝ)

lemma pairValue_eq (S : Finset Quad) :
    pairValue (N:=N) S =
      circle S (fun v => -reduce N v) 1 * circle S (reduce N) 1 := by
  funext ξ
  simp only [pairValue,Rect.sq_avg,circle,Pi.mul_apply,Pi.one_apply,one_mul,
    AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj,← mul_expect,← expect_mul]
  rw [mul_comm]

lemma synth_pair (S : Finset Quad) (F : Grid N → ℂ) :
    synth (pairValue S * Fejer.wave F) = doubleSlide S F := by
  funext x
  rw [pairValue_eq,mul_assoc]
  simp only [synth_circle_mul,Pi.one_apply,one_mul,sub_neg_eq_add,synth_wave]
  rfl

omit [NeZero N] in
lemma coeff_satellites (t η : ℝ) (T E : ℕ) (a : Orders.Label E) {z : Quad} (hz : z ≠ 0)
    (ξ : Freq N) :
    Cell.coeff z (poolLabel (labelMap E)) (pool3 t η T) ξ a =
      𝔼 v ∈ satellites t η T E a z, ξ (reduce N v) := by
  let U := Cell.packet (poolLabel (labelMap E)) (pool3 t η T) a
  have hi : Set.InjOn (fun u => prod u z) ↑U := by
    rw [← card_image_iff]
    unfold U
    rw [← satellites_eq,satellites_card _ _ _ _ _ hz,packet_card]
  rw [satellites_eq,expect_image hi]
  rfl

variable [NeZero E]

def score (t η : ℝ) (T E : ℕ) [NeZero E] (z : Quad) (ξ : Freq N) : ℝ :=
  Cell.rms (Cell.adjusted z (poolLabel (labelMap E)) (pool3 t η T) ξ)^2 / 4

def proportion (t η : ℝ) (T E : ℕ) [NeZero E] (a : Orders.Label E) : ℝ :=
  Cell.ratio (poolLabel (labelMap E)) (pool3 t η T) a ^ 2 / 4

lemma proportion_nonneg (t η : ℝ) (T E : ℕ) [NeZero E] (a : Orders.Label E) :
    0 ≤ proportion t η T E a := by unfold proportion; positivity

lemma proportion_atTop {t η : ℝ} (r : Root t) (hη : regular η) (E : ℕ) [NeZero E] :
    ∀ᶠ T : ℕ in atTop, ∀ a : Orders.Label E, proportion t η T E a ≤ 1 := by
  filter_upwards [r.packet_balanced hη (labelMap_surjective E) zero_lt_one] with T h
  intro a
  obtain ⟨ha,hb⟩ := abs_lt.mp (h a)
  unfold proportion
  nlinarith

omit [NeZero N] in
lemma score_expected (t η : ℝ) (T : ℕ) {z : Quad} (hz : z ≠ 0) (ξ : Freq N) :
    (score t η T E z ξ : ℂ) =
      𝔼 a : Orders.Label E, (proportion t η T E a:ℂ) * pairValue (satellites t η T E a z) ξ := by
  rw [score,Cell.rms_sq,expect_div,Complex.ofReal_expect]
  refine expect_congr rfl fun a _ => ?_
  rw [Cell.adjusted,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    coeff_satellites _ _ _ _ _ hz,proportion,pairValue]
  push_cast
  ring

theorem synth_score (t η : ℝ) (T : ℕ) {z : Quad} (hz : z ≠ 0)
    (F : Grid N → ℂ) (u : Grid N) :
    synth ((fun ξ => (score t η T E z ξ : ℂ)) * Fejer.wave F) u =
      𝔼 a : Orders.Label E,
        (proportion t η T E a : ℂ) * doubleSlide (satellites t η T E a z) F u := by
  unfold synth
  simp only [Pi.mul_apply,score_expected t η T hz,expect_mul]
  rw [expect_comm]
  refine expect_congr rfl fun a _ => ?_
  rw [← synth_pair,synth,mul_expect]
  refine expect_congr rfl fun ξ _ => ?_
  rw [Pi.mul_apply]
  ring

theorem synth_score_slice [DecidableEq (Residue.Ring M)] (t η : ℝ)
    (hN : 32*T < N) {z : Quad} (hz : z ≠ 0) (x : Residue.Ring M) (u : Grid N) :
    synth ((fun ξ => (score t η T E z ξ : ℂ)) *
       (fun ξ => Cell.slice (Residue.res M) (primeBox T) ξ x)) u =
      𝔼 a : Orders.Label E, (proportion t η T E a : ℂ) *
        doubleSlide (satellites t η T E a z) (single N M T x) u := by
  have hs : (fun ξ : Freq N => Cell.slice (Residue.res M) (primeBox T) ξ x) =
      Fejer.wave (single N M T x) := funext fun ξ => (single_wave hN x ξ).symm
  rw [hs,synth_score t η T hz]

end Quartic5.Packet

end
end

section

/-!
Removing a pivot from a satellite packet puts every displacement in
the zero residue class. Reflection about the pivot preserves the size
of every one-prime fibre, with a change of the target residue.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Packet

open Edge Supply Quartic5.Field
open Fejer Orders

def RegularFibre (R T : ℕ) (ζ K C : ℝ) {ι : Type} (S : Finset ι) (a : ι → Quad) : Prop :=
  ∀ p : Ideal O, Sieve.goodAt R ζ p → ∀ v : O ⧸ p,
    ((S.filter fun i => Ideal.Quotient.mk p (ofQuad (a i)) = v).card:ℝ) ≤
      (K * (p.absNorm:ℝ)^(-(ζ/2)) + C / logSize T) * S.card

structure Local (T : ℕ) (M : Level) (S : Finset Quad) : Prop where
  nonempty : S.Nonempty
  radius : ∀ v ∈ S, ‖v‖ ≤ (T:ℝ)/4
  common : ∀ v ∈ S, ∀ u ∈ S, Residue.res M v = Residue.res M u

def pivot (N : ℕ) (v u : Quad) := reduce N (v-u)

variable {N : ℕ} {M : Level} {R T : ℕ} {S : Finset Quad} {ζ K C : ℝ} {v : Quad}

lemma Local.diff (hs : Local T M S) (hv : v ∈ S) {u : Quad} (hu : u ∈ S) :
    ‖v-u‖ ≤ (T:ℝ)/2 := by
  linarith [norm_sub_le v u,hs.radius _ hv,hs.radius _ hu]

lemma Local.res_zero (hs : Local T M S) (hv : v ∈ S) {u : Quad} (hu : u ∈ S) :
    ofQuad (v-u) ∈ modulus M := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change Residue.res M (v-u) = 0
  rw [map_sub,hs.common _ hv _ hu,sub_self]

lemma Local.pivot_inj (hs : Local T M S) (hN : 32*T < N) (hv : v ∈ S) :
    Set.InjOn (pivot N v) ↑S := by
  have hmem (u : Quad) (hu : u ∈ S) : v-u ∈ box4 (5*T:ℝ) :=
    box_mem.mpr (by linarith [hs.diff hv hu,Nat.cast_nonneg (α:=ℝ) T])
  intro a ha b hb h
  have he := Desieve.small_injective hN (hmem a ha) (hmem b hb) h
  exact sub_right_inj.mp he

lemma Local.lifts (hs : Local T M S) (hN : 32*T < N) (hv : v ∈ S)
    (hf : RegularFibre R T ζ K C S id) :
    ∃ a : Grid N → Quad, Band.Lift T (S.image (pivot N v)) a ∧
      (∀ i ∈ S.image (pivot N v), ofQuad (a i) ∈ modulus M) ∧
      RegularFibre R T ζ K C (S.image (pivot N v)) a := by
  have hi := hs.pivot_inj hN hv
  let m (w : S) := pivot N v w.val
  let a := Function.extend m (fun w => v-w.val) (fun _ => 0)
  have hm : Function.Injective m := fun w w' h => Subtype.ext (hi w.property w'.property h)
  have ha (w) (hw : w ∈ S) : a (pivot N v w) = v-w :=
    hm.extend_apply (fun w => v-w.val) (fun _ => 0) ⟨w,hw⟩
  refine ⟨a,?_,?_,?_⟩
  · intro i h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    rw [ha w hw]
    exact ⟨rfl,(hs.diff hv hw).trans (half_le_self (Nat.cast_nonneg _))⟩
  · intro i h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    rw [ha w hw]
    exact hs.res_zero hv hw
  intro p hp r
  rw [card_image_of_injOn hi,filter_image]
  refine le_trans ?_ (hf p hp (Ideal.Quotient.mk p (ofQuad v) - r))
  refine Nat.cast_le.mpr (card_image_le.trans (card_le_card ?_))
  intro w hw
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  rw [ha w hw,map_sub,map_sub] at he
  exact mem_filter.mpr ⟨hw,by rw [id_eq,← he]; abel⟩

def remainder (S : Finset Quad) (v : Quad) (F : Grid N → ℂ) (h y : Grid N) :=
  slide S F (y-h+reduce N v)

lemma Local.reassemble (hs : Local T M S) (hN : 32*T < N) (hv : v ∈ S)
    (F : Grid N → ℂ) (h : Grid N) :
    (fun y => doubleSlide S F (y-h)) =
      Rect.shifted (S.image (pivot N v)) 1 (remainder S v F h) := by
  funext y
  rw [doubleSlide,Rect.shifted,expect_image (hs.pivot_inj hN hv)]
  refine expect_congr rfl fun w _ => ?_
  rw [Pi.one_apply,one_mul,remainder,pivot,map_sub]
  congr 1
  abel

variable [NeZero N]

lemma remainder_fourth (S : Finset Quad) (v : Quad) (F : Grid N → ℂ)
    (h : Grid N) (V : ℝ) :
    Desieve.fourth V (remainder S v F h) = Desieve.fourth V (slide S F) := by
  have he : ∑ u, ‖remainder S v F h u‖^4 = ∑ u, ‖slide S F u‖^4 :=
    Equiv.sum_comp ((Equiv.subRight h).trans (Equiv.addRight (reduce N v)))
      (fun u => ‖slide S F u‖^4)
  rw [Desieve.fourth,he]
  rfl

lemma Local.remainder_class [DecidableEq (Residue.Ring M)] (hs : Local T M S) (hv : v ∈ S)
    {h : Grid N} (hh : tiny M ((T:ℝ)/2) h) (x : O) :
    Desieve.OnClass T M x (remainder S v (single N M T (Ideal.Quotient.mk (modulus M) x)) h) := by
  obtain ⟨d,rfl,hd,h₀⟩ := hh
  intro y hy
  obtain ⟨w,hw,hf⟩ := slide_support hy
  obtain ⟨z,hz,he⟩ := single_support hf
  refine ⟨z + d + (w-v),mem_filter.mpr ⟨box_mem.mpr ?_,?_⟩,?_⟩
  · push_cast
    linarith [norm_add_le (z+d) (w-v),norm_add_le z d,part_small hz,hs.diff hw hv]
  · apply Ideal.Quotient.eq.mp
    change Residue.res M (z+d+(w-v)) = Ideal.Quotient.mk (modulus M) x
    rw [map_add,map_add,map_sub,hs.common _ hw _ hv,sub_self,h₀,add_zero,add_zero]
    exact (mem_filter.mp hz).2
  rw [map_add,map_add,map_sub,he]
  abel

lemma Local.as_atom [DecidableEq (Residue.Ring M)] (hs : Local T M S) (hN : 32*T < N)
    (hf : RegularFibre R T ζ K C S id) {h : Grid N} (hh : tiny M ((T:ℝ)/2) h)
    (x : O) {r : ℝ}
    (hr : Desieve.fourth (share M T)
      (slide S (single N M T (Ideal.Quotient.mk (modulus M) x))) ≤ r) :
    PhysicalAtom T M x (RegularFibre R T ζ K C) r
      (fun y => doubleSlide S (single N M T (Ideal.Quotient.mk (modulus M) x)) (y-h)) := by
  obtain ⟨v,hv⟩ := hs.nonempty
  obtain ⟨a,ha,hm,hf'⟩ := hs.lifts hN hv hf
  exact ⟨S.image (pivot N v),a,1,_,ha,hm,hf',by simp,hs.remainder_class hv hh x,
    le_trans (remainder_fourth _ _ _ _ _).le hr,hs.reassemble hN hv _ _⟩

end Quartic5.Packet

end
end
