import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup011

-- SPDX-License-Identifier: Apache-2.0

section
-- Bound
/- Adapted from @zhengjieji, Seven, 6 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- SieveBounds
section
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

variable {ι Γ P : Type*} [AddCommGroup Γ] [DecidableEq Γ]

def maskDifferences (s : Finset ι) (x : ι → Γ) (j m : ℕ) : Finset Γ :=
  insert 0 (maskOff s x j ∪ (maskWords s m).image (maskDiff x))

lemma maskDifferences_low (s : Finset ι) (x : ι → Γ) (j m : ℕ) :
    insert 0 (maskOff s x j) ⊆ maskDifferences s x j m :=
  Finset.insert_subset_insert _ Finset.subset_union_left

lemma maskDifferences_high (s : Finset ι) (x : ι → Γ) (j m : ℕ) :
    (maskWords s m).image (maskDiff x) ⊆ maskDifferences s x j m :=
  Finset.subset_union_right.trans (Finset.subset_insert _ _)

lemma maskDifferences_card (s : Finset ι) (x : ι → Γ) (j m : ℕ) :
    (maskDifferences s x j m).card ≤ s.card^(2*j) + s.card^(2*m) + 1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (mask_off_card s x j) (mask_count_support s x m))) _)

omit [DecidableEq Γ] in
lemma mask_word_lift {s : Finset ι} {x : ι → O} {k : ℕ} {W : ℝ}
    (q : O →+ Γ) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {w : MaskWord ι k} (hw : w ∈ maskWords s k) :
    ∃ y : O, q y = maskDiff (q ∘ x) w ∧ ∀ σ : K →+* ℂ, ‖σ y‖ ≤ 2 * k * W := by
  refine ⟨maskDiff x w, (mask_diff_map _ _ _).symm, ?_⟩
  intro σ
  let τ := σ.comp (algebraMap O K)
  have hsum (p : Fin k → ι) (hp : ∀ i, p i ∈ s) :
      ‖τ (∑ i, x (p i))‖ ≤ k * W := by
    rw [map_sum]
    refine (norm_sum_le_of_le _ (fun i _ => hb σ _ (hp i))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨hp, hn⟩ := mem_maskWords.mp hw
  change ‖τ (maskDiff x w)‖ ≤ _
  rw [maskDiff, map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hsum _ hp) (hsum _ hn)).trans_eq (by ring))

lemma mask_difference_lift {s : Finset ι} {x : ι → O} {W : ℝ} (hW : 0 ≤ W)
    (q : O →+ Γ) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {j m : ℕ} {d : Γ} (hd : d ∈ maskDifferences s (q ∘ x) j m) :
    ∃ y : O, q y = d ∧ ∀ σ : K →+* ℂ, ‖σ y‖ ≤ 2 * (max j m : ℕ) * W := by
  rcases Finset.mem_insert.mp hd with rfl | h
  · refine ⟨0, map_zero q, ?_⟩
    intro σ
    simp
    positivity
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
    obtain ⟨y,hy,hσ⟩ := mask_word_lift q hb hw
    exact ⟨y, hy, fun σ => (hσ σ).trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨y,hy,hσ⟩ := mask_word_lift q hb hw
    exact ⟨y, hy, fun σ => (hσ σ).trans (by gcongr; exact le_max_right _ _)⟩

lemma mask_lift_norm {y : O} (hy : y ≠ 0) {V : ℝ}
    (hv : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ V) :
    ((Algebra.norm ℤ y).natAbs : ℝ) ≤ V^8 := by
  let : IsCyclotomicExtension {16} ℚ K := CyclotomicField.isCyclotomicExtension 16 ℚ
  
  have hf : Module.finrank ℚ K = 8 := by rw [IsCyclotomicExtension.Rat.finrank 16 K]; decide
  obtain ⟨σ, -⟩ := NumberField.exists_conjugate_one_le_norm hy
  have hh : NumberField.house (y : K) ≤ V := by
    rw [NumberField.house_eq_sup']
    obtain ⟨τ, -, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ψ : K →+* ℂ => ‖ψ (y : K)‖₊)
    rw [he]
    exact hv τ
  have h := NumberField.norm_norm_le_norm_mul_house_pow (y : K) σ
  rw [hf] at h
  rw [Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int,
    Rat.cast_abs, ← Real.norm_eq_abs, Rat.norm_cast_real]
  refine h.trans ?_
  rw [pow_succ V 7, mul_comm _ V]
  exact mul_le_mul (hv σ) (pow_le_pow_left₀ (NumberField.house_nonneg _) hh _)
    (by exact pow_nonneg (NumberField.house_nonneg _) _) ((norm_nonneg _).trans (hv σ))

lemma mask_ideal_count (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) {y : O} (hy : y ≠ 0)
    (S : Finset P) (hS : ∀ p ∈ S, y ∈ J p) :
    2 ^ S.card ≤ (Algebra.norm ℤ y).natAbs := by
  have hmem : y ∈ ∏ p ∈ S, J p := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun p _ r _ => hcop p r)]
    exact Ideal.mem_iInf.mpr fun p => Ideal.mem_iInf.mpr (hS p)
  have hd : Ideal.absNorm (∏ p ∈ S, J p) ∣ (Algebra.norm ℤ y).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hmem))
  have hp := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hy)
  refine le_trans ?_ (Nat.le_of_dvd hp hd)
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod fun p _ => hsize p


variable [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]

/-- The arithmetic bound needs only the implication from a vanishing residue
to membership of a lift in the ideal. Distinct ideals over one rational prime
can be counted independently. -/
theorem sieve_bad_count (π : ∀ p, Γ →+ F p) (q : O →+ Γ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {s : Finset ι} {x : ι → O} {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {j m N : ℕ} (hn : (4 * (max j m : ℕ) * W) ^ 8 ≤ 2 ^ N)
    {d e : Γ} (hd : d ∈ maskDifferences s (q ∘ x) j m)
    (he : e ∈ maskDifferences s (q ∘ x) j m) (hne : d ≠ e) :
    (sieveBad F π (e - d)).card ≤ N := by
  obtain ⟨y,hy,hy'⟩ := mask_difference_lift hW q hb hd
  obtain ⟨z,hz,hz'⟩ := mask_difference_lift hW q hb he
  have hq : q (z - y) = e - d := by rw [map_sub, hz, hy]
  have hzy : z - y ≠ 0 := sub_ne_zero.mpr fun h => hne (hy.symm.trans ((congrArg q h.symm).trans hz))
  have bound (σ : K →+* ℂ) : ‖σ (z - y : O)‖ ≤ 4 * (max j m : ℕ) * W := by
    let τ := σ.comp (algebraMap O K)
    change ‖τ (z - y)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (hz' σ) (hy' σ)).trans_eq (by ring))
  have hbad (p) (hp : p ∈ sieveBad F π (e - d)) : z - y ∈ J p := by
    apply hπ
    rw [hq]
    exact (Finset.mem_filter.mp hp).2
  have hu := (mask_lift_norm hzy bound).trans hn
  have hc := mask_ideal_count J hcop hsize hzy _ hbad
  have hn' : (Algebra.norm ℤ (z - y)).natAbs ≤ 2 ^ N := by exact_mod_cast hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hc.trans hn')


variable [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)] [Fintype Γ]

theorem sieve_arith_coordinates (α : Type*) [Fintype α] [DecidableEq α]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {s : Finset ι} {x : ι → O} {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {j m N : ℕ} (hn : (4 * (max j m : ℕ) * W) ^ 8 ≤ 2 ^ N)
    (hB : 0 < sieveB F) {R δ : ℝ} (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ) (κ : AddChar Γ ℂ) :
    MaskCoordinates (maskCoord (sieveAmplitude F) (sieveLift F π))
      (maskModulation α (sieveLift F π) κ) (maskDifferences s (q ∘ x) j m) δ := by
  refine mask_tensor_coordinates α (sieve_amplitude_norm F hB) _ _ ?_
  intro d hd' e he hne
  have hle := sieve_bad_count F π q J hcop hsize hπ hW hb hn hd' he hne
  refine (sieve_character_bound F π (e-d) hB hw).trans (le_trans ?_ hd)
  exact div_le_div_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hR) _) hB.le

end
end Sixteen
end

-- GridSteps
section
open CMGold NumberField Finset
open scoped Classical
namespace Sixteen
noncomputable section

variable {n : ℕ}

lemma grid_coord_congr {x y : O} (h : gridMap n x = gridMap n y) (i : Idx K) :
    (coord x i : ZMod n) = coord y i := by
  obtain ⟨z,hz⟩ : (n:O) ∣ x-y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hh := congrArg (fun a : O => coord a i) hz
  rw [show (n:O)*z = (n:ℤ) • z by rw [zsmul_eq_mul,Int.cast_natCast],
    coord_sub,coord_zsmul] at hh
  rw [← sub_eq_zero,← Int.cast_sub,hh]
  simp

lemma grid_coord_eq {x y : O} (h : ∀ i, (coord x i : ZMod n) = coord y i) :
    gridMap n x = gridMap n y := by
  have hd (i) : (n:ℤ) ∣ coord (x-y) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,coord_sub,Int.cast_sub,h,sub_self]
  choose z hz using hd
  let b := (RingOfIntegers.basis K).equivFun.symm z
  have hb (i) : coord b i = z i := congrFun
    ((RingOfIntegers.basis K).equivFun.apply_symm_apply z) i
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨b,?_⟩
  apply (RingOfIntegers.basis K).equivFun.injective
  funext i
  change coord (x-y) i = coord ((n:O)*b) i
  rw [show (n:O)*b = (n:ℤ) • b by rw [zsmul_eq_mul,Int.cast_natCast],
    coord_zsmul,hb,hz]

abbrev GridGroup (n : ℕ) := O ⧸ principalGrid n

lemma grid_onto (n : ℕ) : Function.Surjective (gridMap n) := Ideal.Quotient.mk_surjective

def axisValue (n : ℕ) (i : Idx K) (x : GridGroup n) : ZMod n :=
  coord ((grid_onto n x).choose) i

lemma axis_value (i : Idx K) (x : O) :
    axisValue n i (gridMap n x) = (coord x i : ZMod n) :=
  grid_coord_congr ((grid_onto n (gridMap n x)).choose_spec) _

def axisMap (n : ℕ) (i : Idx K) : GridGroup n →+ ZMod n where
  toFun := axisValue n i
  map_zero' := by rw [← map_zero (gridMap n),axis_value]; simp [coord]
  map_add' x y := by
    obtain ⟨x,rfl⟩ := grid_onto n x
    obtain ⟨y,rfl⟩ := grid_onto n y
    rw [← map_add,axis_value,axis_value,axis_value,coord_add,Int.cast_add]

variable [NeZero n]

def gridStep (n : ℕ) [NeZero n] (i : Idx K) : AddChar (GridGroup n) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (axisMap n i)

lemma grid_step_eq (i : Idx K) (x : O) :
    gridStep n i (gridMap n x) = Complex.exp (Complex.I *
      ((2*Real.pi*coord x i / n : ℝ):ℂ)) := by
  change ZMod.stdAddChar (axisValue n i (gridMap n x)) = _
  rw [axis_value,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma grid_step_small (i : Idx K) (x : O) :
    ‖gridStep n i (gridMap n x) - 1‖ ≤ 2 * Real.pi * ht x / n := by
  rw [grid_step_eq]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    show |(n:ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((ht_le_iff (ht_nonneg _)).mp le_rfl i) (by positivity)) (Nat.cast_nonneg _)


lemma balanced_lift (x : GridGroup n) :
    ∃ y : O, gridMap n y = x ∧ ∀ i, |(coord y i:ℝ)| ≤ (n:ℝ)/2 := by
  obtain ⟨z,rfl⟩ := grid_onto n x
  let f (i : Idx K) := (coord z i : ZMod n).valMinAbs
  let y := (RingOfIntegers.basis K).equivFun.symm f
  have he (i : Idx K) : coord y i = f i :=
    congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply f) i
  refine ⟨y,grid_coord_eq (fun i => by rw [he]; exact ZMod.coe_valMinAbs _),?_⟩
  intro i
  rw [he,le_div_iff₀ (by norm_num : (0:ℝ) < 2),← Int.cast_abs,Int.abs_eq_natAbs]
  exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
    (ZMod.natAbs_valMinAbs_le (coord z i : ZMod n))

lemma grid_step_large (i : Idx K) (x : O) (hx : |(coord x i:ℝ)| ≤ (n:ℝ)/2) :
    4 * |(coord x i:ℝ)| / n ≤ ‖gridStep n i (gridMap n x) - 1‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := Real.pi_pos
  rw [grid_step_eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |2 * Real.pi * coord x i / n / 2| = Real.pi * |(coord x i:ℝ)| / n := by
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have h : |2 * Real.pi * coord x i / n / 2| ≤ Real.pi / 2 := by
    rw [he, div_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [he]
  exact le_of_eq (by field_simp; ring)

theorem grid_gap {R : ℝ} (hr : 0 < R) (x : GridGroup n) :
    (∃ y : O, gridMap n y = x ∧ ht y ≤ R) ∨
    1 ≤ ((n:ℝ)/R)^2 * diffSize (gridStep n) x := by
  obtain ⟨y,hy,hcoord⟩ := balanced_lift (-x)
  by_cases h : ht y ≤ R
  · left
    exact ⟨-y,by rw [map_neg,hy,neg_neg],by rwa [ht_neg]⟩
  right
  rw [ht_le_iff hr.le] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := grid_step_large i y (hcoord i)
  rw [hy] at he
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : 1 ≤ (n:ℝ)/R * ‖gridStep n i (-x) - 1‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    field_simp
    linarith
  have hk := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => ‖gridStep n j (-x) - 1‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))


variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, GridGroup n →+ F p)

theorem grid_divisor (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (geoConst K * R)^8 ≤ (2:ℝ)^N)
    (x : GridGroup n) (hx : x ≠ 0) :
    (sieveBad F π x).card ≤ N ∨ 1 ≤ ((n:ℝ)/R)^2 * diffSize (gridStep n) x := by
  rcases grid_gap hr x with ⟨y,rfl,hy⟩|h
  · left
    have hy' : y ≠ 0 := fun h => hx (by rw [h,map_zero])
    have hd : deg K = 8 := by
      let : IsCyclotomicExtension {16} ℚ K := CyclotomicField.isCyclotomicExtension 16 ℚ
      
      rw [deg_eq, IsCyclotomicExtension.Rat.finrank 16 K]
      decide
    have hh := nrm_le_ht y
    rw [hd] at hh
    have he := hh.trans ((pow_le_pow_left₀
      (mul_nonneg (geoConst_pos K).le (ht_nonneg y))
      (mul_le_mul_of_nonneg_left hy (geoConst_pos K).le) 8).trans hn)
    have hb : nrm y ≤ 2^N := by exact_mod_cast he
    have h1 := mask_ideal_count J hcop hsize hy' (sieveBad F π (gridMap n y))
      (fun p hp => hπ p y (mem_filter.mp hp).2)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans hb)
  exact .inr h

variable [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)] [Fintype (GridGroup n)]

theorem grid_dispersion (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (geoConst K * R)^8 ≤ (2:ℝ)^N)
    (c : ℝ) {R₀ R₁ : ℝ} (hl : ∀ p, R₀ ≤ charge F p) (hu : ∀ p, charge F p ≤ R₁)
    {h : AddChar (GridGroup n) ℂ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∃ S : Finset (AddChar (GridGroup n) ℂ), (∀ β ∉ S, h β = 0) ∧
      (S.card:ℝ) ≤ μ * Fintype.card (GridGroup n))
    {t : ℝ} (ht : 2*(lowPrice c R₀ N + grossPrice F c R₁ * μ) + holePrice F c R₀ ≤ t^3/4/2) :
    DispersionData F π (priceAt F c) (gridStep n) h (lowPrice c R₀ N)
      (grossPrice F c R₁ * ((n:ℝ)/R)^2) (grossPrice F c R₁) (grossPrice F c R₁ * μ) t :=
  dispersion_of_gap F π c hl hu (sq_nonneg _)
    (grid_divisor F π J hcop hsize hπ hr hn) hμ hs ht

end
end Sixteen
end

-- MaskUnit
section
open scoped Classical BigOperators
namespace Sixteen
noncomputable section

lemma short_window_mono {ι R : Type*} [AddCommGroup R]
    {s t : Finset ι} {x : ι → R} {j m : ℕ} (hs : s ⊆ t) (hm : j ≤ m) :
    shortWindow s x j ⊆ shortWindow t x m := by
  rintro v ⟨p, hp, hd, he⟩
  exact ⟨p, fun i hi => hs (hp i hi), hd.trans hm, he⟩

variable {γ P Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/- The estimates on a sector use the real cubic height for the two Fourier
moments and the absolute size of all conjugates for the exceptional ideals.
The latter can have a much larger constant in the exponent. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem mask_unit_sector [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ) (κ : AddChar Γ ℂ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {α : ℚ} (hα : |logBeta / logAlpha - (α : ℝ)| < 1 / (α.den : ℝ)^2)
    {t C A ℓ δ r c v τ W R V : ℝ} (ht : MomentScale t C A)
    (hL : Aligned α t)
    {M : ℕ} (hM : 0 < M) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale M u) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency M z i)‖ ≤ W)
    {H m k n h N : ℕ} (hj : 100*H ≤ m) (hmt : ((2*m:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency M z)))
    (hp : Set.InjOn q (shortWindow T (unitFrequency M z) (2*(2*m)+2)))
    (g : SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ H s.card h k m n)
    (hN : (4 * (m:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n)
    (hk : 3 * ((s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1) * r^k ≤ δ)
    (hc : 8 * (48 * ((2*(100*H):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*m:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (S : Finset γ) (u : γ → (ℤ × ℤ) → ℂ)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card ≤ ℓ) (ha : A^200 ≤ ℓ)
    {f : Sector (SieveLabel F) h}
    (hf : ∀ w, (∀ d ∈ S, ‖∑ i ∈ s, u d i *
      maskFrequency (sieveLift F π) κ w (unitQ q M z i)‖ < τ) → f w = 0)
    {b : ℕ} (hb' : 0 < b) (hbH : b ≤ H) :
    sieveB F ^ b * sectorEnergy (sieveAmplitude F) b f ≤ (ℓ^(20*H))⁻¹ * ‖f‖^2 := by
  have hH := g.order
  have hm : 0 < m := by omega
  have hsieve := sieve_arith_coordinates F (Fin h) π q J hcop hsize hπ hW hb
    (j := 100*H) (m := m) (N := N) (by rwa [max_eq_right hj]) hB hR hw hd κ
  have hshort := hp.mono (short_window_mono (Finset.Subset.refl T)
    (show 2*(2*(100*H))+2 ≤ 2*(2*m)+2 by omega))
  obtain ⟨hzero,hoff⟩ := mask_unit_coefficients q hα ht hL hM hz hs hU hC hx hq
    (show 0 < 100*H by omega) ((Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hj)).trans hmt)
    hshort hA
  have hc' := pow_le_pow_left₀ (by positivity) hc (100*H)
  have hcard : ((maskDifferences s (q ∘ unitFrequency M z) (100*H) m).card:ℝ) ≤
      (s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1 := by
    exact_mod_cast maskDifferences_card s (q ∘ unitFrequency M z) (100*H) m
  refine mask_table_small (sieve_amplitude_norm F hB) g hsieve hr hδ hd' hrh hn
    (le_trans (by gcongr) hk) (maskDifferences_low _ _ _ _) (maskDifferences_high _ _ _ _)
    (hzero.trans hc') (fun d hd => (hoff d hd).trans hc') S u hA hu
    (mask_table_size hH g.one S hS ha) ?_ hf hb' hbH
  intro d hds
  have high := unit_complex_moment q hα ht hL hM hz s hC (fun i hi => hx i (hs hi))
    (hq.mono (sparseDifferences_mono hs _)) (show 0 < 2*m by omega) hmt
    (hp.mono (short_window_mono hs le_rfl)) (u d) hA (hu d hds)
  refine high.trans ?_
  rw [← pow_mul v, mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr; exact hV d hds) hv) _

end
end Sixteen
end

end

section
-- Signals
/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- TableSignal
section
open scoped Classical BigOperators
open CMGold NumberField Finset

/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
variable {α : Type} {n : ℕ}

def waveSum (s : Finset (ℤ × ℤ)) (m : ℕ) (z : O)
    (u : ℤ × ℤ → ℂ) (ξ : AddChar (GridGroup n) ℂ) : ℂ :=
  ∑ j ∈ s, u j * ξ (unitQ (gridMap n) m z j)

def tableSignal (s : Finset (ℤ × ℤ)) (m : ℕ) (z : O)
    (S : Finset α) (u : α → ℤ × ℤ → ℂ) (τ : ℝ) (ξ : AddChar (GridGroup n) ℂ) : ℝ :=
  upperValue S (fun d => ‖waveSum s m z (u d) ξ‖ / τ)

variable {s : Finset (ℤ × ℤ)} {m : ℕ} {z : O} {S : Finset α}
    {u : α → ℤ × ℤ → ℂ} {τ : ℝ}

lemma signal_some (ht : 0 < τ) {ξ : AddChar (GridGroup n) ℂ} {b : ℝ} (hb : 0 < b)
    (he : b ≤ tableSignal s m z S u τ ξ) :
    ∃ d ∈ S, b * τ ≤ ‖waveSum s m z (u d) ξ‖ := by
  unfold tableSignal at he
  obtain ⟨d,hd,hd'⟩ := upper_some (hb.trans_le he)
  exact ⟨d,hd,(le_div_iff₀ ht).mp (he.trans_eq hd')⟩

lemma signal_event [Fintype (GridGroup n)] {T : ℕ} {a : ℝ} (ha : 0 < a)
    {ξ : AddChar (GridGroup n) ℂ}
    (h : ξ ∈ ConeSelection.tableEvent n z m T S u (2*a)) :
    2 ≤ tableSignal (unitSquare m T) m z S u (a * (unitSquare m T).card) ξ := by
  obtain ⟨d,hd,hc⟩ := (mem_filter.mp h).2
  have ht : 0 < a * (unitSquare m T).card := by rw [unitSquare_card]; positivity
  unfold tableSignal
  apply le_trans _ (upper_ge _ hd)
  rw [le_div_iff₀ ht,← mul_assoc]
  exact hc

lemma signal_support {ξ : AddChar (GridGroup n) ℂ} (ht : 0 < τ)
    (h : 1 ≤ tableSignal s m z S u τ ξ) :
    ¬ ∀ d ∈ S, ‖waveSum s m z (u d) ξ‖ < τ := by
  intro hh
  obtain ⟨d,hd,he⟩ := signal_some ht zero_lt_one h
  rw [one_mul] at he
  exact he.not_gt (hh _ hd)

lemma signal_chance [Fintype (GridGroup n)] (ht : 0 < τ) {b : ℝ}
    (h : ∀ d ∈ S, chance (fun ξ : AddChar (GridGroup n) ℂ =>
      τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ≤ b) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤ S.card * b := by
  refine chance_cover _ S (fun d ξ => τ/4 ≤ ‖waveSum s m z (u d) ξ‖) ?_ h
  intro ξ hx
  obtain ⟨d,hd,he⟩ := signal_some ht (by norm_num : (0:ℝ)<1/4) hx
  exact ⟨d,hd,(by linarith : τ/4 ≤ 1/4*τ).trans he⟩

variable [NeZero n] [Fintype (GridGroup n)]

lemma wave_step (u : ℤ × ℤ → ℂ) (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    ‖waveSum s m z u ξ - waveSum s m z u (ξ+gridStep n i)‖ ≤
      (∑ j ∈ s, ‖u j‖ * (2*Real.pi*ht (unitFrequency m z j))) / n := by
  rw [waveSum,waveSum,← sum_sub_distrib,sum_div]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [AddChar.add_apply,← mul_sub,← mul_one_sub,norm_mul,norm_mul,AddChar.norm_apply,one_mul,
    norm_sub_rev,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (grid_step_small i _) (norm_nonneg _)

lemma signal_step (ht : 0 < τ) {L : ℝ} (hl : 0 ≤ L)
    (hs : ∀ d ∈ S, (∑ j ∈ s, ‖u d j‖ * (2*Real.pi*CMGold.ht (unitFrequency m z j))) ≤ L*τ)
    (i : Idx K) (ξ : AddChar (GridGroup n) ℂ) :
    |tableSignal s m z S u τ ξ - tableSignal s m z S u τ (ξ+gridStep n i)| ≤ L/n := by
  refine upper_lip (div_nonneg hl (Nat.cast_nonneg _)) fun d hd => ?_
  rw [← sub_div,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply (abs_norm_sub_norm_le _ _).trans
  apply (wave_step (u d) i ξ).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (hs d hd) (Nat.cast_nonneg _)


omit [NeZero n] in
set_option maxRecDepth 4096 in
theorem signal_tail {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : Aligned a t)
    (hm : 0 < m) (hz : z ≠ 0) (hC : 1 ≤ C)
    (hx : ∀ i ∈ s, cubicHeight (unitScale m i) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn (gridMap n) (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn (gridMap n) (shortWindow s (unitFrequency m z) (2*k+2)))
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hτ : 0 < τ) {V : ℝ} (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hsize : 1536 * k * ((t^100)^2 + V) ≤ (τ/4)^2) :
    chance (fun ξ : AddChar (GridGroup n) ℂ => 1/4 ≤ tableSignal s m z S u τ ξ) ≤
      S.card * (1/4:ℝ)^k := by
  refine signal_chance hτ fun d hd => ?_
  exact unit_small_tail (gridMap n) ha h ht hm hz s hC hx hq hk hkt hp (u d) hA (hu d hd)
    (by positivity) (le_trans (by gcongr; exact hV d hd) hsize)


variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_sector (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v W R V : ℝ} (ht : MomentScale t C A)
    (hL : Aligned a t)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, cubicHeight (unitScale m j) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card ≤ ℓ) (ha' : A^200 ≤ ℓ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_sector F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS ha' ?_ h1 h2
  intro w hzero
  by_contra he
  exact signal_support (g h hh).positive (hf w he) hzero

end
end Sixteen
end

-- ChargeTable
section
open scoped Classical BigOperators
namespace Sixteen
noncomputable section

section
variable {γ α Γ β : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ] [Fintype β]

set_option maxHeartbeats 800000 in
theorem mask_table_wide
    {a : β → ℂ} (ha : ∑ v, ‖a v‖ ^ 2 = 1)
    {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {K m k n h : ℕ}
    {L ℓ B δ r ρ c v τ τ₀ A : ℝ} {D : Finset Γ}
    (g : SectorScale L ℓ B δ ρ c v τ₀ K s.card h k m n)
    (hc : MaskCoordinates (maskCoord a χ) (maskModulation (Fin h) χ κ) D δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n) (hk : 3 * D.card * r^k ≤ δ)
    (hlo : insert 0 (maskOff s x (100*K)) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hC : maskCount s x (100*K) 0 ≤ c^(100*K))
    (hoff : ∀ d ≠ 0, ρ * maskCount s x (100*K) d ≤ c^(100*K))
    (T : Finset γ) (u : γ → α → ℂ) (hA : 1 ≤ A) (hu : ∀ d ∈ T, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hT : T.card * A^(2*(100*K)) ≤ L^(100*K)) (hj : 100*K ≤ m)
    (hτ : Real.sqrt L * τ₀ ≤ τ)
    (hM : ∀ d ∈ T, (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, u d i * ψ (x i)‖ ^ (2*(2*m))) ≤ (v^m)^2)
    {f : Sector β h}
    (hf : ∀ w, (∀ d ∈ T, ‖∑ i ∈ s, u d i * maskFrequency χ κ w (x i)‖ < τ) → f w = 0)
    {b : ℕ} (hb : 0 < b) (hbK : b ≤ K) :
    B^b * sectorEnergy a b f ≤ (ℓ^(20*K))⁻¹ * ‖f‖^2 := by
  have hL : 1 ≤ L := by linarith [g.large]
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have ht := g.positive
  have ht' : 0 < τ := lt_of_lt_of_le (by positivity) hτ
  have he := mask_table_occupancy ha hc hr hδ hd hrh hn hk hlo hhi g.gain hC hoff
    (pow_nonneg g.high_base _) T u hA hu hM ht' hf hb
  have hℓ := zero_lt_one.trans_le g.one
  have hl := g.one
  have hw : (ℓ^(30*K))⁻¹ ≤ (ℓ^(20*K))⁻¹ :=
    by
      simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < ℓ^(20*K))
        (pow_le_pow_right₀ hl (by omega : 20*K ≤ 30*K))
  refine le_trans (g.save hbK (sq_nonneg _) (he.trans ?_))
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  rw [← mul_assoc,add_mul,mul_assoc,mul_assoc ((h:ℝ)^b)]
  have hs {d : ℕ} (hd : 100*K ≤ d) {x : ℝ} (hx : 0 ≤ x) :
      x / τ^(2*d) * (T.card * A^(2*(100*K))) ≤ x / τ₀^(2*d) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hx
    refine le_trans (mul_le_mul_of_nonneg_right
      (hT.trans (pow_le_pow_right₀ hL hd)) (by positivity)) ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hτ (2*d))
    rw [mul_pow, pow_mul (Real.sqrt L), Real.sq_sqrt hL'.le]
  have hδ₀ := g.angle
  have hρ := g.gain
  have hc₀ := zero_le_one.trans g.low_base
  have hv₀ := g.high_base
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hs le_rfl (by unfold maskLowBudget; positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (hs hj (by positivity)) (by positivity))
end


section
variable {γ P Γ : Type*} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem mask_unit_wide [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ) (κ : AddChar Γ ℂ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {α : ℚ} (hα : |logBeta / logAlpha - (α : ℝ)| < 1 / (α.den : ℝ)^2)
    {t C A ℓ δ r c v τ τ₀ W R V : ℝ} (ht : MomentScale t C A)
    (hL : Aligned α t)
    {M : ℕ} (hM : 0 < M) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale M u) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency M z i)‖ ≤ W)
    {H m k n h N : ℕ} (hj : 100*H ≤ m) (hmt : ((2*m:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency M z)))
    (hp : Set.InjOn q (shortWindow T (unitFrequency M z) (2*(2*m)+2)))
    (g : SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ₀ H s.card h k m n)
    (hN : (4 * (m:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * h * r ≤ 1) (hn : h < n)
    (hk : 3 * ((s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1) * r^k ≤ δ)
    (hc : 8 * (48 * ((2*(100*H):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*m:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (S : Finset γ) (u : γ → (ℤ × ℤ) → ℂ)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card * A^(2*(100*H)) ≤ (t^100)^(100*H))
    (hτ : Real.sqrt (t^100) * τ₀ ≤ τ)
    {f : Sector (SieveLabel F) h}
    (hf : ∀ w, (∀ d ∈ S, ‖∑ i ∈ s, u d i *
      maskFrequency (sieveLift F π) κ w (unitQ q M z i)‖ < τ) → f w = 0)
    {b : ℕ} (hb' : 0 < b) (hbH : b ≤ H) :
    sieveB F ^ b * sectorEnergy (sieveAmplitude F) b f ≤ (ℓ^(20*H))⁻¹ * ‖f‖^2 := by
  have hH := g.order
  have hm : 0 < m := by omega
  have hsieve := sieve_arith_coordinates F (Fin h) π q J hcop hsize hπ hW hb
    (j := 100*H) (m := m) (N := N) (by rwa [max_eq_right hj]) hB hR hw hd κ
  have hshort := hp.mono (short_window_mono (Finset.Subset.refl T)
    (show 2*(2*(100*H))+2 ≤ 2*(2*m)+2 by omega))
  obtain ⟨hzero,hoff⟩ := mask_unit_coefficients q hα ht hL hM hz hs hU hC hx hq
    (show 0 < 100*H by omega) ((Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hj)).trans hmt)
    hshort hA
  have hc' := pow_le_pow_left₀ (by positivity) hc (100*H)
  have hcard : ((maskDifferences s (q ∘ unitFrequency M z) (100*H) m).card:ℝ) ≤
      (s.card:ℝ)^(2*(100*H)) + (s.card:ℝ)^(2*m) + 1 := by
    exact_mod_cast maskDifferences_card s (q ∘ unitFrequency M z) (100*H) m
  refine mask_table_wide (sieve_amplitude_norm F hB) g hsieve hr hδ hd' hrh hn
    (le_trans (by gcongr) hk) (maskDifferences_low _ _ _ _) (maskDifferences_high _ _ _ _)
    (hzero.trans hc') (fun d hd => (hoff d hd).trans hc') S u hA hu
    hS hj hτ ?_ hf hb' hbH
  intro d hds
  have high := unit_complex_moment q hα ht hL hM hz s hC (fun i hi => hx i (hs hi))
    (hq.mono (sparseDifferences_mono hs _)) (show 0 < 2*m by omega) hmt
    (hp.mono (short_window_mono hs le_rfl)) (u d) hA (hu d hds)
  refine high.trans ?_
  rw [← pow_mul v, mul_comm m 2]
  exact pow_le_pow_left₀ (by positivity) (le_trans (by gcongr; exact hV d hds) hv) _
end

variable {α : Type} {n : ℕ} [NeZero n] [Fintype (GridGroup n)]
    {s : Finset (ℤ × ℤ)} {m : ℕ} {z : O} {S : Finset α}
    {u : α → ℤ × ℤ → ℂ} {τ : ℝ}

variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)]
    (π : ∀ p, GridGroup n →+ F p)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
omit [NeZero n] in
theorem signal_wide (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {a : ℚ} (ha : |logBeta / logAlpha - (a : ℝ)| < 1 / (a.den : ℝ)^2)
    {t C A ℓ δ r c v τ₀ W R V : ℝ} (ht : MomentScale t C A)
    (hL : Aligned a t)
    (hm : 0 < m) (hz : z ≠ 0)
    {T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ b ∈ U, ∀ i ∈ s, i + b ∈ T)
    (hC : 1 ≤ C) (hx : ∀ j ∈ T, cubicHeight (unitScale m j) ≤ Real.exp (C*t^100))
    (hW : 0 ≤ W) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (unitFrequency m z i)‖ ≤ W)
    {k M j l H N : ℕ} (hj : 100*k ≤ M) (hmt : ((2*M:ℕ):ℝ) ≤ t^20)
    (hq : Set.InjOn (gridMap n) (sparseDifferences T (unitFrequency m z)))
    (hp : Set.InjOn (gridMap n) (shortWindow T (unitFrequency m z) (2*(2*M)+2)))
    (g : ∀ h ≤ H, SectorScale (t^100) ℓ (sieveB F) δ (Real.sqrt U.card) c v τ₀ k s.card h j M l)
    (hN : (4 * (M:ℝ) * W)^8 ≤ 2^N) (hB : 0 < sieveB F)
    (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ)
    (hr : 0 < r) (hδ : δ = r^2) (hd' : δ ≤ 1/2)
    (hrh : 2 * H * r ≤ 1) (hn : H < l)
    (hk : 3 * ((s.card:ℝ)^(2*(100*k)) + (s.card:ℝ)^(2*M) + 1) * r^j ≤ δ)
    (hc : 8 * (48 * ((2*(100*k):ℕ):ℝ) * ((t^100)^2 + T.card)) ≤ c)
    (hv : 8 * (48 * ((2*M:ℕ):ℝ) * ((t^100)^2 + V)) ≤ v)
    (hA : 1 ≤ A) (hu : ∀ d ∈ S, ∀ i ∈ s, ‖u d i‖ ≤ A)
    (hV : ∀ d ∈ S, ∑ i ∈ s, ‖u d i‖^2 ≤ V)
    (hS : S.card * A^(2*(100*k)) ≤ (t^100)^(100*k))
    (hτ : Real.sqrt (t^100) * τ₀ ≤ τ) (β : AddChar (GridGroup n) ℂ) :
    SectorEstimate F π (fun x => 1 ≤ tableSignal s m z S u τ x) β H k (ℓ^(10*k))⁻¹ := by
  intro h hh f hf b h1 h2
  have hh' : 2 * h * r ≤ 1 := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (by norm_num : (0:ℝ) ≤ 2)) hr.le).trans hrh
  rw [inv_pow, ← pow_mul, show 10*k*2 = 20*k by omega]
  refine mask_unit_wide F π (gridMap n) β J hcop hsize hπ ha ht hL hm hz hs hU hC hx
    hW hb hj hmt hq hp (g h hh) hN hB hR hw hd hr hδ hd' hh' (hh.trans_lt hn)
    hk hc hv S u hA hu hV hS hτ ?_ h1 h2
  intro w hzero
  by_contra he
  have h₀ := (g h hh).positive
  have h₁ : 0 < t^100 := by linarith only [(g h hh).large]
  exact signal_support (lt_of_lt_of_le (by positivity) hτ) (hf w he) hzero

end
end Sixteen
end

end

section
-- High
/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- HighMoment
section
open scoped BigOperators Classical
open Real Finset Filter
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

/-- Parameters used only for the high moment bounding the measure of the mask. -/
structure HighMoment (L w v k : ℝ) : Prop where
  base : 64 ≤ w
  scale : 1 ≤ L
  threshold : 1 ≤ v
  lower : 0 < k
  moment : k ≤ w*v
  room : w^30*v ≤ L

namespace HighMoment
variable {L w v k : ℝ} (h : HighMoment L w v k)
include h

lemma wone : 1 ≤ w := by linarith only [h.base]
lemma wpos : 0 < w := zero_lt_one.trans_le h.wone
lemma lpos : 0 < L := zero_lt_one.trans_le h.scale
lemma vpos : 0 < v := zero_lt_one.trans_le h.threshold
lemma bound : k ≤ L :=
  h.moment.trans ((mul_le_mul_of_nonneg_right (le_self_pow₀ h.wone (by decide : 30 ≠ 0))
    h.vpos.le).trans h.room)

lemma small : 4*k*(w^2*sqrt (k*L)) ≤ L*v/w := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  rw [le_div_iff₀ hw]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 16 * w^6*k^3*L := by rw [mul_pow,mul_pow,mul_pow (w^2),sq_sqrt (by positivity)]; ring
    _ ≤ w * w^6*(w*v)^3*L := by gcongr; linarith only [h.base]; exact h.moment
    _ = w^10*v * (L*v^2) := by ring
    _ ≤ L * (L*v^2) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.room) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.wone (by decide)) hv.le
    _ = _ := by ring

lemma big {N : ℝ} (hn : 0 ≤ N) (hN : N ≤ w*L) :
    32*N*k^2*(w^2*sqrt (k*L))^3 ≤ (L*v/w)^3 := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  rw [div_pow,le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = 32^2 * N^2 * k^7 * L^3 * w^18 := by
      rw [mul_pow,mul_pow,mul_pow (w^2),mul_pow ((w^2)^3),← pow_mul (sqrt _),mul_comm 3 2,pow_mul,
        sq_sqrt (by positivity)]
      ring
    _ ≤ w^2 * (w*L)^2 * (w*v)^7 * L^3 * w^18 := by
      gcongr
      · linarith only [h.base]
      · exact h.moment
    _ = w^29*v * (v^6*L^5) := by ring
    _ ≤ L * (v^6*L^5) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h.room) (by positivity)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.wone (by decide)) hv.le
    _ = _ := by ring

lemma error {N Q V : ℝ} (hN : N ≤ w*L)
    (hq : 0 ≤ Q) (hQ : w^7 * (1+Q) ≤ v) (hV : V ≤ w*L^2) :
    16*(L*v/w)^2 + 32*k*(V + N*(Q*(w^2*sqrt (k*L)))) ≤ 17*(L*v/w)^2 := by
  have hk := h.lower
  have hw := h.wpos
  have hl := h.lpos
  have hv := h.vpos
  have hs : sqrt (k*L) ≤ L := Real.sqrt_le_iff.mpr ⟨hl.le,
    (mul_le_mul_of_nonneg_right h.bound hl.le).trans_eq (sq L).symm⟩
  have h₁ : V + N*(Q*(w^2*sqrt (k*L))) ≤ w^3*L^2*(1+Q) := by
    refine (add_le_add hV (mul_le_mul hN (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (sq_nonneg w)) hq) (by positivity)
      (by positivity))).trans ?_
    rw [mul_add,mul_one]
    refine add_le_add (mul_le_mul_of_nonneg_right (le_self_pow₀ h.wone (by decide : 3 ≠ 0))
      (sq_nonneg _)) (le_of_eq (by ring))
  suffices 32*k*(V + N*(Q*(w^2*sqrt (k*L)))) ≤ (L*v/w)^2 by linarith
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 32*k)).trans ?_
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ ≤ w*(w*v)*(w^3*L^2*(1+Q))*w^2 := by
      gcongr
      · linarith only [h.base]
      · exact h.moment
    _ = w^7*(1+Q)*(L^2*v) := by ring
    _ ≤ v*(L^2*v) := mul_le_mul_of_nonneg_right hQ (by positivity)
    _ = _ := by ring

end HighMoment
def highWidth (t : ℝ) := (log t)^10

def highOrder (t v : ℝ) := ⌊highWidth t * v⌋₊

structure HighScale (t C A : ℝ) : Prop where
  small : MomentScale t C A
  large : 64 ≤ highWidth t
  room : highWidth t ^ 8 ≤ t
  layer : 144 * unitLayerC^2 * C * A^4 ≤ highWidth t ^ 2
  count : 3*C+1 ≤ highWidth t
  gap : 401 * log t < highWidth t

lemma highScale_top : Tendsto highWidth atTop atTop :=
  (tendsto_pow_atTop (by decide : 10 ≠ 0)).comp tendsto_log_atTop

set_option maxRecDepth 4096 in
theorem highScale_eventually (C A : ℝ) : ∀ᶠ t : ℝ in atTop, HighScale t C A := by
  filter_upwards [moment_scale_eventually C A,highScale_top.eventually (eventually_ge_atTop 64),
    highScale_top.eventually (eventually_ge_atTop (3*C+1)),
    highScale_top.eventually (eventually_ge_atTop (144 * unitLayerC^2 * C * A^4)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 402),
    (tendsto_exp_div_pow_atTop 80).comp tendsto_log_atTop |>.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop (0:ℝ)] with t hs hw hc hl ht hr ht'
  have hpos : 0 < log t := by linarith
  refine ⟨hs,hw,?_,hl.trans (le_self_pow₀ (by linarith) (by decide : 2 ≠ 0)),hc,?_⟩
  · change 1 ≤ exp (log t) / (log t)^80 at hr
    rw [exp_log ht', one_le_div (by positivity)] at hr
    rwa [highWidth,← pow_mul]
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith : 401 < log t) hpos)
      (by rw [← sq]; exact pow_le_pow_right₀ (by linarith : 1 ≤ log t) (by decide : 2 ≤ 10))

namespace HighScale
variable {t C A v : ℝ} (h : HighScale t C A)
include h

lemma one : 1 ≤ highWidth t := by linarith [h.large]
lemma pos : 0 < t := zero_lt_one.trans_le h.small.one
lemma width_le : highWidth t ≤ t :=
  (le_self_pow₀ h.one (by decide : 8 ≠ 0)).trans h.room

lemma moments (hv : t^5 ≤ v) (hl : v*(highWidth t)^40 ≤ t^100) :
    HighMoment (t^100) (highWidth t) v (highOrder t v) := by
  have hv' := (one_le_pow₀ h.small.one (n:=5)).trans hv
  have hw := h.one
  have hm := one_le_mul_of_one_le_of_one_le hw hv'
  refine ⟨h.large,one_le_pow₀ h.small.one,hv',Nat.cast_pos.mpr (Nat.floor_pos.mpr hm),
    Nat.floor_le (by linarith),?_⟩
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by decide : 30 ≤ 40))
    (by linarith)) hl

lemma ratio {Q : ℝ} (hQ : Q ≤ t^3) (hv : t^5 ≤ v) :
    highWidth t ^ 7 * (1+Q) ≤ v := by
  have ht := h.small.one
  calc
    _ ≤ highWidth t ^ 7 * (highWidth t * t^3) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans h.one) _)
      have hp := one_le_pow₀ ht (n:=3)
      nlinarith only [hQ,hp,h.large]
    _ = highWidth t ^ 8 * t^3 := by ring
    _ ≤ t*t^3 := mul_le_mul_of_nonneg_right h.room (by positivity)
    _ = t^4 := by ring
    _ ≤ v := (pow_le_pow_right₀ ht (by decide : 4 ≤ 5)).trans hv

set_option maxRecDepth 4096 in
lemma separate {k : ℝ} (hk : k ≤ t^100) :
    2*k*exp (-highWidth t) < 1 / (t^100)^3 := by
  have ht := h.pos
  rw [exp_neg,← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by positivity),one_mul]
  calc
    _ ≤ t * t^100 * (t^100)^3 := by
      have hlarge := h.small.large
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 2 ≤ t) (by positivity))) (by positivity)
    _ = t^401 := by ring
    _ < exp (highWidth t) := by
      rw [← exp_log (pow_pos ht 401),log_pow,exp_lt_exp]
      exact_mod_cast h.gap

end HighScale

end
end Sixteen
end

end
