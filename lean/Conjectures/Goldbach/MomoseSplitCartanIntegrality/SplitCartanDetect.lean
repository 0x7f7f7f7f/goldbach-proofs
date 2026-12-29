import Conjectures.Goldbach.MomoseSplitCartanIntegrality.InverseMoments
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeTests

-- SPDX-License-Identifier: Apache-2.0

/-!
Coleman-primitive non-vanishing detectors for the two Split-Cartan cusp divisors:
- Subcase A: `∑ w ∈ (nthRootsFinset p (u^p)).erase u, basePoint w` for `u = algebraMap ℚ_[ℓ] ℂ_[ℓ] T`
- Subcase B: `basePoint s₁ + basePoint s₂` for `s₁^p = s₂^p`, `s₁ ≠ s₂`, `‖s₁‖ ≤ ℓ⁻¹`
-/

section SplitCartanDetect

open PrincipalPart CuspOperators ColemanLog
open scoped Classical LaurentSeries TensorProduct

noncomputable section

namespace CuspZeros

variable {p ℓ c : ℕ} [hp : Fact p.Prime] [hℓp : Fact ℓ.Prime] {F : Set ℚ⸨X⸩}
    (h : Stable p F) (hF : HasPoles F c)

/-- Helper: `‖((n : ℂ_[ℓ]) + 1)⁻¹‖ ≤ 2 ^ n` using `OddPrimitive`'s bound lifted along `ℚ_[ℓ] → ℂ_[ℓ]`. -/
private theorem norm_inv_succ_complex_le (n : ℕ) :
    ‖((n : ℂ_[ℓ]) + 1)⁻¹‖ ≤ (2 : ℝ) ^ n := by
  have h1 := norm_algebraMap' ℂ_[ℓ] (((n : ℚ_[ℓ]) + 1)⁻¹)
  rw [map_inv₀, map_add, map_natCast, map_one] at h1
  rw [h1]
  have hn : ((n + 1 : ℕ) : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hpow : ℓ ^ multiplicity ℓ (n + 1) ≤ 2 ^ n :=
    (Nat.le_of_dvd (Nat.succ_pos n) (pow_multiplicity_dvd ℓ (n + 1))).trans
      (Nat.succ_le_of_lt n.lt_two_pow_self)
  rw [← Nat.cast_add_one, norm_inv, Padic.norm_eq_zpow_neg_valuation hn,
    Padic.valuation_natCast, zpow_neg, inv_inv, zpow_natCast]
  exact_mod_cast hpow

/-- For odd prime `p` and odd prime `ℓ`, any `p`-th root of unity `ζ ≠ 1` in `ℂ_[ℓ]`
satisfies `‖1 + ζ‖ = 1` (since `(1 + ζ) * ∑ (-ζ)^j = 1 - (-ζ)^p = 2`). -/
private theorem norm_one_add_root_eq_one (hℓ : 2 < ℓ) (hpodd : Odd p)
    {ζ : ℂ_[ℓ]} (hζp : ζ ^ p = 1) : ‖1 + ζ‖ = 1 := by
  have hnormζ : ‖ζ‖ = 1 := by
    have hpow : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζp, NormOneClass.norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero).ne hpow
    · exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' hpow
  have hle1 : ‖1 + ζ‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max 1 ζ).trans (by rw [NormOneClass.norm_one, hnormζ, max_self])
  have hsum_le : ‖∑ j ∈ Finset.range p, (-ζ) ^ j‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
    rw [norm_pow, norm_neg, hnormζ, one_pow]
  have hgeom : (∑ j ∈ Finset.range p, (-ζ) ^ j) * (1 + ζ) = (2 : ℂ_[ℓ]) := by
    have hmul := geom_sum_mul_neg (-ζ) p
    rw [sub_neg_eq_add, hpodd.neg_pow, hζp, sub_neg_eq_add] at hmul
    simpa only [one_add_one_eq_two] using hmul
  have h2 : ‖(2 : ℂ_[ℓ])‖ = 1 := by
    have hcop : Nat.Coprime 2 ℓ :=
      (Nat.coprime_primes Nat.prime_two hℓp.out).mpr (by omega)
    have hq : ‖(2 : ℚ_[ℓ])‖ = 1 := by
      simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p := ℓ)).mpr hcop.symm
    simpa only [map_ofNat] using (norm_algebraMap' ℂ_[ℓ] (2 : ℚ_[ℓ])).trans hq
  have hprod : ‖∑ j ∈ Finset.range p, (-ζ) ^ j‖ * ‖1 + ζ‖ = 1 := by
    rw [← norm_mul, hgeom, h2]
  have hge1 : 1 ≤ ‖1 + ζ‖ := by
    nlinarith [norm_nonneg (1 + ζ), norm_nonneg (∑ j ∈ Finset.range p, (-ζ) ^ j)]
  exact le_antisymm hle1 hge1

/-- Sum of `ColemanLog.primitive f` over all `p`-th roots of `u ^ p` equals
`ColemanLog.primitive (PrincipalPart.up p f) (u ^ p)`. -/
private theorem sum_nthRoots_primitive {f : ℕ → ℂ_[ℓ]} {B : ℝ} (hf : ∀ i, ‖f i‖ ≤ B)
    {u : ℂ_[ℓ]} (hu₀ : u ≠ 0) (hu : ‖u‖ < 1) :
    (∑ z ∈ Polynomial.nthRootsFinset p (u ^ p), ColemanLog.primitive f z) =
      ColemanLog.primitive (PrincipalPart.up p f) (u ^ p) := by
  have hp_pos : 0 < p := hp.out.pos
  have hup₀ : u ^ p ≠ 0 := pow_ne_zero p hu₀
  have hup_lt : ‖u ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hu hp.out.ne_zero
  have hsumm : ∀ z ∈ Polynomial.nthRootsFinset p (u ^ p), Summable (ColemanLog.term f z) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := YapNorm.root_lt_one hup_lt hp_pos hz
    exact ColemanLog.summable_term hf hz_lt
  unfold ColemanLog.primitive
  rw [← Summable.tsum_finsetSum hsumm]
  have hterm (n : ℕ) :
      (∑ z ∈ Polynomial.nthRootsFinset p (u ^ p), ColemanLog.term f z n) =
        if p ∣ (n + 1) then
          f n * (u ^ p) ^ ((n + 1) / p) / (((n + 1) / p : ℕ) : ℂ_[ℓ])
        else 0 := by
    simp only [ColemanLog.term, div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ColemanLog.sum_pow_roots hp_pos hup₀ (n + 1)]
    split_ifs with hd
    · obtain ⟨k, hk⟩ := hd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · omega
        · exact hpos
      have hdiv : (n + 1) / p = k := by rw [hk, Nat.mul_div_cancel_left _ hp_pos]
      rw [hdiv]
      have hcast : ((n : ℂ_[ℓ]) + 1) = (p : ℂ_[ℓ]) * (k : ℂ_[ℓ]) := by
        rw [← Nat.cast_add_one, hk, Nat.cast_mul]
      have hp_ne : (p : ℂ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      rw [hcast, mul_inv]
      field_simp [hp_ne]
    · simp
  simp_rw [hterm]
  have hinj : Function.Injective (PrincipalPart.upIndex p) := PrincipalPart.upIndex_injective p
  have hsupp : Function.support (fun n => if p ∣ (n + 1) then
      f n * (u ^ p) ^ ((n + 1) / p) / (((n + 1) / p : ℕ) : ℂ_[ℓ]) else 0) ⊆
      Set.range (PrincipalPart.upIndex p) := by
    intro n hn
    by_cases hd : p ∣ (n + 1)
    · obtain ⟨k, hk⟩ := CuspOperators.index_of_dvd hd
      exact ⟨k, hk.symm⟩
    · exact (hn (by simp [hd])).elim
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun k => ?_
  have hsucc : PrincipalPart.upIndex p k + 1 = p * (k + 1) := PrincipalPart.upIndex_succ p k
  have hdvd : p ∣ PrincipalPart.upIndex p k + 1 := ⟨k + 1, hsucc⟩
  have hdiv : (PrincipalPart.upIndex p k + 1) / p = k + 1 := by
    rw [hsucc, Nat.mul_div_cancel_left _ hp_pos]
  rw [ite_eq_left hdvd, hdiv, Nat.cast_add_one]
  rfl

/-- Norm bound for `OddPrimitive.primitive (up p b) (T ^ p)`: strictly smaller than `‖b 0‖ * ‖T‖`. -/
private theorem norm_up_primitive_lt (hℓ : 2 < ℓ) {b : ℕ → ℚ_[ℓ]}
    (hb0 : b 0 ≠ 0) (hmax : ∀ m, ‖b m‖ ≤ ‖b 0‖) {T : ℚ_[ℓ]} (hT₀ : T ≠ 0) (hT : ‖T‖ < 1) :
    ‖OddPrimitive.primitive (PrincipalPart.up p b) (T ^ p)‖ < ‖b 0‖ * ‖T‖ := by
  have hup_le : ∀ k, ‖PrincipalPart.up p b k‖ ≤ ‖b 0‖ := fun k => hmax _
  have hTp_lt : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT hp.out.ne_zero
  have h2Tp : 2 * ‖T ^ p‖ < 1 := by
    have h2 := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (T ^ p) 0).mp (by simpa using hTp_lt)
    rw [zero_sub, zpow_neg, zpow_one] at h2
    have hℓR : (2 : ℝ) < ℓ := by exact_mod_cast hℓ
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)).trans_lt ?_
    rw [mul_inv_lt_iff₀ (by linarith : (0 : ℝ) < ℓ), one_mul]
    exact hℓR
  have hbound : ‖OddPrimitive.primitive (PrincipalPart.up p b) (T ^ p)‖ ≤ ‖b 0‖ * ‖T ^ p‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
    refine (OddPrimitive.norm_term_le hup_le (T ^ p) k).trans ?_
    exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pow_le_one₀ (by positivity) h2Tp.le)
  refine hbound.trans_lt ?_
  rw [norm_pow]
  have hTpos : 0 < ‖T‖ := norm_pos_iff.mpr hT₀
  have hbpos : 0 < ‖b 0‖ := norm_pos_iff.mpr hb0
  have hpow_lt : ‖T‖ ^ p < ‖T‖ := by
    simpa only [pow_one] using pow_lt_pow_right_of_lt_one₀ hTpos hT hp.out.one_lt
  exact mul_lt_mul_of_pos_left hpow_lt hbpos

/-- Helper: disk point for a `p`-th root of `u ^ p`. -/
def rootDiskOf {u : ℂ_[ℓ]} (hu : ‖u‖ < 1)
    (z : ℂ_[ℓ]) (hz : z ∈ Polynomial.nthRootsFinset p (u ^ p)) : Disk ℓ :=
  ⟨z, YapNorm.root_lt_one (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu hp.out.ne_zero)
    hp.out.pos hz⟩

/-- Subcase A divisor on the `ℓ`-adic disk: the `p - 1` roots of `u ^ p` other than `u`. -/
def subcaseADivisor (p : ℕ) [hp : Fact p.Prime] {T : ℚ_[ℓ]} (hT : ‖T‖ < 1) :
    ColemanLog.Divisor ℓ :=
  let u : ℂ_[ℓ] := algebraMap ℚ_[ℓ] ℂ_[ℓ] T
  have hu : ‖u‖ < 1 := by rwa [norm_algebraMap']
  ∑ z ∈ ((Polynomial.nthRootsFinset p (u ^ p)).erase u).attach,
    basePoint (rootDiskOf (p := p) hu z.val (Finset.mem_of_mem_erase z.property))

/-- Subcase A detector: if `combo p s b (subcaseADivisor p hT)` pairs to zero with every
weight, then the Hecke operator `∑ w ∈ s, b w • h.word ℚ w` is zero. -/
theorem detect_combo_subcaseA (hℓ : 2 < ℓ) {T : ℚ_[ℓ]} (hT₀ : T ≠ 0) (hT : ‖T‖ < 1)
    (s : Finset Word) (b : Word → ℤ)
    (hz : ∀ v, diskPairing hF ℓ (combo p s b (subcaseADivisor p hT)) v = 0) :
    (∑ w ∈ s, b w • h.word ℚ w) = 0 := by
  apply LinearMap.ext
  intro η
  set ξ : orthogonal F ℚ := (∑ w ∈ s, b w • h.word ℚ w) η with hξ
  have hvan : ∀ w : Word,
      diskPairing hF ℓ (subcaseADivisor p hT) (1 ⊗ₜ[ℚ] h.word ℚ w ξ) = 0 := by
    intro w
    have he := hz (1 ⊗ₜ[ℚ] h.word ℚ w η)
    rwa [combo_pair h hF, LinearMap.baseChange_tmul, commute_combo] at he
  by_contra hξne
  let a : Word → ℕ → ℚ_[ℓ] := fun w =>
    (h.word ℚ_[ℓ] w (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ))).val
  have hnext (w : Word) (q : Nat.Primes) : ∃ v, a v = primeSeq p q.val (a w) := by
    refine ⟨w ++ [q], ?_⟩
    exact congrArg (fun f : Module.End ℚ_[ℓ] (orthogonal F ℚ_[ℓ]) => (f _).val)
      (h.word_append ℚ_[ℓ] w [q])
  have ha0_ne : ∃ n, a [] n ≠ 0 := by
    have hex : ∃ n, ξ.val n ≠ 0 := by
      by_contra! hall
      exact hξne (Subtype.ext (funext hall))
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    change (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)).val n ≠ 0
    have hseq := sequence_one ℚ_[ℓ] ξ n
    change (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)).val n = (ξ.val n : ℚ_[ℓ]) at hseq
    rw [hseq]
    exact Rat.cast_ne_zero.mpr hn
  have hbd : ∃ C : ℝ, ∀ n, ‖a [] n‖ ≤ C :=
    hF.bounded (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)).property
  obtain ⟨w₀, hw₀_ne, hw₀_max⟩ :=
    OddPrimitive.exists_first_of_prime_closed hp.out a hnext [] ha0_ne hbd
  have hw0_van := hvan w₀
  let u : ℂ_[ℓ] := algebraMap ℚ_[ℓ] ℂ_[ℓ] T
  have hu₀ : u ≠ 0 := (map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr hT₀
  have hu : ‖u‖ < 1 := by rwa [norm_algebraMap']
  have hseq_eq : CuspOperators.sequence F ℂ_[ℓ] (1 ⊗ₜ[ℚ] h.word ℚ w₀ ξ) =
      fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i) := by
    funext i
    rw [sequence_one]
    have h1 := h.sequence_word (K := ℚ_[ℓ]) w₀ (1 ⊗ₜ[ℚ] ξ)
    have h2 : a w₀ i = CuspOperators.sequence F ℚ_[ℓ] ((h.word ℚ w₀).baseChange ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)) i := by
      rw [h1]
    rw [h2, LinearMap.baseChange_tmul, sequence_one, map_ratCast]
  have hpair_sum :
      diskPairing hF ℓ (subcaseADivisor p hT) (1 ⊗ₜ[ℚ] h.word ℚ w₀ ξ) =
        ∑ z ∈ (Polynomial.nthRootsFinset p (u ^ p)).erase u,
          ColemanLog.primitive (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)) z := by
    unfold subcaseADivisor
    rw [map_sum, LinearMap.sum_apply]
    have hcongr : (∑ z ∈ ((Polynomial.nthRootsFinset p (u ^ p)).erase u).attach,
        diskPairing hF ℓ (basePoint (rootDiskOf (p := p) hu z.val
          (Finset.mem_of_mem_erase z.property))) (1 ⊗ₜ[ℚ] h.word ℚ w₀ ξ)) =
        ∑ z ∈ ((Polynomial.nthRootsFinset p (u ^ p)).erase u).attach,
          ColemanLog.primitive (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)) z.val := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [base_pair, hseq_eq]
      rfl
    rw [hcongr]
    exact Finset.sum_attach ((Polynomial.nthRootsFinset p (u ^ p)).erase u) _
  rw [hpair_sum] at hw0_van
  have hu_mem : u ∈ Polynomial.nthRootsFinset p (u ^ p) :=
    (Polynomial.mem_nthRootsFinset hp.out.pos _).mpr rfl
  have hsplit := Finset.add_sum_erase (Polynomial.nthRootsFinset p (u ^ p))
    (fun z => ColemanLog.primitive (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)) z) hu_mem
  rw [hw0_van, add_zero] at hsplit
  have hfb : ∀ i, ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)‖ ≤ ‖a w₀ 0‖ := fun i => by
    rw [norm_algebraMap']
    exact hw₀_max i
  have hsum_eq := sum_nthRoots_primitive (p := p) hfb hu₀ hu
  have heq_prim :
      ColemanLog.primitive (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)) u =
        ColemanLog.primitive (PrincipalPart.up p (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)))
          (u ^ p) := hsplit.trans hsum_eq
  have hup_comm : PrincipalPart.up p (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i)) =
      fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (PrincipalPart.up p (a w₀) i) := rfl
  rw [hup_comm, ← map_pow] at heq_prim
  have hTp_lt : ‖T ^ p‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hT hp.out.ne_zero
  have hL := ColemanLog.primitive_embed (OddPrimitive.summable_term hℓ hw₀_max hT)
  have hR := ColemanLog.primitive_embed (OddPrimitive.summable_term (a := PrincipalPart.up p (a w₀))
    hℓ (fun k => hw₀_max (PrincipalPart.upIndex p k)) hTp_lt)
  rw [hL, hR] at heq_prim
  have hpadic := (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective heq_prim
  have hnormL := OddPrimitive.norm_primitive_of_max hℓ hw₀_ne hw₀_max hT
  have hnormR := norm_up_primitive_lt (p := p) hℓ hw₀_ne hw₀_max hT₀ hT
  rw [← hpadic, hnormL] at hnormR
  exact lt_irrefl _ hnormR

/-- Subcase B non-vanishing on a pair of `p`-th roots `{s₁, s₂}` with `‖s₁‖ ≤ ℓ⁻¹` and `2 < ℓ`. -/
private theorem primitive_pair_ne_zero (hℓ : 2 < ℓ) (hpodd : Odd p)
    {b : ℕ → ℚ_[ℓ]} (hb0 : b 0 ≠ 0) (hmax : ∀ m, ‖b m‖ ≤ ‖b 0‖)
    {s₁ s₂ : ℂ_[ℓ]} (hs₁₀ : s₁ ≠ 0) (hs₁ : ‖s₁‖ ≤ (ℓ : ℝ)⁻¹)
    (hpow : s₁ ^ p = s₂ ^ p) :
    ColemanLog.primitive (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (b i)) s₁ +
      ColemanLog.primitive (fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (b i)) s₂ ≠ 0 := by
  let f : ℕ → ℂ_[ℓ] := fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (b i)
  have hf_le : ∀ m, ‖f m‖ ≤ ‖f 0‖ := fun m => by
    simp only [f, norm_algebraMap']
    exact hmax m
  have hf0 : f 0 ≠ 0 := (map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr hb0
  let ζ : ℂ_[ℓ] := s₂ / s₁
  have hζ_mul : s₂ = ζ * s₁ := (div_mul_cancel₀ s₂ hs₁₀).symm
  have hζp : ζ ^ p = 1 := by
    rw [div_pow, ← hpow, div_self (pow_ne_zero p hs₁₀)]
  have hζ_norm : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζp, NormOneClass.norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero).ne h1
    · exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' h1
  have h1ζ : ‖1 + ζ‖ = 1 := norm_one_add_root_eq_one hℓ hpodd hζp
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.out.pos
  have hs₁_lt : ‖s₁‖ < 1 := hs₁.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hℓp.out.one_lt))
  have hs₂_lt : ‖s₂‖ < 1 := by
    rw [hζ_mul, norm_mul, hζ_norm, one_mul]
    exact hs₁_lt
  have h2s₁ : 2 * ‖s₁‖ < 1 := by
    have hℓR : (2 : ℝ) < ℓ := by exact_mod_cast hℓ
    refine (mul_le_mul_of_nonneg_left hs₁ (by norm_num : (0 : ℝ) ≤ 2)).trans_lt ?_
    rw [mul_inv_lt_iff₀ hℓ_pos, one_mul]
    exact hℓR
  have hsum1 := ColemanLog.summable_term hf_le hs₁_lt
  have hsum2 := ColemanLog.summable_term hf_le hs₂_lt
  unfold ColemanLog.primitive
  rw [← hsum1.tsum_add hsum2]
  have hcomb (n : ℕ) :
      ColemanLog.term f s₁ n + ColemanLog.term f s₂ n =
        f n * (1 + ζ ^ (n + 1)) * s₁ ^ (n + 1) / ((n : ℂ_[ℓ]) + 1) := by
    simp only [ColemanLog.term, hζ_mul, mul_pow]
    ring
  have hmain : ‖ColemanLog.term f s₁ 0 + ColemanLog.term f s₂ 0‖ = ‖f 0‖ * ‖s₁‖ := by
    rw [hcomb 0]
    simp only [pow_one, Nat.cast_zero, zero_add, div_one, norm_mul, h1ζ, mul_one]
  have htail : ‖∑' n : ℕ, (ColemanLog.term f s₁ (n + 1) + ColemanLog.term f s₂ (n + 1))‖ <
      ‖f 0‖ * ‖s₁‖ := by
    have hpos : 0 < ‖f 0‖ * ‖s₁‖ := mul_pos (norm_pos_iff.mpr hf0) (norm_pos_iff.mpr hs₁₀)
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_right hpos h2s₁)
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
    rw [hcomb (n + 1), div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
    have h1ζk : ‖1 + ζ ^ (n + 1 + 1)‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max 1 _).trans
        (by rw [NormOneClass.norm_one, norm_pow, hζ_norm, one_pow, max_self])
    have h1 : ‖f (n + 1)‖ * ‖1 + ζ ^ (n + 1 + 1)‖ ≤ ‖f 0‖ :=
      (mul_le_of_le_one_right (norm_nonneg _) h1ζk).trans (hf_le _)
    have h2 := norm_inv_succ_complex_le (ℓ := ℓ) (n + 1)
    have h3 : ‖f (n + 1)‖ * ‖1 + ζ ^ (n + 1 + 1)‖ * ‖s₁‖ ^ (n + 1 + 1) *
        ‖(((n + 1 : ℕ) : ℂ_[ℓ]) + 1)⁻¹‖ ≤ ‖f 0‖ * ‖s₁‖ ^ (n + 1 + 1) * (2 : ℝ) ^ (n + 1) := by
      have hm1 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg s₁) (n + 1 + 1))
      exact mul_le_mul hm1 h2 (norm_nonneg _) (by positivity)
    refine h3.trans ?_
    have heq : ‖f 0‖ * ‖s₁‖ ^ (n + 1 + 1) * (2 : ℝ) ^ (n + 1) =
        ‖f 0‖ * ‖s₁‖ * (2 * ‖s₁‖) ^ (n + 1) := by
      rw [pow_succ', mul_pow]
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) h2s₁.le (Nat.succ_ne_zero n)) hpos.le
  rw [(hsum1.add hsum2).tsum_eq_zero_add]
  intro hzero
  have hnorm_eq :
      ‖(ColemanLog.term f s₁ 0 + ColemanLog.term f s₂ 0) +
        ∑' n : ℕ, (ColemanLog.term f s₁ (n + 1) + ColemanLog.term f s₂ (n + 1))‖ =
      ‖f 0‖ * ‖s₁‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hmain]; exact htail.ne'),
      hmain, max_eq_left htail.le]
  rw [hzero, norm_zero] at hnorm_eq
  exact (mul_pos (norm_pos_iff.mpr hf0) (norm_pos_iff.mpr hs₁₀)).ne hnorm_eq

/-- Subcase B detector: if `combo p s b (basePoint z₁ + basePoint z₂)` pairs to zero with
every weight, where `z₁.val ^ p = z₂.val ^ p`, `z₁.val ≠ 0`, `‖z₁.val‖ ≤ ℓ⁻¹`, `2 < ℓ`,
then `∑ w ∈ s, b w • h.word ℚ w = 0`. -/
theorem detect_combo_subcaseB (hℓ : 2 < ℓ) (hpodd : Odd p)
    {z₁ z₂ : Disk ℓ} (hz₁₀ : z₁.val ≠ 0) (hz₁ : ‖z₁.val‖ ≤ (ℓ : ℝ)⁻¹)
    (hpow : z₁.val ^ p = z₂.val ^ p)
    (s : Finset Word) (b : Word → ℤ)
    (hz : ∀ v, diskPairing hF ℓ (combo p s b (basePoint z₁ + basePoint z₂)) v = 0) :
    (∑ w ∈ s, b w • h.word ℚ w) = 0 := by
  apply LinearMap.ext
  intro η
  set ξ : orthogonal F ℚ := (∑ w ∈ s, b w • h.word ℚ w) η with hξ
  have hvan : ∀ w : Word,
      diskPairing hF ℓ (basePoint z₁ + basePoint z₂) (1 ⊗ₜ[ℚ] h.word ℚ w ξ) = 0 := by
    intro w
    have he := hz (1 ⊗ₜ[ℚ] h.word ℚ w η)
    rwa [combo_pair h hF, LinearMap.baseChange_tmul, commute_combo] at he
  by_contra hξne
  let a : Word → ℕ → ℚ_[ℓ] := fun w =>
    (h.word ℚ_[ℓ] w (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ))).val
  have hnext (w : Word) (q : Nat.Primes) : ∃ v, a v = primeSeq p q.val (a w) := by
    refine ⟨w ++ [q], ?_⟩
    exact congrArg (fun f : Module.End ℚ_[ℓ] (orthogonal F ℚ_[ℓ]) => (f _).val)
      (h.word_append ℚ_[ℓ] w [q])
  have ha0_ne : ∃ n, a [] n ≠ 0 := by
    have hex : ∃ n, ξ.val n ≠ 0 := by
      by_contra! hall
      exact hξne (Subtype.ext (funext hall))
    obtain ⟨n, hn⟩ := hex
    refine ⟨n, ?_⟩
    change (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)).val n ≠ 0
    have hseq := sequence_one ℚ_[ℓ] ξ n
    change (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)).val n = (ξ.val n : ℚ_[ℓ]) at hseq
    rw [hseq]
    exact Rat.cast_ne_zero.mpr hn
  have hbd : ∃ C : ℝ, ∀ n, ‖a [] n‖ ≤ C :=
    hF.bounded (PrincipalPart.baseChange F ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)).property
  obtain ⟨w₀, hw₀_ne, hw₀_max⟩ :=
    OddPrimitive.exists_first_of_prime_closed hp.out a hnext [] ha0_ne hbd
  have hw0_van := hvan w₀
  rw [map_add, LinearMap.add_apply, base_pair, base_pair] at hw0_van
  have hseq_eq : CuspOperators.sequence F ℂ_[ℓ] (1 ⊗ₜ[ℚ] h.word ℚ w₀ ξ) =
      fun i => algebraMap ℚ_[ℓ] ℂ_[ℓ] (a w₀ i) := by
    funext i
    rw [sequence_one]
    have h1 := h.sequence_word (K := ℚ_[ℓ]) w₀ (1 ⊗ₜ[ℚ] ξ)
    have h2 : a w₀ i = CuspOperators.sequence F ℚ_[ℓ] ((h.word ℚ w₀).baseChange ℚ_[ℓ] (1 ⊗ₜ[ℚ] ξ)) i := by
      rw [h1]
    rw [h2, LinearMap.baseChange_tmul, sequence_one, map_ratCast]
  rw [hseq_eq] at hw0_van
  exact primitive_pair_ne_zero (p := p) hℓ hpodd hw₀_ne hw₀_max hz₁₀ hz₁ hpow hw0_van

end CuspZeros

end

end SplitCartanDetect
