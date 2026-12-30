import Conjectures.Bsd.PortErStripZeroFree.L017
import Conjectures.Bsd.PortErStripZeroFree.L020
import Conjectures.Bsd.PortErStripZeroFree.L035
import Conjectures.Bsd.PortErStripZeroFree.L049
import Conjectures.Bsd.PortErStripZeroFree.L051

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- ArtinReciprocity/DirichletRayClassCharacters.lean
section
namespace GaussianFoundations.Artin
open NumberField Ideal Statement Filter Topology Complex
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem Ray.exists_parity {ψ : Ideal (𝓞 F) → ℂ} (h : Ray r ψ) : ∃ n : InfinitePlace F → ℤ, (∀ v, v.IsComplex → n v = 0) ∧
    ∀ a : 𝓞 F, (r : 𝓞 F) ∣ a - 1 → ψ (span {a}) = ∏ v : InfinitePlace F, (v.embedding a / v (a : F)) ^ n v := by
  let pl (φ : F →+* ℝ) := InfinitePlace.mk (ofRealHom.comp φ)
  have real (φ : F →+* ℝ) : ComplexEmbedding.IsReal (ofRealHom.comp φ) := RingHom.ext fun _ => conj_ofReal _
  choose t d p using fun v : InfinitePlace F =>
    exists_signs (F := F) h.one_lt.le (fun φ => if pl φ = v then -1 else 1) fun φ => by split_ifs <;> simp
  have one (v) (c : v.IsComplex) : ψ (span {t v}) = 1 := h.ray (d v) fun φ => by
    simpa [show pl φ ≠ v from fun e => InfinitePlace.not_isReal_iff_isComplex.2 c ⟨_, real φ, e⟩] using p v φ
  have mul {a b : 𝓞 F} (c : (r : 𝓞 F) ∣ a - 1) (d : (r : 𝓞 F) ∣ b - 1) :
      (r : 𝓞 F) ∣ a * b - 1 ∧ ψ (span {a * b}) = ψ (span {a}) * ψ (span {b}) :=
    ⟨by simpa using dvd_mul_sub_mul c d, by rw [← h.mul (away_span c) (away_span d), span_singleton_mul_span_singleton]⟩
  refine ⟨fun v => if ψ (span {t v}) = 1 then 0 else 1, fun v c => ite_eq_left (one v c), fun a da => ?_⟩
  have a0 := (away_span da).ne_zero h.one_lt
  have k (S : Finset (InfinitePlace F)) : (r : 𝓞 F) ∣ ∏ v ∈ S, t v - 1 ∧ ψ (span {∏ v ∈ S, t v}) = ∏ v ∈ S, ψ (span {t v}) := by
    induction S using Finset.cons_induction with
    | empty => simp [h.top]
    | cons v S _ ih => rw [Finset.prod_cons, Finset.prod_cons, ← ih.2]; exact mul (d v) ih.1
  let S : Finset (InfinitePlace F) := {v | (v.embedding a).re < 0}
  rw [h.congr (b := ∏ v ∈ S, t v) (away_span da) (by simpa using (k S).1.sub da), (k S).2, Finset.prod_filter]
  · refine Finset.prod_congr rfl fun v _ => ?_
    by_cases e : ψ (span {t v}) = 1
    · simp [e]
    have m := mul (d v) (d v)
    have m := (mul_self_eq_one_iff.1 (m.2.symm.trans (h.ray m.1 (by simpa [sq] using pos_sq ((away_span (d v)).ne_zero h.one_lt))))).resolve_left e
    have hv := InfinitePlace.not_isComplex_iff_isReal.1 (mt (one v) e)
    have z := (map_ne_zero (InfinitePlace.embedding_of_isReal hv)).2 a0
    simp only [e, ite_false, zpow_one, ← InfinitePlace.embedding_of_isReal_apply hv, ← InfinitePlace.norm_embedding_of_isReal hv, ofReal_re]
    generalize InfinitePlace.embedding_of_isReal hv a = x at z
    split_ifs with l
    · simp [m, abs_of_neg l, z]
    · simp [abs_of_nonneg (not_lt.1 l), z]
  intro φ
  have := Finset.prod_pos (s := S) fun v _ => p v φ
  have m : pl φ ∈ S ↔ φ a < 0 := by simp [S, pl, InfinitePlace.embedding_mk_eq_of_isReal (real φ)]
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq, m] at this
  simp only [map_mul, map_prod]
  split_ifs at this with l
  · exact mul_pos_of_neg_of_neg l (by linarith)
  · exact mul_pos ((not_lt.1 l).lt_of_ne' ((map_ne_zero φ).2 a0)) (by linarith)

theorem Ray.exists_hecke {ψ : Ideal (𝓞 F) → ℂ} (h : Ray r ψ) : ∃ H : Hecke F, H.t = 0 ∧ H.Radial ∧
    (∀ 𝔞, IsCoprime 𝔞 H.𝔪 ↔ Away r 𝔞) ∧ ∀ 𝔞, Away r 𝔞 → H.χ 𝔞 = ψ 𝔞 := by
  obtain ⟨n, rad, e⟩ := h.exists_parity
  refine ⟨⟨⟨⟨fun 𝔞 => if Away r 𝔞 then ψ 𝔞 else 0, ite_eq_right fun k => k.ne_bot h.one_lt rfl⟩, by simp [away_top, h.top], fun 𝔞 𝔟 => ?_⟩,
    span {(r : 𝓞 F)}, by simpa using h.one_lt.ne_bot, fun 𝔞 _ c => ?_, fun 𝔞 c => ite_eq_right (mt away_iff_isCoprime.1 c), 0, n,
    fun a _ m => ?_⟩, rfl, rad, fun _ => away_iff_isCoprime.symm, fun _ k => ite_eq_left k⟩
  · by_cases a : Away r 𝔞 <;> by_cases b : Away r 𝔟 <;> simp [away_mul, a, b, h.mul]
  · have k := away_iff_isCoprime.2 c
    have : Finite h.range := h.finite
    simpa [k] using (h.range.subtype.isOfFinOrder ((Units.coeHom _).isOfFinOrder (isOfFinOrder_of_finite (h.isUnit ⟨_, 𝔞, k, rfl⟩).unit))).norm_eq_one
  · have d := mem_span_singleton.1 m
    simpa [away_span d] using e a d

set_option maxHeartbeats 2400000 in
theorem tendsto_mangoldt (ψ : Hecke F) :
    Tendsto (fun σ : ℝ => (σ - 1) * LSeries ψ.mangoldt σ) (𝓝[>] 1) (𝓝 (if ψ.IsPower 0 then 1 else 0)) := by
  obtain ⟨m, τ, E, h⟩ := ψ.exists_E
  have an := h.mild.1.analyticAt 1
  have lim {f : ℂ → ℂ} (c : ContinuousAt f 1) : Tendsto (fun σ : ℝ => (σ - 1) * f σ) (𝓝[>] 1) (𝓝 0) := by
    simpa [Function.comp_def] using
      (((continuousAt_id.sub_const 1).mul c).comp (continuous_ofReal.tendsto 1)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have pole : Tendsto (fun σ : ℝ => (σ - 1) * (m / (σ - τ * I - 1))) (𝓝[>] 1) (𝓝 (if ψ.IsPower 0 then 1 else 0)) := by
    obtain rfl | z := eq_or_ne τ 0
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ (l : 1 < σ) => ?_)
      have : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (mod_cast l.ne')
      obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le <;> simp [h.isPower_iff, this]
    simpa [h.isPower_iff, z] using lim (f := fun s => m / (s - τ * I - 1)) (continuousAt_const.div (by fun_prop) (by simpa))
  refine (sub_zero (_ : ℂ) ▸ pole.sub (lim (f := logDeriv E) (an.deriv.div an (h.ne_zero le_rfl)).continuousAt)).congr' ?_
  exact eventually_nhdsWithin_of_forall fun σ l => by simp only [h.logDeriv_eq (s := σ) l]; ring

theorem Ray.exists_prime {B : Type*} [CommMonoid B] {ψ : Ideal (𝓞 F) → B} (h : Ray r ψ) {𝔞 : Ideal (𝓞 F)} (k : Away r 𝔞) (N : ℕ) :
    ∃ 𝔮 : Ideal (𝓞 F), 𝔮.absNorm.Prime ∧ N < 𝔮.absNorm ∧ Away r 𝔮 ∧ ψ 𝔮 = ψ 𝔞 := by
  by_contra! no
  have : Finite h.range := h.finite
  let f (𝔟 : Ideal (𝓞 F)) : h.rangeˣ := if k : Away r 𝔟 then (h.isUnit ⟨_, 𝔟, k, rfl⟩).unit else 1
  have val {𝔟} (k : Away r 𝔟) : (f 𝔟).1.1 = ψ 𝔟 := by simp [f, k]
  have hf : Ray r f := ⟨h.one_lt, fun a b => by ext; simp [val, a, b, a.mul b, h.mul], fun d p => by ext; simp [val (away_span d), h.ray d p]⟩
  choose H _ _ c e using fun χ : AddChar (Additive h.rangeˣ) ℂ => Ray.exists_hecke (ψ := fun 𝔟 => χ (.ofMul (f 𝔟))) (r := r)
    ⟨h.one_lt, fun a b => by simp [hf.mul a b, χ.map_add_eq_mul], fun d p => by simp [hf.ray d p]⟩
  have triv (χ) : (H χ).IsPower 0 ↔ χ = 0 := by
    simp +contextual only [Hecke.IsPower, c, e, cpow_zero, AddChar.eq_zero_iff]
    refine ⟨fun z x => ?_, fun z _ _ _ => z _⟩
    obtain ⟨𝔟, k, e⟩ := x.toMul.1.2
    simpa [Units.ext (Subtype.ext ((val k).trans e))] using z 𝔟 (Away.ne_bot k h.one_lt) k
  let a : ℕ → ℂ := ∑ χ : AddChar _ ℂ, χ (-.ofMul (f 𝔞)) • (H χ).mangoldt
  have one : Tendsto (fun σ : ℝ => (σ - 1) * LSeries a σ) (𝓝[>] 1) (𝓝 1) := by
    have := tendsto_finsetSum Finset.univ fun χ _ => (tendsto_mangoldt (H χ)).const_mul (χ (-.ofMul (f 𝔞)))
    simp only [triv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddChar.zero_apply] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun σ l => ?_)
    simp only [a, LSeries_sum fun χ _ => ((H χ).summable_mangoldt (s := σ) l).smul _, LSeries_smul, Finset.mul_sum, mul_left_comm]
  have zero (p : ℕ) (hp : p.Prime) (l : N < p) : a p = 0 := by
    simp only [a, Finset.sum_apply, Pi.smul_apply, Hecke.mangoldt_prime _ hp, Hecke.coeff, smul_eq_mul, mul_left_comm _ (Real.log p : ℂ)]
    rw [← Finset.mul_sum]; simp only [Finset.mul_sum (Hecke.ofNorm F p)]
    rw [Finset.sum_comm, Finset.sum_eq_zero, mul_zero]
    intro 𝔮 m
    obtain rfl := Hecke.mem_ofNorm.1 m
    by_cases w : Away r 𝔮
    · simp only [e _ _ w, ← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_zero_iff_ne_zero, ne_eq, neg_add_eq_zero]
      exact fun e => no 𝔮 hp l w (by rw [← val w, ← val k, Additive.ofMul.injective e])
    · simp [Hecke.eq_zero _ 𝔮 (mt (c _ _).1 w)]
  have sum : Summable fun n => ‖LSeries.term a 1 n‖ := by
    refine ((ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)).mul_left
      (∑ χ : AddChar (Additive h.rangeˣ) ℂ, (Module.finrank ℚ F : ℝ))).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop N] with n l
    rw [norm_norm, LSeries.term_of_ne_zero l.ne_bot, cpow_one, norm_div, Complex.norm_natCast, ← mul_div_assoc]
    gcongr; split_ifs with p
    · simp [zero n p l]
    simp only [a, Finset.sum_apply, Finset.sum_mul]
    exact norm_sum_le_of_le _ fun χ _ => by simpa [mul_comm, Subsingleton.eq_zero (α := ZMod 1)] using (H χ).norm_mangoldt n
  refine one_ne_zero (tendsto_nhds_unique one (Tendsto.zero_mul_isBoundedUnder_le
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ⟨∑' n, ‖LSeries.term a 1 n‖, eventually_map.2 ?_⟩))
  exact eventually_nhdsWithin_of_forall fun σ l => tsum_of_norm_bounded sum.hasSum (LSeries.norm_term_le_of_re_le_re _ (le_of_lt l))

end GaussianFoundations.Artin
end

-- ArtinReciprocity/ProductOfPrimes.lean
section
namespace GaussianFoundations.Artin
open NumberField Ideal Filter

theorem frequently_roots {ι : Type} [Finite ι] {n : ℕ} (hn : 0 < n) (N D k : ι → ℕ) (hN : ∀ i, 0 < N i) (hD : ∀ i, 0 < D i) :
    ∃ᶠ ℓ in atTop, ℓ.Prime ∧ ∃ c : ZMod ℓ, IsPrimitiveRoot c n ∧ ∀ i, ∃ a, N i * a ^ D i = c ^ k i := by
  obtain ⟨T, _, _, ζ, β, hζ, hβ⟩ : ∃ (T : Type) (_ : Field T) (_ : NumberField T) (ζ : 𝓞 T) (β : ι → 𝓞 T),
      IsPrimitiveRoot ζ n ∧ ∀ i, β i ^ D i = N i * ζ ^ k i := by
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n hn.ne'⟩
    choose β hβ using fun i => IsAlgClosed.exists_pow_nat_eq (N i * ζ ^ k i) (hD i)
    have int (i) : IsIntegral ℤ (β i) := .of_pow (hD i) (by simpa [hβ] using ((hζ.isIntegral hn).pow (k i)).nsmul (N i))
    let T := IntermediateField.adjoin ℚ (insert ζ (Set.range β))
    have : NumberField T := { to_finiteDimensional := IntermediateField.finiteDimensional_adjoin <| by
                                rintro _ (rfl | ⟨i, rfl⟩); exacts [(hζ.isIntegral hn).tower_top, (int i).tower_top] }
    let j := (algebraMap T ℂ).comp (algebraMap (𝓞 T) T)
    have inj : Function.Injective j := Subtype.val_injective.comp RingOfIntegers.coe_injective
    have lift {x} (m : x ∈ insert ζ (Set.range β)) (h : IsIntegral ℤ x) : ∃ y, j y = x :=
      ⟨⟨⟨x, IntermediateField.subset_adjoin _ _ m⟩, (isIntegral_algebraMap_iff (B := ℂ)).1 h⟩, rfl⟩
    obtain ⟨z, hz⟩ := lift (.inl rfl) (hζ.isIntegral hn)
    choose b hb using fun i => lift (.inr ⟨i, rfl⟩) (int i)
    exact ⟨T, _, this, z, b, .of_map_of_injective (hz ▸ hζ) inj, fun i => inj (by simp [hz, hb, hβ])⟩
  refine frequently_atTop.2 fun B => ?_
  obtain ⟨C, hC⟩ := Finite.exists_le N
  obtain ⟨𝔮, p, l, -⟩ := (ray_absNorm (F := T) one_lt_two).exists_prime away_top (B + C + n)
  have := isMaximal_of_prime p
  have := Fact.mk p
  let := Fintype.ofFinite (𝓞 T ⧸ 𝔮)
  have j : 𝓞 T →+* ZMod 𝔮.absNorm := (ZMod.ringEquivOfPrime (𝓞 T ⧸ 𝔮) p (Fintype.card_eq_nat_card.trans (Ideal.absNorm_eq_natCard 𝔮).symm)).symm.toRingHom.comp (Ideal.Quotient.mk 𝔮)
  have nz {m : ℕ} (a : 0 < m) (b : m < 𝔮.absNorm) := mt (ZMod.natCast_eq_zero_iff ..).1 (Nat.not_dvd_of_pos_of_lt a b)
  have := NeZero.mk (nz hn (by omega))
  refine ⟨_, by omega, p, (j ζ)⁻¹, .inv (Polynomial.isRoot_cyclotomic_iff.1 ?_), fun i => ⟨(j (β i))⁻¹, ?_⟩⟩
  · simpa using (hζ.isRoot_cyclotomic hn).map (f := j)
  · rw [inv_pow, ← map_pow, hβ, map_mul, map_natCast, mul_inv, mul_inv_cancel_left₀ (nz (hN i) (by grind)), map_pow, inv_pow]

variable {F K B : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [CommMonoid B] {r : ℕ}
  {f : Ideal (𝓞 F) → Gal(K/F)} {ψ : Ideal (𝓞 F) → B} (hf : IsFrob r f) (hψ : Ray r ψ)
include hf hψ

theorem cross {M n : ℕ} [NeZero M] (hn : 0 < n) {g : Gal(K/F)} {c : ZMod M} (hc : IsPrimitiveRoot c n) (hg : g ^ n = 1) :
    ∃ S : Submonoid (Ideal (𝓞 F)), (∃ D > 0, ∀ 𝔞, 𝔞 ^ D ∈ S) ∧
      (∀ p (k : ℕ), p.IsMaximal → Away r p → f p = g ^ k → p.absNorm = c ^ k → p ∈ S) ∧
      ∀ 𝔞 ∈ S, ∀ k ℓ : ℕ, 0 < ℓ → Away r 𝔞 → Away ℓ 𝔞 → 𝔞.absNorm = c ^ k →
        ∃ q, q.IsMaximal ∧ Away r q ∧ f q = g ^ k ∧ ψ q = ψ 𝔞 ∧ (q.absNorm : ZMod ℓ) = 𝔞.absNorm := by
  obtain ⟨E, _, _, _, hE⟩ := hf.exists_field (.powers (g, c))
  have away {𝔞 : Ideal (𝓞 F)} {k : ℕ} (e : 𝔞.absNorm = c ^ k) : Away M 𝔞 := (ZMod.isUnit_iff_coprime ..).1 (e ▸ (hc.isUnit hn.ne').pow k)
  refine ⟨MonoidHom.mrange (relNorm (𝓞 F) (S := 𝓞 E)), ⟨_, Module.finrank_pos, fun 𝔞 => ⟨_, relNorm_algebraMap _ 𝔞⟩⟩,
    fun p k m a e e' => ((hE p m a (away e')).1 ⟨k, by simp [e, e']⟩).imp fun _ => And.right, ?_⟩
  rintro _ ⟨𝔞, rfl⟩ k ℓ pos a b e
  have h := (hψ.relNorm E).mono (dvd_mul_right r (M * ℓ)) (mul_pos hψ.one_lt.pos (mul_pos (NeZero.pos M) pos))
  obtain ⟨𝔮, p, -, w, eq⟩ := (h.prod (ray_absNorm h.one_lt)).exists_prime ((away_relNorm (F := F)).1 (a.mul_right ((away e).mul_right b))) 0
  have m := isMaximal_of_prime p
  rw [Prod.mk.injEq, ZMod.natCast_eq_natCast_iff, ← absNorm_relNorm (𝓞 F) _ 𝔞] at eq
  rw [← absNorm_relNorm (𝓞 F) _ 𝔮] at eq p
  have w := ((away_relNorm (F := F)).2 w).dvd (dvd_mul_right ..)
  have e := ((ZMod.natCast_eq_natCast_iff ..).2 (eq.2.of_mul_left _ |>.of_mul_right _)).trans e
  refine ⟨_, isMaximal_of_prime p, w, ?_, eq.1, (ZMod.natCast_eq_natCast_iff ..).2 (eq.2.of_mul_left _ |>.of_mul_left _)⟩
  obtain ⟨i, hi⟩ := (hE _ (isMaximal_of_prime p) w (away e)).2 ⟨𝔮, m, rfl⟩
  simp only [Prod.pow_mk, Prod.mk.injEq, e, (hc.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq, ← hc.eq_orderOf] at hi
  exact hi.1.symm.trans (pow_eq_pow_of_modEq hi.2 hg)

theorem move {p : Ideal (𝓞 F)} (m : p.IsMaximal) (w : Away r p) : ∃ D > 0, ∀ᶠ ℓ in atTop, ℓ.Prime → ∀ a : ZMod ℓ,
    IsUnit (p.absNorm * a ^ D) → ∃ q, q.IsMaximal ∧ Away r q ∧ f q = f p ∧ ψ q = ψ p ∧ q.absNorm = p.absNorm * a ^ D := by
  have l : 1 < p.absNorm := HeightOneSpectrum.one_lt_absNorm ⟨p, inferInstance, NeZero.ne _⟩
  obtain ⟨n, hn, hg⟩ := (isOfFinOrder_of_finite (f p)).exists_pow_eq_one
  obtain ⟨M, _, hc⟩ : ∃ M, NeZero M ∧ IsPrimitiveRoot (p.absNorm : ZMod M) n := by
    have pos {i} (h : 0 < i) := Nat.sub_pos_of_lt (Nat.one_lt_pow h.ne' l)
    have k (M i) : (p.absNorm : ZMod M) ^ i = 1 ↔ M ∣ p.absNorm ^ i - 1 := by
      simp [← ZMod.natCast_eq_zero_iff, Nat.one_le_pow _ _ l.pos, sub_eq_zero]
    exact ⟨_, ⟨(pos hn).ne'⟩, .mk_of_lt _ hn ((k ..).2 dvd_rfl) fun i a b => mt (k ..).1
      (Nat.not_dvd_of_pos_of_lt (pos a) (Nat.sub_lt_sub_right (Nat.one_le_pow _ _ l.pos) (Nat.pow_lt_pow_right l b)))⟩
  obtain ⟨S, ⟨D, pos, hD⟩, mem, hS⟩ := cross hf hψ hn hc hg
  refine ⟨Module.finrank ℤ (𝓞 F) * D, mul_pos Module.finrank_pos pos, (eventually_gt_atTop (r * M)).mono fun ℓ lt hℓ a u => ?_⟩
  have := Fact.mk hℓ
  obtain ⟨b, e, k⟩ := Nat.chineseRemainder (Nat.coprime_of_lt_prime (mul_ne_zero hψ.one_lt.ne_bot (NeZero.ne M)) lt hℓ) a.val 1
  have wb := away_natCast (F := F) ((k.of_mul_right _).gcd_eq.trans r.gcd_one_left)
  have N : ((p * span {(b : 𝓞 F)} ^ D).absNorm : ZMod ℓ) = p.absNorm * a ^ (Module.finrank ℤ (𝓞 F) * D) := by
    simp [absNorm_span_natCast, -absNorm_span_singleton, (ZMod.natCast_eq_natCast_iff ..).2 e, pow_mul]
  have := hS _ (S.mul_mem (mem p 1 m w (by simp) (by simp)) (hD (span {(b : 𝓞 F)}))) 1 ℓ hℓ.pos (w.mul (wb.pow D))
    ((ZMod.isUnit_iff_coprime ..).1 (N ▸ u))
    (by simp [absNorm_span_natCast, -absNorm_span_singleton, (ZMod.natCast_eq_natCast_iff ..).2 (k.of_mul_left _)])
  rwa [N, pow_one, hψ.mul w (wb.pow D), hψ.pow wb, hψ.ray (by simpa using map_dvd (Int.castRingHom (𝓞 F)) (k.of_mul_right _).symm.dvd)
    (fun φ => by simpa [pos_iff_ne_zero] using wb.ne_zero hψ.one_lt), one_pow, mul_one] at this

open scoped IsMulCommutative in
theorem exists_prime_prod [IsCyclic Gal(K/F)] {ι : Type} [Fintype ι] {p : ι → Ideal (𝓞 F)} (m : ∀ i, (p i).IsMaximal) (w : ∀ i, Away r (p i)) :
    ∃ q, q.IsMaximal ∧ Away r q ∧ f q = ∏ i, f (p i) ∧ ψ q = ∏ i, ψ (p i) := by
  obtain ⟨σ, gen⟩ := IsCyclic.exists_monoid_generator (α := Gal(K/F))
  obtain ⟨n, hn, hσ⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  choose k hk using fun i => gen (f (p i))
  choose D pos hD using fun i => move hf hψ (m i) (w i)
  obtain ⟨ℓ, ⟨hℓ, c, hc, e⟩, h⟩ := ((frequently_roots hn (fun i => (p i).absNorm) D k
    (fun i => Nat.pos_of_ne_zero (mt absNorm_eq_zero_iff.1 (NeZero.ne _))) pos).and_eventually (eventually_all.2 hD)).exists
  have := Fact.mk hℓ
  choose a e using e
  choose q m w fq ψq N using fun i => h i hℓ (a i) (e i ▸ (hc.isUnit hn.ne').pow _)
  obtain ⟨S, -, mem, hS⟩ := cross hf hψ hn hc hσ
  have P (s : Finset ι) : Away r (∏ i ∈ s, q i) ∧ ψ (∏ i ∈ s, q i) = ∏ i ∈ s, ψ (p i) := by
    induction s using Finset.cons_induction with
    | empty => simp [away_top, hψ.top]
    | cons i s _ ih => simp [(w i).mul ih.1, hψ.mul (w i) ih.1, ih.2, ψq]
  obtain ⟨𝔮, a, b, c, d, -⟩ := hS _ (S.prod_mem fun i _ => mem _ (k i) (m i) (w i) ((fq i).trans (hk i).symm) ((N i).trans (e i)))
    (∑ i, k i) 1 one_pos (P .univ).1 (Nat.coprime_one_right _) (by simp [N, e, Finset.prod_pow_eq_pow_sum])
  exact ⟨𝔮, a, b, by simp [c, ← hk, Finset.prod_pow_eq_pow_sum], d.trans (P _).2⟩

end GaussianFoundations.Artin
end

-- ArtinReciprocity/Main.lean
section
namespace GaussianFoundations.Artin
open NumberField Ideal UniqueFactorizationMonoid
open scoped IsMulCommutative Classical

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K] [IsCyclic Gal(K/F)]

theorem exists_ray_isFrob : ∃ (r : ℕ) (art : Ideal (𝓞 F) → Gal(K/F)), Ray r art ∧ IsFrob r art := by
  obtain ⟨s, B, _, ψ, h₀, norm, card⟩ := first_inequality F K
  obtain ⟨t, pos, f, hf⟩ := exists_isFrob F K
  have h := h₀.mono (dvd_mul_right s t) (mul_pos h₀.one_lt.pos pos)
  have hf : IsFrob (s * t) f := fun P g m w => hf P g m (w.dvd (dvd_mul_left ..))
  replace norm (𝔞 : Ideal (𝓞 K)) (w : Away (s * t) 𝔞) := norm 𝔞 (w.dvd (dvd_mul_right ..))
  generalize s * t = r at h hf norm
  replace card := card.trans <| Set.ncard_le_ncard (t := ψ '' {𝔞 | Away r 𝔞}) (ht := h.finite) fun _ ⟨𝔞, w, e⟩ =>
    have ⟨𝔮, p, l, _, k⟩ := h₀.exists_prime w r
    ⟨𝔮, Nat.coprime_of_lt_prime h.one_lt.ne_bot l p, k.trans e⟩
  let art (𝔞 : Ideal (𝓞 F)) := ((normalizedFactors 𝔞).map f).prod
  have mul {𝔞 𝔟} (a : Away r 𝔞) (b : Away r 𝔟) : art (𝔞 * 𝔟) = art 𝔞 * art 𝔟 := by
    simp [art, normalizedFactors_mul (a.ne_bot h.one_lt) (b.ne_bot h.one_lt)]
  have ker {𝔞} (w : Away r 𝔞) (e : art 𝔞 = 1) : ψ 𝔞 = 1 := by
    have P (S : Multiset (Ideal (𝓞 F))) : Away r S.prod → ψ S.prod = (S.map ψ).prod := by
      induction S using Multiset.induction with
      | empty => simp [h.top]
      | cons p S ih => simp +contextual [away_mul, h.mul, ih]
    have m (p : normalizedFactors 𝔞) : p.1 ∈ normalizedFactors 𝔞 := Multiset.coe_mem
    obtain ⟨q, _, a, b, c⟩ := exists_prime_prod hf h
      (fun p => have k := prime_of_normalized_factor _ (m p); (isPrime_of_prime k).isMaximal k.ne_zero)
      fun p => w.mono (le_of_dvd (dvd_of_mem_normalizedFactors (m p)))
    rw [Finset.prod, Multiset.map_univ] at b c
    specialize P (normalizedFactors 𝔞)
    rw [Ideal.prod_normalizedFactors_eq_self (w.ne_bot h.one_lt)] at P
    obtain ⟨Q, _, ⟨rfl⟩⟩ := q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
    obtain ⟨g, k⟩ := exists_frob F Q
    rw [← hf Q g ‹_› a k, b.trans e] at k
    rw [← relNorm_eq_under (by simpa using frob_iff.1 k)] at a c
    rw [P w, ← c, norm _ (away_relNorm.1 a)]
  let T := (fun 𝔞 => (art 𝔞, ψ 𝔞)) '' {𝔞 | Away r 𝔞}
  have inj : T.InjOn Prod.fst := by
    rintro _ ⟨𝔞, a : Away r 𝔞, rfl⟩ _ ⟨𝔟, b : Away r 𝔟, rfl⟩ (e : art 𝔞 = art 𝔟)
    obtain ⟨n, k⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers (art 𝔟)))
    have k : art (𝔟 ^ n) = (art 𝔟)⁻¹ := by rw [← k]; simp [art, Multiset.map_nsmul, Multiset.prod_nsmul]
    have x := ker (a.mul (b.pow n)) (by simp [mul a (b.pow n), k, e])
    rw [← ker (b.mul (b.pow n)) (by simp [mul b (b.pow n), k]), h.mul a (b.pow n), h.mul b (b.pow n)] at x
    exact Prod.ext e (mul_right_cancel x)
  have fin : T.Finite := .of_finite_image (Set.toFinite _) inj
  have back : T.InjOn Prod.snd := Set.injOn_of_ncard_image_eq (hs := fin) <| (Set.ncard_image_le fin).antisymm <| by
    rw [← inj.ncard_image, Set.image_image Prod.snd]; exact (Set.ncard_le_card _).trans card
  refine ⟨r, art, ⟨h.one_lt, mul, fun {a} d p => ?_⟩, fun P g m w k => .trans ?_ (hf P g m w k)⟩
  · exact (let hCongr1 := back ⟨_, away_span d, rfl⟩ ⟨⊤, away_top, rfl⟩ ((h.ray d p).trans h.top.symm); congr(($hCongr1).1)).trans (by simp [art, ← one_eq_top])
  · simp [art, normalizedFactors_irreducible (prime_of_isPrime (NeZero.ne (P.under (𝓞 F))) inferInstance).irreducible]

instance reciprocity : Reciprocity where
  exists_hecke F K _ _ _ _ _ _ _ χ := by
    obtain ⟨r, art, h, frob⟩ := exists_ray_isFrob F K
    obtain ⟨ψ, t, rad, c, e⟩ := (h.comp χ).exists_hecke
    exact ⟨ψ, t, rad, fun P g m w k => by rw [e _ ((c _).1 w), frob P g m ((c _).1 w) k]⟩

end GaussianFoundations.Artin
end

-- PlanarCrossing/Packing/Main.lean
section
open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Pack

open Circ Setup

variable {K : ℕ} {Ω : Type} [Ctx Ω] {P : Ω → Setup K} {u a c : Ω → ℕ}

lemma short_V (hP : IsPar Setup.h Setup.n P) : Short fun ω => (P ω).V := hP.short _ K Setup.V_le

lemma short_W (hP : IsPar Setup.h Setup.n P) : Short fun ω => (P ω).W := by unfold W; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma short_T (hP : IsPar Setup.h Setup.n P) : Short fun ω => (P ω).T := by unfold T; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_V | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply short_V | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_fld (hu : Easy u) (ha : Easy a) (hc : Easy c) : Easy fun ω => fld (u ω) (a ω) (c ω) := by unfold fld; exact (ha.div_two_pow (hu.mul hc)).mod_two_pow hu

lemma easy_key (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Easy fun ω => (P ω).S.key (a ω) :=
  hP.call₁ (·.S.key) (·.fits.key) ha

lemma test_valid (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Test fun ω => (P ω).S.valid (a ω) = true :=
  .of_toNat (hP.call₁ (fun p a => (p.S.valid a).toNat) (·.fits.valid) ha)

lemma easy_opt {g : Ω → ℕ → ℕ} (ha : Easy a) (hg : ∀ {a}, Easy a → Easy fun ω => g ω (a ω)) :
    Easy fun ω => opt (g ω) (a ω) := .ite (.eq ha (.const 0)) (.const 0) (hg (ha.sub (.const 1)))

lemma easy_size (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Easy fun ω => size (P ω).S (a ω) :=
  easy_opt ha fun ha => (hP.call₁ (·.S.item.deg) (·.fits.item.deg) ha).add (.const 1)

lemma easy_rank (hP : IsPar Setup.h Setup.n P) (ha : Easy a) : Easy fun ω => rank (P ω).S (a ω) :=
  easy_opt ha fun ha => (easy_key hP ha).add (.const 1)

lemma easy_load (cn ci : Setup K → ℕ → ℕ → ℕ) (hn : ∀ p : Setup K, Fast p.h p.n K fun a j _ => cn p a j)
    (hi : ∀ p : Setup K, Fast p.h p.n K fun a j _ => ci p a j) (hP : IsPar Setup.h Setup.n P) (hu : Easy u)
    (ha : Easy a) : Easy fun ω => (P ω).load (cn (P ω)) (ci (P ω)) (u ω) (fld (P ω).W (a ω)) := by
  unfold load enc opt; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply IsPar.call₂ (F := cn) (hF := hn) | apply IsPar.call₂ (F := ci) (hF := hi) | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply IsPar.call₂ (F := cn) (hF := hn) | apply IsPar.call₂ (F := ci) (hF := hi) | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_gains (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) :
    Easy fun ω => (P ω).gains (u ω) (fld (P ω).W (a ω)) :=
  (easy_fld (short_W hP).easy ha (.const 2)).add
    (easy_load (·.S.node.plus) (·.S.item.plus) (·.fits.node.plus) (·.fits.item.plus) hP hu ha)

lemma easy_losses (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) :
    Easy fun ω => (P ω).losses (u ω) (fld (P ω).W (a ω)) :=
  (easy_fld (short_W hP).easy ha (.const 3)).add
    (easy_load (·.S.node.minus) (·.S.item.minus) (·.fits.node.minus) (·.fits.item.minus) hP hu ha)

lemma easy_next (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => (P ω).next (u ω) (fld (P ω).W (a ω)) (c ω) := by
  unfold Setup.next Setup.diff
  (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply short_T | apply easy_gains | apply easy_losses | apply easy_size | apply easy_rank | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply short_T | apply easy_gains | apply easy_losses | apply easy_size | apply easy_rank | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma test_accepts (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) :
    Test fun ω => (P ω).Ok (u ω) (fld (P ω).W (a ω)) := by
  refine .and ?_ (.and ?_ ?_)
  · unfold IsOrderedState; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply easy_size | apply easy_rank | apply easy_key | apply test_valid | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply easy_size | apply easy_rank | apply easy_key | apply test_valid | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  · unfold Final Setup.diff; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_T | apply easy_gains | apply easy_losses | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_T | apply easy_gains | apply easy_losses | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))
  · (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_W | apply easy_next | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_W | apply easy_next | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_emit (R : Setup K → Report) {dom : Setup K → ℕ → Prop} (hR : ∀ p, (R p).Fits p.h p.n K p.V (dom p)) {σ : Bool}
    (hP : IsPar Setup.h Setup.n P) (ha : Easy a) (hc : Easy c) : Easy fun ω => emit (R (P ω)) σ (a ω) (c ω) :=
  .ite (.and (.lt hc (hP.call₁ (fun p => (R p).deg) (fun p => (hR p).deg) ha))
    (.bool_eq (.of_toNat (hP.call₂ (fun p a j => ((R p).side a j).toNat) (fun p => (hR p).side) ha hc)) (.const _)))
    ((hP.call₂ (fun p => (R p).word) (fun p => (hR p).word) ha hc).add (.const 1)) (.const 0)

lemma easy_node {σ : Bool} (hP : IsPar Setup.h Setup.n P) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => emit (P ω).S.node σ (a ω) (c ω) := easy_emit (·.S.node) (·.fits.node) hP ha hc

lemma easy_emit_item {σ : Bool} (hP : IsPar Setup.h Setup.n P) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => emit (P ω).S.item σ (a ω) (c ω) := easy_emit (·.S.item) (·.fits.item) hP ha hc

lemma easy_sent (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => (P ω).sent (u ω) (fld (P ω).W (a ω)) (c ω) % 2 ^ (P ω).h ^ 6 := by
  unfold sent slot spread; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply easy_next | apply easy_node | apply easy_emit_item | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply easy_next | apply easy_node | apply easy_emit_item | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma easy_received (hP : IsPar Setup.h Setup.n P) (hu : Easy u) (ha : Easy a) (hc : Easy c) :
    Easy fun ω => (P ω).got (u ω) (fld (P ω).W (a ω)) (c ω) % 2 ^ (P ω).h ^ 6 := by
  unfold got slot spread; (focus repeat' with_reducible (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply easy_node | apply easy_emit_item | apply Proj.id | apply Proj.fst | apply Easy.const | apply Easy.add | apply Easy.mul | apply Easy.sub | apply Easy.div_two_pow | apply Easy.mod_two_pow | apply Easy.div | apply Easy.mod | apply Easy.pow | apply Easy.ite | apply Easy.sum | apply Easy.sup | apply Easy.min | apply Easy.max | apply Easy.xor | apply Easy.land | apply Easy.lor | apply Easy.shiftLeft | apply Easy.shiftRight | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card | apply Few.range | apply Few.filter | apply Few.Ico | apply Test.const | apply Test.and | apply Test.or | apply Test.not | apply Test.iff | apply Test.eq | apply Test.lt | apply Test.le | apply Test.forall_lt | apply Test.forall_le | apply Test.forall_mem | apply Test.exists_lt | apply Test.exists_le | apply Test.exists_mem | apply Test.imp | apply Test.testBit | apply Test.decide | apply Test.ite | apply Test.mem | apply Test.dvd | apply Test.test_bool_not | apply Test.band | apply Test.borel₂ | apply Test.bxor | apply Test.beq | ((fail_if_success apply Test.bool_id); apply Test.bool_eq) | (apply Short.easy; (first | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply easy_fld | apply short_V | apply short_W | apply easy_node | apply easy_emit_item | apply Short.const | apply Short.snd | apply Short.add | apply Short.mul | apply Short.pow | apply Short.sub | apply Short.div | apply Short.mod | apply Short.min | apply Short.max | apply Short.ite | apply Short.toNat | apply Short.size | apply Short.card)) | (apply Test.fixed; (focus (repeat' (first | apply Fixed.const | (focus (repeat' (first | assumption | ((first | apply Easy.drop | apply Short.drop | apply Test.drop | apply Few.drop | apply Fixed.drop | apply IsPar.drop); (exact fun _ _ => rfl); (try dsimp only)) | exact IsPar.fixed (by assumption) | exact IsPar.short_h (by assumption))); done) | apply Fixed.snd | apply Proj.id | apply Proj.fst | apply Fixed.app)); done))))

lemma routingSystem_fits (K : ℕ) : ∀ᶠ K' in atTop, ∀ P : Setup K, P.routingSystem.Fits P.h P.n K' := by
  have E := eventually_fast (I := Setup K) Setup.h Setup.n fun p => by linarith [p.n_ge]
  filter_upwards [E (fun p a _ _ => p.routingSystem.sign a) fun _ _ _ _ _ _ hP ha _ _ =>
      easy_fld (short_W hP).easy ha (.const 5),
    E (fun p a _ _ => p.routingSystem.share a) fun _ _ _ _ _ _ hP ha _ _ =>
      (short_T hP).easy.min (easy_fld (short_W hP).easy ha (.const 4)),
    E (fun p u a _ => (p.routingSystem.ok u a).toNat) fun _ _ _ _ _ _ hP hu ha _ =>
      (Short.toNat (.decide (test_accepts hP hu ha))).easy,
    E (·.routingSystem.send) fun _ _ _ _ _ _ => easy_sent, E (·.routingSystem.recv) fun _ _ _ _ _ _ => easy_received,
    eventually_ge_atTop (2 * K + 6)] with K' h1 h2 h3 h4 h5 hK P
  have hh := P.h_ge
  have hV := P.V_le
  have hW : P.W * (6 + P.V) ≤ P.h ^ K' := by
    have a : 1 ≤ P.h ^ K := Nat.one_le_pow _ _ (by omega)
    have b : 1 ≤ P.h ^ 4 := Nat.one_le_pow _ _ (by omega)
    calc _ ≤ 16 * (P.h ^ K * P.h ^ 4) * (16 * P.h ^ K) := Nat.mul_le_mul (by unfold W; nlinarith) (by omega)
      _ ≤ P.h * (P.h ^ K * P.h ^ 4) * (P.h * P.h ^ K) := by gcongr
      _ = P.h ^ (2 * K + 6) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hK
  exact ⟨⟨hW, fun _ => (min_le_left _ _).trans (le_trans (by
      unfold T W; nlinarith [Nat.zero_le (P.h ^ 4 * P.V), Nat.zero_le (P.h ^ 4), Nat.zero_le (P.h ^ K)]) hW), h1 P, h2 P⟩,
    h3 P, h4 P, h5 P, fun _ _ _ => Nat.mod_lt _ (by positivity), fun _ _ _ => Nat.mod_lt _ (by positivity)⟩

end GaussianFoundations.Seed.Pack

theorem GaussianFoundations.Seed.packClaim : PackClaim := by
  intro K
  obtain ⟨K', hK'⟩ := (Pack.routingSystem_fits K).exists
  have : ∀ᶠ h : ℕ in atTop, h ^ K ≤ 2 ^ h := by
    filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt K one_lt_two).eventually_le_const one_pos] with h e
    exact_mod_cast (div_le_one (by positivity)).1 e
  refine ⟨K', ?_⟩
  filter_upwards [eventually_ge_atTop 4, (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 16 by omega)).eventually this]
    with t ht hK h n B S e hn hh hB hS
  have h16 : 16 ≤ n := (Nat.pow_le_pow_right two_pos ht).trans hn
  have hV : h ^ B ≤ h ^ K := Nat.pow_le_pow_right (by omega) hB
  let P : Pack.Setup K := ⟨S, h, n, h ^ B, hS, by omega, h16, hh, Nat.pow_pos (by omega), hV, hV.trans (e ▸ hK)⟩
  exact ⟨P.routingSystem, hK' P, fun _ => P.agree_routingSystem⟩
end
end

-- Zeros/HarmonicAnalysis/SchurOrthogonality.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate Matrix
open scoped Kronecker
variable {Z : Flow}

section
variable {X ι κ ν : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → Matrix ι κ ℂ}

def matrixIntegral₂ (μ : Measure X) (f : X → Matrix ι κ ℂ) : Matrix ι κ ℂ := .of fun i j => ∫ x, f x i j ∂μ

theorem matrixIntegral_apply (i j) : matrixIntegral₂ μ f i j = ∫ x, f x i j ∂μ := rfl

theorem mul_matrixIntegral [Fintype ι] (h : ∀ i j, Integrable (f · i j) μ) (M : Matrix ν ι ℂ) : M * matrixIntegral₂ μ f = matrixIntegral₂ μ (M * f ·) := by
  ext i j; simp only [Matrix.mul_apply, matrixIntegral_apply, ← integral_const_mul]; rw [integral_finsetSum _ fun _ _ => (h ..).const_mul _]

theorem matrixIntegral_mul [Fintype κ] (h : ∀ i j, Integrable (f · i j) μ) (M : Matrix κ ν ℂ) : matrixIntegral₂ μ f * M = matrixIntegral₂ μ (f · * M) := by
  ext i j; simp only [Matrix.mul_apply, matrixIntegral_apply, ← integral_mul_const]; rw [integral_finsetSum _ fun _ _ => (h ..).mul_const _]

theorem trace_matrixIntegral [Fintype ι] {f : X → Matrix ι ι ℂ} (h : ∀ i j, Integrable (f · i j) μ) : (matrixIntegral₂ μ f).trace = ∫ x, (f x).trace ∂μ :=
  (integral_finsetSum _ fun _ _ => h ..).symm

theorem integrable_entries {f : Z.ker → Matrix ι κ ℂ} (c : Continuous f) (i j) : Integrable (f · i j) (haar Z) :=
  integrable_haar (c.matrix_elem i j)

end

namespace URep
variable (σ ρ : URep Z) (z w : Z) (t : ℝ)

abbrev dim : ℕ := Fintype.card σ.ι

def coeff (M : Matrix σ.ι σ.ι ℂ) (z : Z) : ℂ := (M * σ.hom z).trace

@[simp] alias fgx800_2 := URep.real

theorem continuous_entry (i j) : Continuous fun z => σ.hom z i j := σ.continuous.matrix_elem i j
theorem continuous_char : Continuous σ.char := σ.continuous.matrix_trace
theorem continuous_coeff (M) : Continuous (σ.coeff M) := (continuous_const.mul σ.continuous).matrix_trace
@[simp] theorem coeff_one : σ.coeff 1 = σ.char := by ext; simp [coeff, char]
@[simp] theorem hom_phase : σ.hom (Z.phase z) = σ.hom z := by simp [Z.phase_apply]
@[simp] theorem hom_toKer : σ.hom (toKer Z z) = σ.hom z := σ.hom_phase z
@[simp] theorem inv_mul : σ.hom z⁻¹ * σ.hom z = 1 := by simp [← map_mul]
@[simp] theorem mul_inv : σ.hom z * σ.hom z⁻¹ = 1 := by simp [← map_mul]
theorem conjTranspose_hom : (σ.hom z)ᴴ = σ.hom z⁻¹ := (σ.unitary z).symm
theorem inv_apply (i j) : σ.hom z⁻¹ i j = conj (σ.hom z j i) := by rw [σ.unitary]; rfl
theorem mem_unitary : σ.hom z ∈ unitaryGroup σ.ι ℂ := by simp [mem_unitaryGroup_iff, ← σ.unitary]
theorem norm_entry_le (i j) : ‖σ.hom z i j‖ ≤ 1 := entry_norm_bound_of_unitary (σ.mem_unitary z) i j

theorem norm_char_le : ‖σ.char z‖ ≤ σ.dim := (norm_sum_le_of_le _ fun i _ => σ.norm_entry_le z i i).trans (by simp)
@[simp] theorem char_one : σ.char 1 = σ.dim := by simp [char]
@[simp] theorem char_real : σ.char (Z.real t) = σ.dim := by simp [char]
@[simp] theorem char_real_mul : σ.char (Z.real t * z) = σ.char z := by simp [char]
@[simp] theorem char_mul_real : σ.char (z * Z.real t) = σ.char z := by simp [char]
@[simp] theorem char_phase : σ.char (Z.phase z) = σ.char z := by simp [char]
theorem char_inv : σ.char z⁻¹ = conj (σ.char z) := by simp [char, ← conjTranspose_hom]
theorem char_comm : σ.char (z * w) = σ.char (w * z) := by simp [char, trace_mul_comm (σ.hom z)]

variable (Z) in
abbrev one : URep Z := ⟨Unit, 1, continuous_const, by simp, by simp⟩

abbrev bar : URep Z := ⟨σ.ι, (starRingEnd ℂ).mapMatrix.toMonoidHom.comp σ.hom, σ.continuous.matrix_map Complex.continuous_conj,
  fun z => by ext; simp [inv_apply], by simp⟩

abbrev sum : URep Z := ⟨σ.ι ⊕ ρ.ι, ⟨⟨fun z => fromBlocks (σ.hom z) 0 0 (ρ.hom z), by simp⟩, by simp [fromBlocks_multiply]⟩,
  σ.continuous.matrix_fromBlocks continuous_const continuous_const ρ.continuous,
  by simp [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_hom], by simp⟩

abbrev prod : URep Z := ⟨σ.ι × ρ.ι, ⟨⟨fun z => σ.hom z ⊗ₖ ρ.hom z, by simp⟩, by simp [mul_kronecker_mul]⟩,
  continuous_matrix fun _ _ => (σ.continuous_entry ..).mul (ρ.continuous_entry ..),
  by simp [star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_hom], by simp⟩

theorem bar_apply (i j) : σ.bar.hom z i j = conj (σ.hom z i j) := rfl
@[simp] theorem one_char : (one Z).char = 1 := by ext; simp [char]
@[simp] theorem bar_char : σ.bar.char = star σ.char := by ext; simp [char, Matrix.trace]
@[simp] theorem sum_char : (σ.sum ρ).char = σ.char + ρ.char := by ext; simp [char, Matrix.trace]
@[simp] theorem prod_char : (σ.prod ρ).char = σ.char * ρ.char := by ext; simp [char, trace_kronecker]

theorem one_irreducible : (one Z).Irreducible := ⟨⟨()⟩, fun M _ => ⟨M () (), by ext; simp⟩⟩

def average (X : Matrix σ.ι ρ.ι ℂ) : Matrix σ.ι ρ.ι ℂ := matrixIntegral₂ (haar Z) fun g => σ.hom g * X * ρ.hom (g : Z)⁻¹

theorem mul_average (X) : σ.hom z * σ.average ρ X = σ.average ρ X * ρ.hom z := by
  rw [average, mul_matrixIntegral (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))), matrixIntegral_mul (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))), ← σ.hom_toKer, ← ρ.hom_toKer z]
  generalize toKer Z z = h
  ext i j
  rw [eq_comm, matrixIntegral_apply, ← integral_mul_left_eq_self _ h]; simp [matrixIntegral_apply, Matrix.mul_assoc]

theorem average_single (i j k l) : σ.average ρ (single j l 1) i k = ∫ g, σ.hom g i j * conj (ρ.hom g k l) ∂haar Z := by
  simp [average, matrixIntegral_apply, Matrix.mul_apply, Matrix.single_apply, ite_and, inv_apply]

namespace Irreducible
variable {σ ρ} (h : σ.Irreducible) (k : ρ.Irreducible)
include h

theorem dim_pos : 0 < σ.dim := Fintype.card_pos_iff.2 h.1

theorem bar : σ.bar.Irreducible := ⟨h.1, fun M c => by
  obtain ⟨a, e⟩ := h.2 (M.map conj) fun z => by
    ext i j; simpa [Matrix.mul_apply] using (let hCongr1 := (c z).eq; congr(conj (($hCongr1) i j)))
  exact ⟨conj a, by ext i j; simpa [Matrix.one_apply, apply_ite] using congr(conj ($e i j))⟩⟩

theorem eq_smul_one {M} (c : ∀ z, Commute M (σ.hom z)) : M = (M.trace / σ.dim) • 1 := by
  obtain ⟨a, rfl⟩ := h.2 M c
  simp [h.dim_pos.ne']

theorem average (X) : σ.average σ X = (X.trace / σ.dim) • 1 := by
  rw [h.eq_smul_one fun z => (σ.mul_average σ z X).symm, URep.average, trace_matrixIntegral (integrable_entries (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))]
  simp [trace_mul_cycle _ X]

theorem schur (i j k l) : ∫ g, σ.hom g i j * conj (σ.hom g k l) ∂haar Z = if i = k ∧ j = l then (σ.dim : ℂ)⁻¹ else 0 := by
  rw [← average_single, h.average]
  by_cases e : j = l <;> simp [e, Matrix.one_apply]

include k

theorem unitary_of_ne_zero {T : Matrix σ.ι ρ.ι ℂ} (c : ∀ z, σ.hom z * T = T * ρ.hom z) (n : T ≠ 0) :
    ∃ U : Matrix σ.ι ρ.ι ℂ, Uᴴ * U = 1 ∧ ∀ z, σ.hom z = U * ρ.hom z * Uᴴ := by
  open ComplexOrder in
  have d (z) : Tᴴ * σ.hom z = ρ.hom z * Tᴴ := by simpa [conjTranspose_hom] using (let hCongr1 := c z⁻¹; congr(($hCongr1)ᴴ))
  obtain ⟨a, e⟩ := k.2 (Tᴴ * T) fun z => by rw [commute_iff_eq, Matrix.mul_assoc, ← c, ← Matrix.mul_assoc, d, Matrix.mul_assoc]
  obtain ⟨b, f⟩ := h.2 (T * Tᴴ) fun z => by rw [commute_iff_eq, Matrix.mul_assoc, d, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc]
  obtain rfl : b = a := smul_left_injective ℂ n (by simpa [e, f] using Matrix.mul_assoc T Tᴴ T)
  obtain ⟨r, rfl⟩ : ∃ r : ℂ, b = star r * r := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 <| by
    simpa [e] using (posSemidef_conjTranspose_mul_self T).diag_nonneg (i := k.1.some)
  have p : r ≠ 0 := fun z => n (by simpa [z] using e)
  have p' : conj r ≠ 0 := by simpa
  refine ⟨r⁻¹ • T, ?_, fun z => ?_⟩
  · simp [e, smul_smul]; field_simp; simp
  · simp [← c]; simp [Matrix.mul_assoc, f, smul_smul]; field_simp; simp

theorem schur_ne (n : σ.char ≠ ρ.char) (i j i' j') : ∫ g, σ.hom g i j * conj (ρ.hom g i' j') ∂haar Z = 0 := by
  rw [← average_single]
  contrapose! n
  obtain ⟨U, u, e⟩ := h.unitary_of_ne_zero k (σ.mul_average ρ · (single j j' 1)) fun e => n (by simp [e])
  ext z; simp [char, e, trace_mul_cycle U, u]

omit k in
theorem integral_entry_char (i j) : ∫ g, σ.hom g i j * conj (σ.char g) ∂haar Z = if i = j then (σ.dim : ℂ)⁻¹ else 0 := by
  simp only [char, Matrix.trace, diag, map_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_char; fun_prop)))]
  simp [h.schur, ite_and, eq_comm]

theorem integral_entry_char_ne (n : σ.char ≠ ρ.char) (i j) : ∫ g, σ.hom g i j * conj (ρ.char g) ∂haar Z = 0 := by
  simp only [char, Matrix.trace, diag, map_sum, Finset.mul_sum]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_char; fun_prop)))]
  simp [h.schur_ne k n]

open scoped Classical in
theorem integral_char : ∫ g, σ.char g * conj (ρ.char g) ∂haar Z = if σ.char = ρ.char then 1 else 0 := by
  change ∫ g, (∑ i, σ.hom g i i) * _ ∂haar Z = _
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_char; fun_prop)))]
  split_ifs with e
  · simp [← e, h.integral_entry_char, h.dim_pos.ne']
  · simp [h.integral_entry_char_ne k e]

theorem exists_unitary (e : σ.char = ρ.char) : ∃ U : Matrix σ.ι ρ.ι ℂ, Uᴴ * U = 1 ∧ ∀ z, σ.hom z = U * ρ.hom z * Uᴴ := by
  obtain ⟨i⟩ := h.1
  have : ∫ g, σ.hom g i i * conj (ρ.char g) ∂haar Z ≠ 0 := by simp [← e, h.integral_entry_char, h.dim_pos.ne']
  simp only [char, Matrix.trace, diag, map_sum, Finset.mul_sum] at this
  rw [integral_finsetSum _ fun _ _ => integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_char; fun_prop)))] at this
  obtain ⟨j, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact h.unitary_of_ne_zero k (σ.mul_average ρ · (single i j 1)) fun e => n (by simp [← average_single, e])

end Irreducible
end URep

theorem one_mem_irr : 1 ∈ Irr Z := ⟨_, URep.one_irreducible, URep.one_char⟩

namespace Irr
variable {χ ψ : Z → ℂ} (h : χ ∈ Irr Z)
include h

protected theorem star : star χ ∈ Irr Z := by obtain ⟨σ, h, rfl⟩ := h; exact ⟨_, URep.Irreducible.bar h, σ.bar_char⟩
protected theorem continuous : Continuous χ := by obtain ⟨σ, -, rfl⟩ := h; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_char; fun_prop)
theorem real_mul (t z) : χ (Z.real t * z) = χ z := by obtain ⟨σ, -, rfl⟩ := h; simp
protected theorem inv (z) : χ z⁻¹ = conj (χ z) := by obtain ⟨σ, -, rfl⟩ := h; exact σ.char_inv z
protected theorem comm (z w) : χ (z * w) = χ (w * z) := by obtain ⟨σ, -, rfl⟩ := h; exact σ.char_comm z w

open scoped Classical in
theorem orthonormal (k : ψ ∈ Irr Z) : ∫ g, χ g * conj (ψ g) ∂haar Z = if χ = ψ then 1 else 0 := by
  obtain ⟨σ, h, rfl⟩ := h
  obtain ⟨ρ, k, rfl⟩ := k
  exact URep.Irreducible.integral_char h k

theorem integral_eq_zero (n : χ ≠ 1) : ∫ g, χ g ∂haar Z = 0 := by simpa [n] using orthonormal h one_mem_irr

end Irr
end GaussianFoundations.Zeros
end
end

-- Zeros/HarmonicAnalysis/CompleteReducibility.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate Matrix
open scoped Kronecker
variable {Z : Flow}

namespace URep
variable (σ : URep Z)

abbrev sub {κ : Type} [Fintype κ] [DecidableEq κ] (V : Matrix σ.ι κ ℂ) (u : Vᴴ * V = 1) (c : ∀ z, Commute (V * Vᴴ) (σ.hom z)) : URep Z :=
  ⟨κ, ⟨⟨fun z => Vᴴ * σ.hom z * V, by simpa⟩, fun z w => by
    simpa [Matrix.mul_assoc, u] using (let hCongr1 := (c w).eq.symm; congr(Vᴴ * σ.hom z * ($hCongr1) * V))⟩,
    (by have homRule := σ.continuous; fun_prop : Continuous fun z => Vᴴ * σ.hom z * V), by simp [star_eq_conjTranspose, conjTranspose_hom, Matrix.mul_assoc], by simpa⟩

private theorem exists_hermitian (e : Nonempty σ.ι) (n : ¬ σ.Irreducible) :
    ∃ (H : Matrix σ.ι σ.ι ℂ) (h : H.IsHermitian), (∀ z, Commute H (σ.hom z)) ∧ ∃ i j, h.eigenvalues i ≠ h.eigenvalues j := by
  contrapose! n
  have key (M) (c : ∀ z, Commute M (σ.hom z)) : ∃ a : ℂ, M + Mᴴ = a • 1 := by
    have h := isHermitian_add_transpose_self M
    have k := n _ h fun z => (c z).add_left (by simpa [← σ.unitary, ← star_eq_conjTranspose] using (c z⁻¹).star_star)
    refine ⟨h.eigenvalues e.some, h.spectral_theorem.trans ?_⟩
    rw [show Matrix.diagonal (RCLike.ofReal ∘ h.eigenvalues) = (h.eigenvalues e.some : ℂ) • (1 : Matrix σ.ι σ.ι ℂ) by
      ext i j; simp [diagonal_apply, Matrix.one_apply, k i e.some], map_smul, map_one]
  refine ⟨e, fun M c => ?_⟩
  obtain ⟨a, p⟩ := key M c
  obtain ⟨b, q⟩ := key (Complex.I • M) fun z => (c z).smul_left _
  refine ⟨2⁻¹ * (a - Complex.I * b), ?_⟩
  rw [mul_smul, sub_smul, mul_smul, ← p, ← q]; simp [smul_smul]; module

theorem decompose : ∃ (κ : Type) (_ : Fintype κ) (ρ : κ → URep Z) (V : ∀ k, Matrix σ.ι (ρ k).ι ℂ),
    (∀ k, (ρ k).Irreducible ∧ (V k)ᴴ * V k = 1) ∧ ∀ z, σ.hom z = ∑ k, V k * (ρ k).hom z * (V k)ᴴ := by
  classical
  induction d : σ.dim using Nat.strong_induction_on generalizing σ with | _ n ih
  subst d
  rcases isEmpty_or_nonempty σ.ι with e | e
  · exact ⟨Empty, inferInstance, nofun, nofun, nofun, fun _ => Subsingleton.elim ..⟩
  by_cases n : σ.Irreducible
  · exact ⟨Unit, inferInstance, fun _ => σ, fun _ => 1, by simpa, by simp⟩
  obtain ⟨H, h, c, i, j, n⟩ := exists_hermitian σ e n
  let p (x : ℝ) : Bool := x = h.eigenvalues j
  let V (b : Bool) : Matrix σ.ι {a // p (h.eigenvalues a) = b} ℂ := h.eigenvectorUnitary.1.submatrix id Subtype.val
  have u (b) : (V b)ᴴ * V b = 1 := by
    ext x y; exact (let hCongr1 := h.eigenvectorUnitary.2.1; congr(($hCongr1) x y)).trans (by simp only [Matrix.one_apply, Subtype.ext_iff])
  have v (b) : V b * (V b)ᴴ = h.eigenvectorUnitary.1 * diagonal (fun a => if p (h.eigenvalues a) = b then 1 else 0) * star h.eigenvectorUnitary.1 := by
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, ← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) fun a => h.eigenvectorUnitary.1 x a * star h.eigenvectorUnitary.1 a y).symm
  have comm (b z) : Commute (V b * (V b)ᴴ) (σ.hom z) := by
    convert (c z).cfc_real fun x => if p x = b then 1 else 0 using 1
    simp [v, h.cfc_eq, IsHermitian.cfc, Function.comp_def, apply_ite]
  have one : ∑ b, V b * (V b)ᴴ = 1 := by
    have (b : Bool) : ((if b = true then 1 else 0) + if b = false then 1 else 0) = (1 : ℂ) := by cases b <;> simp
    simp [v, ← Matrix.add_mul, ← Matrix.mul_add, this]
  choose κ _ ρ W irr sum using fun b => ih _ (by
    cases b
    exacts [Fintype.card_subtype_lt (x := j) (by simp [p]), Fintype.card_subtype_lt (x := i) (by simpa [p])]) (σ.sub (V b) (u b) (comm b)) rfl
  refine ⟨Σ b, κ b, inferInstance, fun k => ρ k.1 k.2, fun k => V k.1 * W k.1 k.2, fun k => ⟨(irr ..).1, ?_⟩, fun z => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V _), u, Matrix.one_mul, (irr ..).2]
  rw [← mul_one (σ.hom z), ← one, Finset.mul_sum, Fintype.sum_sigma]
  congr 1 with b : 1
  trans V b * (V b)ᴴ * σ.hom z * V b * (V b)ᴴ
  · rw [(comm b z).eq]; simp [Matrix.mul_assoc _ _ (V b), u, Matrix.mul_assoc _ (V b)]
  · simpa [Matrix.mul_assoc, Matrix.mul_sum, Matrix.sum_mul] using (let hCongr1 := sum b z; congr(V b * ($hCongr1) * (V b)ᴴ))

theorem char_eq_sum : ∃ (κ : Type) (_ : Fintype κ) (ρ : κ → URep Z), (∀ k, (ρ k).Irreducible) ∧ σ.char = ∑ k, (ρ k).char := by
  obtain ⟨κ, f, ρ, V, h, e⟩ := σ.decompose
  exact ⟨κ, f, ρ, fun k => (h k).1, by ext z; simp [char, e, trace_mul_cycle (V _), (h _).2]⟩

theorem char_mem_closure : σ.char ∈ AddSubmonoid.closure (Irr Z) := by
  obtain ⟨κ, _, ρ, h, e⟩ := σ.char_eq_sum
  exact e ▸ sum_mem fun k _ => AddSubmonoid.subset_closure ⟨_, h k, rfl⟩

end URep

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (π : Z.ker →ₜ* Matrix ι ι ℂ)

theorem integral_trace_eq_finrank : ∫ g, (π g).trace ∂haar Z = Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin') := by
  have i := integrable_entries (map_continuous π)
  rw [← trace_matrixIntegral i, ← Matrix.trace_toLin'_eq]
  refine LinearMap.IsProj.trace ⟨fun v => ?_, fun v h => ?_⟩
  · have this (x) : π x * matrixIntegral₂ (haar Z) π = matrixIntegral₂ (haar Z) π := by
      ext a b; simpa [mul_matrixIntegral i, matrixIntegral_apply] using integral_mul_left_eq_self (μ := haar Z) (π · a b) x
    simp [this]
  have h (x) : π x *ᵥ v = v := by simpa [sub_eq_zero] using (Submodule.mem_iInf _).1 h x
  ext a
  exact (let hCongr1 := matrixIntegral_mul i (replicateCol Unit v); congr(($hCongr1) a ())).trans (by simp [matrixIntegral_apply, ← replicateCol_mulVec, h])

abbrev URep.ofKer (u : ∀ g, star (π g) * π g = 1) : URep Z :=
  ⟨ι, π.toMonoidHom.comp (toKer Z), π.continuous.comp (continuous_toKer Z),
    fun z => (left_inv_eq_right_inv (u (toKer Z z)) (by simp [← map_mul])).symm, by simp⟩

open scoped ComplexOrder MatrixOrder in
theorem exists_conj_unitary : ∃ (B : (Matrix ι ι ℂ)ˣ) (ρ : Z.ker →ₜ* Matrix ι ι ℂ), (∀ g, star (ρ g) * ρ g = 1) ∧ ∀ g, ρ g = B * π g * B⁻¹.1 := by
  let P := matrixIntegral₂ (haar Z) fun g => star (π g) * π g
  have key {κ : Type} (X : Matrix κ ι ℂ) (Y : Matrix ι κ ℂ) : X * P * Y = matrixIntegral₂ (haar Z) fun g => X * (star (π g) * π g) * Y := by
    rw [mul_matrixIntegral (integrable_entries (by fun_prop)), matrixIntegral_mul (integrable_entries (by fun_prop))]
  have inv (h) : star (π h) * P * π h = P := by
    ext a b
    rw [key]; exact .trans (by simp [matrixIntegral_apply, mul_assoc]) (integral_mul_right_eq_self _ h)
  have pos : P.PosDef := .of_dotProduct_mulVec_pos (by ext a b; simp [P, matrixIntegral_apply, ← integral_conj, Matrix.mul_apply, mul_comm]) fun v n => by
    have e (M : Matrix ι ι ℂ) : star v ⬝ᵥ M *ᵥ v = (replicateRow Unit (star v) * M * replicateCol Unit v) () () := by rw [Matrix.mul_assoc]; rfl
    have f (M : Matrix ι ι ℂ) : star v ⬝ᵥ (star M * M) *ᵥ v = (∑ a, ‖(M *ᵥ v) a‖ ^ 2 : ℝ) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, star_eq_conjTranspose, ← star_mulVec]; simp [dotProduct, Complex.conj_mul']
    rw [e, key, matrixIntegral_apply]
    simp only [← e, f, integral_complex_ofReal, Complex.zero_lt_real]
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _) (fun _ => by dsimp; positivity)
      (by simpa [Finset.sum_eq_zero_iff_of_nonneg, funext_iff] using n)
  obtain ⟨_, ⟨B, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 pos.isStrictlyPositive
  refine ⟨B, ⟨⟨⟨fun g => B * π g * B⁻¹.1, by simp⟩, by simp [mul_assoc]⟩, by fun_prop⟩, fun g => ?_, fun _ => rfl⟩
  change star (B * π g * B⁻¹.1) * (B * π g * B⁻¹.1) = 1
  trans star (B * B⁻¹.1) * (B * B⁻¹.1)
  · simpa only [e, star_mul, mul_assoc] using (let hCongr1 := inv g; congr(star B⁻¹.1 * ($hCongr1) * B⁻¹.1))
  · simp

theorem exists_unitaryRep_trace_det_eq : ∃ σ : URep Z, σ.dim = Fintype.card ι ∧ (∀ z, σ.char z = (π (toKer Z z)).trace) ∧
    ∀ (c : ℂ) z, (1 - c • σ.hom z).det = (1 - c • π (toKer Z z)).det := by
  obtain ⟨B, ρ, u, e⟩ := exists_conj_unitary π
  refine ⟨.ofKer ρ u, rfl, fun z => (congrArg _ (e _)).trans (trace_units_conj ..), fun c z => ?_⟩
  rw [eq_comm, ← det_units_conj B]; simp [e, mul_sub, sub_mul]

end

theorem URep.integral_char (σ : URep Z) : ∫ g, σ.char g ∂haar Z = Module.finrank ℂ ↥(⨅ g : Z.ker, LinearMap.ker (σ.hom g - 1).toLin') :=
  integral_trace_eq_finrank ⟨σ.hom.comp Z.ker.subtype, σ.continuous.comp continuous_subtype_val⟩

variable (Z) in
def polys : StarSubalgebra ℂ (Z → ℂ) :=
  { carrier := {f | ∃ (σ : URep Z) (M : _), σ.coeff M = f}
    mul_mem' := by
      rintro _ _ ⟨σ, M, rfl⟩ ⟨ρ, N, rfl⟩
      exact ⟨σ.prod ρ, M ⊗ₖ N, by ext; simp [URep.coeff, ← mul_kronecker_mul, trace_kronecker]⟩, add_mem' := by
      rintro _ _ ⟨σ, M, rfl⟩ ⟨ρ, N, rfl⟩
      exact ⟨σ.sum ρ, fromBlocks M 0 0 N, by ext; simp [URep.coeff, fromBlocks_multiply, Matrix.trace]⟩
    algebraMap_mem' c := ⟨.one Z, c • 1, by ext; simp [URep.coeff]⟩
    star_mem' := by
      rintro _ ⟨σ, M, rfl⟩
      exact ⟨σ.bar, M.map conj, by ext; simp [URep.coeff, Matrix.trace, Matrix.mul_apply]⟩ }

theorem URep.coeff_mem (σ : URep Z) (M) : σ.coeff M ∈ polys Z := ⟨σ, M, rfl⟩
theorem URep.char_mem (σ : URep Z) : σ.char ∈ polys Z := ⟨σ, 1, σ.coeff_one⟩
theorem URep.entry_mem (σ : URep Z) (i j) : (σ.hom · i j) ∈ polys Z := ⟨σ, single j i 1, by ext; simp [coeff, trace_single_mul]⟩

namespace polys
variable {f : Z → ℂ} (h : f ∈ polys Z)
include h

protected theorem continuous : Continuous f := by obtain ⟨σ, M, rfl⟩ := h; (have fRule := @URep.continuous_coeff; fun_prop)
theorem real_mul (t z) : f (Z.real t * z) = f z := by obtain ⟨σ, M, rfl⟩ := h; simp [URep.coeff]

theorem bdd : ∃ c, ∀ z, ‖f z‖ ≤ c :=
  (Z.isCompact_ker.exists_bound_of_continuousOn (polys.continuous h).continuousOn).imp fun _ k z => real_mul h _ z ▸ k _ (Z.pos_phase z)

theorem translate (a b : Z) : (fun z => f (a * z * b)) ∈ polys Z := by
  obtain ⟨σ, M, rfl⟩ := h
  exact ⟨σ, σ.hom b * M * σ.hom a, by ext; simp [URep.coeff, mul_assoc, trace_mul_comm (σ.hom b)]⟩

protected theorem inv : (fun z => f z⁻¹) ∈ polys Z := by
  obtain ⟨σ, M, rfl⟩ := h
  exact ⟨σ.bar, Mᵀ, by ext; simpa [URep.coeff, Matrix.trace, Matrix.mul_apply, σ.inv_apply] using Finset.sum_comm⟩

theorem mem_span : f ∈ Submodule.span ℂ {f : Z → ℂ | ∃ σ : URep Z, σ.Irreducible ∧ ∃ i j, (σ.hom · i j) = f} := by
  obtain ⟨σ, M, rfl⟩ := h
  obtain ⟨κ, _, ρ, V, h, e⟩ := σ.decompose
  have : σ.coeff M = ∑ k, ∑ i, ∑ j, ((V k)ᴴ * M * V k) i j • ((ρ k).hom · j i) := by
    ext z
    simp only [URep.coeff, e, Finset.mul_sum, trace_sum, Finset.sum_apply]
    congr with k
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
  rw [this]
  exact sum_mem fun k _ => sum_mem fun i _ => sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (h k).1, _, _, rfl⟩)

end polys
end GaussianFoundations.Zeros
end
end

-- Zeros/HarmonicAnalysis/PeterWeyl.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set InnerProductSpace ComplexConjugate
variable {Z : Flow}

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : Z.ker →* H →ₗ[ℂ] H)
  (u : ∀ g x y, ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ) (c : ∀ v, Continuous (L · v))
include u c

private theorem map_eq_one_of_forall_unitaryRep [FiniteDimensional ℂ H] {a : Z.ker} (h : ∀ σ : URep Z, σ.hom a = 1) : L a = 1 := by
  let e := LinearMap.toMatrixOrthonormal (stdOrthonormalBasis ℂ H)
  have k : Continuous fun g => e (L g) := continuous_matrix fun i j => by
    simpa only [e, LinearMap.toMatrixOrthonormal_apply_apply] using continuous_const.inner (c _)
  clear_value e
  simpa using h (.ofKer ⟨⟨⟨fun g => e (L g), by simp⟩, by simp⟩, k⟩ fun g => by
    change star (e (L g)) * e (L g) = 1
    rw [← map_star, show star (L g) = L g⁻¹ from ((LinearMap.eq_adjoint_iff ..).2 (u g)).symm, ← map_mul, ← map_mul]; simp)

theorem eq_zero_of_orthogonal [CompleteSpace H] {v : H}
    (h : ∀ W : Submodule ℂ H, FiniteDimensional ℂ W → (∀ g, ∀ w ∈ W, L g w ∈ W) → v ∈ Wᗮ) : v = 0 := by
  have i : Integrable (fun g => rankOne ℂ (L g v) (L g v)) (haar Z) := integrable_haar <|
    Continuous.clm_apply (f := fun g => ContinuousLinearMap.smulRightL ℂ H H (innerSL ℂ (L g v)))
      ((ContinuousLinearMap.smulRightL ℂ H H).continuous.comp ((innerSL ℂ).continuous.comp (c v))) (c v)
  let T : H →L[ℂ] H := ∫ g, rankOne ℂ (L g v) (L g v) ∂haar Z
  have eq (x y) : ⟪x, T y⟫_ℂ = ∫ g, ⟪x, L g v⟫_ℂ * ⟪L g v, y⟫_ℂ ∂haar Z := by
    rw [ContinuousLinearMap.integral_apply i, ← integral_inner (i.apply_continuousLinearMap y)]
    simp only [inner_right_rankOne_apply]
  have k : IsCompactOperator T := ((compactOperator (.id ℂ) H H).restrictScalars ℝ).convex.integral_mem isClosed_setOfPred_isCompactOperator
    (.of_forall fun g => (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (L g v))).clm_comp (.toSpanSingleton ℂ (L g v))) i
  clear_value T
  have s (x y) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by rw [← inner_conj_symm, eq, eq, ← integral_conj]; simp [mul_comm]
  have comm (g y) : T (L g y) = L g (T y) := ext_inner_left ℂ fun x => by
    rw [← u, eq, eq, ← integral_mul_left_eq_self _ g]
    congr with k
    rw [← u g _ y, u g x]; simp [← Module.End.mul_apply, ← map_mul]
  have : T v ∈ (⨆ μ, Module.End.eigenspace (T : Module.End ℂ H) μ)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ y m
    rw [← s, show T y = μ • y by simpa using m, inner_smul_left]
    rcases eq_or_ne μ 0 with rfl | n
    · simp
    rw [h _ (ContinuousLinearMap.finite_dimensional_eigenspace k μ n) (by simp +contextual [comm]) y m, mul_zero]
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot k s, Submodule.mem_bot] at this
  have e := eq v v
  simp only [this, inner_zero_right, ← inner_conj_symm (L _ v) v, Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal] at e
  by_contra n
  exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := haar Z) (f := fun g => ‖⟪v, L g v⟫_ℂ‖ ^ 2) (x := 1)
    ((continuous_const.inner (c v)).norm.pow 2) (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa)).ne (mod_cast e)

end

theorem eq_one_of_forall_unitaryRep {a : Z.ker} (h : ∀ σ : URep Z, σ.hom a = 1) : a = 1 := by
  let l (g : Z.ker) := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (measurePreserving_mul_left (haar Z) g⁻¹)
  have act (g f) : l g f = DomMulAct.mk g⁻¹ • f := rfl
  let L : Z.ker →* Lp ℂ 2 (haar Z) →ₗ[ℂ] Lp ℂ 2 (haar Z) := ⟨⟨fun g => (l g).toLinearMap, LinearMap.ext fun f => by simp [act]⟩,
    fun g h => LinearMap.ext fun f => by simpa [act] using (smul_smul (DomMulAct.mk g)⁻¹ (DomMulAct.mk h)⁻¹ f).symm⟩
  have u (g x y) : ⟪L g⁻¹ x, y⟫_ℂ = ⟪x, L g y⟫_ℂ := by rw [← (l g).inner_map_map]; simp [L, act]
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have c (v) : Continuous (L · v) := (DomMulAct.continuous_mk.comp (continuous_inv (G := Z.ker))).smul (continuous_const (y := v))
  have key (v) : L a⁻¹ v = v := sub_eq_zero.1 <| eq_zero_of_orthogonal L u c fun W _ inv => (W.mem_orthogonal' _).2 fun w m => by
    have := map_eq_one_of_forall_unitaryRep (H := W) (Representation.subrepresentation L W inv) (fun g x y => u g x y) (fun w => (c w).subtype_mk _) h
    rw [inner_sub_left, u, show L a w = w from congr(($this ⟨w, m⟩).1), sub_self]
  let f : C(Z.ker, ℂ) := ⟨fun g => (dist g 1 : ℝ), by fun_prop⟩
  have : f.comp (.mulLeft a⁻¹⁻¹) = f := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (haar Z) (key (f.toLp 2 _ ℂ))
  simpa [f] using congr($this 1)

theorem polys.separates {g h : Z.ker} (n : g ≠ h) : ∃ p ∈ polys Z, p g ≠ p h := by
  contrapose! n
  refine mul_inv_eq_one.1 (eq_one_of_forall_unitaryRep fun σ => ?_)
  simp [show σ.hom g = σ.hom h from Matrix.ext fun i j => n _ (σ.entry_mem i j)]

theorem polys.dense {f : Z.ker → ℂ} (c : Continuous f) {ε : ℝ} (pos : 0 < ε) : ∃ p ∈ polys Z, ∀ g : Z.ker, ‖f g - p g‖ ≤ ε := by
  let F : C(Z.ker, ℂ) →⋆ₐ[ℂ] Z → ℂ := ⟨⟨⟨⟨⟨fun f z => f (toKer Z z), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ => rfl⟩
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints ((polys Z).comap F) fun g h n => by
    obtain ⟨p, m, n⟩ := polys.separates n
    refine ⟨_, ⟨⟨fun g => p g, (polys.continuous m).comp continuous_subtype_val⟩, ?_, rfl⟩, n⟩
    change (fun z => p (Z.real _ * z)) ∈ polys Z
    simpa only [polys.real_mul m]
  obtain ⟨p, m, l⟩ := Metric.mem_closure_iff.1 (this.ge (StarSubalgebra.mem_top (x := ⟨f, c⟩))) ε pos
  exact ⟨fun z => p (toKer Z z), m, fun g => by simpa [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist g).trans l.le⟩

theorem polys.mean_conj {p : Z → ℂ} (m : p ∈ polys Z) : (fun z => ∫ g, p (g * z * (g : Z)⁻¹) ∂haar Z) ∈ Submodule.span ℂ (Irr Z) := by
  refine And.right (a := Continuous p) ?_
  replace m := polys.mem_span m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨σ, h, i, j, rfl⟩ := m
    refine ⟨by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; have hHom := σ.continuous; fun_prop), ?_⟩
    convert Submodule.smul_mem _ ((1 : Matrix _ _ ℂ) i j / σ.dim) (Submodule.subset_span (s := Irr Z) ⟨σ, h, rfl⟩) using 1
    ext z
    simp only [map_mul]
    exact (let hCongr1 := h.average (σ.hom z); congr(($hCongr1) i j)).trans (by simp [URep.char]; ring)
  | zero => exact ⟨continuous_const, by simp [← Pi.zero_def]⟩
  | add p q _ _ h k =>
    refine ⟨h.1.add k.1, ?_⟩
    convert add_mem h.2 k.2 using 1
    exact funext fun z => integral_add (integrable_haar (h.1.comp (by fun_prop))) (integrable_haar (k.1.comp (by fun_prop)))
  | smul a p _ h => exact ⟨h.1.const_smul a, by simpa [integral_const_mul, Pi.smul_def] using Submodule.smul_mem _ a h.2⟩

theorem Irr.dense {f : Z.ker → ℂ} (c : Continuous f) (comm : ∀ x y, f (x * y) = f (y * x)) {ε : ℝ} (pos : 0 < ε) :
    ∃ p ∈ Submodule.span ℂ (Irr Z), ∀ g : Z.ker, ‖f g - p g‖ ≤ ε := by
  obtain ⟨p, m, h⟩ := polys.dense c pos
  refine ⟨_, polys.mean_conj m, fun x => ?_⟩
  have k := polys.continuous m
  have := norm_integral_le_of_norm_le_const (μ := haar Z) (.of_forall fun g => h (g * x * g⁻¹))
  rw [integral_sub (integrable_haar (by fun_prop)) (integrable_haar (by fun_prop))] at this
  simpa [comm _ _⁻¹] using this

variable (Z) in
theorem Irr.countable : (Irr Z).Countable := by
  let f (χ : Irr Z) : Lp ℂ 2 (haar Z) := ContinuousMap.toLp 2 _ ℂ ⟨fun g => χ.1 g, (Irr.continuous χ.2).comp continuous_subtype_val⟩
  have e (χ ψ) : ⟪f ψ, f χ⟫_ℂ = _ := (ContinuousMap.inner_toLp ..).trans (Irr.orthonormal χ.2 ψ.2)
  clear_value f
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  refine Pairwise.countable_of_isOpen_disjoint (s := fun χ => Metric.ball (f χ) (1 / 2)) (fun χ ψ n => Metric.ball_disjoint_ball ?_)
    (fun _ => Metric.isOpen_ball) (by simp)
  rw [dist_eq_norm, norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_sub_sub_self]
  norm_num [e, Subtype.val_inj, n, n.symm, -inner_self_eq_norm_sq_to_K]

end GaussianFoundations.Zeros
end
end

-- Zeros/HarmonicAnalysis/FourierTransform.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate
open Complex (I)
open scoped Matrix Matrix.Norms.Frobenius
variable {Z : Flow} {A B : Z → ℝ}

section
variable {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ)

theorem frobenius_sq : ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]; simp

theorem trace_star_mul : (Mᴴ * M).trace = (‖M‖ ^ 2 : ℝ) := by
  rw [frobenius_sq, Finset.sum_comm]; simp [Matrix.trace, Matrix.mul_apply, Complex.conj_mul']

theorem norm_trace_mul_le : ‖(M * N).trace‖ ≤ ‖M‖ * ‖N‖ := by
  have := Real.sum_mul_le_sqrt_mul_sqrt .univ (fun p : ι × ι => ‖M p.1 p.2‖) fun p => ‖Nᵀ p.1 p.2‖
  simp only [Fintype.sum_prod_type, ← frobenius_sq, Real.sqrt_sq, norm_nonneg, Matrix.frobenius_norm_transpose] at this
  exact (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => norm_mul_le ..).trans this

end

def halfMass (A : Z → ℝ) : ℝ := ∫ z, Real.exp (Z.pos z / 2) * |A z|

theorem halfMass_nonneg (A : Z → ℝ) : 0 ≤ halfMass A := integral_nonneg fun _ => by dsimp; positivity

theorem IsBdd.integrable_exp_mul (a : IsBdd A) (s : ℂ) {f : Z → ℂ} (c : Continuous f) :
    Integrable fun z => A z * Complex.exp (s * Z.pos z) * f z := by
  simpa [mul_assoc] using a.integrable_smul (μ := volume) (f := fun z => Complex.exp (s * Z.pos z) * f z) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))

namespace URep
variable (σ : URep Z) (s : ℂ) (t : ℝ)

def hat (A : Z → ℝ) : Matrix σ.ι σ.ι ℂ := matrixIntegral₂ volume fun z => (A z * Complex.exp (s * Z.pos z)) • σ.hom z

theorem hat_apply (A i j) : σ.hat s A i j = ∫ z, A z * Complex.exp (s * Z.pos z) * σ.hom z i j := rfl

theorem integrable_hat (a : IsBdd A) (i j) : Integrable fun z => ((A z * Complex.exp (s * Z.pos z)) • σ.hom z) i j :=
  a.integrable_exp_mul s (σ.continuous_entry i j)

@[simp] theorem hat_zero : σ.hat s 0 = 0 := by ext; simp [hat_apply]
@[simp] theorem hat_smul (c : ℝ) (A) : σ.hat s (c • A) = c • σ.hat s A := by ext; simp [hat_apply, mul_assoc, integral_const_mul]
@[simp] theorem hat_neg (A) : σ.hat s (-A) = -σ.hat s A := by ext; simp [hat_apply, integral_neg]

theorem hat_add (a : IsBdd A) (b : IsBdd B) : σ.hat s (A + B) = σ.hat s A + σ.hat s B := by
  ext i j; simpa [hat_apply, add_mul] using integral_add (σ.integrable_hat s a i j) (σ.integrable_hat s b i j)

theorem hat_sub (a : IsBdd A) (b : IsBdd B) : σ.hat s (A - B) = σ.hat s A - σ.hat s B := by simp [sub_eq_add_neg, σ.hat_add s a b.neg]

theorem hat_sum {κ : Type*} {S : Finset κ} {F : κ → Z → ℝ} (h : ∀ k ∈ S, IsBdd (F k)) : σ.hat s (∑ k ∈ S, F k) = ∑ k ∈ S, σ.hat s (F k) := by
  ext i j; simpa [hat_apply, Finset.sum_mul, Matrix.sum_apply] using integral_finsetSum S fun k m => σ.integrable_hat s (h k m) i j

set_option maxHeartbeats 1200000 in
theorem hat_transpose (A) : σ.hat s (transpose A) = (σ.hat (1 - conj s) A)ᴴ := by
  ext i j
  rw [hat_apply, ← integral_inv_eq_self, Matrix.conjTranspose_apply, hat_apply, Complex.star_def, ← integral_conj]
  congr with z
  simp [transpose, inv_apply, ← Complex.exp_conj, Flow.exp, sub_mul, Complex.exp_sub, Complex.exp_neg]; left; ring

theorem hat_transpose' (A) : σ.hat (1 / 2 + t * I) (transpose A) = (σ.hat (1 / 2 + t * I) A)ᴴ := by
  rw [hat_transpose]; congr 2; simp [map_ofNat]; ring

theorem hat_bar (A) : σ.bar.hat s A = (σ.hat (conj s) A).map conj := by
  ext; rw [hat_apply]; simp [hat_apply, ← integral_conj, ← Complex.exp_conj]

theorem hat_shift (a : IsBdd A) (z : Z) : σ.hat s (shift z A) = Complex.exp (s * Z.pos z) • (σ.hat s A * σ.hom z) := by
  ext i j
  rw [hat_apply, ← integral_mul_right_eq_self _ z, hat, matrixIntegral_mul (σ.integrable_hat s a), Matrix.smul_apply, matrixIntegral_apply, ← integral_smul]
  congr with y; simp [shift, mul_add, Complex.exp_add]; ring

theorem hat_leftShift₂ (a : IsBdd A) (z : Z) : σ.hat s (leftShift₂ z A) = Complex.exp (s * Z.pos z) • (σ.hom z * σ.hat s A) := by
  ext i j
  rw [hat_apply, ← integral_mul_left_eq_self _ z, hat, mul_matrixIntegral (σ.integrable_hat s a), Matrix.smul_apply, matrixIntegral_apply, ← integral_smul]
  congr with y; simp [leftShift₂, mul_add, Complex.exp_add]; ring

theorem hat_conv (a : IsBdd A) (b : IsBdd B) : σ.hat s (conv A B) = σ.hat s A * σ.hat s B := by
  ext i j
  have := integral_conv_smul a b (f := fun z => Complex.exp (s * Z.pos z) * σ.hom z i j) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; (have seriesRule := @GaussianFoundations.Zeros.URep.continuous_entry; have hHom := σ.continuous; fun_prop)))
  simp only [Complex.real_smul, ← mul_assoc] at this
  rw [hat_apply, this, hat, matrixIntegral_mul (σ.integrable_hat s a), matrixIntegral_apply]
  congr with x
  have := (let hCongr1 := σ.hat_leftShift₂ s b x; congr(($hCongr1) i j))
  rw [hat_apply, ← integral_mul_left_eq_self _ x] at this
  simp only [leftShift₂, inv_mul_cancel_left] at this
  rw [this]; simp [mul_assoc]

theorem hat_eq_integral (a : IsBdd A) : σ.hat s A = ∫ z, A z • Complex.exp (s * Z.pos z) • σ.hom z := by
  ext i j
  refine .trans ?_ ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.integral_comp_comm (a.integrable_smul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; (have seriesRule := @GaussianFoundations.Zeros.URep.continuous_entry; have hHom := σ.continuous; fun_prop)))))
  exact integral_congr_ae (.of_forall fun _ => (mul_assoc ..).trans Complex.real_smul.symm)

theorem norm_hat_apply_le (a : IsBdd A) (i j) : ‖σ.hat (1 / 2 + t * I) A i j‖ ≤ halfMass A :=
  norm_integral_le_of_norm_le (a.abs.continuous_mul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))).integrable <| .of_forall fun z =>
    (norm_mul_le_of_le le_rfl (σ.norm_entry_le z i j)).trans (by simp [Complex.norm_exp, mul_comm, div_eq_mul_inv])

theorem continuous_hat (a : IsBdd A) : Continuous fun t : ℝ => σ.hat (1 / 2 + t * I) A := continuous_matrix fun i j =>
  continuous_of_dominated (fun _ => (σ.integrable_hat _ a i j).1) (fun _ => .of_forall fun _ => by simp [Complex.norm_exp])
    (σ.integrable_hat (1 / 2) a i j).norm (.of_forall fun _ => by dsimp; fun_prop)

def mean (c : Z → ℂ) : Matrix σ.ι σ.ι ℂ := .of fun i j => ∫ g, c g * σ.hom g i j ∂haar Z

theorem mean_apply (c i j) : σ.mean c i j = ∫ g, c g * σ.hom g i j ∂haar Z := rfl

theorem hat_pos_mul (φ : ℝ → ℝ) {c : Z → ℝ} (h : ∀ t z, c (Z.real t * z) = c z) :
    σ.hat s (fun z => φ (Z.pos z) * c z) = (∫ ξ : ℝ, φ ξ * Complex.exp (s * ξ)) • σ.mean (c ·) := by
  ext i j
  refine .trans ?_ (integral_pos_mul (c := fun z => c z * σ.hom z i j) _ (by simp [h]))
  rw [hat_apply]; congr with z; push_cast; ring

theorem Irreducible.mean_one {σ : URep Z} (h : σ.Irreducible) (n : σ.char ≠ 1) (c : ℂ) : σ.mean (fun _ => c) = 0 := by
  ext i j; simpa [mean_apply, integral_const_mul] using .inr (by simpa using h.schur_ne one_irreducible (by simpa) i j () ())

theorem norm_hom_mul (z) (M : Matrix σ.ι σ.ι ℂ) : ‖σ.hom z * M‖ = ‖M‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj, ← trace_star_mul, ← trace_star_mul,
    Matrix.conjTranspose_mul, conjTranspose_hom, mul_assoc, ← mul_assoc _ _ M, inv_mul, one_mul]

set_option maxHeartbeats 1200000 in
theorem norm_hat_mul_le (a : IsBdd A) (M : Matrix σ.ι σ.ι ℂ) : ‖σ.hat (1 / 2 + t * I) A * M‖ ≤ halfMass A * ‖M‖ := by
  rw [σ.hat_eq_integral _ a, ← integral_mul_const_of_integrable (a.integrable_smul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; (have seriesRule := @GaussianFoundations.Zeros.URep.continuous_entry; have hHom := σ.continuous; fun_prop)))), halfMass, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z => ?_))
  simp [norm_smul, norm_hom_mul, Complex.norm_exp]; ring_nf

theorem trace_eq (a : IsBdd A) : trace σ.char t A = (σ.hat (1 / 2 + t * I) A).trace := by
  rw [hat, trace_matrixIntegral (σ.integrable_hat _ a)]; simp [trace, char]

theorem trace_transpose_conv (a : IsBdd A) : trace σ.char t (conv (transpose A) A) = (‖σ.hat (1 / 2 + t * I) A‖ ^ 2 : ℝ) := by
  rw [σ.trace_eq t (a.transpose.conv a), σ.hat_conv _ a.transpose a, hat_transpose', trace_star_mul]

theorem normSq_eq (a : IsBdd A) : normSq σ.char t A = ‖σ.hat (1 / 2 + t * I) A‖ ^ 2 := (let hCongr1 := σ.trace_transpose_conv t a; congr(($hCongr1).re))

theorem normSq_eq_sum (a : IsBdd A) : normSq σ.char t A = ∑ i, ∑ j, ‖σ.hat (1 / 2 + t * I) A i j‖ ^ 2 := by rw [σ.normSq_eq t a, frobenius_sq]

end URep

section
variable (χ : Z → ℂ) (t c : ℝ) (A)

@[simp] theorem trace_zero : trace χ t 0 = 0 := by simp [trace]
@[simp] theorem trace_smul : trace χ t (c • A) = c * trace χ t A := by simp [trace, mul_assoc, integral_const_mul]
@[simp] theorem trace_neg : trace χ t (-A) = -trace χ t A := by simp [trace, integral_neg]
theorem trace_star : trace (star χ) (-t) A = conj (trace χ t A) := by simp [trace, ← integral_conj, ← Complex.exp_conj, map_ofNat]
@[simp] theorem normSq_zero : normSq χ t 0 = 0 := by simp [normSq]
@[simp] theorem normSq_smul : normSq χ t (c • A) = c ^ 2 * normSq χ t A := by simp [normSq, sq, mul_assoc]
@[simp] theorem normSq_neg : normSq χ t (-A) = normSq χ t A := by simp [normSq]
theorem normSq_star : normSq (star χ) (-t) A = normSq χ t A := by simp [normSq, trace_star]

theorem normSq_leftShift₂ (z : Z) : normSq χ t (leftShift₂ z A) = Z.exp z * normSq χ t A := by simp [normSq, transpose_leftShift₂, shift_conv, leftShift₂_leftShift₂]

end

namespace Irr
variable {χ : Z → ℂ} (h : χ ∈ Irr Z) (t : ℝ) (a : IsBdd A) (b : IsBdd B)
include h a

theorem trace_transpose : trace χ t (transpose A) = conj (trace χ t A) := by
  obtain ⟨σ, -, rfl⟩ := h; rw [σ.trace_eq t a, σ.trace_eq t a.transpose, σ.hat_transpose']; simp

theorem normSq_nonneg : 0 ≤ normSq χ t A := by obtain ⟨σ, -, rfl⟩ := h; rw [σ.normSq_eq t a]; positivity

theorem normSq_transpose : normSq χ t (transpose A) = normSq χ t A := by
  obtain ⟨σ, -, rfl⟩ := h; rw [σ.normSq_eq t a, σ.normSq_eq t a.transpose, σ.hat_transpose']; simp

theorem normSq_shift (z : Z) : normSq χ t (shift z A) = Z.exp z * normSq χ t A := by
  rw [← normSq_transpose h t (a.shift z), transpose_shift, normSq_smul, normSq_leftShift₂, normSq_transpose h t a, Z.exp_inv]; field_simp

theorem normSq_le : normSq χ t A ≤ (‖χ 1‖ * halfMass A) ^ 2 := by
  obtain ⟨σ, -, rfl⟩ := h
  rw [σ.normSq_eq_sum t a]
  exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (σ.norm_hat_apply_le t a i j) 2).trans_eq (by simp; ring)

include b

theorem trace_add : trace χ t (A + B) = trace χ t A + trace χ t B := by
  obtain ⟨σ, -, rfl⟩ := h; simp [σ.trace_eq t, a, b, a.add b, σ.hat_add]

theorem trace_sub : trace χ t (A - B) = trace χ t A - trace χ t B := by simp [sub_eq_add_neg, trace_add h t a b.neg]

theorem trace_conv_comm : trace χ t (conv A B) = trace χ t (conv B A) := by
  obtain ⟨σ, -, rfl⟩ := h; rw [σ.trace_eq t (a.conv b), σ.trace_eq t (b.conv a), σ.hat_conv _ a b, σ.hat_conv _ b a, Matrix.trace_mul_comm]

theorem norm_trace_conv_le : ‖trace χ t (conv A B)‖ ≤ √(normSq χ t A) * √(normSq χ t B) := by
  obtain ⟨σ, -, rfl⟩ := h; simp [σ.trace_eq t (a.conv b), σ.hat_conv, σ.normSq_eq, a, b, norm_trace_mul_le]

theorem normSq_add : normSq χ t (A + B) = normSq χ t A + normSq χ t B + 2 * (trace χ t (conv (transpose A) B)).re := by
  have := trace_transpose h t (a.transpose.conv b)
  rw [transpose_conv, transpose_transpose] at this
  simp (disch := apply_rules [IsBdd.add, IsBdd.conv, IsBdd.transpose]) only [normSq, transpose_add, add_conv, conv_add, trace_add h, this]
  simp; ring

theorem sqrt_normSq_add_le : √(normSq χ t (A + B)) ≤ √(normSq χ t A) + √(normSq χ t B) := by
  obtain ⟨σ, -, rfl⟩ := h; simp [σ.normSq_eq, σ.hat_add, a, b, a.add b, norm_add_le]

theorem normSq_conv_le : normSq χ t (conv A B) ≤ normSq χ t A * normSq χ t B := by
  obtain ⟨σ, -, rfl⟩ := h; simp only [σ.normSq_eq, σ.hat_conv, a, b, a.conv b, ← mul_pow]; gcongr; exact norm_mul_le ..

theorem normSq_conv_le_right : normSq χ t (conv A B) ≤ halfMass A ^ 2 * normSq χ t B := by
  obtain ⟨σ, -, rfl⟩ := h; simp only [σ.normSq_eq, σ.hat_conv, a, b, a.conv b, ← mul_pow]; gcongr; exact σ.norm_hat_mul_le t a _

end Irr
end GaussianFoundations.Zeros
end
end

-- Zeros/HarmonicAnalysis/TestFunctions.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open MeasureTheory Set ComplexConjugate
open Complex (I)
open scoped ContDiff Matrix.Norms.Frobenius Convolution
variable {Z : Flow} {A B : Z → ℝ} {φ : ℝ → ℝ} {p : Z → ℂ}

theorem tilde_decay (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (n : ℕ) : ∃ C, ∀ t : ℝ, (1 + t ^ 2) ^ n * ‖tilde φ t‖ ≤ C := by
  have (n : ℕ) : ∃ C, ∀ t : ℝ, ‖(1 / 2 + t * I) ^ n * tilde φ t‖ ≤ C := by
    induction n generalizing φ with
    | zero =>
      refine ⟨∫ ξ, |φ ξ| * Real.exp (2⁻¹ * ξ), fun t => ?_⟩
      rw [pow_zero, one_mul]; exact (norm_integral_le_integral_norm _).trans (by simp [Complex.norm_exp])
    | succ n ih =>
      obtain ⟨e, d'⟩ := contDiff_infty_iff_deriv.1 d
      refine (ih d' k.deriv).imp fun C h t => le_of_eq_of_le ?_ (h t)
      have i {ψ : ℝ → ℝ} {g : ℝ → ℂ} (d : ContDiff ℝ ∞ ψ) (k : HasCompactSupport ψ) (c : Continuous g) : Integrable fun x => ψ x * g x :=
        ((Complex.continuous_ofReal.comp d.continuous).mul c).integrable_of_hasCompactSupport (k.comp_left Complex.ofReal_zero).mul_right
      unfold tilde
      generalize 1 / 2 + t * I = s
      have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => (e x).hasDerivAt.ofReal_comp)
        (fun x _ => (hasDerivAt_const_mul s).cexp.comp_ofReal) (i d k (by fun_prop)) (i d' k.deriv (by fun_prop)) (i d k (by fun_prop))
      simp only [← mul_assoc, integral_mul_const] at this
      rw [← neg_eq_iff_eq_neg.2 this]; simp; ring
  obtain ⟨C, h⟩ := this (2 * n)
  refine ⟨4 ^ n * C, fun t => ?_⟩
  grw [← h t, norm_mul, norm_pow, pow_mul, ← mul_assoc, ← mul_pow]
  gcongr
  simp [Complex.sq_norm, Complex.normSq_apply]; nlinarith

protected theorem polys.re (m : p ∈ polys Z) : (fun z => ((p z).re : ℂ)) ∈ polys Z := by
  convert SMulMemClass.smul_mem (2⁻¹ : ℂ) (add_mem m (star_mem m)) using 1
  ext; simp [-smul_add, Complex.add_conj]

theorem polys.finite (m : p ∈ polys Z) : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → σ.mean p = 0 := by
  classical
  simp only [← Matrix.ext_iff, URep.mean_apply, Matrix.zero_apply]
  refine And.right (a := Continuous p) ?_
  replace m := polys.mem_span m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨ρ, h, x, y, rfl⟩ := m
    exact ⟨by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop), {ρ.bar.char}, fun σ k n i j => by simpa [mul_comm] using k.schur_ne h.bar (Finset.notMem_singleton.1 n) i j x y⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | smul a q _ h => exact ⟨h.1.const_smul a, h.2.imp fun F h => by simp +contextual [mul_assoc, integral_const_mul, h]⟩
  | add q r _ _ h k =>
    obtain ⟨c, F, h⟩ := h
    obtain ⟨d, G, k⟩ := k
    refine ⟨c.add d, F ∪ G, fun σ irr n i j => ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.notMem_union] at n ⊢
    rw [integral_add (integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))) (integrable_haar (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop))), h σ irr n.1, k σ irr n.2, add_zero]

namespace flowTestFunctions

theorem mem (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) : (fun z => φ (Z.pos z) * (p z).re) ∈ flowTestFunctions Z := by
  obtain ⟨σ, M, rfl⟩ := m; exact Submodule.subset_span ⟨φ, σ, M, d, k, rfl⟩

theorem comp_pos (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) : (fun z => φ (Z.pos z)) ∈ flowTestFunctions Z := by simpa using mem d k (one_mem (polys Z))

theorem re_mem {φ : ℝ → ℂ} (d : ContDiff ℝ ∞ φ) (k : HasCompactSupport φ) (m : p ∈ polys Z) : (fun z => (φ (Z.pos z) * p z).re) ∈ flowTestFunctions Z := by
  simpa [Pi.add_def, sub_eq_add_neg] using add_mem (mem (Complex.reCLM.contDiff.comp d) (k.comp_left rfl) m)
    (mem (Complex.imCLM.contDiff.comp d) (k.comp_left rfl) (SMulMemClass.smul_mem I m))

protected theorem induction {P : ∀ A, A ∈ flowTestFunctions Z → Prop}
    (gen : ∀ φ p d k m, P (fun z => φ (Z.pos z) * (p z).re) (mem (φ := φ) (p := p) d k m))
    (add : ∀ A B a b, P A a → P B b → P (A + B) (add_mem a b)) (a : A ∈ flowTestFunctions Z) : P A a := by
  suffices ∀ c : ℝ, P (c • A) (Submodule.smul_mem _ c a) by simpa using this 1
  induction a using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨φ, σ, M, d, k, rfl⟩ := m
    intro c; simpa [Pi.smul_def, mul_assoc, URep.coeff] using gen (c * φ ·) _ (contDiff_const.mul d) k.mul_left (σ.coeff_mem M)
  | zero => intro c; simpa [← Pi.zero_def] using gen 0 0 contDiff_const .zero (zero_mem _)
  | add A B _ _ h k => intro c; simpa using add _ _ _ _ (h c) (k c)
  | smul t A _ h => intro c; simpa [mul_smul] using h (c * t)

section
variable (a : A ∈ flowTestFunctions Z)
include a

protected theorem continuous : Continuous A := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => have := polys.continuous m; have := d.continuous; (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)
  | add _ _ _ _ h k => exact h.add k

protected theorem compact : HasCompactSupport A := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => exact (hasCompactSupport_comp_pos k).mul_right
  | add _ _ _ _ h k => exact h.add k

theorem isBdd : IsBdd A := .of_continuous (flowTestFunctions.continuous a) (flowTestFunctions.compact a)
theorem isOpenProfile (p : 0 ≤ A) : IsOpenProfile A := .of_continuous (flowTestFunctions.continuous a) (flowTestFunctions.compact a) p

theorem smooth_mul (e : ContDiff ℝ ∞ φ) : (fun z => φ (Z.pos z) * A z) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen ψ p d k m => simpa [mul_assoc] using mem (e.mul d) k.mul_left m
  | add _ _ _ _ h k => simpa [mul_add, Pi.add_def] using add_mem h k

theorem poly_mul (n : p ∈ polys Z) : (fun z => (p z).re * A z) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ q d k m =>
    convert mem d k (SMulMemClass.smul_mem (2⁻¹ : ℂ) (mul_mem (add_mem n (star_mem n)) m)) using 2
    simp; ring
  | add _ _ _ _ h k => simpa [mul_add, Pi.add_def] using add_mem h k

protected theorem mul (b : B ∈ flowTestFunctions Z) : A * B ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => simpa [mul_assoc, Pi.mul_def] using smooth_mul (poly_mul b m) d
  | add _ _ _ _ h k => simpa [add_mul] using add_mem h k

theorem translate (x y : Z) : (fun z => A (x * z * y)) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m =>
    simpa using mem (φ := fun ξ => φ (Z.pos x + ξ + Z.pos y)) (by fun_prop)
      (k.comp_homeomorph ((Homeomorph.addLeft _).trans (.addRight _))) (polys.translate m x y)
  | add _ _ _ _ h k => exact add_mem h k

protected theorem shift (z : Z) : shift z A ∈ flowTestFunctions Z := by unfold shift; simpa using translate a 1 z⁻¹
protected theorem leftShift_mem_testFunctions (z : Z) : leftShift₂ z A ∈ flowTestFunctions Z := by unfold leftShift₂; simpa using translate a z⁻¹ 1

protected theorem inv : (fun z => A z⁻¹) ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | gen φ p d k m => simpa using mem (φ := fun ξ => φ (-ξ)) (by fun_prop) (k.comp_homeomorph (.neg ℝ)) (polys.inv m)
  | add _ _ _ _ h k => exact add_mem h k

protected theorem transpose : transpose A ∈ flowTestFunctions Z := by
  unfold transpose; simpa [Real.exp_neg, Flow.exp] using smooth_mul (φ := fun ξ => Real.exp (-ξ)) (flowTestFunctions.inv a) (by fun_prop)

set_option maxHeartbeats 950000 in
theorem conv_bdd (b : IsBdd B) : conv A B ∈ flowTestFunctions Z := by
  induction a using flowTestFunctions.induction with
  | add _ _ x y h k => rw [add_conv (isBdd x) (isBdd y) b]; exact add_mem h k
  | gen φ p d k m =>
    obtain ⟨σ, M, rfl⟩ := m
    have c := d.continuous
    have int (ξ : ℝ) (i j : σ.ι) : Integrable fun y => B y • φ (ξ - Z.pos y) • (σ.hom y⁻¹ * M) i j :=
      b.integrable_smul ((c.comp (continuous_const.sub Z.continuous_pos)).smul (((σ.continuous.comp continuous_inv).mul_const M).matrix_elem i j))
    have key (i j) : (fun z => ((∫ y, B y • φ (Z.pos z - Z.pos y) • (σ.hom y⁻¹ * M) i j) * σ.hom z j i).re) ∈ flowTestFunctions Z := by
      let f (y : Z) : ℂ := B y • (σ.hom y⁻¹ * M) i j
      let ψ (ξ) := ∫ g, f (Z.real ξ * g) ∂haar Z
      have h : Integrable ψ := (integrable_split.2 (b.integrable_smul (f := fun y => (σ.hom y⁻¹ * M) i j) (.matrix_elem (by (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; (have mh := σ.continuous; fun_prop))) ..))).integral_prod_left
      have l : HasCompactSupport ψ := .intro (IsCompact.image b.compact Z.continuous_pos) fun ξ n => by
        simp [ψ, f, fun g : Z.ker => image_eq_zero_of_notMem_tsupport (f := B) (x := Z.real ξ * g) fun m => n ⟨_, m, by simp⟩]
      convert re_mem (k.contDiff_convolution_left (.lsmul ℝ ℝ) d h.locallyIntegrable) (k.convolution _ l) (σ.entry_mem j i) using 4
      rw [integral_split (int ..), convolution_lsmul_swap]
      simp only [ψ, f, ← integral_smul, smul_comm (B _), Z.pos_mul, Z.pos_real, pos_coe_ker, add_zero]
    convert sum_mem (t := .univ) fun (q : σ.ι × σ.ι) _ => key q.1 q.2 using 1
    ext z
    simp only [Finset.sum_apply, ← Complex.re_sum, ← integral_mul_const]
    rw [← integral_finsetSum _ fun _ _ => (int ..).mul_const _, conv]
    have hi := integrable_finsetSum Finset.univ (fun (q : σ.ι × σ.ι) _ =>
      (int (Z.pos z) q.1 q.2).mul_const (σ.hom z q.2 q.1))
    refine Eq.trans ?_ (integral_re hi)
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only [RCLike.re_to_complex]
    simp only [smul_mul_assoc, ← Finset.smul_sum, Fintype.sum_prod_type, ← Matrix.mul_apply]
    rw [URep.coeff, map_mul, ← mul_assoc, Matrix.trace_mul_cycle]
    simp [← sub_eq_add_neg, Matrix.trace, mul_comm]

theorem bdd_conv (b : IsBdd B) : conv B A ∈ flowTestFunctions Z := by
  simpa [transpose_conv] using flowTestFunctions.transpose (conv_bdd (flowTestFunctions.transpose a) b.transpose)

protected theorem conv (b : B ∈ flowTestFunctions Z) : conv A B ∈ flowTestFunctions Z := conv_bdd a (isBdd b)

theorem finite : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → ∀ s, σ.hat s A = 0 := by
  classical
  induction a using flowTestFunctions.induction with
  | add _ _ x y h k =>
    obtain ⟨F, h⟩ := h
    obtain ⟨G, k⟩ := k
    exact ⟨F ∪ G, by simp +contextual [URep.hat_add _ _ (isBdd x) (isBdd y), h, k]⟩
  | gen φ p d k m =>
    refine (polys.finite (polys.re m)).imp fun F h σ irr n s => ?_
    rw [σ.hat_pos_mul s φ (by simp [polys.real_mul m]), h σ irr n, smul_zero]

theorem hat_decay (σ : URep Z) (n : ℕ) : ∃ C, ∀ t : ℝ, (1 + t ^ 2) ^ n * ‖σ.hat (1 / 2 + t * I) A‖ ≤ C := by
  induction a using flowTestFunctions.induction with
  | add _ _ x y h k =>
    obtain ⟨C, h⟩ := h
    obtain ⟨D, k⟩ := k
    exact ⟨C + D, fun t => by grw [σ.hat_add _ (isBdd x) (isBdd y), norm_add_le, mul_add, h, k]⟩
  | gen φ p d k m =>
    obtain ⟨C, h⟩ := tilde_decay d k n
    obtain ⟨M, e⟩ : ∃ M, ∀ t : ℝ, σ.hat (1 / 2 + t * I) (fun z => φ (Z.pos z) * (p z).re) = tilde φ t • M :=
      ⟨_, fun t => σ.hat_pos_mul _ φ (by simp [polys.real_mul m])⟩
    exact ⟨C * ‖M‖, fun t => by grw [e, norm_smul, ← mul_assoc, h]⟩

end

theorem dense (c : Continuous A) (k : HasCompactSupport A) {U : Set ℝ} (o : IsOpen U) (sub : tsupport A ⊆ Z.pos ⁻¹' U) {ε : ℝ} (pos : 0 < ε) :
    ∃ B ∈ flowTestFunctions Z, tsupport B ⊆ Z.pos ⁻¹' U ∧ ∀ z, A z ≤ B z ∧ B z ≤ A z + ε := by
  have kA := IsCompact.image k Z.continuous_pos
  obtain ⟨K, kK, i, j⟩ := exists_compact_between kA o (image_subset_iff.2 sub)
  obtain ⟨φ, d, r, s, one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior kA.isClosed i
  have s : tsupport φ ⊆ K := closure_minimal (s.le.trans interior_subset) kK.isClosed
  let S : Subalgebra ℝ C(Z, ℝ) := {
    carrier := {f | ∀ B ∈ flowTestFunctions Z, f * B ∈ flowTestFunctions Z}
    mul_mem' := fun h k B b => by simpa [mul_assoc] using h _ (k B b), add_mem' := fun h k B b => by simpa [add_mul] using add_mem (h B b) (k B b)
    algebraMap_mem' := fun t B b => Submodule.smul_mem _ t b }
  have sep : S.SeparatesPoints := fun x y n => by
    by_cases e : Z.pos x = Z.pos y
    swap
    · exact ⟨_, ⟨⟨_, Z.continuous_pos⟩, fun B b => smooth_mul b contDiff_id, rfl⟩, e⟩
    obtain ⟨p, m, n⟩ := polys.separates (g := toKer Z x) (h := toKer Z y) fun h => n ((split Z).symm.injective (Prod.ext e h))
    simp only [coe_toKer, Z.phase_apply, polys.real_mul m] at n
    have m' := SMulMemClass.smul_mem (p x - p y)⁻¹ m
    refine ⟨_, ⟨⟨_, Complex.continuous_re.comp (polys.continuous m')⟩, fun B b => poly_mul b m', rfl⟩, sub_ne_zero.1 ?_⟩
    change ((p x - p y)⁻¹ * p x - (p x - p y)⁻¹ * p y).re ≠ 0
    simp [← mul_sub, sub_ne_zero.2 n]
  obtain ⟨f, m, near⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints sep
    ⟨fun z => A z + ε / 2, by fun_prop⟩ (Z.isCompact_preimage_pos kK) (half_pos pos)
  refine ⟨_, m _ (comp_pos d (kK.of_isClosed_subset isClosed_closure s)),
    tsupport_mul_subset_right.trans ((tsupport_comp_subset_preimage φ Z.continuous_pos).trans (preimage_mono (s.trans j))), fun z => ?_⟩
  have e : A z * φ (Z.pos z) = A z := by
    by_cases h : A z = 0
    · simp [h]
    · rw [(one _).1 ⟨z, subset_tsupport _ h, rfl⟩, mul_one]
  change _ ≤ f z * φ (Z.pos z) ∧ f z * φ (Z.pos z) ≤ _
  by_cases h : φ (Z.pos z) = 0
  · rw [← e]; simp [h, pos.le]
  obtain ⟨l, u⟩ := abs_lt.1 (show |f z - (A z + ε / 2)| < _ from near z (s (subset_tsupport _ h)))
  obtain ⟨x, y⟩ := r ⟨Z.pos z, rfl⟩
  constructor <;> nlinarith

end flowTestFunctions
end GaussianFoundations.Zeros
end
end

-- Zeros/Margin/PositiveTrace.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Spectrum
open MeasureTheory Filter Topology
open Complex (I)
open scoped Matrix.Norms.Frobenius
variable {Z : Flow} (S : Spectrum Z) {A B : Z → ℝ} {f g : (Z → ℂ) → ℝ → ℝ}

theorem zero_le_m (χ t) : 0 ≤ S.m χ t := (eq_or_ne (S.m χ t) 0).elim Eq.ge fun h => zero_le_one.trans (S.one_le h)

def terms (f : (Z → ℂ) → ℝ → ℝ) (π : (Z → ℂ) × ℝ) : ℝ := S.m π.1 π.2 * f π.1 π.2

theorem terms_mono (h : ∀ χ ∈ Irr Z, ∀ t, f χ t ≤ g χ t) : S.terms f ≤ S.terms g := fun π => by
  by_cases e : S.m π.1 π.2 = 0
  · simp [terms, e]
  exact mul_le_mul_of_nonneg_left (h _ (S.irr e) _) (S.zero_le_m ..)

theorem terms_congr (h : ∀ χ ∈ Irr Z, ∀ t, f χ t = g χ t) : S.terms f = S.terms g :=
  le_antisymm (S.terms_mono fun χ m t => (h χ m t).le) (S.terms_mono fun χ m t => (h χ m t).ge)

theorem norm_terms_le (h : ∀ χ ∈ Irr Z, ∀ t, |f χ t| ≤ g χ t) (π) : ‖S.terms f π‖ ≤ S.terms g π :=
  le_of_eq_of_le (by simp [terms, abs_of_nonneg, zero_le_m]) (S.terms_mono h π)

structure Dominated {α : Type*} (f : α → (Z → ℂ) → ℝ → ℝ) : Prop where
  finite : ∃ F : Finset (Z → ℂ), ∀ σ : URep Z, σ.Irreducible → σ.char ∉ F → ∀ n t, f n σ.char t = 0
  decay (σ : URep Z) : ∃ C, ∀ n t, (1 + t ^ 2) * |f n σ.char t| ≤ C

section
variable {α : Type*} {f : α → (Z → ℂ) → ℝ → ℝ} (d : Dominated f)
include d

theorem exists_summable_bound : ∃ b, Summable b ∧ ∀ n π, ‖S.terms (f n) π‖ ≤ b π := by
  classical
  obtain ⟨F, h⟩ := d.finite
  choose! C k using show ∀ χ ∈ Irr Z, ∃ C, ∀ n t, (1 + t ^ 2) * |f n χ t| ≤ C from Set.forall_mem_image.2 fun σ _ => d.decay σ
  refine ⟨S.terms fun χ t => ∑ ψ ∈ F, if χ = ψ then C ψ / (1 + t ^ 2) else 0, ?_, fun n => S.norm_terms_le fun χ m t => ?_⟩
  · unfold terms
    simp only [Finset.mul_sum]
    refine summable_sum fun ψ _ => ((Prod.mk_right_injective ψ).summable_iff (by simp +contextual [eq_comm])).1 ?_
    exact ((S.summable ψ).mul_left (C ψ)).congr fun t => by simp; ring
  rw [Finset.sum_ite_eq]
  split_ifs with e
  · exact (le_div_iff₀' (by positivity)).2 (k χ m n t)
  · obtain ⟨σ, i, rfl⟩ := m; simp [h σ i e]

theorem summable_terms (n) : Summable (S.terms (f n)) :=
  have ⟨_, s, h⟩ := S.exists_summable_bound d
  s.of_norm_bounded (h n)

theorem tendsto_terms {F : Filter α} (h : ∀ χ t, S.m χ t ≠ 0 → Tendsto (f · χ t) F (𝓝 (g χ t))) :
    Tendsto (fun n => ∑' π, S.terms (f n) π) F (𝓝 (∑' π, S.terms g π)) := by
  obtain ⟨_, s, k⟩ := S.exists_summable_bound d
  refine tendsto_tsum_of_dominated_convergence s (fun π => ?_) (.of_forall k)
  by_cases e : S.m π.1 π.2 = 0
  · simp [terms, e, tendsto_const_nhds]
  exact (h _ _ e).const_mul _

end

theorem τ_eq (A) : S.τ A = (∑' π, S.terms (fun χ t => (trace χ t A).re) π) / 2 := rfl
theorem traceSq_eq (A) : traceSq S.τ A = (∑' π, S.terms (normSq · · A) π) / 2 := rfl

theorem exists_bound_shift (a : A ∈ flowTestFunctions Z) :
    ∃ b, Summable b ∧ ∀ z π, ‖S.terms (fun χ t => (trace χ t (shift z A)).re) π‖ ≤ b π * Real.exp (2⁻¹ * Z.pos z) := by
  have b := flowTestFunctions.isBdd a
  refine (S.exists_summable_bound (f := fun z χ t => (trace χ t (shift z A)).re / Real.exp (2⁻¹ * Z.pos z)) ⟨?_, fun σ => ?_⟩).imp
    fun _ h => ⟨h.1, fun z π => by simpa [terms, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _)] using h.2 z π⟩
  · exact (flowTestFunctions.finite a).imp fun F h σ i n z t => by simp [σ.trace_eq t (b.shift z), σ.hat_shift _ b, h σ i n]
  obtain ⟨C, h⟩ := flowTestFunctions.hat_decay a σ 1
  refine ⟨C * ‖(1 : Matrix σ.ι σ.ι ℂ)‖, fun z t => ?_⟩
  grw [abs_div, Complex.abs_re_le_norm, σ.trace_eq t (b.shift z), σ.hat_shift _ b, Matrix.trace_smul, norm_smul, norm_trace_mul_le,
    ← h t, ← σ.norm_hom_mul z 1]
  simp [Complex.norm_exp, mul_assoc]

theorem hasSum_τ (a : A ∈ flowTestFunctions Z) : HasSum (S.terms (fun χ t => (trace χ t A).re)) (2 * S.τ A) := by
  obtain ⟨b, s, h⟩ := S.exists_bound_shift a
  rw [τ_eq, mul_div_cancel₀ _ two_ne_zero]
  exact (s.of_norm_bounded fun π => by simpa using h 1 π).hasSum

theorem hasSum_traceSq (a : A ∈ flowTestFunctions Z) : HasSum (S.terms (normSq · · A)) (2 * traceSq S.τ A) := S.hasSum_τ (flowTestFunctions.conv (flowTestFunctions.transpose a) a)

private theorem trace_shift {χ} (m : χ ∈ Irr Z) (t) (a : IsBdd A) (b : IsBdd B) :
    (Continuous fun z => (trace χ t (shift z A)).re) ∧ ∫ z, (trace χ t (shift z A)).re * B z = (trace χ t (conv A B)).re := by
  obtain ⟨σ, -, rfl⟩ := m
  simp only [σ.trace_eq t (a.shift _), σ.hat_shift _ a, σ.trace_eq t (a.conv b), σ.hat_conv _ a b]
  generalize σ.hat _ A = M
  refine ⟨by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)), ?_⟩
  let L : Matrix σ.ι σ.ι ℂ →L[ℝ] ℝ := ⟨⟨⟨fun N => (M * N).trace.re, by simp [mul_add]⟩, by simp⟩, by dsimp; fun_prop⟩
  rw [σ.hat_eq_integral _ b]
  refine .trans (integral_congr_ae (.of_forall fun z => ?_)) (L.integral_comp_comm (b.integrable_smul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; (have mathRule0 := @GaussianFoundations.Zeros.URep.continuous_entry; fun_prop)))))
  change _ = (M * _).trace.re
  simp only [mul_smul_comm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_comm]

private theorem terms_shift (π) (a : IsBdd A) (b : IsBdd B) : (Continuous fun z => S.terms (fun χ t => (trace χ t (shift z A)).re) π) ∧
    ∫ z, S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z = S.terms (fun χ t => (trace χ t (conv A B)).re) π := by
  by_cases e : S.m π.1 π.2 = 0
  · simp [terms, e, continuous_const]
  obtain ⟨c, h⟩ := trace_shift (S.irr e) π.2 a b
  exact ⟨c.const_mul _, by simp only [terms, mul_assoc, integral_const_mul, h]⟩

theorem isTrace : IsTrace S.τ where
  add {A B} a b := by
    have := ((S.hasSum_τ a).add (S.hasSum_τ b)).tsum_eq
    rw [τ_eq, S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_add m t (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b))]
    simp only [terms, Complex.add_re, mul_add] at this ⊢
    linarith
  smul t _ := by simp [τ, mul_left_comm _ t, tsum_mul_left, mul_div_assoc]
  comm a b := by rw [τ_eq, S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_conv_comm m t (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b)), τ_eq]
  transpose a := by rw [τ_eq, S.terms_congr fun χ m t => congrArg Complex.re (Irr.trace_transpose m t (flowTestFunctions.isBdd a))]; rfl
  nonneg {A} a := by
    simpa using (S.hasSum_traceSq a).nonneg fun π =>
      (mul_zero _).ge.trans (S.terms_mono (fun χ m t => Irr.normSq_nonneg m t (flowTestFunctions.isBdd a)) π)
  bounded {B} b := ⟨halfMass B ^ 2, fun A a => by
    linarith [hasSum_le (fun π => (S.terms_mono (fun χ m t => Irr.normSq_conv_le_right m t (flowTestFunctions.isBdd b) (flowTestFunctions.isBdd a)) π).trans_eq
      (mul_left_comm ..)) (S.hasSum_traceSq (flowTestFunctions.conv b a)) ((S.hasSum_traceSq a).mul_left (halfMass B ^ 2))]⟩
  continuous {A} a := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨b, s, h⟩ := S.exists_bound_shift a
    refine (tendsto_tsum_of_dominated_convergence (s.abs.mul_right (Real.exp (2⁻¹ * (Z.pos z + 1))))
      (fun π => (terms_shift S π (flowTestFunctions.isBdd a) .zero).1.tendsto z) ?_).div_const 2
    filter_upwards [(Z.continuous_pos.tendsto z).eventually_le_const (lt_add_one _)] with y l π
    grw [h, le_abs_self (b π), l]
  integral {A B} a b := by
    obtain ⟨c, s, h⟩ := S.exists_bound_shift a
    have k (π) := terms_shift S π (flowTestFunctions.isBdd a) (flowTestFunctions.isBdd b)
    have := s.countable_support.to_subtype
    have zero (π) (e : c π = 0) (z) : S.terms (fun χ t => (trace χ t (shift z A)).re) π = 0 := by simpa [e] using h z π
    have := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (π : c.support) z => S.terms (fun χ t => (trace χ t (shift z A)).re) π * B z)
      (fun π z => c π * Real.exp (2⁻¹ * Z.pos z) * |B z|) (fun π => ((k π).1.mul (flowTestFunctions.continuous b)).aestronglyMeasurable)
      (fun π => .of_forall fun z => norm_mul_le_of_le (h z π) le_rfl) (.of_forall fun z => ((s.subtype _).mul_right _).mul_right _)
      (by simp only [tsum_mul_right]; exact ((flowTestFunctions.isBdd b).abs.continuous_mul (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop))).integrable)
      (.of_forall fun z => ((hasSum_subtype_iff_of_support_subset (s := c.support)
        (f := S.terms (fun χ t => (trace χ t (shift z A)).re)) fun π => mt (zero π · z)).2 (S.hasSum_τ (flowTestFunctions.shift a z))).mul_right (B z))
    simp only [(k _).2, mul_assoc, integral_const_mul] at this
    exact mul_left_cancel₀ two_ne_zero (this.unique ((hasSum_subtype_iff_of_support_subset (s := c.support)
      (f := S.terms (fun χ t => (trace χ t (conv A B)).re)) fun π => mt fun e => by
      simp [← (k π).2, zero π e]).2 (S.hasSum_τ (flowTestFunctions.conv a b))))

variable {S} {𝓔 : Energy Z}

theorem Gives.of_test (G : S.Gives 𝓔) (a : A ∈ flowTestFunctions Z) (p : 0 ≤ A) : 𝓔.Fin A ∧ 𝓔.E A = traceSq S.τ A :=
  have h := G.fin (flowTestFunctions.isOpenProfile a p) (S.hasSum_traceSq a).summable
  ⟨h, mul_left_cancel₀ two_ne_zero ((G.hasSum h).unique (S.hasSum_traceSq a))⟩

end GaussianFoundations.Zeros.Spectrum
end
end

-- Motives/ArtinInduction/Characters.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Induction
open MeasureTheory ComplexConjugate Zeros GaussianFoundations.Flow
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] (μ : Measure G)

open Classical in
structure Characters {I : Type} (χ : I → C(G, ℂ)) : Prop where
  rep (i) : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (π : G →* Matrix ι ι ℂ), Continuous π ∧ (∀ g, star (π g) = π g⁻¹) ∧
    (∀ M, (∀ g, Commute M (π g)) → ∃ c : ℂ, M = c • 1) ∧ ∀ g, χ i g = (π g).trace
  orthonormal (i j) : ∫ g, χ i g * conj (χ j g) ∂μ = if i = j then 1 else 0
  dense (f : C(G, ℂ)) : (∀ x y, f (x * y) = f (y * x)) → f ∈ closure (Submodule.span ℂ (Set.range χ) : Set C(G, ℂ))

theorem exists_characters [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace.MetrizableSpace G] [BorelSpace G] [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] : ∃ (I : Type) (χ : I → C(G, ℂ)), Characters μ χ := by
  let e : G →* (prod G).ker := (inr G).toMonoidHom.codRestrict _ pos_inr
  have c : Continuous e := (inr G).continuous.subtype_mk _
  have inv (z : (prod G).ker) : e (snd G z) = z := Subtype.ext (prod_ext z.2.symm rfl)
  refine ⟨Irr (prod G), fun χ => ⟨χ.1 ∘ inr G, (Irr.continuous χ.2).comp (inr G).continuous⟩, ?_, fun χ ψ => ?_, fun f h => ?_⟩
  · rintro ⟨_, σ, irr, rfl⟩
    refine ⟨σ.ι, _, _, σ.hom.comp (inr G).toMonoidHom, σ.continuous.comp (inr G).continuous,
      fun g => (σ.unitary _).symm.trans (by simp), fun M h => irr.2 M fun z => ?_, fun _ => rfl⟩
    rw [← real_mul_inr z, map_mul, σ.real, one_mul]
    exact h _
  · refine ((e.measurePreserving (μ := μ) (ν := haar _) c (fun z => ⟨_, inv z⟩) (by simp)).integral_comp
      (c.isClosedEmbedding fun a b h => congr(snd G $h)).measurableEmbedding fun z => χ.1 z * conj (ψ.1 z)).trans ?_
    rw [Irr.orthonormal χ.2 ψ.2]; congr 1; exact propext Subtype.val_inj
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨p, m, le⟩ := Irr.dense (Z := prod G) (f := fun z => f (snd G z)) (by fun_prop) (fun _ _ => h ..) (half_pos pos)
  obtain ⟨n, a, χ, rfl⟩ := Submodule.mem_span_set'.1 m
  refine ⟨_, Submodule.sum_smul_mem (t := .univ) _ a fun i _ => Submodule.subset_span ⟨χ i, rfl⟩,
    ((ContinuousMap.dist_le (half_pos pos).le).2 fun g => ?_).trans_lt (half_lt_self pos)⟩
  simpa [dist_eq_norm] using! le (e g)

end GaussianFoundations.Motives.Induction
end
end

-- SlidingFunctions/Systems/Levels.lean
section
namespace GaussianFoundations.SlidingFunctions.Coefs
open GaussianFoundations.Motives Filter Topology Real
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (M : Coefs ℓ) (n : ℕ)

theorem level_eq : M.level n = Arithmetic.level M.act n := rfl

instance normal_level : (M.level n).Normal := MonoidHom.normal_ker _

theorem antitone_level : Antitone M.level := Arithmetic.level_anti M.act

theorem mem_level_iff_dist {σ} : σ ∈ M.level n ↔ ∀ i j, dist (M.act σ i j) ((1 : Matrix _ _ ℤ_[ℓ]) i j) ≤ (ℓ : ℝ) ^ (-n : ℤ) := by
  rw [level_eq, Arithmetic.mem_level, Arithmetic.reduce_eq_iff_dist]

theorem isOpen_level : IsOpen (M.level n : Set GalQ) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Eventually.mono ?_ fun σ => (M.mem_level_iff_dist n).2)
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  have := ((map_continuous M.act).matrix_elem i j).tendsto 1
  rw [map_one] at this
  exact this (Metric.closedBall_mem_nhds _ (zpow_pos (mod_cast hℓ.out.pos) _))

theorem index_level_le : (M.level n).index ≤ ℓ ^ (n * M.s ^ 2) := (Arithmetic.index_level M.act n).2

theorem mem_level_of_act {σ} (h : M.act σ = 1) : σ ∈ M.level n := by rw [level_eq, Arithmetic.mem_level, h]

variable {M} in
theorem Good.inertia_le_level {p} (h : M.Good p) (n : ℕ) : inertia p ≤ M.level n := fun σ m => M.mem_level_of_act n (h.unramified σ m)

theorem tame_level : ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ j : ℝ, C * n ≤ j → Tame j (M.level n) := by
  obtain ⟨B, b⟩ := eventually_atTop.1 M.unramified
  obtain ⟨A, a⟩ := exists_nat_ge (1 + ∑ p ∈ .range B, log (p : ℕ))
  refine ⟨A + B + M.s ^ 2 * ℓ + 1, by simp, fun n pos j l => ?_⟩
  obtain ⟨_, g, e⟩ := GalQ.fixedField_spec _ (M.isOpen_level n)
  have u p (l : B ≤ p) (h : p.Prime) : inertia p ≤ M.level n := fun σ m => M.mem_level_of_act n (b p l h σ m)
  have one : (1 : ℝ) ≤ n := mod_cast pos
  have : (0 : ℝ) ≤ M.s ^ 2 * ℓ * n := by positivity
  push_cast at l
  refine ⟨_, ‹_›, g, e, (genus_le _ (.range B) fun p m h => e.symm ▸ u p (by simpa using m) h).trans ?_, fun p h => u p ?_ p.2⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, e]
    have : log (M.level n).index ≤ log (ℓ ^ (n * M.s ^ 2)) := log_le_log (mod_cast (Arithmetic.index_level M.act n).1) (mod_cast M.index_level_le n)
    grw [this, log_pow, log_le_self ℓ.cast_nonneg]
    push_cast; nlinarith
  · rw [← Nat.cast_le (α := ℝ)]; nlinarith

end GaussianFoundations.SlidingFunctions.Coefs
end

