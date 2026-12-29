import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.IntegralNorm in the Goldbach archive (Apache-2.0).

section YapNorm

/-!
The final power-series argument of Jit Wu Yap, *A new proof of Merel's
uniform boundedness theorem*, arXiv:2611.39721, §2.3, equation (2.3).

For T = Z^n, write F(Z) = ∑ i < n, Fᵢ(T) Z^i.  The resultant of Z^n - T
and this polynomial in Z defines the norm.  After reduction modulo p and
base change T ↦ X^(p^r), all roots coincide with X.  The specialization
to a product of convergent series over ℂ_[p] is proved separately below.
-/

noncomputable section

namespace YapNorm

open PowerSeries

section Formal

variable {R S : Type*} [CommRing R] [CommRing S]

def block (n : ℕ) (F : PowerSeries R) (i : Fin n) : PowerSeries R :=
  mk fun k => coeff (k * n + i.val) F

def remainderPoly (n : ℕ) (F : PowerSeries R) : Polynomial (PowerSeries R) :=
  ∑ i : Fin n, Polynomial.C (block n F i) * Polynomial.X ^ i.val

/-- Norm along the cover Z^n = T for n positive. -/
def formalNorm (n : ℕ) (F : PowerSeries R) : PowerSeries R :=
  Polynomial.resultant (Polynomial.X ^ n - Polynomial.C X) (remainderPoly n F) n n

private theorem degree_bound (n : ℕ) (F : PowerSeries R) (φ : PowerSeries R →+* S) :
    ((remainderPoly n F).map φ).natDegree ≤ n := by
  refine Polynomial.natDegree_map_le.trans ?_
  unfold remainderPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le (block n F i) i.val).trans i.isLt.le

private theorem eval_remainder (n : ℕ) (F : PowerSeries R) (φ : PowerSeries R →+* S)
    (x : S) :
    ((remainderPoly n F).map φ).eval x = ∑ i : Fin n, φ (block n F i) * x ^ i.val := by
  simp only [Polynomial.eval_map, remainderPoly, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]

private theorem map_formalNorm (n : ℕ) (F : PowerSeries R) (φ : PowerSeries R →+* S) :
    φ (formalNorm n F) = Polynomial.resultant (Polynomial.X ^ n - Polynomial.C (φ X))
      ((remainderPoly n F).map φ) n n := by
  rw [formalNorm, ← Polynomial.resultant_map_map, Polynomial.map_sub,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]

theorem reassemble {n : ℕ} (hn : n ≠ 0) (F : PowerSeries R) :
    (∑ i : Fin n, expand n hn (block n F i) * X ^ i.val) = F := by
  apply PowerSeries.ext
  intro k
  let j : Fin n := ⟨k % n, Nat.mod_lt k (Nat.pos_of_ne_zero hn)⟩
  rw [map_sum, Finset.sum_eq_single j]
  · have h : n * (k / n) + j.val = k := Nat.div_add_mod k n
    rw [coeff_mul_X_pow', ite_eq_left (show j.val ≤ k from Nat.mod_le _ _),
      ← eq_tsub_of_add_eq h, coeff_expand_mul, block, coeff_mk]
    exact congrArg (fun d => coeff d F) (Nat.div_add_mod' k n)
  · intro i _ hij
    rw [coeff_mul_X_pow']
    by_cases hle : i.val ≤ k
    · rw [ite_eq_left hle]
      apply coeff_expand_of_not_dvd
      rintro ⟨m, hm⟩
      have hk : k = i.val + n * m := by rw [← hm, Nat.add_sub_of_le hle]
      apply hij
      apply Fin.ext
      change i.val = k % n
      rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    · rw [ite_eq_right hle]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem constantCoeff_formalNorm {n : ℕ} (hn : n ≠ 0) (F : PowerSeries R) :
    constantCoeff (formalNorm n F) = constantCoeff F ^ n := by
  rw [map_formalNorm, constantCoeff_X, map_zero, sub_zero,
    Polynomial.resultant_X_pow_left _ _ _ (degree_bound n F constantCoeff),
    Polynomial.coeff_zero_eq_eval_zero, eval_remainder]
  apply congrArg (fun a : R => a ^ n)
  simpa only [map_sum, map_mul, constantCoeff_expand, map_pow, constantCoeff_X] using
    congrArg (constantCoeff (R := R)) (reassemble hn F)

end Formal

variable {p : ℕ} [hp : Fact p.Prime]

/-- Equation (2.3), coefficient by coefficient, for any p-power degree. -/
theorem formalNorm_mod_p (r : ℕ) (F : PowerSeries ℤ_[p]) :
    PowerSeries.map PadicInt.toZMod (formalNorm (p ^ r) F) =
      PowerSeries.map PadicInt.toZMod F := by
  let : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  have hn : p ^ r ≠ 0 := pow_ne_zero r hp.out.ne_zero
  let ρ : ℤ_[p] →+* ZMod p := PadicInt.toZMod
  let φ := (expand (p ^ r) hn (R := ZMod p)).toRingHom.comp (PowerSeries.map ρ)
  have hX : φ X = X ^ (p ^ r) := by
    change expand (p ^ r) hn (PowerSeries.map ρ X) = _
    rw [PowerSeries.map_X, expand_X]
  have hpoly : ((remainderPoly (p ^ r) F).map φ).eval X = PowerSeries.map ρ F := by
    rw [eval_remainder]
    change (∑ i : Fin (p ^ r), expand (p ^ r) hn
      (PowerSeries.map ρ (block _ F i)) * X ^ i.val) = _
    simpa only [map_sum, map_mul, map_pow, PowerSeries.map_X, map_expand] using
      congrArg (PowerSeries.map ρ) (reassemble hn F)
  have hfrob : iterateFrobenius (ZMod p) p r = RingHom.id _ := by
    apply RingHom.ext
    intro a
    rw [iterateFrobenius_def, ZMod.pow_card_pow, RingHom.id_apply]
  have he : expand (p ^ r) hn (PowerSeries.map ρ (formalNorm (p ^ r) F)) =
      expand (p ^ r) hn (PowerSeries.map ρ F) := by
    change φ (formalNorm (p ^ r) F) = _
    rw [map_formalNorm, hX, map_pow Polynomial.C (X : PowerSeries (ZMod p)) (p ^ r),
      ← sub_pow_char_pow (p := p) _ _ r,
      Polynomial.resultant_X_sub_C_pow_left _ _ _ _ (degree_bound _ F φ), hpoly]
    have h := map_iterateFrobenius_expand p hp.out.ne_zero (PowerSeries.map ρ F) r
    simpa only [hfrob, PowerSeries.map_id, id_eq] using h.symm
  apply PowerSeries.ext
  intro k
  simpa only [coeff_expand_mul] using congrArg (coeff (R := ZMod p) (p ^ r * k)) he

/-- The exact constant term gains a factor X on top of the factor p. -/
theorem pX_dvd_formalNorm_sub (r : ℕ) (F : PowerSeries ℤ_[p]) (h₀ : constantCoeff F = 1) :
    (p : PowerSeries ℤ_[p]) * X ∣ formalNorm (p ^ r) F - F := by
  let D := formalNorm (p ^ r) F - F
  have hd : constantCoeff D = 0 := by
    unfold D
    rw [map_sub, constantCoeff_formalNorm (pow_ne_zero r hp.out.ne_zero),
      h₀, one_pow, sub_self]
  have hred : PowerSeries.map PadicInt.toZMod D = 0 := by
    unfold D
    rw [map_sub, formalNorm_mod_p, sub_self]
  have hdiv (k : ℕ) : (p : ℤ_[p]) ∣ coeff (k + 1) D := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, ← PowerSeries.coeff_map, hred, map_zero]
  change ∀ k : ℕ, ∃ a : ℤ_[p], coeff (k + 1) D = (p : ℤ_[p]) * a at hdiv
  choose b hb using hdiv
  change (p : PowerSeries ℤ_[p]) * X ∣ D
  refine ⟨mk b, ?_⟩
  rw [mul_right_comm (p : PowerSeries ℤ_[p]) X (mk b)]
  apply PowerSeries.ext
  rintro (_ | k)
  · rw [coeff_zero_mul_X, coeff_zero_eq_constantCoeff_apply, hd]
  · rw [coeff_succ_mul_X, coeff_natCast_mul, coeff_mk, hb k]

/-- Multiplication by a unit is the only effect on the local parameter. -/
theorem formalNorm_sub_one (r : ℕ) (F : PowerSeries ℤ_[p])
    (h₀ : constantCoeff F = 1) (h₁ : IsUnit (coeff 1 F)) :
    ∃ U : PowerSeries ℤ_[p], IsUnit U ∧ formalNorm (p ^ r) F - 1 = U * X := by
  let G := formalNorm (p ^ r) F
  have hg : constantCoeff G = 1 := by
    unfold G
    rw [constantCoeff_formalNorm (pow_ne_zero r hp.out.ne_zero), h₀, one_pow]
  have hlin : PadicInt.toZMod (coeff 1 G) = PadicInt.toZMod (coeff 1 F) := by
    simpa only [G, coeff_map] using
      congrArg (coeff (R := ZMod p) 1) (formalNorm_mod_p r F)
  refine ⟨mk fun k => coeff (k + 1) G, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mk]
    change IsUnit (coeff 1 G)
    by_contra hbad
    have hz : coeff 1 G ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hbad
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hlin] at hz
    exact (h₁.map PadicInt.toZMod).ne_zero hz
  · have hs := sub_const_eq_shift_mul_X G
    rw [hg, map_one] at hs
    exact hs

/-- The formal last step works for any ring specialization into the p-adic integers. -/
theorem eq_zero_of_norm_congruences (ev : PowerSeries ℤ_[p] →+* ℤ_[p])
    (F : PowerSeries ℤ_[p]) (h₀ : constantCoeff F = 1) (h₁ : IsUnit (coeff 1 F))
    (h : ∀ r : ℕ, 0 < r → (p : ℤ_[p]) ^ (r + 1) ∣ ev (formalNorm (p ^ r) F) - 1) :
    ev X = 0 := by
  by_contra ht
  let r := (ev X).valuation + 1
  obtain ⟨U, hu, hU⟩ := formalNorm_sub_one r F h₀ h₁
  have he := congrArg ev hU
  rw [map_sub, map_one, map_mul] at he
  have hd := h r (Nat.succ_pos _)
  rw [he, (hu.map ev).dvd_mul_left, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation _ ht] at hd
  exact Nat.not_succ_le_self _ ((Nat.le_succ r).trans hd)

section Specialization

/-- Canonical embedding of the coefficients in the completed algebraic closure. -/
def embed : ℤ_[p] →+* ℂ_[p] :=
  (algebraMap ℚ_[p] ℂ_[p]).comp (algebraMap ℤ_[p] ℚ_[p])

theorem norm_embed (x : ℤ_[p]) : ‖embed x‖ = ‖x‖ := by
  rw [embed, RingHom.comp_apply, norm_algebraMap', PadicInt.algebraMap_apply, PadicInt.norm_coe]

/-- Analytic evaluation, used only in the open unit disc. -/
def value (F : PowerSeries ℤ_[p]) (t : ℂ_[p]) : ℂ_[p] :=
  ∑' k : ℕ, embed (coeff k F) * t ^ k

variable {t : ℂ_[p]}

private theorem term_bound (F : PowerSeries ℤ_[p]) (t : ℂ_[p]) (k : ℕ) :
    ‖embed (coeff k F) * t ^ k‖ ≤ ‖t‖ ^ k := by
  rw [norm_mul, norm_embed, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (PadicInt.norm_le_one _)

private theorem summable_terms (ht : ‖t‖ < 1) (F : PowerSeries ℤ_[p]) :
    Summable (fun k : ℕ => ‖embed (coeff k F) * t ^ k‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (term_bound F t)
    (summable_geometric_of_lt_one (norm_nonneg t) ht)

theorem hasSum_value (ht : ‖t‖ < 1) (F : PowerSeries ℤ_[p]) :
    HasSum (fun k : ℕ => embed (coeff k F) * t ^ k) (value F t) :=
  (summable_terms ht F).of_norm.hasSum

/-- Evaluation is multiplicative by the absolutely convergent Cauchy product. -/
def evalHom (ht : ‖t‖ < 1) : PowerSeries ℤ_[p] →+* ℂ_[p] where
  toFun F := value F t
  map_zero' := by simp [value]
  map_one' := by
    rw [value, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [coeff_one, hk]
  map_add' F G := by
    simp only [value, map_add, add_mul]
    exact (summable_terms ht F).of_norm.tsum_add (summable_terms ht G).of_norm
  map_mul' F G := by
    unfold value
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (summable_terms ht F) (summable_terms ht G)]
    apply tsum_congr
    intro k
    rw [coeff_mul, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hk : ij.1 + ij.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [map_mul, ← hk, pow_add, mul_mul_mul_comm]

theorem evalHom_X (ht : ‖t‖ < 1) : evalHom ht X = t := by
  change value X t = t
  rw [value, tsum_eq_single 1]
  · simp
  · intro k hk
    simp [coeff_X, hk]

theorem norm_evalHom_le_one (ht : ‖t‖ < 1) (F : PowerSeries ℤ_[p]) :
    ‖evalHom ht F‖ ≤ 1 := by
  change ‖value F t‖ ≤ 1
  unfold value
  exact IsUltrametricDist.norm_tsum_le_of_forall_le fun k =>
    (term_bound F t k).trans (pow_le_one₀ (norm_nonneg _) ht.le)

theorem norm_evalHom_unit (ht : ‖t‖ < 1) {U : PowerSeries ℤ_[p]} (hu : IsUnit U) :
    ‖evalHom ht U‖ = 1 := by
  obtain ⟨V, hV⟩ := isUnit_iff_exists_inv.mp hu
  refine le_antisymm (norm_evalHom_le_one ht U) ?_
  have h := mul_le_of_le_one_right (norm_nonneg (evalHom ht U)) (norm_evalHom_le_one ht V)
  rwa [← norm_mul, ← map_mul, hV, map_one, norm_one] at h

private theorem eval_remainder_at_root (ht : ‖t‖ < 1) {n : ℕ} (hn : n ≠ 0)
    (F : PowerSeries ℤ_[p]) {z : ℂ_[p]} (hz : z ^ n = t) :
    ((remainderPoly n F).map (evalHom ht)).eval z = value F z := by
  have hz' : ‖z‖ < 1 := by
    by_contra! h
    have hle : 1 ≤ ‖z‖ ^ n := one_le_pow₀ h
    rw [← norm_pow, hz] at hle
    exact ht.not_ge hle
  let : NeZero n := ⟨hn⟩
  let e : Fin n × ℕ ≃ ℕ := (Equiv.prodComm (Fin n) ℕ).trans (Nat.divModEquiv n).symm
  have hs := e.hasSum_iff.mpr (hasSum_value hz' F)
  have hf : HasSum (fun i : Fin n => evalHom ht (block n F i) * z ^ i.val) (value F z) := by
    refine hs.prod_fiberwise ?_
    intro i
    change HasSum (fun k : ℕ =>
      embed (coeff (k * n + i.val) F) * z ^ (k * n + i.val)) (value (block n F i) t * z ^ i.val)
    simpa only [block, coeff_mk, pow_add, pow_mul', hz, mul_assoc] using
      ((hasSum_value ht (block n F i)).mul_right (z ^ i.val))
  rw [eval_remainder]
  exact (hasSum_fintype _).unique hf

/-- For t ≠ 0 the roots are simple, so the product uses each root exactly once. -/
theorem eval_formalNorm_eq_prod (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (F : PowerSeries ℤ_[p]) :
    evalHom ht (formalNorm n F) =
      ∏ z ∈ Polynomial.nthRootsFinset n t, value F z := by
  classical
  have hres := Polynomial.resultant_eq_prod_eval (Polynomial.X ^ n - Polynomial.C t)
    ((remainderPoly n F).map (evalHom ht)) n (degree_bound n F (evalHom ht)) (IsAlgClosed.splits _)
  rw [Polynomial.natDegree_X_pow_sub_C, (Polynomial.monic_X_pow_sub_C t hn).leadingCoeff,
    one_pow, one_mul] at hres
  have hnd : (Polynomial.nthRoots n t).Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C t (Nat.cast_ne_zero.mpr hn) ht₀)
  rw [map_formalNorm, evalHom_X, hres, Finset.prod_eq_multiset_prod,
    Polynomial.nthRootsFinset_def, Multiset.toFinset_val, hnd.dedup]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun z hz => ?_
  exact eval_remainder_at_root ht hn F ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)).mp hz)

/-- At a point of valuation s this is the congruence modulo p^(s+1) on page 8. -/
theorem norm_prod_sub_value_le (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) (r : ℕ)
    (F : PowerSeries ℤ_[p]) (h₀ : constantCoeff F = 1) :
    ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, value F z) - value F t‖ ≤
      ‖(p : ℂ_[p])‖ * ‖t‖ := by
  obtain ⟨A, hA⟩ := pX_dvd_formalNorm_sub r F h₀
  have he := congrArg (evalHom ht) hA
  rw [map_sub, map_mul, map_mul, map_natCast, evalHom_X,
    eval_formalNorm_eq_prod ht ht₀ (pow_ne_zero r hp.out.ne_zero)] at he
  change ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, value F z) - evalHom ht F‖ ≤ _
  rw [he, norm_mul, norm_mul]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_evalHom_le_one ht A)

/-- The exact size of the discrepancy is independent of the layer. -/
theorem norm_prod_sub_one (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) (r : ℕ) (F : PowerSeries ℤ_[p])
    (h₀ : constantCoeff F = 1) (h₁ : IsUnit (coeff 1 F)) :
    ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, value F z) - 1‖ = ‖t‖ := by
  obtain ⟨U, hu, hU⟩ := formalNorm_sub_one r F h₀ h₁
  have he := congrArg (evalHom ht) hU
  rw [map_sub, map_one, map_mul, evalHom_X,
    eval_formalNorm_eq_prod ht ht₀ (pow_ne_zero r hp.out.ne_zero)] at he
  rw [he, norm_mul, norm_evalHom_unit ht hu, one_mul]

/-- Yap §2.3. The norm inequality expresses congruence in the valuation ring of ℂ_[p].
Only positive layers are required. The algebraic argument also works for p = 2. -/
theorem eq_zero_of_product_congruences (ht : ‖t‖ < 1) (F : PowerSeries ℤ_[p])
    (h₀ : constantCoeff F = 1) (h₁ : IsUnit (coeff 1 F))
    (h : ∀ r : ℕ, 0 < r →
      ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, value F z) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ (r + 1)) :
    t = 0 := by
  by_contra ht₀
  have hp' : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (embed (p := p)) p, norm_embed, PadicInt.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ht₀) hp'
  have hb := h (m + 1) (Nat.succ_pos m)
  rw [norm_prod_sub_one ht ht₀ _ F h₀ h₁] at hb
  exact hm.not_ge (hb.trans (pow_le_pow_of_le_one (norm_nonneg _) hp'.le (by omega)))

end Specialization

end YapNorm

end
end YapNorm

section NormTower

/-! Multiplicativity and the tower formula for the integral norm.
An elementary estimate at a sufficiently small nonzero parameter
makes evaluation on the punctured open disk jointly injective. -/

open PowerSeries
open scoped Classical
noncomputable section
namespace YapNorm

variable {p : ℕ} [hp : Fact p.Prime] {t : ℂ_[p]} {m n : ℕ}

theorem evalHom_C (ht : ‖t‖ < 1) (a : ℤ_[p]) : evalHom ht (C a) = embed a := by
  change value (C a) t = _
  rw [value,tsum_eq_single 0]
  · simp
  · intro k hk
    simp [coeff_C,hk]

theorem norm_prime_lt_one (p : ℕ) [hp : Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  rw [←map_natCast (embed (p := p)) p,norm_embed,PadicInt.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem exists_nonzero_value {F : PowerSeries ℤ_[p]} (hF : F ≠ 0) :
    ∃ t : ℂ_[p], t ≠ 0 ∧ ‖t‖ < 1 ∧ value F t ≠ 0 := by
  let G := divXPowOrder F
  let a := constantCoeff G
  have ha : a ≠ 0 := mt constantCoeff_divXPowOrder_eq_zero_iff.mp hF
  have hna : 0 < ‖embed a‖ := by rw [norm_embed]; exact norm_pos_iff.mpr ha
  let t : ℂ_[p] := p * embed a
  have ht : t ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero) (norm_pos_iff.mp hna)
  have hlt : ‖t‖ < ‖embed a‖ := by
    rw [show t = p * embed a by rfl,norm_mul]
    exact mul_lt_of_lt_one_left hna (norm_prime_lt_one p)
  have hn : ‖t‖ < 1 := hlt.trans_le ((norm_embed a).le.trans (PadicInt.norm_le_one a))
  have hG : evalHom hn G ≠ 0 := by
    obtain ⟨H,hH⟩ := X_dvd_iff.mpr (show constantCoeff (G - C a) = 0 by
      rw [map_sub,constantCoeff_C];exact sub_self _)
    have h := congrArg (evalHom hn) hH
    rw [map_sub,evalHom_C,map_mul,evalHom_X] at h
    intro hzero
    have he := congrArg norm h
    rw [hzero,zero_sub,norm_neg,norm_mul] at he
    exact hlt.not_ge (he.le.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_evalHom_le_one _ _)))
  refine ⟨t,ht,hn,?_⟩
  change evalHom hn F ≠ 0
  have eq := congrArg (evalHom hn) (X_pow_order_mul_divXPowOrder (f := F))
  rw [map_mul,map_pow,evalHom_X] at eq
  exact eq ▸ mul_ne_zero (pow_ne_zero _ ht) hG

theorem ext_disk {F G : PowerSeries ℤ_[p]}
    (h : ∀ t : ℂ_[p], ∀ ht : ‖t‖ < 1, t ≠ 0 → evalHom ht F = evalHom ht G) : F = G := by
  by_contra he
  obtain ⟨t,ht,hn,hne⟩ := exists_nonzero_value (sub_ne_zero.mpr he)
  apply hne
  change evalHom hn (F - G) = 0
  rw [map_sub,h t hn ht,sub_self]

theorem root_lt_one (ht : ‖t‖ < 1) (hn : 0 < n) {z : ℂ_[p]}
    (hz : z ∈ Polynomial.nthRootsFinset n t) : ‖z‖ < 1 := by
  by_contra! h
  apply ht.not_ge
  rw [←(Polynomial.mem_nthRootsFinset hn _).mp hz,norm_pow]
  exact one_le_pow₀ h

theorem norm_mul_series (hn : 0 < n) (F G : PowerSeries ℤ_[p]) :
    formalNorm n (F*G) = formalNorm n F * formalNorm n G := by
  apply ext_disk
  intro t ht ht₀
  rw [map_mul,eval_formalNorm_eq_prod ht ht₀ hn.ne',eval_formalNorm_eq_prod ht ht₀ hn.ne',
    eval_formalNorm_eq_prod ht ht₀ hn.ne',← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun z hz => map_mul (evalHom (root_lt_one ht hn hz)) F G

theorem prod_tower (hm : 0 < m) (hn : 0 < n) (t : ℂ_[p]) (f : ℂ_[p] → ℂ_[p]) :
    (∏ z ∈ Polynomial.nthRootsFinset (m*n) t, f z) =
      ∏ y ∈ Polynomial.nthRootsFinset n t, ∏ z ∈ Polynomial.nthRootsFinset m y, f z := by
  have he : Polynomial.nthRootsFinset (m*n) t =
      (Polynomial.nthRootsFinset n t).biUnion (fun y => Polynomial.nthRootsFinset m y) := by
    ext z
    simp only [Polynomial.mem_nthRootsFinset (mul_pos hm hn), Finset.mem_biUnion,
      Polynomial.mem_nthRootsFinset hn,Polynomial.mem_nthRootsFinset hm,pow_mul]
    exact ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨y,hy,rfl⟩;exact hy⟩
  rw [he,Finset.prod_biUnion]
  intro x _ y _ hxy
  refine Finset.disjoint_left.mpr fun z hx hy => hxy ?_
  exact ((Polynomial.mem_nthRootsFinset hm _).mp hx).symm.trans
    ((Polynomial.mem_nthRootsFinset hm _).mp hy)

theorem norm_tower (hm : 0 < m) (hn : 0 < n) (F : PowerSeries ℤ_[p]) :
    formalNorm n (formalNorm m F) = formalNorm (m*n) F := by
  apply ext_disk
  intro t ht ht₀
  rw [eval_formalNorm_eq_prod ht ht₀ hn.ne',
    eval_formalNorm_eq_prod ht ht₀ (mul_pos hm hn).ne',prod_tower hm hn]
  refine Finset.prod_congr rfl fun z hz => ?_
  exact eval_formalNorm_eq_prod (root_lt_one ht hn hz)
    (Polynomial.ne_zero_of_mem_nthRootsFinset ht₀ hz) hm.ne' F

theorem norm_one_step (F : PowerSeries ℤ_[p]) : formalNorm 1 F = F := by
  apply ext_disk
  intro t ht ht₀
  have h : Polynomial.nthRootsFinset 1 t = {t} := by
    ext z
    rw [Polynomial.mem_nthRootsFinset (by decide),pow_one,Finset.mem_singleton]
  rw [eval_formalNorm_eq_prod ht ht₀ one_ne_zero,h,Finset.prod_singleton]
  rfl

theorem norm_advance (F : PowerSeries ℤ_[p]) (r : ℕ) :
    formalNorm p (formalNorm (p^r) F) = formalNorm (p^(r+1)) F := by
  rw [pow_succ, norm_tower (pow_pos hp.out.pos _) hp.out.pos]

end YapNorm

end
end NormTower

section NormContraction

/-!
Coleman contraction over the integral power series ring.  The linear
coefficient of a norm on an affine line vanishes modulo p since the
resultant becomes a p-th power after pullback by T ↦ T^p.  This avoids
any assertion about uniform convergence on the boundary of the disk.
-/

noncomputable section
namespace YapNorm

open PowerSeries
section Line
variable {R : Type} [CommRing R]

def lineRemainder (n : ℕ) (F G : PowerSeries R) :
    Polynomial (Polynomial (PowerSeries R)) :=
  ∑ i : Fin n, Polynomial.C (Polynomial.C (block n F i) +
    Polynomial.X * Polynomial.C (block n G i)) * Polynomial.X ^ i.val

def lineNorm (n : ℕ) (F G : PowerSeries R) : Polynomial (PowerSeries R) :=
  Polynomial.resultant (Polynomial.X ^ n - Polynomial.C (Polynomial.C X))
    (lineRemainder n F G) n n

theorem line_degree (n : ℕ) (F G : PowerSeries R) :
    (lineRemainder n F G).natDegree ≤ n := by
  unfold lineRemainder
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.isLt.le

set_option maxHeartbeats 1500000 in
theorem eval_lineNorm (n : ℕ) (F G : PowerSeries R) (t : R) :
    (lineNorm n F G).eval (C t) = formalNorm n (F + C t * G) := by
  have step (i : Fin n) :
      block n (F + C t * G) i = block n F i + C t * block n G i := by
    ext k
    simp only [block,coeff_mk,map_add,coeff_C_mul]
  change (Polynomial.evalRingHom (C t)) (lineNorm n F G) = _
  rw [lineNorm,←Polynomial.resultant_map_map]
  rw [formalNorm,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_C,lineRemainder,Polynomial.map_sum,remainderPoly]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    Polynomial.coe_evalRingHom,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C,step]

end Line

variable {p : ℕ} [hp : Fact p.Prime]

def redExpand (p : ℕ) [hp : Fact p.Prime] :
    PowerSeries ℤ_[p] →+* PowerSeries (ZMod p) :=
  (expand p hp.out.ne_zero (R := ZMod p)).toRingHom.comp (PowerSeries.map PadicInt.toZMod)

theorem redExpand_X : redExpand p X = X ^ p := by
  change expand p hp.out.ne_zero (PowerSeries.map PadicInt.toZMod X) = _
  rw [PowerSeries.map_X,expand_X]

theorem redExpand_dvd {F : PowerSeries ℤ_[p]} (h : redExpand p F = 0) :
    (p : PowerSeries ℤ_[p]) ∣ F := by
  have hdiv (i : ℕ) : (p : ℤ_[p]) ∣ coeff i F := by
    rw [← Ideal.mem_span_singleton,← PadicInt.maximalIdeal_eq_span_p,← PadicInt.ker_toZMod,
      RingHom.mem_ker,← PowerSeries.coeff_map]
    change expand p hp.out.ne_zero (PowerSeries.map PadicInt.toZMod F) = 0 at h
    simpa only [coeff_expand_mul,map_zero] using congrArg (coeff (R := ZMod p) (p*i)) h
  change ∀ i : ℕ, ∃ a : ℤ_[p], coeff i F = (p : ℤ_[p]) * a at hdiv
  choose b hb using hdiv
  refine ⟨mk b,?_⟩
  ext i
  rw [coeff_natCast_mul,coeff_mk,hb]

theorem lineNorm_inseparable (F G : PowerSeries ℤ_[p]) :
    ∃ A : Polynomial (PowerSeries (ZMod p)), (lineNorm p F G).map (redExpand p) = A ^ p := by
  let : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  let φ := Polynomial.mapRingHom (redExpand p)
  let t := Polynomial.C (X : PowerSeries (ZMod p))
  have hx : φ (Polynomial.C X) = t ^ p := by
    change (Polynomial.C X).map (redExpand p) = _
    rw [Polynomial.map_C,redExpand_X,map_pow]
  let f := (lineRemainder p F G).map φ
  have hdeg : f.natDegree ≤ p := Polynomial.natDegree_map_le.trans (line_degree p F G)
  refine ⟨f.eval t,?_⟩
  change φ (lineNorm p F G) = _
  rw [lineNorm,← Polynomial.resultant_map_map,Polynomial.map_sub,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C,hx,map_pow,
    ← sub_pow_char Polynomial.X (Polynomial.C t) (p := p)]
  exact Polynomial.resultant_X_sub_C_pow_left t f p p hdeg

theorem lineNorm_linear_zero (F G : PowerSeries ℤ_[p]) :
    redExpand p ((lineNorm p F G).coeff 1) = 0 := by
  let : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  obtain ⟨A,hA⟩ := lineNorm_inseparable F G
  have hd : Polynomial.derivative ((lineNorm p F G).map (redExpand p)) = 0 := by
    rw [hA,Polynomial.derivative_pow,CharP.cast_eq_zero _ p,map_zero,zero_mul,zero_mul]
  simpa only [Polynomial.coeff_derivative,zero_add,Polynomial.coeff_map,
    Nat.cast_zero,mul_one,Polynomial.coeff_zero] using
      congrArg (fun f : Polynomial (PowerSeries (ZMod p)) => f.coeff 0) hd

/-- One extra power of p for a single step of the norm. -/
theorem contraction_step (F G : PowerSeries ℤ_[p]) {k : ℕ} (hk : k ≠ 0) :
    (p : PowerSeries ℤ_[p]) ^ (k+1) ∣ formalNorm p (F + (p : PowerSeries ℤ_[p])^k * G)
      - formalNorm p F := by
  let t : PowerSeries ℤ_[p] := (p : PowerSeries ℤ_[p])^k
  let P := lineNorm p F G
  have ht : redExpand p t = 0 := by
    let : CharP (PowerSeries (ZMod p)) p :=
      charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
    rw [show t = (p : PowerSeries ℤ_[p])^k by rfl,map_pow,map_natCast,
      CharP.cast_eq_zero _ p,zero_pow hk]
  have hdiv : (p : PowerSeries ℤ_[p]) ∣ P.divX.eval t := by
    apply redExpand_dvd
    rw [←Polynomial.eval₂_at_apply,Polynomial.eval₂_eq_eval_map,ht,
      ←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map,Polynomial.coeff_divX]
    exact lineNorm_linear_zero F G
  have h0 : P.eval 0 = formalNorm p F := by
    simpa only [map_zero,zero_mul,add_zero] using eval_lineNorm p F G 0
  have he : P.eval t = formalNorm p (F + t*G) := by
    simpa only [map_pow,map_natCast] using eval_lineNorm p F G ((p : ℤ_[p])^k)
  have hd := congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add P)
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.coeff_zero_eq_eval_zero,h0,he] at hd
  rw [pow_succ,←hd,add_sub_cancel_right]
  exact mul_dvd_mul_left _ hdiv

theorem norm_contract {F G : PowerSeries ℤ_[p]} {k : ℕ} (hk : k ≠ 0)
    (h : (p : PowerSeries ℤ_[p])^k ∣ F - G) :
    (p : PowerSeries ℤ_[p])^(k+1) ∣ formalNorm p F - formalNorm p G := by
  obtain ⟨H,hH⟩ := h
  rw [sub_eq_iff_eq_add'.mp hH]
  exact contraction_step G H hk

end YapNorm

end
end NormContraction

section Coleman

/-!
Canonical lift of a mod-p integral series to a fixed point of the norm.
All limits use the ideal generated by p, so every assertion is uniform
over the full set of coefficients.
-/

open PowerSeries
noncomputable section
namespace YapNorm

variable {p : ℕ} [hp : Fact p.Prime]

theorem series_dvd_iff (k : ℕ) (F : PowerSeries ℤ_[p]) :
    (p : PowerSeries ℤ_[p]) ^ k ∣ F ↔ ∀ i, (p : ℤ_[p]) ^ k ∣ coeff i F := by
  have hc : C ((p : ℤ_[p]) ^ k) = (p : PowerSeries ℤ_[p]) ^ k := by rw [map_pow,map_natCast]
  rw [←hc]
  constructor
  · rintro ⟨G,rfl⟩ i
    exact ⟨coeff i G,coeff_C_mul _ _ _⟩
  · intro h
    change ∀ i, ∃ b, coeff i F = (p : ℤ_[p]) ^ k * b at h
    choose g hg using h
    refine ⟨mk g,?_⟩
    ext i
    rw [coeff_C_mul,coeff_mk,hg]

private theorem complete_coeff (a : ℕ → ℤ_[p])
    (ha : ∀ m n, m ≤ n → (p : ℤ_[p])^m ∣ a m - a n) :
    ∃ z, ∀ m, (p : ℤ_[p])^m ∣ a m - z := by
  have hs : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p] := inferInstance
  have h := hs.prec (f := a)
  simp only [←Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,
    PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at h
  exact h (fun hmn => ha _ _ hmn)

private theorem separated_coeff {a b : ℤ_[p]} (ha : ∀ k, (p : ℤ_[p])^k ∣ a - b) :
    a = b := by
  rw [IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal ℤ_[p])]
  simpa only [←Ideal.one_eq_top,smul_eq_mul,mul_one,SModEq.sub_mem,
    PadicInt.maximalIdeal_eq_span_p,Ideal.span_singleton_pow,Ideal.mem_span_singleton] using ha

theorem separated {F G : PowerSeries ℤ_[p]} (h : ∀ k, (p : PowerSeries ℤ_[p])^k ∣ F - G) :
    F = G := by
  apply PowerSeries.ext
  intro i
  apply separated_coeff
  intro k
  simpa only [map_sub] using (series_dvd_iff k (F-G)).mp (h k) i

theorem norm_iterate_contract {F G : PowerSeries ℤ_[p]} (h : (p : PowerSeries ℤ_[p]) ∣ F - G)
    (r : ℕ) : (p : PowerSeries ℤ_[p])^(r+1) ∣ formalNorm (p^r) F - formalNorm (p^r) G := by
  induction r with
  | zero => simpa only [Nat.zero_add,pow_one,pow_zero,norm_one_step] using h
  | succ r ih =>
    rw [←norm_advance,←norm_advance]
    exact norm_contract (Nat.succ_ne_zero r) ih

theorem norm_cauchy (F : PowerSeries ℤ_[p]) (m n : ℕ) (h : m ≤ n) :
    (p : PowerSeries ℤ_[p])^(m+1) ∣ formalNorm (p^m) F - formalNorm (p^n) F := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hmod : (p : PowerSeries ℤ_[p]) ∣ F - formalNorm (p^k) F := by
    apply redExpand_dvd
    unfold redExpand
    rw [RingHom.comp_apply,map_sub,formalNorm_mod_p,sub_self,map_zero]
  have hh := norm_iterate_contract hmod m
  rwa [norm_tower (pow_pos hp.out.pos _) (pow_pos hp.out.pos _),←pow_add,add_comm k] at hh

theorem norm_limit (F : PowerSeries ℤ_[p]) :
    ∃ H, ∀ m, (p : PowerSeries ℤ_[p])^(m+1) ∣ formalNorm (p^m) F - H := by
  have hc (i : ℕ) : ∃ z : ℤ_[p], ∀ m, (p : ℤ_[p])^m ∣ coeff i (formalNorm (p^m) F) - z := by
    apply complete_coeff
    intro m n hmn
    have h := (series_dvd_iff _ _).mp (norm_cauchy F m n hmn) i
    rw [map_sub] at h
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans h
  choose g hg using hc
  refine ⟨mk g,?_⟩
  intro m
  have ht : (p : PowerSeries ℤ_[p])^(m+1) ∣ formalNorm (p^(m+1)) F - mk g := by
    apply (series_dvd_iff _ _).mpr
    intro i
    rw [map_sub,coeff_mk]
    exact hg i (m+1)
  simpa only [sub_add_sub_cancel] using dvd_add (norm_cauchy F m (m+1) (Nat.le_succ _)) ht

def coleman (F : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] := (norm_limit F).choose

theorem estimate (F : PowerSeries ℤ_[p]) (r : ℕ) :
    (p : PowerSeries ℤ_[p])^(r+1) ∣ formalNorm (p^r) F - coleman F :=
  (norm_limit F).choose_spec r

theorem lift_dvd (F : PowerSeries ℤ_[p]) : (p : PowerSeries ℤ_[p]) ∣ F - coleman F := by
  simpa only [Nat.zero_add,pow_one,pow_zero,norm_one_step] using estimate F 0

theorem norm_fixed (F : PowerSeries ℤ_[p]) : formalNorm p (coleman F) = coleman F := by
  apply separated
  intro k
  have h := norm_contract (Nat.succ_ne_zero k) (estimate F k)
  rw [norm_advance] at h
  have he := dvd_sub (estimate F (k+1)) h
  rw [sub_sub_sub_cancel_left] at he
  exact (pow_dvd_pow _ (by omega : k ≤ k+1+1)).trans he

theorem norm_unique {F G : PowerSeries ℤ_[p]} (hF : formalNorm p F = F)
    (hG : formalNorm p G = G) (h : (p : PowerSeries ℤ_[p]) ∣ F - G) : F = G := by
  apply separated
  intro k
  have hs (k : ℕ) : (p : PowerSeries ℤ_[p])^(k+1) ∣ F - G := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have he := norm_contract (Nat.succ_ne_zero k) ih
      rwa [hF,hG] at he
  exact (pow_dvd_pow _ (Nat.le_succ k)).trans (hs k)

theorem coleman_one : coleman (1 : PowerSeries ℤ_[p]) = 1 := by
  have h1 : formalNorm p (1 : PowerSeries ℤ_[p]) = 1 := by
    apply ext_disk
    intro t ht ht₀
    rw [eval_formalNorm_eq_prod ht ht₀ hp.out.ne_zero,map_one]
    exact Finset.prod_eq_one fun z hz => map_one (evalHom (root_lt_one ht hp.out.pos hz))
  exact (norm_unique h1 (norm_fixed _) (lift_dvd _)).symm

theorem coleman_mul (F G : PowerSeries ℤ_[p]) :
    coleman (F*G) = coleman F * coleman G := by
  apply norm_unique (norm_fixed _)
  · rw [norm_mul_series hp.out.pos,norm_fixed,norm_fixed]
  · have hm := dvd_add (dvd_mul_of_dvd_left (lift_dvd F) G)
      (dvd_mul_of_dvd_right (lift_dvd G) (coleman F))
    rw [sub_mul,mul_sub,sub_add_sub_cancel] at hm
    simpa only [sub_sub_sub_cancel_left] using dvd_sub hm (lift_dvd (F*G))

theorem constant_coleman {F : PowerSeries ℤ_[p]} (h : constantCoeff F = 1) :
    constantCoeff (coleman F) = 1 := by
  symm
  apply separated_coeff
  intro k
  have ht := (series_dvd_iff _ _).mp (estimate F k) 0
  rw [coeff_zero_eq_constantCoeff_apply,map_sub,constantCoeff_formalNorm
    (pow_ne_zero k hp.out.ne_zero),h,one_pow] at ht
  exact (pow_dvd_pow _ (Nat.le_succ k)).trans ht

end YapNorm

end
end Coleman

section ColemanProduct

/-! Finite norm congruences on a divisor imply an exact identity for
the product of its Coleman values. The depth can be shifted by any
constant independent of the layer. -/

open PowerSeries Filter Topology
open scoped Classical
noncomputable section

namespace YapNorm

variable {p : ℕ} [hp : Fact p.Prime]

theorem eval_estimate (F : PowerSeries ℤ_[p]) {t : ℂ_[p]} (ht : ‖t‖ < 1)
    (ht₀ : t ≠ 0) (r : ℕ) :
    ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, value F z) - value (coleman F) t‖ ≤
      ‖(p : ℂ_[p])‖ ^ (r+1) := by
  obtain ⟨H,hH⟩ := estimate F r
  have e := congrArg (evalHom ht) hH
  rw [map_sub,eval_formalNorm_eq_prod ht ht₀ (pow_ne_zero r hp.out.ne_zero),
    map_mul,map_pow,map_natCast] at e
  change ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, value F z) - evalHom ht (coleman F)‖ ≤ _
  rw [e,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (norm_evalHom_le_one ht H)

theorem tendsto_layer (F : PowerSeries ℤ_[p]) {t : ℂ_[p]} (ht : ‖t‖ < 1)
    (ht₀ : t ≠ 0) (k : ℕ) :
    Tendsto (fun r : ℕ => ∏ z ∈ Polynomial.nthRootsFinset (p ^ (r+k)) t, value F z)
      atTop (𝓝 (value (coleman F) t)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_pow_atTop_nhds_zero_of_lt_one
    (norm_nonneg _) (norm_prime_lt_one p))
  intro r
  exact (eval_estimate F ht ht₀ _).trans
    (pow_le_pow_of_le_one (norm_nonneg _) (norm_prime_lt_one p).le (by omega))

theorem prod_eq_one {ι : Type*} (S : Finset ι) (t : ι → ℂ_[p])
    (ht : ∀ i ∈ S, ‖t i‖ < 1) (ht₀ : ∀ i ∈ S, t i ≠ 0)
    (F : PowerSeries ℤ_[p]) (k : ℕ)
    (hn : ∀ r : ℕ, ‖(∏ i ∈ S, ∏ z ∈ Polynomial.nthRootsFinset (p ^ (r+k)) (t i), value F z)
      - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ r) : (∏ i ∈ S, value (coleman F) (t i)) = 1 := by
  have he := tendsto_finsetProd S (fun i hi => tendsto_layer F (ht i hi) (ht₀ i hi) k)
  refine tendsto_nhds_unique he ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) hn
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_prime_lt_one p))

theorem coleman_mod (F : PowerSeries ℤ_[p]) :
    PowerSeries.map PadicInt.toZMod (coleman F) = PowerSeries.map PadicInt.toZMod F := by
  have he := lift_dvd F
  obtain ⟨H,hH⟩ := he
  have h := congrArg (PowerSeries.map PadicInt.toZMod) hH
  let : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  rw [map_sub,map_mul,map_natCast,CharP.cast_eq_zero _ p,zero_mul,sub_eq_zero] at h
  exact h.symm

theorem coleman_eq_iff (F G : PowerSeries ℤ_[p]) :
    coleman F = coleman G ↔ PowerSeries.map PadicInt.toZMod F =
      PowerSeries.map PadicInt.toZMod G := by
  constructor
  · intro h
    rw [←coleman_mod F,←coleman_mod G,h]
  · intro h
    apply norm_unique (norm_fixed _) (norm_fixed _)
    apply redExpand_dvd
    unfold redExpand
    rw [RingHom.comp_apply,map_sub,coleman_mod,coleman_mod,h,sub_self,map_zero]

def logDerivative (F : PowerSeries ℤ_[p]) :=
  PowerSeries.derivative F * Ring.inverse F

theorem logDerivative_mul {F : PowerSeries ℤ_[p]} (hF : constantCoeff F = 1) :
    logDerivative F * F = PowerSeries.derivative F := by
  have hu : IsUnit F := isUnit_iff_constantCoeff.mpr (hF.symm ▸ isUnit_one)
  rw [logDerivative,mul_assoc,Ring.inverse_mul_cancel F hu,mul_one]

theorem logDerivative_ne_zero {F : PowerSeries ℤ_[p]} (hF : constantCoeff F = 1)
    (hne : PowerSeries.map PadicInt.toZMod F ≠ 1) : logDerivative (coleman F) ≠ 0 := by
  intro h
  have hd := logDerivative_mul (constant_coleman hF)
  rw [h,zero_mul] at hd
  have he : coleman F = 1 := by
    apply PowerSeries.ext
    intro i
    cases i with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
        constant_coleman hF,map_one]
    | succ i =>
      have hc := congrArg (coeff (R := ℤ_[p]) i) hd.symm
      rw [coeff_derivative,map_zero] at hc
      have hn : (i : ℤ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      rw [coeff_one,if_neg (Nat.succ_ne_zero i)]
      exact (mul_eq_zero.mp hc).resolve_right hn
  apply hne
  rw [←coleman_mod F,he,map_one]

end YapNorm

end
end ColemanProduct
