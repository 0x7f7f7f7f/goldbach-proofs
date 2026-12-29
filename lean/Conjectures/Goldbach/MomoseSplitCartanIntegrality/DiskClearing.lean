import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskPoints
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLocations
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalDivisors
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskHecke

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DiskClearing in the Goldbach archive (Apache-2.0).

section DiskClearProduct

/-!
The value of a rational polynomial divided by its constant coefficient,
factored in the Laurent series ring. Nonarchimedean multiplication retains
the same bound on the difference from one, independently of the degree.
-/

open Polynomial DiskLog
open scoped Classical LaurentSeries
noncomputable section
namespace DiskClear

variable {A L : Type*} [CommRing A] [Algebra ℚ A] [NormedField L]

def normalized (Q : ℚ[X]) (t : A) : A :=
  algebraMap ℚ A (Q.coeff 0)⁻¹ * aeval t Q

section Factorization

variable [Algebra ℚ L] [IsAlgClosed L]

private theorem mapped_aeval (φ : A →+* L⸨X⸩) (t : A) {Q : ℚ[X]} (hm : Q.Monic) :
    φ (aeval t Q) = ((Q.aroots L).map fun b => φ t - HahnSeries.C b).prod := by
  let B := Q.map (algebraMap ℚ L)
  have hcomp : φ.comp (algebraMap ℚ A) =
      (HahnSeries.C : L →+* L⸨X⸩).comp (algebraMap ℚ L) := Subsingleton.elim _ _
  have he : φ (aeval t Q) = B.eval₂ HahnSeries.C (φ t) := by
    rw [aeval_def, hom_eval₂, hcomp, show B = Q.map (algebraMap ℚ L) from rfl, eval₂_map]
  have hf : B = (B.roots.map fun b => X - C b).prod :=
    (IsAlgClosed.splits B).eq_prod_roots_of_monic (hm.map _)
  rw [he, hf, eval₂_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval₂_sub, eval₂_X, eval₂_C, B, aroots_def]

theorem normalized_product (φ : A →+* L⸨X⸩) (t : A) {Q : ℚ[X]}
    (hm : Q.Monic) (hc : Q.coeff 0 ≠ 0) :
    φ (normalized Q t) = ((Q.aroots L).map fun b => 1 - b⁻¹ • φ t).prod := by
  have h0 : φ (algebraMap ℚ A (Q.coeff 0)) =
      ((Q.aroots L).map fun b => (0 : L⸨X⸩) - HahnSeries.C b).prod := by
    rw [coeff_zero_eq_aeval_zero', mapped_aeval φ _ hm, map_zero]
  have hmul : φ (aeval t Q) = φ (algebraMap ℚ A (Q.coeff 0)) *
      ((Q.aroots L).map fun b => 1 - b⁻¹ • φ t).prod := by
    rw [mapped_aeval φ _ hm, h0, ← Multiset.prod_map_mul]
    apply congrArg Multiset.prod
    refine Multiset.map_congr rfl fun b hb => ?_
    have hn : b ≠ 0 := by
      rintro rfl
      have hz := (mem_aroots'.mp hb).2
      rw [← coeff_zero_eq_aeval_zero'] at hz
      exact hc ((algebraMap ℚ L).injective (hz.trans (map_zero _).symm))
    rw [zero_sub, ← HahnSeries.C_mul_eq_smul, neg_mul, mul_sub, mul_one, ← mul_assoc,
      ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul, neg_sub]
  rw [normalized, map_mul, hmul, ← mul_assoc, ← map_mul, ← map_mul,
    inv_mul_cancel₀ hc, map_one, map_one, one_mul]

end Factorization

section Bounds

variable [IsUltrametricDist L] {ρ B : ℝ} {x y : L⸨X⸩}

theorem mul_bound (hx : Bound ρ (x - 1) B) (hy : Bound ρ (y - 1) B) (hb : B ≤ 1) :
    Bound ρ (x * y - 1) B := by
  have hy' : Bound ρ y 1 := by
    simpa only [sub_add_cancel, max_eq_right hb] using hy.add (Bound.one hx.pos)
  rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
  simpa only [mul_one, max_self] using (hx.mul hy').add hy

theorem prod_bound {ι : Type*} (S : Multiset ι) (f : ι → L⸨X⸩)
    (hρ : 0 < ρ) (hb₀ : 0 ≤ B) (hb : B ≤ 1) (hf : ∀ i ∈ S, Bound ρ (f i - 1) B) :
    Bound ρ ((S.map f).prod - 1) B := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨hρ, fun i => ?_⟩
    simpa using hb₀
  | cons i S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_bound (hf i (Multiset.mem_cons_self _ _))
      (ih (fun j hj => hf j (Multiset.mem_cons_of_mem hj))) hb

theorem normalized_bound [Algebra ℚ L] [IsAlgClosed L] (φ : A →+* L⸨X⸩) (t : A)
    {Q : ℚ[X]} (hm : Q.Monic) (hc : Q.coeff 0 ≠ 0)
    {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (hr : η ≤ ρ)
    (ht : Bound ρ (φ t) ((ρ ^ d)⁻¹))
    (ha : ∀ b ∈ Q.aroots L, ‖b⁻¹‖ ≤ η ^ d) :
    Bound ρ (φ (normalized Q t) - 1) ((η / ρ) ^ d) := by
  rw [normalized_product φ t hm hc]
  refine prod_bound _ _ ht.pos (pow_nonneg (div_nonneg hη ht.pos.le) _)
    (pow_le_one₀ (div_nonneg hη ht.pos.le) ((div_le_one ht.pos).mpr hr)) ?_
  intro b hb
  rw [sub_right_comm, sub_self, zero_sub, ← neg_smul]
  apply (ht.smul _).mono
  rw [norm_neg, div_pow, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (ha b hb) (inv_nonneg.mpr (pow_nonneg ht.pos.le _))

end Bounds
end DiskClear
end

end DiskClearProduct

section DiskClearSection

/-!
A specialization of the integral cancellation in Workbench.PrincipalPart
to the initial monomial Y^p. At the opposite cusp the corrections are X
and smaller powers of Y. All of them are strictly smaller at each of the
specified ultrametric evaluations as well.
-/

open scoped LaurentSeries
open PrincipalPart
noncomputable section
namespace DiskClear

variable {A L I : Type*} [CommRing A] [NormedField L] [IsUltrametricDist L]

private theorem subtract_lower {F G : ℚ⸨X⸩} {n k : ℕ}
    (hF : IntegralPole F n) (hG : IntegralPole G k) (hk : k < n) (c : ℤ) :
    IntegralPole (F - c • G) n := by
  refine ⟨fun i => ?_, fun i hi => ?_, ?_⟩
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul]
    exact sub_mem (hF.integral i) ((⊥ : Subring ℚ).zsmul_mem (hG.integral i) c)
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hF.lower i hi,
      hG.lower i (by omega), smul_zero, sub_zero]
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hF.leading,
      hG.lower _ (by omega), smul_zero, sub_zero]

private theorem cancel (e e' : A →+* ℚ⸨X⸩) (u : I → A →+* L) (s : I → ℝ)
    (hs : ∀ i, 1 < s i) {n bound : ℕ}
    (steps : ∀ m : ℕ, m ≤ bound → ∃ (g : A) (k : ℕ), k < n ∧
      IntegralPole (e g) k ∧ IntegralPole (e' g) m ∧ ∀ i, ‖u i g‖ = s i ^ k)
    (r : ℕ) (hr : r ≤ bound) (f : A) (hfirst : IntegralPole (e f) n)
    (hint : ∀ j : ℤ, (e' f).coeff j ∈ (⊥ : Subring ℚ)) (hsecond : PoleLE (e' f) r)
    (hu : ∀ i, ‖u i f‖ = s i ^ n) :
    ∃ t : A, IntegralPole (e t) n ∧ PoleLE (e' t) 0 ∧ ∀ i, ‖u i t‖ = s i ^ n := by
  induction r generalizing f with
  | zero => exact ⟨f, hfirst, hsecond, hu⟩
  | succ r ih =>
    obtain ⟨g, k, hk, hg, hg', hv⟩ := steps (r + 1) hr
    obtain ⟨c, hc⟩ := Subring.mem_bot.mp (hint (-((r + 1 : ℕ) : ℤ)))
    refine ih (by omega) (f - c • g) ?_ ?_ ?_ ?_
    · rw [map_sub, map_zsmul]
      exact subtract_lower hfirst hg hk c
    · intro j
      rw [map_sub, map_zsmul, HahnSeries.coeff_sub, HahnSeries.coeff_smul]
      exact sub_mem (hint j) ((⊥ : Subring ℚ).zsmul_mem (hg'.integral j) c)
    · intro j hj
      rw [map_sub, map_zsmul, HahnSeries.coeff_sub, HahnSeries.coeff_smul]
      by_cases he : j = -((r + 1 : ℕ) : ℤ)
      · rw [he, hg'.leading, zsmul_eq_mul, mul_one, hc, sub_self]
      · have hlt : j < -((r + 1 : ℕ) : ℤ) := by omega
        rw [hsecond j hlt, hg'.lower j hlt, smul_zero, sub_zero]
    · intro i
      have hlt : ‖-(c • u i g)‖ < ‖u i f‖ := by
        rw [norm_neg, zsmul_eq_mul, norm_mul, hu, hv]
        exact (mul_le_of_le_one_left (pow_nonneg (zero_le_one.trans (hs i).le) _)
          (IsUltrametricDist.norm_intCast_le_one L c)).trans_lt (pow_lt_pow_right₀ (hs i) hk)
      rw [map_sub, map_zsmul, sub_eq_add_neg,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hu]

theorem section_with_norm (e e' : A →+* ℚ⸨X⸩) (u : I → A →+* L) (s : I → ℝ)
    (hs : ∀ i, 1 < s i) (x y : A) {p : ℕ} (hp : 2 ≤ p)
    (hx : IntegralPole (e x) 1) (hy : IntegralPole (e y) p)
    (hx' : IntegralPole (e' x) p) (hy' : IntegralPole (e' y) 1)
    (hu : ∀ i, ‖u i x‖ = s i) (hv : ∀ i, ‖u i y‖ = s i ^ p) :
    ∃ t : A, IntegralPole (e t) (p ^ 2) ∧ PoleLE (e' t) 0 ∧
      ∀ i, ‖u i t‖ = s i ^ (p ^ 2) := by
  have hpow (m : ℕ) : IntegralPole (e (y ^ m)) (p * m) ∧
      IntegralPole (e' (y ^ m)) m ∧ ∀ i, ‖u i (y ^ m)‖ = s i ^ (p * m) := by
    refine ⟨by rw [map_pow]; exact hy.pow m, ?_, ?_⟩
    · rw [map_pow]
      simpa only [one_mul] using hy'.pow m
    · intro i
      rw [map_pow, norm_pow, hv, pow_mul]
  obtain ⟨ha, hb, hc⟩ := hpow p
  rw [pow_two]
  refine cancel e e' u s hs (bound := p) ?_ p le_rfl (y ^ p) ha hb.integral hb.lower hc
  intro m hm
  rcases hm.eq_or_lt with h | h
  · subst m
    exact ⟨x, 1, by nlinarith, hx, hx', fun i => by rw [hu, pow_one]⟩
  · exact ⟨y ^ m, p * m, Nat.mul_lt_mul_of_pos_left h (by omega), hpow m⟩

end DiskClear
end

end DiskClearSection

section DiskClear

/-!
Clearing one closed point by a function with a single pole. The function
is the minimal polynomial of the residue of a section, evaluated at the
section and divided by its constant coefficient. Its pole order and the
bounds at all radii are obtained from the same section and polynomial.
-/

open CuspField DiskPoint DiskLog PrincipalPart Polynomial WithZero
open scoped Classical LaurentSeries
noncomputable section
namespace DiskClear

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem integral_bound (ℓ : ℕ) [Fact ℓ.Prime] {F : ℚ⸨X⸩} {n : ℕ} (hF : IntegralPole F n)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    Bound ρ (CuspEval.extend ℓ F) ((ρ ^ n)⁻¹) := by
  refine ⟨hρ, fun i => ?_⟩
  rw [CuspEval.coeff_extend]
  by_cases hi : i < -(n : ℤ)
  · rw [hF.lower i hi, map_zero, norm_zero, zero_mul]
    exact inv_nonneg.mpr (pow_nonneg hρ.le n)
  refine (mul_le_of_le_one_left (zpow_pos hρ i).le
    (CuspEval.norm_integral ℓ (hF.integral i))).trans ?_
  simpa only [zpow_neg, zpow_natCast] using
    zpow_le_zpow_right_of_le_one₀ hρ hρ₁ (le_of_not_gt hi)

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime] {D : Model p K}

/-- The normalization by a nonzero rational scalar does not change the pole order. -/
theorem normalized_valuation {t : D.o.affineRing} {n : ℕ} (hn : 0 < n)
    (ht : IntegralPole (D.e t.val) n) {Q : ℚ[X]} (hm : Q.Monic) (hc : Q.coeff 0 ≠ 0) :
    D.o.1 (normalized Q t).val = exp ((Q.natDegree * n : ℕ) : ℤ) := by
  have hv := D.valuation_of_integralPole ht
  have hp : 1 < D.o.1 t.val := by
    rw [hv, one_lt_exp_iff]
    exact_mod_cast hn
  change D.o.1 (D.o.affineRing.val (normalized Q t)) = _
  rw [normalized, map_mul, AlgHom.commutes, ← aeval_algHom_apply]
  change D.o.1 (algebraMap ℚ K (Q.coeff 0)⁻¹ * aeval t.val Q) = _
  rw [map_mul, D.o.2.2 _ (inv_ne_zero hc), one_mul, D.o.valuation_aeval_of_one_lt hp hm.ne_zero,
    hv, ← exp_nsmul, nsmul_eq_mul, Nat.cast_mul]

variable (P : Closed D) (r : Relation p D.x D.y) (h : P.AllOnDisk r ℓ)

/-- All embeddings give the prescribed norm, using only the two Tate
coordinates. No comparison between the two Laurent parameters is needed. -/
theorem exists_section :
    ∃ t : D.o.affineRing, IntegralPole (D.e t.val) (p ^ 2) ∧
      ∀ ι : P.F →ₐ[ℚ] ℂ_[ℓ], ‖(ι (P.evalA r t))⁻¹‖ = ‖P.parameter r h ι‖ ^ (p ^ 2) := by
  let u (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) := (ι.comp P.evalR).toRingHom
  let s (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) := ‖P.parameter r h ι‖⁻¹
  have hs (ι) : 1 < s ι :=
    (one_lt_inv₀ (norm_pos_iff.mpr (P.parameter_spec r h ι).1)).mpr (P.parameter_spec r h ι).2.1
  have hx (ι) : ‖u ι (xR D)‖ = s ι := by
    obtain ⟨ha, hb, hx, _⟩ := P.parameter_spec r h ι
    change ‖ι P.first‖ = ‖P.parameter r h ι‖⁻¹
    rw [← hx, TateUnit.norm_j (norm_pos_iff.mpr ha) hb]
  have hy (ι) : ‖u ι (yR D r)‖ = s ι ^ p := by
    obtain ⟨ha, hb, _, hy⟩ := P.parameter_spec r h ι
    have hb' : ‖P.parameter r h ι ^ p‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hb (NeZero.ne p)
    change ‖ι (P.second r)‖ = (‖P.parameter r h ι‖⁻¹) ^ p
    rw [← hy, TateUnit.norm_j (norm_pos_iff.mpr (pow_ne_zero p ha)) hb', norm_pow, inv_pow]
  obtain ⟨f, hf, hreg, hu⟩ := section_with_norm D.left D.right u s hs (xR D) (yR D r)
    D.hp D.hx D.y_pole D.x_other_pole D.y_other_pole hx hy
  have ha : f.val ∈ D.o.affineRing := (D.affine_iff_integral r).mpr ⟨f.property, hreg⟩
  refine ⟨⟨f.val, ha⟩, hf, fun ι => ?_⟩
  change ‖(u ι f)⁻¹‖ = _
  rw [norm_inv, hu]
  change ((‖P.parameter r h ι‖⁻¹) ^ (p ^ 2))⁻¹ = _
  rw [inv_pow, inv_inv]

variable {η : ℝ} (hs : ∀ ι, ‖P.parameter r h ι‖ < η)

include hs in
theorem eta_pos : 0 < η := by
  have := D.functionField r
  let ι : P.F →ₐ[ℚ] ℂ_[ℓ] := IsAlgClosed.lift
  exact (norm_pos_iff.mpr (P.parameter_spec r h ι).1).trans (hs ι)

include hs in
/-- The degree multiplier is the degree of the residue of the chosen
section over ℚ. Every conjugate comes from an embedding of the full residue field. -/
theorem exists_clear_pow :
    ∃ (g : D.o.affineRing) (m : ℕ), g ≠ 0 ∧ 0 < P.pt.ord g ∧
      1 ≤ m ∧ m ≤ P.pt.deg ∧ D.o.ord g = -((m * p ^ 2 : ℕ) : ℤ) ∧
      ∀ ρ : ℝ, η ≤ ρ → ρ ≤ 1 →
        Bound ρ (CuspEval.extend ℓ (D.e g.val) - 1) ((η / ρ) ^ (p ^ 2)) := by
  have := D.functionField r
  have hη := eta_pos P r h hs
  obtain ⟨t, ht, hinv⟩ := exists_section P r h
  let a := P.evalA r t
  let Q := minpoly ℚ a
  have hi : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have ha : a ≠ 0 := by
    let ι : P.F →ₐ[ℚ] ℂ_[ℓ] := IsAlgClosed.lift
    have hpos : 0 < ‖(ι a)⁻¹‖ := by
      change 0 < ‖(ι (P.evalA r t))⁻¹‖
      rw [hinv]
      exact pow_pos (norm_pos_iff.mpr (P.parameter_spec r h ι).1) _
    intro he
    simp [he] at hpos
  have hm : Q.Monic := minpoly.monic hi
  have hc : Q.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hi ha
  have hroots : ∀ b ∈ Q.aroots ℂ_[ℓ], ‖b⁻¹‖ ≤ η ^ (p ^ 2) := by
    intro b hb
    have he : aeval b (minpoly ℚ a) = 0 := (mem_aroots'.mp hb).2
    obtain ⟨ι, hι⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) he
    rw [← hι]
    exact (hinv ι).le.trans (pow_le_pow_left₀ (norm_nonneg _) (hs ι).le _)
  have hv := normalized_valuation (D := D) (t := t) (pow_pos (NeZero.pos p) 2) ht hm hc
  have hg := D.o.ne_zero_of_valuation_eq hv
  have hz : P.evalA r (normalized Q t) = 0 := by
    rw [normalized, map_mul, ← aeval_algHom_apply]
    exact mul_eq_zero_of_right _ (minpoly.aeval ℚ a)
  refine ⟨normalized Q t, Q.natDegree, fun he => hg (congrArg Subtype.val he),
    (P.pt.valuation_lt_one_iff hg).mp ((P.evalA_zero_iff r _).mp hz),
    minpoly.natDegree_pos hi, minpoly.natDegree_le (A := ℚ) a,
    D.o.ord_eq_neg_of_valuation_eq_exp hv, ?_⟩
  intro ρ hr hρ₁
  let φ := (CuspEval.extend ℓ).comp (D.e.comp D.o.affineRing.val).toRingHom
  exact normalized_bound φ t hm hc hη.le hr (integral_bound ℓ ht (hη.trans_le hr) hρ₁) hroots

include hs in
/-- A single rational function works simultaneously at all radii in the disk. -/
theorem exists_clear :
    ∃ (g : D.o.affineRing) (d : ℕ), g ≠ 0 ∧ 0 < P.pt.ord g ∧
      p ^ 2 ≤ d ∧ d ≤ P.pt.deg * p ^ 2 ∧ D.o.ord g = -(d : ℤ) ∧
      ∀ ρ : ℝ, η < ρ → ρ ≤ 1 →
        Bound ρ (CuspEval.extend ℓ (D.e g.val) - 1) (η / ρ) := by
  obtain ⟨g, m, hg, hz, hm, hm', ho, hb⟩ := exists_clear_pow P r h hs
  refine ⟨g, m * p ^ 2, hg, hz, Nat.le_mul_of_pos_left _ hm, Nat.mul_le_mul_right _ hm', ho, ?_⟩
  intro ρ hr hρ₁
  have hη := eta_pos P r h hs
  have hρ := hη.trans hr
  exact (hb ρ hr.le hρ₁).mono (pow_le_of_le_one (div_nonneg hη.le hρ.le)
    ((div_le_one hρ).mpr hr.le) (pow_ne_zero 2 (NeZero.ne p)))

end DiskClear
end

end DiskClear

section DiskClearDivisor

/-!
Clearing an effective divisor with full geometric fibres on the small disk.
Orders are first prescribed away from the first cusp. Adding enough copies
of that cusp at the end also handles a divisor supported only at the cusp.
-/

open Curve CuspField CuspMove CuspZeros DiskPoint DiskLog
open scoped Classical
noncomputable section
namespace DiskClear

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]

/-- The witnesses multiply when orders add. The error bound is independent
of the number of factors and their multiplicities. -/
private def clearable (D : Model p K) (ℓ : ℕ) [Fact ℓ.Prime] {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) : AddSubmonoid (Curve.Divisor ℚ K) :=
  { carrier := {E | ∃ g : D.o.affineRing, g ≠ 0 ∧
      (∀ Q : Place ℚ K, Q ≠ D.o → E Q ≤ Q.ord g.val) ∧
      ∀ ρ : ℝ, η < ρ → ρ ≤ 1 →
        Bound ρ (CuspEval.extend ℓ (D.e g.val) - 1) (η / ρ)}, add_mem' := by
      rintro E F ⟨g, hg, ho, hb⟩ ⟨f, hf, ho', hb'⟩
      refine ⟨g * f, mul_ne_zero hg hf, ?_, ?_⟩
      · intro Q hQ
        have hg' : g.val ≠ 0 := fun he => hg (Subtype.ext he)
        have hf' : f.val ≠ 0 := fun he => hf (Subtype.ext he)
        change E Q + F Q ≤ Q.1.ord (g.val * f.val)
        rw [Q.1.ord_mul hg' hf']
        exact add_le_add (ho Q hQ) (ho' Q hQ)
      · intro ρ hr hρ
        change Bound ρ (CuspEval.extend ℓ (D.e (g.val * f.val)) - 1) (η / ρ)
        rw [map_mul, map_mul]
        exact mul_bound (hb ρ hr hρ) (hb' ρ hr hρ) ((div_le_one (hη.1.trans hr)).mpr hr.le)
    zero_mem' := by
      refine ⟨1, one_ne_zero, ?_, ?_⟩
      · intro Q _
        change (0 : ℤ) ≤ Q.1.ord 1
        exact Q.1.ord_one.ge
      · intro ρ hr _
        have hρ := hη.1.trans hr
        change Bound ρ (CuspEval.extend ℓ (D.e 1) - 1) (η / ρ)
        rw [map_one, map_one, sub_self]
        refine ⟨hρ, fun i => ?_⟩
        simpa using div_nonneg hη.1.le hρ.le }

variable (D : Model p K) (r : Relation p D.x D.y) (hJ : D.e D.x = PhiPrime.JOver ℚ)
  (ℓ : ℕ) [Fact ℓ.Prime]

include hJ in
private theorem clearable_single {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (Q : Place ℚ K) (hfull : ((fibres D r ℓ).atPoint Q).card = Q.deg)
    (hres : (fibres D r ℓ).restrict η Q = (fibres D r ℓ).atPoint Q) :
    Finsupp.single Q (1 : ℤ) ∈ clearable D ℓ hη := by
  have := D.functionField r
  by_cases hQ : Q = D.o
  · subst Q
    obtain ⟨g, hg, ho, hb⟩ := (clearable D ℓ hη).zero_mem
    refine ⟨g, hg, ?_, hb⟩
    intro R hR
    rw [Finsupp.single_eq_of_ne hR]
    exact ho R hR
  have hreg : Q.1 D.x ≤ 1 := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Q.deg_pos.trans_eq hfull.symm)
    exact (((mem_fibres D r).mp hz).resolve_left (fun he => hQ he.1)).2.1
  let P : Closed D := ⟨Q, hreg⟩
  let h := all_on_disk D r P hJ hfull
  have hs (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) : ‖P.parameter r h ι‖ < η := by
    let z := indexEquiv D r P hfull ι
    have hz : z.val ∈ (fibres D r ℓ).restrict η Q := by
      rw [hres]
      exact (mem_fibres D r).mpr z.property
    have he : z.val.val = P.parameter r h ι := index_coe D r P hJ hfull ι
    rw [← he]
    exact (Finset.mem_filter.mp hz).2
  obtain ⟨g, _, hg, hz, _, _, _, hb⟩ := exists_clear P r h hs
  refine ⟨g, hg, ?_, hb⟩
  intro R hR
  by_cases he : R = Q
  · subst R
    rw [Finsupp.single_eq_same]
    exact Int.add_one_le_of_lt hz
  rw [Finsupp.single_eq_of_ne he]
  exact R.valuation_le_one_iff.mp (g.property R hR)

include hJ in
/-- Clear all multiplicities with one rational affine function and one
choice of pole allowance, simultaneously for every larger disk radius. -/
theorem exists_clear_divisor (E : Curve.Divisor ℚ K) (η : ℝ) (hη : 0 < η) (hη₁ : η < 1)
    (hE : 0 ≤ E) (hc : (fibres D r ℓ).count η E = E.deg) :
    ∃ (g : D.o.affineRing) (d : ℕ), g ≠ 0 ∧ p ^ 2 ≤ d ∧
      E ≤ Curve.div ℚ g.val + point D.o d ∧
      ∀ ρ : ℝ, η < ρ → ρ ≤ 1 →
        Bound ρ (CuspEval.extend ℓ (D.e g.val) - 1) (η / ρ) := by
  have := D.functionField r
  have hη' : η ∈ Set.Ioo (0 : ℝ) 1 := ⟨hη, hη₁⟩
  have hsum : (∑ Q ∈ E.support, Finsupp.single Q (E Q)) ∈ clearable D ℓ hη' := by
    refine sum_mem fun Q hQ => ?_
    obtain ⟨hf, hr⟩ := full_of_nonzero hE hc hQ
    have hm := nsmul_mem (clearable_single D r hJ ℓ hη' Q hf hr) (E Q).toNat
    rwa [Finsupp.smul_single, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (hE Q)] at hm
  have he : (∑ Q ∈ E.support, Finsupp.single Q (E Q)) = E := Finsupp.sum_single E
  rw [he] at hsum
  obtain ⟨g, hg, ho, hb⟩ := hsum
  let d := max (p ^ 2) (E D.o - D.o.ord g.val).toNat
  refine ⟨g, d, hg, le_max_left _ _, ?_, hb⟩
  intro Q
  rw [Finsupp.add_apply, Curve.div_apply, point]
  by_cases hQ : Q = D.o
  · subst Q
    rw [Finsupp.single_eq_same]
    have hd : (E D.o - D.o.ord g.val).toNat ≤ d := le_max_right _ _
    omega
  rw [Finsupp.single_eq_of_ne hQ, add_zero]
  exact ho Q hQ

end DiskClear
end

end DiskClearDivisor

section DiskRadius

/-! Switching between the full open disk and small finite support. -/

open Curve ColemanLog
open scoped Classical
noncomputable section
namespace CuspZeros

variable {K : Type} [Field K] [Algebra ℚ K] {ℓ : ℕ} [Fact ℓ.Prime]
    {o : Place ℚ K} {S : Fibres o ℓ} {E F : Curve.Divisor ℚ K} {ρ : ℝ}

theorem finite_radius (d : ColemanLog.Divisor ℓ) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ DiskHecke.small η d := by
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image (insert (origin ℓ) d.support)
    (fun z => ‖z.val‖) (Finset.insert_nonempty _ _)
  obtain ⟨η,h₁,h₂⟩ := exists_between z.property
  exact ⟨η,(norm_nonneg _).trans_lt h₁,h₂,fun x hx =>
    (hm x (Finset.mem_insert_of_mem hx)).trans_lt h₁⟩

theorem Fibres.Full.small_count (hE : S.Full E) (h : 0 ≤ E)
    (hs : DiskHecke.small ρ (S.localize 1 E)) : S.count ρ E = E.deg :=
  (S.count_eq_iff h).mpr (hE.radius hs)

theorem small_of_count (h : 0 ≤ E) (hc : S.count ρ E = E.deg) :
    DiskHecke.small ρ (S.localize 1 E) := by
  rw [←(full_support h hc).1]
  exact fun _ h => S.support_inside h

theorem full_of_count (h : 0 ≤ E) (hc : S.count ρ E = E.deg) : S.Full E :=
  (Fibres.full_iff h).mpr (full_support h hc).2

theorem localize_of_support (h : E.support ⊆ F.support) :
    (S.localize 1 E).support ⊆ (S.localize 1 F).support := by
  intro z hz
  obtain ⟨P,hP,hzP⟩ := S.support_localize hz
  rw [Finsupp.mem_support_iff,S.localize_apply F hzP]
  exact Finsupp.mem_support_iff.mp (h hP)

theorem negative_part (hE : S.Full E) (hs : DiskHecke.small ρ (S.localize 1 E)) :
    ∃ Y : Curve.Divisor ℚ K, 0 ≤ Y ∧ -E ≤ Y ∧ S.count ρ Y = Y.deg := by
  let Y := -E ⊔ 0
  have hy : 0 ≤ Y := le_sup_right
  have hsub : Y.support ⊆ E.support := by
    intro Q hQ
    by_contra h
    apply Finsupp.mem_support_iff.mp hQ
    change -E Q ⊔ (0 : ℤ) = 0
    rw [Finsupp.notMem_support_iff.mp h,neg_zero,sup_idem]
  exact ⟨Y,hy,le_sup_left,(hE.of_support hsub).small_count hy
    (fun z hz => hs z (localize_of_support hsub hz))⟩

theorem small_center {d : ColemanLog.Divisor ℓ} (hd : DiskHecke.small ρ d) (hρ : 0 < ρ)
    (n : ℤ) : DiskHecke.small ρ (d - Finsupp.single (origin ℓ) n) := by
  refine DiskHecke.small_of_vanish fun z hz => ?_
  have hn : z ≠ origin ℓ := by
    intro h
    subst z
    exact not_lt_of_ge hz (by simpa [origin] using hρ)
  rw [Finsupp.sub_apply,hd.vanish _ hz,Finsupp.single_eq_of_ne hn,sub_zero]

theorem localize_add_small (hE : DiskHecke.small ρ (S.localize 1 E))
    (hF : DiskHecke.small ρ (S.localize 1 F)) :
    DiskHecke.small ρ (S.localize 1 (E+F)) := by
  rw [map_add]
  refine DiskHecke.small_of_vanish fun z hz => ?_
  rw [Finsupp.add_apply,hE.vanish _ hz,hF.vanish _ hz,add_zero]

end CuspZeros

end
end DiskRadius
