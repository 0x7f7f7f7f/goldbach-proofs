import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LaurentModel
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateEisenstein
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateJInvariant
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TateExpansion in the Goldbach archive (Apache-2.0).

section TateMatch

/-! Identify the integral series used in the norm calculation with the
analytic Tate parameter determined by a pole of j. -/

open TateCurvesTheta
open scoped Classical
noncomputable section

namespace MazurTate

variable {p : ℕ} [Fact p.Prime]

theorem specialize_curve (t : TateParameter ℂ_[p]) :
    TateUnit.curve t.norm_lt_one = t.tateCurve := by
  have eq (k : ℕ) : YapNorm.evalHom t.norm_lt_one (TateUnit.s p k) = t.eisenstein k :=
    (TateUnit.evalHom_s_eq_qexp t.norm_lt_one k).trans (t.eisenstein_eq_qexp k).symm
  rw [TateUnit.curve_eq, eq, eq]
  rfl

theorem specialize_j (t : TateParameter ℂ_[p]) : TateUnit.j (t.q : ℂ_[p]) = t.tateJ := by
  rw [TateUnit.j_eq t.norm_lt_one, specialize_curve]
  rfl

theorem disk_param {j : ℂ_[p]} (hj : 1 < ‖j‖) :
    ∃! z : ℂ_[p], z ≠ 0 ∧ ‖z‖ < 1 ∧ TateUnit.j z = j := by
  obtain ⟨t,ht⟩ := TateParameter.exists_tateParameter_tateJ_eq (by norm_num) hj
  refine ⟨(t.q : ℂ_[p]), ⟨t.q.ne_zero,t.norm_lt_one,(specialize_j t).trans ht⟩, ?_⟩
  rintro z ⟨hz,hu,he⟩
  let s := TateParameter.ofNormLtOne hz hu
  have hst : s.tateJ = t.tateJ := (specialize_j s).symm.trans (he.trans ht.symm)
  have ee := s.tateJ_injective t (by norm_num) hst
  exact congrArg (fun u : TateParameter ℂ_[p] => (u.q : ℂ_[p])) ee

theorem no_simultaneous_norms (hp : 7 ≤ p) (t : TateParameter ℂ_[p])
    (hc : ∀ r : ℕ, 1 ≤ r →
      ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) (t.q : ℂ_[p]),
        (1 - 54000 / TateUnit.j z)) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ (r + 1)) : False := by
  obtain ⟨r, hr, h⟩ := TateUnit.exists_layer hp t.norm_q_pos t.norm_lt_one
  exact h.not_ge (hc r hr)

end MazurTate

end
end TateMatch

section PhiDisk

/-!
The complete prime correspondence on the punctured Tate disc, including
the residue characteristic. Evaluation on integral power series extends
to Laurent series by inverting the parameter. The two norm ranges then
separate the power branch from the roots of the parameter.

For the prime transform, `PhiDisk.diskRoots p q` supplies
`MazurQuotient.PrimeTransform.DiskRoots p q` directly. The multiset version
uses `PhiDisk.params_ok p q hz₀ hz` and `PhiDisk.roots_map p q hz₀ hz`
as the two proofs in `primeTransformTest_value_of_roots`.
-/

open PhiPrime LaurentSeries Polynomial
open scoped Classical
noncomputable section
namespace PhiDisk

section Evaluation

variable {p : ℕ} [Fact p.Prime] {z : ℂ_[p]}

private theorem unit_X (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    IsUnit (YapNorm.evalHom hz PowerSeries.X) := by
  rw [YapNorm.evalHom_X]
  exact isUnit_iff_ne_zero.mpr hz₀

private def evalLaurent (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : ℤ_[p]⸨X⸩ →+* ℂ_[p] :=
  IsLocalization.Away.lift (S := ℤ_[p]⸨X⸩) (g := YapNorm.evalHom hz)
    PowerSeries.X (unit_X hz₀ hz)

private theorem evalLaurent_coe (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) (F : PowerSeries ℤ_[p]) :
    evalLaurent hz₀ hz (F : ℤ_[p]⸨X⸩) = YapNorm.value F z :=
  IsLocalization.Away.lift_eq (S := ℤ_[p]⸨X⸩) (g := YapNorm.evalHom hz)
    PowerSeries.X (unit_X hz₀ hz) F

private theorem eval_JOver (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    evalLaurent hz₀ hz (JOver ℤ_[p]) = TateUnit.j z := by
  have h := congrArg (evalLaurent hz₀ hz) (JOver_Jinv p)
  rw [map_mul, evalLaurent_coe, map_one] at h
  exact eq_inv_of_mul_eq_one_left h

private theorem eval_subst_JOver (q : ℕ) [NeZero q] (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    evalLaurent hz₀ hz (substXPow q (JOver ℤ_[p])) = TateUnit.j (z ^ q) := by
  have h := congrArg (substXPow q) (JOver_Jinv p)
  rw [map_mul, substXPow_coe, map_one] at h
  have e := congrArg (evalLaurent hz₀ hz) h
  rw [map_mul, evalLaurent_coe, ColemanLog.value_expand, map_one] at e
  exact eq_inv_of_mul_eq_one_left e

end Evaluation

variable (p q : ℕ) [Fact p.Prime] [hq : Fact q.Prime] {z : ℂ_[p]}

/-- The larger-norm root is obtained by taking the q-th power of the parameter. -/
theorem power_root (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ((Φ q).map (intEval (TateUnit.j z))).eval (TateUnit.j (z ^ q)) = 0 := by
  have h := congrArg (evalLaurent hz₀ hz) (Φ_root_over q ℤ_[p])
  rw [map_eval_intEval, eval_JOver, eval_subst_JOver, map_zero] at h
  exact h

/-- Parameters for the whole fibre, in the form used by primeTransformTest_value_of_roots. -/
theorem params_ok (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ∀ w ∈ (z ^ q ::ₘ nthRoots q z), w ≠ 0 ∧ ‖w‖ < 1 := by
  intro w hw
  rcases Multiset.mem_cons.mp hw with rfl | h
  · refine ⟨pow_ne_zero q hz₀, ?_⟩
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hq.out.ne_zero
  have he := (mem_nthRoots hq.out.pos).mp h
  constructor
  · intro e
    rw [e, zero_pow hq.out.ne_zero] at he
    exact hz₀ he.symm
  · by_contra! hle
    have hpow : 1 ≤ ‖w‖ ^ q := one_le_pow₀ hle
    rw [← norm_pow, he] at hpow
    exact hz.not_ge hpow

private theorem one_lt_j (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) : 1 < ‖TateUnit.j z‖ := by
  rw [TateUnit.norm_j (norm_pos_iff.mpr hz₀) hz]
  exact (one_lt_inv₀ (norm_pos_iff.mpr hz₀)).mpr hz

theorem norm_large (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ‖TateUnit.j (z ^ q)‖ = ‖TateUnit.j z‖ ^ q ∧
      ‖TateUnit.j z‖ < ‖TateUnit.j (z ^ q)‖ := by
  obtain ⟨hu, hv⟩ := params_ok p q hz₀ hz _ (Multiset.mem_cons_self _ _)
  have he : ‖TateUnit.j (z ^ q)‖ = ‖TateUnit.j z‖ ^ q := by
    rw [TateUnit.norm_j (norm_pos_iff.mpr hu) hv, TateUnit.norm_j (norm_pos_iff.mpr hz₀) hz,
      norm_pow, inv_pow]
  refine ⟨he, ?_⟩
  rw [he]
  simpa only [pow_one] using pow_lt_pow_right₀ (one_lt_j p hz₀ hz) hq.out.one_lt

theorem norm_small (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) {w : ℂ_[p]} (hw : w ∈ nthRoots q z) :
    ‖TateUnit.j w‖ ^ q = ‖TateUnit.j z‖ ∧
      1 < ‖TateUnit.j w‖ ∧ ‖TateUnit.j w‖ < ‖TateUnit.j z‖ := by
  obtain ⟨hu, hv⟩ := params_ok p q hz₀ hz w (Multiset.mem_cons_of_mem hw)
  have h := norm_large p q hu hv
  rw [(mem_nthRoots hq.out.pos).mp hw] at h
  exact ⟨h.1.symm, one_lt_j p hu hv, h.2⟩

private theorem radicals_nodup (hz₀ : z ≠ 0) : (nthRoots q z).Nodup :=
  Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C z
    (Nat.cast_ne_zero.mpr hq.out.ne_zero) hz₀)

private theorem values_nodup (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ((z ^ q ::ₘ nthRoots q z).map TateUnit.j).Nodup := by
  have hd : (z ^ q ::ₘ nthRoots q z).Nodup := by
    refine Multiset.nodup_cons.mpr ⟨?_, radicals_nodup p q hz₀⟩
    intro h
    exact (norm_large p q hz₀ hz).2.not_ge (norm_small p q hz₀ hz h).2.2.le
  refine hd.map_on ?_
  intro x hx y hy he
  obtain ⟨hx₀, hx₁⟩ := params_ok p q hz₀ hz x hx
  obtain ⟨hy₀, hy₁⟩ := params_ok p q hz₀ hz y hy
  exact (MazurTate.disk_param (one_lt_j p hx₀ hx₁)).unique
    ⟨hx₀, hx₁, rfl⟩ ⟨hy₀, hy₁, he.symm⟩

/-- One power parameter and all q radicals, as a multiset with no multiplicity lost. -/
theorem roots_map (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ((Φ q).map (intEval (TateUnit.j z))).roots =
      (z ^ q ::ₘ nthRoots q z).map TateUnit.j := by
  refine roots_eq_of_natDegree_le_card_of_ne_zero
    (S := ⟨_, values_nodup p q hz₀ hz⟩) ?_ ?_ ((Φ_monic q).map _).ne_zero
  · intro y hy
    change y ∈ (z ^ q ::ₘ nthRoots q z).map TateUnit.j at hy
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨hw₀, hw₁⟩ := params_ok p q hz₀ hz w hw
    rcases Multiset.mem_cons.mp hw with rfl | h
    · exact power_root p q hz₀ hz
    have hpw := power_root p q hw₀ hw₁
    rw [(mem_nthRoots hq.out.pos).mp h] at hpw
    rw [Φ_swap_eval]
    exact hpw
  · change _ ≤ Multiset.card ((z ^ q ::ₘ nthRoots q z).map TateUnit.j)
    refine natDegree_map_le.trans ?_
    simp only [Φ_natDegree, Multiset.card_map, Multiset.card_cons, nthRoots,
      IsAlgClosed.card_roots_eq_natDegree, natDegree_X_pow_sub_C, le_refl]

theorem roots (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ((Φ q).map (intEval (TateUnit.j z))).roots =
      {TateUnit.j (z ^ q)} + (nthRoots q z).map TateUnit.j := by
  rw [roots_map p q hz₀ hz, Multiset.map_cons, Multiset.singleton_add]

/-- The same fibre indexed by the finite set of radicals, for the Hecke product. -/
theorem diskRoots :
    ∀ z : ℂ_[p], z ≠ 0 → ‖z‖ < 1 →
      ((Φ q).map (intEval (TateUnit.j z))).roots =
        TateUnit.j (z ^ q) ::ₘ (nthRootsFinset q z).val.map TateUnit.j := by
  intro z hz₀ hz
  rw [roots_map p q hz₀ hz, Multiset.map_cons, nthRootsFinset_def,
    Multiset.toFinset_val, (radicals_nodup p q hz₀).dedup]

theorem roots_nodup (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ((Φ q).map (intEval (TateUnit.j z))).roots.Nodup := by
  rw [roots_map p q hz₀ hz]
  exact values_nodup p q hz₀ hz

theorem separable (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    ((Φ q).map (intEval (TateUnit.j z))).Separable :=
  (nodup_roots_iff_of_splits ((Φ_monic q).map _).ne_zero (IsAlgClosed.splits _)).mp
    (roots_nodup p q hz₀ hz)

theorem norm_branches (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) {y : ℂ_[p]}
    (hy : y ∈ ((Φ q).map (intEval (TateUnit.j z))).roots) :
    (y = TateUnit.j (z ^ q) ∧ ‖y‖ = ‖TateUnit.j z‖ ^ q ∧ ‖TateUnit.j z‖ < ‖y‖) ∨
    (‖y‖ ^ q = ‖TateUnit.j z‖ ∧ 1 < ‖y‖ ∧ ‖y‖ < ‖TateUnit.j z‖) := by
  rw [roots_map p q hz₀ hz, Multiset.map_cons, Multiset.mem_cons] at hy
  rcases hy with rfl | hy
  · exact Or.inl ⟨rfl, norm_large p q hz₀ hz⟩
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hy
  exact Or.inr (norm_small p q hz₀ hz hw)

end PhiDisk
end

end PhiDisk
