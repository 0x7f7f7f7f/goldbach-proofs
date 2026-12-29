import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DedekindGaps
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.InverseSplitting
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PrincipalParts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspGenerators
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LogPairing
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.InverseContraction

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ExactInversion in the Goldbach archive (Apache-2.0).

section InverseExactClosed

/-!
A fixed pole filtration is closed for coefficientwise convergence.
The ambient topological vector space is the product of the coefficient
fields indexed by ℤ. No topology on the Laurent series ring is required.
-/

noncomputable section

open CuspMove Filter PrincipalPart Topology
open scoped LaurentSeries TensorProduct

namespace InverseExact

variable {A : Type} [CommRing A] [Algebra ℚ A] {c : ℕ} (C : Chart A c)
  (L : Type) [Field L] [CharZero L]

def coordinates (d : ℕ) : (C.U d).baseChange L →ₗ[L] (ℤ → L) where
  toFun z := (extension C.e L z.val).coeff
  map_add' z w := by
    funext j
    rw [Submodule.coe_add, map_add, Pi.add_apply, HahnSeries.coeff_add]
  map_smul' t z := by
    funext j
    rw [Submodule.coe_smul, LaurentSeries.algHom_smul, RingHom.id_apply,
      Pi.smul_apply, HahnSeries.coeff_smul]

theorem mem_coordinates_iff (d : ℕ) (F : L⸨X⸩) :
    F.coeff ∈ LinearMap.range (coordinates C L d) ↔
      F ∈ (extension C.e L).range ∧ PoleLE F d := by
  constructor
  · rintro ⟨z, hz⟩
    have he : extension C.e L z.val = F := by
      ext j
      exact congrFun hz j
    rw [← he]
    exact ⟨(extension C.e L).mem_range_self _, C.mem_base.mp z.property⟩
  · rintro ⟨⟨z, rfl⟩, hp⟩
    exact ⟨⟨z, C.mem_base.mpr hp⟩, rfl⟩

variable {k : Type} [NontriviallyNormedField k] [CharZero k] [CompleteSpace k]

theorem closed_coordinates (d : ℕ) :
    IsClosed (LinearMap.range (coordinates C k d) : Set (ℤ → k)) := by
  haveI : FiniteDimensional k ((C.U d).baseChange k) := (C.filtration k).finite d
  exact (LinearMap.range (coordinates C k d)).isClosed_of_finiteDimensional

theorem mem_of_tendsto {d : ℕ} {G : ℕ → k⸨X⸩} {F : k⸨X⸩}
    (hG : ∀ n, G n ∈ (extension C.e k).range ∧ PoleLE (G n) d)
    (ht : ∀ j, Tendsto (fun n => (G n).coeff j) atTop (𝓝 (F.coeff j))) :
    F ∈ (extension C.e k).range ∧ PoleLE F d := by
  apply (mem_coordinates_iff C k d F).mp
  have h : Tendsto (fun n => (G n).coeff) atTop (𝓝 F.coeff) := tendsto_pi_nhds.mpr ht
  exact (closed_coordinates C d).mem_of_tendsto h
    (Eventually.of_forall fun n => (mem_coordinates_iff C k d (G n)).mpr (hG n))

end InverseExact

end
end InverseExactClosed

section InverseExactApprox

/-!
At each precision remove the excessive poles of the error by a second
affine correction. The resulting approximants lie in one finite-dimensional
section space, so coefficientwise convergence recovers an affine tensor.
-/

noncomputable section

open CuspField CuspMove DiskLog Filter InverseSplit PrincipalPart Topology
open scoped LaurentSeries TensorProduct

namespace InverseExact

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
  (D : Model p K) (r : Relation p D.x D.y) {d : ℕ} {ρ ε : ℝ}
  {F B : ℂ_[p]⸨X⸩}

include r

theorem correct (hd : p ^ 2 ≤ d + 1) (hF : PoleLE F d) (hρ : ρ ≤ 1)
    (hB : B ∈ (expanded D).range) (hb : Bound ρ (F - B) ε) :
    ∃ z : ℂ_[p] ⊗[ℚ] D.o.affineRing,
      Bound ρ (expanded D z) ε ∧ (B + expanded D z ∈ (expanded D).range ∧
        PoleLE (B + expanded D z) d) ∧
      Bound ρ (F - (B + expanded D z)) ε := by
  obtain ⟨z, hz, he, hp⟩ := truncate D r hd hρ hb
  refine ⟨z, hz, ⟨add_mem hB ((expanded D).mem_range_self z), ?_⟩, ?_⟩
  · intro j hj
    have h := hp j hj
    rw [sub_sub, HahnSeries.coeff_sub, hF j hj, zero_sub, neg_eq_zero] at h
    exact h
  · rw [← sub_sub]
    exact he

theorem corrected (hd : p ^ 2 ≤ d + 1) (hF : PoleLE F d) (hρ : ρ ≤ 1)
    (ha : ∃ B ∈ (expanded D).range, Bound ρ (F - B) ε) :
    ∃ G : ℂ_[p]⸨X⸩, (G ∈ (expanded D).range ∧ PoleLE G d) ∧ Bound ρ (F - G) ε := by
  obtain ⟨B, hB, hb⟩ := ha
  obtain ⟨z, _, hp, he⟩ := correct D r hd hF hρ hB hb
  exact ⟨B + expanded D z, hp, he⟩

/-- Any sequence of errors converging to zero suffices. -/
theorem mem_of_errors (hd : p ^ 2 ≤ d + 1) (hF : PoleLE F d) (hρ : ρ ≤ 1)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (ha : ∀ n, ∃ B ∈ (expanded D).range, Bound ρ (F - B) (e n)) :
    F ∈ (expanded D).range := by
  choose G hG hb using fun n => corrected D r hd hF hρ (ha n)
  have ht (j : ℤ) : Tendsto (fun n => (G n).coeff j) atTop (𝓝 (F.coeff j)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun n => e n / ρ ^ j) atTop (𝓝 0) := by
      simpa only [zero_div] using he.div_const (ρ ^ j)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    rw [norm_sub_rev, ← HahnSeries.coeff_sub]
    exact (hb n).coeff_le j
  exact (mem_of_tendsto (D.chart r) (d := d) (G := G) (F := F) hG ht).1

theorem mem_of_approx (hd : p ^ 2 ≤ d) (hF : PoleLE F d)
    (ha : ∀ n : ℕ, ∃ B ∈ (expanded D).range, Bound (1 / 2) (F - B) ((1 / 2) ^ n)) :
    F ∈ (expanded D).range :=
  mem_of_errors D r (Nat.le_succ_of_le hd) hF (by norm_num : (1 : ℝ) / 2 ≤ 1)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) ha

theorem mem_of_sequence (hd : p ^ 2 ≤ d) (hF : PoleLE F d) (B : ℕ → ℂ_[p]⸨X⸩)
    (hB : ∀ n, B n ∈ (expanded D).range)
    (hb : ∀ n, Bound (1 / 2) (F - B n) ((1 / 2) ^ n)) :
    F ∈ (expanded D).range :=
  mem_of_approx D r hd hF fun n => ⟨B n, hB n, hb n⟩

end InverseExact

end
end InverseExactApprox

section InverseSplitProjection

/-!
A rational projection onto the image of the full principal-part map.
Its complementary rows are orthogonal sequences. Only the finitely
many columns indexed by the remaining negative slots will be used.
-/

noncomputable section

open PrincipalPart
open scoped LaurentSeries

namespace InverseSplit

variable {A : Type*} [CommRing A] [Algebra ℚ A] (e : A →ₐ[ℚ] ℚ⸨X⸩)

/-- Column i is the principal part of a rational affine function x i.
The error at slot j is the pairing with row j. -/
theorem rational_projection :
    ∃ (x : ℕ → A) (row : ℕ → orthogonal (Set.range e) ℚ), ∀ i j : ℕ,
      (row j).val i = (if i = j then 1 else 0) - pp (e (x i)) j := by
  let f := pp.comp (expansionLinear e.toRingHom)
  let U := LinearMap.range f
  obtain ⟨V, hV⟩ := U.exists_isCompl
  let P := U.projection V hV
  let Q := LinearMap.id (R := ℚ) (M := ℕ →₀ ℚ) - P
  have hp (i : ℕ) : ∃ a : A, pp (e a) = P (Finsupp.single i 1) :=
    Submodule.projection_apply_mem hV (Finsupp.single i 1)
  choose x hx using hp
  let a (j i : ℕ) := Q (Finsupp.single i 1) j
  have ha (j : ℕ) : a j ∈ orthogonal (Set.range e) ℚ := by
    have he : Finsupp.linearCombination ℚ (a j) = (Finsupp.lapply j).comp Q := by
      apply Finsupp.lhom_ext
      intro i t
      rw [Finsupp.linearCombination_single, LinearMap.comp_apply, Finsupp.lapply_apply]
      have hsingle : Finsupp.single i t = t • Finsupp.single i (1 : ℚ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_smul, Finsupp.smul_apply]
    refine mem_orthogonal.mpr ?_
    rintro _ ⟨y, rfl⟩
    have hy : pp (e y) ∈ U := ⟨y, rfl⟩
    have hQ : Q (pp (e y)) = 0 := by
      change pp (e y) - P (pp (e y)) = 0
      rw [show P (pp (e y)) = pp (e y) from Submodule.projection_apply_of_mem_left hV hy,
        sub_self]
    rw [pair_eq_linearCombination, he, LinearMap.comp_apply, hQ, map_zero]
  refine ⟨x, fun j => ⟨a j, ha j⟩, fun i j => ?_⟩
  change (Finsupp.single i (1 : ℚ) - P (Finsupp.single i 1)) j = _
  rw [Finsupp.sub_apply, Finsupp.single_apply, hx]

/-- The auxiliary cutoff can exceed c, since an arbitrary projection
may introduce new negative slots. It depends only on the chosen columns. -/
theorem finite_cutoff (x : ℕ → A) (c : ℕ) :
    ∃ n : ℕ, c ≤ n ∧ ∀ i < c, PoleLE (e (x i)) n := by
  let d (i : ℕ) := (-(e (x i)).order).toNat
  refine ⟨max c ((Finset.range c).sup d), le_max_left _ _, fun i hi j hj => ?_⟩
  have h : d i ≤ max c ((Finset.range c).sup d) :=
    le_trans (Finset.le_sup (f := d) (Finset.mem_range.mpr hi)) (le_max_right _ _)
  change (-(e (x i)).order).toNat ≤ _ at h
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

end InverseSplit

end
end InverseSplitProjection

section InverseSplitLow

/-!
The fixed finite part of the local inverse. The correcting tensor is a
finite linear combination of fixed rational columns and the regular part
is the power series of all remaining nonnegative coefficients.
-/

noncomputable section

open CuspField CuspMove DiskLog PrincipalPart
open scoped LaurentSeries PowerSeries TensorProduct

namespace InverseSplit

variable {A : Type} [CommRing A] [Algebra ℚ A] (e : A →ₐ[ℚ] ℚ⸨X⸩)
  (p : ℕ) [Fact p.Prime] {ρ : ℝ} {c : ℕ}

def Decomposition (ρ C : ℝ) (E : ℂ_[p]⸨X⸩) (ε δ : ℝ) : Prop :=
  ∃ (h : ℂ_[p] ⊗[ℚ] A) (R : ℂ_[p]⟦X⟧),
    Bound ρ (extension e ℂ_[p] h) (C * ε) ∧ Bound ρ (R : ℂ_[p]⸨X⸩) (C * ε) ∧
    Bound ρ (E - extension e ℂ_[p] h - (R : ℂ_[p]⸨X⸩)) (C * δ)

theorem low (hF : HasPoles (Set.range e) c) (hb : ∀ x, Bounded (e x))
    (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ (N : ℕ) (η : Fin N → orthogonal (Set.range e) ℚ),
      (∀ j i, ‖((η j).val i : ℂ_[p])‖ ≤ 1) ∧
      ∀ (E : ℂ_[p]⸨X⸩) (ε δ : ℝ), PoleLE E c → Bound ρ E ε →
        (∀ j, ‖moment p (η j).val E‖ ≤ δ) → Decomposition e p ρ C E ε δ := by
  obtain ⟨x, row, hr⟩ := rational_projection e
  obtain ⟨n, hcn, hx⟩ := finite_cutoff e x c
  obtain ⟨B, hB, hcols⟩ := bound_columns p hρ h₁ (fun i => e (x i)) (fun i => hb (x i)) c
  obtain ⟨M, hM, a, ha, htests⟩ := normalized_rows p hF hρ row n
  let C := max B M
  have hC : 1 ≤ C := hB.trans (le_max_left B M)
  refine ⟨C, hC, n + 1, fun j => ⟨a j, (ha j).1⟩, fun j => (ha j).2, ?_⟩
  intro E ε δ hp hE hη
  obtain ⟨hδ, hm⟩ := htests E δ fun j hj => hη ⟨j, hj⟩
  let h := liftLow c x E
  let F := E - extension e ℂ_[p] h
  have hh : Bound ρ (extension e ℂ_[p] h) (C * ε) :=
    (bound_liftLow e x h₁ (zero_le_one.trans hB) hcols hE).mono
      (mul_le_mul_of_nonneg_right (le_max_left B M) hE.nonneg)
  have hF' : Bound ρ F (C * ε) :=
    bound_sub (hE.mono (le_mul_of_one_le_left hE.nonneg hC)) hh
  have hp' : PoleLE F n := by
    intro k hk
    unfold F h
    rw [HahnSeries.coeff_sub, hp _ (by omega), liftLow_pole e hx _ hk, sub_self]
  refine ⟨h, regular F, hh, bound_regular hF', ?_⟩
  apply bound_remainder hρ (mul_nonneg (zero_le_one.trans hC) hδ) hp'
  intro j hj
  unfold F h
  rw [slot_error e x row hr hp]
  exact (hm j hj).trans (mul_le_mul_of_nonneg_right (le_max_right B M) hδ)

theorem finite_tests (hF : HasPoles (Set.range e) c) (hb : ∀ x, Bounded (e x))
    (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ (N : ℕ) (η : Fin N → orthogonal (Set.range e) ℚ),
      (∀ j i, ‖((η j).val i : ℂ_[p])‖ ≤ 1) ∧
      ∀ (E : ℂ_[p]⸨X⸩) (ε δ : ℝ), Bound ρ E ε →
        (∀ j, ‖moment p (η j).val E‖ ≤ δ) → Decomposition e p ρ C E ε δ := by
  obtain ⟨C, hC, N, η, hi, splitLow⟩ := low e p hF hb hρ h₁
  refine ⟨C, hC, N, η, hi, ?_⟩
  intro E ε δ hE hη
  have hs : HighSections (linearExtension e ℂ_[p]) c := extended_sections e hF
  obtain ⟨g, hg, hG, hp⟩ := high _ hs h₁ hE
  have ht (j : Fin N) : ‖moment p (η j).val (E - extension e ℂ_[p] g)‖ ≤ δ := by
    rw [map_sub, moment_extension e (η j).property, sub_zero]
    exact hη j
  obtain ⟨h, R, hh, hR, he⟩ := splitLow _ ε δ hp hG ht
  refine ⟨g + h, R, ?_⟩
  rw [map_add, ← sub_sub]
  exact ⟨bound_add (hg.mono (le_mul_of_one_le_left hE.nonneg hC)) hh, hR, he⟩

end InverseSplit

end
end InverseSplitLow

section InverseSplit

/-!
Local inverse at a one-cusp affine ring. The series tested by DiskLog
is T times the coefficient of dT, i.e. it has zero constant term.
The uniform theorem is valid at any fixed radius in (0,1].
-/

noncomputable section

open CuspField DiskLog PrincipalPart
open scoped LaurentSeries PowerSeries TensorProduct

namespace InverseSplit

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
  (D : Model p K) (r : Relation p D.x D.y) {ρ : ℝ}

include r

/-- A fixed finite family of rational tests, normalized at p. -/
theorem uniform (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ (N : ℕ) (η : Fin N → orthogonal D.tests ℚ),
      (∀ j i, ‖((η j).val i : ℂ_[p])‖ ≤ 1) ∧
      ∀ (E : ℂ_[p]⸨X⸩) (ε δ : ℝ), Bound ρ E ε →
        (∀ j, ‖test (differential (shift p (η j).val)) E‖ ≤ δ) →
        ∃ (h : ℂ_[p] ⊗[ℚ] D.o.affineRing) (R : ℂ_[p]⟦X⟧),
          Bound ρ (expanded D h) (C * ε) ∧ Bound ρ (R : ℂ_[p]⸨X⸩) (C * ε) ∧
          Bound ρ (E - expanded D h - (R : ℂ_[p]⸨X⸩)) (C * δ) := by
  have hF : HasPoles (Set.range (atCusp D)) (p ^ 2 - 1) := by
    rw [range_atCusp]
    exact D.hasPoles r
  have hb (x : D.o.affineRing) : Bounded (atCusp D x) :=
    D.tests_bounded r (D.mem_tests.mpr ⟨x, x.property, rfl⟩)
  have h := finite_tests (atCusp D) p hF hb hρ h₁
  rw [range_atCusp] at h
  exact h

/-- Radius 1/2, stated with the full normalized rational test space.
The order of the quantifiers makes C independent of all three inputs. -/
theorem half :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : ℂ_[p]⸨X⸩) (ε δ : ℝ), Bound (1 / 2) E ε →
      (∀ η : orthogonal D.tests ℚ, (∀ i, ‖(η.val i : ℂ_[p])‖ ≤ 1) →
        ‖test (differential (shift p η.val)) E‖ ≤ δ) →
      ∃ (h : ℂ_[p] ⊗[ℚ] D.o.affineRing) (R : ℂ_[p]⟦X⟧),
        Bound (1 / 2) (expanded D h) (C * ε) ∧
        Bound (1 / 2) (R : ℂ_[p]⸨X⸩) (C * ε) ∧
        Bound (1 / 2) (E - expanded D h - (R : ℂ_[p]⸨X⸩)) (C * δ) := by
  obtain ⟨C, hC, N, η, hi, hs⟩ := uniform D r (ρ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨C, hC, fun E ε δ hE ht => hs E ε δ hE fun j => ht (η j) (hi j)⟩

end InverseSplit

end
end InverseSplit

section InverseExactSystem

/-!
The finite normalized differentials in the local splitting theorem
satisfy all four hypotheses of the contraction system.
-/

noncomputable section

open CuspField DiskLog InverseContract InverseSplit PrincipalPart
open scoped LaurentSeries PowerSeries

namespace InverseExact

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime]
  (D : Model p K) (r : Relation p D.x D.y)

theorem test_affine (η : orthogonal D.tests ℚ) {F : ℂ_[p]⸨X⸩}
    (hF : F ∈ (expanded D).range) :
    test (differential (shift p η.val)) F = 0 := by
  obtain ⟨b, rfl⟩ := hF
  have hη : η.val ∈ orthogonal (Set.range (atCusp D)) ℚ := by
    rw [range_atCusp]
    exact η.property
  exact moment_extension (atCusp D) hη b

include r

theorem system_at {ρ : ℝ} (hρ : 0 < ρ) (h₁ : ρ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ (N : ℕ) (η : Fin N → orthogonal D.tests ℚ),
      (∀ j i, ‖((η j).val i : ℂ_[p])‖ ≤ 1) ∧
      ContractionData ρ C (expanded D).range (fun j => differential (shift p (η j).val)) := by
  obtain ⟨C, hC, N, η, hi, hs⟩ := InverseSplit.uniform D r hρ h₁
  refine ⟨C, hC, N, η, hi, ?_, ?_, ?_, ?_⟩
  · intro j
    refine Bound.differential hρ h₁ ?_
    intro i
    cases i with
    | zero => simp [shift]
    | succ i => exact hi j i
  · exact fun j _ hF => test_affine D (η j) hF
  · exact fun j R => test_regular (a := shift p (η j).val) rfl R
  · intro E ε δ hE _ ht
    obtain ⟨b, R, hb, hR, he⟩ := hs E ε δ hE ht
    exact ⟨expanded D b, (expanded D).mem_range_self b, R, hb, hR, he⟩

/-- Fix C and the test family before choosing the parameter product. -/
theorem sys :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ (N : ℕ) (η : Fin N → orthogonal D.tests ℚ),
      (∀ j i, ‖((η j).val i : ℂ_[p])‖ ≤ 1) ∧
      ContractionData (1 / 2) C (expanded D).range (fun j => differential (shift p (η j).val)) :=
  system_at D r (by norm_num) (by norm_num)

end InverseExact

end
end InverseExactSystem

section InverseExact

/-!
Exact local inversion when Q = 1. The same regular factor works at every
precision. The finite pole bound recovers an actual element of the
uncompleted scalar extension.
-/

noncomputable section

open CuspField CuspMove DiskLog InverseContract InverseSplit PrincipalPart
open scoped LaurentSeries PowerSeries TensorProduct

namespace InverseExact

variable {p : ℕ} [Fact p.Prime] {P : ℂ_[p]⸨X⸩} {d : ℕ}

theorem pole_regular (hp : PoleLE P d) (R : ℂ_[p]⟦X⟧) :
    PoleLE (P * (R : ℂ_[p]⸨X⸩)) d := by
  apply poleLE_iff.mpr
  exact LaurentSeries.le_orderTop_mul (poleLE_iff.mp hp)
    (LaurentSeries.zero_le_orderTop_coe R) (by omega)

variable {K : Type} [Field K] [Algebra ℚ K] (D : Model p K) (r : Relation p D.x D.y)
  {ι : Type*} {T : ι → ℂ_[p]⸨X⸩} {C δ : ℝ}

include r

/-- Accept the tests of any contraction system on the specified image.
The tensor is in the degree-d filtration and the regular series is a unit. -/
theorem fixed_regular (sys : ContractionData (1 / 2) C (expanded D).range T)
    (hd : p ^ 2 ≤ d) (hp : PoleLE P d) (hlog : SameLogs (1 / 2) T P 1)
    (hP : Bound (1 / 2) (P - 1) δ) (hs : δ ≤ radius C) :
    ∃ (R : ℂ_[p]⟦X⟧) (b : ℂ_[p] ⊗[ℚ] D.o.affineRing),
      Bound (1 / 2) ((R : ℂ_[p]⸨X⸩) - 1) (1 / 2) ∧ IsUnit R ∧
      b ∈ (D.affineSections d).baseChange ℂ_[p] ∧ expanded D b = P * (R : ℂ_[p]⸨X⸩) := by
  have hQ : Bound (1 / 2) ((1 : ℂ_[p]⸨X⸩) - 1) δ := by
    rw [sub_self]
    exact bound_zero hP.pos hP.nonneg
  obtain ⟨R, hR, ha⟩ := sys.fixed_regular hlog hP hQ hs
  have hr : PoleLE (P * (R : ℂ_[p]⸨X⸩)) d := pole_regular hp R
  have hm : P * (R : ℂ_[p]⸨X⸩) ∈ (expanded D).range := by
    apply mem_of_approx D r hd hr
    intro n
    obtain ⟨F, hf, _, he⟩ := ha n
    rw [one_mul] at he
    exact ⟨F, hf, he⟩
  obtain ⟨b, hb⟩ := (expanded D).mem_range.mp hm
  change expanded D b = P * (R : ℂ_[p]⸨X⸩) at hb
  have hu : IsUnit R := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply isUnit_iff_ne_zero.mpr
    intro h
    have ht := hR.constant
    rw [HahnSeries.coeff_sub, show (R : ℂ_[p]⸨X⸩).coeff 0 = 0 from
      (LaurentSeries.coeff_coe_powerSeries R 0).trans
        ((PowerSeries.coeff_zero_eq_constantCoeff_apply R).trans h)] at ht
    norm_num [HahnSeries.coeff_one] at ht
  refine ⟨R, b, hR, hu, ?_, hb⟩
  apply (D.chart r).mem_base.mpr
  change PoleLE (expanded D b) d
  rwa [hb]

end InverseExact

end
end InverseExact
