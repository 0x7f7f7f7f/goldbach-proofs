import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskLogarithms
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SectionSpaces

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.InverseSplitting in the Goldbach archive (Apache-2.0).

section InverseSplitHigh

/-!
High-order elimination in the weighted Laurent norm. The cutoff c counts
the surviving negative slots -1,...,-c. All terms of order -(i+1) with
i ≥ c are removed, with no loss on either summand.
-/

noncomputable section

open DiskLog PrincipalPart
open scoped LaurentSeries

namespace InverseSplit

variable {L : Type*} [NormedField L] [IsUltrametricDist L]
  {ρ ε : ℝ} {E F : L⸨X⸩}

theorem bound_zero (hρ : 0 < ρ) (hε : 0 ≤ ε) : Bound ρ (0 : L⸨X⸩) ε :=
  ⟨hρ, fun j => by rw [HahnSeries.coeff_zero, norm_zero, zero_mul]; exact hε⟩

theorem bound_add (hE : Bound ρ E ε) (hF : Bound ρ F ε) : Bound ρ (E + F) ε :=
  (hE.add hF).mono (max_le le_rfl le_rfl)

theorem bound_sub (hE : Bound ρ E ε) (hF : Bound ρ F ε) : Bound ρ (E - F) ε := by
  rw [sub_eq_add_neg]
  refine bound_add hE ⟨hF.pos, fun j => ?_⟩
  rw [HahnSeries.coeff_neg, norm_neg]
  exact hF.le j

theorem negative_le (hE : Bound ρ E ε) (hρ : ρ ≤ 1) (j : ℤ) (hj : j ≤ 0) :
    ‖E.coeff j‖ ≤ ε :=
  (le_mul_of_one_le_right (norm_nonneg _) (one_le_zpow_of_nonpos₀ hE.pos hρ hj)).trans (hE.le j)

/-- Any coefficientwise integral series with this pole bound satisfies
the sharp weighted bound at every radius in (0,1]. -/
theorem bound_of_coeff {n : ℕ} (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (hn : PoleLE F n)
    {M : ℝ} (hM : 0 ≤ M) (hc : ∀ j, ‖F.coeff j‖ ≤ M) :
    Bound ρ F (M * ρ ^ (-(n : ℤ))) := by
  refine ⟨hρ, fun j => ?_⟩
  rcases lt_or_ge j (-(n : ℤ)) with hj | hj
  · rw [hn _ hj, norm_zero, zero_mul]
    exact mul_nonneg hM (zpow_pos hρ _).le
  exact mul_le_mul (hc j) (zpow_le_zpow_right_of_le_one₀ hρ h₁ hj) (zpow_pos hρ _).le hM

variable {B : Type*} [AddCommGroup B] [Module L B] (e : B →ₗ[L] L⸨X⸩)
  {c n : ℕ}

/-- Input for the high part. It requires neither a bound on all of B
nor a multiplicative structure on B. -/
def HighSections (c : ℕ) : Prop :=
  ∀ i : ℕ, c ≤ i → ∃ b : B, PoleLE (e b) (i + 1) ∧
    (e b).coeff (-((i + 1 : ℕ) : ℤ)) = 1 ∧ ∀ j : ℤ, ‖(e b).coeff j‖ ≤ 1

theorem lower_one (h : HighSections e c) (hc : c ≤ n)
    (h₁ : ρ ≤ 1) (hE : Bound ρ E ε) (hn : PoleLE E (n + 1)) :
    ∃ b : B, Bound ρ (e b) ε ∧ PoleLE (e b) (n + 1) ∧
      Bound ρ (E - e b) ε ∧ PoleLE (E - e b) n := by
  obtain ⟨a, ha, lead, hint⟩ := h n hc
  let z : ℤ := -((n + 1 : ℕ) : ℤ)
  let b := E.coeff z • a
  have hb : Bound ρ (e b) ε := by
    have hbound := bound_of_coeff hE.pos h₁ ha zero_le_one hint
    rw [one_mul] at hbound
    rw [show e b = E.coeff z • e a from map_smul e _ _]
    exact (hbound.smul _).mono (hE.le z)
  have hp : PoleLE (e b) (n + 1) := by
    intro j hj
    rw [show e b = E.coeff z • e a from map_smul e _ _, HahnSeries.coeff_smul, ha j hj,
      smul_zero]
  refine ⟨b, hb, hp, bound_sub hE hb, fun j hj => ?_⟩
  rw [HahnSeries.coeff_sub]
  by_cases he : j = z
  · have hlead : (e a).coeff z = 1 := lead
    rw [he, show e b = E.coeff z • e a from map_smul e _ _, HahnSeries.coeff_smul, hlead,
      smul_eq_mul, mul_one, sub_self]
  have hlt : j < -((n + 1 : ℕ) : ℤ) := by unfold z at he; omega
  rw [hn j hlt, hp j hlt, sub_self]

/-- With a supplied pole bound n the correcting section also has pole
order at most n. This form is suitable for truncation at any later c. -/
theorem high_of_pole (h : HighSections e c) (h₁ : ρ ≤ 1) (hE : Bound ρ E ε)
    (hn : PoleLE E n) :
    ∃ b : B, Bound ρ (e b) ε ∧ PoleLE (e b) n ∧
      Bound ρ (E - e b) ε ∧ PoleLE (E - e b) c := by
  induction n using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hnc : n ≤ c
    · refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact ⟨bound_zero hE.pos hE.nonneg, fun _ _ => HahnSeries.coeff_zero, hE,
        fun j hj => hn j (by omega)⟩
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨a, ha, hpa, hF, hm⟩ := lower_one e h (by omega) h₁ hE hn
      obtain ⟨b, hb, hpb, hr, hp⟩ := ih m (Nat.lt_succ_self m) hF hm
      refine ⟨a + b, ?_⟩
      rw [map_add, ← sub_sub]
      refine ⟨bound_add ha hb, ?_, hr, hp⟩
      intro j hj
      rw [HahnSeries.coeff_add, hpa j hj, hpb j (by omega), add_zero]

theorem high (h : HighSections e c) (h₁ : ρ ≤ 1) (hE : Bound ρ E ε) :
    ∃ b : B, Bound ρ (e b) ε ∧ Bound ρ (E - e b) ε ∧ PoleLE (E - e b) c := by
  have hn : PoleLE E (-E.order).toNat :=
    fun j hj => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  obtain ⟨b, hb, _, hr, hp⟩ := high_of_pole e h h₁ hE hn
  exact ⟨b, hb, hr, hp⟩

end InverseSplit

end
end InverseSplitHigh

section InverseSplitSections

/-!
The integral monic sections of the one-cusp ring give the input for
high-order elimination after scalar extension.
-/

noncomputable section

open CuspField DiskLog PrincipalPart CuspMove
open scoped LaurentSeries TensorProduct

namespace InverseSplit

variable {A L : Type} [CommRing A] [Algebra ℚ A]
  [NormedField L] [CharZero L] [IsUltrametricDist L]

theorem norm_integral {x : ℚ} (hx : x ∈ (⊥ : Subring ℚ)) :
    ‖(x : L)‖ ≤ 1 := by
  obtain ⟨n, hn⟩ := Subring.mem_bot.mp hx
  rw [← hn, Rat.cast_intCast]
  exact IsUltrametricDist.norm_intCast_le_one L n

/-- Use the coefficientwise scalar action on Laurent series. -/
def linearExtension (e : A →ₐ[ℚ] ℚ⸨X⸩) (L : Type) [Field L] [CharZero L] :
    L ⊗[ℚ] A →ₗ[L] L⸨X⸩ where
  toFun := extension e L
  map_add' := map_add _
  map_smul' := LaurentSeries.algHom_smul (extension e L)

theorem linearExtension_apply (e : A →ₐ[ℚ] ℚ⸨X⸩) (z : L ⊗[ℚ] A) :
    linearExtension e L z = extension e L z := rfl

theorem extended_sections (e : A →ₐ[ℚ] ℚ⸨X⸩) {c : ℕ}
    (h : HasPoles (Set.range e) c) :
    HighSections (linearExtension e L) c := by
  intro i hi
  obtain ⟨f, ⟨x, rfl⟩, hf⟩ := h i hi
  refine ⟨(1 : L) ⊗ₜ[ℚ] x, ?_⟩
  simp only [linearExtension_apply, extension_tmul, one_smul]
  refine ⟨fun j hj => ?_, ?_, fun j => ?_⟩
  · rw [LaurentSeries.coeff_mapRingHom, hf.lower _ hj, map_zero]
  · rw [LaurentSeries.coeff_mapRingHom, hf.leading, map_one]
  · rw [LaurentSeries.coeff_mapRingHom]
    exact norm_integral (hf.integral j)

variable {K : Type} [Field K] [Algebra ℚ K] {p : ℕ} [Fact p.Prime] (D : Model p K)

abbrev atCusp : D.o.affineRing →ₐ[ℚ] ℚ⸨X⸩ := D.e.comp D.o.affineRing.val

abbrev expanded : ℂ_[p] ⊗[ℚ] D.o.affineRing →ₐ[ℂ_[p]] ℂ_[p]⸨X⸩ :=
  extension (atCusp D) ℂ_[p]

theorem range_atCusp : Set.range (atCusp D) = D.tests := by
  ext f
  rw [D.mem_tests]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, x.property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

variable (r : Relation p D.x D.y) {m n : ℕ} {ρ ε : ℝ} {E : ℂ_[p]⸨X⸩}

include r

theorem high_sections (hm : p ^ 2 ≤ m + 1) :
    HighSections (linearExtension (atCusp D) ℂ_[p]) m := by
  apply extended_sections
  rw [range_atCusp]
  exact fun i hi => D.hasPoles r i (by omega)

/-- Retain at most m negative slots, starting with the allowed minimum
m = p² - 1. The correcting section has pole order at most n. -/
theorem truncate_of_pole (hm : p ^ 2 ≤ m + 1) (hρ : ρ ≤ 1) (hE : Bound ρ E ε)
    (hn : PoleLE E n) :
    ∃ h : ℂ_[p] ⊗[ℚ] D.o.affineRing,
      Bound ρ (expanded D h) ε ∧ PoleLE (expanded D h) n ∧
      Bound ρ (E - expanded D h) ε ∧ PoleLE (E - expanded D h) m :=
  high_of_pole _ (high_sections D r hm) hρ hE hn

theorem truncate (hm : p ^ 2 ≤ m + 1) (hρ : ρ ≤ 1) (hE : Bound ρ E ε) :
    ∃ h : ℂ_[p] ⊗[ℚ] D.o.affineRing, Bound ρ (expanded D h) ε ∧
      Bound ρ (E - expanded D h) ε ∧ PoleLE (E - expanded D h) m :=
  high _ (high_sections D r hm) hρ hE

end InverseSplit

end
end InverseSplitSections

section InverseSplitTest

/-!
Slot i means the coefficient at -(i+1). DiskLog.test takes the constant
term, so the test series has a zero at n = 0 and a i at n = i+1.
-/

noncomputable section

open DiskLog PrincipalPart
open scoped LaurentSeries PowerSeries

namespace InverseSplit

def slot {L : Type*} [Field L] (E : L⸨X⸩) (i : ℕ) : L :=
  E.coeff (-((i + 1 : ℕ) : ℤ))

variable (p : ℕ) [Fact p.Prime]

def shift (a : ℕ → ℚ) : ℕ → ℂ_[p]
  | 0 => 0
  | i + 1 => a i

theorem shift_eq (a : ℕ → ℚ) :
    differential (shift p a) = (logSeries (fun i => (a i : ℂ_[p])) : ℂ_[p]⸨X⸩) := by
  have h : PowerSeries.mk (shift p a) = logSeries (fun i => (a i : ℂ_[p])) := by
    ext i
    cases i with
    | zero => simp only [PowerSeries.coeff_mk, logSeries_coeff_zero, shift]
    | succ i => simp only [PowerSeries.coeff_mk, logSeries_coeff_succ, shift]
  rw [differential, h]

def moment (a : ℕ → ℚ) : ℂ_[p]⸨X⸩ →ₗ[ℂ_[p]] ℂ_[p] :=
  test (differential (shift p a))

theorem moment_apply (a : ℕ → ℚ) (E : ℂ_[p]⸨X⸩) :
    moment p a E = (E * differential (fun i => (a i : ℂ_[p]))).coeff (-1) := by
  rw [moment, test_apply, shift_eq, logSeries, differential, PowerSeries.coe_mul, PowerSeries.coe_X,
    ← mul_assoc, HahnSeries.coeff_mul_single, zero_sub, mul_one]

theorem moment_rational (a : ℕ → ℚ) (f : ℚ⸨X⸩) :
    moment p a (f.map (Rat.castHom ℂ_[p])) = ((pair (K := ℚ) f a : ℚ) : ℂ_[p]) := by
  rw [moment_apply, ← pair_eq_residue]
  simp only [pair, Finsupp.sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_id]

variable {p} {E : ℂ_[p]⸨X⸩} {c : ℕ}

theorem moment_sum (a : ℕ → ℚ) (h : PoleLE E c) :
    moment p a E = ∑ i ∈ Finset.range c, slot E i * (a i : ℂ_[p]) := by
  rw [moment_apply, HahnSeries.coeff_mul]
  symm
  let d := differential (fun i => (a i : ℂ_[p]))
  refine Finset.sum_bij_ne_zero (fun i _ _ => (-((i + 1 : ℕ) : ℤ), (i : ℤ))) ?_ ?_ ?_ ?_
  · intro i _ hi
    apply Finset.mem_antidiagonal.mpr
    change slot E i ≠ 0 ∧ d.coeff (i : ℤ) ≠ 0 ∧ -((i + 1 : ℕ) : ℤ) + i = -1
    refine ⟨left_ne_zero_of_mul hi, ?_, by omega⟩
    unfold d
    rw [differential_coeff]
    exact right_ne_zero_of_mul hi
  · intro i _ _ j _ _ he
    have hv : (i : ℤ) = j := congrArg Prod.snd he
    exact_mod_cast hv
  · rintro ⟨u, v⟩ huv hne
    have hsum : u + v = -1 := (Finset.mem_antidiagonal.mp huv).2.2
    change E.coeff u * d.coeff v ≠ 0 at hne
    have hv : 0 ≤ v := by
      by_contra! hneg
      exact right_ne_zero_of_mul hne (differential_regular _ v (by omega))
    lift v to ℕ using hv
    have hu : u = -((v + 1 : ℕ) : ℤ) := by omega
    have hv' : v < c := by
      by_contra! hge
      exact left_ne_zero_of_mul hne (h u (by omega))
    subst u
    refine ⟨v, Finset.mem_range.mpr hv', ?_, rfl⟩
    unfold d at hne
    rw [differential_coeff] at hne
    exact hne
  · intro i _ _
    change slot E i * (a i : ℂ_[p]) = slot E i * d.coeff (i : ℤ)
    unfold d
    rw [differential_coeff]

theorem moment_smul (a : ℕ → ℚ) (t : ℚ) (E : ℂ_[p]⸨X⸩) :
    moment p (t • a) E = (t : ℂ_[p]) * moment p a E := by
  have h : PoleLE E (-E.order).toNat := fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  rw [moment_sum _ h, moment_sum _ h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_left_comm]

end InverseSplit

end
end InverseSplitTest

section InverseSplitLift

/-!
Base change of the low columns. The exact error at each negative slot
is the corresponding complementary row tested against the input.
-/

noncomputable section

open CuspMove DiskLog PrincipalPart
open scoped LaurentSeries TensorProduct

namespace InverseSplit

variable {A : Type} [CommRing A] [Algebra ℚ A] {p : ℕ} [Fact p.Prime]
  (e : A →ₐ[ℚ] ℚ⸨X⸩) {c n : ℕ} {E : ℂ_[p]⸨X⸩}

theorem moment_extension {a : ℕ → ℚ} (ha : a ∈ orthogonal (Set.range e) ℚ)
    (b : ℂ_[p] ⊗[ℚ] A) :
    moment p a (extension e ℂ_[p] b) = 0 := by
  induction b using TensorProduct.inductionOn with
  | tmul t x =>
    rw [extension_tmul, map_smul]
    have hz : moment p a (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[p]) (e x)) = 0 := by
      change moment p a ((e x).map (Rat.castHom ℂ_[p])) = 0
      rw [moment_rational, mem_orthogonal.mp ha (e x) ⟨x, rfl⟩, Rat.cast_zero]
    rw [hz, smul_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

def liftLow (c : ℕ) (x : ℕ → A) (E : ℂ_[p]⸨X⸩) : ℂ_[p] ⊗[ℚ] A :=
  ∑ i ∈ Finset.range c, slot E i ⊗ₜ[ℚ] x i

theorem liftLow_apply (c : ℕ) (x : ℕ → A) (E : ℂ_[p]⸨X⸩) :
    extension e ℂ_[p] (liftLow c x E) =
      ∑ i ∈ Finset.range c, slot E i • LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[p]) (e (x i)) := by
  simp only [liftLow, map_sum, extension_tmul]

theorem coeff_liftLow (c : ℕ) (x : ℕ → A) (E : ℂ_[p]⸨X⸩) (k : ℤ) :
    (extension e ℂ_[p] (liftLow c x E)).coeff k =
      ∑ i ∈ Finset.range c, slot E i * ((e (x i)).coeff k : ℂ_[p]) := by
  rw [liftLow_apply, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul, LaurentSeries.coeff_mapRingHom] <;> rfl

theorem liftLow_pole {x : ℕ → A} (hx : ∀ i < c, PoleLE (e (x i)) n) :
    PoleLE (extension e ℂ_[p] (liftLow c x E)) n := by
  intro k hk
  rw [coeff_liftLow]
  exact Finset.sum_eq_zero fun i hi => by
    rw [hx i (Finset.mem_range.mp hi) k hk, Rat.cast_zero, mul_zero]

theorem slot_indicator (hE : PoleLE E c) (j : ℕ) :
    (∑ i ∈ Finset.range c, slot E i * (if i = j then (1 : ℂ_[p]) else 0)) = slot E j := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with hj
  · rfl
  · exact (hE _ (by omega)).symm

theorem slot_error (x : ℕ → A) (row : ℕ → orthogonal (Set.range e) ℚ)
    (hr : ∀ i j : ℕ, (row j).val i = (if i = j then 1 else 0) - pp (e (x i)) j)
    (hE : PoleLE E c) (j : ℕ) :
    slot (E - extension e ℂ_[p] (liftLow c x E)) j = moment p (row j).val E := by
  rw [moment_sum _ hE]
  have hj (i : ℕ) : ((row j).val i : ℂ_[p]) =
      (if i = j then (1 : ℂ_[p]) else 0) - (pp (e (x i)) j : ℂ_[p]) := by
    rw [hr, Rat.cast_sub]
    split_ifs <;> simp
  simp only [hj, mul_sub, Finset.sum_sub_distrib, slot_indicator hE]
  change (E - extension e ℂ_[p] (liftLow c x E)).coeff (-((j + 1 : ℕ) : ℤ)) = _
  rw [HahnSeries.coeff_sub, coeff_liftLow] <;> rfl

theorem bound_liftLow {ρ C ε : ℝ} (x : ℕ → A) (hρ : ρ ≤ 1) (hC : 0 ≤ C)
    (hx : ∀ i < c, Bound ρ (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[p]) (e (x i))) C)
    (hE : Bound ρ E ε) :
    Bound ρ (extension e ℂ_[p] (liftLow c x E)) (C * ε) := by
  rw [liftLow_apply]
  refine Bound.sum hE.pos (mul_nonneg hC hE.nonneg) fun i hi => ?_
  apply ((hx i (Finset.mem_range.mp hi)).smul (slot E i)).mono
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (negative_le hE hρ _ (by omega)) hC

end InverseSplit

end
end InverseSplitLift

section InverseSplitBounds

/-!
Uniform weighted estimates for a finite list of rational columns and
for the normalized tests. Clearing each test denominator gives integral
coefficients at all indices, with no dependence on the Laurent input.
-/

noncomputable section

open CuspField DiskLog PrincipalPart
open scoped LaurentSeries PowerSeries

namespace InverseSplit

theorem finite_majorant (n : ℕ) (f : ℕ → ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ i < n, f i ≤ C := by
  obtain ⟨b, hb⟩ := ((Finset.range n).finite_toSet.image f).bddAbove
  exact ⟨max 1 b, le_max_left _ _, fun i hi =>
    (hb ⟨i, Finset.mem_range.mpr hi, rfl⟩).trans (le_max_right _ _)⟩

variable {ρ ε δ : ℝ} {n : ℕ} (p : ℕ) [Fact p.Prime]

theorem bounded_column (hρ : 0 < ρ) (h₁ : ρ ≤ 1) {f : ℚ⸨X⸩} (hf : Bounded f) :
    ∃ C : ℝ, Bound ρ (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[p]) f) C := by
  obtain ⟨d, hd, hint⟩ := hf
  let g := LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[p]) f
  have hd' : 0 < ‖(d : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hd.ne')
  have hb (k : ℤ) : ‖g.coeff k‖ ≤ ‖(d : ℂ_[p])‖⁻¹ * 1 := by
    have h := norm_integral (L := ℂ_[p]) (hint k)
    rw [Rat.cast_mul, Rat.cast_natCast, norm_mul] at h
    exact (le_inv_mul_iff₀ hd').mpr h
  have hg : PoleLE g (-g.order).toNat :=
    fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  exact ⟨_, bound_of_coeff hρ h₁ hg (mul_nonneg (inv_nonneg.mpr hd'.le) zero_le_one) hb⟩

theorem bound_columns (hρ : 0 < ρ) (h₁ : ρ ≤ 1) (f : ℕ → ℚ⸨X⸩)
    (hf : ∀ i, Bounded (f i)) (c : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i < c,
      Bound ρ (LaurentSeries.mapRingHom (algebraMap ℚ ℂ_[p]) (f i)) C := by
  choose m hm using fun i => bounded_column p hρ h₁ (hf i)
  obtain ⟨C, hC, hc⟩ := finite_majorant c m
  exact ⟨C, hC, fun i hi => (hm i).mono (hc i hi)⟩

/-- A finite set of normalized rational tests suffices. An extra slot
ensures that the test bound implies δ ≥ 0 even for an empty initial segment. -/
theorem normalized_rows {F : Set ℚ⸨X⸩} {c : ℕ} (hF : HasPoles F c)
    (hρ : 0 < ρ) (row : ℕ → orthogonal F ℚ) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ a : ℕ → ℕ → ℚ,
      (∀ j, a j ∈ orthogonal F ℚ ∧ ∀ i, ‖(a j i : ℂ_[p])‖ ≤ 1) ∧
      ∀ (E : ℂ_[p]⸨X⸩) (δ : ℝ), (∀ j < n + 1, ‖moment p (a j) E‖ ≤ δ) →
        0 ≤ δ ∧ ∀ j < n, ‖moment p (row j).val E‖ * ρ ^ (-((j + 1 : ℕ) : ℤ)) ≤ C * δ := by
  let d (j : ℕ) := denominator (row j).val c
  let a (j : ℕ) := (d j : ℚ) • (row j).val
  have ha (j : ℕ) : a j ∈ orthogonal F ℚ ∧ ∀ i, ‖(a j i : ℂ_[p])‖ ≤ 1 := by
    refine ⟨(orthogonal F ℚ).smul_mem _ (row j).property, fun i => ?_⟩
    exact norm_integral (L := ℂ_[p]) (hF.clear_denominator (row j).property i)
  let w (j : ℕ) := ρ ^ (-((j + 1 : ℕ) : ℤ))
  obtain ⟨C, hC, hc⟩ := finite_majorant n (fun j => ‖(d j : ℂ_[p])‖⁻¹ * w j)
  refine ⟨C, hC, a, ha, fun E δ h => ?_⟩
  have hδ := (norm_nonneg _).trans (h 0 (Nat.succ_pos n))
  refine ⟨hδ, fun j hj => ?_⟩
  have ht := h j (Nat.lt_succ_of_lt hj)
  unfold a at ht
  rw [moment_smul, Rat.cast_natCast, norm_mul] at ht
  have hd : 0 < ‖(d j : ℂ_[p])‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (denominator_ne_zero _ _))
  calc
    _ ≤ (‖(d j : ℂ_[p])‖⁻¹ * δ) * w j :=
      mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hd).mpr ht) (zpow_pos hρ _).le
    _ = (‖(d j : ℂ_[p])‖⁻¹ * w j) * δ := mul_right_comm _ _ _
    _ ≤ C * δ := mul_le_mul_of_nonneg_right (hc j hj) hδ

variable {L : Type*} [NormedField L] {E : L⸨X⸩}

def regular (E : L⸨X⸩) : L⟦X⟧ := PowerSeries.mk fun i => E.coeff (i : ℤ)

theorem bound_regular (hE : Bound ρ E ε) : Bound ρ (regular E : L⸨X⸩) ε := by
  apply Bound.of_powerSeries hE.pos
  intro i
  rw [regular, PowerSeries.coeff_mk, ← zpow_natCast]
  exact hE.le i

theorem bound_remainder (hρ : 0 < ρ) (hδ : 0 ≤ δ) (hE : PoleLE E n)
    (h : ∀ j < n, ‖slot E j‖ * ρ ^ (-((j + 1 : ℕ) : ℤ)) ≤ δ) :
    Bound ρ (E - (regular E : L⸨X⸩)) δ := by
  refine ⟨hρ, fun k => ?_⟩
  rw [HahnSeries.coeff_sub]
  rcases lt_or_ge k 0 with hk | hk
  · rw [PowerSeries.coeff_coe, if_pos hk, sub_zero]
    rcases lt_or_ge k (-(n : ℤ)) with hn | hn
    · rw [hE _ hn, norm_zero, zero_mul]
      exact hδ
    let j := (-k - 1).toNat
    have he : k = -((j + 1 : ℕ) : ℤ) := by unfold j; omega
    rw [he]
    exact h j (by unfold j; omega)
  · lift k to ℕ using hk
    rw [LaurentSeries.coeff_coe_powerSeries, regular, PowerSeries.coeff_mk, sub_self, norm_zero,
      zero_mul]
    exact hδ

end InverseSplit

end
end InverseSplitBounds
