import Conjectures.Bsd.PortErStripZeroFree.L065
import Conjectures.Bsd.PortErStripZeroFree.L082
import Conjectures.Bsd.PortErStripZeroFree.L086
import Conjectures.Bsd.PortErStripZeroFree.L096

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/PolynomialValues/Sections.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L]

namespace Values
variable {y : L.SubspaceFlag} {a b : ℝ}

def surplus (y : L.SubspaceFlag) (a : ℝ) : ℝ := ∫ x, max (x - a) 0 ∂y.law

theorem antitone_rk (y : L.SubspaceFlag) : Antitone fun t => rk (y t) := fun _ _ l => rk_mono (y.antitone l)
theorem surplus_nonneg (y : L.SubspaceFlag) (a) : 0 ≤ surplus y a := integral_nonneg fun _ => le_max_right ..

theorem integral_rk (y : L.SubspaceFlag) (a b) : ∫ t in a..b, rk (y t) = surplus y a - surplus y b := by
  rw [surplus, surplus, ← (y.integral_above a).2, ← (y.integral_above b).2]
  exact (intervalIntegral.integral_Ioi_sub_Ioi' (y.integral_above a).1 (y.integral_above b).1).symm

theorem le_surplus_sub (y : L.SubspaceFlag) (l : a ≤ b) : (b - a) * rk (y b) ≤ surplus y a - surplus y b := by
  simpa [integral_rk] using intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => rk (y b)) l (by simp) (antitone_rk y).intervalIntegrable
    fun _ m => antitone_rk y m.2

theorem surplus_sub_le (y : L.SubspaceFlag) (l : a ≤ b) : surplus y a - surplus y b ≤ (b - a) * rk (y a) := by
  simpa [integral_rk] using intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => rk (y a)) l (antitone_rk y).intervalIntegrable (by simp)
    fun _ m => antitone_rk y m.1

theorem surplus_anti (y : L.SubspaceFlag) (l : a ≤ b) : surplus y b ≤ surplus y a := by
  linarith [le_surplus_sub y l, mul_nonneg (sub_nonneg.2 l) (rk_nonneg (y b))]

theorem surplus_le_add (y : L.SubspaceFlag) (l : a ≤ b) : surplus y a ≤ surplus y b + (b - a) := by
  linarith [surplus_sub_le y l, mul_le_of_le_one_right (sub_nonneg.2 l) (rk_le_one (y a))]

theorem surplus_of_le (h : y.LawSupportedIn (Ici a)) : surplus y a = y.mean - a := by
  rw [surplus, integral_congr_ae (Eventually.mono h fun x m => max_eq_left (sub_nonneg.2 m) : ∀ᵐ x ∂y.law, max (x - a) 0 = x - a),
    integral_sub y.integrable (integrable_const _)]
  simp [mean]

theorem surplus_of_ge (h : y.LawSupportedIn (Iic a)) : surplus y a = 0 :=
  integral_eq_zero_of_ae (Eventually.mono h fun _ m => max_eq_right (sub_nonpos.2 m))

theorem exists_limit {T α : Type*} [SemilatticeSup T] [Nonempty T] [Lattice α] [OrderBot α] [RankLattice α] [CompleteSpace α] {X : T → α}
    (h : Antitone X) : ∃ Y, Tendsto X atTop (𝓝 Y) := by
  have c := (tendsto_atTop_ciInf (f := fun t => rk (X t)) (fun _ _ l => rk_mono (h l)) ⟨0, forall_mem_range.2 fun _ => rk_nonneg _⟩).cauchySeq
  rw [Metric.cauchySeq_iff'] at c
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε p => (c ε p).imp fun N k n l => ?_)
  rw [GaussianFoundations.dist_of_le (h l)]; linarith [(abs_lt.1 (k n l)).1]

theorem exists_stack {m : L.SubspaceFlag} {k : ℝ → L.Sub Unit} {B c H H' : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (sc : m.LawSupportedIn (Icc (-B) B)) (z : m.mean = 0)
    (i : ∀ s t, Indep (m s) (k t)) (hm : ∀ t, Bdl (m t) ∧ ht (m t) ≤ H') (mono : MonotoneOn k (Icc (-B) B))
    (hk : ∀ t ∈ Icc (-B) B, Bdl (k t) ∧ ht (k t) ≤ H ∧ rk (k t) = 1 - c * (B - t)) :
    ∃ X, (Bdl X ∧ ht X ≤ H + 2 * B * c * H') ∧ 1 - c * B ≤ rk X ∧ (∀ t ∈ Icc (-B) B, X ≤ m t ⊔ k t) ∧ ∀ A, (∀ t, On A (m t ⊔ k t)) → On A X := by
  let X (T : Finset (Icc (-B) B)) := T.inf fun t => m t ⊔ k t
  let P (X : L.Sub Unit) (t : ℝ) := Bdl X ∧ m t ≤ X ∧ X ≤ m t ⊔ k t ∧
    ht X ≤ (1 - rk (m t)) * H + c * (B - t) * ht (m t) + c * (B + t) * H' ∧ 1 - rk X ≤ c * ((B - t) * (1 - rk (m t)) + t + surplus m t)
  have next {X s t} (hs : s ∈ Icc (-B) B) (h : t ∈ Icc (-B) B) (l : s ≤ t) : P X s → P (X ⊓ (m t ⊔ k t)) t := by
    rintro ⟨b, l1, l2, u, r⟩
    obtain ⟨bk, hk, rk⟩ := hk t h
    have b' := Bdl.sup (hm t).1 bk
    have e : X ⊔ (m t ⊔ k t) = m s ⊔ k t := le_antisymm
      (sup_le (l2.trans (sup_le_sup_left (mono hs h l) _)) (sup_le_sup_right (m.antitone l) _)) (sup_le_sup l1 le_sup_right)
    have h1 := ht_sup_add_inf b b'
    have h2 := rk_sup_add_inf X (m t ⊔ k t)
    rw [e, (i s t).ht_sup (hm s).1 bk, (i t t).ht_sup (hm t).1 bk, rk] at h1
    rw [e, (i s t).rk_sup, (i t t).rk_sup, rk] at h2
    refine ⟨Bdl.inf b b', le_inf ((m.antitone l).trans l1) le_sup_left, inf_le_right, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hk (sub_nonneg.2 (antitone_rk m l)), mul_le_mul_of_nonneg_left (hm s).2 (mul_nonneg hc (sub_nonneg.2 l))]
    · linarith [mul_le_mul_of_nonneg_left (surplus_sub_le m l) hc]
  have all T (t : Icc (-B) B) (l : ∀ s ∈ T, s ≤ t) : P (X T ⊓ (m t ⊔ k t)) t := by
    induction T using Finset.induction_on_max generalizing t with
    | empty =>
      refine next ⟨le_rfl, by linarith⟩ t.2 t.2.1 ?_
      simp [P, X, (lawSupportedIn_Icc_iff.1 sc).1, surplus_of_le (sc.mono Icc_subset_Ici_self), z]
    | insert s T lt ih =>
      exact next s.2 t.2 (l s (by simp)) (by simpa only [X, Finset.inf_insert, inf_comm] using ih s fun _ m => (lt _ m).le)
  have last T : Bdl (X T ⊓ (m B ⊔ k B)) ∧ ht (X T ⊓ (m B ⊔ k B)) ≤ H + 2 * B * c * H' ∧ 1 - c * B ≤ rk (X T ⊓ (m B ⊔ k B)) := by
    have h : B ∈ Icc (-B) B := ⟨by linarith, le_rfl⟩
    obtain ⟨b, -, -, u, r⟩ := all T ⟨B, h⟩ fun s _ => s.2.2
    rw [surplus_of_ge (sc.mono Icc_subset_Iic_self)] at r
    exact ⟨b, by linarith [mul_nonneg (rk_nonneg (m B)) ((ht_nonneg (hk B h).1).trans (hk B h).2.1)], by linarith⟩
  obtain ⟨Y, t⟩ := exists_limit (X := fun T => X T ⊓ (m B ⊔ k B)) fun _ _ l => inf_le_inf_right _ (Finset.inf_mono l)
  refine ⟨Y, bdl_and_height_le_of_tendsto t tendsto_const_nhds (.of_forall fun T => ⟨(last T).1, (last T).2.1⟩),
    (isClosed_le continuous_const continuous_rk).mem_of_tendsto t (.of_forall fun T => (last T).2.2), fun s h => le_of_tendsto t ?_, fun A o => ?_⟩
  · filter_upwards [eventually_ge_atTop ({⟨s, h⟩} : Finset (Icc (-B) B))] with T l
    exact inf_le_of_left_le (Finset.inf_le (f := fun t : Icc (-B) B => m t ⊔ k t) (l (Finset.mem_singleton_self _)) :)
  · exact On.of_tendsto t (.of_forall fun T => (On A).inf ((On A).finsetInf fun _ _ => o _) (o B))

theorem exc_finsetInf_le_sum₃ {β : Type*} (s : Finset β) (X : β → L.Sub Unit) (Y : L.Sub Unit) : exc Y (s.inf X) ≤ ∑ i ∈ s, exc Y (X i) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons a s n ih => rw [Finset.inf_cons, Finset.sum_cons]; grw [excess_inf_le₂, ih]

end Values
open Values
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {ψ : Z → ℝ} {t b : ℝ}

theorem Curve.K_smul (C : Curve D Z) (o : IsOpenProfile ψ) (e : C.energy ψ ≠ ∞) (h : t ∈ Icc 0 b) (m : b * mass ψ < w) :
    Bdl (C.K w (t • ψ)) ∧ ht (C.K w (t • ψ)) ≤ b * comass ψ + b ^ 2 * (C.energy ψ).toReal / w ∧ rk (C.K w (t • ψ)) = 1 - mass ψ / w * t := by
  have ⟨p, q, r⟩ := And.intro (Rules.mass_nonneg o.profile) (And.intro (Rules.comass_nonneg o.profile) (h.1.trans h.2))
  have m' : mass (t • ψ) < w := by rw [Rules.mass_smul]; nlinarith [h.2]
  obtain rfl | a := h.1.eq_or_lt
  · rw [zero_smul, C.K_zero (by simpa using m')]; exact ⟨by simp, by rw [ht_top]; positivity, by simp⟩
  have e' : C.energy (t • ψ) ≠ ∞ := by rw [C.energy_const_smul o a]; finiteness
  refine ⟨(C.bdl_K (o.smul h.1) m').2 e', (C.ht_K_le (o.smul h.1) m' e').trans ?_, by rw [C.rk_K (o.smul h.1) m', Rules.mass_smul]; ring⟩
  rw [C.energy_const_smul o a, ENNReal.toReal_ofReal_mul _ _ (sq_nonneg t), Rules.comass_smul]
  have := h.2; gcongr

namespace Background
variable (S : Background C w)

theorem top_nonneg : 0 ≤ S.top := mul_nonneg S.bound_pos.le (Finset.sum_nonneg fun i _ => Rules.mass_nonneg (S.profiles.1 i).profile)
theorem two_top_lt : 2 * S.top < w := S.wide
include S in
theorem width_pos : (0 : ℝ) < w := by linarith [S.top_nonneg, S.two_top_lt]

theorem mass_lt (i) : 2 * S.bound * mass (S.ψ i) < w := by
  have := Finset.single_le_sum (fun i _ => Rules.mass_nonneg (S.profiles.1 i).profile) (Finset.mem_univ i)
  nlinarith [S.wide, S.bound_pos]

theorem mass_smul_lt (i) (h : t ≤ 2 * S.bound) : mass (t • S.ψ i) < w := by
  rw [Rules.mass_smul]; nlinarith [S.mass_lt i, Rules.mass_nonneg (S.profiles.1 i).profile]

theorem isSections : S.IsSections S.sections := by
  have p := S.width_pos
  choose X b r l o using fun i => exists_stack (k := fun t => C.K w ((S.bound - t) • S.ψ i)) S.bound_pos.le
    (div_nonneg (Rules.mass_nonneg (S.profiles.1 i).profile) p.le) (S.isMark i).1 (S.isMark i).2
    (fun s _ => (On.indep_compl (C.on_K ..) ((S.isMark i).3 s)).symm) (S.ht_mark i)
    (fun s hs t ht l => C.K_anti ((S.profiles.1 i).smul (sub_nonneg.2 ht.2)) ((S.profiles.1 i).smul (sub_nonneg.2 hs.2))
      (S.mass_smul_lt i (by linarith [hs.1])) (smul_le_smul_of_nonneg_right (by linarith) (S.profiles.1 i).1))
    fun t h => C.K_smul (S.profiles.1 i) (S.profiles.2 i) ⟨sub_nonneg.2 h.2, by linarith [h.1]⟩ (S.mass_lt i)
  refine Classical.epsilon_spec (p := S.IsSections) ⟨Finset.univ.inf X, Bdl.finsetInf fun i _ => (b i).1, ?_, ?_,
    fun i τ h => (Finset.inf_le (Finset.mem_univ i)).trans (l i τ h),
    fun h => (On _).finsetInf fun i _ => o i _ fun t => (On _).sup (On.inr (h i t)) (On.inl (C.on_K ..))⟩
  · have := (exc_finsetInf_le_sum₃ .univ X ⊤).trans (Finset.sum_le_sum (g := fun i => mass (S.ψ i) / w * S.bound) fun i _ => by
      simpa [exc, add_comm] using r i)
    rw [← Finset.sum_mul, ← Finset.sum_div, div_mul_eq_mul_div, le_div_iff₀ p] at this
    simp only [exc, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one] at this
    rw [top]; linarith
  · exact (ht_finsetInf_le fun i _ => (b i).1).trans (Finset.sum_le_sum fun i _ => (b i).2.trans_eq (by field_simp))

end Background
end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/Jets.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Sheaf
open Integers (placesOver)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {ι : Type} [Fintype ι]
  {α : ι → Z → ℝ} {φ ψ : Z → ℝ} {ξ ε η : ℝ} {X V : L.Sub Unit}

theorem Values.mass_constIndicatorProfile_preimage (h : ℝ) {s : Set ℝ} (m : MeasurableSet s) : mass (constIndicatorProfile h (Z.pos ⁻¹' s)) = volume.real s * h := by
  rw [mass, constIndicatorProfile, integral_indicator_const _ (Z.measurable_pos m), Measure.real, Z.volume_preimage_pos m]; rfl

namespace Curve

theorem K_add (C : Curve D Z) (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (d : ∀ z, 0 < φ z → ¬0 < ψ z) (m : mass φ + mass ψ < w) :
    C.K w (φ + ψ) = C.K w φ ⊓ C.K w ψ ∧ C.K w φ ⊔ C.K w ψ = ⊤ := by
  have k z : φ z = 0 ∨ ψ z = 0 := (o.1 z).eq_or_lt.imp Eq.symm fun h => le_antisymm (not_lt.1 (d z h)) (o'.1 z)
  have p z : 0 ≤ φ z ∧ 0 ≤ ψ z := ⟨o.1 z, o'.1 z⟩
  have e : φ + ψ = φ ⊔ ψ ∧ φ ⊓ ψ = 0 := by constructor <;> ext z <;> rcases k z with k | k <;> simp [k, p z]
  have n : (0 : ℝ) < w := by linarith [Rules.mass_nonneg o.profile, Rules.mass_nonneg o'.profile]
  rw [← Rules.mass_add o.profile o'.profile, e.1] at m
  rw [← C.K_inf o o' m, e.1, e.2]
  exact ⟨C.K_sup o o' m, C.K_zero (mod_cast n)⟩

namespace Profiles
variable (h : C.Profiles α)
include h
omit [Fintype ι]

theorem mass_nonneg (g) : 0 ≤ mass (α g) := Rules.mass_nonneg (h.1 g).profile
theorem isOpen_sum (s : Finset ι) : IsOpenProfile (∑ g ∈ s, α g) := Finset.sum_induction _ _ (fun _ _ => .add) .zero fun g _ => h.1 g

theorem mass_sum (s : Finset ι) : mass (∑ g ∈ s, α g) = ∑ g ∈ s, mass (α g) := by
  simpa [mass] using integral_finsetSum s fun g _ => (h.1 g).profile.2

theorem sum_apply {s : Finset ι} {z} (p : 0 < (∑ g ∈ s, α g) z) : ∃ g ∈ s, 0 < α g z ∧ (∑ g ∈ s, α g) z = α g z := by
  rw [Finset.sum_apply] at p ⊢
  obtain ⟨g, m, k⟩ := (Finset.sum_pos_iff_of_nonneg fun g _ => (h.1 g).1 z).1 p
  exact ⟨g, m, k, Finset.sum_eq_single_of_mem g m fun i _ n => le_antisymm (not_lt.1 fun q => n (h.3 q k)) ((h.1 i).1 z)⟩

theorem K_sum {s : Finset ι} (m : ∑ g ∈ s, mass (α g) < w) : C.K w (∑ g ∈ s, α g) = s.inf fun g => C.K w (α g) := by
  induction s using Finset.cons_induction with
  | empty => exact C.K_zero (by simpa using m)
  | cons g s n ih =>
    rw [Finset.sum_cons] at m ⊢
    rw [Finset.inf_cons, ← ih (by linarith [h.mass_nonneg g])]
    refine (C.K_add (h.1 g) (h.isOpen_sum s) (fun z p q => ?_) (by rwa [h.mass_sum])).1
    obtain ⟨i, m, k, -⟩ := h.sum_apply q
    exact n (h.3 p k ▸ m)

variable [Fintype ι]

theorem mass_le (g) : mass (α g) ≤ ∑ g, mass (α g) := Finset.single_le_sum (fun g _ => h.mass_nonneg g) (Finset.mem_univ g)

variable (m : ∑ g, mass (α g) < w)
include m

theorem bundle_kernel_jets (g) : Bdl (C.K w (α g)) := (C.bdl_K (h.1 g) ((h.mass_le g).trans_lt m)).2 (h.2 g)
theorem one_sub_rank_eq_mass_div (g) : 1 - rk (C.K w (α g)) = mass (α g) / w := by rw [C.rk_K (h.1 g) ((h.mass_le g).trans_lt m), sub_sub_cancel]

theorem sum_ht_le : ∑ g, ht (C.K w (α g)) ≤ ∑ g, comass (α g) + (∑ g, (C.energy (α g)).toReal) / w := by
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun g _ => C.ht_K_le (h.1 g) ((h.mass_le g).trans_lt m) (h.2 g)

end Profiles

namespace IsLocalizedTestProfile
variable (h : C.IsLocalizedTestProfile ξ ε α)
include h

theorem sum_le (z) : (∑ g, α g) z ≤ constIndicatorProfile ε (Z.pos ⁻¹' Icc ξ (ξ + ε)) z := by
  rcases le_or_gt ((∑ g, α g) z) 0 with l | l
  · exact l.trans (indicator_nonneg (fun z m => by linarith [m.1, m.2]) z)
  obtain ⟨g, -, p, e⟩ := h.sum_apply l
  rw [e, constIndicatorProfile, indicator_of_mem (by exact h.pos_mem p)]; exact h.thin g z

theorem error_pos : 0 < ε := by
  by_contra! n
  exact h.mass_pos.not_ge (Finset.sum_nonpos fun g _ => integral_nonpos fun z => (h.thin g z).trans n)

theorem mass_le_sq : ∑ g, mass (α g) ≤ ε ^ 2 := by
  have := Rules.mass_mono (h.isOpen_sum .univ).profile
    (ψ := constIndicatorProfile ε _) (.const (Z.measurable_pos measurableSet_Icc) (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + ε)).isBounded h.error_pos.le) h.sum_le
  simpa [h.mass_sum, mass_constIndicatorProfile_preimage, h.error_pos.le, sq] using this

theorem mass_lt (n : 0 < w) : ∑ g, mass (α g) < w := by
  have : (1 : ℝ) ≤ w := mod_cast n
  nlinarith [h.mass_le_sq, h.small, h.error_pos]

theorem comass_mem (g) : comass (α g) ∈ Icc (Real.exp ξ * mass (α g)) (Real.exp (ξ + ε) * mass (α g)) := by
  have o := (h.isOpen g).profile
  simp only [mass, ← integral_const_mul]
  refine ⟨integral_mono (o.2.const_mul _) (o.integrable_mul Z.continuous_exp) fun z => ?_,
    integral_mono (o.integrable_mul Z.continuous_exp) (o.2.const_mul _) fun z => ?_⟩ <;> obtain e | p := (o.1 z).eq_or_lt
  · simp [← e]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (h.pos_mem p).1) p.le
  · simp [← e]
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (h.pos_mem p).2) p.le

theorem shift (u : Z) : C.IsLocalizedTestProfile (ξ + Z.pos u) ε fun g => Z.shift u (α g) where
  isOpen g := (h.isOpen g).shift u
  finite g := by have := h.finite g; rw [C.energy_shift (h.isOpen g)]; finiteness
  disjoint := h.disjoint
  small := h.small
  mass_pos := by simpa using h.mass_pos
  pos_mem p := by have := h.pos_mem p; simp only [Z.pos_mul, Z.pos_inv, mem_Icc] at *; constructor <;> linarith
  thin _ _ := h.thin ..
  energy_le := by
    simp only [C.energy_shift (h.isOpen _), ENNReal.toReal_ofReal_mul _ _ (Z.exp_pos u).le, ← Finset.mul_sum, Rules.mass_shift, Real.exp_add]
    have := mul_le_mul_of_nonneg_left h.energy_le (Z.exp_pos u).le
    unfold Flow.exp at *; linarith

end IsLocalizedTestProfile

theorem IsLocalizedTestProfile.isShort {C : Curve D Z} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ ε : ℝ} (h : C.IsLocalizedTestProfile ξ ε α) (g) : IsShort (α g) :=
  ⟨ξ, fun _ p => ⟨(h.pos_mem p).1, by linarith [(h.pos_mem p).2, h.small]⟩⟩

theorem crossing_above (C : Curve D Z) {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, ∀ {w : ℕ} {ψ α : Z → ℝ} {h ξ : ℝ}, IsOpenProfile ψ →
    IsOpenProfile α → IsShort α → mass ψ < w → 0 < h → (∀ z, 0 < α z → ξ ≤ Z.pos z ∧ α z + h ≤ ψ (z * (C.frob (p, v))⁻¹)) →
      ReductionLE v (h * Real.exp ξ * (Real.log p / p) * D.ord p v) (C.K w ψ) (C.K w α) :=
  (C.crossing p good).mono fun v k w ψ α h ξ o o' s m a l => by
    rw [← mul_div_assoc]
    refine k w ψ α o o' s m _ (by positivity) fun z p => le_trans ?_ (l z p).2
    rw [add_le_add_iff_left, div_le_iff₀ (Z.exp_pos z), Flow.exp]; gcongr; exact (l z p).1

variable [PrimeWeights]

theorem exists_band_profile_vanishes (C : Curve D Z) (c : ℝ) (n : 0 < w) (hη : 0 < η) : ∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -c) ∧
    ∀ a ∈ Ico (0 : ℝ) w, Bdl (C.K w (a • ϑ)) ∧ ht (C.K w (a • ϑ)) ≤ η ∧ ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ ε g), C.IsLocalizedTestProfile ξ ε α → -c ≤ ξ →
      Vanishes D {p | ξ + c < Real.log p} (((a - ε) * (1 - ε) - η) * Real.exp ξ) (C.K w (a • ϑ)) (C.K w (α g)) := by
  have hw : (0 : ℝ) < w := mod_cast n
  let ϑ := constIndicatorProfile 1 (Z.pos ⁻¹' Ioo (-1) 0)
  have o : IsOpenProfile ϑ := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one (isOpen_Ioo.preimage Z.continuous_pos) (preimage_mono Ioo_subset_Icc_self)
  have m : mass ϑ = 1 := by simp [ϑ, mass_constIndicatorProfile_preimage]
  have e : C.energy ϑ ≠ ∞ := C.energy_band (-1) 0 one_pos
  obtain ⟨A, hA, pnt⟩ := PrimeWeights.out
  obtain ⟨G, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  have t1 := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const (w * comass ϑ + w ^ 2 * (C.energy ϑ).toReal / w)).eventually_le_const
    (u := η) (by simpa)
  have t2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_left _ (-c) tendsto_id).atTop_div_const four_pos)).const_mul
    A).eventually_le_const (u := η / w) (by rw [mul_zero]; positivity)
  obtain ⟨t, ⟨t1, t2⟩, t3, t4⟩ := ((t1.and t2).and ((eventually_gt_atTop c).and (eventually_gt_atTop (G + c)))).exists
  have val z : Z.shift (Z.real (-t)) ϑ z = if Z.pos z + t ∈ Ioo (-1) 0 then 1 else 0 := by simp [Flow.shift, ϑ, constIndicatorProfile, indicator, Z.pos_mul, Z.pos_real]
  refine ⟨_, o.shift (Z.real (-t)), by simpa, fun z p => ?_, fun a ha => ?_⟩
  · rw [val] at p; split_ifs at p with k; exacts [by linarith [k.2], p.false.elim]
  obtain ⟨b, hb, -⟩ := C.K_smul (w := w) o e ⟨ha.1, le_rfl⟩ (by simpa [m] using ha.2)
  have ma : mass (a • ϑ) < w := by simpa [m] using ha.2
  obtain ⟨b, eb⟩ := C.ht_K_shift (o.smul ha.1) ma ((C.bdl_K (o.smul ha.1) ma).1 b) (Z.real (-t))
  refine ⟨b, eb.trans_le (le_trans ?_ t1), fun ι _ α ξ ε g h l => ?_⟩
  · have ⟨⟨_, _⟩, _⟩ := And.intro ha (Rules.comass_nonneg o.profile)
    rw [Z.exp_real]; grw [hb]; gcongr
  have ⟨ε0, ε1⟩ := And.intro h.error_pos h.small
  have bK := h.bundle_kernel_jets (h.mass_lt n) g
  rcases le_or_gt a ε with k | k
  · exact .zero b bK (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (Real.exp_pos _).le)
  let P := (Integers.primesIn 1 (ξ + t)).filter fun p : Nat.Primes => ξ + t + ε < Real.log p
  have mem p : p ∈ P ↔ Real.log p ∈ Ioo (ξ + t + ε) (ξ + t + 1) := by simp [P, Integers.mem_primesIn]; grind
  have wt := pnt _ _ P (by linarith) (fun p => (mem p).2) fun p m => Ioo_subset_Icc_self ((mem p).1 m)
  replace wt := (abs_le.1 (wt.trans (le_trans (by dsimp; gcongr; linarith) t2))).1
  refine (Vanishes.of_primes b bK P (fun p => (a - ε) * Real.exp ξ * (Real.log p / p)) fun p hp _ => ?_).mono
    (fun p m => show ξ + c < Real.log p by linarith [((mem p).1 m).1]) ?_
  · rw [mem] at hp
    refine (C.crossing_above (by_contra fun n => by linarith [good ⟨p, n, rfl⟩, hp.1])).mono fun v r =>
      r ((o.smul ha.1).shift _) (h.isOpen g) (h.isShort g) (by simpa using ma) (sub_pos.2 k) fun z q => ⟨(h.pos_mem q).1, ?_⟩
    rw [Flow.shift_smul, Pi.smul_apply, val, ite_eq_left, smul_eq_mul]
    · linarith [h.thin g z]
    · rw [Z.pos_mul, Z.pos_inv, C.pos_frob]; constructor <;> linarith [hp.1, hp.2, (h.pos_mem q).1, (h.pos_mem q).2]
  · rw [← Finset.mul_sum, mul_right_comm]; gcongr
    have : (a - ε) * (η / w) ≤ η := by rw [← mul_div_assoc, div_le_iff₀ hw]; nlinarith [ha.2]
    linarith [mul_le_mul_of_nonneg_left wt (sub_pos.2 k).le]

theorem exists_zeros (C : Curve D Z) (c : ℝ) (n : 0 < w) (hη : 0 < η) : ∃ Q : ℝ → L.Sub Unit, Antitone Q ∧
    (∀ a, Bdl (Q a) ∧ ht (Q a) ≤ η ∧ On C.sites (Q a)) ∧
    (∃ ϑ, IsOpenProfile ϑ ∧ mass ϑ = 1 ∧ (∀ z, 0 < ϑ z → Z.pos z < -c) ∧ ∀ a ∈ Ioo (0 : ℝ) w, Q a = C.K w (a • ϑ)) ∧
    ∀ a ∈ Icc (0 : ℝ) w, w - a ≤ w * rk (Q a) ∧ ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ ε g), C.IsLocalizedTestProfile ξ ε α → -c ≤ ξ →
      Vanishes D {p | ξ + c < Real.log p} ((a - 2 * ε * w - η) * Real.exp ξ) (Q a) (C.K w (α g)) := by
  obtain ⟨ϑ, o, m, low, k⟩ := C.exists_band_profile_vanishes c n hη
  have hw : (1 : ℝ) ≤ w := mod_cast n
  have mem {a : ℝ} (l : a < w) : max a 0 ∈ Ico (0 : ℝ) w := ⟨le_max_right .., max_lt l (by linarith)⟩
  refine ⟨fun a => if a < w then C.K w (max a 0 • ϑ) else ⊥, fun a b l => ?_, fun a => ?_, ⟨ϑ, o, m, low, fun a h => by simp [h.2, h.1.le]⟩,
    fun a ha => ?_⟩ <;> dsimp only
  · by_cases h : b < w
    · rw [ite_eq_left h, ite_eq_left (l.trans_lt h)]
      exact C.K_anti (o.smul (le_max_right ..)) (o.smul (le_max_right ..)) (by simpa [m] using (mem h).2) (smul_le_smul_of_nonneg_right (by gcongr) o.1)
    · simp [h]
  · split_ifs with h
    exacts [⟨(k _ (mem h)).1, (k _ (mem h)).2.1, C.on_K ..⟩, by simp [hη.le]]
  split_ifs with l
  · rw [max_eq_left ha.1]
    refine ⟨?_, fun ι _ α ξ ε g h c => ((k a ⟨ha.1, l⟩).2.2 ι α ξ ε g h c).mono le_rfl ?_⟩
    · rw [C.rk_K (o.smul ha.1) (by simpa [m]), Rules.mass_smul, m]; apply le_of_eq; field_simp
    · gcongr ?_ * _; nlinarith [h.error_pos]
  · refine ⟨by simpa [rk_bot] using l, fun ι _ α ξ ε g h _ => .bot (h.bundle_kernel_jets (h.mass_lt n) g) ?_⟩
    obtain ⟨p, l, pr⟩ := Nat.exists_infinite_primes (⌊Real.exp (ξ + c)⌋₊ + 1)
    exact ⟨⟨p, pr⟩, (Real.lt_log_iff_exp_lt (mod_cast pr.pos)).2 (Nat.lt_of_floor_lt l)⟩

namespace IsLocalizedTestProfile
variable (h : C.IsLocalizedTestProfile ξ ε α) (n : 0 < w)
include h n

theorem le_slopes {g} (b : Bdl V) (l : C.K w (α g) ≤ V) : (1 - 2 * ε) * (w * Real.exp ξ) * (1 - rk V) ≤ ht V := by
  have ⟨ε0, ε1⟩ := And.intro h.error_pos h.small
  have hw : (1 : ℝ) ≤ w := mod_cast n
  have ha : w - ε ^ 2 - ε ^ 3 ∈ Ico (0 : ℝ) w := ⟨by linarith [pow_le_pow_left₀ ε0.le ε1 2, pow_le_pow_left₀ ε0.le ε1 3], by linarith [pow_pos ε0 2, pow_pos ε0 3]⟩
  have k : ∀ η > 0, ((1 - 2 * ε) * w - η) * Real.exp ξ * (1 - rk V) - η ≤ ht V := fun η p => by
    obtain ⟨ϑ, o, m, low, k⟩ := C.exists_band_profile_vanishes (-ξ) n p
    obtain ⟨bQ, hQ, z⟩ := k _ ha
    have e := (C.K_add (w := w) (o.smul ha.1) (h.isOpen g) (fun z p q => by linarith [low z (pos_of_mul_pos_right p ha.1), (h.pos_mem q).1])
      (by rw [Rules.mass_smul, m]; linarith [h.mass_le g, h.mass_le_sq, pow_pos ε0 3])).2
    replace e := top_unique (e.ge.trans (sup_le_sup_left l _))
    have := ((z ι α ξ ε g h (by simp)).mono le_rfl (d' := ((1 - 2 * ε) * w - η) * Real.exp ξ) (by
      gcongr ?_ * _; nlinarith [pow_pos ε0 4])).liouville .zero (disjoint_empty _) b l
    simp only [exc, e, rk_top, Nat.card_unique, Nat.cast_one, integral_zero, lenMod, lenTo_zero, ht_top] at this
    linarith [ht_nonneg (Bdl.inf bQ b)]
  simpa [mul_assoc] using le_of_tendsto (x := 𝓝[>] 0) (ContinuousAt.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall k)

theorem jets : Jets (fun g => C.K w (α g)) (w * Real.exp ξ) ((∑ g, mass (α g)) / w) (3 * ε) := by
  have ⟨ε0, ε1, μ⟩ := And.intro h.error_pos (And.intro h.small h.mass_pos)
  have hw : (1 : ℝ) ≤ w := mod_cast n
  have m := h.mass_lt n
  have e : w * Real.exp ξ * ((∑ g, mass (α g)) / w) = Real.exp ξ * ∑ g, mass (α g) := by field_simp
  refine ⟨h.bundle_kernel_jets m, by positivity, by positivity, by simp only [h.one_sub_rank_eq_mass_div m, Finset.sum_div], (div_le_self μ.le hw).trans (by nlinarith [h.mass_le_sq]),
    by linarith, fun b l => le_trans ?_ (C.slopes_K (w := w) (h.isOpen_sum .univ) (by rwa [h.mass_sum]) b (by simpa [h.K_sum m])), ?_,
    fun g V b l => le_trans (by have := sub_nonneg.2 (rk_le_one V); gcongr; norm_num) (h.le_slopes n b l)⟩
  · rw [e, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ((Finset.sum_le_sum fun g _ => (h.comass_mem g).1).trans ?_) (rk_nonneg _)
    simp only [comass, Finset.sum_apply, Finset.mul_sum]
    exact (integral_finsetSum _ fun g _ => (h.isOpen g).profile.integrable_mul Z.continuous_exp).ge
  · have x : Real.exp ε ≤ 1 + 2 * ε := (Real.exp_bound_div_one_sub_of_interval ε0.le (by linarith)).trans ((div_le_iff₀ (by linarith)).2 (by nlinarith))
    grw [mul_assoc, e, h.sum_ht_le m, div_le_self (by positivity) hw, h.energy_le, Finset.sum_le_sum fun g _ => (h.comass_mem g).2, ← Finset.mul_sum,
      Real.exp_add, x]
    linarith

end IsLocalizedTestProfile
end Curve
end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/ThinProfiles.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Sheaf
open Integers (placesOver)
open Rules (IsOpenProfile mass comass Within)
open scoped ENNReal
variable {Z : Flow} {φ ψ f : Z → ℝ} {ξ ε η d : ℝ}

theorem Values.exists_inner (o : IsOpenProfile ψ) (p : 0 < η) : ∃ f, IsProfile f ∧ Continuous f ∧ mass ψ - η < mass f ∧
    ∀ᶠ κ in 𝓝[>] 0, ∀ u z : Z, 0 < f u → dist z 1 ≤ κ → f u + κ ≤ ψ (z * u⁻¹) := by
  obtain ⟨φ, h, m, -⟩ := o.exists_within p
  have c : Continuous fun u => φ u⁻¹ := h.2.comp continuous_inv
  refine ⟨_, .of_continuous c (h.1.3.comp_homeomorph (.inv Z)) fun _ => h.1.1 _, c, m.trans_eq (integral_inv_eq_self φ _).symm, ?_⟩
  have k := h.1.3.eventually_forall_of_forall_eventually (x₀ := ((0 : ℝ), (1 : Z))) (P := fun x u => φ u + x.1 ≤ ψ (x.2 * u)) fun u m => by
    obtain ⟨a, l, r⟩ := exists_between (h.3 u m)
    have := h.2
    filter_upwards [(Continuous.tendsto' (f := fun x : (ℝ × Z) × Z => x.1.2 * x.2) (by fun_prop) ((0, 1), u) u (by simp)).eventually (o.2 u a r),
      (Continuous.tendsto' (f := fun x : (ℝ × Z) × Z => φ x.2 + x.1.1) (by fun_prop) ((0, 1), u) (φ u) (by simp)).eventually_le_const l]
      with x r l using l.trans r.le
  obtain ⟨r, q, k⟩ := Metric.eventually_nhds_iff.1 k
  filter_upwards [Ioo_mem_nhdsGT q] with κ m u z p l
  exact @k (κ, z) (max_lt (by simpa [abs_of_pos m.1] using m.2) (l.trans_lt m.2)) _ (subset_tsupport _ p.ne')

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {w : ℕ} {ι : Type} [Fintype ι]

namespace Curve

theorem Profiles.exists_inner {C : Curve D Z} {ψ : ι → Z → ℝ} (h : C.Profiles ψ) (p : 0 < η) : ∃ f, IsProfile f ∧ Continuous f ∧
    ∑ i, mass (ψ i) - η < mass f ∧ ∃ κ > 0, ∀ u : Z, 0 < f u → ∃ i, ∀ z, dist z 1 ≤ κ → f u + κ ≤ ψ i (z * u⁻¹) := by
  obtain ⟨e, q, l⟩ := exists_pos_mul_lt p (Fintype.card ι)
  choose f o c m k using fun i => Values.exists_inner (h.1 i) q
  obtain ⟨κ, k, (q : 0 < κ)⟩ := ((eventually_all.2 k).and self_mem_nhdsWithin).exists
  refine ⟨∑ i, f i, .sum fun i _ => o i, by rw [Finset.sum_fn]; fun_prop, ?_, κ, q, fun u p => ?_⟩
  · have := Finset.sum_le_sum (s := .univ) fun i _ => (m i).le
    simp only [mass, Finset.sum_apply, integral_finsetSum _ fun i _ => (o i).2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at this ⊢
    linarith
  rw [Finset.sum_apply] at p ⊢
  obtain ⟨i, m, p⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ => (o i).1 u).1 p
  have pos {i} (p : 0 < f i u) := (add_pos p q).trans_le (k i u 1 p (by simpa using q.le))
  rw [Finset.sum_eq_single_of_mem i m fun j _ n => le_antisymm (not_lt.1 fun r => n (h.3 (pos r) (pos p))) ((o j).1 u)]
  exact ⟨i, fun z => k i u z p⟩

variable (C : Curve D Z)

theorem exists_within (o : IsOpenProfile ψ) (p : 0 < η) : ∃ φ, Within φ ψ ∧ C.energy φ ≠ ∞ ∧ mass ψ - η < mass φ := by
  obtain ⟨χ, h, m, -⟩ := o.exists_within (half_pos p)
  obtain ⟨e, q, l⟩ := exists_pos_mul_lt (half_pos p) (volume.real (tsupport χ))
  obtain ⟨φ, o, c, f, k⟩ := C.exists_smooth h.isOpen h.2 q
  refine ⟨φ, ⟨o.profile, c, fun z m => (k z).2.trans_lt (h.3 z (closure_mono (s := Function.support φ) (t := Function.support χ) (fun z n e => n (le_antisymm (e ▸ (k z).2) (o.1 z))) m))⟩, f, ?_⟩
  have i := IsProfile.const (isClosed_tsupport χ).measurableSet h.1.3.isBounded q.le
  have := Rules.mass_mono h.1 (o.profile.add i) fun z => by
    by_cases m : z ∈ tsupport χ
    · simpa [m] using (k z).1
    · simpa [m, image_eq_zero_of_notMem_tsupport m] using o.1 z
  rw [Rules.mass_add o.profile i, mass.eq_1 (indicator _ _), integral_indicator_const _ (isClosed_tsupport χ).measurableSet, smul_eq_mul] at this
  linarith

structure IsPoint (ε : ℝ) (α : Z → ℝ) : Prop where
  probe : C.IsLocalizedTestProfile (-ε / 2) ε fun _ : Unit => α
  near {z} : 0 < α z → dist z 1 ≤ ε

theorem eventually_isPoint (o : IsOpenProfile φ) (f : C.energy φ ≠ ∞) (m : 0 < mass φ) (h : ε ∈ Ioc 0 (1 / 4))
    (near : ∀ z, 0 < φ z → dist z 1 ≤ ε / 2) : ∀ᶠ c : ℝ in 𝓝[>] 0, C.IsPoint ε (c • φ) := by
  obtain ⟨B, b⟩ := o.3
  have t (B : ℝ) {a : ℝ} (p : 0 < a) : ∀ᶠ c : ℝ in 𝓝[>] 0, c * B ≤ a :=
    nhdsWithin_le_nhds ((tendsto_id.mul_const B).eventually_le_const (by simpa))
  filter_upwards [self_mem_nhdsWithin, t B h.1, t (C.energy φ).toReal (mul_pos (mul_pos h.1 m) (Real.exp_pos (-ε / 2)))] with c (p : 0 < c) l l'
  have n {z} (q : 0 < (c • φ) z) := near z (pos_of_mul_pos_right q p.le)
  refine ⟨⟨⟨fun _ => o.smul p.le, fun _ => by rw [C.energy_const_smul o p]; finiteness, by simp⟩, h.2, by simp [p, m], fun {_ z} q => ?_,
    fun _ z => (mul_le_mul_of_nonneg_left (b ⟨z, rfl⟩) p.le).trans l, ?_⟩, fun q => by linarith [n q, h.1]⟩
  · have := abs_le.1 ((Z.abs_pos_sub_le z 1).trans (n q))
    rw [Z.pos_one] at this; constructor <;> linarith
  · simp only [Finset.univ_unique, Finset.sum_singleton, C.energy_const_smul o p, ENNReal.toReal_ofReal_mul _ _ (sq_nonneg c), Rules.mass_smul]
    nlinarith

theorem exists_points (h : ε ∈ Ioc 0 (1 / 4)) : ∃ α β, C.IsPoint ε α ∧ C.IsPoint ε β ∧ Continuous α ∧ Within β α ∧ mass α ≤ 2 * mass β := by
  have o : IsOpenProfile (constIndicatorProfile 1 (Metric.ball (1 : Z) (ε / 2))) := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one Metric.isOpen_ball fun z m =>
    abs_le.1 (by simpa using (Z.abs_pos_sub_le z 1).trans (Metric.mem_ball.mp m).le : |Z.pos z| ≤ ε / 2)
  have m : 0 < mass (constIndicatorProfile 1 (Metric.ball (1 : Z) (ε / 2))) := by
    simpa [mass, constIndicatorProfile, Metric.isOpen_ball.measurableSet, integral_indicator] using!
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (1 : Z) (half_pos h.1)).ne' measure_ball_lt_top.ne
  obtain ⟨α, a, e, m⟩ := C.exists_within o m
  rw [sub_self] at m
  obtain ⟨β, b, f, n⟩ := C.exists_within a.isOpen (half_pos m)
  have near z (p : 0 < α z) : dist z 1 ≤ ε / 2 := le_of_lt (mem_of_indicator_ne_zero (s := Metric.ball 1 (ε / 2)) (f := fun _ => (1 : ℝ)) (p.trans_le (a.le o z)).ne')
  obtain ⟨c, ⟨x, y⟩, (p : 0 < c)⟩ := (((C.eventually_isPoint a.isOpen e m h near).and
    (C.eventually_isPoint b.isOpen f (by linarith) h fun z p => near z (p.trans_le (b.le a.isOpen z)))).and self_mem_nhdsWithin).exists
  exact ⟨_, _, x, y, a.2.const_smul c, ⟨b.1.smul p.le, b.2.const_smul c, fun z m =>
    mul_lt_mul_of_pos_left (b.3 z (tsupport_smul_subset_right (fun _ => c) β m)) p⟩, by simp only [Rules.mass_smul]; nlinarith⟩

theorem integrable_frob (o : IsProfile f) (c : Continuous f) (u : Z) (p) : Integrable (fun v => f (u * C.frob (p, v))) (placesOver D p) :=
  have ⟨B, b⟩ := o.3.exists_bound_of_continuous c
  .of_bound (c.measurable.comp ((C.measurable_frob.comp measurable_prodMk_left).const_mul u)).aestronglyMeasurable B (.of_forall fun _ => b _)

theorem eventually_primes (o : IsProfile f) (c : Continuous f) (l : d < mass f) : ∀ᶠ t in atTop, ∃ P : Finset Nat.Primes,
    (∀ p ∈ P, p ∈ C.good ∧ ∃ u, 0 < f u ∧ Real.log p = t + Z.pos u) ∧
      d ≤ ∑ p ∈ P, Real.log p / p * ∫ v, f (Z.real (-t) * C.frob (p, v)) ∂placesOver D p := by
  obtain ⟨G, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  obtain ⟨B, b⟩ := o.3.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  replace b u (p : 0 < f u) := abs_le.1 (b u (subset_tsupport _ p.ne'))
  filter_upwards [(C.equidistributed f c o.3).eventually_const_le l, eventually_gt_atTop (G + B)] with t e l
  classical
  refine ⟨(Integers.primesIn (2 * B + 1) (t - B)).filter fun p => ∃ u, 0 < f u ∧ Real.log p = t + Z.pos u, fun p m => ?_,
    e.trans_eq (tsum_eq_sum fun p n => ?_)⟩
  · obtain ⟨u, q, e⟩ := (Finset.mem_filter.1 m).2
    exact ⟨by_contra fun n => by linarith [good ⟨p, n, rfl⟩, b u q], u, q, e⟩
  · refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => le_antisymm (not_lt.1 fun q => n ?_) (o.1 _)))
    have e : Real.log p = t + Z.pos (Z.real (-t) * C.frob (p, v)) := by simp [Z.pos_mul, Z.pos_real, C.pos_frob]
    exact Finset.mem_filter.2 ⟨Integers.mem_primesIn.2 (by constructor <;> linarith [b _ q]), _, q, e⟩

theorem eventually_reduces (o : IsProfile f) (c : Continuous f) (l : d < mass f) : ∀ᶠ t in atTop, ∀ {s c F} {U : Set Nat.Primes}, 0 < s →
    (∀ (p : Nat.Primes) u, 0 < f u → Real.log p = t + Z.pos u → p ∈ U) →
    (∀ p ∈ C.good, ∀ᵐ v ∂placesOver D p, ∀ u, C.frob (p, v) = u * Z.real t → 0 < f u → 0 < f u * s * (Real.log p / p) * D.ord p v →
      lenTo F v (f u * s * (Real.log p / p) * D.ord p v) ≤ c * (f u * s * (Real.log p / p) * D.ord p v)) → Reduces D U (d * s) c F := by
  filter_upwards [C.eventually_primes o c l] with t ⟨P, m, l⟩ s _ F U hs u k
  refine (Reduces.of_depths P (fun p v => f (Z.real (-t) * C.frob (p, v)) * s * (Real.log p / p))
    (fun p _ v => mul_nonneg (mul_nonneg (o.1 _) hs.le) (by positivity)) (fun p _ => ((C.integrable_frob o c _ p).mul_const _).mul_const _)
    fun p h => (k p (m p h).1).mono fun v k a b => k _ (by simp [← Z.real_comm, Z.real_neg]) ((o.1 _).lt_of_ne' fun e => by simp [e] at a)
      (mul_pos a b)).mono (fun p h => (m p h).2.elim fun _ e => u p _ e.1 e.2) ?_ le_rfl le_rfl
  grw [l, Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => by simp only [integral_mul_const]; linarith

theorem eventually_vanishes (o : IsOpenProfile φ) (e : C.energy φ ≠ ∞) (m : mass φ < w) (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ α, C.IsPoint ε α →
    ∀ᶠ t in atTop, ∀ a ∈ Icc (0 : ℝ) 1, Vanishes D {p | ∃ z, 0 < φ z ∧ Real.log p = t - Z.pos z} ((a * mass φ - η) * Real.exp (-ε / 2 + t))
      (C.K w (a • φ)) (C.K w (Z.shift (Z.real t) α)) := by
  have hw := (Rules.mass_nonneg o.profile).trans_lt m
  obtain ⟨f, pf, c, l, k⟩ := exists_inner o p
  obtain ⟨κ, k, (q : 0 < κ)⟩ := (k.and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT q, Ioc_mem_nhdsGT (mul_pos (div_pos p hw) q)] with ε h h' α P
  filter_upwards [C.eventually_reduces pf c l] with t r a ha
  have Pt := P.1.shift (Z.real t)
  rw [Z.pos_real] at Pt
  have b := (C.K_smul (w := w) o e ha (by rwa [one_mul])).1
  have b' := Pt.bundle_kernel_jets (Pt.mass_lt (w := w) (mod_cast hw)) ()
  rcases le_or_gt a (η / w) with s | s
  · exact .zero b b' (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [(le_div_iff₀ hw).1 s, ha.1]) (Real.exp_pos _).le)
  have a0 := (div_pos p hw).trans s
  refine ⟨b, b', (r (s := a * Real.exp (-ε / 2 + t)) (by positivity) ?_ fun p good => ?_).mono le_rfl ?_ le_rfl le_rfl⟩
  · exact fun p u x e => ⟨_, (add_pos x q).trans_le (k u 1 x (by simpa using q.le)), by simp [e]⟩
  · filter_upwards [C.crossing_above good] with v cr u e x y
    refine (lenTo_of_reductionLE b b' y ?_).le
    rw [← mul_assoc]
    refine cr (o.smul ha.1) (Pt.isOpen ()) (Pt.isShort ()) (by rw [Rules.mass_smul]; nlinarith [ha.2]) (mul_pos x a0) fun z n => ⟨(Pt.pos_mem (g := ()) n).1, ?_⟩
    rw [e, mul_inv_rev, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
    nlinarith [k u _ x ((P.near n).trans h.2), Pt.thin () z, h'.2]
  · rw [← mul_assoc]; gcongr ?_ * _; nlinarith [ha.2]

end Curve
end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/ExactBound.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Sheaf
open Integers (placesOver)
open Rules (IsOpenProfile mass comass Within)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {φ φ' : Z → ℝ} {ε η : ℝ}

namespace Values
variable {X Y K : L.Sub Unit} {v : L.Place} {a b : ℝ}

omit [Places L] in
theorem sheaf_sup_indep (i : Indep X Y) (b : Bdl X) (b' : Bdl Y) : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y := by
  have := sheaf_sat_eq_iff (F := sheaf X ⊔ sheaf Y)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf b', height_sheaf_sup b b', i.ht_inf b b', i.ht_sup b b'] at this
  exact this.2 (by linarith)

theorem le_tail_of_reductionLE (bX : Bdl X) (bK : Bdl K) (h : ReductionLE v a X K) (p : 0 ≤ b) (l : b < a) : 1 - rk K ≤ tail (sheaf X ⊔ sheaf K) v b := by
  have h1 := le_lenTo_sub (sheaf X ⊔ sheaf K) v p l.le
  have h2 := lenTo_mono (le_sup_right (a := sheaf X) (b := sheaf K)) v (le_refl b)
  rw [lenTo_of_reductionLE bX bK (p.trans_lt l) h, Nat.card_unique, Nat.cast_one] at h1
  rw [lenTo_sheaf bK v p] at h2
  nlinarith

omit [Sheaves L] [Places L] in
theorem Jets.mono {ι : Type*} [Fintype ι] {K : ι → L.Sub Unit} {σ R} (h : Jets K σ R ε) (l : ε ≤ η) (l' : η ≤ 1) : Jets K σ R η :=
  have ⟨_, _⟩ := And.intro h.slope_pos h.rank_pos
  { h with
    rank_le := h.rank_le.trans l
    le_one := l'
    ht_le := h.ht_le.trans (by gcongr)
    slopes g V b k := le_trans (by have := sub_nonneg.2 (rk_le_one V); gcongr) (h.slopes g b k) }

end Values

namespace Background
variable (S : Background C w)

theorem lenTo_le {K : L.Sub Unit} {v : L.Place} {a : ℝ} (i) (b : Bdl K) (o : On C.sites K) (p : 0 < a) (q : 0 < η)
    (h : ∀ t ∈ Icc η (2 * S.bound), ReductionLE v (t * a) (C.K w (t • S.ψ i)) K) :
    lenTo (sheaf S.sections ⊔ sheaf K) v (2 * S.bound * a) ≤ (2 * S.bound - (S.bound - η) * (1 - rk K)) * a := by
  have hB := S.bound_pos
  have r := sub_nonneg.2 (rk_le_one K)
  rw [lenTo_eq _ _ (by positivity), ← intervalIntegral.integral_of_le (by positivity), Nat.card_unique, Nat.cast_one]
  suffices (S.bound - η) * (1 - rk K) ≤ ∫ x in 0..2 * S.bound, tail (sheaf S.sections ⊔ sheaf K) v (x * a) by
    rw [intervalIntegral.integral_comp_mul_right _ p.ne', zero_mul, smul_eq_mul, le_inv_mul_iff₀ p] at this; linarith
  have I : IntervalIntegrable (fun x => rk (S.mark i (S.bound - η - x))) volume 0 (2 * S.bound) :=
    Monotone.intervalIntegrable fun _ _ l => antitone_rk _ (by linarith)
  refine le_trans ?_ (intervalIntegral.integral_mono_on (by positivity) ((intervalIntegrable_const (c := 1)).sub I |>.mul_const (1 - rk K))
    (Antitone.intervalIntegrable fun _ _ l => antitone_tail _ v (by gcongr)) fun x m => ?_)
  · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub intervalIntegrable_const I,
      intervalIntegral.integral_comp_sub_left fun x => rk (S.mark i x), integral_rk,
      surplus_of_le ((S.isMark i).1.mono fun x m => show _ ≤ x by linarith [m.1]), (S.isMark i).2, intervalIntegral.integral_const, smul_eq_mul]
    gcongr ?_ * _; linarith [surplus_nonneg (S.mark i) (S.bound - η - 0)]
  rcases le_total (2 * S.bound) (x + η) with l | l
  · simp [Flag.lawSupportedIn_Ici_iff.1 ((S.isMark i).1.mono fun y m => show S.bound - η - x ≤ y by linarith [m.1])]
  have s := S.isSections.le i (S.bound - η - x) ⟨by linarith, by linarith [m.1]⟩
  rw [show S.bound - (S.bound - η - x) = x + η by ring] at s
  have bK := (C.K_smul (S.profiles.1 i) (S.profiles.2 i) ⟨by linarith [m.1], l⟩ (S.mass_lt i)).1
  have bm := (S.ht_mark i (S.bound - η - x)).1
  have om := (S.isMark i).3 (S.bound - η - x)
  refine le_trans ?_ (tail_anti (sup_le_sup_right (sheaf_mono (Bdl.sup bm bK) s) _) v _)
  rw [sheaf_sup_indep (On.indep_compl (C.on_K ..) om).symm bm bK, sup_assoc,
    tail_sup (Lies.apart_compl ((Lies _).sup (lies_sheaf (C.on_K ..)) (lies_sheaf o)) (lies_sheaf om)).symm, tail_sheaf, sheafCorank_unit, sat_sheaf bm]
  exact mul_le_mul_of_nonneg_left (le_tail_of_reductionLE bK b (h _ ⟨by linarith [m.1], l⟩) (mul_nonneg m.1 p.le) (by nlinarith)) (sub_nonneg.2 (rk_le_one _))

theorem eventually_reduces (p : 0 < η) : ∃ m ρ : ℝ, m ∈ Icc (0 : ℝ) w ∧ S.top ≤ m * ρ + η ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ α, C.IsPoint ε α → ∀ᶠ t in atTop,
    Reduces D {p | ∃ i z, 0 < S.ψ i z ∧ Real.log p = t - Z.pos z} (m * Real.exp (-ε / 2 + t)) (1 - ρ * (1 - rk (C.K w (Z.shift (Z.real t) α))))
      (sheaf S.sections ⊔ sheaf (C.K w (Z.shift (Z.real t) α))) := by
  have ⟨hB, hw⟩ := And.intro S.bound_pos S.width_pos
  rcases le_or_gt S.top η with l | l
  · exact ⟨0, 0, by simp, by simpa, .of_forall fun _ _ _ => .of_forall fun _ => .zero (by simp)⟩
  obtain ⟨e, e0, le⟩ := exists_pos_mul_lt p (S.bound + ∑ i, mass (S.ψ i))
  have M : 0 < ∑ i, mass (S.ψ i) := pos_of_mul_pos_right (p.trans l) hB.le
  obtain ⟨f, pf, c, m, κ, q, k⟩ := S.profiles.exists_inner e0
  unfold top at *
  refine ⟨(∑ i, mass (S.ψ i) - e) * (2 * S.bound), (S.bound - e) / (2 * S.bound), ⟨by nlinarith, by nlinarith [S.wide]⟩, by
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]; nlinarith, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT q, Ioc_mem_nhdsGT (mul_pos e0 q)] with ε h h' α P
  filter_upwards [C.eventually_reduces pf c m] with t r
  have Pt := P.1.shift (Z.real t)
  rw [Z.pos_real] at Pt
  rw [mul_assoc]
  refine r (by positivity) (fun p u x e => (k u x).imp fun i k => ⟨_, (add_pos x q).trans_le (k 1 (by simpa using q.le)), by simp [e]⟩) fun p good => ?_
  filter_upwards [C.crossing_above good] with v cr u eq x y
  obtain ⟨i, k⟩ := k u x
  convert S.lenTo_le (v := v) (a := f u * Real.exp (-ε / 2 + t) * (Real.log p / p) * D.ord p v) i (Pt.bundle_kernel_jets (Pt.mass_lt (w := w) (mod_cast hw)) ())
    (C.on_K ..) (by nlinarith) e0 fun a ha => ?_ using 1
  · congr 1; ring
  · field_simp
  have a0 := e0.trans_le ha.1
  simp only [← mul_assoc]
  refine cr ((S.profiles.1 i).smul a0.le) (Pt.isOpen ()) (Pt.isShort ()) (S.mass_smul_lt i ha.2) (mul_pos a0 x) fun z n => ⟨(Pt.pos_mem (g := ()) n).1, ?_⟩
  rw [eq, mul_inv_rev, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
  nlinarith [k _ ((P.near n).trans h.2), Pt.thin () z, h'.2, ha.1]

variable {S}

theorem Free.mono (h : S.Free φ) (l : ∀ z, 0 < φ' z → 0 < φ z) : S.Free φ' := fun i z z' p q => h i z z' p (l z' q)

variable [PrimeWeights]

theorem rk_free_of_finite (o : IsOpenProfile φ) (o' : IsOpenProfile φ') (e : C.energy φ ≠ ∞) (e' : C.energy φ' ≠ ∞) (f : S.Free φ) (f' : S.Free φ')
    (l : mass φ ≤ mass φ') (m : mass φ' < w) : rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ) := by
  have hw := S.width_pos
  have n : 0 < w := mod_cast hw
  obtain z | μ := (Rules.mass_nonneg o.profile).eq_or_lt
  · rw [eq_of_le_of_rk_le (a := C.K w φ) le_top (by simp [C.rk_K o (l.trans_lt m), ← z])]; exact rk_mono (inf_le_inf le_rfl le_top)
  suffices ∀ δ ∈ Ioc (0 : ℝ) 1, rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ) + 20 * δ by
    simpa using ge_of_tendsto (x := 𝓝[>] 0) (ContinuousAt.continuousWithinAt (by fun_prop)) (eventually_of_mem (Ioc_mem_nhdsGT one_pos) this)
  intro δ hδ
  have ⟨δ0, δ1⟩ := hδ
  have η0 : 0 < δ ^ 2 * w / 2 := by positivity
  obtain ⟨u, l1, l2⟩ := exists_between (max_lt (l.trans_lt m) (sub_lt_self (w : ℝ) η0))
  rw [max_lt_iff] at l1
  have u0 := μ.trans l1.1
  have A := div_pos u0 μ
  have o₁ := o.smul A.le
  have e₁ : C.energy ((u / mass φ) • φ) ≠ ∞ := by rw [C.energy_const_smul o A]; finiteness
  have m₁ : mass ((u / mass φ) • φ) = u := by simp [μ.ne']
  have f₁ : S.Free ((u / mass φ) • φ) := f.mono fun z p => pos_of_mul_pos_right p A.le
  have eφ : (mass φ / u * w / w) • (u / mass φ) • φ = φ := by rw [smul_smul]; convert one_smul ℝ φ; field_simp
  generalize (u / mass φ) • φ = ψ at *
  obtain ⟨d, ρ, hd, loss, E0⟩ := S.eventually_reduces (by positivity : 0 < δ ^ 2 * w)
  obtain ⟨ε, ⟨E0, E1, E2⟩, hε, -, small⟩ := ((E0.and ((C.eventually_vanishes o₁ e₁ (m₁.trans_lt l2) η0).and (C.eventually_vanishes o' e' m η0))).and
    (inter_mem (Ioc_mem_nhdsGT (b := 0) (a := 1 / 4) (by norm_num)) (Ioc_mem_nhdsGT (by positivity : 0 < δ ^ 2 / 3)))).exists
  obtain ⟨α, -, P, -⟩ := C.exists_points hε
  have α0 : 0 < mass α := by simpa using P.1.mass_pos
  set c := 1 * comass ψ + 1 ^ 2 * (C.energy ψ).toReal / w
  have c0 : 0 ≤ c := by have := Rules.comass_nonneg o₁.profile; positivity
  have T := (((Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ (-ε / 2) tendsto_id)).const_mul_atTop hw).atTop_mul_const
    (div_pos α0 hw)).const_mul_atTop (pow_pos δ0 2)
  obtain ⟨t, ⟨E0, E1, E2⟩, T1, T2, T3⟩ := (((E0 α P).and ((E1 α P).and (E2 α P))).and ((T.eventually_ge_atTop c).and
    ((T.eventually_ge_atTop (ht (S.sections ⊓ C.K w φ'))).and ((T.atTop_mul_const (pow_pos δ0 2)).eventually_ge_atTop (ht S.sections + c))))).exists
  dsimp only [Function.comp_apply, id] at T1 T2 T3
  set H := δ ^ 2 * (w * Real.exp (-ε / 2 + t) * (mass α / w))
  let M := {p : Nat.Primes | ∃ i z, 0 < S.ψ i z ∧ Real.log p = t - Z.pos z}
  have free {φ} (f : S.Free φ) : {p : Nat.Primes | ∃ z, 0 < φ z ∧ Real.log p = t - Z.pos z} ⊆ Mᶜ :=
    fun p ⟨z, a, b⟩ ⟨i, y, c, d⟩ => f i y z c a (by linarith)
  have mem {τ} (h : τ ∈ Icc (0 : ℝ) w) : τ / w ∈ Icc 0 1 := ⟨div_nonneg h.1 hw.le, (div_le_one hw).2 h.2⟩
  have K {τ} (h : τ ∈ Icc (0 : ℝ) w) := C.K_smul (w := w) o₁ e₁ (mem h) (by linarith)
  have bS := S.isSections.bdl
  have lad : Ladder D Mᶜ (fun _ : Unit => C.K w (Z.shift (Z.real t) α)) S.sections (fun τ => C.K w ((τ / w) • ψ))
      (fun τ => trim H (S.sections ⊓ C.K w ((τ / w) • ψ))) w (Real.exp (-ε / 2 + t)) (mass α / w) (δ ^ 2) 0 w := by
    refine ⟨by simpa [Z.pos_real] using ((P.1.shift (Z.real t)).jets n).mono (η := δ ^ 2) (by linarith) (by nlinarith), hw, by simp,
      fun a ha b hb l => C.K_anti (o₁.smul (mem ha).1) (o₁.smul (mem hb).1) (by rw [Rules.mass_smul]; nlinarith [(mem hb).2])
        (smul_le_smul_of_nonneg_right (by gcongr) o₁.1), fun τ h => (K h).2.1.trans T1, fun τ h => ?_,
      fun τ h _ => (E1 _ (mem h)).mono (free f₁) ?_, fun τ h => trim_le (Bdl.inf bS (K h).1) _, fun τ h => trimmed_trim (Bdl.inf bS (K h).1) _, fun τ h => ?_⟩
    · rw [(K h).2.2, m₁]; field_simp; nlinarith [h.1]
    · gcongr ?_ * _; rw [m₁]; nlinarith [(mem h).1, (mem h).2, div_mul_cancel₀ τ hw.ne']
    · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < H)
      linarith [rk_sub_trim_le (Bdl.inf bS (K h).1) H, ht_inf_le bS (K h).1, show _ ≤ c from (K h).2.1]
  have r : mass φ / u ≤ 1 := (div_le_one u0).2 l1.1.le
  have hτ : mass φ / u * w ∈ Icc (0 : ℝ) w := ⟨by positivity, mul_le_of_le_one_left hw.le r⟩
  refine (lad.optimal (M := M) bS disjoint_compl_left (by simpa using hd) (fun _ => E0) (by linarith [S.isSections.le_rk]) hδ le_rfl hτ inf_le_left
    (fun _ => ?_) T2).trans (add_le_add_left (rk_mono ((trim_le (Bdl.inf bS (K hτ).1) H).trans_eq (by rw [eφ]))) _)
  have z := E2 1 (by simp)
  rw [one_smul] at z
  refine (z.of_le (Bdl.inf bS z.1) inf_le_right).mono (free f') ?_
  gcongr ?_ * _; nlinarith [div_mul_cancel₀ (mass φ) u0.ne']

theorem rk_free (o : IsOpenProfile φ) (o' : IsOpenProfile φ') (f : S.Free φ) (f' : S.Free φ') (l : mass φ ≤ mass φ') (m : mass φ' < w) :
    rk (S.sections ⊓ C.K w φ') ≤ rk (S.sections ⊓ C.K w φ) := by
  have hw := S.width_pos
  refine le_of_forall_pos_le_add fun η p => ?_
  obtain ⟨ψ, a, e, k⟩ := C.exists_within o (mul_pos p hw)
  obtain ⟨ψ', a', e', k'⟩ := C.exists_within o' (mul_pos p hw)
  obtain ⟨t, t1, et⟩ := intermediate_value_Icc zero_le_one (f := (· * mass ψ)) (by fun_prop) (a := 0)
    (show min (mass ψ) (mass ψ') ∈ _ by simp [Rules.mass_nonneg, a.1, a'.1])
  have o₁ := a.isOpen.smul t1.1
  have le : t • ψ ≤ φ := fun z => (mul_le_of_le_one_left (a.1.1 z) t1.2).trans (a.le o z)
  replace et : mass (t • ψ) = _ := Rules.mass_smul.trans et
  have m' := (Rules.mass_mono a'.1 o'.profile (a'.le o')).trans_lt m
  have h1 := rk_free_of_finite (S := S) o₁ a'.isOpen ((C.bdl_K o₁ (et.trans_lt (min_lt_of_right_lt m'))).1
    (C.K_smul a.isOpen e t1 (by linarith [Rules.mass_mono a.1 o.profile (a.le o)])).1) e' (f.mono fun z p => p.trans_le (le z))
    (f'.mono fun z p => p.trans_le (a'.le o' z)) (et.trans_le (min_le_right ..)) m'
  have h2 := (le_abs_self _).trans ((abs_rk_sub_le ..).trans (dist_inf_inf S.sections (C.K w (t • ψ)) S.sections (C.K w φ)))
  rw [dist_self, dist_comm, C.dist_K_of_le o₁ o (l.trans_lt m) le, et] at h2
  have h3 : (mass φ - min (mass ψ) (mass ψ')) / w ≤ η := by rw [div_le_iff₀ hw, sub_le_comm]; exact le_min k.le (by linarith)
  linarith [rk_mono (inf_le_inf_left S.sections (C.K_anti a'.isOpen o' m (a'.le o')))]

end Background
end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/Lattice.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag Values Sheaf
open Integers (placesOver)
variable {L : Lin} [World L] {A : Set Site} {K K' V X Y : L.Sub Unit} {y m : L.SubspaceFlag} {a B κ : ℝ}

namespace Values

theorem integrates_meanOn_sub (y : L.SubspaceFlag) (V : L.Sub Unit) (τ : ℝ) :
    Integrates (fun t => rk (y t ⊓ V) - if t ≤ τ then rk V else 0) (y.meanOn V - τ * rk V) :=
  ((y.integrates_meanOn V).sub ((const τ).integrates_meanOn V)).congr (fun t => by by_cases h : t ≤ τ <;> simp [const_apply, h, rk_bot]) (by simp)

theorem meanOn_self (y : L.SubspaceFlag) (τ : ℝ) : y.meanOn (y τ) - τ * rk (y τ) = surplus y τ :=
  ((integrates_meanOn_sub y (y τ) τ).on measurableSet_Ioi fun t => by
    rcases le_or_gt t τ with h | h
    · simp [h, inf_eq_right.2 (y.antitone h)]
    · simp [h, h.not_ge, inf_eq_left.2 (y.antitone h.le)]).2.symm.trans (y.integral_above τ).2

theorem meanOn_le (z : y.mean = 0) (i : ∀ t, Indep (y t) K) (l : K ≤ V) (τ : ℝ) : y.meanOn V ≤ (1 - rk K) * surplus y τ + τ * (rk V - rk K) := by
  have := ((integrates_meanOn_sub y V τ).sub ((integrates_meanOn_sub y ⊤ τ).mul (rk K))).le ((integrates_meanOn_sub y (y τ) τ).mul (1 - rk K)) fun t => by
    split_ifs with h
    · rw [inf_eq_right.2 (y.antitone h), inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one]
      linarith [rk_sup_add_inf (y t) V, rk_mono (sup_le_sup_left l (y t)), (i t).rk_sup]
    · rw [inf_eq_left.2 (y.antitone (not_le.1 h).le), inf_top_eq]
      linarith [rk_mono (inf_le_left (a := y t) (b := V))]
  rw [meanOn_self, meanOn_top, z, rk_top, Nat.card_unique, Nat.cast_one] at this
  linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

def shareTo (F : L.Sheaf Unit) (v : L.Place) (a : ℝ) : ℝ := lenTo F v a / a

theorem integrable_shareTo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (F : L.Sheaf Unit) {v : Ω → L.Place} {a : Ω → ℝ}
    (h : Measurable v) (h' : Measurable a) : Integrable (fun x => shareTo F (v x) (a x)) μ := by
  refine .of_bound ((h.lenTo h').div h').aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rcases le_total (a x) 0 with l | l
  · simp [shareTo, lenTo_of_nonpos l]
  rw [shareTo, Real.norm_of_nonneg (div_nonneg (by simp) l)]
  exact div_le_one_of_le₀ ((lenTo_le_rk F _ l).trans (mul_le_of_le_one_left l (rk_le_one _))) l

theorem exists_depth (D : PrimeDivisors L Nat.Primes) (P : Finset Nat.Primes) (Δ : Nat.Primes → ℝ) (h : ∀ p ∈ P, 0 ≤ Δ p) : ∃ J, IsDepth D P J ∧
    ∀ c F, c * (∫ v, J v) - lenMod J F = ∑ p ∈ P, Δ p * ∫ v, (c - shareTo F v (Δ p * D.ord p v)) ∂placesOver D p := by
  induction P using Finset.cons_induction with
  | empty => exact ⟨_, .zero, by simp [lenMod]⟩
  | cons p P n ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨J, j, e⟩ := ih h.2
    obtain ⟨i, -⟩ := isDepth_ord (D := D) (p := p) (fun _ => h.1) (integrable_const _)
    refine ⟨_, (i.mono (by simp)).add (j.mono (by simp)), fun c F => ?_⟩
    rw [Finset.sum_cons, ← e, integral_add i.2 j.2, i.lenMod_add j (by simpa), mul_add, add_sub_add_comm, lenMod, ← integral_const_mul,
      ← integral_sub (i.2.const_mul c) (integrable_lenTo F i.2), Integers.integral_placesOver, ← integral_const_mul (Δ p)]
    congr 2; ext v
    rw [← mul_assoc (Δ p), mul_sub, mul_comm c, shareTo, mul_div_cancel_of_imp' fun z => by rw [z, lenTo_zero]]

variable {v : L.Place} {N N' : (Loc v a).Sub Unit}

theorem rk_sup_redAt (o : On Aᶜ N) (k : On A K) : rk (N ⊔ redAt v a K) = 1 - (1 - rk N) * (1 - rk K) := by
  linarith [rk_sup_add_inf N (redAt v a K), rk_inf_redAt o ((compl_compl A).symm ▸ k), (redAt v a).rk_eq K]

theorem exc_sup_redAt_eq_mul (o : On Aᶜ N) (o' : On Aᶜ N') (k : On A K) : exc (N ⊔ redAt v a K) (N' ⊔ redAt v a K) = exc N N' * (1 - rk K) := by
  rw [exc, exc, ← sup_sup_distrib_right, rk_sup_redAt ((On _).sup o o') k, rk_sup_redAt o' k]; ring

end Values

variable [Sheaves L] [Places L] [RampLaws L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {v : L.Place}

theorem Values.rampPairing_top : response v a y (ind ⊤) = y.mean := by
  have : (ind ⊤ : L.SubspaceFlag) = (0 : L.SubspaceFlag).shift 1 := Flag.ext fun t => by
    rw [← const_zero, shift_const, ind_apply, const_apply]; split_ifs <;> first | rfl | linarith
  simp [this, rampPairing_shift_right]

theorem Values.IsRampSubspaceMap.response_indicator_eq {ρ} (r : IsRampSubspaceMap v a B ρ) (h : C.IsMark B y) (V) :
    Motives.response v a y (ind V) = B * (1 + rk V - 2 * rk (ρ y ⊔ redAt v _ V)) := by
  have e := r.response ⊤ h.1
  rw [rampPairing_top, h.2, Lax.map_top, inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one] at e
  linear_combination r.response V h.1 + 2 * B * rk_sup_add_inf (ρ y) (redAt v _ V) - e + 2 * B * (redAt v (2 * B * a)).rk_eq V

theorem Values.IsRampSubspaceMap.excess_rampSubspace_le {ρ} (r : IsRampSubspaceMap v a B ρ) (q : 0 < B) (hm : C.IsMark B m) (h : C.IsMark B y) (k : On C.sites K) (p : 0 ≤ κ) {N}
    (l : ∀ τ ∈ Icc (-B) B, N ≤ redAt v _ (m τ) ⊔ twistAt v _ ((B - τ - κ) * a) ⊔ redAt v _ K) :
    2 * B * exc N (ρ y ⊔ redAt v _ K) ≤ (κ + rampDist₁ v a m y) * (1 - rk K) := by
  let m' := m.shift κ ⊓ const B
  have step τ : m' τ = m (τ - κ) ⊓ if τ ≤ B then ⊤ else ⊥ := by simp [m', const_apply]
  have top {τ} (l : τ ≤ -B) : m τ = ⊤ := lawSupportedIn_Ici_iff.1 (hm.1.mono fun _ k => l.trans k.1)
  have sc : m'.LawSupportedIn (Icc (-B) B) := lawSupportedIn_Icc_iff.2 ⟨by simp [step, top, p, q.le], fun t l => by simp [step, l.not_ge]⟩
  have on : m'.In (On C.sitesᶜ ·) := fun τ => by rw [step]; exact (On _).inf (hm.3 _) (by split <;> simp)
  let f (τ : Icc (-B) B) := redAt v (2 * B * a) (m' τ) ⊔ twistAt v _ ((B - τ) * a)
  have o τ : On C.sitesᶜ (f τ) := (On _).sup (on_redAt (on _)) on_twistAt
  obtain ⟨M, t⟩ := exists_limit (X := fun T : Finset _ => T.inf f) fun _ _ => Finset.inf_mono
  have h1 : M ≤ ρ m' := r.le sc fun τ h => le_of_tendsto (b := f ⟨τ, h⟩) t
    ((eventually_ge_atTop {⟨τ, h⟩}).mono fun T l => Finset.inf_le (l (Finset.mem_singleton_self _)))
  have h2 : N ≤ M ⊔ redAt v _ K := ge_of_tendsto' (t.sup_nhds tendsto_const_nhds) fun T => by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons τ T _ ih =>
      rw [Finset.inf_cons, inf_sup_redAt (o τ) ((On _).finsetInf fun τ _ => o τ) (by rwa [compl_compl])]
      refine le_inf ?_ ih
      rcases le_total (τ - κ) (-B) with n | n
      · simp [f, step, τ.2.2, top n]
      · simpa [f, step, τ.2.2, sub_sub] using l (τ - κ) ⟨n, by linarith [τ.2.2]⟩
  have le : m ≤ m' := le_inf (le_shift m p) fun t => by
    rcases le_or_gt t B with n | n
    exacts [by simp [const_apply, n], ((lawSupportedIn_Icc_iff.1 hm.1).2 t n).trans_le bot_le]
  have h3 : dist m' m ≤ κ := by
    have := dist_nonneg.trans_eq (Flag.dist_of_le (inf_le_left : m' ≤ _))
    rw [dist_comm, Flag.dist_of_le le]; simp at this; linarith
  have := sub_nonneg.2 (rk_le_one K)
  grw [excess_mono₃ (h2.trans (sup_le_sup h1 le_rfl)) le_rfl, exc_sup_redAt_eq_mul (r.on on) (r.on h.3) k, ← mul_assoc, excess_le_dist₂, r.dist_le sc h.1, rampDist₁_triangle v a m' m y, rampDist₁_le_dist, h3]

namespace Curve.IsMark
variable (h : C.IsMark B y) (p : 0 < a) (q : 0 < B)
include h p q

theorem response_ind_sup_eq_mul (k : On C.sites K) (o : On C.sitesᶜ Y) : response v a y (ind (K ⊔ Y)) = (1 - rk K) * response v a y (ind Y) := by
  obtain ⟨ρ, r⟩ := exists_ramps v p q
  have i := On.indep_compl k o
  rw [r.response_indicator_eq h, r.response_indicator_eq h, i.rk_sup, redAt_sup_indep i, sup_comm (redAt v _ K), ← sup_assoc,
    rk_sup_redAt ((On _).sup (r.on h.3) (on_redAt o)) k]
  ring

theorem abs_response_sub_response_le (V Y) : |response v a y (ind V) - response v a y (ind Y)| ≤ B * dist (redAt v (2 * B * a) V) (redAt v _ Y) := by
  obtain ⟨ρ, r⟩ := exists_ramps v p q
  have k V Y : response v a y (ind V) - response v a y (ind Y) ≤ B * dist (redAt v (2 * B * a) Y) (redAt v _ V) := by
    rw [r.response_indicator_eq h, r.response_indicator_eq h, ← mul_sub, dist_eq_two_mul_excess]; gcongr _ * ?_
    linarith [rk_le_rk_add_excess (ρ y ⊔ redAt v _ Y) (ρ y ⊔ redAt v _ V), excess_sup_sup (ρ y) (redAt v _ Y) (ρ y) (redAt v _ V), excess_self₃ (ρ y),
      (redAt v (2 * B * a)).rk_eq V, (redAt v (2 * B * a)).rk_eq Y]
  exact abs_sub_le_iff.2 ⟨dist_comm (redAt v _ Y) _ ▸ k V Y, k Y V⟩

theorem le_colength {E : ℝ} (reg : RegularPlace v) (k : On C.sites K) (bX : Bdl X) (bV : Bdl V) (l : K ≤ V)
    (H : 2 * B ≤ E ∨ ∃ m κ, C.IsMark B m ∧ 0 ≤ κ ∧ κ + rampDist₁ v a m y ≤ E ∧ ∀ τ ∈ Icc (-B) B, 0 < B - τ - κ →
      ∃ Q, On C.sites Q ∧ X ≤ m τ ⊔ Q ∧ ReductionLE v ((B - τ - κ) * a) Q K) :
    B * exc X V - (response v a y (ind (X ⊔ V)) - response v a y (ind V)) - E * (1 - rk K) ≤
      2 * B * (rk (X ⊔ V) - shareTo (sheaf X ⊔ sheaf V) v (2 * B * a)) := by
  obtain ⟨ρ, r⟩ := exists_ramps v p q
  have A : 0 < 2 * B * a := by positivity
  have c := sub_nonneg.2 (rk_le_one K)
  have e : 2 * B * exc (redAt v _ X) (ρ y ⊔ redAt v _ K) ≤ E * (1 - rk K) := by
    obtain H | ⟨m, κ, hm, κ0, e, H⟩ := H
    · refine mul_le_mul H ?_ (by simp) (by linarith)
      unfold exc
      linarith [rk_le_one (redAt v _ X ⊔ (ρ y ⊔ redAt v _ K)), rk_mono (le_sup_right (a := ρ y) (b := redAt v _ K)), (redAt v (2 * B * a)).rk_eq K]
    refine (r.excess_rampSubspace_le q hm h k κ0 fun τ t => ?_).trans (by gcongr)
    rcases le_or_gt (B - τ - κ) 0 with n | n
    · simp [twistAt_eq_top A (mul_nonpos_of_nonpos_of_nonneg n p.le)]
    obtain ⟨Q, o, s, z⟩ := H τ t n
    grw [(redAt v _).mono s, redAt_sup_indep (On.indep_compl o (hm.3 τ)).symm, z.le_sup_twistAt reg A, sup_assoc, sup_comm (twistAt ..)]
  have s : rk (redAt v (2 * B * a) X ⊔ redAt v _ V) + rk (ρ y ⊔ redAt v _ (X ⊔ V)) ≤
      rk (X ⊔ V) + rk (ρ y ⊔ redAt v _ V) + exc (redAt v _ X) (ρ y ⊔ redAt v _ K) := by
    have h1 := excess_triangle₄ (redAt v _ (X ⊔ V)) (redAt v _ X ⊔ redAt v _ V) (ρ y ⊔ redAt v _ V)
    rw [excess_of_ge₂ (a := redAt v _ (X ⊔ V)) (b := redAt v _ X ⊔ redAt v _ V) (sup_le ((redAt v _).mono le_sup_left) ((redAt v _).mono le_sup_right))] at h1
    have h2 := excess_sup_le₂ (redAt v _ X) (redAt v _ V) (ρ y ⊔ redAt v _ V)
    have h3 := excess_sup_le₂ (ρ y) (redAt v _ (X ⊔ V)) (ρ y ⊔ redAt v _ V)
    rw [excess_eq_zero₂.2 le_sup_right] at h2
    rw [excess_eq_zero₂.2 le_sup_left] at h3
    linarith [excess_mono₃ (le_refl (redAt v _ X)) (sup_le_sup_left ((redAt v _).mono l) (ρ y)), (redAt v (2 * B * a)).rk_eq (X ⊔ V),
      rk_le_rk_add_excess (ρ y ⊔ redAt v _ (X ⊔ V)) (ρ y ⊔ redAt v _ V)]
  rw [shareTo, ← reg.rk_imAt A, mul_div_cancel_left₀ _ A.ne', imAt_sup, imAt_sheaf _ _ bX, imAt_sheaf _ _ bV, r.response_indicator_eq h, r.response_indicator_eq h, exc]
  linarith [mul_le_mul_of_nonneg_left s q.le]

theorem response_estimate_one_place (reg : RegularPlace v) (k : On C.sites K') (o : On C.sitesᶜ Y) (c : ReductionLE v (2 * B * a) K K') :
    |(1 - rk K') * response v a y (ind Y) - y.meanOn (X ⊔ K)| ≤ (response v a y (ind (X ⊔ K)) - y.meanOn (X ⊔ K)) +
      2 * B * (rk (X ⊔ K) - rk (redAt v (2 * B * a) X ⊔ redAt v _ K)) + B * (2 * exc X (K' ⊔ Y) + rk (K' ⊔ Y) - rk (X ⊔ K)) := by
  have h0 := pair_le_rampPairing v a y (ind (X ⊔ K))
  rw [pair_ind] at h0
  have h1 := excess_triangle₄ (redAt v (2 * B * a) (X ⊔ K)) (redAt v _ X ⊔ redAt v _ K) (redAt v _ (K' ⊔ Y))
  rw [excess_of_ge₂ (sup_le ((redAt v _).mono le_sup_left) ((redAt v _).mono le_sup_right))] at h1
  have h2 := excess_sup_le₂ (redAt v (2 * B * a) X) (redAt v _ K) (redAt v _ (K' ⊔ Y))
  rw [excess_eq_zero₂.2 ((c.le reg (by positivity)).trans ((redAt v _).mono le_sup_left))] at h2
  have h3 : dist (redAt v (2 * B * a) (X ⊔ K)) (redAt v _ (K' ⊔ Y)) ≤
      2 * (rk (X ⊔ K) - rk (redAt v (2 * B * a) X ⊔ redAt v _ K)) + (2 * exc X (K' ⊔ Y) + rk (K' ⊔ Y) - rk (X ⊔ K)) := by
    rw [dist_eq_two_mul_excess]
    linarith [(redAt v (2 * B * a)).excess_spec_le X (K' ⊔ Y), (redAt v (2 * B * a)).rk_eq (X ⊔ K), (redAt v (2 * B * a)).rk_eq (K' ⊔ Y)]
  have h4 := abs_le.1 ((h.abs_response_sub_response_le p q _ _).trans (mul_le_mul_of_nonneg_left h3 q.le))
  rw [← h.response_ind_sup_eq_mul p q k o, abs_le]
  constructor <;> linarith

end Curve.IsMark
end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/Average.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Background.Sees
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag Values Sheaf
open Integers (placesOver PrimePlace weight_pos)
open Rules (mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {S : Background C w}
  {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ a τ H : ℝ} {l : Nat.Primes →₀ ℝ} {m : ι → PrimePlace L → L.SubspaceFlag} {X V : L.Sub Unit} {Q : ℝ → L.Sub Unit}
  {g : ι} (h : S.Sees ξ δ α l m)

def tilt (D : PrimeDivisors L Nat.Primes) (l : Nat.Primes →₀ ℝ) (s : ℝ) (m : PrimePlace L → L.SubspaceFlag) (V : L.Sub Unit) : ℝ :=
  s * (∫ ω, response ω.2 (markOrder D l s ω) (m ω) (ind V) ∂loads D l) - ht V

include h

theorem mass_lt : ∑ g, mass (α g) < w := h.probe.mass_lt (mod_cast S.width_pos)
theorem bundle_kernel_average (g) : Bdl (C.K w (α g)) := h.probe.bundle_kernel_jets h.mass_lt g
theorem small : δ ≤ 1 / 2 := by nlinarith [h.probe.small]

theorem exists_thin (g) : ∃ θ : Nat.Primes → ℝ, (∀ p, 0 ≤ θ p) ∧ ∫ ω, θ ω.1 ∂loads D l ≤ δ ^ 2 * w ∧
    ∀ p z, 0 < l p → α g z * (Real.log p / p) ≤ θ p * l p := by
  have n := (h.avg g).1
  have W : 0 ≤ ∑ p ∈ l.support, Real.log p / p := Finset.sum_nonneg fun p _ => (weight_pos p).le
  refine ⟨fun p => δ ^ 2 * w / (∑ p ∈ l.support, Real.log p / p) * (Real.log p / p) / l p, fun p => by have := n p; positivity, ?_, fun p z q => ?_⟩
  · rw [integral_loads n le_rfl (integrable_loads.2 fun _ _ => by dsimp only; exact integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl fun p m => mul_div_cancel₀ _ (Finsupp.mem_support_iff.1 m), ← Finset.mul_sum, div_mul_comm]
    exact mul_le_of_le_one_left (by positivity) (div_self_le_one _)
  · rw [div_mul_cancel₀ _ q.ne']
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (Finset.sum_pos (fun p _ => weight_pos p) ⟨p, by simp [q.ne']⟩)).2 (h.thin g z)) (weight_pos p).le

variable [Averages L]

theorem mean_eq (g) : (average D l (Real.exp ξ) (m g)).mean = 0 := by simp [mean_average (h.avg g), (h.isMark g _).2]
theorem on (g τ) : On C.sitesᶜ (average D l (Real.exp ξ) (m g) τ) := on_average (h.avg g) (fun ω => (h.isMark g ω).3) τ
theorem indep (g τ ψ) : Indep (C.K w ψ) (average D l (Real.exp ξ) (m g) τ) := On.indep_compl (C.on_K ..) (h.on g τ)

theorem average_exp_lawSupportedIn (g) : (average D l (Real.exp ξ) (m g)).LawSupportedIn (Icc (-S.top - δ ^ 2 * w) (S.top + δ ^ 2 * w)) :=
  have := le_of_abs_le h.load
  ((h.avg g).average_lawSupportedIn (.of_forall fun ω => (h.isMark g ω).1)).mono (Icc_subset_Icc (by linarith) (by linarith))

theorem surplus_low (g) (t : τ ≤ -S.top - δ ^ 2 * w) : surplus (average D l (Real.exp ξ) (m g)) τ = -τ := by
  rw [surplus_of_le ((h.average_exp_lawSupportedIn g).mono fun _ k => t.trans k.1), h.mean_eq, zero_sub]

theorem surplus_high (g) (t : S.top + δ ^ 2 * w ≤ τ) : surplus (average D l (Real.exp ξ) (m g)) τ = 0 :=
  surplus_of_ge ((h.average_exp_lawSupportedIn g).mono fun _ k => k.2.trans t)

theorem le_tilt (s : X ≤ S.sections) (z : Vanishes D {p | l p = 0} (a * Real.exp ξ) X (C.K w (α g))) (b : Bdl V) (le : C.K w (α g) ≤ V) :
    ht (X ⊓ V) - ht X + (a + S.top - δ ^ 2 * w) * Real.exp ξ * exc X V ≤
      tilt D l (Real.exp ξ) (m g) (X ⊔ V) - tilt D l (Real.exp ξ) (m g) V + 4 * δ ^ 2 * w * Real.exp ξ * (1 - rk (C.K w (α g))) := by
  have ⟨hB, A⟩ := And.intro S.bound_pos (h.avg g)
  obtain ⟨J, j, eJ⟩ := exists_depth D l.support (fun p => 2 * S.bound * (Real.exp ξ * l p)) fun p _ => by have := A.1 p; positivity
  obtain ⟨e, ie, le', cr⟩ := h.crosses g
  obtain ⟨θ, θ0, lθ, thin⟩ := h.exists_thin g
  have iθ : Integrable (fun ω => θ ω.1) (loads D l) := (IsMarks.of_prime id).integrable θ
  have iS := (integrable_const (μ := loads D l) (rk (X ⊔ V))).sub
    (integrable_shareTo (sheaf X ⊔ sheaf V) measurable_snd ((measurable_markOrder (D := D) (w := l) (Real.exp ξ)).const_mul (2 * S.bound)))
  have iR := (A.integrable (ind (X ⊔ V))).sub (A.integrable (ind V))
  have iE := (ie.const_mul (3 * S.bound)).add iθ
  have h1 := z.liouville j (disjoint_left.2 (by simp)) b le
  rw [show rk (X ⊔ V) * (∫ v, J v) - lenMod J (sheaf X ⊔ sheaf V) = Real.exp ξ * (2 * S.bound * _) from
    (eJ ..).trans (.trans (by simp only [Finset.mul_sum, Pi.sub_apply, markOrder]; exact Finset.sum_congr rfl fun p _ => by ring_nf)
      (congrArg (fun x => Real.exp ξ * (2 * S.bound * x)) (integral_loads A.1 le_rfl iS).symm))] at h1
  have h2 := integral_mono_ae (((integrable_const (S.bound * exc X V)).sub iR).sub (iE.mul_const (1 - rk (C.K w (α g))))) (iS.const_mul (2 * S.bound)) <|
    ae_loads.2 fun p lp => by
      filter_upwards [ae_loads.1 cr p lp, ae_liesOver D p, eventually_imp_distrib_left.2 (C.crossing_above (p := p))] with v cr o K3
      have u := weight_pos p
      refine (h.isMark g _).le_colength (mul_pos (mul_pos A.2 lp) o.1) hB o.regular (C.on_K ..) z.1 b le
        ((le_or_gt 1 (e (p, v))).imp (fun n => by dsimp; nlinarith [θ0 p]) fun n => ?_)
      obtain ⟨good, i, d, k⟩ := cr n
      have e0 : 0 ≤ e (p, v) := nonneg_of_mul_nonneg_right ((rampDist₁_nonneg ..).trans d) hB
      refine ⟨_, 2 * S.bound * e (p, v) + θ p, S.isMark i, add_nonneg (by positivity) (θ0 p), by dsimp [markOrder] at d ⊢; linarith, fun τ t q =>
        ⟨_, C.on_K .., s.trans (S.isSections.le i τ t), ?_⟩⟩
      convert K3 good (ξ := ξ) ((S.profiles.1 i).smul (sub_nonneg.2 t.2)) (h.probe.isOpen g) (h.probe.isShort g) (S.mass_smul_lt i (by linarith [t.1]))
        (div_pos (mul_pos q lp) u) fun z n => ⟨(h.probe.pos_mem n).1, ?_⟩ using 1
      · generalize Real.log p / p = u at *; field_simp
      · rw [← le_sub_iff_add_le', div_le_iff₀ u, Pi.smul_apply, smul_eq_mul]
        linarith [thin p z lp, mul_le_mul_of_nonneg_left (k z n) (sub_nonneg.2 t.2), mul_le_mul_of_nonneg_left t.1 (mul_nonneg e0 lp.le)]
  rw [integral_sub' ((integrable_const _).sub iR) (iE.mul_const _), integral_sub' (integrable_const _) iR, integral_sub' (A.integrable _) (A.integrable _),
    integral_const, integral_mul_const, integral_add' (ie.const_mul _) iθ, integral_const_mul, integral_const_mul, loads_real_univ A.1, smul_eq_mul] at h2
  have r := mul_nonneg A.2.le (sub_nonneg.2 (rk_le_one (C.K w (α g))))
  unfold tilt
  linarith [mul_le_mul_of_nonneg_left h2 A.2.le, mul_le_mul_of_nonneg_left le' r, mul_le_mul_of_nonneg_left lθ r,
    mul_le_mul_of_nonneg_left (neg_le_of_abs_le h.load) (mul_nonneg A.2.le (exc_nonneg X V))]

theorem tilt_sup (g) (b : Bdl V) (o : On C.sitesᶜ V) :
    tilt D l (Real.exp ξ) (m g) (C.K w (α g) ⊔ V) = (1 - rk (C.K w (α g))) * tilt D l (Real.exp ξ) (m g) V - (1 - rk V) * ht (C.K w (α g)) := by
  rw [tilt, tilt, (On.indep_compl (C.on_K ..) o).ht_sup (h.bundle_kernel_average g) b,
    integral_congr_ae ((ae_markOrder_pos (h.avg g).2).mono fun ω p => (h.isMark g ω).response_ind_sup_eq_mul p S.bound_pos (C.on_K w (α g)) o), integral_const_mul]
  ring

variable [Averages.Quotients L] [PrimeWeights]

def spread (C : Curve D Z) (w : ℕ) (ξ δ : ℝ) (α : Z → ℝ) : ℝ := ht (C.K w α) - (1 - 2 * δ ^ 2) * (w * Real.exp ξ) * (1 - rk (C.K w α))

theorem tilt_le (b : Bdl V) (le : C.K w (α g) ≤ V) (τ) : tilt D l (Real.exp ξ) (m g) V + ht (C.K w (α g)) ≤ spread C w ξ δ (α g) + Real.exp ξ *
    ((1 - rk (C.K w (α g))) * surplus (average D l (Real.exp ξ) (m g)) τ + (τ + (1 - 2 * δ ^ 2) * w) * (rk V - rk (C.K w (α g)))) := by
  have h1 := Averages.Quotients.le ((1 - 2 * δ ^ 2) * (w * Real.exp ξ)) (h.avg g) (fun ω => (h.isMark g ω).3) (by simpa using C.on_K w (α g)) (h.bundle_kernel_average g) b le
  have h2 : h0 (C.K w (α g)) ⊤ (-((1 - 2 * δ ^ 2) * (w * Real.exp ξ))) ≤ spread C w ξ δ (α g) := h0_le (isSubbundlePair_top (h.bundle_kernel_average g)) fun X b l _ => by
    unfold spread; linarith [h.probe.le_slopes (mod_cast S.width_pos) b l]
  have h3 := mul_le_mul_of_nonneg_left (Values.meanOn_le (h.mean_eq g) (fun t => (h.indep g t _).symm) le τ) (Real.exp_pos ξ).le
  unfold tilt; linarith

omit [Averages L] [Averages.Quotients L] in
theorem sum_spread_le :
    ∑ g, (spread C w ξ δ (α g) + 4 * δ ^ 2 * w * Real.exp ξ * (1 - rk (C.K w (α g)))) ≤ 9 * δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ := by
  have hw := S.width_pos
  have j := h.probe.jets (w := w) (mod_cast hw)
  simp only [spread]
  grw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, j.sum_eq, j.ht_le]
  apply le_of_eq; field_simp; ring

theorem mul_sum_excess_average_le (s : X ≤ S.sections) (z : ∀ g, Vanishes D {p | l p = 0} (a * Real.exp ξ) X (C.K w (α g)))
    (t : Trimmed (δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ) X) (τ) :
    (a - (w - S.top + τ)) * ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) ≤ 9 * δ ^ 2 * ∑ g, mass (α g) := by
  refine le_of_mul_le_mul_right (le_trans ?_ h.sum_spread_le) (Real.exp_pos ξ)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  have bY := isBundle_average (h.avg g) τ
  have b := Bdl.sup (h.bundle_kernel_average g) bY
  have h1 := h.le_tilt s (z g) b le_sup_left
  have h2 := h.tilt_le (Bdl.sup t.1 b) (le_sup_of_le_right le_sup_left) τ
  have h3 := (t.mono (H' := δ ^ 2 * w * Real.exp ξ) (by grw [h.mass_lt])).ht_sub_ht_inf_le_mul_exc b
  have h4 := mul_le_mul_of_nonneg_left (h.probe.le_slopes (mod_cast S.width_pos) (h.bundle_kernel_average g) le_rfl) (rk_nonneg (average D l (Real.exp ξ) (m g) τ))
  rw [h.tilt_sup g bY (h.on g τ), tilt.eq_1 _ _ _ _ (average D l _ _ τ), integral_rampPairing_step (h.avg g), mul_add,
    mul_div_cancel₀ _ (Real.exp_ne_zero ξ)] at h1
  rw [← meanOn_self] at h2
  simp only [exc, (h.indep g τ _).rk_sup] at h1 h3 ⊢
  unfold spread at *; linarith

theorem below (s : X ≤ S.sections) (z : S.Deep ξ δ α l τ X) (t : Trimmed (δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ) X) :
    w * ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) ≤ 18 * δ * ∑ g, mass (α g) := by
  have p := h.pos
  have n : 0 ≤ ∑ g, exc X (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) := Finset.sum_nonneg (by simp)
  refine le_of_mul_le_mul_left ?_ p
  linarith [h.mul_sum_excess_average_le s z t (τ - δ * w), mul_le_mul_of_nonneg_left h.small (mul_nonneg (mul_pos p S.width_pos).le n)]

theorem rk_le (s : X ≤ S.sections) (z : S.Deep ξ δ α l τ X) (t : ht X ≤ δ * (∑ g, mass (α g)) * Real.exp ξ) :
    w * rk X ≤ meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ + 7 * δ * w := by
  have ⟨hw, μ, p⟩ := And.intro S.width_pos (And.intro h.probe.mass_pos h.pos)
  have j := h.probe.jets (w := w) (mod_cast hw)
  obtain ⟨Y, y, c⟩ := j.count (z j.nonempty.some).1
  have k g : ht (Y g ⊓ C.K w (α g)) - ht (Y g) ≤ Real.exp ξ / w * (mass (α g) * surplus (average D l (Real.exp ξ) (m g)) τ) +
      (spread C w ξ δ (α g) + 4 * δ ^ 2 * w * Real.exp ξ * (1 - rk (C.K w (α g)))) := by
    have h1 := h.le_tilt ((y g).2.trans s) ((z g).of_le (y g).1 (y g).2) (h.bundle_kernel_average g) le_rfl
    have h2 := h.tilt_le (Bdl.sup (y g).1 (h.bundle_kernel_average g)) le_sup_right τ
    have h3 := h.tilt_sup g Bdl.bot (On _).bot
    have e : (ind ⊥ : L.SubspaceFlag) = 0 := Flag.ext fun t => by rw [← const_zero, const_apply]; simp [ind_apply]
    simp [tilt.eq_1 _ _ _ _ ⊥, e, rk_bot] at h3
    rw [div_mul_comm, mul_div_right_comm, ← h.probe.one_sub_rank_eq_mass_div h.mass_lt]
    unfold exc at *; linarith
  grw [Finset.sum_le_sum fun g _ => k g, Finset.sum_add_distrib, h.sum_spread_le, ← Finset.mul_sum, t] at c
  rw [show ∑ g, mass (α g) * surplus (average D l (Real.exp ξ) (m g)) τ = meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ * _ from
    (div_mul_cancel₀ _ μ.ne').symm] at c
  field_simp at c
  linarith [mul_le_mul_of_nonneg_left h.small (mul_pos p hw).le]

end GaussianFoundations.Motives.Background.Sees
end
end

-- Motives/PolynomialValues/AverageSteps.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Background
end GaussianFoundations.Motives.Background
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Background
open Filter Topology MeasureTheory Places Set Values
open Integers (PrimePlace)
open Rules (mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {S : Background C w}
  {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ δ τ H : ℝ} {l : Nat.Primes →₀ ℝ} {m : ι → PrimePlace L → L.SubspaceFlag} {Q : ℝ → L.Sub Unit}

theorem GaussianFoundations.Motives.Background.IsChain.bundle_sections_inf_chain (c : S.IsChain H δ Q) (t : τ ∈ Icc (-S.top) S.top) : Bdl (S.sections ⊓ Q τ) := Bdl.inf S.isSections.bdl (c.ht_le τ t).1

theorem GaussianFoundations.Motives.Background.IsChain.antitone_trim (c : S.IsChain H δ Q) : AntitoneOn (fun τ => trim H (S.sections ⊓ Q τ)) (Icc (-S.top) S.top) :=
  fun _ a _ b l => trim_mono (c.bundle_sections_inf_chain b) (c.bundle_sections_inf_chain a) (inf_le_inf_left _ (c.antitone a b l)) H

omit [Sheaves L] [Places L] in
theorem GaussianFoundations.Motives.Values.intervalIntegrable_dist {X Y : ℝ → L.Sub Unit} {a b : ℝ} (l : a ≤ b) (x : AntitoneOn X (Icc a b))
    (y : AntitoneOn Y (Icc a b)) : IntervalIntegrable (fun t => dist (X t) (Y t)) volume a b := by
  have i {X : ℝ → L.Sub Unit} (x : AntitoneOn X (Icc a b)) : IntervalIntegrable (fun t => rk (X t)) volume a b :=
    AntitoneOn.intervalIntegrable (uIcc_of_le l ▸ rk_strictMono.monotone.comp_antitoneOn x)
  simpa only [dist_eq_rk, Pi.sup_apply, Pi.inf_apply] using (i (x.sup y)).sub (i (x.inf y))

omit [Sheaves L] [Places L] in
theorem GaussianFoundations.Motives.Values.dist_sup_left (K X Y : L.Sub Unit) : dist (K ⊔ X) (K ⊔ Y) = 2 * exc X (K ⊔ Y) + rk (K ⊔ Y) - rk K - exc X K := by
  rw [dist_eq_two_mul_excess, exc, exc, exc, ← sup_sup_distrib_left, sup_left_comm, sup_comm X K]; ring

namespace GaussianFoundations.Motives.Background.Sees
end GaussianFoundations.Motives.Background.Sees
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Background GaussianFoundations.Motives.Background.Sees
variable [PrimeWeights] (h : S.Sees ξ δ α l m) (c : S.IsChain H δ Q) (z : ∀ τ ∈ Icc (-S.top) S.top, S.Deep ξ δ α l τ (Q τ))
  (far : H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ)
include h c z far

theorem GaussianFoundations.Motives.Background.Sees.ladder : Ladder D {p | l p = 0} (fun g => C.K w (α g)) S.sections Q (fun τ => trim H (S.sections ⊓ Q τ)) w (Real.exp ξ)
    ((∑ g, mass (α g)) / w) (3 * δ ^ 2) (-S.top) S.top := by
  have ⟨hw, hH⟩ := And.intro S.width_pos c.pos
  have e : H ≤ 3 * δ ^ 2 * (w * Real.exp ξ * ((∑ g, mass (α g)) / w)) := by field_simp; linarith
  refine ⟨h.probe.jets (mod_cast hw), hw, by linarith [S.two_top_lt], c.antitone, fun τ t => (c.ht_le τ t).2.trans (le_trans ?_ e), c.le_rk,
    fun τ t g => (z τ t g).mono le_rfl (by gcongr; nlinarith), fun τ t => trim_le (c.bundle_sections_inf_chain t) _, fun τ t => (trimmed_trim (c.bundle_sections_inf_chain t) _).mono e,
    fun τ t => le_of_mul_le_mul_left ?_ hH⟩
  · nlinarith [h.probe.small]
  · linarith [rk_sub_trim_le (c.bundle_sections_inf_chain t) H, ht_inf_le S.isSections.bdl (c.ht_le τ t).1, (c.ht_le τ t).2, S.isSections.ht_le, c.cost_le,
      mul_nonneg (sq_nonneg δ) hH.le]

variable [Averages L] [Averages.Quotients L]

theorem GaussianFoundations.Motives.Background.Sees.below_trim (t : τ ∈ Icc (-S.top) S.top) :
    w * ∑ g, exc (trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) ≤ 18 * δ * ∑ g, mass (α g) :=
  have ⟨k, s⟩ := And.intro (trimmed_trim (c.bundle_sections_inf_chain t) H) (le_inf_iff.1 (trim_le (c.bundle_sections_inf_chain t) H))
  h.below s.1 (fun g => (z τ t g).of_le k.1 s.2) (k.mono far)

omit c z far [PrimeWeights] [Averages.Quotients L] in
theorem GaussianFoundations.Motives.Background.Sees.rk_sup (g τ) : w * (rk (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) - rk (C.K w (α g))) = mass (α g) * rk (average D l (Real.exp ξ) (m g) τ) := by
  rw [(h.indep g τ _).rk_sup, ← (eq_div_iff S.width_pos.ne').1 (h.probe.one_sub_rank_eq_mass_div h.mass_lt g)]; ring

theorem GaussianFoundations.Motives.Background.Sees.le_rk (t : τ ∈ Icc (-S.top) S.top) :
    meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ ≤ w * rk (trim H (S.sections ⊓ Q τ)) + 60 * δ * w := by
  have ⟨hw, μ, p⟩ := And.intro S.width_pos (And.intro h.probe.mass_pos h.pos)
  have lad := h.ladder c z far
  have pw := mul_pos p hw
  have sm := mul_le_mul_of_nonneg_left h.small pw.le
  have d := lad.drop (fun τ => (∑ g, mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (τ - 2 * δ * w)) / ∑ g, mass (α g)) (c := 18 * δ ^ 2) p
    (by positivity) (fun x hx y _ le near => by
      have k g := calc (y - x) * (w * exc (trim H (S.sections ⊓ Q x)) (C.K w (α g)))
        _ ≤ mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (x - 2 * δ * w) - mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (y - 2 * δ * w) +
            (y - x) * (w * exc (trim H (S.sections ⊓ Q x)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (x - δ * w))) := by
          have ⟨_, _⟩ := And.intro (sub_nonneg.2 le) (h.probe.mass_nonneg g)
          grw [excess_triangle₄ _ (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (x - δ * w)) (C.K w (α g)), excess_of_ge₂ le_sup_left, mul_add (w : ℝ), h.rk_sup,
            ← mul_sub, ← le_surplus_sub _ (by linarith), sub_sub_sub_cancel_right, rk_mono (Flag.step_le _ (by linarith : y - 2 * δ * w ≤ x - δ * w))]
          linarith
      have := Finset.sum_le_sum (s := .univ) fun g _ => k g
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this
      have e := mul_le_mul near (h.below_trim c z far hx) (mul_nonneg hw.le (Finset.sum_nonneg (by simp))) pw.le
      rw [div_div_eq_mul_div, ← mul_div_assoc, ← sub_div, div_add' _ _ _ μ.ne']; gcongr ?_ / _; linarith)
    ⟨le_rfl, t.1.trans t.2⟩ t t.1
  have e : meanAbove α (fun g => average D l (Real.exp ξ) (m g)) τ ≤ (∑ g, mass (α g) * surplus (average D l (Real.exp ξ) (m g)) (τ - 2 * δ * w)) / _ :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (surplus_anti _ (by linarith)) (h.probe.mass_nonneg g)) μ.le
  simp only [h.surplus_low (τ := -S.top - 2 * δ * w) _ (by linarith)] at d
  rw [← Finset.sum_mul, mul_div_cancel_left₀ _ μ.ne', show (18 * δ ^ 2 + 6 * (3 * δ ^ 2)) * (δ⁻¹ + 1) = 36 * (δ + δ ^ 2) by field_simp; ring] at d
  linarith [lad.le_rk' ⟨le_rfl, t.1.trans t.2⟩, S.isSections.le_rk]

theorem GaussianFoundations.Motives.Background.Sees.values : ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) ≤
    80 * δ * ∑ g, mass (α g) := by
  have ⟨hw, μ, p⟩ := And.intro S.width_pos (And.intro h.probe.mass_pos h.pos)
  have lad := h.ladder c z far
  have pw := mul_pos p hw
  have sm := mul_le_mul_of_nonneg_left h.small pw.le
  have le : -S.top ≤ S.top := neg_le_self S.top_nonneg
  have I {f : ℝ → ℝ} {x y} (a : AntitoneOn f (Icc (-S.top) S.top)) (hx : x ∈ Icc (-S.top) S.top) (hy : y ∈ Icc (-S.top) S.top) :
    IntervalIntegrable f volume x y := (a.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have ⟨m0, m1⟩ := And.intro (left_mem_Icc.2 le) (right_mem_Icc.2 le)
  let v τ := ∑ g, exc (trim H (S.sections ⊓ Q τ)) (C.K w (α g))
  have av : AntitoneOn v _ := fun _ a _ b l => Finset.sum_le_sum fun g _ => excess_mono₃ (c.antitone_trim a b l) le_rfl
  have R := lad.jets.rank_pos
  have d := lad.drop (fun τ => ((∫ x in τ..S.top, v x) + δ * w * v τ) / ((∑ g, mass (α g)) / w)) p (c := 0) le_rfl (fun x hx y hy le near => by
    have := intervalIntegral.integral_mono_on (f := fun _ => v y) le (by simp) (I av hx hy) fun _ k => av (Icc_subset_Icc hx.1 hy.2 k) hy k.2
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [zero_mul, add_zero, ← sub_div, ← mul_div_assoc, ← intervalIntegral.integral_add_adjacent_intervals (I av hx hy) (I av hy m1)]
    gcongr ?_ / _
    change _ * v x ≤ _
    linarith [mul_le_mul_of_nonneg_left near (sub_nonneg.2 (av hx hy le))]) m0 m1 le
  rw [← sub_div, intervalIntegral.integral_same, show (0 + 6 * (3 * δ ^ 2)) * (δ⁻¹ + 1) = 18 * (δ + δ ^ 2) by field_simp; ring] at d
  replace d := (le_div_iff₀ R).1 (le_trans (by linarith [lad.le_rk' m0, S.isSections.le_rk, lad.rk_last le]) (sub_le_iff_le_add.2 d) : S.top - 37 * δ * w ≤ _)
  have iY g (s : ℝ) : IntervalIntegrable (fun τ => rk (average D l (Real.exp ξ) (m g) (τ - s))) volume (-S.top) S.top :=
    Antitone.intervalIntegrable fun _ _ l => antitone_rk _ (by linarith)
  let f g τ := (1 - rk (C.K w (α g))) * (2 * rk (average D l (Real.exp ξ) (m g) (τ - δ * w)) - rk (average D l (Real.exp ξ) (m g) (τ - 0)))
  have iF g : IntervalIntegrable (f g) volume (-S.top) S.top := (((iY g _).const_mul 2).sub (iY g _)).const_mul _
  have iD g := intervalIntegrable_dist le ((antitoneOn_const (c := C.K w (α g))).sup c.antitone_trim)
    ((antitoneOn_const (c := C.K w (α g))).sup ((average D l (Real.exp ξ) (m g)).antitone.antitoneOn _))
  have iS := IntervalIntegrable.sum .univ fun g _ => (iD g).sub (iF g)
  rw [Finset.sum_fn] at iS
  have h1 := intervalIntegral.integral_mono_on (g := fun _ => 2 * (18 * δ * (∑ g, mass (α g)) / w)) le (iS.add (I av m0 m1)) (by simp) fun τ t => by
    grw [← (le_div_iff₀' hw).2 (h.below_trim c z far t), ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have h1 := excess_triangle₄ (trim H (S.sections ⊓ Q τ)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) (τ - δ * w)) (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ)
    rw [excess_of_ge₂ (sup_le_sup_left (Flag.antitone _ (sub_le_self τ pw.le)) _)] at h1
    simp only [Pi.sup_apply, f, dist_sup_left, sub_zero, (h.indep g _ _).rk_sup] at h1 ⊢
    linarith
  rw [intervalIntegral.integral_add iS (I av m0 m1), intervalIntegral.integral_finsetSum fun g _ => (iD g).sub (iF g),
    Finset.sum_congr rfl fun g _ => intervalIntegral.integral_sub (iD g) (iF g), Finset.sum_sub_distrib, intervalIntegral.integral_const, smul_eq_mul] at h1
  have h2 : ∑ g, ∫ τ in -S.top..S.top, f g τ ≤ (∑ g, mass (α g)) / w * (S.top + 3 * δ * w) := by
    rw [← lad.jets.sum_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub ((iY g _).const_mul 2) (iY g _), intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_comp_sub_right fun τ => rk (average D l (Real.exp ξ) (m g) τ), integral_rk, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (rk_le_one _))
    have n : 0 ≤ δ ^ 2 * w := by positivity
    linarith [h.surplus_low (τ := -S.top - δ * w) g (by linarith), surplus_nonneg (average D l (Real.exp ξ) (m g)) (S.top - δ * w), h.surplus_low g le_rfl,
      h.surplus_high g le_rfl, surplus_le_add (average D l (Real.exp ξ) (m g)) (sub_le_self (-S.top) n),
      surplus_le_add (average D l (Real.exp ξ) (m g)) (le_add_of_nonneg_right (a := S.top) n)]
  have v0 : 0 ≤ δ * w * v S.top := mul_nonneg pw.le (Finset.sum_nonneg (by simp))
  have v1 : δ * w * v (-S.top) ≤ _ := mul_le_mul_of_nonneg_left (lad.jets.sum_excess_kernel_le_bound _) pw.le
  rw [← div_mul_cancel₀ (∑ g, mass (α g)) hw.ne']
  simp only [Pi.sup_apply, mul_div_assoc] at h1
  linarith [mul_lt_mul_of_pos_left S.two_top_lt (mul_pos p R), mul_pos pw R]

end
end
end
end

-- Motives/PolynomialValues/LowMembers.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Metric
open Integers (placesOver PrimePlace)
open Rules (IsOpenProfile mass comass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {w : ℕ} {U : Set Z} {h r η δ : ℝ}

def primeWeightsAtThickness (h : ℝ) (P : Finset Nat.Primes) : Nat.Primes →₀ ℝ := .indicator P fun p _ => h * (Real.log p / p)

namespace Values
variable {P : Finset Nat.Primes}

theorem primeWeightsAtThickness_of_mem {p} (m : p ∈ P) : primeWeightsAtThickness h P p = h * (Real.log p / p) := Finsupp.indicator_of_mem m _

theorem primeWeightsAtThickness_mem (q : 0 ≤ h) (p : Nat.Primes) : primeWeightsAtThickness h P p ∈ Icc 0 (h * (Real.log p / p)) := by
  have : 0 ≤ h * (Real.log p / p) := by positivity
  by_cases m : p ∈ P
  exacts [by simpa [primeWeightsAtThickness_of_mem m], by simpa [primeWeightsAtThickness, Finsupp.indicator_of_notMem m]]

theorem support_primeWeightsAtThickness : (primeWeightsAtThickness h P).support ⊆ P := Finsupp.support_indicator_subset ..

theorem degree_primeWeightsAtThickness : (primeWeightsAtThickness h P).degree = h * ∑ p ∈ P, Real.log p / p := by
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun _ => primeWeightsAtThickness_of_mem]
  exact Finset.sum_subset support_primeWeightsAtThickness (by simp)

theorem integral_loss_le {f : PrimePlace L → ℝ} (q : 0 < h) (n : ∀ ω, 0 ≤ f ω) (i : ∀ p, Integrable (fun v => f (p, v) / h) (placesOver D p))
    (s : ∀ ω, 0 < f ω → ω.1 ∈ P) (P' : Finset Nat.Primes) :
    ∫ ω, (1 - f ω / h) ∂loads D (primeWeightsAtThickness h P) ≤ (primeWeightsAtThickness h P).degree - ∑ p ∈ P', Real.log p / p * ∫ v, f (p, v) ∂placesOver D p := by
  have nn p := (primeWeightsAtThickness_mem (P := P) q.le p).1
  replace i : Integrable (f · / h) (loads D (primeWeightsAtThickness h P)) := integrable_loads.2 fun p _ => i p
  rw [integral_sub (integrable_const _) i, integral_const, loads_real_univ nn, smul_eq_mul, mul_one, integral_loads nn support_primeWeightsAtThickness i]
  refine sub_le_sub_left (le_of_le_of_eq (sum_le_hasSum (L := .unconditional _) _ (fun p _ => mul_nonneg (by positivity) (integral_nonneg fun _ => n _))
    (hasSum_sum_of_ne_finset_zero (s := P) fun p m => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v =>
      le_antisymm (not_lt.1 fun a => m (s (p, v) a)) (n _))))) (Finset.sum_congr rfl fun p m => ?_)) _
  rw [primeWeightsAtThickness_of_mem m, integral_div, mul_comm h, mul_assoc, mul_div_cancel₀ _ q.ne']

end Values

namespace Curve
variable (C : Curve D Z)

theorem exists_fill (o : IsOpen U) (b : Bornology.IsBounded U) (q : 0 < h) (hr : 0 < r) (p : 0 < η) : ∃ (n : ℕ) (ψ : Fin n → Z → ℝ) (c : Fin n → Z),
    C.Profiles ψ ∧ ∑ i, mass (ψ i) ∈ Icc (volume.real U * h - η) (volume.real U * h) ∧ ∀ i z, 0 < ψ i z → ψ i z ≤ h ∧ z ∈ U ∧ dist z (c i) < r := by
  choose ρ hρ null using fun z : Z => exists_null_frontier_thickening volume {z} hr
  simp only [thickening_singleton] at null
  obtain ⟨T, -, fin, cover⟩ := b.isCompact_closure.elim_finite_subcover_image (b := univ) (c := fun z => ball z (ρ z)) (fun _ _ => isOpen_ball)
    fun z _ => mem_biUnion (mem_univ z) (mem_ball_self (hρ z).1)
  obtain ⟨n, c, rfl⟩ := fin.fin_embedding
  let V (i : Fin n) := U ∩ ball (c i) (ρ (c i)) ∩ ⋂ j ∈ Iio i, (closure (ball (c j) (ρ (c j))))ᶜ
  have oV i : IsOpen (V i) := (o.inter isOpen_ball).inter ((toFinite _).isOpen_biInter fun _ _ => isClosed_closure.isOpen_compl)
  have dis : Pairwise (Function.onFun Disjoint V) := (pairwise_disjoint_on _).2 fun i j l => disjoint_left.2 fun z a b =>
    mem_iInter₂.1 b.2 i l (subset_closure a.1.2)
  have vol : ∑ i, volume.real (V i) = volume.real U := by
    rw [← measureReal_iUnion_fintype dis (fun i => (oV i).measurableSet) fun i => (b.subset (show V i ⊆ U from fun _ m => m.1.1)).measure_lt_top.ne]
    refine measureReal_congr ((ae_all_iff.2 fun i => compl_mem_ae_iff.2 (null (c i))).mono fun z f =>
      ⟨fun m => (mem_iUnion.1 m).elim fun _ m => m.1.1, fun m => ?_⟩)
    obtain ⟨i, k, min⟩ := wellFounded_lt.has_min {i | z ∈ ball (c i) (ρ (c i))} (by simpa [Set.Nonempty] using cover (subset_closure m))
    exact mem_iUnion.2 ⟨i, ⟨m, k⟩, mem_iInter₂.2 fun j l a => f j ⟨a, fun b => min j (interior_subset b :) l⟩⟩
  obtain ⟨B, bound⟩ := b.isCompact_closure.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  have pV i : IsOpenProfile (constIndicatorProfile h (V i)) := Local.isOpenProfile_constIndicatorProfile_Icc q.le (oV i) fun z m => abs_le.1 (bound z (subset_closure m.1.1))
  have mV : ∑ i, mass (constIndicatorProfile h (V i)) = volume.real U * h := by
    simp only [mass, constIndicatorProfile, integral_indicator_const _ (oV _).measurableSet, ← vol, Finset.sum_mul, smul_eq_mul]
  obtain ⟨e, e0, le⟩ := exists_pos_mul_lt p n
  choose ψ a f m using fun i => C.exists_within (pV i) e0
  have mem {i z} (p : 0 < ψ i z) : z ∈ V i := mem_of_indicator_ne_zero (p.trans_le ((a i).le (pV i) z)).ne'
  refine ⟨n, ψ, c, ⟨fun i => (a i).isOpen, f, fun p p' => dis.eq (not_disjoint_iff.2 ⟨_, mem p, mem p'⟩)⟩,
    ⟨le_trans ?_ (Finset.sum_le_sum fun i _ => (m i).le), mV ▸ Finset.sum_le_sum fun i _ => Rules.mass_mono (a i).1 (pV i).profile ((a i).le (pV i))⟩,
    fun i z p => ⟨((a i).le (pV i) z).trans (indicator_of_mem (mem p) _).le, (mem p).1.1, lt_trans (mem p).1.2 (hρ _).2⟩⟩
  rw [Finset.sum_sub_distrib, mV, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; linarith

structure IsAsymptoticallyHeightZero₂ (x : Z → L.SubspaceFlag) : Prop where
  uniformContinuous : UniformContinuous x
  low (z) : ∀ η > 0, ∀ᶠ t in atTop, ∃ m, C.IsMark 1 m ∧ dist m (x (z * Z.real (-t))) ≤ η ∧ ∀ τ, Bdl (m τ) ∧ ht (m τ) ≤ η

structure Matches (x : Z → L.SubspaceFlag) (z : Z) (l : Nat.Primes →₀ ℝ) (s η : ℝ) (m : PrimePlace L → L.SubspaceFlag) : Prop where
  marks : IsMarks D m
  isMark (ω) : C.IsMark 1 (m ω)
  near : ∃ e, Integrable e (loads D l) ∧ ∫ ω, e ω ∂loads D l ≤ η ∧
    ∀ᵐ ω ∂loads D l, rampDist₁ ω.2 (markOrder D l s ω) (x (z * (C.frob ω)⁻¹)) (m ω) ≤ e ω

variable {C} [Averages L] {x : Z → L.SubspaceFlag}

theorem IsAsymptoticallyHeightZero₂.exists_background (F : C.IsAsymptoticallyHeightZero₂ x) (o : IsOpen U) (b : Bornology.IsBounded U) (q : 0 < h) (p : 0 < δ) (wide : 2 * (volume.real U * h) < w) :
    ∃ κ > 0, ∀ H > 0, ∀ T : Finset Z, ∀ᶠ t in atTop, ∃ S : Background C w, S.cost ≤ H ∧ S.top ∈ Icc (volume.real U * h - δ ^ 2 * w) (volume.real U * h) ∧
      ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (z : ι → Z) (ξ P m), C.IsLocalizedTestProfile ξ (δ ^ 2) α → (∀ g, z g ∈ T) → (∀ g y, α g y ≤ κ) →
        (∀ g y, 0 < α g y → dist (y * (z g)⁻¹) 1 ≤ κ) → (∀ g ω, z g * (C.frob ω)⁻¹ * Z.real t ∈ U → ω.1 ∈ P) →
        (primeWeightsAtThickness h P).degree ≤ volume.real U * h + δ ^ 2 * w / 8 → (∀ g, C.Matches x (z g) (primeWeightsAtThickness h P) (Real.exp ξ) (δ ^ 2 * w / 2) (m g)) →
          S.Sees ξ δ α (primeWeightsAtThickness h P) m := by
  have hw : (0 : ℝ) < w := lt_of_le_of_lt (by positivity) wide
  have e8 : 0 < δ ^ 2 * w / 8 := by positivity
  have e16 : 0 < δ ^ 2 / 16 := by positivity
  obtain ⟨r, r0, uc⟩ := Metric.uniformContinuous_iff.1 F.1 _ e16
  obtain ⟨n, ψ, c, pr, ms, sup⟩ := C.exists_fill o b q r0 e8
  obtain ⟨f, pf, cf, mf, κ, κ0, inner⟩ := pr.exists_inner e8
  have at1 {u i} (k : ∀ z, dist z 1 ≤ κ → f u + κ ≤ ψ i (z * u⁻¹)) : f u < ψ i u⁻¹ := by simpa using (lt_add_of_pos_right _ κ0).trans_le (k 1 (by simpa using κ0.le))
  have fh u : f u / h ≤ 1 := (div_le_one q).2 <| (le_or_gt (f u) 0).elim (·.trans q.le) fun p =>
    (inner u p).elim fun i k => (at1 k).le.trans (sup i _ (p.trans (at1 k))).1
  refine ⟨min κ (δ ^ 2 * h), by positivity, fun H hH T => ?_⟩
  let cost (a b : ℝ) := ∑ i, 2 * 1 * (w * (a * comass (ψ i)) + 2 * 1 * (a * (C.energy (ψ i)).toReal) + mass (ψ i) * b) / w
  obtain ⟨η, lt, η0, η1⟩ := ((((by fun_prop : Continuous (cost 0)).tendsto 0).eventually_lt_const (u := H) (by simpa [cost])).filter_mono nhdsWithin_le_nhds
    |>.and (Ioc_mem_nhdsGT e16)).exists
  obtain ⟨G, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  obtain ⟨B, bound⟩ := b.isCompact_closure.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  filter_upwards [T.eventually_all.2 fun z _ => eventually_gt_atTop (G + B - Z.pos z),
    (((by fun_prop : Continuous (cost · η)).tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero).eventually_le_const lt,
    eventually_all.2 fun i => F.2 (c i) η η0, T.eventually_all.2 fun z _ =>
      C.eventually_primes (pf.shift z) (cf.comp (continuous_mul_const _)) (mf.trans_eq (Rules.mass_shift z).symm)] with t late lc mk primes
  choose mk isMark near low using mk
  refine ⟨⟨Fin n, 1, fun i => Z.shift (Z.real (-t)) (ψ i), mk, η, one_pos, ⟨fun i => (pr.1 i).shift _, fun i => by
    have := pr.2 i; rw [C.energy_shift (pr.1 i)]; finiteness, pr.3⟩, isMark, low, by simp only [Rules.mass_shift]; linarith [ms.2]⟩, ?_, ?_, ?_⟩
  · simpa only [Background.cost, Rules.mass_shift, Rules.comass_shift, C.energy_shift (pr.1 _), Z.exp_real, ENNReal.toReal_ofReal_mul _ _ (Real.exp_pos _).le] using! lc
  · simp only [Background.top, Rules.mass_shift, one_mul]; exact ⟨by linarith [ms.1], ms.2⟩
  intro ι _ α z ξ P m probe mT thin small all deg mt
  have nn p := (primeWeightsAtThickness_mem (P := P) q.le p).1
  have dw : (primeWeightsAtThickness h P).degree ≤ w := by nlinarith [probe.small]
  let loss g (ω : PrimePlace L) := 1 - Z.shift (z g) f (Z.real (-t) * C.frob ω) / h
  have iF g p := (C.integrable_frob (pf.shift (z g)) (cf.comp (continuous_mul_const _)) (Z.real (-t)) p).div_const h
  have iL g : Integrable (loss g) (loads D (primeWeightsAtThickness h P)) := (integrable_const _).sub (integrable_loads.2 fun p _ => iF g p)
  have sL g : ∫ ω, loss g ω ∂loads D (primeWeightsAtThickness h P) ≤ (primeWeightsAtThickness h P).degree - (∑ i, mass (ψ i) - δ ^ 2 * w / 8) := by
    obtain ⟨P', -, le⟩ := primes _ (mT g)
    refine (integral_loss_le (f := fun ω => Z.shift (z g) f (Z.real (-t) * C.frob ω)) q (fun _ => pf.1 _) (iF g) (fun ω a => all g ω ?_) P').trans
      (sub_le_sub_left le _)
    obtain ⟨i, k⟩ := inner _ a
    simpa [Z.real_neg, mul_assoc] using (sup i _ (a.trans (at1 k))).2.1
  have : Nonempty ι := by by_contra! n; simpa using probe.mass_pos
  refine ⟨p, probe, fun g => ⟨nn, Real.exp_pos _, (mt g).1⟩, fun g => (mt g).2, ?_, fun g y => ?_, fun g => ?_⟩
  · have := (integral_nonneg fun _ => sub_nonneg.2 (fh _)).trans (sL this.some)
    simp only [Background.top, Rules.mass_shift, one_mul, abs_le]; constructor <;> linarith [ms.1]
  · grw [(thin g y).trans (min_le_right ..), Finset.sum_le_sum_of_subset_of_nonneg (support_primeWeightsAtThickness (h := h) (P := P)) fun _ _ _ => by positivity, mul_assoc,
      ← degree_primeWeightsAtThickness, dw]
  obtain ⟨e, ie, le, ae⟩ := (mt g).3
  refine ⟨fun ω => loss g ω + e ω + δ ^ 2 / 8, ((iL g).add ie).add (integrable_const _), ?_, ?_⟩
  · rw [integral_add (by exact (iL g).add ie) (integrable_const _), integral_add (iL g) ie, integral_const, loads_real_univ nn, smul_eq_mul, one_mul]
    linarith [sL g, ms.1, mul_le_mul_of_nonneg_left dw (sq_nonneg δ)]
  filter_upwards [ae] with ω d lt
  have e0 := (rampDist₁_nonneg ..).trans d
  have l0 : 0 ≤ loss g ω := sub_nonneg.2 (fh _)
  have a : 0 < Z.shift (z g) f (Z.real (-t) * C.frob ω) := (div_pos_iff_of_pos_right q).1 (by dsimp only [loss] at lt; linarith)
  obtain ⟨i, k⟩ := inner _ a
  obtain ⟨-, mU, nr⟩ := sup i _ (a.trans (at1 k))
  refine ⟨by_contra fun n => ?_, i, ?_, fun y n => ?_⟩
  · have := le_of_abs_le (bound _ (subset_closure mU))
    simp only [Z.pos_inv, Z.pos_mul, Z.pos_real, C.pos_frob] at this
    linarith [good ⟨_, n, rfl⟩, late _ (mT g)]
  · rw [← dist_mul_right _ _ (Z.real (-t)), dist_comm, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_right] at nr
    grw [rampDist₁_triangle _ _ _ (x (z g * (C.frob ω)⁻¹)), d, rampDist₁_le_dist, dist_triangle _ (x (c i * Z.real (-t))), uc nr]
    linarith [near i]
  · have k := k _ ((small g y n).trans (min_le_left ..))
    rw [mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel_right, ← mul_assoc] at k
    refine (mul_le_mul_of_nonneg_left (primeWeightsAtThickness_mem q.le _).2 (sub_pos.2 lt).le).trans ?_
    rw [← mul_assoc, mul_comm]; gcongr
    exact ((le_div_iff₀ q).1 (by dsimp only [loss, Flow.shift]; linarith)).trans ((le_add_of_nonneg_right κ0.le).trans k)

end Curve
end GaussianFoundations.Motives
end
end

-- Motives/PolynomialValues/CodesAsValues.lean
section
noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values GaussianFoundations.Flag
open Integers (placesOver PrimePlace primesIn window)
open Rules (mass)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {w : ℕ} {h ℓ δ δ' H b s : ℝ}

theorem Values.loads_primeWeightsAtThickness (q : 0 ≤ h) (ℓ P) : loads D (primeWeightsAtThickness h (primesIn ℓ P)) = ENNReal.ofReal h • window D ℓ P := by
  ext S m
  rw [loads_eq support_primeWeightsAtThickness, Measure.finsetSum_apply, Measure.smul_apply, Integers.window_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p k => ?_
  rw [Measure.smul_apply, Measure.map_apply measurable_prodMk_left m, primeWeightsAtThickness_of_mem k, ← mul_assoc, ← ENNReal.ofReal_mul q]; rfl

theorem Background.Sees.mono {S : Background C w} {ι : Type} [Fintype ι] {α : ι → Z → ℝ} {ξ l m} (k : S.Sees ξ δ α l m) (le : δ ≤ δ') (small : δ' ≤ 1 / 2) :
    S.Sees ξ δ' α l m := by
  have ⟨p, μ⟩ := And.intro k.pos k.probe.mass_pos
  have e : δ ^ 2 ≤ δ' ^ 2 := by gcongr
  have e' : δ ^ 2 * w ≤ δ' ^ 2 * w := by gcongr
  exact ⟨p.trans_le le, ⟨k.probe.1, by nlinarith, μ, fun q => Icc_subset_Icc_right (by linarith) (k.probe.pos_mem q), fun g z => (k.probe.thin g z).trans e,
    k.probe.energy_le.trans (by gcongr)⟩, k.avg, k.isMark, k.load.trans e', fun g z => (k.thin g z).trans e',
    fun g => (k.crosses g).imp fun _ c => ⟨c.1, c.2.1.trans e', c.2.2⟩⟩

variable [Averages L]

theorem Avg.dist_smul_sq_le {l} {y : L.SubspaceFlag} (A : Avg D l s fun _ => y) (f : y.height ≠ ∞) (p : 0 ≤ b) :
    dist (average D l s fun _ => y) (b • y) ^ 2 ≤ (l.degree - b) ^ 2 * ‖y‖ ^ 2 + 2 * b * (y.height.toReal / s) := by
  have h1 := integral_rampPairing_le A f
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _ : 0 ≤ ‖average D l s fun _ => y‖) A.norm_le 2
  simp only [response_self_eq_norm_sq, integral_const, loads_real_univ A.1, smul_eq_mul] at h1 h2
  grw [dist_sq_le, rk_top, Nat.card_unique, Nat.cast_one, d2_sq, pair_smul_right _ _ p, Flag.norm_smul _ p]
  change ‖average D l s fun _ => y‖ ^ 2 ≤ _ at h2
  linarith [mul_le_mul_of_nonneg_left h1 p]

variable [Averages.Quotients L] [PrimeWeights]

theorem Background.exists_values (S : Background C w) (c : ℝ) (hδ : δ ∈ Ioc 0 (1 / 4)) (p : 0 < H) (cost : S.cost ≤ δ ^ 2 * H) :
    ∃ X : ℝ → L.Sub Unit, Antitone X ∧ (∀ τ, Trimmed H (X τ)) ∧ ∀ (ι : Type) [Fintype ι] (α : ι → Z → ℝ) (ξ l m) (y : ι → L.SubspaceFlag), S.Sees ξ δ α l m → -c ≤ ξ →
      (∀ q ∈ l.support, Real.log q ≤ ξ + c) → H ≤ δ ^ 2 * (∑ g, mass (α g)) * Real.exp ξ → (∀ g, (y g).In (On C.sitesᶜ ·)) →
      (∀ g, dist (average D l (Real.exp ξ) (m g)) (y g) ≤ δ * w) →
        ∑ g, ∫ τ in -S.top..S.top, dist (C.K w (α g) ⊔ X τ) (C.K w (α g) ⊔ y g τ) ≤ 161 * δ * ∑ g, mass (α g) := by
  have ⟨hw, δ0, δ1⟩ := And.intro S.width_pos hδ
  obtain ⟨η, η0, η1⟩ := exists_between (by positivity : 0 < min (δ ^ 2 * w) (δ ^ 2 * H))
  rw [lt_min_iff] at η1
  obtain ⟨Q, anti, b, -, k⟩ := C.exists_zeros (w := w) c (mod_cast hw) η0
  have mem {τ} (t : τ ∈ Icc (-S.top) S.top) : w - S.top + τ ∈ Icc (0 : ℝ) w := by constructor <;> linarith [t.1, t.2, S.two_top_lt]
  have bX τ := Bdl.inf S.isSections.bdl (b (w - S.top + τ)).1
  have aX : Antitone fun τ => trim H (S.sections ⊓ Q (w - S.top + τ)) := fun _ _ l => trim_mono (bX _) (bX _) (inf_le_inf_left _ (anti (by linarith))) H
  refine ⟨_, aX, fun τ => trimmed_trim (bX τ) H, fun ι _ α ξ l m y s c1 c2 far o near => ?_⟩
  have V := (s.mono (δ' := 2 * δ) (by linarith) (by linarith)).values (Q := fun τ => Q (w - S.top + τ))
    ⟨p, by linarith, fun _ _ _ _ l => anti (by linarith), fun τ _ => ⟨(b _).1, (b _).2.1.trans (by linarith)⟩, fun τ t => by linarith [(k _ (mem t)).1]⟩
    (fun τ t g => ((k _ (mem t)).2 ι α ξ _ g s.probe c1).mono (fun p (a : _ < _) => by_contra fun n => a.not_ge (c2 p (Finsupp.mem_support_iff.2 n)))
      (by gcongr ?_ * _; linarith)) (by linarith)
  rw [show 161 * δ = 80 * (2 * δ) + δ by ring, add_mul]
  grw [← V, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have le := neg_le_self S.top_nonneg
  have iD (y : L.SubspaceFlag) := intervalIntegrable_dist le (((antitone_const (c := C.K w (α g))).sup aX).antitoneOn _)
    (((antitone_const (c := C.K w (α g))).sup y.antitone).antitoneOn _)
  obtain ⟨i, e⟩ := (integrates_dist (average D l (Real.exp ξ) (m g)) (y g)).mul (mass (α g) / w)
  have r := div_nonneg (s.probe.mass_nonneg g) hw.le
  refine (intervalIntegral.integral_mono le (iD _) ((iD (average D l (Real.exp ξ) (m g))).add i.intervalIntegrable) fun τ => ?_).trans ?_
  · refine (dist_triangle _ (C.K w (α g) ⊔ average D l (Real.exp ξ) (m g) τ) _).trans (add_le_add_right (le_of_eq ?_) _)
    simpa [sup_comm, mul_comm, s.probe.one_sub_rank_eq_mass_div s.mass_lt] using dist_sup_pow (s.indep g τ (α g)).symm (On.indep_compl (C.on_K w (α g)) (o g τ)).symm
  · rw [intervalIntegral.integral_add (iD _) i.intervalIntegrable]
    refine add_le_add_right ?_ _
    grw [intervalIntegral.integral_of_le le, setIntegral_le_integral i (.of_forall fun _ => mul_nonneg r dist_nonneg), e, near g]
    apply le_of_eq; field_simp

theorem Curve.IsAsymptoticallyHeightZero₂.exists_values {x : Z → L.SubspaceFlag} (F : C.IsAsymptoticallyHeightZero₂ x) (q : 0 < h) (hℓ : 0 < ℓ) (hδ : δ ∈ Ioc 0 (1 / 4)) (wide : 2 * (ℓ * h) < w) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ H > 0, ∀ (T : Finset Z) (A : Finset (Z → ℝ)), (∀ α ∈ A, C.IsPoint ε α) → ∀ᶠ t in atTop,
      ∃ b ∈ Icc (ℓ * h - δ ^ 2 * w) (ℓ * h), ∃ X : ℝ → L.Sub Unit, Antitone X ∧ (∀ τ, Trimmed H (X τ)) ∧ ∀ z ∈ T,
        let l := primeWeightsAtThickness h (primesIn ℓ (t + Z.pos z)); let s := Real.exp (-ε / 2 + Z.pos z)
        |l.degree - ℓ * h| ≤ δ ^ 2 * w ∧ ∀ (m) (y : L.SubspaceFlag), C.Matches x z l s (δ ^ 2 * w / 2) m → y.In (On C.sitesᶜ ·) → dist (average D l s m) y ≤ δ * w →
          ∀ α ∈ A, ∫ τ in -b..b, dist (C.K w (Z.shift z α) ⊔ X τ) (C.K w (Z.shift z α) ⊔ y τ) ≤ 161 * δ * mass α := by
  have ⟨δ0, δ1⟩ := hδ
  have hw : (0 : ℝ) < w := lt_trans (by positivity) wide
  have vol : volume.real (Z.pos ⁻¹' Ioo (-ℓ) 0) = ℓ := by simp [Measure.real, Z.volume_preimage_pos, hℓ.le]
  obtain ⟨κ, κ0, k⟩ := F.exists_background (w := w) (isOpen_Ioo.preimage Z.continuous_pos)
    ((Z.isCompact_setOf_pos_mem_Icc (-ℓ) 0).isBounded.subset fun _ => (Ioo_subset_Icc_self ·)) q δ0 (by rwa [vol])
  rw [vol] at k
  filter_upwards [Ioc_mem_nhdsGT κ0, Ioc_mem_nhdsGT (pow_pos δ0 2)] with ε e1 e2 H hH T A P
  obtain ⟨H', far, H0, H1⟩ := ((A.eventually_all.2 fun α m => Ioc_mem_nhdsGT (b := 0) one_pos |> Eventually.and
    (T.eventually_all.2 fun z _ => Ioc_mem_nhdsGT (mul_pos (mul_pos (pow_pos δ0 2) ((P α m).1.shift z).mass_pos) (Real.exp_pos (-ε / 2 + Z.pos z))))).and
    (Ioc_mem_nhdsGT hH)).exists
  filter_upwards [k (δ ^ 2 * H') (by positivity) T, T.eventually_all.2 fun z _ => eventually_abs_sub_lt _ (by positivity : 0 < δ ^ 2 * w / 8) |>
    (((PrimeWeights.tendsto_sum hℓ.le).mul_const h).comp (tendsto_atTop_add_const_right _ (Z.pos z) tendsto_id)).eventually,
    T.eventually_all.2 fun z _ => eventually_ge_atTop (-Z.pos z)] with t ⟨S, cost, top, sees⟩ deg late
  obtain ⟨X, anti, tr, val⟩ := S.exists_values (t + ℓ + ε) hδ H0 cost
  refine ⟨_, top, X, anti, fun τ => (tr τ).mono H1, fun z mz => ?_⟩
  replace deg : |(primeWeightsAtThickness h (primesIn ℓ (t + Z.pos z))).degree - ℓ * h| ≤ δ ^ 2 * w / 8 := by rw [degree_primeWeightsAtThickness, mul_comm]; exact (deg z mz).le
  refine ⟨deg.trans (div_le_self (by positivity) (by norm_num)), fun m y mt o near α mα => ?_⟩
  have p := (P α mα).1.shift z
  have μ := p.mass_pos
  simpa using val Unit _ _ _ _ (fun _ => y) (sees Unit _ (fun _ => z) (-ε / 2 + Z.pos z) _ (fun _ => m)
    ⟨p.1, by nlinarith, μ, fun {g _} q => Icc_subset_Icc_right (by linarith [e2.2]) (p.pos_mem (g := g) q), fun g z => (p.thin g z).trans e2.2,
      p.energy_le.trans (by grw [← e2.2])⟩ (fun _ => mz) (fun g y => (p.thin g y).trans e1.2) (fun _ _ q => ((P α mα).near q).trans e1.2)
    (fun _ ω k => Integers.mem_primesIn.2 (by
      simp only [mem_preimage, Z.pos_mul, Z.pos_inv, Z.pos_real, C.pos_frob, mem_Ioo] at k; constructor <;> linarith))
    (by linarith [le_of_abs_le deg]) fun _ => mt) (by linarith [late z mz, e1.1])
    (fun q k => by linarith [(Integers.mem_primesIn.1 (support_primeWeightsAtThickness k)).2, e1.1]) ((far α mα).1 z mz).2 (fun _ => o) fun _ => near

end GaussianFoundations.Motives
end
end

-- Motives/NumberFields/Faithful/Separation.lean
section
namespace GaussianFoundations.Motives.Fields.Faithful
open Finset Filter Topology MeasureTheory GaussianFoundations.Theta
open Ideles hiding Class
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [Theta.Lines 𝓜] {C : ℝ}

theorem exists_apart [PrimeFacts K] [MarksSeparate 𝓜] (B : Bubbles 𝓜 C) {u : Idele K} (u1 : inorm u = 1) (ne : (u : Ideles.Class K) ≠ 1) :
    ∃ (T : Test 𝓜) (c : ℝ), 0 < c ∧ ∃ g > 0, ∀ᶠ x in fine K, ∀ᶠ m in atTop, g ∣ m → c ≤ meanDist 0 (T.val m (u * x)) (T.val m x) := by
  obtain ⟨c₀, p0, b₀, q0, sep⟩ := MarksSeparate.out (𝓜 := 𝓜) u u1 ne
  obtain ⟨c, c0, ec⟩ : ∃ c > 0, 5 * c = (law K).real {z | 2⁻¹ < ‖arch z‖} * c₀ :=
    ⟨_, div_pos (mul_pos (reading_region_volume_pos K) p0) (by simp), mul_div_cancel₀ _ (by simp)⟩
  obtain ⟨C', C0, cong⟩ := Test.exists_congruent B
  obtain ⟨g, g0, small⟩ := Real.exists_nat_pos_inv_lt (div_pos c0 C0)
  rw [lt_div_iff₀' C0] at small
  obtain ⟨b₁, q1, cong⟩ := cong g g0
  have C1 := B.one_le
  have d := density_pos K
  have r := radiusSize_pos K
  obtain ⟨h, h0, eh⟩ : ∃ h > 0, 4 * C * h = (g : ℝ)⁻¹ ^ 2 := ⟨(g : ℝ)⁻¹ ^ 2 / (4 * C), by positivity, by field⟩
  obtain ⟨b₂, q2, fits⟩ := Test.exists_fits 𝓜 h0
  obtain ⟨t, lt⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (lt_min q0 (lt_min q1 q2))).exists
  obtain ⟨w, w1, ew⟩ : ∃ w ≥ 1, h * density K * ((w - 1) / 2 * (C * h)) = 3 * (C * radiusSize K) :=
    ⟨6 * radiusSize K / (h ^ 2 * density K) + 1, le_add_of_nonneg_left (by positivity), by field⟩
  obtain ⟨T, sep⟩ := sep _ (Real.exp_pos (-(t + w)))
  refine ⟨T, c, c0, g, g0, ?_⟩
  obtain ⟨a, big⟩ := ((eventually_cofinite.1 ((cong T).and ((fits T).and ((tendsto_log_pnorm.const_div_atTop
    (4 * (C * radiusSize K + 1) * g)).eventually_le_const c0)))).image fun p => Real.log (pnorm p)).bddAbove
  filter_upwards [(tendsto_atTop_add_const_right _ (-(t + w)) tendsto_pos).eventually
    ((PrimeFacts.mertens (K := K) 2⁻¹ (by simp)).and (eventually_gt_atTop a)), tendsto_inorm.eventually_le_const one_pos] with x ⟨mass, far⟩ x1
  filter_upwards [sep, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < c / 4)]
  rintro _ sep m0 thick ⟨k, rfl⟩
  generalize ea : pos (x : Ideles.Class K) + -(t + w) = a' at *
  obtain ⟨S, eS⟩ := ((finite_log_le K (a' + w)).subset
    (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a' (a' + w)}) fun _ h => h.2).exists_finset_coe
  replace mass := (abs_le.1 (mass (a' + w) (by linarith))).1
  rw [← eS, primeMass, finsum_mem_coe_finset] at mass
  have window {p} (h : p ∈ S) : Real.log (pnorm p.1) ∈ Set.Ioc a' (a' + w) := eS.le h
  have good {p} (h : p ∈ S) := not_not.1 fun n => (big ⟨p.1, n, rfl⟩).not_gt (far.trans (window h).1)
  have moderate {p} (h : p ∈ S) : inorm (x / primeIdele p.1) ∈ Set.Icc (Real.exp (-(t + w))) (Real.exp (-t)) := by
    rw [inorm_eq_exp, QuotientGroup.mk_div, pos_div, ← primeClass, pos_primeClass]
    constructor <;> apply Real.exp_le_exp.2 <;> linarith [(window h).1, (window h).2]
  have le {v} (v1 : inorm v = 1) {p} (h : p ∈ S) : inorm (v * x / primeIdele p.1) ≤ min b₀ (min b₁ b₂) := by
    rw [mul_div_assoc, map_mul, v1, one_mul]; exact (moderate h).2.trans lt
  simp only [le_min_iff] at le
  have F {v} (v1 : inorm v = 1) {p} (h : p ∈ S) := (good h).2.1 _ (le v1 h).2.2
  let δ (v : Idele K) (p : DegOne K) := T.count g k (v * x / primeIdele p.1) - T.count g k (v * x) - C * h
  have total {v} (v1 : inorm v = 1) : h * density K * ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 * δ v p ≤ C * radiusSize K := by
    simpa only [sum_map] using! Test.sum_count B (x := v * x) (S := S.map (.subtype _)) (by simpa [v1]) (forall_mem_map.2 fun p => F v1) m0
  obtain ⟨p, s, low⟩ : ∃ p ∈ S, δ u p + δ 1 p ≤ C * h := by
    by_contra! H
    have := sum_le_sum fun p s => mul_le_mul_of_nonneg_left (H p s).le (by positivity : 0 ≤ Real.log (pnorm p.1) / pnorm p.1)
    simp only [← sum_mul, mul_add, sum_add_distrib] at this
    have e := ew.ge
    grw [show (w - 1) / 2 ≤ ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 by linarith, this] at e
    linarith [total u1, total (map_one _), (by positivity : 0 < C * radiusSize K)]
  have y0 := inorm_pos (x / primeIdele p.1)
  have lp := log_pnorm_pos p.1
  set V := ((g : ℝ)⁻¹ * (g * k : ℕ) / inorm (x / primeIdele p.1) * Real.log (pnorm p.1)) • 𝓜.div (some p.1)
  have up {v} (v1 : inorm v = 1) : -2 * (C * h) ≤ δ v p := by
    have := Test.count_prime B (F v1 s) m0 1
    rw [pow_one, div_mul_cancel] at this; unfold δ; linarith
  have near {v} (v1 : inorm v = 1) (l : δ v p ≤ 3 * (C * h)) : meanDist V (T.val (g * k) (v * x)) (T.val (g * k) (v * (x / primeIdele p.1))) ≤ c := by
    have := (good s).1 k (Nat.pos_of_mul_pos_left m0) _ (le v1 s).2.1 1
    rw [pow_one, div_mul_cancel] at this
    specialize this (by unfold δ at l; linarith) _ le_rfl
    rw [mul_div_assoc v, map_mul, v1, one_mul] at this
    exact this.trans small.le
  have h1 := near u1 (by linarith [up (map_one _)])
  have h2 := near (map_one _) (by linarith [up u1])
  simp only [one_mul] at h2
  have h3 := T.meanDist_liouville B (x := x / primeIdele p.1) (x' := u * (x / primeIdele p.1)) (V := V) m0
    (by simpa only [one_mul] using (F (map_one _) s).le_one) (by simp [u1]) (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity))
  have h4 : 4 * ((C * radiusSize K + 1) * ((g * k : ℕ) / inorm (x / primeIdele p.1))) / ddeg V ≤ c :=
    le_of_eq_of_le (by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul]; field) (good s).2.2
  have st := T.isStep_val (g * k)
  have h5 : 5 * c ≤ meanDist 0 (T.val (g * k) (u * (x / primeIdele p.1))) (T.val (g * k) (x / primeIdele p.1)) := by
    have R : MeasurableSet {z : Adele K | 2⁻¹ < ‖arch z‖} := (isOpen_lt continuous_const (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_arch; fun_prop))).measurableSet
    rw [ec, ← smul_eq_mul, ← integral_indicator_const _ R]
    refine mean_mono ((integrable_const _).indicator R) (integrable_dist (st _) (st _)) fun z m => Set.indicator_apply_le' (fun r => ?_) fun _ => dist_nonneg
    have r : 2⁻¹ < ‖arch z‖ := r
    simpa only [Test.val, r, ↓reduceIte, dist_red_zero, dist_stack, expect_eq_sum_div_card, card_range] using
      sep _ ⟨(moderate s).1, by simpa only [one_mul] using (le (map_one _) s).1⟩ z m r
  linarith [meanDist_le_zero (V := V) (st (u * x)) (st x),
    (abs_le.1 (abs_meanDist_sub (V := V) (st (u * x)) (st x) (st (u * (x / primeIdele p.1))) (st (x / primeIdele p.1)))).1]

end GaussianFoundations.Motives.Fields.Faithful
end

-- Motives/NumberFields/Faithful/CrossingRule.lean
section
namespace GaussianFoundations.Motives.Fields.Faithful
open Finset Filter Topology MeasureTheory GaussianFoundations.Theta
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 𝓜' : LargeMatrices K L} {C C' ε : ℝ} {𝒰 : Ultrafilter ℕ}

theorem count_le_one (X : Line 𝓜) {g k : ℕ} (p : 0 < g * k) : X.count g k ≤ 1 :=
  expect_le (nonempty_range_iff.2 p.ne') fun _ m => expect_le nonempty_range_add_one fun _ _ =>
    div_le_one_of_le₀ (by simpa using X.rk_sections_le m _) (by positivity)

variable [Reductions L] [Theta.Lines 𝓜] [Theta.Lines 𝓜'] [PrimeFacts K] (T : Test 𝓜) (B : Bubbles 𝓜 C) (H : ∀ k > 0, ∀ᶠ m in 𝒰, 0 < m ∧ k ∣ m)
include H

theorem le_atTop : (𝒰 : Filter ℕ) ≤ atTop :=
  tendsto_atTop.2 fun k => (H (k + 1) k.succ_pos).mono fun _ h => k.le_succ.trans (Nat.le_of_dvd h.1 h.2)

include B

theorem count_near {g : ℕ} (g0 : 0 < g) (e : 0 < ε) :
    ∀ᶠ x in fine K, ∀ x', inorm x' ≤ inorm x → ∀ᶠ m in 𝒰, T.count g (m / g) x ≤ T.count g (m / g) x' + ε := by
  have c := B.one_le
  have pos : ∀ᶠ m in 𝒰, 0 < g * (m / g) := (H g g0).mono fun m h => by rw [Nat.mul_div_cancel' h.2]; exact h.1
  obtain ⟨b₁, p1, F⟩ := Test.exists_fits 𝓜 (h := ε / 4 / C) (by positivity)
  obtain ⟨V, v, -, N⟩ := T.exists_near (ε := ε / 4) (by positivity)
  obtain ⟨b, b0, N⟩ := eventually_fine.1 (N.and (tendsto_inorm.eventually_le_const (div_pos p1 (Real.exp_pos 1))))
  let S := {r | ∃ x, inorm x ≤ b ∧ ∀ᶠ m in 𝒰, T.count g (m / g) x ≤ r}
  have ne : S.Nonempty := ⟨1, realIdele K (-Real.log b), by simp [Real.exp_log b0], pos.mono fun m p =>
    (mean_mono (T.integrable _ (·.count g (m / g))) (integrable_const 1) fun _ _ => count_le_one _ p).trans (by simp)⟩
  have bdd : BddBelow S := ⟨0, fun r ⟨x, _, h⟩ => (integral_nonneg fun z => Line.count_nonneg ..).trans h.exists.choose_spec⟩
  obtain ⟨r, ⟨x₀, l0, low⟩, lt⟩ := Real.lt_sInf_add_pos ne (ε := ε / 4) (by positivity)
  filter_upwards [Theta.exists_prime v (F T) x₀, tendsto_inorm.eventually_le_const b0] with x ⟨p, F, v, s⟩ l x' l'
  have high : ∀ᶠ m in 𝒰, ¬T.count g (m / g) x' ≤ r - ε / 4 :=
    Ultrafilter.eventually_not.2 fun h => by linarith [csInf_le bdd ⟨x', l'.trans l, h⟩]
  filter_upwards [pos, low, high] with m m0 low high
  have h1 := Test.count_prime B (F _ (s.trans ((le_div_iff₀' (Real.exp_pos 1)).1 (N x₀ l0).2))) m0 1
  rw [pow_one, div_mul_cancel, mul_div_cancel₀ _ (by positivity)] at h1
  have h2 : T.count g (m / g) (x / primeIdele p) ≤ 1 * T.count g (m / g) x₀ + ε / 4 :=
    mean_le_affine (T.integrable _ (·.count g _)) (T.integrable _ (·.count g _)) _ _ fun z k => by
      rw [one_mul]; exact ((N x₀ l0).1 _ v z k).2 g _
  linarith

theorem congruent (e : 0 < ε) : ∀ᶠ g : ℕ in atTop, ∀ᶠ p in cofinite, ∀ j : ℕ, ∀ᶠ x in fine K, ∀ᶠ m : ℕ in 𝒰,
    meanDist (((g : ℝ)⁻¹ * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some p)) (T.val m (x * primeIdele p ^ j)) (T.val m x) ≤ ε := by
  obtain ⟨C', -, cong⟩ := Test.exists_congruent B
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat C').eventually_le_const e] with g g0 small
  obtain ⟨b, b0, cong⟩ := cong g g0
  filter_upwards [cong T] with p cong j
  filter_upwards [tendsto_inorm.eventually_le_const b0, count_near T B H g0 (ε := (g : ℝ)⁻¹ ^ 2) (by positivity)] with x l near
  filter_upwards [H g g0, near _ (inorm_mul_prime x p j)]
  rintro _ ⟨m0, k, rfl⟩ near
  rw [Nat.mul_div_cancel_left _ g0] at near
  exact (cong k (Nat.pos_of_mul_pos_left m0) x l j near _ le_rfl).trans small

theorem invariant (T' : Test 𝓜') (B' : Bubbles 𝓜' C') (τ : Place K ≃ Place K) (div : ∀ p, 𝓜'.div (some p) = 𝓜.div (some (τ p)))
    (norm : ∀ p, pnorm (τ p) = pnorm p) (same : ∀ x, ∀ ε > 0, ∀ᶠ m in 𝒰, ∀ z ∈ cube K 1, dist (T'.val m x z) (T.val m x z) ≤ ε) (e : 0 < ε) :
    ∀ᶠ p in cofinite, ∀ j : ℕ, ∀ᶠ x in fine K, ∀ᶠ m in 𝒰, meanDist 0 (T.val m ((primeIdele (τ p) / primeIdele p) ^ j * x)) (T.val m x) ≤ 6 * ε := by
  obtain ⟨g, g0, h, h'⟩ := ((eventually_gt_atTop 0).and ((congruent T B H e).and (congruent T' B' H e))).exists
  filter_upwards [τ.injective.tendsto_cofinite.eventually h, h',
    (tendsto_log_pnorm.const_div_atTop (4 * (C * radiusSize K + 1) * g)).eventually_le_const e] with p h h' big j
  have lp := log_pnorm_pos p
  have one : inorm ((primeIdele (τ p) / primeIdele p) ^ j) = 1 := by
    rw [map_pow, map_div, inorm_primeIdele, norm, ← inorm_primeIdele, div_self (inorm_pos _).ne', one_pow]
  have eq x : (primeIdele (τ p) / primeIdele p) ^ j * x * primeIdele p ^ j = x * primeIdele (τ p) ^ j := by
    rw [mul_right_comm, ← mul_pow, div_mul_cancel, mul_comm]
  generalize (primeIdele (τ p) / primeIdele p) ^ j = u at *
  have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def, one] using tendsto_inorm)
  filter_upwards [h j, t.eventually (h' j), tendsto_inorm.eventually_le_const one_pos] with x h h' x1
  filter_upwards [h, h', same (u * x) ε e, same (x * primeIdele (τ p) ^ j) ε e, H 1 one_pos,
    le_atTop H ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < ε / 4))] with m h h' s s' ⟨m0, _⟩ thick
  rw [norm] at h
  rw [eq, map_mul, one, one_mul, div] at h'
  have x0 := inorm_pos x
  set V := ((g : ℝ)⁻¹ * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some (τ p))
  have h3 := T.meanDist_liouville B (x := x) (x' := u * x) (V := V) m0 x1 (by simp [one])
    (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity))
  have h4 : 4 * ((C * radiusSize K + 1) * (m / inorm x)) / ddeg V ≤ ε := le_of_eq_of_le (by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul]; field) big
  have st := T.isStep_val m
  have h5 := (abs_le.1 (abs_meanDist_sub (V := V) (T'.isStep_val m (x * primeIdele (τ p) ^ j)) (T'.isStep_val m (u * x))
    (st (x * primeIdele (τ p) ^ j)) (st (u * x)))).1
  have h6 := meanDist_triangle (V := V) (st (u * x)) (st (x * primeIdele (τ p) ^ j)) (st x)
  rw [meanDist_comm (g := T.val m (x * _))] at h6
  linarith [meanDist_le (V := V) s, meanDist_le (V := V) s']

end GaussianFoundations.Motives.Fields.Faithful
end

-- SlidingFunctions/Packets/Neat.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set
variable {ℓ : ℕ} [prime : Fact ℓ.Prime]

theorem eq_of_pow_eq {O : Type} [CommRing O] [IsDomain O] [CharZero O] (h : ¬IsUnit (ℓ : O)) {n : ℕ} (pos : 0 < n) :
    InjOn (· ^ n) (MonoidHom.mker (Ideal.Quotient.mk (.span {(ℓ * ℓ : O)})) : Set O) := by
  induction n using induction_on_primes with
  | zero => cases pos
  | one => simp [InjOn]
  | prime_mul q n p ih =>
    intro a (i : _ = _) b (j : _ = _) e
    have e : a ^ q = b ^ q := ih (Nat.pos_of_mul_pos_left pos) (by simp [i]) (by simp [j]) (by simpa [pow_mul] using e)
    refine sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum₂_mul a b q).trans (sub_eq_zero.2 e))).resolve_left fun z => h ?_)
    have d : (ℓ * ℓ : O) ∣ q := (Ideal.Quotient.eq_zero_iff_dvd ..).1 (by simpa [i, j] using congr(Ideal.Quotient.mk (.span {(ℓ * ℓ : O)}) $z))
    obtain rfl | ne := eq_or_ne ℓ q
    · exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 p.ne_zero)).1 (by simpa using d))
    · exact (((Nat.coprime_primes prime.1 p).2 ne).cast (R := O)).isUnit_of_dvd (dvd_of_mul_left_dvd d)

theorem exists_neat_open_subgroup {ι : ℚ_[ℓ] →+* ℂ} {H f} (h : IsSystem ι H f) : ∃ N ≤ H, IsOpen (N : Set GalQ) ∧ N.Normal ∧
    ∃ A : Submonoid ℂ, HasNoRootOfUnityRatio A ∧ ∀ σ ∈ N, ∀ z ∈ eigen f σ, z ∈ A := by
  obtain ⟨k, _, S, rfl, rfl⟩ := h
  let _ : Algebra ℤ_[ℓ] ℂ := (ι.comp PadicInt.Coe.ringHom).toAlgebra
  have : FaithfulSMul ℤ_[ℓ] ℂ := (faithfulSMul_iff_algebraMap_injective ..).2 (ι.injective.comp Subtype.val_injective)
  let O := integralClosure ℤ_[ℓ] ℂ
  have nonunit : ¬IsUnit (ℓ : O) := fun h => PadicInt.p_nonunit (p := ℓ) (isUnit_of_map_unit (algebraMap _ O) _ (by simpa using h))
  have near : ∀ᶠ σ in 𝓝 1, ∀ i j, ‖(S.ρ σ - 1) i j / (ℓ * ℓ)‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (((S.ρ.continuous.sub continuous_const).matrix_elem i j).div_const _).norm.continuousAt.eventually_lt_const (by simp)
  obtain ⟨E, _, _, sub⟩ := GalQ.exists_field (k.fixingSubgroup_isOpen.isOpenMap_subtype_val.image_mem_nhds near)
  refine ⟨E.fixingSubgroup, sub.trans (Subtype.coe_image_subset ..), E.fixingSubgroup_isOpen, inferInstance,
    (MonoidHom.mker (Ideal.Quotient.mk (.span {(ℓ * ℓ : O)}))).map O.val, ?_, fun σ m z e => ?_⟩
  · rintro n pos _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩ e
    rw [eq_of_pow_eq nonunit pos i j (Subtype.ext e)]
  obtain ⟨σ, small, rfl⟩ := sub m
  have ne := prime.1.ne_zero
  let B : Matrix (Fin S.r) (Fin S.r) ℤ_[ℓ] := .of fun i j => ⟨_, (small i j).le⟩
  have int : IsIntegral ℤ_[ℓ] ((z - 1) / (ℓ * ℓ)) := by
    have := (Polynomial.isRoot_of_mem_roots (S.eigen_char ι σ ▸ e)).eq_zero
    refine ⟨_, B.charpoly_monic, ?_⟩
    rw [← Polynomial.eval_map]
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly] at this ⊢
    refine .trans (congrArg _ ?_) ((Matrix.det_smul _ (ℓ * ℓ : ℂ)⁻¹).trans (mul_eq_zero_of_right _ this))
    ext i j
    change _ - ι ((S.ρ σ - 1) i j / (ℓ * ℓ)) = _
    by_cases e : i = j <;> simp [e] <;> ring
  exact ⟨1 + ℓ * ℓ * ⟨_, int⟩, by simp [-map_natCast, -map_mul, map_mul _ (ℓ * ℓ : O)], by simp [mul_div_cancel₀, ne]⟩

end GaussianFoundations.SlidingFunctions.Packets
end
end

