import Conjectures.Bsd.PortErStripZeroFree.L082
import Conjectures.Bsd.PortErStripZeroFree.L089
import Conjectures.Bsd.PortErStripZeroFree.L091
import Conjectures.Bsd.PortErStripZeroFree.L092
import Conjectures.Bsd.PortErStripZeroFree.L096

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Motives/GaloisMarks/BoundedMarking.lean
section
noncomputable section
namespace GaussianFoundations.Motives
end GaussianFoundations.Motives
section
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Flag MeasureTheory Set Real Filter Topology Marks
open Integers (PrimePlace placesOver window log_prime_pos prime_pos weight_pos Acts)
variable {L : Lin} [World L] {M N ι t ξ : ℝ}

theorem GaussianFoundations.Flag.MomentLE.mono {y : L.SubspaceFlag} (h : y.MomentLE M) (l : M ≤ N) : y.MomentLE N := le_trans h (by gcongr)

theorem GaussianFoundations.Flag.MomentLE.norm_le {y : L.SubspaceFlag} (h : y.MomentLE M) (l : 1 ≤ M) : ‖y‖ ≤ M := by
  have n : 0 ≤ᵐ[y.law] fun x => x ^ 4 := .of_forall fun x => by dsimp; positivity
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) n).1 (ne_top_of_le_ne_top (by simp) h)
  rw [MomentLE, ← ofReal_integral_eq_lintegral_ofReal i n, ENNReal.ofReal_le_ofReal_iff (by linarith)] at h
  refine sqrt_le_iff.2 ⟨by linarith, (integral_mono (g := fun x => (1 + x ^ 4) / 2) y.integrable_sq (by fun_prop) fun x => ?_).trans ?_⟩
  · linarith [sq_nonneg (x ^ 2 - 1)]
  · rw [integral_div, integral_add (by fun_prop) i]; simp; nlinarith

def GaussianFoundations.Motives.Curve.shrink [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z) (s : Set Nat.Primes) (l : s ⊆ C.good) (h : ∀ᶠ p in cofinite, p ∈ s) :
    Curve D Z :=
  { C with good := s, eventually_good := h, crossing p m := C.crossing p (l m), conj_frob p m := C.conj_frob p (l m), chain p m := C.chain p (l m),
           apart p m := C.apart p (l m) }

namespace GaussianFoundations.Motives.Marking
end GaussianFoundations.Motives.Marking
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marking
variable (m : Marking L)

variable {m} in
theorem GaussianFoundations.Motives.Marking.Bounded.mono (h : m.Bounded M) (l : M ≤ N) : m.Bounded N := ⟨h.genus.trans l, h.moment.mono l, fun p k => h.good p (l.trans_lt k)⟩

instance : m.field.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois _).2 m.isGalois

abbrev GaussianFoundations.Motives.Marking.G := GalQ ⧸ m.field.fixingSubgroup

instance : DiscreteTopology m.G := QuotientGroup.discreteTopology m.field.fixingSubgroup_isOpen
instance : Fintype m.G := @Fintype.ofFinite _ finite_of_compact_of_discrete

theorem GaussianFoundations.Motives.Marking.isLocallyConstant_mk : IsLocallyConstant fun σ : GalQ => (σ : m.G) := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk

def GaussianFoundations.Motives.Marking.γ : m.G →* Aut L := QuotientGroup.lift _ m.act m.act_eq_one

theorem GaussianFoundations.Motives.Marking.isLocallyConstant_act : IsLocallyConstant m.act := m.isLocallyConstant_mk.comp m.γ

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D)

theorem GaussianFoundations.Motives.Marking.isMarks : IsMarks D fun ω => m.act (F ω) := .of_frobenius F fun _ => m.isLocallyConstant_act

theorem GaussianFoundations.Motives.Marking.isAvg (ι t ξ) : Avg D (windowLoads ι ξ) (exp (ξ - t)) fun ω => (m.act (F ω))⁻¹ • m.flag := avg_windowLoads ((m.isMarks F).map (·⁻¹ • m.flag)) ..

variable [Averages L]

@[simp] theorem GaussianFoundations.Motives.Marking.mean_avg : (m.avg F ι t ξ).mean = 0 := by simp [avg, mean_average (m.isAvg F ι t ξ), m.mean_eq]

theorem GaussianFoundations.Motives.Marking.norm_avg_le : ‖m.avg F ι t ξ‖ ≤ ‖m.flag‖ := by
  have := m.flag.norm_nonneg
  grw [avg, (m.isAvg F ι t ξ).norm_le, (m.isAvg F ι t ξ).integral_le (C := ‖m.flag‖) (fun _ => Flag.norm_nonneg _) (by simp), degree_windowLoads_le, one_mul]

theorem GaussianFoundations.Motives.Marking.norm_upper_le {ω k} : ‖m.upper F ι t ξ ω k‖ ≤ ‖m.flag‖ := (Aut.norm_smul ..).trans_le (m.norm_avg_le F)

omit [Averages L] in
theorem GaussianFoundations.Motives.Marking.isMarks_upper (ι t ξ k) : IsMarks D (m.upper F ι t ξ · k) :=
  (m.isMarks F).map₂ (.of_prime id) fun g (p : Nat.Primes) => g ^ k • m.avg F ι t (ξ + k * log p)

end

namespace GaussianFoundations.Motives.Marks
end GaussianFoundations.Motives.Marks
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks
variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (F : Frobenii D) (ok : ℕ → Prop) {m : Marking L}

structure GaussianFoundations.Motives.Marks.Models (A : Setup D m.G) (M : ℝ) : Prop where
  le : A.BoundsData (M ^ 8)
  bounded : m.Bounded M
  big : 10000 ≤ M
  γ (σ : GalQ) : A.γ σ = m.act σ
  frob (ω) : A.F ω = F ω
  good (p) : m.Good p ∧ ok p → p ∈ A.C.good
  near : d2 A.m m.flag ≤ M⁻¹

def GaussianFoundations.Motives.Marks.HasModels (ι M : ℝ) : Prop := ∀ m : Marking L, m.Bounded M → ∀ (t x y) (z : L.SubspaceFlag), 0 < x → x ≤ y → y < ι → y - x ≤ ι / 2 →
  ∃ A : Setup D m.G, Models F ok A M ∧ A.ι = ι ∧ A.t = t ∧ A.x = x ∧ A.y = y ∧ z.In (On A.S ·)

variable {F ok}

theorem GaussianFoundations.Motives.Marks.hasModels [PrimeWeights] {bad 𝒞} (T : F.HasCurves bad 𝒞) (avoids : ∀ p ∈ bad, ¬ok p) (i : ι ∈ Ioc 0 (1 / 2)) :
    ∀ᶠ M in atTop, HasModels F ok ι M := by
  obtain ⟨C, T⟩ := T
  obtain ⟨W, -, weighs⟩ := exists_weighs
  filter_upwards [eventually_ge_atTop 10000, eventually_ge_atTop C, eventually_ge_atTop W, eventually_ge_atTop ι⁻¹,
    bad.eventually_all.2 fun p _ => eventually_ge_atTop (p : ℝ)] with M big hC hW hι small m b t x y z c₁ c₂ c₃ c₄
  obtain ⟨Z, c, -, e, k⟩ := T m.field
  let r : m.G ≃* Gal(m.field/ℚ) := QuotientGroup.liftEquiv _ (GalQ.res_surjective m.field) (by ext; exact (GalQ.res_eq_one _).symm)
  let j := e.trans r.symm
  let col : Z →* m.G := j.toMonoidHom.comp (Z.phase.codRestrict _ Z.pos_phase)
  have := Finite.of_equiv _ j.symm.toEquiv
  obtain ⟨φ, hφ, -, bound, mean, near⟩ := exists_truncation (by simp) (by linarith) m.mean_eq b.moment
  have sites (y : L.SubspaceFlag) : ∀ᶠ S in Site.large, y.In (On S ·) :=
    let ⟨_, c, o⟩ := exists_sites y; (Site.eventually_subset c).mono fun _ l τ => On.mono (o τ) l
  obtain ⟨S, cS, on, onz⟩ := Site.exists_large ((eventually_all.2 fun g => sites (m.γ g • m.flag.comp φ hφ)).and (sites z))
  obtain ⟨ϖ, d⟩ := c.exists_copy cS
  have one : 1 ≤ M := by linarith
  have le : M ≤ M ^ 8 := le_self_pow₀ one (by norm_num)
  have lc : IsLocallyConstant col := .comp ((IsLocallyConstant.iff_continuous _).2 (Z.continuous_phase.subtype_mk _)) j
  have un {p} (g : m.Good p) := (inertia_le_iff_not_dvd m.field p.2).1 g
  let c' := (c.copy ϖ).shrink {p | p ∉ bad ∧ m.Good p} (fun p g => k.good p g.1 (un g.2))
    (bad.eventually_cofinite_notMem.and ((eventually_primes_iff (Q := fun p => inertia p ≤ _)).2 (eventually_inertia_le m.field)))
  have pM : 0 < M := by linarith
  replace hι := inv_le_of_inv_le₀ i.1 hι
  refine ⟨⟨⟨Z, c', col, lc, fun g => ?_, j, fun _ => rfl, fun ω => F ω, .of_frobenius F fun _ => m.isLocallyConstant_mk,
    fun {p} g => (k.frob p g.1 (un g.2)).mono fun v h => ?_, t, 2 * M ^ 2, by positivity, fun ξ g ℓ h l p => ?_⟩, m.γ, m.flag.comp φ hφ, M ^ 3, one_le_pow₀ one,
    m.neutral.comp (isLat_class _) hφ, lawSupportedIn_comp _ hφ measurableSet_Icc bound, mean, S, cS, d.symm, on, ι, x, y, c₁, c₂, c₃, i.2, c₄⟩,
    ⟨⟨big.trans le, ?_, ?_, weighs.mono (hW.trans le), fun p k => ⟨fun m => by linarith [small p m], b.good p (le.trans_lt k)⟩⟩, b, big,
      fun _ => rfl, fun _ => rfl, fun p g => ⟨(avoids p · g.2), g.1⟩, near⟩,
    rfl, rfl, rfl, rfl, onz⟩
  · obtain ⟨z, rfl⟩ := j.surjective g
    exact ⟨z, congrArg j (Subtype.ext (show Z.phase z = z by simp [Z.phase_apply, show Z.pos z = 0 from z.2]))⟩
  · exact r.symm_apply_eq.2 (AlgEquiv.ext fun x => Subtype.ext ((h x).trans (AlgEquiv.restrictNormalHom_apply m.field _ x).symm))
  · intro ψ
    have o : Rules.IsOpenProfile ψ := isOpenProfile_constIndicatorProfile_Ioo p.le ((isOpen_Ioo.preimage Z.continuous_pos).inter (lc {g})) fun _ h => h.1
    have e : stripOf h ξ ℓ (j.symm g) = ψ := congrArg (constIndicatorProfile h) (Set.ext fun z => and_congr_right' (.trans (.symm Subtype.ext_iff)
      (j.eq_symm_apply (y := ⟨Z.phase z, Z.pos_phase z⟩))))
    have := Rules.comass_nonneg o.profile; have := l.1
    have two : 1 ≤ ℓ⁻¹ := (one_le_inv₀ l.1).2 (by linarith [l.2])
    have pos : 0 ≤ genus m.field + log ℓ⁻¹ := add_nonneg (add_nonneg zero_le_one (log_nonneg (by
      rw [NumberField.rootDiscr_def]; exact one_le_rpow (mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)) (by positivity)))) (log_nonneg two)
    refine le_trans (e ▸ k.energy ξ (j.symm g) h p ℓ l) (ENNReal.ofReal_le_ofReal ?_)
    grw [hC, b.genus, log_le_self (by positivity), mul_right_comm]; gcongr ?_ * _; field_simp; nlinarith [l.2]
  · dsimp only; grw [← hι]; field_simp; linarith [le_self_pow₀ one four_ne_zero]
  · dsimp only; grw [← hι]; field_simp; linarith

namespace GaussianFoundations.Motives.Marks.Models
end GaussianFoundations.Motives.Marks.Models
section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Marks GaussianFoundations.Motives.Marks.Models
variable {A : Setup D m.G} (h : Models F ok A M)
include h

theorem GaussianFoundations.Motives.Marks.Models.smul_Y (ω k ξ) : m.act (F ω) ^ k • A.Y ξ 1 = A.Y ξ (A.F ω ^ k) := by rw [← h.γ, ← h.frob, ← map_pow, A.smul_Y, mul_one]

variable [Averages L] (f : Beyond (M ^ 8) ξ)
include f

theorem GaussianFoundations.Motives.Marks.Models.d2_le : d2 (A.Y ξ 1) (m.avg F A.ι A.t ξ) ≤ 3 / M + (A.y - A.x) / A.ι * ‖m.flag‖ := by
  have i := A.ι_pos; have big := h.big; have := m.flag.norm_nonneg
  have pM : 0 < M := by linarith
  obtain ⟨u, a, hu⟩ := h.le.weighs.near i (le_refl ξ)
  obtain ⟨c₁, c₂, c₃, -⟩ := A.cut
  have k := m.isAvg F A.ι A.t ξ
  have x := (A.avg ξ).d2_le_of_le k.marks (C := M⁻¹) (.of_forall fun ω => by simpa [Setup.mark, h.frob, h.γ] using h.near)
  have y := ((A.avg ξ).of_marks k.marks).d2_loads k this (by simp) (u := u + A.ι⁻¹ • weights (A.y - A.x) (ξ + A.x)) fun p => by
    have e : A.load ξ p = A.ι⁻¹ * weights A.ι ξ p - A.ι⁻¹ * weights (A.y - A.x) (ξ + A.x) p := by
      rw [← mul_sub]; refine congrArg (A.ι⁻¹ * ·) ?_
      simp only [Finsupp.add_apply, weights_apply]; clear * - c₁ c₂ c₃; grind
    have := abs_le.1 (hu p); have := mul_nonneg (inv_pos.2 i).le (weights_nonneg (A.y - A.x) (ξ + A.x) p)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, abs_le]; constructor <;> linarith
  simp only [sub_self, abs_zero, zero_div, mul_zero, zero_mul, add_zero, map_add, degree_smul] at y
  rw [Setup.Y, map_one, one_smul]; refine (d2_triangle ..).trans ((add_le_add x y).trans ?_)
  grw [h.le.degree_le f, a, f.error h.le.pos, (h.le.weight f (by linarith) (by linarith)).2]
  have : 2 * ((M ^ 8) ^ 2)⁻¹ * A.ι⁻¹ * ‖m.flag‖ ≤ M⁻¹ := by
    grw [h.bounded.moment.norm_le (by linarith), show A.ι⁻¹ ≤ M ^ 8 from (inv_le_iff_one_le_mul₀ i).2 (by linarith [h.le.b, A.one_le])]
    field_simp; linarith [le_self_pow₀ (a := M) (n := 6) (by linarith) (by norm_num)]
  linear_combination this

theorem GaussianFoundations.Motives.Marks.Models.d2_upper (e : A.x = A.y) (ω : PrimePlace L) (k : ℕ) : d2 (A.Y (ξ + k * log ω.1) (A.F ω ^ k)) (m.upper F A.ι A.t ξ ω k) ≤ 3 / M := by
  have := log_prime_pos ω.1
  simpa [← h.smul_Y, Marking.upper, e] using h.d2_le (f.mono (ξ' := ξ + k * log ω.1) (le_add_of_nonneg_right (by positivity)))

theorem GaussianFoundations.Motives.Marks.Models.d2_avg (e : A.x = A.y) : d2 (A.Y ξ 1) (m.avg F A.ι A.t ξ) ≤ 3 / M := by simpa [e] using h.d2_le f

end
end
end
end
end

-- SlidingFunctions/Recurrence/Grading.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag Filter Topology Set

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {E E' X : α} (h : IsCompl E E')
include h

theorem rk_grade (X : α) : rk (X ⊓ E ⊔ (X ⊔ E) ⊓ E') = rk X := by
  have a := rk_sup_add_inf (X ⊔ E) E'
  have b := rk_sup_add_inf E E'
  have c := rk_sup_add_inf (X ⊓ E) ((X ⊔ E) ⊓ E')
  rw [(h.disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot] at c
  simp only [sup_assoc, h.sup_eq_top, sup_top_eq, h.inf_eq_bot, rk_bot] at a b
  linarith [rk_sup_add_inf X E]

def grade : Flag.Map α α :=
  .ofRk (fun X => X ⊓ E ⊔ (X ⊔ E) ⊓ E') (fun _ _ _ => by dsimp only; gcongr) (by simp [h.sup_eq_top]) (rk_grade h)

theorem grade_apply (X) : grade h X = X ⊓ E ⊔ (X ⊔ E) ⊓ E' := rfl
theorem isSpec_grade : (grade h).IsSpec := ⟨rk_grade h⟩

theorem grade_eq_self (e : rk X ≤ rk (X ⊓ E) + rk (X ⊓ E')) : grade h X = X := by
  rw [← rk_sup_add_inf, (h.disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot, add_zero] at e
  refine (eq_of_le_of_not_lt ?_ fun l => (rk_strictMono l).ne' (rk_grade h X)).symm
  exact (eq_of_le_of_not_lt (by simp) fun l => (rk_strictMono l).not_ge e).ge.trans (by gcongr; simp)

theorem grade_inf (c : X ≤ E ∨ E ≤ X) (Y) : grade h (Y ⊓ X) = grade h Y ⊓ X := by
  have := RankLattice.isModular (α := α)
  obtain l | l := c
  · rw [grade_eq_self h (by simp [inf_assoc, l]), ← inf_eq_right.2 l, ← inf_assoc, ← inf_assoc, grade_apply, sup_inf_assoc_of_le _ inf_le_right]
    simp [inf_assoc, h.symm.inf_eq_bot]
  · rw [grade_apply, grade_apply, sup_inf_assoc_of_le _ (inf_le_right.trans l), inf_right_comm _ E', sup_comm Y, sup_inf_assoc_of_le _ l]
    simp [inf_assoc, l, sup_comm]

variable [CompleteSpace α] {y z w w' : Flag α}

omit h in
theorem add_cancel (o : w + w' = 0) (a : 0 ≤ pair y w + pair y w') (b : 0 ≤ pair z w + pair z w') : y + (z + w) + w' = y + z := by
  have n := norm_opposite o
  have p := pair_opposite o
  have up (x : Flag α) := pair_add_pair_nonpos o x
  have one : z + w + w' = z := d2_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm (by
    have := le_pair_add_left (z + w) w' z
    have := up (z + w)
    have := pair_add_self z w
    have := pair_add_self w z
    simp only [d2_sq, Flag.norm_add_sq, n, add_comm w z, Flag.pair_comm] at *
    linarith) (sq_nonneg _)
  refine d2_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <| le_antisymm ?_ (sq_nonneg _)
  have low (x : Flag α) : pair y x + pair z x + pair w x ≤ pair (y + (z + w)) x := by linarith [le_pair_add_left y (z + w) x, le_pair_add_left z w x]
  have h₁ := one ▸ le_pair_add_left (z + w) w' y
  have h₂ := le_pair_add_right (y + (z + w) + w') y z
  have h₃ := le_pair_add_left (y + (z + w)) w'
  have := h₃ y; have := h₃ z; have := low y; have := low z; have := low w; have := up (y + (z + w))
  simp only [d2_sq, Flag.norm_add_sq, n, pair_self, Flag.pair_comm] at *
  linarith

theorem ind_opposite : ind E + (ind E').shift (-1) = 0 := by
  have := rk_sup_add_inf E E'
  refine add_eq (fun a b => ?_) (by simp [h.sup_eq_top, h.inf_eq_bot] at this ⊢; linarith)
  simp only [ind_apply, shift_apply, Flag.zero_apply]
  split_ifs <;> first | linarith | simp [h.inf_eq_bot]

theorem pair_grade (y : Flag α) : 0 ≤ pair (y.map (grade h)) (ind E) + pair (y.map (grade h)) ((ind E').shift (-1)) := by
  have := (y.map (grade h)).integrates_mean.le (((y.map (grade h)).integrates_meanOn E).add ((y.map (grade h)).integrates_meanOn E')) fun t => by
    have a := rk_sup_add_inf E E'
    have b : rk (grade h (y t)) ≤ rk (grade h (y t) ⊓ E) + rk (grade h (y t) ⊓ E') :=
      (rk_mono (sup_le_sup (le_inf le_sup_left inf_le_right) (le_inf le_sup_right inf_le_right))).trans (rk_sup_le ..)
    rw [h.sup_eq_top, h.inf_eq_bot, rk_bot] at a
    rw [map_apply]; split_ifs <;> linarith
  simp only [pair_shift_right, pair_ind]; linarith

omit h [CompleteSpace α] [RankLattice α] in
theorem isLat_comparable : IsLat fun X : α => X ≤ E ∨ E ≤ X :=
  ⟨by simp, by simp, by rintro a b (p | p) (q | q) <;> simp [inf_le_of_left_le, inf_le_of_right_le, *],
    by rintro a b (p | p) (q | q) <;> simp [le_sup_of_le_left, le_sup_of_le_right, *]⟩

omit h in
theorem add_comparable (s : z.In fun X => X ≤ E ∨ E ≤ X) (x : X ≤ E ∨ E ≤ X) (c : ℝ) : (z + c • ind X).In fun X => X ≤ E ∨ E ≤ X :=
  s.add (.smul (fun t => by rw [ind_apply]; split_ifs <;> simp [x]) isLat_comparable c) isLat_comparable (isClosed_Iic.union isClosed_Ici)

theorem d2_grade_le (s : z.In fun X => X ≤ E ∨ E ≤ X) {c : ℝ} (p : 0 ≤ c) (y y' : Flag α) :
    d2 (y.map (grade h) + z) (y'.map (grade h) + z) ≤ d2 (y + (z + c • ind E)) (y' + (z + c • ind E)) := by
  have fix {z : Flag α} (s : z.In fun X => X ≤ E ∨ E ≤ X) t : grade h (z t) = z t := by simpa using grade_inf h (s t) ⊤
  have s' := add_comparable s (.inl le_rfl) c
  have par (y : Flag α) : 0 ≤ pair (y.map (grade h)) (c • ind E) + pair (y.map (grade h)) (c • (ind E').shift (-1)) := by
    simpa only [pair_smul_right _ _ p, mul_add] using mul_nonneg p (pair_grade h y)
  have e (y : Flag α) : y.map (grade h) + z = (y + (z + c • ind E)).map (grade h) + c • (ind E').shift (-1) := by
    rw [(isSpec_grade h).scales.map_add fun a b => by rw [fix s', grade_inf h (s' b)], show (z + c • ind E).map (grade h) = z + c • ind E from Flag.ext (fix s'), add_cancel (by simp [← Flag.smul_add _ _ p, ind_opposite h]) (par y) ((show z.map (grade h) = z from Flag.ext (fix s)) ▸ par z)]
  grw [e, e, d2_add_le, (isSpec_grade h).d2_le]

end

variable {L : Lin} [World L] {G : L.SubspaceFlag → L.SubspaceFlag}

inductive IsGrading : (L.SubspaceFlag → L.SubspaceFlag) → Prop
  | id : IsGrading id
  | step {E E' : L.Sub Unit} (h : IsCompl E E') : Neutral E → Neutral E' → IsGrading (·.map (grade h))
  | comp {G G'} : IsGrading G → IsGrading G' → IsGrading (G ∘ G')

theorem IsGrading.d2_le (g : IsGrading G) (y z) : d2 (G y) (G z) ≤ d2 y z := by
  induction g generalizing y z with
  | id => rfl
  | step h => exact (isSpec_grade h).d2_le y z
  | comp _ _ a b => exact (a ..).trans (b ..)

theorem IsGrading.height_le (g : IsGrading G) (y) : (G y).height ≤ y.height := by
  induction g generalizing y with
  | id => rfl
  | @step E E' h n n' =>
    refine MeasureTheory.lintegral_mono fun t => ?_
    grw [map_apply, grade_apply, eheight_sup_le, eheight_inf_le _ E', eheight_eq_zero.2 n', add_zero, eheight_inf_add_sup, eheight_eq_zero.2 n, add_zero]
  | comp _ _ a b => exact (a _).trans (b _)

theorem exists_grading [HasCopies L] {R : L.SubspaceFlag} {S : Set Site} (c : S.Countable) (n : R.In (Neutral ·)) (o : R.In (On Sᶜ ·)) {ε : ℝ} (e : 0 < ε) :
    ∃ G, IsGrading G ∧ ∀ y y' : L.SubspaceFlag, y'.In (On S ·) → d2 (G y) y' ≤ d2 (y + R) (y' + R) + ε := by
  obtain ⟨R', fin, near, -, -, m⟩ := exists_isFinite R (half_pos e)
  suffices (∀ t, R'.In fun X => X ≤ R' t ∨ R' t ≤ X) ∧ ∃ G, IsGrading G ∧ ∀ y y' : L.SubspaceFlag, y'.In (On S ·) → d2 (G y) y' ≤ d2 (y + R') (y' + R') by
    refine this.2.imp fun G g => ⟨g.1, fun y y' o => ?_⟩
    grw [g.2 y y' o, d2_triangle _ (y + R), d2_triangle (y + R) (y' + R), d2_add_add_le y y, d2_add_add_le y' y', d2_comm R, near]
    simp only [d2_self]; linarith
  replace n := m _ (isLat_class _) n
  replace o := m _ (isLat_class _) o
  refine fin.induction (p := fun z => (∀ t, z.In fun X => X ≤ R' t ∨ R' t ≤ X) ∧ ∃ G, IsGrading G ∧
      ∀ y y' : L.SubspaceFlag, y'.In (On S ·) → d2 (G y) y' ≤ d2 (y + z) (y' + z))
    (fun a => ⟨fun _ t => by rw [const_apply]; split_ifs <;> simp, _, .id, fun y y' _ => by simpa using d2_add_le (y.shift a) (y'.shift a) (const (-a))⟩)
    fun z a p t ⟨s, G, g, l⟩ => ⟨fun u => add_comparable (s u) ((le_total u t).imp (R'.antitone ·) (R'.antitone ·)) a, ?_⟩
  obtain ⟨E, e⟩ := (Integers.constants L).exists_incl (n t)
  obtain ⟨E', h⟩ := Laurent.exists_isCompl_of_richOperatorField
    (.of_image (Integers.constants L).incl (Integers.rich (Integers.constants L).range_incl.ge)) E
  obtain ⟨U, sub, cU, u⟩ := On.exists_countable (o t)
  obtain ⟨σ, fix, off⟩ := Motives.Recurrence.exists_move cU c (subset_compl_iff_disjoint_right.1 sub) ((Integers.constants L).incl E')
  replace h : IsCompl (R' t) (perm σ ((Integers.constants L).incl E')) := by
    rw [← On.fixed u fix, ← e]
    exact .of_eq (by simp only [← Hom.map_inf, h.inf_eq_bot]; simp) (by simp only [← Hom.map_sup, h.sup_eq_top]; simp)
  refine ⟨_, g.comp (.step h (n t) ((neutral_perm σ).2 ((Integers.constants L).range_incl.le (Galois.SitedFieldEmbedding.range_self _ E')))), fun y y' on => ?_⟩
  have : y'.map (grade h) = y' := Flag.ext fun u => grade_eq_self h (by
    have f := factors_on (L := L) (disjoint_compl_right (a := S))
    rw [f.rk_inf (on u) (o t), f.rk_inf (on u) off, ← mul_add, ← rk_sup_add_inf, h.sup_eq_top, h.inf_eq_bot]; simp)
  exact (l _ y' on).trans (by simpa only [this] using d2_grade_le h (s t) p.le y y')

theorem exists_corrected {I : Type*} {A : ℕ → I → L.SubspaceFlag} {e : ℕ → ℝ} (t : Tendsto e atTop (𝓝 0))
    (h : ∀ a, ∃ G, IsGrading G ∧ ∀ i, d2 (G (A (a + 1) i)) (A a i) + e (a + 1) ≤ e a) :
    ∃ (C : I → L.SubspaceFlag) (G : ℕ → L.SubspaceFlag → L.SubspaceFlag), G 0 = id ∧ (∀ a, IsGrading (G a)) ∧ ∀ a i, d2 (G a (A a i)) (C i) ≤ e a := by
  choose g is h using h
  let G (a : ℕ) : L.SubspaceFlag → L.SubspaceFlag := a.rec id fun a G => G ∘ g a
  have is a : IsGrading (G a) := a.rec .id fun a i => i.comp (is a)
  have key i a : ∀ b ≥ a, d2 (G b (A b i)) (G a (A a i)) ≤ e a - e b := Nat.le_induction (by simp) fun b _ l =>
    (d2_triangle _ _ _).trans ((add_le_add ((is b).d2_le (g b (A (b + 1) i)) _) l).trans (by linarith [h b i]))
  choose C c using fun i => exists_converges (y := fun a => G a (A a i)) fun ε p => by
    obtain ⟨N, c⟩ := Metric.cauchySeq_iff.1 t.cauchySeq ε p
    exact ⟨N, fun m k => (key i N m k).trans_lt (lt_of_abs_lt (c _ le_rfl m k))⟩
  exact ⟨C, G, rfl, is, fun a i => by
    simpa [d2_comm] using le_of_tendsto_of_tendsto ((c i).d2 (.const _)) (t.const_sub (e a)) (eventually_atTop.2 ⟨a, key i a⟩)⟩

end GaussianFoundations.SlidingFunctions.RecurrentFamily
end
end

-- Motives/Crossings/LocalMeasure.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
end GaussianFoundations.Crossings
section
open GaussianFoundations GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open scoped Pointwise
variable {Z : Flow} {A B B' C C' P P' : Z → ℝ} {a b : ℝ} {K K' U V : Set Z} {κ : Measure Z}

theorem GaussianFoundations.Zeros.Within.profile (w : Zeros.Within U B) : IsProfile B := .of_continuous w.1 w.2 w.3
theorem GaussianFoundations.Zeros.Within.isOpen (w : Zeros.Within U B) : Rules.IsOpenProfile B := .of_continuous w.profile w.1

theorem GaussianFoundations.Zeros.RadonOn.integrable_open (r : Zeros.RadonOn {1}ᶜ κ) (o : Rules.IsOpenProfile P) (s : 1 ∉ tsupport P) : Integrable P κ :=
  let ⟨_, h⟩ := o.3
  (integrableOn_iff_integrable_of_support_subset (subset_tsupport P)).1 (Measure.integrableOn_of_bounded (r.finite o.4 (by simpa)).ne
    o.2.measurable.aestronglyMeasurable (.of_forall fun z => (Real.norm_of_nonneg (o.1 z)).trans_le (h ⟨z, rfl⟩)))

variable (Z) in
theorem GaussianFoundations.Crossings.exists_rings : ∃ R : ℕ → Set Z, Monotone R ∧ (∀ n, IsCompact (R n) ∧ R n ⊆ {1}ᶜ) ∧ ∀ K, IsCompact K → K ⊆ {1}ᶜ → ∃ n, K ⊆ R n := by
  have := (isOpen_compl_singleton (x := (1 : Z))).locallyCompactSpace
  let R := CompactExhaustion.choice ({1}ᶜ : Set Z)
  refine ⟨fun n => Subtype.val '' R n, fun _ _ l => image_mono (R.subset l), fun n => ⟨(R.isCompact n).image continuous_subtype_val, Subtype.coe_image_subset ..⟩,
    fun K k s => (R.exists_superset_of_isCompact (IsInducing.subtypeVal.isCompact_preimage' k (by rwa [Subtype.range_coe]))).imp
      fun n h z m => ⟨⟨z, s m⟩, h m, rfl⟩⟩

variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem GaussianFoundations.Crossings.locLen_sup_add_inf {F G : L.Sheaf Unit} (s : sat F ≤ sat G) :
    ∀ᵐ v, locLen (F ⊔ G) v + locLen (F ⊓ G) v = locLen F v + locLen G v := by
  have prod (F : L.Sheaf Unit) : ∀ᵐ v, locLen (F.prod G) v = locLen F v + locLen G v := by
    filter_upwards [ae_integrableOn_tail F, ae_integrableOn_tail G] with v i j
    simp only [locLen, tail_prod, cork_prod_eq_add, add_sub_add_comm]; exact integral_add i j
  have ker : (F ⊓ G).prod G ⊓ .ker (.fst + .snd) = F.prod G ⊓ .ker (.fst + .snd) := by
    refine le_antisymm (by gcongr; simp) fun x ⟨⟨f, g⟩, k⟩ => ⟨⟨⟨f, ?_⟩, g⟩, k⟩
    exact show Mat.fst.app x ∈ G from eq_neg_of_add_eq_zero_left (show Mat.fst.app x + Mat.snd.app x = 0 by simpa using k) ▸ neg_mem (show Mat.snd.app x ∈ G from g)
  filter_upwards [locLen_exact (F := (F ⊓ G).prod G) (G := F.prod G) (.fst + .snd) (Lin.Sub.prod_mono inf_le_left le_rfl) (by simp [s]), prod F, prod (F ⊓ G)] with v h _ _
  rw [ker, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map, sup_eq_right.2 inf_le_right] at h; linarith

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

variable (c) in
theorem GaussianFoundations.Crossings.exists_bound (b : IsOpenProfile B) (q : IsOpenProfile C) (d : Disjoint (tsupport B) (tsupport C)) :
    (Crossing c.square 0 B C → c.square.cross 0 B C ≤ ∫ v, c.crossLen B C v) ∧
      ∃ P, Zeros.Within {1}ᶜ P ∧ ∀ᶠ α in c.square.thin, ∀ v a, 0 < c.crossTail B C v a → c.Vanishes P α v a := by
  obtain ⟨P, t, s, one⟩ := c.square.energy.exists_one_le ((IsCompact.inv b.4).mul q.4) (isOpen_compl_singleton (x := 1))
    (by rintro _ ⟨x, m, y, m', rfl⟩ e; exact d.notMem_of_mem_left m (inv_eq_of_mul_eq_one_right e ▸ m'))
  obtain ⟨x, hx⟩ := b.adj.3; obtain ⟨y, hy⟩ := q.3
  obtain ⟨r, hr⟩ := (IsCompact.inv b.4).bddAbove_image ((continuous_const (y := y)).div_exp continuous_id).continuousOn
  obtain ⟨m, p, z⟩ := exists_box_eq_zero c.square (max x r + 1)
  have w := (t.within s).smul (add_pos p one_pos).le
  obtain ⟨B₁, C₁, P₁, b₁, q₁, w, l, l', -, -, h, k⟩ := Inside.upper (c := c) (B := fun _ => x) (C := fun _ => y) ⟨w.isOpen,
    ⟨IsCompact.inv b.4, continuous_const, fun z => (b.adj.1 z).trans (hx ⟨z, rfl⟩)⟩, ⟨q.4, continuous_const, fun z => (q.1 z).trans (hy ⟨z, rfl⟩)⟩,
    fun a i b j => ⟨1, one_pos, c.square.box_le (le_sub_iff_add_le.2 (le_mul_of_one_le_right (by positivity) (one _ (mul_mem_mul i j)))) (by simp)
      (add_le_add (le_max_of_le_right (hr ⟨a, i, rfl⟩)) le_rfl) z⟩⟩ (w.4 · rfl)
  replace l : B ≤ B₁ := by
    suffices Z.adj B ≤ Z.adj B₁ by simpa using adj_mono this
    refine fun z => (em (z⁻¹ ∈ tsupport B)).elim (fun m => (hx ⟨z, rfl⟩).trans (l z m).le) fun m => le_of_eq_of_le ?_ (b₁.transpose.nonneg z)
    simp [Flow.adj, image_eq_zero_of_notMem_tsupport m]
  replace l' : C ≤ C₁ := fun z => (em _).elim (fun m => (hy ⟨z, rfl⟩).trans (l' z m).le) fun m => (image_eq_zero_of_notMem_tsupport m).trans_le (q₁.nonneg z)
  exact ⟨(h _ _ · l l'), P₁, w, k.mono fun α h v a p => h v a (p.trans_le (crossTail_mono b.profile q.profile b₁.self.profile q₁.self.profile l l'))⟩

theorem GaussianFoundations.Crossings.integral_crossLen (b : c.square.Fin B) (q : c.square.Fin C) (d : Disjoint (tsupport B) (tsupport C)) :
    Integrable (c.crossLen B C) ∧ ∫ v, c.crossLen B C v = c.square.cross 0 B C := by
  have h : Crossing c.square 0 B C := ⟨.zero, b, q, inf_eq_zero b.1.1 q.1.1 d⟩
  obtain ⟨F, l⟩ := (wide_gt (C := c.square) (mass (0 + B + C))).exists
  refine ⟨funext (width_mul_locLen_eq_crossLen F h l) ▸ (integrable_locLen _).const_mul _, le_antisymm ?_ ((exists_bound c b.1 q.1 d).1 h)⟩
  simp [← width_mul_locLen_eq_crossLen F h l, integral_const_mul, integral_locLen, ← (h.plain F l).2.1, F.width_pos]

theorem GaussianFoundations.Crossings.hid_sheaf_sup_eq_ht {k : ℕ} (a : c.square.Fin A) (b : c.square.Fin B) (q : c.square.Fin C) (d : Disjoint (tsupport B) (tsupport C))
    (m : mass (A + B + C) < k) : hid (sheaf (c.K k (A + B)) ⊔ sheaf (c.K k (A + C))) = ht (c.K k A) := by
  have h : Crossing c.square A B C := ⟨a, b, q, inf_eq_zero b.1.1 q.1.1 d⟩
  have K {φ} (f : c.square.Fin φ) (m : mass φ < k) : Bdl (c.K k φ) ∧ rk (c.K k φ) = k - mass φ ∧ ht (c.K k φ) = (k - mass φ) * comass φ + c.square.E φ :=
    ⟨by simpa using (c.square_fin_iff_subbundle f.1 m le_rfl).1 f, (c.rk_K f.profile k).trans (max_eq_left (sub_pos.2 m).le), by simpa using c.ht_K_eq_energy f m le_rfl⟩
  obtain ⟨-, _, _, _⟩ := h.masses
  have k₁ := K h.fin₁ (by linarith); have k₂ := K h.fin₂ (by linarith); have k₃ := K h.fin m
  have inf := h.sup_eq ▸ c.K_sup h.fin₁.profile h.fin₂.profile k
  have e v : locLen (sheaf (c.K k (A + B)) ⊔ sheaf (c.K k (A + C))) v = c.crossLen B C v := congrArg _ (funext fun x => by
    have := excAt_curve (c := c) a.profile b.profile q.profile (by rw [← mass_add a.profile (b.profile.sup q.profile), add_sup, h.sup_eq]; exact m.le) v x
    rw [excAt_eq_sub k₂.1 k₁.1, sup_comm, excess_eq_rank_sub_rank_inf₂, inf_comm, ← inf] at this
    linarith [k₂.2.1, k₃.2.1, mass_add a.profile b.profile])
  rw [hid, funext e, (integral_crossLen b q d).2, (cross_le a .zero b q d).antisymm (cross_le .zero a b q d), height_sheaf_sup k₁.1 k₂.1, ← inf,
    k₁.2.2, k₂.2.2, k₃.2.2, (K a (by linarith)).2.2]
  simp only [cross, mass_add, comass_add, h.fin₁.profile, a.profile, b.profile, q.profile]; ring

theorem GaussianFoundations.Crossings.ae_crossLen_add (h : Crossing c.square 0 B C) (h' : Crossing c.square 0 B C') :
    ∀ᵐ v, c.crossLen B (C + C') v = c.crossLen B C v + c.crossLen B C' v := by
  have k : Crossing c.square 0 B (C + C') := ⟨.zero, h.2, fin_add h.3 h'.3, funext fun z => by
    have a := congrFun h.4 z; have b := congrFun h'.4 z; simp only [Pi.inf_apply, Pi.add_apply, Pi.zero_apply] at *; grind⟩
  obtain ⟨F, l₁, l₂, l₃⟩ := ((wide_gt (C := c.square) (mass (0 + B + (C + C')))).and <| (wide_gt (mass (0 + B + C))).and (wide_gt (mass (C + B + C')))).exists
  have le := sheaf_mono (F.bundle_kernel_of_finite h.3) (F.K_anti h.3.profile k.3.profile (le_add_of_nonneg_right h'.3.1.1))
  filter_upwards [locLen_sup_add_inf (F := sheaf (F.K C)) (le_top.trans (k.plain F l₁).1.ge)] with v e
  rw [sup_left_comm, sup_eq_left.2 le, ← inf_sup_assoc_of_le _ le, ← sheaf_inf (F.bundle_kernel_of_finite h.3) (F.bundle_kernel_of_finite h.2), ← F.K_sup h.3.profile h.2.profile,
    show C ⊔ B = C + B by simpa [sup_comm B, add_comm B] using h.sup_eq, locLen_sheaf, zero_add] at e
  simp only [← width_mul_locLen_eq_crossLen F k l₁, ← width_mul_locLen_eq_crossLen F h l₂, ← width_mul_locLen_eq_crossLen F { h' with twist := h.3 } l₃, zero_add, ← e, mul_add]

variable (c) in
def GaussianFoundations.Crossings.Good (v : L.Place) : Prop := ∀ P, Zeros.Within {1}ᶜ P → ∃ᶠ α in c.square.thin, ∃ a ≥ 0, ¬c.Vanishes P α v a

variable (c) in
theorem GaussianFoundations.Crossings.exists_thin_seq : ∃ α : ℕ → Z → ℝ, (∀ n, IsProfile (α n)) ∧ Tendsto α atTop c.square.thin := by
  choose α h using fun n : ℕ => (c.square.eventually_diagonal n.one_div_pos_of_nat).exists
  exact ⟨α, (h · |>.1.1), c.square.hasBasis_thin.tendsto_right_iff.2 fun δ p =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds p)).mono fun n => (h n).mono⟩

variable (c) in
theorem GaussianFoundations.Crossings.ae_good : ∀ᵐ v, Good c v := by
  obtain ⟨R, -, k, all⟩ := exists_rings Z; obtain ⟨α, -, t⟩ := exists_thin_seq c
  choose Q q s one using fun n => c.square.energy.exists_one_le (k n).1 isOpen_compl_singleton (k n).2
  have this B C : ∀ᵐ v, Crossing c.square 0 B C → 0 < mass B → ∃ a ≥ 0, ¬c.Vanishes C B v a := eventually_imp_distrib_left.2 fun h => by
    obtain ⟨F, l⟩ := (wide_gt (C := c.square) (mass (0 + B + C))).exists
    filter_upwards [ae_tendsto_tail (sheaf (F.K (0 + B)) ⊔ sheaf (F.K (0 + C)))] with v t p
    obtain ⟨a, n, lt⟩ := ((eventually_ge_atTop 0).and (((tendsto_sub_nhds_zero_iff.2 t).const_mul F.width).eventually (gt_mem_nhds (by simpa using p)))).exists
    exact ⟨a + 1, by positivity, fun k => lt.ne ((width_mul_tail_sub_cork_eq_crossTail F h l v a).trans (k a ⟨n, lt_add_one a⟩))⟩
  filter_upwards [ae_all_iff.2 fun i : ℕ × ℕ × ℕ => this (α i.1) ((i.2.1 : ℝ) • Q i.2.2)] with v h P p
  obtain ⟨n, sub⟩ := all _ p.2 p.4; obtain ⟨x, le⟩ := p.isOpen.3
  have w := ((q n).within (s n)).smul ⌈x⌉₊.cast_nonneg
  refine t.frequently ((t.eventually (thin_within ((isClosed_tsupport _).compl_mem_nhds (w.4 · rfl)))).mono fun i ⟨w', f, m⟩ => ?_).frequently
  refine (h (i, _, n) ⟨.zero, f, ((q n).smul ⌈x⌉₊.cast_nonneg).1, inf_eq_zero w'.3 w.3 (disjoint_left.2 w'.4)⟩ m).imp fun a h =>
    ⟨h.1, fun k => h.2 (k.mono f.profile p.profile f.profile w.profile le_rfl fun z => ?_)⟩
  by_cases m : z ∈ tsupport P
  exacts [((le ⟨z, rfl⟩).trans (Nat.le_ceil x)).trans (le_mul_of_one_le_right (by simp) (one n z (sub m))), (image_eq_zero_of_notMem_tsupport m).trans_le (w.3 z)]

theorem GaussianFoundations.Crossings.exists_larger (w : Zeros.Within {1}ᶜ P) : ∃ Q, Zeros.Within {1}ᶜ Q ∧ ∀ z ∈ tsupport P, Q z = 1 :=
  let ⟨f, one, k, s, n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen w.2 isOpen_compl_singleton w.4; ⟨f, ⟨f.2, k, (n · |>.1), s⟩, one⟩

variable (c) in
theorem GaussianFoundations.Crossings.inside_point (σ : Z) (p : IsOpenProfile P) (w : Zeros.Within U C) (l : ∀ y ∈ tsupport C, C y / Z.exp σ < P (σ * y)) :
    Inside c P {σ} 0 (tsupport C) C := ⟨p, ⟨isCompact_singleton, continuous_const, le_rfl⟩, ⟨w.2, w.1, w.3⟩, by
  rintro _ rfl y m; exact .symm (.of_lt (div_nonneg (w.3 y) (Z.exp_pos _).le) (l y m))⟩

namespace GaussianFoundations.Crossings.Good
end GaussianFoundations.Crossings.Good
section
open GaussianFoundations GaussianFoundations.Crossings GaussianFoundations.Crossings.Good
variable (g : Good c v)
include g

theorem GaussianFoundations.Crossings.Good.bounded (b : IsOpenProfile B) (q : IsOpenProfile C) (d : Disjoint (tsupport B) (tsupport C)) : ∃ a ≥ 0, ∀ᶠ v in 𝓝 v, c.crossTail B C v a = 0 := by
  obtain ⟨P, w, h⟩ := (exists_bound c b q d).2
  obtain ⟨α, ⟨a, n, k⟩, h, p, -⟩ := ((g P w).and_eventually (h.and (thin_within univ_mem))).exists
  exact ⟨a, n, mem_of_superset ((isClosed_vanishes p.profile w.profile a).compl_mem_nhds k) fun v k =>
    (not_lt.1 (mt (h v a) k)).antisymm (crossTail_nonneg b.profile q.profile)⟩

theorem GaussianFoundations.Crossings.Good.add (b : IsOpenProfile B) (q : Zeros.Within (tsupport B)ᶜ C) (q' : Zeros.Within (tsupport B)ᶜ C') :
    c.crossLen B (C + C') v = c.crossLen B C v + c.crossLen B C' v := by
  have s := q.add q'
  obtain ⟨a, n, h⟩ := g.bounded b s.isOpen (disjoint_right.2 s.4)
  have eq {v B' D} (h : c.crossTail B (C + C') v a = 0) (p : IsProfile B') (d : IsProfile D) (l : B' ≤ B) (l' : D ≤ C + C') :=
    crossLen_eq p d (((crossTail_mono p d b.profile s.profile l l').trans h.le).antisymm (crossTail_nonneg p d))
  obtain ⟨f, x, hf⟩ := exists_inner c.square b; obtain ⟨k, y, hk⟩ := exists_inner c.square q.isOpen; obtain ⟨k', y', hk'⟩ := exists_inner c.square q'.isOpen
  rw [eq h.self_of_nhds x.2 s.profile le_rfl le_rfl, eq h.self_of_nhds x.2 y.2 le_rfl (le_add_of_nonneg_right q'.3),
    eq h.self_of_nhds x.2 y'.2 le_rfl (le_add_of_nonneg_left q.3)]
  refine tendsto_nhds_unique ((x.crossTo (y.add y') n v).congr fun i => ?_) ((x.crossTo y n v).add (x.crossTo y' n v))
  have co {D} (d : IsProfile D) := continuous_crossTo (c := c) (x.1 i) d n
  have cr {C D} (q : Zeros.Within (tsupport B)ᶜ C) (h : c.square.Fin D ∧ Within D C) : Crossing c.square 0 (f i) D :=
    ⟨.zero, (hf i).1, h.1, inf_eq_zero (x.1 i).1 h.1.1.1 (disjoint_of_within (hf i).2 h.2 (inf_eq_zero b.1 q.3 (disjoint_right.2 q.4)))⟩
  refine of_ae h (isClosed_eq (co ((y.add y').1 i)) ((co (y.1 i)).add (co (y'.1 i)))) ((ae_crossLen_add (cr q (hk i)) (cr q' (hk' i))).mono fun v e h => ?_)
  have l := (hf i).2.le b; have l₁ := (hk i).2.le q.isOpen; have l₂ := (hk' i).2.le q'.isOpen
  rwa [eq h (x.1 i) ((y.add y').1 i) l (add_le_add l₁ l₂), eq h (x.1 i) (y.1 i) l (le_add_of_le_of_nonneg l₁ q'.3),
    eq h (x.1 i) (y'.1 i) l (le_add_of_nonneg_of_le q.3 l₂)] at e

theorem GaussianFoundations.Crossings.Good.smul (b : IsOpenProfile B) (q : Zeros.Within (tsupport B)ᶜ C) (n : 0 ≤ a) : c.crossLen B (a • C) v = a * c.crossLen B C v := by
  simpa using Zeros.linear_of_additive (f := fun t => c.crossLen B (t • C) v) (fun s p t p' => by simp only [add_smul, g.add b (q.smul p) (q.smul p')])
    (fun t p => crossLen_nonneg b.profile (q.smul p).profile) n

theorem GaussianFoundations.Crossings.Good.converges (w : Zeros.Within {1}ᶜ P) : ∃ x, Tendsto (fun α => c.crossLen α P v / mass α) c.square.thin (𝓝 x) := by
  have ev {P} (w : Zeros.Within {1}ᶜ P) := thin_within (c := c) ((isClosed_tsupport P).compl_mem_nhds (w.4 · rfl))
  have key {P P'} (w : Zeros.Within {1}ᶜ P) (w' : Zeros.Within {1}ᶜ P') (l : ∀ y ∈ tsupport P, P y < P' y) :
      ∃ s ∈ c.square.thin, ∀ α ∈ s, ∀ β ∈ s, c.crossLen α P v / mass α ≤ c.crossLen β P' v / mass β := by
    obtain ⟨B₁, C₁, P₁, b, q, p, l₁, l₂, l₃, -, -, h⟩ := (inside_point c 1 w'.isOpen w (by simpa)).upper (w'.4 · rfl)
    refine ⟨_, (ev w').and (h.and (thin_le b.2 b.nonneg (by simpa [Flow.adj] using l₁))), fun α ⟨⟨_, f, m⟩, _, le⟩ β ⟨⟨s, f', m'⟩, h, _⟩ => ?_⟩
    obtain ⟨a, -, z⟩ := g.bounded f'.1 w'.isOpen (disjoint_left.2 s.4)
    refine (div_le_iff₀ m).2 (crossLen_le f.profile w.profile (div_nonneg (crossLen_nonneg f'.profile w'.profile) m'.le)
      (le_antisymm (le_of_not_gt fun pos => ?_) (crossTail_nonneg f.profile w.profile)))
    obtain ⟨x, lt, pos⟩ := exists_gt_crossTail f.profile w.profile pos
    exact ((div_lt_iff₀ m').1 lt).not_ge (((h v x (pos.trans_le (crossTail_mono f.profile w.profile b.self.profile q.self.profile le
      (Within.le ⟨w.profile, w.1, l₂⟩ q.self.isOpen)))).mono f'.profile p.profile f'.profile w'.profile le_rfl l₃).le_crossLen f'.profile w'.profile z.self_of_nhds)
  obtain ⟨Q, q, one⟩ := exists_larger w; obtain ⟨R, r, one'⟩ := exists_larger q
  obtain ⟨s, m, h⟩ := key q (q.add r) fun y m => by simp [one' y m]
  obtain ⟨β, b⟩ := Filter.nonempty_of_mem m
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩)
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p (c.crossLen β (Q + R) v / mass β)
  obtain ⟨t, m', k⟩ := key w (w.add (q.smul p.le)) fun y m => by simp [one y m, p]
  have m := inter_mem m' (inter_mem m ((ev w).and (ev q)))
  suffices ∀ α ∈ _, ∀ α' ∈ _, c.crossLen α P v / mass α - c.crossLen α' P v / mass α' < ε from
    ⟨_, image_mem_map m, forall_mem_image.2 fun α i => forall_mem_image.2 fun α' j => abs_sub_lt_iff.2 ⟨this α i α' j, this α' j α i⟩⟩
  intro α i α' ⟨j, j', ⟨x, f, _⟩, y, _⟩
  have q := q.mono (subset_compl_comm.1 y.4)
  grw [k α i.1 α' j, g.add f.1 (w.mono (subset_compl_comm.1 x.4)) (q.smul p.le), g.smul f.1 q p.le, add_div, add_sub_cancel_left, mul_div_assoc, h α' j' β b]
  linarith

theorem GaussianFoundations.Crossings.Good.exists_limit : ∃ κ, c.IsLimit v κ := by
  choose! φ t using fun P => g.converges (P := P)
  have ev {P} (w : Zeros.Within {1}ᶜ P) := thin_within (c := c) ((isClosed_tsupport P).compl_mem_nhds (w.4 · rfl))
  obtain ⟨κ, r, e⟩ := Zeros.riesz isOpen_compl_singleton (φ := φ) (fun P Q p q => tendsto_nhds_unique_of_eventuallyEq (t _ (p.add q)) ((t P p).add (t Q q)) (by
      filter_upwards [ev p, ev q] with α x y
      rw [g.add x.2.1.1 (p.mono (subset_compl_comm.1 x.1.4)) (q.mono (subset_compl_comm.1 y.1.4)), add_div]))
    fun P p => ge_of_tendsto (t P p) ((ev p).mono fun α x => div_nonneg (crossLen_nonneg x.1.profile p.profile) x.2.2.le)
  exact ⟨κ, r, fun b q => (g.bounded b.isOpen q.isOpen (disjoint_right.2 q.4)).imp fun _ h => h.2.self_of_nhds, fun p => e _ p ▸ t _ p⟩

end

theorem GaussianFoundations.Crossings.Inside.vanishes (h : Inside c P K B K' C) (one : 1 ∉ K') : ∃ B₁, c.square.energy.Tame B₁ ∧ (∀ x ∈ K, B x < B₁ x) ∧
    ∀ v κ, c.IsLimit v κ → c.Vanishes P B₁ v (∫ y in K', C y ∂κ) := by
  obtain ⟨B₁, C₁, b, q, l, l', k⟩ := h.lower one
  refine ⟨B₁, b, l, fun v κ lim => .of_le (a := ∫ y, C₁ y ∂κ) (.of_lt fun a m => ?_) ?_⟩
  · obtain ⟨α, k, lt, w, -, p⟩ := (k.and <| ((lim.tendsto q).eventually (lt_mem_nhds m.2)).and (thin_within univ_mem)).exists
    exact k v a ((crossTail_nonneg w.profile q.profile).lt_of_ne' fun z => ((lt_div_iff₀ p).1 lt).not_ge (crossLen_le w.profile q.profile m.1.le z))
  · exact (integral_mono_of_nonneg (.of_forall h.right.2.2) (lim.radon.integrable q).integrableOn
      (ae_restrict_of_forall_mem h.right.1.measurableSet (l' · · |>.le))).trans (setIntegral_le_integral (lim.radon.integrable q) (.of_forall q.3))

theorem GaussianFoundations.Crossings.Inside.bound (h : Inside c P K B K' C) (one : 1 ∉ tsupport P) : ∃ B₁ C₁, c.square.energy.Tame B₁ ∧ c.square.energy.Tame C₁ ∧
    (∀ x ∈ K, B x < Z.adj B₁ x) ∧ (∀ y ∈ K', C y < C₁ y) ∧ B₁ ⊓ C₁ = 0 ∧ c.square.cross 0 B₁ C₁ ≤ (∫ v, c.crossLen B₁ C₁ v) ∧
    ∀ v κ, c.IsLimit v κ → c.crossTail B₁ C₁ v (∫ z, P z ∂κ) = 0 := by
  obtain ⟨B₁, C₁, P₁, b, q, p, l₁, l₂, l₃, z, hid, k⟩ := h.upper one
  refine ⟨B₁, C₁, b, q, l₁, l₂, z, hid _ _ ⟨.zero, b.1, q.1, z⟩ le_rfl le_rfl,
    fun v κ lim => le_antisymm (le_of_not_gt fun pos => ?_) (crossTail_nonneg b.self.profile q.self.profile)⟩
  obtain ⟨a, lt, pos⟩ := exists_gt_crossTail b.self.profile q.self.profile pos
  replace lt := (integral_mono (lim.radon.integrable p) (lim.radon.integrable_open h.1 one) l₃).trans_lt lt
  obtain ⟨α, k, lt, w, -, m⟩ := (k.and <| ((lim.tendsto p).eventually (gt_mem_nhds lt)).and
    (thin_within ((isClosed_tsupport _).compl_mem_nhds (p.4 · rfl)))).exists
  obtain ⟨x, z⟩ := lim.bounded (w.mono (subset_univ _)) (p.mono (subset_compl_comm.1 w.4))
  exact ((div_lt_iff₀ m).1 lt).not_ge ((k v a pos).le_crossLen w.profile p.profile z)

variable (c) in
theorem GaussianFoundations.Crossings.exists_squeeze (σ : Z) (w : Zeros.Within U C) (p : Zeros.Within {1}ᶜ P) (p' : Zeros.Within {1}ᶜ P')
    (l : ∀ y ∈ tsupport P, P y < Z.exp σ * C (σ * y)) (l' : ∀ y ∈ tsupport C, Z.exp σ * C y < P' (σ⁻¹ * y)) :
    ∃ A, c.square.energy.Tame A ∧ 0 < A σ ∧ ∀ B, IsProfile B → B ≤ A → ∀ v κ, c.IsLimit v κ →
      c.Vanishes C B v (∫ z, P z ∂κ) ∧ c.crossTail B C v (∫ z, P' z ∂κ) = 0 := by
  obtain ⟨A, a, l₁, h⟩ := (inside_point c σ w.isOpen p fun y m => (div_lt_iff₀' (Z.exp_pos σ)).2 (l y m)).vanishes (p.4 · rfl)
  obtain ⟨A', C₁, a', q, l₂, l₃, -, -, k⟩ := (inside_point c σ⁻¹ p'.isOpen w (by simpa [mul_comm] using l')).bound (p'.4 · rfl)
  refine ⟨_, a.inf a', lt_min (l₁ σ rfl) (by simpa [Flow.adj, Z.exp_pos] using l₂), fun B b l v κ lim => ⟨?_, ?_⟩⟩
  · rw [← setIntegral_tsupport]; exact (h v κ lim).mono a.self.profile w.profile b w.profile (l.trans inf_le_left) le_rfl
  · exact ((crossTail_mono b w.profile a'.self.profile q.self.profile (l.trans inf_le_right) (Within.le ⟨w.profile, w.1, l₃⟩ q.self.isOpen)).trans
      (k v κ lim).le).antisymm (crossTail_nonneg b w.profile)

end
end
end

-- Motives/Crossings/Measure.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open Zeros (RadonOn corr)
open scoped Pointwise ENNReal
variable {Z : Flow} {A B C P : Z → ℝ} {a b : ℝ} {K U V : Set Z} {κ : Measure Z} {z : Z}

theorem eq_zero_of_local {f : (Z → ℝ) → ℝ} (add : ∀ A B, Zeros.Within U A → Zeros.Within U B → f (A + B) = f A + f B)
    (h : ∀ σ ∈ U, ∀ ε > 0, ∃ V ∈ 𝓝 σ, ∀ B, Zeros.Within U B → tsupport B ⊆ V → |f B| ≤ mass B * ε) (w : Zeros.Within U B) : f B = 0 := by
  refine abs_nonpos_iff.1 (le_of_forall_mul (mass B) fun ε p => ?_)
  choose V m h using fun σ m => h σ m ε p
  obtain ⟨t, s⟩ := IsCompact.elim_nhds_subcover' w.2 (fun σ m => interior (V σ (w.4 m))) fun _ _ => interior_mem_nhds.2 (m ..)
  obtain ⟨g, sub, one, n, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact (s := fun i => interior (V _ (w.4 (t.equivFin.symm i).1.2)))
    (fun _ => isOpen_interior) w.2 (s.trans (iUnion₂_subset fun x m => subset_iUnion_of_subset (t.equivFin ⟨x, m⟩) (by rw [Equiv.symm_apply_apply])))
  have (s : Finset _) : Zeros.Within U (∑ i ∈ s, ⇑(g i) * B) ∧ |f (∑ i ∈ s, ⇑(g i) * B)| ≤ mass (∑ i ∈ s, ⇑(g i) * B) * ε :=
    Finset.sum_induction _ (fun B => Zeros.Within U B ∧ |f B| ≤ mass B * ε)
      (fun A B a b => ⟨a.1.add b.1, by grw [add A B a.1 b.1, abs_add_le, a.2, b.2, mass_add a.1.profile b.1.profile, add_mul]⟩)
      ⟨.zero, by simpa using add 0 0 .zero .zero⟩ fun i _ =>
        have w : Zeros.Within U (⇑(g i) * B) := ⟨(g i).2.mul w.1, w.2.mul_left, fun z => mul_nonneg (n i z).1 (w.3 z), tsupport_mul_subset_right.trans w.4⟩
        ⟨w, h _ _ _ w (tsupport_mul_subset_left.trans ((sub i).trans interior_subset))⟩
  have e : ∑ i, ⇑(g i) * B = B := Finset.sum_mul _ _ B ▸ funext fun z => by
    by_cases m : z ∈ tsupport B
    exacts [(congrArg (· * B z) (one m)).trans (one_mul _), by simp [image_eq_zero_of_notMem_tsupport m]]
  simpa [e] using (this .univ).2

theorem radon_of (null : κ {1} = 0) (h : ∀ K, IsCompact K → K ⊆ {1}ᶜ → κ K < ∞) : RadonOn {1}ᶜ κ := by
  obtain ⟨R, -, k, all⟩ := exists_rings Z
  have : SigmaFinite κ := ⟨⟨⟨fun n => {1} ∪ R n, fun _ => trivial, fun n => measure_union_lt_top (by simp [null]) (h _ (k n).1 (k n).2),
    iUnion_eq_univ_iff.2 fun z => (em (z = 1)).elim (⟨0, .inl ·⟩) fun ne => (all {z} isCompact_singleton (singleton_subset_iff.2 ne)).imp fun _ s => .inr (s rfl)⟩⟩⟩
  exact ⟨by simpa, h _, inferInstance⟩

theorem exists_outer (k : IsCompact K) (s : K ⊆ {1}ᶜ) : ∃ g : ℕ → Z → ℝ, (∀ n, Zeros.Within {1}ᶜ (g n) ∧ ∀ z ∈ K, g n z = 1) ∧
    ∀ κ, RadonOn {1}ᶜ κ → Tendsto (fun n => ∫ z, g n z ∂κ) atTop (𝓝 (κ.real K)) := by
  obtain ⟨g, one, k', s', n⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen k isOpen_compl_singleton s
  have w (i) : Zeros.Within {1}ᶜ fun z => k.isClosed.apprSeq i z * g z :=
    ⟨by fun_prop, HasCompactSupport.mul_left k', fun z => mul_nonneg (by simp) (n z).1, tsupport_mul_subset_right.trans s'⟩
  refine ⟨_, fun i => ⟨w i, fun z m => by simp [one m, HasOuterApproxClosed.apprSeq_apply_eq_one _ _ m]⟩, fun κ r => ?_⟩
  rw [← integral_indicator_one k.measurableSet]
  refine tendsto_integral_of_dominated_convergence g (w · |>.1.aestronglyMeasurable) (r.integrable ⟨g.2, k', (n · |>.1), s'⟩)
    (fun i => .of_forall fun z => (Real.norm_of_nonneg ((w i).3 z)).trans_le (mul_le_of_le_one_left (n z).1
      (HasOuterApproxClosed.apprSeq_apply_le_one k.isClosed i z))) (.of_forall fun z => ?_)
  convert (NNReal.tendsto_coe.2 (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq k.isClosed) z)).mul_const (g z)
  by_cases m : z ∈ K; exacts [by simp [m, one m], by simp [m]]

theorem measurable_of_integral {X : Type*} [MeasurableSpace X] {κ : X → Measure Z} (r : ∀ x, RadonOn {1}ᶜ (κ x))
    (h : ∀ P, Zeros.Within {1}ᶜ P → Measurable fun x => ∫ z, P z ∂κ x) : Measurable κ := by
  have cpt {K} (k : IsCompact K) (s : K ⊆ {1}ᶜ) : Measurable (κ · K) := by
    obtain ⟨g, w, t⟩ := exists_outer k s
    simpa only [ofReal_measureReal ((r _).finite k s).ne] using
      (measurable_of_tendsto_metrizable (fun i => h _ (w i).1) (tendsto_pi_nhds.2 fun x => t _ (r x))).ennreal_ofReal
  obtain ⟨R, mono, k, all⟩ := exists_rings Z
  have res n : Measurable fun x => (κ x).restrict (R n) :=
    have this x := isFiniteMeasure_restrict.2 ((r x).finite (k n).1 (k n).2).ne
    .measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
      (fun s c => by simpa only [Measure.restrict_apply' (k n).1.measurableSet] using cpt ((k n).1.inter_left c) (inter_subset_right.trans (k n).2))
      (by simpa using cpt (k n).1 (k n).2)
  refine Measure.measurable_of_measurable_coe _ fun s m => ?_
  convert Measurable.iSup fun n => (Measure.measurable_coe m).comp (res n) with x
  refine .trans ?_ (Measure.restrict_iUnion_apply_eq_iSup mono.directed_le m)
  rw [Measure.restrict_eq_self_of_ae_mem (mem_of_superset (r x).null fun z m => by simpa using all {z} isCompact_singleton (singleton_subset_iff.2 m))]

theorem corr_shift_self_pos (w : Zeros.Within U B) (p : 0 < B 1) (z) : 0 < corr B (Z.shift z B) z := by
  have := w.1
  simp only [corr, Flow.shift, mul_inv_cancel_right]
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) ((Z.continuous_exp.mul w.1).mul w.1) w.2.mul_left
    (fun x => mul_nonneg (w.exp.3 x) (w.3 x)) (by simp [p.ne'])

theorem tsupport_shift (z : Z) : tsupport (Z.shift z B) = (· * z⁻¹) ⁻¹' tsupport B := tsupport_comp_eq_preimage B (Homeomorph.mulRight z⁻¹)

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

theorem Good.len (g : Good c v) (lim : c.IsLimit v κ) (b : Zeros.Within U B) (q : Zeros.Within (tsupport B)ᶜ C) :
    c.crossLen B C v = ∫ z, corr B C z ∂κ := by
  have sw {B} (b : Zeros.Within (tsupport C)ᶜ B) := q.mono (subset_compl_comm.1 b.4)
  have comm {B} (b : Zeros.Within (tsupport C)ᶜ B) := crossLen_comm (c := c) (v := v) b.profile q.profile
  have co := q.1
  refine sub_eq_zero.1 (eq_zero_of_local (f := fun B => c.crossLen B C v - ∫ z, corr B C z ∂κ) (fun A B a b => ?_) (fun σ m ε p => ?_)
    (b.mono (subset_compl_comm.1 q.4)))
  · have i {B} (b : Zeros.Within (tsupport C)ᶜ B) := lim.radon.integrable (b.within_compl_one_corr_of_disjoint q (disjoint_left.2 b.4))
    have j {B} (b : Zeros.Within (tsupport C)ᶜ B) z : Integrable fun σ => Z.exp σ * B σ * C (σ * z) :=
      (b.exp.1.mul (by fun_prop)).integrable_of_hasCompactSupport b.exp.2.mul_right
    have e z : corr (A + B) C z = corr A C z + corr B C z := by simpa only [corr, Pi.add_apply, mul_add, add_mul] using integral_add (j a z) (j b z)
    simp only [comm (a.add b), g.add q.isOpen a b, comm a, comm b, e, integral_add (i a) (i b)]; ring
  have ts (B : Z → ℝ) : tsupport (fun z => B (σ * z)) = _ := tsupport_comp_eq_preimage B (Homeomorph.mulLeft σ)
  let F z := Z.exp σ * C (σ * z)
  have f : Zeros.Within {1}ᶜ F := ⟨by fun_prop, (q.profile.pullback σ).3, (q.profile.pullback σ).1,
    tsupport_mul_subset_right.trans (by simpa [ts] using m)⟩
  obtain ⟨Q, w, one⟩ := exists_larger f
  have nQ := integral_nonneg (μ := κ) w.3; have nF := integral_nonneg (μ := κ) f.3
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p ((∫ z, Q z ∂κ) + (∫ z, F z ∂κ) + 2)
  have sub : tsupport (fun z => max (F z - η) 0) ⊆ {z | η ≤ F z} := closure_minimal (fun z m => by simp at m; exact m.le) (isClosed_le (by fun_prop) f.1)
  have sub' := sub.trans fun z m => subset_tsupport F (p.trans_le m).ne'
  have lo : Zeros.Within {1}ᶜ fun z => max (F z - η) 0 := ⟨by fun_prop, f.2.mono' ((subset_tsupport _).trans sub'), fun _ => le_max_right .., sub'.trans f.4⟩
  obtain ⟨A, a, pos, h⟩ := exists_squeeze c σ q lo (f.add (w.smul p.le)) (fun y m => max_lt (sub_lt_self _ p) (p.trans_le (sub m))) fun y m => by
    have := one (σ⁻¹ * y) (closure_mono (fun z => mul_ne_zero (Z.exp_pos σ).ne') ((ts C).ge (by simpa)))
    simp [F, this, p]
  obtain ⟨δ, p', near⟩ := lim.radon.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton f p
  have t : Tendsto (σ⁻¹ * ·) (𝓝 σ) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨_, (a.2.continuousAt.eventually (lt_mem_nhds (half_lt_self pos))).and <| (t.eventually_mem (ball_mem_nhds 1 p')).and
    (((Z.continuous_exp.tendsto 1).comp t).eventually_mem (closedBall_mem_nhds _ (lt_min p one_pos))), fun B b s => ?_⟩
  have α : Zeros.Within _ fun z => B (σ * z) := ⟨b.1.comp (by fun_prop), b.2.comp_homeomorph (.mulLeft σ), fun z => b.3 (σ * z), (ts B).subset.trans (preimage_mono s)⟩
  have e z : corr (fun z => B (σ * z)) F z = corr B C z := by
    rw [corr, corr, ← integral_mul_left_eq_self (fun x => Z.exp x * B x * C (x * z)) σ]; congr 1; ext; simp [F, mul_assoc]; ring
  replace near := near _ (α.mono fun z m => by simpa using (α.4 m).2.1)
  have mean := α.mean (a := 1) (ε := min η 1) Z.continuous_exp fun z m => by simpa [Real.dist_eq] using m.2.2
  simp only [mul_comm (B _), Zeros.mass, integral_mul_left_eq_self, e, Zeros.comass] at mean near
  obtain ⟨x, le⟩ := b.isOpen.3
  obtain ⟨r, n, lt⟩ := exists_pos_mul_lt (half_pos pos) x
  have b' := b.smul n.le
  obtain ⟨h₁, h₂⟩ := h _ b'.profile (fun z => by
    by_cases m : z ∈ tsupport B
    · exact (mul_le_mul_of_nonneg_left (le ⟨z, rfl⟩) n.le).trans (by linarith [(s m).1])
    · simpa [image_eq_zero_of_notMem_tsupport m] using a.nonneg z) v κ lim
  replace h₁ := h₁.le_crossLen b'.profile q.profile h₂
  replace h₂ := crossLen_le b'.profile q.profile (integral_nonneg (f.add (w.smul p.le)).3) h₂
  have sum {P} (k : Zeros.Within {1}ᶜ P) : ∫ z, (P + η • Q) z ∂κ = ∫ z, P z ∂κ + η * ∫ z, Q z ∂κ :=
    (integral_add (lim.radon.integrable k) (lim.radon.integrable (w.smul p.le))).trans (congrArg _ (integral_const_mul ..))
  have h₃ := integral_mono (lim.radon.integrable f) (lim.radon.integrable (lo.add (w.smul p.le))) fun z => by
    by_cases m : z ∈ tsupport F
    · simp [one z m, ← sub_le_iff_le_add]
    · exact (image_eq_zero_of_notMem_tsupport m).trans_le ((lo.add (w.smul p.le)).3 z)
  rw [comm b', g.smul q.isOpen b n.le, ← comm b, mass_smul, mul_left_comm, mul_le_mul_iff_right₀ n] at h₁ h₂
  rw [sum f] at h₂; rw [sum lo] at h₃
  have nB := mass_nonneg b.profile
  have m₁ := abs_le.1 (mean.trans (mul_le_mul_of_nonneg_left (min_le_left ..) nB))
  have m₂ := abs_le.1 (mean.trans (mul_le_mul_of_nonneg_left (min_le_right ..) nB))
  rw [abs_le] at near ⊢; unfold mass at *
  constructor <;> linarith [near.1, near.2, mul_le_mul_of_nonneg_left h₃ nB, mul_le_mul_of_nonneg_left small.le nB,
    mul_le_mul_of_nonneg_left m₁.1 nF, mul_le_mul_of_nonneg_left m₁.2 nF, mul_le_mul_of_nonneg_left m₂.2 p.le]

theorem crossTail_of_apart (b : IsOpenProfile B) (q : IsOpenProfile C) (h : ∀ x y, 0 < B x → 0 < C y → x⁻¹ * y ∉ c.stab v) :
    c.crossTail B C v 0 = 0 := by
  obtain ⟨f, x, hf⟩ := exists_inner c.square b; obtain ⟨g, y, hg⟩ := exists_inner c.square q
  refine le_antisymm (le_of_tendsto' (x.crossTail y v 0) fun n => ?_) (crossTail_nonneg x.2 y.2)
  replace h s (m : s ∈ tsupport (f n)) s' (m' : s' ∈ tsupport (g n)) :=
    h s s' (((x.1 n).1 s).trans_lt ((hf n).2.3 s m)) (((y.1 n).1 s').trans_lt ((hg n).2.3 s' m'))
  have p (i : Bool) : IsProfile (cond i (f n) (g n)) := i.rec (y.1 n) (x.1 n)
  have t := c.tendsto_corank_val v (fun i => (p i).3) (fun i => c.pureOn_graph (p i) (subset_tsupport _)) (by
    rintro (_ | _) (_ | _) ne s m s' m' k
    exacts [ne rfl, h s' m' s m (by simpa using inv_mem k), h s m s' m' k, ne rfl])
  refine ge_of_tendsto (sub_self (G := ℝ) _ ▸ t.const_sub _) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (f n ⊔ g n))).mono fun k l => ?_)
  have e := (excess_val_le_excessAt _ _ v 0).trans (excAt_curve (c := c) (k := k) .zero (x.1 n) (y.1 n) (by simpa) v 0).le
  rw [zero_add, zero_add, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, c.rk_K (y.1 n), mass] at e
  rw [Fintype.sum_bool, c.mass_graph (p _), c.mass_graph (p _), Fibres.corank, Nat.card_fin,
    show Lin.Sub.inter _ = val v (c.K k (g n)) ⊓ val v (c.K k (f n)) by apply Lin.Sub.ext; intro; simp [Curve.K]]
  dsimp only [cond]; linarith [le_max_left (k - ∫ σ, g n σ) 0]

theorem ae_excAt_val {ι : Type} [Finite ι] {K : (Z → ℝ) → L.Sub ι} (h : TopologicalSpace.IsSeparable (K '' {B | IsProfile B})) :
    ∀ᵐ v, ∀ B C, IsProfile B → IsProfile C → excessAtDepth (K B) (K C) v 0 = exc (val v (K B)) (val v (K C)) := by
  obtain ⟨s, n, sub⟩ := h.prod h
  filter_upwards [(ae_ball_iff n).2 fun x _ => ae_excAt_zero x.1 x.2] with v h B C b q
  have cl := isClosed_eq (continuous_excAt (ι := ι) continuous_fst continuous_snd v 0)
    (continuous_excess₃ ((val v).continuous.comp' continuous_fst) ((val v).continuous.comp' continuous_snd))
  have := cl.closure_subset_iff.2 h (@sub (K B, K C) ⟨⟨B, b, rfl⟩, C, q, rfl⟩)
  simpa only [mem_ofPred_eq] using this

theorem Good.support (g : Good c v) (lim : c.IsLimit v κ) {F : GaussianFoundations.Rules.Factor c.square}
    (h : ∀ B C, IsProfile B → IsProfile C → excessAtDepth (F.K B) (F.K C) v 0 = exc (val v (F.K B)) (val v (F.K C))) (ne : z ≠ 1) :
    z ∈ κ.support ↔ z ∈ c.stab v := by
  have key {U} (m : U ∈ 𝓝 z) : ∃ B, IsOpenProfile B ∧ 0 < mass B ∧ mass B ≤ F.width / 2 ∧ Zeros.Within U (corr B (Z.shift z B)) ∧
      0 < corr B (Z.shift z B) z ∧ (∀ x ∈ tsupport B, ∀ y ∈ tsupport (Z.shift z B), x⁻¹ * y ∈ U) ∧
      (c.crossTail B (Z.shift z B) v 0 = 0 ↔ corr B (Z.shift z B) =ᵐ[κ] 0) := by
    obtain ⟨V, n, s⟩ := mem_prod_self_iff.1 (nhds_prod_eq (X := Z) (Y := Z) ▸ Continuous.tendsto' (f := fun x : Z × Z => x.1⁻¹ * (x.2 * z)) (by fun_prop) (1, 1) z (by simp)
      (inter_mem m (compl_singleton_mem_nhds ne)))
    obtain ⟨B, ⟨b, f, p⟩, d, l⟩ := ((thin_within (c := c) n).and <| (c.square.eventually_diagonal one_pos).and (c.square.eventually_mass_le (half_pos F.width_pos))).exists
    replace s x (m : x ∈ tsupport B) y (m' : y ∈ tsupport (Z.shift z B)) : x⁻¹ * y ∈ U ∧ x⁻¹ * y ≠ 1 := by
      simpa using s (mk_mem_prod (b.4 m) (b.4 ((tsupport_shift z).le m')))
    have q : Zeros.Within (tsupport B)ᶜ (Z.shift z B) := ⟨b.1.comp (by fun_prop), (f.1.shift z).4, (f.1.shift z).1, fun x m m' => (s x m' x m).2 (by simp)⟩
    have w := b.within_compl_one_corr_of_disjoint q (disjoint_right.2 q.4)
    refine ⟨B, f.1, p, l, w.mono ((b.corr q).4.trans (mul_subset_iff.2 fun x m y m' => by simpa using (s _ m y m').1)), corr_shift_self_pos b d.pos z, (s · · · · |>.1), ?_⟩
    rw [← integral_eq_zero_iff_of_nonneg w.3 (lim.radon.integrable w), ← g.len lim b q]
    refine ⟨fun h => by simp [crossLen_eq b.profile q.profile h, crossTo], fun e => le_antisymm (le_of_not_gt fun pos => ?_) (crossTail_nonneg b.profile q.profile)⟩
    obtain ⟨a, lt, pos⟩ := exists_gt_crossTail b.profile q.profile pos
    obtain ⟨x, k⟩ := lim.bounded (b.mono (subset_univ _)) q
    have anti := antitone_crossTail (c := c) (v := v) b.profile q.profile
    rw [crossLen_eq b.profile q.profile (crossTail_of_le b.profile q.profile k (le_max_right a x))] at e
    exact e.not_gt ((setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => crossTail_nonneg b.profile q.profile) anti.intervalIntegrable.1).2
      (lt_of_lt_of_le (by simpa) (measure_mono (s := Ioc 0 a) fun y m => ⟨(pos.trans_le (anti m.2)).ne', m.1, le_max_of_le_left m.2⟩)))
  rw [Measure.mem_support_iff_forall]
  refine ⟨fun k => by_contra fun n => ?_, fun m U u => pos_iff_ne_zero.2 fun null => ?_⟩
  · obtain ⟨B, b, -, -, w, p, s, e⟩ := key ((c.isClosed_stab v).compl_mem_nhds n)
    exact (k _ (w.1.isOpen_support.mem_nhds p.ne')).ne' (e.1 (crossTail_of_apart b (b.shift z) fun x y p q =>
      s x (subset_tsupport _ p.ne') y (subset_tsupport _ q.ne')))
  · obtain ⟨B, b, p, l, w, -, -, e⟩ := key u
    replace b := b.profile
    have := excAt_kernel F b (b.shift z) (by linarith [mass_sup_add_inf b (b.shift z), mass_nonneg (b.inf (b.shift z)), mass_shift (φ := B) z]) v 0
    rw [e.2 (measure_mono_null ((subset_tsupport _).trans w.4) null), h _ _ (b.shift z) b, ← F.tr_K b,
      show val v (c.square.tr z (F.K B)) = _ from c.mem_stab.1 m _ (F.alg_K B)] at this
    simp [p.ne] at this

theorem Good.inv (g : Good c v) (lim : c.IsLimit v κ) : κ.map (·⁻¹) = κ.withDensity fun z => .ofReal (Z.exp z)⁻¹ := by
  have r := lim.radon; have := r.sfinite
  suffices (κ.withDensity fun z => .ofReal (Z.exp z)⁻¹).inv = κ from (congrArg Measure.inv this.symm).trans (Measure.inv_inv _)
  refine c.square.energy.measure_ext (radon_of ?_ fun K k s => ?_) r fun B C b q d => ((Homeomorph.inv Z).measurableEmbedding.integral_map _).trans ?_
  · rw [Measure.inv_apply]; exact withDensity_absolutelyContinuous _ _ (by simpa using r.null)
  · rw [Measure.inv_apply, withDensity_apply']
    exact setLIntegral_lt_top_of_isCompact (r.finite k.inv (by simpa using s)).ne k.inv
      (continuous_real_toNNReal.comp (Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne'))
  have e z : corr B C z⁻¹ = Z.exp z * corr C B z := by
    rw [corr, corr, ← integral_mul_right_eq_self _ z, ← integral_const_mul]; congr 1; ext σ; simp; ring
  rw [← g.len lim b.self (q.within d.subset_compl_left), crossLen_comm b.self.profile q.self.profile, g.len lim q.self (b.within d.subset_compl_right),
    integral_withDensity_eq_integral_toReal_smul (show Measurable (fun z => ENNReal.ofReal (Z.exp z)⁻¹) from Z.measurable_exp.inv.ennreal_ofReal) (by simp)]
  simp [e, (Z.exp_pos _).le, (Z.exp_pos _).ne']

variable (c)

theorem exists_local : ∃ κ : L.Place → Measure Z, Measurable κ ∧ (∀ v, RadonOn {1}ᶜ (κ v)) ∧ ∀ᵐ v, c.IsLocal v (κ v) := by
  have : ∀ᵐ v, ∃ κ, c.IsLocal v κ := by
    filter_upwards [ae_good c, ae_excAt_val (c.factor 1).isSeparable_K] with v g h
    refine g.exists_limit.imp fun κ lim => ⟨lim, g.len lim, g.support lim h, g.inv lim, fun b p o l => ?_⟩
    obtain ⟨B₁, t, l, h⟩ := Inside.vanishes ⟨o, ⟨b.2, b.1, b.3⟩, ⟨p.2, p.1, p.3⟩, l⟩ (p.4 · rfl)
    rw [← setIntegral_tsupport]
    exact (h v κ lim).mono t.self.profile o.profile b.profile o.profile (Within.le ⟨b.profile, b.1, l⟩ t.self.isOpen) le_rfl
  obtain ⟨s, a, m, h⟩ := this.exists_measurable_mem
  choose! κ h using h
  have r v : RadonOn {1}ᶜ (s.indicator κ v) := by
    by_cases m : v ∈ s
    exacts [by simpa [m] using (h v m).radon, radon_of (by simp [m]) (by simp [m])]
  obtain ⟨α, p, t⟩ := exists_thin_seq c
  refine ⟨_, measurable_of_integral r fun P w => measurable_of_tendsto_metrizable
    (fun n => ((measurable_crossLen (c := c) (p n) w.profile).div_const (mass (α n))).indicator m) (tendsto_pi_nhds.2 fun v => ?_), r,
    mem_of_superset a fun v m => by simpa [m] using h v m⟩
  by_cases m : v ∈ s
  exacts [by simpa [m, Function.comp_def] using ((h v m).tendsto w).comp t, by simp [m]]

theorem κ_spec : Measurable c.κ ∧ (∀ v, RadonOn {1}ᶜ (c.κ v)) ∧ ∀ᵐ v, c.IsLocal v (c.κ v) := Classical.epsilon_spec (exists_local c)

theorem total_apply (m : MeasurableSet U) : c.κTotal U = ∫⁻ v, c.κ v U := Measure.bind_apply m (κ_spec c).1.aemeasurable

variable {c} in
theorem integral_total (i : Integrable P c.κTotal) :
    (∀ᵐ v, Integrable P (c.κ v)) ∧ (Integrable fun v => ∫ z, P z ∂c.κ v) ∧ ∫ z, P z ∂c.κTotal = ∫ v, ∫ z, P z ∂c.κ v := by
  obtain ⟨k, e⟩ : ∃ k : ProbabilityTheory.Kernel L.Place Z, c.κ = k := ⟨⟨c.κ, (κ_spec c).1⟩, (ProbabilityTheory.Kernel.coe_mk ..).symm⟩
  rw [Curve.κTotal, e, Measure.comp_eq_comp_const_apply] at i ⊢
  exact ⟨i.ae_of_comp, i.integral_comp, ProbabilityTheory.Kernel.integral_comp i⟩

theorem crosses_total : c.square.energy.Crosses c.κTotal := by
  obtain ⟨κ, k⟩ := exists_crosses c.square
  have key {B C} (b : c.square.energy.Tame B) (q : c.square.energy.Tame C) (d : Disjoint (tsupport B) (tsupport C)) :
      Integrable (corr B C) c.κTotal ∧ ∫ z, corr B C z ∂c.κTotal = ∫ z, corr B C z ∂κ := by
    have w := b.self.within_compl_one_corr_of_disjoint q.self d
    have e : c.crossLen B C =ᵐ[volume] fun v => ∫ z, corr B C z ∂c.κ v :=
      (κ_spec c).2.2.mono fun v h => h.len (b.within (subset_univ _)) (q.within d.subset_compl_left)
    obtain ⟨i, h⟩ := integral_crossLen (c := c) b.1 q.1 d
    have i : Integrable (corr B C) c.κTotal := ⟨w.1.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall w.3)).2 <| by
      rw [Curve.κTotal, Measure.lintegral_bind (κ_spec c).1.aemeasurable w.1.measurable.ennreal_ofReal.aemeasurable]
      simpa only [ofReal_integral_eq_lintegral_ofReal (((κ_spec c).2.1 _).integrable w) (.of_forall w.3)] using (i.congr e).lintegral_lt_top⟩
    exact ⟨i, by rw [(integral_total i).2.2, ← integral_congr_ae e, h]; exact k.len .zero b q d⟩
  refine c.square.energy.measure_ext (radon_of ?_ fun K co s => ?_) k.radon (fun B C b q d => (key b q d).2) ▸ k
  · simp [total_apply, show ∀ v, c.κ v {1} = 0 from fun v => by simpa using ((κ_spec c).2.1 v).null]
  obtain ⟨C, q, s, one⟩ := c.square.energy.exists_one_le co isOpen_compl_singleton s
  obtain ⟨δ, p, near⟩ := q.self.abs_crossCorrelation_sub_le one_half_pos
  obtain ⟨B, ⟨b, f, m⟩, d⟩ := ((thin_within (c := c) (inter_mem (ball_mem_nhds 1 p) ((isClosed_tsupport C).compl_mem_nhds (s · rfl)))).and
    (c.square.eventually_diagonal one_pos)).exists
  refine (measure_mono fun z i => ?_).trans_lt ((key ⟨f, b.1⟩ q (disjoint_left.2 fun _ m => (b.4 m).2)).1.measure_ge_lt_top (half_pos m))
  have := (abs_le.1 (near B (b.mono fun _ m => (b.4 m).1) z)).1
  rw [show Zeros.comass B = mass B from d.comass] at this
  exact show _ ≤ corr B C z by nlinarith [one z i]

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/LocalBounds.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square Sheaf GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open Zeros (RadonOn)
open scoped Pointwise ENNReal
variable {Z : Flow} {A B C P : Z → ℝ} {a b h ε N : ℝ} {K S T : Set Z} {κ : Measure Z} {z : Z}

theorem exists_within_near (r : RadonOn {1}ᶜ κ) (n : 0 ≤ P) (i : Integrable P κ) (p : 0 < ε) :
    ∃ Q, Zeros.Within {1}ᶜ Q ∧ ∫ z, |P z - Q z| ∂κ < ε := by
  obtain ⟨R, mono, k, all⟩ := exists_rings Z
  have t := tendsto_setIntegral_of_monotone (k · |>.1.measurableSet) mono i.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (mem_of_superset r.null fun z m => by simpa using all {z} isCompact_singleton (singleton_subset_iff.2 m))] at t
  obtain ⟨j, l⟩ := (t.eventually (lt_mem_nhds (sub_lt_self _ (half_pos p)))).exists
  obtain ⟨g, one, co, s, b⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (k j).1 isOpen_compl_singleton (k j).2
  have := isFiniteMeasure_restrict.2 (r.finite co s).ne
  obtain ⟨f, l', i'⟩ := (i.restrict (s := tsupport g)).exists_boundedContinuous_integral_sub_le (half_pos p)
  refine ⟨fun z => max (f z) 0 * g z, ⟨by fun_prop, HasCompactSupport.mul_left co, fun z => mul_nonneg (by simp) (b z).1, tsupport_mul_subset_right.trans s⟩, ?_⟩
  have m := (k j).1.measurableSet
  have i₁ := IntegrableOn.integrable_indicator (i.restrict.sub i').abs co.measurableSet; have i₂ := i.indicator m.compl
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i₁.add i₂) (.of_forall fun z => ?_)).trans_lt ?_
  · have n : 0 ≤ P z := n z
    by_cases x : z ∈ tsupport g <;> by_cases y : z ∈ R j
    · simp [x, y, one y]; grind
    · simp [x, y, abs_le]; have := b z
      rcases le_total (f z) 0 with l | l <;> simp [l] <;> and_intros <;> nlinarith [this.1, this.2, neg_abs_le (P z - f z), abs_nonneg (P z - f z)]
    · exact absurd (subset_tsupport _ (by simp [one y])) x
    · simp [x, y, image_eq_zero_of_notMem_tsupport x, abs_of_nonneg n]
  · rw [integral_add' i₁ i₂, integral_indicator co.measurableSet, integral_indicator m.compl]
    dsimp only [Pi.sub_apply, Real.norm_eq_abs] at l' ⊢; linarith [integral_add_compl m i]

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

theorem regular_within (w : Zeros.Within {1}ᶜ P) : c.Regular fun v => ∫ z, P z ∂c.κ v := by
  have i {P} (w : Zeros.Within {1}ᶜ P) := (integral_total ((crosses_total c).radon.integrable w)).2.1
  refine c.C.regularLaws.closed (i w) fun ε p => ?_
  obtain ⟨Q, q, one⟩ := exists_larger w
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (∫ v, ∫ z, Q z ∂c.κ v)
  have w' := w.add (q.smul p.le)
  obtain ⟨C, e, l, l'⟩ := c.square.exists_elementary ⟨w.profile, w.1, fun z m => by simp [one z m, p]⟩ w'.isOpen
  have k : Zeros.Within {1}ᶜ C := ⟨l'.2, l'.1.3, l'.1.1, (Zeros.tsupport_subset_of_le l'.1.1 (l'.le w'.isOpen)).trans w'.4⟩
  obtain ⟨A, a, pos, h⟩ := exists_squeeze c 1 k w w' (by simpa using l.3) (by simpa using l'.3)
  obtain ⟨α, le, s, f, m⟩ := ((thin_le (c := c) a.2 a.nonneg pos).and (thin_within ((isClosed_tsupport C).compl_mem_nhds (k.4 · rfl)))).exists
  have cr : Crossing c.square 0 α C := ⟨.zero, f, e.fin, inf_eq_zero s.3 k.3 (disjoint_left.2 s.4)⟩
  obtain ⟨F, wide⟩ := (wide_gt (C := c.square) (mass (0 + α + C))).exists
  have lt := lt_add_of_pos_right (sheafCorank (sheaf (F.K (0 + α)) ⊔ sheaf (F.K (0 + C)))) (div_pos (half_pos m) F.width_pos)
  refine ⟨_, c.C.regularLaws.quantile (Class.sup _ (images_sheaf (F.reg_K _)) (images_sheaf (F.reg_K _))) lt, small.trans_le' ?_⟩
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((i q).mul_const η) ?_
  filter_upwards [(κ_spec c).2.2, ae_lt_quantile_iff (sheaf (F.K (0 + α)) ⊔ sheaf (F.K (0 + C)))] with v loc iff
  replace iff := iff _ lt
  simp only [← lt_sub_iff_add_lt', div_lt_iff₀' F.width_pos, width_mul_tail_sub_cork_eq_crossTail F cr wide] at iff
  obtain ⟨h₁, h₂⟩ := h α f.profile le v _ loc.1
  rw [abs_of_nonpos (sub_nonpos.2 (le_of_not_gt fun l => lt_irrefl _ ((iff _ (quantile_nonneg ..)).2 ((half_lt_self m).trans_eq (h₁ _ ⟨quantile_nonneg .., l⟩).symm))))]
  have := not_lt.1 (mt (iff _ (integral_nonneg w'.3)).1 (h₂ ▸ (half_pos m).not_gt))
  rw [integral_add' (loc.radon.integrable w) (loc.radon.integrable (q.smul p.le))] at this
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at this; linarith

theorem regular_integral (n : 0 ≤ P) (i : Integrable P c.κTotal) : c.Regular fun v => ∫ z, P z ∂c.κ v := by
  refine c.C.regularLaws.closed (integral_total i).2.1 fun ε p => ?_
  obtain ⟨Q, q, l⟩ := exists_within_near (crosses_total c).radon n i p
  obtain ⟨-, j, e⟩ := integral_total (i.sub ((crosses_total c).radon.integrable q)).abs
  refine ⟨_, regular_within q, (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) j ?_).trans_lt (e.symm.trans_lt l)⟩
  filter_upwards [(integral_total i).1] with v i
  rw [← integral_sub i (((κ_spec c).2.1 v).integrable q)]; exact abs_integral_le_integral_abs

variable (c) in
def Binomial : Prop := ∀ a b, 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ c (a + b) a b = 0

namespace Binomial
variable (bin : Binomial c)
include bin

theorem box (p : 0 ≤ a) (q : 0 ≤ b) (l : a + b ≤ h) : c.square.box h a b = 0 := c.square.box_le l le_rfl le_rfl (bin a b p q)

theorem below (p : 0 ≤ a) (q : 0 ≤ b) (l : a + b < h) : c.Below h a b :=
  ⟨(h - (a + b)) / 3, by linarith, bin.box (by linarith) (by linarith) (by linarith)⟩

variable (lim : c.IsLimit v κ)
include lim

theorem vanishes (b : IsOpenProfile B) (q : IsOpenProfile C) (k : IsCompact S) (one : 1 ∉ S) (p : 0 ≤ h)
    (l : ∀ z, 0 < B z → ∀ y ∈ S, B z + h / Z.exp z ≤ C (z * y)) : c.Vanishes C B v (κ.real S * h) := by
  obtain ⟨f, x, w⟩ := exists_inner c.square b
  refine .of_approx (g := fun _ => C) x ⟨fun _ => q.profile, q.profile, by simp⟩ fun n => ?_
  replace w := (w n).2
  obtain ⟨B₁, t, l, h⟩ := Inside.vanishes (C := fun _ => h) ⟨q, ⟨w.1.3, w.2, w.1.1⟩, ⟨k, continuous_const, fun _ => p⟩, fun z m y m' =>
    bin.below (w.1.1 z) (div_nonneg p (Z.exp_pos z).le) (by linarith [w.3 z m, l z ((w.1.1 z).trans_lt (w.3 z m)) y m'])⟩ one
  simpa using (h v κ lim).mono t.self.profile q.profile w.1 q.profile (Within.le ⟨w.1, w.2, l⟩ t.self.isOpen) le_rfl

theorem mul (k : IsCompact S) (k' : IsCompact T) (s : 1 ∉ S) (t : 1 ∉ T) (st : 1 ∉ S * T) (p : 0 < N) (le : ∀ z ∈ S, N ≤ Z.exp z)
    (l : 1 ≤ κ.real S * a) (l' : 1 ≤ κ.real T * b) : 1 ≤ κ.real (S * T) * (a + b / N) := by
  have pa := pos_of_mul_pos_right (one_pos.trans_le l) (by simp); have pb := pos_of_mul_pos_right (one_pos.trans_le l') (by simp)
  refine ge_of_tendsto (x := 𝓝[>] (a + b / N)) ((tendsto_id.const_mul _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun r lt => ?_)
  obtain ⟨g, w, conv⟩ := exists_outer (k.mul k') (subset_compl_singleton_iff.2 st)
  refine ge_of_tendsto' ((conv κ lim.radon).mul_const r) fun n => ?_
  have q := (w n).1.smul (le_trans (by positivity) lt.out.le)
  obtain ⟨B, b, lt, h⟩ := Inside.vanishes (B := fun _ => a) (C := fun _ => b) ⟨q.isOpen, ⟨k, continuous_const, fun _ => pa.le⟩,
    ⟨k', continuous_const, fun _ => pb.le⟩, fun x m y m' => bin.below pa.le (div_pos pb (Z.exp_pos x)).le (by
      grw [← le x m]; simpa [(w n).2 _ (mul_mem_mul m m')])⟩ t
  obtain ⟨A, a, pos, h'⟩ := Inside.vanishes (c := c) (K := {1}) (B := 0) (C := fun _ => a) ⟨b.self.isOpen, ⟨isCompact_singleton, continuous_const, le_rfl⟩,
    ⟨k, continuous_const, fun _ => pa.le⟩, by simpa using fun y m => .symm (.of_lt pa.le (lt y m))⟩ s
  replace h := ((h v κ lim).of_le (b := 1) (by simpa)).trans ((h' v κ lim).of_le (by simpa)) a.self.profile b.self.profile q.profile
  rw [mul_comm, ← integral_const_mul]
  refine ge_of_tendsto (lim.tendsto q) ?_
  filter_upwards [thin_le a.2 a.nonneg (pos 1 rfl), thin_within ((isClosed_tsupport _).compl_mem_nhds (q.4 · rfl))] with α l ⟨w, _, m⟩
  obtain ⟨x, z⟩ := lim.bounded (w.mono (subset_univ _)) (q.mono (subset_compl_comm.1 w.4))
  exact (le_div_iff₀ m).2 ((h.mono a.self.profile q.profile w.profile q.profile l le_rfl).le_crossLen w.profile q.profile z)

end Binomial

instance : LocalCrossings c := by
  refine ⟨(κ_spec c).1, (κ_spec c).2.1, (κ_spec c).2.2, crosses_total c, excAt_curve, hid_sheaf_sup_eq_ht, regular_integral, fun bin => ?_⟩
  filter_upwards [(κ_spec c).2.2] with v h S T N k k' s t st le
  obtain n | n := le_or_gt N 0; simp [ENNReal.ofReal_of_nonpos n]
  have e {S} (k : IsCompact S) (s : 1 ∉ S) := ofReal_measureReal (h.radon.finite k (subset_compl_singleton_iff.2 s)).ne
  rw [← e k s, ← e k' t, ← e (k.mul k') st]
  obtain p | p := (measureReal_nonneg (μ := c.κ v) (s := S)).eq_or_lt; simp [← p]
  obtain q | q := (measureReal_nonneg (μ := c.κ v) (s := T)).eq_or_lt; simp [← q]
  have l := Binomial.mul bin h.1 k k' s t st n le (mul_inv_cancel₀ p.ne').ge (mul_inv_cancel₀ q.ne').ge
  have r := pos_of_mul_pos_left (one_pos.trans_le l) (by positivity)
  rw [← ENNReal.ofReal_mul n.le, ← ENNReal.ofReal_inv_of_pos r, ← ENNReal.ofReal_inv_of_pos p, ← ENNReal.ofReal_inv_of_pos (mul_pos n q), mul_inv_rev]
  exact (ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀' r).2 l)).trans ENNReal.ofReal_add_le

end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/PrimeLengths.lean
section
noncomputable section
namespace GaussianFoundations
end GaussianFoundations
section
open GaussianFoundations
open Filter Topology Rules Square GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric ArithmeticFunction
open Zeros (RadonOn primeMeasure)
open scoped Pointwise ENNReal
variable {Z : Flow} {s t ℓ : ℝ} {S U : Set Z} {κ : Measure Z} {z : Z} {p : Nat.Primes} {j : ℕ}

namespace GaussianFoundations.Crossings
end GaussianFoundations.Crossings
section
open GaussianFoundations GaussianFoundations.Crossings

variable (Z) in
abbrev GaussianFoundations.Crossings.level (t : ℝ) : Set Z := Z.pos ⁻¹' {t}

theorem GaussianFoundations.Crossings.isCompact_level (t) : IsCompact (level Z t) := Z.isCompact_preimage_pos isCompact_singleton
theorem GaussianFoundations.Crossings.measurableSet_level (t) : MeasurableSet (level Z t) := (isCompact_level t).measurableSet
theorem GaussianFoundations.Crossings.one_notMem_level (h : t ≠ 0) : 1 ∉ level Z t := by simpa using h.symm
theorem GaussianFoundations.Crossings.level_mul : level Z s * level Z t ⊆ level Z (s + t) := mul_subset_iff.2 (by simp +contextual)
theorem GaussianFoundations.Crossings.level_inv : (level Z t)⁻¹ = level Z (-t) := by ext; simp [neg_eq_iff_eq_neg]

theorem GaussianFoundations.Zeros.RadonOn.level (r : RadonOn {1}ᶜ κ) (h : t ≠ 0) : κ (level Z t) ≠ ∞ :=
  (r.finite (isCompact_level t) (by simpa using h.symm)).ne

theorem GaussianFoundations.Crossings.two_le (p : Nat.Primes) : (2 : ℝ) ≤ p := mod_cast p.2.two_le
theorem GaussianFoundations.Crossings.log_pos (p : Nat.Primes) : 0 < Real.log p := Real.log_pos (one_lt_two.trans_le (two_le p))
theorem GaussianFoundations.Crossings.exp_log (p : Nat.Primes) : Real.exp (Real.log p) = p := Real.exp_log (two_pos.trans_le (two_le p))

theorem GaussianFoundations.Crossings.hasLength_unique {H : Subgroup Z} (h : Z.HasLength H s) (k : Z.HasLength H t) : s = t := by
  wlog l : s < t; exact (not_lt.1 l).eq_or_lt.elim .symm fun l => (this k h l).symm
  obtain ⟨u, m, rfl⟩ := h.mem
  exact absurd (k.short u m (by rwa [abs_of_pos h.pos])) h.pos.ne'

theorem GaussianFoundations.Crossings.exists_hasLength {H : Subgroup Z} (c : IsClosed (H : Set Z)) (m : z ∈ H) (ne : Z.pos z ≠ 0) (h : ∀ u ∈ H, Z.pos u ≠ t) : ∃ ℓ, Z.HasLength H ℓ := by
  let G : AddSubgroup ℝ := (H.map Z.posHom).toAddSubgroup'
  obtain d | cyc := G.dense_or_isCyclic
  · obtain ⟨u, m, e⟩ := (Z.isProperMap_pos.isClosedMap _ c).closure_subset (d t); exact (h u m e).elim
  obtain ⟨a, eq⟩ := G.isAddCyclic_iff_exists_zmultiples_eq.mp cyc
  have e := eq.symm
  rw [← zmultiples_abs] at e
  have dvd u (m : u ∈ H) : ∃ n : ℤ, Z.pos u = n * |a| := (e.le ⟨u, m, rfl⟩).imp fun n h => h.symm.trans (zsmul_eq_mul ..)
  exact ⟨_, abs_pos.2 fun h => ne (by simpa [h] using dvd z m), e.ge (AddSubgroup.mem_zmultiples _), dvd⟩

theorem GaussianFoundations.Crossings.primeMeasure_le {S : Set ℝ} (l : S ⊆ Ici 1) : primeMeasure (S \ range fun n : ℕ => Real.log n) ≤ 2 * volume S := by
  rw [primeMeasure, Measure.add_apply, Measure.sum_apply_eq_zero.2 (by simp), add_zero, withDensity_apply']
  refine (setLIntegral_mono (g := fun _ => 2) measurable_const fun x m => ENNReal.ofReal_le_ofNat.2 (inv_le_of_inv_le₀ two_pos ?_)).trans ?_
  · have := inv_anti₀ two_pos (le_trans (by linarith [(l m.1).out]) (Real.add_one_le_exp (2 * x)))
    rw [neg_mul, Real.exp_neg]; linarith
  · grw [setLIntegral_const, Measure.restrict_apply_le, sdiff_subset]

end

open Crossings
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

namespace GaussianFoundations.Curve.IsLocal
end GaussianFoundations.Curve.IsLocal
section
open GaussianFoundations GaussianFoundations.Curve GaussianFoundations.Curve.IsLocal
variable (h : c.IsLocal v κ)
include h

theorem GaussianFoundations.Curve.IsLocal.ae_mem : ∀ᵐ z ∂κ, z ∈ c.stab v := by filter_upwards [κ.support_mem_ae, h.radon.null] with z m ne using (h.support ne).1 m

theorem GaussianFoundations.Curve.IsLocal.pos (m : z ∈ c.stab v) (ne : z ≠ 1) (n : ∀ᶠ u in 𝓝 z, u ∈ c.stab v → u ∈ S) : 0 < κ S :=
  ((κ.mem_support_iff_forall z).1 ((h.support ne).2 m) _ n).trans_le (measure_mono_ae (h.ae_mem.mono fun _ m k => k m))

theorem GaussianFoundations.Curve.IsLocal.real_inv (s : S ⊆ level Z t) : κ.real S⁻¹ * Real.exp t = κ.real S := by
  have := h.radon.sfinite
  rw [Measure.real, ← Measure.inv_apply, Measure.inv, h.inv, withDensity_apply', lintegral_congr_ae (g := fun _ => .ofReal (Real.exp t)⁻¹)
    (ae_restrict_of_ae_restrict_of_subset s (ae_restrict_of_forall_mem (measurableSet_level t) (by simp +contextual [Flow.exp])))]
  simp [Real.exp_nonneg, Measure.real]; field_simp

omit h in
theorem GaussianFoundations.Curve.IsLocal.ord_pos (h : c.IsLocal v (c.κ v)) (l : Z.HasLength (c.stab v) (Real.log p)) : 0 < c.ord p v := by
  obtain ⟨u, m, e⟩ := l.mem
  refine div_pos (ENNReal.toReal_pos (h.pos m (fun z => one_notMem_level l.pos.ne' (z ▸ e)) ?_).ne' (h.radon.level l.pos.ne')) l.pos
  filter_upwards [Z.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ l.pos)] with z lt k
  simpa [e, sub_eq_zero] using l.short _ (div_mem k m) (by simpa)

end

namespace GaussianFoundations.Crossings
end GaussianFoundations.Crossings
section
open GaussianFoundations GaussianFoundations.Crossings
variable (c)

class GaussianFoundations.Crossings.Arith : Prop where
  solved : ∃ S, Solved c.square c.κTotal S
  slabFinite : c.square.Fin (Motives.constIndicatorProfile 1 (Z.pos ⁻¹' Ioo 0 1))

variable {c} in
theorem GaussianFoundations.Crossings.arith [Zeros.Riemann] (h : c.Arithmetic) : Arith c := by
  obtain ⟨⟨C, box⟩, primes⟩ := h
  have k := c.crosses_total
  have per : Zeros.Periodic c.κTotal := ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (orbits_point (c.place v) l).le_atom k (fun _ => l) l.pos q (weight_of_quadratic (C := c.square) box _)⟩⟩
  refine ⟨exists_solved k per, ?_⟩
  convert! (Zeros.Formula.exists_weights k).some.fin_strip (Zeros.LossIsFinite.out k per)
  exact funext fun _ => (mul_one _).symm

theorem GaussianFoundations.Crossings.measurable_κ (m : MeasurableSet S) : Measurable (c.κ · S) := (Measure.measurable_coe m).comp c.measurable_κ

theorem GaussianFoundations.Crossings.ae_null (m : MeasurableSet S) (h : c.κTotal S = 0) : ∀ᵐ v, c.κ v S = 0 :=
  (lintegral_eq_zero_iff (measurable_κ c m)).1 (total_apply c m ▸ h)

theorem GaussianFoundations.Crossings.regular_real (m : MeasurableSet S) (h : c.κTotal S ≠ ∞) (n : 0 ≤ t) : c.Regular fun v => (c.κ v).real S * t := by
  simpa [m] using c.regular_κ (P := S.indicator fun _ => t) (indicator_nonneg fun _ _ => n) ((integrableOn_const h).integrable_indicator m)

theorem GaussianFoundations.Crossings.integral_real (m : MeasurableSet S) (h : c.κTotal S ≠ ∞) : ∫ v, (c.κ v).real S = c.κTotal.real S := by
  simpa [m] using (integral_total ((integrableOn_const (C := (1 : ℝ)) h).integrable_indicator m)).2.2.symm

theorem GaussianFoundations.Crossings.ord_nonneg (p v) : 0 ≤ c.ord p v := div_nonneg (by simp) (log_pos p).le
theorem GaussianFoundations.Crossings.measurable_ord (p) : Measurable (c.ord p) := (measurable_κ c (measurableSet_level _)).ennreal_toReal.div_const _
theorem GaussianFoundations.Crossings.log_mul_ord (p : Nat.Primes) (v) : Real.log p * c.ord p v = (c.κ v).real (level Z (Real.log p)) := mul_div_cancel₀ _ (log_pos p).ne'

theorem GaussianFoundations.Crossings.regular_ord (p) (n : 0 ≤ t) : c.Regular (t • c.ord p) := by
  convert regular_real c (measurableSet_level _) (c.crosses_total.radon.level (log_pos p).ne') (div_nonneg n (log_pos p).le)
  simp only [Pi.smul_apply, smul_eq_mul, Curve.ord]; ring

theorem GaussianFoundations.Crossings.integrable_ord (p) : Integrable (c.ord p) := by simpa using (regular_ord c p zero_le_one).integrable

variable [Arith c]

theorem GaussianFoundations.Crossings.binomial : Binomial c := fun _ _ => (Arith.solved (c := c)).choose_spec.binomial

theorem GaussianFoundations.Crossings.total_preimage {S : Set ℝ} (m : MeasurableSet S) (s : S ⊆ Ioi 0) : c.κTotal (Z.pos ⁻¹' S) = primeMeasure S := by
  rw [← (Arith.solved (c := c)).choose_spec.full, Measure.restrict_eq_self _ s, Measure.map_apply Z.measurable_pos m]

theorem GaussianFoundations.Crossings.total_log {n : ℕ} (l : 1 < n) : c.κTotal (level Z (Real.log n)) = .ofReal (vonMangoldt n) := by
  rw [total_preimage c (by simp) (by simpa using Real.log_pos (mod_cast l)), Zeros.primeMeasure_log (by omega)]

theorem GaussianFoundations.Crossings.total_level (p : Nat.Primes) (n : j ≠ 0) : c.κTotal (level Z (j * Real.log p)) = .ofReal (Real.log p) := by
  simpa [vonMangoldt_apply_pow n, vonMangoldt_apply_prime p.2] using total_log c (one_lt_pow₀ p.2.one_lt n)

theorem GaussianFoundations.Crossings.integral_level (p : Nat.Primes) (n : j ≠ 0) : ∫ v, (c.κ v).real (level Z (j * Real.log p)) = Real.log p := by
  rw [integral_real c (measurableSet_level _) (by simp [total_level c p n]), Measure.real, total_level c p n, ENNReal.toReal_ofReal (log_pos p).le]

theorem GaussianFoundations.Crossings.integral_ord (p) : ∫ v, c.ord p v = 1 :=
  (integral_div ..).trans ((div_eq_one_iff_eq (log_pos p).ne').2 (by simpa using integral_level c p one_ne_zero))

variable {c}

theorem GaussianFoundations.Crossings.exists_prime (l : Z.HasLength (c.stab v) ℓ) : ∃ p : Nat.Primes, ℓ = Real.log p :=
  let ⟨p, h, e⟩ := ((Arith.solved (c := c)).choose_spec.prime (orbits_point (c.place v) l) fun _ => l).2; ⟨⟨p, h⟩, e⟩

theorem GaussianFoundations.Crossings.prime_eq {q : Nat.Primes} {n : ℤ} (nz : j ≠ 0) (e : j * Real.log p = n * Real.log q) : p = q := by
  have := log_pos p
  lift n to ℕ using Int.cast_nonneg_iff.1 (pos_of_mul_pos_left (e ▸ by positivity) (log_pos q).le).le
  have : p.1 ^ j = q.1 ^ n := by have := congrArg Real.exp e; simp only [Int.cast_natCast, Real.exp_nat_mul, exp_log] at this; exact mod_cast this
  exact Subtype.ext (Nat.prime_eq_prime_of_dvd_pow p.2 q.2 (this ▸ dvd_pow_self _ nz))

theorem GaussianFoundations.Crossings.le_level (h : c.IsLimit v κ) (two : 2 ≤ Real.exp s) (l : 1 ≤ κ.real (level Z s) * t) (n : 1 ≤ j) : 1 ≤ κ.real (level Z (j * s)) * (2 * t) := by
  have := pos_of_mul_pos_right (one_pos.trans_le l) (by simp); have := Real.one_lt_exp_iff.1 (one_lt_two.trans_le two)
  induction j, n using Nat.le_induction with
  | base => simp; linarith
  | succ j n ih =>
    refine ((binomial c).mul h (isCompact_level _) (isCompact_level _) (one_notMem_level this.ne') (one_notMem_level (by positivity))
      (fun m => one_notMem_level (by positivity) (level_mul m)) two_pos (by simp +contextual [Flow.exp, two]) l ih).trans ?_
    exact mul_le_mul (measureReal_mono (level_mul.trans (by simp [add_mul, add_comm])) (h.radon.level (by positivity))) (by linarith) (by positivity) (by simp)

variable (c) in
theorem GaussianFoundations.Crossings.ae_no_period (p : Nat.Primes) {d : ℕ} (nz : d ≠ 0) (m : t ∈ Ioo 0 (Real.log p)) :
    ∀ᵐ v, 0 < (c.κ v).real (level Z (d * Real.log p)) → ∀ u ∈ c.stab v, Z.pos u ≠ t := by
  have P := log_pos p; have Q : 0 < d * Real.log p := by positivity
  have two : 2 ≤ Real.exp (d * Real.log p) := by rw [Real.exp_nat_mul, exp_log]; exact mod_cast one_lt_pow₀ p.2.one_lt nz
  obtain ⟨δ, -, small, lim⟩ := exists_seq_strictAnti_tendsto' (lt_min m.1 (sub_pos.2 m.2))
  let I (i j : ℕ) := closedBall (j * (d * Real.log p) + t) (δ i)
  let E i j := Z.pos ⁻¹' (I i j \ range fun n : ℕ => Real.log n)
  have near {i j x} (k : x ∈ I i j) : j * (d * Real.log p) < x ∧ x < (j * d + 1) * Real.log p := by
    have := abs_le.1 (show |x - _| ≤ _ from k); have := lt_min_iff.1 (small i).2; constructor <;> linarith
  have ms i j : MeasurableSet (I i j \ range fun n : ℕ => Real.log n) := measurableSet_closedBall.diff (countable_range _).measurableSet
  have me i j := measurable_κ c (Z.measurable_pos (ms i j))
  have top := tendsto_natCast_atTop_atTop.atTop_mul_const Q
  have fatou : ∫⁻ v, ⨅ i, liminf (fun j => c.κ v (E i j)) atTop = 0 := by
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto' (f := fun i => .ofReal (2 * (2 * δ i))) (x := atTop)
      (by simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ((lim.const_mul 2).const_mul 2)) fun i => ?_)
    refine (lintegral_mono fun _ => iInf_le _ i).trans <| (lintegral_liminf_le (me i)).trans <| liminf_le_of_frequently_le' <|
      (top.eventually_ge_atTop 1).frequently.mono fun j l => ?_
    rw [← total_apply c (Z.measurable_pos (ms i j)), total_preimage c (ms i j) fun x k => one_pos.trans (l.trans_lt (near k.1).1)]
    exact (primeMeasure_le fun x k => l.trans (near k).1.le).trans (by simp [I])
  have atoms (n : ℕ) : ∀ᵐ v, 1 < n ∧ ¬IsPrimePow n → c.κ v (level Z (Real.log n)) = 0 := eventually_imp_distrib_left.2 fun h =>
    ae_null c (measurableSet_level _) (by simp [total_log c h.1, vonMangoldt_eq_zero_iff.2 h.2])
  filter_upwards [c.isLocal, ae_all_iff.2 atoms, (lintegral_eq_zero_iff (.iInf fun i => .liminf (me i))).1 fatou] with v h atoms z pos u k e
  have l := (mul_inv_cancel₀ pos.ne').ge
  have null i j (n : ℕ) (k : Real.log n ∈ I i j) : c.κ v (level Z (Real.log n)) = 0 := by
    have q := lt_of_le_of_lt (by positivity) (near k).1
    have one : 1 < n := mod_cast (Real.log_pos_iff n.cast_nonneg).1 q
    by_contra ne
    have := (binomial c).mul h.1 (isCompact_level _) (isCompact_level _) (one_notMem_level Q.ne') (one_notMem_level q.ne')
      (fun m => one_notMem_level (by positivity) (level_mul m)) two_pos (by simp +contextual [Flow.exp, two]) l
      (mul_inv_cancel₀ ((measureReal_ne_zero_iff (h.radon.level q.ne')).2 ne)).ge
    obtain ⟨r, a, prime, -, e⟩ := (isPrimePow_nat_iff (p ^ d * n)).1 <| by_contra fun no => by
      have z := atoms _ ⟨one_lt_mul (one_le_pow₀ p.2.one_le) one, no⟩
      rw [Nat.cast_mul, Real.log_mul (mod_cast pow_ne_zero _ p.2.ne_zero) (by positivity), Nat.cast_pow, Real.log_pow] at z
      norm_num [Measure.real, measure_mono_null level_mul z] at this
    obtain rfl := Nat.prime_eq_prime_of_dvd_pow p.2 prime ((dvd_pow_self _ nz).trans ⟨n, e⟩)
    obtain ⟨b, -, rfl⟩ := (Nat.dvd_prime_pow p.2).1 (Dvd.intro_left _ e.symm)
    have := near k
    simp only [Nat.cast_pow, Real.log_pow, ← mul_assoc, mul_lt_mul_iff_left₀ P] at this; norm_cast at this; omega
  refine (ENNReal.ofReal_pos.2 (div_pos pos three_pos)).not_ge (le_of_le_of_eq (le_iInf fun i => le_liminf_of_le (by isBoundedDefault) ?_) z)
  have cpt j := Z.isCompact_preimage_pos (show IsCompact (I i j) from isCompact_closedBall ..)
  have off j : 1 ∉ Z.pos ⁻¹' I i j := fun m => (near m).1.not_ge (by simp; positivity)
  have fin j := (h.radon.finite (cpt j) (subset_compl_singleton_iff.2 (off j))).ne
  have l' := (mul_inv_cancel₀ ((measureReal_ne_zero_iff (fin 0)).2 (h.pos k (fun z => one_notMem_level m.1.ne' (z ▸ e))
    ((Z.continuous_pos.continuousAt.eventually_mem (closedBall_mem_nhds _ (small i).1)).mono fun _ k _ => by simpa [I, e] using k)).ne')).ge
  generalize ((c.κ v).real (Z.pos ⁻¹' I i 0))⁻¹ = y at l'
  filter_upwards [eventually_ge_atTop 1, ((Real.tendsto_exp_atTop.comp top).const_div_atTop y).eventually (ge_mem_nhds (inv_pos.2 pos))] with j n le
  have sub : level Z (j * (d * Real.log p)) * Z.pos ⁻¹' I i 0 ⊆ Z.pos ⁻¹' I i j := mul_subset_iff.2 (by simp +contextual [I])
  have := (binomial c).mul h.1 (isCompact_level _) (cpt 0) (one_notMem_level (by positivity)) (off 0) (off j <| sub ·) (Real.exp_pos (j * (d * Real.log p)))
    (by simp +contextual [Flow.exp]) (le_level h.1 two l n) l'
  grw [show y / Real.exp _ ≤ _ from le] at this
  refine (ENNReal.ofReal_le_of_le_toReal (show _ ≤ (c.κ v).real (level Z (j * (d * Real.log p)) * Z.pos ⁻¹' I i 0) by field_simp at this ⊢; linarith)).trans (measure_mono_ae ?_)
  filter_upwards [ae_all_iff.2 fun n => eventually_imp_distrib_left.2 fun k => measure_eq_zero_iff_ae_notMem.1 (null i j n k)] with z k m
  exact ⟨sub m, fun ⟨n, e⟩ => k n (mem_of_eq_of_mem e (sub m)) e.symm⟩

variable (c) in
structure GaussianFoundations.Crossings.Over (p : Nat.Primes) (v : L.Place) : Prop extends c.IsLocal v (c.κ v) where
  length : Z.HasLength (c.stab v) (Real.log p)

variable (c)

theorem GaussianFoundations.Crossings.ae_over_level (p : Nat.Primes) (nz : j ≠ 0) : ∀ᵐ v, 0 < (c.κ v).real (level Z (j * Real.log p)) → Over c p v := by
  filter_upwards [c.isLocal, ae_no_period c p nz ⟨half_pos (log_pos p), half_lt_self (log_pos p)⟩] with v h no pos
  obtain ⟨u, (e : Z.pos u = _), m⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (ENNReal.toReal_pos_iff.1 pos).1.ne' (ae_restrict_of_ae h.ae_mem)
  obtain ⟨ℓ, l⟩ := exists_hasLength (c.isClosed_stab v) m (e ▸ mul_ne_zero (mod_cast nz) (log_pos p).ne') (no pos)
  obtain ⟨n, k⟩ := l.dvd u m; obtain ⟨q, rfl⟩ := exists_prime l
  exact ⟨h, prime_eq nz (e.symm.trans k) ▸ l⟩

theorem GaussianFoundations.Crossings.ae_over (p) : ∀ᵐ v, 0 < c.ord p v → Over c p v := by simpa [Curve.ord, log_pos] using ae_over_level c p one_ne_zero

theorem GaussianFoundations.Crossings.frequently_ord (p) : ∃ᵐ v, 0 < c.ord p v := fun h =>
  one_pos.not_ge ((integral_ord c p).ge.trans (integral_nonpos_of_ae (h.mono fun _ => le_of_not_gt)))

theorem GaussianFoundations.Crossings.exists_length_iff : (∃ v, Z.HasLength (c.stab v) ℓ) ↔ ∃ p : Nat.Primes, ℓ = Real.log p :=
  ⟨fun ⟨_, l⟩ => exists_prime l, fun ⟨p, e⟩ => ((frequently_ord c p).mp (ae_over c p)).exists.imp fun _ h => e ▸ h.length⟩

end
end
end
end

-- Motives/Crossings/InertiaFrobenius.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
open Motives (Onto ReductionLE)
open scoped Pointwise ENNReal
variable {Z Z' : Flow} {a t : ℝ} {S U : Set Z} {z : Z} {p : Nat.Primes} {j : ℕ} {B C : Z → ℝ}
  {L : Lin} [World L] [Sheaves L] [Places L] {v v₀ : L.Place}

theorem redLE_of_excTo {X Y : L.Sub Unit} (p : 0 < a) (h : excessUpToDepth X Y v a = 0) : ReductionLE v a X Y := by
  have e t : 2 * (Nat.card Unit - tailOf (.fst + .snd) (X.prod Y) v t) - rk X - rk Y = 2 * excessAtDepth X Y v t + (rk Y - rk X) := by rw [excessAtDepth]; ring
  rw [ReductionLE, Integers.locDist, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => rk Y - rk X) measurableSet_Ioo fun t m => by
      simp only [e, excTo_eq_zero.1 h _ ⟨(mul_pos m.1 p).le, mul_lt_of_lt_one_left p m.2⟩, mul_zero, zero_add]]
  simp

variable {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] [Arith c]

theorem ae_conj_period (l : Z.HasLength (c.stab v₀) (Real.log p)) (n : j ≠ 0) :
    ∀ᵐ v, Over c p v → ∀ u ∈ c.stab v, Z.pos u = j * Real.log p → u ∈ classes (c.stab v₀) (j * Real.log p) := by
  have P := l.pos; have pos : 0 < j * Real.log p := by positivity
  have k := isCompact_classes (c.isClosed_stab v₀) (j * Real.log p)
  have le := (orbits_point (c.place v₀) l).le_measure c.crosses_total P.le pos (fun _ => l.multiple j) (weight_one (binomial c _ _) pos.le)
  filter_upwards [ae_null c ((measurableSet_level (j * Real.log p)).diff k.measurableSet) (ae_subset.1 ((ae_eq_of_subset_of_measure_ge (fun _ => pos_of_classes)
    ((total_level c p n).trans_le (by simpa [iUnion_const] using! le)) k.nullMeasurableSet (c.crosses_total.radon.level pos.ne')).symm.mem_iff.mono fun _ h => h.mp))] with v z h u m e
  refine by_contra fun no => (h.pos m (fun z => one_notMem_level pos.ne' (z ▸ e)) ?_).ne' z
  filter_upwards [k.isClosed.compl_mem_nhds no, Z.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ P)] with z no lt k
  exact ⟨by simpa [e, sub_eq_zero] using h.length.short _ (div_mem k m) (by simpa), no⟩

theorem ae_conj_inertia (l : Z.HasLength (c.stab v₀) (Real.log p)) : ∀ᵐ v, Over c p v → ∀ u ∈ c.stab v, Z.pos u = 0 → u ∈ classes (c.stab v₀) 0 := by
  filter_upwards [ae_all_iff.2 fun j => eventually_imp_distrib_left.2 (ae_conj_period (j := j) l)] with v all h u m e
  obtain ⟨x, mx, ex⟩ := h.length.mem; obtain ⟨y, my, ey⟩ := l.mem
  refine (isCompact_classes (c.isClosed_stab v₀) 0).isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε q => ?_)
  obtain ⟨j, near, n⟩ := (((mapClusterPt_one_atTop_pow ((⟨_, Z.pos_phase x⟩, ⟨_, Z.pos_phase y⟩) : Z.ker × Z.ker)).frequently
    (ball_mem_nhds 1 (half_pos q))).and_eventually (eventually_ne_atTop 0)).exists
  obtain ⟨g, w, mw, ew, k⟩ := all j n h (x ^ j * u) (mul_mem (pow_mem mx j) m) (by simp [e, ex])
  refine ⟨_, ⟨g, (y ^ j)⁻¹ * w, mul_mem (inv_mem (pow_mem my j)) mw, by simp [ew, ey], rfl⟩, ?_⟩
  have d {x} (e : Z.pos x = Real.log p) (g) : dist (g * x ^ j * g⁻¹) (Z.real (j * Real.log p)) = dist (Z.phase x ^ j) 1 := by
    rw [← dist_mul_right _ _ g, inv_mul_cancel_right, Z.real_comm, dist_mul_left, ← map_pow, ← dist_mul_left (Z.real (Z.pos (x ^ j))) _ 1, Z.real_mul_phase]; simp [e]
  rw [show g * ((y ^ j)⁻¹ * w) * g⁻¹ = (g * y ^ j * g⁻¹)⁻¹ * (x ^ j * u) by rw [← k]; group, ← dist_mul_left (g * y ^ j * g⁻¹), mul_inv_cancel_left, dist_mul_right]
  obtain ⟨(h₁ : dist (Z.phase x ^ j) 1 < _), (h₂ : dist (Z.phase y ^ j) 1 < _)⟩ := max_lt_iff.1 near
  have := d ex 1; simp only [one_mul, inv_one, mul_one] at this
  linarith [dist_triangle_right (g * y ^ j * g⁻¹) (x ^ j) (Z.real (j * Real.log p)), d ey g]

theorem dist_conj (g u : Z) : dist (g * u * g⁻¹) 1 = dist u 1 := by simpa using (dist_mul_right (g * u) (g * 1) g⁻¹).trans (dist_mul_left g u 1)

variable (c) in
theorem exists_discriminant {δ : ℝ} (q : 0 < δ) : ∃ m : ℝ, ∀ p v, Over c p v → ∀ u ∈ c.stab v, Z.pos u = 0 → 4 * δ ≤ dist u 1 →
    Real.log p * c.ord p v ≤ (c.κ v).real (level Z 0 \ ball 1 δ) * m := by
  obtain ⟨s, -, cover⟩ := (isCompact_level (Z := Z) 0).elim_nhds_subcover (closedBall · δ) fun _ _ => closedBall_mem_nhds _ q
  refine ⟨6 * s.card, fun p v h u m e far => ?_⟩
  have P := log_pos p; have pos := mul_pos P (h.ord_pos h.length)
  rw [log_mul_ord] at pos ⊢
  let T (x : Z) := level Z (Z.pos x) ∩ closedBall x δ
  have cpt x : IsCompact (T x) := (isCompact_level _).inter_right isClosed_closedBall
  have off : 1 ∉ T u := fun k => by linarith [mem_closedBall'.1 k.2]
  have l' := (mul_inv_cancel₀ ((measureReal_ne_zero_iff (h.radon.finite (cpt u) (subset_compl_singleton_iff.2 off)).ne).2
    (h.pos m (by rintro rfl; simp at far; linarith) (by
      filter_upwards [closedBall_mem_nhds u q, Z.continuous_pos.continuousAt.eventually (eventually_abs_sub_lt _ P)] with z b lt k
      exact ⟨by simpa [sub_eq_zero] using h.length.short _ (div_mem k m) (by simpa), b⟩)).ne')).ge
  generalize ((c.κ v).real (T u))⁻¹ = y at l'
  have ne : s.Nonempty := (mem_iUnion₂.1 (cover e)).imp fun _ h => h.1
  obtain ⟨r, er, pr⟩ : ∃ r : ℝ, r = s.card * (2 * ((c.κ v).real (level Z (Real.log p)))⁻¹) ∧ 0 < r := ⟨_, rfl, by positivity⟩
  obtain ⟨j, n, le⟩ := ((eventually_ge_atTop 1).and (((Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const P)).const_div_atTop y).eventually (ge_mem_nhds pr))).exists
  have l := le_level h.1.1 ((two_le p).trans (exp_log p).ge) (mul_inv_cancel₀ pos.ne').ge n
  have nz : j * Real.log p ≠ 0 := by positivity
  dsimp only [Function.comp] at le
  generalize j * Real.log p = t at *
  obtain ⟨x, l⟩ : ∃ x, 1 ≤ (c.κ v).real (level Z t ∩ closedBall x δ) * r := by
    have sub : level Z t = ⋃ x ∈ s, level Z t ∩ closedBall (Z.real t * x) δ := subset_antisymm (fun z (k : _ = t) => by
      obtain ⟨x, m, d⟩ := mem_iUnion₂.1 (cover (Z.pos_phase z))
      exact mem_biUnion m ⟨k, by rwa [mem_closedBall, ← dist_mul_left (Z.real (Z.pos z)), Z.real_mul_phase, k] at d⟩) (by simp)
    nth_rw 1 [sub] at l
    grw [measureReal_biUnion_finset_le, Finset.sum_mul] at l
    obtain ⟨x, -, l⟩ := Finset.exists_le_of_sum_le (f := fun _ => (s.card : ℝ)⁻¹) ne (le_trans (by rw [Finset.sum_const, nsmul_eq_mul]; exact mul_inv_le_one) l)
    exact ⟨Z.real t * x, by rw [inv_le_iff_one_le_mul₀ (Nat.cast_pos.2 ne.card_pos)] at l; rw [er]; linarith⟩
  have k := (isCompact_level t).inter_right (isClosed_closedBall (x := x) (ε := δ))
  have lev : level Z t ∩ closedBall x δ * T u ⊆ level Z t := mul_subset_iff.2 fun a i b j => by rw [mem_preimage, Z.pos_mul, i.1, j.1, e, add_zero]; rfl
  have sub : level Z t ∩ closedBall x δ * T u * (level Z t ∩ closedBall x δ)⁻¹ ⊆ level Z 0 \ ball 1 δ := by
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, d, hd, rfl⟩
    refine ⟨show _ = _ by rw [Z.pos_mul, Z.pos_mul]; linarith [show _ = _ from ha.1, show _ = _ from hb.1, (Z.pos_inv d).symm.trans hd.1], fun k => ?_⟩
    have := Z.dist_mul_mul_le (a * b) d (x * u) x⁻¹
    rw [← dist_inv_inv d, inv_inv] at this
    linarith [Z.dist_mul_mul_le a b x u, ha.2.out, hb.2.out, hd.2.out, mem_ball.1 k, dist_conj x u, dist_triangle_left (x * u * x⁻¹) 1 (a * b * d)]
  have exp z (m : z ∈ level Z t) : Real.exp t ≤ Z.exp z := (congrArg Real.exp m).ge
  have l₁ := (binomial c).mul h.1.1 k (cpt u) (one_notMem_level nz ·.1) off (one_notMem_level nz <| lev ·) (Real.exp_pos t) (exp · ·.1) l l'
  rw [← h.real_inv inter_subset_left, mul_assoc] at l
  have l₂ := (binomial c).mul h.1.1 (k.mul (cpt u)) k.inv (one_notMem_level nz <| lev ·) (by simp [nz.symm]) (fun m => (sub m).2 (mem_ball_self q))
    (Real.exp_pos t) (exp · <| lev ·) l₁ l
  grw [le, mul_div_cancel_left₀ _ (Real.exp_ne_zero t), measureReal_mono sub (h.radon.finite ((isCompact_level 0).diff isOpen_ball) (by simpa)).ne, er] at l₂
  field_simp at l₂; linarith

variable (c) in
theorem eventually_inertia (n : U ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∃ v, Z.HasLength (c.stab v) (Real.log p) ∧ ∀ u ∈ c.stab v, Z.pos u = 0 → u ∈ U := by
  obtain ⟨δ, q, sub⟩ := Metric.mem_nhds_iff.1 n
  have q := div_pos q four_pos
  obtain ⟨m, h⟩ := exists_discriminant c q
  have k := (isCompact_level (Z := Z) 0).diff (isOpen_ball (x := 1) (ε := δ / 4))
  have i := (regular_real c k.measurableSet (c.crosses_total.finite k (·.2 (mem_ball_self q))).ne (abs_nonneg m)).integrable
  have top : Tendsto (fun p : Nat.Primes => Real.log p) cofinite atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ Subtype.val_injective.tendsto_cofinite))
  refine (top.eventually_gt_atTop (∫ v, (c.κ v).real (level Z 0 \ ball 1 (δ / 4)) * |m|)).mono fun p l => ?_
  by_contra! no
  refine l.not_ge (le_trans (by simp [integral_const_mul, integral_ord]) (integral_mono_ae ((integrable_ord c p).const_mul (Real.log p)) i ?_))
  filter_upwards [ae_over c p] with v o
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · rw [← z, mul_zero]; positivity
  obtain ⟨u, k, e, far⟩ := no v (o z).length
  grw [h p v (o z) u k e (by linarith [not_lt.1 (mt (sub <| mem_ball.2 ·) far)]), ← le_abs_self]

theorem Over.crosses {h : ℝ} (o : Over c p v) (b : IsOpenProfile B) (q : IsOpenProfile C) (nz : t ≠ 0) (n : 0 ≤ h)
    (l : ∀ θ ∈ c.stab v, Z.pos θ = t → ∀ z, 0 < B z → B z + h / Z.exp z ≤ C (z * θ⁻¹)) :
    c.Vanishes C B v (h / Real.exp t * (c.κ v).real (level Z t)) := by
  convert (binomial c).vanishes o.1.1 b q ((isCompact_level t).inter_right (c.isClosed_stab v)).inv (by simp [nz.symm]) n
    (fun z p y m => by simpa using l _ m.2 m.1 z p) using 1
  rw [← measureReal_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.2 o.ae_mem)), ← o.real_inv inter_subset_left]
  field_simp; rfl

theorem Over.redLE {h : ℝ} (o : Over c p v) {w : ℕ} (q : IsOpenProfile C) (b : IsOpenProfile B) (m : mass C < w) (n : 0 < h)
    (l : ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → ∀ z, 0 < B z → B z + h / Z.exp z ≤ C (z * θ⁻¹)) :
    ReductionLE v (h * Real.log p / p * c.ord p v) (c.kernel w C) (c.kernel w B) := by
  have := log_pos p; have := two_le p; have := o.ord_pos o.length
  obtain ⟨θ, k, e⟩ := o.length.mem
  have le : mass B ≤ mass C := mass_shift (φ := C) θ ▸ mass_mono b.profile (q.shift θ).profile fun z =>
    (le_or_gt (B z) 0).elim (·.trans (q.1 _)) fun p => le_of_add_le_of_nonneg_left (l θ k e z p) (div_pos n (Z.exp_pos z)).le
  refine redLE_of_excTo (by positivity) (((o.crosses b q (log_pos p).ne' n.le l).of_le ?_).excessUpToDepth_kernel_eq_zero b.profile q.profile (le.trans_lt m))
  rw [← log_mul_ord, exp_log]; apply le_of_eq; ring

variable (c) (q : Onto Z Z')

def Unramified (p : Nat.Primes) : Prop := ∃ v, Z.HasLength (c.stab v) (Real.log p) ∧ ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1

theorem eventually_unramified (lie : Z'.Lie) : ∀ᶠ p in cofinite, Unramified c q p := by
  obtain ⟨V, n, h⟩ := lie
  filter_upwards [eventually_inertia c (q.hom.continuous.tendsto' 1 1 (map_one q.hom) n)] with p ⟨v, l, k⟩
  exact ⟨v, l, fun u m e => (h ((c.stab v ⊓ Z.ker).map q.hom.toMonoidHom) (image_subset_iff.2 fun u m => k u m.1 m.2)).le ⟨u, ⟨m, e⟩, rfl⟩⟩

theorem unramified_iff : Unramified c q p ↔ ∀ᵐ v, 0 < c.ord p v → ∀ u ∈ c.stab v, Z.pos u = 0 → q u = 1 := by
  refine ⟨fun ⟨v₀, l, h⟩ => ?_, fun h => ((frequently_ord c p).and_eventually (h.and (ae_over c p))).exists.imp fun v ⟨p, h, o⟩ => ⟨(o p).length, h p⟩⟩
  filter_upwards [ae_over c p, ae_conj_inertia l] with v o k p u m e
  obtain ⟨g, w, m', e', rfl⟩ := k (o p) u m e
  simp [h w m' e']

structure IsFrob (p : Nat.Primes) (f : L.Place → Z') : Prop where
  measurable : Measurable f
  eq : ∀ᵐ v, 0 < c.ord p v → ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → q θ = f v

variable {c q} in
theorem Over.κ_preimage (o : Over c p v) {x} (e : ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → q θ = x) (U : Set Z') :
    c.κ v (q ⁻¹' U ∩ level Z (Real.log p)) = U.indicator (fun _ => .ofReal (Real.log p * c.ord p v)) x := by
  rw [measure_congr (s := q ⁻¹' U ∩ level Z (Real.log p)) (t := {_z | x ∈ U} ∩ level Z (Real.log p)) (o.ae_mem.mono fun z m => by
    simp only [mem_inter_iff, mem_preimage, mem_setOf_eq]
    exact and_congr_left fun k => by rw [e z m k])]
  by_cases m : x ∈ U <;> simp [m, log_mul_ord, o.radon.level (log_pos p).ne']

theorem exists_frob (p : Nat.Primes) : ∃ f, Measurable f ∧ (∀ v, Z'.pos (f v) = Real.log p) ∧ (Unramified c q p → IsFrob c q p f) := by
  classical
  by_cases u : Unramified c q p; swap; exact ⟨fun _ => Z'.real (Real.log p), by simp [u]⟩
  obtain ⟨s, a, m, h⟩ := (((unramified_iff c q).1 u).and (ae_over c p)).exists_measurable_mem
  have this v (k : v ∈ s ∩ {v | 0 < c.ord p v}) : ∃ x, Z'.pos x = Real.log p ∧ ∀ θ ∈ c.stab v, Z.pos θ = Real.log p → q θ = x :=
    let ⟨x, m, e⟩ := ((h v k.1).2 k.2).length.mem
    ⟨q x, (q.pos_hom x).trans e, fun θ m' e' => by simpa [div_eq_one] using (h v k.1).1 k.2 _ (div_mem m' m) (by simp [e, e'])⟩
  choose! f e k using this
  have me : Measurable ((s ∩ {v | 0 < c.ord p v}).piecewise f fun _ => Z'.real (Real.log p)) := fun U o => by
    rw [piecewise_preimage]
    convert (m.inter (measurable_ord c p (measurableSet_Ioi (a := 0)))).ite (measurable_κ c ((q.hom.continuous.measurable o).inter
      (measurableSet_level (Real.log p))) (measurableSet_singleton 0).compl) (measurable_const (a := Z'.real (Real.log p)) o) using 1
    unfold Set.ite
    congr 1
    ext v
    rw [mem_inter_iff, mem_inter_iff]
    refine and_congr_left fun m => ?_
    change _ ↔ c.κ v (q ⁻¹' U ∩ _) ≠ 0
    have hp : 0 < Real.log p * c.ord p v := mul_pos (log_pos p) m.2
    simp [((h v m.1).2 m.2).κ_preimage (k v m), hp]
  refine ⟨_, me, fun v => ?_, fun _ => ⟨me, mem_of_superset a fun v m p => ?_⟩⟩
  · unfold piecewise; split_ifs with m; exacts [e v m, by simp]
  · rw [piecewise_eq_of_mem]; exacts [k v ⟨m, p⟩, ⟨m, p⟩]

namespace IsFrob
variable {c q} {f : L.Place → Z'} (h : IsFrob c q p f)
include h

theorem law : ENNReal.ofReal (Real.log p) • (volume.withDensity fun v => .ofReal (c.ord p v)).map f = (c.κTotal.restrict (level Z (Real.log p))).map q := by
  have me : Measurable q := q.hom.continuous.measurable
  ext U m
  rw [Measure.smul_apply, Measure.map_apply h.1 m, Measure.map_apply me m, Measure.restrict_apply (me m), total_apply c ((me m).inter (measurableSet_level _)),
    withDensity_apply _ (h.1 m), ← lintegral_indicator (h.1 m), smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_congr_ae ?_
  filter_upwards [h.2, ae_over c p] with v e o
  obtain z | z := (ord_nonneg c p v).eq_or_lt
  · rw [measure_inter_null_of_null_right _ ((measureReal_eq_zero_iff ((c.radon_κ v).level (log_pos p).ne')).1 (by simp [← log_mul_ord, ← z]))]; simp [← z]
  · rw [(o z).κ_preimage (e z)]; by_cases k : f v ∈ U <;> simp [k, ENNReal.ofReal_mul (log_pos p).le]

theorem conj (g : Z') : (volume.withDensity fun v => .ofReal (c.ord p v)).map (fun v => g * f v * g⁻¹) =
    (volume.withDensity fun v => .ofReal (c.ord p v)).map f := by
  obtain ⟨g, rfl⟩ := q.surjective g
  have me : Measurable q := q.hom.continuous.measurable
  have e := congrArg (Measure.map fun z => q g * z * (q g)⁻¹) h.law
  have e' := h.law
  rw [← c.crosses_total.conj g, Measure.restrict_map (by fun_prop) (measurableSet_level _), Measure.map_map me (by fun_prop)] at e'
  rw [Measure.map_smul _ (by fun_prop), Measure.map_map (by fun_prop) h.1, Measure.map_map (by fun_prop) me] at e
  replace e := e.trans (.trans (by congr 1 <;> [ext; (congr 1; ext)] <;> simp) e'.symm)
  ext U
  exact (ENNReal.mul_right_inj (by simpa using log_pos p) ENNReal.ofReal_ne_top).1 (congrArg (· U) e)

theorem one_class (u : Unramified c q p) : ∃ g, ∀ᵐ v, 0 < c.ord p v → IsConj g (f v) := by
  obtain ⟨v₀, l, u⟩ := u; obtain ⟨x, m, e⟩ := l.mem
  refine ⟨q x, ?_⟩
  filter_upwards [ae_over c p, ae_conj_period l one_ne_zero, h.2] with v o k h p
  obtain ⟨y, m', e'⟩ := (o p).length.mem
  obtain ⟨g, w, mw, ew, rfl⟩ := k (o p) y m' (by simpa)
  have : q w = q x := by simpa [div_eq_one] using u _ (div_mem mw m) (by simp [e, ew])
  exact isConj_iff.2 ⟨q g, by simp [← h p _ m' e', this]⟩

theorem image_stab : ∀ᵐ v, 0 < c.ord p v → q '' c.stab v = Subgroup.zpowers (f v) := by
  filter_upwards [ae_over c p, h.2] with v o h p
  obtain ⟨x, m, e⟩ := (o p).length.mem
  refine subset_antisymm (image_subset_iff.2 fun u k => ?_) (range_subset_iff.2 fun n => ⟨x ^ n, zpow_mem m n, by simp [h p x m e]⟩)
  refine ((o p).length.dvd u k).imp fun n d => .symm ?_
  simpa [h p x m e, div_eq_one] using h p (u / x ^ n * x) (mul_mem (div_mem k (zpow_mem m n)) m) (by simp [e, d])

end IsFrob
end GaussianFoundations.Crossings
end
end

-- Motives/Crossings/Bands.lean
section
noncomputable section
namespace GaussianFoundations.Crossings
open Filter Topology Rules Square GaussianFoundations.Cross Places Graphs MeasureTheory Set Metric
variable {Z : Flow} {a b h t s r x y δ η : ℝ} {z u : Z} {p : Nat.Primes} {B C : Z → ℝ} {κ : Measure Z} {k : ℕ}

variable (Z) in
def intervalSlab (h a b : ℝ) : Z → ℝ := Motives.constIndicatorProfile h (Z.pos ⁻¹' Ioo a b)

theorem intervalSlab_apply : intervalSlab Z h a b z = if a < Z.pos z ∧ Z.pos z < b then h else 0 := by simp [intervalSlab, Motives.constIndicatorProfile, indicator]

theorem intervalSlab_le (n : 0 ≤ h) : intervalSlab Z h a b z ≤ h := by grind [intervalSlab_apply]

theorem pos_mem_Ioo_of_band_ne_zero (n : intervalSlab Z h a b z ≠ 0) : a < Z.pos z ∧ Z.pos z < b := by grind [intervalSlab_apply]

theorem tsupport_band_subset : tsupport (intervalSlab Z h a b) ⊆ Z.pos ⁻¹' Icc a b :=
  closure_minimal (fun _ m => Ioo_subset_Icc_self (pos_mem_Ioo_of_band_ne_zero m)) (isClosed_Icc.preimage Z.continuous_pos)

theorem isOpenProfile_band (n : 0 ≤ h) : IsOpenProfile (intervalSlab Z h a b) :=
  ⟨indicator_nonneg fun _ _ => n, (isOpen_Ioo.preimage Z.continuous_pos).lowerSemicontinuous_indicator n,
    ⟨h, forall_mem_range.2 fun _ => intervalSlab_le n⟩, (Z.isCompact_setOf_pos_mem_Icc a b).of_isClosed_subset (isClosed_tsupport _) tsupport_band_subset⟩

theorem isProfile_band (n : 0 ≤ h) : IsProfile (intervalSlab Z h a b) := (isOpenProfile_band n).profile

theorem integral_band_eq : ∫ z, intervalSlab Z h a b z ∂κ = κ.real (Z.pos ⁻¹' Ioo a b) * h := integral_indicator_const _ (Z.measurable_pos measurableSet_Ioo)

theorem mass_intervalSlab (l : a ≤ b) : mass (intervalSlab Z h a b) = (b - a) * h := by simp [mass, integral_band_eq, Measure.real, Z.volume_preimage_pos, l]

theorem shift_band_eq : Z.shift u (intervalSlab Z h a b) = intervalSlab Z h (a + Z.pos u) (b + Z.pos u) := by ext; simp [Flow.shift, intervalSlab_apply]

variable (Z) in
abbrev disc (h δ t : ℝ) : Z → ℝ := intervalSlab Z h (t - δ) (t + δ)

theorem near_level (co : Continuous B) {f : ℝ → ℝ} (cf : Continuous f) (l : ∀ z ∈ level Z t, f 0 < B z) :
    ∀ᶠ δ in 𝓝 0, ∀ z, |Z.pos z - t| ≤ δ → f δ ≤ B z := by
  obtain ⟨m, lt, le⟩ := (isCompact_level t).exists_forall_le' co.continuousOn l
  obtain ⟨m', lt, lt'⟩ := exists_between lt
  have := (Z.isProperMap_pos.isClosedMap _ (isClosed_le co (continuous_const (y := m')))).compl_mem_nhds (x := t) fun ⟨z, h, e⟩ => lt'.not_ge ((le z e).trans h)
  filter_upwards [eventually_closedBall_subset this, cf.continuousAt.eventually (ge_mem_nhds lt)] with δ s l z d
  exact l.trans (le_of_not_ge fun h => s d ⟨z, h, rfl⟩)

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Graphs c] [GraphBoxes c] {v : L.Place}

theorem inf_of_apart (b : IsOpenProfile B) (q : IsOpenProfile C) (h : ∀ x y, 0 < B x → 0 < C y → x⁻¹ * y ∉ c.stab v) : mass (B ⊔ C) = mass B + mass C := by
  have : B ⊓ C = 0 := funext fun z => le_antisymm (le_of_not_gt fun l => h z z (lt_min_iff.1 l).1 (lt_min_iff.1 l).2 (by simp)) ((b.inf q).1 z)
  simpa [this] using mass_sup_add_inf b.profile q.profile

theorem clean_of_apart (b : IsOpenProfile B) (q : IsOpenProfile C) (h : ∀ x y, 0 < B x → 0 < C y → x⁻¹ * y ∉ c.stab v) :
    ∀ᶠ k in atTop, Clean (c.K k B) (c.K k C) v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (B ⊔ C))] with k l
  have := excAt_curve (c := c) (k := k) .zero b.profile q.profile (by simpa) v 0
  rw [zero_add, zero_add, crossTail_of_apart b q h] at this
  refine .symm (le_of_le_of_eq ?_ this.symm)
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← c.K_sup b.profile q.profile, c.rk_K q.profile, c.rk_K (b.sup q).profile]
  have := inf_of_apart b q h; have := mass_nonneg b.profile; unfold mass at *; grind

theorem K_band_eq_inf_of_adjacent (n : 0 ≤ h) (l : a ≤ s) (l' : s ≤ b) (short : ∀ u ∈ c.stab v, |Z.pos u| < b - a → Z.pos u = 0) :
    ∀ᶠ k in atTop, Clean (c.K k (intervalSlab Z h a s)) (c.K k (intervalSlab Z h s b)) v ∧ c.K k (intervalSlab Z h a b) = c.K k (intervalSlab Z h a s) ⊓ c.K k (intervalSlab Z h s b) := by
  have ap x y (p : 0 < intervalSlab Z h a s x) (q : 0 < intervalSlab Z h s b y) : x⁻¹ * y ∉ c.stab v := fun m => by
    have := pos_mem_Ioo_of_band_ne_zero p.ne'; have := pos_mem_Ioo_of_band_ne_zero q.ne'; have := short _ m; rw [Z.pos_mul, Z.pos_inv] at this; grind
  refine (clean_of_apart (isOpenProfile_band n) (isOpenProfile_band n) ap).mono fun k cl => ⟨cl, ?_⟩
  have p {a b} := isProfile_band (Z := Z) (a := a) (b := b) n
  rw [← c.K_sup p p]
  refine eq_of_le_of_rk_le (c.K_anti (p.sup p) p (fun z => by simp only [Pi.sup_apply, intervalSlab_apply]; grind) k) ?_
  rw [c.rk_K (p.sup p), c.rk_K p, ← mass, ← mass, inf_of_apart (isOpenProfile_band n) (isOpenProfile_band n) ap, mass_intervalSlab l, mass_intervalSlab l', mass_intervalSlab (l.trans l')]
  gcongr 2; linarith

theorem Over.real_Ioo (o : Over c p v) (l : r ∈ Ioc 0 (Real.log p)) :
    (c.κ v).real (Z.pos ⁻¹' Ioo (Real.log p - r) (Real.log p + r)) = Real.log p * c.ord p v := by
  obtain ⟨u, m, e⟩ := o.length.mem
  refine (measureReal_congr (s := Z.pos ⁻¹' Ioo (Real.log p - r) (Real.log p + r)) (t := level Z (Real.log p)) (o.ae_mem.mono fun z k => ?_)).trans (log_mul_ord c p v).symm
  have := o.length.short _ (div_mem k m); rw [Z.pos_div, e] at this
  change _ ∧ _ ↔ _ = _; grind

variable [Arith c]

variable (c) in
theorem square_finite_band (n : 0 ≤ h) : c.square.Fin (intervalSlab Z h a b) := by
  have one a : c.square.Fin (intervalSlab Z h a (a + 1)) := by
    convert (((show c.square.Fin (intervalSlab Z 1 0 1) from Arith.slabFinite).shift (Z.real a)).1.smul n).1 using 1
    ext; simp [shift_band_eq, intervalSlab_apply, add_comm]
  obtain ⟨k, l⟩ : ∃ k : ℕ, b - a ≤ 1 + k / 2 := (exists_nat_ge (2 * (b - a))).imp fun _ _ => by linarith
  have short {a} (l : b - a ≤ 1) : c.square.Fin (intervalSlab Z h a b) := by
    convert ((one a).lattice (one (b - 1))).2.1 using 1; ext; simp only [Pi.inf_apply, intervalSlab_apply]; grind
  induction k generalizing a with
  | zero => exact short (by simpa using l)
  | succ k ih =>
    refine (le_total ..).elim short fun _ => ?_
    convert ((one a).lattice (ih (a := a + 1 / 2) (by push_cast at l; linarith))).1 using 1; ext; simp only [Pi.sup_apply, intervalSlab_apply]; grind

theorem vanishes_disc (lim : c.IsLimit v κ) (n : 0 ≤ η) (q : 0 ≤ y) (nz : s ≠ 0) :
    c.Vanishes (disc Z (η + y * Real.exp δ) δ (t + s)) (disc Z η δ t) v (κ.real (level Z s) * (y * Real.exp t)) := by
  refine (binomial c).vanishes lim (isOpenProfile_band n) (isOpenProfile_band (by positivity)) (isCompact_level s) (one_notMem_level nz) (by positivity) fun z p u (e : _ = s) => ?_
  have := pos_mem_Ioo_of_band_ne_zero p.ne'
  grw [disc, intervalSlab_le n, disc, intervalSlab_apply, ite_eq_left (by rw [Z.pos_mul]; grind), mul_div_assoc, Flow.exp, ← Real.exp_sub]; gcongr; linarith

theorem bound_disc (lim : c.IsLimit v κ) (n : 0 ≤ η) (q : 0 ≤ h) (l : 2 * δ < r) (l' : r < s) (lt : Real.exp δ * (η + h) < x) :
    c.crossTail (disc Z η δ t) (disc Z h δ (t + s)) v (κ.real (Z.pos ⁻¹' Ioo (s - r) (s + r)) * (x * Real.exp t)) = 0 := by
  have : 0 < x := lt.trans_le' (by positivity)
  obtain ⟨B, C, b, k, l₁, l₂, -, -, z⟩ := Inside.bound (c := c) (P := disc Z (x * Real.exp t) r s) (B := fun _ => Real.exp (t + δ) * η) (C := fun _ => h)
    ⟨isOpenProfile_band (by positivity), ⟨(Z.isCompact_setOf_pos_mem_Icc (t - δ) (t + δ)).inv, continuous_const, fun _ => by dsimp; positivity⟩,
      ⟨Z.isCompact_setOf_pos_mem_Icc (t + s - δ) (t + s + δ), continuous_const, fun _ => q⟩, fun a i b j => (binomial c).below (by positivity)
        (div_nonneg q (Z.exp_pos a).le) (by
          have le := i.2; simp only [Set.mem_inv, mem_ofPred_eq, Z.pos_inv] at i j
          grw [disc, intervalSlab_apply, ite_eq_left (by rw [Z.pos_mul]; grind), div_eq_mul_inv, ← Z.exp_inv, Flow.exp, le, Real.exp_add]
          linarith [mul_lt_mul_of_pos_right lt (Real.exp_pos t)])⟩ fun m => (tsupport_band_subset m).1.not_gt (by simpa)
  rw [← integral_band_eq]
  refine ((crossTail_mono (isProfile_band n) (isProfile_band q) b.self.profile k.self.profile (fun z => ?_) fun z => ?_).trans (z v κ lim).le).antisymm
    (crossTail_nonneg (isProfile_band n) (isProfile_band q)) <;> rw [intervalSlab_apply] <;> split_ifs with m
  · have := l₁ z⁻¹ (inv_mem_inv.2 ⟨m.1.le, m.2.le⟩)
    grw [← m.2.le, Flow.adj, Z.exp_inv, inv_inv, inv_inv] at this; exact le_of_mul_le_mul_left this.le (Z.exp_pos z)
  exacts [b.nonneg z, (l₂ z ⟨m.1.le, m.2.le⟩).le, k.nonneg z]

end GaussianFoundations.Crossings
end
end

-- SlidingFunctions/RationalRelations/ExactRelations.lean
section
namespace GaussianFoundations.SlidingFunctions.Relations.Nearly
open GaussianFoundations.Motives Filter Matrix Function Set Polynomial
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {M : Coefs ℓ} [Systems.Densities]

theorem two_le : (2 : ℝ) ≤ ℓ ^ 6 := mod_cast hℓ.1.two_le.trans (Nat.le_self_pow (by simp) _)

theorem siegel {s : ℕ} (A : Matrix (Fin s) (Fin (s + 1)) ℤ) {H : ℝ} (one : 1 ≤ H) (le : ∀ i j, |(A i j : ℝ)| ≤ H) :
    ∃ t ≠ 0, A *ᵥ t = 0 ∧ ∀ j, |((t j : ℤ) : ℝ)| ≤ ((s + 1) * H) ^ s := by
  obtain rfl | p := s.eq_zero_or_pos
  · exact ⟨1, by simp, Subsingleton.elim .., by simp⟩
  let _ := Matrix.seminormedAddCommGroup (m := Fin s) (n := Fin (s + 1)) (α := ℤ)
  obtain ⟨t, n, z, l⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by simp) (by simpa)
  refine ⟨t, n, z, fun j => (norm_le_pi_norm t j).trans (l.trans ?_)⟩
  simp only [Fintype.card_fin, Nat.cast_succ, add_sub_cancel_left, div_one, Real.rpow_natCast]
  gcongr
  exact max_le one ((norm_le_iff (by linarith)).2 le)

theorem isAlgebraic {α : ℂ} (h : Nearly fun o : Orbit M => o.pow α) (b : Orbit M) : IsAlgebraic ℚ (b.pow α) := by
  obtain ⟨o, f, off⟩ := exists_free M (finite_singleton b.p) le_rfl
  have two := two_le (ℓ := ℓ)
  have near (k : Fin (M.s + 1)) := h {b with k} o (Pi.single 0 1) f (by simpa using off) fun x => by
    by_contra! e
    obtain rfl : x = 0 := f.bijective.1 (funext fun j => by simpa using e j.succ)
    simpa using e 0
  generalize (ℓ : ℝ) ^ 6 = H at two near
  have one : 1 < H := by linarith
  refine .pow (gelfond (s := M.s) (B := H ^ (2 * M.s + 1)) (two.trans (le_self_pow₀ one.le (by simp))) fun C => ?_) _
  filter_upwards [eventually_all.2 fun k => near k ((H ^ (2 * M.s + 1)) ^ (C + 1)) (by positivity),
    (tendsto_pow_atTop_atTop_of_one_lt one).eventually_ge_atTop (M.s + 1)] with N e big
  choose m le n small using e
  obtain ⟨t, t0, z, l⟩ := siegel (.of fun j k => m k j.succ) (one_le_pow₀ one.le) fun _ _ => le _ _
  replace l (k) : |(t k : ℝ)| ≤ (H ^ N * H ^ N) ^ M.s := by grw [l, big]
  refine ⟨ofFn _ fun k => t k * m k 0, ⟨fun e => t0 (funext fun k => ?_), Nat.le_of_lt_succ (ofFn_natDegree_lt (by simp) _), fun i => ?_⟩, ?_⟩
  · exact (mul_eq_zero.1 (congrFun (injective_ofFn _ (e.trans (map_zero _).symm)) k)).resolve_right (by simpa using n k)
  · obtain c | c := lt_or_ge i (M.s + 1)
    · grw [ofFn_coeff_eq_val_of_lt _ c, Int.cast_mul, abs_mul, l, le]; exact le_of_eq (by ring)
    · rw [ofFn_coeff_eq_zero_of_ge _ c, Int.cast_zero, abs_zero]; positivity
  have e : aeval (α * Real.log b.p).exp (ofFn _ fun k => t k * m k 0) = ∑ k, t k * ∑ j, m k j * (vecCons {b with k := k.1} o j).pow α := by
    have (j : Fin M.s) : ∑ k, (t k * m k j.succ : ℂ) = 0 := mod_cast (dotProduct_comm ..).trans (congrFun z j)
    conv_rhs => enter [2, k]; rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    simp [← mul_assoc, ← Finset.sum_mul, this, ofFn_eq_sum_monomial, Orbit.pow]
  grw [e, norm_sum_le, Finset.mul_sum]
  refine (Finset.sum_lt_sum_of_nonempty (g := fun _ => 1 / (M.s + 1 : ℝ)) Finset.univ_nonempty fun k _ => ?_).trans_eq (by simp; field_simp)
  rw [lt_div_iff₀ (by positivity)]
  grw [norm_mul, Complex.norm_intCast, l, big]
  exact lt_of_eq_of_lt (by ring) (small k)

theorem linear {𝕜 : Type} [NormedField 𝕜] [CharZero 𝕜] {w : Orbit M → 𝕜} (h : Nearly w) (v : Normalised 𝕜) (alg : ∀ o, IsAlgebraic ℚ (w o))
    (φ : 𝕜 →+ ℚ) : ∃ x, ∀ o : Orbit M, o.form ⬝ᵥ x = φ (w o) := by
  have key {o : Fin M.s → Orbit M} {x b} (f : Free o) (e : ∀ j, (o j).form ⬝ᵥ x = φ (w (o j))) (off : Orbit.p b ∉ range fun j => (o j).p) :
      b.form ⬝ᵥ x = φ (w b) := by
    by_contra n
    obtain ⟨⟨d, d0⟩, i⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun j => φ (w (vecCons b o j))
    choose a ha using i
    replace ha (j) : (a j : ℚ) = d * φ (w (vecCons b o j)) := by simpa using ha j
    have ha' (j) : (a j : ℚ_[ℓ]) = d * φ (w (vecCons b o j)) := mod_cast ha j
    obtain ⟨C, l⟩ := v.liouville fun j => alg (vecCons b o j)
    have near := h b o a f off (fun y => by
      by_contra! c
      obtain rfl : y = (d : ℚ_[ℓ]) • x := f.bijective.1 (funext fun j => by simpa [ha', e] using c j.succ)
      simpa [ha', n, nonZeroDivisors.ne_zero d0] using c 0) ((ℓ ^ 6) ^ C) (by positivity)
    obtain ⟨N, ⟨m, le, n, small⟩, l⟩ := (near.and ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le (two_le (ℓ := ℓ)))).eventually l)).exists
    have z := congrArg φ (l m le (by rwa [pow_right_comm]))
    simp only [← zsmul_eq_mul, map_sum, map_zsmul, map_zero] at z
    refine n (Int.cast_injective (α := ℚ) ?_)
    simpa [dotProduct, ha, mul_left_comm _ (d : ℚ), ← Finset.mul_sum] using Or.inr (a := d = 0) z
  obtain ⟨o, f, -⟩ := exists_free M finite_empty le_rfl
  obtain ⟨x, e⟩ := f.bijective.2 fun j => φ (w (o j))
  refine ⟨x, fun b => ?_⟩
  obtain ⟨o', f', off⟩ := exists_free M ((finite_range fun j => (o j).p).insert b.p) le_rfl
  exact key f' (fun j => key f (congrFun e) (off j <| .inr ·)) fun ⟨j, e⟩ => off j (.inl e)

end GaussianFoundations.SlidingFunctions.Relations.Nearly
end

