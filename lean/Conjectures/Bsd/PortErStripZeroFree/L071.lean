import Conjectures.Bsd.PortErStripZeroFree.L065
import Conjectures.Bsd.PortErStripZeroFree.L066
import Conjectures.Bsd.PortErStripZeroFree.L068

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Theta/Marks/AdditiveCharactersLattices.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open Ideles hiding Class
open NumberField.mixedEmbedding Module
open scoped Classical Pointwise
variable {K : Type} [Field K] [NumberField K]

variable (K) in
def chars : AddSubmonoid (Adele K →+ UnitAddCircle) :=
  { carrier := {ψ | ∃ N ≠ 0, ∃ l : mixedSpace K →L[ℝ] ℝ, ∀ z ∈ multiples K N, ψ z = l (arch z)}
    zero_mem' := ⟨1, one_ne_zero, 0, by simp⟩, add_mem' := fun ⟨N, n, l, h⟩ ⟨M, m, l', k⟩ => ⟨N * M, mul_ne_zero n m, l + l', fun z i => by
      simp [h z (multiples_le (by simp) i), k z (multiples_le (by simp) i)]⟩ }

theorem continuous_char (ψ) : ψ ∈ chars K → Continuous ψ := fun ⟨N, n, l, h⟩ =>
  continuous_of_continuousAt_zero ψ (ContinuousAt.congr (f := fun z : Adele K => (l (arch z) : UnitAddCircle)) (Continuous.continuousAt (by (have mathRule0 := @GaussianFoundations.Ideles.continuous_arch; fun_prop)))
    (Filter.mem_of_superset ((isOpen_multiples n).mem_nhds (zero_mem _)) fun z m => (h z m).symm))

theorem exists_char (z : Adele K) (h : z ≠ 0) : ∃ ψ ∈ chars K, ψ z ≠ 0 := by
  by_cases a : arch z = 0
  · obtain ⟨N, n, s⟩ := exists_small_subset (compl_singleton_mem_nhds h.symm)
    obtain ⟨χ, k⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := (z : Adele K ⧸ multiples K N)) fun e =>
      s ⟨by simp [a], (QuotientAddGroup.eq_zero_iff z).1 e⟩ rfl
    let i : AddCircle (1 : ℚ) →+ UnitAddCircle := QuotientAddGroup.map _ _ (Rat.castHom ℝ) (by simp)
    have inj x : i x = 0 → x = 0 := QuotientAddGroup.induction_on x fun x e => (AddCircle.coe_eq_zero_iff _).2
      (((AddCircle.coe_eq_zero_iff (x := (x : ℝ)) 1).1 e).imp fun n e => Rat.cast_injective (α := ℝ) (by simpa using e))
    exact ⟨(i.comp χ).comp (QuotientAddGroup.mk' _), ⟨N, n, 0, fun z m =>
      (congrArg (i.comp χ) ((QuotientAddGroup.eq_zero_iff z).2 m)).trans (map_zero _)⟩, fun e => k (inj _ e)⟩
  · obtain ⟨l, e⟩ := SeparatingDual.exists_eq_one (R := ℝ) a
    refine ⟨.mk' (fun z => ((2⁻¹ : ℝ) • l) (arch z)) (by simp [mul_add]), ⟨1, one_ne_zero, _, fun _ _ => rfl⟩, ?_⟩
    have := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ)) (a := 2⁻¹) (by norm_num)).not.2 (by simp)
    simpa [e] using this

theorem isTest_digits (M : ℕ) {Ω : Type} [Fintype Ω] (ψ : Ω → chars K) : ∃ N, IsTest N fun z ω => digit M ((ψ ω).1 z) := by
  have (ψ : chars K) : ∃ N, IsTest N fun z => digit M (ψ.1 z) := by
    obtain ⟨ψ, N, n, l, h⟩ := ψ
    refine ⟨N, ((IsTest.floor n ((M : ℝ) • l) (g := fun z => M * (ψ z - l (arch z)).out + 1 / 2) fun z _ z' _ m => ?_).comp Int.cast).congr fun z _ => ?_⟩
    · rw [sub_eq_sub_iff_sub_eq_sub.1 (show ψ z' - ψ z = l (arch z') - l (arch z) by simpa using h _ m)]
    · simpa [round_eq, mul_add, add_assoc] using (digit_coe M (l (arch z) + (ψ z - l (arch z)).out)).symm
  choose N h using fun ω => this (ψ ω)
  have n : ∏ ω, N ω ≠ 0 := Finset.prod_ne_zero_iff.2 fun ω _ => (h ω).ne_zero
  exact ⟨_, .pi n fun ω => (h ω).mono n (Finset.dvd_prod_of_mem _ (by simp))⟩

theorem exists_moderate (u : Idele K) {a : ℝ} (p : 0 < a) (b : ℝ) : ∃ (W : Set (Idele K)) (F : Finset K), IsCompact W ∧
    (∀ x, inorm x ∈ Set.Icc a b → ∃ y ∈ W, ∃ k, y * diag k = x) ∧
      ∀ x ∈ W, ∀ t, x.1 * algebraMap K _ t ∈ cube K 2 ∨ (u * x).1 * algebraMap K _ t ∈ cube K 2 → t ∈ F := by
  obtain ⟨C, c, h⟩ := exists_compact K
  have w := ((isCompact_Icc (a := -b.log) (b := -a.log)).image continuous_realIdele).mul c
  have f := finite_of_isCompact (((w.union (w.smul u)).inv.image Units.continuous_val).mul (isCompact_cube (r := 2)))
  refine ⟨_, f.toFinset, w, fun x m => ?_, fun x m t k => f.mem_toFinset.2 ?_⟩
  · have q := inorm_pos x
    obtain ⟨k, i⟩ := h ((realIdele K (-(inorm x).log))⁻¹ * x) (by simp [Real.exp_log q, q.ne'])
    exact ⟨_, Set.mul_mem_mul ⟨-(inorm x).log, ⟨by gcongr; exact m.2, by gcongr; exact m.1⟩, rfl⟩ i, k⁻¹, by simp [mul_assoc]⟩
  · obtain k | k := k
    exacts [⟨_, ⟨x⁻¹, Set.inv_mem_inv.2 (.inl m), rfl⟩, _, k, x.inv_mul_cancel_left _⟩,
      ⟨_, ⟨(u * x)⁻¹, Set.inv_mem_inv.2 (.inr ⟨x, m, rfl⟩), rfl⟩, _, k, (u * x).inv_mul_cancel_left _⟩]

theorem exists_lattice (F : Finset K) : ∃ w : Fin (finrank ℚ K) → K, LinearIndependent ℤ w ∧ ∃ k : ℕ,
    ∀ t ∈ F, ∃ l : _ → ℤ, ∑ j, ‖l j‖ ≤ k ∧ ∑ j, l j • w j = t := by
  let e := finBasis ℚ K
  obtain ⟨⟨n, z⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : F × _ => e.repr p.1 p.2
  choose l h using h
  replace z : (n : ℚ) ≠ 0 := by simpa using z
  obtain ⟨k, b⟩ := Finite.exists_le fun t => ⌈∑ j, ‖l (t, j)‖⌉₊
  refine ⟨fun j => (n : ℚ)⁻¹ • e j, (e.linearIndependent.units_smul fun _ => (Units.mk0 _ z)⁻¹).restrict_scalars' ℤ, k,
    fun t m => ⟨_, Nat.ceil_le.1 (b ⟨t, m⟩), (Finset.sum_congr rfl fun j _ => ?_).trans (e.sum_repr t)⟩⟩
  simp only [eq_intCast, zsmul_eq_mul] at h
  rw [← smul_assoc, zsmul_eq_mul, h]; field_simp

theorem eq_zero_of_relation {u : Idele K} (n : (u : Ideles.Class K) ≠ 1) {a b : K} (h : algebraMap K _ a + u.1 * algebraMap K _ b = 0) :
    a = 0 ∧ b = 0 := by
  have : Nontrivial (Adele K) := arch.domain_nontrivial
  obtain rfl | z := eq_or_ne b 0
  · simpa using h
  have e : algebraMap K _ (-a * b⁻¹) = u.1 := by rw [map_mul, map_neg, neg_eq_of_add_eq_zero_right h, mul_assoc, ← map_mul]; simp [z]
  exact (n ((QuotientGroup.eq_one_iff u).2 ⟨.mk0 (-a * b⁻¹) fun k => u.ne_zero (by rw [← e, k, map_zero]), Units.ext e⟩)).elim

variable {κ : Type}

def bases (u : Idele K) (w : κ → K) (x : Idele K) : κ ⊕ κ → Adele K :=
  Sum.elim (fun j => x.1 * algebraMap K _ (w j)) fun j => (u * x).1 * algebraMap K _ (w j)

theorem no_relation [Fintype κ] {u : Idele K} (n : (u : Ideles.Class K) ≠ 1) {w : κ → K} (free : LinearIndependent ℤ w) (x) (h : κ ⊕ κ → ℤ)
    (e : ∑ j, h j • bases u w x j = 0) : h = 0 := by
  have := eq_zero_of_relation n (a := ∑ j, h (.inl j) • w j) (b := ∑ j, h (.inr j) • w j) (x.mul_right_eq_zero.1 (by
    rw [← e, Fintype.sum_sum_type]
    simp only [bases, Sum.elim_inl, Sum.elim_inr, mul_add, map_sum, Finset.mul_sum, zsmul_eq_mul, map_mul, map_intCast, Units.val_mul]
    refine congrArg₂ _ ?_ ?_ <;> exact Finset.sum_congr rfl fun _ _ => by ring))
  rw [Fintype.linearIndependent_iff] at free
  ext (j | j); exacts [free (h <| .inl ·) this.1 j, free (h <| .inr ·) this.2 j]

end GaussianFoundations.Theta.Marks
end
end

-- Theta/Marks/Main.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open Ideles hiding Class
open Finset Filter Module
open ZMod (toAddCircle)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {C C' : ℝ}

theorem Bits.dist_le {S Ω c ε δ} {M k : ℕ} [NeZero M] (B : Bits L S Ω (ZMod M) c ε (δ / (2 * k + 3))) (p : 0 < δ)
    (θ : Ω → UnitAddCircle) {φ : Ω → UnitAddCircle} {g : Ω → ZMod M} (h : ∀ ω, dist (φ ω) (toAddCircle (g ω)) ≤ k / M) :
    dist (B.Y ((fun ω => digit M (θ ω)) + g)) (B.Y fun ω => digit M (θ ω + φ ω)) ≤ δ := by
  obtain ⟨A, l, m⟩ := exists_carries M (k + 1)
  refine (B.carry A fun ω => m _ ?_).trans (le_trans (by gcongr; exact_mod_cast l) (mul_div_cancel₀ δ (b := (2 * k + 3 : ℝ)) (by positivity)).le)
  rw [map_sub, Pi.add_apply, map_add, ← dist_eq_norm]
  refine (dist_triangle_left _ _ (θ ω + φ ω)).trans ?_
  grw [dist_add_add_le, dist_digit, dist_digit, h]; apply le_of_eq; push_cast; ring

variable (K) in
theorem exists_marks (H : HasCharges L C) (o : Site) : ∃ c > 0, ∃ ε > 0, ∃ B > 0, ∀ δ > 0, ∀ u : Idele K, (u : Ideles.Class K) ≠ 1 →
    ∀ (W : Set (Idele K)) (F : Finset K), IsCompact W → ∃ (N : ℕ) (y : Adele K → L.Sub Unit), IsTest N y ∧ ∃ s < 1,
      (∀ z, On {o}ᶜ (y z) ∧ Neutral (y z) ∧ rk (y z) = s) ∧ ∀ x ∈ W, ∀ z,
        (∀ t ∈ F, t ≠ 0 → 4 * c ≤ dist (y (site (u * x) z t)) (y z)) ∧ ∃ V : Witness L {o}ᶜ c ε B s,
          ∀ t ∈ F, V.Φ - δ ≤ V.Q.meanOn (y (site x z t)) ∧ -δ ≤ V.R.meanOn (y (site (u * x) z t)) := by
  obtain ⟨c, pc, ε, pε, H⟩ := exists_bits H o
  let B : ℝ := 1 + Fintype.card (Fin (finrank ℚ K))
  refine ⟨c, pc, ε, pε, B, by positivity, fun δ pδ u n W F cW => ?_⟩
  obtain ⟨η, pη, hη, lη⟩ : ∃ η > 0, B / (δ / 2) * η ≤ δ / 2 ∧ η ≤ c :=
    ⟨min (δ / 2 / (B / (δ / 2))) c, by positivity, (le_div_iff₀' (by positivity)).1 (min_le_left ..), min_le_right ..⟩
  obtain ⟨w, free, k, span⟩ := exists_lattice F
  obtain ⟨T, H⟩ := H (η / (2 * ((k + 1) * 2 : ℕ) + 3)) (by positivity)
  have : Nontrivial (Adele K) := arch.domain_nontrivial
  have cont (t : K) : Continuous fun x : Idele K => x.1 * algebraMap K _ t := Units.continuous_val.mul continuous_const
  have one t (m : t ∈ F.erase 0) := eventually_registers continuous_char exists_char cW (w := fun (x : Idele K) (_ : Unit) => (u * x).1 * algebraMap K _ t)
    (fun _ => (cont t).comp (continuous_const_mul u)) (fun x h e => by
      rw [Fintype.sum_unique, ← mul_smul_comm, Units.mul_right_eq_zero, ← map_zsmul, map_eq_zero] at e
      exact funext fun _ => by simpa [ne_of_mem_erase m] using e) T
  have all := eventually_registers continuous_char exists_char cW (w := bases u w)
    (by rintro (j | j); exacts [cont (w j), (cont (w j)).comp (continuous_const_mul u)]) (no_relation n free) T
  obtain ⟨S, one, all⟩ := (((Finset.eventually_all _).2 one).and all).exists
  obtain ⟨b⟩ := H S
  obtain ⟨N, test⟩ := isTest_digits (2 ^ T) (list S)
  let f z ω := digit (2 ^ T) ((list S ω).1 z)
  have carry z x t {g : _ → ZMod (2 ^ T)} (h : ∀ ω, dist ((list S ω).1 (x.1 * algebraMap K _ t)) (toAddCircle (g ω)) ≤ (k + 1) * (2 / (2 ^ T : ℕ))) :
      dist (b.Y (f z + g)) (b.Y (f (site x z t))) ≤ η := by
    simp only [f, site, map_add]; exact b.dist_le pη _ fun ω => (h ω).trans (by simp [mul_div_assoc])
  refine ⟨N, fun z => b.Y (f z), test.comp b.Y, b.s, b.lt_one, fun _ => ⟨b.off _, b.neutral _, b.rk_eq _⟩, fun x m z => ⟨fun t i n => ?_, ?_⟩⟩
  · obtain ⟨g, un, h⟩ := one t (mem_erase.2 ⟨n, i⟩) x m
    have := (b.add (f z) (g := (g · ())) ((uniform_equiv (.funUnique ..)).comp un)).trans (dist_triangle _ (b.Y (f (site (u * x) z t))) _)
    linarith [carry z (u * x) t fun ω => (h ω ()).trans (le_mul_of_one_le_left (by positivity) (by simp))]
  obtain ⟨g, un, h⟩ := all x m
  obtain ⟨V, hV⟩ := b.charge (f z) un
  refine ⟨V, fun t i => ?_⟩
  obtain ⟨l, small, rfl⟩ := span t i
  have near (x : Idele K) (g : _ → _ → ZMod (2 ^ T)) (Q : GaussianFoundations.Flag (L.Sub Unit)) (n : ‖Q‖ ^ 2 ≤ B)
      (h : ∀ ω j, dist ((list S ω).1 (x.1 * algebraMap K _ (w j))) (toAddCircle (g ω j)) ≤ 2 / (2 ^ T : ℕ)) :
      Q.meanOn (b.Y (f z + fun ω => ∑ j, l j • g ω j)) - δ ≤ Q.meanOn (b.Y (f (site x z (∑ j, l j • w j)))) := by
    have := carry z x (∑ j, l j • w j) (g := fun ω => ∑ j, l j • g ω j) fun ω => by
      simp only [map_sum, mul_sum, map_zsmul, mul_smul_comm]
      refine (dist_sum_sum_le_of_le (d := fun j => ‖l j‖ * (2 / (2 ^ T : ℕ))) _ fun j _ => ?_).trans (by rw [← sum_mul]; gcongr; linarith)
      grw [dist_eq_norm, ← smul_sub, norm_zsmul_le, ← dist_eq_norm, h]
    grw [meanOn_le_add Q n (half_pos pδ) _ (b.Y (f (site x z (∑ j, l j • w j)))), this]; linarith
  have := hV fun c => ∑ j, l j • c j
  exact ⟨le_trans (sub_le_sub_right this.1 δ) (near x _ V.Q V.norm_Q fun ω j => h ω (.inl j)),
    le_trans ((zero_sub δ).ge.trans (sub_le_sub_right this.2.ge δ)) (near (u * x) _ V.R V.norm_R fun ω j => h ω (.inr j))⟩

theorem marksSeparate (𝓜 : LargeMatrices K L) [Lines 𝓜] [PrimeFacts K] (bub : Bubbles 𝓜 C) (H : HasCharges L C') : MarksSeparate 𝓜 := by
  obtain ⟨c, pc, ε, pε, B, pB, H⟩ := exists_marks K H 𝓜.site
  obtain ⟨γ, pγ, m₀, short⟩ := exists_short bub pc
  obtain ⟨μ, pμ, share⟩ := exists_part 𝓜
  obtain ⟨δ, pδ, gain⟩ : ∃ δ > 0, 9 * δ = ε * γ * (μ / 2) := ⟨ε * γ * μ / 18, by positivity, by ring⟩
  obtain ⟨b, pb, fine⟩ := eventually_fine.1 (short.and ((share _ (half_pos pδ)).and (share _ (half_pos pμ))))
  refine ⟨fun u one n => ⟨δ / (B / δ), by positivity, b, pb, fun a pa => ?_⟩⟩
  obtain ⟨W, F, cW, rep, diff⟩ := exists_moderate u pa b
  obtain ⟨N, y, test, s, lt, hy, H⟩ := H δ pδ u n W F cW
  obtain ⟨T, hT⟩ : ∃ T : Test 𝓜, ∀ z, ‖arch z‖ ≤ 2⁻¹ → T.y z = y z :=
    ⟨{ N, y z := if ‖arch z‖ ≤ 2⁻¹ then y z else ⊤
       isTest := ((IsTest.ball test.ne_zero 0 (ρ := 2⁻¹) (by simp)).prod test).of_dependsOn test.ne_zero dvd_rfl (by simp +contextual)
       off z := by split; exacts [(hy z).1, Class.top _]
       neutral z := by split; exacts [(hy z).2.1, Class.top _]
       eq_top z := by simp [show y z ≠ ⊤ from fun e => lt.ne' (by simpa [e] using (hy z).2.2)] }, by simp +contextual⟩
  have mark {x z t} (h : (T.line x z).mark t ≠ ⊤) : (T.line x z).mark t = y (site x z t) := by simp [mark_ne_top.1 h, hT]
  refine ⟨T, ?_⟩
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (B / δ)).eventually_le_const pδ]
    with m l pm big x hx z hz out
  obtain ⟨short, near, half⟩ := fine (u * x) (by simpa [one] using hx.2)
  have near' := (fine x hx.2).2.1 T z
  have read x : 0 ∈ (T.line x z).unmarkedPoints := by simpa [hz, T.eq_top]
  obtain ⟨x', i, k, e⟩ := rep x hx
  have e' : u * x' * diag k = u * x := by rw [mul_assoc, e]
  have mem {x' x a b} (e : x' * diag k = x) (i : a ∈ Ideles.box x z) (j : b ∈ Ideles.box x z) : x'.1 * algebraMap K _ (k * a - k * b) ∈ cube K 2 :=
    sub_mem_of_box (mem_box_diag.1 (e ▸ i)) (mem_box_diag.1 (e ▸ j))
  obtain ⟨V, hV⟩ := (H x' i z).2
  rw [div_le_iff₀' (by positivity)]
  refine separate V pε pδ pm big (read x) (read _) (fun t h => ?_) (fun t h => ?_) (fun t h => by rw [mark h, (hy _).2.2])
    (short T z _ (fun a b p q n => ?_) m l) ?_ (by rw [gain]; gcongr; linarith [(abs_lt.1 (half T z)).1])
  · rw [mark h, ← e, site_mul_diag]; simpa using (hV _ (diff x' i _ (.inl (mem e (mark_ne_top.1 h).1 (zero_mem_box.2 hz))))).1
  · rw [mark h, ← e', site_mul_diag]; simpa using (hV _ (diff x' i _ (.inr (mem e' (mark_ne_top.1 h).1 (zero_mem_box.2 hz))))).2
  · have := (H x' i (site (u * x') z (k * b))).1 _ (diff x' i _ (.inr (mem e' (mark_ne_top.1 p).1 (mark_ne_top.1 q).1))) (by simpa [sub_eq_zero])
    rw [site_site, add_sub_cancel, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, (hy _).2.2, (hy _).2.2] at this
    rw [mark p, mark q, ← e', site_mul_diag, site_mul_diag]; linarith
  · linarith [abs_sub_le (part (T.line x z)) μ (part (T.line (u * x) z)), abs_sub_comm μ (part (T.line (u * x) z)), near T z]

end GaussianFoundations.Theta.Marks
end
end

-- Theta/ThetaCode.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped BigOperators Nat
variable {K : Type} [Field K] [NumberField K] {L L' : Lin} [World L] [World L'] [Reductions L] {C ε : ℝ}

theorem exists_sample {β : Type} {G : Adele K → β} (s : IsStep G) (e : 0 < ε) : ∃ (κ : Type) (_ : Fintype κ) (ω : κ → G '' cube K 1),
    ∀ (f : β → ℝ) B, (∀ b ∈ G '' cube K 1, |f b| ≤ B) → |𝔼 k, f (ω k) - ∫ z, f (G z) ∂law K| ≤ ε * B := by
  have := s.finite.fintype
  let w (b : G '' cube K 1) := (law K).real {z ∈ cube K 1 | G z = b}
  have I (f : β → ℝ) : ∫ z, f (G z) ∂law K = ∑ b, w b * f b := by
    have m : ∀ b : G '' cube K 1, MeasurableSet {z ∈ cube K 1 | G z = b} := by rintro ⟨_, z, m, rfl⟩; exact s.measurableSet z m
    simp only [w, ← smul_eq_mul, ← integral_indicator_const _ (m _)]
    rw [← integral_finsetSum _ fun b _ => (integrable_const _).indicator (m b)]
    refine integral_congr_ae (ae_mem_cube.mono fun z m => .symm <| (Fintype.sum_eq_single ⟨G z, z, m, rfl⟩ fun b n => ?_).trans (by simp [m]))
    apply Set.indicator_of_notMem
    exact fun h => n (Subtype.ext h.2.symm)
  have one : ∑ b, w b = 1 := by simpa using (I 1).symm
  have t b := tendsto_nat_floor_mul_div_atTop (a := w b) measureReal_nonneg
  have := tendsto_finsetSum univ fun b _ => (((t b).div (tendsto_finsetSum univ fun b _ => t b) (by simp [one])).sub_const (w b)).abs
  obtain ⟨M, h, p⟩ := ((this.eventually_le_const (u := ε) (by simpa [one])).and (eventually_gt_atTop 0)).exists
  simp only [Pi.div_apply, ← sum_div, div_div_div_cancel_right₀ p.ne'] at h
  refine ⟨Σ b, Fin ⌊w b * M⌋₊, inferInstance, (·.1), fun f B l => ?_⟩
  have : 0 ≤ B := (abs_nonneg _).trans (l _ ⟨0, mem_of_mem_nhds (cube_mem_nhds one_pos), rfl⟩)
  simp only [I, Fintype.expect_eq_sum_div_card, Fintype.sum_sigma, sum_const, card_fin, nsmul_eq_mul, Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  grw [sum_div, ← sum_sub_distrib, abs_sum_le_sum_abs, ← h, sum_mul]
  exact sum_le_sum fun b _ => by grw [mul_div_right_comm, ← sub_mul, abs_mul, l b b.2]

theorem exists_mix {ι : Type} [Finite ι] {f : ι → Adele K → L.Sub Unit} (s : ∀ i, IsStep (f i)) (b : ∀ i z, Bdl (f i z)) (e : 0 < ε) :
    ∃ A : ι → L.Sub Unit, (∀ i, Bdl (A i) ∧ ht (A i) ≤ ∫ z, ht (f i z) ∂law K + ε) ∧
      ∀ V i j, |dist (red V (A i)) (red V (A j)) - meanDist V (f i) (f j)| ≤ ε := by
  obtain ⟨B, B1, l⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i =>
    (IsStep.pi s).finite.eventually_all.2 fun X _ => eventually_ge_atTop |ht (X i)|)).exists
  obtain ⟨κ, _, ω, h⟩ := exists_sample (IsStep.pi s) (ε := ε / B) (by positivity)
  replace h f l := (h f B l).trans (div_mul_cancel₀ _ (by positivity)).le
  have b i k : Bdl ((ω k).1 i) := by obtain ⟨z, -, e⟩ := (ω k).2; exact e ▸ b i z
  refine ⟨fun i => avg fun k => (ω k).1 i, fun i => ⟨bundle_avg (b i), ?_⟩, fun V i j => ?_⟩
  · linarith [ht_avg (b i), (abs_le.1 (h _ (l i))).2]
  · rw [dist_red_avg]
    exact h (fun X => dist (red V (X i)) (red V (X j))) fun X _ => by grw [abs_dist, (red V).dist_le, dist_le_one, B1]

variable {c : ℕ → ℝ}

variable (K) in
def shift (c : ℕ → ℝ) (n : ℕ) : Idele K := realIdele K (-Real.log (n ! / c n))

theorem inorm_shift {n} (p : 0 < c n) : inorm (shift K c n) = n ! / c n := by simp [shift, Real.exp_log (by positivity : 0 < n ! / c n)]

def Fast (c : ℕ → ℝ) (Q : ℕ → Idele K → Prop) : Prop :=
  ∀ (x : ℕ → Idele K) r, Tendsto (fun n => inorm (x n)) atTop (𝓝 r) → ∀ᶠ n in atTop, Q n ! (x n * shift K c n)

theorem Fast.const {Q : ℕ → Idele K → Prop} (h : Fast c Q) (x) : ∀ᶠ n in atTop, Q n ! (x * shift K c n) := h (fun _ => x) _ tendsto_const_nhds

theorem eventually_fast {Q : ℕ → ℕ → Idele K → Prop} (h : ∀ i, ∃ g > 0, ∀ᶠ m in atTop, g ∣ m → ∀ᶠ x in fine K, Q i m x) :
    ∀ᶠ c in atTop, ∀ i, Fast c (Q i) := by
  choose b p H using fun n => eventually_fine.1 ((range n).eventually_all.2 fun i _ =>
    (eventually_imp_distrib_left (q := Q i n !) (f := fine K)).2 id)
  refine (eventually_ge_atTop fun n : ℕ => n * n ! / b n).mono fun c l i x r t => ?_
  obtain ⟨g, g0, h⟩ := h i
  filter_upwards [factorial_tendsto_atTop.eventually h, eventually_ge_atTop g, eventually_gt_atTop i,
    t.eventually_le_const (lt_add_one r), tendsto_natCast_atTop_atTop.eventually_ge_atTop (r + 1)] with n h gn lt u v
  have := p n
  have := g0.trans_le gn
  have c0 : 0 < c n := lt_of_lt_of_le (by positivity) (l n)
  refine H n _ ?_ i (mem_range.2 lt) (h (Nat.dvd_factorial g0 gn))
  grw [map_mul, inorm_shift c0, u, v, ← mul_div_assoc, div_le_comm₀ c0 (p n)]; exact l n

variable (K) in
theorem exists_nets : ∃ r : ℕ → Ideles.Class K → Idele K, (∀ n, (Set.range (r n)).Finite) ∧
    ∀ z, Tendsto (fun n => (r n z : Ideles.Class K)) atTop (𝓝 z) := by
  obtain ⟨e, d⟩ := TopologicalSpace.exists_dense_seq (flow K)
  refine ⟨fun n z => ((toFlow K).symm (SimpleFunc.nearestPt e n (toFlow K z))).out, fun n => ?_, fun z => ?_⟩
  · exact ((SimpleFunc.nearestPt e n).finite_range.image fun z => ((toFlow K).symm z).out).subset (Set.range_subset_iff.2 fun z => ⟨_, ⟨_, rfl⟩, rfl⟩)
  · simp only [QuotientGroup.out_eq']
    exact ((map_continuous (toFlow K).symm).tendsto' _ z rfl).comp (SimpleFunc.tendsto_nearestPt (d (toFlow K z)))

variable {𝓜 : LargeMatrices K L} [Lines 𝓜] (T : Test 𝓜) (B : Bubbles 𝓜 C)

def Test.Steady (c : ℕ → ℝ) : Prop := ∀ ε > 0, ∃ V ∈ 𝓝 (1 : Ideles.Class K), ↑(U K T.N) ⊆ V ∧
  Fast c fun m x => inorm x ≤ 1 ∧ ∀ x' : Idele K, ↑(x' / x) ∈ V → ∀ D, meanDist D (T.val m x') (T.val m x) ≤ ε

theorem Test.steady : ∀ᶠ c in atTop, T.Steady c := by
  choose V v u H using fun i : ℕ => T.exists_near (Nat.one_div_pos_of_nat (n := i))
  refine (eventually_fast (Q := fun i m x => inorm x ≤ 1 ∧ ∀ x' : Idele K, ↑(x' / x) ∈ V i → ∀ D,
    meanDist D (T.val m x') (T.val m x) ≤ 2 * (1 / (i + 1))) fun i => ⟨1, one_pos, ?_⟩).mono fun c h ε e => ?_
  · filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const (Nat.one_div_pos_of_nat (n := i))] with m l _
    exact (tendsto_inorm.eventually_le_const one_pos).and ((H i).mono fun x H x' v D => meanDist_le fun z k => by linarith [(H x' v z k).1 m])
  obtain ⟨i, l⟩ := exists_nat_one_div_lt (half_pos e)
  exact ⟨V i, v i, u i, fun x r t => (h i x r t).mono fun n h => ⟨h.1, fun x' v D => by linarith [h.2 x' v D]⟩⟩

include B in
theorem Test.exists_stages (p : ∀ n, 0 < c n) (S : T.Steady c) : ∃ X : ℕ → Ideles.Class K → L.Sub Unit,
    (∀ z, ∀ᶠ n in atTop, Bdl (X n z) ∧ ht (X n z) / c n ≤ (C * radiusSize K + 2) * Real.exp (pos z)) ∧
    ∀ x x' : Idele K, ∀ ε > 0, ∀ᶠ n in atTop, ∀ V,
      |dist (red V (X n x)) (red V (X n x')) - meanDist V (T.val n ! (x * shift K c n)) (T.val n ! (x' * shift K c n))| ≤ ε := by
  obtain ⟨r, fin, t⟩ := exists_nets K
  have low (n : ℕ) (x) : ∃ f : Adele K → L.Sub Unit, IsStep f ∧ (∀ z, Bdl (f z)) ∧ (inorm x ≤ 1 →
      (∀ z, dist (f z) (T.val n ! x z) ≤ C / n !) ∧ ∫ z, ht (f z) ∂law K ≤ (C * radiusSize K + 1) * (n ! / inorm x)) := by
    by_cases l : inorm x ≤ 1
    · simpa [l] using T.exists_low B n.factorial_pos l
    · exact ⟨_, T.isTest.isStep.comp fun _ => ⊥, by simp [l]⟩
  choose f s b low using low
  choose A h d using fun n => have := (fin n).to_subtype
    exists_mix (fun x : Set.range (r n) => s n (x * shift K c n)) (fun _ => b _ _) (ε := min 1 (c n) * (1 / (n + 1))) (by have := p n; positivity)
  have tiny := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have norm z : Tendsto (fun n => inorm (r n z)) atTop (𝓝 (Real.exp (-pos z))) := by
    simpa only [inorm_eq_exp] using! ((continuous_pos.tendsto z).comp (t z)).neg.rexp
  have le z := ((S 1 one_pos).choose_spec.2.2 _ _ (norm z)).mono fun _ => And.left
  refine ⟨fun n z => A n ⟨_, z, rfl⟩, fun z => ?_, fun x x' ε e => ?_⟩
  · filter_upwards [le z, ((((norm z).inv₀ (Real.exp_ne_zero _)).const_mul (C * radiusSize K + 1)).add tiny).eventually_le_const
      (u := (C * radiusSize K + 2) * Real.exp (pos z)) (by simp [Real.exp_neg, Real.exp_pos])] with n l u
    have := p n
    refine ⟨(h ..).1, le_trans ?_ u⟩
    grw [(h ..).2, (low n _ l).2, min_le_right, map_mul, inorm_shift this]; apply le_of_eq; field
  have near (x : Idele K) : ∀ᶠ n in atTop, ∀ V, meanDist V (f n (r n x * shift K c n)) (T.val n ! (x * shift K c n)) ≤ 2 * (ε / 5) := by
    obtain ⟨V, v, -, F⟩ := S (ε / 5) (by positivity)
    filter_upwards [le x, F.const x, (tendsto_div_nhds_one_iff.2 (t x)).eventually_mem v, factorial_tendsto_atTop.eventually
      ((tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < ε / 5))] with n l F v k D
    grw [meanDist_triangle (s ..) (T.isStep_val n ! (r n x * shift K c n)) (T.isStep_val ..), meanDist_le fun z _ => (low n _ l).1 z,
      F.2 _ (by rwa [mul_div_mul_right_eq_div]), k, two_mul]
  filter_upwards [near x, near x', tiny.eventually_le_const (by positivity : 0 < ε / 5)] with n a a' l V
  refine ((abs_sub_le _ _ _).trans (add_le_add (d ..) (abs_meanDist_sub (s ..) (s ..) (T.isStep_val ..) (T.isStep_val ..)))).trans ?_
  grw [min_le_left]; linarith [a V, a' V]

structure IsTheta (D : PrimeDivisors L' (Spot K)) (N : ℕ) (A : Ideles.Class K → L'.Sub Unit) : Prop where
  ne_zero : N ≠ 0
  level : ∀ u ∈ U K N, ∀ z, A (z * u) = A z
  uniform : ∀ ε > 0, ∀ᶠ u in 𝓝 1, ∀ z, dist (A (z * u)) (A z) ≤ ε
  bdl (z) : Bdl (A z)
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Real.exp (pos z)
  congruent : ∃ C, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j : ℕ,
    distAt ((h * Real.exp (pos z) * Real.log (pnorm p)) • D.div (some p)) (A (z * primeClass p ^ j)) (A z) ≤ C * h

include B in
theorem exists_theta [PrimeFacts K] [MarksSeparate 𝓜] {u : Ideles.Class K} (u0 : pos u = 0) (ne : u ≠ 1) : ∃ O ∈ 𝓝 u, ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L' (Spot K)),
      (∀ n p, Λ.term n (D.div p) = c n • 𝓜.div p) → ∃ N A, IsTheta D N A ∧ ∀ v ∈ O, A v ≠ A 1 := by
  induction u using QuotientGroup.induction_on with | H u
  obtain ⟨T, a, a0, apart⟩ := exists_apart B (u := u) (by simp [inorm_eq_exp, u0]) ne
  obtain ⟨C', cong⟩ := T.congruent B
  choose P big cong using fun g : ℕ => cong (g + 1) g.succ_pos
  obtain ⟨O, o, -, near⟩ := T.exists_near (ε := a / 3) (by positivity)
  refine ⟨{v | v / u ∈ O}, (continuous_div_right' _).tendsto' _ _ (div_self' _) o, ?_⟩
  have F₁ := eventually_fast fun g => ⟨g + 1, g.succ_pos, (eventually_gt_atTop 0).mono (cong g)⟩
  have F₂ := eventually_fast (Q := fun _ m x => ∀ v : Idele K, ↑(v / u) ∈ O → a / 3 ≤ meanDist 0 (T.val m (v * x)) (T.val m x)) fun _ => by
    refine apart.imp fun g => .imp_right fun h => ?_
    filter_upwards [h, (tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const (by positivity : 0 < a / 3)] with m h l d
    have t : Tendsto (u * ·) (fine K) (fine K) := tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_inorm.const_mul (inorm u))
    filter_upwards [h d, t.eventually near] with x h near v o
    have := meanDist_le (V := 0) fun z k => (near (v * x) (by rwa [mul_div_mul_right_eq_div]) z k).1 m
    rw [meanDist_comm] at this
    linarith [meanDist_triangle (V := 0) (T.isStep_val m (u * x)) (T.isStep_val m (v * x)) (T.isStep_val m x)]
  filter_upwards [T.steady, F₁, F₂] with c S F₁ F₂ 𝒰 L' _ Λ D term
  obtain ⟨X, h, d⟩ := T.exists_stages B Λ.pos S
  choose A lim using fun z => Λ.exists_lim (.of_ht_le (Λ.le_atTop (h z)))
  replace h z := (lim z).ht_le (Λ.le_atTop (h z))
  have mean {x x' : Idele K} (V : ℕ → L.Div) {r} (t : Tendsto (fun n => dist (red (V n) (X n x)) (red (V n) (X n x'))) 𝒰 (𝓝 r)) :
      Tendsto (fun n => meanDist (V n) (T.val n ! (x * shift K c n)) (T.val n ! (x' * shift K c n))) 𝒰 (𝓝 r) :=
    t.congr_dist (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => Λ.le_atTop ((d x x' ε e).mono fun n h => by simpa using! h (V n)))
  have mean₀ (x x' : Idele K) := mean (x := x) (x' := x') (r := dist (A x) (A x')) (fun _ => 0) (by simpa using (lim x).tendsto_dist (lim x'))
  have unif (ε) (e : 0 < ε) : ∃ V ∈ 𝓝 1, ↑(U K T.N) ⊆ V ∧ ∀ v ∈ V, ∀ z, dist (A (z * v)) (A z) ≤ ε := by
    obtain ⟨V, n, s, F⟩ := S ε e
    refine ⟨V, n, s, QuotientGroup.forall_mk.2 fun v m => QuotientGroup.forall_mk.2 fun x => le_of_tendsto (mean₀ (x * v) x) ?_⟩
    exact Λ.le_atTop ((F.const x).mono fun n h => h.2 _ (by rwa [mul_div_mul_right_eq_div, mul_div_cancel_left]) 0)
  refine ⟨T.N, A, ⟨T.isTest.ne_zero, fun v m z => eq_of_forall_dist_le fun ε e => ?_, fun ε e => ?_, fun z => (h z).1, ⟨_, fun z => (h z).2⟩,
    C', fun h h0 => ?_⟩, QuotientGroup.forall_mk.2 fun v o => dist_pos.1 ?_⟩
  · obtain ⟨V, -, s, H⟩ := unif ε e; exact H v (s m) z
  · obtain ⟨V, n, -, H⟩ := unif ε e; exact mem_of_superset n H
  · obtain ⟨g, l⟩ := exists_nat_one_div_lt h0
    refine mem_of_superset (big g) fun p m => QuotientGroup.forall_mk.2 fun x j => ?_
    have lp := log_pnorm_pos p
    have x0 := inorm_pos x
    refine le_of_tendsto (mean (x := x * primeIdele p ^ j) (x' := x) (fun n => (h * n ! / inorm (x * shift K c n) * Real.log (pnorm p)) • 𝓜.div (some p))
      (((lim _).tendsto_distAt (lim _) (by rw [map_smul, D.divisorDegree_div]; positivity)).congr fun n => ?_)) (Λ.le_atTop (((F₁ g).const x).mono fun n H => ?_))
    · have := inorm_pos (x * shift K c n)
      rw [← distAt_eq (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity)), map_smul, term, smul_smul]
      congr 2
      rw [map_mul, inorm_shift (Λ.pos n), inorm_eq_exp, Real.exp_neg]; field
    · rw [mul_right_comm x]; exact H p m j h (by simpa using l.le)
  · exact (by positivity : 0 < a / 3).trans_le (ge_of_tendsto (mean₀ v 1) (Λ.le_atTop (((F₂ 0).const 1).mono fun n H => by simpa using H v o)))

end GaussianFoundations.Theta
end
end

-- Theta/FaithfulCodes.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology
open Ideles hiding Class
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {Z : Flow} {P : Type} {N : ℕ}

abbrev primes [PrimeFacts K] (q : Onto K Z) (e : P ≃ DegOne K) : Primes Z where
  P := P
  cls p := q.map (primeClass (e p).1)
  pos_pos p := by simpa using log_pnorm_pos _
  tendsto_pos := by simpa using! tendsto_log_pnorm.comp (Subtype.val_injective.comp e.injective).tendsto_cofinite
  equidistributed f c s := (PrimeFacts.tendsto_flow q f c s).congr fun z => (e.tsum_eq _).symm.trans <| tsum_congr fun p => by
    simp [Flow.exp, Real.exp_log (Nat.cast_pos.2 (e p).2.pos)]

theorem independent_primes [PrimeFacts K] (q : Onto K Z) (e : P ≃ DegOne K) (h : ∀ c, q.map c = 1 → c ∈ U K N) : (primes q e).Independent :=
  fun p p' m n pos k => e.injective <| Subtype.ext <| by_contra fun ne =>
    pos.ne' (mod_cast (q.independent h ne (m := m) (n := n) (mod_cast k)).1)

theorem exists_primeDivisors {L' : Lin} [World L'] {𝒰 c} (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L P) :
    ∃ D' : PrimeDivisors L' P, ∀ n p, Λ.term n (D'.div p) = c n • D.div p := by
  choose V t p d using fun p => Λ.exists_div_of_tendsto (C := 1) (fun n => Reduction.prime_nonneg D p (Λ.pos n).le)
    (by simp [D.divisorDegree_div, (Λ.pos _).ne'])
  exact ⟨⟨V, p, d, fun ne => Λ.div_ext fun n => by simp [t, Reduction.prime_inf D (Λ.pos n).le (Λ.pos n).le ne]⟩, fun n p => t p n⟩

namespace IsTheta
variable {D : PrimeDivisors L (Spot K)}

protected theorem avg [Reductions L] {ι : Type} [Fintype ι] [Nonempty ι] {N : ι → ℕ} {A : ι → Ideles.Class K → L.Sub Unit}
    (h : ∀ i, IsTheta D (N i) (A i)) : IsTheta D (∏ i, N i) fun z => avg (A · z) where
  ne_zero := prod_ne_zero_iff.2 fun i _ => (h i).ne_zero
  level u m z := congrArg _ (funext fun i => (h i).level u (U_le (dvd_prod_of_mem N (mem_univ i)) m) z)
  uniform ε e := (eventually_all.2 fun i => (h i).uniform ε e).mono fun _ l z => dist_avg.trans_le (expect_le univ_nonempty fun i _ => l i z)
  bdl z := bundle_avg fun i => (h i).bdl z
  ht_le := by
    choose C l using fun i => (h i).ht_le
    exact ⟨𝔼 i, C i, fun z => by grw [ht_avg fun i => (h i).bdl z, expect_mul]; exact expect_le_expect fun i _ => l i z⟩
  congruent := by
    choose C l using fun i => (h i).congruent
    refine ⟨𝔼 i, C i, fun h h0 => (eventually_all.2 (l · h h0)).mono fun p l z j => ?_⟩
    have e := distAt_eq (ι := Unit) (Reduction.posDiv_prime D (some p) (mul_pos (mul_pos h0 (pos z).exp_pos) (log_pnorm_pos p)))
    rw [e, dist_red_avg, expect_mul]; exact expect_le_expect fun i _ => e _ _ ▸ l i z j

variable {A : Ideles.Class K → L.Sub Unit} (h : IsTheta D N A)
include h

theorem continuous : Continuous A := continuous_iff_continuousAt.2 fun z => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
  ((tendsto_div_nhds_one_iff.2 tendsto_id).eventually (h.uniform ε e)).mono fun u l => by simpa using l z

theorem exists_code [PrimeFacts K] (e : P ≃ DegOne K) (ne : ∃ z z', A z ≠ A z') : ∃ (Z : Flow) (q : Onto K Z) (c : Code L (primes q e)),
    Z.Lie ∧ c.Lipschitz ∧ c.Faithful ∧ (∀ p, c.div p = D.div (some (e p).1)) ∧ ∀ z, c.A (q.map z) = A z := by
  let S : Subgroup (Ideles.Class K) :=
    { carrier := {u | pos u = 0 ∧ ∀ z, A (z * u) = A z}
      one_mem' := by simp
      mul_mem' a b := ⟨by simp [a.1, b.1], fun z => by rw [← mul_assoc, b.2, a.2]⟩
      inv_mem' a := ⟨by simp [a.1], fun z => by rw [← a.2, inv_mul_cancel_right]⟩ }
  have := h.continuous
  have closed : IsClosed (S : Set (Ideles.Class K)) := (isClosed_eq continuous_pos continuous_const).and <| by
    rw [Set.ofPred_forall]; exact isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const
  obtain ⟨Z, q, ker⟩ : ∃ (Z : Flow) (q : Onto K Z), ∀ c, q.map c = 1 ↔ c ∈ S := ⟨_, toQuotient S closed fun _ => And.left, by simp⟩
  obtain ⟨A', eq⟩ : ∃ A' : Z → L.Sub Unit, ∀ z, A' (q.map z) = A z := ⟨_, Function.FactorsThrough.extend_apply (fun a b e => by
    simpa using ((ker (a / b)).1 (by simp [e])).2 b) ⊥⟩
  obtain ⟨C, H⟩ := h.congruent
  have lip (h) (p : 0 < h) : ∀ᶠ p in cofinite, ∀ z, ∀ j : ℕ,
      distAt ((h * Z.exp z * Z.pos ((primes q e).cls p)) • D.div (some (e p).1)) (A' (z * (primes q e).cls p ^ j)) (A' z) ≤ C * h :=
    ((Subtype.val_injective.comp e.injective).tendsto_cofinite.eventually (H h p)).mono fun p H => q.surjective.forall.2 fun z j => by
      simpa only [← map_pow, ← map_mul, eq, Flow.exp, q.pos_map, pos_primeClass] using! H z j
  refine ⟨Z, q, ⟨⟨fun p => D.div (some (e p).1), fun _ => D.div_nonneg _, fun _ => D.divisorDegree_div _, fun n => D.div_inf (by simpa [Subtype.val_inj])⟩,
    A', by simp [q.surjective.forall, eq, h.bdl], ?_, by simpa [q.surjective.forall, eq, Flow.exp] using h.ht_le, fun ε p => ?_,
    by simpa only [q.surjective.exists, eq]⟩, q.lie h.ne_zero fun u m => (ker u).2 ⟨pos_of_U m, h.level u m⟩,
    ⟨C, fun h p => (lip h p).mono fun _ H z j _ => H z j⟩,
    q.surjective.forall.2 fun u p f => (ker u).2 ⟨by simpa using p, fun z => by simpa only [← map_mul, eq] using f (q.map z)⟩, fun _ => rfl, eq⟩
  · refine Metric.uniformity_basis_dist_le.tendsto_right_iff.2 fun ε p => ?_
    have o := (q.map.toMonoidHom.isOpenMap_of_sigmaCompact q.surjective q.map.continuous).image_mem_nhds (h.uniform ε p)
    rw [map_one] at o; rw [uniformity_eq_comap_inv_mul_nhds_one]
    refine ⟨_, o, fun ⟨z, z'⟩ ⟨u, l, (e : q.map u = z⁻¹ * z')⟩ => ?_⟩
    obtain rfl := eq_inv_mul_iff_mul_eq.1 e
    obtain ⟨z, rfl⟩ := q.surjective z
    simpa only [Set.mem_ofPred, ← map_mul, eq, dist_comm] using l z
  · obtain ⟨h, h0, l⟩ := exists_pos_mul_lt p C
    exact ⟨h, h0, (lip h h0).mono fun _ H z => by simpa only [pow_one] using (H z 1).trans l.le⟩

end IsTheta

variable (K) in
theorem exists_class [PrimeFacts K] : ∃ u : Ideles.Class K, pos u = 0 ∧ u ≠ 1 := by
  obtain ⟨_, ⟨v, -⟩, -⟩ := (PrimeFacts.exists_prime (K := K) 2 one_lt_two).exists
  obtain ⟨w⟩ : Nonempty (NumberField.InfinitePlace K) := inferInstance
  refine ⟨atFin v (-1), ?_, fun h => ?_⟩
  · have := pos_pow (atFin v (-1) : Ideles.Class K) 2
    rw [← QuotientGroup.mk_pow, ← map_pow] at this; simpa using this
  obtain ⟨a, e⟩ := (QuotientGroup.eq_one_iff _).1 h
  obtain rfl : a = 1 := Units.ext ((algebraMap K w.Completion).injective (by rw [← inf_diag, e, inf_atFin]; exact (map_one _).symm))
  have : algebraMap K (v.adicCompletion K) 1 = algebraMap K _ (-1) := by
    simpa only [map_one, fin_self, map_neg] using! congr((fin v $e).1)
  exact absurd (RingHom.injective _ this) (by norm_num)

variable [∀ (L : Lin) [World L], Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] [PrimeFacts K] [MarksSeparate 𝓜] {C : ℝ}

theorem exists_faithful (B : Bubbles 𝓜 C) (n : N ≠ 0) (e : P ≃ DegOne K) : ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L'), ∃ (Z : Flow) (q : Onto K Z) (A : Code L' (primes q e)),
      Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ (∀ n p, Λ.term n (A.div p) = c n • 𝓜.div (some (e p).1)) ∧ ∀ u, q.map u = 1 → u ∈ U K N := by
  let q := toQuotient (U K N) isCompact_U.isClosed fun _ => pos_of_U
  obtain ⟨V, v, lie⟩ := q.lie n (by simp [q])
  obtain ⟨u₀, zero⟩ := exists_class K
  have v := mem_interior_iff_mem_nhds.2 ((map_continuous q.map).tendsto' 1 1 (map_one _) v)
  choose O o H using fun u (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) =>
    exists_theta B (u := u) (m.elim (· ▸ zero.1) And.left) (m.elim (· ▸ zero.2) fun h e => h.2 (e ▸ v))
  obtain ⟨T, cover⟩ := ((Ideles.isCompact_ker.diff isOpen_interior).insert u₀).elim_nhds_subcover' O o
  filter_upwards [eventually_all.2 fun u : T => H _ u.1.2] with c H 𝒰 L' _ Λ
  obtain ⟨D, term⟩ := exists_primeDivisors Λ 𝓜.toPrimeDivisors
  choose M A h ne using fun u => H u Λ D term
  have apart {u} (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) : Nonempty T ∧ avg (A · u) ≠ avg (A · 1) := by
    obtain ⟨i, t, m⟩ := Set.mem_iUnion₂.1 (cover m)
    refine ⟨⟨i, t⟩, fun e => ne ⟨i, t⟩ u m ?_⟩
    rw [← dist_eq_zero, dist_avg, expect_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg] at e
    exact dist_eq_zero.1 (e _ (mem_univ _))
  obtain ⟨_, ne⟩ := apart (.inl rfl)
  obtain ⟨Z, q', A, lie', lip, faith, div, eq⟩ := (IsTheta.avg h).exists_code e ⟨_, _, ne⟩
  refine ⟨Z, q', A, lie', lip, faith, fun n p => by rw [div, term], fun u k => toQuotient_eq_one.1 <|
    (lie (q'.map.toMonoidHom.ker.map q.map.toMonoidHom) ?_).le ⟨u, k, rfl⟩⟩
  rintro _ ⟨u, (k : q'.map u = 1), rfl⟩
  by_contra n
  exact (apart (u := u) (.inr ⟨(q'.pos_map u).symm.trans (k ▸ Z.pos_one), fun m => n (interior_subset m :)⟩)).2 (by rw [← eq, ← eq, k, map_one])

end GaussianFoundations.Theta
end
end

-- Theta/WeilInequality.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Filter Topology MeasureTheory
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] [PrimeFacts K]

theorem weilBound_of_flows
    (H : ∀ N ≠ 0, ∃ (Z : Flow) (q : Onto K Z), (primes q (.refl _)).WeilInequality ∧ ∀ u, q.map u = 1 → u ∈ U K N) : WeilBound K := by
  intro χ ε e
  obtain ⟨N, n, h⟩ := exists_U_le_ker χ
  obtain ⟨Z, q, weil, ker⟩ := H N n
  obtain ⟨χ', eq⟩ := q.exists_factor χ fun c k => h c (ker c k)
  have := q.isMulCommutative
  obtain ⟨V, v, near⟩ := exists_nhds_split_inv (s := {u | ‖(χ' u : ℂ) - 1‖ < ε ∧ |Z.pos u| < ε})
    (((isOpen_lt (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) continuous_const).and (isOpen_lt (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) continuous_const)).mem_nhds (by simpa))
  obtain ⟨ψ, c, s, p, sub, pos, mass, C, weil⟩ := weil V v
  let G (u σ : Z) := Z.exp σ * ψ σ * ψ (σ * u)
  have cG : Continuous G.uncurry := by unfold G Function.uncurry; (have mathRule0 := @GaussianFoundations.Flow.continuous_exp; fun_prop)
  have small {u σ} (h : G u σ ≠ 0) : σ ∈ tsupport ψ ∧ ‖(χ' u : ℂ) - 1‖ < ε ∧ |Z.pos u| < ε := by
    have a := subset_tsupport ψ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    exact ⟨a, by simpa [mul_comm' σ] using near _ (sub (subset_tsupport ψ (right_ne_zero_of_mul h))) _ (sub a)⟩
  have cF : Continuous fun u => ∫ σ, G u σ := continuousOn_univ.1 <|
    continuousOn_integral_of_compact_support s cG.continuousOn fun _ _ _ n => by_contra fun h => n (small h).1
  have total : ∫ u, Real.exp (Ideles.pos u) * ∫ σ, G (q.map u) σ = (∫ σ, ψ σ) ^ 2 := calc
    _ = ∫ u, Z.exp u * ∫ σ, G u σ := by
      have := integral_map (μ := volume) (map_continuous q.map).aemeasurable (Z.continuous_exp.mul cF).aestronglyMeasurable
      simpa [(Facts.measurePreserving q).map_eq, Flow.exp] using this.symm
    _ = ∫ σ, ∫ u, Z.exp u * G u σ := by
      simp only [← integral_const_mul]
      refine integral_integral_swap_of_hasCompactSupport (Z.continuous_exp.fst'.mul cG)
        (.intro ((Z.isCompact_preimage_pos (isCompact_Icc (a := -ε) (b := ε))).prod s) fun x n => by_contra fun h => n ?_)
      have := small (right_ne_zero_of_mul h)
      exact ⟨abs_le.1 this.2.2.le, this.1⟩
    _ = ∫ σ, ψ σ * ∫ u, Z.exp u * ψ u := by
      congr with σ
      rw [← integral_mul_left_eq_self (fun u => Z.exp u * ψ u) σ, ← integral_const_mul]
      congr with u; simp [G]; ring
    _ = _ := by rw [integral_mul_const, mass, sq]
  have supp u (h : ∫ σ, G (q.map u) σ ≠ 0) : ‖(χ u : ℂ) - 1‖ < ε ∧ |Ideles.pos u| < ε := by
    obtain ⟨σ, h⟩ := exists_ne_zero_of_integral_ne_zero h
    simpa [eq] using (small h).2
  obtain ⟨y, weil⟩ := (atTop_basis.comap _).eventually_iff.1 weil
  refine ⟨fun u => ∫ σ, G (q.map u) σ, cF.comp (map_continuous q.map),
    .intro (Facts.isCompact_preimage_pos (isCompact_Icc (a := -ε) (b := ε))) fun u n => by_contra fun h => n (abs_le.1 (supp u h).2.le),
    fun u => integral_nonneg fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (p _)) (p _),
    fun h => (pow_pos pos 2).ne (by simp [← total, show ∀ u, ∫ σ, G (q.map u) σ = 0 from congrFun h]), supp, C, y, fun z l => ?_⟩
  rw [total, mul_comm (Real.exp _), Real.exp_half, ← q.pos_map]
  simpa only [map_mul, map_inv, ← pos_primeClass, ← q.pos_map] using! weil.2 (x := q.map z) (by simpa)

end GaussianFoundations.Theta
end
end

-- Theta/Rational.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open NumberField mixedEmbedding Rat.HeightOneSpectrum
open Ideles hiding Class
open scoped Classical

theorem pnorm_rat (v : Place ℚ) : pnorm v = primesEquiv v := by
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Ideal.quotientEquiv _ _ (Rat.IsIntegralClosure.intEquiv _) (span_natGenerator v)).trans
    (Int.quotientSpanNatEquivZMod _)).toEquiv).trans (Nat.card_zmod _)

def ratPrimes : Nat.Primes ≃ DegOne ℚ :=
  primesEquiv.symm.trans (Equiv.subtypeUnivEquiv fun v => pnorm_rat v ▸ (primesEquiv v).2).symm

@[simp] theorem pnorm_ratPrimes (p) : pnorm (ratPrimes p).1 = p := by rw [pnorm_rat]; simp [ratPrimes]

variable {Z : Flow} (q : Onto ℚ Z)

theorem pos_ratPrimes [PrimeFacts ℚ] (p : Nat.Primes) : Z.pos ((primes q ratPrimes).cls p) = Real.log p := by simp

include q in
theorem finite_ker (lie : Z.Lie) : Finite Z.ker := by
  obtain ⟨N, n, level⟩ := q.exists_level lie
  suffices DiscreteTopology Z.ker from finite_of_compact_of_discrete
  have d : Continuous fun c => dist (toFlow ℚ 1) (toFlow ℚ c) := by fun_prop
  have o := q.map.toMonoidHom.isOpenMap_of_sigmaCompact q.surjective q.map.continuous _
    (isOpen_lt ((d.const_mul 3).const_mul (N : ℝ)) (continuous_const (y := 1)))
  refine discreteTopology_of_isOpen_singleton_one ⟨_, o, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, ?_⟩⟩
  rintro ⟨_, zero⟩ ⟨c, l, rfl⟩
  rw [Set.mem_ofPred] at l
  replace zero : pos c = 0 := (q.pos_map c).symm.trans zero
  obtain ⟨y, u, m, e, near, -⟩ := exists_archIdele n l.le
  suffices y = 1 from Subtype.ext (level c ⟨u, m, by simp [e, this]⟩)
  have one : inorm (archIdele y * u) = 1 := by rw [inorm_eq_exp, ← mul_one (QuotientGroup.mk _), ← e, zero]; simp
  have real (w : InfinitePlace ℚ) : w.IsReal := IsTotallyReal.isReal w
  refine Units.ext (Prod.ext (funext fun w => ?_) (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (real w)).elim))
  rw [map_mul, inorm_of_level m, inorm_eq, mixedEmbedding.norm_apply, Fintype.prod_subsingleton _ w.1, normAtPlace_apply_of_isReal w.2] at one
  have h : |y.1.1 w - 1| ≤ _ := ((norm_le_pi_norm _ w).trans (norm_fst_le _)).trans near
  grw [← Nat.one_le_cast.2 n.pos] at l
  exact ((abs_eq zero_le_one).1 (by simpa using one)).resolve_right fun e : y.1.1 w = -1 => by linarith [(abs_le.1 h).1]

end GaussianFoundations.Theta
end
end

-- Theta/Main.lean
section
noncomputable section
namespace GaussianFoundations.Theta
open Filter
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {C : ℝ} {P : Type} {N : ℕ} [HasLimits]

theorem exists_code (𝓜 : LargeMatrices K L) (H : Marks.HasCharges L C) (n : N ≠ 0) (e : P ≃ DegOne K) :
    ∃ (c : ℕ → ℝ) (L' : Lin) (_ : World L') (Λ : ModelUltralimit (.of atTop) (fun _ => L) c L') (Z : Flow) (q : Onto K Z) (A : Code L' (primes q e)),
      Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ (∀ n p, Λ.term n (A.div p) = c n • 𝓜.div (some (e p).1)) ∧ ∀ u, q.map u = 1 → u ∈ U K N := by
  obtain ⟨_, B⟩ := exists_bubbles 𝓜
  have := Marks.marksSeparate 𝓜 B H
  obtain ⟨c, h, p⟩ := ((exists_faithful B n e).and (eventually_ge_atTop 1)).exists
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ (fun _ => L) c (Ultrafilter.of_le atTop) fun n => one_pos.trans_le (p n)
  exact ⟨c, L', _, Λ, h Λ⟩

theorem exists_code_rat (𝓜 : LargeMatrices ℚ L) (H : Marks.HasCharges L C) :
    ∃ (c : ℕ → ℝ) (L' : Lin) (_ : World L') (_ : ModelUltralimit (.of atTop) (fun _ => L) c L') (Z : Flow) (q : Onto ℚ Z)
      (A : Code L' (primes q ratPrimes)), Finite Z.ker ∧ A.Lipschitz ∧ A.Faithful :=
  have ⟨c, L', _, Λ, Z, q, A, lie, lip, f, _⟩ := exists_code 𝓜 H one_ne_zero ratPrimes
  ⟨c, L', _, Λ, Z, q, A, finite_ker q lie, lip, f⟩

variable (K) [ChargedBitModelsExist]

theorem exists_code_of_level (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (Z : Flow) (q : Onto K Z) (A : Code L (primes q (.refl _))),
    Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ ∀ u, q.map u = 1 → u ∈ U K N := by
  obtain ⟨L, _, 𝓜, C, H⟩ := ChargedBitModelsExist.out K
  obtain ⟨c, L', _, Λ, Z, q, A, lie, lip, f, -, ker⟩ := exists_code 𝓜 H n (.refl _)
  exact ⟨L', _, Z, q, A, lie, lip, f, ker⟩

variable {K} in
theorem enough_codes (χ : Ideles.Class K →ₜ* Circle) : ∃ (L : Lin) (_ : World L) (Z : Flow) (q : Onto K Z) (A : Code L (primes q (.refl _))),
    IsMulCommutative Z ∧ Z.Lie ∧ A.Lipschitz ∧ A.Faithful ∧ (primes q (.refl _)).Independent ∧ ∃ ψ : Z →ₜ* Circle, ∀ u, ψ (q.map u) = χ u := by
  obtain ⟨N, n, h⟩ := exists_U_le_ker χ
  obtain ⟨L, _, Z, q, A, lie, lip, f, ker⟩ := exists_code_of_level K n
  exact ⟨L, _, Z, q, A, q.isMulCommutative, lie, lip, f, independent_primes q _ ker, q.exists_factor χ fun u k => h u (ker u k)⟩

theorem weilBound [CodesGiveWeil] : WeilBound K := weilBound_of_flows fun N n => by
  obtain ⟨L, _, Z, q, A, lie, lip, f, ker⟩ := exists_code_of_level K n
  have := q.isMulCommutative
  exact ⟨Z, q, CodesGiveWeil.out A lie (independent_primes q _ ker) lip f, ker⟩

end GaussianFoundations.Theta
end
end

-- CategoriesAndStructures/Example.lean
section
namespace GaussianFoundations.Bridge
open Theta Ideles

theorem enough_codes [ChargedBitModelsExist] {K : Type} [Field K] [NumberField K] (χ : Ideles.Class K →ₜ* Circle) :
    ∃ (Z : Flow) (q : Onto K Z), IsMulCommutative Z ∧ Z.Lie ∧ Statement.HasCode (primes q (.refl _)) ∧ (primes q (.refl _)).Independent ∧
      ∃ ψ : Z →ₜ* Circle, ∀ u, ψ (q.map u) = χ u :=
  let ⟨L, _, Z, q, c, comm, lie, l, f, h⟩ := Theta.enough_codes χ; ⟨Z, q, comm, lie, hasCode_iff.2 ⟨L, _, c, l, f⟩, h⟩

end GaussianFoundations.Bridge
end

-- Assembly/RiemannHypothesis.lean
section
namespace GaussianFoundations

instance : FirstChargedBitModelsExist := Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim

instance : CurvesHaveGraphs := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem Join.weilBound (K : Type) [Field K] [NumberField K] : WeilBound K := Theta.weilBound K

end GaussianFoundations
end

-- Categories/Frames/StrictSubspaces.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Lin.Sub
variable {D : Type} [SmallCategory D] [Abelian D] {A E W W' : D} {α κ ν : Type} [Finite α] [Finite κ] [Finite ν]

def spread (n : α → (E ⟶ W)) (X : SumSubobject E κ) : SumSubobject W (α × κ) := ⟨X.group.map (.mk' (fun x p => el (n p.1) (x p.2)) fun _ _ => by ext; simp), by
  obtain ⟨_, A, f, rfl⟩ := X
  exact ⟨A, fun p => f p.2 ≫ n p.1, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

def Cuts (n : α → (E ⟶ W)) (Y : SumSubobject W (α × κ)) (X : SumSubobject E κ) : Prop := ∀ x, x ∈ X ↔ (fun p => el (n p.1) (x p.2)) ∈ Y

section
variable {n : α → (E ⟶ W)} {X X' : SumSubobject E κ} {Y : SumSubobject W (α × κ)}

theorem mem_spread {y} : y ∈ spread n X ↔ ∃ x ∈ X, (fun p => el (n p.1) (x p.2)) = y := .rfl
theorem spread_im (f : κ → (A ⟶ E)) : spread n (im f) = im fun p => f p.2 ≫ n p.1 := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_spread, mem_im, ev]
theorem spread_push (u : A ⟶ E) (X : SumSubobject A κ) : spread n (push u X) = spread (fun i => u ≫ n i) X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_spread, mem_push]
theorem spread_map (f : Mat κ ν) : spread n (X.map f) = (spread n X).map (f.right α) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_spread, Mat.app_natural]

theorem spread_top : spread n ⊤ = (im n).left κ := by
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_spread, mem_im, Classical.skolem, funext_iff, forall_comm (α := κ)]

theorem Cuts.spread (h : Cuts n Y X) : spread n X = Y ⊓ (im n).left κ := by rw [← spread_top]; apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_spread, Lin.Sub.mem_inf, h _]; aesop

variable (i : Injective (ev n))
include i

theorem spread_inj {x y : κ → FreydMitchellElements E} : (fun p : α × κ => el (n p.1) (x p.2)) = (fun p => el (n p.1) (y p.2)) ↔ x = y :=
  ⟨fun e => funext fun k => i (funext fun a => congrFun e (a, k)), (· ▸ rfl)⟩

theorem cuts_of_spread (e : spread n X = Y ⊓ spread n ⊤) : Cuts n Y X := fun x => by
  simpa [mem_spread, spread_inj i] using SetLike.ext_iff.1 e fun p => el (n p.1) (x p.2)

theorem spread_inf : spread n (X ⊓ X') = spread n X ⊓ spread n X' := by
  apply GaussianFoundations.Lin.Sub.ext; intro; exact ⟨fun ⟨x, h, e⟩ => ⟨⟨x, h.1, e⟩, x, h.2, e⟩, fun ⟨⟨x, h, e⟩, y, k, e'⟩ => ⟨x, ⟨h, (spread_inj i).1 (e'.trans e.symm) ▸ k⟩, e⟩⟩

theorem size_spread (χ : D → ℝ) [Bridge.Adds χ] : size χ (spread n X) = size χ X := by
  obtain ⟨A, f, j, rfl⟩ := exists_im X
  rw [spread_im, size_im χ j, size_im χ fun _ _ e => j ((spread_inj i).1 (by simpa [ev] using e))]

end

variable [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]

theorem tensor_top (b : IsBundle A) (b' : IsBundle W') (f : κ → (A ⟶ W)) : Bridge.tensor (im f) (⊤ : SumSubobject W' ν) = (im fun i => f i ▷ W').left ν := by
  have e : up A (⊤ : SumSubobject W' ν) = ⊤ := by
    refine eq_of_size le_top (le_of_eq ?_) (le_of_eq ?_) <;>
      simp [up, times, subobjectRank_tensor b b', degree_tensor₂ b b', Rules.rank_tensor _ b, Rules.degree_tensor _ b] <;> ring
  obtain ⟨B, g, -, t⟩ := exists_im (⊤ : SumSubobject W' ν)
  rw [← spread_top, ← e, ← t, up_im, spread_im, im_tensor]; simp only [tensorHom_def']

theorem tensor_comm (X : SumSubobject W κ) (Y : SumSubobject W' ν) : Bridge.tensor X Y = (push (β_ W' W).hom (Bridge.tensor Y X)).reindex (.prodComm ..) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  rw [im_tensor, im_tensor, push_im, reindex_im]; exact (im_eq_im (β_ B A).hom (by simp)).symm

theorem tensor_eq_inf (b : IsBundle W) (b' : IsBundle W') (X : SumSubobject W κ) {Y : SumSubobject W' ν} (s : Sat Y ⊤) : Bridge.tensor X Y = Bridge.tensor X ⊤ ⊓ Bridge.tensor ⊤ Y := by
  have l : Bridge.tensor X Y ≤ Bridge.tensor X ⊤ ⊓ Bridge.tensor ⊤ Y := le_inf (tensor_mono le_rfl le_top) (tensor_mono le_top le_rfl)
  refine l.antisymm ((Sat.tensor' b b' ⟨le_refl X, fun _ l k _ => l.antisymm k ▸ le_rfl⟩ s).le_of_null inf_le_left ?_)
  obtain ⟨Z, k, r, t⟩ := exists_sat (le_top : X ≤ ⊤)
  have e := (size_tensor b b' t s.le).1
  have m := size_modular rank (Bridge.tensor Z ⊤) (Bridge.tensor ⊤ Y)
  have := subobjectRank_mono (inf_le_inf_right (Bridge.tensor ⊤ Y) (tensor_mono k (le_refl ⊤)))
  simp only [sup_eq_right.2 l, subobjectRank_tensor b b', r] at e m ⊢; linarith

variable {S : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] (ι : S ⥤ D) [ι.Monoidal] [Sorts.Sorted ι] {U U' V V' : S}

theorem sim_fibre (m : κ → (U ⟶ V)) (p : ν → (U ⟶ V')) (g : ν → (U' ⟶ V')) (F : _ → _) (e : ∀ a, ev (fun i => ι.map (p i)) a = F (ev (fun i => ι.map (m i)) a)) :
    ∃ (G : S) (m' : κ → (G ⟶ V)), ∀ x, x ∈ sim ι m' ↔ x ∈ sim ι m ∧ F x ∈ sim ι g := by
  obtain ⟨_, ⟨G, u, rfl⟩, h⟩ := Sorts.Sorted.pull (ι := ι) p g
  simp only [e, mem_img, Cat.mem_top, true_and] at h
  refine ⟨G, fun i => u ≫ m i, fun x => ?_⟩
  rw [sim, sim]; simp only [mem_im, ι.map_comp, ev_comp]
  exact ⟨by rintro ⟨a, rfl⟩; exact ⟨⟨_, rfl⟩, (h _).1 ⟨a, rfl⟩⟩, by rintro ⟨⟨a, rfl⟩, k⟩; exact ((h a).2 k).imp fun _ => congrArg _⟩

variable [Preadditive S] [HasFiniteBiproducts S] [ι.Additive]

def strict (V : S) : Class (lin (ι.obj V)) :=
  let Mem {κ : Type} [Finite κ] (X : SumSubobject (ι.obj V) κ) := ∃ (U : S) (m : κ → (U ⟶ V)), sim ι m = X
  have top {κ : Type} [Finite κ] : Mem (⊤ : SumSubobject _ κ) := ⟨_, _, top_unique fun x _ => (ev_map_sum ι V).2 x⟩
  have fibre {κ ν : Type} [Finite κ] [Finite ν] (f : Mat κ ν) {X Y} : Mem X → Mem Y → Mem (X ⊓ comap f Y) := by
    rintro ⟨_, m, rfl⟩ ⟨_, g, rfl⟩
    obtain ⟨G, m', h⟩ := sim_fibre ι m (f.app m) g f.app (by simp [map_app])
    exact ⟨G, m', SetLike.ext h⟩
  { Mem, top
    inf h k := by simpa using fibre 1 h k
    comap {_ _ _ _ f _} h := by simpa using fibre f top h
    map := fun {_ _ _ _ f _} ⟨U, m, e⟩ => ⟨U, f.app m, by simp [← e, sim, map_im, map_app]⟩ }

variable {ι} {X : SumSubobject (ι.obj V) κ}

theorem spread_sim (n : α → (V ⟶ V')) (m : κ → (U ⟶ V)) : spread (fun i => ι.map (n i)) (sim ι m) = sim ι fun p => m p.2 ≫ n p.1 := by
  simp [sim, spread_im]

theorem strict_sim (m : κ → (U ⟶ V)) : strict ι V (sim ι m) := ⟨U, m, rfl⟩
theorem strict_sat : strict ι V X → Sat X ⊤ := fun ⟨U, _, e⟩ => sat_top_of_dgr_eq_zero (Sorts.Sorted.const V) (e ▸ dgr_im_eq_zero (Sorts.Sorted.const U) (Sorts.Sorted.const V) _)
theorem strict_push (f : V ⟶ V') : strict ι V X → strict ι V' (push (ι.map f) X) := fun ⟨U, m, e⟩ => ⟨U, fun i => m i ≫ f, by simp [← e, sim]⟩

theorem strict_of_push (f : V ⟶ V') [Mono (ι.map f)] : strict ι V' (push (ι.map f) X) → strict ι V X := fun ⟨_, g, e⟩ => by
  obtain ⟨_, m, t⟩ := (strict ι V).top (ι := κ)
  obtain ⟨G, m', h⟩ := sim_fibre ι m (fun i => m i ≫ f) g (fun x i => el (ι.map f) (x i)) (by simp [ev])
  refine ⟨G, m', SetLike.ext fun x => ?_⟩
  rw [h, t, e]; exact ⟨fun ⟨_, y, k, e⟩ => (funext fun i => el_injective₂ _ (congrFun e i) : y = x) ▸ k, fun k => ⟨trivial, x, k, rfl⟩⟩

theorem exists_cut (n : α → (V ⟶ V')) {Y : SumSubobject _ (α × κ)} : strict ι V' Y → ∃ X, strict ι V X ∧ Cuts (fun i => ι.map (n i)) Y X := fun ⟨_, g, e⟩ => by
  obtain ⟨_, m, t⟩ := (strict ι V).top (ι := κ)
  obtain ⟨G, m', h⟩ := sim_fibre ι m (fun p => m p.2 ≫ n p.1) g (fun x p => el (ι.map (n p.1)) (x p.2)) (by simp [ev])
  exact ⟨_, strict_sim m', fun x => by simp [h, t, e]⟩

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/StrictFactors.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Statement Bridge Lin.Sub Sorts
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Braided] [Sorted ι] {A B Q T U V V' : S} {L : Lin} [World L]
  {κ ν : Type} [Finite κ] [Finite ν]

scoped instance instIsIsoMapWhiskerRight (u : U ⟶ V) [IsIso (ι.map u)] : IsIso (ι.map (u ▷ Q)) := by rw [Functor.Monoidal.map_whiskerRight]; infer_instance
scoped instance instIsIsoMapWhiskerLeft (u : U ⟶ V) [IsIso (ι.map u)] : IsIso (ι.map (Q ◁ u)) := by rw [Functor.Monoidal.map_whiskerLeft]; infer_instance
scoped instance instIsIsoMapComp (u : U ⟶ V) (v : V ⟶ A) [IsIso (ι.map u)] [IsIso (ι.map v)] : IsIso (ι.map (u ≫ v)) := by rw [ι.map_comp]; infer_instance

variable (ι) in
structure Pad (V A : S) where
  {P : S}
  spec : Spectator (ι.obj P)
  u : P ⊗ V ⟶ A
  [iso : IsIso (ι.map u)]

namespace Pad
instance fgx739_1 : FoundationFieldType (@iso) := @iso
variable (p : Pad ι V A) (q : Pad ι A B) (s : Spectator (ι.obj Q)) (X : SumSubobject (ι.obj V) κ)

def hom : Hom (lin (ι.obj V)) (lin (ι.obj A)) := (pushHom (μ ι _ V ≫ ι.map p.u)).comp (upHom p.spec (bundle V))

instance : CoeFun (Pad ι V A) fun _ => ∀ {κ : Type} [Finite κ], SumSubobject (ι.obj V) κ → SumSubobject (ι.obj A) κ := ⟨fun p => @Lax.toFun _ _ p.hom.toLax⟩

abbrev left : Pad ι V (Q ⊗ V) := .mk s (𝟙 _)
abbrev right : Pad ι V (V ⊗ Q) := .mk s (β_ Q V).hom
abbrev of (e : V ⟶ A) [IsIso (ι.map e)] : Pad ι V A :=
  .mk ⟨Sorted.const _, (adds_iso rank (ε ι)).symm.trans Spectator.unit.rank⟩ ((λ_ V).hom ≫ e)
abbrev trans : Pad ι V B := .mk (spec_tensor q.spec p.spec) ((α_ _ _ _).hom ≫ q.P ◁ p.u ≫ q.u)
abbrev beside (T : S) : Pad ι (V ⊗ T) (A ⊗ T) := .mk p.spec ((α_ _ _ _).inv ≫ p.u ▷ T)

theorem apply_eq : p X = push (μ ι _ V ≫ ι.map p.u) (up _ X) := rfl

theorem apply_sim (m : κ → (U ⟶ V)) : p (sim ι m) = sim ι fun i => p.P ◁ m i ≫ p.u := by
  simp only [apply_eq, sim, up_im, push_im]; exact im_eq_im (μ ι _ U) (by simp)

theorem congr {p p' : Pad ι V A} (v : p.P ⟶ p'.P) [IsIso (ι.map v)] (e : p.u = v ▷ V ≫ p'.u) : p X = p' X := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [apply_eq, up_im, push_im]; exact im_eq_im (ι.map v ▷ E) (by simp [e, ← whisker_exchange_assoc])

theorem trans_apply : p.trans q X = q (p X) := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [apply_eq, up_im, push_im]; refine (im_eq_im ((α_ _ _ E).inv ≫ μ ι _ _ ▷ E) fun i => ?_).symm
  simp [← whisker_exchange_assoc]

theorem of_apply (e : V ⟶ A) [IsIso (ι.map e)] : of (ι := ι) e X = push (ι.map e) X := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [apply_eq, up_im, push_im]; refine (im_eq_im ((λ_ E).inv ≫ ε ι ▷ E) fun i => ?_).symm
  simp [← whisker_exchange_assoc]

theorem beside_of (e : V ⟶ A) [IsIso (ι.map e)] (X : SumSubobject (ι.obj (V ⊗ T)) κ) : (of (ι := ι) e).beside T X = push (ι.map (e ▷ T)) X := by
  rw [← of_apply]; exact congr X (𝟙 _) (by simp)

theorem beside_trans (X : SumSubobject (ι.obj (V ⊗ T)) κ) : (p.trans q).beside T X = q.beside T (p.beside T X) := by
  rw [← trans_apply (p.beside T)]; exact congr X (𝟙 _) (by dsimp; monoidal)

theorem beside_right : p.beside Q (right s X) = right s (p X) := by
  rw [← trans_apply, ← trans_apply]; exact congr X (β_ _ _).hom (by simp [← comp_whiskerRight_assoc])

theorem beside_left (v : Spectator (ι.obj V)) (a : Spectator (ι.obj A)) (X : SumSubobject (ι.obj T) κ) : p.beside T (left v X) = left a X := by
  rw [← trans_apply]; exact congr X p.u (by simp)

theorem braid_left : push (ι.map (β_ Q V).hom) (left s X) = right s X := by simp [apply_eq]
theorem braid_right : push (ι.map (β_ V Q).hom) (right s X) = left s X := by simp [apply_eq, ← Functor.map_comp]

include p in
theorem spec_iff : Spectator (ι.obj V) ↔ Spectator (ι.obj A) :=
  have e : rank (ι.obj A) = rank (ι.obj V) := by rw [← adds_iso rank (ι.map p.u), rank_tensor, p.spec.rank, one_mul]
  ⟨fun h => ⟨Sorted.const _, e.trans h.rank⟩, fun h => ⟨Sorted.const _, e.symm.trans h.rank⟩⟩

@[simp] theorem rank_apply_eq_strict : (Bridge.size Statement.Numbers.rank) (p X) = (Bridge.size Statement.Numbers.rank) X := by rw [apply_eq, size_push, subobjectRank_up p.spec (bundle V)]
@[simp] theorem degree_apply_eq_strict : (Bridge.size Statement.Numbers.degree) (p X) = (Bridge.size Statement.Numbers.degree) X := by rw [apply_eq, size_push, degree_up₂ p.spec (bundle V)]

variable {X} in
theorem sat (h : Sat X ⊤) : Sat (p X) ⊤ := p.hom.map_top (ι := κ) ▸ (h.times p.spec.bundle (bundle V) ⊤).push _

variable {X} in
theorem strict [Preadditive S] [HasFiniteBiproducts S] [ι.Additive] : strict ι V X → strict ι A (p X) :=
  fun ⟨_, m, e⟩ => ⟨_, _, e ▸ (p.apply_sim m).symm⟩

def chart (c : Chart L (ι.obj A)) : Chart L (ι.obj V) := ⟨c.toHom.comp p.hom, p.spec_iff.2 c.spec, by simp⟩

@[simp] theorem chart_apply (c : Chart L (ι.obj A)) : p.chart c X = c (p X) := rfl

theorem chart_trans (c : Chart L (ι.obj (B ⊗ T))) : (p.beside T).chart ((q.beside T).chart c) = ((p.trans q).beside T).chart c :=
  chart_ext fun X => congrArg (c ·) (beside_trans p q X).symm

theorem isQuot {X' X : SumSubobject (ι.obj V) κ} {E} (s : Sat X' ⊤) (q : IsQuot X' X E) :
    ∃ E', IsQuot (p X') (p X) E' ∧ Statement.slopes E' = Statement.slopes E :=
  ⟨_, ((isQuot_top _).times p.spec.bundle (bundle V) q).push _, by simp [slopes_const_tensor p.spec.const (bundle_quot s q), p.spec.rank]⟩

theorem keeps {c : Chart L (ι.obj A)} (h : Keeps c) : Keeps (p.chart c) :=
  ⟨fun _ => h.bdl _, fun s => by simpa using h.ht_eq (p.sat s), fun s t q w =>
    let ⟨_, q, e⟩ := p.isQuot s q; (h.h0_eq (p.sat s) (p.sat t) q w).trans (by rw [h₀, e, h₀])⟩

theorem reads [Sheaves L] {C : Constants L} {I : Type} {A' : I → L.Sub Unit} {σ : Sections C A'} {c : Chart L (ι.obj A)} {F : SumSubobject _ κ} {Y} :
    Reads σ (p.chart c) F Y → Reads σ c (p F) fun k => p (Y k) := by
  rintro ⟨_, ⟨f, s⟩, r⟩; rw [Hom.map_map]; exact ⟨_, .mk f (p.sat s), r⟩

end Pad

theorem ten_sim_sim (m : κ → (U ⟶ V)) (n : ν → (Q ⟶ V')) : subobjectTensor ι (sim ι m) (sim ι n) = sim ι fun p => m p.1 ⊗ₘ n p.2 := by
  simp only [subobjectTensor, sim, im_tensor, push_im]; exact im_eq_im (μ ι U Q) fun _ => μ_natural ..

theorem subobjectTensor_sim (v : Spectator (ι.obj V')) (X : SumSubobject (ι.obj V) κ) (m : ν → (U ⟶ V')) :
    subobjectTensor ι X (sim ι m) = (Pad.right v X).tens (sim ι fun i => V ◁ m i) := by
  obtain ⟨E, f, i, rfl⟩ := exists_im X
  have a : Pad.right v (im f) = im fun i => f i ▷ _ ≫ μ ι V V' := by
    rw [Pad.apply_eq, up_im, push_im]; exact im_eq_im (β_ _ E).hom (by simp)
  have b : (im fun i => (ι.map (m i) ▷ _ ≫ (β_ _ _).hom) ≫ μ ι V V') = sim ι fun i => V ◁ m i := im_eq_im ((β_ _ _).hom ≫ μ ι V U) (by simp)
  rw [subobjectTensor, sim, tensor_eq_inf (bundle V) v.bundle _ (sat_top_of_dgr_eq_zero v.const (dgr_im_eq_zero (Sorted.const U) v.const _)), tensor_comm ⊤,
    tensor_top (bundle_of_inj (bundle V) i) v.bundle, tensor_top (bundle U) (bundle V)]
  simp only [← pushHom_apply, Hom.map_inf, Lax.map_left, Lax.map_reindex]
  simp only [pushHom_apply, push_im, a, b]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/FrameIndependence.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Statement Bridge Sorts
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B Q U V V' : S} {L : Lin} [World L] [Sheaves L] {κ ν : Type} [Finite κ] [Finite ν] {C : Constants L} {I : Type} {A : I → L.Sub Unit}
  (σ : Sections C A) (t : Chart L (ι.obj B))

structure Joint (c : Chart L (ι.obj (V ⊗ B))) (c' : Chart L (ι.obj (V' ⊗ B))) (d : Chart L (ι.obj ((V' ⊗ V) ⊗ B))) : Prop where
  left (s) : ((Pad.left s).beside B).chart d = c
  right (s) : ((Pad.right s).beside B).chart d = c'
  indep {κ ν : Type} [Finite κ] [Finite ν] (X : SumSubobject _ κ) (Y : SumSubobject _ ν) : Indep (c (Pad.right t.spec X)) (c' (Pad.right t.spec Y))

structure Atlas where
  Mem {V : S} (c : Chart L (ι.obj (V ⊗ B))) : Prop
  keeps {V : S} {c} : Mem (V := V) c → Keeps c
  const {κ : Type} [Finite κ] {V : S} {c} {X : SumSubobject _ κ} : Mem (V := V) c → strict ι _ X → C (c X)
  off {κ : Type} [Finite κ] {V : S} {c} (X : SumSubobject _ κ) : Mem (V := V) c → On σ.sitesᶜ (c (Pad.right t.spec X))
  base {κ : Type} [Finite κ] {V : S} {c} (s : Spectator (ι.obj V)) (X : SumSubobject _ κ) : Mem (V := V) c → c (Pad.left s X) = t X
  enough {V : S} : Spectator (ι.obj V) → ∃ (V' : S) (_ : Pad ι V V') (c : _), Mem (V := V') c
  joint {V V' : S} {c c'} : Mem (V := V) c → Mem (V := V') c' → ∃ (e : Chart L (ι.obj (V' ⊗ B))), (∃ d, Mem d ∧ Joint t c e d) ∧ ∃ d, Mem d ∧ Joint t c' e d
  sections {κ : Type} [Finite κ] {V : S} {c} {G : L.Sheaf κ} : Mem (V := V) c → σ.Dom G →
    ∃ Q s d, Mem (V := Q ⊗ V) d ∧ ((Pad.left s).beside B).chart d = c ∧ ∀ k, ∃ Y, strict ι _ Y ∧ d Y = σ.Γ k G

namespace Atlas
variable {σ t} (𝒜 : Atlas σ t)

inductive Frame : Chart L (ι.obj (V ⊗ B)) → Prop
  | mk {V' : S} (p : Pad ι V V') {c} : 𝒜.Mem c → Frame ((p.beside B).chart c)

theorem exists_frame (s : Spectator (ι.obj V)) : ∃ c, 𝒜.Frame (V := V) c := let ⟨_, p, _, m⟩ := 𝒜.enough s; ⟨_, .mk p m⟩

variable {𝒜} {c c' : Chart L (ι.obj (V ⊗ B))} {X : SumSubobject (ι.obj V) κ}

theorem carries_pad (m : 𝒜.Mem c) (p p' : Pad ι U V) (v : Q ⟶ p.P) (v' : Q ⟶ p'.P) [IsIso (ι.map v)] [IsIso (ι.map v')] :
    Carries σ ((p.beside B).chart c) ((p'.beside B).chart c) := by
  have s : Spectator (ι.obj Q) := ⟨Sorted.const _, (adds_iso _ (ι.map v)).trans p.spec.rank⟩
  have e (p : Pad ι U V) (v : Q ⟶ p.P) [IsIso (ι.map v)] : ∃ (u : _) (_ : IsIso (ι.map u)), (p.beside B).chart c = ((Pad.mk s u).beside B).chart c :=
    ⟨v ▷ U ≫ p.u, inferInstance, chart_ext fun X => congrArg (c ·) (Pad.congr X v (by dsimp; monoidal)).symm⟩
  obtain ⟨⟨u, _, e⟩, u', _, e'⟩ := And.intro (e p v) (e p' v')
  have h := (𝒜.keeps m).carries (σ := σ) (inv (ι.map (u ▷ B)) ≫ ι.map (u' ▷ B)) (Φ := Pad.right t.spec (sim ι fun b => bif b then u' else u))
    ((Pad.apply_sim ..).trans (im_eq_im (ι.map ((β_ _ _).hom ≫ u ▷ B)) fun b => by
      cases b <;> simp only [cond, BraidedCategory.braiding_naturality_right, ι.map_comp, Category.assoc, Category.comp_id, IsIso.hom_inv_id_assoc]))
    (𝒜.const m (Pad.strict _ (strict_sim _))) (𝒜.off _ m)
  have k : ((Pad.mk s u').beside B).chart c = ((Pad.mk s u).beside B).chart (c.pull (inv (ι.map (u ▷ B)) ≫ ι.map (u' ▷ B))) :=
    chart_ext fun X => by simp [Pad.apply_eq]
  rw [e, e', k]; exact ⟨h.regular, fun s => h.holds (Pad.sat _ s)⟩

namespace Frame
variable (h : 𝒜.Frame c)
include h

theorem pull (p : Pad ι U V) : 𝒜.Frame ((p.beside B).chart c) := by obtain ⟨q, m⟩ := h; rw [Pad.chart_trans]; exact .mk _ m
theorem keeps : Keeps c := by obtain ⟨p, m⟩ := h; exact Pad.keeps _ (𝒜.keeps m)
theorem const {X : SumSubobject _ κ} (s : strict ι _ X) : C (c X) := by obtain ⟨p, m⟩ := h; rw [Pad.chart_apply]; exact 𝒜.const m (Pad.strict _ s)
theorem off (X : SumSubobject _ κ) : On σ.sitesᶜ (c (Pad.right t.spec X)) := by obtain ⟨p, m⟩ := h; rw [Pad.chart_apply, Pad.beside_right]; exact 𝒜.off _ m

theorem base (s : Spectator (ι.obj V)) (X : SumSubobject _ κ) : c (Pad.left s X) = t X := by
  obtain ⟨p, m⟩ := h; rw [Pad.chart_apply, p.beside_left s (p.spec_iff.1 s), 𝒜.base _ _ m]

theorem carries (h' : 𝒜.Frame c') : Carries σ c c' := by
  have key {U U' c c' d} (m : 𝒜.Mem d) (j : Joint t c c' d) (p : Pad ι V U) (p' : Pad ι V U') :
      Carries σ ((p.beside B).chart c) ((p'.beside B).chart c') ∧ Carries σ ((p'.beside B).chart c') ((p.beside B).chart c) := by
    rw [← j.left ((Pad.right t.spec).chart c').spec, Pad.chart_trans]
    generalize ((Pad.right t.spec).chart c').spec = s
    rw [← j.right ((Pad.right t.spec).chart c).spec, Pad.chart_trans]
    let v := (α_ p'.P V p.P).hom ≫ (β_ _ _).hom ≫ ((β_ _ _).hom ≫ p.u) ▷ _
    exact ⟨carries_pad m _ _ (p'.u ▷ p.P) v, carries_pad m _ _ v (p'.u ▷ p.P)⟩
  obtain ⟨p, m⟩ := h; obtain ⟨p', m'⟩ := h'
  obtain ⟨e, ⟨_, k, j⟩, _, k', j'⟩ := 𝒜.joint m m'
  exact (key k j p p').1.trans (key k' j' p' p').2

theorem extend (v : Spectator (ι.obj V)) (s : Spectator (ι.obj Q)) : ∃ d, 𝒜.Frame (V := V ⊗ Q) d ∧ ∀ {κ : Type} [Finite κ] (X : SumSubobject _ κ),
    d (Pad.right t.spec (Pad.right s X)) = c (Pad.right t.spec X) ∧
      ∀ {ν : Type} [Finite ν] (Y : SumSubobject _ ν), Indep (c (Pad.right t.spec X)) (d (Pad.right t.spec (Pad.left v Y))) := by
  obtain ⟨p, m⟩ := h
  obtain ⟨_, q, _, m'⟩ := 𝒜.enough s
  obtain ⟨e, ⟨d, k, j⟩, -⟩ := 𝒜.joint m m'
  refine ⟨_, ((Frame.mk (q.beside _) k).pull (.of (β_ _ _).hom)).pull (p.beside Q), fun X => ⟨?_, fun Y => ?_⟩⟩
  · simp only [← j.left (q.spec_iff.1 s), Pad.chart_apply, Pad.beside_right, Pad.of_apply, Pad.braid_right, q.beside_left s (q.spec_iff.1 s)]
  · simpa only [← j.right (p.spec_iff.1 v), Pad.chart_apply, Pad.beside_right, Pad.of_apply, Pad.braid_left, p.beside_left v (p.spec_iff.1 v)]
      using j.indep (p X) (q Y)

end Frame

variable (𝒜) in
def Reg (V : S) : Class (lin (ι.obj V)) where
  Mem X := ∀ c, 𝒜.Frame (V := V) c → C.regular A (c (Pad.right t.spec X))
  top := by simp
  inf h k c f := by simpa using Class.inf _ (h c f) (k c f)
  map h c f := by simpa using Class.map _ (h c f)
  comap h c f := by simpa using Class.comap _ (h c f)

theorem Frame.reg (h : 𝒜.Frame c) : 𝒜.Reg V X ↔ C.regular A (c (Pad.right t.spec X)) := ⟨fun r => r c h, fun r _ k => (h.carries k).regular r⟩

theorem reg_strict (s : strict ι V X) : 𝒜.Reg V X := fun _ h => C.regular_const (h.const (Pad.strict _ s))
theorem reg_pad (p : Pad ι V V') (r : 𝒜.Reg V X) : 𝒜.Reg V' (p X) := fun _ h => p.beside_right t.spec X ▸ r _ (h.pull p)

theorem regular_tensor (m : ν → (U ⟶ V')) (v : Spectator (ι.obj V)) (v' : Spectator (ι.obj V')) :
    𝒜.Reg _ (subobjectTensor ι X (sim ι m)) ↔ 𝒜.Reg V X ∨ (Bridge.size Statement.Numbers.rank) (sim ι m) = 0 := by
  obtain ⟨c, h⟩ := 𝒜.exists_frame v
  obtain ⟨d, k, e⟩ := h.extend v v'
  have r : (Bridge.size Statement.Numbers.rank) (sim ι m) = rk (d (Pad.right t.spec (Pad.left v (sim ι m)))) := by simp
  have l : (sim ι fun i => V ◁ m i) = Pad.left v (sim ι m) := by simp [Pad.apply_sim]
  simp only [k.reg, h.reg, subobjectTensor_sim v', l, r, rk_eq_zero, Lin.Sub.tens, Hom.map_inf, Lax.map_left, Lax.map_right, (e X).1]
  refine ⟨fun r => or_iff_not_imp_right.2 fun n => C.ample_regular.of_tens ((e X).2 _) n r, ?_⟩
  rintro (r | z)
  · exact Class.tens _ r (reg_strict (Pad.strict _ (strict_sim m)) d k)
  · convert (C.regular A).bot (ι := κ × ν); apply GaussianFoundations.Lin.Sub.ext; intro x; simp +contextual [z, funext_iff]

theorem reg_closed (v : Spectator (ι.obj V))
    (H : ∀ ε > 0, ∃ (Q : S) (Y : SumSubobject _ (κ × Unit)), Spectator (ι.obj Q) ∧ 𝒜.Reg (V ⊗ Q) Y ∧ (Bridge.size Statement.Numbers.rank) (Y ⊔ subobjectTensor ι X ⊤) - (Bridge.size Statement.Numbers.rank) (Y ⊓ subobjectTensor ι X ⊤) < ε) :
    𝒜.Reg V X := fun c h => by
  suffices r : C.regular A ((c (Pad.right t.spec X)).left Unit) by convert Class.reindex _ (e := .prodPUnit κ) r; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  refine (C.closed_regular _).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨Q, Y, s, r, l⟩ := H ε p
  obtain ⟨d, k, e⟩ := h.extend v s
  have a : subobjectTensor ι X (⊤ : SumSubobject (ι.obj Q) Unit) = (Pad.right s X).left Unit := by
    rw [← im_epi (ι.map (𝟙 Q)), ← sim, subobjectTensor_sim s, sim, im_epi]; apply GaussianFoundations.Lin.Sub.ext; intro; simp
  refine ⟨_, r d k, ?_⟩
  rwa [← (e X).1, ← Lax.map_left, ← Lax.map_left, ← a, dist_comm, dist_eq_rk, ← Pad.chart_apply, ← Pad.chart_apply, ← Hom.map_sup, ← Hom.map_inf,
    Chart.rk_eq, Chart.rk_eq]

variable (𝒜) in
structure Sec (F : SumSubobject (ι.obj V) κ) (Y : ∀ k, SumSubobject (ι.obj (V ⊗ B)) (Fin k × κ)) : Prop where
  spec : Spectator (ι.obj V)
  strict (k) : strict ι _ (Y k)
  reads {c : Chart L (ι.obj (V ⊗ B))} : 𝒜.Frame c → Reads σ c (Pad.right t.spec F) Y

theorem exists_sec (f : Mat κ ν) (v : Spectator (ι.obj V)) (r : 𝒜.Reg V X) (x : Sat X ⊤) :
    ∃ (Q : S) (s : Spectator (ι.obj Q)) (Y : _), 𝒜.Sec (Pad.right s (X.map f)) Y := by
  obtain ⟨_, p, c, m⟩ := 𝒜.enough v
  have g := σ.Dom.map (f := f) (σ.dom_sheaf (r _ (.mk p m)) ((Frame.mk p m).off X))
  obtain ⟨Q, s, d, k, rfl, h⟩ := 𝒜.sections m g
  choose Y y e using h
  let q := p.trans (.left s)
  let u := (β_ V q.P).hom ≫ q.u
  have a : Pad.of (ι := ι) u (Pad.right q.spec X) = Pad.left s (p X) := by
    rw [← p.trans_apply, Pad.of_apply, ι.map_comp, ← push_push, Pad.braid_right, Pad.apply_eq, q.apply_eq]; simp
  refine ⟨_, q.spec, fun k => push (inv (ι.map (u ▷ B))) (Y k), spec_tensor v q.spec, fun k => strict_of_push (u ▷ B) (by simpa using y k),
    fun h => ((Frame.mk (.of u) k).carries h).reads ?_⟩
  simp only [Hom.map_map]
  refine ⟨_, .mk f (Pad.sat _ (Pad.sat _ x)), ?_⟩
  simp only [Pad.chart_apply, Pad.beside_right, a] at g e ⊢
  exact ⟨g, fun k => by rw [← e, Pad.beside_of]; simp⟩

end Atlas
end GaussianFoundations.Cat.Frames
end
end

-- Categories/Frames/DirectSums.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Sorts Lin.Sub
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {B Q U V V' W : S} {L : Lin} [World L] [Sheaves L] {κ ν : Type} [Finite κ] [Finite ν] {C : Constants L} {I : Type} {A : I → L.Sub Unit}
  (σ : Sections C A) (t : Chart L (ι.obj B)) {w w' : ℝ≥0} {j k : ℕ}

structure Widths where
  T : ℝ≥0 ⥤ S
  m (w : ℝ≥0) (i : ℕ) : T.obj w ⟶ B
  map_m {w w' : ℝ≥0} (h : w ⟶ w') (i) : T.map h ≫ m w' i = m w i
  zero {w : ℝ≥0} {i : ℕ} : w ≤ i → m w i = 0
  inj {w : ℝ≥0} {k : ℕ} : w ≤ k → Injective (ev fun i : Fin k => ι.map (m w i))
  chart {w : ℝ≥0} {k : ℕ} : w ≤ k → t (sim ι fun i : Fin k => m w i) = σ.T k w

variable {σ t} (𝒜 : Atlas σ t) (τ : Widths σ t) {c : Chart L (ι.obj (V ⊗ B))} {F F' : SumSubobject (ι.obj V) κ}

namespace Widths

def n (w) (V : S) (i : ℕ) : τ.T.obj w ⊗ V ⟶ V ⊗ B := (β_ _ _).hom ≫ V ◁ τ.m w i

theorem inj_n (l : w ≤ k) : Injective (ev fun i : Fin k => ι.map (τ.n w V i)) := by
  simpa only [n, whisker_map, ι.map_comp] using ev_comp_inj (ι.map (β_ _ _).hom) (inj_whisker (τ.inj l) V)

def view (c : Chart L (ι.obj (V ⊗ B))) (k) (X : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ) := c (spread (fun i : Fin k => ι.map (τ.n w V i)) X)

variable (X X' : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ)

theorem view_map (f : Mat κ ν) : τ.view c k (X.map f) = (τ.view c k X).map (f.right _) := by simp only [view, spread_map, c.map_map]
theorem rk_view (l : w ≤ k) : rk (τ.view c k X) = (Bridge.size Statement.Numbers.rank) X := by rw [view, c.rk_eq, size_spread (τ.inj_n l)]

theorem excess_view_eq_rank_sub (c) (l : w ≤ k) : exc (τ.view c k X) (τ.view c k X') = (Bridge.size Statement.Numbers.rank) X - (Bridge.size Statement.Numbers.rank) (X ⊓ X') := by
  rw [excess_eq_rank_sub_rank_inf₂, τ.rk_view _ l, view, view, ← c.map_inf, ← spread_inf (τ.inj_n l), ← view, τ.rk_view _ l]

theorem view_top (h : 𝒜.Frame c) (l : w ≤ k) : τ.view (w := w) c k ⊤ = (σ.T k w).left κ := by
  rw [view, spread_top, c.map_left, ← τ.chart l, ← h.base ((Pad.right t.spec).chart c).spec, Pad.apply_sim]; congr 2
  exact im_eq_im (ι.map (β_ _ _).hom) (by simp [n, -Functor.map_braiding])

theorem map_n (h : w ⟶ w') (i) : ι.map (τ.T.map h ▷ V) ≫ ι.map (τ.n w' V i) = ι.map (τ.n w V i) := by
  rw [← ι.map_comp]; congr 1; simp [n, ← τ.map_m h]

end Widths

namespace Atlas

def Γ (w : ℝ≥0) (F : SumSubobject (ι.obj V) κ) (X : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ) : Prop :=
  ∃ Y, 𝒜.Sec F Y ∧ ∀ k : ℕ, w ≤ k → Cuts (fun i : Fin k => ι.map (τ.n w V i)) (Y k) X

variable {𝒜}

theorem Sec.exists_cuts {Y} (h : 𝒜.Sec F Y) (w : ℝ≥0) : ∃ X, ∀ k : ℕ, w ≤ k → Cuts (fun i : Fin k => ι.map (τ.n w V i)) (Y k) X := by
  obtain ⟨X, -, e⟩ := exists_cut (fun i : Fin ⌈w⌉₊ => τ.n w V i) (h.strict _)
  refine ⟨X, fun k l x => ?_⟩
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨G, -, -, r⟩ := h.reads f
  have a : c ((Y k).comap ((Mat.widen (Nat.ceil_le.2 l)).left κ)) = c (Y _) := by rw [c.map_comap, r, r, σ.comap_widen]
  rw [e, (c.le_of_sat ((strict_sat (h.strict k)).comap_top _) le_top a.ge).antisymm (c.le_of_sat (strict_sat (h.strict _)) le_top a.le), mem_comap]
  congr! 1; ext p; simp only [Mat.left_app, Mat.widen_app]
  split_ifs with z; exacts [rfl, by simp [Widths.n, τ.zero (Nat.ceil_le.1 (not_lt.1 z)), Functor.Monoidal.map_whiskerLeft]]

theorem Sec.exists_Γ {Y} (h : 𝒜.Sec F Y) (w) : ∃ X, 𝒜.Γ τ w F X := (h.exists_cuts τ w).imp fun _ e => ⟨Y, h, e⟩

namespace Γ
variable {τ} {X X' : SumSubobject (ι.obj (τ.T.obj w ⊗ V)) κ}

theorem constant (w) (m : κ → (U ⟶ V)) (v : Spectator (ι.obj V)) : 𝒜.Γ τ w (sim ι m) (sim ι fun i => _ ◁ m i) := by
  have s := (Pad.right t.spec).strict (strict_sim m)
  refine ⟨_, ⟨v, fun _ => Class.right _ s, fun h => .const (strict_sat s) (h.const s) (h.off _)⟩, fun k l => cuts_of_spread (τ.inj_n l) ?_⟩
  have e := congrArg (reindex (.prodComm ..)) (subobjectTensor_sim t.spec (sim ι m) fun i : Fin k => τ.m w i)
  rw [ten_sim_sim, sim, reindex_im] at e
  rw [spread_top, im_eq_im (ι.map (β_ _ V).hom) (g := fun i : Fin k => ι.map (τ.n w V i)) fun _ => ι.map_comp .., sim, spread_im]
  refine (Eq.trans (im_eq_im (ι.map (β_ _ U).hom) fun p => ?_) e).trans (by apply GaussianFoundations.Lin.Sub.ext; intro; simp [sim])
  simp only [← ι.map_comp]; congr 1; simp [Widths.n, MonoidalCategory.tensorHom_def]

variable (h : 𝒜.Γ τ w F X)
include h

theorem spec : Spectator (ι.obj V) := h.choose_spec.1.spec

protected theorem strict : strict ι _ X := by
  obtain ⟨Y, h, e⟩ := h
  obtain ⟨X', s, e'⟩ := exists_cut (fun i : Fin ⌈w⌉₊ => τ.n w V i) (h.strict _)
  convert s; apply GaussianFoundations.Lin.Sub.ext; intro x; rw [e', e _ (Nat.le_ceil w)]

theorem view (f : 𝒜.Frame c) (l : w ≤ k) : ∃ G, Match c (Pad.right t.spec F) G ∧ σ.Dom G ∧ τ.view c k X = σ.Γw k w G := by
  obtain ⟨Y, h, e⟩ := h
  obtain ⟨G, m, d, r⟩ := h.reads f
  exact ⟨G, m, d, by rw [Widths.view, (e k l).spread, c.map_inf, r, ← spread_top, ← Widths.view, τ.view_top 𝒜 f l]; rfl⟩

theorem mono (h' : 𝒜.Γ τ w F' X') (l : F ≤ F') : X ≤ X' := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨⟨G, m, d, e⟩, G', m', d', e'⟩ := And.intro (h.view f (Nat.le_ceil w)) (h'.view f (Nat.le_ceil w))
  refine (strict_sat h'.strict).le_of_excess ?_
  rw [excess_eq, ← τ.excess_view_eq_rank_sub _ _ c (Nat.le_ceil w), e, e', excess_eq_zero₂.2 (σ.Γw_mono d d' (m.le f.keeps m' (Lax.mono _ l)) le_rfl)]

theorem inf (h' : 𝒜.Γ τ w F' X') : 𝒜.Γ τ w (F ⊓ F') (X ⊓ X') := by
  obtain ⟨⟨Y, h, e⟩, Y', h', e'⟩ := And.intro h h'
  exact ⟨_, ⟨h.spec, fun k => Class.inf _ (h.strict k) (h'.strict k), fun f => by rw [Hom.map_inf]; exact (h.reads f).inf f.keeps (h'.reads f)⟩,
    fun k l x => (e k l x).and (e' k l x)⟩

theorem comap (g : Mat ν κ) : 𝒜.Γ τ w (F.comap g) (X.comap g) := by
  obtain ⟨Y, h, e⟩ := h
  exact ⟨_, ⟨h.spec, fun k => Class.comap _ (h.strict k), fun f => by rw [Hom.map_comap]; exact (h.reads f).comap f.keeps g⟩,
    fun k l x => by simp [e k l _, Mat.app_natural]⟩

theorem tens {F' : SumSubobject _ ν} {X'} (h' : 𝒜.Γ τ w F' X') : 𝒜.Γ τ w (F.tens F') (X.tens X') := by
  have key {α : Type} (s : Finset α) {F : α → SumSubobject (ι.obj V) (κ × ν)} {X} (k : ∀ a, 𝒜.Γ τ w (F a) (X a)) : 𝒜.Γ τ w (s.inf F) (s.inf X) := by
    induction s using Finset.cons_induction with
    | empty => convert h.comap (0 : Mat (κ × ν) κ) <;> apply GaussianFoundations.Lin.Sub.ext <;> intro <;> simp
    | cons a s _ ih => simpa only [Finset.inf_cons] using (k a).inf ih
  exact (key _ fun _ => h.comap _).inf (key _ fun _ => h'.comap _)

theorem pad (p : Pad ι V V') (u : p.P ⊗ τ.T.obj w ⊗ V ⟶ τ.T.obj w ⊗ V') [IsIso (ι.map u)]
    (a : u ≫ (β_ _ _).hom = p.P ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ p.u ▷ _) : 𝒜.Γ τ w (p F) (Pad.mk p.spec u X) := by
  obtain ⟨Y, h, e⟩ := h
  refine ⟨_, ⟨p.spec_iff.1 h.spec, fun k => (p.beside B).strict (h.strict k), fun f => p.beside_right t.spec F ▸ Pad.reads _ (h.reads (f.pull p))⟩,
    fun k l => cuts_of_spread (τ.inj_n l) ?_⟩
  have key {X : SumSubobject _ κ} : strict ι _ X →
      spread (fun i : Fin k => ι.map (τ.n w V' i)) (Pad.mk p.spec u X) = p.beside B (spread (fun i : Fin k => ι.map (τ.n w V i)) X) := by
    rintro ⟨U, m, rfl⟩
    simp only [Pad.apply_sim, spread_sim]; congr 1; ext1 i
    simp only [Widths.n, Category.assoc, post23 a, whiskerLeft_comp, ← whisker_exchange, associator_inv_naturality_right_assoc]
  rw [key (Γ.strict ⟨Y, h, e⟩), ← (Pad.mk p.spec u).hom.map_top, key (Class.top _), (e k l).spread, spread_top, Hom.map_inf]

theorem iso (e : V ≅ V') : 𝒜.Γ τ w (push (ι.map e.hom) F) (push (ι.map (_ ◁ e.hom)) X) := by
  rw [← Pad.of_apply, ← Pad.of_apply]; exact h.pad (.of e.hom) _ (by simp)

theorem product (m : ν → (U ⟶ V')) (s : Spectator (ι.obj V')) :
    𝒜.Γ τ w (subobjectTensor ι F (sim ι m)) (push (ι.map (α_ _ V V').hom) (subobjectTensor ι X (sim ι m))) := by
  rw [subobjectTensor_sim s, subobjectTensor_sim s]
  convert (h.pad (.right s) ((β_ _ _).hom ≫ (α_ _ _ _).hom) ?_).tens (constant w (fun i => V ◁ m i) (spec_tensor h.spec s))
  · simp only [Lin.Sub.tens, ← pushHom_apply, Hom.map_inf, Lax.map_left, Lax.map_right]; congr 2
    · simp only [Pad.apply_eq, pushHom_apply, push_push, ι.map_comp, Category.assoc]
    · simp only [sim, pushHom_apply, push_im]; exact im_eq_im (ι.map (α_ _ _ _).hom) fun _ => by simp only [← ι.map_comp, associator_naturality_right]
  · dsimp; rw [Category.assoc]
    simp [BraidedCategory.yang_baxter_assoc V' (τ.T.obj w) V, ← whiskerLeft_comp_assoc]

omit h in
theorem H_eq {E G} (f : 𝒜.Frame c) (m : Match c (Pad.right t.spec F) G) (q : IsQuot ⊥ F E) (w) : Sheaf.H0 ⊥ G w = h₀ E w ∧ Sheaf.H1 ⊥ G w = h₁ E w := by
  obtain ⟨_, q, e⟩ := (Pad.right t.spec).isQuot (sat_bot (bundle V) ⊤) q
  rw [Lax.map_bot] at q; simp only [m.H0_eq f.keeps q, m.H1_eq f.keeps q, h₀, h₁, e, and_self]

theorem riemann_roch {E} (q : IsQuot ⊥ F E) : (Bridge.size Statement.Numbers.rank) X = h₀ E w := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨k, l⟩ := exists_nat_ge w
  obtain ⟨G, m, d, e⟩ := h.view f l
  rw [← τ.rk_view (c := c) X l, e, σ.rk_Γw d w.coe_nonneg l, (H_eq f m q w).1]

theorem generation {E} (g : Mat κ ν) (i : w' ⟶ w) (q : IsQuot ⊥ F E) :
    ((w : ℝ) - w') * (Bridge.size Statement.Numbers.rank) (F.map g) - ((Bridge.size Statement.Numbers.rank) (X.map g) - (Bridge.size Statement.Numbers.rank) (X.map g ⊓ push (ι.map (τ.T.map i ▷ V)) ⊤)) ∈ Set.Icc 0 (h₁ E w') := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨k, l⟩ := exists_nat_ge w
  obtain ⟨G, m, d, e⟩ := h.view f l
  have r : (Bridge.size Statement.Numbers.rank) (F.map g) = rk ((Sheaf.Core.sat G).map g) := by rw [m.sat_eq f.keeps, ← c.map_map, ← Hom.map_map, c.rk_eq, Pad.rank_apply_eq_strict]
  have a : τ.view c k (push (ι.map (τ.T.map i ▷ V)) ⊤) = (σ.T k w').left ν := by
    simp only [← τ.view_top 𝒜 f (i.le.trans l), Widths.view, spread_push, τ.map_n]
  rw [← τ.excess_view_eq_rank_sub _ _ c l, τ.view_map, e, a, r, ← (H_eq f m q w').2]
  exact ⟨sub_nonneg.2 (σ.generation_le g d w'.2 i.le l), sub_le_comm.1 (σ.generation g d w'.2 i.le l)⟩

theorem exactness {E Y} {g : Mat κ ν} (h' : 𝒜.Γ τ w (F.map g) Y) (q : IsQuot ⊥ (F ⊓ ker g) E) : (Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) (Y ⊓ X.map g) ≤ h₁ E w := by
  obtain ⟨c, f⟩ := 𝒜.exists_frame h.spec
  obtain ⟨k, l⟩ := exists_nat_ge w
  obtain ⟨⟨G, m, d, e⟩, G', m', -, e'⟩ := And.intro (h.view f l) (h'.view f l)
  rw [Hom.map_map] at m'
  rw [← τ.excess_view_eq_rank_sub _ _ c l, τ.view_map, e, e', m'.unique f.keeps (m.map g), ← (H_eq (G := G ⊓ ker g) f (by simpa using m.inf_ker f.keeps g) q w).2]
  exact σ.exc_weightedSections_map_le_H1 g d w.2 l

theorem map (g : Mat κ ν) (i : F ⊓ ker g = ⊥) : 𝒜.Γ τ w (F.map g) (X.map g) := by
  obtain ⟨Y, s, -⟩ := id h
  obtain ⟨X', k⟩ := Sec.exists_Γ (𝒜 := 𝒜) (F := F.map g) τ ⟨s.spec, fun k => Class.map _ (s.strict k), fun f => by
    rw [Hom.map_map]; exact (s.reads f).map f.keeps g (by simpa using congrArg (Pad.right t.spec ·) i)⟩ w
  obtain ⟨E, q⟩ := exists_quot (le_refl (⊥ : SumSubobject (ι.obj V) κ))
  have z : Statement.slopes E = 0 := by simpa [q.size rank] using Rules.slopes_mass (q.bundle_iff.2 (sat_self _))
  convert k
  exact (map_le_iff.2 (h.mono (k.comap g) (map_le_iff.1 le_rfl))).antisymm <|
    (strict_sat (Class.map _ h.strict)).le_of_excess (by simpa [excess_eq, h₁, z] using h.exactness (E := E) k (by rwa [i]))

end Γ

variable (𝒜) in
def onSums {Z : Flow} {A' : Z → Subobject (ι.obj W)} (spec : Spectator (ι.obj W)) (code : ∀ z, 𝒜.Reg W (auxiliaryTransform (A' z))) : OnSums ι A' where
  T := τ.T
  increasing {_ w} h := mono_of_ev (f := fun i : Fin ⌈w⌉₊ => ι.map (τ.m w i)) <| by
    simpa only [← ι.map_comp, τ.map_m] using τ.inj (h.le.trans (Nat.le_ceil w))
  rank_T w := by rw [← size_im rank (τ.inj (Nat.le_ceil w)), ← sim, ← t.rk_eq, τ.chart (Nat.le_ceil w)]; exact σ.rk_T w.2 (Nat.le_ceil w)
  Reg := 𝒜.Reg
  spec := spec
  reg_code := code
  reg_sim m _ := reg_strict (strict_sim m)
  reg_closed := reg_closed
  reg_step _ r' r s' x s q q' ge lt c f :=
    have k := (Pad.right t.spec).keeps f.keeps
    (congrArg (C.regular A ·) (k.step_eq s' x s q q' ge lt)).mp (C.regular_step (k.isSubbundlePair_of_le (q.le.trans q'.le)) (r' c f) (r c f) _)
  regular_tensor := regular_tensor
  reg_iso e _ r := by rw [← Pad.of_apply]; exact reg_pad _ r
  Γ w := 𝒜.Γ τ w
  exists_Γ f v r x := by
    obtain ⟨Q, s, Y, h⟩ := exists_sec f v r x
    refine ⟨Q, s, fun w => (h.exists_Γ τ w).elim fun X k => ?_⟩
    rw [← im_epi (ι.map (𝟙 Q)), ← sim, subobjectTensor_sim s]; exact ⟨_, k.tens (.constant w _ h.spec)⟩
  strict := Γ.strict
  mono := Γ.mono
  inf := Γ.inf
  comap f h := h.comap f
  map f h := h.map f
  product m s h := h.product m s
  iso e h := h.iso e
  constant := Γ.constant
  width {_ _ w w' V X F} i := fun ⟨Y, h, e⟩ => by
    obtain ⟨X', e'⟩ := h.exists_cuts τ w
    refine ⟨X', ⟨Y, h, e'⟩, ?_⟩
    apply GaussianFoundations.Lin.Sub.ext; intro; simp only [mem_push, Lin.Sub.mem_inf, e' _ (i.le.trans (Nat.le_ceil _)) _, e _ (Nat.le_ceil _) _, ← τ.map_n i, elementMap_comp₂]
    exact ⟨fun ⟨x, h, e⟩ => ⟨e ▸ h, x, trivial, e⟩, by rintro ⟨h, x, -, rfl⟩; exact ⟨x, h, rfl⟩⟩
  riemann_roch h := h.riemann_roch
  generation f i h := h.generation f i
  exactness h := h.exactness

end Atlas
end GaussianFoundations.Cat.Frames
end
end

-- Categories/StrictConstants/Regular.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Sorts
end GaussianFoundations.Cat.Sorts
section
open GaussianFoundations GaussianFoundations.Cat GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} {σ : OnSums ι A} {Y : Subobject (ι.obj U)} {f : ι.obj U ⟶ ι.obj U'}

@[simp] theorem GaussianFoundations.Cat.Sorts.preimg_id {E : D} (X : Subobject E) : preimg (𝟙 E) X = X := ext_elems (by simp)

theorem GaussianFoundations.Cat.Sorts.rep_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (Y) : rep (graph ρ f ρ') Y = im (graph ρ f ρ') ⊓ (rep ρ.n Y).comap (.pull .inl) := by
  simpa using rep_preimg ρ.inj (n := graph ρ f ρ') (f := 𝟙 _) .inl (by simp) Y

theorem GaussianFoundations.Cat.Sorts.rep_graph_preimg (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (Y) :
    rep (graph ρ f ρ') (preimg f Y) = im (graph ρ f ρ') ⊓ (rep ρ'.n Y).comap (.pull .inr) := rep_preimg ρ'.inj (n := graph ρ f ρ') .inr (fun _ => rfl) Y

def GaussianFoundations.Cat.Sorts.Realisation.frame (ρ : Realisation ι U V) (e : V ≅ V') : Realisation ι U V' :=
  { ρ with m i := ρ.m i ≫ e.hom, spec := ⟨Sorted.const _, (adds_iso _ (ι.map e.inv)).trans ρ.spec.rank⟩
           injective := by simpa only [ι.map_comp] using inj_comp ρ.injective (ι.map e.hom) }

variable (ι U U') in
theorem GaussianFoundations.Cat.Sorts.exists_common : ∃ Q V, Spectator (ι.obj Q) ∧ Nonempty (Realisation ι (U ⊗ Q) V) ∧ Nonempty (Realisation ι (U' ⊗ Q) V) :=
  have ⟨Q, V, s, ⟨q⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) U
  have ⟨Q', V', s', ⟨q'⟩, ⟨ρ'⟩⟩ := Sorted.enough (ι := ι) U'
  ⟨Q ⊗ Q', V ⊗ V', spec_tensor s s', ⟨(ρ.prod q').pull (α_ _ _ _).symm⟩, ⟨((ρ'.prod q).pull (whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm)).frame (β_ _ _)⟩⟩

theorem GaussianFoundations.Cat.Sorts.sim_id (Q) : sim ι (fun _ : Unit => 𝟙 Q) = ⊤ := im_epi _

theorem GaussianFoundations.Cat.Sorts.rep_tensor_id_cylinder {κ : Type} [Finite κ] (m : κ → (U ⟶ V)) (X Q) :
    rep (fun p : κ × Unit => ι.map (m p.1 ⊗ₘ 𝟙 Q)) (tensorSubobject ι X Q) = subobjectTensor ι (rep (fun i => ι.map (m i)) X) ⊤ := sim_id (ι := ι) Q ▸ rep_tensor_cylinder m (fun _ => 𝟙 Q) X

theorem GaussianFoundations.Cat.Sorts.sat_rep (ρ : Realisation ι (U ⊗ Q) V) (h : IsSubbundle Y) : Sat (rep ρ.n (tensorSubobject ι Y Q)) ⊤ := by
  have q : IsQuot (auxiliaryTransform Y) (auxiliaryTransform ⊤) (cokernel Y.arrow) := by simpa using isQuot_ofSubobject_cokernel Y
  refine (((isQuot_cylinder (bundle Q) (bundle U) q).along ρ.inj).bundle_iff.1 (Rules.bundle_tensor (bundle Q) h)).trans (sat_top_of_dgr_eq_zero ρ.spec.const ?_)
  rw [tensorSubobject_top, ← rep, rep_top, size_im _ ρ.inj, (constant_iff.1 (Sorted.const _)).2.1]

variable (σ V) in
def GaussianFoundations.Cat.Sorts.RegAt (Y : Subobject (ι.obj U)) : Prop := ∃ ρ : Realisation ι U V, σ.Reg V (rep ρ.n Y)

namespace GaussianFoundations.Cat.Sorts.RegAt
end GaussianFoundations.Cat.Sorts.RegAt
section
open GaussianFoundations GaussianFoundations.Cat GaussianFoundations.Cat.Sorts GaussianFoundations.Cat.Sorts.RegAt

theorem GaussianFoundations.Cat.Sorts.RegAt.preimg {Y} (h : RegAt V σ Y) (s : IsStrictMap ι f) (ρ : Realisation ι U V) : σ.Reg V (rep ρ.n (preimg f Y)) := by
  obtain ⟨ρ', h⟩ := h
  obtain ⟨G, g, e, -⟩ := exists_graph ρ ρ' s
  have := Class.map _ (f := .pull .inl) (Class.inf _ (σ.reg_sim g ρ.spec) (Class.comap _ (f := .pull .inr) h))
  rwa [← e, ← rep_graph_preimg, rep_map] at this

theorem GaussianFoundations.Cat.Sorts.RegAt.out (h : RegAt V σ Y) (ρ : Realisation ι U V) : σ.Reg V (rep ρ.n Y) := by simpa using h.preimg (strictMap (𝟙 U)) ρ

theorem GaussianFoundations.Cat.Sorts.RegAt.img (h : RegAt V σ Y) (s : IsStrictMap ι f) (ρ' : Realisation ι U' V) : RegAt V σ (subobjectImage f Y) := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨G, g, e, -⟩ := exists_graph ρ ρ' s
  have := Class.map _ (f := .pull .inr) (Class.inf _ (σ.reg_sim g ρ.spec) (Class.comap _ (f := .pull .inl) h))
  rw [← e, ← rep_graph, rep_map] at this
  exact ⟨ρ', by rw [rep_img]; exact this⟩

theorem GaussianFoundations.Cat.Sorts.RegAt.iso (e : U ≅ U') : RegAt V σ (Cat.subobjectImage (ι.map e.hom) Y) ↔ RegAt V σ Y :=
  ⟨fun h => h.elim fun ρ _ => by simpa [img_img] using h.img (strictMap e.inv) (ρ.pull e), fun h => h.elim fun ρ _ => h.img (strictMap _) (ρ.pull e.symm)⟩

theorem GaussianFoundations.Cat.Sorts.RegAt.assoc : RegAt V σ (tensorSubobject ι (tensorSubobject ι Y Q) Q') ↔ RegAt V σ (tensorSubobject ι Y (Q ⊗ Q')) := by rw [← img_associator_cylinder_cylinder, iso]

theorem GaussianFoundations.Cat.Sorts.RegAt.frame (h : RegAt V σ Y) (e : V ≅ V') : RegAt V' σ Y := h.elim fun ρ h => ⟨ρ.frame e, by
  have := σ.reg_iso e ρ.spec h
  simp only [push_rep, ← ι.map_comp] at this; exact this⟩

theorem GaussianFoundations.Cat.Sorts.RegAt.regAt_cylinder_iff (ρ : Realisation ι U V) (ρ' : Realisation ι Q V') : RegAt (V ⊗ V') σ (tensorSubobject ι Y Q) ↔ RegAt V σ Y ∨ rank (ι.obj Q) = 0 := by
  have := σ.regular_tensor (X := rep ρ.n Y) ρ'.m ρ.spec ρ'.spec
  rw [← rep_tensor_cylinder, sim, size_im _ ρ'.injective] at this
  exact ⟨fun h => (this.1 (h.out (ρ.prod ρ'))).imp_left (⟨ρ, ·⟩), fun h => ⟨ρ.prod ρ', this.2 (h.imp_left (·.out ρ))⟩⟩

theorem GaussianFoundations.Cat.Sorts.RegAt.change (h : RegAt V σ (tensorSubobject ι Y Q)) (s : Spectator (ι.obj Q)) (ρ' : Realisation ι (U ⊗ Q') V') : RegAt V' σ (tensorSubobject ι Y Q') := by
  have ⟨ρ, _⟩ := h
  have := ((regAt_cylinder_iff ρ ρ').2 (.inl h)).frame (β_ _ _)
  rw [assoc, ← iso (whiskerLeftIso U (β_ Q _ ≪≫ whiskerRightIso (β_ U Q') Q ≪≫ α_ _ _ _)), whiskerLeftIso_hom, img_cylinder_of_iso, ← assoc, regAt_cylinder_iff ρ' ρ,
    rank_tensor, s.rank, mul_one] at this
  refine this.elim id fun z => ⟨ρ', ?_⟩
  obtain rfl : Y = ⊥ := bundle U Y ((Rules.rank_nonneg _).antisymm' (by simpa [z] using subobjectRank_mono (le_top (a := auxiliaryTransform Y))))
  simp

end

theorem GaussianFoundations.Cat.Regular.regAt (h : Regular ι A Y) (ρ : Realisation ι (U ⊗ Q) V) : RegAt V σ (Cat.tensorSubobject ι Y Q) := by
  induction h generalizing Q V with
  | code z =>
    refine ((RegAt.regAt_cylinder_iff (.self σ.spec) (.self σ.spec)).2 (.inl ⟨.self σ.spec, ?_⟩)).change σ.spec ρ
    simpa [rep, shf_eq_im_arrow, along_im, Realisation.n] using σ.reg_code z
  | strict h =>
    obtain ⟨G, g, e⟩ := isStrict_cylinder Q h
    exact ⟨ρ, by simpa [← e, rep_img, rep_top, sim] using σ.reg_sim (g ≫ ρ.m ·) ρ.spec⟩
  | inf _ _ h k => exact ⟨ρ, by rw [tensorSubobject_inf (bundle Q), rep_inf ρ.inj]; exact Class.inf _ ((h ρ).out ρ) ((k ρ).out ρ)⟩
  | cyl _ _ h => exact RegAt.assoc.2 (h (ρ.pull (α_ _ _ _).symm))
  | @img U U' Y f s _ h =>
    obtain ⟨R, _, r, ⟨a⟩, ⟨b⟩⟩ := exists_common ι U U'
    exact .change (cylinder_img ι f Y R ▸ (h a).img (strict_beside R s) b) r ρ
  | @preimg U U' Y f s _ h =>
    obtain ⟨R, _, r, ⟨a⟩, ⟨b⟩⟩ := exists_common ι U U'
    exact .change ⟨a, cylinder_preimageSubobject ι r.bundle f Y ▸ (h b).preimg (strict_beside R s) a⟩ r ρ
  | @limit U Y R X r _ t h =>
    refine ⟨ρ, σ.reg_closed ρ.spec fun ε p => ?_⟩
    obtain ⟨n, l⟩ := ((t.const_mul (rank (ι.obj Q))).eventually_lt_const (u := ε) (by simpa)).exists
    have s : Spectator (ι.obj (R n)) := ⟨Sorted.const _, r n⟩
    let a := (ρ.prod (.self s)).pull (α_ _ _ _ ≪≫ whiskerLeftIso U (β_ (R n) Q) ≪≫ (α_ _ _ _).symm)
    have e : rep a.n (Cat.tensorSubobject ι (Cat.tensorSubobject ι Y (R n)) Q) = subobjectTensor ι (rep ρ.n (Cat.tensorSubobject ι Y Q)) ⊤ := by
      have : Cat.subobjectImage (ι.map (α_ U Q (R n)).inv) (Cat.tensorSubobject ι Y _) = Cat.tensorSubobject ι (Cat.tensorSubobject ι Y Q) (R n) := by simp [← img_associator_cylinder_cylinder, img_img]
      rw [← rep_tensor_id_cylinder, ← this, ← img_cylinder_of_iso ι (β_ (R n) Q), ← img_associator_cylinder_cylinder]
      simp only [rep_img, ← ι.map_comp, ← Category.assoc]; simp only [Category.assoc (α_ _ _ _).hom (U ◁ _)]; rfl
    refine ⟨R n, _, s, (h n a).out a, lt_of_eq_of_lt ?_ l⟩
    have k : (Bridge.size Statement.Numbers.rank) (rep a.n (Cat.tensorSubobject ι (X n) Q) ⊔ rep a.n (Cat.tensorSubobject ι (Cat.tensorSubobject ι Y (R n)) Q)) -
        (Bridge.size Statement.Numbers.rank) (rep a.n (Cat.tensorSubobject ι (X n) Q) ⊓ rep a.n (Cat.tensorSubobject ι (Cat.tensorSubobject ι Y (R n)) Q)) = rank (ι.obj Q) * distance (X n) (Cat.tensorSubobject ι Y (R n)) := by
      rw [distance_eq, eq_sub_of_add_eq (size_modular ..), eq_sub_of_add_eq (size_modular ..), ← rep_inf a.inj, ← tensorSubobject_inf (bundle Q), ← ofSubobject_inf]
      simp only [rank_rep_of_injective a.inj, rank_cylinder _ Q, size_ofSubobject]; ring
    rwa [e] at k
  | @step U a Y' Y X _ _ s h k =>
    have q {X Y : Subobject (ι.obj U)} (l : X ≤ Y) : IsQuot (auxiliaryTransform X) (auxiliaryTransform Y) (modulo Y X) := by simpa [l] using isQuot_modulo Y X
    have e {X Y : Subobject (ι.obj U)} (l : X ≤ Y) (b : IsSubbundle X) := slopes_const_tensor (Sorted.const (ι := ι) Q)
      ((q l).bundle_iff.2 ((subbundle_iff.1 b).mono (q l).le le_top))
    obtain ⟨⟨b, b', b''⟩, ⟨l, l'⟩, x, y⟩ := s
    exact ⟨ρ, σ.reg_step (a := a) ρ.spec ((h ρ).out ρ) ((k ρ).out ρ) (sat_rep ρ b) (sat_rep ρ b') (sat_rep ρ b'')
      ((isQuot_cylinder (bundle Q) (bundle U) (q l)).along ρ.inj) ((isQuot_cylinder (bundle Q) (bundle U) (q l')).along ρ.inj)
      (e l b ▸ MeasureTheory.Measure.ae_smul_measure x _) (e l' b' ▸ MeasureTheory.Measure.ae_smul_measure y _)⟩

end
end
end

-- Categories/StrictConstants/SingleFactorSections.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {T U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} (σ : OnSums ι A) {f : ι.obj U ⟶ ι.obj U'} {κ ν : Type} [Finite κ] [Finite ν] {w w' : ℝ≥0}

def sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) (Q : S) : Subobject (ι.obj (T ⊗ U ⊗ Q)) := subobjectImage (ι.map (α_ T U Q).hom) (tensorSubobject ι X Q)

theorem sectionsTensorRight_sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) (Q R) : subobjectImage (ι.map (T ◁ (α_ U Q R).hom)) (sectionsTensorRight (sectionsTensorRight X Q) R) = sectionsTensorRight X (Q ⊗ R) := by
  simp only [sectionsTensorRight, ← img_associator_cylinder_cylinder, cylinder_img, beside_map, img_img, ← ι.map_comp, Category.assoc, pentagon]

theorem subobjectImage_sectionsTensorRight (e : Q ≅ Q') (X : Subobject (ι.obj (T ⊗ U))) : subobjectImage (ι.map (T ◁ U ◁ e.hom)) (sectionsTensorRight X Q) = sectionsTensorRight X Q' := by
  simp only [sectionsTensorRight, ← img_cylinder_of_iso ι e, img_img, ← ι.map_comp, associator_naturality_right]

instance mono_width (h : w ⟶ w') (U) : Mono (ι.map (σ.T.map h ▷ U)) := by
  have := σ.increasing h
  have := Rules.left_exact (bundle (ι := ι) U)
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (ι.obj U))
  have : Mono (ι.map (σ.T.map h) ▷ ι.obj U) := (tensorRight _).map_mono _
  rw [← beside_map, beside]; infer_instance

def Holds (w) (n : κ → (ι.obj U ⟶ ι.obj V)) (F X) := σ.Γ w (rep n F) (rep (fun i => whisker ι _ (n i)) X)

def Good (V w) (F : Subobject (ι.obj U)) (X) := ∃ ρ : Realisation ι U V, Holds σ w ρ.n F X

theorem holds_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) (w) : Holds σ w (graph ρ f ρ') ⊤ ⊤ := by
  obtain ⟨G, g, e, e'⟩ := exists_graph ρ ρ' s
  rw [Holds, rep_top, rep_top, e, e']; exact σ.constant w g ρ.spec

theorem holds_strict (ρ : Realisation ι U V) (g : Q ⟶ U) (w) : Holds σ w ρ.n (subobjectImage (ι.map g) ⊤) (subobjectImage (ι.map (_ ◁ g)) ⊤) := by
  simpa only [Holds, rep_img, rep_top, sim, whisker_map, whiskerLeft_comp, ι.map_comp] using σ.constant w (g ≫ ρ.m ·) ρ.spec

theorem holds_top (ρ : Realisation ι U V) (w) : Holds σ w ρ.n ⊤ ⊤ := by simpa using holds_strict σ ρ (𝟙 U) w

theorem push_width (ρ : Realisation ι U V) (h : w ⟶ w') (X) :
    push (ι.map (σ.T.map h ▷ V)) (rep (fun i => whisker ι _ (ρ.n i)) (preimg (ι.map (σ.T.map h ▷ U)) X)) =
      rep (fun i => whisker ι _ (ρ.n i)) X ⊓ push (ι.map (σ.T.map h ▷ V)) ⊤ := by
  have k Y : push (ι.map (σ.T.map h ▷ V)) (rep (fun i => whisker ι _ (ρ.n i)) Y) = rep (fun i => whisker ι _ (ρ.n i)) (subobjectImage (ι.map (σ.T.map h ▷ U)) Y) := by
    simp only [push_rep, rep_img, Realisation.n, whisker_map, ← ι.map_comp, whisker_exchange]
  obtain ⟨Y, y, e⟩ := σ.width h (holds_top σ ρ w')
  obtain rfl := (σ.mono y (holds_top σ ρ w) le_rfl).antisymm (σ.mono (holds_top σ ρ w) y le_rfl)
  rw [k, subobjectImage_preimg, rep_inf (inj_whisker ρ.inj _), ← k, e, inf_right_comm, ← rep_inf (inj_whisker ρ.inj _), top_inf_eq]

variable {σ} {F G : Subobject (ι.obj U)} {X Y : Subobject (ι.obj (σ.T.obj w ⊗ U))}

theorem Holds.preimg {m : κ → (ι.obj U' ⟶ ι.obj V)} {n : ν → _} {F X} (h : Holds σ w m F X) (i : Injective (ev m)) (t : Holds σ w n ⊤ ⊤) (e : κ → ν)
    (k : ∀ i, n (e i) = f ≫ m i) : Holds σ w n (preimg f F) (preimg (whisker ι _ f) X) := by
  rw [Holds, rep_top, rep_top] at t
  rw [Holds, rep_preimg i e k, rep_preimg (inj_whisker i _) e fun i => by rw [k, whisker_comp]]; exact σ.inf t (σ.comap _ h)

theorem Holds.graph {ρ : Realisation ι U V} (h : Holds σ w ρ.n F X) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) : Holds σ w (graph ρ f ρ') F X := by
  simpa [whisker] using h.preimg (f := 𝟙 _) ρ.inj (holds_graph σ ρ ρ' s w) .inl (by simp)

theorem map_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) : (rep (graph ρ f ρ') F).map (.pull .inr) = rep ρ'.n (subobjectImage f F) := by
  rw [rep_map, rep_img]; rfl

theorem map_graph₂ (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (X) :
    (rep (fun i => whisker ι T (graph ρ f ρ' i)) X).map (.pull .inr) = rep (fun i => whisker ι T (ρ'.n i)) (subobjectImage (whisker ι T f) X) := by
  simp only [rep_map, rep_img, ← whisker_comp]; rfl

namespace Good

theorem preimg {F X} (h : Good σ V w F X) (s : IsStrictMap ι f) (ρ : Realisation ι U V) :
    Holds σ w ρ.n (preimg f F) (preimg (whisker ι _ f) X) := by
  obtain ⟨ρ', h⟩ := h
  have := σ.map (.pull .inl) (h.preimg (f := f) ρ'.inj (holds_graph σ ρ ρ' s w) .inr fun _ => rfl) <| le_bot_iff.1 fun x m => by
    obtain ⟨a, -, rfl⟩ := mem_rep.1 m.1
    obtain rfl : a = 0 := ρ.inj (by simpa [funext_iff] using (Lin.Sub.mem_inf.1 m).2)
    simp
  rwa [rep_map, rep_map] at this

theorem out (h : Good σ V w F X) (ρ : Realisation ι U V) : Holds σ w ρ.n F X := by simpa [whisker] using h.preimg (strictMap (𝟙 U)) ρ

theorem iso (e : U ≅ U') : Good σ V w (subobjectImage (ι.map e.hom) F) (subobjectImage (ι.map (_ ◁ e.hom)) X) ↔ Good σ V w F X := by
  refine ⟨fun h => h.elim fun ρ _ => ⟨ρ.pull e, ?_⟩, fun h => h.elim fun ρ _ => ⟨ρ.pull e.symm, ?_⟩⟩
  · simpa only [whisker_map, preimg_subobjectImage] using h.preimg (strictMap e.hom) (ρ.pull e)
  · convert h.preimg (strictMap e.inv) (ρ.pull e.symm)
    exacts [img_iso (ι.mapIso e) F, (img_iso (ι.mapIso (whiskerLeftIso _ e)) X).trans (by rw [whisker_map]; rfl)]

theorem assoc : Good σ V w (tensorSubobject ι (tensorSubobject ι F Q) Q') (sectionsTensorRight (sectionsTensorRight X Q) Q') ↔ Good σ V w (tensorSubobject ι F (Q ⊗ Q')) (sectionsTensorRight X (Q ⊗ Q')) := by
  rw [← img_associator_cylinder_cylinder, ← sectionsTensorRight_sectionsTensorRight, iso]

theorem congr (h : Good σ V w (tensorSubobject ι F Q) (sectionsTensorRight X Q)) (e : Q ≅ Q') : Good σ V w (tensorSubobject ι F Q') (sectionsTensorRight X Q') := by
  rw [← img_cylinder_of_iso ι e, ← subobjectImage_sectionsTensorRight e]; exact (iso (whiskerLeftIso U e)).2 h

theorem frame (h : Good σ V w F X) (e : V ≅ V') : Good σ V' w F X := h.elim fun ρ h => ⟨ρ.frame e, by
  have := σ.iso e h
  simp only [push_rep, ← whisker_map, ← whisker_comp, ← ι.map_comp] at this; exact this⟩

theorem good_tensorSubobject (h : Good σ V w F X) (ρ' : Realisation ι Q V') : Good σ (V ⊗ V') w (tensorSubobject ι F Q) (sectionsTensorRight X Q) := h.elim fun ρ h => ⟨ρ.prod ρ', by
  have := σ.product ρ'.m ρ'.spec h
  simpa only [Holds, Realisation.n, whisker_map, ← rep_tensor_cylinder, push_rep, sectionsTensorRight, rep_img, ← ι.map_comp, ← id_tensorHom, associator_naturality] using this⟩

theorem inf (h : Good σ V w F X) (k : Good σ V w G Y) : Good σ V w (F ⊓ G) (X ⊓ Y) :=
  h.imp fun ρ h => by rw [Holds, rep_inf ρ.inj, rep_inf (inj_whisker ρ.inj _)]; exact σ.inf h (k.out ρ)

theorem mono (h : Good σ V w F X) (k : Good σ V w G Y) (l : F ≤ G) : X ≤ Y := h.elim fun ρ h => le_iff_elems.2 fun a m =>
  have ⟨_, b, e⟩ := mem_rep.1 (σ.mono h (k.out ρ) (by rw [← inf_eq_left, ← rep_inf ρ.inj, inf_eq_left.2 l]) (mem_rep.2 ⟨a, m, rfl⟩))
  inj_whisker ρ.inj _ e ▸ b

theorem width {X} (h : Good σ V w' F X) (l : w ⟶ w') : Good σ V w F (Cat.preimg (ι.map (σ.T.map l ▷ U)) X) := h.imp fun ρ h => by
  obtain ⟨Y, y, e⟩ := σ.width l h
  rw [← push_width] at e
  obtain rfl : Y = rep _ _ := SetLike.coe_injective ((el_injective₂ (ι.map (σ.T.map l ▷ V))).comp_left.image_injective (congrArg SetLike.coe e))
  exact y

theorem riemann_roch (h : Good σ V w F X) : rank (X : D) = h₀ (F : D) w :=
  h.elim fun ρ h => by rw [← σ.riemann_roch h (isQuot_rep ρ.inj F), rank_rep_of_injective (inj_whisker ρ.inj _)]

theorem generation {X} (h : Good σ V w' F X) (l : w ⟶ w') (s : IsStrictMap ι f) (ρ' : Realisation ι U' V) :
    ((w' : ℝ) - w) * rank (subobjectImage f F : D) - (rank (subobjectImage (whisker ι _ f) X : D) -
      rank (Cat.preimg (ι.map (σ.T.map l ▷ U')) (subobjectImage (whisker ι _ f) X) : D)) ∈ Set.Icc 0 (h₁ (F : D) w) := by
  obtain ⟨ρ, h⟩ := h
  have := σ.generation (.pull .inr) l (h.graph ρ' s) (isQuot_rep (inj_elim ρ.inj _) F)
  rwa [map_graph, map_graph₂, ← push_width, push_rep, rank_rep_of_injective ρ'.inj, rank_rep_of_injective (inj_whisker ρ'.inj _), rank_rep_of_injective (inj_comp (inj_whisker ρ'.inj _) _)] at this

theorem exactness {Y} (h : Good σ V w F X) (k : Good σ V w (subobjectImage f F) Y) (s : IsStrictMap ι f) :
    rank (modulo Y (subobjectImage (whisker ι _ f) X)) ≤ h₁ ((F ⊓ Cat.preimg f ⊥ : Subobject _) : D) w := by
  obtain ⟨⟨ρ, h⟩, ρ', k⟩ := And.intro h k
  have q := isQuot_rep (m := graph ρ f ρ') (inj_elim ρ.inj _) (F ⊓ Cat.preimg f ⊥)
  rw [rep_inf (inj_elim ρ.inj _), rep_graph_preimg, rep_bot, ← inf_assoc, inf_of_le_left (b := im _) rep_le] at q
  rw [Holds, ← map_graph ρ] at k
  have := σ.exactness (h.graph ρ' s) k q
  rwa [map_graph₂, ← rep_inf (inj_whisker ρ'.inj _), rank_rep_of_injective (inj_whisker ρ'.inj _), rank_rep_of_injective (inj_whisker ρ'.inj _), ← rank_modulo] at this

end Good

variable (σ) in
theorem exists_good {Y : Subobject (ι.obj U)} (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) (r : RegAt V σ Y)
    (b : Sat (rep ρ.n Y) ⊤) : ∃ Q, Spectator (ι.obj Q) ∧ ∀ w, ∃ X, IsStrict ι X ∧ Good σ (V ⊗ Q) w (tensorSubobject ι (subobjectImage f Y) Q) X := by
  obtain ⟨G, g, e, -⟩ := exists_graph ρ ρ' s
  have k := rep_graph (f := f) ρ ρ' Y
  have q : IsQuot (auxiliaryTransform Y) (auxiliaryTransform ⊤) (cokernel Y.arrow) := by simpa using isQuot_ofSubobject_cokernel Y
  have i : Injective (ev (graph ρ f ρ')) := inj_elim ρ.inj _
  rw [e] at k
  obtain ⟨Q, sp, h⟩ := σ.exists_Γ (Y := rep (graph ρ f ρ') Y) (.pull .inr) ρ.spec (k ▸ Class.inf _ (σ.reg_sim g ρ.spec) (Class.comap _ (r.out ρ))) <|
    ((q.along i).bundle_iff.1 ((q.along ρ.inj).bundle_iff.2 (b.mono (q.along ρ.inj).le le_top))).trans <| sat_top_of_dgr_eq_zero ρ.spec.const <| by
      rw [← rep, rep_top, size_im _ i, (constant_iff.1 (Sorted.const _)).2.1]
  refine ⟨Q, sp, fun w => ?_⟩
  obtain ⟨X, h⟩ := h w
  rw [map_graph, ← rep_tensor_id_cylinder] at h
  let a := ρ'.prod (.self sp)
  have l := σ.mono h (holds_top σ a w) (rep_le.trans rep_top.ge)
  obtain ⟨_, m, rfl⟩ := σ.strict h
  obtain ⟨X, x, e⟩ := Sorted.pull (ι := ι) (fun i => σ.T.obj w ◁ a.m i) m
  refine ⟨X, x, a, ?_⟩
  simp only [Holds, Realisation.n, whisker_map] at l ⊢
  convert h
  apply GaussianFoundations.Lin.Sub.ext; intro y; rw [mem_rep]
  exact ⟨by rintro ⟨b, m, rfl⟩; exact (e b).1 m, fun m => by obtain ⟨b, -, rfl⟩ := mem_rep.1 (l m); exact ⟨b, (e b).2 m, rfl⟩⟩

end GaussianFoundations.Cat.Sorts
end
end

-- Categories/StrictConstants/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Sorts
end GaussianFoundations.Cat.Sorts
section
open GaussianFoundations GaussianFoundations.Cat GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {T T' U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} {σ : OnSums ι A} {f : ι.obj U ⟶ ι.obj U'} {w w' : ℝ≥0} {F G : Subobject (ι.obj U)}
  {X : Subobject (ι.obj (σ.T.obj w ⊗ U))}

theorem GaussianFoundations.Cat.Sorts.beside_whisker : beside ι (whisker ι T f) Q ≫ ι.map (α_ _ _ _).hom = ι.map (α_ _ _ _).hom ≫ whisker ι T (beside ι f Q) := by
  simp only [beside, whisker, Functor.Monoidal.map_associator, Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, whiskerLeft_comp,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc, associator_naturality_middle_assoc]

theorem GaussianFoundations.Cat.Sorts.sectionsTensorRight_subobjectImage (X) : sectionsTensorRight (subobjectImage (whisker ι T f) X) Q = subobjectImage (whisker ι T (beside ι f Q)) (sectionsTensorRight X Q) := by
  simp only [sectionsTensorRight, cylinder_img, img_img, beside_whisker]

theorem GaussianFoundations.Cat.Sorts.sectionsTensorRight_preimg {g : ι.obj (T ⊗ U) ⟶ ι.obj (T' ⊗ U')} {g'} (h : beside ι g Q ≫ ι.map (α_ _ _ _).hom = ι.map (α_ _ _ _).hom ≫ g') (X) :
    sectionsTensorRight (preimg g X) Q = preimg g' (sectionsTensorRight X Q) := by
  rw [sectionsTensorRight, cylinder_preimageSubobject ι (bundle Q), ← preimg_subobjectImage (ι.map (α_ _ _ _).hom) (tensorSubobject ι X Q), preimg_preimg, h, ← preimg_preimg, subobjectImage_preimg]
  exact inf_eq_right.2 (le_iff_elems.2 fun a _ => by simpa using elements_surjective_of_epi _ a)

theorem GaussianFoundations.Cat.Sorts.sectionsTensorRight_width (t : T ⟶ T') (X) : sectionsTensorRight (preimg (ι.map (t ▷ U)) X) Q = preimg (ι.map (t ▷ _)) (sectionsTensorRight X Q) :=
  sectionsTensorRight_preimg (by simp only [beside_map, ← ι.map_comp, associator_naturality_left]) X

theorem GaussianFoundations.Cat.Sorts.sectionsTensorRight_inf (X Y : Subobject (ι.obj (T ⊗ U))) : sectionsTensorRight (X ⊓ Y) Q = sectionsTensorRight X Q ⊓ sectionsTensorRight Y Q := by
  simp only [sectionsTensorRight, tensorSubobject_inf (bundle Q), ← ι.mapIso_hom, img_iso]; exact ext_elems (by simp)

theorem GaussianFoundations.Cat.Sorts.rank_img {E E' : D} (f : E ⟶ E') [Mono f] (X) : rank (subobjectImage f X : D) = rank (X : D) := by
  rw [← size_ofSubobject rank, subobjectImage, ofSubobject_imageSubobject, size_im _ (ev_unit_inj _)]

theorem GaussianFoundations.Cat.Sorts.sectionsTensorRight_strict (g : Q' ⟶ U) : sectionsTensorRight (subobjectImage (ι.map (T ◁ g)) ⊤) Q = subobjectImage (ι.map (T ◁ g ▷ Q)) ⊤ := by
  rw [← whisker_map, sectionsTensorRight_subobjectImage, beside_map, whisker_map, sectionsTensorRight, tensorSubobject_top]; congr 1; exact ext_elems fun a => by simpa using elements_surjective_of_epi _ a

section
variable (s : Spectator (ι.obj Q))
include s

theorem GaussianFoundations.Cat.Sorts.rank_sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) : rank (sectionsTensorRight X Q : D) = rank (X : D) := by rw [sectionsTensorRight, rank_img, rank_cylinder, s.rank, one_mul]

theorem GaussianFoundations.Cat.Sorts.degree_cylinder (F : Subobject (ι.obj U)) : degree (tensorSubobject ι F Q : D) = degree (F : D) := by
  have h : IsQuot (auxiliaryTransform ⊥) (auxiliaryTransform F) F := by simpa using isQuot_coe F
  simpa [Rules.degree_tensor _ s.bundle, s.rank, s.degree] using ((isQuot_cylinder s.bundle (bundle U) h).size degree).symm

omit s in
theorem GaussianFoundations.Cat.Sorts.bundle_coe (F : Subobject (ι.obj U)) : IsBundle (F : D) := bundle_of_inj (bundle U) (ev_unit_inj F.arrow)

theorem GaussianFoundations.Cat.Sorts.h0_cylinder (F : Subobject (ι.obj U)) (w) : h₀ (tensorSubobject ι F Q : D) w = h₀ (F : D) w := by
  have q := isQuot_cylinder s.bundle (bundle U) (X := ⊥) (Y := F) (E := (F : D)) (by simpa using isQuot_coe F)
  rw [tensorSubobject_bot, OrderIso.map_bot] at q
  refine .trans (b := h₀ (ι.obj Q ⊗ F) w) (eq_of_forall_ge_iff fun m => ?_) (by simp [h₀, slopes_const_tensor s.const (bundle_coe F), s.rank])
  rw [h₀_le_iff (bundle_coe _), h₀_le_iff (Rules.bundle_tensor s.bundle (bundle_coe F)), q.near_iff, (isQuot_coe _).near_iff]

theorem GaussianFoundations.Cat.Sorts.h1_cylinder (F : Subobject (ι.obj U)) (w) : h₁ (tensorSubobject ι F Q : D) w = h₁ (F : D) w := by
  simp only [h₁_eq (bundle_coe _), h0_cylinder s, degree_cylinder s, rank_cylinder, s.rank, one_mul]

theorem GaussianFoundations.Cat.Sorts.le_of_cylinder_le (l : tensorSubobject ι F Q ≤ tensorSubobject ι G Q) : F ≤ G := by
  rw [← inf_eq_left, ← tensorSubobject_inf s.bundle] at l
  refine inf_eq_left.1 (auxiliaryTransform.injective (eq_of_size (auxiliaryTransform.monotone inf_le_left) ?_ ?_))
  · rw [size_ofSubobject, size_ofSubobject]; simpa [rank_cylinder, s.rank] using (congrArg (fun X : Subobject _ => rank (X : D)) l).ge
  · rw [size_ofSubobject, size_ofSubobject, ← degree_cylinder s, ← l, degree_cylinder s]

end

variable (σ) in
structure GaussianFoundations.Cat.Sorts.At (Q V : S) (w : ℝ≥0) (F : Subobject (ι.obj U)) (X : Subobject (ι.obj (σ.T.obj w ⊗ U))) : Prop where
  spec : Spectator (ι.obj Q)
  real : Nonempty (Realisation ι Q V)
  good : Good σ V w (tensorSubobject ι F Q) (sectionsTensorRight X Q)

variable (σ) in
def GaussianFoundations.Cat.Sorts.Has (w) (F : Subobject (ι.obj U)) (X) := ∃ Q V, At σ Q V w F X

theorem GaussianFoundations.Cat.Sorts.Has.common {G : Subobject (ι.obj U')} {Y} : Has σ w F X → Has σ w' G Y → ∃ Q V, At σ Q V w F X ∧ Good σ V w' (tensorSubobject ι G Q) (sectionsTensorRight Y Q) :=
  fun ⟨_, _, s, ⟨q⟩, h⟩ ⟨_, _, s', ⟨q'⟩, k⟩ =>
    ⟨_, _, ⟨spec_tensor s s', ⟨q.prod q'⟩, Good.assoc.1 (h.good_tensorSubobject q')⟩, ((Good.assoc.1 (k.good_tensorSubobject q)).congr (β_ _ _)).frame (β_ _ _)⟩

variable (σ) in
theorem GaussianFoundations.Cat.Sorts.has_strict (w) (g : Q ⟶ U) : Has σ w (subobjectImage (ι.map g) ⊤) (subobjectImage (ι.map (_ ◁ g)) ⊤) :=
  have ⟨_, _, s, q, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) U
  ⟨_, _, s, q, ρ, by rw [sectionsTensorRight_strict, cylinder_img, tensorSubobject_top, beside_map]; exact holds_strict σ ρ _ w⟩

theorem GaussianFoundations.Cat.Sorts.Has.realise (h : Has σ w F X) (U') : ∃ Q V, At σ Q V w F X ∧ Nonempty (Realisation ι (U' ⊗ Q) V) :=
  have ⟨Q, V, a, ρ, _⟩ := h.common (has_strict σ 0 (𝟙 U'))
  ⟨Q, V, a, ⟨ρ⟩⟩

theorem GaussianFoundations.Cat.Sorts.Has.has_tensorSubobject (h : Has σ w F X) (U') : Has σ w (tensorSubobject ι F U') (sectionsTensorRight X U') :=
  have ⟨Q, _, s, ⟨q⟩, h⟩ := h
  have ⟨Q', _, s', ⟨q'⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) U'
  ⟨_, _, spec_tensor s s', ⟨q.prod q'⟩, Good.assoc.2 ((Good.assoc.1 (h.good_tensorSubobject ρ)).congr ((α_ _ _ _).symm ≪≫ whiskerRightIso (β_ Q U') Q' ≪≫ α_ _ _ _))⟩

theorem GaussianFoundations.Cat.Sorts.Good.has (h : Good σ V w F X) : Has σ w F X :=
  have ⟨a, _⟩ := h
  have ⟨_, _, s, ⟨q⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) V
  ⟨_, _, spec_tensor a.spec s, ⟨.prod (.self a.spec) q⟩, h.good_tensorSubobject ρ⟩

theorem GaussianFoundations.Cat.Sorts.Good.independent {X} (h : Good σ V w (Cat.tensorSubobject ι F Q) X) (s : Spectator (ι.obj Q)) :
    subobjectImage (ι.map (σ.T.obj w ◁ ((α_ U Q Q).hom ≫ U ◁ (β_ Q Q).hom ≫ (α_ U Q Q).inv))) (sectionsTensorRight X Q) = sectionsTensorRight X Q := by
  have h := h.good_tensorSubobject (.self s)
  have k := (Good.iso (α_ U Q Q ≪≫ whiskerLeftIso U (β_ Q Q) ≪≫ (α_ U Q Q).symm)).2 h
  have e : subobjectImage (ι.map ((α_ U Q Q).hom ≫ U ◁ (β_ Q Q).hom ≫ (α_ U Q Q).inv)) (Cat.tensorSubobject ι (Cat.tensorSubobject ι F Q) Q) = Cat.tensorSubobject ι (Cat.tensorSubobject ι F Q) Q := by
    rw [ι.map_comp, ι.map_comp, ← img_img, ← img_img, img_associator_cylinder_cylinder, img_cylinder_of_iso, ← img_associator_cylinder_cylinder, img_img, ← ι.map_comp]; simp
  exact (k.mono h e.le).antisymm (h.mono k e.ge)

def GaussianFoundations.Cat.OnSums.sections (σ : OnSums ι A) : SectionSpaces ι A where
  T := σ.T
  increasing := σ.increasing
  rank_T := σ.rank_T
  Γ w _ F X := IsStrict ι X ∧ Has σ w F X
  exists_Γ := by
    rintro U' _ ⟨U, f, Y, s, r, b, rfl⟩
    obtain ⟨Q, V, q, ⟨ρ⟩, ⟨ρ'⟩⟩ := exists_common ι U U'
    obtain ⟨R, q', h⟩ := exists_good σ ρ ρ' (strict_beside Q s) (r.regAt ρ) (sat_rep ρ b)
    refine ⟨_, (spec_tensor q q').rank, fun w => ?_⟩
    obtain ⟨X, x, h⟩ := h w
    rw [← cylinder_img, ← Good.iso (α_ _ _ _), img_associator_cylinder_cylinder] at h
    exact ⟨_, ⟨strict_img _ x, h.has⟩, h.independent (spec_tensor q q')⟩
  strict h := h.1
  mono h k l := by
    obtain ⟨Q, V, h, k⟩ := h.2.common k.2
    have := h.good.mono k (by rw [← inf_eq_left, ← tensorSubobject_inf (bundle Q), inf_eq_left.2 l])
    rw [sectionsTensorRight, sectionsTensorRight, img_le_iff, preimg_subobjectImage] at this; exact le_of_cylinder_le h.spec this
  inf h k := have ⟨Q, V, ⟨s, q, a⟩, b⟩ := h.2.common k.2
    ⟨strict_inf h.1 k.1, Q, V, s, q, by rw [tensorSubobject_inf s.bundle, sectionsTensorRight_inf]; exact a.inf b⟩
  preimage {_ U _ _ _ _} f h := have ⟨Q, V, ⟨s, q, a⟩, ⟨ρ⟩⟩ := h.2.realise U
    ⟨strict_preimg (strict_whisker _ f) h.1, Q, V, s, q, ρ, by
      rw [cylinder_preimageSubobject ι s.bundle, sectionsTensorRight_preimg beside_whisker]; exact a.preimg (strict_beside Q f) ρ⟩
  product V h := ⟨strict_img _ (isStrict_cylinder V h.1), h.2.has_tensorSubobject V⟩
  constant := by
    rintro U _ w ⟨G, g, rfl⟩
    refine ⟨strict_img _ (isStrict_cylinder _ ⟨G, g, rfl⟩), ?_⟩
    convert has_strict σ w g using 1
    rw [cylinder_img, tensorSubobject_top, beside_map, img_img, img_top, img_top]
    exact image_eq (ι.map (β_ _ _).hom) (by simp only [← ι.map_comp, BraidedCategory.braiding_naturality_left])
  width l := fun ⟨x, Q, V, s, q, a⟩ => ⟨strict_preimg (strictMap _) x, Q, V, s, q, by rw [sectionsTensorRight_width]; exact a.width l⟩
  riemann_roch := fun ⟨_, _, _, s, _, a⟩ => by simpa only [rank_sectionsTensorRight s, h0_cylinder s] using a.riemann_roch
  generation {_ _ _ V _ _ _} l f h := by
    obtain ⟨Q, _, ⟨s, -, a⟩, ⟨ρ⟩⟩ := h.2.realise V
    have := a.generation l (strict_beside Q f) ρ
    rw [← cylinder_img, ← sectionsTensorRight_subobjectImage, ← sectionsTensorRight_width, rank_sectionsTensorRight s, rank_sectionsTensorRight s, h1_cylinder s, rank_cylinder, s.rank, one_mul] at this
    rwa [rank_modulo, inf_comm, ← subobjectImage_preimg, rank_img (ι.map _)]
  exactness f h k := by
    obtain ⟨Q, _, ⟨s, -, a⟩, b⟩ := h.2.common k.2
    rw [cylinder_img] at b
    have := a.exactness b (strict_beside Q f)
    rwa [rank_modulo, ← sectionsTensorRight_subobjectImage, ← sectionsTensorRight_inf, rank_sectionsTensorRight s, rank_sectionsTensorRight s, ← rank_modulo, ← tensorSubobject_bot ι Q, ← cylinder_preimageSubobject ι s.bundle, ← tensorSubobject_inf s.bundle,
      h1_cylinder s] at this

end
end
end

-- Motives/Readings/Splitting/Limits.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Split
open Filter Topology MeasureTheory GaussianFoundations.Flag
variable {J ι H : Type} [Finite ι] [Group H] {𝒰 : Ultrafilter J} {L : J → Lin} {c : J → ℝ} {L' : Lin} [∀ n, World (L n)] [World L']
  (Λ : EquivariantLimit 𝒰 L c L') {S : Set Site} {y z : ∀ n, (L n).SubspaceFlag} {v w : L'.SubspaceFlag}

theorem exists_to {X : ∀ n, (L n).Sub ι} (s : S.Countable) (o : ∀ n, On S (X n)) (k : ∀ n, Neutral (X n)) : ∃ Y, Λ.To X Y :=
  Λ.exists_lim_of_on s o (.of_ht_le (C := 0) (.of_forall fun n => ⟨(k n).1, by simp [(k n).2]⟩))

theorem exists_hom (τ : ∀ n, H → Aut (L n)) (mul : ∀ γ δ, ∀ᶠ n in 𝒰, τ n (γ * δ) = τ n γ * τ n δ)
    (o : ∀ γ, ∃ S : Set Site, S.Countable ∧ ∀ n, On S (Aut.graph (τ n γ))) :
    ∃ σ : H →* Aut L', ∀ γ, ToMap Λ.toLimit (fun n => (τ n γ).1.1) (σ γ).1.1 := by
  choose S s o using o
  choose g h using fun γ => exists_toMap (exists_to Λ (s γ) (o γ) fun n => (τ n γ).2.1).choose_spec
  exact ⟨toAut ⟨⟨g, (h 1).eq .one ((mul 1 1).mono fun n e => by rw [mul_one, left_eq_mul] at e; simp [e])⟩,
    fun γ δ => (h _).eq ((h γ).comp (h δ)) ((mul γ δ).mono fun n e => congr($e.1.1))⟩ fun γ => neutral_of_to (h γ) fun n => (τ n γ).2.1, h⟩

def toLim : Lim (L'.Sub Unit) (𝒰 : Filter J) fun n => (L n).Sub Unit := ⟨Λ.To, Λ.to_top, Λ.to_inf, Λ.tendsto_rk⟩

theorem exists_tends (U : UnifSq 𝒰 y) (s : S.Countable) (o : ∀ n, (y n).In (On S ·)) (k : ∀ n, (y n).In (Neutral ·)) :
    ∃ w, (toLim Λ).Tends y w ∧ w.In (Neutral ·) ∧ w.In (On S ·) := by
  choose Y h using fun t => exists_to Λ s (o · t) (k · t)
  have n := near_reg (Lim.tame (Λ := toLim Λ) h U)
  exact ⟨_, ⟨Y, h, n⟩, n.isIn (closed_neutral _) fun t => neutral_of_to (h t) (k · t), n.isIn (On.closed _ _) fun t => Λ.on_of_to (h t) (o · t)⟩

theorem exists_tends_of_law {μ : Measure ℝ} [IsFiniteMeasure μ] (i : MemLp id 2 μ)
    (h : ∀ {f : ℝ → ℝ} (C : ℝ), Continuous f → (∀ x, |f x| ≤ C * (x ^ 2 + 1)) → Tendsto (fun n => ∫ x, f x ∂(y n).law) 𝒰 (𝓝 (∫ x, f x ∂μ)))
    (s : S.Countable) (o : ∀ n, (y n).In (On S ·)) (k : ∀ n, (y n).In (Neutral ·)) :
    ∃ w, UnifSq 𝒰 y ∧ (toLim Λ).Tends y w ∧ w.law = μ ∧ w.In (Neutral ·) ∧ w.In (On S ·) := by
  have le {R : ℝ} (p : 0 ≤ R) (x : ℝ) : |max (x ^ 2 - R) 0| ≤ x ^ 2 := by rw [abs_of_nonneg (by simp)]; simp [p, sq_nonneg]
  have t : Tendsto (fun R : ℝ => ∫ x, max (x ^ 2 - R) 0 ∂μ) atTop (𝓝 (∫ _, 0 ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (· ^ 2) (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun _ p => .of_forall (le p))
      i.integrable_sq (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_ge_atTop (x ^ 2)).mono fun R l => by simpa))
  have U : UnifSq 𝒰 y := fun ε p => by
    obtain ⟨R, l, r⟩ := ((t.eventually_lt_const (u := ε) (by simpa)).and (eventually_ge_atTop 0)).exists
    exact ⟨R, (h 1 (by fun_prop) fun x => (le r x).trans (by simp)).eventually_le_const l⟩
  obtain ⟨w, t, r⟩ := exists_tends Λ U s o k
  refine ⟨w, U, t, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_, r⟩
  have b x : |f x| ≤ ‖f‖ * (x ^ 2 + 1) := (f.norm_coe_le_norm x).trans (le_mul_of_one_le_right (by simp) (by simp [sq_nonneg]))
  exact tendsto_nhds_unique (t.integral U f.continuous _ b) (h _ f.continuous b)

variable {Λ}

theorem smul_eq_of_tends {τ : ∀ n, Aut (L n)} {σ : Aut L'} (g : ToMap Λ.toLimit (fun n => (τ n).1.1) σ.1.1) (h : (toLim Λ).Tends y v)
    (k : (toLim Λ).Tends z w) (U : UnifSq 𝒰 y) (V : UnifSq 𝒰 z) (e : Tendsto (fun n => d2 (τ n • y n) (z n)) 𝒰 (𝓝 0)) : σ • v = w := by
  obtain ⟨Y, h, n⟩ := h
  have t : (toLim Λ).Tends (fun n => τ n • y n) (σ • v) := ⟨(σ • Y ·), fun t => g.image (h t), fun _ _ l => by simpa using n l⟩
  exact dist_eq_zero.1 (tendsto_nhds_unique (t.dist k (by simpa [UnifSq, sqTail] using U) V)
    (squeeze_zero (by simp) (fun n => by simpa using dist_le_d2 (τ n • y n) (z n)) e))

theorem unifSq_const {L : Lin} [World L] (y : L.SubspaceFlag) : UnifSq 𝒰 fun _ : J => y := fun _ p =>
  (y.tendsto_sqTail.eventually_le_const p).exists.imp fun _ h => .of_forall fun _ => h

theorem tends_const {L : Lin} [World L] (Λ : Limit.Power L L') (y : L.SubspaceFlag) :
    (toLim Λ.toEquivariantLimit).Tends (fun _ => y) (y.map (.ofEmb Λ.emb.toEmb)) :=
  ⟨_, fun _ => Λ.to_emb _, fun _ _ l => by simpa using y.antitone l.le⟩

end GaussianFoundations.Motives.Split
end
end

