import Conjectures.Bsd.PortErStripZeroFree.L035
import Conjectures.Bsd.PortErStripZeroFree.L052
import Conjectures.Bsd.PortErStripZeroFree.L059
import Conjectures.Bsd.PortErStripZeroFree.L070

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/RiemannZeta/PrimeCounting.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
open Complex (I)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped ContDiff
variable {f : ℝ → ℝ} {a : ℝ → ℂ} {d : ℝ} {r : ℂ} {n : ℝ → ℕ}

structure Obeys (a : ℝ → ℂ) (d : ℝ) (r : ℂ) (n : ℝ → ℕ) : Prop where
  measurable : Measurable a
  bound (ξ : ℝ) : ‖a ξ‖ ≤ d
  summable : Summable fun t : ℝ => n t / (1 + t ^ 2)
  eq {φ : ℝ → ℝ} : ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
    HasSum (fun t => n t * tilde φ t) (r * ((∫ ξ, φ ξ) + ∫ ξ, exp ξ * φ ξ : ℝ) - ∫ ξ, φ ξ * a ξ ∂primeMeasure)

theorem obeys_zeta [Riemann] : Obeys 1 1 1 zetaOrder :=
  ⟨measurable_one, by simp, Riemann.summable, fun d c p => by simpa [integral_complex_ofReal] using Riemann.explicit d c p⟩

theorem tilde_sub (f : ℝ → ℝ) (x t : ℝ) : tilde (fun ξ => f (ξ - x)) t = tilde f t * Complex.exp ((1 / 2 + t * I) * x) := by
  rw [tilde, ← integral_add_right_eq_self _ x, tilde, ← integral_mul_const]; simp [mul_add, Complex.exp_add, mul_assoc]

theorem exists_width (c : HasCompactSupport f) : ∃ L, ∀ ξ, f ξ ≠ 0 → ξ ∈ Icc (-L) L :=
  c.isBounded.exists_norm_le.imp fun _ h _ n => abs_le.1 (h _ (subset_tsupport _ n))

theorem eventually_right (c : HasCompactSupport f) : ∀ᶠ x in atTop, tsupport (fun ξ => f (ξ - x)) ⊆ Ioi 0 := by
  obtain ⟨L, l⟩ := exists_width c
  filter_upwards [eventually_gt_atTop L] with x p
  exact (closure_minimal (t := Ici (x - L)) (fun ξ n => mem_Ici.2 (by linarith [(l _ n).1])) isClosed_Ici).trans (Ici_subset_Ioi.2 (by linarith))

def upTo (x : ℝ) : Finset ℕ := {p ∈ Finset.Ioc 0 ⌊exp x⌋₊ | p.Prime}

theorem mem_upTo {p : ℕ} {x : ℝ} : p ∈ upTo x ↔ log p ≤ x ∧ p.Prime :=
  Finset.mem_filter.trans (and_congr_left fun h => mem_Ioc_floor_exp (ArithmeticFunction.vonMangoldt_ne_zero_iff.2 h.isPrimePow))

theorem hasSum_upTo {E : Type*} [NormedAddCommGroup E] (g : ℕ → E) (x : ℝ) (h : ∀ p, g p ≠ 0 → log p ≤ x) :
    HasSum (fun p : Nat.Primes => g p) (∑ p ∈ upTo x, g p) := by
  refine (hasSum_subtype_iff_indicator (s := {p : ℕ | p.Prime})).2 ((hasSum_subtype_iff_indicator.1 ((upTo x).hasSum g)).congr_fun fun p => ?_)
  by_cases z : g p = 0 <;> simp [indicator_apply, mem_upTo, z, h]

theorem window (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (k : Continuous f) (c : HasCompactSupport f) :
    (fun x => (∫ ξ, f (ξ - x) * a ξ ∂primeMeasure) - ∑' p : Nat.Primes, log p.1 * a (log p.1) * f (log p.1 - x)) =O[atTop] fun x => exp (x / 2) := by
  obtain ⟨L, l⟩ := exists_width c
  obtain ⟨M, le⟩ := k.bounded_above_of_compact_support c
  obtain ⟨C, rest⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have := (norm_nonneg _).trans (le 0)
  have := (norm_nonneg _).trans (b 0)
  have := primeDensity_pos one_pos
  refine .of_bound ((∫ ξ, (1 - exp (-2 * 1))⁻¹ * (‖f ξ‖ * d)) + C * exp (L / 2) * (M * d)) ?_
  filter_upwards [eventually_ge_atTop (L + 1), eventually_ge_atTop 0] with x far _
  have i : Integrable (fun ξ => f (ξ - x)) primeMeasure := (integrableOn_iff_integrable_of_support_subset (s := Icc 1 (x + L))
    fun ξ n => ⟨by linarith [(l _ n).1], by linarith [(l _ n).2]⟩).1 (integrableOn_primeMeasure one_pos (by fun_prop))
  have top {ξ} (n : (f (ξ - x) : ℂ) ≠ 0) : ξ ≤ x + L := by linarith [(l _ (Complex.ofReal_ne_zero.1 n)).2]
  rw [integral_primeMeasure (f := fun ξ => f (ξ - x) * a ξ) (i.ofReal.mul_bdd m.aestronglyMeasurable (.of_forall b)), add_sub_assoc, add_mul,
    (hasSum_upTo (fun p => log p * a (log p) * f (log p - x)) (x + L) fun p n => top (right_ne_zero_of_mul n)).tsum_eq,
    tsum_eq_sum' (s := .Ioc 0 ⌊exp (x + L)⌋₊) fun p n => (mem_Ioc_floor_exp (left_ne_zero_of_smul n)).2 (top (left_ne_zero_of_mul (right_ne_zero_of_smul n))),
    norm_of_nonneg (exp_nonneg _)]
  refine norm_add_le_of_le (le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.2 ?_))) ?_
  · rw [← integral_sub_right_eq_self (fun ξ => _ * (‖f ξ‖ * d)) x, ← integral_indicator measurableSet_Ioi]
    refine norm_integral_le_of_norm_le ((((k.integrable_of_hasCompactSupport c).comp_sub_right x).norm.mul_const _).const_mul _)
      (.of_forall fun ξ => (norm_indicator_le_norm_self _ _).trans ?_)
    by_cases z : f (ξ - x) = 0
    · simp [z]
    have one : 1 ≤ ξ := by linarith [(l _ z).1]
    rw [norm_smul, norm_mul, Complex.norm_real, norm_inv, norm_of_nonneg (primeDensity_pos (by linarith)).le]
    gcongr (1 - exp ?_)⁻¹ * (_ * ?_); exacts [by linarith, b ξ]
  · linarith
  · rw [upTo, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine (norm_sum_le_of_le _ (n := fun p => (if ¬p.Prime then vonMangoldt p else 0) * (M * d)) fun p _ => ?_).trans ?_
    · by_cases h : p.Prime
      · simp [h, ArithmeticFunction.vonMangoldt_apply_prime h]; ring
      · simp only [h, ite_false, sub_zero, not_false_eq_true, ite_true, norm_smul, norm_of_nonneg vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left (norm_mul_le_of_le (by simpa using le _) (b _)) vonMangoldt_nonneg
    · grw [← Finset.sum_mul, ← Finset.sum_filter, ← Chebyshev.psi_sub_theta_eq_sum_not_prime, rest, ← exp_half, add_div, exp_add]
      exact le_of_eq (by ring)

theorem const_isBigO {E : Type*} [Norm E] (c : E) : (fun _ => c) =O[atTop] fun x => exp (x / 2) :=
  (isBigO_const_one ℝ c _).trans (.of_norm_eventuallyLE ((eventually_ge_atTop 0).mono fun x p => by simp; positivity))

theorem Obeys.primes (h : Obeys a d r n) (k : ContDiff ℝ ∞ f) (c : HasCompactSupport f) :
    (fun x => (∑' p : Nat.Primes, log p.1 * a (log p.1) * f (log p.1 - x)) - exp x * r * (∫ ξ, exp ξ * f ξ : ℝ)) =O[atTop] fun x => exp (x / 2) := by
  have zeros : (fun x => ∑' t, n t * tilde (fun ξ => f (ξ - x)) t) =O[atTop] fun x => exp (x / 2) := by
    refine .of_bound (∑' t, ‖n t * tilde f t‖) ((eventually_right c).mono fun x p => ?_)
    refine (norm_tsum_le_tsum_norm (h.eq (φ := fun ξ => f (ξ - x)) (by fun_prop) (c.comp_homeomorph (.subRight x)) p).summable.norm).trans_eq ?_
    rw [← tsum_mul_right]; congr 1; ext t
    simp [tilde_sub, Complex.norm_exp, mul_assoc, inv_mul_eq_div]
  refine (((const_isBigO (r * (∫ ξ, f ξ : ℝ))).sub zeros).sub (window h.measurable h.bound k.continuous c)).congr' ?_ .rfl
  filter_upwards [eventually_right c] with x p
  rw [(h.eq (φ := fun ξ => f (ξ - x)) (by fun_prop) (c.comp_homeomorph (.subRight x)) p).tsum_eq, integral_sub_right_eq_self,
    ← integral_add_left_eq_self (fun ξ => exp ξ * f (ξ - x)) x]
  simp only [exp_add, add_sub_cancel_left, mul_assoc (exp x), integral_const_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring

end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/RiemannZeta/ExceptionalPrimes.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Filter Topology Set MeasureTheory Real Asymptotics
variable {μ : Measure ℝ} {C α ξ : ℝ} {p q : ℕ}

def Atoms (μ : Measure ℝ) (C ℓ : ℝ) : Prop := ∀ j : ℕ, 0 < j → .ofReal (ℓ * (1 - C * exp (-(j * ℓ)))) ≤ μ {j * ℓ}

def primeLogs : Set ℝ := (fun p : ℕ => log p) '' {p | p.Prime}

theorem measurableSet_primeLogs : MeasurableSet primeLogs := ((to_countable _).image _).measurableSet

def multiples (p : ℕ) : Set ℝ := {ξ | ∃ a b : ℕ, a ≠ 0 ∧ b ≠ 0 ∧ a * ξ = b * log p}

theorem multiples_unique (hp : p.Prime) (hq : q.Prime) : ξ ∈ multiples p → ξ ∈ multiples q → p = q := by
  rintro ⟨a, b, a₀, b₀, e⟩ ⟨c, d, c₀, d₀, f⟩
  have := hp.pos
  have := hq.pos
  have : (p : ℝ) ^ (b * c) = q ^ (a * d) := log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) (by
    simp only [log_pow, Nat.cast_mul]; linear_combination a * f - c * e)
  exact (hp.pow_inj' hq (mul_ne_zero b₀ c₀) (mul_ne_zero a₀ d₀) (mod_cast this)).1

theorem eventually_mass (μ : Measure ℝ) (C₀ : 0 ≤ C) : ∀ᶠ X in atTop, ∀ (p k : ℕ) (ℓ : ℝ), log p = k * ℓ → k ≠ 1 → Atoms μ C ℓ →
    log p ∈ Ioc X (2 * X) → .ofReal (log p / 16) ≤ μ (multiples p ∩ Icc (X / 4) X) := by
  filter_upwards [eventually_gt_atTop 0, ((tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const four_pos)).const_mul C).eventually_le_const
    (show _ < (1 / 2 : ℝ) by simp)] with X X₀ (small : C * exp (-(X / 4)) ≤ _) p k ℓ e k₁ atoms ⟨a, b⟩
  have k₀ : k ≠ 0 := by rintro rfl; rw [e] at a; simp at a; linarith
  have two : (2 : ℝ) ≤ k := mod_cast (by omega : 2 ≤ k)
  have ℓ₀ : 0 < ℓ := by nlinarith
  have short : ℓ ≤ X := by nlinarith
  have u := (le_div_iff₀ ℓ₀).1 (Nat.floor_le (div_pos X₀ ℓ₀).le)
  have v := (div_lt_iff₀ ℓ₀).1 (Nat.lt_floor_add_one (X / ℓ))
  have w : (1 : ℝ) ≤ ⌊X / ℓ⌋₊ := mod_cast Nat.floor_pos.2 ((one_le_div ℓ₀).2 short)
  generalize ⌊X / ℓ⌋₊ = n at u v w
  have mem {j : ℕ} (m : j ∈ Finset.Ioc (n / 2) n) : 0 < j ∧ j * ℓ ∈ Icc (X / 4) X := by
    rw [Finset.mem_Ioc] at m
    have : (n : ℝ) ≤ 2 * j := mod_cast (by omega : n ≤ 2 * j)
    exact ⟨by omega, by nlinarith, by grw [m.2, u]⟩
  refine le_trans ?_ (measure_mono (s := ((Finset.Ioc (n / 2) n).image fun j : ℕ => j * ℓ : Finset ℝ)) ?_)
  · rw [← sum_measure_singleton, Finset.sum_image fun _ _ _ _ => by simp [ℓ₀.ne']]
    refine le_trans ?_ (Finset.card_nsmul_le_sum _ _ (.ofReal (ℓ / 2)) fun j m => le_trans (ENNReal.ofReal_le_ofReal ?_) (atoms j (mem m).1))
    · have : (n : ℝ) ≤ 2 * (n - n / 2 : ℕ) := mod_cast (by omega : n ≤ 2 * (n - n / 2))
      rw [← ENNReal.ofReal_nsmul, Nat.card_Ioc, nsmul_eq_mul]; gcongr ENNReal.ofReal ?_; nlinarith
    · grw [← (mem m).2.1, small]; linarith
  · rw [Finset.coe_image]
    rintro _ ⟨j, m, rfl⟩
    exact ⟨⟨k, j, k₀, (mem m).1.ne', by rw [e]; ring⟩, (mem m).2⟩

theorem add_windows {δ K : ℝ} (α₀ : 0 < α) (δ₀ : 0 < δ) (K₀ : 0 ≤ K) (h : ∀ᶠ x in atTop, μ (Icc (x - δ) x) ≤ .ofReal (K * exp (α * x))) :
    ∃ K ≥ 0, ∀ᶠ x in atTop, μ (Icc (x / 4) x) ≤ .ofReal (K * exp (α * x)) := by
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  have : 0 < 1 - exp (-(α * δ)) := by simp; positivity
  refine ⟨K / (1 - exp (-(α * δ))), by positivity, (eventually_gt_atTop (4 * a)).mono fun x l =>
    (measure_mono (s := Icc (x / 4) x) (t := Ioc a x) fun y m => ⟨by linarith [m.1], m.2⟩).trans ?_⟩
  obtain ⟨n, le⟩ := Archimedean.arch (x - a) δ₀
  clear l
  induction n generalizing x with
  | zero => rw [Ioc_eq_empty_of_le (by simpa using le)]; simp
  | succ n ih =>
    obtain l | l := le_total x a
    · simp [l]
    grw [Ioc_subset_Ioc_union_Icc (b := x - δ), measure_union_le, h x l, ih _ (by rw [succ_nsmul] at le; linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity), mul_sub, sub_eq_add_neg (α * x), exp_add]
    exact le_of_eq (congrArg _ (by field_simp; ring))

open scoped Classical in
def loss (μ : Measure ℝ) (C : ℝ) (p : ℕ) : ℝ := (if Atoms μ C (log p) then 0 else log p) + C * (log p / p)

theorem loss_nonneg (C₀ : 0 ≤ C) : 0 ≤ loss μ C p := by unfold loss; positivity

theorem le_loss (C₀ : 0 ≤ C) (hp : p.Prime) {j : ℕ} (j₀ : 0 < j) (fin : μ {j * log p} ≠ ⊤) : log p - μ.real {j * log p} ≤ loss μ C p := by
  have := hp.pos
  unfold loss; split_ifs with h
  · grw [Measure.real, ← (ENNReal.ofReal_le_iff_le_toReal fin).1 (h j j₀), ← Nat.one_le_cast.2 j₀, one_mul, exp_neg, exp_log (by positivity)]
    exact le_of_eq (by ring)
  · exact (sub_le_self _ measureReal_nonneg).trans (le_add_of_nonneg_right (by positivity))

theorem mertens_isBigO (α₀ : 0 < α) : (fun x => ∑ p ∈ upTo x, log p / p) =O[atTop] fun x => exp (α * x) := by
  obtain ⟨C, h⟩ := mertens_primes
  refine .trans (.of_bound 2 ?_) (isLittleO_pow_exp_pos_mul_atTop 1 α₀).isBigO
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop C] with x a b
  have := (le_abs_self _).trans (h _ (one_le_exp a))
  rw [log_exp] at this
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (by positivity), upTo]; linarith

theorem halve (C₀ : 0 ≤ C) (α₀ : 0 < α) (per : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (ℓ : ℝ) (k : ℕ), log p = k * ℓ ∧ Atoms μ C ℓ)
    (room : ∃ K ≥ 0, ∀ᶠ x in atTop, μ.restrict primeLogsᶜ (Icc (x / 4) x) ≤ .ofReal (K * exp (α * x)))
    (h : (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (α * x)) :
    (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (α / 2 * x) := by
  classical
  obtain ⟨K, K₀, room⟩ := room
  obtain ⟨N, per⟩ := eventually_atTop.1 per
  have T := tendsto_id.atTop_div_const (two_pos (α := ℝ))
  refine (IsBigO.of_norm_eventuallyLE ?_).trans ((((h.comp_tendsto T).congr_right fun x => congrArg exp (by simp; ring)).add
    (isBigO_const_mul_self (16 * K) _ _)).add ((mertens_isBigO (half_pos α₀)).const_mul_left C))
  filter_upwards [T.eventually (room.and ((eventually_mass μ C₀).and (eventually_ge_atTop (log N))))] with x ⟨room, mass, far⟩
  simp only [id, Function.comp] at room mass far ⊢
  rw [norm_of_nonneg (Finset.sum_nonneg fun _ _ => loss_nonneg C₀), ← Finset.sum_inter_add_sum_sdiff _ (upTo (x / 2)), add_assoc]
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => loss_nonneg C₀) ?_
  simp only [loss, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine add_le_add ?_ (by gcongr; exact Finset.sdiff_subset)
  set s := {p ∈ upTo x \ upTo (x / 2) | ¬Atoms μ C (log (p : ℕ))}
  have mem {p} (m : p ∈ s) : p.Prime ∧ log p ∈ Ioc (x / 2) (2 * (x / 2)) ∧ ¬Atoms μ C (log p) := by
    simp only [s, Finset.mem_filter, Finset.mem_sdiff, mem_upTo] at m; grind
  rw [mul_assoc, ← div_le_iff₀' (by simp), Finset.sum_div, ← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  calc _ ≤ ∑ p ∈ s, μ (multiples p ∩ Icc (x / 2 / 4) (x / 2)) := Finset.sum_le_sum fun p m => ?_
    _ = μ (⋃ p ∈ s, multiples p ∩ Icc (x / 2 / 4) (x / 2)) := (measure_biUnion_finset (s := s)
      (f := fun p => multiples p ∩ Icc (x / 2 / 4) (x / 2)) (fun p a q b ne => disjoint_left.2 fun _ u v => ne (multiples_unique (mem a).1 (mem b).1 u.1 v.1))
      fun p _ => .inter (by unfold multiples; measurability) measurableSet_Icc).symm
    _ ≤ μ.restrict primeLogsᶜ (Icc (x / 2 / 4) (x / 2)) := ?_
    _ ≤ _ := room.trans_eq (by ring_nf)
  · obtain ⟨hp, m, bad⟩ := mem m
    obtain ⟨ℓ, k, e, atoms⟩ := per p (le_of_not_ge fun l => (far.trans_lt m.1).not_ge (log_le_log (mod_cast hp.pos) (mod_cast l))) hp
    exact mass p k ℓ e (by rintro rfl; simp [e, atoms] at bad) atoms m
  · rw [Measure.restrict_apply measurableSet_Icc]
    refine measure_mono (iUnion₂_subset fun p m ξ u => ⟨u.2, ?_⟩)
    rintro ⟨q, hq, rfl⟩
    obtain rfl := multiples_unique (mem m).1 hq u.1 ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
    exact (mem m).2.1.1.not_ge u.2.2

theorem loss_isBigO (C₀ : 0 ≤ C) : (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (1 * x) := by
  refine (IsBigO.of_norm_le fun x => ?_).trans ((isBigO_const_mul_self (log 4) _ _).add ((mertens_isBigO one_pos).const_mul_left C))
  grw [norm_of_nonneg (Finset.sum_nonneg fun _ _ => loss_nonneg C₀), one_mul, ← Chebyshev.theta_le_log4_mul_x (exp_nonneg x)]
  simp only [loss, Finset.sum_add_distrib, ← Finset.mul_sum, add_le_add_iff_right]
  exact Finset.sum_le_sum fun p _ => by split_ifs <;> simp [log_natCast_nonneg]

theorem summable_loss (C₀ : 0 ≤ C) (fin : ∀ ξ > 0, μ {ξ} ≠ ⊤) (h : (fun x => ∑ p ∈ upTo x, loss μ C p) =O[atTop] fun x => exp (1 / 2 / 2 * x)) :
    Summable fun n : ℕ => max (ArithmeticFunction.vonMangoldt n - μ.real {log n}) 0 / √n := by
  have L := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun p => if p.Prime then loss μ C p else 0) (r := 1 / 2 / 2) (s := 1 / 2)
    ((h.comp_tendsto (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr'
      ((eventually_gt_atTop 0).mono fun n p => by simp [upTo, exp_log (Nat.cast_pos.2 p), Finset.sum_filter]; rfl)
      ((eventually_gt_atTop 0).mono fun n p => by simp [rpow_def_of_pos (Nat.cast_pos.2 p), mul_comm]))
    (fun _ => ite_nonneg (loss_nonneg C₀) le_rfl) (by positivity) (by norm_num)
  have nonneg (p : ℕ) := loss_nonneg (μ := μ) (p := p) C₀
  have P : Summable fun p : Nat.Primes => loss μ C p / √p.1 := (L.norm.comp_injective Nat.Primes.coe_nat_injective).congr fun p => by
    simp [LSeries.norm_term_eq, p.2, p.2.ne_zero, sqrt_eq_rpow, abs_of_nonneg (nonneg _), -LSeries.term_of_ne_zero]
  refine ((Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective).summable_iff fun n m => ?_).1
    ((P.mul_of_nonneg (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ one_lt_sqrt_two))
      (fun p => div_nonneg (nonneg _) (sqrt_nonneg _)) fun _ => by positivity).of_nonneg_of_le (fun _ => by dsimp; positivity) fun ⟨p, j⟩ => ?_)
  · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (by simpa using m : ¬IsPrimePow n)]
  have := p.2.log_pos
  have := nonneg p
  simp only [Function.comp, Nat.Primes.coe_prodNatEquiv_apply, Nat.cast_pow, log_pow, ArithmeticFunction.vonMangoldt_apply_pow j.succ_ne_zero,
    ArithmeticFunction.vonMangoldt_apply_prime p.2]
  rw [inv_pow, ← div_eq_mul_inv, div_div, pow_succ', sqrt_mul (by positivity)]
  have := p.2.pos
  gcongr
  · exact max_le (le_loss C₀ p.2 j.succ_pos (fin _ (by positivity))) (nonneg _)
  · refine le_sqrt_of_sq_le ?_
    rw [pow_right_comm, sq_sqrt zero_le_two]; gcongr; exact mod_cast p.2.two_le

end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/RiemannZeta/ExplicitFormula.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
open scoped ContDiff FourierTransform
variable {A : ℝ → ℝ} {g S w : ℝ → ℂ} {s : ℂ} {n : ℝ → ℕ}

structure Waves (A : ℝ → ℝ) (g S : ℝ → ℂ) : Prop where
  continuous : Continuous g
  path : Continuous S
  re (y) : (S y).re = 2
  decay : Integrable fun y => ‖g y‖ * ‖S y‖ ^ 2
  eq (ξ) : (A ξ : ℂ) = ∫ y, g y * exp (-S y * ξ)

theorem exists_waves (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) : ∃ g S, Waves A g S := by
  let F := ((c.mul_right (f' := fun ξ => Real.exp (2 * ξ))).comp_left ofReal_zero).toSchwartzMap (ofRealCLM.contDiff.comp (d.mul (by fun_prop)))
  refine ⟨(𝓕⁻ F : SchwartzMap ℝ ℂ), fun y => 2 + 2 * Real.pi * y * I, (𝓕⁻ F).continuous, by fun_prop, by simp, ?_, fun ξ => ?_⟩
  · refine ((((𝓕⁻ F).integrable_pow_mul volume 0).mul_const 4).add (((𝓕⁻ F).integrable_pow_mul volume 2).mul_const
      (4 * Real.pi ^ 2))).congr (.of_forall fun y => ?_)
    simp [← normSq_eq_norm_sq, normSq_apply]; ring
  · have e : A ξ = 𝓕 (𝓕⁻ F : SchwartzMap ℝ ℂ) ξ * exp (-2 * ξ) := by
      rw [FourierTransform.fourier_fourierInv_eq]; simp [F, mul_assoc, ← exp_add]
    rw [e, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [smul_eq_mul, mul_right_comm, mul_comm, ← exp_add]; congr 2; push_cast; ring

namespace Waves
variable (h : Waves A g S) {μ : Measure ℝ} [SFinite μ]
include h

theorem two_le (y) : 2 ≤ ‖S y‖ := (h.re y).ge.trans (re_le_norm _)

theorem integrable : Integrable g := h.decay.mono' h.continuous.aestronglyMeasurable <| .of_forall fun y =>
  le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_two.trans (h.two_le y)))

theorem swap (i : Integrable (fun ξ => w ξ * exp (-2 * ξ)) μ) : Integrable (fun y => g y * ∫ ξ, w ξ * exp (-S y * ξ) ∂μ) ∧
    ∫ ξ, w ξ * A ξ ∂μ = ∫ y, g y * ∫ ξ, w ξ * exp (-S y * ξ) ∂μ := by
  have := h.path
  have j : Integrable (Function.uncurry fun y ξ => g y * (w ξ * exp (-S y * ξ))) (volume.prod μ) :=
    ((h.integrable.mul_prod i).mul_bdd (g := fun p => exp ((2 - S p.1) * p.2)) (c := 1) (by fun_prop) (by simp [norm_exp, h.re])).congr <|
      .of_forall fun p => by simp only [mul_assoc, ← exp_add, Function.uncurry]; ring_nf
  simp only [h.eq, ← integral_const_mul, mul_left_comm (w _)]
  exact ⟨j.integral_prod_left, (integral_integral_swap j).symm⟩

end Waves

theorem norm_inv_sub_rho (l : 2 ≤ s.re) (t : ℝ) : ‖(s - (1 / 2 + t * I))⁻¹‖ ≤ 2 * ‖s‖ / ‖(1 / 2 + t * I : ℂ)‖ := by
  have : 1 ≤ ‖s - (1 / 2 + t * I)‖ := le_trans (by simp; linarith) (re_le_norm _)
  rw [norm_inv, le_div_iff₀ (norm_rho_pos t), inv_mul_le_iff₀ (by linarith)]
  nlinarith [norm_le_norm_add_norm_sub s (1 / 2 + t * I), re_le_norm s]

theorem summable_of_sparse (h : Sparse fun t => n t) : Summable fun t : ℝ => n t / ‖(1 / 2 + t * I : ℂ)‖ ^ 2 :=
  summable_rho (fun _ => by positivity) (by simpa using h.summable)

theorem summable_sq {n : ℝ → ℂ} (h : Sparse n) (s : ℂ) : Summable fun t : ℝ => n t / (s - 1 / 2 - t * I) ^ 2 :=
  (h.summable_mul small_sq (up s)).neg.congr fun t => by
    rw [show s - 1 / 2 - t * I = (up s - t) * I by unfold LFun.up; linear_combination (s - 1 / 2) * I_sq]; simp [mul_pow, div_eq_mul_inv]

theorem explicit (F : LFun.Formula 1 1 1 fun t => n t) (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) (p : tsupport A ⊆ Ioi 0) :
    HasSum (fun t => n t * tilde A t) ((∫ ξ, A ξ) + (∫ ξ, Real.exp ξ * A ξ) - ∫ ξ, A ξ ∂primeMeasure : ℝ) := by
  obtain ⟨g, S, h⟩ := exists_waves (A := fun ξ => A ξ * ξ⁻¹) (contDiff_iff_contDiffAt.2 fun ξ => by
    by_cases m : ξ ∈ tsupport A
    · exact d.contDiffAt.mul (contDiffAt_inv _ (p m).out.ne')
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq ((notMem_tsupport_iff_eventuallyEq.1 m).mono fun x e => by simp [e])) c.mul_right
  have e (ξ : ℝ) : max ξ 0 * (A ξ * ξ⁻¹) = A ξ := by
    by_cases z : A ξ = 0
    · simp [z]
    · have := (p (subset_tsupport _ z)).out; rw [max_eq_left this.le]; field_simp
  have key (z : ℂ) (μ : Measure ℝ) [SFinite μ] (i : Integrable (rampExponential (2 - z)) μ) :
      Integrable (fun y => g y * ∫ ξ, rampExponential (S y - z) ξ ∂μ) ∧ ∫ ξ, A ξ * exp (z * ξ) ∂μ = ∫ y, g y * ∫ ξ, rampExponential (S y - z) ξ ∂μ := by
    have r (s) (ξ : ℝ) : (max ξ 0 : ℝ) * exp (z * ξ) * exp (-s * ξ) = rampExponential (s - z) ξ := by rw [← expTestFunction_mul_exp, rampExponential]; ring
    have := h.swap (μ := μ) (w := fun ξ => (max ξ 0 : ℝ) * exp (z * ξ)) (by simpa only [r])
    simp only [r] at this
    simpa only [mul_right_comm _ (exp _), ← ofReal_mul, e] using this
  have vol (z : ℂ) (l : z.re < 2) : Integrable (fun y => g y * (S y - z)⁻¹ ^ 2) ∧ ∫ ξ, A ξ * exp (z * ξ) = ∫ y, g y * (S y - z)⁻¹ ^ 2 := by
    simpa [fun y => integral_expTestFunction (s := S y - z) (by simpa [h.re])] using key z volume (integrable_rampExponential (by simpa))
  obtain ⟨i₀, e₀⟩ := vol 0 (by simp)
  obtain ⟨i₁, e₁⟩ := vol 1 (by simp)
  obtain ⟨i₂, e₂⟩ := key 0 primeMeasure (integrable_expTestFunction_primeMeasure (by simp))
  simp only [zero_mul, exp_zero, mul_one, one_mul] at e₀ e₁ e₂
  simp only [tilde, fun t : ℝ => (vol (1 / 2 + t * I) (by norm_num)).2, ofReal_sub, ofReal_add, ← integral_complex_ofReal, ofReal_mul,
    ofReal_exp, mul_comm (exp _), e₀, e₁, e₂, ← integral_const_mul (n _ : ℂ)]
  rw [← integral_add i₀ i₁, ← integral_sub (i₀.fun_add i₁) i₂]
  have sum := summable_of_sparse F.sparse
  refine hasSum_integral sum (h.decay.const_mul 4) (fun t => ((vol (1 / 2 + t * I) (by norm_num)).1.const_mul _).1) (fun t y => ?_) fun y => ?_
  · grw [norm_mul, norm_mul, norm_pow, norm_inv_sub_rho (h.re y).ge, Complex.norm_natCast]; exact le_of_eq (by ring)
  have l : 1 < (S y).re := by simp [h.re]
  convert (summable_sq F.sparse (S y)).hasSum.mul_left (g y) using 1
  · ext t; rw [inv_pow, sub_sub]; ring
  · have := integral_expTestFunction_mul_eq_LSeries F.measurable F.bound l
    rw [F.eq _ l]
    simp only [Pi.one_apply, mul_one, sub_zero, inv_pow] at this ⊢
    rw [this]; ring

end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/EulerProduct/Laplace.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun
open scoped ContDiff Convolution
variable {b : ℕ → ℝ → ℝ} {a w : ℝ → ℂ} {d : ℝ} {r s : ℂ} {n : ℝ → ℕ}

structure Bumps (b : ℕ → ℝ → ℝ) : Prop where
  smooth (k) : ContDiff ℝ ∞ (b k)
  nonneg (k ξ) : 0 ≤ b k ξ
  one (k) : ∫ ξ, b k ξ = 1
  support (k) : tsupport (b k) ⊆ Ioc 0 (1 / (k + 1))

theorem exists_bumps : ∃ b, Bumps b := by
  let φ (k : ℕ) : ContDiffBump (1 / (k + 1) / 2 : ℝ) := ⟨1 / (k + 1) / 4, 1 / (k + 1) / 3, by positivity, by gcongr; norm_num⟩
  refine ⟨fun k => (φ k).normed volume, fun k => (φ k).contDiff_normed, fun k => (φ k).nonneg_normed, fun k => (φ k).integral_normed, fun k ξ m => ?_⟩
  rw [(φ k).tsupport_normed_eq, Real.closedBall_eq_Icc, mem_Icc] at m
  have := k.one_div_pos_of_nat (α := ℝ)
  dsimp only [φ] at m; constructor <;> linarith

namespace Bumps
variable (h : Bumps b)
include h

theorem compact (k) : HasCompactSupport (b k) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((h.support k).trans Ioc_subset_Icc_self)

theorem integrable (k) : Integrable (b k) := integrable_of_integral_eq_one (h.one k)

theorem mem {k ξ} (n : b k ξ ≠ 0) : ξ ∈ Ioc 0 1 :=
  (h.support k (subset_tsupport _ n)).imp_right (·.trans (div_le_one_of_le₀ (by simp) (by positivity)))

theorem tendsto (c : Continuous w) : Tendsto (fun k => ∫ ξ, b k ξ * w ξ) atTop (𝓝 (w 0)) := by
  simpa [convolution_lsmul] using convolution_tendsto_right (μ := volume) (φ := b) (l := atTop) (g := fun _ x => w (-x)) (x₀ := 0)
    (.of_forall h.nonneg) (.of_forall h.one) ((tendsto_const_nhds.Ioc tendsto_one_div_add_atTop_nhds_zero_nat).smallSets_mono
      (.of_forall fun k => (subset_tsupport _).trans (h.support k))) (.of_forall fun _ => by fun_prop)
    ((c.tendsto _).comp tendsto_snd.neg) tendsto_const_nhds

theorem swap (p : 0 ≤ s.re) {μ : Measure ℝ} [SFinite μ] (m : Measurable w) (i : Integrable (fun ξ => rampExponential s ξ * w ξ) μ) :
    (∀ k, Integrable fun x => rampExponential s x * ∫ ξ, b k (ξ - x) * w ξ ∂μ) ∧
    Tendsto (fun k => ∫ x, rampExponential s x * ∫ ξ, b k (ξ - x) * w ξ ∂μ) atTop (𝓝 (∫ ξ, rampExponential s ξ * w ξ ∂μ)) := by
  have le (k ξ x) : ‖rampExponential s x * (b k (ξ - x) * w ξ)‖ ≤ b k (ξ - x) * (Real.exp s.re * ‖rampExponential s ξ * w ξ‖) := by
    by_cases z : b k (ξ - x) = 0
    · simp [z]
    obtain ⟨u, v⟩ := h.mem z
    have : ‖rampExponential s x‖ ≤ ‖rampExponential s ξ‖ * Real.exp s.re := by rw [norm_rampExponential, norm_rampExponential, mul_assoc, ← Real.exp_add]; gcongr <;> nlinarith
    have q := h.nonneg k (ξ - x)
    simp only [norm_mul, Complex.norm_of_nonneg q]; grw [this]; exact le_of_eq (by ring)
  have dom (k ξ) := ((h.integrable k).comp_sub_left ξ).mul_const (Real.exp s.re * ‖rampExponential s ξ * w ξ‖)
  have total (k ξ) : ∫ x, ‖rampExponential s x * (b k (ξ - x) * w ξ)‖ ≤ Real.exp s.re * ‖rampExponential s ξ * w ξ‖ :=
    (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (dom k ξ) (.of_forall (le k ξ))).trans_eq (by
      rw [integral_mul_const, integral_sub_left_eq_self, h.one, one_mul])
  have j (k) : Integrable (Function.uncurry fun x ξ => rampExponential s x * (b k (ξ - x) * w ξ)) (volume.prod μ) := by
    have := (h.smooth k).continuous
    have m : AEStronglyMeasurable (Function.uncurry fun x ξ => rampExponential s x * (b k (ξ - x) * w ξ)) (volume.prod μ) :=
      Measurable.aestronglyMeasurable (by (have fRule := @continuous_rampExponential; fun_prop))
    exact (integrable_prod_iff' m).2 ⟨.of_forall fun ξ => (dom k ξ).mono' (Measurable.aestronglyMeasurable (by (have fRule := @continuous_rampExponential; fun_prop))) (.of_forall (le k ξ)),
      (i.norm.const_mul _).mono' m.norm.prod_swap.integral_prod_right' (.of_forall fun ξ =>
        (Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)).trans_le (total k ξ))⟩
  simp only [← integral_const_mul, integral_integral_swap (j _)]
  refine ⟨fun k => (j k).integral_prod_left, tendsto_integral_of_dominated_convergence _ (fun k => (j k).integral_prod_right.1) (i.norm.const_mul _)
    (fun k => .of_forall fun ξ => (norm_integral_le_integral_norm _).trans (total k ξ)) (.of_forall fun ξ => ?_)⟩
  convert h.tendsto (w := fun x => rampExponential s (ξ - x) * w ξ) (by (have fRule := @continuous_rampExponential; fun_prop)) using 2 with k
  · rw [← integral_sub_left_eq_self _ _ ξ]; simp [mul_left_comm]
  · simp

end Bumps

theorem Obeys.sparse (h : Obeys a d r n) : Sparse fun t => n t := by
  refine ⟨fun T => (eventually_cofinite.1 (h.summable.tendsto_cofinite_zero.eventually_lt_const (show 0 < 1 / (1 + T ^ 2) by positivity))).subset
    fun t ⟨l, ne⟩ => not_lt.2 ?_, by simpa using h.summable⟩
  rw [← sq_abs t]; gcongr; exact mod_cast Nat.pos_of_ne_zero (mod_cast ne)

theorem Obeys.formula (h : Obeys a d r n) : LFun.Formula a d r fun t => n t := by
  refine ⟨h.sparse, h.measurable, h.bound, fun s l => ?_⟩
  obtain ⟨b, B⟩ := exists_bumps
  have p := one_pos.trans l
  have vol (z : ℂ) (l : z.re < s.re) := B.swap p.le (μ := volume) (w := fun ξ => exp (z * ξ)) (by fun_prop)
    (by simpa only [expTestFunction_mul_exp] using integrable_rampExponential (s := s - z) (by simpa))
  obtain ⟨i₀, t₀⟩ := vol 0 p
  obtain ⟨i₁, t₁⟩ := vol 1 l
  obtain ⟨i₂, t₂⟩ := B.swap p.le h.measurable (integrable_expTestFunction_mul h.measurable h.bound l)
  have T := tendsto_tsum_of_dominated_convergence ((summable_sq h.sparse s).norm.mul_right (Real.exp 1))
    (fun t : ℝ => (B.tendsto (w := fun ξ => exp ((1 / 2 + t * I) * ξ)) (by fun_prop)).const_mul (n t / (s - 1 / 2 - t * I) ^ 2))
    (.of_forall fun k t => norm_mul_le_of_le le_rfl ((norm_integral_le_of_norm_le ((B.integrable k).mul_const (Real.exp 1)) (.of_forall fun ξ => by
      by_cases z : b k ξ = 0
      · simp [z]
      · exact norm_mul_le_of_le (Complex.norm_of_nonneg (B.nonneg k ξ)).le (by simp [norm_exp]; linarith [(B.mem z).2]))).trans_eq (by
      rw [integral_mul_const, B.one, one_mul])))
  refine Eq.trans (by simp) ((tendsto_nhds_unique (T.congr fun k => ?_) (((t₀.add t₁).const_mul r).sub t₂)).trans ?_)
  · rw [← integral_add (i₀ k) (i₁ k), ← integral_const_mul, ← integral_sub (((i₀ k).fun_add (i₁ k)).const_mul r) (i₂ k)]
    refine HasSum.tsum_eq (.congr_fun (hasSum_integral (F := fun t x => n t * tilde (b k) t * rampExponential (s - (1 / 2 + t * I)) x)
      (h.eq (B.smooth k) (B.compact k) fun _ m => (B.support k m).1).summable.norm (integrable_rampExponential (s := s - 1 / 2) (by simp; linarith)).norm
      (fun t => by (have fRule := @continuous_rampExponential; fun_prop)) (by simp [norm_rampExponential]) fun x => ?_) fun t => ?_)
    · obtain q | q := le_or_gt x 0
      · simp [rampExponential, q]
      convert (h.eq (φ := fun ξ => b k (ξ - x)) ((B.smooth k).comp (by fun_prop)) ((B.compact k).comp_homeomorph (.subRight x))
        ((closure_minimal (fun ξ z => (sub_pos.1 (B.mem z).1).le) isClosed_Ici).trans (Ici_subset_Ioi.2 q))).mul_left (rampExponential s x) using 1
      · ext t; rw [tilde_sub, ← expTestFunction_mul_exp]; ring
      · simp only [ofReal_add, ← integral_complex_ofReal, zero_mul, exp_zero, mul_one, one_mul, ofReal_mul, ofReal_exp, mul_comm (exp _)]; ring
    · rw [integral_const_mul, integral_expTestFunction (by simp; linarith), tilde, sub_sub]; ring
  · simp only [expTestFunction_mul_exp]
    rw [integral_expTestFunction (by simpa), integral_expTestFunction (by simpa), integral_expTestFunction_mul_eq_LSeries h.measurable h.bound l]; ring

end GaussianFoundations.Zeros.Zeta
end
end

-- Zeros/RiemannZeta/NarrowProfileEnergy.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Zeta
open Complex Filter Topology Set MeasureTheory LFun ComplexConjugate
open scoped ContDiff
variable {A : ℝ → ℝ} {g S : ℝ → ℂ} {s z : ℂ} {n : ℝ → ℕ} {x : ℝ}

theorem norm_archimedean_k2_one_sub_le (p : 0 < x) : ‖arch k2 1 x - (x⁻¹ / 2 : ℝ)‖ ≤ (x ^ 2)⁻¹ := by
  have l : (-x : ℂ).re < 0 := by simpa
  rw [show ((x⁻¹ / 2 : ℝ) : ℂ) = ∫ ξ : ℝ in Ioi 0, exp (-x * ξ) / 2 by rw [integral_div, integral_exp_mul_complex_Ioi l]; simp,
    arch, ← integral_sub (dom_k2.integrable_mul (d := 1) measurable_one (by simp) p) ((integrableOn_exp_mul_complex_Ioi l 0).div_const 2),
    ← integral_indicator measurableSet_Ioi]
  refine (norm_integral_le_of_norm_le (integrable_rampExponential (s := x) p).re (.of_forall fun ξ => ?_)).trans_eq ?_
  · rw [rampExponential_eq_indicator]
    by_cases m : ξ ∈ Ioi 0
    swap; · simp [m]
    have q := primeDensity_pos m
    have a := Real.add_one_le_exp (-2 * ξ)
    have b : (2 * ξ + 1) * Real.exp (-2 * ξ) ≤ 1 := by grw [Real.add_one_le_exp]; rw [← Real.exp_add]; simp
    simp only [indicator_of_mem m, k2, Pi.one_apply, one_mul, RCLike.re_to_complex]
    convert_to ‖(((ξ / (1 - Real.exp (-2 * ξ)) - 1 / 2) * Real.exp (-x * ξ) : ℝ) : ℂ)‖ ≤ ((ξ * Real.exp (-x * ξ) : ℝ) : ℂ).re using 2
    · push_cast; ring
    · simp
    rw [Complex.norm_of_nonneg (mul_nonneg (by rw [sub_nonneg, le_div_iff₀ q]; linarith) (Real.exp_nonneg _)), ofReal_re]
    gcongr
    rw [sub_le_iff_le_add, div_le_iff₀ q]; linarith
  · rw [integral_re (integrable_rampExponential (s := x) p), integral_expTestFunction p, one_div, ← ofReal_pow, ← ofReal_inv]; rfl

theorem norm_archimedean_k1_one_sub_le (l : 1 ≤ x) : ‖arch k1 1 x - (Real.log x / 2 : ℝ)‖ ≤ 1 - x⁻¹ := by
  have d {x : ℝ} (l : 1 ≤ x) := (hasDerivAt_archimedean_k1 (s := x) (d := 1) measurable_one (by simp) (one_pos.trans_le l)).comp_ofReal.fun_sub
    ((Real.hasDerivAt_log (x := x) (by positivity)).div_const 2).ofReal_comp
  have e {x : ℝ} (l : 1 ≤ x) := (hasDerivAt_inv (x := x) (by positivity)).const_sub 1
  exact image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := x) (fun x m => (d m.1).continuousAt.continuousWithinAt)
    (fun x m => (d m.1).hasDerivWithinAt) (by simp [arch, k1]) (fun x m => (e m.1).continuousAt.continuousWithinAt)
    (fun x m => (e m.1).hasDerivWithinAt) (fun x m => (norm_archimedean_k2_one_sub_le (one_pos.trans_le m.1)).trans (by simp)) ⟨l, le_rfl⟩

theorem poles_near (F : LFun.Formula 1 1 1 fun t => n t) :
    ∃ C ≥ 0, ∀ s : ℂ, 2 ≤ s.re → ‖poles (fun t => n t) (up s) * -I - (Real.log s.re / 2 : ℝ)‖ ≤ C + 4 * (‖s‖ / s.re) := by
  obtain ⟨B, e⟩ := F.first
  obtain ⟨L, sum⟩ := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (logCoeff 1)) (s := (2 : ℝ))
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact abscissa_lt F.bound (by simp))).norm
  refine ⟨1 + 1 + |L| + 1 + ‖B‖, by positivity, fun s l => ?_⟩
  have inv {s : ℂ} (l : 1 ≤ s.re) : ‖s⁻¹‖ ≤ 1 := norm_inv s ▸ inv_le_one_of_one_le₀ (l.trans (re_le_norm s))
  have := (convex_halfSpace_re_ge s.re).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 1 / (s.re / 2)) (x := (s.re : ℂ)) (y := s)
    (fun z (m : s.re ≤ z.re) => (hasDerivAt_archimedean_k1 F.measurable F.bound (by linarith)).hasDerivWithinAt)
    (fun z (m : s.re ≤ z.re) => (norm_archimedean_k2_le F.bound (by linarith)).trans (by gcongr; linarith)) (le_refl s.re) (le_refl s.re)
  grw [norm_sub_le s, norm_real, Real.norm_eq_abs, abs_re_le_norm] at this
  refine le_trans (le_of_eq (congrArg _ ?_)) (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_add_le_of_le
    (inv (s := s) (by linarith)) (inv (s := s - 1) (by simp; linarith)))
    ((tsum_of_norm_bounded sum (LSeries.norm_term_le_of_re_le_re _ l)).trans (le_abs_self L)))
    ((norm_archimedean_k1_one_sub_le (x := s.re) (by linarith)).trans (sub_le_self _ (by positivity)))) le_rfl) (this.trans_eq (by ring)))
  rw [e s (by linarith), LSeries]; ring

theorem pole_eq (t : ℝ) (s : ℂ) : pole t (up s) * -I = (s - (1 / 2 + t * I))⁻¹ - (t⁻¹ : ℝ) * I := by
  rw [pole, show up s - t = -I * (s - (1 / 2 + t * I)) by unfold LFun.up; linear_combination -t * I_sq, add_mul, mul_inv_rev,
    inv_mul_cancel_right₀ (by simp)]
  simp [sub_eq_add_neg]

theorem pole_le (h : Sparse fun t => n t) : ∃ u : ℝ → ℝ, Summable u ∧ ∀ s : ℂ, 2 ≤ s.re → ∀ t, ‖n t * (pole t (up s) * -I)‖ ≤ u t * ‖s‖ ^ 2 := by
  refine ⟨_, ((h.summable_mul small_pole (up 2)).mul_right (-I)).norm.add ((summable_of_sparse h).mul_right 16), fun s l t => ?_⟩
  have two := l.trans (re_le_norm s)
  rw [show n t * (pole t (up s) * -I) = n t * pole t (up 2) * -I + n t * ((s - (1 / 2 + t * I))⁻¹ - (2 - (1 / 2 + t * I))⁻¹) by
    rw [mul_assoc, pole_eq, pole_eq]; ring, inv_sub_inv' (ne_zero_of_re_pos (by simp; linarith)) (ne_zero_of_re_pos (by norm_num)),
    sub_sub_sub_cancel_right, add_mul]
  refine norm_add_le_of_le (le_mul_of_one_le_right (norm_nonneg _) (by nlinarith)) ((norm_mul_le_of_le (Complex.norm_natCast _).le
    (norm_mul_le_of_le (norm_mul_le_of_le (norm_inv_sub_rho l t) (norm_sub_le_of_le (r₁ := ‖s‖) (by simpa) le_rfl))
    (norm_inv_sub_rho le_rfl t))).trans_eq (by rw [Complex.norm_two]; ring))

def lap (A : ℝ → ℝ) (z : ℂ) : ℂ := ∫ ξ : ℝ, A ξ * exp (z * ξ)

theorem integrable_lap (a : Continuous A) (c : HasCompactSupport A) (z : ℂ) : Integrable fun ξ : ℝ => A ξ * exp (z * ξ) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (c.comp_left ofReal_zero).mul_right

theorem continuous_lap (a : Continuous A) (c : HasCompactSupport A) : Continuous (lap A) :=
  continuousOn_univ.1 <| continuousOn_integral_of_compact_support c (by fun_prop) fun _ _ _ m => by simp [image_eq_zero_of_notMem_tsupport m]

theorem lap_bound (a : Continuous A) (c : HasCompactSupport A) (b : ℝ) : ∃ K ≥ 0, ∀ z : ℂ, |z.re| ≤ b → ‖lap A z‖ ≤ K := by
  refine ⟨∫ ξ, ‖A ξ‖ * Real.exp (b * |ξ|), by positivity, fun z l => norm_integral_le_of_norm_le
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) c.norm.mul_right) (.of_forall fun ξ => norm_mul_le_of_le (by simp) ?_)⟩
  grw [← l, ← abs_mul, ← le_abs_self]; simp [norm_exp]

theorem lap_ofReal (x : ℝ) : lap A x = (∫ ξ, A ξ * Real.exp (x * ξ) : ℝ) := by simp [lap, ← integral_complex_ofReal]

theorem lap_div {r : ℝ} (p : 0 < r) : lap (fun ξ => A (ξ / r)) z = r * lap A (r * z) := by
  have : (r : ℂ) ≠ 0 := by simpa using p.ne'
  convert Measure.integral_comp_div (fun ξ : ℝ => A ξ * exp (r * z * ξ)) r using 1
  · unfold lap; congr 1; ext ξ; push_cast; field_simp
  · simp [abs_of_pos p, lap]

theorem norm_integral_sq {f : ℝ → ℂ} (i : Integrable f) : ‖∫ ξ, f ξ‖ ^ 2 = 2 * (∫ σ, conj (f σ) * ∫ ξ in Ioi σ, f ξ).re := by
  let k (p : ℝ × ℝ) := conj (f p.1) * f p.2
  have j : Integrable k (volume.prod volume) := (conjCLE.toContinuousLinearMap.integrable_comp i).mul_prod i
  have m : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := measurableSet_lt measurable_fst measurable_snd
  have a : ∫ p in {p | p.1 < p.2}, k p ∂volume.prod volume = ∫ σ, conj (f σ) * ∫ ξ in Ioi σ, f ξ := by
    rw [← integral_indicator m, integral_prod _ (j.indicator m)]
    congr 1; ext σ; rw [← integral_const_mul, ← integral_indicator measurableSet_Ioi]; rfl
  have b : ∫ p in {p | p.1 < p.2}ᶜ, k p ∂volume.prod volume = conj (∫ σ, conj (f σ) * ∫ ξ in Ioi σ, f ξ) := by
    rw [← integral_indicator m.compl, integral_prod_symm _ (j.indicator m.compl), ← integral_conj]
    congr 1; ext σ
    rw [← integral_Ici_eq_integral_Ioi, ← integral_const_mul, ← integral_conj, ← integral_indicator measurableSet_Ici]
    simp [indicator_apply, k, mul_comm]
  have := integral_add_compl m j
  rw [a, b, integral_prod_mul (fun σ => conj (f σ)) f, integral_conj, conj_mul', add_conj] at this
  exact mod_cast this.symm

theorem Waves.norm_sq (h : Waves A g S) (a : Continuous A) (c : HasCompactSupport A) (l : z.re < 2) :
    Integrable (fun y => g y * lap A ((2 * z.re : ℝ) - S y) * (S y - z)⁻¹) ∧
    ‖lap A z‖ ^ 2 = 2 * (∫ y, g y * lap A ((2 * z.re : ℝ) - S y) * (S y - z)⁻¹).re := by
  have := h.path
  have j : Integrable (Function.uncurry fun (y σ : ℝ) => g y * (A σ * exp (((2 * z.re : ℝ) - S y) * σ)) * (S y - z)⁻¹) (volume.prod volume) := by
    refine (((h.integrable.mul_prod (integrable_lap a c ((2 * z.re : ℝ) - 2))).mul_bdd (g := fun p => exp ((2 - S p.1) * p.2)) (c := 1) (by fun_prop)
      (by simp [norm_exp, h.re])).mul_bdd (g := fun p => (S p.1 - z)⁻¹) (c := (2 - z.re)⁻¹) (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p => ?_)).congr (.of_forall fun p => congrArg (· * _) ?_)
    · rw [norm_inv]; exact inv_anti₀ (by linarith) (by simpa [h.re] using re_le_norm (S p.1 - z))
    · simp only [mul_assoc, ← exp_add]; congr 3; ring
  simp only [lap, ← integral_const_mul, ← integral_mul_const]
  refine ⟨j.integral_prod_left, ?_⟩
  rw [norm_integral_sq (integrable_lap a c z), integral_integral_swap j]
  congr 3; ext σ
  have := h.swap (μ := volume.restrict (Ioi σ)) (w := fun ξ => exp (z * ξ))
  simp only [← exp_add, ← add_mul, mul_comm (exp _) (A _ : ℂ)] at this
  rw [(this (integrableOn_exp_mul_complex_Ioi (by simpa) σ)).2, ← integral_const_mul]
  congr 1; ext y
  rw [integral_exp_mul_complex_Ioi (by simpa [h.re]), ← add_conj, ← neg_sub z, inv_neg]
  simp only [map_mul, ← exp_conj, conj_ofReal, sub_eq_add_neg, add_mul, exp_add]; ring

theorem narrow_le (F : LFun.Formula 1 1 1 fun t => n t) (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) : ∃ C, ∀ r ∈ Ioo (0 : ℝ) 1,
    ∑' t, n t * ‖tilde (fun ξ => A (ξ / r)) t‖ ^ 2 ≤ r * ((lap (A * A) r).re * Real.log (2 / r) + C) := by
  obtain ⟨g, S, h⟩ := exists_waves d c
  obtain ⟨K, K₀, bound⟩ := lap_bound d.continuous c 2
  obtain ⟨C, C₀, near⟩ := poles_near F
  obtain ⟨u, sum, le⟩ := pole_le F.sparse
  refine ⟨2 * ∫ y, K * (C + 1) * (‖g y‖ * ‖S y‖ ^ 2), fun r ⟨p, l⟩ => ?_⟩
  have r₀ : (r : ℂ) ≠ 0 := by simpa using p.ne'
  let k (y) := g y * lap A (r - S y)
  have small (y) : ‖k y‖ ≤ ‖g y‖ * K := norm_mul_le_of_le le_rfl (bound _ (by simp [h.re, abs_le]; constructor <;> linarith))
  have far (y) : 2 ≤ (S y / r).re := by rw [div_ofReal_re, h.re]; exact le_div_self zero_le_two p l.le
  obtain ⟨i, total⟩ : Integrable k ∧ lap (A * A) r = ∫ y, k y := by
    have := h.swap (μ := volume) (w := fun ξ => A ξ * exp (r * ξ))
    simp only [mul_assoc, ← exp_add, ← add_mul, mul_comm (exp _) (A _ : ℂ)] at this
    simpa only [lap, k, Pi.mul_apply, ofReal_mul, mul_assoc, sub_eq_add_neg] using this (integrable_lap d.continuous c _)
  have term (t : ℝ) : Integrable (fun y => k y * (pole t (up (S y / r)) * -I)) ∧
      ‖tilde (fun ξ => A (ξ / r)) t‖ ^ 2 = 2 * r * (∫ y, k y * (pole t (up (S y / r)) * -I)).re := by
    have := h.norm_sq d.continuous c (z := r * (1 / 2 + t * I)) (by simp; linarith)
    rw [show 2 * (r * (1 / 2 + t * I)).re = r by simp; ring] at this
    have e (y) : k y * (pole t (up (S y / r)) * -I) = r * (k y * (S y - r * (1 / 2 + t * I))⁻¹) - k y * ((t⁻¹ : ℝ) * I) := by
      rw [pole_eq, div_sub' r₀, inv_div]; ring
    simp only [e]
    refine ⟨(this.1.const_mul _).sub (i.mul_const _), ?_⟩
    rw [integral_sub (this.1.const_mul _) (i.mul_const _), integral_const_mul, integral_mul_const, ← total, lap_ofReal,
      show tilde _ t = _ from lap_div p, norm_mul, mul_pow, this.2]
    simp; ring
  have H : HasSum (fun t => ∫ y, k y * (n t * (pole t (up (S y / r)) * -I))) (∫ y, k y * (poles (fun t => n t) (up (S y / r)) * -I)) := by
    refine hasSum_integral sum (h.decay.const_mul (K / ‖(r : ℂ)‖ ^ 2))
      (fun t => by simpa only [mul_left_comm (k _) (n t : ℂ)] using ((term t).1.const_mul (n t)).1)
      (fun t y => (norm_mul_le_of_le (small y) (le _ (far y) t)).trans_eq (by rw [norm_div]; ring)) fun y => .mul_left _ ?_
    simpa only [mul_assoc, poles] using (F.sparse.summable_mul small_pole (up (S y / r))).hasSum.mul_right (-I)
  let E (y) := k y * (poles (fun t => n t) (up (S y / r)) * -I - (Real.log (2 / r) / 2 : ℝ))
  have b (y) : ‖E y‖ ≤ K * (C + 1) * (‖g y‖ * ‖S y‖ ^ 2) := by
    have := near _ (far y)
    rw [div_ofReal_re, h.re, norm_div, Complex.norm_of_nonneg p.le, div_div_div_cancel_right₀ p.ne'] at this
    have two := h.two_le y
    exact (norm_mul_le_of_le (small y) (this.trans (show _ ≤ (C + 1) * ‖S y‖ ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖S y‖ ^ 2 by nlinarith) C₀]))).trans_eq (by ring)
  have cont : Continuous fun y => poles (fun t => n t) (up (S y / r)) := continuous_iff_continuousAt.2 fun y =>
    (F.sparse.hasDerivAt_poles (up_im' (one_lt_two.trans_le (far y)))).continuousAt.comp (f := fun y => up (S y / r)) (by
      have := h.path; unfold LFun.up; fun_prop)
  have j : Integrable E := (h.decay.const_mul _).mono' (i.1.mul ((cont.mul_const _).sub continuous_const).aestronglyMeasurable) (.of_forall b)
  rw [show (fun y => k y * (poles (fun t => n t) (up (S y / r)) * -I)) = fun y => k y * (Real.log (2 / r) / 2 : ℝ) + E y by ext; simp only [E]; ring,
    integral_add (i.mul_const _) j, integral_mul_const, ← total] at H
  rw [(((hasSum_re H).mul_left (2 * r)).congr_fun fun t => ?_).tsum_eq]
  · grw [add_re, re_mul_ofReal, re_le_norm (integral _ _), norm_integral_le_of_norm_le (h.decay.const_mul _) (.of_forall b)]
    exact le_of_eq (by ring)
  · simp only [mul_left_comm (k _) (n t : ℂ), integral_const_mul, (term t).2]
    rw [← ofReal_natCast, re_ofReal_mul]; ring

theorem narrow (F : LFun.Formula 1 1 1 fun t => n t) (d : ContDiff ℝ ∞ A) (c : HasCompactSupport A) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∑' t, n t * ‖tilde (fun ξ => A (ξ / r)) t‖ ^ 2 ≤ Real.log r⁻¹ * r * ((∫ ξ, A ξ ^ 2) + ε) := by
  obtain ⟨C, le⟩ := narrow_le F d c
  have L := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have J : Tendsto (fun r : ℝ => (lap (A * A) r).re) (𝓝[>] 0) (𝓝 (∫ ξ, A ξ ^ 2)) := tendsto_nhdsWithin_of_tendsto_nhds <|
    (continuous_re.comp ((continuous_lap (d.continuous.mul d.continuous) c.mul_right).comp continuous_ofReal)).tendsto' _ _ (by
      simp only [Function.comp, lap_ofReal]; simp [sq])
  filter_upwards [Ioo_mem_nhdsGT one_pos, L.eventually_gt_atTop 0,
    (J.add (((J.mul_const (Real.log 2)).add_const C).div_atTop L)).eventually_le_const (add_lt_add_right p _)] with r m q l
  have := m.1
  simp only [Function.comp] at q l
  grw [le r m, ← l, div_eq_mul_inv 2, Real.log_mul two_ne_zero (by positivity)]
  generalize Real.log r⁻¹ = x at q
  exact le_of_eq (by field_simp; ring)

end GaussianFoundations.Zeros.Zeta
end
end

-- SlidingFunctions/Consequences/ZeroCount.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Complex Filter Topology Set Zeros Zeros.LFun
variable {a : ℝ → ℂ} {d : ℝ} {r : ℂ} {n : ℝ → ℕ}

theorem dist_arch_le (m : Measurable a) (b : ∀ ξ, ‖a ξ‖ ≤ d) (k : ℕ) {x : ℝ} {u v : ℂ} (one : 1 ≤ x) (hu : 1 / 2 + x ≤ u.re) (hv : 1 / 2 + x ≤ v.re)
    (l : dist u v ≤ 2 ^ k * x) : dist (arch k1 a u) (arch k1 a v) ≤ (4 * k + 2) * d := by
  have := (norm_nonneg _).trans (b 0)
  have step {x : ℝ} {u v : ℂ} (one : 1 ≤ x) (hu : 1 / 2 + x ≤ u.re) (hv : 1 / 2 + x ≤ v.re) (l : dist u v ≤ x) :
      dist (arch k1 a u) (arch k1 a v) ≤ 2 * d := by
    rw [dist_eq_norm] at *
    grw [(convex_halfSpace_re_ge (1 / 2 + x)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := d / (x / 2)) (f := arch k1 a)
      (fun (s : ℂ) (h : _ ≤ s.re) => (hasDerivAt_archimedean_k1 m b (by linarith)).hasDerivWithinAt)
      (fun (s : ℂ) (h : _ ≤ s.re) => (norm_archimedean_k2_le b (by linarith)).trans (by gcongr; linarith)) hv hu, l]
    exact le_of_eq (by field_simp)
  induction k generalizing x u v with
  | zero => simpa using step one hu hv (by simpa using l)
  | succ k ih =>
    have side {u : ℂ} (h : 1 / 2 + x ≤ u.re) := step (v := u + x) one h (by simp; linarith) (by simp [abs_of_pos (one_pos.trans_le one)])
    grw [dist_triangle4 _ (arch k1 a (u + x)) (arch k1 a (v + x)), side hu, dist_comm _ (arch k1 a v), side hv,
      ih (x := 2 * x) (by linarith) (by simp; linarith) (by simp; linarith) (by simpa [pow_succ, mul_assoc] using l)]
    push_cast; linarith

theorem hasSum_poles (h : Sparse fun t => n t) (x t : ℝ) :
    HasSum (fun γ => n γ * (x / (x ^ 2 + (γ - t) ^ 2))) (poles (fun γ => n γ) (Zeros.LFun.up ((1 / 2 + x : ℝ) + t * I)) * -I).re :=
  (hasSum_re ((h.summable_mul small_pole _).hasSum.mul_right (-I))).congr_fun fun γ => by simp [pole, Zeros.LFun.up, normSq_apply]; left; ring

theorem exists_count (h : Zeta.Obeys a d r n) : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), ∑ γ ∈ s, n γ / (1 + (γ - t) ^ 2) ≤ C * Real.log (2 + |t|) := by
  obtain ⟨B, e⟩ := h.formula.first
  have := (norm_nonneg _).trans (h.bound 0)
  obtain ⟨L, sum⟩ := (LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := LSeries.logMul (logCoeff a)) (s := (1 / 2 + 1 : ℝ))
    (by rw [LSeries.abscissaOfAbsConv_logMul]; exact abscissa_lt h.bound (by norm_num))).norm
  have := sum.nonneg fun _ => norm_nonneg _
  have two := Real.log_pos one_lt_two
  set C := ‖r‖ * (2 + 2) + L + ‖arch k1 a (1 / 2 + 1 : ℝ)‖ + ‖B‖ + 6 * d with hC
  refine ⟨(C + 4 * d) / Real.log 2, fun t s => ?_⟩
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (x := 2 + |t|) (by linarith [abs_nonneg t]) one_lt_two
  have inv {y : ℂ} (l : 2⁻¹ ≤ y.re) : ‖y⁻¹‖ ≤ 2 := by rw [norm_inv]; exact inv_le_of_inv_le₀ two_pos (l.trans (re_le_norm y))
  have near := dist_arch_le h.measurable h.bound (k + 1) (u := (1 / 2 + 1 : ℝ) + t * I) (v := (1 / 2 + 1 : ℝ)) le_rfl (by simp) (by simp) (by simp; linarith)
  have le := (sum_le_hasSum s (fun _ _ => by positivity) (hasSum_poles h.sparse 1 t)).trans (re_le_norm _)
  rw [e _ (by simp)] at le
  replace le := le.trans (norm_add_le_of_le (norm_add_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le le_rfl (norm_add_le_of_le (inv (by simp)) (inv (by simp))))
    (tsum_of_norm_bounded sum (LSeries.norm_term_le_of_re_le_re _ (by simp)))) (norm_le_norm_add_const_of_dist_le near)) le_rfl)
  have l₁ : 1 ≤ Real.log (2 + |t|) / Real.log 2 := (one_le_div two).2 (by gcongr; simp)
  have l₂ : k ≤ Real.log (2 + |t|) / Real.log 2 := by rw [le_div_iff₀ two, ← Real.log_pow]; gcongr
  simp only [one_pow, mul_one_div, Nat.cast_succ] at le
  rw [div_mul_comm]
  nlinarith [show 0 ≤ C by positivity]

theorem count_le (h : Zeta.Obeys a d r n) : ∃ C, ∀ (t : ℝ) (s : Finset ℝ), (∀ γ ∈ s, |γ - t| ≤ 1) → ∑ γ ∈ s, (n γ : ℝ) ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, le⟩ := exists_count h
  refine ⟨2 * C, fun t s near => ?_⟩
  grw [mul_assoc, ← le t s, Finset.mul_sum]
  gcongr with γ m
  grw [(sq_le_one_iff_abs_le_one _).2 (near γ m)]; linarith

theorem exists_log_sq (h : Zeta.Obeys a d r n) : ∃ C, ∀ (K : ℕ) (s : Finset ℝ), ∑ γ ∈ s, n γ / ((1 + |γ|) * (1 + |γ| / 2 ^ K)) ≤ C * (K + 1) ^ 2 := by
  obtain ⟨C, le⟩ := h.formula.norm_poles_le
  have := (norm_nonneg _).trans (h.bound 0)
  refine ⟨5 * (|C| + 2 * d), fun K s => ?_⟩
  have term (γ : ℝ) : ((1 + |γ|) * (1 + |γ| / 2 ^ K))⁻¹ ≤ ∑ k ∈ .Iic K, 5 * (2 ^ k / ((2 ^ k) ^ 2 + γ ^ 2)) := by
    obtain ⟨k, m, l⟩ : ∃ k ≤ K, (2 ^ k) ^ 2 + |γ| ^ 2 ≤ 5 * 2 ^ k * ((1 + |γ|) * (1 + |γ| / 2 ^ K)) := by
      have p := abs_nonneg γ
      have q : 0 ≤ |γ| / 2 ^ K := by positivity
      obtain l | l := le_total |γ| 1
      · exact ⟨0, K.zero_le, by grw [← q]; norm_num [-sq_abs]; nlinarith⟩
      obtain ⟨k, lo, hi⟩ := exists_nat_pow_near l one_lt_two
      obtain m | m := le_total k K
      · exact ⟨k, m, by grw [← q]; rw [pow_succ] at hi; nlinarith [pow_pos (two_pos (α := ℝ)) k]⟩
      · grw [← m] at lo
        · exact ⟨K, le_rfl, by field_simp; nlinarith [pow_pos (two_pos (α := ℝ)) K]⟩
        · norm_num
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_Iic.2 m))
    rw [← mul_div_assoc, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; simpa using l
  calc (_ : ℝ) ≤ ∑ γ ∈ s, (n γ : ℝ) * ∑ k ∈ .Iic K, 5 * (2 ^ k / ((2 ^ k) ^ 2 + γ ^ 2)) := by gcongr with γ; grw [← term]; rfl
    _ = ∑ k ∈ .Iic K, 5 * ∑ γ ∈ s, n γ * (2 ^ k / ((2 ^ k) ^ 2 + (γ - 0) ^ 2)) := by
      simp only [Finset.mul_sum, sub_zero, mul_left_comm (5 : ℝ)]; exact Finset.sum_comm
    _ ≤ ∑ k ∈ .Iic K, 5 * ((|C| + 2 * d) * (K + 1)) := by
      gcongr with k m
      grw [sum_le_hasSum s (fun _ _ => by positivity) (hasSum_poles h.sparse (2 ^ k) 0), re_le_norm, ofReal_zero, zero_mul, add_zero, le, Finset.mem_Iic.1 m]
      nlinarith [le_abs_self C, show 0 ≤ |C| * K by positivity]
    _ = _ := by simp; ring

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- SlidingFunctions/Consequences/PrimesErrorTerm.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Filter Topology Set MeasureTheory Real Asymptotics Zeros Zeros.Zeta
open Complex (I)
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg)
open scoped ContDiff
variable {f : ℝ → ℝ} {a : ℝ → ℂ} {d X h : ℝ} {r : ℂ} {n : ℝ → ℕ}

def laplace (f : ℝ → ℝ) (w : ℂ) : ℂ := ∫ ξ, f ξ * Complex.exp (w * ξ)

theorem integrable_laplace (c : Continuous f) (k : HasCompactSupport f) (w : ℂ) : Integrable fun ξ => f ξ * Complex.exp (w * ξ) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) (k.comp_left Complex.ofReal_zero).mul_right

theorem laplace_deriv (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) (w : ℂ) : w * laplace f w = -laplace (deriv f) w := by
  have i := integrable_laplace s.continuous k w
  rw [laplace, laplace, ← integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun ξ => (f ξ : ℂ)) (v' := fun ξ => w * Complex.exp (w * ξ))
    (fun ξ _ => (s.differentiable (by simp) ξ).hasDerivAt.ofReal_comp)
    (fun ξ _ => by simpa [mul_comm] using ((hasDerivAt_id ξ).ofReal_comp.const_mul w).cexp)
    (by simpa [Pi.mul_def, mul_left_comm] using i.const_mul w) (integrable_laplace (s.continuous_deriv (by simp)) k.deriv w) i, ← integral_const_mul]
  simp only [mul_left_comm]

theorem exists_laplace_le (s : ContDiff ℝ ∞ f) (k : HasCompactSupport f) : ∃ C, ∀ w : ℂ, |w.re| ≤ 1 → ‖laplace f w‖ ≤ C / (1 + |w.im|) := by
  have le {f : ℝ → ℝ} (c : Continuous f) (k : HasCompactSupport f) {w : ℂ} (l : |w.re| ≤ 1) : ‖laplace f w‖ ≤ ∫ ξ, ‖f ξ‖ * exp |ξ| :=
    norm_integral_le_of_norm_le (Continuous.integrable_of_hasCompactSupport (by fun_prop) k.norm.mul_right) (.of_forall fun ξ => by
      grw [norm_mul, Complex.norm_real, Complex.norm_exp, Complex.re_mul_ofReal, le_abs_self (w.re * ξ), abs_mul, l, one_mul])
  refine ⟨(∫ ξ, ‖f ξ‖ * exp |ξ|) + ∫ ξ, ‖deriv f ξ‖ * exp |ξ|, fun w l => (le_div_iff₀' (by positivity)).2 ?_⟩
  grw [← le s.continuous k l, ← le (s.continuous_deriv (by simp)) k.deriv l, ← norm_neg (laplace (deriv f) w), ← laplace_deriv s k, norm_mul,
    Complex.abs_im_le_norm, one_add_mul]

theorem laplace_scale (f : ℝ → ℝ) (p : 0 < h) (X : ℝ) (w : ℂ) : laplace (fun ξ => f ((ξ - X) / h) / h) w = Complex.exp (w * X) * laplace f (h * w) := by
  rw [laplace, laplace, ← integral_const_mul, ← integral_add_right_eq_self _ X, ← inv_smul_smul₀ (abs_pos.2 p.ne').ne' (∫ _, Complex.exp _ * _),
    ← Measure.integral_comp_div, ← integral_smul]
  have : (h : ℂ) ≠ 0 := mod_cast p.ne'
  congr 1; ext ξ; simp [abs_of_pos p, mul_add, Complex.exp_add]; field_simp

def cutoff (X h ξ : ℝ) : ℝ := smoothTransition ((ξ - 1) / 1) - smoothTransition ((ξ - X) / h)

theorem contDiff_cutoff : ContDiff ℝ ∞ (cutoff X h) := by unfold cutoff; fun_prop

theorem cutoff_of_le (p : 0 < h) {ξ} (l : ξ ≤ X) : cutoff X h ξ = smoothTransition (ξ - 1) := by
  simpa [cutoff] using div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) p.le

theorem cutoff_mem (p : 0 < h) (big : 2 ≤ X) (ξ) : cutoff X h ξ ∈ Icc 0 1 ∧ (ξ ∉ Icc 1 (X + h) → cutoff X h ξ = 0) := by
  obtain l | l := le_total ξ X
  · simp only [cutoff_of_le p l, mem_Icc, smoothTransition.nonneg, smoothTransition.le_one, smoothTransition.zero_iff_nonpos]; grind
  · rw [cutoff, smoothTransition.one_of_one_le (x := _ / 1) (by linarith)]
    exact ⟨by simp [smoothTransition.nonneg, smoothTransition.le_one], fun n => by rw [smoothTransition.one_of_one_le ((one_le_div p).2 (by grind)), sub_self]⟩

theorem tsupport_cutoff (p : 0 < h) (big : 2 ≤ X) : tsupport (cutoff X h) ⊆ Icc 1 (X + h) :=
  closure_minimal (Function.support_subset_iff'.2 fun ξ => (cutoff_mem p big ξ).2) isClosed_Icc

theorem compact_cutoff (p : 0 < h) (big : 2 ≤ X) : HasCompactSupport (cutoff X h) := .intro isCompact_Icc fun ξ => (cutoff_mem p big ξ).2

theorem exists_tilde_le : ∃ C ≥ 0, ∀ X ≥ 2, ∀ h ∈ Ioc (0 : ℝ) 1, ∀ t, ‖tilde (cutoff X h) t‖ ≤ C * exp (X / 2) / ((1 + |t|) * (1 + |t| * h)) := by
  have s : ContDiff ℝ ∞ (deriv smoothTransition) := (contDiff_infty_iff_deriv.1 smoothTransition.contDiff).2
  have k : HasCompactSupport (deriv smoothTransition) := .intro (isCompact_Icc (a := 0) (b := 1)) fun ξ n => by
    obtain l | l : ξ < 0 ∨ 1 < ξ := by grind
    exacts [(EventuallyEq.deriv_eq ((eventually_le_nhds l).mono fun _ => smoothTransition.zero_of_nonpos)).trans (deriv_const ..),
      (EventuallyEq.deriv_eq ((eventually_ge_nhds l).mono fun _ => smoothTransition.one_of_one_le)).trans (deriv_const ..)]
  obtain ⟨C, le⟩ := exists_laplace_le s k
  have C₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (le 0 (by simp))
  refine ⟨6 * C, by positivity, fun X big h ⟨p, l⟩ t => ?_⟩
  have i (X) {h} (p : 0 < h) := integrable_laplace (f := fun ξ => deriv smoothTransition ((ξ - X) / h) / h) (by have := s.continuous; fun_prop)
    (k.comp_homeomorph ((Homeomorph.subRight X).trans (.mulRight₀ h⁻¹ (by positivity)))).mul_right (1 / 2 + t * I)
  have D (X h ξ) : HasDerivAt (fun ξ => smoothTransition ((ξ - X) / h)) (deriv smoothTransition ((ξ - X) / h) / h) ξ :=
    (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp ξ (((hasDerivAt_id ξ).sub_const X).div_const h)).congr_deriv (mul_one_div ..)
  have e := laplace_deriv contDiff_cutoff (compact_cutoff p big) (1 / 2 + t * I)
  rw [show deriv (cutoff X h) = _ from deriv_eq fun ξ => (D 1 1 ξ).sub (D X h ξ)] at e
  conv at e => rhs; simp only [laplace, Complex.ofReal_sub, sub_mul]; rw [integral_sub (i 1 one_pos) (i X p), ← laplace, ← laplace]
  have bound {Y g : ℝ} (y : Y ≤ X) (lo : h ≤ g) (hi : g ≤ 1) :
      ‖laplace (fun ξ => deriv smoothTransition ((ξ - Y) / g) / g) (1 / 2 + t * I)‖ ≤ exp (X / 2) * (C / (1 + |t| * h)) := by
    have q := p.trans_le lo
    grw [laplace_scale _ q, norm_mul, Complex.norm_exp, le _ (by simp [abs_of_pos q]; linarith)]
    gcongr exp ?_ * (C / (1 + ?_))
    · simp; linarith
    · simp [abs_of_pos q, mul_comm g]; gcongr
  have big : (1 + |t|) / 3 ≤ ‖(1 / 2 + t * I : ℂ)‖ := by
    have a := Complex.re_le_norm (1 / 2 + t * I); have b := Complex.abs_im_le_norm (1 / 2 + t * I); simp at a b ⊢; linarith
  have := (congrArg norm e).trans_le ((norm_neg _).trans_le (norm_sub_le_of_le (bound (by linarith) l le_rfl) (bound le_rfl le_rfl l)))
  grw [norm_mul, ← big, ← le_div_iff₀' (by positivity)] at this
  exact this.trans_eq (by field_simp; ring)

def error (x : ℝ) : ℝ := √x * log x ^ 2

theorem exists_sum_le (o : Obeys a d r n) : ∃ C, ∀ m : ℕ, 2 ≤ log m →
    ‖∑ q ∈ .Ioc 0 m, vonMangoldt q • (smoothTransition (log q - 1) * a (log q)) - r * m‖ ≤ C * error m := by
  obtain ⟨A, A₀, small⟩ := exists_tilde_le
  obtain ⟨B, few⟩ := exists_log_sq o
  have B₀ : 0 ≤ B := by simpa using few 0 ∅
  have d₀ := (norm_nonneg _).trans (o.bound 0)
  have dens := primeDensity_pos one_pos
  refine ⟨‖r‖ * (2 + exp 2) + A * B * 36 + (1 - exp (-2 * 1))⁻¹ * d * 2, fun m big => ?_⟩
  have m₂ : (2 : ℝ) ≤ m := big.trans (log_le_self m.cast_nonneg)
  have m₀ : (0 : ℝ) < m := by linarith
  have err : log m ≤ error m := by grw [error, ← one_le_sqrt.2 (by linarith : (1 : ℝ) ≤ m)]; nlinarith
  obtain ⟨K, lo, hi⟩ : ∃ K : ℕ, (m + 1 : ℝ) ≤ 2 ^ K ∧ K + 1 ≤ 6 * log m := by
    obtain ⟨K, lo, hi⟩ := exists_nat_pow_near (by linarith : (1 : ℝ) ≤ m) one_lt_two
    have := (log_pow ..).ge.trans (log_le_log (by positivity) lo)
    exact ⟨K + 2, by rw [pow_succ]; linarith, by push_cast; nlinarith [log_two_gt_d9, K.cast_nonneg (α := ℝ)]⟩
  set h : ℝ := (2 ^ K)⁻¹ with hh
  have p : 0 < h := by positivity
  have h₁ : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have gap : log m + h ≤ log (m + 1) := by
    grw [← le_sub_iff_add_le', ← log_div (by positivity) m₀.ne', ← one_sub_inv_le_log_of_pos (by positivity), hh, ← lo]; exact le_of_eq (by field_simp; ring)
  have mem := cutoff_mem p big
  have k := compact_cutoff p big
  have c := (contDiff_cutoff (X := log m) (h := h)).continuous
  have sum := o.eq contDiff_cutoff k fun ξ m => one_pos.trans_le (tsupport_cutoff p big m).1
  have zeros := le_of_tendsto' (b := A * B * 36 * error m) (Tendsto.norm sum) fun s => by
    refine (norm_sum_le_of_le s (n := fun t => A * exp (log m / 2) * (n t / ((1 + |t|) * (1 + |t| / 2 ^ K)))) fun t _ => ?_).trans ?_
    · grw [norm_mul, small _ big h ⟨p, h₁⟩, Complex.norm_natCast]; exact le_of_eq (by rw [hh]; ring)
    · grw [← Finset.mul_sum, few, hi, exp_half, exp_log m₀, error]; exact le_of_eq (by ring)
  have upper {g : ℝ → ℝ} (c : Continuous g) (n : ∀ ξ, 0 ≤ g ξ) : ∫ ξ, g ξ * cutoff (log m) h ξ ≤ ∫ ξ in 1..log m + h, g ξ := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ m => mul_eq_zero_of_right (g ξ) ((mem ξ).2 m)]
    exact integral_mono (Continuous.integrableOn_Icc (by fun_prop)) c.integrableOn_Icc fun ξ => mul_le_of_le_one_right (n ξ) (mem ξ).1.2
  have mass : ‖∫ ξ, cutoff (log m) h ξ‖ ≤ 2 * error m := by
    rw [norm_of_nonneg (integral_nonneg fun ξ => (mem ξ).1.1)]
    have := upper continuous_const fun _ => zero_le_one; simp at this; linarith
  have main : ‖(∫ ξ, exp ξ * cutoff (log m) h ξ) - m‖ ≤ exp 2 * error m := by
    have hi := upper continuous_exp exp_nonneg
    have lo := setIntegral_le_integral (s := Ioc 2 (log m)) (f := fun ξ => exp ξ * cutoff (log m) h ξ) (μ := volume)
      (Continuous.integrable_of_hasCompactSupport (by fun_prop) k.mul_left) (.of_forall fun ξ => mul_nonneg (exp_nonneg _) (mem ξ).1.1)
    rw [setIntegral_congr_fun (g := exp) measurableSet_Ioc fun ξ m => by
      simp only [cutoff_of_le p m.2, smoothTransition.one_of_one_le (by linarith [m.1] : 1 ≤ ξ - 1), mul_one], ← intervalIntegral.integral_of_le big] at lo
    grw [integral_exp, gap, exp_log (by positivity)] at hi
    rw [integral_exp, exp_log m₀] at lo
    exact (abs_le.2 ⟨by linarith, by linarith [exp_pos 1, add_one_le_exp 2]⟩).trans (le_mul_of_one_le_right (exp_nonneg 2) (by linarith))
  have arch : ‖∫ ξ in Ioi 0, (1 - exp (-2 * ξ))⁻¹ • (cutoff (log m) h ξ * a ξ)‖ ≤ (1 - exp (-2 * 1))⁻¹ * d * (2 * error m) := by
    grw [← mass, ← le_norm_self (∫ ξ, cutoff (log m) h ξ), ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine norm_integral_le_of_norm_le ((c.integrable_of_hasCompactSupport k).const_mul _) (.of_forall fun ξ => (norm_indicator_le_norm_self _ _).trans ?_)
    by_cases one : 1 ≤ ξ
    · rw [norm_smul, norm_mul, Complex.norm_of_nonneg (mem ξ).1.1, norm_inv, norm_of_nonneg (primeDensity_pos (by linarith)).le, mul_assoc _ d, mul_comm d]
      have := (mem ξ).1.1
      gcongr (1 - exp ?_)⁻¹ * (_ * ?_); exacts [by linarith, o.bound ξ]
    · simp [(mem ξ).2 fun m => one m.1]
  have i : Integrable (cutoff (log m) h) primeMeasure :=
    (integrableOn_iff_integrable_of_support_subset (subset_closure.trans (tsupport_cutoff p big))).1 (integrableOn_primeMeasure one_pos c.continuousOn)
  rw [integral_primeMeasure (f := fun ξ => cutoff (log m) h ξ * a ξ) (i.ofReal.mul_bdd o.measurable.aestronglyMeasurable (.of_forall o.bound)),
    tsum_eq_sum (s := .Ioc 0 m) fun q n => by
      obtain rfl | l : q = 0 ∨ m + 1 ≤ q := by grind
      · simp
      have := gap.trans (log_le_log (y := q) (by positivity) (mod_cast l))
      rw [cutoff, smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le ((one_le_div p).2 (by linarith))]; simp,
    Finset.sum_congr rfl fun q n => by rw [cutoff_of_le p (log_le_log (x := q) (y := m) (mod_cast (Finset.mem_Ioc.1 n).1) (mod_cast (Finset.mem_Ioc.1 n).2))]] at zeros
  convert norm_sub_le_of_le (norm_sub_le_of_le (norm_mul_le_of_le (le_refl ‖r‖) ((Complex.norm_real _).trans_le (norm_add_le_of_le mass main))) zeros) arch using 1
  · congr 1; push_cast; ring
  · ring

theorem sqrt_isBigO_error : (√·) =O[atTop] error := .of_norm_eventuallyLE <| (tendsto_log_atTop.eventually_ge_atTop 1).mono fun x l =>
  (norm_of_nonneg (sqrt_nonneg x)).trans_le (le_mul_of_one_le_right (sqrt_nonneg x) (one_le_pow₀ l))

theorem sum_isBigO_of_zero {c : ℕ → ℂ} (h : ∀ᶠ p in atTop, c p = 0) : (fun m => ∑ p ∈ .Ioc 0 m, c p) =O[atTop] fun m : ℕ => √m := by
  have s : Summable fun p => ‖c p‖ := (summable_of_hasFiniteSupport (eventually_cofinite.1 (Nat.cofinite_eq_atTop ▸ h))).norm
  refine .of_bound (∑' p, ‖c p‖) ((eventually_ge_atTop 1).mono fun m l => ?_)
  grw [norm_sum_le, s.sum_le_tsum _ fun _ _ => norm_nonneg _, ← le_norm_self √m, ← l]; simp

theorem sum_primes (o : Obeys a d r n) {c : ℕ → ℂ} (e : ∀ᶠ p : ℕ in atTop, c p = if p.Prime then log p * a (log p) else 0) :
    (fun m : ℕ => ∑ p ∈ .Ioc 0 m, c p - r * m) =O[atTop] fun m => error m := by
  obtain ⟨C, le⟩ := exists_sum_le o
  obtain ⟨D, rest⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have d₀ := (norm_nonneg _).trans (o.bound 0)
  have big : ∀ᶠ m : ℕ in atTop, 2 ≤ log m := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have powers : (fun m : ℕ => ∑ q ∈ .Ioc 0 m, if ¬q.Prime then vonMangoldt q * a (log q) else 0) =O[atTop] fun m : ℕ => √m :=
    .of_bound (D * d) (.of_forall fun m => by
      grw [← Finset.sum_filter, norm_of_nonneg (sqrt_nonneg _), mul_right_comm, ← rest, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun q _ => norm_mul_le_of_le (Complex.norm_of_nonneg vonMangoldt_nonneg).le (o.bound _))
  have few := sum_isBigO_of_zero
    (c := fun q => c q + (if ¬q.Prime then vonMangoldt q * a (log q) else 0) - vonMangoldt q • (smoothTransition (log q - 1) * a (log q))) (by
    filter_upwards [e, big] with p e l
    by_cases h : p.Prime <;> simp [e, h, smoothTransition.one_of_one_le (by linarith : 1 ≤ log p - 1), ArithmeticFunction.vonMangoldt_apply_prime])
  refine (((few.sub powers).trans (sqrt_isBigO_error.comp_tendsto tendsto_natCast_atTop_atTop)).add
    ((IsBigO.of_norm_eventuallyLE (big.mono le)).trans (isBigO_const_mul_self ..))).congr_left fun m => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring

theorem abs_sum_rpow_le {β x : ℝ} (b : 0 ≤ β) (p : 0 ≤ x) : |∑ q ∈ .Ioc 0 ⌊x⌋₊, (q : ℝ) ^ β - x ^ (β + 1) / (β + 1)| ≤ x ^ β := by
  have step {u v : ℝ} (p : 0 ≤ u) (l : u ≤ v) : v ^ (β + 1) / (β + 1) - u ^ (β + 1) / (β + 1) ∈ Icc ((v - u) * u ^ β) ((v - u) * v ^ β) := by
    have i := intervalIntegral.intervalIntegrable_rpow (μ := volume) (a := u) (b := v) (.inl b)
    simp only [← sub_div, ← integral_rpow (.inl (by linarith : -1 < β)), ← smul_eq_mul, ← intervalIntegral.integral_const]
    exact ⟨intervalIntegral.integral_mono_on l (by simp) i fun _ m => rpow_le_rpow p m.1 b,
      intervalIntegral.integral_mono_on l i (by simp) fun _ m => rpow_le_rpow (p.trans m.1) m.2 b⟩
  have whole (m : ℕ) : ∑ q ∈ .Ioc 0 m, (q : ℝ) ^ β - m ^ (β + 1) / (β + 1) ∈ Icc 0 ((m : ℝ) ^ β) := by
    induction m with
    | zero => simp [zero_rpow (by positivity : β + 1 ≠ 0), rpow_nonneg]
    | succ m ih =>
      have := step m.cast_nonneg (lt_add_one (m : ℝ)).le
      rw [Finset.sum_Ioc_succ_top m.zero_le, Nat.cast_succ]; constructor <;> linarith [ih.1, ih.2, this.1, this.2]
  obtain ⟨lo, hi⟩ := step (Nat.cast_nonneg _) (Nat.floor_le p)
  have := rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le p) b
  exact abs_le.2 ⟨by nlinarith [(whole ⌊x⌋₊).1, Nat.lt_floor_add_one x, rpow_nonneg p β], by nlinarith [(whole ⌊x⌋₊).2, Nat.floor_le p, rpow_nonneg ⌊x⌋₊.cast_nonneg β]⟩

theorem sum_rpow {c : ℕ → ℂ} {β : ℝ} (b : 0 ≤ β) (h : (fun m : ℕ => ∑ p ∈ .Ioc 0 m, c p - r * m) =O[atTop] fun m => error m) :
    (fun x : ℝ => ∑ p ∈ .Ioc 0 ⌊x⌋₊, (p ^ β : ℝ) * c p - r * (x ^ (β + 1) / (β + 1) : ℝ)) =O[atTop] fun x => x ^ β * error x := by
  obtain ⟨C, C₀, le⟩ := bound_of_isBigO_nat_atTop h
  let D := C + ‖c 1 - r‖
  refine .trans (.of_norm_eventuallyLE ?_) (isBigO_const_mul_self (2 * D + ‖r‖) ..)
  filter_upwards [eventually_ge_atTop 1, tendsto_log_atTop.eventually_ge_atTop 1] with x one big
  have err : 1 ≤ error x := one_le_mul_of_one_le_of_one_le (one_le_sqrt.2 one) (one_le_pow₀ big)
  have all (m : ℕ) (l : m ≤ x) : ‖∑ p ∈ .Ioc 0 m, c p - r * m‖ ≤ D * error x := by
    obtain rfl | rfl | two : m = 0 ∨ m = 1 ∨ 1 < m := by omega
    · simp; positivity
    · grw [← err]; simp [D, C₀.le]
    · have := log_pos (Nat.one_lt_cast.2 two)
      have p : 0 < error m := by unfold error; positivity
      grw [le p.ne', norm_of_nonneg p.le]; unfold error; gcongr; simp [D]
  have abel (m : ℕ) (l : m ≤ x) : ‖∑ p ∈ .Ioc 0 m, (p ^ β : ℝ) * (c p - r) - (m ^ β : ℝ) * (∑ p ∈ .Ioc 0 m, c p - r * m)‖ ≤ m ^ β * (D * error x) := by
    induction m with
    | zero => simp; positivity
    | succ m ih =>
      have s : (m : ℝ) ≤ (m + 1 : ℕ) := by simp
      convert norm_sub_le_of_le (ih (s.trans l))
        (norm_mul_le_of_le (Complex.norm_of_nonneg (sub_nonneg.2 (rpow_le_rpow m.cast_nonneg s b))).le (all m (s.trans l))) using 1
      · simp only [Finset.sum_Ioc_succ_top m.zero_le]; congr 1; push_cast; ring
      · ring
  have l := Nat.floor_le (zero_le_one.trans one)
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (norm_add_le_of_le (abel _ l)
    (norm_mul_le_of_le (Complex.norm_of_nonneg (rpow_nonneg ⌊x⌋₊.cast_nonneg β)).le (all _ l)))
    (norm_mul_le_of_le (le_mul_of_one_le_right (norm_nonneg r) err) ((Complex.norm_real _).trans_le (abs_sum_rpow_le b (zero_le_one.trans one))))).trans ?_)
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; push_cast; ring
  · grw [l]; exact le_of_eq (by ring)

end GaussianFoundations.SlidingFunctions.Consequences
end
end

-- Zeros/Crossings/TriangleRule.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {X Y : L.Sub Unit} {φ ψ : Z → ℝ} {w : ℝ} {S : Set Site}

variable (C) in
def wide : Filter (GaussianFoundations.Rules.Factor C) := ⨅ p : {S : Set Site // S.Countable} × ℝ, 𝓟 {F | p.2 ≤ F.width ∧ Disjoint p.1.1 F.sites}

theorem wide_disjoint (c : S.Countable) : ∀ᶠ F in wide C, Disjoint S F.sites :=
  mem_iInf_of_mem (⟨S, c⟩, 0) (by intro _ h; exact h.2)

theorem tendsto_width : Tendsto Factor.width (wide C) atTop :=
  tendsto_atTop.2 fun w => mem_iInf_of_mem (⟨∅, Set.countable_empty⟩, w) fun _ h => h.1

theorem wide_gt (w : ℝ) : ∀ᶠ F in wide C, w < F.width := tendsto_width.eventually_gt_atTop w

theorem wide_off (X : L.Sub Unit) : ∀ᶠ F in wide C, On F.sitesᶜ X :=
  let ⟨_, c, o⟩ := exists_on X; (wide_disjoint c).mono fun _ d => On.compl o d.symm

theorem h0_eq (X : L.Sub Unit) (w) : h0 ⊥ X w = w * rk X - ht X + h1 ⊥ X w := by
  have := h0_sub_h1 ⊥ X w; simp only [ht_bot, rk_bot] at this; linarith

theorem isSubbundlePair_bot₂ (b : Bdl X) : IsSubbundlePair ⊥ X := ⟨Class.bot _, b, bot_le⟩

theorem h1_inf (i : Indep X Y) (x : Bdl X) (y : Bdl Y) (w) : h1 ⊥ (X ⊓ Y) w ≤ rk Y * h1 ⊥ X (w / 2) + h1 ⊥ Y (w / 2) := by
  have := (adds_sub_sub x y i).h0_le_add (-(w / 2)) w
  rw [neg_neg, show -(w / 2) + w = w / 2 by ring, h0_eq, h0_eq, h0_eq, i.rk_inf, i.ht_inf x y, rk_bot] at this
  nlinarith [rk_le_one X, h1_nonneg (isSubbundlePair_bot₂ y) (w / 2)]

theorem h1_sup (x : Bdl X) (y : Bdl Y) (w) : h1 ⊥ (X ⊔ Y) w ≤ h1 ⊥ X w + h1 ⊥ Y w := by
  simpa using h1_sup_sup (isSubbundlePair_bot₂ x) (isSubbundlePair_bot₂ y) w

theorem excess_sections_sup (F : GaussianFoundations.Rules.Factor C) (i : Indep X Y) (x : Bdl X) (y : Bdl Y) (o : F.Off X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (o' : F.Off Y := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * exc (F.Γ (X ⊔ Y)) (F.Γ X ⊔ F.Γ Y) ≤ h1 ⊥ (X ⊓ Y) F.width := by
  have e := congrArg (F.width * ·) (rk_sup_add_inf (F.Γ X) (F.Γ Y))
  have e' := congrArg (F.width * ·) (rk_sup_add_inf X Y)
  obtain ⟨_, _⟩ := id o; obtain ⟨_, _⟩ := id o'
  simp only [mul_add, ← F.Γ_inf, F.rk_Γ X, F.rk_Γ Y, F.rk_Γ (X ⊓ Y), h0_eq] at e e'
  rw [excess_of_ge₂ (sup_le (F.Γ_mono le_sup_left) (F.Γ_mono le_sup_right)), mul_sub, F.rk_Γ (X ⊔ Y), h0_eq]
  linarith [h1_sup x y F.width, i.ht_inf x y, i.ht_sup x y]

theorem frequently_wide {p : GaussianFoundations.Rules.Factor C → Prop} (h : ∀ S : Set Site, S.Countable → ∀ w, ∃ F : GaussianFoundations.Rules.Factor C, w ≤ F.width ∧ Disjoint S F.sites ∧ p F) :
    ∃ᶠ F in wide C, p F := by
  have : Nonempty {S : Set Site // S.Countable} := ⟨∅, Set.countable_empty⟩
  refine (hasBasis_iInf_principal fun p q => ⟨(⟨_, p.1.2.union q.1.2⟩, max p.2 q.2), ?_⟩).frequently_iff.2 fun p _ => (h _ p.1.2 p.2).imp fun _ => and_assoc.2
  simp +contextual

variable [C.Wide]

instance : (wide C).NeBot := (frequently_true_iff_neBot _).1 (frequently_wide fun _ c w => by simpa using C.exists_factor c w)

theorem fin_add [C.Subadditive] (h : C.Fin φ) (h' : C.Fin ψ) : C.Fin (φ + ψ) := (Subadditive.out h h').1

variable (C) in
def gap (ψ : Z → ℝ) (w v : ℝ) : ℝ := C.V ψ w v - (w - mass ψ) * (v - comass ψ) + C.E ψ

theorem gap_adj (f : C.Fin ψ) (w v) : gap C (Z.adj ψ) v w = gap C ψ w v := by
  rw [gap, gap, V_adj f.1, E_adj f.1, mass_adj, comass_adj]; ring

variable [C.Flat]

theorem ht_K_T (F : GaussianFoundations.Rules.Factor C) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) :
    F.width * ht (F.K ψ ⊓ F.T w) = (w - mass ψ) * comass ψ + C.E ψ := by
  have := tendsto_nhds_unique (Flat.out f (sub_pos.2 m))
    (F.tendsto_defect f.1 (sub_pos.2 m).le (by simpa) (by simpa using (F.bundle_kernel_inf_truncation f l).1))
  rw [add_sub_cancel] at this; linarith

theorem h1_K_T (F : GaussianFoundations.Rules.Factor C) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) (v) : F.width * h1 ⊥ (F.K ψ ⊓ F.T w) v = gap C ψ w v := by
  have r := F.rk_K_T f.profile l; rw [max_eq_left (sub_pos.2 m).le] at r
  rw [gap, ← F.h0_K_T f.1 l, h0_eq]; linear_combination ht_K_T F f m l - v * r

theorem tendsto_gap (f : C.Fin ψ) (m : mass ψ < w) : Tendsto (gap C ψ w) atTop (𝓝 0) := by
  have := ((Flat.out f (sub_pos.2 m)).comp (tendsto_atTop_add_const_right _ (-comass ψ) tendsto_id)).const_sub (C.E ψ)
  rw [sub_self] at this
  exact this.congr fun v => by simp [gap, defect]; ring

theorem tendsto_h1_adj (f : C.Fin ψ) (m : mass ψ < w) : Tendsto (fun G => G.width * h1 ⊥ (G.K (Z.adj ψ)) w) (wide C) (𝓝 0) :=
  ((tendsto_gap f m).comp tendsto_width).congr' <| (wide_gt (mass (Z.adj ψ))).mono fun G l => by
    simpa [G.T_width, gap_adj f] using (h1_K_T G f.adj l le_rfl w).symm

theorem h1_inf_K_T (F : GaussianFoundations.Rules.Factor C) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) (x : Bdl X) (v) (o : On F.sitesᶜ X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * h1 ⊥ (X ⊓ (F.K ψ ⊓ F.T w)) v ≤ w * h1 ⊥ X (v / 2) + gap C ψ w (v / 2) := by
  have := F.width_pos; have := h1_nonneg (isSubbundlePair_bot₂ x) (v / 2); have := mass_nonneg f.profile
  grw [h1_inf (F.indep' o) x (F.bundle_kernel_inf_truncation f l).1, mul_add, h1_K_T F f m l, ← mul_assoc, F.rk_K_T f.profile l]
  gcongr; exact max_le (by linarith) (by linarith)

theorem turn {F G H : GaussianFoundations.Rules.Factor C} (d₁ : Disjoint F.sites G.sites) (d₂ : Disjoint H.sites G.sites) (d₃ : Disjoint H.sites F.sites)
    {A A' B P P' : Z → ℝ} (a : C.Fin A) (a' : C.Fin A') (b : IsProfile B) (p : C.Fin P) (p' : C.Fin P') (le : A' ≤ A + B)
    (fits : Fits C.box P P' (Z.adj B)) (m : comass A' < w) (l : w ≤ G.width) :
    G.width * (F.width * exc (G.Γ (H.K P ⊓ F.K A) ⊓ G.T w) (F.Γ (H.K P') ⊔ G.Γ (F.K A'))) ≤
      w * h1 ⊥ (H.K P') (F.width / 2) + gap C (Z.adj A') w (F.width / 2) := by
  have := F.width_pos; have := G.width_pos
  have t := Factor.triangle d₂ p.1 p'.profile b.adj fits .zero a.adj.profile
  rw [H.K_zero, inf_top_eq, zero_add, ← adj_add] at t
  grw [← h1_inf_K_T G a'.adj (by simpa) l (H.bundle_kernel_of_finite p') _, ← excess_sections_sup F (G.indep' (A := H.K P') (B := G.K (Z.adj A') ⊓ G.T w)) (H.bundle_kernel_of_finite p') (G.bundle_kernel_inf_truncation a'.adj l).1]
  gcongr _ * (_ * ?_)
  apply excess_mono₃
  rotate_left
  · apply sup_le_sup le_rfl; rw [Factor.symm d₁ a'.1]; exact F.Γ_mono inf_le_left
  · rw [G.Γ_inf, Factor.symm d₁ a.1, ← F.Γ_eq (G.Γ (H.K P)), ← F.Γ_inf]
    nth_rw 1 [← F.Γ_eq (G.T w), ← F.Γ_inf]
    apply F.Γ_mono
    grw [t, G.K_anti a'.adj.profile (a.profile.add b).adj (adj_mono le), inf_comm _ (G.T w), inf_comm _ (G.T w), sup_comm (H.K P'), sup_comm (H.K P'),
      inf_sup_indep (G.indep (A := G.T w) (B := H.K P')) G.indep]
    gcongr; exact le_sup_left

end GaussianFoundations.Cross
end
end

-- Zeros/Crossings/SectionsOfSums.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf Lin.Sub
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {B B' X Y : L.Sub Unit} {I J : L.Sheaf Unit} {w : ℝ} {S : Set Site}

theorem height_inf_sheaf (a : Sheaf.Apart I (sheaf X)) (b : Bdl X) : height (I ⊓ sheaf X) = rk X * height I + rk (sat I) * ht X := by
  rw [← mul_sheaf a, height_mul a, sat_sheaf b, height_sheaf b]

theorem height_sup_sheaf (a : Sheaf.Apart I (sheaf X)) (b : Bdl X) : height (I ⊔ sheaf X) = (1 - rk X) * height I + (1 - rk (sat I)) * ht X := by
  linarith [height_inf_sheaf a b, height_sup_add_inf I (sheaf X), height_sheaf b]

theorem sheaf_sup_indep (i : Indep X Y) (x : Bdl X) (y : Bdl Y) : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y := by
  have e : sat (sheaf X ⊔ sheaf Y) = X ⊔ Y := by simp [x, y]
  rw [← e, sheaf_sat_eq_iff, e, height_sup_sheaf (apart_sheaf i) y, i.ht_sup x y, height_sheaf x, sat_sheaf x]

theorem exists_frame (C : Square L Z) (c : S.Countable) : ∃ e₁ e₂ e₃ : L.Sub Unit, (C.Const ⊓ On Sᶜ) e₁ ∧ (C.Const ⊓ On Sᶜ) e₂ ∧
    (C.Const ⊓ On Sᶜ) e₃ ∧ IsCompl e₁ e₂ ∧ IsCompl e₁ e₃ ∧ IsCompl e₂ e₃ := by
  obtain ⟨Φ, p, k, o⟩ := C.ample.exists_packing (Unit ⊕ Unit) c
  have m (f : Mat (Unit ⊕ Unit) Unit) : (C.Const ⊓ On Sᶜ) (pack Φ (ker f)) := Class.pack _ ⟨k, o⟩ (Class.comap _ (Class.bot _))
  have h (f g : Mat (Unit ⊕ Unit) Unit) (i : ker f ⊓ ker g = (⊥ : L.Sub _)) (s : ker f ⊔ ker g = (⊤ : L.Sub _)) :
      IsCompl (pack Φ (ker f)) (pack Φ (ker g)) := by
    have j (f : Mat (Unit ⊕ Unit) Unit) : Indep (ker f) (packBase Φ) := Indep.of_apart (Class.comap _ (Class.bot _))
    exact .of_eq (by rw [← p.packs.pack_inf, i, p.packs.pack_bot]) (by rw [← p.packs.pack_sup (j f) (j g), s, p.packs.pack_top])
  refine ⟨_, _, _, m .fst, m .snd, m (.fst - .snd), h _ _ ?_ ?_, h _ _ ?_ ?_, h _ _ ?_ ?_⟩
  any_goals (show _ ⊓ _ = _; apply Lin.Sub.ext; intro x; simp [funext_iff, sub_eq_zero, Unique.forall_iff] <;> grind)
  all_goals refine eq_top_iff.2 fun x _ => Lin.Sub.mem_sup.2 ?_
  · exact ⟨Sum.elim 0 fun _ => x (.inr ()), by simp [funext_iff], _, by simp [funext_iff], add_sub_cancel _ x⟩
  · exact ⟨Sum.elim 0 fun _ => x (.inr ()) - x (.inl ()), by simp [funext_iff], _, by simp [funext_iff], add_sub_cancel _ x⟩
  · exact ⟨Sum.elim (fun _ => x (.inl ()) - x (.inr ())) 0, by simp [funext_iff], _, by simp [funext_iff], add_sub_cancel _ x⟩

theorem mix_eq {α : Type*} [Lattice α] [OrderBot α] [IsModularLattice α] {a b e f : α} (l : a ≤ e) (l' : b ≤ f) (d : e ⊓ f = ⊥) :
    (a ⊔ f) ⊓ (b ⊔ e) = a ⊔ b := by
  rw [sup_inf_assoc_of_le _ (le_sup_of_le_right l), inf_comm, sup_inf_assoc_of_le _ l', d, sup_bot_eq]

theorem exists_mix (c : S.Countable) (r : C.Reg B) (r' : C.Reg B') (b : Bdl B) (b' : Bdl B') (o : On S B) (o' : On S B') :
    ∃ M X : L.Sub Unit, C.Reg M ∧ Bdl M ∧ C.Const X ∧ On Sᶜ X ∧ rk X = 1 / 2 ∧ sheaf M ⊔ sheaf X = sheaf B ⊔ sheaf B' ⊔ sheaf X ∧
      (∀ w, h1 ⊥ M w ≤ (h1 ⊥ B w + h1 ⊥ B' w) / 2) ∧ ∃ T ⊆ Sᶜ, T.Countable ∧ ∀ F : GaussianFoundations.Rules.Factor C, Disjoint T F.sites →
        On F.sitesᶜ B → On F.sitesᶜ B' → On F.sitesᶜ M ∧ F.Γ M ⊔ X = F.Γ B ⊔ F.Γ B' ⊔ X := by
  obtain ⟨e, f, X, ⟨ce, oe⟩, ⟨cf, of⟩, ⟨cx, ox⟩, ef, ex, fx⟩ := exists_frame C c
  have be := C.subbundle_of_const ce; have bf := C.subbundle_of_const cf; have bx := C.subbundle_of_const cx
  have rk' {e f : L.Sub Unit} (h : IsCompl e f) : rk e + rk f = 1 := by simp [← rk_sup_add_inf, h.sup_eq_top, h.inf_eq_bot, rk_bot]
  have r₁ := rk' ef; have r₂ := rk' ex; have r₃ := rk' fx
  obtain ⟨T, s, cT, oT⟩ := On.exists_countable_family (S := Sᶜ) (X := ![e, f, X]) (by simp [Fin.forall_fin_succ, oe, of, ox])
  have te : On T e := oT 0; have tf : On T f := oT 1; have tx : On T X := oT 2
  have tB := On.mono o (Set.subset_compl_comm.1 s); have tB' := On.mono o' (Set.subset_compl_comm.1 s)
  have ind {B e : L.Sub Unit} (o : On Tᶜ B) (te : On T e) : Indep B e := (On.indep_compl te o).symm
  have key {B e f : L.Sub Unit} (o : On Tᶜ B) (te : On T e) (tf : On T f) (h : IsCompl e f) : B ⊓ e ⊔ f = B ⊔ f := by
    refine le_antisymm (by gcongr; exact inf_le_left) (sup_le ?_ le_sup_right)
    have := (ind o te).inf_sup (ind o tf); rw [h.sup_eq_top, inf_top_eq] at this
    exact this.le.trans (by gcongr _ ⊔ ?_; exact inf_le_right)
  have key' {B e f : L.Sub Unit} (b : Bdl B) (o : On Tᶜ B) (ce : C.Const e) (cf : C.Const f) (te : On T e) (tf : On T f) (h : IsCompl e f) :
      sheaf B ⊓ sheaf e ⊔ sheaf f = sheaf B ⊔ sheaf f := by
    refine le_antisymm (by gcongr ?_ ⊔ _; exact inf_le_left) (sup_le ?_ le_sup_right)
    have := (apart_sheaf (ind o te)).mul_sup (apart_sheaf (ind o tf))
    rw [← sheaf_sup (C.const_neutral ce) (C.const_neutral cf), h.sup_eq_top, sheaf_top, mul_top] at this
    exact this.le.trans (sup_le_sup (mul_le_inf ..) ((mul_le_inf ..).trans inf_le_right))
  have mix {B B' : L.Sub Unit} (o : On Tᶜ B) (o' : On Tᶜ B') : (B ⊔ f) ⊓ (B' ⊔ e) = B ⊓ e ⊔ B' ⊓ f := by
    rw [← key o te tf ef, ← key o' tf te ef.symm, mix_eq inf_le_right inf_le_right ef.inf_eq_bot]
  refine ⟨(B ⊔ f) ⊓ (B' ⊔ e), X, by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), cx, ox, by linarith, ?_, fun w => ?_, T, s, cT, fun F d o o' => ?_⟩
  · rw [sheaf_inf (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), sheaf_sup_indep (ind tB tf) b bf, sheaf_sup_indep (ind tB' te) b' be, ← key' b tB ce cf te tf ef,
      ← key' b' tB' cf ce tf te ef.symm, mix_eq inf_le_right inf_le_right (by rw [← sheaf_inf be bf, ef.inf_eq_bot, sheaf_bot]),
      sup_sup_distrib_right, key' b tB ce cx te tx ex, key' b' tB' cf cx tf tx fx, ← sup_sup_distrib_right]
  · have h {B e : L.Sub Unit} (b : Bdl B) (c : C.Const e) (i : Indep B e) : h1 ⊥ (B ⊓ e) w = rk e * h1 ⊥ B w := by
      simpa [rk_bot] using ((adds_sub_sub b (C.subbundle_of_const c) i).alike_left (Class.bot _) (C.const_neutral c)).h1_eq w
    grw [mix tB tB', h1_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), h b ce (ind tB te), h b' cf (ind tB' tf), show rk e = 1 / 2 by linarith, show rk f = 1 / 2 by linarith]
    linarith
  · have := On.compl te d.symm; have := On.compl tf d.symm
    have g := F.on_Γ d.subset_compl_left tB; have g' := F.on_Γ d.subset_compl_left tB'
    refine ⟨by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), ?_⟩
    rw [F.Γ_inf, sup_comm B, sup_comm B', F.Γ_sup_const (ind tB tf).symm, F.Γ_sup_const (ind tB' te).symm, sup_comm f, sup_comm e, mix g g',
      sup_sup_distrib_right, key g te tx ex, key g' tf tx fx, ← sup_sup_distrib_right]

theorem generate (F : GaussianFoundations.Rules.Factor C) (b : Bdl B) (b' : Bdl B') (p : 0 ≤ w) (l : w ≤ F.width) (o : F.Off B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (o' : F.Off B' := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * exc (F.Γ (B ⊔ B')) (F.Γ (B ⊔ B') ⊓ F.T w ⊔ (F.Γ B ⊔ F.Γ B')) ≤ h1 ⊥ B w + h1 ⊥ B' w := by
  obtain ⟨S, c, s, s', sF⟩ := Site.exists_large ((eventually_on B).and ((eventually_on B').and (Site.eventually_subset F.countable)))
  obtain ⟨M, X, r, bM, cx, ox, half, e, h, T, sT, -, H⟩ := exists_mix c o.1 o'.1 b b' s s'
  obtain ⟨oM, eΓ⟩ := H F (Set.disjoint_of_subset sT sF disjoint_compl_left) o.2 o'.2
  have := F.lead r bM oM cx (On.mono ox (Set.compl_subset_compl.2 sF)) p l le_rfl
  have e : M ⊔ X = B ⊔ B' ⊔ X := by simpa [b, b', bM, C.subbundle_of_const cx] using congrArg (sat ·) e
  rw [F.T_width, inf_top_eq, exc, exc, e, ← sup_assoc, eΓ, sup_right_comm _ X, sup_comm X, (On.indep_compl (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) ox).rk_sup,
    (On.indep_compl (X := _ ⊔ F.T w) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) ox).rk_sup, (On.indep_compl (X := F.T w) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) ox).rk_sup, half] at this
  have le : F.Γ B ⊔ F.Γ B' ≤ F.Γ (B ⊔ B') := sup_le (F.Γ_mono le_sup_left) (F.Γ_mono le_sup_right)
  have off : F.Off (B ⊔ B') := ⟨Class.sup _ o.1 o'.1, Class.sup _ o.2 o'.2⟩
  have a := rk_sup_add_inf (F.Γ B ⊔ F.Γ B') (F.Γ (B ⊔ B') ⊓ F.T w)
  rw [← inf_assoc, inf_eq_left.2 le, sup_comm] at a
  have g := h0_le_add (isSubbundlePair_bot₂ (Class.sup _ b b')) l
  rw [← F.rk_Γ _ off, ← F.rk_Γ_T _ l off, rk_bot] at g
  rw [excess_of_ge₂ (sup_le inf_le_left le)]
  linarith [h w, congrArg (F.width * ·) a, congrArg (F.width * ·) (rk_sup_add_inf (F.Γ B ⊔ F.Γ B') (F.T w))]

def Sec (I : L.Sheaf Unit) (N : GaussianFoundations.Rules.Factor C → L.Sub Unit) : Prop :=
  ∃ t : Finset (L.Sub Unit), (∀ B ∈ t, C.Reg B ∧ Bdl B) ∧ I = t.sup sheaf ∧ ∀ᶠ F in wide C, N F = t.sup F.Γ

variable {N N' : GaussianFoundations.Rules.Factor C → L.Sub Unit}

theorem Sec.of (C : Square L Z) (b : Bdl B) (r : C.Reg B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : Sec (sheaf B) fun F : GaussianFoundations.Rules.Factor C => F.Γ B := ⟨{B}, by simp [r, b]⟩

theorem Sec.const (c : C.Const X) : Sec (sheaf X) fun _ : GaussianFoundations.Rules.Factor C => X :=
  ⟨{X}, by simp [C.const_reg c, C.subbundle_of_const c], by simp, (wide_off X).mono fun F o => by simp [F.Γ_const c o]⟩

theorem Sec.sup : Sec I N → Sec J N' → Sec (I ⊔ J) fun F => N F ⊔ N' F := fun ⟨t, h, e, k⟩ ⟨t', h', e', k'⟩ => by
  classical exact ⟨t ∪ t', Finset.forall_mem_union.2 ⟨h, h'⟩, by rw [e, e', Finset.sup_union], (k.and k').mono fun F h => by simp [h, Finset.sup_union]⟩

theorem tendsto_ht (r : C.Reg B) (b : Bdl B) : Tendsto (fun F => F.width * (rk B - rk (F.Γ B))) (wide C) (𝓝 (ht B)) := by
  have := ((tendsto_h1 (isSubbundlePair_bot₂ b)).comp (tendsto_width (C := C))).const_sub (ht B)
  rw [sub_zero] at this
  exact this.congr' ((wide_off B).mono fun F o => by simp only [mul_sub, F.rk_Γ B, h0_eq, Function.comp]; ring)

theorem Sec.height (h : Sec I N) : Tendsto (fun F => F.width * (rk (sat I) - rk (N F))) (wide C) (𝓝 (height I)) := by
  classical
  obtain ⟨t, h, e, k⟩ := h
  obtain ⟨S, c, o⟩ := Site.exists_large (t.eventually_all.2 fun B _ => eventually_on B)
  obtain ⟨M, X, r, b, cx, ox, lt, eM, kM⟩ : ∃ M X : L.Sub Unit, C.Reg M ∧ Bdl M ∧ C.Const X ∧ On Sᶜ X ∧ rk X < 1 ∧
      sheaf M ⊔ sheaf X = t.sup sheaf ⊔ sheaf X ∧ ∀ᶠ F in wide C, F.Γ M ⊔ X = t.sup F.Γ ⊔ X := by
    clear e k
    induction t using Finset.induction with
    | empty => exact ⟨⊥, ⊥, Class.bot _, Class.bot _, Class.bot _, Class.bot _, by simp [rk_bot], by simp, by simp⟩
    | insert B t _ ih =>
      rw [Finset.forall_mem_insert] at h o
      obtain ⟨M, X, r, b, cx, ox, lt, e, k⟩ := ih h.2 o.2
      obtain ⟨S', c', oM, oX, s⟩ := Site.exists_large ((eventually_on M).and ((eventually_on X).and (Site.eventually_subset c)))
      obtain ⟨M', X', r', b', cx', ox', half, e', -, T, -, cT, H⟩ := exists_mix c' h.1.1 r h.1.2 b (On.mono o.1 s) oM
      refine ⟨M', X' ⊔ X, r', b', Class.sup _ cx' cx, Class.sup _ (On.mono ox' (Set.compl_subset_compl.2 s)) ox, ?_, ?_, ?_⟩
      · rw [(On.indep_compl oX ox').symm.rk_sup, half]; linarith
      · rw [sheaf_sup (C.const_neutral cx') (C.const_neutral cx), ← sup_assoc, e', sup_right_comm, sup_assoc (sheaf B), e, Finset.sup_insert]; ac_rfl
      · filter_upwards [k, wide_disjoint cT, wide_off B, wide_off M] with F k d o o'
        rw [← sup_assoc, (H F d o o').2, sup_right_comm, sup_assoc (F.Γ B), k, Finset.sup_insert]; ac_rfl
  have bx := C.subbundle_of_const cx
  have li : Lies S I := e ▸ Class.finsetSup _ fun B m => lies_sheaf (o B m)
  rw [← e] at eM
  have eh := congrArg Sheaf.Core.height eM
  rw [height_sheaf_sup b bx, height_sup_sheaf (Lies.apart_compl li (lies_sheaf ox)) bx, C.const_ht cx] at eh
  have er : rk (M ⊔ X) = rk (sat I ⊔ X) := by simpa [b, bx] using congrArg (rk <| sat ·) eM
  rw [(On.indep_compl (Lies.on_sat li) ox).rk_sup] at er
  have := ((tendsto_ht r b).sub (tendsto_ht (Class.inf _ r (C.const_reg cx)) (Class.inf _ b bx))).div_const (1 - rk X)
  rw [show (ht M - ht (M ⊓ X)) / (1 - rk X) = Sheaf.Core.height I by rw [div_eq_iff (sub_pos.2 lt).ne']; linarith] at this
  refine this.congr' ?_
  filter_upwards [k, kM, wide_off X] with F k kM oX
  have i : Indep (N F) X := k ▸ On.indep_compl (S := S ∪ F.sites)
    (Class.finsetSup _ fun B m => F.on_Γ Set.subset_union_right (On.inl (o B m))) (Set.compl_union .. ▸ On.inter ox oX)
  have a := rk_sup_add_inf (F.Γ M) X
  rw [kM, ← k, i.rk_sup] at a
  rw [div_eq_iff (sub_pos.2 lt).ne', F.Γ_inf, F.Γ_const cx oX]
  linear_combination F.width * (a + er - rk_sup_add_inf M X)

theorem Sec.len (h : Sec I N) (h' : Sec J N') (s : sat I ≤ sat J) : Tendsto (fun F => F.width * exc (N F) (N' F)) (wide C) (𝓝 (Sheaf.len I J)) :=
  (h'.height.sub (h.sup h').height).congr fun F => by rw [Hom.map_sup, sup_eq_right.2 s, exc]; ring

end GaussianFoundations.Cross
end
end

-- Zeros/RiemannZeta/RiemannHypothesisConsequences.lean
section
namespace GaussianFoundations.Zeros

theorem riemann (rh : RiemannHypothesis) : Riemann where
  summable := by simpa using (Zeta.formula rh).sparse.summable
  centre := by_contra fun h => Zeta.zeta_ne_zero one_half_pos (by simpa using apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  explicit := Zeta.explicit (Zeta.formula rh)
  narrow := Zeta.narrow (Zeta.formula rh)

end GaussianFoundations.Zeros
end

-- Motives/Readings/DisjointRegisters.lean
section
namespace GaussianFoundations.Motives.Readings
open Set GaussianFoundations.Flag
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] [Averages L] {ℓ : ℕ} {I : Type} (R : Readings L ℓ I) {D : PrimeDivisors L Nat.Primes}
  {l : Nat.Primes →₀ ℝ} {s : ℝ} {m m' : PrimePlace L → L.SubspaceFlag} {y y' z w : L.SubspaceFlag}

theorem from_average {S} (h : Avg D l s m) (o : ∀ ω, R.From S (m ω)) : R.From S (average D l s m) := fun t A le big σ τ U b => by
  have k ω := (in_kept (y := m ω)).1 fun t => o ω t A le big σ τ U b
  exact in_kept.2 ⟨by simp only [← average_aut h, (k _).1], average_aut h τ ▸ on_average (h.map (τ • ·)) fun ω => (k ω).2⟩ t

variable [Infinite I] {S T : Finset I} (d : Disjoint (S : Set I) T)
include d

theorem average_add (h : Avg D l s m) (k : IsMarks D m') (o : ∀ ω, R.From S (m ω)) (o' : ∀ ω, R.From T (m' ω)) :
    average D l s (fun ω => m ω + m' ω) = average D l s m + average D l s m' := by
  obtain ⟨τ, U, a, b⟩ := R.exists_apart d
  refine smul_left_cancel τ ?_
  rw [Aut.smul_add, ← average_aut h, ← average_aut (h.of_marks k), ← average_aut (h.of_marks (h.marks.map₂ k (· + ·)))]
  simp only [Aut.smul_add]
  exact average_add_apart (h.map (τ • ·)) (k.map (τ • ·)) (fun ω t => a (o ω t)) fun ω t => b (o' ω t)

theorem rampDist_add (v r) (o : R.From S y) (o' : R.From S z) (k : R.From T w) : rampDist v r (y + w) (z + w) = rampDist v r y z := by
  obtain ⟨τ, U, a, b⟩ := R.exists_apart d
  simpa only [← Aut.smul_add, rampDist_aut] using
    rampDist_add_apart v r (y := τ • y) (z := τ • z) (w := τ • w) (fun t => a (o t)) (fun t => a (o' t)) fun t => b (k t)

theorem midRampPairing_add_right (v r) (o : R.From S y) (o' : R.From S y') (u : R.From S z) (k : R.From T w) :
    midRampPairing v r y y' (z + w) = midRampPairing v r y y' z + (y.mean + y'.mean) / 2 * w.mean := by
  obtain ⟨τ, U, a, b⟩ := R.exists_apart d
  simpa only [← Aut.smul_add, midRampPairing_aut, mean_aut] using midRampPairing_add_disjoint_right v r (y := τ • y) (y' := τ • y') (z := τ • z) (w := τ • w)
    (fun t => a (o t)) (fun t => a (o' t)) (fun t => a (u t)) fun t => b (k t)

omit d in
theorem midRampPairing_add_left (D : PrimeDivisors L Nat.Primes) (p) : ∀ᵐ v ∂placesOver D p, ∀ {S T : Finset I} {y y' z w w' : L.SubspaceFlag} (r), Disjoint (S : Set I) T →
    R.From S y → R.From S y' → R.From S z → R.From T w → R.From T w' →
      midRampPairing v r (y + w) (y' + w') z = midRampPairing v r y y' z + (w.mean + w'.mean) / 2 * z.mean :=
  (midRampPairing_add_disjoint_left D p).mono fun v h S T y y' z w w' r d o o' u k k' => by
    obtain ⟨τ, U, a, b⟩ := R.exists_apart d
    simpa only [← Aut.smul_add, midRampPairing_aut, mean_aut] using h r U (τ • y) (τ • y') (τ • z) (τ • w) (τ • w')
      (fun t => a (o t)) (fun t => a (o' t)) (fun t => a (u t)) (fun t => b (k t)) fun t => b (k' t)

end GaussianFoundations.Motives.Readings
end

