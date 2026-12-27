import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftCost27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupWeight27
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedSharp27

open MeasureTheory Finset Real ComplexConjugate

namespace P61.Base.Packet
noncomputable section

variable (B : Base) (τ : ℝ)
variable {E : Finset (ℕ × ℤ)} {i t : ℕ × ℤ}

def envelopes (U : (ℕ × ℤ) → ShiftHat.Table) (i : ℕ × ℤ) := ShiftHat.envelope (U i)
def sizeBound (i : ℕ × ℤ) := ShiftHat.cost B i * ShiftHat.bumpCost

theorem modulated_eq (U : (ℕ × ℤ) → ShiftHat.Table) (i : ℕ × ℤ) :
    modulated B (envelopes U i) i = ShiftHat.interp B U i := by
  funext y
  exact mul_comm _ _

theorem modulated_eval {U : (ℕ × ℤ) → ShiftHat.Table} (h : ShiftHat.Row B E U i)
    (ht : t ∈ E) :
    (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2),
      modulated B (envelopes U i) i y * e (-(B.lam t / B.q) * y)) =
        if t = i then 1 else 0 := by
  rw [modulated_eq]
  exact h.eval _ ht

theorem interior_bar (i : ℕ × ℤ) : interior B τ (barFreq i) = interior B τ i := by
  simp [interior, scale, mass_eq, barFreq]

theorem firstFactor_bar (j : ℕ) (i : ℕ × ℤ) :
    B.firstFactor j (barFreq i) = conj (B.firstFactor j i) := by
  have he (x : ℝ) : e (-x) = conj (e x) := by
    rw [e, e, ← Complex.exp_conj]
    congr 1
    simp [map_ofNat]
  have hlam : B.lam (barFreq i) = -B.lam i := by simp [lam, barFreq]
  have hμ : B.mu (barFreq i) = -B.mu i := by simp [mu, barFreq]
  have hθ : B.theta (barFreq i) = -B.theta i := by
    rw [theta, theta, hlam, hμ, slope, slope]
    ring
  simp only [firstFactor, firstAmplitude, hlam, hμ, hθ, map_mul, map_sub, map_one, ← he]
  ring_nf

variable {B τ} {target : ℕ × ℤ → ℂ} {U : (ℕ × ℤ) → ShiftHat.Table}
  {R δ κ : ℝ}

theorem scaled_bar (hr : ShiftHat.Row B E U i) (ha : target (barFreq i) = conj (target i))
    (τ y : ℝ) :
    scaled B τ target (envelopes U) (barFreq i) y =
      conj (scaled B τ target (envelopes U) i y) := by
  rw [scaled, scaled, modulated_eq, modulated_eq, hr.conjugate, ha, interior_bar,
    firstFactor_bar, map_mul, map_div₀]

def group (B : Base) (τ : ℝ) (E : Finset (ℕ × ℤ)) (n : ℕ) :=
  E.filter fun i => interior B τ i + 1 = n

def blocks (B : Base) (τ : ℝ) (E : Finset (ℕ × ℤ)) (target : ℕ × ℤ → ℂ)
    (U : (ℕ × ℤ) → ShiftHat.Table) (n : ℕ) (y : ℝ) : ℝ :=
  (∑ i ∈ group B τ E n, scaled B τ target (envelopes U) i y).re

theorem blocks_eq (hr : ∀ i ∈ E, ShiftHat.Row B E U i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (ha : InBall E (weight B τ) R target) (n : ℕ) (y : ℝ) :
    (blocks B τ E target U n y : ℂ) =
      ∑ i ∈ group B τ E n, scaled B τ target (envelopes U) i y := by
  let F := group B τ E n
  let f := fun i => scaled B τ target (envelopes U) i y
  have hc (i) (hi : i ∈ F) : barFreq i ∈ F := by
    obtain ⟨hi, hj⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hb _ hi, by rw [interior_bar]; exact hj⟩
  have he : conj (∑ i ∈ F, f i) = ∑ i ∈ F, f i := by
    rw [map_sum]
    refine sum_bij' (fun i _ => barFreq i) (fun i _ => barFreq i) hc hc
      (fun _ _ => barFreq_barFreq _) (fun _ _ => barFreq_barFreq _) ?_
    intro i hi
    have hi' := (mem_filter.mp hi).1
    exact (scaled_bar (hr _ hi') (ha.1 _ hi') τ y).symm
  have him := congrArg Complex.im he
  rw [Complex.conj_im] at him
  change (↑(∑ i ∈ F, f i).re : ℂ) = ∑ i ∈ F, f i
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

theorem blocks_sorted (hr : ∀ i ∈ E, ShiftHat.Row B E U i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (ha : InBall E (weight B τ) R target) :
    Sorted (blocks B τ E target U) E (interior B τ) (scaled B τ target (envelopes U)) := by
  intro j y _
  rw [blocks_eq hr hb ha]
  simp only [group, Nat.add_right_cancel_iff]

def charge (B : Base) (τ : ℝ) (target : ℕ × ℤ → ℂ) (i : ℕ × ℤ) : ℝ :=
  ‖target i / B.firstFactor (interior B τ i) i‖ *
    (sizeBound B i * exp (124 * scale B τ i))

def majorant (B : Base) (τ : ℝ) (E : Finset (ℕ × ℤ)) (target : ℕ × ℤ → ℂ) (n : ℕ) :=
  ∑ i ∈ group B τ E n, charge B τ target i

def largeWidth (τ : ℝ) := 13 * π / τ^2

theorem blocks_gevrey (hτ : 0 < τ) (hl : 24 ≤ largeWidth τ)
    (hr : ∀ i ∈ E, ShiftHat.Row B E U i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (ha : InBall E (weight B τ) R target) (n : ℕ) :
    gevrey (largeWidth τ) (fun y => (blocks B τ E target U n y : ℂ))
      (majorant B τ E target n) := by
  have hp : 0 < largeWidth τ := by linarith
  simp_rw [blocks_eq hr hb ha]
  refine (gevrey.productBounds B hp).toSumBounds.sum (group B τ E n)
    (scaled B τ target (envelopes U)) (charge B τ target) ?_
  intro i hi
  exact (gevrey.const hp _).mul
    (((hr i (mem_filter.mp hi).1).gevreyG.mono_parameter hl).mul
      (SeedDecay.gevrey_wave_scaled B hτ i))

theorem length_cost (B : Base) {C : ℝ} (hc : 0 ≤ C) (hC : C ≤ B.α) (hτ : 0 < τ)
    (i : ℕ × ℤ) :
    C^(interior B τ i + 1) * B.α^(interior B τ i + 1) ≤
      C * B.α * exp (2 * scale B τ i) := by
  have hA := log_pos (show 1 < B.α by linarith [B.alpha_ge])
  have ha := B.alpha_pos
  have hs : 0 ≤ scale B τ i := by unfold scale; positivity
  have hj : (interior B τ i : ℝ) * log B.α ≤ scale B τ i :=
    (le_div_iff₀ hA).mp (Nat.floor_le (div_nonneg hs hA.le))
  have hh : B.α ^ interior B τ i ≤ exp (scale B τ i) := by
    rwa [← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp]
  rw [pow_succ, pow_succ, mul_mul_mul_comm, mul_comm _ (C * B.α), two_mul, exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((pow_le_pow_left₀ hc hC _).trans hh) hh
    (by positivity) (by positivity)) (by positivity)

theorem scale_bound {s : ℝ} (hs : 0 ≤ s) : exp (√s / 4) * exp (-(2 * s)) ≤ 3 := by
  rw [← exp_add]
  refine (exp_le_exp.mpr ?_).trans (le_trans (exp_one_lt_d9.le) (by norm_num))
  nlinarith [sq_nonneg (√s - 1), sq_sqrt hs]

theorem charge_le {C Z : ℝ} (hc : 0 ≤ C) (hC : C ≤ B.α) (hτ : 0 < τ)
    (hZ : 0 ≤ Z) (hi : B.Valid i)
    (hg : B.mass i ^ 5 * sizeBound B i ≤ Z * exp (√(scale B τ i) / 4))
    (hμ : |B.mu i| * B.α⁻¹ ^ (interior B τ i + 1) ≤ 1/4)
    (ha : ‖target i‖ * weight B τ i ≤ R) :
    C ^ (interior B τ i + 1) * charge B τ target i ≤
      3 * C * B.α * Z * R * (B.mass i)⁻¹ ^ 2 := by
  let n := interior B τ i + 1
  let s := scale B τ i
  let m := B.mass i
  have hm : 1 ≤ m := B.one_le_mass hi
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hG : 0 ≤ sizeBound B i := by
    have hp := Seed.raw_integral (by norm_num : (0:ℝ) < 1/10)
    unfold sizeBound ShiftHat.cost ShiftHat.bumpCost
    positivity
  have hs : 0 ≤ s := by unfold s scale; positivity
  have hα := B.alpha_pos
  have hR : 0 ≤ R := (mul_nonneg (norm_nonneg _) (exp_pos _).le).trans ha
  have hw : weight B τ i = exp (128 * s) := by
    unfold weight s scale
    congr 1
    ring
  have hz : m^2 * sizeBound B i ≤ Z * exp (√s / 4) * m⁻¹ ^ 2 := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      _ = m^4 * sizeBound B i := by ring
      _ ≤ m^5 * sizeBound B i :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hm (by decide)) hG
      _ ≤ _ := hg
  rw [charge, norm_div, div_eq_mul_inv]
  calc
    _ ≤ C^n * (‖target i‖ * (m^2 * B.α^n) * (sizeBound B i * exp (124 * s))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (B.firstFactor_inv hi hμ) (norm_nonneg _))
        (by positivity)) (by positivity)
    _ = (C^n * B.α^n) * ‖target i‖ * (m^2 * sizeBound B i) * exp (124*s) := by ring
    _ ≤ (C * B.α * exp (2*s)) * ‖target i‖ * (Z * exp (√s / 4) * m⁻¹ ^ 2) *
          exp (124*s) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_right (length_cost B hc hC hτ i) (norm_nonneg _)) hz
          (by positivity) (by positivity)) (exp_pos _).le
    _ = C * B.α * Z * (‖target i‖ * weight B τ i) *
          (exp (√s / 4) * exp (-(2*s))) * m⁻¹ ^ 2 := by
      rw [hw]
      have he : exp (2*s) * exp (124*s) = exp (128*s) * exp (-(2*s)) := by
        rw [← exp_add, ← exp_add]
        congr 1
        ring
      linear_combination C * B.α * Z * ‖target i‖ * exp (√s / 4) * m⁻¹ ^ 2 * he
    _ ≤ C * B.α * Z * R * 3 * m⁻¹ ^ 2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left ha (by positivity)) (scale_bound hs)
          (by positivity) (by positivity)) (sq_nonneg _)
    _ = _ := by unfold m; ring

theorem budget_le {C Z : ℝ} (hc : 0 ≤ C) (hC : C ≤ B.α) (hτ : 0 < τ)
    (hZ : 0 ≤ Z) (hv : ∀ i ∈ E, B.Valid i)
    (hg : ∀ i ∈ E, B.mass i ^ 5 * sizeBound B i ≤ Z * exp (√(scale B τ i) / 4))
    (hμ : ∀ i ∈ E, |B.mu i| * B.α⁻¹ ^ (interior B τ i + 1) ≤ 1/4)
    (hR : 0 ≤ R) (ha : InBall E (weight B τ) R target) (N : ℕ) :
    (∑ j ∈ range N, C^(j+1) * majorant B τ E target (j+1)) ≤ 24*C*B.α*Z*R := by
  have hα := B.alpha_pos
  simp only [majorant, group, Nat.add_right_cancel_iff, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ E, 3*C*B.α*Z*R*(B.mass i)⁻¹ ^ 2 := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_ite_eq]
      split
      · exact charge_le hc hC hτ hZ (hv _ hi) (hg _ hi) (hμ _ hi) (ha.2 _ hi)
      · positivity
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (B.sum_inv_mass_sq hv) (by positivity)).trans
        (le_of_eq (by ring))

theorem blocks_support (hr : ∀ i ∈ E, ShiftHat.Row B E U i)
    (hb : ∀ i ∈ E, barFreq i ∈ E) (ha : InBall E (weight B τ) R target)
    (n : ℕ) (y : ℝ) (hy : blocks B τ E target U n y ≠ 0) :
    |y| ≤ 51 / 110 := by
  by_contra h
  apply hy
  apply Complex.ofReal_eq_zero.mp
  rw [blocks_eq hr hb ha]
  refine sum_eq_zero fun i hi => ?_
  have hz : ShiftHat.interp B U i y = 0 := by
    by_contra hn
    exact h ((hr _ (mem_filter.mp hi).1).supportJ _ hn)
  rw [scaled, modulated_eq, hz, mul_zero]

theorem blocks_small {Z : ℝ} (hk : 0 < κ) (hC : 2 / κ ≤ B.α)
    (hτ : 0 < τ) (hl : 24 ≤ largeWidth τ) (hZ : 0 ≤ Z)
    (hv : ∀ i ∈ E, B.Valid i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (hr : ∀ i ∈ E, ShiftHat.Row B E U i)
    (hg : ∀ i ∈ E, B.mass i ^ 5 * sizeBound B i ≤ Z * exp (√(scale B τ i) / 4))
    (hμ : ∀ i ∈ E, |B.mu i| * B.α⁻¹ ^ (interior B τ i + 1) ≤ 1/4)
    (hR : 0 ≤ R) (ha : InBall E (weight B τ) R target)
    (hcost : 24 * (2 / κ) * B.α * Z * R ≤ κ * δ / 2) :
    SmallBlocks (blocks B τ E target U) δ κ (majorant B τ E target) := by
  have h := blocks_gevrey hτ hl hr hb ha
  refine ⟨fun n => ?_, fun n y hy => ?_, fun n y => ?_, fun n => ?_⟩
  · exact (Seed.ofReal_smooth_iff.mp (h n).smooth).continuous.measurable
  · exact (blocks_support hr hb ha n y hy).trans (by norm_num)
  · simpa using (h n).norm_le y
  · exact (budget_le (by positivity) hC hτ hZ hv hg hμ hR ha n).trans hcost

theorem build (hτ : 0 < τ) (hl : 24 ≤ largeWidth τ) (hδ : 0 < δ) (hk : 0 < κ) :
    ∃ Z β : ℝ, 1 ≤ Z ∧ 0 < β ∧ β ≤ 1 ∧
      (∀ (B : Base) (i : ℕ × ℤ), B.Valid i →
        B.mass i ^ 5 * sizeBound B i ≤ Z * exp (√(scale B τ i) / 4)) ∧
      ∀ B : Base, 2 / κ ≤ B.α → ShiftHat.phaseThreshold τ ≤ B.α →
      ∀ E : Finset (ℕ × ℤ), (∀ i ∈ E, B.Valid i) → (∀ i ∈ E, barFreq i ∈ E) →
      ∃ U, (∀ i ∈ E, ShiftHat.Row B E U i) ∧
      ∀ target, InBall E (weight B τ) (β * B.α⁻¹) target →
        Sorted (blocks B τ E target U) E (interior B τ) (scaled B τ target (envelopes U)) ∧
        SmallBlocks (blocks B τ E target U) δ κ (majorant B τ E target) ∧
        ∀ n, gevrey (largeWidth τ) (fun y => (blocks B τ E target U n y : ℂ))
          (majorant B τ E target n) := by
  obtain ⟨Z, hZ, hg⟩ := ShiftHat.cost_envelope hτ
  have hZ₀ := zero_lt_one.trans_le hZ
  let β := min 1 (κ * δ / (48 * (2 / κ) * Z))
  have hb₀ : 0 < β := by unfold β; positivity
  refine ⟨Z, β, hZ, hb₀, min_le_left _ _, hg, ?_⟩
  intro B hC hB E hv hb
  obtain ⟨U, hr⟩ := ShiftHat.finite_interpolation B (fun i hi => (hv i hi).1) hb
  refine ⟨U, hr, fun target ha => ⟨blocks_sorted hr hb ha, ?_, blocks_gevrey hτ hl hr hb ha⟩⟩
  refine blocks_small hk hC hτ hl hZ₀.le hv hb hr (fun i hi => hg B i (hv i hi))
    (fun i _ => ShiftHat.last_phase hτ B hB i) (mul_nonneg hb₀.le B.r_pos.le) ha ?_
  have hβ : β * (48 * (2/κ) * Z) ≤ κ * δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hα := B.alpha_pos
  rw [show 24 * (2 / κ) * B.α * Z * (β * B.α⁻¹) = β * (48 * (2/κ) * Z) / 2 by
        field_simp; ring]
  exact div_le_div_of_nonneg_right hβ (by norm_num)

end
end P61.Base.Packet
