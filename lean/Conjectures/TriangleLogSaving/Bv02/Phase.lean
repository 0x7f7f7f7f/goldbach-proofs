import Conjectures.TriangleLogSaving.Bv02.Base

open Filter Finset Topology
noncomputable section
namespace BV

def step (M : ℕ) : ℝ := 1 / (M:ℝ)^2
def freq (M n : ℕ) : ℝ := a n * step M
def pick (v : ℝ) (M j : ℕ) : ℕ := ⌊(M:ℝ)*v⌋₊ + 1 + j
def limFreq (v : ℝ) : ℝ := 2 * Real.pi * Real.sqrt 2 * v^2

theorem step_lim : Tendsto step atTop (𝓝 0) := by
  unfold step
  simpa [div_pow] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2

theorem pick_ok {v : ℝ} (hv : 0 < v) (hv' : v < 1) (j : ℕ) :
    ∀ᶠ M : ℕ in atTop, pick v M j ∈ Icc 1 M := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop ((1 + j : ℝ)/(1-v)))
  filter_upwards [ht] with M hM
  have hm : 1 + (j:ℝ) ≤ (M:ℝ) * (1-v) :=
    (div_le_iff₀ (by linarith : 0 < 1-v)).mp hM
  apply mem_Icc.mpr
  unfold pick
  refine ⟨by omega, ?_⟩
  have hf := Nat.floor_le (show 0 ≤ (M:ℝ)*v by positivity)
  exact_mod_cast (show (⌊(M:ℝ)*v⌋₊:ℝ)+1+(j:ℝ) ≤ (M:ℝ) by linarith)

theorem freq_lim {v : ℝ} (hv : 0 < v) (j : ℕ) :
    Tendsto (fun M => freq M (pick v M j)) atTop (𝓝 (limFreq v)) := by
  have hj := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht : Tendsto (fun M : ℕ => (pick v M j:ℝ)/M) atTop (𝓝 v) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun M : ℕ => v + (1 + (j:ℝ)) * (1/(M:ℝ))) atTop (𝓝 v) from
        by simpa using (hj.const_mul (1 + (j:ℝ))).const_add v)
    · filter_upwards [eventually_gt_atTop 0] with M hM
      apply (le_div_iff₀ (by positivity : (0:ℝ)<M)).mpr
      unfold pick
      push_cast
      linarith [Nat.lt_floor_add_one ((M:ℝ)*v), Nat.cast_nonneg (α := ℝ) j]
    · filter_upwards [eventually_gt_atTop 0] with M hM
      apply (div_le_iff₀ (by positivity : (0:ℝ)<M)).mpr
      unfold pick
      push_cast
      have hm : (M:ℝ) ≠ 0 := by positivity
      rw [add_mul, mul_assoc, one_div, inv_mul_cancel₀ hm]
      linarith [Nat.floor_le (show 0 ≤ (M:ℝ)*v by positivity)]
  have hl := ((ht.mul hj).add ((ht.pow 2).const_mul (Real.sqrt 2))).const_mul (2*Real.pi)
  simp only [mul_zero, zero_add] at hl
  rw [limFreq,mul_assoc (2*Real.pi)]
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  dsimp only [freq, a, step]
  have hm : (M:ℝ) ≠ 0 := by positivity
  field_simp

def phase (v : ℝ) (M : ℕ) (j : ℕ) : ℝ × ℝ :=
  (Real.cos (a (pick v M j)), Real.sin (a (pick v M j)))

def goodPhase (q : ℕ → ℝ × ℝ) : Prop :=
  ∀ X Y : ℝ, (∀ j, (q j).1 * X - (q j).2 * Y = 0) → X = 0 ∧ Y = 0

private def det (p q : ℝ × ℝ) := p.2*q.1 - p.1*q.2
private def dot (p q : ℝ × ℝ) := p.1*q.1 + p.2*q.2
private def cross (q : ℕ → ℝ × ℝ) : ℝ :=
  det (q 2) (q 1) * dot (q 1) (q 0) - dot (q 2) (q 1) * det (q 1) (q 0)

private theorem cross_ne : Real.sin (4 * Real.pi * Real.sqrt 2) ≠ 0 := by
  intro he
  obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp he
  apply (irrational_sqrt_two.natCast_mul (show (4:ℕ) ≠ 0 by decide)).ne_int m
  apply mul_right_cancel₀ Real.pi_ne_zero
  push_cast
  linarith

private theorem cross_phase (v : ℝ) (M : ℕ) :
    cross (phase v M) = Real.sin (4 * Real.pi * Real.sqrt 2) := by
  have he : 4 * Real.pi * Real.sqrt 2 =
      (a (pick v M 2) - a (pick v M 1)) - (a (pick v M 1) - a (pick v M 0)) := by
    simp only [a, pick, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_zero]
    ring
  rw [he, Real.sin_sub, Real.sin_sub, Real.cos_sub, Real.cos_sub, Real.sin_sub]
  rfl

private theorem cross_good (q : ℕ → ℝ × ℝ) (h : cross q ≠ 0) : goodPhase q := by
  intro X Y hz
  have hh (i j : ℕ) : det (q i) (q j) * X = 0 ∧ det (q i) (q j) * Y = 0 := by
    unfold det
    constructor
    · linear_combination (q i).2 * hz j - (q j).2 * hz i
    · linear_combination (q i).1 * hz j - (q j).1 * hz i
  constructor
  · apply (mul_eq_zero.mp (show cross q * X = 0 from ?_)).resolve_left h
    unfold cross
    linear_combination dot (q 1) (q 0) * (hh 2 1).1 - dot (q 2) (q 1) * (hh 1 0).1
  · apply (mul_eq_zero.mp (show cross q * Y = 0 from ?_)).resolve_left h
    unfold cross
    linear_combination dot (q 1) (q 0) * (hh 2 1).2 - dot (q 2) (q 1) * (hh 1 0).2

theorem phase_limit (v : ℝ) (M : ℕ → ℕ) :
    ∃ q : ℕ → ℝ × ℝ, goodPhase q ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ j, Tendsto (fun n => phase v (M (ψ n)) j) atTop (𝓝 (q j)) := by
  have hk : IsCompact {q : ℕ → ℝ × ℝ | ∀ j, q j ∈
      Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc.prod isCompact_Icc)
  obtain ⟨q, -, ψ, hψ, hq⟩ := hk.tendsto_subseq (x := fun n => phase v (M n)) (by
    intro n j
    exact ⟨⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, Real.neg_one_le_sin _, Real.sin_le_one _⟩)
  refine ⟨q, cross_good q ?_, ψ, hψ, tendsto_pi_nhds.mp hq⟩
  have hc : Continuous cross := by unfold cross det dot; fun_prop
  have ht := (hc.tendsto q).comp hq
  have he : cross q = Real.sin (4 * Real.pi * Real.sqrt 2) :=
    tendsto_nhds_unique ht (by simp only [Function.comp_def, cross_phase]; exact tendsto_const_nhds)
  exact he.symm ▸ cross_ne

end BV
