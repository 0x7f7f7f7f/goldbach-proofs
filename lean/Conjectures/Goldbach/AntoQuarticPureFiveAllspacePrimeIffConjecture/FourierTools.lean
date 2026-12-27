import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FourierGrid
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Embeddings
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
section

/-! Detection on a diagonal action with one chosen expanding coordinate. -/

open Finset MeasureTheory Filter Quartic5.Rank
open scoped Classical BigOperators Topology

noncomputable section
namespace Quartic5.Fejer

variable {X G : Type} [CommGroup G] [AddCommGroup X] [MetricSpace X] [MeasurableSpace X]
  {M : Model G X} {ν : Measure X} {g : G}

/-- The two signed real coordinates and the modulus on the complex plane. -/
def axisValue (x : Space) : Axis → ℝ := ![x.1 0,x.1 1,‖x.2‖]

lemma axisValue_mul (x y : Space) (i : Axis) :
    axisValue (x*y) i = axisValue x i * axisValue y i := by
  fin_cases i <;> simp [axisValue,norm_mul]

lemma axisValue_one (i : Axis) : axisValue 1 i = 1 := by
  fin_cases i <;> simp [axisValue]

lemma axisValue_bound (x : Space) (i : Axis) : |axisValue x i| ≤ ‖x‖ := by
  fin_cases i
  · exact real_le_norm x 0
  · exact real_le_norm x 1
  · simpa [axisValue] using norm_snd_le x

lemma norm_le_axes {x : Space} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, |axisValue x j| ≤ B) :
    ‖x‖ ≤ B := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · refine (pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_
    fin_cases j
    · simpa [axisValue] using h 0
    · simpa [axisValue] using h 1
  · simpa [axisValue] using h 2

/-- Rescale the word box by a balancing unit. -/
theorem word_bound {H : M.Grid ν} (hf : H.Fine g)
    {n : ℕ} {x y : X} (hx : word (M.op g) H.tag (n+1) x = word (M.op g) H.tag (n+1) y)
    {B : ℝ} (hb : 0 ≤ B) {m : ℕ} [NeZero m] {u : G}
    (hu : ∀ j : Axis, (m : ℝ) * |axisValue (M.α u) j| ≤
      B * (if j = 0 then |M.r g 0| ^ n else 1)) :
    m * ‖M.α u * H.lift x - M.α u * H.lift y‖ ≤ B * H.D := by
  have h0 : H.tag x = H.tag y := by
    simpa only [Function.comp_apply, Function.iterate_zero_apply] using
      word_reads (M.op g) H.tag (Nat.zero_lt_succ n) hx
  have h₁ := word_reads (M.op g) H.tag (Nat.lt_succ_self n) hx
  have hd := H.diam _ _ h0
  have he : ‖M.α (g^n) * (H.lift x - H.lift y)‖ ≤ H.D := by
    rw [← H.unroll hf n hx]
    exact H.diam _ _ h₁
  have hp : (0 : ℝ) < m := by exact_mod_cast NeZero.pos m
  have hD := H.Dpos
  rw [← mul_sub, mul_comm (m : ℝ), ← le_div_iff₀ hp]
  refine norm_le_axes (by positivity) fun j => ?_
  rw [axisValue_mul, abs_mul, le_div_iff₀ hp, mul_comm _ (m : ℝ), ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  split
  · rename_i h
    subst j
    have h' := (axisValue_bound _ 0).trans he
    rw [axisValue_mul,abs_mul] at h'
    change |M.r (g^n) 0| * _ ≤ _ at h'
    rwa [M.α_pow,abs_pow] at h'
  · rw [one_mul]
    exact (axisValue_bound _ j).trans hd

def aligned (M : Model G X) (u : ℕ → G) (V : Fin 4 → X → ℂ) (n : ℕ) (j : Fin 4) (x : X) :
    ℂ := V j (M.op (u n) x)

variable {m : ℕ → ℕ} [∀ n, NeZero (m n)] {u : ℕ → G} {V : Fin 4 → X → ℂ}

/-- A coordinate Lipschitz estimate in the real cover suffices for word detection. -/
theorem aligned_close {H : M.Grid ν} (hf : H.Fine g)
    {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ j : Axis, (m n : ℝ) * |axisValue (M.α (u n)) j| ≤
      B * (if j = 0 then |M.r g 0| ^ (n-1) else 1))
    (hc : ∀ j a b, ‖V j (M.π a) - V j (M.π b)‖ ≤ K * ‖a-b‖) :
    ∀ᶠ n in atTop, ∀ x y, word (M.op g) H.tag n x = word (M.op g) H.tag n y →
      ∀ j, (m n : ℝ) * ‖aligned M u V n j x - aligned M u V n j y‖ ≤ K * (B * H.D) := by
  filter_upwards [hu, eventually_gt_atTop 0] with n hn hn' x y hxy j
  cases n with
  | zero => omega
  | succ n =>
      have hw := word_bound hf hxy hb hn
      have hc' := hc j (M.α (u (n+1)) * H.lift x) (M.α (u (n+1)) * H.lift y)
      rw [M.equiv, M.equiv, H.proj, H.proj] at hc'
      exact (mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg _)).trans
        ((mul_left_comm _ _ _).le.trans (mul_le_mul_of_nonneg_left hw hk))

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [Nonempty Y]
  [BorelSpace X] [CompactSpace X] [IsTopologicalAddGroup X]

/-- Uniform randomized detector with a fixed supply of low-entropy components.
All tests use one direction and a balanced cube at each allowed length. -/
theorem rank_detector {μ : Y → ProbabilityMeasure X} (hμ : Continuous μ)
    {h : Y → ℝ} (hh : Continuous h) (hle : ∀ y, h y ≤ 1)
    (hl : ∀ y, ∀ {A : Type} [Fintype A] {P : X → A}, Quartic5.Rank.Label P →
      lowComponent (μ y) (M.op g) P (h y))
    (N : ℕ) {ε γ B K : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hsup : ∀ y, ∃ f : Y → ℝ, Continuous f ∧ Compatible μ f ∧
      (∀ z, f z ≤ h z) ∧ h y < f y + ε)
    (hc : ∀ j, Continuous (V j)) (hv : ∀ j x, ‖V j x‖ = 1)
    (hb : 0 ≤ B) (hk : 0 ≤ K)
    (hu : ∀ᶠ n : ℕ in atTop, ∀ j : Axis, (m n : ℝ) * |axisValue (M.α (u n)) j| ≤
      B * (if j = 0 then |M.r g 0| ^ (n-1) else 1))
    (hV : ∀ j a b, ‖V j (M.π a) - V j (M.π b)‖ ≤ K * ‖a-b‖) :
    ∃ (s : Finset (Choice (fun n => Node (m n)) N γ)) (p : s → ℝ),
      (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1 ∧
      ∀ y, h y - 4 * ε <
        ∑ j : s, p j * ∫ x, j.val.test (gridTest m (aligned M u V)) x ∂(μ y) := by
  let y := Classical.arbitrary Y
  obtain ⟨H,hf⟩ := Model.Grid.fine_exists M (μ y) g
  exact grid_detector hμ (M.op g).continuous.measurable H.label hh hle
    (fun z => hl z H.label) N hγ hε hε' hsup
    (fun n j => (hc j).comp (M.op (u n)).continuous)
    (fun _ j _ => hv j _) (aligned_close hf hb hk hu hV)

end Quartic5.Fejer

end
end

section

/-! Balanced boxes for a unit with a single expanding place. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer


def span (ℓ : ℝ) (n : ℕ) : ℝ := ((n - 1 : ℕ) : ℝ) * ℓ

def mesh (ℓ : ℝ) (n : ℕ) : ℕ := max 1 ⌊Real.exp (span ℓ n / 4)⌋₊

instance mesh_ne (ℓ : ℝ) (n : ℕ) : NeZero (mesh ℓ n) :=
  ⟨ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))⟩

def meshScore (ℓ : ℝ) (n : ℕ) : ℝ := Real.log (Fintype.card (Node (mesh ℓ n)) : ℝ)

theorem mesh_upper {ℓ : ℝ} (hl : 0 ≤ ℓ) (n : ℕ) :
    (mesh ℓ n : ℝ) ≤ Real.exp (span ℓ n / 4) := by
  unfold mesh
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp_iff.mpr (by unfold span; positivity))
    (Nat.floor_le (Real.exp_pos _).le)

theorem mesh_lower (ℓ : ℝ) (n : ℕ) :
    Real.exp (span ℓ n / 4) ≤ 2 * (mesh ℓ n : ℝ) := by
  let x := Real.exp (span ℓ n / 4)
  have hm : (1 : ℝ) ≤ (mesh ℓ n : ℝ) := by
    exact_mod_cast (show 1 ≤ mesh ℓ n from le_max_left _ _)
  have hf : (⌊x⌋₊ : ℝ) ≤ (mesh ℓ n : ℝ) := by
    exact_mod_cast (show ⌊x⌋₊ ≤ mesh ℓ n from le_max_right _ _)
  change x ≤ _
  linarith [Nat.lt_floor_add_one x]

theorem meshScore_eq (ℓ : ℝ) (n : ℕ) :
    meshScore ℓ n = 4 * Real.log (mesh ℓ n : ℝ) := by
  change Real.log (Fintype.card (Fin 4 → ZMod (mesh ℓ n)) : ℝ) = _
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Real.log_pow]
  norm_num

theorem meshScore_nonneg (ℓ : ℝ) (n : ℕ) : 0 ≤ meshScore ℓ n := by
  rw [meshScore_eq]
  have hm : (1 : ℝ) ≤ (mesh ℓ n : ℝ) := by
    exact_mod_cast (show 1 ≤ mesh ℓ n from le_max_left _ _)
  exact mul_nonneg (by norm_num) (Real.log_nonneg hm)

theorem meshScore_upper {ℓ : ℝ} (hl : 0 ≤ ℓ) (n : ℕ) :
    meshScore ℓ n ≤ (n : ℝ) * ℓ := by
  have hm : (0 : ℝ) < (mesh ℓ n : ℝ) := by exact_mod_cast NeZero.pos _
  have h := (Real.log_le_iff_le_exp hm).mpr (mesh_upper hl n)
  rw [meshScore_eq]
  refine le_trans (b := span ℓ n) (by linarith) ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) hl

theorem meshScore_lower {ℓ : ℝ} (hl : 0 ≤ ℓ) (n : ℕ) :
    (n : ℝ) * ℓ - (ℓ + 4 * Real.log 2) ≤ meshScore ℓ n := by
  have hm : (0 : ℝ) < (mesh ℓ n : ℝ) := by exact_mod_cast NeZero.pos _
  have h := (Real.le_log_iff_exp_le (by positivity)).mpr (mesh_lower ℓ n)
  rw [Real.log_mul (by norm_num) hm.ne'] at h
  have hp : (n : ℝ) * ℓ ≤ span ℓ n + ℓ := by
    have h1 : (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n ≤ n-1+1 by omega)
    simpa [span, add_mul] using mul_le_mul_of_nonneg_right h1 hl
  rw [meshScore_eq]
  linarith


abbrev Plane := Axis → ℝ

/-- Logarithms use the local degrees. The translation at the complex
place occurs twice in the logarithm of a norm. -/
def axisBox (i : Axis) (t : ℝ) (j : Axis) : ℝ :=
  (if j = i then t else 0) - (mult j:ℝ)*t/4

theorem axisBox_sum (i : Axis) (t : ℝ) : ∑ j, axisBox i t j = 0 := by
  simp [axisBox, sum_sub_distrib,Fin.sum_univ_three,mult]
  fin_cases i <;> norm_num <;> ring

theorem mesh_balance {ℓ B : ℝ} (hl : 0 ≤ ℓ)
    {i : Axis} {n : ℕ} {a : Plane}
    (ha : ∀ j, |a j| ≤ B * Real.exp (axisBox i (span ℓ n) j / (mult j:ℝ))) (j : Axis) :
    (mesh ℓ n : ℝ) * |a j| ≤ B * (if j = i then Real.exp (span ℓ n / (mult j:ℝ)) else 1) := by
  have hp : (0:ℝ) < mult j := by exact_mod_cast mult_pos j
  calc
    _ ≤ Real.exp (span ℓ n/4) * (B * Real.exp (axisBox i (span ℓ n) j / (mult j:ℝ))) :=
      mul_le_mul (mesh_upper hl n) (ha j) (abs_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, ←Real.exp_add, axisBox]
      split
      · congr 2
        field_simp
        ring
      · rw [show span ℓ n/4 + (0-(mult j:ℝ)*span ℓ n/4)/mult j = 0 by field_simp; ring,
          Real.exp_zero]

end Quartic5.Fejer
end
end
