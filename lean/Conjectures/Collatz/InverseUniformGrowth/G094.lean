import Conjectures.Collatz.InverseUniformGrowth.G075
import Mathlib.Analysis.SpecialFunctions.Exp
section
 



noncomputable section

namespace Ternary.PowerWindows

open Real

 
def dyadic (a j : ℕ) : ℕ := 2 ^ j * a

theorem dyadic_zero (a : ℕ) : dyadic a 0 = a := by simp [dyadic]

theorem dyadic_succ (a j : ℕ) : dyadic a (j + 1) = 2 * dyadic a j := by
  simp only [dyadic, pow_succ', mul_assoc]

theorem le_dyadic (a j : ℕ) : a ≤ dyadic a j := by
  simpa [dyadic] using Nat.mul_le_mul_right a (one_le_pow₀ (n := j) (by decide : 1 ≤ 2))

theorem pow_le_dyadic {a : ℕ} (ha : 1 ≤ a) (j : ℕ) : (2 : ℝ) ^ j ≤ dyadic a j := by
  have h : 2 ^ j ≤ dyadic a j := by
    simpa [dyadic] using Nat.mul_le_mul_left (2 ^ j) ha
  exact_mod_cast h

 
def Doubling (r : ℕ → ℝ) (ε K : ℝ) (a₀ : ℕ) : Prop :=
  ∀ a ≥ a₀, r a ≤ exp (ε * a) → r (2 * a) ≤ K * r a

theorem dyadic_bound {r : ℕ → ℝ} {ε K : ℝ} {a₀ : ℕ}
    (hK : 1 ≤ K) (hK₀ : K ≤ exp (ε * a₀)) (h₀ : r a₀ ≤ exp (ε * a₀))
    (hs : Doubling r ε K a₀) (j : ℕ) :
    r (dyadic a₀ j) ≤ min (K ^ j * r a₀) (exp (ε * dyadic a₀ j)) := by
  suffices h : K ≤ exp (ε * dyadic a₀ j) ∧
      r (dyadic a₀ j) ≤ min (K ^ j * r a₀) (exp (ε * dyadic a₀ j)) from h.2
  induction j with
  | zero =>
    simp only [dyadic_zero, pow_zero, one_mul, le_min_iff]
    exact ⟨hK₀, le_rfl, h₀⟩
  | succ j ih =>
    obtain ⟨ha, hb⟩ := le_min_iff.mp ih.2
    have hstep := hs (dyadic a₀ j) (le_dyadic a₀ j) hb
    have hexp : exp (ε * dyadic a₀ (j + 1)) =
        exp (ε * dyadic a₀ j) * exp (ε * dyadic a₀ j) := by
      rw [dyadic_succ, ← exp_add, Nat.cast_mul, Nat.cast_ofNat]
      congr 1
      ring
    rw [hexp, dyadic_succ, pow_succ', mul_assoc]
    refine ⟨ih.1.trans (le_mul_of_one_le_right (exp_pos _).le (hK.trans ih.1)), ?_⟩
    apply le_min
    · exact hstep.trans (mul_le_mul_of_nonneg_left ha (zero_le_one.trans hK))
    · exact hstep.trans ((mul_le_mul_of_nonneg_left hb (zero_le_one.trans hK)).trans
        (mul_le_mul_of_nonneg_right ih.1 (exp_pos _).le))

theorem integer_exponent (K : ℝ) : ∃ P : ℕ, 2 ≤ P ∧ K ≤ (2 : ℝ) ^ P := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  refine ⟨max 2 j, le_max_left _ _, hj.le.trans ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (le_max_right _ _)

 
theorem dyadic_above {a₀ : ℕ} (ha₀ : 1 ≤ a₀) {m : ℝ} (hm : 0 ≤ m) :
    ∃ j : ℕ, m < dyadic a₀ j ∧ (2 : ℝ) ^ j ≤ 2 * (1 + m) := by
  classical
  have h : ∃ j : ℕ, m < dyadic a₀ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt m (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.trans_le (pow_le_dyadic ha₀ j)⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases he : Nat.find h with
  | zero =>
    rw [pow_zero]
    linarith
  | succ j =>
    have hprev : (dyadic a₀ j : ℝ) ≤ m :=
      not_lt.mp (Nat.find_min h (m := j) (by omega))
    rw [pow_succ]
    linarith [pow_le_dyadic ha₀ j]


 
theorem span_le {r : ℕ → ℝ} {ε K m gap : ℝ} {a₀ P : ℕ} (ha₀ : 1 ≤ a₀)
    (hK : 1 ≤ K) (hK₀ : K ≤ exp (ε * a₀)) (h₀ : r a₀ ≤ exp (ε * a₀))
    (hs : Doubling r ε K a₀) (hP : K ≤ (2 : ℝ) ^ P)
    (hm : 0 ≤ m) (hgap : ∀ a ≥ a₀, m < (a : ℝ) → gap ≤ r a) :
    gap ≤ (exp (ε * a₀) * 2 ^ P) * (1 + m) ^ P := by
  obtain ⟨j, hj, hpow⟩ := dyadic_above ha₀ hm
  have hKj : K ^ j ≤ (2 * (1 + m)) ^ P := by
    calc
      K ^ j ≤ ((2 : ℝ) ^ P) ^ j := pow_le_pow_left₀ (zero_le_one.trans hK) hP j
      _ = ((2 : ℝ) ^ j) ^ P := by rw [← pow_mul, pow_mul']
      _ ≤ (2 * (1 + m)) ^ P := pow_le_pow_left₀ (by positivity) hpow P
  calc
    gap ≤ r (dyadic a₀ j) := hgap _ (le_dyadic _ _) hj
    _ ≤ K ^ j * r a₀ := (le_min_iff.mp (dyadic_bound hK hK₀ h₀ hs j)).1
    _ ≤ K ^ j * exp (ε * a₀) :=
      mul_le_mul_of_nonneg_left h₀ (pow_nonneg (zero_le_one.trans hK) j)
    _ ≤ (2 * (1 + m)) ^ P * exp (ε * a₀) :=
      mul_le_mul_of_nonneg_right hKj (exp_pos _).le
    _ = _ := by rw [mul_pow]; ring

end Ternary.PowerWindows
end
end

section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset Real

theorem mass_add {μ : ℕ → ℝ} {x y b : ℕ} (hxy : x ≤ y) (hyb : y ≤ b) :
    mass μ x y + mass μ y b = mass μ x b := by
  induction b, hyb using Nat.le_induction with
  | base => simp [mass]
  | succ b hb ih =>
    unfold mass at ih ⊢
    rw [sum_Ioc_succ_top hb, sum_Ioc_succ_top (hxy.trans hb), ← add_assoc, ih]

theorem mass_one (μ : ℕ → ℝ) (x : ℕ) : mass μ x (x + 1) = μ (x + 1) := by
  rw [mass, sum_Ioc_succ_top le_rfl]
  simp

 
def Reaches (μ : ℕ → ℝ) (b : ℕ) (a : ℕ) (r : ℕ) : Prop :=
  r = b ∨ (1 ≤ r ∧ r ≤ b ∧ (a : ℝ) ≤ mass μ (b - r) b)

theorem reaches_exists (μ : ℕ → ℝ) (b a : ℕ) : ∃ r, Reaches μ b a r := ⟨b, Or.inl rfl⟩

 
def radius (μ : ℕ → ℝ) (b a : ℕ) : ℕ := by
  classical
  exact Nat.find (reaches_exists μ b a)

theorem radius_spec (μ : ℕ → ℝ) (b a : ℕ) : Reaches μ b a (radius μ b a) := by
  classical
  exact Nat.find_spec (reaches_exists μ b a)

theorem radius_min {μ : ℕ → ℝ} {a b r : ℕ} (h : Reaches μ b a r) : radius μ b a ≤ r := by
  classical
  exact Nat.find_min' (reaches_exists μ b a) h

theorem radius_le (μ : ℕ → ℝ) (b a : ℕ) : radius μ b a ≤ b := radius_min (Or.inl rfl)

theorem radius_pos (μ : ℕ → ℝ) {b : ℕ} (hb : 1 ≤ b) (a : ℕ) : 1 ≤ radius μ b a := by
  rcases radius_spec μ b a with h | h
  · exact h.symm ▸ hb
  · exact h.1

 
theorem radius_mass_le {μ : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hμ : ∀ i, μ i ≤ B)
    (b a : ℕ) : mass μ (b - radius μ b a) b ≤ (a : ℝ) + B := by
  generalize hr : radius μ b a = r
  have hrb : r ≤ b := hr ▸ radius_le μ b a
  by_cases hz : r = 0
  · simp [hz, mass]
    positivity
  have hp : b - r + 1 ≤ b := by omega
  have htail : mass μ (b - r + 1) b ≤ (a : ℝ) := by
    by_cases he : b - r + 1 = b
    · simp [he, mass]
    have hsub : b - r + 1 = b - (r - 1) := by omega
    rw [hsub]
    apply le_of_not_gt
    intro h
    have hr' : radius μ b a ≤ r - 1 :=
      radius_min (Or.inr ⟨by omega, by omega, h.le⟩)
    omega
  rw [← mass_add (Nat.le_succ (b - r)) hp, mass_one]
  linarith [hμ (b - r + 1)]

 
theorem gap_le_radius {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) {x b a : ℕ}
    (h : mass μ x b < (a : ℝ)) : b - x ≤ radius μ b a := by
  rcases radius_spec μ b a with he | ⟨_, _, hhit⟩
  · rw [he]
    exact Nat.sub_le _ _
  · by_contra! hsmall
    have hleft : x ≤ b - radius μ b a := by omega
    exact h.not_ge (hhit.trans (mass_mono hμ hleft le_rfl))

 
def WindowStep (μ : ℕ → ℝ) (b : ℕ) (ε K : ℝ) (a₀ : ℕ) : Prop :=
  Doubling (fun a => (radius μ b a : ℝ)) ε K a₀

 
theorem window_span {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {b a₀ P : ℕ} {ε K : ℝ} (ha₀ : 1 ≤ a₀) (hK : 1 ≤ K)
    (hK₀ : K ≤ exp (ε * a₀)) (h₀ : (radius μ b a₀ : ℝ) ≤ exp (ε * a₀))
    (hs : WindowStep μ b ε K a₀) (hP : K ≤ (2 : ℝ) ^ P) (x : ℕ) :
    ((b - x : ℕ) : ℝ) ≤ (exp (ε * a₀) * 2 ^ P) * (1 + mass μ x b) ^ P := by
  refine span_le (r := fun a => (radius μ b a : ℝ)) ha₀ hK hK₀ h₀ hs hP
    (mass_nonneg hμ x b) ?_
  intro a _ ha
  exact_mod_cast gap_le_radius hμ ha

end Ternary.PowerWindows
end
end
