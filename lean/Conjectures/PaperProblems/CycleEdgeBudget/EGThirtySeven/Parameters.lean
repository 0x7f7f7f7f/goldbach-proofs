import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Exponents

namespace CyclePartitionProof

/-! Integral capacities for a boundary seven transitions after the selected level. -/

namespace EGThirtySeven.Fold

def H (j : ℕ) := expandExp (j + 7)
def R (j : ℕ) := sizeExp (j + 7)
def L (j : ℕ) := R j - H j
def A (j : ℕ) := exponent j + j + 8
def U (j : ℕ) := 24 + 2 * A j
def B (j : ℕ) := U j + L j + j + 10
def D (j : ℕ) := H j - 1
def W (j : ℕ) := 5 + (L j + 1) / 2

/-- Endpoint degree, minimum active class size, batch capacity, path
capacity and common upper bound on the length of each lifted path. -/
def endpoints (j : ℕ) : ℕ := 2 ^ A j
def minimum (j : ℕ) : ℕ := 2 ^ U j
def batch (j : ℕ) : ℕ := 2 ^ B j
def capacity (j : ℕ) : ℕ := 2 ^ D j
def length (j : ℕ) : ℕ := 2 ^ W j


theorem basic (j : ℕ) :
    H j + L j = R j ∧ 71 ≤ H j ∧ H j + slackExp (j+7) = exponent (j+7) := by
  obtain ⟨hl, _, he, hs, _⟩ := tail_exponents j
  exact ⟨Nat.add_sub_of_le he, hl, hs⟩

theorem margins (j : ℕ) :
    5 + (B j + W j) ≤ D j ∧ 6 + ((R j + A j) + W j) ≤ D j + D j := by
  have ha := width_gap j
  change 3 * R j + 4 * exponent j + 6 * j + 140 ≤ 5 * H j at ha
  have he := (basic j).1
  unfold D W B U A
  omega

theorem endpoint_pos (j : ℕ) : 1 ≤ endpoints j := by
  change 0 < endpoints j
  unfold endpoints
  positivity

theorem class_size (j : ℕ) : 16384000 * endpoints j ^ 2 ≤ minimum j := by
  unfold endpoints minimum U
  rw [pow_add, mul_comm 2 (A j), pow_mul]
  exact Nat.mul_le_mul_right _ (by decide)

theorem descendant (j : ℕ) : 2 * 2 ^ sizeExp j ≤ batch j := by
  have he := exponent_upper j
  unfold batch B U A sizeExp
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)


theorem batch_small {n i j : ℕ} (hi : i + j + 8 = depth n) : batch j < n := by
  have hm := (margins j).1
  have hb := (basic j).2.2
  unfold batch
  unfold D at hm
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega))
    (before_depth (by omega : j + 7 < depth n))

theorem capacity_min (j : ℕ) : 32 ≤ capacity j :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ D j by
    have h := (basic j).2.1
    unfold D
    omega)

theorem width (j : ℕ) :
    16 * (endpoints j + 2 * batch j + batch j * length j + 1) ≤ capacity j := by
  have hle : endpoints j ≤ batch j := by
    unfold endpoints batch B U
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlen : 4 ≤ length j := by
    unfold length W
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ 5 + (L j + 1) / 2)
  have hmass := Nat.mul_le_mul_left (batch j) hlen
  have hp := endpoint_pos j
  calc
    _ ≤ 32 * (batch j * length j) := by omega
    _ = 2 ^ (5 + (B j + W j)) := by rw [pow_add, pow_add 2 (B j)]; rfl
    _ ≤ capacity j := by
      exact Nat.pow_le_pow_right (by decide) (margins j).1

theorem area {r j : ℕ} (hr : r ≤ 2 ^ R j) :
    64 * (r * endpoints j * length j) ≤ capacity j * capacity j := by
  calc
    _ ≤ 64 * (2 ^ R j * endpoints j * length j) := by gcongr
    _ = 2 ^ (6 + ((R j + A j) + W j)) := by
      rw [pow_add, pow_add 2 (R j + A j), pow_add 2 (R j)]; rfl
    _ ≤ _ := by
      unfold capacity
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (margins j).2

noncomputable def expansion (j : ℕ) : ℝ := 2 ^ H j
noncomputable def degree (j : ℕ) : ℝ := 2 ^ exponent j
noncomputable def order (j : ℕ) : ℝ := 2 ^ R j

theorem expansion_pos (j : ℕ) : 0 < expansion j := by unfold expansion; positivity

theorem expansion_large (j : ℕ) : (2 : ℝ) ^ 71 ≤ expansion j :=
  pow_le_pow_right₀ (by norm_num) (basic j).2.1

theorem capacity_eq (j : ℕ) : (capacity j : ℝ) = expansion j / 2 := by
  have hl := (basic j).2.1
  unfold capacity D expansion
  rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by norm_num), ← pow_succ,
    Nat.sub_add_cancel (by omega)]

theorem path_length {r : ℕ} {j : ℕ} (hmax : (r:ℝ) ≤ order j) :
    6 * Real.sqrt ((r:ℝ) / capacity j) + 4 ≤ length j := by
  have hp := expansion_pos j
  have he : (r:ℝ) / capacity j ≤ 2 ^ (L j + 1) := by
    rw [capacity_eq, div_div_eq_mul_div, pow_succ, div_le_iff₀ hp]
    calc
      _ ≤ order j * 2 := by gcongr
      _ = _ := by
        unfold order expansion
        rw [← (basic j).1, pow_add]
        ring
  let t := (2:ℝ) ^ ((L j+1)/2)
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have hsq : Real.sqrt ((r:ℝ) / capacity j) ≤ 2*t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [ht], he.trans ?_⟩
    unfold t
    rw [← pow_succ', ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold length W
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add 2 5]
  unfold t at *
  linarith only [hsq, ht]

end EGThirtySeven.Fold

end CyclePartitionProof
