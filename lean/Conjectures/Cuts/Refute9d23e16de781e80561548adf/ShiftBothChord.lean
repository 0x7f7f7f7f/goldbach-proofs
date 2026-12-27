import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftUpperChord
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftLowerChord

namespace P61.Base
noncomputable section

variable (B : Base) {i : ℕ × ℤ} {ℓ : ℕ}

private theorem shift_mass_ge_one (hi : i.2 ≠ 0) : 1 ≤ B.mass i := by
  have hk : (1 : ℤ) ≤ |i.2| := Int.add_one_le_of_lt (abs_pos.mpr hi)
  rw [B.mass_eq]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [B.alpha_ge]))
    (by exact_mod_cast hk)

theorem shiftBothChord (hi : i.2 ≠ 0) (hj : i.1 ≠ ℓ) (hl : B.α ^ ℓ ≤ 8 * B.mass i) :
    (B.mass i ^ 2)⁻¹ ≤ ‖1 - e (B.lam i / B.α ^ ℓ)‖ := by
  rcases lt_or_gt_of_ne hj with h | h
  · exact B.shiftUpperChord hi h hl
  have hm := B.shift_mass_ge_one hi
  have hp := zero_lt_one.trans_le hm
  refine le_trans ?_ (B.shiftLowerChord hi h)
  exact (inv_le_inv₀ (pow_pos hp 2) hp).mpr (by rw [sq]; exact le_mul_of_one_le_left hp.le hm)

theorem shiftNearStep (hi : i.2 ≠ 0) (hj : i.1 ≠ ℓ) (hl : B.α ^ ℓ ≤ 8 * B.mass i)
    {d : ℕ} {M : ℂ} {V : ℝ} (hM : M ≠ 0)
    (hV : V ≤ 2 * (2 * B.mass i ^ 2) ^ d * ‖M‖) :
    M * (1 - e (B.lam i / B.α ^ ℓ)) ≠ 0 ∧
    2 * V ≤ 2 * (2 * B.mass i ^ 2) ^ (d + 1) * ‖M * (1 - e (B.lam i / B.α ^ ℓ))‖ := by
  have hp := pow_pos (zero_lt_one.trans_le (B.shift_mass_ge_one hi)) 2
  have hc := B.shiftBothChord hi hj hl
  refine ⟨mul_ne_zero hM (norm_pos_iff.mp ((inv_pos.mpr hp).trans_le hc)), ?_⟩
  have hu := (inv_le_iff_one_le_mul₀ hp).mp hc
  rw [norm_mul, pow_succ]
  calc
    _ ≤ 2 * (2 * (2 * B.mass i ^ 2) ^ d * ‖M‖) := by gcongr
    _ ≤ _ * (‖1 - e (B.lam i / B.α ^ ℓ)‖ * B.mass i ^ 2) :=
      le_mul_of_one_le_right (by positivity) hu
    _ = _ := by ring

def shiftPair (x : ℝ) (b : Bool) : ℂ := if b then -e x else 1

theorem shiftPair_sums {ι : Type*} (s : Finset ι) (w : ι → ℂ) (x : ℝ) :
    (∑ r ∈ s, ∑ b : Bool, w r * shiftPair x b) = (∑ r ∈ s, w r) * (1 - e x) ∧
    (∑ r ∈ s, ∑ b : Bool, ‖w r * shiftPair x b‖) = 2 * ∑ r ∈ s, ‖w r‖ := by
  constructor
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Fintype.sum_bool, shiftPair, Bool.false_eq_true, ite_false, ite_true]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [shiftPair, norm_e, two_mul]

theorem shiftPair_response (x z h : ℝ) :
    (∑ b : Bool, shiftPair x b * e (z * (if b then h / 2 else -(h / 2)))) =
      e (z * -(h / 2)) * (1 - e (z * h + x)) := by
  simp only [Fintype.sum_bool, shiftPair, Bool.false_eq_true, ite_false, ite_true]
  rw [neg_mul, one_mul, mul_sub, mul_one, ← e_add, ← e_add,
    show x + z * (h / 2) = z * -(h / 2) + (z * h + x) by ring]
  ring

theorem shiftPair_zero (i t : ℕ × ℤ) :
    let h := B.q / B.α ^ t.1
    let z := B.lam t / B.q - B.lam i / B.q
    (∑ b : Bool, shiftPair (B.lam i / B.α ^ t.1) b *
      e (z * (if b then h / 2 else -(h / 2)))) = 0 := by
  dsimp only
  rw [shiftPair_response]
  have he : (B.lam t / B.q - B.lam i / B.q) * (B.q / B.α ^ t.1) +
      B.lam i / B.α ^ t.1 = (((-1 : ℤ) ^ t.1 * t.2 : ℤ) : ℝ) := by
    have hq := B.q_pos.ne'
    have ha := B.alpha_pos.ne'
    rw [lam, neg_pow]
    push_cast
    field_simp
    ring
  rw [he, e_int, sub_self, mul_zero]

theorem shiftNearWeights (hi : i.2 ≠ 0) (hj : i.1 ≠ ℓ) (hl : B.α ^ ℓ ≤ 8 * B.mass i)
    {d : ℕ} {ι : Type*} (s : Finset ι) (w : ι → ℂ) (hM : (∑ r ∈ s, w r) ≠ 0)
    (hV : (∑ r ∈ s, ‖w r‖) ≤ 2 * (2 * B.mass i ^ 2) ^ d * ‖∑ r ∈ s, w r‖) :
    let W := fun r b => w r * shiftPair (B.lam i / B.α ^ ℓ) b
    (∑ r ∈ s, ∑ b : Bool, W r b) ≠ 0 ∧
    (∑ r ∈ s, ∑ b : Bool, ‖W r b‖) ≤
      2 * (2 * B.mass i ^ 2) ^ (d + 1) * ‖∑ r ∈ s, ∑ b : Bool, W r b‖ := by
  dsimp only
  obtain ⟨hm, hv⟩ := shiftPair_sums s w (B.lam i / B.α ^ ℓ)
  rw [hm, hv]
  exact B.shiftNearStep hi hj hl hM hV

theorem shiftNearProduct (hi : i.2 ≠ 0) (s : Finset ℕ)
    (hs : ∀ ℓ ∈ s, i.1 ≠ ℓ ∧ B.α ^ ℓ ≤ 8 * B.mass i)
    {M : ℂ} {V : ℝ} (hM : M ≠ 0) (hV : V ≤ 2 * ‖M‖) :
    let M' := M * ∏ ℓ ∈ s, (1 - e (B.lam i / B.α ^ ℓ))
    M' ≠ 0 ∧ 2 ^ s.card * V ≤ 2 * (2 * B.mass i ^ 2) ^ s.card * ‖M'‖ := by
  induction s using Finset.induction_on with
  | empty => simpa using And.intro hM hV
  | @insert ℓ s hℓ ih =>
    obtain ⟨hj, hl⟩ := hs ℓ (Finset.mem_insert_self _ _)
    obtain ⟨hm, hv⟩ := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
    dsimp only
    rw [Finset.card_insert_of_notMem hℓ, Finset.prod_insert hℓ, mul_comm (1 - e _),
      ← mul_assoc M, pow_succ', mul_assoc 2 _ V]
    exact B.shiftNearStep hi hj hl hm hv

end
end P61.Base
