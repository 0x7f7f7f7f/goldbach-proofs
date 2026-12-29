import Conjectures.TriangleLogSaving.Zk02.Defs

noncomputable section
open MeasureTheory ZE Finset
open scoped Real
namespace StableZ

/- The telescoping argument extends our ZK01 Grid proof (allezgavin)
to an arbitrary phase, so it also handles sine moments. -/
private lemma shifted_orth {L k : ℕ} (hk : 0 < k) (h : k < L) (a : ℝ) :
    ∑ j ∈ range L, Real.cos ((k : ℝ) * node L j + a) = 0 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast hk.trans h
  let t : ℝ := (k : ℝ) * (π / L)
  have ht : 0 < Real.sin t := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold t
      positivity
    · unfold t
      rw [← mul_div_assoc, div_lt_iff₀ hL, mul_comm π]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) Real.pi_pos
  apply mul_left_cancel₀ (show 2 * Real.sin t ≠ 0 by positivity)
  rw [mul_zero, mul_sum]
  let f := fun j : ℕ => Real.sin (a + 2 * (j : ℝ) * t)
  calc
    _ = ∑ j ∈ range L, (f (j+1) - f j) := by
      refine sum_congr rfl fun j _ => ?_
      unfold f
      rw [Real.sin_sub_sin]
      unfold node t
      push_cast
      ring_nf
    _ = 0 := by
      rw [sum_range_sub]
      unfold f t
      rw [show 2 * (L : ℝ) * (k * (π / L)) = (k : ℝ) * (2 * π) by field_simp,
        Real.sin_add_nat_mul_two_pi]
      simp

private lemma diff_orth {L m k : ℕ} (hm : m < L) (hk : k < L) (a : ℝ) :
    ∑ j ∈ range L, Real.cos (((m:ℝ) - k) * node L j + a) =
      if m = k then (L:ℝ) * Real.cos a else 0 := by
  rcases lt_trichotomy m k with h|rfl|h
  · rw [ite_eq_right h.ne, ← shifted_orth (L := L) (k := k-m) (by omega) (by omega) (-a)]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_sub h.le, ← Real.cos_neg (((m:ℝ) - k) * node L j + a)]
    congr 1
    ring
  · simp
  · rw [ite_eq_right h.ne']
    simpa only [Nat.cast_sub h.le] using
      shifted_orth (L := L) (k := m-k) (by omega) (by omega) a

private lemma grid_extract {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L)
    (u : ℕ → ℝ) (hu : u (L-1) = 0) (h a : ℝ) :
    (∑ m ∈ Icc 1 (L-2), u m *
      ∑ j ∈ range L, Real.cos (((m:ℝ)-k) * node L j + (m*h+a))) =
        (L:ℝ) * (u k * Real.cos (k*h+a)) := by
  rw [sum_eq_single k]
  · rw [diff_orth hkL hkL, ite_eq_left rfl]
    ring
  · intro m hm hne
    have hml : m < L := by have := mem_Icc.mp hm; omega
    rw [diff_orth hml hkL, ite_eq_right hne, mul_zero]
  · intro hnot
    have he : k = L-1 := by simp only [mem_Icc] at hnot; omega
    rw [he, hu, zero_mul]

/- Shifting by L reverses the sign at every odd node. -/
private lemma grid_product {L k : ℕ} (hk : k < L) (m j : ℕ) (h a : ℝ) :
    2 * Real.cos (m * (node L j + h)) * Real.cos (k * node L j + -a) =
      Real.cos (((m:ℝ)-k)*node L j + (m*h+a)) -
      Real.cos (((m:ℝ)-((L-k:ℕ):ℝ))*node L j + (m*h + -a)) := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hk).ne'
  have hp : (L:ℝ) * node L j = π + j * (2 * π) := by
    unfold node
    field_simp
    ring
  let x := (m : ℝ) * (node L j + h)
  let y := (k : ℝ) * node L j + -a
  have hp' : x + y = (((m:ℝ)-((L-k:ℕ):ℝ))*node L j + (m*h + -a)) + π + j * (2 * π) := by
    rw [Nat.cast_sub hk.le, add_assoc _ π, ← hp]
    unfold x y
    ring
  have hd : x - y = ((m:ℝ)-k)*node L j + (m*h+a) := by unfold x y; ring
  have he : 2 * Real.cos x * Real.cos y = Real.cos (x-y) + Real.cos (x+y) := by
    rw [Real.cos_sub x y, Real.cos_add x y]
    ring
  rw [hd, hp', Real.cos_add_nat_mul_two_pi, Real.cos_add_pi] at he
  exact he

private lemma grid_moment {L k : ℕ} (hk : 1 ≤ k) (hkL : k < L)
    (u : ℕ → ℝ) (hu : u (L-1) = 0) (h a : ℝ) :
    avg L (fun j => poly L u (node L j + h) * Real.cos (k*node L j + -a)) =
      u k * Real.cos (k*h+a) - u (L-k) * Real.cos (((L-k:ℕ):ℝ)*h + -a) := by
  have hL : (L:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hkL).ne'
  unfold avg
  apply (div_eq_iff hL).mpr
  calc
    _ = ∑ j ∈ range L, (Real.cos (k*node L j + -a) +
        ∑ m ∈ Icc 1 (L-2), (u m * Real.cos (((m:ℝ)-k)*node L j + (m*h+a)) -
          u m * Real.cos (((m:ℝ)-((L-k:ℕ):ℝ))*node L j + (m*h + -a)))) := by
        refine sum_congr rfl fun j _ => ?_
        dsimp only [poly]
        rw [add_mul, one_mul, mul_sum, sum_mul]
        congr 1
        refine sum_congr rfl fun m _ => ?_
        rw [← mul_sub, ← grid_product hkL]
        ring
    _ = _ := by
        rw [sum_add_distrib, shifted_orth hk hkL, zero_add, sum_comm]
        simp_rw [sum_sub_distrib, ← mul_sum]
        rw [grid_extract hk hkL u hu, grid_extract (k := L-k) (L := L) (by omega) (by omega) u hu]
        ring

theorem fold : ∀ (L : ℕ), 6 ≤ L → ∀ u : ℕ → ℝ, u (L-1) = 0 → ∀ h : ℝ,
    let w := fun j => poly L u (node L j + h)
    avg L w = 1 ∧
    ∀ k : ℕ, 1 ≤ k → k < L →
      avg L (fun j => w j * Real.cos (k*node L j)) =
        u k * Real.cos (k*h) - u (L-k) * Real.cos (((L-k:ℕ):ℝ)*h) ∧
      avg L (fun j => w j * Real.sin (k*node L j)) =
        -(u k * Real.sin (k*h) + u (L-k) * Real.sin (((L-k:ℕ):ℝ)*h)) := by
  intro L hL u hu h w
  constructor
  · have hLp : (L:ℝ) ≠ 0 := by exact_mod_cast (show 0 < L by omega).ne'
    unfold avg w poly
    rw [sum_add_distrib, ← mul_sum, sum_comm]
    have hz : (∑ m ∈ Icc 1 (L-2), ∑ j ∈ range L,
        u m * Real.cos (m * (node L j + h))) = 0 := by
      refine sum_eq_zero fun m hm => ?_
      obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
      simp_rw [mul_add (m:ℝ), ← mul_sum, shifted_orth (L := L) hm1 (by omega), mul_zero]
    rw [hz]
    simp [hLp]
  · intro k hk hkL
    constructor
    · simpa only [neg_zero, add_zero] using grid_moment hk hkL u hu h 0
    · have he := grid_moment hk hkL u hu h (π/2)
      simp only [← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.cos_add_pi_div_two] at he
      unfold w
      rw [he]
      ring

end StableZ
