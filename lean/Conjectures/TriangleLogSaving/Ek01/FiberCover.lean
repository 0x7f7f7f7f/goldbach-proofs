import Conjectures.TriangleLogSaving.Ek01.Base

open Finset
noncomputable section
namespace EK01.Fiber

variable {P : ℕ}

def part (S : Finset (ZMod P × ZMod P)) (t r : ℕ) : Finset (ZMod P × ZMod P) :=
  S.filter fun x => t ∣ x.1.val ∧ r ∣ x.2.val

def covered (D : Finset ℕ) (R : ℕ → Finset ℕ) (x : ZMod P × ZMod P) : Prop :=
  ∃ t ∈ D, ∃ r ∈ R t, t ∣ x.1.val ∧ r ∣ x.2.val

theorem cover_bound (S : Finset (ZMod P × ZMod P)) (D : Finset ℕ)
    (R : ℕ → Finset ℕ) {C B : ℝ} (hC : 0 ≤ C)
    (hc : ∀ x ∈ S, covered D R x) (hR : ∀ t ∈ D, mass (R t) ≤ B)
    (h : ∀ t ∈ D, ∀ r ∈ R t,
      ((part S t r).card : ℝ) ≤ C * (t:ℝ)⁻¹ * (r:ℝ)⁻¹) :
    (S.card:ℝ) ≤ C * mass D * B := by
  have hsub : S ⊆ D.biUnion fun t => (R t).biUnion (part S t) := by
    intro x hx
    obtain ⟨t,ht,r,hr,htx,hrx⟩ := hc x hx
    exact mem_biUnion.mpr ⟨t,ht,mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hx,htx,hrx⟩⟩⟩
  have hcard : S.card ≤ ∑ t ∈ D, ∑ r ∈ R t, (part S t r).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  calc
    _ ≤ ∑ t ∈ D, ∑ r ∈ R t, ((part S t r).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ t ∈ D, C * (t:ℝ)⁻¹ * mass (R t) := by
      refine sum_le_sum fun t ht => ?_
      rw [mass, mul_sum]
      exact sum_le_sum (h t ht)
    _ ≤ ∑ t ∈ D, C * (t:ℝ)⁻¹ * B :=
      sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hR t ht)
        (mul_nonneg hC (inv_nonneg.mpr (Nat.cast_nonneg t)))
    _ = _ := by rw [mass, mul_sum, sum_mul]

end EK01.Fiber
