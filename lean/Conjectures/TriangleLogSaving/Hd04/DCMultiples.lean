import Conjectures.TriangleLogSaving.Hd04.DCMass
import Mathlib.Algebra.BigOperators.Intervals

open Finset

noncomputable section

namespace HD04.DC

theorem card_union_bound {α : Type*} [DecidableEq α] (A B : Finset α) :
    ((A ∪ B).card:ℝ) ≤ (A.card:ℝ)+B.card := by
  exact_mod_cast card_union_le A B

theorem card_cover {α : Type*} [DecidableEq α] {I : Finset ℕ} {A : ℕ → Finset α}
    {f : ℕ → ℝ} (h : ∀ i ∈ I, ((A i).card:ℝ) ≤ f i) :
    ((I.biUnion A).card:ℝ) ≤ ∑ i ∈ I, f i := by
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s := I) (t := A))

def multiples (X t : ℕ) : Finset ℕ :=
  (Icc 1 (X/t)).image fun j => t*j

theorem mem_multiples {X t x : ℕ} (ht : 0 < t) (hx : 0 < x) (hu : x ≤ X)
    (hd : t ∣ x) : x ∈ multiples X t := by
  obtain ⟨j,rfl⟩ := hd
  have hj : 0 < j := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,mul_zero] at hx
    omega
  exact mem_image.mpr ⟨j,mem_Icc.mpr
    ⟨hj,(Nat.le_div_iff_mul_le ht).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩

theorem multiples_card (X : ℕ) {t : ℕ} (ht : 0 < t) :
    ((multiples X t).card:ℝ) ≤ (X:ℝ)*(t:ℝ)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (Nat.cast_pos.mpr ht)]
  have h : (multiples X t).card ≤ X/t := by
    simpa only [multiples,Nat.card_Icc,Nat.add_sub_cancel] using
      (card_image_le (s := Icc 1 (X/t)) (f := fun j => t*j))
  exact_mod_cast (Nat.le_div_iff_mul_le ht).mp h

def cluster (X : ℕ) (D : Finset ℕ) (g : ℕ) : Finset ℕ :=
  D.biUnion fun t => multiples X (g*t)

theorem mem_cluster {X t g x : ℕ} {D : Finset ℕ} (ht : t ∈ D) (hpt : t.Prime)
    (hx : 0 < x) (hu : x ≤ X) (htx : t ∣ x)
    (hg : 0 < g) (hgx : g ∣ x) (hne : ¬t ∣ g) : x ∈ cluster X D g := by
  have hcp := (hpt.coprime_iff_not_dvd.mpr hne).symm
  exact mem_biUnion.mpr ⟨t,ht,mem_multiples (Nat.mul_pos hg hpt.pos) hx hu
    (hcp.mul_dvd_of_dvd_of_dvd hgx htx)⟩

theorem cluster_card (X : ℕ) {D : Finset ℕ} (hD : ∀ t ∈ D, t.Prime)
    {g : ℕ} (hg : 0 < g) :
    ((cluster X D g).card:ℝ) ≤ (X:ℝ)*mass D*(g:ℝ)⁻¹ := by
  unfold cluster mass
  rw [mul_sum,sum_mul]
  refine card_cover fun t ht => ?_
  refine (multiples_card X (Nat.mul_pos hg (hD t ht).pos)).trans_eq ?_
  rw [Nat.cast_mul,mul_inv_rev,mul_assoc]

private theorem square_recip {i : ℕ} (hi : 0 < i) :
    (((i+1:ℕ):ℝ)⁻¹)^2 ≤ -(((i+1:ℕ):ℝ)⁻¹) - (-((i:ℝ)⁻¹)) := by
  have hi' : 0 < (i:ℝ) := Nat.cast_pos.mpr hi
  push_cast
  field_simp
  linarith

theorem square_tail {H : ℕ} (hH : 1 ≤ H) (X : ℕ) :
    (∑ i ∈ Ico H X, (((i+1:ℕ):ℝ)⁻¹)^2) ≤ (H:ℝ)⁻¹ := by
  rcases le_total H X with h|h
  · calc
      _ ≤ ∑ i ∈ Ico H X, (-(((i+1:ℕ):ℝ)⁻¹) - (-((i:ℝ)⁻¹))) :=
        sum_le_sum fun i hi => square_recip (hH.trans (mem_Ico.mp hi).1)
      _ = -((X:ℝ)⁻¹) - (-((H:ℝ)⁻¹)) := sum_Ico_sub (fun i => -((i:ℝ)⁻¹)) h
      _ ≤ _ := by linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) X)]
  · rw [Ico_eq_empty_of_le h,sum_empty]
    positivity

end HD04.DC
