import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.TwoList

noncomputable section
open scoped Classical
namespace EIC
namespace TwoRoots

private def orth (a : L) : Fin 7 → ℤ :=
  ![a 7 - 1, a 6 - a 7 - 1, a 5 - a 6 - 1, a 4 - a 5 - 1, a 0 - a 4 - 1,
    a 1 + a 2 - a 0 - 1, a 2 - a 1 - 1]

private theorem norm (a : L) :
    8 * D a a = a 3 ^ 2 + ∑ i, (2 * orth a i + (2 - a 3)) ^ 2 := by
  simp [D, orth, Fin.sum_univ_succ]
  ring

private theorem unit (a : L) (ha : Rt a) (h : 2 ≤ a 3) :
    a 3 = 2 ∧ ∑ i, orth a i ^ 2 = 1 := by
  have hn := norm a
  rw [ha] at hn
  have hp : 0 ≤ ∑ i, (2 * orth a i + (2 - a 3)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : a 3 = 2 := by
    by_contra hw
    have h₃ : 3 ≤ a 3 := by omega
    nlinarith
  refine ⟨he, ?_⟩
  simp only [he, sub_self, add_zero, mul_pow, ← Finset.mul_sum] at hn
  omega

private def axis (i : Fin 7) : Fin 7 → ℤ := fun j => if j = i then 1 else 0

private theorem signed (x : Fin 7 → ℤ) (hx : ∑ i, x i ^ 2 = 1) :
    ∃ i, x = axis i ∨ x = -axis i := by
  obtain ⟨i, hi, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx ▸ one_ne_zero :
    ∑ i, x i ^ 2 ≠ 0)
  have hp : 0 ≤ x i ^ 2 := sq_nonneg _
  have hl : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) hi
  have hi₁ : x i ^ 2 = 1 := by omega
  have hs : ∑ j ∈ Finset.univ.erase i, x j ^ 2 = 0 := by
    rw [Finset.sum_erase_eq_sub hi, hx, hi₁, sub_self]
  have hz (j : Fin 7) (hj : j ≠ i) : x j = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp
      hs j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩))
  refine ⟨i, ?_⟩
  rcases sq_eq_one_iff.mp hi₁ with h | h
  · left
    funext j
    by_cases hj : j = i
    · simp [axis, hj, h]
    · simp [axis, hj, hz j hj]
  · right
    funext j
    by_cases hj : j = i
    · simp [axis, hj, h]
    · simp [axis, hj, hz j hj]

private def code (a : L) : ℤ × (Fin 7 → ℤ) := (a 3, orth a)

private theorem code_inj : Function.Injective code := by
  intro a b hab
  obtain ⟨h, ho⟩ := Prod.mk.inj hab
  have h₀ := congrFun ho 0
  have h₁ := congrFun ho 1
  have h₂ := congrFun ho 2
  have h₃ := congrFun ho 3
  have h₄ := congrFun ho 4
  have h₅ := congrFun ho 5
  have h₆ := congrFun ho 6
  simp [orth] at h₀ h₁ h₂ h₃ h₄ h₅ h₆
  funext j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    revert j
    decide +kernel
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

set_option maxHeartbeats 2000000 in
private theorem listed : ∀ i : Fin 7,
    (2, axis i) ∈ twos.map code ∧ (2, -axis i) ∈ twos.map code := by
  decide +kernel

end TwoRoots

theorem two_cover (a : L) (ha : Rt a) (h : 2 ≤ a 3) : a ∈ twos := by
  obtain ⟨he, hn⟩ := TwoRoots.unit a ha h
  obtain ⟨i, hi⟩ := TwoRoots.signed _ hn
  have hc : TwoRoots.code a ∈ twos.map TwoRoots.code := by
    unfold TwoRoots.code
    rw [he]
    rcases hi with h | h
    · rw [h]
      exact (TwoRoots.listed i).1
    · rw [h]
      exact (TwoRoots.listed i).2
  obtain ⟨b, hb, hba⟩ := List.mem_map.mp hc
  exact TwoRoots.code_inj hba ▸ hb

end EIC
