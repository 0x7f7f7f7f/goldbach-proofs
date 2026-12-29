import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Common
import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Positive

noncomputable section
open scoped Classical
namespace ERL

variable {a : L}

theorem rt_theta : Rt theta := by decide +kernel
theorem rt_beta : Rt beta := by decide +kernel

theorem theta_ip (a : L) : ip theta a = a 3 := by
  simp [ip, D, theta, Fin.sum_univ_succ]
  ring

private def twiceDual : I → L :=
  ![![24,12,16,8,18,12,6], ![12,7,8,4,9,6,3], ![16,8,12,6,12,8,4],
    ![8,4,6,4,6,4,2], ![18,9,12,6,15,10,5], ![12,6,8,4,10,8,4], ![6,3,4,2,5,4,3]]

private theorem twiceDual_ip (i : I) (a : L) : ip (twiceDual i) a = 2 * a i := by
  have he : ∀ i j : I, ip (twiceDual i) (e j) = if i = j then 2 else 0 := by
    decide +kernel
  let g : L →+ ℤ := ⟨⟨ip (twiceDual i), ip_zero_right _⟩, ip_add_right _⟩
  have ha : ∑ j, a j • e j = a := by
    funext j
    simp [Finset.sum_apply, e, mul_ite]
  calc
    ip (twiceDual i) a = g (∑ j, a j • e j) := by rw [ha]; rfl
    _ = ∑ j, a j * ip (twiceDual i) (e j) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => ip_smul_right _ _ _
    _ = 2 * a i := by simp [he, mul_ite, mul_comm]

private theorem coord_upper (ha : Rt a) (i : I) : a i ≤ theta i := by
  have ht : ∀ j : I, 0 < theta j + 1 ∧ D (twiceDual j) (twiceDual j) < (theta j + 1)^2 := by
    decide +kernel
  let v := twiceDual i
  let n := theta i + 1
  have hn : 0 < n := (ht i).1
  have hv : D v v < n^2 := (ht i).2
  have hp : 0 ≤ D (v - n • a) (v - n • a) := by
    by_cases h : v - n • a = 0
    · rw [h, D_zero_left]
    · exact (norm_pos _ h).le
  have he : n * (D v a + D a v) = n * (2 * a i) :=
    congrArg (n * ·) (twiceDual_ip i a)
  simp only [D_sub_left, D_sub_right, D_smul_left, D_smul_right, ha] at hp
  by_contra h
  have hle : n ≤ a i := by unfold n; omega
  linarith only [hp, hv, he, mul_le_mul_of_nonneg_left hle hn.le]

theorem coord_bound (ha : Rt a) (i : I) : -theta i ≤ a i ∧ a i ≤ theta i := by
  have hn := coord_upper (rt_neg ha) i
  rw [Pi.neg_apply] at hn
  exact ⟨by omega, coord_upper ha i⟩

theorem degree_bound (ha : Rt a) : -1 ≤ a 6 ∧ a 6 ≤ 1 := coord_bound ha 6

theorem height_bound (ha : Rt a) : -17 ≤ ht a ∧ ht a ≤ 17 := by
  have htθ : ht theta = 17 := by decide +kernel
  have h (b : L) (hb : Rt b) : ht b ≤ ht theta :=
    Finset.sum_le_sum fun i _ => coord_upper hb i
  have hp := h a ha
  have hn := h (-a) (rt_neg ha)
  rw [ht_neg] at hn
  omega

end ERL
