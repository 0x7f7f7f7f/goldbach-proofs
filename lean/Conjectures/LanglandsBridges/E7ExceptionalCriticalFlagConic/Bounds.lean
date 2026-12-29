import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Positive

noncomputable section
open scoped Classical
namespace EFC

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

theorem level_neg_iff (ha : Rt a) : level a < 0 ↔ out a ∨ a 6 = 0 ∧ ht a < 0 := by
  have hd := degree_bound ha
  have hh := height_bound ha
  unfold level out
  omega

private theorem level_ne (ha : Rt a) : level a ≠ 0 := by
  have hh := height_bound ha
  have hn := root_ht_ne ha
  unfold level
  omega

private theorem base_level (i : I) : level (base i) = 1 := by
  revert i
  decide +kernel

private theorem level_refl (i : I) (a : L) :
    level (EFC.refl (base i) a) = level a - ip (base i) a := by
  have hs (z : ℤ) (b : L) : level (a - z • b) = level a - z * level b := by
    simp only [level, sub_eq_add_neg, ht_add, ht_neg, ht_smul, Pi.add_apply,
      Pi.neg_apply, Pi.smul_apply]
    rw [smul_eq_mul]
    ring
  rw [EFC.refl, hs, base_level, mul_one]

private def baseCoeff (a : L) (i : I) : ℤ :=
  if i = 6 then -a 6 else a i - a 6 * theta i

private theorem baseCoeff_nonneg (ha : Rt a) (h : 0 < level a) (i : I) :
    0 ≤ baseCoeff a i := by
  have hh := height_bound ha
  have hd := degree_bound ha
  unfold level at h
  unfold baseCoeff
  split
  · omega
  rcases show a 6 = -1 ∨ a 6 = 0 by omega with he | he
  · have hc := coord_bound ha i
    rw [he, neg_one_mul]
    omega
  · rw [he, zero_mul, sub_zero]
    exact rt_pos ha (by omega) i

private theorem base_expansion (a : L) : ∑ i, baseCoeff a i • base i = a := by
  calc
    _ = ∑ i : I, ((a i - a 6 * theta i) • e i + if i = 6 then a 6 • theta else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = 6
      · subst i
        have ht6 : theta 6 = 1 := rfl
        simp [baseCoeff, base, ht6]
      · simp [baseCoeff, base, hi]
    _ = a := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      funext j
      simp [Finset.sum_apply, e, mul_ite]

private theorem base_pairing (a : L) :
    ∑ i : I, baseCoeff a i * ip (base i) a = ip a a := by
  let g : L →+ ℤ := ⟨⟨fun b => ip b a, ip_zero_left a⟩, fun b c => ip_add_left b c a⟩
  calc
    _ = ∑ i : I, g (baseCoeff a i • base i) :=
      Finset.sum_congr rfl fun i _ => (ip_smul_left _ _ _).symm
    _ = g (∑ i : I, baseCoeff a i • base i) := (map_sum g _ _).symm
    _ = ip a a := by rw [base_expansion]; rfl

theorem bruhatRoots : BruhatRoots where
  simple := rt_base
  neg _ := rt_neg
  ht_ne _ := level_ne
  reflect i _ := rt_refl (rt_base i)
  stable i a ha hn hne := by
    have he : a ≠ base i := by
      intro h
      rw [h, base_level] at hn
      omega
    have hip := ip_bound (rt_base i) ha he hne
    have hz := level_ne (rt_refl (rt_base i) ha)
    rw [level_refl] at hz ⊢
    omega
  descend a ha hp := by
    by_contra! h
    have hs : ∑ i : I, baseCoeff a i * ip (base i) a ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      apply mul_nonpos_of_nonneg_of_nonpos (baseCoeff_nonneg ha hp i)
      have hi := h i
      rw [level_refl] at hi
      omega
    rw [base_pairing, ip_self ha] at hs
    omega

end EFC
