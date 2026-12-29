import Conjectures.LanglandsBridges.E7RegularLegIntegralLattices.Groups

noncomputable section
open scoped Classical
namespace ERL

variable {a b : L}

/-- The first six rows are three times the inverse Cartan matrix of the Levi. -/
private def tripleDual : I → L :=
  ![![18,9,12,6,12,6,0], ![9,6,6,3,6,3,0], ![12,6,10,5,8,4,0],
    ![6,3,5,4,4,2,0], ![12,6,8,4,10,5,0], ![6,3,4,2,5,4,0], 0]

private theorem tripleDual_ip (hb : levi b) (i : I) : ip (tripleDual i) b = 3 * b i := by
  have he : ∀ t j : I, j ≠ 6 → ip (e j) (tripleDual t) = if t = j then 3 else 0 := by
    decide +kernel
  have hs (j : I) : b j * ip (e j) (tripleDual i) = b j * (if i = j then 3 else 0) := by
    by_cases hj : j = 6
    · simp [hj, hb.2]
    · rw [he i j hj]
  rw [ip_comm, ← simple_sum_ip]
  simp [hs, mul_ite, mul_comm]

private theorem levi_upper (hb : levi b) (i : I) : b i ≤ beta i := by
  have ht : ∀ j : I, 0 < beta j + 1 ∧
      D (tripleDual j) (tripleDual j) < 2 * (beta j + 1) ^ 2 := by decide +kernel
  let v := tripleDual i
  let n := beta i + 1
  have hn : 0 < n := (ht i).1
  have hv : D v v < 2 * n ^ 2 := (ht i).2
  have hp : 0 ≤ D (v - n • b) (v - n • b) := by
    by_cases h : v - n • b = 0
    · rw [h, D_zero_left]
    · exact (norm_pos _ h).le
  have he : n * (D v b + D b v) = n * (3 * b i) := congrArg (n * ·) (tripleDual_ip hb i)
  simp only [D_sub_left, D_sub_right, D_smul_left, D_smul_right, hb.1] at hp
  by_contra h
  have hle : n ≤ b i := by unfold n; omega
  linarith only [hp, hv, he, mul_le_mul_of_nonneg_left hle hn.le]

theorem levi_bound (hb : levi b) (i : I) : -beta i ≤ b i ∧ b i ≤ beta i := by
  have hn := levi_upper (b := -b) ⟨rt_neg hb.1, by simp [hb.2]⟩ i
  rw [Pi.neg_apply] at hn
  exact ⟨by omega, levi_upper hb i⟩

theorem levi_ht (hb : levi b) : -11 ≤ ht b ∧ ht b ≤ 11 := by
  have hβ : ht beta = 11 := by decide +kernel
  have hl : ht (-beta) ≤ ht b := Finset.sum_le_sum fun i _ => (levi_bound hb i).1
  have hu : ht b ≤ ht beta := Finset.sum_le_sum fun i _ => (levi_bound hb i).2
  rw [ht_neg] at hl
  omega

theorem ip_refl (ha : Rt a) (b c : L) :
    ip (ERL.refl a b) (ERL.refl a c) = ip b c := by
  simp only [ERL.refl, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    ip_self ha, ip_comm b a]
  ring

theorem refl_twice (ha : Rt a) (b : L) : ERL.refl a (ERL.refl a b) = b := by
  have he : ip a (ERL.refl a b) = -ip a b := by
    rw [ERL.refl, ip_sub_right, ip_smul_right, ip_self ha]
    ring
  change ERL.refl a b - ip a (ERL.refl a b) • a = b
  rw [he, ERL.refl, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem simple_up (hb : Rt b) (h : ht b < 0) : ∃ i, ip (e i) b < 0 := by
  by_contra! hn
  have hs : ∑ i, b i * ip (e i) b ≤ 0 := Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonpos_of_nonneg (rt_neg_coord hb h i) (hn i)
  rw [simple_sum_ip, ip_self hb] at hs
  omega

theorem simple_stable (i : I) (hb : Rt b) (h : 0 < ht b) (hne : b ≠ e i) :
    0 < ht (ERL.refl (e i) b) := by
  have hneg : b ≠ -e i := by
    intro he
    rw [he, ht_neg, ht_e] at h
    omega
  have hle := (ip_bound (rt_e i) hb hne hneg).2
  have hn := root_ht_ne (rt_refl (rt_e i) hb)
  rw [simple_refl_ht] at hn ⊢
  omega

theorem levi_refl (ha : levi a) (hb : levi b) : levi (ERL.refl a b) := by
  refine ⟨rt_refl ha.1 hb.1, ?_⟩
  simp [ERL.refl, ha.2, hb.2]

theorem deg_iff (ha : levi a) (n : ℤ) : deg a ≤ n ↔ 0 < 12 * n - ht a := by
  have h := levi_ht ha
  have hn := root_ht_ne ha.1
  unfold deg
  split <;> omega

theorem iwStep.basic {d : ℤ} (h : iwStep a d) :
    levi a ∧ 12*d - ht a = 1 ∧ deg a = d := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hi : i.castSucc ≠ (6 : I) := Fin.castSucc_ne_last i
    refine ⟨⟨rt_neg (rt_e _), by simp [e, hi]⟩, ?_, ?_⟩ <;>
      norm_num [deg, ht_neg, ht_e]
  · have hβ : ht beta = 11 := by decide +kernel
    exact ⟨⟨rt_beta, rfl⟩, by norm_num [hβ], by norm_num [deg, hβ]⟩

/-- The vector b + beta has nonnegative Levi coordinates. If every affine
simple pairing were nonnegative, its pairing with b would be at most zero. -/
theorem iw_up (hb : levi b) : ∃ a d, iwStep a d ∧ ip a b < 0 := by
  by_contra! h
  have hβ := h beta 1 (Or.inr ⟨rfl, rfl⟩)
  have hs : ∑ i, (b + beta) i * ip (e i) b ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i = 6
    · simp [hi, hb.2, beta]
    have hi' : i.val ≠ 6 := fun he => hi (Fin.ext he)
    let j : Fin 6 := ⟨i.val, by omega⟩
    have hj : j.castSucc = i := rfl
    have hp := h (-e i) 0 (Or.inl ⟨j, by rw [hj], rfl⟩)
    rw [ip_neg_left] at hp
    have hle := (levi_bound hb i).1
    rw [Pi.add_apply]
    exact mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
  rw [simple_sum_ip, ip_add_left, ip_self hb.1] at hs
  omega

theorem iw_stable {d n : ℤ} (h : iwStep a d) (hb : levi b) (hn : deg b ≤ n)
    (hne : b = a → d < n) : deg (ERL.refl a b) ≤ n - d * ip a b := by
  obtain ⟨ha, hstep, _⟩ := h.basic
  have hr := levi_refl ha hb
  have hpos := (deg_iff hb n).mp hn
  have hnz : 12 * (n - d * ip a b) - ht (ERL.refl a b) ≠ 0 := by
    have hht := levi_ht hr
    have hne0 := root_ht_ne hr.1
    omega
  have he : 12 * (n - d * ip a b) - ht (ERL.refl a b) =
      12 * n - ht b - ip a b := by
    rw [ERL.refl, sub_eq_add_neg b, ht_add, ht_neg, ht_smul]
    linear_combination -ip a b * hstep
  rw [deg_iff hr]
  rw [he] at hnz ⊢
  by_cases ha' : b = a
  · have hd := hne ha'
    subst b
    rw [ip_self ha.1]
    omega
  have hle : ip a b ≤ 1 := by
    by_cases hneg : b = -a
    · rw [hneg, ip_neg_right, ip_self ha.1]
      omega
    · exact (ip_bound ha.1 hb.1 ha' hneg).2
  omega

end ERL
