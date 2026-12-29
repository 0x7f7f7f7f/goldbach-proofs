import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Piece

noncomputable section
open scoped Classical
open EIC
namespace ACG

variable {a b : L}

theorem ht_simple (i : I) : ht (e i) = 1 := by simp [ht, e]

theorem ht_sub_simple (a : L) (i : I) : ht (a - e i) = ht a - 1 := by
  rw [sub_eq_add_neg, ht_add, ht_neg, ht_simple, sub_eq_add_neg]

theorem pos_simple (i : I) : Positive (e i) := by
  refine ⟨fun j => ?_, rt_ne_zero (rt_e i)⟩
  by_cases he : i = j <;> simp [e, he]

theorem Positive.ht_pos (ha : Positive a) : 0 < ht a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ha.2
  exact Finset.sum_pos' (fun j _ => ha.1 j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (ha.1 i) (Ne.symm hi)⟩

theorem Positive.not_neg (ha : Positive a) : ¬Positive (-a) := by
  intro hn
  have hp := ha.ht_pos
  have hm := hn.ht_pos
  rw [ht_neg] at hm
  omega

private theorem disjoint_pair_nonpos (ha : Nonneg a) (hb : Nonneg b)
    (hz : ∀ i, a i * b i = 0) : D a b ≤ 0 := by
  unfold D
  rw [Finset.sum_eq_zero (fun i _ => hz i)]
  simp only [sub_eq_add_neg]
  repeat' first
    | exact le_rfl
    | exact neg_nonpos.mpr (mul_nonneg (ha _) (hb _))
    | apply add_nonpos

-- Two nonzero parts of opposite signs would contribute at least two to the norm.
theorem root_sign (h : Rt a) : Positive a ∨ Positive (-a) := by
  let x : L := fun i => max (a i) 0
  let y : L := fun i => max (-a i) 0
  have hx : Nonneg x := fun _ => le_max_right _ _
  have hy : Nonneg y := fun _ => le_max_right _ _
  have he : a = x - y := by
    funext i
    change a i = max (a i) 0 - max (-a i) 0
    omega
  by_cases h₁ : x = 0
  · refine Or.inr ⟨?_, rt_ne_zero (rt_neg h)⟩
    rw [he, h₁, zero_sub, neg_neg]
    exact hy
  by_cases h₂ : y = 0
  · refine Or.inl ⟨?_, rt_ne_zero h⟩
    rw [he, h₂, sub_zero]
    exact hx
  have hz (i : I) : x i * y i = 0 := by
    rcases le_total (a i) 0 with hi | hi
    · simp [x, max_eq_right hi]
    · simp [y, max_eq_right (neg_nonpos.mpr hi)]
  have hxy := disjoint_pair_nonpos hx hy hz
  have hyx := disjoint_pair_nonpos hy hx (fun i => (mul_comm _ _).trans (hz i))
  have hxx := norm_pos x h₁
  have hyy := norm_pos y h₂
  rw [Rt, he, D_sub_left, D_sub_right, D_sub_right] at h
  omega

theorem root_pos_iff (h : Rt a) : Positive a ↔ 0 < ht a := by
  refine ⟨fun hp => hp.ht_pos, fun ht' => ?_⟩
  rcases root_sign h with hp | hn
  · exact hp
  have hm := hn.ht_pos
  rw [ht_neg] at hm
  omega

private theorem sum_simple_ip (a : L) : ∑ i, a i * ip (e i) a = ip a a := by
  let F : L →+ ℤ := ⟨⟨fun b => ip b a, ip_zero_left a⟩, fun x y => ip_add_left x y a⟩
  have he : ∑ i, a i • e i = a := by
    funext j
    simp [Finset.sum_apply, e]
  have h := congrArg F he
  rw [map_sum] at h
  change ∑ i, ip (a i • e i) a = ip a a at h
  simpa only [ip_smul_left] using h

theorem positive_ip_coord (ha : Positive a) : ∃ i, 0 < a i ∧ 0 < ip (e i) a := by
  by_contra! hn
  have hs : ∑ i, a i * ip (e i) a ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    rcases (ha.1 i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · exact mul_nonpos_of_nonneg_of_nonpos hi.le (hn i hi)
  rw [sum_simple_ip, ip] at hs
  have hm := norm_pos a ha.2
  omega

theorem positive_ip (ha : Positive a) : ∃ i, 0 < ip (e i) a := by
  obtain ⟨i, _, hi⟩ := positive_ip_coord ha
  exact ⟨i, hi⟩

theorem simple_sub (ha : Rt a) (hp : Positive a) (h : ∀ i, a ≠ e i) :
    ∃ i, Rt (a - e i) ∧ Positive (a - e i) := by
  obtain ⟨i, hi, hip⟩ := positive_ip_coord hp
  have hn : a ≠ -e i := fun he => (pos_simple i).not_neg (he ▸ hp)
  have hu := (ip_bound (rt_e i) ha (h i) hn).2
  have hr : Rt (a - e i) := by
    rw [rt_sub_iff ha (rt_e i), ip_comm]
    omega
  refine ⟨i, hr, fun j => ?_, rt_ne_zero hr⟩
  rw [Pi.sub_apply, e]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    omega
  · rw [ite_eq_right he, sub_zero]
    exact hp.1 j

end ACG
