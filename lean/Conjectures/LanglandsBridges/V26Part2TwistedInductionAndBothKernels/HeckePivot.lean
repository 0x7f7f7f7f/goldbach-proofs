import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitIw

/-! The earliest coordinate of maximal norm is unchanged by the Iwahori subgroup. -/
namespace LiuSplit.Hecke

open LiuInert.Inert (Scale)
open Matrix

variable {k H : Type} [NontriviallyNormedField k] [Group H]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n}
  {w w' : Equiv.Perm (Idx n)} {a b h h' t : H}

structure Peak (x : Idx n → k) (i : Idx n) : Prop where
  nz : x i ≠ 0
  le (j : Idx n) : ‖x j‖ ≤ ‖x i‖
  lt (j : Idx n) : pos j < pos i → ‖x j‖ < ‖x i‖

theorem peak_exists (x : Idx n → k) (hx : x ≠ 0) : ∃ i, Peak x i := by
  classical
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hx
  have hl' : x l ≠ 0 := hl
  obtain ⟨m, _, hm⟩ := Finset.univ.exists_max_image (fun j => ‖x j‖) ⟨l, Finset.mem_univ l⟩
  let s := Finset.univ.filter (fun j => ‖x j‖ = ‖x m‖)
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image pos
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have ei := (Finset.mem_filter.mp hi).2
  refine ⟨i, ?_, ?_, ?_⟩
  · apply norm_pos_iff.mp
    rw [ei]
    exact (norm_pos_iff.mpr hl').trans_le (hm _ (Finset.mem_univ _))
  · intro j
    rw [ei]
    exact hm j (Finset.mem_univ _)
  · intro j hj
    rw [ei]
    exact lt_of_le_of_ne (hm j (Finset.mem_univ _)) (fun h =>
      hj.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))

private lemma row_bound (s : Scale k q ord π) (x : Idx n → k) (A : Mat k n) (j : Idx n) :
    ∃ i, ‖vecMul x A j‖ ≤ ‖x i‖ * ‖A i j‖ := by
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image (fun l => ‖x l * A l j‖)
    ⟨j, Finset.mem_univ j⟩
  refine ⟨i, ?_⟩
  rw [← norm_mul]
  exact LiuInert.Inert.nsum s.ds.na _ _ (norm_nonneg _) hi

lemma iw_peak (s : Scale k q ord π) (hg : model g) (ha : Iw g a)
    {x : Idx n → k} {i : Idx n} (hx : Peak x i) :
    Peak (vecMul x (g a)) i ∧ ‖vecMul x (g a) i‖ = ‖x i‖ := by
  let y := vecMul x (g a)
  have hpos : 0 < ‖x i‖ := norm_pos_iff.mpr hx.nz
  have hle (j : Idx n) : ‖y j‖ ≤ ‖x i‖ := by
    obtain ⟨l, hl⟩ := row_bound s x (g a) j
    exact hl.trans ((mul_le_of_le_one_right (norm_nonneg _) (ha.1 l j)).trans (hx.le l))
  have hlt (j : Idx n) (hj : pos j < pos i) : ‖y j‖ < ‖x i‖ := by
    obtain ⟨l, hl⟩ := row_bound s x (g a) j
    apply lt_of_le_of_lt hl
    by_cases h : pos l < pos i
    · exact (mul_le_of_le_one_right (norm_nonneg _) (ha.1 l j)).trans_lt (hx.lt l h)
    · exact (mul_le_mul_of_nonneg_right (hx.le l) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_right hpos (ha.2 l j (by omega)))
  have hia : Iw g a⁻¹ :=
    (iw_eq_level s hg _).mpr ((level s g (std n)).inv_mem ((iw_eq_level s hg a).mp ha))
  have he : vecMul y (g a⁻¹) = x := by
    unfold y
    rw [vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one]
  have eq : ‖y i‖ = ‖x i‖ := by
    apply le_antisymm (hle i)
    obtain ⟨l, hl⟩ := row_bound s y (g a⁻¹) i
    rw [he] at hl
    have hm := hl.trans (mul_le_of_le_one_right (norm_nonneg _) (hia.1 l i))
    rcases lt_trichotomy (pos l) (pos i) with h | h | h
    · exact ((hlt l h).not_ge hm).elim
    · rwa [pos_inj h] at hm
    · have ht := (mul_le_mul_of_nonneg_right (hle l) (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_right hpos (hia.2 l i h))
      exact (ht.not_ge hl).elim
  refine ⟨?_, eq⟩
  change Peak y i
  constructor
  · exact norm_pos_iff.mp (eq.symm ▸ hpos)
  · intro j
    rw [eq]
    exact hle j
  · intro j hj
    rw [eq]
    exact hlt j hj

/-- Find a nonzero row combination supported on a suffix of the frame
that vanishes in all the strict suffix columns after multiplication. -/
lemma suffix_vector (A : Mat k n) (w : Equiv.Perm (Idx n)) (r : Idx n) :
    ∃ x : Idx n → k, x ≠ 0 ∧ (∀ i, pos (w i) < pos r → x i = 0) ∧
      ∀ i, pos r < pos (w i) → vecMul x A i = 0 := by
  let F : (Idx n → k) →ₗ[k] (Idx n → k) := {
    toFun x i := if pos (w i) < pos r then x i else
      if pos r < pos (w i) then vecMul x A i else 0
    map_add' x y := by
      funext i
      simp only [Pi.add_apply, add_vecMul]
      split_ifs <;> simp
    map_smul' c x := by
      funext i
      simp only [RingHom.id_apply, Pi.smul_apply, smul_vecMul]
      split_ifs <;> simp }
  have hnin : ¬ Function.Injective F := by
    intro hin
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hin (fun _ => (1:k))
    have h := congrFun hx (w.symm r)
    simp [F] at h
  obtain ⟨u, v, he, hn⟩ := Function.not_injective_iff.mp hnin
  have hz : F (u-v) = 0 := by rw [map_sub, he, sub_self]
  refine ⟨u-v, sub_ne_zero.mpr hn, ?_, ?_⟩
  · intro i hi
    simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, ite_eq_left hi]
      using congrFun hz i
  · intro i hi
    simpa only [F, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
      ite_eq_right hi.not_gt, ite_eq_left hi] using congrFun hz i

lemma suffix_peak (s : Scale k q ord π) (hg : model g) (ha : Iw g a)
    (w : Equiv.Perm (Idx n)) (r : Idx n) {x : Idx n → k} (hx : x ≠ 0)
    (hs : ∀ i, pos (w i) < pos r → x i = 0)
    (ht : ∀ i, pos r < pos (w i) → vecMul x (g a) i = 0) :
    Peak x (w.symm r) ∧ Peak (vecMul x (g a)) (w.symm r) ∧
      ‖vecMul x (g a) (w.symm r)‖ = ‖x (w.symm r)‖ := by
  obtain ⟨i, hi⟩ := peak_exists x hx
  obtain ⟨hp, he⟩ := iw_peak s hg ha hi
  have h : pos (w i) = pos r :=
    le_antisymm (le_of_not_gt fun hl => hp.nz (ht i hl))
      (le_of_not_gt fun hl => hi.nz (hs i hl))
  rw [← pos_inj h, Equiv.symm_apply_apply]
  exact ⟨hi, hp, he⟩

end LiuSplit.Hecke
