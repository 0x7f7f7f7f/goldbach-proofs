import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.HeckePivot
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFrame
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.CompareOrder

/-! Triangularity under a diagonal with weakly increasing norms. -/
namespace LiuSplit.Hecke

open LiuInert.Inert (Scale)
open Matrix

variable {k H : Type} [NontriviallyNormedField k] [Group H]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n}
  {w w' : Equiv.Perm (Idx n)} {a b h h' t : H}

variable {L : Idx n → k} {c : H}

/-- Compare the pivots at row r, assuming that the two strict suffixes agree.
An adapted row combination kills every strict suffix column on both sides. -/
lemma compare_suffix (s : Scale k q ord π) (hg : model g)
    (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j, pos i ≤ pos j → ‖L i‖ ≤ ‖L j‖)
    (ha : Iw g a) (hb : Iw g b) (hc : Tri w w' (g c))
    (he : g a * diagonal L = g c * g b)
    (r : Idx n) (htail : ∀ l, pos r < pos l → w'.symm l = w.symm l) :
    pos (w.symm r) ≤ pos (w'.symm r) ∧
      (w'.symm r = w.symm r → ‖g c (w.symm r) (w.symm r)‖ = ‖L (w.symm r)‖) := by
  obtain ⟨x, hx, hs, ht⟩ := suffix_vector (g a) w r
  let y := vecMul x (g c)
  have hy : y ≠ 0 := by
    intro e
    have hh := congrArg (fun z => vecMul z (g c⁻¹)) e
    apply hx
    change vecMul (vecMul x (g c)) (g c⁻¹) = vecMul 0 (g c⁻¹) at hh
    rwa [vecMul_vecMul, ← map_mul, mul_inv_cancel, map_one, vecMul_one, zero_vecMul] at hh
  have hys (i) (hi : pos (w' i) < pos r) : y i = 0 := by
    change ∑ j, x j * g c j i = 0
    apply Finset.sum_eq_zero
    intro j _
    rcases lt_or_ge (pos (w j)) (pos r) with hj | hj
    · rw [hs _ hj, zero_mul]
    · rw [hc _ _ (hi.trans_le hj), mul_zero]
  have hxy (i) : vecMul y (g b) i = vecMul x (g a) i * L i := by
    unfold y
    rw [vecMul_vecMul, ← he, ← vecMul_vecMul, vecMul_diagonal]
  have hyt (i) (hi : pos r < pos (w' i)) : vecMul y (g b) i = 0 := by
    have e := htail (w' i) hi
    rw [Equiv.symm_apply_apply, Equiv.eq_symm_apply] at e
    rw [hxy, ht i (e.symm ▸ hi), zero_mul]
  obtain ⟨px, pu, ex⟩ := suffix_peak s hg ha w r hx hs ht
  obtain ⟨_, pv, ey⟩ := suffix_peak s hg hb w' r hy hys hyt
  constructor
  · by_contra! h
    have bound := pv.le (w.symm r)
    rw [hxy, hxy, norm_mul, norm_mul] at bound
    have strict := mul_lt_mul_of_pos_right (pu.lt _ h) (norm_pos_iff.mpr (hL (w'.symm r)))
    exact (strict.trans_le (mul_le_mul_of_nonneg_left (hmono _ _ h.le) (norm_nonneg _))).not_ge bound
  · intro eq
    have hy' : y (w'.symm r) = x (w.symm r) * g c (w.symm r) (w'.symm r) := by
      change ∑ j, x j * g c j (w'.symm r) = _
      rw [Finset.sum_eq_single (w.symm r)]
      · intro j _ hj
        have h : pos (w j) ≠ pos r := fun e => hj (w.eq_symm_apply.mpr (pos_inj e))
        rcases h.lt_or_gt with h | h
        · rw [hs _ h, zero_mul]
        · rw [hc j _ (by rwa [Equiv.apply_symm_apply]), mul_zero]
      · simp
    rw [hxy, hy', norm_mul, norm_mul, eq, ex] at ey
    exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr px.nz) ey).symm

lemma diag_conjugate (hg : model g) (hw : Signed w)
    (hh : TriFrame (g h) w) (hh' : TriFrame (g h') w) (r : Idx n) :
    g (h'*h⁻¹) r r = g (h⁻¹*h') (w.symm r) (w.symm r) := by
  have hi := TriFrame.inv hg hw hh
  have hm : Tri w w (g (h⁻¹*h')) := by rw [map_mul]; exact hi.mul hh'.tri
  have he : g h r (w.symm r) * g h⁻¹ (w.symm r) r = 1 := by
    have e := hh.tri.mul_entry hi (i := r) (j := r) rfl
    rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply_eq] at e
    exact e.symm
  have hep : g h' = g h * g (h⁻¹*h') := by rw [← map_mul, mul_inv_cancel_left]
  rw [map_mul, hh'.tri.mul_entry hi (i := r) (j := r) rfl]
  change g h' r (w.symm r) * g h⁻¹ (w.symm r) r = _
  rw [hep, hh.tri.mul_entry hm (i := r) (j := w.symm r) (w.apply_symm_apply r).symm]
  change g h r (w.symm r) * g (h⁻¹*h') (w.symm r) (w.symm r) *
    g h⁻¹ (w.symm r) r = _
  rw [mul_right_comm, he, one_mul]

theorem frame_order (s : Scale k q ord π) (hg : model g)
    (hL : ∀ i, L i ≠ 0) (hmono : ∀ i j, pos i ≤ pos j → ‖L i‖ ≤ ‖L j‖)
    (ha : Iw g a) (hb : Iw g b) (hw : Signed w)
    (hh : TriFrame (g h) w) (hh' : TriFrame (g h') w')
    (he : g a * diagonal L = g (h⁻¹*h') * g b) :
    Before w' w ∨ w' = w ∧ ∀ r, ‖g (h'*h⁻¹) r r‖ = ‖L (w.symm r)‖ := by
  have htri : Tri w w' (g (h⁻¹*h')) := by
    rw [map_mul]
    exact (TriFrame.inv hg hw hh).mul hh'.tri
  rcases Compare.before_cases w' w with hlt | eq | hgt
  · exact .inl hlt
  · subst w'
    refine .inr ⟨rfl, ?_⟩
    intro r
    rw [diag_conjugate hg hw hh hh']
    exact (compare_suffix s hg hL hmono ha hb htri he r (fun _ _ => rfl)).2 rfl
  · obtain ⟨r, hr, ht⟩ := hgt
    exact (hr.not_ge (compare_suffix s hg hL hmono ha hb htri he r
      (fun l hl => (ht l hl).symm)).1).elim

end LiuSplit.Hecke
