import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinDet
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinTwist

/-! The standard change of flag fixes the three middle indices. Its representative
may change the sign on the last of them. The resulting conjugation preserves
both the special orthogonal condition and the spin value. -/

namespace TJ.Spin
open LiuInert LiuInert.Inert

variable {n : ℕ} {k G : Type}

theorem wStd_idx (hn : 2 ≤ n) (i : Fin 3) : wStd hn (idx hn i) = idx hn i := by
  fin_cases i
  · exact wStd_hi hn
  · change wStd hn (bar (e (hi hn))) = bar (e (hi hn))
    rw [signed_std hn _, wStd_hi]
  · rfl

theorem tau_range (hn : 2 ≤ n) (i : I n) : τ n i = n ↔ i ∈ Set.range (idx hn) := by
  have hh : τ n i = level n (wStd hn i) := congrFun (level_w hn).symm i
  rw [hh, level_range hn]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (wStd hn).injective ((wStd_idx hn j).trans hj)⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, (wStd_idx hn j).symm⟩

variable [NontriviallyNormedField k] [Group G]
  {g : G →* M k n} {a b r u : G} {w : Equiv.Perm (I n)}

theorem block_mul_tau (hn : 2 ≤ n) (ha : (g a).BlockTriangular (τ n))
    (hb : (g b).BlockTriangular (τ n)) :
    block hn (g (a*b)) = block hn (g a) * block hn (g b) := by
  have ht (i : Fin 3) : τ n (idx hn i) = n := (tau_range hn _).mpr ⟨i, rfl⟩
  ext i j
  rw [map_mul, block, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ (idx_injective hn) _ _ ?_ (fun _ => rfl)
  intro l hl
  rw [← tau_range] at hl
  rcases lt_or_gt_of_ne hl with h | h
  · rw [ha (h.trans_eq (ht i).symm), zero_mul]
  · rw [hb ((ht j).trans_lt h), mul_zero]

theorem coeff_z_sq (hn : 2 ≤ n) (hg : model g) (hr : MonoRep g (wStd hn) r) :
    coeff g (wStd hn) r Inert.z ^ 2 = 1 := by
  obtain ⟨c, _, _, hc⟩ := hr Inert.z
  have he : coeff g (wStd hn) r Inert.z = c := by
    rw [coeff, ← Matrix.col_apply (g r) Inert.z (wStd hn Inert.z), ← Matrix.mulVec_single_one, hc, Pi.single_eq_same]
  have h := mq hg r (Pi.single Inert.z 1)
  rw [hc] at h
  change Inert.Q (Pi.single Inert.z c) = Inert.Q (Pi.single Inert.z (1 : k) : P k n) at h
  rw [he]
  simpa [Inert.Q, e, f, Inert.z, Pi.single_apply] using h

private theorem coeff_idx (hn : 2 ≤ n) (hr : MonoRep g (wStd hn) r) (i : Fin 3) :
    coeff g (wStd hn) r (idx hn i) = ![1, 1, coeff g (wStd hn) r Inert.z] i := by
  fin_cases i
  · exact (hr.coeff_eq (e (hi hn))).2 (by simp [e, Inert.z])
  · exact (hr.coeff_eq (f (hi hn))).2 (by simp [f, Inert.z])
  · rfl

theorem conj_block (hn : 2 ≤ n) (hr : MonoRep g (wStd hn) r) (a : G) :
    block hn (g (r*a*r⁻¹)) * sign3 (coeff g (wStd hn) r Inert.z) =
      sign3 (coeff g (wStd hn) r Inert.z) * block hn (g a) := by
  ext i j
  rw [sign3, Matrix.mul_diagonal, Matrix.diagonal_mul, ← coeff_idx hn hr, ← coeff_idx hn hr]
  have he := hr.conj (r*a*r⁻¹) (idx hn i) (idx hn j)
  rw [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, wStd_idx, wStd_idx] at he
  rw [block, block, Matrix.submatrix_apply, Matrix.submatrix_apply, he,
    mul_inv_cancel_left₀ (hr.coeff_eq _).1]

theorem block_so_tau (hn : 2 ≤ n) (hg : model g) (hr : MonoRep g (wStd hn) r)
    (ha : (g a).BlockTriangular (τ n)) :
    (block hn (g a)).det = 1 ∧ ∀ x, Q 1 ((block hn (g a)).mulVec x) = Q 1 x := by
  have hp : Par g (r*a*r⁻¹) := (hr.ftri a (level n)).mpr (by rw [level_w hn]; exact ha)
  exact sign3_SO (coeff_z_sq hn hg hr) (conj_block hn hr a) (block_so hn hg hp)

theorem value_conj (hn : 2 ≤ n) (hg : model g) (hr : MonoRep g (wStd hn) r)
    (a : G) (ord : k → ℤ) (s c : ℂ) :
    value 1 (block hn (g (r*a*r⁻¹))) ord s c ↔ value 1 (block hn (g a)) ord s c := by
  have ht := coeff_z_sq hn hg hr
  have h := conj_block hn hr a
  exact ⟨value_switch ht h, value_switch ht (sign3_symm ht h)⟩

/-- A conjugated element of the unipotent radical still has diagonal
entries one, which is enough for triviality on the middle quotient. -/
theorem unip_value (hn : 2 ≤ n) (hg : model g) (hr : MonoRep g w r)
    (hu : U g u) (hpu : Par g (r*u*r⁻¹)) (ord : k → ℤ) (ho : ord 1 = 0) (s : ℂ) :
    value 1 (block hn (g (r*u*r⁻¹))) ord s 1 := by
  have hdiag (i : I n) : g (r*u*r⁻¹) i i = 1 := by
    obtain ⟨j, rfl⟩ := w.surjective i
    rw [hr.fdiag, hu j j le_rfl, ite_eq_left rfl]
  have hx : block hn (g (r*u*r⁻¹)) 0 0 = 1 := hdiag (idx hn 0)
  obtain ⟨hdet, hQ⟩ := block_so hn hg hpu
  exact unit_value _ _ one_ne_zero hdet hQ ord (by rw [hx]; exact one_ne_zero)
    (by rw [hx]; exact ho) s

end TJ.Spin
