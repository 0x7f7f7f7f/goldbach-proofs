import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitFrameDefs

/-! Polarization and inverse entries, uniformly in the characteristic. -/

namespace LiuSplit

noncomputable section

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n : ℕ} {g : H →* Mat k n}

def pol (x y : Idx n → k) : k := ∑ i, x i * y (opp i)

lemma pol_eq (x y : Idx n → k) : pol x y = Q (x+y) - Q x - Q y := by
  rw [pol, Fintype.sum_sum_type, Q, Q, Q, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, opp, Sum.elim_inl, Sum.elim_inr, e, f]
  ring

lemma pol_comm (x y : Idx n → k) : pol x y = pol y x := by
  rw [pol_eq, pol_eq, add_comm]
  abel

lemma pol_single (i : Idx n) (x : Idx n → k) : pol (Pi.single i 1) x = x (opp i) := by
  simp [pol, Pi.single_apply, ite_mul]

lemma Q_single (i : Idx n) : Q (Pi.single i (1 : k)) = 0 := by
  cases i <;> simp [Q, Pi.single_apply, e, f]

lemma Q_opp (x : Idx n → k) : Q (fun i => x (opp i)) = Q x := by
  simp [Q, mul_comm]

lemma model.isometry (hg : model g) (a : H) (x : Idx n → k) :
    Q ((g a).mulVec x) = Q x := ((hg _).mp (Set.mem_range_self a)).2.1 x

lemma model.pol (hg : model g) (a : H) (x y : Idx n → k) :
    LiuSplit.pol ((g a).mulVec x) ((g a).mulVec y) = LiuSplit.pol x y := by
  rw [pol_eq, ← Matrix.mulVec_add, hg.isometry, hg.isometry, hg.isometry, pol_eq]

lemma model.inv_entry (hg : model g) (a : H) (i j : Idx n) :
    g a⁻¹ i j = g a (opp j) (opp i) := by
  have he := hg.pol a (Pi.single (opp i) 1) ((g a⁻¹).mulVec (Pi.single j 1))
  rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec,
    pol_comm, pol_single, pol_single, opp_opp, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at he
  exact he.symm

lemma model.column_Q (hg : model g) (a : H) (j : Idx n) : Q (fun i => g a i j) = 0 := by
  have he := hg.isometry a (Pi.single j 1)
  rw [Q_single, Matrix.mulVec_single_one] at he
  exact he

lemma model.row_Q (hg : model g) (a : H) (i : Idx n) : Q (fun j => g a i j) = 0 := by
  have he := hg.column_Q a⁻¹ (opp i)
  simp only [hg.inv_entry, opp_opp] at he
  exact (Q_opp (fun j => g a i j)).symm.trans he

lemma model.row_pol (hg : model g) (a : H) (i j : Idx n) :
    ∑ l, g a i l * g a j (opp l) = if i = opp j then 1 else 0 := by
  have he : (g a * g a⁻¹) i (opp j) = (1 : Mat k n) i (opp j) := by
    rw [← map_mul, mul_inv_cancel, map_one]
  simpa only [Matrix.mul_apply, Matrix.one_apply, hg.inv_entry, opp_opp] using he

end

end LiuSplit
