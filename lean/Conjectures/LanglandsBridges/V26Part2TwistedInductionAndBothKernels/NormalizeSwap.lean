import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.NormalizeMove
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.BruhatShear

/-! Three paired shears realize an exchange of two coordinates and
simultaneously of their opposites, with unit signs. -/

namespace LiuSplit.Normalize
noncomputable section
open LiuInert.Inert (Scale)

variable {n q : ℕ} {k H : Type} [NontriviallyNormedField k] [Group H]
  {ord : k → ℤ} {π : k} {g : H →* Mat k n}
  {x y : Fin n → ℝ} {i j : Idx n}

private lemma shear_row (A : Mat k n) (i j r c : Idx n) (t : k) :
    (shear i j t * A) r c = A r c + (if r = i then t * A j c else 0) -
      (if r = opp j then t * A (opp i) c else 0) := by
  have hs (p q) : (Matrix.single p q t * A) r c = if r = p then t * A q c else 0 := by
    by_cases h : r = p
    · subst r
      rw [Matrix.single_mul_apply_same, ite_eq_left rfl]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, ite_eq_right h]
  rw [shear, Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.sub_apply,
    Matrix.add_apply, hs, hs]

def exchange (k : Type) [NontriviallyNormedField k] (i j : Idx n) : Mat k n :=
  shear i j 1 * (shear j i (-1) * shear i j 1)

lemma exchange_apply (hij : i ≠ j) (ho : i ≠ opp j) (r c : Idx n) :
    exchange k i j r c =
      if r = i then (1 : Mat k n) j c else
      if r = j then -(1 : Mat k n) i c else
      if r = opp i then (1 : Mat k n) (opp j) c else
      if r = opp j then -(1 : Mat k n) (opp i) c else (1 : Mat k n) r c := by
  have ho' := Elim.opp_swap ho
  have hopp := Elim.opp_inj.ne hij
  rw [← Matrix.mul_one (exchange k i j), exchange, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [shear_row]
  by_cases hr : r = i
  · subst r
    simp [hij, hij.symm, ho, ho', (opp_ne i).symm, (opp_ne j).symm]
  by_cases hr' : r = j
  · subst r
    simp [hij.symm, ho, ho', (opp_ne j).symm]
  by_cases hs : r = opp i
  · subst r
    simp [ho.symm, ho'.symm, hopp]
  by_cases hs' : r = opp j
  · subst r
    simp [ho.symm, ho'.symm, hopp, hopp.symm]
  simp [hr, hr', hs, hs']

lemma exchange_realized (hg : model g) (hij : i ≠ j) (ho : i ≠ opp j) :
    ∃ a : H, g a = exchange k i j := by
  obtain ⟨a, ha⟩ := hasShear hg i j hij ho 1
  obtain ⟨b, hb⟩ := hasShear hg j i hij.symm (Elim.opp_swap ho) (-1)
  exact ⟨a * (b * a), by rw [map_mul, map_mul, ha, hb]; rfl⟩

lemma exchange_move (s : Scale k q ord π) (hg : model g) (hij : i ≠ j) (ho : i ≠ opp j)
    (hi : wt x i = wt y j) (hj : wt x j = wt y i)
    (hrest : ∀ r, r ≠ i → r ≠ j → r ≠ opp i → r ≠ opp j → wt x r = wt y r) :
    Move g ord x y := by
  obtain ⟨a, ha⟩ := exchange_realized hg hij ho
  refine ⟨a, ?_⟩
  intro r c hn
  rw [ha, exchange_apply hij ho] at hn ⊢
  have hunit (l : Idx n) (h : wt x r = wt y l) (t : k) (ht : ‖t‖ = 1)
      (hne : (if l = c then t else 0) ≠ 0) :
      0 ≤ (ord (if l = c then t else 0) : ℝ) + wt x r - wt y c := by
    by_cases he : l = c
    · subst c
      simp [s.ord_norm ht, h]
    · exact (hne (ite_eq_right he)).elim
  split_ifs at hn ⊢ with h₁ h₂ h₃ h₄
  · rw [Matrix.one_apply] at hn ⊢
    exact hunit j (by rw [h₁, hi]) 1 (by simp) hn
  · rw [Matrix.one_apply, neg_ite, neg_zero] at hn ⊢
    exact hunit i (by rw [h₂, hj]) (-1) (by simp) hn
  · rw [Matrix.one_apply] at hn ⊢
    exact hunit (opp j) (by rw [h₃, wt_opp, wt_opp, hi]) 1 (by simp) hn
  · rw [Matrix.one_apply, neg_ite, neg_zero] at hn ⊢
    exact hunit (opp i) (by rw [h₄, wt_opp, wt_opp, hj]) (-1) (by simp) hn
  · rw [Matrix.one_apply] at hn ⊢
    exact hunit r (hrest r h₁ h₂ h₃ h₄) 1 (by simp) hn

end
end LiuSplit.Normalize
