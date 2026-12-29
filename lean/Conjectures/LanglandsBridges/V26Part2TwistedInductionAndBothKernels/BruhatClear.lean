import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.BruhatShear
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitOrthogonal

/-! Weighted column elimination. Clearing entries using the pivot in column
j only changes the cleared columns and the column opposite j. -/

namespace LiuSplit.Elim
noncomputable section

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n q : ℕ}
  {ord : k → ℤ} {π : k} {g : H →* Mat k n} {x : Fin n → ℝ} {a : H}
  {j l : Idx n} {t : k}

lemma level_of_within (s : Scale k q ord π) (hg : model g) (ha : Within ord x 0 (g a)) :
    a ∈ level s g x := by
  refine ⟨ha, ?_⟩
  intro i j h
  rw [hg.inv_entry] at h ⊢
  have hh := ha (opp j) (opp i) h
  rw [wt_opp, wt_opp] at hh
  linarith

lemma ord_neg (s : Scale k q ord π) (ht : t ≠ 0) : ord (-t) = ord t := by
  rw [← neg_one_mul t, s.ord_mul (by simp) ht, s.ord_norm (by simp), zero_add]

lemma within_single (h : t ≠ 0 → 0 ≤ (ord t : ℝ) + wt x j - wt x l) :
    Within ord x 0 (Matrix.single j l t) := by
  intro i c hn
  rw [Matrix.single_apply] at hn ⊢
  split at hn
  · next he =>
    rcases he with ⟨rfl, rfl⟩
    simpa using h hn
  · contradiction

lemma within_shear (s : Scale k q ord π) (h : t ≠ 0 → 0 ≤ (ord t : ℝ) + wt x j - wt x l) :
    Within ord x 0 (shear j l t) := by
  rw [shear, sub_eq_add_neg, Matrix.single_neg]
  refine ((within_one s x).add s (within_single h)).add s (within_single ?_)
  intro ht
  have hne := neg_ne_zero.mp ht
  rw [ord_neg s hne, wt_opp, wt_opp]
  linarith [h hne]

lemma mul_shear_change (A : Mat k n) (r : Idx n) (t : k) (ho : l ≠ opp j) :
    (A * shear j l t) r l = A r l + A r j * t := by
  rw [shear, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.mul_single_apply_same, Matrix.mul_single_apply_of_ne _ _ _ _ _ ho,
    sub_zero]

lemma mul_shear_keep (A : Mat k n) (r c : Idx n) (t : k) (hl : c ≠ l) (ho : c ≠ opp j) :
    (A * shear j l t) r c = A r c := by
  rw [shear, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_apply,
    Matrix.add_apply, Matrix.mul_single_apply_of_ne _ _ _ _ _ hl,
    Matrix.mul_single_apply_of_ne _ _ _ _ _ ho, add_zero, sub_zero]

lemma mul_shear_row (A : Mat k n) (r c : Idx n) (t : k)
    (hj : A r j = 0) (hl : A r (opp l) = 0) : (A * shear j l t) r c = A r c := by
  have hz (i b : Idx n) (hi : A r i = 0) : (A * Matrix.single i b t) r c = 0 := by
    by_cases hb : c = b
    · subst c
      rw [Matrix.mul_single_apply_same, hi, zero_mul]
    · exact Matrix.mul_single_apply_of_ne _ _ _ _ _ hb _
  rw [shear, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.sub_apply,
    Matrix.add_apply, hz _ _ hj, hz _ _ hl, add_zero, sub_zero]

def cost (ord : k → ℤ) (x : Fin n → ℝ) (A : Mat k n) (r j : Idx n) : ℝ :=
  (ord (A r j) : ℝ) - wt x j

lemma clear_one (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ) (h : H)
    (r j l : Idx n) (hj : g h r j ≠ 0) (hl : l ≠ j) (ho : l ≠ opp j)
    (hm : g h r l ≠ 0 → cost ord x (g h) r j ≤ cost ord x (g h) r l) :
    ∃ a ∈ level s g x, g (h*a) r l = 0 ∧
      (∀ i c, c ≠ l → c ≠ opp j → g (h*a) i c = g h i c) ∧
      ∀ i, g h i j = 0 → g h i (opp l) = 0 → ∀ c, g (h*a) i c = g h i c := by
  let t := -(g h r l / g h r j)
  obtain ⟨a, ha⟩ := hasShear hg j l hl.symm (opp_swap ho) t
  refine ⟨a, level_of_within s hg ?_, ?_, ?_, ?_⟩
  · rw [ha]
    apply within_shear s
    intro ht
    have hne : g h r l ≠ 0 := fun h₀ => ht (by simp [t, h₀])
    have hm' := hm hne
    unfold cost at hm'
    rw [ord_neg s (div_ne_zero hne hj), s.ord_div hne hj, Int.cast_sub]
    linarith
  · rw [map_mul, ha, mul_shear_change _ _ _ ho]
    unfold t
    field_simp
    ring
  · intro i c hc hc'
    rw [map_mul, ha, mul_shear_keep _ _ _ _ hc hc']
  · intro i hi hi' c
    rw [map_mul, ha, mul_shear_row _ _ _ _ hi hi']

lemma clear_many (s : Scale k q ord π) (hg : model g) (x : Fin n → ℝ) (h : H)
    (r j : Idx n) (hj : g h r j ≠ 0) (T : Finset (Idx n))
    (ht : ∀ l ∈ T, l ≠ j ∧ l ≠ opp j ∧
      (g h r l ≠ 0 → cost ord x (g h) r j ≤ cost ord x (g h) r l)) :
    ∃ a ∈ level s g x, (∀ l ∈ T, g (h*a) r l = 0) ∧
      (∀ i c, c ∉ T → c ≠ opp j → g (h*a) i c = g h i c) ∧
      ∀ i, g h i j = 0 → (∀ l ∈ T, g h i (opp l) = 0) → ∀ c, g (h*a) i c = g h i c := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨1, (level s g x).one_mem, by simp, by simp⟩
  | @insert l T hl ih =>
    have ht' := fun m hm => ht m (Finset.mem_insert_of_mem hm : m ∈ insert l T)
    obtain ⟨a, ha, hclear, hfix, hrow⟩ := ih ht'
    obtain ⟨hlj, hlo, hmin⟩ := ht l (Finset.mem_insert_self _ _)
    have hj' : j ∉ T := fun h₀ => (ht' j h₀).1 rfl
    have hkeep := hfix r j hj' (opp_ne j).symm
    have hkeep' := hfix r l hl hlo
    have hm : g (h*a) r l ≠ 0 → cost ord x (g (h*a)) r j ≤ cost ord x (g (h*a)) r l := by
      unfold cost
      rw [hkeep, hkeep']
      exact hmin
    obtain ⟨b, hb, hz, hf, hr⟩ := clear_one s hg x (h*a) r j l (hkeep.symm ▸ hj) hlj hlo hm
    refine ⟨a*b, (level s g x).mul_mem ha hb, ?_, ?_, ?_⟩
    · intro m hm'
      rw [← mul_assoc]
      rcases Finset.mem_insert.mp hm' with rfl | hmT
      · exact hz
      · rw [hf r m (fun he => hl (he ▸ hmT)) (ht' m hmT).2.1]
        exact hclear m hmT
    · intro i c hc hco
      rw [Finset.mem_insert] at hc
      rw [← mul_assoc, hf i c (fun he => hc (.inl he)) hco]
      exact hfix i c (fun h' => hc (.inr h')) hco
    · intro i hi hT c
      have hk := hrow i hi fun m hm' => hT m (Finset.mem_insert_of_mem hm')
      rw [← mul_assoc, hr i ((hk j).trans hi)
        ((hk _).trans (hT l (Finset.mem_insert_self _ _))), hk]

end
end LiuSplit.Elim
