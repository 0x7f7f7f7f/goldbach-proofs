import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SplitBasic

/-! Matrix filtrations at arbitrary real weights for a split torus. -/

namespace LiuSplit

noncomputable section

open LiuInert.Inert (Scale)

variable {k H : Type} [NontriviallyNormedField k] [Group H] {n q : ℕ}
  {ord : k → ℤ} {π : k} {x : Fin n → ℝ} {r t : ℝ} {A B : Mat k n}

def Within (ord : k → ℤ) (x : Fin n → ℝ) (r : ℝ) (A : Mat k n) : Prop :=
  ∀ i j, A i j ≠ 0 → r ≤ (ord (A i j) : ℝ) + wt x i - wt x j

def Deep (ord : k → ℤ) (x : Fin n → ℝ) (r : ℝ) (A : Mat k n) : Prop :=
  ∀ i j, A i j ≠ 0 → r < (ord (A i j) : ℝ) + wt x i - wt x j

lemma Deep.within (h : Deep ord x r A) : Within ord x r A := fun i j hn => (h i j hn).le

lemma Within.mono (h : Within ord x r A) (ht : t ≤ r) : Within ord x t A :=
  fun i j hn => ht.trans (h i j hn)

lemma Deep.mono (h : Deep ord x r A) (ht : t ≤ r) : Deep ord x t A :=
  fun i j hn => ht.trans_lt (h i j hn)

lemma deep_zero (ord : k → ℤ) (x : Fin n → ℝ) (r : ℝ) : Deep ord x r 0 := by
  intro i j h
  exact (h rfl).elim

lemma ord_of_norm_le (s : Scale k q ord π) {a b : k} (ha : a ≠ 0) (h : ‖a‖ ≤ ‖b‖) :
    b ≠ 0 ∧ (ord b : ℝ) ≤ ord a := by
  have hb := norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le h)
  rw [s.hn _ ha, s.hn _ hb, zpow_le_zpow_iff_right₀ s.ds.big, neg_le_neg_iff] at h
  exact ⟨hb, by exact_mod_cast h⟩

lemma ord_add_choice (s : Scale k q ord π) {a b : k} (h : a + b ≠ 0) :
    (a ≠ 0 ∧ (ord a : ℝ) ≤ ord (a+b)) ∨ (b ≠ 0 ∧ (ord b : ℝ) ≤ ord (a+b)) := by
  rcases le_max_iff.mp (s.ds.na a b) with h' | h'
  · exact .inl (ord_of_norm_le s h h')
  · exact .inr (ord_of_norm_le s h h')

lemma ord_mul_entry (s : Scale k q ord π) {i j : Idx n} (h : (A * B) i j ≠ 0) :
    ∃ l, A i l ≠ 0 ∧ B l j ≠ 0 ∧
      (ord (A i l) : ℝ) + ord (B l j) ≤ ord ((A * B) i j) := by
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image Finset.univ
    (fun m => ‖A i m * B m j‖) ⟨i, Finset.mem_univ i⟩
  have hb : ‖(A * B) i j‖ ≤ ‖A i l * B l j‖ := by
    rw [Matrix.mul_apply]
    exact LiuInert.Inert.nsum s.ds.na _ _ (norm_nonneg _) hl
  obtain ⟨hn, ho⟩ := ord_of_norm_le s h hb
  have hA := left_ne_zero_of_mul hn
  have hB := right_ne_zero_of_mul hn
  rw [s.ord_mul hA hB, Int.cast_add] at ho
  exact ⟨l, hA, hB, ho⟩

lemma within_one (s : Scale k q ord π) (x : Fin n → ℝ) : Within ord x 0 1 := by
  intro i j hn
  by_cases he : i = j
  · subst j
    simp [s.ord_one]
  · exact (hn (Matrix.one_apply_ne he)).elim

lemma Within.add (ha : Within ord x r A) (s : Scale k q ord π) (hb : Within ord x r B) :
    Within ord x r (A+B) := by
  intro i j hn
  rw [Matrix.add_apply] at *
  rcases ord_add_choice s hn with ⟨h, he⟩ | ⟨h, he⟩
  · exact (ha i j h).trans (by linarith)
  · exact (hb i j h).trans (by linarith)

lemma Deep.add (ha : Deep ord x r A) (s : Scale k q ord π) (hb : Deep ord x r B) :
    Deep ord x r (A+B) := by
  intro i j hn
  rw [Matrix.add_apply] at *
  rcases ord_add_choice s hn with ⟨h, he⟩ | ⟨h, he⟩
  · exact (ha i j h).trans_le (by linarith)
  · exact (hb i j h).trans_le (by linarith)

lemma Within.mul (ha : Within ord x r A) (s : Scale k q ord π) (hb : Within ord x t B) :
    Within ord x (r+t) (A*B) := by
  intro i j hn
  obtain ⟨l, h1, h2, h⟩ := ord_mul_entry s hn
  linarith only [ha i l h1, hb l j h2, h]

lemma Deep.mul_right (ha : Deep ord x r A) (s : Scale k q ord π) (hb : Within ord x 0 B) :
    Deep ord x r (A*B) := by
  intro i j hn
  obtain ⟨l, h1, h2, h⟩ := ord_mul_entry s hn
  linarith only [ha i l h1, hb l j h2, h]

lemma Deep.mul_left (hb : Deep ord x r B) (s : Scale k q ord π) (ha : Within ord x 0 A) :
    Deep ord x r (A*B) := by
  intro i j hn
  obtain ⟨l, h1, h2, h⟩ := ord_mul_entry s hn
  linarith only [ha i l h1, hb l j h2, h]

lemma Deep.of_sub_one (ha : Deep ord x r (A - 1)) (s : Scale k q ord π) (hr : 0 ≤ r) :
    Within ord x 0 A := by
  simpa only [sub_add_cancel] using (ha.within.mono hr).add s (within_one s x)

lemma Deep.product (ha : Deep ord x r (A-1)) (s : Scale k q ord π) (hr : 0 ≤ r)
    (hb : Deep ord x r (B-1)) : Deep ord x r (A*B-1) := by
  have h := (ha.mul_right s (hb.of_sub_one s hr)).add s hb
  rwa [sub_mul, one_mul, sub_add_sub_cancel] at h

/-- Stabilizer of the weighted lattice filtration. -/
def level (s : Scale k q ord π) (g : H →* Mat k n) (x : Fin n → ℝ) : Subgroup H where
  carrier := {a | Within ord x 0 (g a) ∧ Within ord x 0 (g a⁻¹)}
  one_mem' := by simp only [Set.mem_ofPred_eq, inv_one, map_one, and_self]; exact within_one s x
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, mul_inv_rev, map_mul]
    exact ⟨(ha.1.mul s hb.1).mono (by simp), (hb.2.mul s ha.2).mono (by simp)⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

/-- Strict congruence subgroup at depth r. Both bounds make this definition
applicable to any matrix group, without requiring a formula for its inverse. -/
def plus (s : Scale k q ord π) (g : H →* Mat k n) (x : Fin n → ℝ)
    (r : ℝ) (hr : 0 ≤ r) : Subgroup H where
  carrier := {a | Deep ord x r (g a - 1) ∧ Deep ord x r (g a⁻¹ - 1)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, inv_one, map_one, sub_self, and_self]
    exact deep_zero _ _ _
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, mul_inv_rev, map_mul]
    exact ⟨ha.1.product s hr hb.1, hb.2.product s hr ha.2⟩
  inv_mem' {a} ha := ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

variable {s : Scale k q ord π} {g : H →* Mat k n} {hr : 0 ≤ r} {a b : H}

lemma plus_le_level : plus s g x r hr ≤ level s g x :=
  fun _ ha => ⟨ha.1.of_sub_one s hr, ha.2.of_sub_one s hr⟩

lemma level_conj_deep (ha : a ∈ level s g x) (hb : Deep ord x r (g b - 1)) :
    Deep ord x r (g (a*b*a⁻¹) - 1) := by
  have h := (hb.mul_left s ha.1).mul_right s ha.2
  rwa [mul_sub, mul_one, sub_mul, ← map_mul, ← map_mul, ← map_mul,
    mul_inv_cancel, map_one] at h

lemma level_conj_plus (ha : a ∈ level s g x) (hb : b ∈ plus s g x r hr) :
    a*b*a⁻¹ ∈ plus s g x r hr := by
  refine ⟨level_conj_deep ha hb.1, ?_⟩
  rw [mul_inv_rev, inv_inv, mul_inv_rev, ← mul_assoc]
  exact level_conj_deep ha hb.2

end

end LiuSplit
