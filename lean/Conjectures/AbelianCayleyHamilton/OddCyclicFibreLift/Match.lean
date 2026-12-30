import Mathlib

open Equiv
namespace Fibre
def touches {Q : Type} (b : Perm Q) (x q : Q) : Prop := x = q ∨ b x = q

section
variable {Q : Type} [Fintype Q] [DecidableEq Q] {t : ℕ}

private def Good (b : Fin t → Perm Q) (a : Fin t) (p : Bool)
    (E : Fin t → Finset Q) : Prop :=
  ∀ i j x y q r, x ∈ E i → y ∈ E j → touches (b i) x q → touches (b j) y r →
    (q = r → i = j ∧ x = y) ∧ (p = true → b a q ≠ r)

private theorem fresh (b : Fin t → Perm Q) (a : Fin t) (p : Bool)
    (E : Fin t → Finset Q) (ha : E a = ∅) (i : Fin t)
    (n : ℕ) (he : ∀ j, (E j).card ≤ n)
    (hd : (if p then 12 else 4) * (t-1) * n < Fintype.card Q) :
    ∃ x : Q, ∀ j y q r, y ∈ E j → touches (b i) x q → touches (b j) y r →
      q ≠ r ∧ (p = true → b a q ≠ r ∧ b a r ≠ q) := by
  let J := Finset.univ.erase a
  let S := J.biUnion (fun j => E j ∪ (E j).image (b j))
  have hS : S.card ≤ (t-1) * (2*n) := by
    have hJ : J.card = t-1 := by simp [J]
    rw [← hJ]
    apply Finset.card_biUnion_le_card_mul
    intro j _
    exact (Finset.card_union_le _ _).trans (by
      have := Finset.card_image_le (s := E j) (f := b j)
      have := he j
      omega)
  have memS (j : Fin t) (y r : Q) (hy : y ∈ E j) (hr : touches (b j) y r) : r ∈ S := by
    have hj : j ≠ a := by rintro rfl; simp [ha] at hy
    refine Finset.mem_biUnion.mpr ⟨j, by simp [J, hj], Finset.mem_union.mpr ?_⟩
    rcases hr with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr (Finset.mem_image_of_mem _ hy)
  let U := if p then S ∪ S.image (b a) ∪ S.image (b a).symm else S
  have hU : U.card ≤ (if p then 6 else 2) * (t-1) * n := by
    have h1 := Finset.card_union_le S (S.image (b a))
    have h2 := Finset.card_union_le (S ∪ S.image (b a)) (S.image (b a).symm)
    have h3 := Finset.card_image_le (s := S) (f := b a)
    have h4 := Finset.card_image_le (s := S) (f := (b a).symm)
    dsimp [U]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith
  have hF : (U ∪ U.image (b i).symm).card < (Finset.univ : Finset Q).card := by
    rw [Finset.card_univ]
    apply lt_of_le_of_lt (Finset.card_union_le _ _)
    have hi := Finset.card_image_le (s := U) (f := (b i).symm)
    by_cases hp : p = true <;> simp [hp] at hU hd <;> nlinarith
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hF
  refine ⟨x, ?_⟩
  intro j y q r hy hq hr
  have hqU : q ∉ U := by
    intro h
    apply hx
    rw [Finset.mem_union]
    rcases hq with rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Finset.mem_image.mpr ⟨_, h, (b i).symm_apply_apply x⟩)
  have h := memS j y r hy hr
  constructor
  · rintro rfl
    exact hqU (by by_cases hp : p = true <;> simp [U, hp, h])
  · intro hp
    simp only [U, hp, ↓reduceIte, Finset.mem_union] at hqU
    exact ⟨fun e => hqU (.inr (Finset.mem_image.mpr
      ⟨r, h, by rw [← e, Equiv.symm_apply_apply]⟩)),
      fun e => hqU (.inl (.inr (Finset.mem_image.mpr ⟨r, h, e⟩)))⟩

private theorem fill (b : Fin t → Perm Q) (a : Fin t) (p : Bool)
    (hn : ∀ i x, b i x ≠ x)
    (hs : ∀ i j, i ≠ j → ∀ x, b i x ≠ b j x ∧ b j (b i x) ≠ x)
    (n : ℕ) (hd : (if p then 12 else 4) * (t-1) * n < Fintype.card Q)
    (d : Fin t → ℕ) (hdn : ∀ i, d i ≤ n)
    (R : Fin t → Finset Q) (ha : R a = ∅) (hr : ∀ i, (R i).card ≤ d i)
    (hgood : Good b a p R) :
    ∃ E : Fin t → Finset Q, E a = ∅ ∧ (∀ i, i ≠ a → (E i).card = d i) ∧
      (∀ i, R i ⊆ E i) ∧ Good b a p E := by
  classical
  let T := Finset.univ.filter (fun E : Fin t → Finset Q =>
    E a = ∅ ∧ (∀ i, (E i).card ≤ d i) ∧ (∀ i, R i ⊆ E i) ∧ Good b a p E)
  have hT : R ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ha, hr, fun _ => Finset.Subset.refl _, hgood⟩
  obtain ⟨E, he, hmax⟩ := T.exists_max_image (fun E => ∑ j, (E j).card) ⟨R, hT⟩
  obtain ⟨-, heq, hle, hsub, hG⟩ := Finset.mem_filter.mp he
  refine ⟨E, heq, ?_, hsub, hG⟩
  intro i hi
  by_contra hne
  have hlt := lt_of_le_of_ne (hle i) hne
  obtain ⟨x, hx⟩ := fresh b a p E heq i n (fun j => (hle j).trans (hdn j)) hd
  have hxE : x ∉ E i := fun h =>
    (hx i x x x h (.inl rfl) (.inl rfl)).1 rfl
  let F := fun j => if j = i then insert x (E j) else E j
  have hFi : (F i).card = (E i).card + 1 := by simp [F, hxE]
  have hEF (j) : E j ⊆ F j := by
    unfold F
    split
    · exact Finset.subset_insert _ _
    · exact Finset.Subset.refl _
  have hmem (j y) (hy : y ∈ F j) : (j = i ∧ y = x) ∨ y ∈ E j := by
    by_cases hj : j = i <;> simpa [F, hj] using hy
  have hFT : F ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_,
      fun j => (hsub j).trans (hEF j), ?_⟩
    · simp [F, Ne.symm hi, heq]
    · intro j
      by_cases h : j = i
      · subst j
        rw [hFi]
        exact hlt
      · simpa [F, h] using hle j
    · intro j k y z q r hy hz hq hrr
      rcases hmem j y hy with ⟨rfl, rfl⟩ | hy'
      · rcases hmem k z hz with ⟨rfl, rfl⟩ | hz'
        · refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ?_⟩
          rcases hq with rfl | rfl <;> rcases hrr with rfl | rfl
          · exact hn _ _
          · exact (hs _ _ hi _).1.symm
          · exact (hs _ _ hi _).2
          · exact hn _ _
        · have h := hx k z q r hz' hq hrr
          exact ⟨fun e => (h.1 e).elim, fun hp => (h.2 hp).1⟩
      · rcases hmem k z hz with ⟨rfl, rfl⟩ | hz'
        · have h := hx j y r q hy' hrr hq
          exact ⟨fun e => (h.1 e.symm).elim, fun hp => (h.2 hp).2⟩
        · exact hG _ _ _ _ _ _ hy' hz' hq hrr
  exact (not_lt_of_ge (hmax F hFT)) (Finset.sum_lt_sum
    (fun j _ => Finset.card_le_card (hEF j)) ⟨i, Finset.mem_univ _, by omega⟩)

end

theorem matching {Q : Type} [Fintype Q] [DecidableEq Q]
    {t m : ℕ} (ht : 2 ≤ t) (hm : 16 * (t - 1) + 12 ≤ m)
    (hd : 4 * (t-1) * (m-1) < Fintype.card Q)
    (b : Fin t → Perm Q) (g : Fin t → ℕ) (a : Fin t)
    (hn : ∀ i x, b i x ≠ x)
    (hs : ∀ i j, i ≠ j → ∀ x, b i x ≠ b j x ∧ b j (b i x) ≠ x)
    (hg : ∀ i, g i ≤ m) :
    ∃ E R : Fin t → Finset Q,
      E a = ∅ ∧ (∀ i, i ≠ a → (E i).card = g i - 1) ∧
      (∀ i, R i ⊆ E i) ∧ (∀ i, i ≠ a → g i = m → (R i).card = 4) ∧
      (∀ i, (R i).card ≤ 4) ∧
      (∀ i j x y q, x ∈ E i → y ∈ E j → touches (b i) x q → touches (b j) y q →
        i = j ∧ x = y) ∧
      (∀ i j x y q, x ∈ R i → y ∈ R j → touches (b i) x q → ¬ touches (b j) y (b a q))
    := by
  have hm' : 12 ≤ m - 1 := by omega
  have hd' : 12 * (t-1) * 4 < Fintype.card Q := by
    apply lt_of_le_of_lt _ hd
    calc
      _ = 4 * (t-1) * 12 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hm'
  let d := fun i => if g i = m then 4 else 0
  have hd4 (i) : d i ≤ 4 := by unfold d; split <;> omega
  obtain ⟨R, hra, hr, -, hR⟩ :=
    fill b a true hn hs 4 hd' d hd4 (fun _ => ∅) rfl
      (by simp) (by intro i j x y q r hx; simp at hx)
  have hrle (i) : (R i).card ≤ d i := by
    by_cases h : i = a
    · simp [h, hra]
    · exact (hr i h).le
  have hrd (i) : (R i).card ≤ g i - 1 := by
    apply (hrle i).trans
    unfold d
    split <;> omega
  obtain ⟨E, hea, he, hsub, hE⟩ :=
    fill b a false hn hs (m-1) hd (fun i => g i - 1)
      (fun i => Nat.sub_le_sub_right (hg i) 1) R hra hrd
      (fun i j x y q r hx hy hq hr' =>
        ⟨(hR i j x y q r hx hy hq hr').1, by simp⟩)
  refine ⟨E, R, hea, he, hsub, ?_, fun i => (hrle i).trans (hd4 i), ?_, ?_⟩
  · intro i hi him
    simp [hr i hi, d, him]
  · intro i j x y q hx hy hq hr'
    exact (hE i j x y q q hx hy hq hr').1 rfl
  · intro i j x y q hx hy hq hr'
    exact (hR i j x y q (b a q) hx hy hq hr').2 rfl rfl

end Fibre
