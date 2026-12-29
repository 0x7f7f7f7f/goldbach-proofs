import Mathlib

open Equiv Equiv.Perm Finset
open scoped Classical

namespace CycleEnumeration

variable {n : ℕ}

noncomputable def count (s : Perm (Fin n)) : ℕ :=
  (univ.filter (fun i : Fin n => ∀ k : ℕ, i ≤ (s ^ k) i)).card

private theorem invariant {α : Type} (s : Perm (Fin n)) (f : Fin n → α)
    (hf : ∀ i, f (s i) = f i) {i j} (h : s.SameCycle i j) : f i = f j := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, hf, ih]

private theorem count_image {α : Type} [DecidableEq α] (s : Perm (Fin n)) (f : Fin n → α)
    (hf : ∀ i j, f i = f j ↔ s.SameCycle i j) :
    count s = (univ.image f).card := by
  let t := univ.filter (fun i : Fin n => ∀ k : ℕ, i ≤ (s ^ k) i)
  have least {i j} (hi : i ∈ t) (e : f i = f j) : i ≤ j := by
    obtain ⟨k, rfl⟩ := ((hf i j).mp e).exists_nat_pow_eq
    exact (mem_filter.mp hi).2 k
  have inj : Set.InjOn f t := fun _ hi _ hj e => le_antisymm (least hi e) (least hj e.symm)
  change t.card = _
  rw [← card_image_of_injOn inj]
  congr 1
  refine Subset.antisymm (image_mono f (subset_univ _)) ?_
  intro a ha
  obtain ⟨i, _, rfl⟩ := mem_image.mp ha
  let u := univ.filter (fun j => f j = f i)
  have hu : u.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have eq := (mem_filter.mp (min'_mem u hu)).2
  refine mem_image.mpr ⟨u.min' hu, mem_filter.mpr ⟨mem_univ _, fun k => ?_⟩, eq⟩
  apply min'_le
  exact mem_filter.mpr ⟨mem_univ _, ((hf _ _).mpr SameCycle.rfl.pow_left).trans eq⟩

private def label (s : Perm (Fin n)) := @Quotient.mk _ (SameCycle.setoid s)

private theorem labels (s : Perm (Fin n)) (i j : Fin n) :
    label s i = label s j ↔ s.SameCycle i j :=
  ⟨Quotient.exact, @Quotient.sound _ (SameCycle.setoid s) i j⟩

private theorem step (p : Fin (n+1)) (s : Perm (Fin n)) :
    count (decomposeFin.symm (p,s)) = count s + if p = 0 then 1 else 0 := by
  let r := decomposeFin.symm (p,s)
  let f := fun i : Fin n => label r i.succ
  let g : Fin (n+1) → Option (Quotient (SameCycle.setoid s)) :=
    Fin.cases none (fun i => some (label s i))
  let b : Fin (n+1) → Option (Quotient (SameCycle.setoid s)) :=
    Fin.cases (g p) (fun i => some (label s i))
  have bp : b p = g p := by cases p using Fin.cases <;> simp [b,g]
  have hb : ∀ i, b (r i) = b i := by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [r, decomposeFin_symm_apply_zero] using
        (show b p = b 0 by rw [bp]; simp [b])
    | succ i =>
      have e : label s (s i) = label s i := (labels _ _ _).mpr SameCycle.rfl.apply_left
      simp only [r, decomposeFin_symm_apply_succ, swap_apply_def, Fin.succ_ne_zero, ite_false]
      split
      · next h => simp [b, ← h, g, e]
      · simp [b, e]
  have link : label r 0 = label r p := by
    apply (labels _ _ _).mpr
    simpa only [r, decomposeFin_symm_apply_zero] using
      (show r.SameCycle 0 (r 0) from SameCycle.rfl.apply_right)
  have hs : ∀ i, f (s i) = f i := by
    intro i
    have e : label r (r i.succ) = f i := (labels _ _ _).mpr SameCycle.rfl.apply_left
    rw [show r i.succ = swap 0 p (s i).succ from decomposeFin_symm_apply_succ s p i] at e
    simp only [swap_apply_def, Fin.succ_ne_zero, ite_false] at e
    split at e
    · next h => unfold f; rw [h, ← link]; exact e
    · exact e
  have hf : ∀ i j, f i = f j ↔ s.SameCycle i j := by
    intro i j
    refine ⟨fun e => ?_, invariant s f hs⟩
    have v := invariant r b hb ((labels r i.succ j.succ).mp e)
    apply (labels _ _ _).mp
    simpa [b] using v
  have images : univ.image (label r) = insert (label r 0) (univ.image f) := by
    ext a
    simp only [mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i,rfl⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨i.succ,rfl⟩
  change count r = _
  rw [count_image r _ (labels r), images, count_image s f hf]
  by_cases hp : p = 0
  · have miss : label r 0 ∉ univ.image f := by
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp h
      have v := invariant r b hb ((labels r i.succ 0).mp hi)
      simp [b, hp, g] at v
    rw [card_insert_of_notMem miss, ite_eq_left hp]
  · obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero hp
    have hit : label r 0 ∈ univ.image f :=
      mem_image.mpr ⟨i, mem_univ _, by unfold f; rw [hi, link]⟩
    rw [insert_eq_of_mem hit, ite_eq_right hp, Nat.add_zero]

end CycleEnumeration

open CycleEnumeration

theorem Conjectures.LanglandsBridges.CyclePathEnumerator : (by
  classical
  exact
    ∀ (R : Type) [CommSemiring R] (n : ℕ) (x y : R),
      let c : Equiv.Perm (Fin n) → ℕ := fun σ =>
        (Finset.univ.filter (fun i : Fin n => ∀ k : ℕ, i ≤ (σ ^ k) i)).card
      (∑ σ : Equiv.Perm (Fin n), x ^ c σ * y ^ (n - c σ)) =
        ∏ i : Fin n, (x + (i.val : R) * y)) := by

  classical
  intro R inst n x y c
  change (∑ s : Perm (Fin n), x ^ count s * y ^ (n - count s)) = _
  clear c
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ,
      Fin.prod_univ_castSucc]
    simp only [step, ite_true, Fin.succ_ne_zero, ite_false, Nat.add_zero, Fin.val_castSucc,
      Fin.val_last, Nat.succ_sub_succ_eq_sub, pow_succ]
    rw [← ih, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum, ← sum_add_distrib,
      sum_mul]
    refine sum_congr rfl fun s _ => ?_
    have h : count s ≤ n := by
      unfold count
      exact (card_filter_le _ _).trans (by simp)
    rw [show n + 1 - count s = n - count s + 1 by omega, pow_succ]
    ring
