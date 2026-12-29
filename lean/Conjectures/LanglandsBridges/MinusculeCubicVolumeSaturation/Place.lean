import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.PlaceProducts
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.PolyReflect

noncomputable section
open scoped Classical
namespace MCV
namespace Place

variable {r s t m n : ℕ}

private abbrev Layout (r t m : ℕ) := ((Fin r × Fin 3) ⊕ Fin t) ≃ Fin m

-- Split a word into its cubic blocks and the letters shared with the other word.
private def separate (u : Layout r t m) : Word m ≃ (Fin r → Word 3) × Word t where
  toFun x := (fun j i => x (u (.inl (j,i))), fun k => x (u (.inr k)))
  invFun x := Sum.elim (fun p => x.1 p.1 p.2) x.2 ∘ u.symm
  left_inv x := by
    funext i
    obtain ⟨p, rfl⟩ := u.surjective i
    rcases p with ⟨j, i⟩ | k <;> simp
  right_inv x := by
    apply Prod.ext
    · funext i j
      simp
    · funext k
      simp

private theorem sum_separate (u : Layout r t m) (f : Word m → ℚ) :
    ∑ x, f x = ∑ a : Fin r → Word 3, ∑ b : Word t, f ((separate u).symm (a,b)) := by
  rw [← Equiv.sum_comp (separate u).symm f, Fintype.sum_prod_type]

private theorem lift_separate (u : Layout r t m) (A : Mat ℚ) (x y : Word m) :
    liftMat A x y =
      (∏ j, liftMat A ((separate u x).1 j) ((separate u y).1 j)) *
        liftMat A (separate u x).2 (separate u y).2 := by
  rw [liftMat, ← Equiv.prod_comp u, Fintype.prod_sum_type, Fintype.prod_prod_type]
  rfl

private theorem push_product (A : Mat ℚ) (c : Cub ℚ) (p : Fin r → Word 3) :
    (∏ j, push A c (p j)) =
      ∑ a : Fin r → Word 3, (∏ j, c (a j)) * (∏ j, liftMat A (p j) (a j)) := by
  unfold push
  rw [Fintype.prod_sum (κ := fun _ => Word 3)]
  simp only [Finset.prod_mul_distrib]

private theorem pair_product (A B : Mat ℚ) (x y : Word t) :
    (∏ j, pair A B (x j) (y j)) = ∑ z : Word t, liftMat A x z * liftMat B y z := by
  unfold pair
  rw [Fintype.prod_sum (κ := fun _ => I)]
  simp only [Finset.prod_mul_distrib, liftMat]

private def basic (c d : Cub ℚ) (u : Layout r t m) (v : Layout s t n) : Ten ℚ m n :=
  fun x y =>
    (∏ i, c ((separate u x).1 i)) * (∏ j, d ((separate v y).1 j)) *
      if (separate u x).2 = (separate v y).2 then 1 else 0

private theorem basic_mem (c d : Cub ℚ) {l h : Prop} (hl : l ∨ r = 0) (hh : h ∨ s = 0)
    (u : Layout r t m) (v : Layout s t n) :
    basic c d u v ∈ spanDisjoint c d m n l h := by
  apply Submodule.subset_span
  refine ⟨r, s, t, u, v, hl, hh, fun x y => ?_⟩
  have he : (separate u x).2 = (separate v y).2 ↔
      ∀ i, x (u (.inr i)) = y (v (.inr i)) := funext_iff
  rw [basic, Fintype.prod_boole]
  by_cases h : (separate u x).2 = (separate v y).2
  · rw [ite_eq_left h, ite_eq_left (he.mp h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (mt he.mpr h)]
    rfl

private theorem monomial_eq_act (c d : Cub ℚ) (u : Layout r t m) (v : Layout s t n)
    (p : Fin r → Word 3) (q : Fin s → Word 3) (x y : Word t) :
    monomial c d p q x y = fun A B : Mat ℚ =>
      act A B (basic c d u v) ((separate u).symm (p,x)) ((separate v).symm (q,y)) := by
  funext A B
  rw [monomial, push_product, push_product, pair_product, act, sum_separate u]
  simp_rw [sum_separate v]
  simp only [basic, lift_separate u, lift_separate v, Equiv.apply_symm_apply, mul_ite, ite_mul,
    mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun b _ => ?_
  ring

private theorem stable (c d : Cub ℚ) (l r : Prop) (m n : ℕ) (F : Ten ℚ m n)
    (hF : F ∈ spanDisjoint c d m n l r)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (fun x y => F (x ∘ σ) (y ∘ τ)) ∈ spanDisjoint c d m n l r := by
  induction hF using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨i, j, k, u, v, hi, hj, he⟩ := hF
    exact Submodule.subset_span
      ⟨i, j, k, u.trans σ, v.trans τ, hi, hj, fun x y => he (x ∘ σ) (y ∘ τ)⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h g => exact Submodule.add_mem _ h g
  | smul a _ _ h => exact Submodule.smul_mem _ a h

end Place

open Place in
theorem place_of_act {m n : ℕ} (c d : Cub ℚ) (l r : Prop) (T : Ten ℚ m n)
    (h : ∀ x y, (fun A B : Mat ℚ => act A B T x y) ∈ placeAlg c d l r) :
    T ∈ spanDisjoint c d m n l r := by
  refine poly_reflect ℚ (fun a b => spanDisjoint c d a b l r) (stable c d l r) ?_
  intro x y
  refine Submodule.span_mono ?_ (placeAlg_le c d l r (h x y))
  rintro f ⟨i, j, t, hi, hj, p, q, b, e, rfl⟩
  let u := Fintype.equivFin ((Fin i × Fin 3) ⊕ Fin t)
  let v := Fintype.equivFin ((Fin j × Fin 3) ⊕ Fin t)
  exact ⟨_, _, basic c d u v, basic_mem c d hi hj u v, _, _, monomial_eq_act c d u v p q b e⟩

end MCV
