import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.NormNum

theorem Conjectures.LanglandsBridges.CompactEigenobjectGlobalPerverseBound : (by
  classical
  exact
    ∀ (C : Type) [CategoryTheory.Category.{0} C] (E : Type) [Field E]
      (r m : ℕ) (X I J L : Type),
      let D := Fin r → ℤ
      let H := fun A B : C => Quiver.Hom A B
      let comp : {A B Z : C} → H A B → H B Z → H A Z :=
        fun {A B Z} f g => CategoryTheory.CategoryStruct.comp f g
      let V := fun n : ℕ => Fin n → E
      ∀ (deg : X → D) (openSet : I → Set X) (dim : X → ℤ)
        (F : D → C) (U : D → I → C) (j : ∀ a i, H (U a i) (F a))
        (s : C → X → ℤ → ℕ)
        (readout : ∀ A B : C, H A B → ∀ (x : X) (n : ℤ),
          V (s A x n) →ₗ[E] V (s B x n))
        (hecke : L → X → ℤ → ℕ) (mult : L → ℕ)
        (ct : J → ℤ → ℕ) (dual : X → ℤ → ℕ)
        (t : D → X → X) (h : D → ℕ),
        0 < m →
        (∀ A x n, readout A A (CategoryTheory.CategoryStruct.id A) x n = LinearMap.id) →
        (∀ A B Z (u : H A B) (v : H B Z) x n,
          readout A Z (comp u v) x n =
            (readout B Z v x n).comp (readout A B u x n)) →
        (∀ a (f : H (F a) (F a)), ∃ i, ∃ u : H (F a) (U a i), comp u (j a i) = f) →
        (∀ a i x n, (x ∉ openSet i → s (U a i) x n = 0)) →
        (∀ a x l n, (deg x = a → hecke l x n = mult l * s (F a) x n)) →
        (∀ i, ∃ k : ℤ, ∀ x ∈ openSet i, ∀ n, (dual x n ≠ 0 → n + dim x ≤ k)) →
        (∀ u x, deg (t u x) = deg x - (m : ℤ) • u ∧ dim (t u x) = dim x ∧
          ∀ n, dual x n = h u * dual (t u x) n) →
        let bounded := ∀ a, ∃ i, ∀ x, (deg x = a → x ∉ openSet i →
          ∀ n, s (F a) x n = 0 ∧ ∀ l, hecke l x n = 0)
        let boundedDual := ∀ a, ∃ i, ∀ x, (deg x = a → x ∉ openSet i →
          ∀ n, dual x n = 0)
        (bounded → (∀ z n, ct z n = 0) ∧ boundedDual) →
        bounded ∧ (∀ z n, ct z n = 0) ∧ boundedDual ∧
        (∀ a, ∃ N : ℤ, ∀ x, (deg x = a → ∀ n, (-N < n + dim x → dual x n = 0))) ∧
        (∃ N : ℤ, ∀ x n, (-N < n + dim x → dual x n = 0))) := by
  classical
  intro C _ E _ r m X I J L D H comp V deg openSet dim F U j s readout hecke mult ct
    dual t h hm hid hcomp hsplit hsupport hhecke hlocal hshift bounded boundedDual hc
  have hb : bounded := by
    intro a
    obtain ⟨i, u, hu⟩ := hsplit a (CategoryTheory.CategoryStruct.id (F a))
    refine ⟨i, ?_⟩
    intro x hx hxi n
    have hs : s (F a) x n = 0 := by
      have hu0 := hsupport a i x n hxi
      have e := hcomp _ _ _ u (j a i) x n
      rw [hu, hid] at e
      let v : V (s (F a) x n) := fun _ => 1
      have hv : readout _ _ u x n v = 0 := by
        funext b
        have hlt := b.isLt
        omega
      have eq := LinearMap.congr_fun e v
      rw [LinearMap.id_apply, LinearMap.comp_apply, hv, map_zero] at eq
      by_contra hne
      exact one_ne_zero (congrFun eq ⟨0, Nat.pos_of_ne_zero hne⟩)
    exact ⟨hs, fun l => by rw [hhecke a x l n hx, hs, mul_zero]⟩
  obtain ⟨hct, hbd⟩ := hc hb
  have piece : ∀ a, ∃ k : ℤ, ∀ x, deg x = a →
      ∀ n, dual x n ≠ 0 → n + dim x ≤ k := by
    intro a
    obtain ⟨i, hi⟩ := hbd a
    obtain ⟨k, hk⟩ := hlocal i
    refine ⟨k, ?_⟩
    intro x hx n hn
    exact hk x (by_contra fun hn' => hn (hi x hx hn' n)) n hn
  choose bound hbnd using piece
  refine ⟨hb, hct, hbd, ?_, ?_⟩
  · intro a
    refine ⟨-bound a, ?_⟩
    intro x hx n hgt
    by_contra hne
    have := hbnd a x hx n hne
    omega
  · let rep : (Fin r → Fin m) → D := fun v i => (v i).val
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image Finset.univ (fun v => bound (rep v))
      ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
    refine ⟨-bound (rep v), ?_⟩
    intro x n hgt
    have hm' : 0 < (m : ℤ) := by omega
    let u : D := fun i => deg x i / (m : ℤ)
    let b : Fin r → Fin m := fun i =>
      ⟨(deg x i % (m : ℤ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ hm'.ne')).mpr
        (Int.emod_lt_of_pos _ hm')⟩
    obtain ⟨hdeg, hdim, hdual⟩ := hshift u x
    have hrep : deg (t u x) = rep b := by
      rw [hdeg]
      funext i
      change deg x i - (m : ℤ) • (deg x i / (m : ℤ)) =
        ((deg x i % (m : ℤ)).toNat : ℤ)
      rw [zsmul_eq_mul, Int.cast_id, Int.toNat_of_nonneg (Int.emod_nonneg _ hm'.ne')]
      have eq := Int.emod_add_mul_ediv (deg x i) (m : ℤ)
      omega
    by_contra hn
    have hn' : dual (t u x) n ≠ 0 := by
      intro he
      exact hn (by rw [hdual, he, mul_zero])
    have hle := (hbnd _ _ hrep n hn').trans (hv b (Finset.mem_univ _))
    omega
