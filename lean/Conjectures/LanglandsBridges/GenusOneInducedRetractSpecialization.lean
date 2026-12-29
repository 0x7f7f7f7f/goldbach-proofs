import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Choose

open CategoryTheory
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.GenusOneInducedRetractSpecialization : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D]
      (U : CategoryTheory.Functor C D),
      let H := fun X Y : C => Quiver.Hom X Y
      let G := fun X Y : C => Quiver.Hom (U.obj X) (U.obj Y)
      let V := fun n : ℕ => Fin n → k
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let d : {X Y Z : C} → G X Y → G Y Z → G X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      ∀ (a b : C → ℤ → ℕ)
        (s : ∀ X Y i, H X Y →+ (V (a X i) →ₗ[k] V (a Y i)))
        (t : ∀ X Y i, H X Y →+ (V (b X i) →ₗ[k] V (b Y i)))
        (w : ∀ X i, V (a X i) →ₗ[k] V (b X i)),
        (∀ X Y, Function.Bijective (fun f : H X Y => U.map f)) →
        (∀ X Y, ∀ f g : H X Y, U.map (f+g) = U.map f + U.map g) →
        (∀ X i, s X X i (CategoryTheory.CategoryStruct.id X) = LinearMap.id ∧
          t X X i (CategoryTheory.CategoryStruct.id X) = LinearMap.id) →
        (∀ X Y Z i (f : H X Y) (g : H Y Z),
          s X Z i (c f g) = (s Y Z i g).comp (s X Y i f) ∧
          t X Z i (c f g) = (t Y Z i g).comp (t X Y i f)) →
        (∀ X Y i (f : H X Y),
          (w Y i).comp (s X Y i f) = (t X Y i f).comp (w X i)) →
        ∀ (rG rM lG lM : ℤ) (N : ℕ) (F : C) (E : Fin N → C)
          (shift : Fin N → ℤ) (x y : Fin N → ℤ → ℕ)
          (u : ∀ j i, V (x j i) →ₗ[k] V (y j i)),
          let h := fun j i => i + shift j + (rG-rM-2*(lG-lM))
          ∀ (p : ∀ j, G F (E j)) (q : ∀ j, G (E j) F),
            (∑ j, d (X := F) (Y := E j) (Z := F) (p j) (q j)) =
              CategoryTheory.CategoryStruct.id (U.obj F) →
            (∀ j i, Function.Bijective (u j i)) →
            (∀ j i, ∃ (l : V (a (E j) i) ≃ₗ[k] V (x j (h j i)))
              (r : V (b (E j) i) ≃ₗ[k] V (y j (h j i))),
              r.toLinearMap.comp (w (E j) i) =
                (u j (h j i)).comp l.toLinearMap) →
            (∃ (P : ∀ j, H F (E j)) (Q : ∀ j, H (E j) F),
              (∀ j, U.map (P j) = p j ∧ U.map (Q j) = q j) ∧
              (∑ j, c (P j) (Q j)) = CategoryTheory.CategoryStruct.id F) ∧
            ∀ i, Function.Bijective (w F i)) := by
  classical
  intro k _ _ C D _ _ _ _ U H G V c d a b s t w hU ha hid hc hw
    rG rM lG lM N F E shift x y u h p q hsum hu hcomp
  choose P hP using fun j => (hU F (E j)).2 (p j)
  choose Q hQ using fun j => (hU (E j) F).2 (q j)
  have h0 : U.map (0 : H F F) = 0 := by
    have hh := ha F F 0 0
    rw [zero_add] at hh
    exact (add_left_cancel ((add_zero _).trans hh)).symm
  let U' : H F F →+ G F F := { toFun := fun g => U.map g, map_zero' := h0, map_add' := ha F F }
  have hsum' : (∑ j, c (P j) (Q j)) = 𝟙 F := by
    apply (hU F F).1
    change U' (∑ j, c (P j) (Q j)) = U.map (𝟙 F)
    rw [map_sum,U.map_id,← hsum]
    apply Finset.sum_congr rfl
    intro j _
    change U.map (P j ≫ Q j) = p j ≫ q j
    have hp : U.map (P j) = p j := hP j
    have hq : U.map (Q j) = q j := hQ j
    rw [U.map_comp,hp,hq]
  refine ⟨⟨P,Q,fun j => ⟨hP j,hQ j⟩,hsum'⟩, ?_⟩
  intro i
  have hbij (j : Fin N) : Function.Bijective (w (E j) i) := by
    obtain ⟨l,r,he⟩ := hcomp j i
    have hz : Function.Bijective (r.toLinearMap.comp (w (E j) i)) := by
      rw [he]
      exact (hu j _).comp l.bijective
    refine ⟨fun _ _ heq => hz.1 (congrArg r heq), ?_⟩
    intro z
    obtain ⟨a',ha'⟩ := hz.2 (r z)
    exact ⟨a',r.injective ha'⟩
  have hs (z : V (a F i)) : (∑ j, (s (E j) F i (Q j)) (s F (E j) i (P j) z)) = z := by
    have hh := congrArg (s F F i) hsum'
    rw [map_sum,(hid F i).1] at hh
    have hhz := LinearMap.congr_fun hh z
    rw [LinearMap.sum_apply] at hhz
    simpa only [fun j => (hc _ _ _ i (P j) (Q j)).1,LinearMap.comp_apply,LinearMap.id_apply] using hhz
  have ht (z : V (b F i)) : (∑ j, (t (E j) F i (Q j)) (t F (E j) i (P j) z)) = z := by
    have hh := congrArg (t F F i) hsum'
    rw [map_sum,(hid F i).2] at hh
    have hhz := LinearMap.congr_fun hh z
    rw [LinearMap.sum_apply] at hhz
    simpa only [fun j => (hc _ _ _ i (P j) (Q j)).2,LinearMap.comp_apply,LinearMap.id_apply] using hhz
  have nat (X Y : C) (g : H X Y) (z : V (a X i)) :
      w Y i (s X Y i g z) = t X Y i g (w X i z) := LinearMap.congr_fun (hw X Y i g) z
  constructor
  · intro z z' he
    rw [← hs z,← hs z']
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (s (E j) F i (Q j))
    apply (hbij j).1
    rw [nat,nat,he]
  · intro z
    choose v hv using fun j => (hbij j).2 (t F (E j) i (P j) z)
    refine ⟨∑ j, s (E j) F i (Q j) (v j), ?_⟩
    rw [map_sum]
    exact (Finset.sum_congr rfl (fun j _ => by rw [nat,hv])).trans (ht z)
