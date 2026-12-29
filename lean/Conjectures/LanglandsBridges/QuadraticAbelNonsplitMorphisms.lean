import Mathlib
import Conjectures.LanglandsBridges.SymplecticArtinAbelVanishing

namespace AbelSeat

theorem nonzero (k : Type) [Field k] [CharZero k] (r n : ℕ) (h : n ≤ 2 * r) : (by
  classical
  exact
    let J := Fin r × Fin 2
    let V := J → k
    let E := ExteriorAlgebra k V
    let u := fun i : J => ExteriorAlgebra.ι k (Pi.single i (1 : k) : V)
    let piece := fun m : ℕ => Submodule.span k
      (Set.range fun v : Fin m → J => (List.ofFn fun j => u (v j)).prod)
    ∃ x : E, x ∈ piece n ∧ x ≠ 0) := by
  classical
  intro J V E u piece
  let e : Fin (2*r) ≃ J := Fintype.equivOfCardEq (by simp [J, Nat.mul_comm])
  let b := (Pi.basisFun k J).reindex e.symm
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
    (show n ≤ (Finset.univ : Finset (Fin (2*r))).card by simpa using h)
  refine ⟨b.ExteriorAlgebra s, ?_, b.ExteriorAlgebra.ne_zero s⟩
  apply Submodule.subset_span
  let v := Set.powersetCard.ofFinEmbEquiv.symm (Set.powersetCard.ofCard hs)
  refine ⟨fun i => e (v i), ?_⟩
  rw [ExteriorAlgebra.basis_apply_ofCard b hs]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, Function.comp_apply,
    b, Module.Basis.reindex_apply, Equiv.symm_symm, Pi.basisFun_apply, u, v]

end AbelSeat

theorem Conjectures.LanglandsBridges.QuadraticAbelNonsplitMorphisms : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (g n : ℕ), 1 < g →
      let w := 2 * g - 2
      let r := 124 * w
      let b := 2 * r
      let J := Fin r × Fin 2
      let V := J → k
      let E := ExteriorAlgebra k V
      let u := fun i : J => ExteriorAlgebra.ι k (Pi.single i (1 : k) : V)
      let piece := fun m : ℕ => Submodule.span k
        (Set.range fun v : Fin m → J => (List.ofFn fun j => u (v j)).prod)
      let ω : E := ∑ i : Fin r, u (i, 0) * u (i, 1)
      30*w < n → r < n → n ≤ b →
      ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C],
        let H := fun X Y : C => Quiver.Hom X Y
        let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
          fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
        let test := fun {X Y : C} (f : H X Y) =>
          f ≠ 0 ∧ ¬ ∃ h : H Y X, c f h = CategoryTheory.CategoryStruct.id X
        ∀ (W : Bool → C → Type) [∀ s X, AddCommGroup (W s X)]
          [∀ s X, Module k (W s X)]
          (F : ∀ s X Y, H X Y →+ (W s X →ₗ[k] W s Y)),
          (∀ s X, F s X X (CategoryTheory.CategoryStruct.id X) = LinearMap.id) →
          (∀ s X Y Z f h, F s X Z (c (X := X) (Y := Y) (Z := Z) f h) =
            (F s Y Z h).comp (F s X Y f)) →
          ∀ (X Y Z : C) (a : H X Y) (p : H Y Z)
            (src : ∀ s, E →ₗ[k] W s X),
            (∀ s, Set.InjOn (src s) (piece n : Set E)) →
            Function.Injective (F true X Z (c a p)) →
            (∀ j : ℕ, 1 ≤ j → 2*j ≤ n →
              ∀ x ∈ piece (n-2*j), F false X Y a (src false (ω ^ j * x)) = 0) →
            test a ∧ test (c a p)) := by
  classical
  intro k _ _ g n hg w r b J V E u piece ω hw hr hb C _ _ H c test
    W _ _ F hid hcomp X Y Z a p src hsrc hinj hann
  obtain ⟨x, hx, hx0⟩ : ∃ x : E, x ∈ piece n ∧ x ≠ 0 :=
    AbelSeat.nonzero k r n hb
  have hne (s : Bool) : src s x ≠ 0 := by
    intro hz
    apply hx0
    exact hsrc s hx (piece n).zero_mem (hz.trans (map_zero _).symm)
  have hzero : F false X Y a (src false x) = 0 := by
    have hI : (⊥ : Ideal k) ^ (n - r) = ⊥ := by
      rw [Ideal.zero_eq_bot.symm, zero_pow (by omega : n - r ≠ 0)]
    have hp := Conjectures.LanglandsBridges.SymplecticArtinAbelVanishing
      k ⊥ g n hg hw hr hb hI (fun _ _ => 0) (by intros; exact Submodule.zero_mem _)
    simp only [zero_smul, Finset.sum_const_zero, add_zero] at hp
    exact (hp.2 (W false Y) (W false Z) ((F false X Y a).comp (src false))
      (F false Y Z p) (fun j hj hj' _ y hy => hann j hj hj' y hy) x hx).1
  have hzero' : F false X Z (c a p) (src false x) = 0 := by
    rw [hcomp, LinearMap.comp_apply, hzero, map_zero]
  have hnz : F true X Z (c a p) (src true x) ≠ 0 := by
    intro hh
    exact hne true (hinj (hh.trans (map_zero _).symm))
  have hleft (T : C) (f : H X T) (hf : F false X T f (src false x) = 0) :
      ¬ ∃ h : H T X, c f h = CategoryTheory.CategoryStruct.id X := by
    rintro ⟨s, hs⟩
    have he := hcomp false X T X f s
    rw [hs, hid] at he
    have hv := DFunLike.congr_fun he (src false x)
    rw [LinearMap.id_apply, LinearMap.comp_apply, hf, map_zero] at hv
    exact hne false hv
  refine ⟨⟨?_, hleft Y a hzero⟩, ⟨?_, hleft Z (c a p) hzero'⟩⟩
  · intro ha
    apply hnz
    rw [hcomp, ha, map_zero, LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  · intro hz
    apply hnz
    rw [hz, map_zero, LinearMap.zero_apply]
