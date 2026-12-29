import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Tactic.Ring
open CategoryTheory CategoryTheory.Limits

theorem Conjectures.LanglandsBridges.CentralPairDefectShift : (by
  classical
  exact
    ∀ (r : ℕ),
      (∀ (k : Type) [CommRing k] (a : k) (w z : Fin r → k) (u : k),
        let graph := fun x y : Fin r → k => u*a + (∑ i, x i * y i) = 0
        (∀ j, IsUnit (w j) → ∃! t : k, graph w (Function.update z j t)) ∧
        (∀ j, IsUnit (z j) → ∃! t : k, graph (Function.update w j t) z) ∧
        (∀ y : Fin r → k, (graph 0 y ↔ u*a = 0))) ∧
      (∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C],
        let H := fun X Y : C => Quiver.Hom X Y
        let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
          fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
        let nil := fun X : C => CategoryTheory.CategoryStruct.id X = 0
        let seq : {X Y Z : C} → H X Y → H Y Z → Prop :=
          fun {X Y Z} f g => ∀ T : C, ∀ u : H T Y, (c u g = 0 ↔ ∃ v : H T X, c v f = u)
        ∀ (A N R I J U V D E F G : C)
          (f : H A N) (g : H A R) (i : H I A) (j : H N J)
          (u : H U A) (v : H R V) (a : H D U) (b : H U E) (x : H F V) (y : H V G),
          nil I → nil J → nil D → nil E → nil F → nil G →
          seq a b → seq x y →
          seq i f → seq f j → seq u g → seq g v →
          nil U ∧ nil V ∧
          (∃ h : CategoryTheory.Iso N R, c f h.hom = g) ∧
          (∀ (k : Type) [Field k] [CharZero k] (q : ℕ) (old : k)
            (str : C → k), 1 < q →
            (∀ X Y : C, Nonempty (CategoryTheory.Iso X Y) → str X = str Y) →
            str R = (q : k)^r * old →
            str N = (q : k)^r * old ∧
            ∀ (d n : ℕ) (M : k),
              (old = ((q : k)-1) * (q : k)^((n : ℤ)-d-1) * M ↔
               str N = ((q : k)-1) * (q : k)^((n : ℤ)+r-d-1) * M)))) := by
  classical
  intro r
  constructor
  · intro k _ a w z u graph
    have unique (w z : Fin r → k) (j : Fin r) (hw : IsUnit (w j)) :
        ∃! t : k, graph w (Function.update z j t) := by
      let rest := ∑ i ∈ Finset.univ.erase j, w i * z i
      have test (t : k) : graph w (Function.update z j t) ↔ w j * t = -(u*a + rest) := by
        unfold graph
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        have hr : (∑ i ∈ Finset.univ.erase j, w i * Function.update z j t i) = rest :=
          Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hr,add_comm (w j * t),← add_assoc,add_comm,← eq_neg_iff_add_eq_zero]
      obtain ⟨v,hv⟩ := hw
      refine ⟨↑v⁻¹ * -(u*a+rest), (test _).mpr ?_, ?_⟩
      · rw [← hv, ← mul_assoc, v.mul_inv, one_mul]
      · intro t ht
        rw [← (test t).mp ht, ← hv, ← mul_assoc, v.inv_mul, one_mul]
    refine ⟨unique w z, ?_, fun y => by simp [graph]⟩
    intro j hz
    have eq : graph = fun x y => graph y x := by
      funext x y
      unfold graph
      rw [show (∑ i, x i * y i) = ∑ i, y i * x i from Finset.sum_congr rfl fun _ _ => mul_comm _ _]
    rw [eq]
    exact unique z w j hz
  · intro C _ _ H c nil seq A N R I J U V D E F G f g i j u v a b x y hi hj hd he hf hg
      ab xy ifs fj ug gv
    have fromNil {X Y : C} (hn : nil X) (m : X ⟶ Y) : m = 0 := by
      change 𝟙 X = 0 at hn
      rw [← Category.id_comp m,hn,zero_comp]
    have toNil {X Y : C} (hn : nil Y) (m : X ⟶ Y) : m = 0 := by
      change 𝟙 Y = 0 at hn
      rw [← Category.comp_id m,hn,comp_zero]
    have vanish {X Y Z : C} (i : X ⟶ Y) (j : Y ⟶ Z)
        (hi : nil X) (hj : nil Z) (h : seq i j) : nil Y := by
      obtain ⟨z,hz⟩ := (h Y (𝟙 Y)).mp (toNil hj _)
      change z ≫ i = 𝟙 Y at hz
      rw [fromNil hi i,comp_zero] at hz
      exact hz.symm
    have iso {I A B J : C} (i : I ⟶ A) (f : A ⟶ B) (j : B ⟶ J)
        (hi : nil I) (hj : nil J) (left : seq i f) (right : seq f j) :
        ∃ e : A ≅ B, e.hom = f := by
      obtain ⟨l,hl⟩ := (right _ (𝟙 B)).mp (toNil hj _)
      change l ≫ f = 𝟙 B at hl
      have hker : (f ≫ l - 𝟙 A) ≫ f = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, hl, Category.comp_id, Category.id_comp, sub_self]
      obtain ⟨t,ht⟩ := (left _ _).mp hker
      change t ≫ i = f ≫ l - 𝟙 A at ht
      rw [fromNil hi i, comp_zero] at ht
      exact ⟨⟨f,l,sub_eq_zero.mp ht.symm,hl⟩,rfl⟩
    have nu := vanish a b hd he ab
    have nv := vanish x y hf hg xy
    obtain ⟨ef,hef⟩ := iso i f j hi hj ifs fj
    obtain ⟨eg,heg⟩ := iso u g v nu nv ug gv
    let e := ef.symm.trans eg
    refine ⟨nu,nv,⟨e,?_⟩,?_⟩
    · change f ≫ ef.inv ≫ eg.hom = g
      rw [← hef,← Category.assoc,ef.hom_inv_id,Category.id_comp,heg]
    intro k _ _ q old str hq hstr hR
    have hN := (hstr N R ⟨e⟩).trans hR
    refine ⟨hN,?_⟩
    intro d n M
    have hn : (q : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hN, show (n : ℤ)+r-d-1 = (r : ℤ) + ((n : ℤ)-d-1) by omega,
      zpow_add₀ hn, zpow_natCast]
    rw [show ((q : k)-1) * ((q : k)^r * (q : k)^((n : ℤ)-d-1)) * M =
      (q : k)^r * (((q : k)-1) * (q : k)^((n : ℤ)-d-1) * M) by ring]
    exact (mul_right_inj' (pow_ne_zero r hn)).symm
