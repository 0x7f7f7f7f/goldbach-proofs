import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Multiset.Fintype
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.NormNum

open Polynomial in
private theorem oc_roots (K : Type) [Field K] [IsAlgClosed K] (a b : K) :
    let G := Equiv.Perm (Fin 3)
    let R := {x : Fin 3 → K //
      (∏ t, ((Polynomial.X : Polynomial K) - Polynomial.C (x t))) =
        Polynomial.X^3 + Polynomial.C a * Polynomial.X + Polynomial.C b}
    Nonempty R ∧ ∀ x y : R, ∃ g : G, ∀ t, y.val t = x.val (g t) := by
  classical
  intro G R
  let p : Polynomial K := X ^ 3 + C a * X + C b
  constructor
  · have hd : p.natDegree = 3 := by
      simpa only [p, map_one, map_zero, one_mul, zero_mul, add_zero] using
        (Polynomial.natDegree_cubic (b := 0) (c := a) (d := b) (one_ne_zero : (1 : K) ≠ 0))
    have hm : p.Monic := by
      change p.leadingCoeff = 1
      simpa only [p, map_one, map_zero, one_mul, zero_mul, add_zero] using
        (Polynomial.leadingCoeff_cubic (b := 0) (c := a) (d := b) (one_ne_zero : (1 : K) ≠ 0))
    let s := p.roots.toEnumFinset
    have hs : Fintype.card (Fin 3) = Fintype.card ↥s := by
      rw [Fintype.card_fin, Fintype.card_coe]
      unfold s
      rw [Multiset.card_toEnumFinset, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hd]
    let e : Fin 3 ≃ ↥s := Fintype.equivOfCardEq hs
    refine ⟨⟨fun t => (e t).val.1, ?_⟩⟩
    calc
      (∏ t, (X - C (e t).val.1)) = ∏ u : ↥s, (X - C u.val.1) :=
        Fintype.prod_equiv e _ _ (fun _ => rfl)
      _ = ∏ u ∈ s, (X - C u.1) := Finset.prod_coe_sort s (fun u => X - C u.1)
      _ = (p.roots.map (fun z => X - C z)).prod :=
        (Multiset.prod_map_eq_prod_toEnumFinset p.roots (fun z => X - C z)).symm
      _ = p := ((IsAlgClosed.splits p).eq_prod_roots_of_monic hm).symm
  · have roots_eq (x : R) : (Finset.univ : Finset (Fin 3)).val.map x.val = p.roots := by
      have hp : (((Finset.univ : Finset (Fin 3)).val.map x.val).map
          (fun z => X - C z)).prod = p := by
        rw [Multiset.map_map, Finset.prod_map_val]
        exact x.property
      exact (Polynomial.roots_multiset_prod_X_sub_C _).symm.trans (congrArg Polynomial.roots hp)
    have hc (x : R) (z : K) : Fintype.card {t // x.val t = z} = p.roots.count z := by
      rw [← roots_eq x, Multiset.count_map, ← Finset.filter_val]
      exact Fintype.card_of_subtype _ (fun t => by simp [eq_comm])
    intro x y
    let e (z : K) : {t // y.val t = z} ≃ {t // x.val t = z} :=
      Fintype.equivOfCardEq ((hc y z).trans (hc x z).symm)
    exact ⟨Equiv.ofFiberEquiv e, fun t => (Equiv.ofFiberEquiv_map e t).symm⟩
open CategoryTheory
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.OrderedCubicTrivialDefectSummand : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (I : Type)
      (L : I → Type) [∀ i, Field (L i)] [∀ i, IsAlgClosed (L i)]
      (a b : ∀ i, L i),
      let G := Equiv.Perm (Fin 3)
      let R := fun i => {x : Fin 3 → L i //
        (∏ t, ((Polynomial.X : Polynomial (L i)) - Polynomial.C (x t))) =
          Polynomial.X^3 + Polynomial.C (a i) * Polynomial.X + Polynomial.C (b i)}
      (∀ i, Nonempty (R i) ∧ ∀ x y : R i, ∃ g : G, ∀ t, y.val t = x.val (g t)) ∧
      ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
        (n : I → C → ℕ),
        let V := fun i X => Fin (n i X) → k
        let H := fun X Y : C => Quiver.Hom X Y
        let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
          fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
        let idc := fun X : C => CategoryTheory.CategoryStruct.id X
        ∀ (T : ∀ i X Y, H X Y →+ (V i X →ₗ[k] V i Y)),
          (∀ i X, T i X X (idc X) = LinearMap.id) →
          (∀ i X Y Z (f : H X Y) (g : H Y Z),
            T i X Z (c f g) = (T i Y Z g).comp (T i X Y f)) →
          (∀ X Y (f : H X Y), ((∀ i, Function.Bijective (T i X Y f)) →
            CategoryTheory.IsIso f)) →
          ∀ (P Y U : C) (f : H P Y) (j : H U Y) (p : H Y U)
            (u : G → H Y Y)
            (e : ∀ i, V i Y ≃ₗ[k] (R i → V i P)),
            c j p = idc U → c f (c p j) = f →
            (6 : ℕ) • (c p j) = ∑ g, u g →
            (∀ i v x, e i (T i P Y f v) x = v) →
            (∀ i (g : G) v (x y : R i),
              ((∀ t, y.val t = x.val (g t)) →
              e i (T i Y Y (u g) v) x = e i v y)) →
            CategoryTheory.IsIso (c f p) ∧
            ∃ r : H Y P, c f r = idc P ∧ c r f = c p j ∧
              ∀ (D : Type) [CategoryTheory.Category.{0} D]
                (F : CategoryTheory.Functor C D),
                CategoryTheory.IsIso (F.map (c f p)) ∧
                CategoryTheory.CategoryStruct.comp (F.map f) (F.map r) =
                  CategoryTheory.CategoryStruct.id (F.obj P) ∧
                CategoryTheory.CategoryStruct.comp (F.map r) (F.map f) =
                  F.map (c p j)) := by
  classical
  intro k _ _ I L _ _ a b G R
  have hroots (i : I) : Nonempty (R i) ∧ ∀ x y : R i, ∃ g : G, ∀ t, y.val t = x.val (g t) :=
    oc_roots (L i) (a i) (b i)
  refine ⟨hroots,?_⟩
  intro C _ _ n V H c idc T hid hcomp hiso P Y U f j p u e hjp hfp hsum hf hu
  have hfj : c (c f p) j = f := by
    change (f ≫ p) ≫ j = f
    rw [Category.assoc]
    exact hfp
  have heq : IsIso (c f p) := by
    apply hiso
    intro i
    obtain ⟨⟨o⟩,htrans⟩ := hroots i
    have hm (v : V i U) : T i Y U p (T i U Y j v) = v := by
      change ((T i Y U p).comp (T i U Y j)) v = _
      rw [← hcomp,hjp,hid,LinearMap.id_apply]
    have hJ (v : V i P) : T i U Y j (T i P U (c f p) v) = T i P Y f v := by
      change ((T i U Y j).comp (T i P U (c f p))) v = _
      rw [← hcomp,hfj]
    constructor
    · intro v w hvw
      have hh := congrArg (T i U Y j) hvw
      rw [hJ,hJ] at hh
      exact (hf i v o).symm.trans ((congrFun (congrArg (e i) hh) o).trans (hf i w o))
    intro v
    let z := T i U Y j v
    have hpr : T i Y Y (c p j) z = z := by
      rw [hcomp, LinearMap.comp_apply]
      exact congrArg (T i U Y j) (hm v)
    have hsum' : (6 : ℕ) • z = ∑ g, T i Y Y (u g) z := by
      have hh := congrArg (T i Y Y) hsum
      rw [map_nsmul, map_sum] at hh
      have hv := DFunLike.congr_fun hh z
      rw [LinearMap.sum_apply] at hv
      simpa only [LinearMap.smul_apply,hpr] using hv
    have he (x : R i) : (6 : ℕ) • (e i z x) = ∑ g, e i (T i Y Y (u g) z) x := by
      have hh := congrArg (e i) hsum'
      rw [map_nsmul,map_sum] at hh
      have hv := congrFun hh x
      rw [Finset.sum_apply] at hv
      exact hv
    have hconst (x : R i) : e i z x = e i z o := by
      obtain ⟨h,hh⟩ := htrans o x
      have hs : (6 : ℕ) • (e i z x) = (6 : ℕ) • (e i z o) := by
        rw [he,he]
        refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
        intro g
        let y : R i := ⟨fun t => x.val (g t), by
          exact (Equiv.prod_comp g (fun t => (Polynomial.X : Polynomial (L i)) -
            Polynomial.C (x.val t))).trans x.property⟩
        exact (hu i g z x y (fun _ => rfl)).trans
          (hu i (h*g) z o y (fun t => hh (g t))).symm
      funext t
      have ht := congrFun hs t
      change (6 : ℕ) • (e i z x t) = (6 : ℕ) • (e i z o t) at ht
      rw [nsmul_eq_mul,nsmul_eq_mul] at ht
      exact mul_left_cancel₀ (by norm_num : ((6 : ℕ) : k) ≠ 0) ht
    refine ⟨e i z o, ?_⟩
    have hv : T i P Y f (e i z o) = z := by
      apply (e i).injective
      funext x
      exact (hf i _ x).trans (hconst x).symm
    rw [hcomp,LinearMap.comp_apply,hv]
    exact hm v
  letI : IsIso (f ≫ p) := heq
  let r := p ≫ inv (f ≫ p)
  have hfr : f ≫ r = 𝟙 P := by
    unfold r
    rw [← Category.assoc, IsIso.hom_inv_id]
  have hrf : r ≫ f = p ≫ j := by
    have haux : inv (f ≫ p) ≫ f = j := by
      apply (cancel_epi (f ≫ p)).mp
      rw [← Category.assoc,IsIso.hom_inv_id,Category.id_comp]
      exact hfj.symm
    unfold r
    rw [Category.assoc,haux]
  refine ⟨heq,r,hfr,hrf,?_⟩
  intro D _ F
  change IsIso (F.map (f ≫ p)) ∧ F.map f ≫ F.map r = 𝟙 _ ∧ F.map r ≫ F.map f = F.map (p ≫ j)
  exact ⟨by infer_instance, by rw [← F.map_comp,hfr,F.map_id], by rw [← F.map_comp,hrf]⟩
