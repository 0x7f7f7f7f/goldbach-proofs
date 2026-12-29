import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Ideal.Span

private theorem so_span {R I : Type} [CommRing R] [Fintype I] (u : I → R) (F : R)
    (hF : F ∈ Ideal.span (Set.range u)) :
    ∃ w : I → R, F = ∑ i, u i * w i := by
  classical
  change F ∈ Submodule.span R (Set.range u) at hF
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨fun j => if i = j then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ hji
      simp [hji.symm]
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf⟩ := hx
    obtain ⟨g, hg⟩ := hy
    refine ⟨fun j => f j + g j, ?_⟩
    rw [hf, hg]
    simp only [mul_add, Finset.sum_add_distrib]
  | smul a x _ hx =>
    obtain ⟨f, hf⟩ := hx
    refine ⟨fun j => a * f j, ?_⟩
    rw [smul_eq_mul, hf, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

open CategoryTheory

section
variable {C : Type} [Category.{0} C] [Preadditive C]

private theorem so_to_zero {X Y : C} (hy : 𝟙 Y = 0) (f : X ⟶ Y) : f = 0 := by
  calc
    f = f ≫ 𝟙 Y := (Category.comp_id f).symm
    _ = 0 := by rw [hy]; simp

private theorem so_transfer {X Y : C} (e : X ≅ Y) (hx : 𝟙 X = 0) : 𝟙 Y = 0 := by
  calc
    𝟙 Y = e.inv ≫ e.hom := e.inv_hom_id.symm
    _ = 0 := by rw [so_to_zero hx e.inv]; simp

private theorem so_extension {L O R : C} (j : L ⟶ O) (d : O ⟶ R)
    (hex : ∀ T : C, ∀ x : T ⟶ O, x ≫ d = 0 ↔ ∃ y : T ⟶ L, y ≫ j = x)
    (hL : 𝟙 L = 0) (hR : 𝟙 R = 0) : 𝟙 O = 0 := by
  obtain ⟨v, hv⟩ := (hex O (𝟙 O)).mp (so_to_zero hR _)
  rw [← hv, so_to_zero hL v]
  simp

private theorem so_res_iso {X O P W : C} (i : X ⟶ O) (res : O ⟶ P) (δ : P ⟶ W)
    (hi : ∀ T : C, ∀ x : T ⟶ O, x ≫ res = 0 ↔ ∃ y : T ⟶ X, y ≫ i = x)
    (hr : ∀ T : C, ∀ x : T ⟶ P, x ≫ δ = 0 ↔ ∃ y : T ⟶ O, y ≫ res = x)
    (hX : 𝟙 X = 0) (hW : 𝟙 W = 0) : IsIso res := by
  obtain ⟨s, hs⟩ := (hr P (𝟙 P)).mp (so_to_zero hW _)
  have hz : ((res ≫ s) - 𝟙 O) ≫ res = 0 := by
    rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id, Category.id_comp, sub_self]
  obtain ⟨v, hv⟩ := (hi O ((res ≫ s) - 𝟙 O)).mp hz
  have he : res ≫ s = 𝟙 O := by
    apply sub_eq_zero.mp
    rw [← hv, so_to_zero hX v]
    simp
  exact ⟨⟨s, he, hs⟩⟩

end

private theorem so_compare {C F : Type} [Category.{0} C] [Category.{0} F]
    (base : C ⥤ F) {B X : C} {Y A : F}
    (tight : base.obj B ⟶ Y) (push : Y ⟶ A) (pull : base.obj X ⟶ A)
    (hbij : ∀ B X : C, Function.Bijective (fun f : B ⟶ X => base.map f))
    [IsIso tight] [IsIso push] [IsIso pull] :
    ∃! e : B ≅ X, base.map e.hom ≫ pull = tight ≫ push := by
  let e : base.obj B ≅ base.obj X :=
    (asIso tight) ≪≫ ((asIso push) ≪≫ (asIso pull).symm)
  obtain ⟨f, hf⟩ := (hbij B X).2 e.hom
  obtain ⟨g, hg⟩ := (hbij X B).2 e.inv
  change base.map f = e.hom at hf
  change base.map g = e.inv at hg
  have hfg : f ≫ g = 𝟙 B := by
    apply (hbij B B).1
    change base.map (f ≫ g) = base.map (𝟙 B)
    rw [base.map_comp, hf, hg, e.hom_inv_id, base.map_id]
  have hgf : g ≫ f = 𝟙 X := by
    apply (hbij X X).1
    change base.map (g ≫ f) = base.map (𝟙 X)
    rw [base.map_comp, hg, hf, e.inv_hom_id, base.map_id]
  let w : B ≅ X := ⟨f, g, hfg, hgf⟩
  have hw : base.map w.hom ≫ pull = tight ≫ push := by
    change base.map f ≫ pull = _
    rw [hf]
    change (tight ≫ push ≫ inv pull) ≫ pull = tight ≫ push
    simp
  refine ⟨w, hw, ?_⟩
  intro v hv
  apply Iso.ext
  apply (hbij B X).1
  change base.map v.hom = base.map w.hom
  have hh := congrArg (fun z : base.obj B ⟶ A => z ≫ inv pull) (hv.trans hw.symm)
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hh
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.SplitOriginAxesAndPureDescent : (by
  classical
  exact
    (∀ (k U V W B L D : Type) [Field k]
      [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] [AddCommGroup B] [Module k B]
      [AddCommGroup L] [Module k L] [AddCommGroup D] [Module k D]
      (a : U →ₗ[k] V) (b : B →ₗ[k] V) (q : V →ₗ[k] W)
      (c : L →ₗ[k] D) (r : U × B →ₗ[k] D),
      LinearMap.range a = LinearMap.ker q → Function.Surjective (q.comp b) →
      Function.Surjective c →
      Function.Surjective (fun x : U × B × L =>
        (a x.1 + b x.2.1, c x.2.2 + r (x.1,x.2.1)))) ∧
    (∀ (R I : Type) [CommRing R] [Fintype I] (u : I → R)
      (p : R →+* R) (F : R),
      (∀ x, p (p x) = p x) → (∀ i, p (u i) = u i) →
      p F = 0 → F ∈ Ideal.span (Set.range u) →
      ∃ v : I → R, (∀ i, p (v i) = 0) ∧
        ∀ x : I → R, F + ∑ i, u i * x i = ∑ i, u i * (x i + v i)) ∧
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C],
      let H := fun X Y : C => Quiver.Hom X Y
      let c := fun {X Y Z : C} (u : H X Y) (v : H Y Z) =>
        CategoryTheory.CategoryStruct.comp u v
      let zero := fun X : C => CategoryTheory.CategoryStruct.id X = 0
      let ex := fun {X Y Z : C} (u : H X Y) (v : H Y Z) =>
        ∀ T : C, ∀ x : H T Y, (c x v = 0 ↔ ∃ y : H T X, c y u = x)
      let eqv := fun X Y : C => Nonempty (CategoryTheory.Iso X Y)
      ∀ (a m h : ℕ) (sh : ℤ → CategoryTheory.Functor C C)
        (raw left right old axes : Bool → C)
        (special nearby : Bool → C → C)
        (neg : C) (j : ∀ s, H (left s) (old s)) (d : ∀ s, H (old s) (right s))
        (O P W : C) (i : H (axes false) O) (res : H O P) (δ : H P W)
        (F : Type) [CategoryTheory.Category.{0} F]
        (B U : C) (Y A : F) (base : CategoryTheory.Functor C F)
        (tight : Quiver.Hom (base.obj B) Y) (push : Quiver.Hom Y A)
        (pull : Quiver.Hom (base.obj ((sh (58*(m : ℤ)-2*h)).obj U)) A),
        (∀ n X, (zero ((sh n).obj X) ↔ zero X)) →
        (∀ s X, (zero X → zero (special s X) ∧ zero (nearby s X))) →
        (∀ s, eqv (left s) (nearby s (raw s)) ∧
          eqv (right s) (special s (raw s)) ∧ ex (j s) (d s)) →
        (∃ n, eqv neg ((sh n).obj (raw false))) →
        (zero (raw false) ∨ zero neg) →
        eqv (axes false) ((sh (-2*(a : ℤ))).obj (old false)) →
        eqv (axes true) (old true) →
        eqv W ((sh 1).obj (axes false)) → ex i res → ex res δ →
        (∀ X Y : C, Function.Bijective (fun f : H X Y => base.map f)) →
        CategoryTheory.IsIso tight → CategoryTheory.IsIso push → CategoryTheory.IsIso pull →
        zero (old false) ∧ zero (axes false) ∧
        (zero (raw true) → zero (old true) ∧ zero (axes true)) ∧
        CategoryTheory.IsIso res ∧
        (∃! e : CategoryTheory.Iso B ((sh (58*(m : ℤ)-2*h)).obj U),
          CategoryTheory.CategoryStruct.comp (base.map e.hom) pull =
            CategoryTheory.CategoryStruct.comp tight push)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k U V W B L D _ _ _ _ _ _ _ _ _ _ _ _ _ a b q c r hq hb hc
    rintro ⟨v, d⟩
    obtain ⟨y, hy⟩ := hb (q v)
    change q (b y) = q v at hy
    have hm : v - b y ∈ LinearMap.range a := by
      rw [hq, LinearMap.mem_ker, map_sub, hy, sub_self]
    obtain ⟨x, hx⟩ := hm
    obtain ⟨z, hz⟩ := hc (d - r (x, y))
    refine ⟨(x, y, z), ?_⟩
    change (a x + b y, c z + r (x, y)) = (v, d)
    rw [hx, hz, sub_add_cancel, sub_add_cancel]
  · intro R I _ _ u p F hpp hu hpF hF
    obtain ⟨w, hw⟩ := so_span u F hF
    have hs : (∑ i, u i * p (w i)) = 0 := by
      rw [hw, map_sum] at hpF
      simpa only [map_mul, hu] using hpF
    refine ⟨fun i => w i - p (w i), ?_, ?_⟩
    · intro i
      rw [map_sub, hpp, sub_self]
    · intro x
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hs, sub_zero, ← hw, add_comm]
  · intro C _ _ H c zero ex eqv a m h sh raw left right old axes special nearby neg j d
      O P W i res δ F _ B U Y A base tight push pull hsh hvan hpieces hneg hraw
      haxes htrue hW hi hr hbij ht hp hl
    have oldZero (s : Bool) (hz : zero (raw s)) : zero (old s) := by
      obtain ⟨hsp, hnear⟩ := hvan s (raw s) hz
      obtain ⟨⟨eL⟩, ⟨eR⟩, he⟩ := hpieces s
      exact so_extension (j s) (d s) he (so_transfer eL.symm hnear) (so_transfer eR.symm hsp)
    have hfalse : zero (raw false) := by
      rcases hraw with hz | hz
      · exact hz
      · obtain ⟨n, ⟨e⟩⟩ := hneg
        exact (hsh n (raw false)).mp (so_transfer e hz)
    have hold := oldZero false hfalse
    obtain ⟨eA⟩ := haxes
    have ha : zero (axes false) :=
      so_transfer eA.symm ((hsh (-2 * (a : ℤ)) (old false)).mpr hold)
    obtain ⟨eW⟩ := hW
    have hw : zero W := so_transfer eW.symm ((hsh 1 (axes false)).mpr ha)
    refine ⟨hold, ha, ?_, so_res_iso i res δ hi hr ha hw, ?_⟩
    · intro hz
      obtain ⟨e⟩ := htrue
      have ho := oldZero true hz
      exact ⟨ho, so_transfer e.symm ho⟩
    · letI : IsIso tight := ht
      letI : IsIso push := hp
      letI : IsIso pull := hl
      exact so_compare base tight push pull hbij
