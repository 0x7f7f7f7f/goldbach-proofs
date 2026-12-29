import Mathlib

open CategoryTheory in
set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.QuadricNodeAndBlowupTraceComparison : (by
  classical
  exact
    (∀ (R : Type) [CommRing R] (β z γ χ t d u f G H : R)
      (x y : Fin 10 → R),
      let Q := ∑ i, x i * y i
      let K := Q + γ * G + β * γ^2 * d
      (G - H = (z*γ - β*γ)*d →
        f + t*(β-z) + z*(Q + γ*G) =
          f + β*(Q + γ*H) + (t-K)*(β-z)) ∧
      (z*u = 1 → χ = z*γ →
        γ = u*χ ∧ f + z*(Q + γ*G) =
          f + χ*G + ∑ i, (z*x i) * y i)) ∧
    ∀ (E : Type) [Field E] [CharZero E]
      (C D : Type) [CategoryTheory.Category.{0} C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive C]
      [CategoryTheory.Preadditive D] (F : CategoryTheory.Functor C D)
      [CategoryTheory.Functor.Additive F],
      let H := fun a b : C => Quiver.Hom a b
      let h := fun a b : D => Quiver.Hom a b
      let c : {a b e : C} → H a b → H b e → H a e :=
        fun {a b e} x y => CategoryTheory.CategoryStruct.comp x y
      let m : {a b e : D} → h a b → h b e → h a e :=
        fun {a b e} x y => CategoryTheory.CategoryStruct.comp x y
      let pair := fun {A B X : C} (i : H A X) (j : H B X) =>
        ∀ W : C, Function.Bijective (fun z : H W A × H W B =>
          c z.1 i + c z.2 j)
      let V := fun n : ℕ => Fin n → E
      ∀ (T : Type) (r : T → C → ℕ)
        (st : ∀ t a b, H a b → (V (r t a) →ₗ[E] V (r t b))),
        (∀ A B X : C, ∀ (i : H A X) (j : H B X),
          ((∀ t, Function.Bijective (fun z : V (r t A) × V (r t B) =>
            st t A X i z.1 + st t B X j z.2)) → pair i j)) →
        ∀ (A B X : C) (i : H A X) (j : H B X),
          (∀ t, ∃ (φ : V (r t X) ≃ₗ[E] (V (r t A) × V (r t B)))
            (b : V (r t B) →ₗ[E] V (r t A)) (ε : E),
            (ε = 1 ∨ ε = -1) ∧
            (∀ y, φ (st t A X i y) = (y,0)) ∧
            (∀ z, φ (st t B X j z) = (b z, ε • z))) →
          pair i j ∧
          (CategoryTheory.CategoryStruct.id (F.obj A) = 0 →
            CategoryTheory.IsIso (F.map j)) ∧
          ∀ (Y : C) (g : H Y X) (ρ : H X B) (k : H Y B),
            c i ρ = 0 → c j ρ = CategoryTheory.CategoryStruct.id B →
            c g ρ = k → CategoryTheory.IsIso (F.map k) →
            ∀ (S : CategoryTheory.Functor D D) [CategoryTheory.Functor.Additive S]
              (P : D) (u : h (F.obj X) P) (v : h P (S.obj (F.obj Y))),
              m (F.map g) u = 0 → m u v = 0 → m v (S.map (F.map g)) = 0 →
              (∀ W : D, ∀ x : h W (F.obj X), (m x u = 0 →
                ∃ a : h W (F.obj Y), m a (F.map g) = x)) →
              (∀ W : D, ∀ x : h W P, (m x v = 0 →
                ∃ a : h W (F.obj X), m a u = x)) →
              CategoryTheory.IsIso (m (F.map i) u)) := by
  classical
  constructor
  · intro R _ β z γ χ t d u f G H x y Q K
    constructor
    · intro h
      dsimp only [K]
      linear_combination β*γ*h
    · rintro h rfl
      constructor
      · linear_combination -γ*h
      · dsimp only [Q]
        simp only [mul_add,Finset.mul_sum,mul_assoc]
        ring
  intro E _ _ C D _ _ _ _ F _ H h c m pair V T r st hp A B X i j he
  have pp : pair i j := by
    apply hp
    intro t
    obtain ⟨φ,b,ε,hε,hi,hj⟩ := he t
    have eq (w : V (r t A) × V (r t B)) :
        φ (st t A X i w.1 + st t B X j w.2) = (w.1 + b w.2,ε • w.2) := by
      rw [map_add,hi,hj,Prod.mk_add_mk,zero_add]
    have hn : ε ≠ 0 := by rcases hε with rfl|rfl <;> simp
    constructor
    · intro p q hu
      have hz := (eq p).symm.trans ((congrArg φ hu).trans (eq q))
      have h2 : p.2 = q.2 := smul_right_injective _ hn (congrArg Prod.snd hz)
      have h1 : p.1 + b p.2 = q.1 + b q.2 := congrArg Prod.fst hz
      rw [h2] at h1
      exact Prod.ext (add_right_cancel h1) h2
    · intro y
      refine ⟨((φ y).1 - b (ε⁻¹ • (φ y).2),ε⁻¹ • (φ y).2),φ.injective ?_⟩
      rw [eq]
      simp [smul_inv_smul₀ hn]
  obtain ⟨⟨p,q⟩,de⟩ := (pp X).2 (𝟙 X)
  change p ≫ i + q ≫ j = 𝟙 X at de
  have ei : (i ≫ p,i ≫ q) = ((𝟙 A),(0 : A ⟶ B)) := by
    apply (pp A).1
    change (i ≫ p) ≫ i + (i ≫ q) ≫ j = (𝟙 A) ≫ i + (0 : A ⟶ B) ≫ j
    simp only [Category.assoc,← Preadditive.comp_add,de,Category.comp_id,Category.id_comp,
      Limits.zero_comp,add_zero]
  have ej : (j ≫ p,j ≫ q) = ((0 : B ⟶ A),(𝟙 B)) := by
    apply (pp B).1
    change (j ≫ p) ≫ i + (j ≫ q) ≫ j = (0 : B ⟶ A) ≫ i + (𝟙 B) ≫ j
    simp only [Category.assoc,← Preadditive.comp_add,de,Category.comp_id,Category.id_comp,
      Limits.zero_comp,zero_add]
  have ip : F.map i ≫ F.map p = 𝟙 _ := by rw [← F.map_comp,show i ≫ p = 𝟙 _ from congrArg Prod.fst ei,F.map_id]
  have jq : F.map j ≫ F.map q = 𝟙 _ := by rw [← F.map_comp,show j ≫ q = 𝟙 _ from congrArg Prod.snd ej,F.map_id]
  have jp : F.map j ≫ F.map p = 0 := by rw [← F.map_comp,show j ≫ p = 0 from congrArg Prod.fst ej,F.map_zero]
  have ed := congrArg F.map de
  rw [F.map_add,F.map_comp,F.map_comp,F.map_id] at ed
  refine ⟨pp,?_,?_⟩
  · intro hz
    have hi : F.map i = 0 := by rw [← Category.id_comp (F.map i),hz,Limits.zero_comp]
    rw [hi,Limits.comp_zero,zero_add] at ed
    exact ⟨F.map q,jq,ed⟩
  intro Y g ρ k hi hj hk hk' S _ P u v hg hu hv hx hy
  change i ≫ ρ = 0 at hi
  change j ≫ ρ = 𝟙 B at hj
  change g ≫ ρ = k at hk
  change F.map g ≫ u = 0 at hg
  change v ≫ S.map (F.map g) = 0 at hv
  haveI : IsIso (F.map k) := hk'
  have gr : F.map g ≫ F.map ρ = F.map k := by rw [← F.map_comp,hk]
  let ret := F.map ρ ≫ inv (F.map k)
  have ge : F.map g ≫ ret = 𝟙 _ := by
    dsimp only [ret]
    rw [← Category.assoc,gr,IsIso.hom_inv_id]
  have vz : v = 0 := by
    calc
      v = v ≫ S.map (F.map g ≫ ret) := by rw [ge,S.map_id,Category.comp_id]
      _ = 0 := by rw [S.map_comp,← Category.assoc,hv,Limits.zero_comp]
  obtain ⟨a,ha⟩ := hy P (𝟙 P) (by change 𝟙 P ≫ v = 0; rw [vz,Limits.comp_zero])
  change a ≫ u = 𝟙 P at ha
  have qr : q = ρ := by
    calc
      _ = (p ≫ i + q ≫ j) ≫ ρ := by
        rw [Preadditive.add_comp,Category.assoc,Category.assoc,hi,hj,Limits.comp_zero,
          Category.comp_id,zero_add]
      _ = ρ := by rw [de,Category.id_comp]
  rw [qr] at ed
  have ir : F.map i ≫ ret = 0 := by
    dsimp only [ret]
    rw [← Category.assoc,← F.map_comp,hi,F.map_zero,Limits.zero_comp]
  change IsIso (F.map i ≫ u)
  apply isIso_of_yoneda_map_bijective
  intro W
  constructor
  · intro d e hde
    obtain ⟨b,hb⟩ := hx W ((d-e) ≫ F.map i) (by
      change ((d-e) ≫ F.map i) ≫ u = 0
      rwa [Category.assoc,Preadditive.sub_comp,sub_eq_zero])
    change b ≫ F.map g = (d-e) ≫ F.map i at hb
    have bz : b = 0 := by
      calc
        b = (b ≫ F.map g) ≫ ret := by rw [Category.assoc,ge,Category.comp_id]
        _ = 0 := by rw [hb,Category.assoc,ir,Limits.comp_zero]
    have h0 := congrArg (fun w => w ≫ F.map p) hb
    rw [bz] at h0
    apply sub_eq_zero.mp
    simpa only [Limits.zero_comp,Category.assoc,ip,Category.comp_id] using h0.symm
  · intro w
    let y := w ≫ a
    let z := y - (y ≫ ret) ≫ F.map g
    have zr : z ≫ F.map ρ = 0 := by
      dsimp only [z,ret]
      rw [Preadditive.sub_comp,Category.assoc _ (F.map g),gr,Category.assoc y,Category.assoc _ (inv (F.map k)),
          IsIso.inv_hom_id,Category.comp_id,sub_self]
    have ze : (z ≫ F.map p) ≫ F.map i = z := by
      have h := congrArg (fun q' => z ≫ q') ed
      simpa only [Preadditive.comp_add,← Category.assoc,zr,Limits.zero_comp,add_zero,Category.comp_id] using h
    refine ⟨z ≫ F.map p,?_⟩
    change (z ≫ F.map p) ≫ F.map i ≫ u = w
    rw [← Category.assoc,ze]
    dsimp only [z,y]
    rw [Preadditive.sub_comp,Category.assoc,Category.assoc _ (F.map g),ha,hg,
      Limits.comp_zero,sub_zero,Category.comp_id]
