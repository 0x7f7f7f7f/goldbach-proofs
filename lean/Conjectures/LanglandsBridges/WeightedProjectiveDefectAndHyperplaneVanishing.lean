import Mathlib

theorem Conjectures.LanglandsBridges.WeightedProjectiveDefectAndHyperplaneVanishing : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      (I : Type) (n : I → C → ℕ),
      let V := fun i X => Fin (n i X) → k
      let H := fun X Y : C => Quiver.Hom X Y
      let c : {X Y Z : C} → H X Y → H Y Z → H X Z :=
        fun {X Y Z} f g => CategoryTheory.CategoryStruct.comp f g
      let e := fun X : C => CategoryTheory.CategoryStruct.id X
      ∀ (T : ∀ i X Y, H X Y →+ (V i X →ₗ[k] V i Y)),
        (∀ i X, T i X X (e X) = LinearMap.id) →
        (∀ i X Y Z (f : H X Y) (g : H Y Z),
          T i X Z (c f g) = (T i Y Z g).comp (T i X Y f)) →
        (∀ X Y (f : H X Y), ((∀ i, Function.Bijective (T i X Y f)) →
          CategoryTheory.IsIso f)) →
        ∀ (A W M B P Q : C)
          (x : H W A) (y : H W M) (j : H B A) (r : H M P) (γ : H P Q),
          (∀ X, Function.Bijective (fun f : H X W => c f x)) →
          (∀ X, Function.Bijective (fun f : H X W => c f y)) →
          c r γ = 0 →
          (∀ i, ∃ (s : V i P →ₗ[k] V i M) (L : Module.End k (V i P))
            (h : (V i B × V i B) ≃ₗ[k] V i A)
            (u : Module.End k (V i W)),
            let R := T i M P r
            IsNilpotent L ∧
            LinearMap.range R = LinearMap.ker L ∧
            LinearMap.range L = LinearMap.ker s ∧
            LinearMap.range s = LinearMap.ker R ∧
            (∀ a, T i B A j a = h (a,0)) ∧
            (∀ w a b, (T i W A x w = h (a,b) →
              T i W A x (u w) = h (0,a))) ∧
            ∀ w, T i W M y (u w) = s (R (T i W M y w))) →
          (∃! a : H B W, c a x = j) ∧
          γ = 0 ∧
          ∀ a : H B W, (c a x = j →
            let f := c (c a y) r
            CategoryTheory.IsIso f ∧
            ∀ (D : Type) [CategoryTheory.Category.{0} D]
              (F : CategoryTheory.Functor C D),
              CategoryTheory.IsIso (F.map f) ∧
              ∀ (Z : D), (Nonempty (CategoryTheory.Iso (F.obj P) Z) ↔
                Nonempty (CategoryTheory.Iso (F.obj B) Z)))) := by
  classical
  intro k _ _ C _ _ I n V H c e T tid tc detect A W M B P Q x y j r γ hx hy hr data
  have transport (Z : C) (z : H W Z)
      (hz : ∀ X, Function.Bijective (fun f : H X W => c f z)) (i : I) :
      Function.Bijective (T i W Z z) := by
    obtain ⟨v, hv⟩ := (hz Z).2 (e Z)
    change c v z = e Z at hv
    have hv' : c z v = e W := by
      apply (hz W).1
      change c (c z v) z = c (e W) z
      unfold c e at *
      rw [CategoryTheory.Category.assoc, hv, CategoryTheory.Category.comp_id,
        CategoryTheory.Category.id_comp]
    have left := tc i W Z W z v
    have right := tc i Z W Z v z
    rw [hv', tid] at left
    rw [hv, tid] at right
    exact ⟨Function.LeftInverse.injective (g := T i Z W v)
      (fun w => DFunLike.congr_fun left.symm w),
      Function.RightInverse.surjective (g := T i Z W v)
      (fun w => DFunLike.congr_fun right.symm w)⟩
  have iso (a : H B W) (ha : c a x = j) :
      CategoryTheory.IsIso (c (c a y) r) := by
    apply detect
    intro i
    obtain ⟨s, L, h, u, nil, hR, hL, hs, hj, hu, hyu⟩ := data i
    let X := T i W A x
    let Y := T i W M y
    let R := T i M P r
    let t := T i B W a
    let G := R.comp Y
    have bx := transport A x hx i
    have byy := transport M y hy i
    have first (b : V i B) : X (t b) = h (b, 0) := by
      rw [← hj, ← ha, tc]
      rfl
    have second (b : V i B) : X (u (t b)) = h (0, b) := hu _ _ _ (first b)
    have decomp (w : V i W) : ∃ b d, w = t b + u (t d) := by
      obtain ⟨⟨b,d⟩, hd⟩ := h.surjective (X w)
      refine ⟨b, d, bx.1 ?_⟩
      change X w = X _
      rw [map_add, first, second, ← map_add, ← hd]
      simp
    have shift (w : V i W) : Y (u w) = s (G w) := hyu w
    have zero (w : V i W) : G (u w) = 0 := by
      change R (Y (u w)) = 0
      rw [shift]
      apply LinearMap.mem_ker.mp
      change s (G w) ∈ LinearMap.ker (T i M P r)
      rw [← hs]
      exact ⟨_, rfl⟩
    have inj (b : V i B) (hb : s (G (t b)) = 0) : b = 0 := by
      rw [← shift] at hb
      have eq : u (t b) = 0 := byy.1 (hb.trans (map_zero Y).symm)
      have hh := second b
      rw [eq, map_zero] at hh
      exact congrArg Prod.snd (h.injective (hh.symm.trans (map_zero h).symm))
    have disjoint' (p : V i P) (hp : L p = 0) (sp : s p = 0) : p = 0 := by
      have mem := LinearMap.mem_ker.mpr hp
      rw [← hR] at mem
      obtain ⟨m, hm⟩ := mem
      obtain ⟨w, rfl⟩ := byy.2 m
      change G w = p at hm
      obtain ⟨b, d, rfl⟩ := decomp w
      rw [map_add, zero, add_zero] at hm
      rw [← hm] at sp ⊢
      rw [inj b sp, map_zero, map_zero]
    have vanish (p : V i P) : L p = 0 := by
      obtain ⟨m, hm⟩ := nil
      have descend (l : ℕ) (hl : (L ^ l) p = 0) : L p = 0 := by
        induction l with
        | zero =>
          change p = 0 at hl
          rw [hl, map_zero]
        | succ l ih =>
          cases l with
          | zero => simpa using hl
          | succ l =>
            apply ih
            apply disjoint'
            · rw [pow_succ'] at hl
              exact hl
            · apply LinearMap.mem_ker.mp
              rw [← hL, pow_succ']
              exact ⟨(L ^ l) p, rfl⟩
      apply descend m
      rw [hm]
      rfl
    rw [tc, tc]
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro b hb
      exact inj b ((congrArg s hb).trans (map_zero s))
    · intro p
      have mem := LinearMap.mem_ker.mpr (vanish p)
      rw [← hR] at mem
      obtain ⟨m, hm⟩ := mem
      obtain ⟨w, rfl⟩ := byy.2 m
      change G w = p at hm
      obtain ⟨b, d, rfl⟩ := decomp w
      rw [map_add, zero, add_zero] at hm
      exact ⟨b, hm⟩
  obtain ⟨a, ha⟩ := (hx B).2 j
  refine ⟨⟨a, ha, fun b hb => (hx B).1 (hb.trans ha.symm)⟩, ?_, ?_⟩
  · obtain ⟨v, _, hv⟩ := (iso a ha).out
    have hzero : c (c (c a y) r) γ = 0 := by
      unfold c at hr ⊢
      rw [CategoryTheory.Category.assoc, hr, CategoryTheory.Limits.comp_zero]
    have eq := congrArg (fun g : H B Q => c v g) hzero
    change c v (c (c (c a y) r) γ) = c v (0 : H B Q) at eq
    unfold c at eq hv
    rw [← CategoryTheory.Category.assoc, hv, CategoryTheory.Category.id_comp,
      CategoryTheory.Limits.comp_zero] at eq
    exact eq
  · intro b hb f
    have : CategoryTheory.IsIso f := iso b hb
    refine ⟨this, ?_⟩
    intro D _ F
    have : CategoryTheory.IsIso (F.map f) := inferInstance
    refine ⟨this, ?_⟩
    intro Z
    let E := CategoryTheory.asIso (F.map f)
    exact ⟨fun ⟨g⟩ => ⟨E.trans g⟩, fun ⟨g⟩ => ⟨E.symm.trans g⟩⟩
