import Mathlib

open CategoryTheory in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.OrderedSignDefectOnDiscriminant : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (m : ℕ), 2 ≤ m →
      let G := Equiv.Perm (Fin m)
      let ε := fun g : G => ((Equiv.Perm.sign g : ℤˣ) : ℤ)
      ∀ (C D : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
        [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D]
        (F : CategoryTheory.Functor C D) (R : CategoryTheory.Functor D D),
        let H := fun {A : Type} [CategoryTheory.Category.{0} A] (X Y : A) =>
          Quiver.Hom X Y
        let c := fun {A : Type} [CategoryTheory.Category.{0} A] {X Y Z : A}
          (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
        let e := fun {A : Type} [CategoryTheory.Category.{0} A] (X : A) =>
          CategoryTheory.CategoryStruct.id X
        (∀ X Y : C, ∀ f g : H X Y, F.map (f+g) = F.map f + F.map g) →
        (∀ X Y : D, ∀ f g : H X Y,
          ((Nat.factorial m) • f = (Nat.factorial m) • g → f = g)) →
        ∀ (X U : C) (Y V : D)
          (u : G → H X X) (v : G → H Y Y)
          (j : H U X) (p : H X U) (a : H V Y) (b : H Y V)
          (h : CategoryTheory.Iso (F.obj X) Y),
          c j p = e U → c a b = e V →
          (∀ g, c j (u g) = ε g • j) →
          (∑ g, ε g • u g) = (Nat.factorial m) • c p j →
          (∑ g, ε g • v g) = (Nat.factorial m) • c b a →
          (∀ g, c (F.map (u g)) h.hom = c h.hom (v g)) →
          let d := c (c (F.map j) h.hom) b
          let t := c (c a h.inv) (F.map p)
          c d t = e (F.obj U) ∧ c t d = e V ∧
          ∀ (I : Type) (O P : I → Type) (pos : ∀ i, O i → Fin m → P i)
            (act : ∀ i, G → O i → O i)
            (n : I → ℤ → C → ℕ) (l : I → ℤ → D → ℕ),
            let A := fun i q Z => Fin (n i q Z) → k
            let B := fun i q Z => Fin (l i q Z) → k
            ∀ (S : ∀ i q (Z W : C), H Z W →+ (A i q Z →ₗ[k] A i q W))
              (T : ∀ i q (Z W : D), H Z W → (B i q Z →ₗ[k] B i q W))
              (r : I → ℤ → ℕ)
              (L : ∀ i q, A i q X ≃ₗ[k] (O i → Fin (r i q) → k)),
              (∀ i q Z, S i q Z Z (e Z) = LinearMap.id) →
              (∀ i q (Z W M : C) (f : H Z W) (g : H W M),
                S i q Z M (c f g) = (S i q W M g).comp (S i q Z W f)) →
              (∀ Z W : D, ∀ f : H Z W, ((∀ i q, Function.Bijective (T i q Z W f)) →
                CategoryTheory.IsIso f)) →
              (∀ i x, ∃ s t : Fin m, s ≠ t ∧ pos i x s = pos i x t) →
              (∀ i x s t, (pos i x s = pos i x t → act i (Equiv.swap s t) x = x)) →
              (∀ i q g z x, L i q (S i q X X (u g) z) x = L i q z (act i g x)) →
              ∀ (N : D) (η : H N (R.obj (F.obj U))),
                (∀ i q, ∃ (α : A i q U →ₗ[k] B i q N)
                    (δ : B i q (R.obj (F.obj U)) →ₗ[k] A i (q+1) U),
                  LinearMap.range α = LinearMap.ker (T i q _ _ η) ∧
                  LinearMap.range (T i q _ _ η) = LinearMap.ker δ) →
                (∀ i q, n i q U = 0) ∧
                CategoryTheory.IsIso η ∧ CategoryTheory.IsIso (c η (R.map d))) := by
  classical
  intro k _ _ m _ G ε C D _ _ _ _ F R H c e hadd cancel
  intro X U Y V u v j p a b h jp ab ju su sv intertwine d t
  let _ : F.Additive := ⟨fun {_ _} f g => hadd _ _ f g⟩
  change j ≫ p = 𝟙 U at jp
  change a ≫ b = 𝟙 V at ab
  have fjp : F.map j ≫ F.map p = 𝟙 (F.obj U) := by
    rw [← F.map_comp, jp, F.map_id]
  have proj : (F.map p ≫ F.map j) ≫ h.hom = h.hom ≫ b ≫ a := by
    apply cancel
    rw [← F.map_comp, ← Preadditive.nsmul_comp, ← F.map_nsmul, ← su,
      ← Preadditive.comp_nsmul]
    change (∑ g, ε g • u g) = m.factorial • (p ≫ j) at su
    change (∑ g, ε g • v g) = m.factorial • (b ≫ a) at sv
    rw [← sv, F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [F.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    exact congrArg (fun f => ε g • f) (intertwine g)
  have dt : d ≫ t = 𝟙 (F.obj U) := by
    dsimp only [d, t, c]
    simp only [Category.assoc]
    rw [← Category.assoc b, ← Category.assoc h.hom, ← proj]
    simp only [Category.assoc, h.hom_inv_id_assoc]
    rw [← Category.assoc (F.map j) (F.map p), fjp, Category.id_comp]
  have td : t ≫ d = 𝟙 V := by
    dsimp only [d, t, c]
    simp only [Category.assoc]
    rw [← Category.assoc (F.map p), ← Category.assoc (F.map p ≫ F.map j), proj]
    simp only [Category.assoc, h.inv_hom_id_assoc, ab, Category.comp_id]
  refine ⟨dt, td, ?_⟩
  intro I O P pos act n l A B S T r L sid sc detect repeatPos fixed equiv N η exactness
  have van : ∀ i q (z : A i q U), z = 0 := by
    intro i q z
    have zeroJ : S i q U X j z = 0 := by
      apply (L i q).injective
      rw [map_zero]
      funext x w
      obtain ⟨s, y, ne, eq⟩ := repeatPos i x
      have sign : ε (Equiv.swap s y) = -1 := by
        simp [ε, Equiv.Perm.sign_swap ne]
      have anti := ju (Equiv.swap s y)
      rw [sign, neg_one_zsmul] at anti
      have lin := sc i q U X X j (u (Equiv.swap s y))
      rw [anti, map_neg] at lin
      have he := equiv i q (Equiv.swap s y) (S i q U X j z) x
      rw [fixed i x s y eq, ← LinearMap.comp_apply, ← lin, LinearMap.neg_apply,
        map_neg, Pi.neg_apply] at he
      have hw := congrFun he w
      rw [Pi.neg_apply] at hw
      change L i q (S i q U X j z) x w = 0
      apply (mul_eq_zero.mp _).resolve_left (two_ne_zero : (2 : k) ≠ 0)
      rw [two_mul]
      exact neg_eq_iff_add_eq_zero.mp hw
    have left := sc i q U X U j p
    change S i q U U (j ≫ p) = _ at left
    rw [jp, sid] at left
    calc
      z = ((S i q X U p).comp (S i q U X j)) z := by rw [← left]; rfl
      _ = 0 := by rw [LinearMap.comp_apply, zeroJ, map_zero]
  have dims : ∀ i q, n i q U = 0 := by
    intro i q
    by_contra hn
    exact one_ne_zero (congrFun (van i q (fun _ => (1 : k))) ⟨0, Nat.pos_of_ne_zero hn⟩)
  have iso : IsIso η := by
    apply detect
    intro i q
    obtain ⟨α, δ, hα, hδ⟩ := exactness i q
    constructor
    · apply (injective_iff_map_eq_zero _).2
      intro z hz
      have mem : z ∈ LinearMap.range α := hα.symm ▸ (LinearMap.mem_ker.mpr hz)
      obtain ⟨w, rfl⟩ := mem
      rw [van i q w, map_zero]
    · intro z
      have mem : z ∈ LinearMap.range (T i q _ _ η) := by
        rw [hδ, LinearMap.mem_ker]
        exact van i (q+1) _
      exact mem
  let _ : IsIso d := ⟨t, dt, td⟩
  let _ : IsIso η := iso
  refine ⟨dims, iso, ?_⟩
  change IsIso (η ≫ R.map d)
  infer_instance
