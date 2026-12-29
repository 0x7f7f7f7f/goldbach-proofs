import Mathlib

namespace EmptyTraceOrbitAux

open CategoryTheory

theorem homotopy_avg {E : Type} [Field E] [CharZero E] {G : Type} [Group G] [Fintype G] (n : ℕ)
    (c : (Fin (n+2) → G) → E)
    (hd : ∀ y : Fin (n+1+2) → G, ∑ a : Fin (n+1+2), (-1 : E)^a.val * c (y ∘ a.succAbove) = 0)
    (x : Fin (n+2) → G) :
    ∑ a : Fin (n+2), (-1 : E)^a.val *
      ((Fintype.card G : E)⁻¹ * ∑ g : G, c (Fin.cons g (x ∘ a.succAbove))) = c x := by
  have key : ∀ g : G, ∑ a : Fin (n+1+1), (-1 : E)^a.val * c (Fin.cons g (x ∘ a.succAbove)) =
      c x := by
    intro g
    have h0 := hd (Fin.cons g x)
    rw [Fin.sum_univ_succ] at h0
    have e1 : (Fin.cons g x : Fin (n+1+1+1) → G) ∘ (0 : Fin (n+1+1+1)).succAbove = x := by
      funext b
      simp
    have e2 : ∀ a : Fin (n+1+1), (Fin.cons g x : Fin (n+1+1+1) → G) ∘ (a.succ).succAbove =
        Fin.cons g (x ∘ a.succAbove) := by
      intro a
      funext b
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · simp [Fin.succ_succAbove_zero]
      · simp [Fin.succ_succAbove_succ]
    rw [e1] at h0
    simp only [e2, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one,
      neg_mul, Finset.sum_neg_distrib] at h0
    linear_combination -h0
  have hcard : (Fintype.card G : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have step1 : ∀ a : Fin (n+2), (-1 : E)^a.val *
      ((Fintype.card G : E)⁻¹ * ∑ g : G, c (Fin.cons g (x ∘ a.succAbove))) =
      ∑ g : G, (Fintype.card G : E)⁻¹ * ((-1 : E)^a.val * c (Fin.cons g (x ∘ a.succAbove))) := by
    intro a
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun g _ => by ring)
  rw [Finset.sum_congr rfl (fun a _ => step1 a), Finset.sum_comm]
  have step2 : ∀ g : G, ∑ a : Fin (n+2),
      (Fintype.card G : E)⁻¹ * ((-1 : E)^a.val * c (Fin.cons g (x ∘ a.succAbove))) =
      (Fintype.card G : E)⁻¹ * c x := by
    intro g
    rw [← Finset.mul_sum, key g]
  rw [Finset.sum_congr rfl (fun g _ => step2 g), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

theorem label_descent {C : Type} [Category.{0} C] {I : Type} (X Y U V : I → C)
    (a : ∀ i, X i ⟶ U i) (p : ∀ i, U i ⟶ X i) (b : ∀ i, Y i ⟶ V i) (q : ∀ i, V i ⟶ Y i)
    (step : ∀ i j, Set ((U i ⟶ U j) × (V i ⟶ V j))) (e : ∀ i, U i ≅ V i)
    (hap : ∀ i, a i ≫ p i = 𝟙 (X i) ∧ b i ≫ q i = 𝟙 (Y i))
    (hstep : ∀ i, (p i ≫ a i, q i ≫ b i) ∈ step i i)
    (hcomm : ∀ i j f g, (f, g) ∈ step i j → f ≫ (e j).hom = (e i).hom ≫ g) :
    ∃! t : ∀ i, X i ≅ Y i,
      (∀ i, (t i).hom ≫ b i = a i ≫ (e i).hom ∧ p i ≫ (t i).hom = (e i).hom ≫ q i) ∧
      (∀ i j (f : U i ⟶ U j) (g : V i ⟶ V j),
        (∀ M : ∀ u v, Set ((U u ⟶ U v) × (V u ⟶ V v)),
          ((∀ u, (𝟙 (U u), 𝟙 (V u)) ∈ M u u) →
           (∀ u v, step u v ⊆ M u v) →
           (∀ u v w h k l m, ((h,k) ∈ M u v → (l,m) ∈ M v w → (h ≫ l, k ≫ m) ∈ M u w)) →
           (f,g) ∈ M i j)) →
        (a i ≫ f ≫ p j) ≫ (t j).hom = (t i).hom ≫ (b i ≫ g ≫ q j)) := by
  have hidem : ∀ i, p i ≫ a i ≫ (e i).hom = (e i).hom ≫ q i ≫ b i := by
    intro i
    have h := hcomm i i (p i ≫ a i) (q i ≫ b i) (hstep i)
    simpa only [Category.assoc] using h
  have hae : ∀ i {Z : C} (h : V i ⟶ Z),
      a i ≫ (e i).hom ≫ q i ≫ b i ≫ h = a i ≫ (e i).hom ≫ h := by
    intro i Z h
    calc a i ≫ (e i).hom ≫ q i ≫ b i ≫ h = a i ≫ ((e i).hom ≫ q i ≫ b i) ≫ h := by
          simp only [Category.assoc]
      _ = a i ≫ (p i ≫ a i ≫ (e i).hom) ≫ h := by rw [hidem i]
      _ = (a i ≫ p i) ≫ a i ≫ (e i).hom ≫ h := by simp only [Category.assoc]
      _ = a i ≫ (e i).hom ≫ h := by rw [(hap i).1, Category.id_comp]
  have hpaeq : ∀ j, p j ≫ a j ≫ (e j).hom ≫ q j = (e j).hom ≫ q j := by
    intro j
    calc p j ≫ a j ≫ (e j).hom ≫ q j = (p j ≫ a j ≫ (e j).hom) ≫ q j := by
          simp only [Category.assoc]
      _ = ((e j).hom ≫ q j ≫ b j) ≫ q j := by rw [hidem j]
      _ = (e j).hom ≫ q j ≫ (b j ≫ q j) := by simp only [Category.assoc]
      _ = (e j).hom ≫ q j := by rw [(hap j).2, Category.comp_id]
  let t : ∀ i, X i ≅ Y i := fun i =>
    { hom := a i ≫ (e i).hom ≫ q i
      inv := b i ≫ (e i).inv ≫ p i
      hom_inv_id := by
        calc (a i ≫ (e i).hom ≫ q i) ≫ (b i ≫ (e i).inv ≫ p i)
            = a i ≫ ((e i).hom ≫ q i ≫ b i) ≫ (e i).inv ≫ p i := by simp only [Category.assoc]
          _ = a i ≫ (p i ≫ a i ≫ (e i).hom) ≫ (e i).inv ≫ p i := by rw [hidem i]
          _ = (a i ≫ p i) ≫ a i ≫ p i := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = 𝟙 (X i) := by rw [(hap i).1, Category.id_comp]
      inv_hom_id := by
        calc (b i ≫ (e i).inv ≫ p i) ≫ (a i ≫ (e i).hom ≫ q i)
            = b i ≫ (e i).inv ≫ (p i ≫ a i ≫ (e i).hom) ≫ q i := by simp only [Category.assoc]
          _ = b i ≫ (e i).inv ≫ ((e i).hom ≫ q i ≫ b i) ≫ q i := by rw [hidem i]
          _ = (b i ≫ q i) ≫ b i ≫ q i := by simp only [Category.assoc, Iso.inv_hom_id_assoc]
          _ = 𝟙 (Y i) := by rw [(hap i).2, Category.id_comp] }
  refine ⟨t, ⟨fun i => ⟨?_, ?_⟩, fun i j f g hp => ?_⟩, fun t' ht' => ?_⟩
  · show (a i ≫ (e i).hom ≫ q i) ≫ b i = a i ≫ (e i).hom
    have h := hae i (𝟙 _)
    simp only [Category.comp_id] at h
    rw [Category.assoc, Category.assoc, h]
  · show p i ≫ (a i ≫ (e i).hom ≫ q i) = (e i).hom ≫ q i
    exact hpaeq i
  · have hfg : f ≫ (e j).hom = (e i).hom ≫ g := by
      refine hp (fun u v => {fg | fg.1 ≫ (e v).hom = (e u).hom ≫ fg.2})
        (fun u => by simp) (fun u v => by intro fg hfg; exact hcomm u v fg.1 fg.2 hfg)
        (fun u v w h k l m hhk hlm => ?_)
      simp only [Set.mem_setOf_eq] at hhk hlm ⊢
      calc (h ≫ l) ≫ (e w).hom = h ≫ (l ≫ (e w).hom) := Category.assoc _ _ _
        _ = h ≫ ((e v).hom ≫ m) := by rw [hlm]
        _ = (h ≫ (e v).hom) ≫ m := (Category.assoc _ _ _).symm
        _ = ((e u).hom ≫ k) ≫ m := by rw [hhk]
        _ = (e u).hom ≫ (k ≫ m) := Category.assoc _ _ _
    have hfg' : f ≫ (e j).hom ≫ q j = (e i).hom ≫ g ≫ q j := by
      rw [← Category.assoc, hfg, Category.assoc]
    show (a i ≫ f ≫ p j) ≫ (a j ≫ (e j).hom ≫ q j) =
      (a i ≫ (e i).hom ≫ q i) ≫ (b i ≫ g ≫ q j)
    simp only [Category.assoc]
    rw [hpaeq j, hfg', hae i]
  · funext i
    apply CategoryTheory.Iso.ext
    have h1 := (ht'.1 i).1
    show (t' i).hom = a i ≫ (e i).hom ≫ q i
    calc (t' i).hom = (t' i).hom ≫ (b i ≫ q i) := by rw [(hap i).2, Category.comp_id]
      _ = ((t' i).hom ≫ b i) ≫ q i := by rw [Category.assoc]
      _ = a i ≫ (e i).hom ≫ q i := by rw [h1, Category.assoc]

end EmptyTraceOrbitAux

theorem Conjectures.LanglandsBridges.EmptyTraceAndLocalLabelOrbitComparison : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E],
    (∀ (I : Type) (G : I → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)],
      let fixed := fun i n (c : (Fin (n+1) → G i) → E) =>
        ∀ (g : G i) (x : Fin (n+1) → G i), c (fun a => g * x a) = c x
      let d := fun i n (c : (Fin (n+1) → G i) → E) (x : Fin (n+2) → G i) =>
        ∑ a : Fin (n+2), (-1 : E)^a.val * c (x ∘ a.succAbove)
      (∀ c : ∀ i, (Fin 1 → G i) → E,
        ({i | c i ≠ 0} : Set I).Finite →
        (∀ i, fixed i 0 (c i) ∧ d i 0 (c i) = 0) →
        ∃! f : I →₀ E, ∀ i x, c i x = f i) ∧
      (∀ f : I →₀ E,
        ({i | (fun _ : Fin 1 → G i => f i) ≠ 0} : Set I).Finite ∧
        ∀ i, fixed i 0 (fun _ => f i) ∧ d i 0 (fun _ => f i) = 0) ∧
      (∀ (n : ℕ) (c : ∀ i, (Fin (n+2) → G i) → E),
        ({i | c i ≠ 0} : Set I).Finite →
        (∀ i, fixed i (n+1) (c i) ∧ d i (n+1) (c i) = 0) →
        ∃ h : ∀ i, (Fin (n+1) → G i) → E,
          ({i | h i ≠ 0} : Set I).Finite ∧
          ∀ i, fixed i n (h i) ∧ d i n (h i) = c i ∧
            ∀ x, h i x = (Fintype.card (G i) : E)⁻¹ *
              ∑ g : G i, c i (Fin.cons g x))) ∧
    (∀ (J G V : Type) [Group J] [Group G] [Fintype G]
      [AddCommGroup V] [Module E V] [FiniteDimensional E V]
      (θ : G →* MulAut J) (r : J →* Module.End E V),
      let W := G → V
      let put := fun (x : V) (i : G) => if i = 1 then x else 0
      ∃ (A : J →* Module.End E W) (B : G →* Module.End E W),
        (∀ g x i, A g x i = r (θ (i⁻¹) g) (x i)) ∧
        (∀ s x i, B s x i = x (s⁻¹ * i)) ∧
        (∀ g s x, B s (A g x) = A (θ s g) (B s x)) ∧
        (∀ g x, A g (put x) = put (r g x)) ∧
        (∀ g x, A g x 1 = r g (x 1)) ∧
        (∀ x, put x 1 = x) ∧
        ∀ (s : G) (n : ℕ) (F : V ≃ₗ[E] V),
          ((∀ g x, F (r g x) = r (θ (s^n) g) (F x)) →
           ∃ z : W →ₗ[E] V,
             (∀ x, z x = F (x (s^n))) ∧
             (∀ g x, z (A g x) = r g (z x)) ∧
             (∀ x, z ((B s ^ n) (put x)) = F x))) ∧
    (∀ (C : Type) [CategoryTheory.Category.{0} C] (I : Type)
      (X Y U V : I → C)
      (a : ∀ i, Quiver.Hom (X i) (U i)) (p : ∀ i, Quiver.Hom (U i) (X i))
      (b : ∀ i, Quiver.Hom (Y i) (V i)) (q : ∀ i, Quiver.Hom (V i) (Y i))
      (step : ∀ i j, Set (Quiver.Hom (U i) (U j) × Quiver.Hom (V i) (V j)))
      (e : ∀ i, CategoryTheory.Iso (U i) (V i)),
      let c := fun {x y z : C} (f : Quiver.Hom x y) (g : Quiver.Hom y z) =>
        CategoryTheory.CategoryStruct.comp f g
      let path := fun i j (f : Quiver.Hom (U i) (U j)) (g : Quiver.Hom (V i) (V j)) =>
        ∀ M : ∀ u v, Set (Quiver.Hom (U u) (U v) × Quiver.Hom (V u) (V v)),
          ((∀ u, (CategoryTheory.CategoryStruct.id (U u),
             CategoryTheory.CategoryStruct.id (V u)) ∈ M u u) →
           (∀ u v, step u v ⊆ M u v) →
           (∀ u v w h k l m,
             ((h,k) ∈ M u v → (l,m) ∈ M v w → (c h l,c k m) ∈ M u w)) →
           (f,g) ∈ M i j)
      ((∀ i, c (a i) (p i) = CategoryTheory.CategoryStruct.id (X i) ∧
        c (b i) (q i) = CategoryTheory.CategoryStruct.id (Y i)) →
       (∀ i, (c (p i) (a i),c (q i) (b i)) ∈ step i i) →
       (∀ i j f g, ((f,g) ∈ step i j → c f (e j).hom = c (e i).hom g)) →
       ∃! t : ∀ i, CategoryTheory.Iso (X i) (Y i),
         (∀ i, c (t i).hom (b i) = c (a i) (e i).hom ∧
           c (p i) (t i).hom = c (e i).hom (q i)) ∧
         (∀ i j f g, (path i j f g →
           c (c (a i) (c f (p j))) (t j).hom =
           c (t i).hom (c (b i) (c g (q j)))))))) := by
  intro E _ _
  classical
  refine ⟨fun I G _ _ => ?_, fun J G V _ _ _ _ _ _ θ r => ?_,
    fun C _ I X Y U V a p b q step e => ?_⟩
  · dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro c hfin hc
      have hconst : ∀ i x, c i x = c i (fun _ => 1) := by
        intro i x
        have h := (hc i).1 (x 0) (fun _ => 1)
        simp only [mul_one] at h
        have hx : (fun _ : Fin (0+1) => x 0) = x := by
          funext a'
          rw [Fin.fin_one_eq_zero a']
        rw [← hx]
        exact h
      have hsupp : (Function.support (fun i => c i (fun _ => 1))).Finite := by
        apply hfin.subset
        intro i hi h0
        apply hi
        show c i (fun _ => 1) = 0
        rw [h0]
        rfl
      refine ⟨Finsupp.ofSupportFinite (fun i => c i (fun _ => 1)) hsupp, fun i x => ?_,
        fun f' hf' => ?_⟩
      · rw [Finsupp.ofSupportFinite_coe]
        exact hconst i x
      · ext i
        rw [Finsupp.ofSupportFinite_coe, ← hf' i (fun _ => 1)]
    · intro f
      refine ⟨?_, fun i => ⟨fun g x => rfl, ?_⟩⟩
      · apply f.support.finite_toSet.subset
        intro i hi
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        intro h0
        apply hi
        funext x
        simp [h0]
      · funext x
        simp [Fin.sum_univ_two]
    · intro n c hfin hc
      refine ⟨fun i x => (Fintype.card (G i) : E)⁻¹ * ∑ g : G i, c i (Fin.cons g x), ?_,
        fun i => ⟨?_, ?_, fun x => rfl⟩⟩
      · apply hfin.subset
        intro i hi h0
        apply hi
        funext x
        simp [h0]
      · intro g x
        show (Fintype.card (G i) : E)⁻¹ * ∑ g' : G i, c i (Fin.cons g' (fun a => g * x a)) =
          (Fintype.card (G i) : E)⁻¹ * ∑ g' : G i, c i (Fin.cons g' x)
        congr 1
        refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun g' => ?_)
        rw [← (hc i).1 g⁻¹ (Fin.cons g' (fun a => g * x a))]
        congr 1
        funext a
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
        · simp
        · simp
      · funext x
        exact EmptyTraceOrbitAux.homotopy_avg n (c i) (fun y => congrFun (hc i).2 y) x
  · dsimp only
    let A : J →* Module.End E (G → V) :=
      { toFun := fun g =>
          { toFun := fun x i => r (θ (i⁻¹) g) (x i)
            map_add' := by intro x y; funext i; simp
            map_smul' := by intro c x; funext i; simp }
        map_one' := LinearMap.ext fun x => funext fun i => by simp
        map_mul' := fun g h => LinearMap.ext fun x => funext fun i => by simp }
    let B : G →* Module.End E (G → V) :=
      { toFun := fun s =>
          { toFun := fun x i => x (s⁻¹ * i)
            map_add' := by intro x y; funext i; simp
            map_smul' := by intro c x; funext i; simp }
        map_one' := LinearMap.ext fun x => funext fun i => by simp
        map_mul' := fun s t => LinearMap.ext fun x => funext fun i => by simp [mul_assoc] }
    refine ⟨A, B, fun g x i => rfl, fun s x i => rfl, ?_, ?_, ?_, fun x => ?_, ?_⟩
    · intro g s x
      funext i
      show r (θ (s⁻¹ * i)⁻¹ g) (x (s⁻¹ * i)) = r (θ i⁻¹ (θ s g)) (x (s⁻¹ * i))
      rw [mul_inv_rev, inv_inv, map_mul, MulAut.mul_apply]
    · intro g x
      funext i
      show r (θ i⁻¹ g) (if i = 1 then x else 0) = if i = 1 then r g x else 0
      split_ifs with h
      · subst h
        simp
      · simp
    · intro g x
      show r (θ 1⁻¹ g) (x 1) = r g (x 1)
      rw [inv_one, map_one, MulAut.one_apply]
    · simp
    · intro s n F hF
      refine ⟨(F : V →ₗ[E] V).comp (LinearMap.proj (s^n)), fun x => rfl, ?_, ?_⟩
      · intro g x
        show F (r (θ (s^n)⁻¹ g) (x (s^n))) = r g (F (x (s^n)))
        rw [hF, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
      · intro x
        have h1 : (B s ^ n) = B (s ^ n) := (map_pow B s n).symm
        rw [h1]
        show F ((fun i => if i = 1 then x else 0) ((s^n)⁻¹ * s^n)) = F x
        simp
  · exact fun hap hstep hcomm =>
      EmptyTraceOrbitAux.label_descent X Y U V a p b q step e hap hstep hcomm
