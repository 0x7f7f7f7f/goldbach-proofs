import Mathlib

open CategoryTheory in
set_option maxHeartbeats 1700000 in
theorem Conjectures.LanglandsBridges.HeisenbergExtensionSupportAndAxes : (by
  classical
  exact
    (∀ (k : Type) [Field k] [CharP k 3]
      (V W U Z K P Y T B : Type)
      [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [AddCommGroup U] [Module k U] [AddCommGroup Z] [Module k Z]
      [AddCommGroup K] [Module k K] [AddCommGroup P] [Module k P]
      [AddCommGroup Y] [Module k Y] [AddCommGroup T] [Module k T]
      [AddCommGroup B] [Module k B]
      (j : U →ₗ[k] V) (d : Z →ₗ[k] W) (a : V →ₗ[k] W) (b : U →ₗ[k] Z)
      (inc : K →ₗ[k] V) (q : Z →ₗ[k] P) (r : W →ₗ[k] Y) (e : P →ₗ[k] Y),
      LinearMap.range inc = LinearMap.ker a →
      LinearMap.range b = LinearMap.ker q →
      a.comp j = d.comp b → r.comp a = 0 → r.comp d = e.comp q →
      Function.Injective e →
      ∀ (v : V) (p : T →ₗ[k] B) (df : Module.Dual k T)
        (S G : ℤ → Type) (sp : ∀ i, S i → G i),
        (∀ l : Module.Dual k B, (l.comp p = df → ∃ z, d z = a v)) →
        ((∃ x : T, p x = 0 ∧ df x ≠ 0) → ∀ i, Function.Bijective (sp i)) →
        ((a v ∈ LinearMap.range d) ↔ ∃ x y, v = inc x + j y) ∧
        ((∃ i, ¬ Function.Bijective (sp i)) → ∃ x y, v = inc x + j y)) ∧
    ∀ (C : Type) [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C],
      let H := fun X Y : C => Quiver.Hom X Y
      let c := fun {X Y Z : C} (u : H X Y) (v : H Y Z) =>
        CategoryTheory.CategoryStruct.comp u v
      let ex := fun {X Y Z : C} (u : H X Y) (v : H Y Z) =>
        ∀ T : C, ∀ x : H T Y, (c x v = 0 ↔ ∃ y : H T X, c y u = x)
      ∀ (a : ℕ) (shift : ℤ → CategoryTheory.Functor C C)
        (A T : Bool → Fin 5 → C),
        let B := fun (s : Bool) (i : Fin 5) =>
          if s then T true i else (shift (-2*(a : ℤ))).obj (T false i)
        ∀ (f : ∀ s, ∀ i : Fin 4, H (A s i.castSucc) (A s i.succ))
        (g : ∀ s, ∀ i : Fin 4, H (B s i.castSucc) (B s i.succ))
        (p : ∀ s i, H (A s i) (B s i)),
        (∀ s, ex (f s 0) (f s 1) ∧ ex (f s 1) (f s 2) ∧ ex (f s 2) (f s 3)) →
        (∀ s, ex (g s 0) (g s 1) ∧ ex (g s 1) (g s 2) ∧ ex (g s 2) (g s 3)) →
        (∀ s, ∀ i : Fin 4, c (f s i) (p s i.succ) = c (p s i.castSucc) (g s i)) →
        (∀ s i, (i ≠ 2 → CategoryTheory.IsIso (p s i))) →
        (∃ e : CategoryTheory.Iso (A false 2) ((shift (-2*(a : ℤ))).obj (T false 2)),
          e.hom = p false 2) ∧
        (∃ e : CategoryTheory.Iso (A true 2) (T true 2), e.hom = p true 2)) := by
  classical
  constructor
  · intro k _ _ V W U Z K P Y T B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j d a b inc q r e hi hb hj hr hq he v p df S G sp hd hs
    have aux : a v ∈ LinearMap.range d ↔ ∃ x y, v = inc x + j y := by
      constructor
      · rintro ⟨z,hz⟩
        have hz0 : z ∈ LinearMap.range b := by
          rw [hb,LinearMap.mem_ker]
          apply he
          rw [map_zero,← LinearMap.comp_apply,hq.symm,LinearMap.comp_apply,hz,
            ← LinearMap.comp_apply,hr]
          rfl
        obtain ⟨y,rfl⟩ := hz0
        have hker : v - j y ∈ LinearMap.range inc := by
          rw [hi,LinearMap.mem_ker,map_sub,← LinearMap.comp_apply a j,hj,LinearMap.comp_apply,hz,sub_self]
        obtain ⟨x,hx⟩ := hker
        exact ⟨x,y,(sub_eq_iff_eq_add.mp hx.symm)⟩
      · rintro ⟨x,y,h⟩
        have hx : inc x ∈ LinearMap.ker a := hi ▸ LinearMap.mem_range_self inc x
        refine ⟨b y,?_⟩
        rw [h,map_add,LinearMap.mem_ker.mp hx,zero_add,← LinearMap.comp_apply a j,hj]
        rfl
    refine ⟨aux,?_⟩
    rintro ⟨i,hne⟩
    have hz (x : T) (hx : p x = 0) : df x = 0 := by
      by_contra h
      exact hne (hs ⟨x,hx,h⟩ i)
    obtain ⟨g,hg⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
    obtain ⟨l,hl⟩ := LinearMap.exists_extend (df.comp g)
    apply aux.mp
    apply hd l
    ext x
    have hp : p (g (p.rangeRestrict x)) = p x :=
      congrArg Subtype.val (LinearMap.congr_fun hg (p.rangeRestrict x))
    have hh := hz (g (p.rangeRestrict x) - x) (by rw [map_sub,hp,sub_self])
    rw [map_sub] at hh
    exact (LinearMap.congr_fun hl (p.rangeRestrict x)).trans (sub_eq_zero.mp hh)
  · intro C _ _ H c ex a shift A T B f g p hf hg hc hi
    have middle (s : Bool) : IsIso (p s 2) := by
      apply isIso_of_yoneda_map_bijective
      intro Z
      have bij (i : Fin 5) (h : i ≠ 2) :
          Function.Bijective (Preadditive.rightComp Z (p s i)) := by
        haveI := hi s i h
        constructor
        · intro x y he
          exact (cancel_mono (p s i)).mp he
        · intro x
          exact ⟨x ≫ inv (p s i),by change _ ≫ p s i = _; simp⟩
      have comm (i : Fin 4) :
          (Preadditive.rightComp Z (g s i)).comp (Preadditive.rightComp Z (p s i.castSucc)) =
          (Preadditive.rightComp Z (p s i.succ)).comp (Preadditive.rightComp Z (f s i)) := by
        ext x
        change (x ≫ _) ≫ _ = (x ≫ _) ≫ _
        rw [Category.assoc,Category.assoc]
        exact congrArg (fun w => x ≫ w) (hc s i).symm
      exact AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
        (Preadditive.rightComp Z (f s 0)) (Preadditive.rightComp Z (f s 1))
        (Preadditive.rightComp Z (f s 2)) (Preadditive.rightComp Z (f s 3))
        (Preadditive.rightComp Z (g s 0)) (Preadditive.rightComp Z (g s 1))
        (Preadditive.rightComp Z (g s 2)) (Preadditive.rightComp Z (g s 3))
        (Preadditive.rightComp Z (p s 0)) (Preadditive.rightComp Z (p s 1))
        (Preadditive.rightComp Z (p s 2)) (Preadditive.rightComp Z (p s 3))
        (Preadditive.rightComp Z (p s 4))
        (comm 0) (comm 1) (comm 2) (comm 3)
        ((hf s).1 Z) ((hf s).2.1 Z) ((hf s).2.2 Z)
        ((hg s).1 Z) ((hg s).2.1 Z) ((hg s).2.2 Z)
        (bij 0 (by decide)).2 (bij 1 (by decide)) (bij 3 (by decide)) (bij 4 (by decide)).1
    haveI := middle false
    haveI := middle true
    exact ⟨⟨asIso (p false 2),rfl⟩,⟨asIso (p true 2),rfl⟩⟩
