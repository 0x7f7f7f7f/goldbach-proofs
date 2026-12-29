import Mathlib

theorem Conjectures.LanglandsBridges.ConfigurationStarSignSection : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k]
      (A C D : Type)
      [CategoryTheory.Category.{0} A] [CategoryTheory.Preadditive A]
      [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D],
      let H := fun {T : Type} [CategoryTheory.Category.{0} T] (X Y : T) =>
        Quiver.Hom X Y
      let c := fun {T : Type} [CategoryTheory.Category.{0} T]
        {X Y Z : T} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
      let e := fun {T : Type} [CategoryTheory.Category.{0} T] (X : T) =>
        CategoryTheory.CategoryStruct.id X
      let W := fun d : ℕ => Fin d → k
      let alt := fun (r : ℕ) (V : ℕ → Type) [∀ j, AddCommGroup (V j)]
        [∀ j, Module k (V j)]
        (sw : ∀ j, Fin j → Fin j → Module.End k (V j))
        (x : V r) => ∀ i j : Fin r, (i ≠ j → sw r i j x = -x)
      ∀ (l : ℕ) (X : Fin l → A) (S : Fin l → Type)
        (n : ∀ i, S i → ℕ) (w : ∀ i, S i → ℕ)
        (d : ∀ i, S i → ℕ → ℕ),
        (∀ i, ((∀ s, w i s = 0) → e (X i) = 0)) →
        (∀ i s, 2 ≤ n i s ∧
          let V := fun j => W (d i s j)
          ∃ (sw : ∀ j, Fin j → Fin j → Module.End k (V j))
            (pull : ∀ j, V j →ₗ[k] V (j+1))
            (res : ∀ j, Fin j → V (j+1) →ₗ[k] V j)
            (j : W (w i s) →ₗ[k] V (n i s)),
            Function.Injective j ∧
            (∀ v, alt (n i s) V sw (j v)) ∧
            (∀ v, sw 2 0 1 (pull 1 v) = pull 1 v) ∧
            ∀ a : ℕ, (1 ≤ a → a < n i s →
              Function.Injective (pull a) ∧
              (∀ v, (v ∈ LinearMap.range (pull a) ↔ ∀ b, res a b v = 0)) ∧
              (∀ (b : Fin a) v, res a b (sw (a+1) b.castSucc (Fin.last a) v) = res a b v) ∧
              (∀ (b h : Fin a) v, sw (a+1) b.castSucc h.castSucc (pull a v) =
                pull a (sw a b h v)))) →
        (∀ i s, w i s = 0) ∧
        ∀ (F : Fin l → CategoryTheory.Functor A C)
          [∀ i, CategoryTheory.Functor.Additive (F i)]
          (R : CategoryTheory.Functor C D) (Y : ℕ → C)
          (P Q L : C) (u : H P Q) (adj : H P L) (v : H Q L) (h : H L Q)
          (I : Type) (b : I → ℤ → C → ℕ),
          (∀ i t Z, (e Z = 0 → b i t Z = 0)) →
          (∀ i t, b i t (Y 0) = 0) →
          (∀ i t, ∀ a : Fin l, b i t (Y (a.val+1)) ≤
            b i t (Y a.val) + b i t ((F a).obj (X a))) →
          ((∀ i t, b i t (Y l) = 0) → CategoryTheory.IsIso u) →
          (∀ x y : H L L, (R.map x = R.map y → x = y)) →
          adj = c u v →
          c (R.map h) (R.map v) = e (R.obj L) →
          CategoryTheory.IsIso u ∧
          ∃ sectionMap : H L P, c sectionMap adj = e L ∧ c sectionMap u = h) := by
  classical
  intro k _ _ A C D _ _ _ _ _ H c e W alt l X S n w d hX hd
  have kill {r : ℕ} (x : W r) (hx : x = -x) : x = 0 := by
    funext b
    exact CharZero.eq_neg_self_iff.mp (congrFun hx b)
  have hw (i : Fin l) (s : S i) : w i s = 0 := by
    obtain ⟨hn,sw,pull,res,j,hj,hjalt,hs,hr⟩ := hd i s
    let V := fun a => W (d i s a)
    have vanish (m : ℕ) (h2 : 2 ≤ m) (hm : m ≤ n i s) (x : V m)
        (hx : alt m V sw x) : x = 0 := by
      induction m with
      | zero => omega
      | succ a ih =>
        obtain ⟨hin,hran,hres,hsw⟩ := hr a (by omega) hm
        have hz (b : Fin a) : res a b x = 0 := by
          have h := hres b x
          rw [hx _ _ (Fin.castSucc_ne_last b), map_neg] at h
          exact kill _ h.symm
        obtain ⟨u, rfl⟩ := (hran x).mpr hz
        by_cases h : a = 1
        · subst a
          exact kill _ ((hs u).symm.trans (hx 0 1 (by decide)))
        have halt : alt a V sw u := by
          intro b t hbt
          apply hin
          rw [← hsw, hx _ _ (fun he => hbt (Fin.castSucc_injective _ he)), map_neg]
        rw [ih (by omega) (by omega) u halt, map_zero]
    have hall (x : W (w i s)) : x = 0 :=
      hj ((vanish _ hn le_rfl (j x) (hjalt x)).trans (map_zero j).symm)
    by_contra hne
    have he := congrFun (hall (fun _ => 1)) ⟨0, by omega⟩
    exact one_ne_zero he
  refine ⟨hw, ?_⟩
  intro F _ R Y P Q L u adj v h I b hzero hbase hstep hiso hfaith hadj hsplit
  dsimp only [c,e] at hzero hadj hsplit ⊢
  have hu : CategoryTheory.IsIso u := by
    apply hiso
    intro i t
    have hz (m : ℕ) (hm : m ≤ l) : b i t (Y m) = 0 := by
      induction m with
      | zero => exact hbase i t
      | succ m ih =>
        let a : Fin l := ⟨m,hm⟩
        have he : CategoryTheory.CategoryStruct.id ((F a).obj (X a)) = 0 := by
          rw [← (F a).map_id, show CategoryTheory.CategoryStruct.id (X a) = 0 from hX a (hw a),
            (F a).map_zero]
        have hs : b i t (Y (m+1)) ≤ b i t (Y m) + b i t ((F a).obj (X a)) := hstep i t a
        rw [ih (by omega), hzero i t _ he, zero_add] at hs
        exact Nat.eq_zero_of_le_zero hs
    exact hz l le_rfl
  have hv : CategoryTheory.CategoryStruct.comp h v = CategoryTheory.CategoryStruct.id L := by
    apply hfaith
    rw [R.map_comp, R.map_id, hsplit]
  let sec := CategoryTheory.CategoryStruct.comp h (CategoryTheory.inv u)
  have he : CategoryTheory.CategoryStruct.comp sec u = h := by
    unfold sec
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.inv_hom_id, CategoryTheory.Category.comp_id]
  refine ⟨hu,sec,?_,he⟩
  rw [hadj, ← CategoryTheory.Category.assoc, he, hv]
