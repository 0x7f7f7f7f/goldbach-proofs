import Mathlib

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.TwoStepE8SubsetSummands : (by
  classical
  exact
    ∀ (E : Type) [Field E] (n b : ℕ) (C D : Type)
      [CategoryTheory.Category.{0} C] [CategoryTheory.Preadditive C]
      [CategoryTheory.Category.{0} D] [CategoryTheory.Preadditive D],
      let I := Finset (Fin n)
      let W := fun J : I => ({i : Fin n // i ∉ J} → Fin b × Fin b)
      let hc := fun i j : C => Quiver.Hom i j
      let hd := fun i j : D => Quiver.Hom i j
      let c : {x y z : C} → hc x y → hc y z → hc x z :=
        fun {x y z} f g => CategoryTheory.CategoryStruct.comp f g
      let d : {x y z : D} → hd x y → hd y z → hd x z :=
        fun {x y z} f g => CategoryTheory.CategoryStruct.comp f g
      let total := fun t : ℤ →₀ ℕ => t.sum fun _ a => a
      ∀ (M : C) (Q : I → C) (inc : ∀ J, hc (Q J) M) (pr : ∀ J, hc M (Q J))
        (H : ℤ → CategoryTheory.Functor C D),
        (∀ J, c (inc J) (pr J) = CategoryTheory.CategoryStruct.id (Q J)) →
        (∀ J K, (J ≠ K → c (inc J) (pr K) = 0)) →
        (∑ J, c (pr J) (inc J)) = CategoryTheory.CategoryStruct.id M →
        (∀ h x y (f g : hc x y), (H h).map (f+g) = (H h).map f + (H h).map g) →
        let L := fun h J => (H h).obj (Q J)
        let Y := fun h => (H h).obj M
        (∀ h, ∃ (i : ∀ J, hd (L h J) (Y h)) (p : ∀ J, hd (Y h) (L h J)),
          (∀ J, i J = (H h).map (inc J) ∧ p J = (H h).map (pr J)) ∧
          (∀ J, d (i J) (p J) = CategoryTheory.CategoryStruct.id (L h J)) ∧
          d (i ∅) (p ∅) = CategoryTheory.CategoryStruct.id (L h ∅) ∧
          (∀ J K, (J ≠ K → d (i J) (p K) = 0)) ∧
          (∑ J, d (p J) (i J)) = CategoryTheory.CategoryStruct.id (Y h)) ∧
        ∀ (Z : D → Type) [∀ x, AddCommGroup (Z x)] [∀ x, Module E (Z x)]
          (st : ∀ x y, hd x y → (Z x →ₗ[E] Z y))
          (t : I → ℤ →₀ ℕ) (m : ℤ →₀ ℕ),
          ((∀ x, st x x (CategoryTheory.CategoryStruct.id x) = LinearMap.id) →
           (∀ x y z f g, st x z (d f g) = (st y z g).comp (st x y f)) →
           (∀ x y f g, st x y (f+g) = st x y f + st x y g) →
           (∀ h, m h = Module.finrank E (Z (Y h))) →
           ∀ coord : ∀ h J, Z (L h J) ≃ₗ[E] (W J → Fin (t J (h - (J.card : ℤ))) → E),
            (∀ h, (∃ e : Z (Y h) ≃ₗ[E] ((J : I) → W J → Fin (t J (h - (J.card : ℤ))) → E),
              ∀ x J, e x J = coord h J (st _ _ ((H h).map (pr J)) x)) ∧
              m h = ∑ J : I, b ^ (2 * (n-J.card)) * t J (h - (J.card : ℤ))) ∧
            total m = ∑ J : I, b ^ (2 * (n-J.card)) * total (t J))) := by
  classical
  intro E fe n b C D cc pc cd pd I W hc hd c d total M Q inc pr H h1 h0 hs hmap L Y
  dsimp only [c] at h0 h1
  have amap {R S : Type} [AddCommGroup R] [AddCommGroup S] (f : R → S)
      (h : ∀ x y, f (x+y) = f x + f y) : ∃ g : R →+ S, ∀ x, g x = f x := by
    have e := h 0 0
    rw [zero_add] at e
    exact ⟨⟨⟨f,add_left_cancel (show f 0 + f 0 = f 0 + 0 by rw [← e,add_zero])⟩,h⟩,fun _ => rfl⟩
  have hdiag (h) (J K : I) (hn : J ≠ K) : d ((H h).map (inc J)) ((H h).map (pr K)) = 0 := by
    obtain ⟨g,hg⟩ := amap (fun f => (H h).map f) (hmap h (Q J) (Q K))
    dsimp only [d]
    rw [← CategoryTheory.Functor.map_comp,h0 J K hn,← hg,map_zero]
  have hid (h) (J : I) : d ((H h).map (inc J)) ((H h).map (pr J)) =
      CategoryTheory.CategoryStruct.id (L h J) := by
    dsimp only [d]
    rw [← CategoryTheory.Functor.map_comp,h1,CategoryTheory.Functor.map_id]
  have hsum (h) : (∑ J, d ((H h).map (pr J)) ((H h).map (inc J))) = CategoryTheory.CategoryStruct.id (Y h) := by
    obtain ⟨g,hg⟩ := amap (fun f => (H h).map f) (hmap h M M)
    have u := congrArg g hs
    rw [map_sum] at u
    simpa only [hg,c,d,CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_id] using u
  refine ⟨fun h => ⟨_,_,fun J => ⟨rfl,rfl⟩,hid h,hid h ∅,hdiag h,hsum h⟩,?_⟩
  intro Z az mz st t m si sc sa hm coord
  have dim (h) : (∃ e : Z (Y h) ≃ₗ[E] ((J : I) → W J → Fin (t J (h - (J.card : ℤ))) → E),
              ∀ x J, e x J = coord h J (st _ _ ((H h).map (pr J)) x)) ∧
              m h = ∑ J : I, b ^ (2 * (n-J.card)) * t J (h - (J.card : ℤ)) := by
    let a := fun J => (H h).map (inc J)
    let p := fun J => (H h).map (pr J)
    let R := fun J => st _ _ (a J)
    let P := fun J => st _ _ (p J)
    have pair (J K : I) (x : Z (L h J)) (hne : J ≠ K) : P K (R J x) = 0 := by
      obtain ⟨g,hg⟩ := amap (st (L h J) (L h K)) (sa _ _)
      change ((st _ _ (p K)).comp (st _ _ (a J))) x = 0
      rw [← sc, hdiag h J K hne, ← hg, map_zero, LinearMap.zero_apply]
    have all (x : Z (Y h)) : ∑ J, R J (P J x) = x := by
      obtain ⟨g,hg⟩ := amap (st (Y h) (Y h)) (sa _ _)
      have e := congrArg g (hsum h)
      rw [map_sum] at e
      simp only [hg,sc,si] at e
      have u := DFunLike.congr_fun e x
      rw [LinearMap.sum_apply] at u
      exact u
    let f : Z (Y h) ≃ₗ[E] ((J : I) → W J → Fin (t J (h - (J.card : ℤ))) → E) := {
      toFun := fun x J => coord h J (P J x)
      invFun := fun v => ∑ J, R J ((coord h J).symm (v J))
      left_inv := by
        intro x
        simpa only [LinearEquiv.symm_apply_apply] using all x
      right_inv := by
        intro v
        funext J
        dsimp only
        rw [map_sum,Finset.sum_eq_single J]
        · change coord h J (((st _ _ (p J)).comp (st _ _ (a J))) _) = _
          rw [← sc,hid,si]
          exact (coord h J).apply_symm_apply _
        · intro K _ hne
          exact pair K J _ hne
        · simp
      map_add' := by intro x y; funext J; simp
      map_smul' := by intro r x; funext J; simp }
    refine ⟨⟨f,fun _ _ => rfl⟩,?_⟩
    rw [hm, f.finrank_eq, Module.finrank_pi_fintype]
    apply Finset.sum_congr rfl
    intro J _
    have hw : Fintype.card {i : Fin n // i ∉ J} = n-J.card := by
      rw [Fintype.card_subtype_compl (fun i => i ∈ J), Fintype.card_fin,Fintype.card_coe]
    rw [Module.finrank_pi_fintype]
    simp [W,Fintype.card_fun, hw, pow_mul, sq]
  refine ⟨dim,?_⟩
  let U := fun J : I => (t J).support.image (fun z : ℤ => z + J.card)
  let S := m.support ∪ Finset.univ.biUnion U
  have whole : total m = ∑ i ∈ S, m i := m.sum_of_support_subset
    (Finset.subset_union_left) (fun _ v => v) (by intros; rfl)
  rw [whole]
  simp_rw [(fun i => (dim i).2)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [← Finset.mul_sum]
  congr 1
  have em : U J ⊆ S := fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J,Finset.mem_univ _,h⟩)
  symm
  calc
    total (t J) = ∑ i ∈ U J, t J (i - J.card) := by
      change (∑ i ∈ (t J).support, t J i) = _
      unfold U
      rw [Finset.sum_image (by intro i _ j _ e; exact add_right_cancel e)]
      simp
    _ = _ := by
      apply Finset.sum_subset em
      intro i _ hn
      by_contra h
      exact hn (Finset.mem_image.mpr ⟨i-J.card,Finsupp.mem_support_iff.mpr h,sub_add_cancel _ _⟩)
