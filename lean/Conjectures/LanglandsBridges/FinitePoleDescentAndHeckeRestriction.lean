import Mathlib

theorem Conjectures.LanglandsBridges.FinitePoleDescentAndHeckeRestriction : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [Infinite k] [CharP k 3] [Field E] [CharZero E]
      (N : ℕ),
      let H := Fin N → k
      let P := Fin (N+2) → k
      let nz := fun x : P => ∀ i, x i ≠ 0
      let V := fun n : ℕ => Fin n → E
      (∀ (A : P →ₗ[k] H) (d : H → ℕ) (m : ℕ)
        (triv : ∀ (y : H) (x : P), A x = y → nz x → (V m ≃ₗ[E] V (d y))),
        ((∀ i j, (i ≠ j → ∀ y, ∃ x, A x = y ∧ x i = 0 ∧ x j = 0)) →
         (∀ y (x v : P), (A x = y → A v = 0 →
           ∀ (t : k) (ht : A (x+t • v) = y) (nt : nz (x+t • v)),
             ∃ F : Finset k, ∀ u ∉ F,
               ∀ (hu : A (x+u • v) = y) (nu : nz (x+u • v)),
                 triv y (x+t • v) ht nt = triv y (x+u • v) hu nu)) →
         (∀ y : H, ∃ (L : H →ₗ[k] P) (a : P),
           (∀ z, A (a + L z) = z) ∧ nz (a + L y)) ∧
         ∃! e : ∀ y, V m ≃ₗ[E] V (d y),
           ∀ y x h u, e y = triv y x h u)) ∧
      (∀ (X Y : Type) (addPole : Y → X)
        (b u l : ℤ → ℕ)
        (edge : ∀ i, V (b i) →ₗ[E] V (u i))
        (forget : ∀ i, V (u i) →ₗ[E] V (l i))
        (swap : ∀ i, Module.End E (V (u i))),
        let neg := fun i => LinearMap.ker (swap i + LinearMap.id)
        (∀ i, LinearMap.range (edge i) = LinearMap.ker (forget i)) →
        (∀ i x, swap i (edge i x) = edge i x) →
        (∀ i x, forget i (swap i x) = forget i x) →
        ∀ (mult aff : X → ℤ → ℕ) (terms : X → Finset ℤ),
          ((∀ x i, aff x i ≤ ∑ j ∈ terms x, mult x j * Module.finrank E ↥(neg (i-j))) →
            (∀ x i, aff x i = 0) ∧
            ∀ (C : Type) [CategoryTheory.Category.{0} C] (O L Q : C)
              (proper : CategoryTheory.Iso O L) (res : Quiver.Hom L Q)
              (a c : Y → ℤ → ℕ)
              (st : Quiver.Hom L Q → ∀ y i, V (a y i) →ₗ[E] V (c y i))
              (left : ∀ y i, V (aff (addPole y) i) →ₗ[E] V (a y i))
              (bd : ∀ y i, V (c y i) →ₗ[E] V (aff (addPole y) (i+1))),
              ((∀ f, ((∀ y i, Function.Bijective (st f y i)) → CategoryTheory.IsIso f)) →
               (∀ y i, LinearMap.range (left y i) = LinearMap.ker (st res y i)) →
               (∀ y i, LinearMap.range (st res y i) = LinearMap.ker (bd y i)) →
               ∃ h : CategoryTheory.Iso O Q,
                 h.hom = CategoryTheory.CategoryStruct.comp proper.hom res)))) := by
  classical
  intro k E _ _ _ _ _ N H P nz V
  constructor
  · intro A d m triv hpair hline
    have h0 (i : Fin (N+2)) (y : H) : ∃ x, A x = y ∧ x i = 0 := by
      obtain ⟨j, hj⟩ := exists_ne i
      obtain ⟨x, hx, hz, _⟩ := hpair i j (Ne.symm hj) y
      exact ⟨x,hx,hz⟩
    have surj : Function.Surjective A := by
      intro y
      obtain ⟨x,hx,_⟩ := h0 0 y
      exact ⟨x,hx⟩
    have avoid (x v : P) (s : Finset (Fin (N+2))) (F : Finset k)
        (h : ∀ i ∈ s, v i = 0 → x i ≠ 0) : ∃ t ∉ F, ∀ i ∈ s, (x+t • v) i ≠ 0 := by
      obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (F ∪ s.image (fun i => -x i / v i))
      rw [Finset.mem_union, not_or] at ht
      refine ⟨t,ht.1,?_⟩
      intro i hi
      change x i + t * v i ≠ 0
      by_cases hv : v i = 0
      · simpa [hv] using h i hi hv
      intro hh
      apply ht.2
      refine Finset.mem_image.mpr ⟨i,hi,(div_eq_iff hv).mpr ?_⟩
      linear_combination -hh
    have ex (y : H) (s : Finset (Fin (N+2))) : ∃ x, A x = y ∧ ∀ i ∈ s, x i ≠ 0 := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨x,hx⟩ := surj y
        exact ⟨x,hx,by simp⟩
      | @insert i s _ ih =>
        obtain ⟨x,hx,hs⟩ := ih
        obtain ⟨w,hw,hi⟩ := h0 i (A (fun _ => 1))
        let v : P := (fun _ => 1) - w
        have hv : A v = 0 := by simp [v,hw]
        obtain ⟨t,_,ht⟩ := avoid x v (insert i s) ∅ (by
          intro j hj h
          rcases Finset.mem_insert.mp hj with rfl|hj
          · change (1 : k) - w j = 0 at h
            simp [hi] at h
          · exact hs j hj)
        exact ⟨x+t • v,by simp [hv,hx],ht⟩
    have full : ∀ y : H, ∃ x, A x = y ∧ nz x := by
      intro y
      simpa only [Finset.mem_univ, forall_const, nz] using ex y Finset.univ
    choose x hx nx using full
    constructor
    · intro y
      obtain ⟨L,hL⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
      have hl (z : H) : A (L z) = z := LinearMap.congr_fun hL z
      exact ⟨L,x y - L y,fun z => by simp [hl,hx],by simpa using nx y⟩
    refine ⟨fun y => triv y (x y) (hx y) (nx y),?_,?_⟩
    · intro y z hz nz'
      let v := z - x y
      have hv : A v = 0 := by simp [v,hz,hx]
      have ht (t : k) : A (x y + t • v) = y := by simp [hv,hx]
      have ze : x y + (0 : k) • v = x y := by simp
      have oe : x y + (1 : k) • v = z := by simp [v]
      obtain ⟨F,hF⟩ := hline y (x y) v (hx y) hv 0 (ht 0) (ze.symm ▸ nx y)
      obtain ⟨G,hG⟩ := hline y (x y) v (hx y) hv 1 (ht 1) (oe.symm ▸ nz')
      obtain ⟨t,ht',h⟩ := avoid (x y) v Finset.univ (F ∪ G) (fun i _ _ => nx y i)
      rw [Finset.mem_union,not_or] at ht'
      have nt : nz (x y + t • v) := fun i => h i (Finset.mem_univ i)
      have hh := (hF t ht'.1 (ht t) nt).trans (hG t ht'.2 (ht t) nt).symm
      simpa only [ze,oe] using hh
    · intro e he
      funext y
      exact he y (x y) (hx y) (nx y)
  intro X Y addPole b u l edge forget swap neg he hs hf mult aff terms ha
  have zaux (d : ℕ) (x : V d) (h : -x = x) : x = 0 := by
    funext i
    have t := congrFun h i
    change -x i = x i at t
    change x i = 0
    exact (mul_eq_zero.mp (show (2 : E) * x i = 0 by linear_combination -t)).resolve_left (by norm_num)
  have hn (i : ℤ) : neg i = ⊥ := by
    apply eq_bot_iff.mpr
    intro x h
    change swap i x + x = 0 at h
    have h' := eq_neg_of_add_eq_zero_left h
    have h'' := hf i x
    rw [h',map_neg] at h''
    have hx : x ∈ LinearMap.ker (forget i) := zaux _ _ h''
    rw [← he] at hx
    obtain ⟨w,rfl⟩ := hx
    exact zaux _ _ (h'.symm.trans (hs i w))
  have zero (x : X) (i : ℤ) : aff x i = 0 := by
    have h := ha x i
    have zr (t : ℤ) : Module.finrank E ↥(neg t) = 0 := by
      haveI : Subsingleton ↥(neg t) := by
        rw [hn t]
        infer_instance
      exact Module.finrank_zero_of_subsingleton
    simpa [zr] using h
  refine ⟨zero,?_⟩
  intro C _ O L Q proper res a c st left bd hi h1 h2
  have hz (x : X) (i : ℤ) (z : V (aff x i)) : z = 0 := by
    funext j
    have := j.isLt
    have hh := zero x i
    omega
  haveI : CategoryTheory.IsIso res := by
    apply hi
    intro y i
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [← h1]
      apply eq_bot_iff.mpr
      rintro _ ⟨x,rfl⟩
      rw [hz _ _ x,map_zero]
      exact Submodule.zero_mem _
    · apply LinearMap.range_eq_top.mp
      rw [h2]
      exact LinearMap.ker_eq_top.mpr (LinearMap.ext fun z => hz _ _ _)
  exact ⟨proper.trans (CategoryTheory.asIso res),rfl⟩
