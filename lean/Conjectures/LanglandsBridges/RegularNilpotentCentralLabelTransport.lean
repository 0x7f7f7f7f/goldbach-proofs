import Mathlib

theorem Conjectures.LanglandsBridges.RegularNilpotentCentralLabelTransport : (by
  classical
  exact
    (∀ (X T I Z : Type) [TopologicalSpace X] [CompactSpace X]
      [TopologicalSpace T] [TopologicalSpace Z] [DiscreteTopology Z]
      (U : I → Set (X × T)) (z : I → I → X × T → Z),
      (∀ i, IsOpen (U i)) → (∀ p, ∃ i, p ∈ U i) →
      (∀ i j, ContinuousOn (z i j) (U i ∩ U j)) →
      (∀ s : T, ∀ W : Set T, (IsOpen W → s ∈ W →
        ∃ V : Set T, IsOpen V ∧ s ∈ V ∧ IsPreconnected V ∧ V ⊆ W)) →
      ∀ s : T, ∃ (W : Set T) (V : I → Set X),
        IsOpen W ∧ s ∈ W ∧ IsPreconnected W ∧
        (∀ i, IsOpen (V i)) ∧ (∀ x, ∃ i, x ∈ V i) ∧
        (∀ i x t, (x ∈ V i → t ∈ W → (x,t) ∈ U i)) ∧
        (∀ i j x, (x ∈ V i ∩ V j → ∀ t ∈ W, z i j (x,t) = z i j (x,s)))) ∧
    (∀ (X I J Z : Type) [Fintype J] [CommGroup Z] (d : J → ℕ),
      let M := Matrix J J ℂ
      let scale := fun (t : ℂ) (x : M) =>
        Matrix.of fun i j => t^(d i - d j) * x i j
      ∀ (N : Set M) (V : I → Set X) (D : I → I → X → Z ≃* Z)
        (T : I → I → X → M → M),
        (1 : M) ∈ N →
        (∀ x ∈ N, ∀ i j, (d i ≤ d j → x i j = if i = j then 1 else 0)) →
        (∀ t : ℂ, (t ≠ 0 → ∀ x ∈ N, scale t x ∈ N)) →
        (∀ i j p, T i j p 1 = 1) →
        (∀ i j p, ∀ x ∈ N, ∀ t : ℂ, (t ≠ 0 →
          T i j p (scale t x) = scale t (T i j p x))) →
        (∀ i j p, ∀ x ∈ N, T i j p x ∈ N) →
        let cocycle := fun (z : I → I → X → Z) (u : I → I → X → M) =>
          (∀ i j p, (p ∈ V i ∩ V j → u i j p ∈ N)) ∧
          ∀ i j l p, (p ∈ V i ∩ V j ∩ V l →
            z i j p * D i j p (z j l p) = z i l p ∧
            u i j p * T i j p (u j l p) = u i l p)
        (∀ t, ∀ x ∈ N, ∀ y ∈ N, scale t (x*y) = scale t x * scale t y) ∧
        ∀ z u, (cocycle z u →
          ∃ f : ℂ → I → I → X → M,
            (∀ t, cocycle z (f t)) ∧
            (∀ i j p, (p ∈ V i ∩ V j →
              f 1 i j p = u i j p ∧ f 0 i j p = 1 ∧
              ∀ a b t, f t i j p a b = t^(d a - d b) * u i j p a b))))) := by
  classical
  constructor
  · intro X T I Z _ _ _ _ _ U z op cov hz localW s
    choose a ha using (fun x : X => cov (x,s))
    choose u v ou ov xu sv sub using fun x => isOpen_prod_iff.mp (op (a x)) x s (ha x)
    obtain ⟨f,hf⟩ := isCompact_univ.elim_finite_subcover u ou
      (fun x _ => Set.mem_iUnion.mpr ⟨x,xu x⟩)
    obtain ⟨W,oW,sW,cW,sw⟩ := localW s (⋂ x ∈ f, v x)
      (isOpen_biInter_finset fun x _ => ov x) (Set.mem_iInter₂.mpr fun x _ => sv x)
    let V := fun i : I => ⋃ x ∈ f, ⋃ (_ : a x = i), u x
    have inc (i) (x : X) (t) (hx : x ∈ V i) (ht : t ∈ W) : (x,t) ∈ U i := by
      obtain ⟨y,hy,he⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨rfl,hz⟩ := Set.mem_iUnion.mp he
      exact sub y ⟨hz,Set.mem_iInter₂.mp (sw ht) y hy⟩
    refine ⟨W,V,oW,sW,cW,fun i => isOpen_iUnion fun x =>
      isOpen_iUnion fun _ => isOpen_iUnion fun _ => ou x,?_,inc,?_⟩
    · intro x
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hf (Set.mem_univ x))
      exact ⟨a y,Set.mem_iUnion₂.mpr ⟨y,hy,Set.mem_iUnion.mpr ⟨rfl,hxy⟩⟩⟩
    · intro i j x hx t ht
      apply cW.constant (f := fun y => z i j (x,y)) _ ht sW
      exact (hz i j).comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => ⟨inc i x y hx.1 hy,inc j x y hx.2 hy⟩
  · intro X I J Z _ _ d M scale N V D T h1 hu hs ht he hT cocycle
    have mul (t : ℂ) (x : M) (hx : x ∈ N) (y : M) (hy : y ∈ N) :
        scale t (x*y) = scale t x * scale t y := by
      ext i j
      change t^(d i - d j) * (x*y) i j = _
      rw [Matrix.mul_apply,Finset.mul_sum,Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [scale,Matrix.of_apply]
      by_cases h : d i < d k
      · rw [hu _ hx i k h.le, ite_eq_right (show i ≠ k by rintro rfl; omega)]
        simp
      by_cases g : d k < d j
      · rw [hu _ hy k j g.le,ite_eq_right (show k ≠ j by rintro rfl; omega)]
        simp
      rw [show d i - d j = (d i - d k) + (d k - d j) by omega,pow_add]
      ring
    have zero (x : M) (hx : x ∈ N) : scale 0 x = 1 := by
      ext i j
      simp only [scale,Matrix.of_apply,Matrix.one_apply]
      by_cases h : d i ≤ d j
      · rw [Nat.sub_eq_zero_of_le h, pow_zero,one_mul,hu _ hx i j h]
      · rw [zero_pow (by omega : d i - d j ≠ 0),zero_mul,ite_eq_right (by rintro rfl; omega)]
    refine ⟨mul,?_⟩
    intro z u h
    refine ⟨fun t i j p => scale t (u i j p),?_,?_⟩
    · intro t
      refine ⟨?_,?_⟩
      · intro i j p hp
        dsimp only
        by_cases h0 : t = 0
        · rw [h0,zero _ (h.1 i j p hp)]
          exact h1
        exact hs t h0 _ (h.1 i j p hp)
      · intro i j l p hp
        obtain ⟨hz,hm⟩ := h.2 i j l p hp
        have a := h.1 i j p hp.1
        have b := h.1 j l p ⟨hp.1.2,hp.2⟩
        refine ⟨hz,?_⟩
        dsimp only
        by_cases h0 : t = 0
        · rw [h0,zero _ a,zero _ b,zero _ (h.1 i l p ⟨hp.1.1,hp.2⟩),ht,mul_one]
        rw [he i j p _ b t h0,← mul t _ a _ (hT i j p _ b),hm]
    · intro i j p hp
      refine ⟨?_,zero _ (h.1 i j p hp),fun _ _ _ => rfl⟩
      ext a b
      simp [scale]
