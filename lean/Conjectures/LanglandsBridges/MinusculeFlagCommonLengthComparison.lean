import Mathlib

theorem Conjectures.LanglandsBridges.MinusculeFlagCommonLengthComparison : (by
  classical
  exact
    ∀ (k R I S F : Type*) [Field k] [CommRing R] [Algebra k R]
      (W : List I → Submodule k R) (pr : S → R →ₗ[k] R)
      (unit : S) (m : F → ℕ) (lab : ∀ f, Fin (m f + 1) → S)
      (P : ℕ → Type*) (sat : ∀ n, P n → F)
      (curve : ∀ n, Set (P n × P n)),
      let occ := fun a l => ∃ x, x ∈ W l ∧ pr a x ≠ 0
      let valid := fun f (l : Fin (m f + 1) → List I) =>
        ∀ i, occ (lab f i) (l i)
      let join := fun n => Relation.ReflTransGen (fun p q : P n => (p,q) ∈ curve n)
      let connected := fun n => ∀ p q, join n p q
      (1 : R) ∈ W [] →
      (∀ u v x y, (x ∈ W u → y ∈ W v → x * y ∈ W (u ++ v))) →
      Algebra.adjoin k {x : R | ∃ i, x ∈ W [i]} = ⊤ →
      (∀ a, pr a ≠ 0) → pr unit 1 = 1 → (1 : R) ≠ 0 →
      (∀ f, lab f 0 = unit) →
      (∃ u v, List.length u = 2 ∧ List.length v = 3 ∧
        (1 : R) ∈ W u ∧ (1 : R) ∈ W v) →
      (∀ f l, (valid f l →
        ∃ x : P (∑ i, (l i).length), sat _ x = f)) →
      (∀ a, ∃ l, occ a l) ∧
      (∀ T : Finset F, ∃ N : ℕ, ∀ n, (N ≤ n →
        ∃ (p : ↥T → P n),
          (∀ f : ↥T, sat n (p f) = f.val ∧
            ∃ l : Fin (m f.val + 1) → List I, valid f.val l ∧ (∑ i, (l i).length) = n) ∧
          (connected n → ∀ f g, join n (p f) (p g)))) ∧
      ((∃ N : ℕ, ∀ n, (N ≤ n → connected n)) →
        ∀ (X : F → Type*) [∀ f, AddCommGroup (X f)] [∀ f, Module k (X f)]
          (A : ∀ f g, Submodule k (X f →ₗ[k] X g))
          (μ : ∀ f g, (X f →ₗ[k] X g) →ₗ[k] k),
          (∀ f, LinearMap.id ∈ A f f ∧ μ f f LinearMap.id = 1) →
          (∀ f g h (u : X f →ₗ[k] X g) (v : X g →ₗ[k] X h),
            (u ∈ A f g → v ∈ A g h → v.comp u ∈ A f h ∧
              μ f h (v.comp u) = μ g h v * μ f g u)) →
          (∀ f g u, (u ∈ A f g → μ f g u = 0 → u = 0)) →
          (∀ n (p q : P n), ((p,q) ∈ curve n →
            ∃ u : X (sat n p) ≃ₗ[k] X (sat n q),
              u.toLinearMap ∈ A (sat n p) (sat n q) ∧
              μ (sat n p) (sat n q) u.toLinearMap = 1)) →
          ∀ f g (c : k), (c ≠ 0 → ∃! u : X f ≃ₗ[k] X g,
            u.toLinearMap ∈ A f g ∧ μ f g u.toLinearMap = c))) := by
  classical
  intro k R I S F _ _ _ W pr unit m lab P sat curve occ valid join connected
    h1 hmul hadj hpr _hunit _h10 _hlab0 h23 hsat
  -- the sum of all word spaces is closed under products and holds 1
  have hM1 : (1 : R) ∈ (⨆ l, W l) := Submodule.mem_iSup_of_mem [] h1
  have hMm : ∀ x y, x ∈ (⨆ l, W l) → y ∈ (⨆ l, W l) → x * y ∈ (⨆ l, W l) := by
    intro x y hx hy
    refine Submodule.iSup_induction W
      (motive := fun x => ∀ y, y ∈ (⨆ l, W l) → x * y ∈ (⨆ l, W l)) hx ?_ ?_ ?_ y hy
    · intro u x hxu y hy
      refine Submodule.iSup_induction W (motive := fun y => x * y ∈ (⨆ l, W l)) hy ?_ ?_ ?_
      · intro v y hyv
        exact Submodule.mem_iSup_of_mem (u ++ v) (hmul u v x y hxu hyv)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro y1 y2 hy1 hy2
        rw [mul_add]; exact Submodule.add_mem _ hy1 hy2
    · intro y _; rw [zero_mul]; exact Submodule.zero_mem _
    · intro x1 x2 hx1 hx2 y hy
      rw [add_mul]; exact Submodule.add_mem _ (hx1 y hy) (hx2 y hy)
  have htop : ∀ y : R, y ∈ (⨆ l, W l) := by
    intro y
    have hy : y ∈ Algebra.adjoin k {x : R | ∃ i, x ∈ W [i]} := by
      rw [hadj]; exact Algebra.mem_top
    have hle : Algebra.adjoin k {x : R | ∃ i, x ∈ W [i]} ≤
        (⨆ l, W l).toSubalgebra hM1 hMm := by
      apply Algebra.adjoin_le
      rintro x ⟨i, hx⟩
      exact Submodule.mem_iSup_of_mem [i] hx
    exact hle hy
  have hall : ∀ a, ∃ l, ∃ x, x ∈ W l ∧ pr a x ≠ 0 := by
    intro a
    by_contra hcon
    apply hpr a
    apply LinearMap.ext
    intro y
    rw [LinearMap.zero_apply]
    refine Submodule.iSup_induction W (motive := fun y => pr a y = 0) (htop y) ?_ ?_ ?_
    · intro l x hx
      by_contra hne
      exact hcon ⟨l, x, hx, hne⟩
    · exact map_zero _
    · intro y1 y2 hy1 hy2
      rw [map_add, hy1, hy2, add_zero]
  -- appending a word whose space holds 1 keeps an occurrence
  have happ : ∀ a l w, (∃ x, x ∈ W l ∧ pr a x ≠ 0) → (1 : R) ∈ W w →
      ∃ x, x ∈ W (l ++ w) ∧ pr a x ≠ 0 := by
    rintro a l w ⟨x, hx, hne⟩ hw
    exact ⟨x * 1, hmul l w x 1 hx hw, by rw [mul_one]; exact hne⟩
  obtain ⟨u, v, hu, hv, hu1, hv1⟩ := h23
  -- words of every length at least 2 whose space holds 1
  have hwords : ∀ j : ℕ, (∃ w, (1 : R) ∈ W w ∧ w.length = j + 2) ∧
      (∃ w, (1 : R) ∈ W w ∧ w.length = j + 3) := by
    intro j
    induction j with
    | zero => exact ⟨⟨u, hu1, hu⟩, ⟨v, hv1, hv⟩⟩
    | succ j ih =>
      obtain ⟨⟨w1, hw1, hl1⟩, ⟨w2, hw2, hl2⟩⟩ := ih
      refine ⟨⟨w2, hw2, by omega⟩, ⟨w1 ++ u, ?_, ?_⟩⟩
      · have h11 := hmul w1 u 1 1 hw1 hu1
        rwa [mul_one] at h11
      · rw [List.length_append]; omega
  choose L hL using hall
  let bnd : F → ℕ := fun f => (∑ i, (L (lab f i)).length) + 2
  have hlen : ∀ f n, bnd f ≤ n → ∃ l : Fin (m f + 1) → List I,
      (∀ i, ∃ x, x ∈ W (l i) ∧ pr (lab f i) x ≠ 0) ∧ (∑ i, (l i).length) = n := by
    intro f n hn
    obtain ⟨⟨w, hw, hwl⟩, _⟩ := hwords (n - bnd f)
    let e : Fin (m f + 1) → List I := fun i => if i = 0 then w else []
    have he1 : ∀ i, (1 : R) ∈ W (e i) := by
      intro i
      by_cases hi : i = 0
      · simp only [e, hi, if_true]; exact hw
      · simp only [e, hi, if_false]; exact h1
    refine ⟨fun i => L (lab f i) ++ e i, fun i => happ _ _ _ (hL (lab f i)) (he1 i), ?_⟩
    have hsum_e : (∑ i, (e i).length) = w.length := by
      rw [Finset.sum_eq_single (0 : Fin (m f + 1))]
      · simp [e]
      · intro i _ hi
        simp [e, hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [List.length_append, Finset.sum_add_distrib, hsum_e]
    simp only [bnd] at hn hwl
    omega
  have key : ∀ f n, bnd f ≤ n → ∃ x : P n, sat n x = f ∧
      ∃ l : Fin (m f + 1) → List I, valid f l ∧ (∑ i, (l i).length) = n := by
    intro f n hn
    obtain ⟨l, hl, hsum⟩ := hlen f n hn
    obtain ⟨x, hx⟩ := hsat f l hl
    subst hsum
    exact ⟨x, hx, l, hl, rfl⟩
  refine ⟨fun a => ⟨L a, hL a⟩, ?_, ?_⟩
  · intro T
    refine ⟨T.sup bnd, fun n hn => ?_⟩
    have hk : ∀ f : ↥T, ∃ x : P n, sat n x = f.val ∧
        ∃ l : Fin (m f.val + 1) → List I, valid f.val l ∧ (∑ i, (l i).length) = n :=
      fun f => key f.val n (le_trans (Finset.le_sup f.2) hn)
    choose p hp using hk
    exact ⟨p, hp, fun hc f g => hc (p f) (p g)⟩
  · rintro ⟨N0, hN0⟩ X _ _ A μ hid hcomp hinj hcurve f g c hc
    have hchain : ∀ n (a b : P n),
        Relation.ReflTransGen (fun p q : P n => (p, q) ∈ curve n) a b →
        ∃ e : X (sat n a) ≃ₗ[k] X (sat n b), e.toLinearMap ∈ A (sat n a) (sat n b) ∧
          μ (sat n a) (sat n b) e.toLinearMap = 1 := by
      intro n a b hab
      induction hab with
      | refl =>
        refine ⟨LinearEquiv.refl k _, ?_, ?_⟩
        · rw [LinearEquiv.refl_toLinearMap]; exact (hid _).1
        · rw [LinearEquiv.refl_toLinearMap]; exact (hid _).2
      | tail _ hbc ih =>
        obtain ⟨e1, he1, hμ1⟩ := ih
        obtain ⟨e2, he2, hμ2⟩ := hcurve n _ _ hbc
        refine ⟨e1.trans e2, ?_, ?_⟩
        · rw [LinearEquiv.coe_trans]
          exact (hcomp _ _ _ _ _ he1 he2).1
        · rw [LinearEquiv.coe_trans, (hcomp _ _ _ _ _ he1 he2).2, hμ1, hμ2, mul_one]
    let n0 := max N0 (max (bnd f) (bnd g))
    obtain ⟨xf, hxf, -⟩ := key f n0 (le_trans (le_max_left _ _) (le_max_right _ _))
    obtain ⟨xg, hxg, -⟩ := key g n0 (le_trans (le_max_right _ _) (le_max_right _ _))
    have hj : Relation.ReflTransGen (fun p q : P n0 => (p, q) ∈ curve n0) xf xg :=
      hN0 n0 (le_max_left _ _) xf xg
    obtain ⟨e0, he0, hμ0⟩ := hchain n0 xf xg hj
    have htr : ∀ a b : F, a = f → b = g →
        (∃ e : X a ≃ₗ[k] X b, e.toLinearMap ∈ A a b ∧ μ a b e.toLinearMap = 1) →
        ∃ e : X f ≃ₗ[k] X g, e.toLinearMap ∈ A f g ∧ μ f g e.toLinearMap = 1 := by
      rintro a b rfl rfl h
      exact h
    obtain ⟨e1, he1, hμ1⟩ := htr _ _ hxf hxg ⟨e0, he0, hμ0⟩
    have hcoe : (e1.trans (LinearEquiv.smulOfNeZero k (X g) c hc)).toLinearMap =
        c • e1.toLinearMap := by
      ext x
      simp
    have hmem : (e1.trans (LinearEquiv.smulOfNeZero k (X g) c hc)).toLinearMap ∈ A f g := by
      rw [hcoe]; exact Submodule.smul_mem _ c he1
    have hμc : μ f g (e1.trans (LinearEquiv.smulOfNeZero k (X g) c hc)).toLinearMap = c := by
      rw [hcoe, map_smul, hμ1, smul_eq_mul, mul_one]
    refine ⟨e1.trans (LinearEquiv.smulOfNeZero k (X g) c hc), ⟨hmem, hμc⟩, ?_⟩
    rintro e' ⟨he', hμ'⟩
    have hdiff : e'.toLinearMap -
        (e1.trans (LinearEquiv.smulOfNeZero k (X g) c hc)).toLinearMap = 0 := by
      apply hinj f g
      · exact Submodule.sub_mem _ he' hmem
      · rw [map_sub, hμ', hμc, sub_self]
    apply LinearEquiv.toLinearMap_injective
    exact sub_eq_zero.mp hdiff
