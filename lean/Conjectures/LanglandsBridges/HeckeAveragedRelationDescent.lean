import Mathlib

theorem Conjectures.LanglandsBridges.HeckeAveragedRelationDescent : (by
  classical
  exact
    ∀ (G B V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V]
      (K : Subgroup G) (ρ : Representation ℂ G B) (π : Representation ℂ G V)
      (U : Submodule ℂ B) (q : U →ₗ[ℂ] V),
      IsOpen (K : Set G) → IsCompact (K : Set G) →
      (∀ x, IsLocallyConstant (fun g => π g x)) →
      (∀ x : V, x ≠ 0 → Submodule.span ℂ (Set.range fun g => π g x) = ⊤) →
      q ≠ 0 → (∀ x : U, ∀ k ∈ K, ρ k x.val = x.val ∧ π k (q x) = q x) →
      (∀ a : G, ∀ (n : ℕ) (p : Fin n → G),
        (∀ z : G, Iff (z ∈ DoubleCoset.doubleCoset a K K) (∃ i, (p i)⁻¹ * z ∈ K)) →
        (∀ i j, (p i)⁻¹ * p j ∈ K → i = j) →
        ∀ x : U, ∃ y : U, y.val = ∑ i, ρ (p i) x.val ∧ q y = ∑ i, π (p i) (q x)) →
      let D := Submodule.span ℂ (Set.range fun z : G × U => ρ z.1 z.2.val)
      ∃! Q : D →ₗ[ℂ] V, Function.Surjective Q ∧
        (∀ g (x : U) (y : D), y.val = ρ g x.val → Q y = π g (q x)) ∧
        ∀ g (y : D), ∃ z : D, z.val = ρ g y.val ∧ Q z = π g (Q y)) := by
  classical
  intro G B V _ _ _ _ _ _ _ K ρ π U q hKo hKc _ hirr hq hfix hH D
  have mkout : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W) (w : W),
      (∀ k ∈ K, σ k w = w) → ∀ g : G, σ (QuotientGroup.mk g : G ⧸ K).out w = σ g w := by
    intro W _ _ σ w hw g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul K g
    rw [hh, map_mul, Module.End.mul_apply, hw _ h.2]
  have L : ∀ (N : Subgroup K) [Fintype (K ⧸ N)] (a : G), (∀ n ∈ N, a⁻¹ * n.val * a ∈ K) → ∀ x : U,
      ∃ y : U, y.val = ∑ c : K ⧸ N, ρ (c.out.val * a) x.val ∧ q y = ∑ c : K ⧸ N, π (c.out.val * a) (q x) := by
    intro N _ a ha x
    let φ : K ⧸ N → G ⧸ K := fun c => QuotientGroup.mk (c.out.val * a)
    have hφ : ∀ k : K, φ (QuotientGroup.mk k) = QuotientGroup.mk (k.val * a) := by
      intro k
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul N k
      change (QuotientGroup.mk ((QuotientGroup.mk k : K ⧸ N).out.val * a) : G ⧸ K) = _
      rw [hh, QuotientGroup.eq]
      have h1 := K.inv_mem (ha h.1 h.2)
      have e : ((k * h.1 : K).val * a)⁻¹ * (k.val * a) = (a⁻¹ * h.1.val * a)⁻¹ := by
        rw [Subgroup.coe_mul]; group
      rw [e]; exact h1
    let O : Finset (G ⧸ K) := Finset.univ.image φ
    let p : Fin O.card → G := fun i => (O.equivFin.symm i).val.out
    have hp : ∀ i, (QuotientGroup.mk (p i) : G ⧸ K) = (O.equivFin.symm i).val := fun i => Quotient.out_eq' _
    let m : ℕ := (Finset.univ.filter fun c => φ c = φ (QuotientGroup.mk 1)).card
    have hm : ∀ P ∈ O, (Finset.univ.filter fun c => φ c = P).card = m := by
      intro P hP
      obtain ⟨c0, -, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective c0
      have tr : ∀ (l : K) (c c' : K ⧸ N), φ c = φ c' → φ (l • c) = φ (l • c') := by
        intro l c c' h
        obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective c
        obtain ⟨u', rfl⟩ := QuotientGroup.mk_surjective c'
        rw [hφ, hφ, QuotientGroup.eq] at h
        change φ (QuotientGroup.mk (l * u)) = φ (QuotientGroup.mk (l * u'))
        rw [hφ, hφ, QuotientGroup.eq]
        have e : ((l * u : K).val * a)⁻¹ * ((l * u' : K).val * a) = (u.val * a)⁻¹ * (u'.val * a) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul]; group
        rw [e]; exact h
      refine Finset.card_bij' (fun c _ => k⁻¹ • c) (fun c _ => k • c) ?_ ?_ ?_ ?_
      · intro c hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [tr k⁻¹ _ _ (Finset.mem_filter.mp hc).2]
        change φ (QuotientGroup.mk (k⁻¹ * k)) = _
        rw [inv_mul_cancel]
      · intro c hc
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [tr k _ _ (Finset.mem_filter.mp hc).2]
        change φ (QuotientGroup.mk (k * 1)) = _
        rw [mul_one]
      · intro c _; exact smul_inv_smul k c
      · intro c _; exact inv_smul_smul k c
    have cnt : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ G W) (w : W),
        (∀ k ∈ K, σ k w = w) → ∑ c : K ⧸ N, σ (c.out.val * a) w = m • ∑ i, σ (p i) w := by
      intro W _ _ σ w hw
      have e1 : ∀ c : K ⧸ N, σ (c.out.val * a) w = (fun P : G ⧸ K => σ P.out w) (φ c) := fun c =>
        (mkout W σ w hw _).symm
      rw [Finset.sum_congr rfl fun c _ => e1 c, Finset.sum_comp (fun P : G ⧸ K => σ P.out w) φ, Finset.sum_congr rfl fun P hP => by rw [hm P hP],
        ← Finset.smul_sum]
      congr 1
      rw [← Finset.sum_coe_sort]
      exact (Equiv.sum_comp O.equivFin.symm fun P : O => σ P.val.out w).symm
    obtain ⟨y, hy1, hy2⟩ := hH a O.card p (by
      intro z
      rw [DoubleCoset.mem_doubleCoset]
      constructor
      · rintro ⟨k, hk, k', hk', rfl⟩
        have hP : φ (QuotientGroup.mk ⟨k, hk⟩) ∈ O := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        refine ⟨O.equivFin ⟨_, hP⟩, ?_⟩
        rw [← QuotientGroup.eq, hp, Equiv.symm_apply_apply]
        change φ _ = _
        rw [hφ, QuotientGroup.eq]
        have e : (k * a)⁻¹ * (k * a * k') = k' := by group
        exact (congrArg (· ∈ K) e).mpr hk'
      · rintro ⟨i, hi⟩
        rw [← QuotientGroup.eq, hp] at hi
        obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (O.equivFin.symm i).2
        rw [← hc] at hi
        exact ⟨c.out.val, c.out.2, _, QuotientGroup.eq.mp hi, by group⟩) (by
      intro i j h
      rw [← QuotientGroup.eq, hp, hp] at h
      exact O.equivFin.symm.injective (Subtype.ext h)) x
    refine ⟨m • y, ?_, ?_⟩
    · rw [cnt B ρ x.val (fun k hk => (hfix x k hk).1), ← hy1]; rfl
    · rw [cnt V π (q x) (fun k hk => (hfix x k hk).2), ← hy2, map_nsmul]
  have hNf : ∀ A : Finset G, ∃ N : Subgroup K, Finite (K ⧸ N) ∧ ∀ a ∈ A, ∀ n ∈ N, a⁻¹ * n.val * a ∈ K := by
    intro A
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    induction A using Finset.induction_on with
    | empty => exact ⟨⊤, inferInstance, fun a ha => absurd ha (Finset.notMem_empty a)⟩
    | insert b A _ ih =>
      obtain ⟨N, hN, h⟩ := ih
      let Nb : Subgroup K := K.comap ((MulAut.conj b⁻¹).toMonoidHom.comp K.subtype)
      have hNb : ∀ n ∈ Nb, b⁻¹ * n.val * b ∈ K := by
        intro n hn
        have h1 : b⁻¹ * n.val * b⁻¹⁻¹ ∈ K := hn
        rwa [inv_inv] at h1
      have ho : IsOpen (Nb : Set K) := by
        have hc : Continuous fun k : K => b⁻¹ * k.val * b⁻¹⁻¹ := by fun_prop
        exact hKo.preimage hc
      have f1 : Finite (K ⧸ Nb) := Subgroup.quotient_finite_of_isOpen Nb ho
      have f2 : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have f3 : Nb.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      refine ⟨N ⊓ Nb, inferInstance, fun a ha n hn => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hNb n hn.2
      · exact h a ha n hn.1
  let Φ : (G →₀ U) →ₗ[ℂ] B := Finsupp.lsum ℂ fun g => (ρ g).comp U.subtype
  let Ψ : (G →₀ U) →ₗ[ℂ] V := Finsupp.lsum ℂ fun g => (π g).comp q
  have hΦ : ∀ t, Φ t = ∑ g ∈ t.support, ρ g (t g).val := fun t => rfl
  have hΨ : ∀ t, Ψ t = ∑ g ∈ t.support, π g (q (t g)) := fun t => rfl
  have hΦs : ∀ g x, Φ (Finsupp.single g x) = ρ g x.val := fun g x => by
    rw [Finsupp.lsum_single]; rfl
  have hΨs : ∀ g x, Ψ (Finsupp.single g x) = π g (q x) := fun g x => by
    rw [Finsupp.lsum_single]; rfl
  obtain ⟨x0, hx0⟩ : ∃ x, q x ≠ 0 := by
    by_contra h
    push Not at h
    exact hq (LinearMap.ext h)
  have key : ∀ t, Φ t = 0 → Ψ t = 0 := by
    intro t ht
    by_contra hv
    have h1 : q x0 ∈ Submodule.span ℂ (Set.range fun g => π g (Ψ t)) := by rw [hirr _ hv]; trivial
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1
    obtain ⟨N, hN, hNA⟩ := hNf (Finset.image₂ (· * ·) c.support t.support)
    have := Fintype.ofFinite (K ⧸ N)
    have h2 : ∑ e : K ⧸ N, π e.out.val (q x0) = (Fintype.card (K ⧸ N) : ℂ) • q x0 := by
      rw [Finset.sum_congr rfl fun e _ => (hfix x0 _ e.out.2).2, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    have h3 : ∀ h ∈ c.support, ∑ e : K ⧸ N, π e.out.val (π h (Ψ t)) = 0 := by
      intro h hh
      have h4 : ∀ g : t.support, ∃ y : U, y.val = ∑ e : K ⧸ N, ρ (e.out.val * (h * g.val)) (t g.val).val ∧
          q y = ∑ e : K ⧸ N, π (e.out.val * (h * g.val)) (q (t g.val)) := fun g =>
        L N (h * g.val) (hNA _ (Finset.mem_image₂_of_mem hh g.2)) (t g.val)
      choose y hy1 hy2 using h4
      have h5 : ∑ g, y g = 0 := by
        apply Subtype.ext
        change U.subtype (∑ g, y g) = 0
        rw [map_sum]
        change ∑ g, (y g).val = 0
        rw [Finset.sum_congr rfl fun g _ => hy1 g, Finset.sum_comm]
        refine Finset.sum_eq_zero fun e _ => ?_
        have h6 : ∑ g : t.support, ρ (e.out.val * (h * g.val)) (t g.val).val = ρ (e.out.val * h) (Φ t) := by
          rw [hΦ, map_sum, ← Finset.sum_coe_sort t.support (fun g => ρ (e.out.val * h) (ρ g (t g).val))]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Module.End.mul_apply, ← map_mul, mul_assoc]
        rw [h6, ht, map_zero]
      have h7 := congrArg q h5
      rw [map_sum, map_zero, Finset.sum_congr rfl fun g _ => hy2 g, Finset.sum_comm] at h7
      rw [← h7]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hΨ, map_sum, map_sum, ← Finset.sum_coe_sort t.support (fun g => π e.out.val (π h (π g (q (t g)))))]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have h8 : ∑ e : K ⧸ N, π e.out.val (q x0) = 0 := by
      rw [← hc]
      simp only [Finsupp.sum, map_sum, map_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun h hh => ?_
      rw [← Finset.smul_sum, h3 h hh, smul_zero]
    rw [h2] at h8
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hx0) h8
  have hmem : ∀ t, Φ t ∈ D := fun t => by
    rw [hΦ]
    exact D.sum_mem fun g _ => Submodule.subset_span ⟨(g, t g), rfl⟩
  have hex : ∀ y : D, ∃ t, Φ t = y.val := by
    have : D ≤ LinearMap.range Φ := Submodule.span_le.mpr (by
      rintro _ ⟨z, rfl⟩
      exact ⟨Finsupp.single z.1 z.2, hΦs _ _⟩)
    exact fun y => this y.2
  have wd : ∀ t t', Φ t = Φ t' → Ψ t = Ψ t' := fun t t' h => by
    have := key (t - t') (by rw [map_sub, h, sub_self])
    rwa [map_sub, sub_eq_zero] at this
  choose τ hτ using hex
  let Q : D →ₗ[ℂ] V :=
    { toFun := fun y => Ψ (τ y)
      map_add' := fun y y' => by
        rw [← map_add]; apply wd; rw [map_add, hτ, hτ, hτ]; rfl
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← map_smul]; apply wd; rw [map_smul, hτ, hτ]; rfl }
  have hQ : ∀ (y : D) t, Φ t = y.val → Q y = Ψ t := fun y t h => wd _ _ ((hτ y).trans h.symm)
  have hQ2 : ∀ g (x : U) (y : D), y.val = ρ g x.val → Q y = π g (q x) := fun g x y h => by
    rw [hQ y (Finsupp.single g x) (by rw [hΦs, h]), hΨs]
  refine ⟨Q, ⟨?_, hQ2, ?_⟩, ?_⟩
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hirr _ hx0, Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨Φ (Finsupp.single g x0), hmem _⟩, hQ2 g x0 _ (hΦs g x0)⟩
  · intro g y
    have h1 : ∀ t, ∃ t', Φ t' = ρ g (Φ t) ∧ Ψ t' = π g (Ψ t) := by
      intro t
      induction t using Finsupp.induction_linear with
      | zero => exact ⟨0, by simp only [map_zero], by simp only [map_zero]⟩
      | add t1 t2 h1 h2 =>
        obtain ⟨s1, a1, b1⟩ := h1
        obtain ⟨s2, a2, b2⟩ := h2
        exact ⟨s1 + s2, by simp only [map_add, a1, a2], by simp only [map_add, b1, b2]⟩
      | single h x =>
        refine ⟨Finsupp.single (g * h) x, ?_, ?_⟩
        · rw [hΦs, hΦs, map_mul, Module.End.mul_apply]
        · rw [hΨs, hΨs, map_mul, Module.End.mul_apply]
    obtain ⟨t', a1, b1⟩ := h1 (τ y)
    refine ⟨⟨Φ t', hmem _⟩, by rw [← hτ y]; exact a1, ?_⟩
    rw [hQ _ t' rfl, b1, hQ y (τ y) (hτ y)]
  · rintro Q' ⟨-, h2, -⟩
    have h3 : ∀ t, ∀ y : D, y.val = Φ t → Q' y = Ψ t := by
      intro t
      induction t using Finsupp.induction_linear with
      | zero =>
        intro y hy
        have : y = 0 := Subtype.ext (by rw [hy, map_zero]; rfl)
        rw [this, map_zero, map_zero]
      | add t1 t2 h1 h2 =>
        intro y hy
        have : y = ⟨Φ t1, hmem _⟩ + ⟨Φ t2, hmem _⟩ := Subtype.ext (by rw [hy, map_add]; rfl)
        rw [this, map_add, h1 _ rfl, h2 _ rfl, map_add]
      | single h x =>
        intro y hy
        rw [h2 h x y (by rw [hy, hΦs]), hΨs]
    ext y
    rw [h3 (τ y) y (hτ y).symm, hQ y (τ y) (hτ y)]
