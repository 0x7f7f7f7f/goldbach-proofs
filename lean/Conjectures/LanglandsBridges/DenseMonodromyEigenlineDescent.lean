import Mathlib

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.DenseMonodromyEigenlineDescent : (by
  classical
  exact
    ∀ (k P G L L' B E : Type*) [Field k] [TopologicalSpace k]
      [IsTopologicalRing k] [T2Space k] [Group P] [Group G] [TopologicalSpace P]
      [Group L] [Group L'] [TopologicalSpace L] [T2Space L]
      (σ : k ≃+* ℂ) (e : L ≃* L') (j : G →* P) (r : P →* L)
      (n : ℕ) (A : L →* Matrix (Fin n) (Fin n) k)
      (D : L' →* Matrix (Fin n) (Fin n) ℂ)
      (b : B → G →* L') (a : E → P →* L) (realize : E → B)
      (w : B → ℕ) (v : E → ℕ),
      let s := e.toMonoidHom.comp (r.comp j)
      let noTrivial := ∀ U : Submodule ℂ (Fin n → ℂ),
        ((∀ g x, (x ∈ U → (D (s g)).mulVec x ∈ U)) →
          ∀ f : (Fin n → ℂ) →ₗ[ℂ] ℂ,
            ((∀ g x, (x ∈ U → f ((D (s g)).mulVec x) = f x)) →
              ∀ x, (x ∈ U → f x = 0)))
      DenseRange j → Continuous r →
      (∀ i l, Continuous (fun p => A (r p) i l)) →
      (∀ x i l, D (e x) i l = σ (A x i l)) →
      (∃ (S : Finset P) (c : P → k), S.card ≤ n ^ 2 + 1 ∧
        (∑ p ∈ S, c p) = 1 ∧ (∑ p ∈ S, c p • A (r p)) = 0) →
      (noTrivial → ∃ x, b x = s ∧ w x = 1) →
      (∀ x, (b x = s → ∃ y, realize y = x)) →
      (∀ y, Continuous (a y) ∧ b (realize y) = e.toMonoidHom.comp ((a y).comp j) ∧
        v y = w (realize y)) →
      (∃ (S : Finset G) (c : G → k), S.card ≤ n ^ 2 + 1 ∧
        (∑ g ∈ S, c g) = 1 ∧ (∑ g ∈ S, c g • A (r (j g))) = 0) ∧
      noTrivial ∧ (∃ y, a y = r ∧ v y = 1)) := by
  classical
  intro k P G L L' B E _ _ _ _ _ _ _ _ _ _ _ σ e j r n A D b a realize w v
    s noTrivial hj hr hA hD hP hBetti hlift hcompare
  let u : P → Option (Fin n × Fin n) → k := fun p i =>
    match i with
    | none => 1
    | some il => A (r p) il.1 il.2
  let x₀ : Option (Fin n × Fin n) → k := fun i =>
    match i with
    | none => 1
    | some _ => 0
  let z : G → Option (Fin n × Fin n) → k := fun g => u (j g)
  have hu : Continuous u := by
    apply continuous_pi
    rintro (_ | ⟨i,l⟩)
    · exact continuous_const
    · exact hA i l
  have hspan (p : P) : u p ∈ Submodule.span k (Set.range z) := by
    by_contra h
    obtain ⟨f,hne,hker⟩ := Submodule.exists_le_ker_of_notMem h
    have hz (g : G) : f (z g) = 0 :=
      hker (Submodule.subset_span (Set.mem_range_self g))
    have heq : (fun q => f (u q)) = (fun _ : P => (0:k)) :=
      hj.equalizer (f.continuous_on_pi.comp hu) continuous_const (funext hz)
    exact hne (congrFun heq p)
  have hx : x₀ ∈ Submodule.span k (Set.range z) := by
    obtain ⟨S,c,_,hc,hM⟩ := hP
    have hsum : (∑ p ∈ S, c p • u p) = x₀ := by
      funext i
      rw [Finset.sum_apply (M := fun _ => k)]
      rcases i with _ | ⟨i,l⟩
      · simpa only [Pi.smul_apply, u, x₀, smul_eq_mul, mul_one] using hc
      · have hm := congrArg (fun M : Matrix (Fin n) (Fin n) k => M i l) hM
        simpa only [Pi.smul_apply, u, x₀, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.zero_apply] using hm
    rw [← hsum]
    exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (hspan p))
  obtain ⟨d,hd,hsupp,hds⟩ :=
    Submodule.mem_span_set_iff_exists_finsupp_le_finrank.mp hx
  let pick := Function.invFun z
  have hp (x) (hx' : x ∈ d.support) : z (pick x) = x :=
    Function.invFun_eq (hsupp hx')
  have hi : Set.InjOn pick (d.support : Set (Option (Fin n × Fin n) → k)) := by
    intro x hx' y hy' hxy
    exact (hp x hx').symm.trans ((congrArg z hxy).trans (hp y hy'))
  let S := d.support.image pick
  let c : G → k := fun g => d (z g)
  have hcard : S.card ≤ n^2+1 := by
    apply Finset.card_image_le.trans
    apply hd.trans
    apply (Submodule.finrank_le _).trans
    simp [Fintype.card_option, Fintype.card_prod, pow_two]
  have hsum : (∑ g ∈ S, c g • z g) = x₀ := by
    unfold S c
    rw [Finset.sum_image hi]
    exact (Finset.sum_congr rfl (fun x hx' => by rw [hp x hx'])).trans hds
  have hone : (∑ g ∈ S, c g) = 1 := by
    have hv := congrFun hsum none
    rw [Finset.sum_apply (M := fun _ => k)] at hv
    simpa only [Pi.smul_apply, z, u, x₀, smul_eq_mul, mul_one] using hv
  have hzero : (∑ g ∈ S, c g • A (r (j g))) = 0 := by
    ext i l
    have hv := congrFun hsum (some (i,l))
    rw [Finset.sum_apply (M := fun _ => k)] at hv
    simpa only [Pi.smul_apply, z, u, x₀, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.zero_apply] using hv
  refine ⟨⟨S,c,hcard,hone,hzero⟩, ?_⟩
  have hcomplex : (∑ g ∈ S, σ (c g) • D (s g)) = 0 := by
    ext i l
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) k => σ (M i l)) hzero
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      map_sum, map_mul, map_zero, s, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hD] using hm
  have hnt : noTrivial := by
    intro U _ f hinv x hx'
    have hv := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => f (M.mulVec x)) hcomplex
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, map_zero,
      map_sum, map_smul, hinv _ x hx'] at hv
    rw [← Finset.sum_smul, ← map_sum, hone, map_one, one_smul] at hv
    exact hv
  obtain ⟨x,hb,hw⟩ := hBetti hnt
  obtain ⟨y,hy⟩ := hlift x hb
  obtain ⟨ha,hb',hv⟩ := hcompare y
  rw [hy,hb] at hb'
  have heq : (a y : P → L) = (r : P → L) := by
    apply hj.equalizer ha hr
    funext g
    exact e.injective (DFunLike.congr_fun hb'.symm g)
  exact ⟨hnt,y,DFunLike.ext' heq,hv.trans ((congrArg w hy).trans hw)⟩
