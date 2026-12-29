import Mathlib

theorem Conjectures.LanglandsBridges.V213Part4FramedHeckeChartsInBothDirections : (by
  classical
  exact
    (∀ (A : Type) [Group A] (K : Subgroup A)
      (τ w : A), w ∈ K →
      let cell := fun t x : A => ∃ a ∈ K, ∃ b ∈ K, x = a * t * b
      ∀ x : A, (cell τ x ↔ cell (w * τ⁻¹ * w⁻¹) x⁻¹)) ∧
    (∀ (I V : Type) [Fintype I] [AddCommGroup V]
      (root : I → V) (op : V ≃+ V) (σ : Equiv.Perm I),
      let le := fun x y : V => ∃ d : I → ℕ, y-x = ∑ i, d i • root i
      (∀ i, op (root i) = root (σ i)) →
      ∀ x y, (le x y ↔ le (op x) (op y))) ∧
    (∀ (K B P X H : Type) [Group K] [MulAction K P] [MulAction K X]
      (base : P → B) (s : B → P) (glue : P → X → H) (out : H → B),
      (∀ b, base (s b) = b) →
      (∀ k : K, ∀ p, base (k • p) = base p) →
      (∀ p q, base p = base q → ∃! k : K, k • p = q) →
      (∀ z, ∃ p x, glue p x = z) →
      (∀ p x, out (glue p x) = base p) →
      (∀ p x q y, (glue p x = glue q y ↔ ∃ k : K, k • p = q ∧ k • x = y)) →
      ∃! e : H ≃ B × X,
        (∀ b x, e (glue (s b) x) = (b,x)) ∧
        (∀ p x, (e (glue p x)).1 = base p) ∧
        (∀ b x (k : K), e (glue (k • s b) x) = (b,k⁻¹ • x)) ∧
        (∀ z, out z = (e z).1) ∧
        (∀ (D : Type) (u : B × X → D) (v : H → D),
          (∀ b x, v (glue (s b) x) = u (b,x)) →
          ∀ z, v z = u (e z))) ∧
    ∀ (K K' B B' L L' X X' Y Y' T T' : Type)
      [Group K] [Group K'] [MulAction K X] [MulAction K' X']
      (jet : K' →* K) (rb : B' → B) (rl : L' → L)
      (rx : X' → X) (ry : Y' → Y) (rt : T' → T)
      (o : X) (o' : X')
      (glue : B → L → X → T) (glue' : B' → L' → X' → T')
      (chart : Y → T) (chart' : Y' → T'),
      Function.Surjective jet → Function.Surjective rl →
      rx o' = o → (∀ k x, rx (k • x) = jet k • rx x) →
      (∀ b l x, rt (glue' b l x) = glue (rb b) (rl l) (rx x)) →
      (∀ t y, rt t = chart y → ∃ y', ry y' = y ∧ chart' y' = t) →
      ∀ (b : B') (l : L) (x : X) (y : Y),
        glue (rb b) l x = chart y → x ∈ MulAction.orbit K o →
        ∃ (l' : L') (x' : X') (y' : Y'),
          rl l' = l ∧ rx x' = x ∧ ry y' = y ∧
          x' ∈ MulAction.orbit K' o' ∧ glue' b l' x' = chart' y') := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro A _ K τ w hw cell x
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      refine ⟨b⁻¹*w⁻¹,K.mul_mem (K.inv_mem hb) (K.inv_mem hw),w*a⁻¹,
        K.mul_mem hw (K.inv_mem ha),?_⟩
      group
    · rintro ⟨a,ha,b,hb,h⟩
      refine ⟨b⁻¹*w,K.mul_mem (K.inv_mem hb) hw,w⁻¹*a⁻¹,
        K.mul_mem (K.inv_mem hw) (K.inv_mem ha),?_⟩
      rw [← inv_inv x,h]
      group
  · intro I V _ _ root op σ le hop x y
    constructor
    · rintro ⟨d,hd⟩
      refine ⟨fun i => d (σ.symm i),?_⟩
      rw [← map_sub,hd,map_sum,← Equiv.sum_comp σ (fun i => d (σ.symm i) • root i)]
      simp [hop]
    · rintro ⟨d,hd⟩
      refine ⟨fun i => d (σ i),op.injective ?_⟩
      rw [map_sub,hd,map_sum,← Equiv.sum_comp σ (fun i => d i • root i)]
      simp [hop]
  · intro K B P X H _ _ _ base s glue out hs _ hfree hsur hout he
    let f : B × X → H := fun z => glue (s z.1) z.2
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨b,x⟩ ⟨c,y⟩ h
        change glue (s b) x = glue (s c) y at h
        have hbc : b = c := by simpa only [hout,hs] using congrArg out h
        subst c
        obtain ⟨k,hk,hxy⟩ := (he _ _ _ _).mp h
        have hk1 : k = 1 := (hfree (s b) (s b) rfl).unique hk (one_smul K _)
        rw [hk1,one_smul] at hxy
        rw [hxy]
      · intro z
        obtain ⟨p,x,rfl⟩ := hsur z
        obtain ⟨k,hk,_⟩ := hfree (s (base p)) p (hs _)
        exact ⟨(base p,k⁻¹ • x),(he _ _ _ _).mpr ⟨k,hk,smul_inv_smul k x⟩⟩
    let e := (Equiv.ofBijective f hf).symm
    have hsec (b : B) (x : X) : e (glue (s b) x) = (b,x) := e.apply_symm_apply (b,x)
    have ho (z : H) : out z = (e z).1 := by
      obtain ⟨⟨b,x⟩,rfl⟩ := hf.2 z
      change out (glue (s b) x) = (e (glue (s b) x)).1
      rw [hout,hs,hsec]
    refine ⟨e,⟨hsec,?_,?_,ho,?_⟩,?_⟩
    · intro p x
      rw [← ho,hout]
    · intro b x k
      rw [(he _ _ (s b) (k⁻¹ • x)).mpr ⟨k⁻¹,inv_smul_smul k (s b),rfl⟩,hsec]
    · intro D u v hv z
      obtain ⟨⟨b,x⟩,rfl⟩ := hf.2 z
      change v (glue (s b) x) = u (e (glue (s b) x))
      rw [hv,hsec]
    · intro e' he'
      apply Equiv.ext
      intro z
      obtain ⟨⟨b,x⟩,rfl⟩ := hf.2 z
      exact (he'.1 b x).trans (hsec b x).symm
  · intro K K' B B' L L' X X' Y Y' T T' _ _ _ _ jet rb rl rx ry rt o o'
      glue glue' chart chart' hj hl ho hact hglue hchart b l x y he hx
    obtain ⟨k,rfl⟩ := hx
    obtain ⟨k',rfl⟩ := hj k
    obtain ⟨l',rfl⟩ := hl l
    have h : rt (glue' b l' (k' • o')) = chart y := by rw [hglue,hact,ho,he]
    obtain ⟨y',hy,hy'⟩ := hchart _ y h
    exact ⟨l',k' • o',y',rfl,by rw [hact,ho],hy,⟨k',rfl⟩,hy'.symm⟩
