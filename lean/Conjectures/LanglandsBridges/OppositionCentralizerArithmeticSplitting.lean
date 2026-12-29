import Mathlib

theorem Conjectures.LanglandsBridges.OppositionCentralizerArithmeticSplitting : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (D K : Type) [Group D] [Group K]
      (A : Rˣ →* D) (β : D →* K) (π : D →* Rˣ)
      (M : Type) (s : M → Bool) (T : M → (D ≃* D))
      (g : D ≃* D) (h : K ≃* K) (σ : Equiv.Perm M) (η : Bool)
      (Z : Subgroup D),
      let act := fun (b : Bool) (x : Rˣ) => if b then x⁻¹ else x
      Function.Injective A →
      (∀ d, (β d = 1 ↔ ∃ x, A x = d)) →
      (∀ x d, Commute (A x) d) →
      (∀ x, π (A x) = x ^ 3) →
      (∃ i, s i = true) →
      (∀ i x, T i (A x) = A (act (s i) x)) →
      (∀ i d, π (T i d) = act (s i) (π d)) →
      (∀ d, (d ∈ Z ↔ ∀ i, T i d = d)) →
      (∀ i d, g (T i d) = T (σ i) (g d)) →
      (∀ d, β (g d) = h (β d)) →
      (∀ d, π (g d) = act η (π d)) →
      let Y := Z.map β
      let U := rootsOfUnity 2 R
      (∀ z : ↥Z, (π z.val) ^ 2 = 1) ∧
      (∀ d : D, (d ∈ Z ∧ β d = 1 ↔ ∃ u : ↥U, A u.val = d)) ∧
      (∀ y : ↥Y, ∃! z : ↥Z, β z.val = y.val ∧ π z.val = 1) ∧
      ∃ f : ↥Z ≃* (↥Y × ↥U),
        (∀ z, (f z).1.val = β z.val ∧ (f z).2.val = π z.val) ∧
        (∀ z, ∃ z' : ↥Z, z'.val = g z.val ∧
          (f z').1.val = h (f z).1.val ∧ (f z').2 = (f z).2) ∧
        ((∃ i, g = T i) →
          (∀ z : ↥Z, g z.val = z.val) ∧ (∀ y : ↥Y, h y.val = y.val))) := by
  classical
  intro R _ D K _ _ A β π M s T g h σ η Z act hA hβ _ hπ hs ht hp hz hσ hb hg Y U
  obtain ⟨i₀,hi⟩ := hs
  have hiπ (z : Z) : (π z.val)⁻¹ = π z.val := by
    have e := hp i₀ z.val
    rw [(hz _).mp z.property i₀, hi] at e
    exact e.symm
  have hsquare (z : Z) : (π z.val)^2 = 1 := by
    rw [sq]
    exact (congrArg (fun y => y * π z.val) (hiπ z).symm).trans (inv_mul_cancel _)
  have fix (u : U) : A u.val ∈ Z := by
    apply (hz _).mpr
    intro i
    rw [ht]
    have hiu : u.val⁻¹ = u.val := by
      apply inv_eq_of_mul_eq_one_right
      exact (sq u.val).symm.trans ((mem_rootsOfUnity 2 _).mp u.property)
    simp [act,hiu]
  have pa (u : U) : π (A u.val) = u.val := by
    rw [hπ, pow_succ, (mem_rootsOfUnity 2 _).mp u.property, one_mul]
  have ba (x : Rˣ) : β (A x) = 1 := (hβ _).mpr ⟨x,rfl⟩
  have ker (d : D) : d ∈ Z ∧ β d = 1 ↔ ∃ u : U, A u.val = d := by
    constructor
    · rintro ⟨hd,hk⟩
      obtain ⟨x,rfl⟩ := (hβ d).mp hk
      have hx := hA ((ht i₀ x).symm.trans ((hz _).mp hd i₀))
      rw [hi] at hx
      change x⁻¹ = x at hx
      refine ⟨⟨x,(mem_rootsOfUnity 2 x).mpr ?_⟩,rfl⟩
      rw [sq]
      exact (congrArg (fun y => y * x) hx.symm).trans (inv_mul_cancel x)
    · rintro ⟨u,rfl⟩
      exact ⟨fix u,ba _⟩
  let φ : Z →* Y × U :=
    { toFun := fun z => (⟨β z.val,⟨z.val,z.property,rfl⟩⟩,
        ⟨π z.val,(mem_rootsOfUnity 2 _).mpr (hsquare z)⟩)
      map_one' := Prod.ext (Subtype.ext β.map_one) (Subtype.ext π.map_one)
      map_mul' := fun x y => Prod.ext (Subtype.ext (β.map_mul x.val y.val))
        (Subtype.ext (π.map_mul x.val y.val)) }
  have inj : Function.Injective φ := by
    intro z z' e
    have h1 : β z.val = β z'.val := congrArg (fun p : Y × U => p.1.val) e
    have h2 : π z.val = π z'.val := congrArg (fun p : Y × U => p.2.val) e
    have hh : β (z.val / z'.val) = 1 := by rw [map_div,h1,div_eq_one.mpr rfl]
    obtain ⟨u,hu⟩ := (ker _).mp ⟨Z.div_mem z.property z'.property,hh⟩
    have h3 : u.val = 1 := by rw [← pa u,hu,map_div,h2,div_eq_one.mpr rfl]
    apply Subtype.ext
    apply div_eq_one.mp
    rw [← hu,h3,map_one]
  have sur : Function.Surjective φ := by
    rintro ⟨y,u⟩
    obtain ⟨z,hz',hy⟩ := y.property
    let v : U := ⟨π z,(mem_rootsOfUnity 2 _).mpr (hsquare ⟨z,hz'⟩)⟩
    refine ⟨⟨z * A (v⁻¹ * u).val,Z.mul_mem hz' (fix _)⟩,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change β (z * A (v⁻¹ * u).val) = y.val
      rw [map_mul,ba,mul_one,hy]
    · change π (z * A (v⁻¹ * u).val) = u.val
      rw [map_mul,pa]
      exact mul_inv_cancel_left (π z) u.val
  let f := MulEquiv.ofBijective φ ⟨inj,sur⟩
  refine ⟨hsquare,ker,?_,f,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · intro y
    obtain ⟨z,hz'⟩ := sur (y,1)
    refine ⟨z,⟨congrArg (fun p : Y × U => p.1.val) hz',congrArg (fun p : Y × U => p.2.val) hz'⟩,?_⟩
    rintro z' ⟨h1,h2⟩
    exact inj ((show φ z' = (y,1) from Prod.ext (Subtype.ext h1) (Subtype.ext h2)).trans hz'.symm)
  · intro z
    have hgz : g z.val ∈ Z := by
      apply (hz _).mpr
      intro i
      obtain ⟨j,rfl⟩ := σ.surjective i
      rw [← hσ,(hz _).mp z.property j]
    refine ⟨⟨g z.val,hgz⟩,rfl,hb _,Subtype.ext ?_⟩
    change π (g z.val) = π z.val
    rw [hg]
    simp [act,hiπ z]
  · rintro ⟨i,rfl⟩
    refine ⟨fun z => (hz _).mp z.property i,?_⟩
    intro y
    obtain ⟨z,hz',hy⟩ := y.property
    rw [← hy,← hb,(hz _).mp hz' i]
