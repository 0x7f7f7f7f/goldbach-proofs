import Mathlib

theorem Conjectures.LanglandsBridges.CompactInductionLaurentAction : (by
  classical
  exact
    ∀ (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (P C K : Subgroup G) (τ : Representation ℂ P V) (d : ℕ)
      (h : P →* Multiplicative (Fin d → ℤ))
      (A : (Multiplicative (Fin d → ℤ) →* ℂˣ) → Submodule ℂ (G → V)),
      K ≤ C → (∃ S : Finset G, ∀ c ∈ C, ∃ s ∈ S, s ∈ C ∧ s⁻¹ * c ∈ K) →
      (∀ x : G, ∃ p : P, ∃ c : C, x = p.val * c.val) →
      (∀ p : P, p.val ∈ C → h p = 1) →
      (∀ χ f, Iff (f ∈ A χ)
        ((∀ p : P, ∀ x, f (p.val * x) = (χ (h p)).val • τ p (f x)) ∧
          ∀ x, ∀ k ∈ K, f (x*k) = f x)) →
      ∃ E : ∀ χ, A 1 ≃ₗ[ℂ] A χ,
        (∀ χ f c, c ∈ C → (E χ f).val c = f.val c) ∧
        ∀ (n : ℕ) (g : Fin n → G) (w : Fin n → ℂ),
          (∀ k ∈ K, ∃ σ : Equiv.Perm (Fin n), ∀ i,
            w (σ i) = w i ∧ (g (σ i))⁻¹ * k * g i ∈ K) →
          ∃ T : (Multiplicative (Fin d → ℤ)) →₀ Module.End ℂ (A 1),
            ∀ χ f x, (E χ (T.sum (fun m B => (χ m).val • B f))).val x =
              ∑ i, w i • (E χ f).val (x * g i)) := by
  classical
  intro G V _ _ _ P C K τ d h A hk hs hx hc ha
  obtain ⟨S,hS⟩ := hs
  choose p c he using hx
  let M := Multiplicative (Fin d → ℤ)
  let D := fun x => h (p x)
  have hd (u : P) (z : G) (hz : z ∈ C) : D (u.val*z) = h u := by
    let x := u.val*z
    have hh : (u⁻¹*p x).val ∈ C := by
      have e : (u⁻¹*p x).val = z * (c x).val⁻¹ := by
        change u.val⁻¹ * (p x).val = _
        rw [show (p x).val = x * (c x).val⁻¹ by rw [eq_mul_inv_iff_mul_eq];exact (he x).symm]
        unfold x
        group
      rw [e]; exact C.mul_mem hz (C.inv_mem (c x).property)
    have e := hc _ hh
    rw [map_mul,map_inv,inv_mul_eq_one] at e
    exact e.symm
  have dl (u : P) (x) : D (u.val*x) = h u * D x := by
    conv_lhs => rw [he x,← mul_assoc]
    exact (hd (u*p x) _ (c x).property).trans (map_mul _ _ _)
  have dr (x k) (hkc : k ∈ K) : D (x*k) = D x := by
    conv_lhs => rw [he x,mul_assoc]
    exact hd _ _ (C.mul_mem (c x).property (hk hkc))
  have mem (χ : M →* ℂˣ) (f : A 1) : (fun x => (χ (D x)).val • f.val x) ∈ A χ := by
    obtain ⟨h1,h2⟩ := (ha _ _).mp f.property
    apply (ha _ _).mpr
    constructor
    · intro u x; simp [dl,map_mul,h1,mul_smul]
    · intro x k h;rw [dr x k h,h2 x k h]
  let E : ∀ χ, A 1 ≃ₗ[ℂ] A χ := fun χ =>
    { toFun := fun f => ⟨_,mem χ f⟩
      invFun := fun f => ⟨fun x => (χ (D x)).val⁻¹ • f.val x,by
        obtain ⟨h1,h2⟩ := (ha _ _).mp f.property
        apply (ha _ _).mpr
        constructor
        · intro u x; simp [dl,map_mul,h1,← mul_smul,mul_assoc]
        · intro x k h;rw [dr x k h,h2 x k h]⟩
      left_inv := by intro f;ext x;simp [← mul_smul]
      right_inv := by intro f;ext x;simp [← mul_smul]
      map_add' := by intros;ext x;simp [smul_add]
      map_smul' := by intros;ext x;simp;exact smul_comm _ _ _ }
  refine ⟨E,?_,?_⟩
  · intro χ f z hz
    have e : D z = 1 := by simpa using hd 1 z hz
    change (χ (D z)).val • f.val z = _
    simp [e]
  intro n g w hw
  let m := fun x i => (D x)⁻¹ * D (x*g i)
  let L := (S ×ˢ Finset.univ).image fun t : G × Fin n => m t.1 t.2
  have perm (x k) (hk' : k ∈ K) : ∃ σ : Equiv.Perm (Fin n), ∀ i, w (σ i) = w i ∧
      m (x*k) i = m x (σ i) ∧ ∀ f : A 1, f.val (x*k*g i) = f.val (x*g (σ i)) := by
    obtain ⟨σ,hσ⟩ := hw k hk'
    refine ⟨σ,fun i => ?_⟩
    obtain ⟨e,hk''⟩ := hσ i
    have eq : x*k*g i = x*g (σ i)*((g (σ i))⁻¹*k*g i) := by group
    exact ⟨e,by unfold m;rw [dr x k hk',eq,dr _ _ hk''],fun f => by rw [eq,((ha _ _).mp f.property).2 _ _ hk'']⟩
  have ml (u : P) x i : m (u.val*x) i = m x i := by
    unfold m; rw [mul_assoc,dl,dl,mul_inv_rev];group
  have hm (x) (i) : m x i ∈ L := by
    obtain ⟨u,z,rfl⟩ : ∃ u : P, ∃ z : C, x = u.val * z.val := ⟨_,_,he x⟩
    obtain ⟨s,hs,_,hk'⟩ := hS _ z.property
    obtain ⟨σ,hσ⟩ := perm s _ hk'
    rw [ml]
    exact Finset.mem_image.mpr ⟨(s,σ i),Finset.mem_product.mpr ⟨hs,Finset.mem_univ _⟩,by simpa using (hσ i).2.1.symm⟩
  let B (t : M) : Module.End ℂ (A 1) :=
    { toFun := fun f => ⟨fun x => ∑ i, if m x i = t then w i • f.val (x*g i) else 0,by
        obtain ⟨h1,_⟩ := (ha _ _).mp f.property
        apply (ha _ _).mpr
        constructor
        · intro u x; simp [ml,mul_assoc,h1,map_sum,apply_ite]
        · intro x k hk'
          obtain ⟨σ,hσ⟩ := perm x k hk'
          apply Fintype.sum_equiv σ
          intro i
          rw [(hσ i).1,(hσ i).2.1,(hσ i).2.2 f]⟩
      map_add' := by intros;ext x;simp [smul_add,ite_add_ite,← Finset.sum_add_distrib]
      map_smul' := by intros;ext x;simp [Finset.smul_sum,smul_ite];apply Finset.sum_congr rfl;intro i _;split;exact smul_comm _ _ _;rfl }
  refine ⟨∑ t ∈ L, Finsupp.single t (B t),fun χ f x => ?_⟩
  let F : M → Module.End ℂ (A 1) →ₗ[ℂ] A 1 := fun t => (χ t).val • LinearMap.applyₗ (R := ℂ) f
  have eq : (∑ t ∈ L, Finsupp.single t (B t)).sum (fun t b => (χ t).val • b f) = ∑ t ∈ L, (χ t).val • B t f := by
    change Finsupp.lsum ℂ F _ = _
    rw [map_sum]
    simp [F]
  rw [eq]
  change (χ (D x)).val • (∑ t ∈ L, (χ t).val • B t f).val x = ∑ i, w i • (χ (D (x*g i))).val • f.val (x*g i)
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,B,LinearMap.coe_mk,AddHom.coe_mk,Finset.smul_sum,smul_ite,smul_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_ite_eq,if_pos (hm x i)]
  rw [← mul_smul,← Units.val_mul,← map_mul,show D x * m x i = D (x*g i) by simp [m],smul_comm]
