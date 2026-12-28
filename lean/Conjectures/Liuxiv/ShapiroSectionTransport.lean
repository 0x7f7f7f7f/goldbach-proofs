import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.Liuxiv.ShapiroSectionTransport : (∀ (Γ Δ D : Type) [Group Γ] [Group Δ] [Group D]
  (p : Γ →* Δ) (H : Subgroup Δ),
  Function.Surjective p →
  let X := Δ ⧸ H
  let o : X := (1 : Δ)
  ∀ (α : Δ →* MulAut (X → D)) (β : H →* MulAut D),
    (∀ (d : Δ) (x : X) (f g : X → D), f x = g x → α d f (d • x) = α d g (d • x)) →
    (∀ (h : H) (f : X → D), α h.val f o = β h (f o)) →
    let A := {s : Γ →* SemidirectProduct (X → D) Δ α // ∀ γ, (s γ).right = p γ}
    let C := {t : H.comap p →* SemidirectProduct D H β //
      ∀ γ, (t γ).right = p.subgroupComap H γ}
    let P := fun s t : A => {f : X → D // ∀ γ,
      SemidirectProduct.inl (φ := α) f * s.val γ = t.val γ * SemidirectProduct.inl (φ := α) f}
    let Q := fun s t : C => {b : D // ∀ γ,
      SemidirectProduct.inl (φ := β) b * s.val γ = t.val γ * SemidirectProduct.inl (φ := β) b}
    ∃ R : A → C, (∀ (s : A) (γ : H.comap p), ((R s).val γ).left = (s.val γ.val).left o) ∧
      Function.Surjective R ∧
      ∀ s t : A, ∃ e : P s t ≃ Q (R s) (R t), ∀ f, (e f).val = f.val o) := by
  classical
  intro Γ Δ D _ _ _ p H hp X o α β hl he A C P Q
  let q := p.subgroupComap H
  have hc (s : A) (g h : Γ) :
      (s.val (g*h)).left = (s.val g).left * α (p g) (s.val h).left := by
    rw [map_mul, SemidirectProduct.mul_left, s.property]
  have he' (h : H.comap p) (f : X → D) : α (p h.val) f o = β (q h) (f o) :=
    he (q h) f
  let R : A → C := fun s =>
    ⟨{ toFun := fun h => ⟨(s.val h.val).left o, q h⟩
       map_one' := by apply SemidirectProduct.ext <;> simp
       map_mul' := by
         intro g h
         apply SemidirectProduct.ext
         · change (s.val (g.val*h.val)).left o = (s.val g.val).left o * β (q g) ((s.val h.val).left o)
           rw [hc, Pi.mul_apply, he']
         · exact map_mul q g h }, fun _ => rfl⟩
  have hand (x : X) : ∃ g : Γ, p g • o = x ∧ (x = o → g = 1) := by
    by_cases h : x = o
    · exact ⟨1, by rw [map_one,one_smul,h], fun _ => rfl⟩
    obtain ⟨d,hd⟩ := QuotientGroup.mk_surjective (s := H) x
    obtain ⟨g,hg⟩ := hp d
    refine ⟨g, ?_, fun h' => (h h').elim⟩
    rw [hg]
    change (↑(d * 1) : Δ ⧸ H) = x
    rw [mul_one]
    exact hd
  choose r hr hr' using hand
  have hro := hr' o rfl
  have fix (g : H.comap p) : p g.val • o = o := by
    change (↑(p g.val * 1) : Δ ⧸ H) = (↑(1 : Δ) : Δ ⧸ H)
    rw [mul_one,eq_comm,QuotientGroup.eq,inv_one,one_mul]
    exact g.property
  let c (g : Γ) (x : X) : H.comap p :=
    ⟨(r (p g • x))⁻¹ * g * r x, by
      change p _ ∈ H
      rw [mul_assoc,map_mul,map_inv,map_mul]
      apply QuotientGroup.eq.mp
      have ho (d : Δ) : (↑d : Δ ⧸ H) = d • o := by
        change (↑d : Δ ⧸ H) = (↑(d * 1) : Δ ⧸ H)
        rw [mul_one]
      rw [ho,ho,hr,mul_smul,hr]⟩
  have hcr (g : Γ) (x : X) : r (p g • x) * (c g x).val = g * r x := by
    simp [c, ← mul_assoc]
  refine ⟨R, fun _ _ => rfl, ?_, ?_⟩
  · intro t
    let U (x : X) (b : D) := α (p (r x)) (fun _ => b) x
    let F (g : Γ) (y : X) := U y (t.val (c g ((p g)⁻¹ • y))).left
    have hs (g : Γ) (x : X) : F g (p g • x) = U (p g • x) (t.val (c g x)).left := by
      simp only [F, inv_smul_smul]
    have ha (g : Γ) (x : X) (b : D) (f : X → D) (hf : f x = U x b) :
        α (p g) f (p g • x) = U (p g • x) (β (q (c g x)) b) := by
      have e := hl (p g) x f (α (p (r x)) (fun _ => b)) hf
      rw [e, ← MulAut.mul_apply, ← map_mul, ← map_mul, ← hcr, map_mul p, map_mul α, MulAut.mul_apply]
      unfold U
      simpa only [hr] using hl (p (r (p g • x))) o (α (p (c g x).val) (fun _ => b)) (fun _ => β (q (c g x)) b) (he' (c g x) (fun _ => b))
    have hmul (g h : Γ) : F (g*h) = F g * α (p g) (F h) := by
      funext y
      obtain ⟨x,rfl⟩ : ∃ x : X, p (g*h) • x = y := ⟨_, smul_inv_smul (p (g*h)) y⟩
      have hcc : c (g*h) x = c g (p h • x) * c h x := by
        apply Subtype.ext
        apply mul_left_cancel (a := r (p (g*h) • x))
        rw [hcr, Subgroup.coe_mul, map_mul, mul_smul, ← mul_assoc, hcr, mul_assoc, mul_assoc, hcr]
      rw [hs, hcc, map_mul t.val, SemidirectProduct.mul_left, t.property, map_mul p, mul_smul,
        Pi.mul_apply, hs, ha g (p h • x) _ _ (hs h x)]
      unfold U q
      exact congrFun (map_mul (α (p (r (p g • p h • x)))) (fun _ => (t.val (c g (p h • x))).left) (fun _ => β (p.subgroupComap H (c g (p h • x))) (t.val (c h x)).left)) _
    let s : A := ⟨{ toFun := fun g => ⟨F g, p g⟩
                    map_one' := by
                       apply SemidirectProduct.ext
                       · have hu := hmul 1 1
                         simp only [one_mul, map_one, MulAut.one_apply] at hu
                         exact (mul_left_cancel (by simpa using hu : F 1 * 1 = F 1 * F 1)).symm
                       · exact map_one p
                    map_mul' := fun g h => SemidirectProduct.ext (hmul g h) (map_mul p g h) }, fun _ => rfl⟩
    refine ⟨s, Subtype.ext ?_⟩
    apply MonoidHom.ext
    intro g
    apply SemidirectProduct.ext
    · change F g.val o = (t.val g).left
      have h1 := hs g.val o
      rw [fix] at h1
      have hh : c g.val o = g := by
        apply Subtype.ext
        simpa [fix, hro] using hcr g.val o
      rw [h1,hh]
      simp [U,hro]
    · exact (t.property g).symm
  · intro s t
    let T (g : Γ) (f : X → D) := (t.val g).left * α (p g) f * (s.val g).left⁻¹
    have hT (g h : Γ) (f : X → D) : T (g*h) f = T g (T h f) := by
      simp only [T, hc]
      simp only [map_mul, MulAut.mul_apply, map_inv, mul_inv_rev, mul_assoc]
    have hloc (g : Γ) (f d : X → D) (x : X) (hd : f x = d x) :
        T g f (p g • x) = T g d (p g • x) := by
      simp only [T, Pi.mul_apply, hl _ _ _ _ hd]
    have hP (f : P s t) (g : Γ) : T g f.val = f.val := by
      have h := congrArg SemidirectProduct.left (f.property g)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
        map_one, MulAut.one_apply, t.property] at h
      exact mul_inv_eq_iff_eq_mul.mpr h.symm
    let ev : P s t → Q (R s) (R t) := fun f =>
      ⟨f.val o, by
        intro g
        apply SemidirectProduct.ext
        · have h := congrFun (hP f g.val) o
          simp only [T, Pi.mul_apply, Pi.inv_apply, he'] at h
          simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply]
          exact (mul_inv_eq_iff_eq_mul.mp h).symm
        · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inl, one_mul, mul_one]
          rfl⟩
    have hi : Function.Injective ev := by
      intro f d hd
      apply Subtype.ext
      funext x
      have h := hloc (r x) f.val d.val o (congrArg Subtype.val hd)
      rwa [hP, hP, hr] at h
    have hu : Function.Surjective ev := by
      intro b
      let B : X → D := fun _ => b.val
      let f := fun x : X => T (r x) B x
      have hb (h : H.comap p) : T h.val B o = B o := by
        have hh := congrArg SemidirectProduct.left (b.property h)
        simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply] at hh
        simp only [T, Pi.mul_apply, Pi.inv_apply, he']
        exact mul_inv_eq_iff_eq_mul.mpr hh.symm
      have hf (g : Γ) : T g f = f := by
        funext y
        obtain ⟨x,rfl⟩ : ∃ x : X, p g • x = y := ⟨_, smul_inv_smul (p g) y⟩
        rw [hloc g f (T (r x) B) x rfl, ← hT, ← hcr, hT]
        have e := hloc (r (p g • x)) _ _ o (hb (c g x))
        rw [hr] at e
        exact e
      refine ⟨⟨f, ?_⟩, ?_⟩
      · intro g
        apply SemidirectProduct.ext
        · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply, t.property]
          exact (mul_inv_eq_iff_eq_mul.mp (hf g)).symm
        · simp [s.property,t.property]
      · apply Subtype.ext
        change f o = b.val
        simp [f, hro, T, B]
    exact ⟨Equiv.ofBijective ev ⟨hi,hu⟩, fun _ => rfl⟩