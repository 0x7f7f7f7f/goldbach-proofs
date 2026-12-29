import Mathlib

private theorem mmDescent {k V PX Δ : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Group PX] [Group Δ] (δ : PX →* Δ) (ρ : Δ →* Module.End k V)
    (N : Subgroup Δ) [N.Normal] [Fintype N] (a : V)
    (c : PX → Module.Dual k V)
    (hd : Function.Surjective δ) (hspan : Submodule.span k (Set.range fun s : Δ => ρ s a) = ⊤)
    (hn : (Fintype.card N : k) ≠ 0)
    (hf : ∀ f : Module.Dual k V, (∀ n : N, ∀ v, f (ρ n.val v) = f v) → f = 0)
    (hc : ∀ g h v, c (g * h) v = c g (ρ (δ h) v) + c h v)
    (hker : ∀ g, ρ (δ g) a = a → c g a = 0) :
    ∃ f : Module.Dual k V, ∀ g v, c g v = f (ρ (δ g) v) - f v := by
  classical
  have clear (x : PX) (hx : δ x = 1) (v : V) : c x v = 0 := by
    have hv : v ∈ Submodule.span k (Set.range fun s : Δ => ρ s a) := by rw [hspan]; trivial
    refine Submodule.span_induction (p := fun v _ => c x v = 0) ?_ (map_zero _) ?_ ?_ hv
    · rintro _ ⟨s,rfl⟩
      obtain ⟨g,rfl⟩ := hd s
      have ht : ρ (δ (g⁻¹ * x * g)) a = a := by simp [hx]
      have eq := hc g (g⁻¹ * x * g) a
      rw [show g * (g⁻¹ * x * g) = x * g by group, hc x g, ht, hker _ ht, add_zero] at eq
      exact add_right_cancel (eq.trans (zero_add _).symm)
    · intro y z _ _ hy hz
      rw [map_add,hy,hz,add_zero]
    · intro d y _ hy
      rw [map_smul,hy,smul_zero]
  have desc {x y : PX} (hxy : δ x = δ y) (v : V) : c x v = c y v := by
    have eq := hc (x * y⁻¹) y v
    rwa [inv_mul_cancel_right, clear (x * y⁻¹) (by simp [hxy]), zero_add] at eq
  choose l hl using fun n : N => hd n.val
  let S : Module.Dual k V := ∑ n : N, c (l n)
  let f := -(Fintype.card N : k)⁻¹ • S
  have hn' (n : N) (v : V) : f (ρ n.val v) = f v + c (l n) v := by
    have eq (m : N) : c (l m) (ρ n.val v) = c (l (m*n)) v - c (l n) v := by
      rw [← sub_eq_iff_eq_add.mpr (show c (l (m*n)) v = c (l m) (ρ n.val v) + c (l n) v from
        (desc (x := l (m*n)) (y := l m * l n) (by simp [hl]) v).trans (by rw [hc, hl]))]
    have he : S (ρ n.val v) = S v - (Fintype.card N : k) * c (l n) v := by
      dsimp only [S]
      simp only [LinearMap.sum_apply, eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      rw [show (∑ m : N, c (l (m*n)) v) = ∑ m : N, c (l m) v from
        Equiv.sum_comp (Equiv.mulRight n) (fun m => c (l m) v)]
    simp only [f, LinearMap.smul_apply, smul_eq_mul, he]
    field_simp
    ring
  refine ⟨f, ?_⟩
  intro g v
  let L := c g - f.comp (ρ (δ g)) + f
  have hzero : L = 0 := by
    apply hf
    intro n w
    let m := MulAut.conjNormal (H := N) (δ g) n
    have he : δ g * n.val = m.val * δ g := by simp [m,MulAut.conjNormal_apply]
    have hg : ρ (δ g) (ρ n.val w) = ρ m.val (ρ (δ g) w) := by
      simpa only [map_mul,mul_apply_eq_comp] using congrArg (fun r => ρ r w) he
    have e := desc (x := g * l n) (y := l m * g) (by rw [map_mul, map_mul, hl, hl, he]) w
    rw [hc, hc, hl] at e
    simp only [L,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,hg,hn']
    linear_combination e
  have hv := LinearMap.congr_fun hzero v
  simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply] at hv
  linear_combination hv

private theorem mmFirst : (by
  classical
  exact
    ∀ (k D V PiX Δ G : Type*) [Field k] [AddCommGroup D] [Module k D]
      [FiniteDimensional k D] [AddCommGroup V] [Module k V] [Group PiX] [Group Δ]
      [Group G] [Fintype G] (δ : PiX →* Δ) (ρ : Δ →* Module.End k V)
      (N : Subgroup Δ) [N.Normal] [Fintype N] (a : V)
      (c : Module.Dual k D → PiX → Module.Dual k V)
      (m : G →* Multiplicative D) (B : Subgroup G),
      let tr := fun g => Multiplicative.toAdd (m g)
      (∀ t : k, ∃ i : ℕ, (i : k) = t) →
      Function.Surjective δ →
      Submodule.span k (Set.range fun s : Δ => ρ s a) = ⊤ →
      (Fintype.card N : k) ≠ 0 →
      (∀ f : Module.Dual k V, ((∀ n : N, ∀ v, f (ρ n.val v) = f v) → f = 0)) →
      (∀ l g h v, c l (g * h) v = c l g (ρ (δ h) v) + c l h v) →
      (∀ l (f : Module.Dual k V), ((∀ g v, c l g v = f (ρ (δ g) v) - f v) → l = 0)) →
      (∀ g, (ρ (δ g) a = a → ∃ b : B,
        ∀ l : Module.Dual k D, l (tr b.val) = c l g a)) →
      Function.Surjective (fun b : B => tr b.val) ∧ Function.Surjective tr) := by
  classical
  intro k D V PX Δ G _ _ _ _ _ _ _ _ _ _ δ ρ N _ _ a c m B tr hprime hd hspan hn hf hc htest hs
  have ht : Function.Surjective (fun b : B => tr b.val) := by
    have hmul (g h : G) : tr (g*h) = tr g + tr h := by simp [tr]
    have hpow (g : G) (i : ℕ) : tr (g ^ i) = (i : k) • tr g := by
      rw [Nat.cast_smul_eq_nsmul]
      simp [tr]
    let W : Submodule k D :=
      { carrier := Set.range (fun b : B => tr b.val)
        zero_mem' := ⟨1,by simp [tr]⟩, add_mem' := by
          rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
          exact ⟨x*y,hmul _ _⟩
        smul_mem' := by
          rintro t _ ⟨x,rfl⟩
          obtain ⟨i,rfl⟩ := hprime t
          exact ⟨x^i,by simpa only [Subgroup.coe_pow] using hpow x.val i⟩ }
    intro y
    change y ∈ W
    by_contra hy
    obtain ⟨l,hl,hlW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy inferInstance
    have hker (g) (hg : ρ (δ g) a = a) : c l g a = 0 := by
      obtain ⟨b,hb⟩ := hs g hg
      have hu : l (tr b.val) ∈ W.map l := ⟨_,show tr b.val ∈ W from ⟨b,rfl⟩,rfl⟩
      rw [hlW, Submodule.mem_bot] at hu
      exact (hb l).symm.trans hu
    obtain ⟨f,hf'⟩ := mmDescent δ ρ N a (c l) hd hspan hn hf (hc l) hker
    exact hl (by rw [htest l f hf']; rfl)
  refine ⟨ht, ?_⟩
  intro y
  obtain ⟨b,hb⟩ := ht y
  exact ⟨b.val,hb⟩


private theorem mmMiddle : (by
  classical
  exact
    ∀ (D : Type*) [AddCommGroup D],
      (∀ (B₁ B₂ T U L L₂ J : Type*) [Group B₁] [Group B₂] [CommGroup T]
          [CommGroup U] [CommGroup L] [CommGroup L₂]
          (r : ℕ) (wt : Fin r → J → ℕ) (ω u v : J → U) (z : Fin r → J → U)
          (p : B₁ →* T) (q : L →* T) (α : T ≃* (J → U))
          (d₀ d₁ d₂ : B₁ →* B₂) (cob : L →* L₂)
          (t : B₁) (w : L) (K₀ : Subgroup L) (rep : D → L),
        let cfg := α.symm (fun j => ω j * (∏ i, z i j ^ wt i j)⁻¹)
        let sys := fun x : B₁ × L => x.1 = t ∧ p x.1 = q x.2 ∧
          d₀ x.1 * d₂ x.1 = d₁ x.1 ∧ cob x.2 = 1
        let tor := fun l : L => q l = cfg ∧ cob l = 1
        let cs := fun x : B₁ × L =>
          {y : B₁ × L | y.1 = x.1 ∧ y.2 * x.2⁻¹ ∈ K₀}
        let ct := fun l : L => {y : L | y * l⁻¹ ∈ K₀}
        let S := {s : Set (B₁ × L) | ∃ x, sys x ∧ cs x = s}
        let T' := {s : Set L | ∃ l, tor l ∧ ct l = s}
        let pr := fun x : B₁ × L => w * x.2
        let back := fun l : L => (t, w⁻¹ * l)
        d₀ t * d₂ t = d₁ t → cob w = 1 →
        (∀ j, α (p t) j * u j * (∏ i, z i j ^ wt i j) = ω j * v j) →
        (∀ j, α (q w) j = u j * (v j)⁻¹) →
        (∀ l, (l ∈ K₀ → q l = 1 ∧ cob l = 1)) →
        (∀ d, q (rep d) = 1 ∧ cob (rep d) = 1) →
        (∀ l, (q l = 1 → cob l = 1 → ∃! d, l * (rep d)⁻¹ ∈ K₀)) →
        (∀ d e, rep (d + e) * (rep d * rep e)⁻¹ ∈ K₀) →
        q w * p t = cfg ∧
        (∀ x, (sys x → tor (pr x) ∧ back (pr x) = x)) ∧
        (∀ l, (tor l → sys (back l) ∧ pr (back l) = l)) ∧
        (∀ x y, (sys x → sys y → (cs x = cs y ↔ ct (pr x) = ct (pr y)))) ∧
        (∃ e : ↥S ≃ ↥T',
          (∀ x (hx : sys x), (e ⟨cs x, x, hx, rfl⟩).val = ct (pr x)) ∧
          (∀ l (hl : tor l), (e.symm ⟨ct l, l, hl, rfl⟩).val = cs (back l))) ∧
        (∀ x, (sys x → ∀ d,
          sys (x.1, rep d * x.2) ∧ pr (x.1, rep d * x.2) = rep d * pr x ∧
          tor (rep d * pr x))) ∧
        (∀ x y, (sys x → sys y → ∃! d, ct (rep d * pr x) = ct (pr y))) ∧
        (∀ w' : L, (w' * w⁻¹ ∈ K₀ → ∀ x : B₁ × L, ct (w' * x.2) = ct (pr x))) ∧
        (∀ (B' L' : Type*) [Group B'] [CommGroup L']
          (f : B₁ →* B') (g : L →* L'),
          (∀ x, g (pr x) = g w * g x.2) ∧
          (∀ l, (f (back l).1, g (back l).2) = (f t, (g w)⁻¹ * g l))))) := by
  classical
  intro D _ B₁ B₂ T U L L₂ J _ _ _ _ _ _ r wt ω u v z p q α d₀ d₁ d₂ cob t w K₀ rep
    cfg sys tor cs ct S T' pr back hdt hw hp hq _ hr huniq _
  have hcfg : q w * p t = cfg := by
    apply α.injective
    funext j
    simp only [cfg, MulEquiv.apply_symm_apply, map_mul, Pi.mul_apply, hq]
    calc
      _ = (u j * (v j)⁻¹ * α (p t) j) * (∏ i, z i j ^ wt i j) *
          (∏ i, z i j ^ wt i j)⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = (α (p t) j * u j * (∏ i, z i j ^ wt i j)) * (v j)⁻¹ *
          (∏ i, z i j ^ wt i j)⁻¹ := by ac_rfl
      _ = _ := by rw [hp, mul_inv_cancel_right]
  have forward (x) (hx : sys x) : tor (pr x) ∧ back (pr x) = x := by
    obtain ⟨ht, hxq, _, hxc⟩ := hx
    refine ⟨⟨?_, ?_⟩, Prod.ext ht.symm ?_⟩
    · change q (w * x.2) = cfg
      rw [map_mul, ← hxq, ht, hcfg]
    · change cob (w * x.2) = 1
      rw [map_mul, hw, hxc, one_mul]
    · exact inv_mul_cancel_left _ _
  have inverse (l) (hl : tor l) : sys (back l) ∧ pr (back l) = l := by
    obtain ⟨hlq, hlc⟩ := hl
    refine ⟨⟨rfl, ?_, hdt, ?_⟩, mul_inv_cancel_left _ _⟩
    · change p t = q (w⁻¹ * l)
      rw [map_mul, map_inv, hlq, ← hcfg, inv_mul_cancel_left]
    · change cob (w⁻¹ * l) = 1
      rw [map_mul, map_inv, hw, hlc, inv_one, one_mul]
  have ct_eq (a b) : ct a = ct b ↔ b * a⁻¹ ∈ K₀ := by
    constructor
    · intro h
      change b ∈ ct a
      rw [h]
      change b * b⁻¹ ∈ K₀
      rw [mul_inv_cancel]
      exact K₀.one_mem
    · intro h
      have h' : a * b⁻¹ ∈ K₀ := by simpa using K₀.inv_mem h
      ext l
      constructor
      · intro hl
        change l * a⁻¹ ∈ K₀ at hl
        change l * b⁻¹ ∈ K₀
        simpa only [mul_assoc, inv_mul_cancel_left] using K₀.mul_mem hl h'
      · intro hl
        change l * b⁻¹ ∈ K₀ at hl
        change l * a⁻¹ ∈ K₀
        simpa only [mul_assoc, inv_mul_cancel_left] using K₀.mul_mem hl h
  have eqv (x y) (hx : sys x) (hy : sys y) : cs x = cs y ↔ ct (pr x) = ct (pr y) := by
    have hxy : x.1 = y.1 := hx.1.trans hy.1.symm
    have hshift : pr y * (pr x)⁻¹ = y.2 * x.2⁻¹ := by
      simp only [pr, mul_inv_rev]
      calc
        _ = (y.2 * x.2⁻¹) * w * w⁻¹ := by ac_rfl
        _ = _ := mul_inv_cancel_right _ _
    rw [ct_eq, hshift, ← ct_eq]
    constructor
    · intro h
      ext l
      have ht := Set.ext_iff.mp h (x.1, l)
      simpa [cs, ct, hxy] using ht
    · intro h
      ext z'
      change (z'.1 = x.1 ∧ z'.2 ∈ ct x.2) ↔ (z'.1 = y.1 ∧ z'.2 ∈ ct y.2)
      rw [hxy, h]
  refine ⟨hcfg, forward, inverse, eqv, ?_, ?_, ?_, ?_, ?_⟩
  · have reps (s : ↥S) : ∃ x, sys x ∧ cs x = s.val := s.property
    choose a ha he using reps
    let F : ↥S → ↥T' := fun s => ⟨ct (pr (a s)), pr (a s), (forward _ (ha s)).1, rfl⟩
    have hit (s : ↥S) (x) (hx : sys x) (hs : cs x = s.val) : (F s).val = ct (pr x) :=
      (eqv _ _ (ha s) hx).mp ((he s).trans hs.symm)
    have inj : Function.Injective F := by
      intro s t' h
      apply Subtype.ext
      rw [← he s, ← he t']
      exact (eqv _ _ (ha s) (ha t')).mpr (congrArg Subtype.val h)
    have right (l) (hl : tor l) :
        F ⟨cs (back l), back l, (inverse l hl).1, rfl⟩ = ⟨ct l, l, hl, rfl⟩ := by
      apply Subtype.ext
      exact (hit _ _ (inverse l hl).1 rfl).trans (congrArg ct (inverse l hl).2)
    have surj : Function.Surjective F := by
      rintro ⟨s, l, hl, rfl⟩
      exact ⟨_, right l hl⟩
    let e := Equiv.ofBijective F ⟨inj, surj⟩
    refine ⟨e, fun x hx => hit _ x hx rfl, ?_⟩
    intro l hl
    exact congrArg Subtype.val (e.symm_apply_eq.mpr (right l hl).symm)
  · intro x hx d
    have hsys : sys (x.1, rep d * x.2) := by
      refine ⟨hx.1, ?_, hx.2.2.1, ?_⟩
      · change p x.1 = q (rep d * x.2)
        rw [map_mul, (hr d).1, one_mul, hx.2.1]
      · change cob (rep d * x.2) = 1
        rw [map_mul, (hr d).2, one_mul, hx.2.2.2]
    have hpr : pr (x.1, rep d * x.2) = rep d * pr x := mul_left_comm _ _ _
    exact ⟨hsys, hpr, hpr ▸ (forward _ hsys).1⟩
  · intro x y hx hy
    have htx := (forward x hx).1
    have hty := (forward y hy).1
    have hu := huniq (pr y * (pr x)⁻¹)
      (by rw [map_mul, map_inv, htx.1, hty.1, mul_inv_cancel])
      (by rw [map_mul, map_inv, htx.2, hty.2, inv_one, one_mul])
    simpa only [ct_eq, mul_inv_rev, mul_assoc] using hu
  · intro w' hw' x
    symm
    rw [ct_eq]
    change w' * x.2 * (w * x.2)⁻¹ ∈ K₀
    rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  · intro B' L' _ _ f g
    exact ⟨fun _ => map_mul g _ _, fun l => by simp [back]⟩


private theorem mmLast : (by
  classical
  exact
    ∀ (G D : Type*) [Group G] [Fintype G] (tr : G → D), Function.Surjective tr →
      ∀ (F L K E H : Type*) [Field F] [Field L] [Field K] [Field E] [Group H]
        (i : F →+* L) (j : L →+* E) (b : K →+* E)
        (σ : G →* (L ≃+* L)) (τ : H →* (E ≃+* E)) (r : H →* G),
        (∀ g x, σ g (i x) = i x) →
        (∃ x, Function.Injective (fun g => σ g x)) →
        (∀ h x, τ h (j x) = j (σ (r h) x)) →
        (∀ x, ((∀ h, τ h x = x) → x ∈ Set.range b)) →
        (∀ x, (j x ∈ Set.range b → x ∈ Set.range i)) →
        Function.Surjective r ∧ Function.Surjective (fun h => tr (r h)) ∧
        (∀ (Y : Type*) [Fintype Y] (act : D → Y → Y),
          ((∀ x y, ∃ d, act d x = y) →
            (∀ x y, ∃ h, act (tr (r h)) x = y) ∧
            ((∃ x, ∀ h, act (tr (r h)) x = x) → Fintype.card Y = 1)))) := by
  classical
  intro G D _ _ tr htr F L K E H _ _ _ _ _ i j b σ τ r hi hsep hτ hb hj
  obtain ⟨w,hw⟩ := hsep
  let V (g : G) : L → L := σ g
  have hli : LinearIndependent L V := by
    apply (linearIndependent_monoidHom L L).comp (fun g => (σ g).toMonoidHom)
    intro g a he
    exact hw (congrArg (fun f : L →* L => f w) he)
  let C (a : G) : L := if a ∈ r.range then 1 else 0
  let S (x : L) := ∑ a : G, C a * σ a x
  have hshift (g : G) (x : L) :
      σ g (S x) = ∑ a : G, C (g⁻¹ * a) * σ a x := by
    unfold S
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro a
    change σ g (C a * σ a x) = C (g⁻¹ * (g * a)) * σ (g * a) x
    rw [map_mul, inv_mul_cancel_left, map_mul σ]
    have hc : σ g (C a) = C a := by unfold C; split <;> simp
    rw [hc]
    rfl
  have hfix (x : L) : S x ∈ Set.range i := by
    apply hj
    apply hb
    intro h
    rw [hτ, hshift]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    have hm : (r h)⁻¹ ∈ r.range := r.range.inv_mem ⟨h,rfl⟩
    simp only [C, r.range.mul_mem_cancel_left hm]
  have hr : Function.Surjective r := by
    intro g
    have he : (fun a : G => C (g⁻¹ * a)) = C := by
      apply hli.fintypeLinearCombination_injective
      funext x
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change (∑ a : G, C (g⁻¹ * a) * σ a x) = S x
      rw [← hshift]
      obtain ⟨y,hy⟩ := hfix x
      rw [← hy, hi]
    change g ∈ r.range
    by_contra hg
    have hc := congrFun he g
    change C (g⁻¹ * g) = C g at hc
    rw [inv_mul_cancel] at hc
    unfold C at hc
    rw [ite_eq_left r.range.one_mem, ite_eq_right hg] at hc
    exact one_ne_zero hc
  have hs : Function.Surjective (fun h => tr (r h)) := htr.comp hr
  refine ⟨hr,hs,?_⟩
  intro Y _ act ht
  have hall (x y : Y) : ∃ h, act (tr (r h)) x = y := by
    obtain ⟨d,hd⟩ := ht x y
    obtain ⟨h,rfl⟩ := hs d
    exact ⟨h,hd⟩
  refine ⟨hall,?_⟩
  rintro ⟨x,hx⟩
  refine Fintype.card_eq_one_iff.mpr ⟨x,?_⟩
  intro y
  obtain ⟨h,rfl⟩ := hall x y
  exact hx h

theorem Conjectures.LanglandsBridges.MinusculeMovingLiftMonodromy : (by
  classical
  exact
    ∀ (k D V PiX Δ G : Type*) [Field k] [AddCommGroup D] [Module k D]
      [FiniteDimensional k D] [AddCommGroup V] [Module k V] [Group PiX] [Group Δ]
      [Group G] [Fintype G] (δ : PiX →* Δ) (ρ : Δ →* Module.End k V)
      (N : Subgroup Δ) [N.Normal] [Fintype N] (a : V)
      (c : Module.Dual k D → PiX → Module.Dual k V)
      (m : G →* Multiplicative D) (B : Subgroup G),
      let tr := fun g => Multiplicative.toAdd (m g)
      (∀ t : k, ∃ i : ℕ, (i : k) = t) →
      Function.Surjective δ →
      Submodule.span k (Set.range fun s : Δ => ρ s a) = ⊤ →
      (Fintype.card N : k) ≠ 0 →
      (∀ f : Module.Dual k V, ((∀ n : N, ∀ v, f (ρ n.val v) = f v) → f = 0)) →
      (∀ l g h v, c l (g * h) v = c l g (ρ (δ h) v) + c l h v) →
      (∀ l (f : Module.Dual k V), ((∀ g v, c l g v = f (ρ (δ g) v) - f v) → l = 0)) →
      (∀ g, (ρ (δ g) a = a → ∃ b : B,
        ∀ l : Module.Dual k D, l (tr b.val) = c l g a)) →
      Function.Surjective (fun b : B => tr b.val) ∧ Function.Surjective tr ∧
      (∀ (B₁ B₂ T U L L₂ J : Type*) [Group B₁] [Group B₂] [CommGroup T]
          [CommGroup U] [CommGroup L] [CommGroup L₂]
          (r : ℕ) (wt : Fin r → J → ℕ) (ω u v : J → U) (z : Fin r → J → U)
          (p : B₁ →* T) (q : L →* T) (α : T ≃* (J → U))
          (d₀ d₁ d₂ : B₁ →* B₂) (cob : L →* L₂)
          (t : B₁) (w : L) (K₀ : Subgroup L) (rep : D → L),
        let cfg := α.symm (fun j => ω j * (∏ i, z i j ^ wt i j)⁻¹)
        let sys := fun x : B₁ × L => x.1 = t ∧ p x.1 = q x.2 ∧
          d₀ x.1 * d₂ x.1 = d₁ x.1 ∧ cob x.2 = 1
        let tor := fun l : L => q l = cfg ∧ cob l = 1
        let cs := fun x : B₁ × L =>
          {y : B₁ × L | y.1 = x.1 ∧ y.2 * x.2⁻¹ ∈ K₀}
        let ct := fun l : L => {y : L | y * l⁻¹ ∈ K₀}
        let S := {s : Set (B₁ × L) | ∃ x, sys x ∧ cs x = s}
        let T' := {s : Set L | ∃ l, tor l ∧ ct l = s}
        let pr := fun x : B₁ × L => w * x.2
        let back := fun l : L => (t, w⁻¹ * l)
        d₀ t * d₂ t = d₁ t → cob w = 1 →
        (∀ j, α (p t) j * u j * (∏ i, z i j ^ wt i j) = ω j * v j) →
        (∀ j, α (q w) j = u j * (v j)⁻¹) →
        (∀ l, (l ∈ K₀ → q l = 1 ∧ cob l = 1)) →
        (∀ d, q (rep d) = 1 ∧ cob (rep d) = 1) →
        (∀ l, (q l = 1 → cob l = 1 → ∃! d, l * (rep d)⁻¹ ∈ K₀)) →
        (∀ d e, rep (d + e) * (rep d * rep e)⁻¹ ∈ K₀) →
        q w * p t = cfg ∧
        (∀ x, (sys x → tor (pr x) ∧ back (pr x) = x)) ∧
        (∀ l, (tor l → sys (back l) ∧ pr (back l) = l)) ∧
        (∀ x y, (sys x → sys y → (cs x = cs y ↔ ct (pr x) = ct (pr y)))) ∧
        (∃ e : ↥S ≃ ↥T',
          (∀ x (hx : sys x), (e ⟨cs x, x, hx, rfl⟩).val = ct (pr x)) ∧
          (∀ l (hl : tor l), (e.symm ⟨ct l, l, hl, rfl⟩).val = cs (back l))) ∧
        (∀ x, (sys x → ∀ d,
          sys (x.1, rep d * x.2) ∧ pr (x.1, rep d * x.2) = rep d * pr x ∧
          tor (rep d * pr x))) ∧
        (∀ x y, (sys x → sys y → ∃! d, ct (rep d * pr x) = ct (pr y))) ∧
        (∀ w' : L, (w' * w⁻¹ ∈ K₀ → ∀ x : B₁ × L, ct (w' * x.2) = ct (pr x))) ∧
        (∀ (B' L' : Type*) [Group B'] [CommGroup L']
          (f : B₁ →* B') (g : L →* L'),
          (∀ x, g (pr x) = g w * g x.2) ∧
          (∀ l, (f (back l).1, g (back l).2) = (f t, (g w)⁻¹ * g l)))) ∧
      ∀ (F L K E H : Type*) [Field F] [Field L] [Field K] [Field E] [Group H]
        (i : F →+* L) (j : L →+* E) (b : K →+* E)
        (σ : G →* (L ≃+* L)) (τ : H →* (E ≃+* E)) (r : H →* G),
        (∀ g x, σ g (i x) = i x) →
        (∃ x, Function.Injective (fun g => σ g x)) →
        (∀ h x, τ h (j x) = j (σ (r h) x)) →
        (∀ x, ((∀ h, τ h x = x) → x ∈ Set.range b)) →
        (∀ x, (j x ∈ Set.range b → x ∈ Set.range i)) →
        Function.Surjective r ∧ Function.Surjective (fun h => tr (r h)) ∧
        (∀ (Y : Type*) [Fintype Y] (act : D → Y → Y),
          ((∀ x y, ∃ d, act d x = y) →
            (∀ x y, ∃ h, act (tr (r h)) x = y) ∧
            ((∃ x, ∀ h, act (tr (r h)) x = x) → Fintype.card Y = 1)))) := by
  classical
  intro k D V PX Δ G _ _ _ _ _ _ _ _ _ _ δ ρ N _ _ a c m B tr hprime hd hspan hn hf hc htest hs
  obtain ⟨hB,hG⟩ := mmFirst k D V PX Δ G δ ρ N a c m B hprime hd hspan hn hf hc htest hs
  exact ⟨hB,hG,mmMiddle D,mmLast G D tr hG⟩
