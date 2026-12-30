import Mathlib

private theorem makeSec (G V : Type) [Group G] [AddCommGroup V] [Module ℂ V]
    (P J : Subgroup G) (τ : Representation ℂ (↥P) V) (v : V) (hv : v ≠ 0)
    (hfix : ∀ p : ↥P, p.val ∈ J → τ p v = v) :
    ∃ s : Representation.coindV P.subtype τ,
      s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, Representation.coind P.subtype τ j s = s) ∧
      (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) := by
  classical
  let D (x : G) := ∃ p : ↥P, p.val⁻¹ * x ∈ J
  let f (x : G) := if h : D x then τ h.choose v else 0
  have eval (x : G) (p : ↥P) (hp : p.val⁻¹ * x ∈ J) : f x = τ p v := by
    have h : D x := ⟨p, hp⟩
    rw [show f x = τ h.choose v from dite_eq_left h]
    have hJ : (p⁻¹ * h.choose).val ∈ J := by
      simpa [mul_assoc] using J.mul_mem hp (J.inv_mem h.choose_spec)
    calc
      τ h.choose v = τ (p * (p⁻¹ * h.choose)) v := by rw [mul_inv_cancel_left]
      _ = τ p v := by rw [map_mul, mul_apply_eq_comp, hfix _ hJ]
  have off (x : G) (h : ¬ D x) : f x = 0 := dite_eq_right h
  have hf : f ∈ Representation.coindV P.subtype τ := by
    intro a x
    change f (a.val * x) = τ a (f x)
    by_cases hx : D x
    · obtain ⟨p, hp⟩ := hx
      rw [eval x p hp, eval _ (a * p) (by simpa [mul_assoc] using hp),
        map_mul, mul_apply_eq_comp]
    · have hax : ¬ D (a.val * x) := by
        rintro ⟨p, hp⟩
        exact hx ⟨a⁻¹ * p, by simpa [mul_assoc] using hp⟩
      rw [off _ hax, off _ hx, map_zero]
  let s : Representation.coindV P.subtype τ := ⟨f, hf⟩
  have h1 : s.val 1 = v := by
    change f 1 = v
    rw [eval 1 1 (by simp), map_one, one_apply_eq_self]
  refine ⟨s, h1, ?_, ?_, ?_⟩
  · intro hs
    apply hv
    rw [← h1, hs]
    rfl
  · intro j hj
    apply Subtype.ext
    funext x
    change f (x * j) = f x
    by_cases hx : D x
    · obtain ⟨p, hp⟩ := hx
      rw [eval x p hp, eval _ p (by rw [← mul_assoc]; exact J.mul_mem hp hj)]
    · have hxj : ¬ D (x * j) := by
        rintro ⟨p, hp⟩
        exact hx ⟨p, by simpa [mul_assoc] using J.mul_mem hp (J.inv_mem hj)⟩
      rw [off _ hxj, off _ hx]
  · intro x hx
    obtain ⟨p, hp⟩ := show D x from Classical.byContradiction fun h => hx (off x h)
    exact ⟨p, ⟨_, hp⟩, (mul_inv_cancel_left p.val x).symm⟩

private theorem coindEigen {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (P J H : Subgroup G) (τ : Representation ℂ (↥P) V) (v : V) (n : ℕ)
    (g : Fin n → G) (w : Fin n → ℂ) (c : ℂ)
    (hfac : ∀ x ∈ H, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val)
    (hnorm : ∀ j ∈ J, ∀ x ∈ H, j*x*j⁻¹ ∈ H) (hg : ∀ l, g l ∈ H)
    (hperm : ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin n), ∀ l,
      w (σ l) = w l ∧ (g (σ l))⁻¹ * j * g l ∈ J)
    (heig : ∀ p : Fin n → ↥P, (∀ l, (p l).val⁻¹ * g l ∈ J) →
      ∑ l, w l • τ (p l) v = c • v)
    (s : Representation.coindV P.subtype τ) (hs : s.val 1 = v)
    (hJ : ∀ j ∈ J, Representation.coind P.subtype τ j s = s)
    (hsupp : ∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) :
    ∑ l, w l • Representation.coind P.subtype τ (g l) s = c • s := by
  classical
  let t := ∑ l, w l • Representation.coind P.subtype τ (g l) s
  have ht (x : G) : t.val x = ∑ l, w l • s.val (x * g l) := by
    simp only [t, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
    rfl
  have hright (x j : G) (hj : j ∈ J) : s.val (x * j) = s.val x :=
    congrArg (fun f : Representation.coindV P.subtype τ => f.val x) (hJ j hj)
  have hcoset (a b : G) (h : b⁻¹ * a ∈ J) : s.val a = s.val b := by
    simpa using hright b _ h
  choose p j hp using fun l => hfac (g l) (hg l)
  have hpJ (l : Fin n) : (p l).val⁻¹ * g l ∈ J := by
    rw [hp l, inv_mul_cancel_left]
    exact (j l).property
  have hbase : (∑ l, w l • s.val (g l)) = c • v := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (heig p hpJ)
    intro l _
    rw [hcoset _ _ (hpJ l)]
    have he : s.val ((p l).val * 1) = τ (p l) (s.val 1) := s.property (p l) 1
    rw [mul_one, hs] at he
    rw [he]
  apply Subtype.ext
  funext x
  change t.val x = c • s.val x
  by_cases hx : ∃ a : ↥P, ∃ b : ↥J, x = a.val * b.val
  · obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨σ, hσ⟩ := hperm b.val b.property
    have hb : t.val b.val = c • v := by
      rw [ht, ← hbase]
      refine Eq.trans (Finset.sum_congr rfl ?_) (Equiv.sum_comp σ (fun l => w l • s.val (g l)))
      intro l _
      obtain ⟨hw, hr⟩ := hσ l
      rw [mul_assoc] at hr
      rw [hw, hcoset _ _ hr]
    have hb' : s.val b.val = v := by simpa [hs] using hright 1 _ b.property
    have he : t.val (a.val * b.val) = τ a (t.val b.val) := t.property a b.val
    have he' : s.val (a.val * b.val) = τ a (s.val b.val) := s.property a b.val
    rw [he, he', hb, hb', map_smul]
  · have hz : s.val x = 0 := by by_contra hn; exact hx (hsupp x hn)
    rw [ht, hz, smul_zero]
    apply Finset.sum_eq_zero
    intro l _
    suffices h : s.val (x * g l) = 0 by rw [h, smul_zero]
    by_contra hn
    obtain ⟨a, b, hab⟩ := hsupp _ hn
    obtain ⟨q, k, hq⟩ := hfac _ (hnorm _ b.property _ (H.inv_mem (hg l)))
    apply hx
    refine ⟨a * q, k * b, ?_⟩
    rw [eq_mul_inv_of_mul_eq hab, Subgroup.coe_mul, Subgroup.coe_mul,
      mul_assoc a.val q.val, ← mul_assoc q.val k.val, ← hq]
    group

private theorem simultaneousCoindVector : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        ∀ i, ∑ l, w i l • R (g i l) s = c i • s) := by
  classical
  intro G V I _ _ _ P J H τ v n g w c R hv hfix hfac hnorm hg hperm heig
  obtain ⟨s, hs, hn, hJ, hsupp⟩ := makeSec G V P J τ v hv hfix
  refine ⟨s, hs, hn, hJ, hsupp, fun i => ?_⟩
  exact coindEigen P J (H i) τ v (n i) (g i) (w i) (c i)
    (hfac i) (hnorm i) (hg i) (hperm i) (heig i) s hs hJ hsupp

private theorem smoothOrbitSpan {G V : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (s : V) (J : Subgroup G)
    (hopen : IsOpen (J : Set G)) (hJ : ∀ j ∈ J, ρ j s = s) :
    let U := Submodule.span ℂ (Set.range (fun a => ρ a s))
    (∀ x ∈ U, IsLocallyConstant (fun a => ρ a x)) ∧
      (∀ x ∈ U, ∀ a, ρ a x ∈ U) := by
  intro U
  -- The orbit map of s is constant on each open coset aJ.
  have hs : IsLocallyConstant (fun a => ρ a s) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have ho := hopen.preimage (continuous_const.mul continuous_id : Continuous (fun b : G => a⁻¹ * b))
    filter_upwards [ho.mem_nhds (show a ∈ (fun b : G => a⁻¹ * b) ⁻¹' (J : Set G) by simp)]
      with b hb
    calc
      ρ b s = ρ (a * (a⁻¹ * b)) s := by rw [mul_inv_cancel_left]
      _ = ρ a s := by rw [map_mul, mul_apply_eq_comp, hJ (a⁻¹ * b) hb]
  constructor
  · intro x hx
    refine Submodule.span_induction (p := fun x _ => IsLocallyConstant (fun a => ρ a x))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b, rfl⟩
      simpa only [Function.comp_def, map_mul, mul_apply_eq_comp] using
        hs.comp_continuous (f := fun a : G => a * b) (continuous_id.mul continuous_const)
    · simp only [map_zero]
      exact IsLocallyConstant.const 0
    · intro x y _ _ hx hy
      simp only [map_add]
      exact hx.comp₂ hy (· + ·)
    · intro c x _ hx
      simp only [map_smul]
      exact hx.comp (c • ·)
  · intro x hx a
    have h : U ≤ U.comap (ρ a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨a * b, by simp only [map_mul, mul_apply_eq_comp]⟩
    exact h hx

private theorem smoothSimpleImage : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
      (s : V) (J : Subgroup G) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let U := Submodule.span ℂ (Set.range (fun a => ρ a s))
      s ≠ 0 → (∀ j ∈ J, ρ j s = s) →
      (∀ i, ∑ l, w i l • ρ (g i l) s = c i • s) →
      (∀ x ∈ U, IsLocallyConstant (fun a => ρ a x)) →
      (∀ x ∈ U, ∀ a, ρ a x ∈ U) →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = ρ a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        ∀ i, ∑ l, w i l • π (g i l) v = c i • v) := by
  classical
  intro G V I _ _ _ _ _ ρ s J n g w c U hs hJ heig hsm hstable
  let R : Subrepresentation ρ := ⟨U, fun a x hx => hstable x hx a⟩
  let σ : Representation ℂ G U := R.toRepresentation
  let t : U := ⟨s, Submodule.subset_span ⟨1, by simp⟩⟩
  have ht : t ≠ 0 := fun h => hs (congrArg Subtype.val h)
  -- Choose a maximal invariant kernel avoiding the cyclic vector.
  let S : Set (Submodule ℂ U) := {K | t ∉ K ∧ ∀ a, K ≤ K.comap (σ a)}
  have hbot : (⊥ : Submodule ℂ U) ∈ S :=
    ⟨by simpa using ht, fun _ => bot_le⟩
  have hex : ∃ K, Maximal (fun K => K ∈ S) K := by
    suffices ∃ K, (⊥ : Submodule ℂ U) ≤ K ∧ Maximal (fun K => K ∈ S) K by
      obtain ⟨K, _, hm⟩ := this
      exact ⟨K, hm⟩
    apply zorn_le_nonempty₀ S _ ⊥ hbot
    intro C hC hc L hL
    have : Nonempty C := ⟨⟨L, hL⟩⟩
    let B := iSup (fun K : C => K.val)
    have hB (x : U) : x ∈ B ↔ ∃ K : C, x ∈ K.val :=
      Submodule.mem_iSup_of_directed _ hc.directedOn.directed_val
    refine ⟨B, ⟨?_, ?_⟩, fun K hK => le_iSup (fun K : C => K.val) ⟨K, hK⟩⟩
    · intro h
      obtain ⟨K, hK⟩ := (hB t).mp h
      exact (hC K.property).1 hK
    · intro a x hx
      obtain ⟨K, hK⟩ := (hB x).mp hx
      exact (hB (σ a x)).mpr ⟨K, (hC K.property).2 a hK⟩
  obtain ⟨K, hm⟩ := hex
  let q := K.mkQ
  let π := σ.quotient K hm.1.2
  have hq (a : G) (x : U) : π a (q x) = q (σ a x) := rfl
  have hzero (x : U) : q x = 0 ↔ x ∈ K := Submodule.Quotient.mk_eq_zero K
  refine ⟨U ⧸ K, inferInstance, inferInstance, π, q, q t, K.mkQ_surjective, ?_,
    ⟨t, rfl, rfl⟩, mt (hzero t).mp hm.1.1, ?_, ?_, ?_, ?_⟩
  · intro a x y hy
    rw [hq]
    exact congrArg q (Subtype.ext hy)
  · intro x
    obtain ⟨y, rfl⟩ := K.mkQ_surjective x
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hsm y.val y.property) a]
      with b hb
    exact congrArg q (show σ b y = σ a y from Subtype.ext hb)
  · intro x hx
    let T := Submodule.span ℂ (Set.range (fun a => π a x))
    have hT (a : G) : T ≤ T.comap (π a) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b, rfl⟩
      exact Submodule.subset_span ⟨a * b, by simp only [map_mul, mul_apply_eq_comp]⟩
    -- The preimage strictly contains the kernel, so it contains the generator.
    let P := T.comap q
    have hP (a : G) : P ≤ P.comap (σ a) := by
      intro y hy
      change q (σ a y) ∈ T
      rw [← hq]
      exact hT a (show q y ∈ T from hy)
    have hKP : K ≤ P := by
      intro y hy
      change q y ∈ T
      rw [(hzero y).mpr hy]
      exact T.zero_mem
    have htp : t ∈ P := by
      by_contra h
      obtain ⟨y, hy⟩ := K.mkQ_surjective x
      change q y = x at hy
      have hyp : y ∈ P := by
        change q y ∈ T
        rw [hy]
        exact Submodule.subset_span ⟨1, by simp⟩
      exact hx (hy.symm.trans ((hzero y).mpr (hm.2 ⟨h, hP⟩ hKP hyp)))
    have hU : U ≤ P.map U.subtype := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact Submodule.mem_map.mpr ⟨σ a t, hP a htp, rfl⟩
    apply top_unique
    intro z _
    obtain ⟨y, rfl⟩ := K.mkQ_surjective z
    obtain ⟨u, hu, he⟩ := Submodule.mem_map.mp (hU y.property)
    have e : u = y := Subtype.ext he
    subst u
    exact hu
  · intro j hj
    rw [hq]
    exact congrArg q (show σ j t = t from Subtype.ext (hJ j hj))
  · intro i
    have h : ∑ l, w i l • σ (g i l) t = c i • t := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact heig i
    simpa only [hq, map_sum, map_smul] using congrArg q h

theorem Conjectures.LanglandsBridges.DanusInducedSimpleRealization : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
      (P J : Subgroup G) (H : I → Subgroup G) (τ : Representation ℂ (↥P) V)
      (v : V) (n : I → ℕ) (g : ∀ i, Fin (n i) → G)
      (w : ∀ i, Fin (n i) → ℂ) (c : I → ℂ),
      let R := Representation.coind P.subtype τ
      IsOpen (J : Set G) → v ≠ 0 → (∀ p : ↥P, p.val ∈ J → τ p v = v) →
      (∀ i, ∀ x ∈ H i, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ i, ∀ j ∈ J, ∀ x ∈ H i, j*x*j⁻¹ ∈ H i) →
      (∀ i l, g i l ∈ H i) →
      (∀ i, ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin (n i)), ∀ l,
        w i (σ l) = w i l ∧ (g i (σ l))⁻¹ * j * g i l ∈ J) →
      (∀ i, ∀ p : Fin (n i) → ↥P, (∀ l, (p l).val⁻¹ * g i l ∈ J) →
        ∑ l, w i l • τ (p l) v = c i • v) →
      ∃ s : Representation.coindV P.subtype τ,
        s.val 1 = v ∧ s ≠ 0 ∧ (∀ j ∈ J, R j s = s) ∧
        (∀ x, s.val x ≠ 0 → ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) ∧
        (∀ i, ∑ l, w i l • R (g i l) s = c i • s) ∧
      let U := Submodule.span ℂ (Set.range (fun a => R a s))
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ G W) (q : U →ₗ[ℂ] W) (v : W),
        Function.Surjective q ∧
        (∀ a (x y : U), y.val = R a x.val → q y = π a (q x)) ∧
        (∃ x : U, x.val = s ∧ q x = v) ∧ v ≠ 0 ∧
        (∀ x : W, IsLocallyConstant (fun a => π a x)) ∧
        (∀ x : W, x ≠ 0 → Submodule.span ℂ (Set.range (fun a => π a x)) = ⊤) ∧
        (∀ j ∈ J, π j v = v) ∧
        ∀ i, ∑ l, w i l • π (g i l) v = c i • v) := by
  classical
  intro G V I _ _ _ _ _ P J H τ v n g w c R hopen hv hfix hfac hnorm hg hperm heig
  obtain ⟨s, hs, hn, hJ, hsupp, he⟩ :=
    simultaneousCoindVector G V I P J H τ v n g w c hv hfix hfac hnorm hg hperm heig
  obtain ⟨hsm, hstable⟩ := smoothOrbitSpan R s J hopen hJ
  exact ⟨s, hs, hn, hJ, hsupp, he,
    smoothSimpleImage G _ I R s J n g w c hn hJ he hsm hstable⟩
