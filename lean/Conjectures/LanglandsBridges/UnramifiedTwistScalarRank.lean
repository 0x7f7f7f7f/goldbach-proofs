import Mathlib

private theorem scalarBound (E : Type) [Field E] (l h u c o a z : ℕ)
    (L : (Fin l → E) →ₗ[E] (Fin h → E)) (T : (Fin h → E) →ₗ[E] (Fin u → E))
    (F : (Fin c → E) →ₗ[E] (Fin h → E)) (G : (Fin h → E) →ₗ[E] (Fin o → E))
    (bd : (Fin a → E) →ₗ[E] (Fin h → E)) (pr : (Fin h → E) →ₗ[E] (Fin z → E))
    (D : (Fin a → E) →ₗ[E] (Fin z → E))
    (hL : LinearMap.range L = LinearMap.ker pr)
    (hb : LinearMap.range bd = LinearMap.ker T)
    (ht : T.comp F = 0) (hg : G.comp L = 0)
    (hD : D = pr.comp bd ∨ D = -(pr.comp bd)) :
    Module.finrank E ↥(LinearMap.range (G.comp F)) ≤ Module.finrank E ↥(LinearMap.range D) := by
  have sub : LinearMap.range F ≤ LinearMap.range bd := by
    rw [hb]
    exact LinearMap.range_le_ker_iff.mpr ht
  have ker : LinearMap.ker pr ≤ LinearMap.ker G := by
    rw [← hL]
    exact LinearMap.range_le_ker_iff.mpr hg
  have sub' : LinearMap.range (G.comp F) ≤ LinearMap.range (G.comp bd) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := sub (show F x ∈ LinearMap.range F from ⟨x, rfl⟩)
    exact ⟨y, congrArg G hy⟩
  have ker' : LinearMap.ker (pr.comp bd) ≤ LinearMap.ker (G.comp bd) := by
    intro x hx
    exact ker (show bd x ∈ LinearMap.ker pr from hx)
  have eq : LinearMap.range D = LinearMap.range (pr.comp bd) := by
    rcases hD with rfl | rfl
    · rfl
    · exact LinearMap.range_neg _
  rw [eq]
  refine (Submodule.finrank_mono sub').trans ?_
  have h1 := (pr.comp bd).finrank_range_add_finrank_ker
  have h2 := (G.comp bd).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_mono ker'
  omega

private theorem blockBound (E : Type) [Field E] (d c o p y : ℕ)
    (H : (Fin c → E) →ₗ[E] (Fin o → E)) (C : (Fin p → E) →ₗ[E] (Fin y → E))
    (j : (Fin d → Fin p → E) →ₗ[E] (Fin c → E))
    (k : (Fin o → E) →ₗ[E] (Fin d → Fin y → E))
    (he : ∀ v, k (H (j v)) = fun a => C (v a)) :
    d * Module.finrank E ↥(LinearMap.range C) ≤ Module.finrank E ↥(LinearMap.range H) := by
  classical
  let J : (Fin d → ↥(LinearMap.range C)) →ₗ[E] (Fin d → Fin y → E) :=
    { toFun := fun v a => (v a).val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hmem (v : Fin d → ↥(LinearMap.range C)) : J v ∈ (LinearMap.range H).map k := by
    have hh (a : Fin d) : ∃ u, C u = (v a).val := (v a).property
    choose w hw using hh
    refine ⟨H (j w), ⟨j w, rfl⟩, ?_⟩
    rw [he]
    exact funext hw
  have hinj : Function.Injective (J.codRestrict ((LinearMap.range H).map k) hmem) := by
    intro v w e
    have e' : J v = J w := congrArg Subtype.val e
    exact funext fun i => Subtype.ext (congrFun e' i)
  have hle := (LinearMap.finrank_le_finrank_of_injective hinj).trans
    (Submodule.finrank_map_le k (LinearMap.range H))
  simpa only [Module.finrank_pi_fintype E, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] using hle






private theorem altRank (E : Type) [Field E] [CharZero E] (m n d : ℕ)
    (H : (Fin d → (Fin m → Fin n) → E) →ₗ[E] (Fin d → (Fin m → Fin n) → E))
    (hh : ∀ v j w, H v j w = ∑ σ : Equiv.Perm (Fin m),
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) * v j (w ∘ σ)) :
    Module.finrank E ↥(LinearMap.range H) = d * Nat.choose n m := by
  classical
  let S := {s : Finset (Fin n) // s.card = m}
  let rep : S → Fin m → Fin n := fun s => s.val.orderEmbOfFin s.property
  have mono (s : S) : StrictMono (rep s) := (s.val.orderEmbOfFin s.property).strictMono
  have im (s : S) : Finset.univ.image (rep s) = s.val :=
    Finset.image_orderEmbOfFin_univ s.val s.property
  have inj : Function.Injective rep := by
    intro s t h
    apply Subtype.ext
    rw [← im, ← im t, h]
  let ev : LinearMap.range H →ₗ[E] (Fin d × S → E) :=
    { toFun := fun v p => v.val p.1 (rep p.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have perm (v : Fin d → (Fin m → Fin n) → E) (j : Fin d)
      (w : Fin m → Fin n) (τ : Equiv.Perm (Fin m)) :
      H v j w = (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : E) * H v j (w ∘ τ) := by
    rw [hh, hh, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Equiv.Perm (Fin m) => (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) * v j (w ∘ σ))]
    apply Finset.sum_congr rfl
    intro σ _
    change (((Equiv.Perm.sign (τ * σ) : ℤˣ) : ℤ) : E) * v j ((w ∘ τ) ∘ σ) = _
    rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, mul_assoc]
  have ei : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨_, v, rfl⟩ hv
    apply Subtype.ext
    funext j w
    change H v j w = 0
    by_cases hw : Function.Injective w
    · let s : S := ⟨Finset.univ.image w, by
        rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin]⟩
      have hs : w ∘ Tuple.sort w = rep s :=
        Finset.orderEmbOfFin_unique s.property
          (fun i => Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          ((Tuple.monotone_sort w).strictMono_of_injective (hw.comp (Tuple.sort w).injective))
      have hz : H v j (rep s) = 0 := congrFun hv (j, s)
      rw [perm v j w (Tuple.sort w), hs, hz, mul_zero]
    · unfold Function.Injective at hw
      push Not at hw
      obtain ⟨a, b, hab, hne⟩ := hw
      have he : w ∘ Equiv.swap a b = w := by
        funext i
        simp only [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h h
        · rw [h, hab]
        · rw [h, hab]
        · rfl
      have hh' := perm v j w (Equiv.swap a b)
      rw [he, Equiv.Perm.sign_swap hne] at hh'
      have hz : -H v j w = H v j w := by simpa using hh'.symm
      exact neg_eq_self.mp hz
  have es : Function.Surjective ev := by
    intro y
    let v : Fin d → (Fin m → Fin n) → E :=
      fun j => Function.extend rep (fun s => y (j, s)) 0
    refine ⟨⟨H v, v, rfl⟩, ?_⟩
    funext ⟨j, s⟩
    change H v j (rep s) = y (j, s)
    rw [hh, Fintype.sum_eq_single (1 : Equiv.Perm (Fin m))]
    · simpa [v] using inj.extend_apply (fun t => y (j, t)) (0 : (Fin m → Fin n) → E) s
    · intro σ hσ
      have hout : ¬ ∃ t, rep t = rep s ∘ σ := by
        rintro ⟨t, ht⟩
        have hmono : Monotone (rep s ∘ σ) := ht ▸ (mono t).monotone
        have hcomp := Tuple.unique_monotone (τ := 1) hmono (mono s).monotone
        exact hσ (Equiv.ext fun i => (mono s).injective (congrFun hcomp i))
      unfold v
      rw [Function.extend_apply' _ _ _ hout]
      exact mul_zero _
  rw [(LinearEquiv.ofBijective ev ⟨ei, es⟩).finrank_eq, Module.finrank_pi, Fintype.card_prod]
  simp [S, Fintype.card_finset_len]

set_option maxHeartbeats 1400000 in
theorem Conjectures.LanglandsBridges.UnramifiedTwistScalarRank : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E]
      (Γ : Type) [AddCommGroup Γ] (bad : ℕ → Finset Γ)
      (g m r : ℕ) (b : Γ → ℕ) (t : ℤ → ℕ),
      1 < g → 2 * g - 2 < m →
      (∀ n : ℕ, (0 < n → ∃ x : Γ, n • x ≠ 0)) →
      (∀ n : ℕ, (0 < n → Set.Finite {x : Γ | n • x = 0})) →
      let good := fun x : Γ => ∀ e : ℕ, (0 < e → e ≤ m → e • x ∉ bad e)
      (∀ x, (good x → ∃ s sw h : ℕ,
        h ≤ 27 * s ∧ b x + h = 27 * (2 * g - 2 + s) + sw)) →
      let V := fun n : ℕ => Fin n → E
      let fixed := fun i : ℤ => 27 ^ r * t i
      let Word := fun n : ℕ => Fin m → Fin n
      let Vec := fun (i : ℤ) (n : ℕ) => Fin (fixed i) → Word n → E
      let alt := fun (i : ℤ) (n : ℕ) (v : Vec i n) (j : Fin (fixed i)) (w : Word n) =>
        ∑ σ : Equiv.Perm (Fin m), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) * v j (w ∘ σ)
      Infinite Γ ∧
      ∃ exceptions : Finset Γ,
        (∀ x, (x ∉ exceptions → good x ∧ 54 * (g - 1) ≤ b x)) ∧
        ∀ (i : ℤ) (l h u c o a z : ℕ)
          (L : V l →ₗ[E] V h) (T : V h →ₗ[E] V u)
          (F : V c →ₗ[E] V h) (G : V h →ₗ[E] V o)
          (bd : V a →ₗ[E] V h) (pr : V h →ₗ[E] V z)
          (D : V a →ₗ[E] V z),
          LinearMap.range L = LinearMap.ker pr →
          LinearMap.range bd = LinearMap.ker T →
          T.comp F = 0 → G.comp L = 0 →
          (D = pr.comp bd ∨ D = -(pr.comp bd)) →
          let rank := Module.finrank E ↥(LinearMap.range (G.comp F))
          let scalar := Module.finrank E ↥(LinearMap.range D)
          (∀ x : Γ, (x ∉ exceptions →
            ∀ (p y : ℕ) (push : V p →ₗ[E] V c)
              (ord : V p →ₗ[E] Vec i (b x))
              (pull : V o →ₗ[E] V y)
              (inc : Vec i (b x) →ₗ[E] V y),
              Function.Surjective push → Function.Surjective ord →
              Function.Injective pull → Function.Injective inc →
              (∀ v, pull (G (F (push v))) = inc (alt i (b x) (ord v))) →
              rank = fixed i * Nat.choose (b x) m ∧ rank ≤ scalar)) ∧
          (∀ (p y : ℕ) (C : V p →ₗ[E] V y)
            (j : (Fin (fixed i) → V p) →ₗ[E] V c)
            (k : V o →ₗ[E] (Fin (fixed i) → V y)),
            Nat.choose (27 * (g - 1)) m ≤ Module.finrank E ↥(LinearMap.range C) →
            (∀ v, k (G (F (j v))) = fun a => C (v a)) →
            fixed i * Nat.choose (27 * (g - 1)) m ≤ scalar)) := by
  classical
  intro E _ _ _ Γ _ bad g m r b t hg hm hn hf good hb V fixed Word Vec alt
  have hinf : Infinite Γ := by
    constructor
    intro h
    letI := Fintype.ofFinite Γ
    obtain ⟨x,hx⟩ := hn (Fintype.card Γ) Fintype.card_pos
    exact hx card_nsmul_eq_zero
  have hpre (e : ℕ) (he : 0 < e) : Set.Finite {x : Γ | e • x ∈ bad e} := by
    apply Set.Finite.of_finite_fibers (fun x : Γ => e • x)
    · apply (bad e).finite_toSet.subset
      rintro _ ⟨z,hz,rfl⟩
      exact hz
    · rintro _ ⟨z,_,rfl⟩
      apply ((hf e he).image (fun y => y + z)).subset
      intro x hx
      have h : e • x = e • z := hx.2
      exact ⟨x - z, by simp [nsmul_sub, h], sub_add_cancel x z⟩
  have hu : Set.Finite (⋃ e ∈ Finset.Icc 1 m, {x : Γ | e • x ∈ bad e}) :=
    (Finset.Icc 1 m).finite_toSet.biUnion (fun e he => hpre e (Finset.mem_Icc.mp he).1)
  refine ⟨hinf, hu.toFinset, ?_, ?_⟩
  · intro x hx
    have hgood : good x := by
      intro e he hem heq
      exact hx (hu.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_Icc.mpr ⟨he,hem⟩, heq⟩))
    obtain ⟨s,sw,h,h1,h2⟩ := hb x hgood
    exact ⟨hgood, by omega⟩
  intro i l h u c o a z L T F G bd pr D hL hbd hT hG hD rank scalar
  have hs : rank ≤ scalar := scalarBound E l h u c o a z L T F G bd pr D hL hbd hT hG hD
  constructor
  · intro x _ p y push ord pull inc hp ho hpull hinc he
    refine ⟨?_,hs⟩
    let H : Vec i (b x) →ₗ[E] Vec i (b x) :=
      { toFun := alt i (b x)
        map_add' := by
          intro v v'
          funext j w
          simp [alt, Vec, mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro a v
          funext j w
          simp [alt, Vec, Finset.mul_sum, mul_left_comm] }
    have hr := altRank E m (b x) (fixed i) H (by intros; rfl)
    have eq : (pull.comp (G.comp F)).comp push = (inc.comp H).comp ord :=
      LinearMap.ext he
    have em := congrArg LinearMap.range eq
    rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hp),
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr ho),
      LinearMap.range_comp (G.comp F), LinearMap.range_comp H] at em
    exact (Submodule.equivMapOfInjective pull hpull (G.comp F).range).finrank_eq.trans
      ((congrArg (fun p : Submodule E (V y) => Module.finrank E ↥p) em).trans
        ((Submodule.equivMapOfInjective inc hinc H.range).finrank_eq.symm.trans hr))
  · intro p y C j k hlo he
    exact (Nat.mul_le_mul_left (fixed i) hlo).trans
      ((blockBound E _ c o p y (G.comp F) C j k he).trans hs)
