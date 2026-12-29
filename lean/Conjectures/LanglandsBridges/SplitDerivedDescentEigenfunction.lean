import Mathlib

private theorem seEigen {k X G : Type} [Field k] (t : X → k) (E : X → Module.End k (G → k))
    (level : Set (G → k))
    (hp : ∀ f ∈ level, ∃ P : Submodule k (G → k), f ∈ P ∧
      FiniteDimensional k ↥P ∧ (∀ w ∈ P, w ∈ level) ∧
      (∀ i w, (w ∈ P → E i w ∈ P)))
    (hc : ∀ i j f, (f ∈ level → E i (E j f) = E j (E i f)))
    (hn : ∀ i f, (f ∈ level → ∃ m : ℕ, 0 < m ∧
      ((E i - t i • (1 : Module.End k (G → k))) ^ m) f = 0))
    (h : ∃ f ∈ level, f ≠ 0) :
    ∃ f ∈ level, f ≠ 0 ∧ ∀ i, E i f = t i • f := by
  classical
  let good (P : Submodule k (G → k)) :=
    P ≠ ⊥ ∧ FiniteDimensional k ↥P ∧ (∀ w ∈ P, w ∈ level) ∧
    ∀ i w, w ∈ P → E i w ∈ P
  have hex : ∃ n : ℕ, ∃ P : Submodule k (G → k), good P ∧ Module.finrank k ↥P = n := by
    obtain ⟨f, hf, hf0⟩ := h
    obtain ⟨P, hP, hfin, hlev, hstab⟩ := hp f hf
    exact ⟨_, P, ⟨P.ne_bot_iff.mpr ⟨f, hP, hf0⟩, hfin, hlev, hstab⟩, rfl⟩
  obtain ⟨P, ⟨hne, hfin, hlev, hstab⟩, hr⟩ := Nat.find_spec hex
  obtain ⟨f, hf, hf0⟩ := P.ne_bot_iff.mp hne
  refine ⟨f, hlev f hf, hf0, fun i => ?_⟩
  let A := E i - t i • (1 : Module.End k (G → k))
  have hA (x : G → k) : A x = E i x - t i • x := rfl
  have hstabA (x : G → k) (hx : x ∈ P) : A x ∈ P :=
    P.sub_mem (hstab i x hx) (P.smul_mem (t i) hx)
  -- Follow a nonzero vector until the last nonzero iterate.
  have witness (m : ℕ) (x : G → k) (hx : x ∈ P) (hx0 : x ≠ 0) (hm : (A ^ m) x = 0) :
      ∃ y ∈ P, y ≠ 0 ∧ A y = 0 := by
    induction m generalizing x with
    | zero =>
      rw [pow_zero] at hm
      exact False.elim (hx0 hm)
    | succ m ih =>
      by_cases hy : A x = 0
      · exact ⟨x, hx, hx0, hy⟩
      rw [pow_succ] at hm
      exact ih (A x) (hstabA _ hx) hy hm
  obtain ⟨m, _, hm⟩ := hn i f (hlev _ hf)
  obtain ⟨y, hy, hy0, hyA⟩ := witness m f hf hf0 hm
  let Q := P ⊓ LinearMap.ker A
  have hle : Q ≤ P := inf_le_left
  -- Commutation preserves the kernel, so minimality makes Q equal to P.
  have hQ : good Q := by
    refine ⟨Q.ne_bot_iff.mpr ⟨y, ⟨hy, hyA⟩, hy0⟩,
      Submodule.finiteDimensional_of_le hle, fun x hx => hlev x (hle hx), ?_⟩
    rintro j x ⟨hx, hAx⟩
    refine ⟨hstab j _ hx, ?_⟩
    change A x = 0 at hAx
    change A (E j x) = 0
    rw [hA] at hAx ⊢
    rw [hc i j x (hlev _ hx), ← map_smul, ← map_sub, hAx, map_zero]
  have hge : Module.finrank k ↥P ≤ Module.finrank k ↥Q := by
    rw [hr]
    exact Nat.find_min' hex ⟨Q, hQ, rfl⟩
  have heq : Q = P := le_antisymm hle (by
    by_contra hnot
    exact hge.not_gt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hnot)))
  have hk : A f = 0 := (show f ∈ Q by rw [heq]; exact hf).2
  exact sub_eq_zero.mp ((hA f).symm.trans hk)

private theorem seIndex {k A L Γ : Type} [Field k] [CommGroup A] [CommGroup L] [Group Γ]
    (n : ℕ) (art : Fin n → A →* Γ) (α : Fin n → Γ →* kˣ)
    (deg : A →* L) (L₀ : Subgroup A) :
    let chi := fun u => ∏ i, α i (art i u)
    let full := fun N : Subgroup A =>
      (∀ x ∈ N, (deg x = 1 → x = 1)) ∧ Finite (L ⧸ N.map deg)
    full L₀ → (∀ i, Set.Finite (Set.range (α i))) →
    ∃ N : Subgroup A, N ≤ L₀ ∧ full N ∧ ∀ u ∈ N, chi u = 1 := by
  intro chi full h₀ hα
  let H (i : Fin n) := (α i).ker.comap (art i)
  let K := ⨅ i, H i
  have : K.FiniteIndex := by
    apply Subgroup.finiteIndex_iInf
    intro i
    have : Finite (α i).range := (hα i).to_subtype
    dsimp [H]
    infer_instance
  refine ⟨L₀ ⊓ K, inf_le_left, ⟨fun x hx => h₀.1 x hx.1, ?_⟩, ?_⟩
  · have hK : K.IsFiniteRelIndex L₀ := Subgroup.isFiniteRelIndex_of_finiteIndex
    have hrel : (L₀ ⊓ K).IsFiniteRelIndex L₀ :=
      Subgroup.IsFiniteRelIndex.inf (by infer_instance) hK
    have hfull : (L₀.map deg).IsFiniteRelIndex ⊤ :=
      Subgroup.isFiniteRelIndex_top_iff.mpr (Subgroup.finiteIndex_iff_finite_quotient.mpr h₀.2)
    exact Subgroup.finiteIndex_iff_finite_quotient.mp
      (Subgroup.isFiniteRelIndex_top_iff.mp ((hrel.map deg).trans hfull))
  · intro u hu
    exact Finset.prod_eq_one (fun i _ => Subgroup.mem_iInf.mp hu.2 i)

theorem Conjectures.LanglandsBridges.SplitDerivedDescentEigenfunction : (by
  classical
  exact
    ∀ (k G H I A L Γ X Y Δ F : Type) [Group Δ] [Group F] [Field k] [CharZero k]
      [Group G] [Group H] [Fintype I] [CommGroup A] [CommGroup L] [Group Γ]
      (D : I → Type) [∀ i, Group (D i)] (d : (∀ i, D i) →* H)
      (inc : H →* G) (K : Subgroup G) (J : Subgroup H) (U : ∀ i, Subgroup (D i))
      (a : H → (∀ i, D i) ≃* (∀ i, D i))
      (W : ∀ i, Submodule k (D i → k))
      (V : Submodule k ((∀ i, D i) → k)) (B : Submodule k (H → k))
      (M : Submodule k (G → k))
      (E : X → Module.End k (G → k)) (σ : F →* Δ)
      (r : X → ℕ) (γ : ∀ i, Fin (r i) → F) (test : ∀ i, (Fin (r i) → Δ) → k)
      (T : X → Module.End k (G → k)) (sat : Y → X) (hecke : Y → Module.End k (G → k))
      (z : A → G) (ν : G →* kˣ) (χ₀ : A →* kˣ)
      (n : ℕ) (art : Fin n → A →* Γ) (α : Fin n → Γ →* kˣ)
      (deg : A →* L) (L₀ : Subgroup A),
      let t := fun i => test i (fun j => σ (γ i j))
      let fixed := fun {F : Type} [Group F] (P : Subgroup F) (f : F → k) =>
        ∀ x b, (b ∈ P → f (x * b) = f x)
      let prod := fun f : ∀ i, D i → k => fun x : ∀ i, D i => ∏ i, f i (x i)
      let KD : Subgroup (∀ i, D i) := Subgroup.pi Set.univ U
      let chi := fun u => ∏ i, α i (art i u)
      let twist := fun (f : G → k) x => (ν x : k) * f x
      let level := {f : G → k | f ∈ M ∧ fixed K f}
      let full := fun N : Subgroup A =>
        (∀ x ∈ N, (deg x = 1 → x = 1)) ∧ Finite (L ⧸ N.map deg)
      (∀ f : ∀ i, D i → k, ((∀ i, f i ∈ W i) → prod f ∈ V)) →
      (∀ b ∈ B, ∀ h : H, (fun x => b (d x * h)) ∈ V) →
      a 1 = 1 → (∀ h, (∀ x, d (a h x) = h * d x * h⁻¹) ∧
        (∀ x ∈ KD, d x ∈ J)) →
      (∀ h (v : (∀ i, D i) → k),
        (v ∈ V → fixed (KD.map (a h).toMonoidHom) v →
          ∃ f ∈ M, (∀ x g, (g ∈ K → f (x * (inc h * g * (inc h)⁻¹)) = f x)) ∧
            ∀ x, f (inc (d x)) = v x)) →
      (∀ f ∈ M, ∀ h : G, (fun x => f (x * h)) ∈ M) →
      (∀ f ∈ level, ∃ P : Submodule k (G → k), f ∈ P ∧
        FiniteDimensional k ↥P ∧ (∀ w ∈ P, w ∈ level) ∧
        (∀ i w, (w ∈ P → E i w ∈ P))) →
      (∀ i j f, (f ∈ level → E i (E j f) = E j (E i f))) →
      (∀ i f, (f ∈ level → ∃ m : ℕ, 0 < m ∧
        ((E i - t i • (1 : Module.End k (G → k))) ^ m) f = 0)) →
      (∀ f ∈ level, ∀ i, T i (twist f) = twist (E i f)) →
      (∀ f ∈ level, ∀ y, hecke y (twist f) = T (sat y) (twist f)) →
      (∀ f ∈ M, ∀ x u, f (x * z u) = (χ₀ u : k) * f x) →
      (∀ u, chi u = χ₀ u * ν (z u)) →
      (∀ g ∈ K, ν g = 1) → full L₀ →
      (((∀ i, ∃ v ∈ W i, v ≠ 0 ∧ fixed (U i) v) ∨
        (∃ b ∈ B, b ≠ 0 ∧ fixed J b)) →
        ∃ f ∈ M, ∃ g : G → k, g = twist f ∧ g ≠ 0 ∧ fixed K g ∧
          (∀ i, T i g = t i • g) ∧
          (∀ y, hecke y g = t (sat y) • g) ∧
          (∀ x u, g (x * z u) = (chi u : k) * g x) ∧
          (∀ N : Subgroup A, ((∀ u ∈ N, chi u = 1) →
            ∀ u ∈ N, ∀ x, g (x * z u) = g x)) ∧
          ((∀ i, Set.Finite (Set.range (α i))) →
            ∃ N : Subgroup A, N ≤ L₀ ∧ full N ∧ ∀ u ∈ N, ∀ x, g (x * z u) = g x))) := by
  classical
  intro k G H I A L Γ X Y Δ F _ _ _ _ _ _ _ _ _ _ D _ d inc K J U a W V B M E σ
    r γ test T sat hecke z ν χ₀ n art α deg L₀ t fixed prod KD chi twist level full
    hp hb ha hd hlift hright hf hc hn ht hy hz hchi hK hL hin
  have haux (h : H) (v : (∀ i, D i) → k) (hv : v ∈ V) (hne : v ≠ 0)
      (hfix : fixed (KD.map (a h).toMonoidHom) v) : ∃ f ∈ level, f ≠ 0 := by
    obtain ⟨f, hm, hconj, he⟩ := hlift h v hv hfix
    refine ⟨fun x => f (x * (inc h)⁻¹), ⟨hright f hm _, ?_⟩, ?_⟩
    · intro x g hg
      change f (x * g * (inc h)⁻¹) = f (x * (inc h)⁻¹)
      convert hconj (x * (inc h)⁻¹) g hg using 2
      group
    · intro h0
      apply hne
      funext x
      have ho := congrFun h0 (inc (d x) * inc h)
      simpa [he] using ho
  have hlev : ∃ f ∈ level, f ≠ 0 := by
    rcases hin with hw | ⟨b, hm, hnz, hfix⟩
    · choose w hw hw0 hfix using hw
      have hne (i : I) : ∃ x, w i x ≠ 0 := Function.ne_iff.mp (hw0 i)
      choose x hx using hne
      apply haux 1 (prod w) (hp w hw)
      · intro h0
        exact (Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)) (congrFun h0 x)
      · rw [ha]
        intro y g hg
        obtain ⟨b, hb, rfl⟩ := hg
        change (∏ i, w i (y i * b i)) = ∏ i, w i (y i)
        exact Finset.prod_congr rfl fun i _ => hfix i _ _ (hb i (Set.mem_univ i))
    · obtain ⟨h, hne⟩ := Function.ne_iff.mp hnz
      apply haux h _ (hb b hm h)
      · intro hz'
        exact hne (by simpa using congrFun hz' 1)
      · intro y g hg
        obtain ⟨b', hb', rfl⟩ := hg
        change b (d (y * a h b') * h) = b (d y * h)
        rw [map_mul, (hd h).1, show d y * (h * d b' * h⁻¹) * h = d y * h * d b' by group]
        exact hfix _ _ ((hd h).2 _ hb')
  obtain ⟨f, hlevel, hne, he⟩ := seEigen t E level hf hc hn hlev
  have hg (x : G) (u : A) : twist f (x * z u) = (chi u : k) * twist f x := by
    simp only [twist, hchi, hz f hlevel.1, map_mul, Units.val_mul]
    ring
  have hg' (u : A) (hu : chi u = 1) (x : G) : twist f (x * z u) = twist f x := by
    rw [hg, hu, Units.val_one, one_mul]
  have heig (i : X) : T i (twist f) = t i • twist f := by
    rw [ht f hlevel, he]
    funext x
    simp [twist, mul_left_comm]
  refine ⟨f, hlevel.1, twist f, rfl, ?_, ?_, heig, ?_, hg, fun _ h u hu => hg' u (h u hu), ?_⟩
  · intro h0
    apply hne
    funext x
    exact (mul_eq_zero.mp (congrFun h0 x : (ν x : k) * f x = 0)).resolve_left (ν x).ne_zero
  · intro x g hgk
    simp [twist, hlevel.2 x g hgk, hK g hgk]
  · intro y
    rw [hy f hlevel y, heig]
  · intro ha
    obtain ⟨N, hsub, hnfull, hN⟩ := seIndex n art α deg L₀ hL ha
    exact ⟨N, hsub, hnfull, fun u hu => hg' u (hN u hu)⟩
