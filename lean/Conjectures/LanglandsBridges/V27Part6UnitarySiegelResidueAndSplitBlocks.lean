import Mathlib


private theorem split_part : (by
  classical
  exact
    ∀ (m : ℕ), 0 < m →
      let I := Fin m
      let S := Finset I
      ∀ (K : Type) [Field K] [Algebra ℂ K]
        (O : Subalgebra ℂ K) (ev : K →ₗ[ℂ] ℂ) (x : I → K),
        ev 1 = 1 → (∀ a ∈ O, ∀ b ∈ O, ev (a*b) = ev a * ev b) →
        (∀ i, x i ∈ O ∧ x i ≠ 0 ∧ ev (x i) = 0) →
        let den := fun s : S => ∏ i ∈ s, x i
        let Δ := den Finset.univ
        ∀ (G Y V Z D J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
          [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
          (ρ : G →* Module.End ℂ V) (σ : G →* Module.End ℂ Z)
          (act : G → Y → Y) (E : V →ₗ[ℂ] (Y → K))
          (C : V → D → S → K) (A : V →ₗ[ℂ] Z)
          (r : D → Z →ₗ[ℂ] ℂ) (res : V →ₗ[ℂ] (Y → ℂ))
          (B : V → J → S → K) (L : J → (Y → ℂ) →ₗ[ℂ] ℂ)
          (U H₀ : Type) [AddCommGroup U] [Module ℂ U] [Group H₀]
          (π : H₀ →* Module.End ℂ U) (atOne : Z →ₗ[ℂ] U)
          (W : J → U →ₗ[ℂ] ℂ) (polar : I → K),
          let trans := fun (g : G) (f : Y → ℂ) => fun y => f (act g y)
          let total := fun (v : V) (y : Y) => Δ * E v y
          let sum := fun f : S → K => ∑ s, f s
          (∀ v y, res v y = ev (total v y)) →
          Function.Surjective A → Nontrivial Z →
          (∀ g v, A (ρ g v) = σ g (A v)) →
          (∀ U : Submodule ℂ Z, (∀ g, ∀ z ∈ U, σ g z ∈ U) → U = ⊥ ∨ U = ⊤) →
          (∀ v, ∃ U : Subgroup G, IsCompact (U : Set G) ∧
            IsOpen (U : Set G) ∧ ∀ g ∈ U, ρ g v = v) →
          (∀ i, x i * polar i ∈ O ∧ ev (x i * polar i) ≠ 0) →
          (∀ v d s, ∃ a ∈ O, C v d s = a * ∏ i ∈ s, polar i) →
          (∀ v d, ev (Δ * C v d Finset.univ) = r d (A v)) →
          (∀ v (a : K →ₗ[ℂ] ℂ), (∀ d, a (sum (C v d)) = 0) → ∀ y, a (E v y) = 0) →
          (∀ (g : G) v, ∃ (n : ℕ) (f : Fin n → K) (w : Fin n → V),
            (∀ i, f i ∈ O ∧ ev (f i) = 0) ∧
            ∀ y, E (ρ g v) y - E v (act g y) = ∑ i, f i * E (w i) y) →
          (∀ v, (∀ y, total v y ∈ O) → ∀ j, L j (res v) = ev (Δ * sum (B v j))) →
          (∀ v j s, ∃ a ∈ O, B v j s = a * ∏ i ∈ s, polar i) →
          (∀ v j, ev (Δ * B v j Finset.univ) = W j (atOne (A v))) →
          atOne ≠ 0 → (∀ h z, ∃ w, atOne w = π h (atOne z)) →
          (∀ M : Submodule ℂ U, (∀ h, ∀ x ∈ M, π h x ∈ M) → M = ⊥ ∨ M = ⊤) →
          (∀ j, W j ≠ 0) → Nonempty J →
          (∀ v, A v = 0 → res v = 0) →
          (∀ j, ∃ v, L j (res v) ≠ 0) →
          (∀ g v, res (ρ g v) = trans g (res v)) →
          LinearMap.range res ≠ ⊥ ∧
          (∀ M : Submodule ℂ (Y → ℂ), M ≤ LinearMap.range res →
            (∀ g, ∀ f ∈ M, trans g f ∈ M) → M = ⊥ ∨ M = LinearMap.range res) ∧
          ∃ T : Z ≃ₗ[ℂ] ↥(LinearMap.range res),
            (∀ v, (T (A v)).val = res v) ∧
            ∀ (P H R : Type) [Group H] [AddCommGroup R] [Module ℂ R]
              (h : H →* G) (τ : H →* Module.End ℂ R)
              (e : Z ≃ₗ[ℂ] (P →₀ R)),
              (∀ g z i, e (σ (h g) z) i = τ g (e z i)) →
              ∃ p : ↥(LinearMap.range res) ≃ₗ[ℂ] (P →₀ R),
                ∀ g f i, p (T (σ (h g) (T.symm f))) i = τ g (p f i)) := by
  classical
  intro m _ I S K _ _ O ev x _ _ _ den Δ G Y V Z D J _ _ _ _ _ _ _
    ρ σ act E C A r res B L U H₀ _ _ _ π atOne W polar trans total sum
    _ hA _ hσ hirr _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hker hn htrans
  obtain ⟨j⟩ := hJ
  obtain ⟨v₀, hv₀⟩ := hn j
  have hnz : res v₀ ≠ 0 := fun h => hv₀ (h ▸ map_zero (L j))
  obtain ⟨s, hs⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hA)
  let f := res.comp s
  have hf (v : V) : f (A v) = res v := by
    have h : A (s (A v) - v) = 0 := by
      rw [map_sub, show A (s (A v)) = A v from DFunLike.congr_fun hs (A v), sub_self]
    exact sub_eq_zero.mp ((map_sub res _ _).symm.trans (hker _ h))
  have heq (g : G) (z : Z) : f (σ g z) = trans g (f z) := by
    obtain ⟨v, rfl⟩ := hA z
    rw [← hσ, hf, hf, htrans]
  have hinj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine (hirr (LinearMap.ker f) ?_).resolve_right ?_
    · intro g z hz
      change f z = 0 at hz
      change f (σ g z) = 0
      rw [heq, hz]
      rfl
    · intro he
      apply hnz
      rw [← hf]
      exact LinearMap.mem_ker.mp (he.symm ▸ Submodule.mem_top : A v₀ ∈ LinearMap.ker f)
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hz := LinearMap.mem_range_self res v₀
    rw [he, Submodule.mem_bot] at hz
    exact hnz hz
  · intro M hM hstable
    have hi : ∀ g, ∀ z ∈ M.comap f, σ g z ∈ M.comap f := by
      intro g z hz
      change f (σ g z) ∈ M
      rw [heq]
      exact hstable g _ hz
    rcases hirr _ hi with hb | ht
    · left
      refine eq_bot_iff.mpr ?_
      intro y hy
      obtain ⟨v, rfl⟩ := hM hy
      have h : A v ∈ M.comap f := by
        change f (A v) ∈ M
        rwa [hf]
      rw [hb, Submodule.mem_bot] at h
      rw [Submodule.mem_bot]
      exact hker v h
    · right
      refine le_antisymm hM ?_
      rintro _ ⟨v, rfl⟩
      rw [← hf]
      exact (show A v ∈ M.comap f by rw [ht]; exact Submodule.mem_top)
  · let F := res.rangeRestrict.comp s
    have hF (v : V) : (F (A v)).val = res v := hf v
    have hb : Function.Bijective F := by
      refine ⟨fun z w h => hinj (congrArg Subtype.val h), ?_⟩
      rintro ⟨_, v, rfl⟩
      exact ⟨A v, Subtype.ext (hF v)⟩
    let T := LinearEquiv.ofBijective F hb
    refine ⟨T, hF, ?_⟩
    intro P H R _ _ _ h τ e he
    refine ⟨T.symm.trans e, ?_⟩
    intro g y i
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, he]


private theorem pole_part : (by
  classical
  exact
    ∀ (m : ℕ), 0 < m →
      let I := Fin m
      let S := Finset I
      ∀ (K : Type) [Field K] [Algebra ℂ K]
        (O : Subalgebra ℂ K) (ev : K →ₗ[ℂ] ℂ) (x : I → K),
        ev 1 = 1 → (∀ a ∈ O, ∀ b ∈ O, ev (a*b) = ev a * ev b) →
        (∀ i, x i ∈ O ∧ x i ≠ 0 ∧ ev (x i) = 0) →
        let den := fun s : S => ∏ i ∈ s, x i
        let Δ := den Finset.univ
        ∀ (G Y V Z D J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
          [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
          (ρ : G →* Module.End ℂ V) (σ : G →* Module.End ℂ Z)
          (act : G → Y → Y) (E : V →ₗ[ℂ] (Y → K))
          (C : V → D → S → K) (A : V →ₗ[ℂ] Z)
          (r : D → Z →ₗ[ℂ] ℂ) (res : V →ₗ[ℂ] (Y → ℂ))
          (B : V → J → S → K) (L : J → (Y → ℂ) →ₗ[ℂ] ℂ)
          (U H₀ : Type) [AddCommGroup U] [Module ℂ U] [Group H₀]
          (π : H₀ →* Module.End ℂ U) (atOne : Z →ₗ[ℂ] U)
          (W : J → U →ₗ[ℂ] ℂ) (polar : I → K),
          let trans := fun (g : G) (f : Y → ℂ) => fun y => f (act g y)
          let total := fun (v : V) (y : Y) => Δ * E v y
          let sum := fun f : S → K => ∑ s, f s
          (∀ v y, res v y = ev (total v y)) →
          Function.Surjective A → Nontrivial Z →
          (∀ g v, A (ρ g v) = σ g (A v)) →
          (∀ U : Submodule ℂ Z, (∀ g, ∀ z ∈ U, σ g z ∈ U) → U = ⊥ ∨ U = ⊤) →
          (∀ v, ∃ U : Subgroup G, IsCompact (U : Set G) ∧
            IsOpen (U : Set G) ∧ ∀ g ∈ U, ρ g v = v) →
          (∀ i, x i * polar i ∈ O ∧ ev (x i * polar i) ≠ 0) →
          (∀ v d s, ∃ a ∈ O, C v d s = a * ∏ i ∈ s, polar i) →
          (∀ v d, ev (Δ * C v d Finset.univ) = r d (A v)) →
          (∀ v (a : K →ₗ[ℂ] ℂ), (∀ d, a (sum (C v d)) = 0) → ∀ y, a (E v y) = 0) →
          (∀ (g : G) v, ∃ (n : ℕ) (f : Fin n → K) (w : Fin n → V),
            (∀ i, f i ∈ O ∧ ev (f i) = 0) ∧
            ∀ y, E (ρ g v) y - E v (act g y) = ∑ i, f i * E (w i) y) →
          (∀ v, (∀ y, total v y ∈ O) → ∀ j, L j (res v) = ev (Δ * sum (B v j))) →
          (∀ v j s, ∃ a ∈ O, B v j s = a * ∏ i ∈ s, polar i) →
          (∀ v j, ev (Δ * B v j Finset.univ) = W j (atOne (A v))) →
          atOne ≠ 0 → (∀ h z, ∃ w, atOne w = π h (atOne z)) →
          (∀ M : Submodule ℂ U, (∀ h, ∀ x ∈ M, π h x ∈ M) → M = ⊥ ∨ M = ⊤) →
          (∀ j, W j ≠ 0) → Nonempty J →
          (∀ v y, total v y ∈ O) ∧
          (∀ v d, ev (Δ * sum (C v d)) = r d (A v)) ∧
          (∀ v j, ev (Δ * sum (B v j)) = W j (atOne (A v)))) := by
  classical
  intro m _ I S K _ _ O ev x _ hev hx den Δ G Y V Z D J _ _ _ _ _ _ _ ρ σ act E C A r res B L
    U H₀ _ _ _ π atOne W polar trans total sum _ _ _ _ _ _ hp hC hr ha _ _ hB hW _ _ _ _ _
  have main (f : S → K) (hf : ∀ s, ∃ a ∈ O, f s = a * ∏ i ∈ s, polar i) :
      Δ * sum f ∈ O ∧ ev (Δ * sum f) = ev (Δ * f Finset.univ) := by
    have term (s : S) : Δ * f s ∈ O ∧ (s ≠ Finset.univ → ev (Δ * f s) = 0) := by
      obtain ⟨a,ha,hfs⟩ := hf s
      have fac : Δ * f s = (∏ i ∈ Finset.univ \ s, x i) * (a * ∏ i ∈ s, x i * polar i) := by
        unfold Δ den
        rw [hfs,← Finset.prod_sdiff (f := x) (Finset.subset_univ s),Finset.prod_mul_distrib]
        ring
      have hreg : a * (∏ i ∈ s, x i * polar i) ∈ O :=
        O.mul_mem ha (O.prod_mem fun i _ => (hp i).1)
      rw [fac]
      refine ⟨O.mul_mem (O.prod_mem fun i _ => (hx i).1) hreg,?_⟩
      intro hs
      have hn : ∃ i, i ∉ s := by
        by_contra! h
        exact hs (Finset.eq_univ_of_forall h)
      obtain ⟨i,hi⟩ := hn
      have hmem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩
      rw [← Finset.mul_prod_erase _ x hmem,mul_assoc,hev _ (hx i).1 _
        (O.mul_mem (O.prod_mem fun j _ => (hx j).1) hreg),(hx i).2.2,zero_mul]
    unfold sum
    rw [Finset.mul_sum]
    refine ⟨O.sum_mem fun s _ => (term s).1,?_⟩
    rw [map_sum,Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
    exact fun s _ hs => (term s).2 hs
  refine ⟨?_,fun v d => (main _ (hC v d)).2.trans (hr v d),
    fun v j => (main _ (hB v j)).2.trans (hW v j)⟩
  intro v y
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff O.toSubmodule (total v y)).mp
  intro φ hφ
  exact ha v (φ.comp (LinearMap.mul ℂ K Δ)) (fun d =>
    (Submodule.mem_dualAnnihilator φ).mp hφ _ (main _ (hC v d)).1) y

theorem Conjectures.LanglandsBridges.V27Part6UnitarySiegelResidueAndSplitBlocks : (by
  classical
  exact
    (∀ (k : ℕ) (a : Fin k → ℂ) (u : Fin k → ℕ) (z : ℂ),
      (∀ i, ‖a i‖ = 1 ∧ 0 < u i) → ‖z‖ < 1 →
        (∏ i, (1 - a i * z^(u i))) ≠ 0) ∧
    ∀ (m : ℕ), 0 < m →
      let I := Fin m
      let S := Finset I
      ∀ (K : Type) [Field K] [Algebra ℂ K]
        (O : Subalgebra ℂ K) (ev : K →ₗ[ℂ] ℂ) (x : I → K),
        ev 1 = 1 → (∀ a ∈ O, ∀ b ∈ O, ev (a*b) = ev a * ev b) →
        (∀ i, x i ∈ O ∧ x i ≠ 0 ∧ ev (x i) = 0) →
        let den := fun s : S => ∏ i ∈ s, x i
        let Δ := den Finset.univ
        ∀ (G Y V Z D J : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
          [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
          (ρ : G →* Module.End ℂ V) (σ : G →* Module.End ℂ Z)
          (act : G → Y → Y) (E : V →ₗ[ℂ] (Y → K))
          (C : V → D → S → K) (A : V →ₗ[ℂ] Z)
          (r : D → Z →ₗ[ℂ] ℂ) (res : V →ₗ[ℂ] (Y → ℂ))
          (B : V → J → S → K) (L : J → (Y → ℂ) →ₗ[ℂ] ℂ)
          (U H₀ : Type) [AddCommGroup U] [Module ℂ U] [Group H₀]
          (π : H₀ →* Module.End ℂ U) (atOne : Z →ₗ[ℂ] U)
          (W : J → U →ₗ[ℂ] ℂ) (polar : I → K),
          let trans := fun (g : G) (f : Y → ℂ) => fun y => f (act g y)
          let total := fun (v : V) (y : Y) => Δ * E v y
          let sum := fun f : S → K => ∑ s, f s
          (∀ v y, res v y = ev (total v y)) →
          Function.Surjective A → Nontrivial Z →
          (∀ g v, A (ρ g v) = σ g (A v)) →
          (∀ U : Submodule ℂ Z, (∀ g, ∀ z ∈ U, σ g z ∈ U) → U = ⊥ ∨ U = ⊤) →
          (∀ v, ∃ U : Subgroup G, IsCompact (U : Set G) ∧
            IsOpen (U : Set G) ∧ ∀ g ∈ U, ρ g v = v) →
          (∀ i, x i * polar i ∈ O ∧ ev (x i * polar i) ≠ 0) →
          (∀ v d s, ∃ a ∈ O, C v d s = a * ∏ i ∈ s, polar i) →
          (∀ v d, ev (Δ * C v d Finset.univ) = r d (A v)) →
          (∀ v (a : K →ₗ[ℂ] ℂ), (∀ d, a (sum (C v d)) = 0) → ∀ y, a (E v y) = 0) →
          (∀ (g : G) v, ∃ (n : ℕ) (f : Fin n → K) (w : Fin n → V),
            (∀ i, f i ∈ O ∧ ev (f i) = 0) ∧
            ∀ y, E (ρ g v) y - E v (act g y) = ∑ i, f i * E (w i) y) →
          (∀ v, (∀ y, total v y ∈ O) → ∀ j, L j (res v) = ev (Δ * sum (B v j))) →
          (∀ v j s, ∃ a ∈ O, B v j s = a * ∏ i ∈ s, polar i) →
          (∀ v j, ev (Δ * B v j Finset.univ) = W j (atOne (A v))) →
          atOne ≠ 0 → (∀ h z, ∃ w, atOne w = π h (atOne z)) →
          (∀ M : Submodule ℂ U, (∀ h, ∀ x ∈ M, π h x ∈ M) → M = ⊥ ∨ M = ⊤) →
          (∀ j, W j ≠ 0) → Nonempty J →
          (∀ v y, total v y ∈ O) ∧
          (∀ v d, ev (Δ * sum (C v d)) = r d (A v)) ∧
          (∀ j, ∃ v, L j (res v) ≠ 0) ∧
          (∀ g v, res (ρ g v) = trans g (res v)) ∧
          (∀ f ∈ LinearMap.range res, ∃ U : Subgroup G, IsCompact (U : Set G) ∧
            IsOpen (U : Set G) ∧ ∀ g ∈ U, trans g f = f) ∧
          LinearMap.range res ≠ ⊥ ∧
          (∀ M : Submodule ℂ (Y → ℂ), M ≤ LinearMap.range res →
            (∀ g, ∀ f ∈ M, trans g f ∈ M) → M = ⊥ ∨ M = LinearMap.range res) ∧
          ∃ T : Z ≃ₗ[ℂ] ↥(LinearMap.range res),
            (∀ v, (T (A v)).val = res v) ∧
            ∀ (P H R : Type) [Group H] [AddCommGroup R] [Module ℂ R]
              (h : H →* G) (τ : H →* Module.End ℂ R)
              (e : Z ≃ₗ[ℂ] (P →₀ R)),
              (∀ g z i, e (σ (h g) z) i = τ g (e z i)) →
              ∃ p : ↥(LinearMap.range res) ≃ₗ[ℂ] (P →₀ R),
                ∀ g f i, p (T (σ (h g) (T.symm f))) i = τ g (p f i)) := by
  classical
  constructor
  · intro k a u z ha hz
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    intro heq
    have hlt := pow_lt_one₀ (norm_nonneg z) hz (ha i).2.ne'
    have he := congrArg norm heq
    rw [norm_one,norm_mul,(ha i).1,one_mul,norm_pow] at he
    exact hlt.ne he.symm
  intro m hm I S K _ _ O ev x he1 hem hx den Δ G Y V Z D J _ _ _ _ _ _ _
    ρ σ act E C A r res B L U H₀ _ _ _ π atOne W polar trans total sum
    hres hA hnz hσ hir hsm hpol hC hc hdetect herr hL hB hb hOne hπ hU hW hJ
  obtain ⟨hO,hc',hb'⟩ := pole_part m hm K O ev x he1 hem hx G Y V Z D J
    ρ σ act E C A r res B L U H₀ π atOne W polar
    hres hA hnz hσ hir hsm hpol hC hc hdetect herr hL hB hb hOne hπ hU hW hJ
  have hn (j : J) : ∃ v, L j (res v) ≠ 0 := by
    have hs : Function.Surjective atOne := by
      rcases hU (LinearMap.range atOne) (by
        rintro h _ ⟨z,rfl⟩
        exact hπ h z) with h | h
      · exact (hOne (LinearMap.range_eq_bot.mp h)).elim
      exact LinearMap.range_eq_top.mp h
    by_contra! bad
    apply hW j
    apply LinearMap.ext
    intro u
    obtain ⟨z,rfl⟩ := hs u
    obtain ⟨v,rfl⟩ := hA z
    rw [← hb' v j,← hL v (hO v) j,bad]
    rfl
  have equi (g : G) (v : V) : res (ρ g v) = trans g (res v) := by
    funext y
    change res (ρ g v) y = res v (act g y)
    rw [hres,hres,← sub_eq_zero,← map_sub]
    unfold total
    obtain ⟨n,f,w,hf,he⟩ := herr g v
    rw [← mul_sub,he,Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_left_comm,hem _ (hf i).1 _ (hO (w i) y),(hf i).2,zero_mul]
  have ker (v : V) (h : A v = 0) : res v = 0 := by
    funext y
    rw [hres]
    let a : K →ₗ[ℂ] ℂ := ev.comp (Algebra.lmul ℂ K Δ)
    apply hdetect v a _ y
    intro d
    change ev (Δ * sum (C v d)) = _
    rw [hc',h,map_zero]
  refine ⟨hO,hc',hn,equi,?_,split_part m hm K O ev x he1 hem hx G Y V Z D J
    ρ σ act E C A r res B L U H₀ π atOne W polar
    hres hA hnz hσ hir hsm hpol hC hc hdetect herr hL hB hb hOne hπ hU hW hJ ker hn equi⟩
  rintro _ ⟨v,rfl⟩
  obtain ⟨M,hcM,hoM,hfM⟩ := hsm v
  exact ⟨M,hcM,hoM,fun g hg => by rw [← equi,hfM g hg]⟩
