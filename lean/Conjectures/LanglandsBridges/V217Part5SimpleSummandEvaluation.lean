import Mathlib

theorem Conjectures.LanglandsBridges.V217Part5SimpleSummandEvaluation : (by
  classical
  exact
    ∀ (G I : Type) [Group G] [Fintype I] (J : I → Type) [∀ i, Fintype (J i)]
      (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      [∀ i, FiniteDimensional ℂ (V i)] [∀ i, Nontrivial (V i)]
      (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (ρ : ∀ i, Representation ℂ G (V i)) (σ : Representation ℂ G W)
      (e : ∀ i, J i → V i →ₗ[ℂ] W),
      (∀ i, ∀ U : Submodule ℂ (V i),
        (∀ g : G, ∀ x ∈ U, ρ i g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      (∀ i j, i ≠ j → ∀ f : V i →ₗ[ℂ] V j,
        (∀ g x, f (ρ i g x) = ρ j g (f x)) → f = 0) →
      (∀ i j g x, e i j (ρ i g x) = σ g (e i j x)) →
      (∀ i, LinearIndependent ℂ (e i)) →
      let ev := fun x : (i : I) → J i → V i => ∑ i, ∑ j, e i j (x i j)
      Function.Injective ev ∧
      (∑ i, Fintype.card (J i) * Module.finrank ℂ (V i)) ≤ Module.finrank ℂ W ∧
      (Function.Surjective ev ↔
        (∑ i, Fintype.card (J i) * Module.finrank ℂ (V i)) = Module.finrank ℂ W)) := by
  classical
  intro G I _ _ J _ V _ _ _ _ W _ _ _ ρ σ e hirr hdisj heq hli ev
  let pr0 : ∀ i (_ : J i), (∀ i, J i → V i) →ₗ[ℂ] V i := fun i j =>
    (LinearMap.proj (R := ℂ) (φ := fun _ : J i => V i) j).comp (LinearMap.proj (R := ℂ) (φ := fun i => J i → V i) i)
  let evL : (∀ i, J i → V i) →ₗ[ℂ] W := ∑ i, ∑ j, (e i j).comp (pr0 i j)
  have hev : ∀ x, evL x = ∑ i, ∑ j, e i j (x i j) := fun x => by
    simp only [evL, LinearMap.sum_apply, LinearMap.comp_apply]; rfl
  have hschur : ∀ i, ∀ f : V i →ₗ[ℂ] V i, (∀ g x, f (ρ i g x) = ρ i g (f x)) → ∃ c : ℂ, ∀ x, f x = c • x := by
    intro i f hf
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    refine ⟨c, fun x => ?_⟩
    have h1 := (hirr i (Module.End.eigenspace f c) (fun g x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [hf, hx, map_smul])).resolve_left hc
    have h2 : x ∈ Module.End.eigenspace f c := by rw [h1]; trivial
    exact Module.End.mem_eigenspace_iff.mp h2
  let act : G → (∀ i, J i → V i) → (∀ i, J i → V i) := fun g x i j => ρ i g (x i j)
  have hact : ∀ g x, evL (act g x) = σ g (evL x) := fun g x => by
    rw [hev, hev, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => heq i j g _
  let supp : (∀ i, J i → V i) → Finset (Σ i, J i) := fun x => Finset.univ.filter fun q => x q.1 q.2 ≠ 0
  have hsupp : ∀ x q, q ∉ supp x → x q.1 q.2 = 0 := fun x q hq => by
    by_contra h
    exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have key : ∀ n : ℕ, ∀ x, evL x = 0 → (supp x).card < n → x = 0 := by
    intro n
    induction n with
    | zero => intro x _ h; exact absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hn
      by_contra hx0
      obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hx0
      obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hi0
      have hq0 : (⟨i0, j0⟩ : Σ i, J i) ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩
      let pr : ∀ q : (Σ i, J i), (∀ i, J i → V i) →ₗ[ℂ] V q.1 := fun q => pr0 q.1 q.2
      let K : Submodule ℂ (∀ i, J i → V i) := LinearMap.ker evL ⊓ ⨅ q : {q // q ∉ supp x}, LinearMap.ker (pr q.1)
      have hK : ∀ y, y ∈ K ↔ evL y = 0 ∧ ∀ q, q ∉ supp x → y q.1 q.2 = 0 := by
        intro y
        simp only [K, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
        rfl
      have hKa : ∀ g y, y ∈ K → act g y ∈ K := by
        intro g y hy
        obtain ⟨h1, h2⟩ := (hK y).mp hy
        refine (hK _).mpr ⟨by rw [hact, h1, map_zero], fun q hq => ?_⟩
        change ρ q.1 g (y q.1 q.2) = 0
        rw [h2 q hq, map_zero]
      have hxK : x ∈ K := (hK x).mpr ⟨hx, hsupp x⟩
      let p : K →ₗ[ℂ] V i0 := (pr ⟨i0, j0⟩).comp K.subtype
      have hpi : Function.Injective p := by
        refine (injective_iff_map_eq_zero p).mpr fun y hy => Subtype.ext (ih y.1 ((hK _).mp y.2).1 ?_)
        refine lt_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨_, hq0, ?_⟩)) (Nat.lt_succ_iff.mp hn)
        · intro q hq
          by_contra h
          exact (Finset.mem_filter.mp hq).2 (((hK _).mp y.2).2 q h)
        · intro h
          exact (Finset.mem_filter.mp h).2 hy
      have hps : LinearMap.range p = ⊤ := by
        refine (hirr i0 _ ?_).resolve_left ?_
        · rintro g _ ⟨y, rfl⟩
          exact ⟨⟨act g y.1, hKa g _ y.2⟩, rfl⟩
        · intro h
          have h1 : p ⟨x, hxK⟩ ∈ LinearMap.range p := ⟨_, rfl⟩
          rw [h] at h1
          exact hj0 ((Submodule.mem_bot ℂ).mp h1)
      let ε : K ≃ₗ[ℂ] V i0 := LinearEquiv.ofBijective p ⟨hpi, LinearMap.range_eq_top.mp hps⟩
      have hεa : ∀ g v, (ε.symm (ρ i0 g v)).1 = act g (ε.symm v).1 := by
        intro g v
        have h1 : ε.symm (ρ i0 g v) = ⟨act g (ε.symm v).1, hKa g _ (ε.symm v).2⟩ := by
          apply ε.injective
          rw [LinearEquiv.apply_symm_apply]
          have h2 : p (ε.symm v) = v := ε.apply_symm_apply v
          change ρ i0 g v = ρ i0 g (p (ε.symm v))
          rw [h2]
        rw [h1]
      let φ : ∀ q : (Σ i, J i), V i0 →ₗ[ℂ] V q.1 := fun q => ((pr q).comp K.subtype).comp ε.symm.toLinearMap
      have hφa : ∀ q g v, φ q (ρ i0 g v) = ρ q.1 g (φ q v) := by
        intro q g v
        change (ε.symm (ρ i0 g v)).1 q.1 q.2 = _
        rw [hεa]; rfl
      choose c hc using fun j => hschur i0 (φ ⟨i0, j⟩) (hφa ⟨i0, j⟩)
      have hsum : ∑ j, c j • e i0 j = 0 := by
        refine LinearMap.ext fun v => ?_
        have h1 : evL (ε.symm v).1 = 0 := ((hK _).mp (ε.symm v).2).1
        rw [hev, Finset.sum_eq_single i0] at h1
        · rw [LinearMap.sum_apply, LinearMap.zero_apply, ← h1]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 : (ε.symm v).1 i0 j = c j • v := hc j v
          rw [h2, map_smul]; rfl
        · intro i _ hi
          refine Finset.sum_eq_zero fun j _ => ?_
          have h2 : (ε.symm v).1 i j = 0 :=
            LinearMap.congr_fun (hdisj i0 i (Ne.symm hi) (φ ⟨i, j⟩) (hφa ⟨i, j⟩)) v
          rw [h2, map_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hc0 := Fintype.linearIndependent_iff.mp (hli i0) c hsum j0
      obtain ⟨v, hv⟩ := exists_ne (0 : V i0)
      have h3 : φ ⟨i0, j0⟩ v = v := ε.apply_symm_apply v
      rw [hc j0 v, hc0, zero_smul] at h3
      exact hv h3.symm
  have hinj : Function.Injective evL := (injective_iff_map_eq_zero evL).mpr fun x hx => key _ x hx (Nat.lt_succ_self _)
  have heve : ev = evL := funext fun x => (hev x).symm
  have hdim : Module.finrank ℂ (∀ i, J i → V i) = ∑ i, Fintype.card (J i) * Module.finrank ℂ (V i) := by
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [heve, ← hdim]
  refine ⟨hinj, LinearMap.finrank_le_finrank_of_injective hinj, fun hs => ?_, fun h => ?_⟩
  · exact (LinearEquiv.ofBijective evL ⟨hinj, hs⟩).finrank_eq
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp hinj
