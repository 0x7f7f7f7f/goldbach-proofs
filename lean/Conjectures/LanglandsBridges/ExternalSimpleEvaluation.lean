import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.LanglandsBridges.ExternalSimpleEvaluation : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (G H : Type) [Group G] [Group H]
      (U V : Type) [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (σ : G →* Module.End k U) (ρ : G →* Module.End k V)
      (τ : H →* Module.End k V),
      (∀ g h, Commute (ρ g) (τ h)) →
      (∀ S : Submodule k U, (∀ g u, u ∈ S → σ g u ∈ S) → S = ⊥ ∨ S = ⊤) →
      (∀ S : Submodule k V, (∀ g v, v ∈ S → ρ g v ∈ S) →
        (∀ h v, v ∈ S → τ h v ∈ S) → S = ⊥ ∨ S = ⊤) →
      (∃ i : U →ₗ[k] V, i ≠ 0 ∧ ∀ g u, i (σ g u) = ρ g (i u)) →
      let M := Submodule.span k {f : U →ₗ[k] V | ∀ g u, f (σ g u) = ρ g (f u)}
      (∀ h f, f ∈ M → (τ h).comp f ∈ M) ∧
      (∀ N : Submodule k (U →ₗ[k] V), N ≤ M →
        (∀ h f, f ∈ N → (τ h).comp f ∈ N) → N = ⊥ ∨ N = M) ∧
      ∃ e : TensorProduct k U ↥M ≃ₗ[k] V,
        ∀ (u : U) (f : M), e (TensorProduct.tmul k u f) = f.val u) := by
  classical
  intro k _ _ G H _ _ U V _ _ _ _ _ _ σ ρ τ comm simple joint hi M
  obtain ⟨i, ine, ieq⟩ := hi
  have : Nontrivial U := by
    by_contra! h
    apply ine
    ext u
    rw [Subsingleton.elim u 0, map_zero, LinearMap.zero_apply]
  have equiv : ∀ f ∈ M, ∀ g u, f (σ g u) = ρ g (f u) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f h => exact h
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]
  have stable : ∀ h f, f ∈ M → (τ h).comp f ∈ M := by
    intro h f hf
    apply Submodule.subset_span
    intro g u
    simp only [LinearMap.comp_apply, equiv f hf]
    exact DFunLike.congr_fun (comm g h).eq.symm (f u)
  have scalar (a : Module.End k U) (ha : ∀ g u, a (σ g u) = σ g (a u)) :
      ∃ c : k, ∀ u, a u = c • u := by
    obtain ⟨c, hc⟩ := a.exists_eigenvalue
    obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
    refine ⟨c, ?_⟩
    have mem (u : U) : u ∈ LinearMap.ker (a - c • LinearMap.id) ↔ a u = c • u := by
      simp [sub_eq_zero]
    rcases simple (LinearMap.ker (a - c • LinearMap.id)) (by
      intro g u hu
      rw [mem, ha, (mem u).mp hu, map_smul]) with h | h
    · have hm := (mem x).mpr hx.apply_eq_smul
      rw [h] at hm
      exact (hx.2 hm).elim
    · intro u
      exact (mem u).mp (by rw [h]; trivial)
  let E : TensorProduct k U M →ₗ[k] V := TensorProduct.lift M.subtype.flip
  have eval (u : U) (f : M) : E (TensorProduct.tmul k u f) = f.val u := rfl
  have main (N : Submodule k (U →ₗ[k] V)) (sub : N ≤ M)
      (act : ∀ h f, f ∈ N → (τ h).comp f ∈ N) (ne : N ≠ ⊥) :
      N = M ∧ Function.Bijective E := by
    let S : Set V := {v | ∃ f ∈ N, ∃ u, f u = v}
    have full : Submodule.span k S = ⊤ := by
      refine (joint _ ?_ ?_).resolve_left ?_
      · intro g v hv
        induction hv using Submodule.span_induction with
        | mem v h =>
          obtain ⟨f, hf, u, rfl⟩ := h
          exact Submodule.subset_span ⟨f, hf, σ g u, equiv f (sub hf) g u⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
      · intro h v hv
        induction hv using Submodule.span_induction with
        | mem v hv =>
          obtain ⟨f, hf, u, rfl⟩ := hv
          exact Submodule.subset_span ⟨_, act h f hf, u, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx
      · intro h
        apply ne
        apply eq_bot_iff.mpr
        intro f hf
        change f = 0
        ext u
        have hv : f u ∈ Submodule.span k S := Submodule.subset_span ⟨f, hf, u, rfl⟩
        rw [h] at hv
        exact hv
    let P : Set (Submodule k V) := {W |
      (∀ g v, v ∈ W → ρ g v ∈ W) ∧
      ∃ s : V →ₗ[k] TensorProduct k U M, ∀ f : M, (∀ u, f.val u ∈ W) →
        f.val ∈ N ∧ ∀ u, s (f.val u) = TensorProduct.tmul k u f}
    have start : (⊥ : Submodule k V) ∈ P := by
      refine ⟨by simp, 0, ?_⟩
      intro f hf
      have hz : f = 0 := Subtype.ext (LinearMap.ext fun u => hf u)
      simp [hz]
    obtain ⟨W, ⟨gw, s, hs⟩, maximal⟩ := wellFounded_gt.has_min P ⟨_, start⟩
    have top : W = ⊤ := by
      suffices S ⊆ W by
        exact top_unique (full ▸ (Submodule.span_le.mpr this : Submodule.span k S ≤ W))
      rintro _ ⟨f, hf, u, rfl⟩
      by_contra out
      have fe := equiv f (sub hf)
      have ker : LinearMap.ker (W.mkQ.comp f) = ⊥ := by
        have mem (v : U) : v ∈ LinearMap.ker (W.mkQ.comp f) ↔ f v ∈ W := by simp
        refine (simple _ ?_).resolve_right ?_
        · intro g v hv
          rw [mem, fe]
          exact gw g _ ((mem v).mp hv)
        · intro h
          exact out ((mem u).mp (by rw [h]; trivial))
      obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective _ ker
      let p := q.comp W.mkQ
      have pf (v : U) : p (f v) = v := DFunLike.congr_fun hq v
      have pw (v : V) (hv : v ∈ W) : p v = 0 := by
        change q (Submodule.Quotient.mk v) = 0
        rw [(Submodule.Quotient.mk_eq_zero W).mpr hv, map_zero]
      let T := W ⊔ LinearMap.range f
      have gt : W < T := lt_of_le_not_ge le_sup_left fun h =>
        out (h ((le_sup_right : LinearMap.range f ≤ T) (LinearMap.mem_range_self f u)))
      apply maximal T _ gt
      have split (v : V) (hv : v ∈ T) : v - f (p v) ∈ W := by
        obtain ⟨w, hw, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
        simpa [pw w hw, pf] using hw
      have pe (g : G) (v : V) (hv : v ∈ T) : p (ρ g v) = σ g (p v) := by
        have h := pw _ (gw g _ (split v hv))
        rwa [map_sub, ← fe, map_sub, pf, sub_eq_zero] at h
      let F : M := ⟨f, sub hf⟩
      let b : U →ₗ[k] TensorProduct k U M := (TensorProduct.mk k U M).flip F
      refine ⟨?_, s.comp (LinearMap.id - f.comp p) + b.comp p, ?_⟩
      · intro g v hv
        obtain ⟨w, hw, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
        rw [map_add, ← fe]
        exact Submodule.add_mem _ ((le_sup_left : W ≤ T) (gw g w hw))
          ((le_sup_right : LinearMap.range f ≤ T) (LinearMap.mem_range_self f _))
      intro a ha
      obtain ⟨c, hc⟩ := scalar (p.comp a.val) (by
        intro g x
        simp only [LinearMap.comp_apply, equiv a.val a.property, pe g _ (ha x)])
      change ∀ x, p (a.val x) = c • x at hc
      have hr := hs (a - c • F) (by
        intro x
        change a.val x - c • f x ∈ W
        simpa only [hc, map_smul] using split _ (ha x))
      constructor
      · have h := N.add_mem hr.1 (N.smul_mem c hf)
        change a.val - c • f + c • f ∈ N at h
        simpa using h
      · intro x
        change s (a.val x - f (p (a.val x))) + TensorProduct.tmul k (p (a.val x)) F = _
        have h := hr.2 x
        change s (a.val x - c • f x) = _ at h
        rw [hc, map_smul, h, TensorProduct.smul_tmul, ← TensorProduct.tmul_add, sub_add_cancel]
    have allM (f : M) := hs f (by rw [top]; simp)
    refine ⟨le_antisymm sub (fun f hf => (allM ⟨f, hf⟩).1), ?_, ?_⟩
    · suffices Function.LeftInverse s E from this.injective
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul u f => exact (allM f).2 u
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    · apply LinearMap.range_eq_top.mp
      apply top_unique
      rw [← full]
      apply Submodule.span_le.mpr
      rintro _ ⟨f, hf, u, rfl⟩
      exact ⟨TensorProduct.tmul k u (⟨f, sub hf⟩ : M), rfl⟩
  have nz : M ≠ ⊥ := by
    intro h
    have hm : i ∈ M := Submodule.subset_span ieq
    rw [h] at hm
    exact ine hm
  refine ⟨stable, ?_, LinearEquiv.ofBijective E (main M le_rfl stable nz).2, eval⟩
  intro N sub act
  exact or_iff_not_imp_left.mpr fun h => (main N sub act h).1
