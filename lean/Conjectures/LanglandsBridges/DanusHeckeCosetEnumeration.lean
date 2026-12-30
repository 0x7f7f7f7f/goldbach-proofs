import Mathlib

theorem Conjectures.LanglandsBridges.DanusHeckeCosetEnumeration : (by
  classical
  exact
    ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      (J : Subgroup G) (h : G → ℂ),
      IsOpen (J : Set G) → IsCompact (Function.support h) →
      (∀ x, ∀ j ∈ J, h (j*x) = h x ∧ h (x*j) = h x) →
      ∃ n : ℕ, ∃ g : Fin n → G,
        (∀ x, h x ≠ 0 ↔ ∃ i, (g i)⁻¹ * x ∈ J) ∧
        (∀ i k, (g i)⁻¹ * g k ∈ J → i = k) ∧
        ∀ j ∈ J, ∃ σ : Equiv.Perm (Fin n), ∀ i,
          h (g (σ i)) = h (g i) ∧ (g (σ i))⁻¹ * j * g i ∈ J) := by
  classical
  intro G _ _ _ J h hJ hcomp hinv
  let mk : G → G ⧸ J := QuotientGroup.mk
  let Q : Set (G ⧸ J) := mk '' Function.support h
  have hQ_fin : Q.Finite := by
    have hcov : Function.support h ⊆ ⋃ x : G, (fun y => x⁻¹ * y) ⁻¹' (J : Set G) := by
      intro x _
      exact Set.mem_iUnion.mpr ⟨x, by simp⟩
    obtain ⟨S, hS⟩ := hcomp.elim_finite_subcover
      (fun x : G => (fun y => x⁻¹ * y) ⁻¹' (J : Set G))
      (fun x => hJ.preimage (continuous_const.mul continuous_id))
      hcov
    refine (S.image mk).finite_toSet.subset ?_
    rintro q ⟨y, hy, rfl⟩
    obtain ⟨x, hxS, hxy⟩ := Set.mem_iUnion₂.mp (hS hy)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxS, QuotientGroup.eq.mpr hxy⟩)
  let F : Finset (G ⧸ J) := hQ_fin.toFinset
  let n : ℕ := F.card
  let e : Fin n ≃ F := F.equivFin.symm
  have hmem : ∀ i : Fin n, ∃ x : G, h x ≠ 0 ∧ mk x = (e i).val := by
    intro i
    have hi : (e i).val ∈ Q := hQ_fin.mem_toFinset.mp (e i).property
    simpa [Q, Function.mem_support] using hi
  let g : Fin n → G := fun i => Classical.choose (hmem i)
  have hg_ne : ∀ i, h (g i) ≠ 0 := fun i => (Classical.choose_spec (hmem i)).1
  have hg_mk : ∀ i, mk (g i) = (e i).val := fun i => (Classical.choose_spec (hmem i)).2
  have h1 : ∀ x, h x ≠ 0 ↔ ∃ i, (g i)⁻¹ * x ∈ J := by
    intro x
    constructor
    · intro hx
      have hxF : mk x ∈ F := hQ_fin.mem_toFinset.mpr ⟨x, hx, rfl⟩
      refine ⟨e.symm ⟨mk x, hxF⟩, ?_⟩
      apply QuotientGroup.eq.mp
      change mk (g (e.symm ⟨mk x, hxF⟩)) = mk x
      rw [hg_mk, e.apply_symm_apply]
    · rintro ⟨i, hi⟩
      have hx : g i * ((g i)⁻¹ * x) = x := by group
      have := (hinv (g i) ((g i)⁻¹ * x) hi).2
      rw [hx] at this
      rw [this]
      exact hg_ne i
  have h2 : ∀ i k, (g i)⁻¹ * g k ∈ J → i = k := by
    intro i k hik
    have hmk : mk (g i) = mk (g k) := QuotientGroup.eq.mpr hik
    rw [hg_mk, hg_mk] at hmk
    exact e.injective (Subtype.ext hmk)
  refine ⟨n, g, h1, h2, ?_⟩
  intro j hj
  have hstep : ∀ a ∈ J, ∀ i : Fin n, ∃ k : Fin n, (g k)⁻¹ * (a * g i) ∈ J := by
    intro a ha i
    refine (h1 (a * g i)).mp ?_
    rw [(hinv (g i) a ha).1]
    exact hg_ne i
  let f : Fin n → Fin n := fun i => Classical.choose (hstep j hj i)
  let f' : Fin n → Fin n := fun i => Classical.choose (hstep j⁻¹ (J.inv_mem hj) i)
  have hf : ∀ i, (g (f i))⁻¹ * (j * g i) ∈ J :=
    fun i => Classical.choose_spec (hstep j hj i)
  have hf' : ∀ i, (g (f' i))⁻¹ * (j⁻¹ * g i) ∈ J :=
    fun i => Classical.choose_spec (hstep j⁻¹ (J.inv_mem hj) i)
  have hlinv : Function.LeftInverse f' f := by
    intro i
    apply h2
    have hprod : ((g (f' (f i)))⁻¹ * (j⁻¹ * g (f i))) * ((g (f i))⁻¹ * (j * g i)) ∈ J :=
      J.mul_mem (hf' (f i)) (hf i)
    convert hprod using 1
    group
  have hrinv : Function.RightInverse f' f := by
    intro i
    apply h2
    have hprod : ((g (f (f' i)))⁻¹ * (j * g (f' i))) * ((g (f' i))⁻¹ * (j⁻¹ * g i)) ∈ J :=
      J.mul_mem (hf (f' i)) (hf' i)
    convert hprod using 1
    group
  let σ : Equiv.Perm (Fin n) := ⟨f, f', hlinv, hrinv⟩
  refine ⟨σ, fun i => ?_⟩
  have hmem' : (g (σ i))⁻¹ * j * g i ∈ J := by
    simpa [σ, mul_assoc] using hf i
  refine ⟨?_, hmem'⟩
  have hmul : g (σ i) * ((g (σ i))⁻¹ * (j * g i)) = j * g i := by group
  have hr : h (g (σ i) * ((g (σ i))⁻¹ * (j * g i))) = h (g (σ i)) :=
    (hinv (g (σ i)) _ (hf i)).2
  rw [hmul] at hr
  rw [← hr, (hinv (g i) j hj).1]
