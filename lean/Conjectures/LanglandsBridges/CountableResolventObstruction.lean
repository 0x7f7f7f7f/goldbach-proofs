import Mathlib

open Module Cardinal

theorem Conjectures.LanglandsBridges.CountableResolventObstruction : (
by
  classical
  exact
    ∀ (K V : Type) [Field K] [IsAlgClosed K] [Uncountable K]
      [AddCommGroup V] [Module K V] [Nontrivial V]
      (T : V →ₗ[K] V),
      (∃ s : ℕ → V, Submodule.span K (Set.range s) = ⊤) →
      let shift := fun (a : K) (x : V) => T x - a • x
      ((∃ (a : K) (x : V), x ≠ 0 ∧ T x = a • x) ∨
        Set.Countable {a : K | Function.Surjective (shift a)}) ∧
      (∃ a : K, ¬ Function.Bijective (shift a))
) := by
  classical
  intro K V _ _ _ _ _ _ T hs shift
  obtain ⟨s,hs⟩ := hs
  let S := {a : K | Function.Surjective (shift a)}
  by_cases h : ∃ (a : K) (x : V), x ≠ 0 ∧ T x = a • x
  · refine ⟨Or.inl h,?_⟩
    obtain ⟨a,x,hx,he⟩ := h
    exact ⟨a,fun hh => hx (hh.1 (by simp [shift,he]))⟩
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  choose v hv using fun a : S => a.property x
  have hv' (a : S) : T (v a) = x + (a:K) • v a := sub_eq_iff_eq_add.mp (hv a)
  have hnot : x ∉ Submodule.span K (Set.range v) := by
    intro hmem
    obtain ⟨F,hF,hxF⟩ := Submodule.mem_span_finite_of_mem_span hmem
    let U := Submodule.span K (F : Set V)
    have hi : ∀ y ∈ U, T y ∈ U := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a,rfl⟩ := hF hz
        rw [hv']
        exact U.add_mem hxF (U.smul_mem _ (Submodule.subset_span hz))
      | zero => simp
      | add _ _ _ _ h1 h2 => rw [map_add]; exact U.add_mem h1 h2
      | smul a _ _ h1 => rw [map_smul]; exact U.smul_mem _ h1
    have : Nontrivial U := ⟨⟨⟨x,hxF⟩,0,fun he => hx (congrArg Subtype.val he)⟩⟩
    have : FiniteDimensional K U := by unfold U; infer_instance
    obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue (T.restrict hi)
    obtain ⟨u,hu⟩ := ha.exists_hasEigenvector
    exact h ⟨a,u,fun h => hu.2 (Subtype.ext h),congrArg Subtype.val hu.apply_eq_smul⟩
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_le_ker_of_notMem hnot
  let P := T - (f.comp T).smulRight ((f x)⁻¹ • x)
  have li : LinearIndependent K v := by
    apply Module.End.eigenvectors_linearIndependent P S
    intro a
    constructor
    · rw [Module.End.mem_eigenspace_iff]
      have hz : f (v a) = 0 := hf' (Submodule.subset_span (Set.mem_range_self _))
      simp [P,hv',hz,smul_inv_smul₀ hf]
    · intro he
      exact hx (by simpa [he] using (hv' a).symm)
  have hcard := rank_span_le (R:=K) (Set.range s)
  rw [hs,rank_top] at hcard
  have hc : S.Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((li.cardinal_le_rank.trans hcard).trans
      (Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)))
  refine ⟨Or.inr hc,?_⟩
  by_contra! hall
  exact Set.not_countable_univ (hc.mono (fun a _ => (hall a).2))

