import Mathlib

theorem Conjectures.LanglandsBridges.V220Part2PerfectCycleLimits : (by
  classical
  exact
    ∀ (R W V U : Type) [CommRing R] [AddCommGroup W] [Module R W]
      [AddCommGroup V] [Module R V] [AddCommGroup U] [Module R U]
      [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace U]
      [CompactSpace W] [CompactSpace V] [T2Space V] [IsTopologicalAddGroup V]
      (a : W →ₗ[R] V) (b : V →ₗ[R] U)
      (F : ℕ → Submodule R V) (G : ℕ → Submodule R U),
      Continuous a → Continuous b → b.comp a = 0 → Antitone F → Antitone G →
      (∀ i, IsClosed (F i : Set V) ∧ IsClosed (G i : Set U) ∧ F i ≤ (G i).comap b) →
      (⨅ i, F i) = ⊥ → (⨅ i, G i) = ⊥ →
      ∀ x : ℕ → V, (∀ i, b (x i) ∈ G i) →
      (∀ i, x (i+1) - x i ∈ LinearMap.range a ⊔ F i) →
      ∃ v : V, b v = 0 ∧ (∀ i, v - x i ∈ LinearMap.range a ⊔ F i) ∧
        ∀ w : V, ((∀ i, w - x i ∈ LinearMap.range a ⊔ F i) ↔
          w - v ∈ LinearMap.range a)) := by
  intro R W V U _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b F G ha hb hba hF hG hFG hFinf hGinf x hbx hxstep
  have hsup_closed : ∀ i, IsClosed ((LinearMap.range a ⊔ F i : Submodule R V) : Set V) := by
    intro i
    have hr : IsCompact (Set.range a) := by
      simpa [Set.image_univ] using isCompact_univ.image ha
    have hfi : IsCompact (F i : Set V) := (hFG i).1.isCompact
    have heq : ((LinearMap.range a ⊔ F i : Submodule R V) : Set V) =
        (fun p : V × V => p.1 + p.2) '' (Set.range a ×ˢ (F i : Set V)) := by
      ext z
      simp only [SetLike.mem_coe, Submodule.mem_sup, LinearMap.mem_range, Set.mem_image,
        Set.mem_prod, Prod.exists]
      constructor
      · rintro ⟨_, ⟨w, rfl⟩, f, hf, rfl⟩
        exact ⟨a w, f, ⟨⟨w, rfl⟩, hf⟩, rfl⟩
      · rintro ⟨_, f, ⟨⟨w, rfl⟩, hf⟩, rfl⟩
        exact ⟨a w, ⟨w, rfl⟩, f, hf, rfl⟩
    rw [heq]
    exact ((hr.prod hfi).image continuous_add).isClosed
  let S : ℕ → Set V := fun i => {v | v - x i ∈ LinearMap.range a ⊔ F i}
  have hS_closed : ∀ i, IsClosed (S i) := fun i =>
    (hsup_closed i).preimage (continuous_id.sub continuous_const)
  have hS_ne : ∀ i, (S i).Nonempty := fun i =>
    ⟨x i, by simp [S]⟩
  have hS_step : ∀ i, S (i + 1) ⊆ S i := by
    intro i v hv
    have hv' : v - x (i + 1) ∈ LinearMap.range a ⊔ F i :=
      sup_le_sup_left (hF (Nat.le_succ i)) _ hv
    have hsub : v - x i = (v - x (i + 1)) - (-(x (i + 1) - x i)) := by abel
    show v - x i ∈ LinearMap.range a ⊔ F i
    rw [hsub]
    exact Submodule.sub_mem _ hv' (Submodule.neg_mem _ (hxstep i))
  obtain ⟨v, hv⟩ : (⋂ i, S i).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      S hS_step hS_ne (hS_closed 0).isCompact hS_closed
  have hvS : ∀ i, v - x i ∈ LinearMap.range a ⊔ F i := Set.mem_iInter.mp hv
  have hbv : b v = 0 := by
    have hmem : b v ∈ ⨅ i, G i := by
      rw [Submodule.mem_iInf]
      intro i
      rcases Submodule.mem_sup.mp (hvS i) with ⟨_, ⟨y, rfl⟩, f, hf, hEq⟩
      have hby : b (a y) = 0 := congrArg (fun f : W →ₗ[R] U => f y) hba
      have hbf : b f ∈ G i := (hFG i).2.2 hf
      have hbsub : b (v - x i) = b f := by
        rw [← hEq, map_add, hby, zero_add]
      have hbvEq : b v = b (v - x i) - (- b (x i)) := by
        rw [map_sub]; abel
      rw [hbvEq, hbsub]
      exact Submodule.sub_mem _ hbf (Submodule.neg_mem _ (hbx i))
    rw [hGinf, Submodule.mem_bot] at hmem
    exact hmem
  refine ⟨v, hbv, hvS, ?_⟩
  intro w
  constructor
  · intro hw
    let T : ℕ → Set W := fun i => {y | w - v - a y ∈ F i}
    have hT_closed : ∀ i, IsClosed (T i) := fun i =>
      (hFG i).1.preimage (continuous_const.sub ha)
    have hT_step : ∀ i, T (i + 1) ⊆ T i := fun i y hy =>
      hF (Nat.le_succ i) hy
    have hT_ne : ∀ i, (T i).Nonempty := by
      intro i
      have hwv : w - v ∈ LinearMap.range a ⊔ F i := by
        have hEq : w - v = (w - x i) - (v - x i) := by abel
        rw [hEq]
        exact Submodule.sub_mem _ (hw i) (hvS i)
      rcases Submodule.mem_sup.mp hwv with ⟨_, ⟨y, rfl⟩, f, hf, hEq⟩
      refine ⟨y, ?_⟩
      show w - v - a y ∈ F i
      have : w - v - a y = f := by rw [← hEq]; abel
      rwa [this]
    obtain ⟨y, hy⟩ : (⋂ i, T i).Nonempty :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        T hT_step hT_ne (hT_closed 0).isCompact hT_closed
    have hzero : w - v - a y = 0 := by
      have hmem : w - v - a y ∈ ⨅ i, F i := by
        rw [Submodule.mem_iInf]
        exact fun i => Set.mem_iInter.mp hy i
      rw [hFinf, Submodule.mem_bot] at hmem
      exact hmem
    exact ⟨y, by rw [sub_eq_zero.mp hzero]⟩
  · intro hwv i
    have hwv' : w - v ∈ LinearMap.range a ⊔ F i :=
      Submodule.mem_sup_left hwv
    have hEq : w - x i = (w - v) - (-(v - x i)) := by abel
    rw [hEq]
    exact Submodule.sub_mem _ hwv' (Submodule.neg_mem _ (hvS i))
