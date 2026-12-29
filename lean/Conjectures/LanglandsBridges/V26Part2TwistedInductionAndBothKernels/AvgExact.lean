import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.AvgFinite

/-! Detection of twisted relations by finite sums, and exactness on subspaces. -/
noncomputable section

namespace TJ.Avg

variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]

variable {ρ : G →* Module.End ℂ U} {N : G → Prop} {ζ : G → ℂ} {S : Submodule ℂ U}

/-- Only finitely many translations and test vectors matter for a single relation. -/
theorem constraints {x : U} (hx : x ∈ R ρ N ζ S) :
    ∃ t : Finset G, ∃ u : Finset U, (∀ a ∈ t, N a) ∧ (∀ v ∈ u, v ∈ S) ∧
      ∀ A : Module.End ℂ U, (∀ a ∈ t, ∀ v ∈ u, A (ρ a v) = ζ a • A v) → A x = 0 := by
  classical
  unfold R at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, v, hv, rfl⟩ := hy
    refine ⟨{a}, {v}, by simpa using ha, by simpa using hv, ?_⟩
    intro A hA
    rw [map_sub, map_smul, hA a (by simp) v (by simp), sub_self]
  | zero =>
    exact ⟨∅, ∅, by simp, by simp, fun A _ => map_zero A⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨t, u, ht, hu, hx⟩ := ihx
    obtain ⟨t', u', ht', hu', hy⟩ := ihy
    refine ⟨t ∪ t', u ∪ u', ?_, ?_, ?_⟩
    · intro a ha
      exact (Finset.mem_union.mp ha).elim (ht a) (ht' a)
    · intro v hv
      exact (Finset.mem_union.mp hv).elim (hu v) (hu' v)
    · intro A hA
      have ex := hx A (fun a ha v hv => hA a (Finset.mem_union_left _ ha)
        v (Finset.mem_union_left _ hv))
      have ey := hy A (fun a ha v hv => hA a (Finset.mem_union_right _ ha)
        v (Finset.mem_union_right _ hv))
      rw [map_add, ex, ey, zero_add]
  | smul c x _ ih =>
    obtain ⟨t, u, ht, hu, hx⟩ := ih
    refine ⟨t, u, ht, hu, ?_⟩
    intro A hA
    rw [map_smul, hx A hA, smul_zero]

/-- A finite twisted sum killing a vector certifies a relation in any space
containing that vector. The same certificate works in a smaller space. -/
theorem mem_of_avg {x : U} (hx : x ∈ S) {s : Finset G} (hs : s.Nonempty)
    (hn : ∀ a ∈ s, N a ∧ ζ a ≠ 0) (hz : sumMap ρ ζ s x = 0) : x ∈ R ρ N ζ S := by
  have hm : (∑ a ∈ s, ((ζ a)⁻¹ • ρ a x - x)) ∈ R ρ N ζ S := by
    apply Submodule.sum_mem
    intro a ha
    have h : ρ a x - ζ a • x ∈ R ρ N ζ S :=
      Submodule.subset_span ⟨a, (hn a ha).1, x, hx, rfl⟩
    have h' := (R ρ N ζ S).smul_mem (ζ a)⁻¹ h
    rwa [smul_sub, inv_smul_smul₀ (hn a ha).2] at h'
  rw [Finset.sum_sub_distrib, ← sumMap_apply, hz, zero_sub, Finset.sum_const,
    ← Nat.cast_smul_eq_nsmul ℂ] at hm
  have hcard : (s.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have h := (R ρ N ζ S).smul_mem (s.card : ℂ)⁻¹ ((R ρ N ζ S).neg_mem hm)
  rwa [neg_neg, inv_smul_smul₀ hcard] at h

theorem exists_avg (h1 : ζ 1 = 1)
    (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover ρ N ζ S) {x : U} (hx : x ∈ R ρ N ζ S) :
    ∃ s : Finset G, s.Nonempty ∧ (∀ a ∈ s, N a ∧ ζ a ≠ 0) ∧ sumMap ρ ζ s x = 0 := by
  obtain ⟨t, u, ht, hu, he⟩ := constraints hx
  obtain ⟨K, htK, hK, hζ, ho⟩ := hc t ht
  obtain ⟨s, hs, hn, ha⟩ := finite_twisted ρ ζ K u h1
    (fun a ha b hb => hmul a (hK a ha) b (hK b hb)) hζ (fun v hv => ho v (hu v hv))
  exact ⟨s, hs, fun a h => ⟨hK a (hn a h).1, (hn a h).2⟩,
    he _ (fun a h v hv => (ha v hv a (htK a h)).1)⟩

theorem mem_iff_avg (h1 : ζ 1 = 1)
    (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover ρ N ζ S) {x : U} (hx : x ∈ S) :
    x ∈ R ρ N ζ S ↔
      ∃ s : Finset G, s.Nonempty ∧ (∀ a ∈ s, N a ∧ ζ a ≠ 0) ∧ sumMap ρ ζ s x = 0 := by
  refine ⟨exists_avg h1 hmul hc, ?_⟩
  rintro ⟨s, hs, hn, hz⟩
  exact mem_of_avg hx hs hn hz

theorem exact_le (h1 : ζ 1 = 1)
    (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover ρ N ζ S) (W : Submodule ℂ U) :
    W ⊓ R ρ N ζ S ≤ R ρ N ζ W := by
  intro x hx
  obtain ⟨s, hs, hn, hz⟩ := exists_avg h1 hmul hc hx.2
  exact mem_of_avg hx.1 hs hn hz

theorem exact_eq (h1 : ζ 1 = 1)
    (hmul : ∀ a, N a → ∀ b, N b → ζ (a*b) = ζ a * ζ b)
    (hc : Cover ρ N ζ S) {W : Submodule ℂ U} (hW : W ≤ S)
    (hstab : ∀ v ∈ W, ∀ a, N a → ρ a v ∈ W) :
    W ⊓ R ρ N ζ S = R ρ N ζ W := by
  refine le_antisymm (exact_le h1 hmul hc W) (Submodule.span_le.mpr ?_)
  rintro _ ⟨a, ha, v, hv, rfl⟩
  exact ⟨W.sub_mem (hstab v hv a ha) (W.smul_mem _ hv),
    Submodule.subset_span ⟨a, ha, v, hW hv, rfl⟩⟩

end TJ.Avg
