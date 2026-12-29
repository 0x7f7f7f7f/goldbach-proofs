import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimUnion
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimUpper
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TargetBox
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.HighSlots
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Regular

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k] [Infinite k] {a b s : ℕ} {τ : Fin 6 → ℕ}

private theorem lifted_bound {H : Type} [Finite H] {T : Set (H → k)}
    {G : (H → k) → Coord k} {S : Set (Coord k)}
    (h3 : τ 3 = 0) (h5 : τ 5 = 0) (hg : regular T G)
    (cov : ∀ x ∈ S, ∃ y ∈ T, G y = x) :
    dim {x | x ∈ locus (full a b τ) ∧ proj a b τ x ∈ S} ≤ ↑(Nat.card H + cost τ) := by
  let base := fun (z : H ⊕ High a b τ → k) (i : H) => z (.inl i)
  let extra := fun (z : H ⊕ High a b τ → k) (i : High a b τ) => z (.inr i)
  let R := base ⁻¹' T
  have hb : regular R base := fun i => reg.coord R (.inl i)
  have he : regular R extra := fun i => reg.coord R (.inr i)
  have hr := regular_recover a b τ (hg.comp hb (fun _ hz => hz)) he
  rw [← card_high a b h3 h5, ← Nat.card_sum]
  refine dim_param_le ?_ hr ?_
  · obtain ⟨F, hF⟩ := bounded_locus k (full a b τ)
    exact ⟨F, fun x hx => hF x hx.1⟩
  · intro x hx
    obtain ⟨y, hy, heq⟩ := cov _ hx.2
    refine ⟨Sum.elim y (high a b τ x), hy, ?_⟩
    change recover a b τ (G y) (high a b τ x) = x
    rw [heq]
    exact recover_proj hx.1.1

theorem dim_fiber (h3 : τ 3 = 0) (h5 : τ 5 = 0) (y : Coord k) :
    dim {x | x ∈ locus (full a b τ) ∧ proj a b τ x = y} ≤ ↑(cost τ) := by
  have hr : regular (Set.univ : Set (Empty → k)) (fun _ => y) :=
    fun i => reg.const _ (y i)
  have hc : ∀ x ∈ ({y} : Set (Coord k)), ∃ _v ∈ (Set.univ : Set (Empty → k)), y = x :=
    fun _ hx => ⟨0, Set.mem_univ _, (Set.mem_singleton_iff.mp hx).symm⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_empty, zero_add, Set.mem_singleton_iff] using
    lifted_bound (a := a) (b := b) (S := {y}) h3 h5 hr hc

private theorem bound_cut (hl : lo b ≤ s) :
    2 * a + 2 * b - cut a b s ≤ (4 * a + 5 * b) / 3 := by
  by_cases h : b = 0
  · subst b
    simp only [cut, ↓reduceIte]
    omega
  · simp only [lo, h, ↓reduceIte] at hl
    simp only [cut, h, ↓reduceIte]
    omega

private theorem bound_cost (ht : (∑ i, τ i) ≤ 1) : cost τ ≤ 42 := by
  rw [Fin.sum_univ_six] at ht
  unfold cost
  omega

theorem dim_full (ha : b ≤ a) (h3 : τ 3 = 0) (h5 : τ 5 = 0) (ht : (∑ i, τ i) ≤ 1)
    (hp : Set.MapsTo (proj (k := k) a b τ) (locus (full a b τ)) (locus (short a b)))
    (hcov : ∀ x ∈ locus (k := k) (short a b), ∃ s, lo b ≤ s ∧ s ≤ 2 * b ∧ x ∈ stratum a b s)
    (hg : ∀ s, lo b ≤ s → s ≤ 2 * b → ∃ G : Par k → Coord k, regular (target a b s) G ∧
      ∀ x ∈ stratum a b s, ∃ y ∈ target a b s, G y = x) :
    dim (locus (k := k) (full a b τ)) ≤ ↑((4 * a + 5 * b) / 3 + 42) := by
  refine dim_cover (Finset.Icc (lo b) (2 * b))
    (fun s => {x | x ∈ locus (full a b τ) ∧ proj a b τ x ∈ stratum a b s}) ?_ _ ?_
  · intro x hx
    obtain ⟨s, hl, hu, hs⟩ := hcov _ (hp hx)
    exact ⟨s, Finset.mem_Icc.mpr ⟨hl, hu⟩, hx, hs⟩
  · intro s hs
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    obtain ⟨G, hG, hsur⟩ := hg s hl hu
    have hr := hG.comp (regular_extend a b s (box a b s)) (fun _ hy => hy)
    refine le_trans (lifted_bound h3 h5 hr ?_) ?_
    · intro x hx
      obtain ⟨y, hy, heq⟩ := hsur x hx
      refine ⟨restrict a b s y, ?_, ?_⟩
      · change extend a b s (restrict a b s y) ∈ target a b s
        rwa [extend_restrict hy]
      · rw [Function.comp_apply, extend_restrict hy, heq]
    · rw [card_free ha hl hu]
      exact Nat.cast_le.mpr (Nat.add_le_add (bound_cut hl) (bound_cost ht))

end ETS
