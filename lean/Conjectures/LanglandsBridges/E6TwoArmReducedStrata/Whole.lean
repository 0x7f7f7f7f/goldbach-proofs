import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Stratification

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k] [CharP k 2] [Infinite k] {a b : ℕ} {τ : Fin 6 → ℕ}

theorem result (ha : b ≤ a) (h3 : τ 3 = 0) (h5 : τ 5 = 0) :
    (∀ x ∈ locus (k := k) (short a b), ∃! s : ℕ, lo b ≤ s ∧ s ≤ 2*b ∧ x ∈ stratum a b s) ∧
    (∀ s : ℕ, lo b ≤ s → s ≤ 2*b →
      dim (stratum (k := k) a b s) = ↑(2*a+2*b-cut a b s) ∧
      ∃ (f : Coord k → Par k) (g : Par k → Coord k),
        regular (stratum a b s) f ∧ regular (target a b s) g ∧
        Set.MapsTo f (stratum a b s) (target a b s) ∧
        Set.MapsTo g (target a b s) (stratum a b s) ∧
        (∀ x ∈ stratum a b s, g (f x) = x ∧
          ∀ i, f x (0,i) = U x i ∧ f x (1,i) = P b x i) ∧
        (∀ y ∈ target a b s, f (g y) = y)) ∧
    dim (locus (k := k) (short a b)) = ↑(2*a+2*b-cut a b (lo b)) ∧
    (2 ≤ b → dim (locus (k := k) (short a b)) = ↑((4*a+5*b)/3)) ∧
    ((locus (k := k) (full a b τ)).Nonempty →
      (∑ i, τ i) ≤ 1 ∧
      Set.MapsTo (proj (k := k) a b τ) (locus (full a b τ)) (locus (short a b)) ∧
      polynomial (locus (full a b τ)) (proj (k := k) a b τ) ∧
      (∀ y ∈ locus (k := k) (short a b),
        dim {x | x ∈ locus (full a b τ) ∧ proj a b τ x = y} ≤ ↑(cost τ)) ∧
      dim (locus (k := k) (full a b τ)) ≤ ↑((4*a+5*b)/3+42)) := by
  have allDim := dim_short (k := k) ha (fun f hf => (cover ha f hf).exists)
    (fun _ hlo hu => layer_dim ha hlo hu)
  refine ⟨cover (k := k) ha, ?_, allDim.1, allDim.2, ?_⟩
  · intro s hs hu
    refine ⟨layer_dim (k := k) ha hs hu, forward (k := k) a b s, back (k := k) a b s,
      forward_regular a b s, back_regular ha hs hu,
      forward_maps ha hu, back_maps ha hs hu, ?_, ?_⟩
    · intro f hf
      exact ⟨(chart_left ha hu short_iff hf).2.2, fun _ => ⟨rfl,rfl⟩⟩
    · intro p hp
      exact (chart_right ha hs hu short_iff hp).2
  · intro hn
    have ht := first_jet (k := k) (a := a) (b := b) h3 h5 hn
    exact ⟨ht, proj_maps (k := k) a b τ, poly_proj (k := k) a b τ,
      fun y _ => dim_fiber h3 h5 y, bound_dim (k := k) ha h3 h5 ht⟩

end ETS
