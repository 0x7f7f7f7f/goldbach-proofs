import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Evaluation
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Core
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Projection
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.FirstJet
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.SliceChart
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Rebuild
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartReg
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimChart
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimFull

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] [CharP k 2] {a b s : ℕ}

theorem short_iff (f : Coord k) : f ∈ locus (short a b) ↔ supp (short a b) f ∧
    good a b (coX (short a b) f) (coW (short a b) f) (coZ (short a b) f) := by
  rw [← word_iff]
  change (supp (short a b) f ∧ ∀ p ∈ roots, X ^ short a b p ∣
    (roots.foldl (act (short a b) f) (init k)).1 p) ↔ _
  have h : roots.foldl (act (short a b) f) (init k) = word (short a b) f := by
    rw [roots, List.foldl_append, core_short]
    rfl
  rw [h]

theorem proj_maps (a b : ℕ) (τ : Fin 6 → ℕ) :
    Set.MapsTo (proj (k := k) a b τ) (locus (full a b τ)) (locus (short a b)) := by
  intro f hf
  apply (short_iff _).mpr
  apply projection hf.1
  rw [← word_iff]
  apply core_remove
  intro p hp
  have h := (pow_dvd_pow (X : Pol k) (short_le_full a b τ p)).trans (hf.2 p hp)
  have e : roots.foldl (act (full a b τ) f) (init k) =
      core.foldl (act (full a b τ) f) (word (full a b τ) f) := by
    rw [roots, List.foldl_append]
    rfl
  rwa [e] at h

theorem cover (ha : b ≤ a) (f : Coord k) (hf : f ∈ locus (short a b)) :
    ∃! s, lo b ≤ s ∧ s ≤ 2*b ∧ f ∈ stratum a b s := by
  obtain ⟨s, ⟨hs, he⟩, huniq⟩ := lead_exists (2*b)
    (mix (coX (short a b) f 4) (coX (short a b) f 0) +
      mix (coZ (short a b) f 4) (coZ (short a b) f 0))
  have hS := (stratum_iff hs f).mpr ⟨hf,he⟩
  refine ⟨s, ⟨(chart_left ha hs short_iff hS).1, hs, hS⟩, ?_⟩
  rintro t ⟨_, ht, hm⟩
  exact huniq t ⟨ht, ((stratum_iff ht f).mp hm).2⟩

theorem back_maps (ha : b ≤ a) (hl : lo b ≤ s) (hs : s ≤ 2*b) :
    Set.MapsTo (back (k := k) a b s) (target a b s) (stratum a b s) :=
  fun _ hp => (chart_right ha hl hs short_iff hp).1

theorem forward_maps (ha : b ≤ a) (hs : s ≤ 2*b) :
    Set.MapsTo (forward (k := k) a b s) (stratum a b s) (target a b s) :=
  fun _ hf => (chart_left ha hs short_iff hf).2.1

theorem layer_dim [Infinite k] (ha : b ≤ a) (hl : lo b ≤ s) (hs : s ≤ 2*b) :
    dim (stratum (k := k) a b s) = ↑(2*a+2*b-cut a b s) := by
  obtain ⟨F,hF⟩ := bounded_locus k (short a b)
  exact dim_chart ha hl hs ⟨F, fun f hf => hF f hf.1⟩ (forward_regular a b s)
    (back_regular ha hl hs) (forward_maps ha hs) (back_maps ha hl hs)
    (fun _ hf => (chart_left ha hs short_iff hf).2.2)
    (fun _ hp => (chart_right ha hl hs short_iff hp).2)

theorem bound_dim [Infinite k] {τ : Fin 6 → ℕ} (ha : b ≤ a)
    (h3 : τ 3 = 0) (h5 : τ 5 = 0) (ht : (∑ i, τ i) ≤ 1) :
    dim (locus (k := k) (full a b τ)) ≤ ↑((4*a+5*b)/3+42) := by
  refine dim_full ha h3 h5 ht (proj_maps a b τ) (fun f hf => (cover ha f hf).exists) ?_
  intro s hl hs
  refine ⟨back a b s, back_regular ha hl hs, ?_⟩
  intro f hf
  have h := (chart_left ha hs short_iff hf).2
  exact ⟨forward a b s f,h⟩

end ETS
