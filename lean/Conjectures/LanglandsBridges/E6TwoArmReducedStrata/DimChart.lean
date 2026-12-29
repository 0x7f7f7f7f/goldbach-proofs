import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.TargetBox
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimUpper
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimLower
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.DimUnion

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k]

theorem dim_chart [Infinite k] {a b s : ℕ} {F : Coord k → Par k} {G : Par k → Coord k}
    (ha : b ≤ a) (hl : lo b ≤ s) (hu : s ≤ 2*b)
    (hs : bounded (stratum (k := k) a b s))
    (hf : regular (stratum a b s) F) (hg : regular (target a b s) G)
    (hm : Set.MapsTo F (stratum a b s) (target a b s))
    (hn : Set.MapsTo G (target a b s) (stratum a b s))
    (hx : ∀ x ∈ stratum a b s, G (F x) = x)
    (hy : ∀ y ∈ target a b s, F (G y) = y) :
    dim (stratum (k := k) a b s) = ↑(2*a+2*b-cut a b s) := by
  have he : Set.MapsTo (extend a b s) (box (k := k) a b s) (target a b s) :=
    fun _ h ↦ h
  have hg' := hg.comp (regular_extend a b s _) he
  have hf' := (regular_restrict a b s _).comp hf hm
  rw [← card_free ha hl hu]
  apply le_antisymm
  · apply dim_param_le hs hg'
    intro x h
    refine ⟨restrict a b s (F x), ?_, ?_⟩
    · change extend a b s (restrict a b s (F x)) ∈ target a b s
      rw [extend_restrict (hm h)]
      exact hm h
    · rw [Function.comp_apply, extend_restrict (hm h), hx x h]
  · refine dim_param_ge hg' hf' (hn.comp he) ?_ box_large
    intro y h
    rw [Function.comp_apply, Function.comp_apply, hy _ (he h), restrict_extend]

theorem dim_short {a b : ℕ} (ha : b ≤ a)
    (hcov : ∀ x ∈ locus (k := k) (short a b), ∃ s, lo b ≤ s ∧ s ≤ 2*b ∧ x ∈ stratum a b s)
    (h : ∀ s, lo b ≤ s → s ≤ 2*b →
      dim (stratum (k := k) a b s) = ↑(2*a+2*b-cut a b s)) :
    dim (locus (k := k) (short a b)) = ↑(2*a+2*b-cut a b (lo b)) ∧
      (2 ≤ b → dim (locus (k := k) (short a b)) = ↑((4*a+5*b)/3)) := by
  have hu : lo b ≤ 2*b := by
    unfold lo
    split <;> omega
  have hd : dim (locus (k := k) (short a b)) = ↑(2*a+2*b-cut a b (lo b)) := by
    apply le_antisymm
    · refine dim_cover (Finset.Icc (lo b) (2*b)) (stratum a b) ?_ _ ?_
      · intro x hx
        obtain ⟨s, hl, hs, hxs⟩ := hcov x hx
        exact ⟨s, Finset.mem_Icc.mpr ⟨hl, hs⟩, hxs⟩
      · intro s hs
        obtain ⟨hl, hu'⟩ := Finset.mem_Icc.mp hs
        rw [h s hl hu']
        have hc : cut a b (lo b) ≤ cut a b s := by
          unfold cut
          split <;> omega
        exact_mod_cast Nat.sub_le_sub_left hc (2*a+2*b)
    · rw [← h (lo b) le_rfl hu]
      exact dim_mono fun _ hx ↦ hx.1
  refine ⟨hd, fun hb ↦ ?_⟩
  have hcut : 2*a+2*b-cut a b (lo b) = (4*a+5*b)/3 := by
    simp only [lo, cut, show b ≠ 0 by omega, ↓reduceIte, max_eq_right hb]
    omega
  rw [hd, hcut]

end ETS
