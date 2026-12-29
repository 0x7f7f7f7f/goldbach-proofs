import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.GeoCert
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Pivot

noncomputable section
open scoped Classical
namespace MCV
open Geo

variable {K : Type} [Field K] {G : Subgroup (AutV K)}

/-- On the subspace where the sixteen X coordinates vanish, a root operation
between distinct pairs only changes its target and the partner of its source. -/
private theorem y_step (ha : Available G) (v : V K) (hx : ∀ r, X r → v r = 0)
    {i j : Y} (hne : i.1 ≠ j.1) (t : K) :
    ∃ g ∈ G, g v (y i) = v (y i) + t * v (y j) ∧
      (∀ r, X r → g v r = 0) ∧
      ∀ r : Y, r ≠ i → r ≠ bar j → g v (y r) = v (y r) := by
  have hij : i ≠ j := fun h => hne (congrArg Prod.fst h)
  have hib : i ≠ bar j := fun h => hne (show i.1 = (bar j).1 from congrArg Prod.fst h)
  obtain ⟨g, hg, he, hf⟩ := ha (y i) (y j) (adj_pair hij hib) t
  refine ⟨g, hg, he v, ?_, ?_⟩
  · intro r hr
    refine (hf r v ?_).trans (hx r hr)
    intro s hs
    rcases shift_pair hij hib hs with h | h | h
    · exact (hr.2 i h.1).elim
    · exact (hr.2 (bar j) h.1).elim
    · exact hx s h.2
  · intro r hri hrb
    apply hf
    intro s hs
    rcases shift_pair hij hib hs with h | h | h
    · exact (hri (y_injective h.1)).elim
    · exact (hrb (y_injective h.1)).elim
    · exact hx s h.2

/-- Use row 14 as pivot. The secondary change to row 26 is unrestricted. -/
private theorem clear_pairs (ha : Available G) (v : V K)
    (hp : v (y (0, false)) ≠ 0) (hx : ∀ r, X r → v r = 0)
    (s : Finset Y) (hs : ∀ j ∈ s, j.1 ≠ 0) :
    ∃ g ∈ G, g v (y (0, false)) ≠ 0 ∧ (∀ r, X r → g v r = 0) ∧
      ∀ j ∈ s, g v (y j) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, G.one_mem, hp, hx, by simp⟩
  | insert i s hi ih =>
    have hi0 := hs i (Finset.mem_insert_self i s)
    have hs0 : ∀ j ∈ s, j.1 ≠ 0 := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    obtain ⟨g, hg, hgp, hgx, hgs⟩ := ih hs0
    obtain ⟨h, hh, he, hhx, hf⟩ := y_step ha (g v) hgx (i := i) (j := (0, false))
      hi0 (-g v (y i) / g v (y (0, false)))
    refine ⟨h * g, G.mul_mem hh hg, ?_, hhx, ?_⟩
    · rw [mul_apply_eq_comp, hf (0, false) (fun e => hi0 (congrArg Prod.fst e.symm))
        (by decide)]
      exact hgp
    · intro j hj
      rw [mul_apply_eq_comp]
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · rw [he, div_mul_cancel₀ _ hgp, add_neg_cancel]
      · have hji : j ≠ i := fun e => hi (e ▸ hjs)
        rw [hf j hji (fun e => hs0 j hjs (congrArg Prod.fst e))]
        exact hgs j hjs

private theorem reduce_pairs (ha : Available G) (v : V K) (hx : ∀ r, X r → v r = 0) :
    ∃ g ∈ G, (∀ r, X r → g v r = 0) ∧ ∀ j : Y, j.1 ≠ 0 → g v (y j) = 0 := by
  by_cases hall : ∀ j : Y, j.1 ≠ 0 → v (y j) = 0
  · exact ⟨1, G.one_mem, hx, hall⟩
  obtain ⟨j, hj⟩ := not_forall.mp hall
  obtain ⟨hj0, hvj⟩ := not_imp.mp hj
  have hp : ∃ g ∈ G, g v (y (0, false)) ≠ 0 ∧ ∀ r, X r → g v r = 0 := by
    by_cases hz : v (y (0, false)) = 0
    · obtain ⟨g, hg, he, hgx, _⟩ := y_step ha v hx (i := (0, false)) (j := j) hj0.symm 1
      refine ⟨g, hg, ?_, hgx⟩
      rw [he, hz, one_mul, zero_add]
      exact hvj
    · exact ⟨1, G.one_mem, hz, hx⟩
  obtain ⟨g, hg, hgp, hgx⟩ := hp
  obtain ⟨h, hh, _, hhx, hs⟩ := clear_pairs ha (g v) hgp hgx
    (Finset.univ.filter fun i : Y => i.1 ≠ 0) (fun _ hi => (Finset.mem_filter.mp hi).2)
  exact ⟨h * g, G.mul_mem hh hg, hhx, fun i hi =>
    hs i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Every orbit meets the coordinate subspace spanned by rows 0, 14 and 26. -/
theorem hess_reduce (G : Subgroup (AutV K)) (ha : Available G) (v : V K) :
    ∃ g ∈ G, ∀ i : I, i ≠ 0 → i ≠ 14 → i ≠ 26 → g v i = 0 := by
  by_cases hv : v = 0
  · subst v
    exact ⟨1, G.one_mem, fun _ _ _ _ => rfl⟩
  obtain ⟨g, hg, _, hgx⟩ := reduce_X ha v hv
  obtain ⟨h, hh, hhx, hhy⟩ := reduce_pairs ha (g v) hgx
  refine ⟨h * g, G.mul_mem hh hg, ?_⟩
  intro i hi h14 h26
  rw [mul_apply_eq_comp]
  rcases index_cases i with h0 | hx | ⟨⟨j, b⟩, rfl⟩
  · exact (hi h0).elim
  · exact hhx i hx
  apply hhy
  change j ≠ 0
  rintro rfl
  cases b
  · exact h14 rfl
  · exact h26 rfl

end MCV
