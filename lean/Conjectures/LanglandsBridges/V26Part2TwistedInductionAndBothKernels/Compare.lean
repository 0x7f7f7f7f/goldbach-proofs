import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.CompareSign
import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.CompareAverage

/-! Disjointness by comparison of the leading Iwahori characters of two lifts. -/
noncomputable section

namespace LiuSplit

open LiuInert.Inert (Scale)

variable {k H V : Type} [NontriviallyNormedField k] [Group H] [AddCommGroup V] [Module ℂ V]
  {n q : ℕ} {ord : k → ℤ} {π : k} {g : H →* Mat k n} {α β : Fin n → ℂ}
  {ρ : H →* Module.End ℂ V} {W W' : Submodule ℂ (H → ℂ)} {p p' : (H → ℂ) →ₗ[ℂ] V}

open Compare

variable [LocallyCompactSpace k]

/-- A common nonzero quotient of subrepresentations has matching signed
diagonal characters, up to positive scalar factors at every dominant weight. -/
theorem same_diagonals
    (s : Scale k q ord π) (hg : model g) (hd : Detection s g)
    (he : Eliminates s g) (hc : Calc s g)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (pa : Presents g q ord α ρ W p) (pb : Presents g q ord β ρ W' p')
    (v : V) (hv : v ≠ 0) :
    ∃ w w' : Equiv.Perm (Idx n), Signed w ∧ Signed w' ∧
      ∀ d, Dominant d → SameRay (spec α w d) (spec β w' d) := by
  let A := fun u => u ∈ W ∧ p u ≠ 0 ∧ IwFixed g u
  have hA (u) (h : A u) : IwFixed g u ∧ u ≠ 0 := by
    refine ⟨h.2.2, fun e => h.2.1 ?_⟩
    rw [e, map_zero]
  obtain ⟨u, w, ⟨hu, hpu, hfu⟩, hlu, hmax⟩ := latest s hg he A (hd pa v hv) hA
  have hfixed (a : H) (ha : Iw g a) : ρ a (p u) = p u := by
    rw [← (pa.stable u hu a).2, hfu a ha]
  let A' := fun t => t ∈ W' ∧ p' t = p u ∧ IwFixed g t
  have hA' (t) (h : A' t) : IwFixed g t ∧ t ≠ 0 := by
    refine ⟨h.2.2, fun e => hpu ?_⟩
    rw [← h.2.1, e, map_zero]
  obtain ⟨t, w', ⟨ht, hpt, hft⟩, hlt, hmax'⟩ :=
    latest s hg he A' (iw_lift s hg pb (p u) hfixed) hA'
  refine ⟨w, w', hlu.1, hlt.1, ?_⟩
  intro d hd'
  obtain ⟨m, a, _, calcA⟩ := hc d hd'
  obtain ⟨hfi, hi⟩ := calcA α hα u (pa.induced _ hu) hfu
  obtain ⟨hfj, hj⟩ := calcA β hβ t (pb.induced _ ht) hft
  obtain ⟨c, hpos, hdeep⟩ := deeper_avg hg pa hu hlu a d hi
  obtain ⟨c', hpos', hdeep'⟩ := deeper_avg hg pb ht hlt a d hj
  let r := (c : ℂ) * spec α w d
  let r' := (c' : ℂ) * spec β w' d
  have eigen : onImage ρ a (p u) = r • p u := by
    have hz : p (avg a u - r • u) = 0 := by
      by_contra hn
      exact hmax _ ⟨W.sub_mem (avg_mem pa a hu) (W.smul_mem _ hu), hn,
        fixed_sub hfi (fixed_smul hfu r)⟩ hdeep
    rwa [map_sub, avg_map pa a hu, map_smul, sub_eq_zero] at hz
  refine ⟨c, c', hpos, hpos', ?_⟩
  change r = r'
  by_contra hn
  let y := avg a t - r' • t
  have hy : y ∈ W' := W'.sub_mem (avg_mem pb a ht) (W'.smul_mem _ ht)
  have hfy : IwFixed g y := fixed_sub hfj (fixed_smul hft r')
  have hpy : p' y = (r - r') • p u := by
    unfold y
    rw [map_sub, avg_map pb a ht, map_smul, hpt, eigen, sub_smul]
  have hy' : A' ((r - r')⁻¹ • y) := by
    refine ⟨W'.smul_mem _ hy, ?_, fixed_smul hfy _⟩
    rw [map_smul, hpy, inv_smul_smul₀ (sub_ne_zero.mpr hn)]
  apply hmax' _ hy'
  intro z b hz hb h
  rw [Pi.smul_apply, show y b = 0 from hdeep' z b hz hb h, smul_zero]

theorem negCount_eq
    (s : Scale k q ord π) (hg : model g) (hd : Detection s g)
    (he : Eliminates s g) (hc : Calc s g)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (pa : Presents g q ord α ρ W p) (pb : Presents g q ord β ρ W' p')
    (v : V) (hv : v ≠ 0) : negCount α = negCount β := by
  obtain ⟨w, w', hw, hw', h⟩ := same_diagonals s hg hd he hc hα hβ pa pb v hv
  exact negCount_of_spec hα hβ hw hw' h

theorem disjoint
    (s : Scale k q ord π) (hg : model g) (hd : Detection s g)
    (he : Eliminates s g) (hc : Calc s g)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (pa : Presents g q ord α ρ W p) (pb : Presents g q ord β ρ W' p')
    (hne : negCount α ≠ negCount β) : ∀ v : V, v = 0 := by
  intro v
  by_contra hv
  exact hne (negCount_eq s hg hd he hc hα hβ pa pb v hv)

theorem disjoint_ends
    (s : Scale k q ord π) (hg : model g) (hd : Detection s g)
    (he : Eliminates s g) (hc : Calc s g)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (pa : Presents g q ord α ρ W p) (pb : Presents g q ord β ρ W' p')
    (hn : 2 ≤ n)
    (hmatch : ∀ i : Fin (n-1), α ⟨i.val, by omega⟩ = β ⟨i.val, by omega⟩)
    (hla : α ⟨n-1, by omega⟩ = 1) (hlb : β ⟨n-1, by omega⟩ = -1) : ∀ v : V, v = 0 :=
  disjoint s hg hd he hc hα hβ pa pb (negCount_ends hn hmatch hla hlb)

theorem disjoint_subsingleton
    (s : Scale k q ord π) (hg : model g) (hd : Detection s g)
    (he : Eliminates s g) (hc : Calc s g)
    (hα : ∀ i, α i ≠ 0) (hβ : ∀ i, β i ≠ 0)
    (pa : Presents g q ord α ρ W p) (pb : Presents g q ord β ρ W' p')
    (hne : negCount α ≠ negCount β) : Subsingleton V := by
  have hz := disjoint s hg hd he hc hα hβ pa pb hne
  exact ⟨fun v w => (hz v).trans (hz w).symm⟩

end LiuSplit
