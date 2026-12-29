import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.PivotForm

noncomputable section
open scoped Classical
namespace MCV.Geo

variable {K : Type} [Field K] {c : Cub K} {g : AutV K} {G : Subgroup (AutV K)}

set_option maxHeartbeats 4000000 in
/-- For every entry in the upper right rectangular block there is a
zero contraction that detects exactly this entry once the middle block
is diagonal. -/
private theorem detector (j : Y) (k : I) (hk : X k) :
    ∃ i : I, X i ∧ Adj i (y j) ∧ ∃ r, tri i r k := by
  revert j k
  decide +kernel

private theorem last_columns [CharZero K] (hc : Cubic c) (hg : Stab c g)
    (hx : ∀ i, X i → ∃ t : K, t ≠ 0 ∧ g (e K i) = t • e K i)
    (hy : ∀ j i, g (e K (y j)) (y i) ≠ 0 ↔ i = j) (j : Y) :
    g (e K (y j)) = g (e K (y j)) (y j) • e K (y j) := by
  have hz (k : I) (hk : X k) : g (e K (y j)) k = 0 := by
    obtain ⟨i, hi, hij, r, ht⟩ := detector j k hk
    obtain ⟨t, hn, he⟩ := hx i hi
    have h := preserve_zero hc hg hij.2 (e K r)
    rw [he, form_smul₁, hc.2.2, form_extract hc ht] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hn)).resolve_left ((hc.1 _ _ _).mpr ht)
  apply on_line
  intro k hne
  rcases index_cases k with rfl | hk | ⟨r, rfl⟩
  · exact (pair_vanish hc hg (y j) hz j).resolve_right ((hy j j).mpr rfl)
  · exact hz k hk
  · by_contra h
    exact hne (congrArg y ((hy j r).mp h))

private theorem middle_entry {a : K} (ha : a ≠ 0) (h0 : g (e K 0) = a • e K 0)
    {i : I} (hi : X i) (hoff : ∀ k, k ≠ 0 → k ≠ i → g (e K i) k = 0) :
    g (e K i) i ≠ 0 := by
  intro hz
  have he : g (e K i) = g (e K i) 0 • e K 0 := by
    apply on_line
    intro k hk
    by_cases hki : k = i
    · exact hki.symm ▸ hz
    · exact hoff k hk hki
  have hdep : a • e K i = g (e K i) 0 • e K 0 := by
    apply g.injective
    rw [map_smul, map_smul, h0, he, smul_comm]
    simp [e]
  exact ha (by simpa [e, hi.1] using congrFun hdep i)

/-- Clear the first row along the sixteen middle columns. The vanishing
contractions then force the final ten columns to lie on their own axes. -/
theorem clear_rows [CharZero K] (hc : Cubic c) (hg : Stab c g)
    (hG : ∀ w ∈ G, Stab c w) (ha : Available G)
    {a : K} (hn : a ≠ 0) (h0 : g (e K 0) = a • e K 0)
    (hy : ∀ j i, g (e K (y j)) (y i) ≠ 0 ↔ i = j)
    (hx : ∀ i, X i → ∀ k, X k → k ≠ i → g (e K i) k = 0) :
    ∃ w ∈ G, ∀ i, ∃ t : K, (w * g) (e K i) = t • e K i := by
  have hu := tangent hc hg hn h0
  have hoff (i : I) (hi : X i) (k : I) (hk : k ≠ 0) (hki : k ≠ i) : g (e K i) k = 0 := by
    rcases index_cases k with h | h | ⟨j, rfl⟩
    · exact (hk h).elim
    · exact hx i hi k h hki
    · exact hu i hi j
  have hd (i : I) (hi : X i) : g (e K i) i ≠ 0 := middle_entry hn h0 hi (hoff i hi)
  let s := Finset.univ.filter X
  have hs (i : I) (hi : i ∈ s) : X i := (Finset.mem_filter.mp hi).2
  let b (i : I) := -g (e K i) 0 / g (e K i) i
  obtain ⟨w, hw, hlast, hrow⟩ := shear ha s hs b
  have hw0 : (w * g) (e K 0) = a • e K 0 := by
    change w (g (e K 0)) = _
    rw [h0, map_smul]
    obtain ⟨h₁, h₂⟩ := hrow (e K 0) (fun j => by simp [e, y_ne_zero j])
    have he : w (e K 0) = e K 0 := by
      funext k
      by_cases hk : k = 0
      · subst k
        rw [h₂, Finset.sum_eq_zero (fun i hi => by simp [e, (hs i hi).1]), add_zero]
      · exact h₁ k hk
    rw [he]
  have hmid (i : I) (hi : X i) :
      ∃ t : K, t ≠ 0 ∧ (w * g) (e K i) = t • e K i := by
    refine ⟨_, hd i hi, ?_⟩
    obtain ⟨h₁, h₂⟩ := hrow (g (e K i)) (hu i hi)
    have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    change w (g (e K i)) = _
    funext k
    by_cases hk : k = 0
    · subst k
      rw [h₂, Finset.sum_eq_single_of_mem i his
        (fun j hj hji => by rw [hoff i hi j (hs j hj).1 hji, mul_zero])]
      simp only [b, div_mul_cancel₀ _ (hd i hi), add_neg_cancel]
      simp [e, hi.1.symm]
    rw [h₁ k hk]
    by_cases he : k = i
    · simp [e, he]
    · rw [hoff i hi k hk he]
      simp [e, he]
  have htail (j i : Y) : (w * g) (e K (y j)) (y i) ≠ 0 ↔ i = j := by
    change w (g (e K (y j))) (y i) ≠ 0 ↔ i = j
    rw [hlast, hy]
  refine ⟨w, hw, ?_⟩
  intro i
  rcases index_cases i with rfl | hi | ⟨j, rfl⟩
  · exact ⟨a, hw0⟩
  · obtain ⟨t, _, he⟩ := hmid i hi
    exact ⟨t, he⟩
  · exact ⟨_, last_columns hc (stab_comp (hG w hw) hg) hmid htail j⟩

end MCV.Geo
