import Conjectures.TriangleLogSaving.Zb01.Basic

open Set
open scoped Classical

namespace ZeroWindow.Atoms

/- In finite dimension the hull is a finite union of continuous images of
compact sets. Allow every size up to the Carathéodory bound, including zero. -/
private theorem compact_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let D := Module.finrank ℝ E + 1
  let mix (n : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → K)) :=
    ∑ i, p.1.weights i • (p.2 i).val
  have hc (n : ℕ) : Continuous (mix n) := by
    unfold mix
    apply continuous_finsetSum
    intro i _
    exact ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  have he : convexHull ℝ K = ⋃ n : Fin (D + 1), range (mix n.val) := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, ha, hw, hs, hsum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hsize : Fintype.card ι ≤ D :=
        ha.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      let e := (Fintype.equivFin ι).symm
      have hv : w ∘ e ∈ range (fun v : Convexity.StdSimplex ℝ (Fin (Fintype.card ι)) ↦
          (v.weights : Fin (Fintype.card ι) → ℝ)) := by
        rw [Convexity.StdSimplex.range_toFun_comp_weights]
        exact ⟨mem_iInter.mpr fun i ↦ (hw (e i)).le, (e.sum_comp w).trans hs⟩
      obtain ⟨v, hv⟩ := hv
      let t (i : Fin (Fintype.card ι)) : K := ⟨z (e i), hz ⟨e i, rfl⟩⟩
      refine mem_iUnion.mpr ⟨⟨Fintype.card ι, Nat.lt_succ_of_le hsize⟩, (v, t), ?_⟩
      change ∑ i, v.weights i • z (e i) = x
      simp_rw [show ∀ i, v.weights i = w (e i) from congrFun hv]
      exact (e.sum_comp (fun i ↦ w i • z i)).trans hsum
    · intro hx
      obtain ⟨n, ⟨w, z⟩, rfl⟩ := mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype (fun i ↦ w.weights i) (fun i ↦ (z i).val)
        w.weights_nonneg w.total_of_fintype (fun i ↦ (z i).property) rfl
  rw [he]
  exact isCompact_iUnion fun n ↦ isCompact_range (hc n.val)

private noncomputable def vector (S : Finset ℝ) (x : ℝ) (i : Index S) : ℝ :=
  coord i.1.val i.2.val x

private theorem zero_in_hull {S : Finset ℝ} {R : ℝ}
    (h : ∀ c : Index S → ℝ, ∃ x : ℝ, |x| ≤ R ∧ test c x ≤ 0) :
    (0 : Index S → ℝ) ∈ convexHull ℝ (vector S '' Icc (-R) R) := by
  have hv : Continuous (vector S) := by
    apply continuous_pi
    intro i
    unfold vector coord phase
    fun_prop
  by_contra hn
  obtain ⟨L, u, hu, hsep⟩ := geometric_hahn_banach_point_closed (convex_convexHull _ _)
    (compact_hull (isCompact_Icc.image hv)).isClosed hn
  rw [map_zero] at hu
  let b (i : Index S) : Index S → ℝ := Pi.single i 1
  obtain ⟨x, hx, htest⟩ := h (fun i ↦ L (b i))
  have hp : 0 < L (vector S x) :=
    hu.trans (hsep _ (subset_convexHull ℝ _ ⟨x, abs_le.mp hx, rfl⟩))
  have repr : vector S x = ∑ i, vector S x i • b i := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp [b]
    · intro i _ hij
      simp [b, Pi.single_eq_of_ne hij.symm]
  have he : L (vector S x) = test (fun i ↦ L (b i)) x := by
    rw [repr, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  exact (not_lt_of_ge htest) (hp.trans_eq he)

/-- A finite family of positions in the interval and probability weights
whose weighted vector is zero, with one real coordinate for each order. -/
theorem weights {S : Finset ℝ} {R : ℝ}
    (h : ∀ c : Index S → ℝ, ∃ x : ℝ, |x| ≤ R ∧ test c x ≤ 0) :
    ∃ (ι : Type) (_ : Fintype ι) (a t : ι → ℝ),
      (∀ i, 0 ≤ a i) ∧ (∑ i, a i) = 1 ∧ (∀ i, |t i| ≤ R) ∧
      ∀ y ∈ S, ∀ j : ℕ, j < mu y → (∑ i, a i * coord y j (t i)) = 0 := by
  obtain ⟨ι, hι, a, z, ha, hsum, hz, hzero⟩ :=
    mem_convexHull_iff_exists_fintype.mp (zero_in_hull h)
  change ∀ i, ∃ x : ℝ, x ∈ Icc (-R) R ∧ vector S x = z i at hz
  choose t ht he using hz
  refine ⟨ι, hι, a, t, ha, hsum, fun i ↦ abs_le.mpr (ht i), ?_⟩
  intro y hy j hj
  let k : Index S := ⟨⟨y, hy⟩, ⟨j, hj⟩⟩
  have hk := congrFun hzero k
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← he,
    vector, k] using hk

end ZeroWindow.Atoms
