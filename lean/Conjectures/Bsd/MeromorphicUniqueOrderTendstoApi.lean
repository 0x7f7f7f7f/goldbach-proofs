import Mathlib
open scoped Classical

-- Adapted from google-deepmind/formal-conjectures d3dbc6f0a6 (Apache-2.0):
-- Wikipedia/HasseWeil.lean HasMeromorphicContinuation.unique and
-- Millennium/BSD.lean weakBSD_iff_tendsto and WeakBSD.tendsto,
-- with the elliptic-curve definitions unfolded to their generic kernels.

theorem Conjectures.Bsd.MeromorphicUniqueOrderTendstoApi : ∀ (L L' : ℂ → ℂ) (r : ℕ), (Meromorphic L → Meromorphic L' → (∀ s : ℂ, 3 / 2 < s.re → L s = L' s) → ∀ x : ℂ, Filter.EventuallyEq (nhdsWithin x {x}ᶜ) L L') ∧ (MeromorphicAt L 1 → (meromorphicOrderAt L 1 = r ↔ ∃ c : ℂ, c ≠ 0 ∧ Filter.Tendsto (fun s => L s / (s - 1) ^ r) (nhdsWithin 1 {1}ᶜ) (nhds c))) ∧ (MeromorphicAt L 1 → meromorphicOrderAt L 1 = r → Filter.Tendsto (fun s => L s / (s - 1) ^ r) (nhdsWithin 1 {1}ᶜ) (nhds (meromorphicTrailingCoeffAt L 1))) := by
  intro L L' r
  refine ⟨?_, ?_, ?_⟩
  · intro hL hL' hEq x
    have h2 : meromorphicOrderAt (L - L') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
      Filter.eventually_of_mem (nhdsWithin_le_nhds <| (Complex.isOpen_re_gt (3 / 2)).mem_nhds
        (by norm_num)) fun s hs ↦ sub_eq_zero.2 (hEq s hs)
    have key : meromorphicOrderAt (L - L') x = ⊤ := not_not.1 fun hx ↦
      (hL.sub hL').exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨x, hx⟩ 2 h2
    exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs ↦ sub_eq_zero.1 hs
  · intro hL
    have hg : MeromorphicAt (fun s : ℂ ↦ (s - 1) ^ r) 1 := by fun_prop
    have hiff := tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hL.fun_div hg)
    rw [fun_meromorphicOrderAt_div hL hg, fun_meromorphicOrderAt_pow_id_sub_const,
      LinearOrderedAddCommGroupWithTop.sub_eq_zero (by simp)] at hiff
    exact hiff.symm
  · intro hL horder
    simpa [horder, smul_eq_mul, div_eq_inv_mul, Pi.mul_def, Pi.inv_def, Pi.pow_def] using
      hL.tendsto_nhds_meromorphicTrailingCoeffAt
