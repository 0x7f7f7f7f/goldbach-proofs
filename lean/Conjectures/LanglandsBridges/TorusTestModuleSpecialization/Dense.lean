import Mathlib

namespace TMSp

open Filter Topology

private def expandAt {n : ℕ} (j : Fin n) (t : ℝ) (x : Fin n → ℂ) (i : Fin n) : ℂ :=
  (if i = j then (t : ℂ) else 1) * x i

private theorem expand_prod {n : ℕ} (j : Fin n) (t : ℝ) (x : Fin n → ℂ) (v : Fin n → ℤ) :
    (∏ i, expandAt j t x i ^ v i) = (t : ℂ) ^ v j * ∏ i, x i ^ v i := by
  simp only [expandAt, mul_zpow, Finset.prod_mul_distrib]
  congr 1
  simp [ite_pow]

private theorem independent_at {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0)
    (s : Finset (Fin n → ℤ)) (v : Fin n → ℤ) (hv : v ∈ s)
    (c : (Fin n → ℤ) → ℂ)
    (h : ∀ᶠ y in 𝓝 x, (∑ u ∈ s, c u * ∏ i, y i ^ u i) = 0) : c v = 0 := by
  classical
  induction s using Finset.strongInductionOn generalizing c with
  | _ s ih =>
    by_cases hs : ∃ w ∈ s, v ≠ w
    · obtain ⟨w, hw, hne⟩ := hs
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hc : Continuous (fun t : ℝ => expandAt j t x) := by
        apply continuous_pi
        intro i
        by_cases hi : i = j <;> simp only [expandAt, hi, ↓reduceIte] <;> fun_prop
      have hone : expandAt j 1 x = x := by ext i; simp [expandAt]
      have htend : Tendsto (fun t : ℝ => expandAt j t x) (𝓝[>] 1) (𝓝 x) := by
        simpa only [hone] using (hc.tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      obtain ⟨t, ht, ht'⟩ := ((eventually_mem_nhdsWithin :
        ∀ᶠ t in 𝓝[>] (1 : ℝ), t ∈ Set.Ioi 1).and (htend.eventually h.eventually_nhds)).exists
      have he : Continuous (expandAt j t) := by
        apply continuous_pi
        intro i
        exact continuous_const.mul (continuous_apply i)
      let d := fun u : Fin n → ℤ => c u * ((t : ℂ) ^ u j - (t : ℂ) ^ w j)
      have hd : d v = 0 := by
        apply ih (s.erase w) (Finset.erase_ssubset hw) (Finset.mem_erase.mpr ⟨hne, hv⟩) d
        filter_upwards [h, (he.tendsto x).eventually ht'] with y hy hy'
        rw [Finset.sum_erase_eq_sub hw]
        simp only [d, sub_self, mul_zero, zero_mul, sub_zero]
        trans (∑ u ∈ s, c u * ∏ i, expandAt j t y i ^ u i) -
          (t : ℂ) ^ w j * (∑ u ∈ s, c u * ∏ i, y i ^ u i)
        · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u _
          rw [expand_prod]
          ring
        · rw [hy, hy', mul_zero, sub_zero]
      have hpow : (t : ℂ) ^ v j ≠ (t : ℂ) ^ w j := by
        rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow]
        exact Complex.ofReal_injective.ne ((zpow_right_strictMono₀ (show 1 < t from ht)).injective.ne hj)
      exact (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr hpow)
    · have h0 := h.self_of_nhds
      rw [Finset.sum_eq_single_of_mem v hv (fun u hu hne => (hs ⟨u, hu, hne.symm⟩).elim)] at h0
      exact (mul_eq_zero.mp h0).resolve_right (Finset.prod_ne_zero_iff.mpr
        fun i _ => zpow_ne_zero _ (hx i))

theorem dense :
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (R : Type) [CommRing R]
      (e : AddMonoidAlgebra ℂ (Fin n → ℤ) ≃+* R) (ev : Ω → R →+* ℂ),
      IsOpen Ω → Ω.Nonempty →
      (∀ (x : Ω) (j : Fin n), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin n → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
      ∀ r : R, (∀ x : Ω, ev x r = 0) → r = 0 := by
  classical
  intro n Ω R _ e ev ho hn hz hev r hr
  obtain ⟨x, hx⟩ := hn
  let a := e.symm r
  have ha : a = 0 := by
    apply AddMonoidAlgebra.ext
    ext v
    change a.coeff v = 0
    by_contra hv
    apply hv
    apply independent_at x (hz ⟨x, hx⟩) a.coeff.support v (Finsupp.mem_support_iff.mpr hv) a.coeff
    filter_upwards [ho.mem_nhds hx] with y hy
    let z : Ω := ⟨y, hy⟩
    have hs := congrArg (fun b => ev z (e b)) (AddMonoidAlgebra.sum_coeff_single a)
    change ev z (e (∑ u ∈ a.coeff.support, AddMonoidAlgebra.single u (a.coeff u))) = ev z (e a) at hs
    rw [map_sum, map_sum] at hs
    simp only [hev, a, RingEquiv.apply_symm_apply, hr] at hs
    exact hs
  simpa [a] using congrArg e ha

end TMSp
