import Mathlib

theorem Conjectures.LanglandsBridges.V26Part3TerminalRootObstruction : (by
  classical
  exact
    ∀ (k I : Type) [Field k] [Fintype I] [DecidableEq I] (d c : k)
      (a b : I → k), d ≠ 0 →
      let V := k × (I → k) × (I → k)
      let Q := fun x : V => d*x.1^2 + ∑ i, x.2.1 i*x.2.2 i
      let B := fun x y : V => Q (x+y) - Q x - Q y
      let L := fun x : V => c*x.1 + ∑ i, (a i*x.2.1 i + b i*x.2.2 i)
      (∃ x, L x ≠ 0) →
      Iff (∀ x, L x = 0 → (∀ y, L y = 0 → B x y = 0) → x = 0)
        (c^2 + 4*d*(∑ i, a i*b i) ≠ 0)) := by
  classical
  intro k I _ _ _ d c a b hd V Q B L hL
  have hB : ∀ x y : V, B x y = 2 * d * x.1 * y.1 + ∑ i, (x.2.1 i * y.2.2 i + x.2.2 i * y.2.1 i) := by
    intro x y
    have h1 : ∑ i, (x.2.1 i * y.2.2 i + x.2.2 i * y.2.1 i) = ∑ i, (x + y).2.1 i * (x + y).2.2 i - ∑ i, x.2.1 i * x.2.2 i - ∑ i, y.2.1 i * y.2.2 i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (x.2.1 i + y.2.1 i) * (x.2.2 i + y.2.2 i) - _ - _
      ring
    rw [h1]
    change d * (x.1 + y.1) ^ 2 + _ - (d * x.1 ^ 2 + _) - (d * y.1 ^ 2 + _) = _
    ring
  have hBadd : ∀ x y z : V, ∀ r : k, B x (y - r • z) = B x y - r * B x z := by
    intro x y z r
    rw [hB, hB, hB]
    have h1 : ∑ i, (x.2.1 i * (y - r • z).2.2 i + x.2.2 i * (y - r • z).2.1 i) =
        ∑ i, (x.2.1 i * y.2.2 i + x.2.2 i * y.2.1 i) - r * ∑ i, (x.2.1 i * z.2.2 i + x.2.2 i * z.2.1 i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change x.2.1 i * (y.2.2 i - r * z.2.2 i) + x.2.2 i * (y.2.1 i - r * z.2.1 i) = _
      ring
    rw [h1]
    change 2 * d * x.1 * (y.1 - r * z.1) + _ = _
    ring
  have hLsub : ∀ y z : V, ∀ r : k, L (y - r • z) = L y - r * L z := by
    intro y z r
    have h1 : ∑ i, (a i * (y - r • z).2.1 i + b i * (y - r • z).2.2 i) =
        ∑ i, (a i * y.2.1 i + b i * y.2.2 i) - r * ∑ i, (a i * z.2.1 i + b i * z.2.2 i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i * (y.2.1 i - r * z.2.1 i) + b i * (y.2.2 i - r * z.2.2 i) = _
      ring
    change c * (y.1 - r * z.1) + ∑ i, (a i * (y - r • z).2.1 i + b i * (y - r • z).2.2 i) = c * y.1 + ∑ i, (a i * y.2.1 i + b i * y.2.2 i) - r * (c * z.1 + ∑ i, (a i * z.2.1 i + b i * z.2.2 i))
    rw [h1]
    ring
  have hLd : ∀ x : V, L x = c * x.1 + ∑ i, (a i * x.2.1 i + b i * x.2.2 i) := fun x => rfl
  obtain ⟨x0, hx0⟩ := hL
  constructor
  · intro h hdisc
    by_cases h2 : (2 : k) = 0
    · have hc : c = 0 := by
        have h4 : c ^ 2 = 0 := by linear_combination hdisc - 2 * d * (∑ i, a i * b i) * h2
        exact pow_eq_zero_iff two_ne_zero |>.1 h4
      have h1 := h ((1 : k), (0 : I → k), (0 : I → k)) (by
        rw [hLd]
        simp [hc]) (fun y _ => by
        rw [hB]
        simp [h2])
      exact one_ne_zero (congrArg Prod.fst h1)
    · have h2d : 2 * d ≠ 0 := mul_ne_zero h2 hd
      let w : V := (c / (2 * d), b, a)
      have hBw : ∀ y, B w y = L y := by
        intro y
        rw [hB, hLd]
        change 2 * d * (c / (2 * d)) * y.1 + ∑ i, (b i * y.2.2 i + a i * y.2.1 i) = _
        rw [mul_div_cancel₀ _ h2d]
        congr 1
        exact Finset.sum_congr rfl fun i _ => add_comm _ _
      have hLw : L w = 0 := by
        rw [hLd]
        change c * (c / (2 * d)) + ∑ i, (a i * b i + b i * a i) = 0
        have h3 : ∑ i, (a i * b i + b i * a i) = 2 * ∑ i, a i * b i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h3]
        field_simp
        linear_combination hdisc
      have hw0 := h w hLw fun y hy => by rw [hBw, hy]
      refine hx0 ?_
      rw [← hBw, hw0, hB]
      simp
  · intro hdisc x hx hxy
    let l : k := B x x0 / L x0
    have hl : ∀ y, B x y = l * L y := by
      intro y
      have h1 := hxy (y - (L y / L x0) • x0) (by rw [hLsub, div_mul_cancel₀ _ hx0, sub_self])
      rw [hBadd] at h1
      rw [sub_eq_zero.1 h1]
      change _ = B x x0 / L x0 * L y
      ring
    have e0 : 2 * d * x.1 = l * c := by
      have h := hl ((1 : k), (0 : I → k), (0 : I → k))
      rw [hB, hLd] at h
      simpa using h
    have e1 : ∀ i, x.2.2 i = l * a i := by
      intro i
      have h := hl ((0 : k), Pi.single i (1 : k), (0 : I → k))
      rw [hB, hLd] at h
      simpa [Pi.single_apply] using h
    have e2 : ∀ i, x.2.1 i = l * b i := by
      intro i
      have h := hl ((0 : k), (0 : I → k), Pi.single i (1 : k))
      rw [hB, hLd] at h
      simpa [Pi.single_apply] using h
    have e3 : c * x.1 + 2 * l * ∑ i, a i * b i = 0 := by
      rw [hLd] at hx
      rw [← hx, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [e1, e2]
      ring
    have hl0 : l = 0 := by
      have h : l * (c ^ 2 + 4 * d * ∑ i, a i * b i) = 0 := by linear_combination 2 * d * e3 - c * e0
      exact (mul_eq_zero.1 h).resolve_right hdisc
    rw [hl0] at e0 e3
    have hx1 : x.1 = 0 := by
      by_contra h
      have hc : c = 0 := by
        have h5 : c * x.1 = 0 := by linear_combination e3
        exact (mul_eq_zero.1 h5).resolve_right h
      have h2 : 2 * d = 0 := by
        have h5 : 2 * d * x.1 = 0 := by linear_combination e0
        exact (mul_eq_zero.1 h5).resolve_right h
      refine hdisc ?_
      rw [hc]
      linear_combination 2 * (∑ i, a i * b i) * h2
    refine Prod.ext hx1 (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · rw [e2, hl0, zero_mul]
      rfl
    · rw [e1, hl0, zero_mul]
      rfl
