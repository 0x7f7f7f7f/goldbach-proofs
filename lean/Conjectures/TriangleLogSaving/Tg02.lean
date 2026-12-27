import Conjectures.TriangleLogSaving.Tg02.Estimates


open Filter

theorem Conjectures.TriangleLogSaving.Tg02 : (open scoped Classical in
RiemannHypothesis →
let z := fun u : ℝ => (1/2:ℂ)+Complex.I*u
let zero := fun u => riemannZeta (z u) = 0
let m := fun u => analyticOrderNatAt riemannZeta (z u)
let win := fun (T : ℝ) (V : Finset ℝ) =>
 ∀ v : ℝ, v ∈ V ↔ zero v ∧ T < v ∧ v ≤ 2*T
let near := fun (T : ℝ) (U : Finset ℝ) =>
 ∀ u : ℝ, u ∈ U ↔ zero u ∧ T-1 ≤ u ∧ u ≤ 2*T+1
let ξ := fun s : ℂ =>
 s*(s-1)*Complex.exp (-s*Real.log Real.pi/2)*Complex.Gamma (s/2)*riemannZeta s/2
(∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
 let L := Real.log T
 ∃ V : Finset ℝ, win T V ∧
  (∀ v ∈ V, ξ (z v + ((1/L:ℝ):ℂ)) ≠ 0 ∧ ξ (z v + ((1/T:ℝ):ℂ)) ≠ 0) ∧
  |∑ v ∈ V, (m v:ℝ) * Real.log
   ((L/T)^m v * ‖ξ (z v + ((1/L:ℝ):ℂ)) / ξ (z v + ((1/T:ℝ):ℂ))‖)| ≤ ε*T*L^2) ↔
(∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
 ∃ V U : Finset ℝ, win T V ∧ near T U ∧
 (∑ v ∈ V, (m v:ℝ) * ∑ u ∈ (U.erase v).filter (fun u => |u-v| ≤ T^(-b)),
   (m u:ℝ)) ≤ ε*T*Real.log T)) := by
  intro rh
  change (∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
    ∃ V, TG02.Win T V ∧
      (∀ v ∈ V, TG02.Xi (TG02.pt v (1/Real.log T)) ≠ 0 ∧
        TG02.Xi (TG02.pt v (1/T)) ≠ 0) ∧ |TG02.energy T V| ≤ ε*T*Real.log T^2) ↔
    (∀ b : ℝ, 0 < b → ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 3 ≤ X ∧ ∀ T : ℝ, X ≤ T →
      ∃ V U, TG02.Win T V ∧ TG02.Near T U ∧ TG02.pairs V U (T^(-b)) ≤ ε*T*Real.log T)
  constructor
  · intro h b hb ε he
    have hc : 0 < min b 1 / 2 := by positivity
    obtain ⟨X, hx, hX⟩ := h (min b 1 / 2 * ε) (by positivity)
    obtain ⟨Y, hY⟩ := eventually_atTop.1
      (TG02.eventually_large.and (TG02.eventually_K_lower hb))
    refine ⟨max X Y, hx.trans (le_max_left _ _), fun T hT => ?_⟩
    obtain ⟨H, hK⟩ := hY T (le_of_max_le_right hT)
    obtain ⟨V, hV, _, hu⟩ := hX T (le_of_max_le_left hT)
    obtain ⟨U, hU⟩ := TG02.make_near rh H
    refine ⟨V, U, hV, hU, ?_⟩
    apply le_of_mul_le_mul_left _ (mul_pos hc H.lp)
    exact (TG02.lower rh H hV U hK).trans
      (((le_abs_self _).trans hu).trans_eq (by ring))
  · intro h ε he
    obtain ⟨C, hc, hC⟩ := TG02.uniform_bounds rh
    have hd : 0 < 4*C+C^2 := by positivity
    let b := min 1 ((ε/2)/(4*C+C^2))
    have hb : 0 < b := lt_min one_pos (by positivity)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hbe : b * (4*C+C^2) ≤ ε/2 := (le_div_iff₀ hd).mp (min_le_right _ _)
    obtain ⟨X, hx, hX⟩ := h b hb (ε/2) (by positivity)
    obtain ⟨Y, hY⟩ := eventually_atTop.1 (TG02.eventually_large.and
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/(b^2/2)))))
    refine ⟨max X Y, hx.trans (le_max_left _ _), fun T hT => ?_⟩
    obtain ⟨H, hl⟩ := hY T (le_of_max_le_right hT)
    obtain ⟨V, U, hV, hU, hs⟩ := hX T (le_of_max_le_left hT)
    refine ⟨V, hV, fun v hv =>
      (TG02.row_formula rh H.pos H.lp (TG02.win_pos H hV hv)).1, ?_⟩
    rw [abs_of_nonneg (TG02.energy_nonneg rh H hV)]
    have hl' : 1/Real.log T ≤ b^2/2 := (one_div_le H.lp (by positivity)).mpr hl
    refine (TG02.upper rh H hV hU (hC T H V U hV hU) hc hb hb1 hl').trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hs H.lp.le)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbe H.pos.le)
        (sq_nonneg (Real.log T)))).trans_eq (by ring)
