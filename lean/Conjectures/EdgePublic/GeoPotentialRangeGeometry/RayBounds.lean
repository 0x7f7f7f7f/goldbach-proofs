import Mathlib
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Core

noncomputable section
open scoped ContDiff
namespace PotentialRange

def rayRatio (A B C t : ℝ) : ℝ := (1 + A*t + B*t^2)/(1 + C*t^2)

private theorem rayRatio_inputs {A B C t : ℝ}
    (hA : |A| ≤ 2) (hB : |B| ≤ 1) (hC : |C| ≤ 1) (ht : |t| ≤ 1/32) :
    0 < 1 + A*t + B*t^2 ∧ 0 < 1 + C*t^2 := by
  have hAt : |A*t| ≤ 2*(1/32) := by rw [abs_mul]; gcongr
  have hsq (D : ℝ) (hD : |D| ≤ 1) : |D*t^2| ≤ 1*(1/32)^2 := by
    rw [abs_mul, abs_pow]
    gcongr
  constructor
  · linarith [(abs_le.mp hAt).1, (abs_le.mp (hsq B hB)).1]
  · linarith [(abs_le.mp (hsq C hC)).1]

theorem rayRatio_pos {A B C t : ℝ}
    (hA : |A| ≤ 2) (hB : |B| ≤ 1) (hC : |C| ≤ 1) (ht : |t| ≤ 1/32) :
    0 < rayRatio A B C t := by
  obtain ⟨hn, hd⟩ := rayRatio_inputs hA hB hC ht
  exact div_pos hn hd

private theorem ray_partial_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (f : E → ℝ → ℝ) (x : E × ℝ) (hf : ContDiffAt ℝ m (Function.uncurry f) x) :
    ContinuousAt (fun z : E × ℝ => iteratedDeriv m (f z.1) z.2) x := by
  induction m generalizing f with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hf.continuousAt
  | succ m ih =>
    simp only [iteratedDeriv_succ']
    apply ih (fun y => deriv (f y))
    rw [Nat.cast_succ] at hf
    have h : ContDiffAt ℝ ((m : ℕ∞ω) + 1)
        (Function.uncurry fun p : E × ℝ => f p.1) (x, x.2) :=
      hf.comp (f := fun q : (E × ℝ) × ℝ => (q.1.1, q.2)) (x, x.2) (by fun_prop)
    exact (ContDiffAt.fderiv_succ (f := fun p : E × ℝ => f p.1) (g := Prod.snd)
      h contDiffAt_snd).clm_apply (contDiffAt_const (c := (1 : ℝ)))

theorem ray_scalar_bound (m : ℕ) (g : ℝ → ℝ) (hg : ∀ x : ℝ, 0 < x → ContDiffAt ℝ m g x) :
    ∃ K : ℝ, 0 < K ∧ ∀ A B C t : ℝ, |A| ≤ 2 → |B| ≤ 1 → |C| ≤ 1 → |t| ≤ 1/32 →
      let f := fun r : ℝ => g (rayRatio A B C r)
      ContDiffAt ℝ m f t ∧ |iteratedDeriv m f t| ≤ K := by
  let S : Set ((ℝ × ℝ × ℝ) × ℝ) :=
    ((Set.Icc (-2) 2) ×ˢ (Set.Icc (-1) 1) ×ˢ (Set.Icc (-1) 1)) ×ˢ
      Set.Icc (-(1/32)) (1/32)
  let F : (ℝ × ℝ × ℝ) → ℝ → ℝ := fun a t => g (rayRatio a.1 a.2.1 a.2.2 t)
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc
  have hF (z) (hz : z ∈ S) : ContDiffAt ℝ m (Function.uncurry F) z := by
    have hA : |z.1.1| ≤ 2 := abs_le.mpr hz.1.1
    have hB : |z.1.2.1| ≤ 1 := abs_le.mpr hz.1.2.1
    have hC : |z.1.2.2| ≤ 1 := abs_le.mpr hz.1.2.2
    have ht : |z.2| ≤ 1/32 := abs_le.mpr hz.2
    have hd := (rayRatio_inputs hA hB hC ht).2.ne'
    refine (hg _ (rayRatio_pos hA hB hC ht)).comp
      (f := fun p : (ℝ × ℝ × ℝ) × ℝ => rayRatio p.1.1 p.1.2.1 p.1.2.2 p.2) z ?_
    unfold rayRatio
    fun_prop (disch := exact hd)
  have hD : ContinuousOn (fun z : (ℝ × ℝ × ℝ) × ℝ => iteratedDeriv m (F z.1) z.2) S :=
    fun z hz => (ray_partial_continuous m F z (hF z hz)).continuousWithinAt
  obtain ⟨K, hK⟩ := hS.exists_bound_of_continuousOn hD
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro A B C t hA hB hC ht
  have hz : ((A, B, C), t) ∈ S :=
    ⟨⟨abs_le.mp hA, abs_le.mp hB, abs_le.mp hC⟩, abs_le.mp ht⟩
  constructor
  · exact (hF _ hz).comp (f := fun r : ℝ => ((A, B, C), r)) t (by fun_prop)
  · have h := hK _ hz
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange
variable {d : ℕ}

theorem ray_dot_self_nonneg (v : Point d) : 0 ≤ dot v v :=
  sum_nonneg (fun i _ => mul_self_nonneg (v i))

theorem ray_den_pos (v : Point d) (t : ℝ) : 0 < 1 + dot v v / 4 * t * t := by
  rw [mul_assoc (_ / 4)]
  exact add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (div_nonneg (ray_dot_self_nonneg v) (by norm_num)) (mul_self_nonneg t))

theorem ray_unit {z v : Point d} (hz : sphere z) (ht : dot z v = 0) (t : ℝ) :
    sphere (ray z v t) := by
  let a := 1 - dot v v / 4 * t * t
  let b := 1 + dot v v / 4 * t * t
  have hb : b ≠ 0 := (ray_den_pos v t).ne'
  change (∑ j, ((a * z j + t * v j) / b)^2) = 1
  simp only [div_pow, ← sum_div]
  apply (div_eq_iff (pow_ne_zero 2 hb)).mpr
  calc
    _ = ∑ j, (a^2 * (z j)^2 + (2*a*t) * (z j*v j) + t^2 * (v j*v j)) := by
      refine sum_congr rfl (fun j _ => ?_)
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      unfold sphere at hz
      rw [hz]
      change a^2 * 1 + 2*a*t * dot z v + t^2 * dot v v = 1 * b^2
      rw [ht]
      unfold a b
      ring

theorem ray_dot (z v w : Point d) (t : ℝ) :
    dot (ray z v t) w =
      ((1-dot v v/4*t*t) * dot z w + t * dot v w) / (1+dot v v/4*t*t) := by
  let a := 1 - dot v v / 4 * t * t
  let b := 1 + dot v v / 4 * t * t
  change (∑ j, ((a * z j + t * v j) / b) * w j) =
    (a * (∑ j, z j * w j) + t * (∑ j, v j * w j)) / b
  rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
  refine sum_congr rfl (fun j _ => ?_)
  ring

theorem ray_chord_sq {z v w : Point d} (hz : sphere z) (ht : dot z v = 0)
    (hw : sphere w) (t : ℝ) :
    chord (ray z v t) w ^ 2 =
      (chord z w ^ 2 - 2 * dot v w * t + dot v v * (1 + dot z w) / 2 * t^2) /
        (1 + dot v v / 4 * t * t) := by
  rw [chord_sq_dot (ray_unit hz ht t) hw, ray_dot, chord_sq_dot hz hw]
  have hden := (ray_den_pos v t).ne'
  apply (eq_div_iff hden).mpr
  rw [sub_mul, mul_assoc 2, div_mul_cancel₀ _ hden]
  ring

/- Projection onto a tangent vector of length at most one. -/
theorem ray_proj {z v : Point d} (ht : dot z v = 0) (hv : dot v v ≤ 1) (w : Point d) :
    |dot v w| ≤ chord z w := by
  apply (sq_le_sq₀ (abs_nonneg _) (chord_nn _ _)).mp
  rw [sq_abs, chord_sq]
  let p := dot v w
  calc
    _ ≤ 2 * p^2 - p^2 * dot v v := by
      change p ^ 2 ≤ _
      linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg p)]
    _ = ∑ j, ((2*p) * (v j*w j) - (2*p) * (z j*v j) - p^2 * (v j*v j)) := by
      rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      change _ = 2*p * dot v w - 2*p * dot z v - p^2 * dot v v
      rw [ht]
      unfold p
      ring
    _ ≤ _ := by
      refine sum_le_sum (fun j _ => ?_)
      nlinarith only [sq_nonneg (w j-z j-p*v j)]

theorem ray_coeff_bounds {z v w : Point d} (hz : sphere z) (ht : dot z v = 0)
    (hv : dot v v ≤ 1) (hw : sphere w) (hc : 0 < chord z w) :
    |(-2 * dot v w) / chord z w| ≤ 2 ∧
    |dot v v * (1 + dot z w) / 2| ≤ 1 ∧
    |dot v v * chord z w ^ 2 / 4| ≤ 1 := by
  have hu := ray_dot_self_nonneg v
  have hzlo : 0 ≤ 1 + dot z w := by
    linarith only [chord_sq_bound hz hw, chord_sq_dot hz hw]
  have hzhi : 1 + dot z w ≤ 2 := by
    linarith only [sq_nonneg (chord z w), chord_sq_dot hz hw]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos hc, div_le_iff₀ hc, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (ray_proj ht hv w) (by norm_num)
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg hu hzlo) (by norm_num))]
    linarith only [mul_le_mul hv hzhi hzlo zero_le_one]
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg hu (sq_nonneg _)) (by norm_num))]
    linarith only [mul_le_mul hv (chord_sq_bound hz hw) (sq_nonneg _) zero_le_one]

theorem ray_chord_normalize {h : ℝ} {z v w : Point d} (hh : 0 < h)
    (hz : sphere z) (ht : dot z v = 0) (hw : sphere w) (hc : 0 < chord z w) (u : ℝ) :
    (chord (ray z v (h*u)) w / h)^2 = (chord z w / h)^2 *
      (1 + (-2 * dot v w / chord z w) * (u / (chord z w / h)) +
        dot v v * (1 + dot z w) / 2 * (u / (chord z w / h))^2) /
      (1 + dot v v * chord z w^2 / 4 * (u / (chord z w / h))^2) := by
  have hnum : (chord z w / h)^2 *
      (1 + (-2 * dot v w / chord z w) * (u / (chord z w / h)) +
        dot v v * (1 + dot z w) / 2 * (u / (chord z w / h))^2) =
      (chord z w ^ 2 - 2 * dot v w * (h*u) + dot v v * (1 + dot z w) / 2 * (h*u)^2) /
        h^2 := by
    field_simp
    ring
  have hden : 1 + dot v v * chord z w^2 / 4 * (u / (chord z w / h))^2 =
      1 + dot v v / 4 * (h*u) * (h*u) := by
    field_simp
  rw [hnum, hden, div_pow, ray_chord_sq hz ht hw]
  ring

theorem ray_chord_data {h L : ℝ} {z v w : Point d} (hh : 0 < h) (hL : 1 ≤ L)
    (hz : sphere z) (ht : dot z v = 0) (hv : dot v v ≤ 1) (hw : sphere w)
    (hfar : 32*L < chord z w / h) :
    ∃ A B C : ℝ, |A| ≤ 2 ∧ |B| ≤ 1 ∧ |C| ≤ 1 ∧
      ∀ t : ℝ, (chord (ray z v (h*(L*t))) w / h)^2 = (chord z w / h)^2 *
        (1 + A * (L*t/(chord z w/h)) + B * (L*t/(chord z w/h))^2) /
        (1 + C * (L*t/(chord z w/h))^2) := by
  have hc : 0 < chord z w := by
    have hpos : 0 < chord z w / h := by linarith only [hfar, hL]
    simpa only [zero_mul] using (lt_div_iff₀ hh).mp hpos
  obtain ⟨ha, hb, hq⟩ := ray_coeff_bounds hz ht hv hw hc
  exact ⟨_, _, _, ha, hb, hq, fun t => ray_chord_normalize hh hz ht hw hc (L*t)⟩

end PotentialRange
end

noncomputable section
open Filter Topology
namespace PotentialRange

/-- Dilation only uses the local derivative. The profile can be singular
away from the compact interval on which the estimate is applied. -/
private theorem ray_kernel_dilate (m : ℕ) (f : ℝ → ℝ) (c : ℝ) :
    iteratedDeriv m (fun x : ℝ => f (c * x)) =
      fun x => c ^ m * iteratedDeriv m f (c * x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    funext x
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]

private theorem ray_kernel_smooth (s : ℝ) (m : ℕ) (x : ℝ) (hx : 0 < x) :
    ContDiffAt ℝ m (fun u : ℝ => kernel s (Real.sqrt u)) x := by
  have hd : ContDiffAt ℝ m Real.sqrt x := Real.contDiffAt_sqrt hx.ne'
  have hn : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rcases lt_trichotomy 0 s with h | h | h
  · simp only [kernel, ite_eq_left h]
    exact hd.rpow_const_of_ne hn
  · subst s
    simp only [kernel, lt_self_iff_false, ite_false, ite_true]
    exact (hd.log hn).neg
  · simp only [kernel, ite_eq_right h.not_gt, ite_eq_right h.ne]
    exact (hd.rpow_const_of_ne (p := -s) hn).neg

private theorem ray_kernel_mul (s : ℝ) {D y : ℝ} (hD : 0 < D) (hy : 0 < y) :
    kernel s (D * y) =
      (if s = 0 then -Real.log D else 0) + D ^ (-s) * kernel s y := by
  by_cases hs : s = 0
  · subst s
    simp [kernel, Real.log_mul hD.ne' hy.ne', add_comm]
  · simp only [kernel, ite_eq_right hs, Real.mul_rpow hD.le hy.le, zero_add]
    split_ifs <;> ring

/-- A normalized positive squared chord yields the stated scale for every
positive-order derivative. In the logarithmic case its offset is constant. -/
private theorem ray_kernel_profile {m : ℕ} (hm : 1 ≤ m) {s D L t K : ℝ}
    (hD : 0 < D) (hL : 0 ≤ L) (ht : |L / D * t| < 1/32)
    (q y : ℝ → ℝ) (hy : ∀ r, 0 ≤ y r)
    (hmodel : ∀ r, y r ^ 2 = D ^ 2 * q (L / D * r))
    (hq : ∀ u, |u| ≤ 1/32 → 0 < q u)
    (hf : ContDiffAt ℝ m (fun u => kernel s (Real.sqrt (q u))) (L / D * t))
    (hb : |iteratedDeriv m (fun u => kernel s (Real.sqrt (q u))) (L / D * t)| ≤ K) :
    ContDiffAt ℝ m (fun r => kernel s (y r)) t ∧
      |iteratedDeriv m (fun r => kernel s (y r)) t| ≤ K * L^m * D^(-s-(m:ℝ)) := by
  let f : ℝ → ℝ := fun u => kernel s (Real.sqrt (q u))
  let a : ℝ := if s = 0 then -Real.log D else 0
  have he : (fun r => kernel s (y r)) =ᶠ[𝓝 t]
      (fun r => a + D^(-s) * f (L / D * r)) := by
    have hc : ContinuousAt (fun r : ℝ => |L / D * r|) t := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds ht)] with r hr
    have hp : 0 < q (L / D * r) := hq _ (le_of_lt hr)
    have hval : y r = D * Real.sqrt (q (L / D * r)) := by
      calc
        y r = Real.sqrt (y r ^ 2) := (Real.sqrt_sq (hy r)).symm
        _ = D * Real.sqrt (q (L / D * r)) := by
          rw [hmodel, Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD.le]
    change kernel s (y r) = _
    rw [hval]
    exact ray_kernel_mul s hD (Real.sqrt_pos.mpr hp)
  have hcomp : ContDiffAt ℝ m (fun r => f (L / D * r)) t :=
    hf.comp (f := fun r : ℝ => L / D * r) t (by fun_prop)
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ he
    exact contDiffAt_const.add (contDiffAt_const.mul hcomp)
  · rw [he.iteratedDeriv_eq m, iteratedDeriv_const_add hm,
        iteratedDeriv_const_mul_field, ray_kernel_dilate]
    have hu : 0 ≤ (L / D)^m := pow_nonneg (div_nonneg hL hD.le) m
    have hv := Real.rpow_nonneg hD.le (-s)
    rw [abs_mul, abs_of_nonneg hv, abs_mul, abs_of_nonneg hu]
    calc
      _ ≤ D^(-s) * ((L / D)^m * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hu) hv
      _ = K * L^m * D^(-s-(m:ℝ)) := by
        rw [Real.rpow_sub hD, Real.rpow_natCast, div_pow]
        ring

/-- Uniform ray derivative bound for arbitrary real kernel exponent. -/
theorem ray_kernel (d : ℕ) (s : ℝ) (m : ℕ) (hm : 1 ≤ m) : RayKernel d s m := by
  obtain ⟨K, hK, hbound⟩ :=
    ray_scalar_bound m (fun u => kernel s (Real.sqrt u)) (ray_kernel_smooth s m)
  refine ⟨K, hK, ?_⟩
  intro h L z v w hh hL hz ht hv hw hfar t hmem
  obtain ⟨A, B, C, hA, hB, hC, hsq⟩ := ray_chord_data hh hL hz ht hv hw hfar
  let D := chord z w / h
  change 32 * L < D at hfar
  have hD : 0 < D := by linarith only [hL, hfar]
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hsmall : |L / D * t| < 1/32 := by
    have hn := div_nonneg hL0 hD.le
    rw [abs_of_nonneg (mul_nonneg hn hmem.1)]
    exact (mul_le_of_le_one_right hn hmem.2).trans_lt
      ((div_lt_iff₀ hD).mpr (by linarith only [hfar]))
  obtain ⟨hreg, hest⟩ := hbound A B C (L / D * t) hA hB hC hsmall.le
  refine ray_kernel_profile hm hD hL0 hsmall (rayRatio A B C)
    (fun r => chord (ray z v (h*(L*r))) w / h)
    (fun _ => div_nonneg (chord_nn _ _) hh.le) ?_
    (fun _ => rayRatio_pos hA hB hC) hreg hest
  intro r
  dsimp only [rayRatio]
  rw [show L / D * r = L * r / D by ring, ← mul_div_assoc]
  exact hsq r

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange

/-- The cutoff is fixed at the initial point z. Near terms vanish on the entire
ray, and the shell estimate controls the sum of the far derivatives. -/
theorem ray_derivatives {d m : ℕ} {s u : ℝ} (hm : 1 ≤ m) (hk : RayKernel d s m)
    (hb : ShellBound d u (s+(m:ℝ))) {L : ℝ} (hL : 1 ≤ L) :
    ∃ J : ℝ, 0 < J ∧ ∀ {N : ℕ} {l h : ℝ} {x : Fin N → Point d},
      Coarse x l u h → (∀ j, sphere (x j)) →
      ∀ (z v : Point d), sphere z → dot z v = 0 → dot v v ≤ 1 →
      ∀ a : ℝ, ∀ t ∈ Set.Icc (0:ℝ) 1,
        let g := fun r : ℝ => rayField s h L a x z (ray z v (h*(L*r)))
        ContDiffAt ℝ m g t ∧ |iteratedDeriv m g t| ≤ J*((N:ℝ)*h^d) := by
  obtain ⟨C,hC,hker⟩ := hk
  obtain ⟨D,hD,hshell⟩ := hb
  have hL0 := zero_lt_one.trans_le hL
  refine ⟨C*L^m*D, by positivity, ?_⟩
  intro N l h x hc hx z v hz hv hv' a t ht
  let f := fun (j : Fin N) (r : ℝ) =>
    if chord z (x j) / h ≤ 32*L then 0
    else kernel s (chord (ray z v (h*(L*r))) (x j) / h)
  let b := fun j => if chord z (x j) / h ≤ 32*L then 0
    else (chord z (x j) / h)^(-(s+(m:ℝ)))
  have term (j : Fin N) :
      ContDiffAt ℝ m (f j) t ∧ |iteratedDeriv m (f j) t| ≤ C*L^m*b j := by
    by_cases hj : chord z (x j) / h ≤ 32*L
    · simp only [f, b, ite_eq_left hj, mul_zero, iteratedDeriv_fun_const_zero, abs_zero]
      exact ⟨contDiffAt_const, le_rfl⟩
    · have he : -(s+(m:ℝ)) = -s-(m:ℝ) := by ring
      simpa only [f, b, ite_eq_right hj, he] using
        hker h L z v (x j) hc.1 hL hz hv hv' (hx j) (lt_of_not_ge hj) t ht
  have cf : ∀ j ∈ (univ : Finset (Fin N)), ContDiffAt ℝ m (f j) t :=
    fun j _ => (term j).1
  have csum : ContDiffAt ℝ m (fun r => ∑ j, f j r) t := ContDiffAt.sum cf
  have ca : ContDiffAt ℝ m (fun _ : ℝ => a) t := contDiffAt_const
  refine ⟨csum.sub ca, ?_⟩
  change |iteratedDeriv m (fun r => (∑ j, f j r) - a) t| ≤ _
  rw [iteratedDeriv_fun_sub csum ca, iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hm),
    sub_zero, iteratedDeriv_fun_sum cf]
  calc
    _ ≤ ∑ j, |iteratedDeriv m (f j) t| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, C*L^m*b j := sum_le_sum fun j _ => (term j).2
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc (C*L^m) D]
      exact mul_le_mul_of_nonneg_left (hshell hL hc z hz) (by positivity)

end PotentialRange
end

noncomputable section
open Finset
namespace PotentialRange
variable {d N : ℕ}

/-- A shell in a cap larger than the coarse scale. Beyond radius two the
trivial cardinality bound suffices, even when the coarse interval is empty. -/
private theorem shell_card_le {x : Fin N → Point d} {l u h r : ℝ} {z : Point d}
    (hu : 0 < u) (hc : Coarse x l u h) (hz : sphere z) (hr : h < r)
    (T : Finset (Fin N)) (ht : ∀ i ∈ T, chord z (x i) ≤ r) :
    (T.card : ℝ) ≤ (u+1)*((N:ℝ)*r^d) := by
  have hr0 := hc.1.trans hr
  by_cases h2 : r ≤ 2
  · have hp := (hc.2.2.2 r hr h2 z hz).2
    rw [population, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hp
    have hs : T ⊆ univ.filter (fun i => chord z (x i) ≤ r) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _, ht i hi⟩
    exact (Nat.cast_le.mpr (card_le_card hs)).trans
      (hp.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
  · calc
      (T.card : ℝ) ≤ N := by exact_mod_cast (show T.card ≤ N by simpa using card_le_univ T)
      _ ≤ (N:ℝ)*r^d := le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by linarith))
      _ ≤ (u+1)*((N:ℝ)*r^d) := le_mul_of_one_le_left (by positivity) (by linarith)

/-- Group the far points by the integer part of their rescaled distance.
The shell with index k lies within radius 2kh and contributes O(k^(d-q)). -/
theorem shell_bound {u q : ℝ} (hu : 0 < u) (hq : (d:ℝ) + 1 < q) :
    ShellBound d u q := by
  let a := fun k : ℕ => (k:ℝ)^((d:ℝ)-q)
  have ha : ∀ k, 0 ≤ a k := fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hs : Summable a := Real.summable_nat_rpow.mpr (by linarith)
  have hsum : 0 ≤ ∑' k, a k := tsum_nonneg ha
  refine ⟨(u+1)*2^d*((∑' k, a k)+1), by positivity, ?_⟩
  intro N l h L x hL hc z hz
  have hh := hc.1
  have hq' : -q ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  let r := fun i => chord z (x i) / h
  let J := univ.filter (fun i => ¬ r i ≤ 32*L)
  let t := fun i => ⌊r i⌋₊
  let S := J.image t
  let B := (u+1)*2^d*((N:ℝ)*h^d)
  have hm : ∀ i ∈ J, t i ∈ S := fun i hi => mem_image_of_mem t hi
  calc
    _ = ∑ i ∈ J, (r i)^(-q) := by simp only [J, r, sum_filter, ite_not]
    _ ≤ ∑ k ∈ S, B*a k := by
      rw [← sum_fiberwise_of_maps_to hm]
      refine sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ (k:ℝ) := by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
        have hi' := lt_of_not_ge (mem_filter.mp hi).2
        have ht : 1 ≤ t i := Nat.le_floor (by push_cast; linarith)
        exact_mod_cast ht
      have hk0 : 0 < (k:ℝ) := zero_lt_one.trans_le hk1
      let T := J.filter (fun i => t i = k)
      have ht (i : Fin N) (hi : i ∈ T) : chord z (x i) ≤ 2*(k:ℝ)*h := by
        apply (div_le_iff₀ hh).mp
        have hfloor : r i < (k:ℝ)+1 := by
          rw [← (mem_filter.mp hi).2]
          exact Nat.lt_floor_add_one _
        exact hfloor.le.trans (by linarith)
      have hcard := shell_card_le hu hc hz
        (lt_mul_of_one_lt_left hh (show 1 < 2*(k:ℝ) by linarith)) T ht
      have hw (i : Fin N) (hi : i ∈ T) : (r i)^(-q) ≤ (k:ℝ)^(-q) := by
        refine Real.rpow_le_rpow_of_nonpos hk0 ?_ hq'
        rw [← (mem_filter.mp hi).2]
        exact Nat.floor_le (div_nonneg (chord_nn _ _) hh.le)
      refine (sum_le_sum hw).trans ?_
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hk0.le (-q))).trans_eq ?_
      unfold B a
      rw [sub_eq_add_neg, Real.rpow_add hk0, Real.rpow_natCast, mul_pow, mul_pow]
      ring
    _ = B * (∑ k ∈ S, a k) := (mul_sum _ _ _).symm
    _ ≤ B * ((∑' k, a k)+1) := by
      have hfin := hs.sum_le_tsum S (fun k _ => ha k)
      exact mul_le_mul_of_nonneg_left (by linarith) (by unfold B; positivity)
    _ = _ := by unfold B; ring

end PotentialRange
end

/-!
# One-dimensional interpolation on the unit interval

The mean value theorem first supplies one controlled point for each
derivative by sampling on two separated subintervals. A bound on the
next derivative then makes the estimate uniform on the whole interval.
-/

noncomputable section

namespace PotentialRange

namespace Interpolation

open Set

variable {m k : ℕ} {g : ℝ → ℝ}

/-- Only pointwise smoothness on the closed interval is needed. -/
theorem diff_at {x : ℝ} (h : ContDiffAt ℝ m g x) (hk : k < m) :
    DifferentiableAt ℝ (iteratedDeriv k g) x := by
  induction k generalizing g m with
  | zero =>
    rw [iteratedDeriv_zero]
    exact h.differentiableAt (by exact_mod_cast hk.ne')
  | succ k ih =>
    rw [iteratedDeriv_succ']
    apply ih (m := k + 1) _ (by omega)
    exact h.derivWithin (by exact_mod_cast hk)

/-- On every nondegenerate subinterval, a single derivative value
can be controlled by the size of the function. -/
theorem sample (hk : k ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℝ) (A : ℝ), 0 ≤ A →
      (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ m f t) →
      (∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ A) →
      ∃ t ∈ Icc a b, |iteratedDeriv k f t| ≤ K * A := by
  induction k generalizing a b with
  | zero =>
    refine ⟨1, by norm_num, fun f A _ _ hf => ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩⟩
    simpa using hf a ⟨ha, hab.le.trans hb⟩
  | succ k ih =>
    let c := (2 * a + b) / 3
    let d := (a + 2 * b) / 3
    have hac : a < c := by unfold c; linarith
    have hcd : c < d := by unfold c d; linarith
    have hdb : d < b := by unfold d; linarith
    obtain ⟨L, hL, hleft⟩ := ih (by omega) a c ha hac (by linarith)
    obtain ⟨R, hR, hright⟩ := ih (by omega) d b (by linarith) hdb hb
    refine ⟨(R + L) / (d - c), div_pos (by positivity) (sub_pos.mpr hcd), ?_⟩
    intro f A hA hs hf
    obtain ⟨u, ⟨hau, huc⟩, hu⟩ := hleft f A hA hs hf
    obtain ⟨v, ⟨hdv, hvb⟩, hv⟩ := hright f A hA hs hf
    have huv : u < v := by linarith
    have hd (x : ℝ) (hx : x ∈ Icc u v) : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      diff_at (hs x ⟨ha.trans (hau.trans hx.1), hx.2.trans (hvb.trans hb)⟩) hk
    obtain ⟨t, ⟨hut, htv⟩, ht⟩ := exists_deriv_eq_slope (iteratedDeriv k f) huv
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
    refine ⟨t, ⟨hau.trans hut.le, htv.le.trans hvb⟩, ?_⟩
    rw [iteratedDeriv_succ, ht, abs_div, abs_of_pos (sub_pos.mpr huv)]
    calc
      _ ≤ (R * A + L * A) / (d - c) :=
        div_le_div₀ (by positivity) ((abs_sub _ _).trans (add_le_add hv hu))
          (sub_pos.mpr hcd) (sub_le_sub hdv huc)
      _ = _ := by ring

/-- Descend one order at a time from the prescribed top derivative. -/
theorem uniform (hk : k ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℝ) (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ m f t) →
      (∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ A) →
      (∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv m f t| ≤ B) →
      ∀ t ∈ Icc (0:ℝ) 1, |iteratedDeriv k f t| ≤ K * (A + B) := by
  induction hk using Nat.decreasingInduction with
  | self =>
    refine ⟨1, by norm_num, ?_⟩
    intro f A B hA _ _ _ hB t ht
    exact (hB t ht).trans (by linarith)
  | of_succ k hk ih =>
    obtain ⟨L, hL, hnext⟩ := ih
    obtain ⟨R, hR, hsample⟩ := sample hk.le 0 1 le_rfl zero_lt_one le_rfl
    refine ⟨L + R, by positivity, ?_⟩
    intro f A B hA hB hs hf htop t ht
    obtain ⟨x, hx, hval⟩ := hsample f A hA hs hf
    have hd (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : DifferentiableAt ℝ (iteratedDeriv k f) y :=
      diff_at (hs y hy) hk
    have hbound (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
        ‖deriv (iteratedDeriv k f) y‖ ≤ L * (A + B) := by
      rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
      exact hnext f A B hA hB hs hf htop y hy
    have hdist := Convex.norm_image_sub_le_of_norm_deriv_le hd hbound (convex_Icc _ _) hx ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hdist
    have htx : |t - x| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [ht.2, hx.1], by linarith [hx.2, ht.1]⟩
    calc
      _ ≤ |iteratedDeriv k f t - iteratedDeriv k f x| + |iteratedDeriv k f x| :=
        sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _)
      _ ≤ L * (A + B) * 1 + R * A := add_le_add
        (hdist.trans (mul_le_mul_of_nonneg_left htx (by positivity))) hval
      _ ≤ _ := by nlinarith

end Interpolation

/-- The two difference estimates and the second derivative estimate
share one strictly positive constant independent of the function. -/
theorem rayInterpolate {m : ℕ} (hm : 3 ≤ m) : RayInterpolate m := by
  obtain ⟨L, hL, hfirst⟩ := Interpolation.uniform (m := m) (k := 1) (by omega)
  obtain ⟨R, hR, hsecond⟩ := Interpolation.uniform (m := m) (k := 2) (by omega)
  let C := 1 + L + R
  have hC : 0 < C := by unfold C; positivity
  have hden : 0 < 16 * C := by positivity
  have he : 1 / (16 * C) ≤ 1 := (div_le_iff₀ hden).mpr (by unfold C; linarith)
  refine ⟨1 / (16 * C), C, by positivity, he, hC, ?_⟩
  intro g A B hA hB hs hf htop
  have hzero : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : DifferentiableAt ℝ g t :=
    (hs t ht).differentiableAt (by exact_mod_cast (show m ≠ 0 by omega))
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ‖deriv g t‖ ≤ C * (A + B) := by
    rw [Real.norm_eq_abs, ← iteratedDeriv_one]
    exact (hfirst g A B hA hB hs hf htop t ht).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))
  have hdiff (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : |g t - g 0| ≤ C * (A+B) * t := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le hd hbound (convex_Icc _ _) hzero ht
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] using h
  refine ⟨?_, hdiff, ?_⟩
  · intro t ht
    have ht1 := ht.2.trans he
    have hct : C * t ≤ 1 / 16 := by linarith [(le_div_iff₀ hden).mp ht.2]
    apply (hdiff t ⟨ht.1, ht1⟩).trans
    have hta := mul_le_mul_of_nonneg_left hct hA
    have htb := mul_le_mul_of_nonneg_left ht1 (show 0 ≤ C * B by positivity)
    linarith
  · have h := hsecond g A B hA hB hs hf htop 0 hzero
    rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity))

end PotentialRange
end
