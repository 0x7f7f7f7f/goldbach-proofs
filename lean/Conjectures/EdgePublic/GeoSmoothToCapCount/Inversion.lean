import Conjectures.EdgePublic.GeoSmoothToCapCount.Regularization

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


open EuclideanGeometry

structure Mirror (d : ℕ) where
  T : S d → S d
  J : S d → ℝ
  cont : Continuous J
  pos : ∀ x, 0 < J x
  inv : Function.Involutive T
  recip : ∀ x, J (T x) * J x = 1
  ratio : ∀ x y, dist (T x) (T y) ^ 2 = J x * J y * dist x y ^ 2

lemma mirrorUnit (a : E d) (R : ℝ) (h : ‖a‖^2 = 1+R^2) (x : S d) (hx : x.val ≠ a) :
    inversion a R x.val ∈ S d := by
  rw [mem_sphere_zero_iff_norm]
  have he : dist x.val a ^ 2 = 1-2*⟪x.val,a⟫+‖a‖^2 := by
    rw [dist_eq_norm, norm_sub_sq_real, unit]
    ring
  have hk : 2 * ⟪x.val-a,a⟫ = -dist x.val a ^ 2 - R^2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    linarith
  have hpos := (dist_pos.mpr hx).ne'
  have hc : ‖inversion a R x.val‖^2 = 1 := by
    change ‖(R / dist x.val a)^2 • (x.val-a) + a‖^2 = 1
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (sq_nonneg _), ← dist_eq_norm,
      real_inner_smul_left, h]
    field_simp
    linear_combination R^2 * hk
  nlinarith [norm_nonneg (inversion a R x.val)]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


open EuclideanGeometry
def mirrorOf (a : E d) (R : ℝ) (h : ‖a‖^2 = 1+R^2) (hr : 0 < R) : Mirror d := by
  have hn (x : S d) : x.val ≠ a := by
    intro he
    rw [← he, unit] at h
    nlinarith
  let T := fun x : S d => (⟨inversion a R x.val, mirrorUnit a R h x (hn x)⟩ : S d)
  let J := fun x : S d => R^2 / dist x.val a ^ 2
  have hp (x : S d) := dist_pos.mpr (hn x)
  refine ⟨T,J,?_,?_,?_,?_,?_⟩
  · unfold J
    exact continuous_const.div ((continuous_subtype_val.dist continuous_const).pow 2)
      (fun x => pow_ne_zero 2 (hp x).ne')
  · intro x
    exact div_pos (sq_pos_of_pos hr) (sq_pos_of_pos (hp x))
  · intro x
    exact Subtype.ext (inversion_inversion _ hr.ne' _)
  · intro x
    change R^2 / dist (inversion a R x.val) a ^ 2 * (R^2 / dist x.val a ^ 2) = 1
    rw [dist_inversion_center]
    have := hp x
    field_simp
  intro x y
  change dist (inversion a R x.val) (inversion a R y.val) ^ 2 = J x * J y * dist x.val y.val ^ 2
  rw [dist_inversion_inversion (hn x) (hn y)]
  unfold J
  ring

lemma Mirror.distEq (M : Mirror d) (x y : S d) :
    dist (M.T x) (M.T y) = Real.sqrt (M.J x * M.J y) * dist x y := by
  have hp := mul_pos (M.pos x) (M.pos y)
  exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp (by
    rw [M.ratio, mul_pow (Real.sqrt _), Real.sq_sqrt hp.le])

lemma Mirror.contT (M : Mirror d) : Continuous M.T := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp_rw [M.distEq]
  have hh : Continuous (fun y => Real.sqrt (M.J y * M.J x) * dist y x) := by
    have := M.cont
    fun_prop
  simpa only [dist_self,mul_zero] using hh.tendsto x
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def jac (t : ℝ) := Real.sqrt (t^2*(4+t^2))
lemma jac_pos (ht : 0 < t) : 0 < jac t := by unfold jac; positivity

lemma mirrorScale (ht : 0 < t) : ∃ c : ℝ, 1 < c ∧ (c-1)^2 = c*t^2 ∧ c^2-1 = c*jac t := by
  have hj : jac t ^ 2 = t^2*(4+t^2) := Real.sq_sqrt (by positivity)
  have hp := jac_pos ht
  refine ⟨1 + (t^2+jac t) / 2,?_,?_,?_⟩
  · nlinarith
  · linear_combination hj / 4
  · linear_combination -hj / 4

lemma mirrorBy (ht : 0 < t) (z : S d) :
    ∃ M : Mirror d, ∀ x, M.J x = jac t / (t^2 + dist x z^2) := by
  obtain ⟨c,hc,he,hj⟩ := mirrorScale ht
  have hp : 0 < c := by linarith
  let a := c • z.val
  let R := Real.sqrt (c^2-1)
  have hp' : 0 < c^2-1 := by nlinarith
  have hr : R^2 = c^2-1 := Real.sq_sqrt hp'.le
  have ha : ‖a‖^2 = 1+R^2 := by
    rw [hr]
    unfold a
    rw [norm_smul, Real.norm_of_nonneg hp.le, unit]
    ring
  refine ⟨mirrorOf a R ha (Real.sqrt_pos.mpr hp'),?_⟩
  intro x
  have hd : dist x.val a ^ 2 = c * (t^2 + dist x z ^ 2) := by
    change _ = c * (t^2 + dist x.val z.val ^ 2)
    rw [dist_eq_norm, norm_sub_sq_real, dist_eq_norm, norm_sub_sq_real, unit, unit]
    unfold a
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hp.le, unit]
    linear_combination he
  change R^2 / dist x.val a ^ 2 = _
  rw [hd, hr, hj, mul_div_mul_left _ _ hp.ne']
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def area (d : ℕ) := 1 / (d:ℝ) / Afunc d 2
lemma area_pos (hd : 2 ≤ d) : 0 < area d := by
  have hp := Afunc_pos hd (by norm_num : (0:ℝ) < 2) le_rfl
  have hi : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  unfold area
  positivity

lemma ballArea (hd : 2 ≤ d) (x : S d) {r : ℝ} (hr : 0 < r) (hr2 : r ≤ 2) :
    (sigma d).real (Metric.ball x r) = Afunc d r / Afunc d 2 := by
  change (sigma d {w : S d | dist w.val x.val < r}).toReal = _
  rw [sigma_openCap hd x hr.le hr2, ENNReal.toReal_ofReal]
  exact div_nonneg (Afunc_pos hd hr hr2).le (Afunc_pos hd (by norm_num) le_rfl).le

lemma areaUpper (hd : 2 ≤ d) (x : S d) {r : ℝ} (hr : 0 < r) :
    (sigma d).real (Metric.ball x r) ≤ area d * r^d := by
  have hp := Afunc_pos hd (by norm_num : (0:ℝ) < 2) le_rfl
  have h (u : ℝ) (hu : 0 < u) (hu' : u ≤ 2) : Afunc d u / Afunc d 2 ≤ area d * u^d := by
    unfold area
    rw [show 1 / (d:ℝ) / Afunc d 2 * u ^ d = (u^d / d) / Afunc d 2 by ring]
    exact div_le_div_of_nonneg_right (Afunc_le_pow_div hd hu.le hu') hp.le
  by_cases hr' : r ≤ 2
  · rw [ballArea hd x hr hr']
    exact h _ hr hr'
  have he := h 2 (by norm_num) le_rfl
  rw [div_self hp.ne'] at he
  exact (show (sigma d).real (Metric.ball x r) ≤ 1 by simp).trans (he.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (le_of_not_ge hr') d) (area_pos hd).le))

lemma areaLower (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x : S d,
      (1-ε) * area d * r^d ≤ (sigma d).real (Metric.ball x r) := by
  let A := (d:ℝ) / (8 * (d+2:ℝ))
  have hp := Afunc_pos hd (by norm_num : (0:ℝ) < 2) le_rfl
  have hi : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hh : Continuous (fun r : ℝ => A * r^2) := by fun_prop
  have hlim : ∀ᶠ r in 𝓝[>] (0:ℝ), A * r^2 < ε / d :=
    (hh.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).eventually
      (gt_mem_nhds (by simpa using div_pos hε hi : A * (0:ℝ)^2 < ε / d))
  filter_upwards [hlim,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 2))] with r h hr hr2 x
  rw [ballArea hd x hr (le_of_lt hr2)]
  unfold area
  rw [show (1-ε) * (1 / (d:ℝ) / Afunc d 2) * r^d = ((1-ε) * (1 / d) * r^d) / Afunc d 2 by ring]
  apply div_le_div_of_nonneg_right _ hp.le
  have hb := (pow_div_sub_Afunc_le hd (le_of_lt hr) (le_of_lt hr2)).2
  rw [pow_add] at hb
  have ht := mul_le_mul_of_nonneg_right h.le (pow_nonneg (le_of_lt hr) d)
  unfold A at ht
  simp only [div_eq_mul_inv] at hb ht ⊢
  linarith only [hb,ht]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable (M : Mirror d)
lemma Mirror.small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x y : S d, dist (M.T x) y < r →
      dist x (M.T y) < (1+ε) * M.J y * r := by
  let D := fun p : S d × S d => Real.sqrt (M.J p.1 * M.J p.2) / M.J p.2
  have hc : Continuous D := by
    have h : Continuous M.J := M.cont
    unfold D
    exact ((h.comp continuous_fst).mul (h.comp continuous_snd)).sqrt.div
      (h.comp continuous_snd) (fun a => (M.pos a.2).ne')
  have he (x : S d) : D (x,x) = 1 := by
    change Real.sqrt (M.J x * M.J x) / M.J x = 1
    rw [Real.sqrt_mul_self (M.pos x).le, div_self (M.pos x).ne']
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr x y hx
  have hu := h (a := (M.T x,y)) (b := (y,y))
    (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hx.trans hr)
  rw [he,Real.dist_eq] at hu
  have h1 := (abs_lt.mp hu).2
  have h2 : Real.sqrt (M.J (M.T x) * M.J y) ≤ (1+ε) * M.J y :=
    (div_le_iff₀ (M.pos y)).mp (show D (M.T x,y) ≤ 1+ε by linarith)
  calc
    dist x (M.T y) = dist (M.T (M.T x)) (M.T y) := by rw [M.inv]
    _ = _ := M.distEq _ _
    _ < _ := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h2 hx dist_nonneg
      (mul_pos (by positivity) (M.pos y))
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable (M : Mirror d) (g : S d → ℝ)
def lens (r : ℝ) (x y : S d) := (Metric.ball (M.T x) r).indicator g y
lemma lens_int (hg : Continuous g) (r : ℝ) :
    Integrable (Function.uncurry (lens M g r)) ((sigma d).prod (sigma d)) := by
  have hu : MeasurableSet {p : S d × S d | dist p.2 (M.T p.1) < r} :=
    measurableSet_lt (continuous_snd.dist (M.contT.comp continuous_fst)).measurable measurable_const
  exact (kernelIntegrable (sigma d) (sigma d)
    (g:= fun _ y => g y) (hg.comp continuous_snd)).indicator hu

lemma lensIntRight (r : ℝ) (hg : Continuous g) (x : S d) :
    Integrable (lens M g r x) (sigma d) :=
  (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    Metric.isOpen_ball.measurableSet

lemma lensLeft (hd : 2 ≤ d) {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hs : ∀ x y, dist (M.T x) y < r → dist x (M.T y) < (1+ε) * M.J y * r)
    (hn : ∀ x, 0 ≤ g x) (y : S d) :
    (∫ x, lens M g r x y ∂sigma d) ≤ area d * r^d * (1+ε)^d * (M.J y ^ d * g y) := by
  let u := (1+ε) * M.J y * r
  have hp : 0 < u := mul_pos (mul_pos (by positivity) (M.pos y)) hr
  let V := {x : S d | dist (M.T x) y < r}
  have hv : MeasurableSet V := measurableSet_lt (M.contT.dist continuous_const).measurable measurable_const
  have e : (fun x => lens M g r x y) = V.indicator (fun _ => g y) := by
    funext x
    simp only [lens, V, Set.indicator, Metric.mem_ball, Set.mem_ofPred_eq, dist_comm y (M.T x)]
  rw [e,integral_indicator_const _ hv,smul_eq_mul]
  have hsub : V ⊆ Metric.ball (M.T y) u := fun x hx => hs x y hx
  have h₁ := (measureReal_mono (μ:=sigma d) hsub).trans (areaUpper hd _ hp)
  apply (mul_le_mul_of_nonneg_right h₁ (hn y)).trans
  unfold u
  rw [mul_pow,mul_pow]
  exact le_of_eq (by ring)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable (M : Mirror d) (g : S d → ℝ)
lemma lensRight (hd : 2 ≤ d) {ε r : ℝ} (he : 0 < ε) (hr : 0 < r)
    (hl : ∀ x : S d, (1-ε) * area d * r^d ≤ (sigma d).real (Metric.ball x r))
    (hs : ∀ x y, dist x y < r → dist (g x) (g y) < ε)
    (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) (x : S d) :
    area d * r^d * ((1-ε) * g (M.T x) - ε) ≤ ∫ y, lens M g r x y ∂sigma d := by
  let A := Metric.ball (M.T x) r
  have ha : MeasurableSet A := Metric.isOpen_ball.measurableSet
  have hle : A.indicator (fun _ => g (M.T x) - ε) ≤ lens M g r x := by
    intro y
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem hy]
      unfold lens
      rw [Set.indicator_of_mem hy]
      have hh := hs y (M.T x) hy
      rw [Real.dist_eq] at hh
      linarith [(abs_lt.mp hh).1]
    rw [Set.indicator_of_notMem hy]
    unfold lens
    rw [Set.indicator_of_notMem hy]
  apply le_trans _ (integral_mono ((integrable_const _).indicator ha) (lensIntRight M g r hg x) hle)
  rw [integral_indicator_const _ ha,smul_eq_mul]
  unfold A
  linarith only [mul_le_mul_of_nonneg_right (hl (M.T x)) (hn (M.T x)),
    mul_le_mul_of_nonneg_right (areaUpper hd (M.T x) hr) he.le]

lemma lensBound (hd : 2 ≤ d) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {ε : ℝ} (he : 0 < ε) :
    (1-ε) * (∫ x, g (M.T x) ∂sigma d) - ε ≤ (1+ε)^d * (∫ y, M.J y ^ d * g y ∂sigma d) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) ε he
  obtain ⟨r,⟨hr,hr'⟩,hl,hs⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < δ from
    Ioo_mem_nhdsGT hδ).and ((areaLower hd he).and (M.small he))).exists
  have hle := lensRight M g hd he hr hl (fun _ _ hu => h (hu.trans hr')) hg hn
  have hge := lensLeft M g hd he hr hs hn
  have hi := lens_int M g hg r
  have hj := (hg.comp M.contT).integrable_of_hasCompactSupport
    (μ:=sigma d) (HasCompactSupport.of_compactSpace _)
  have hk := ((M.cont.pow d).mul hg).integrable_of_hasCompactSupport
    (μ:=sigma d) (HasCompactSupport.of_compactSpace _)
  have h₁ := integral_mono (((hj.const_mul (1-ε)).sub (integrable_const ε)).const_mul (area d * r^d))
    hi.integral_prod_left hle
  have h₂ := integral_mono hi.integral_prod_right (hk.const_mul (area d * r^d * (1+ε)^d)) hge
  have hh := h₁.trans ((integral_integral_swap hi).le.trans h₂)
  simp only [Pi.sub_apply, integral_const_mul] at hh
  rw [integral_sub (hj.const_mul (1-ε)) (integrable_const ε), integral_const_mul, integral_const, probReal_univ, one_smul] at hh
  rw [mul_assoc (area d * r^d)] at hh
  exact le_of_mul_le_mul_left hh (mul_pos (area_pos hd) (pow_pos hr d))
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable (M : Mirror d) (g : S d → ℝ)

lemma mirrorLe (hd : 2 ≤ d) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x, g (M.T x) ∂sigma d) ≤ ∫ y, M.J y ^ d * g y ∂sigma d := by
  let A := ∫ x, g (M.T x) ∂sigma d
  let B := ∫ y, M.J y ^ d * g y ∂sigma d
  have ha : Continuous (fun e : ℝ => (1-e)*A-e) := by fun_prop
  have hb : Continuous (fun e : ℝ => (1+e)^d * B) := by fun_prop
  have h : ∀ᶠ e in 𝓝[>] (0:ℝ), (1-e)*A-e ≤ (1+e)^d * B :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun e he => lensBound M g hd hg hn he
  have hh := le_of_tendsto_of_tendsto (ha.continuousWithinAt (x:=0) (s:=Set.Ioi 0))
    (hb.continuousWithinAt (x:=0) (s:=Set.Ioi 0)) h
  simpa only [sub_zero,add_zero,one_pow,one_mul] using hh

lemma mirrorEq (hd : 2 ≤ d) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    (∫ x, g (M.T x) ∂sigma d) = ∫ y, M.J y ^ d * g y ∂sigma d := by
  apply le_antisymm (mirrorLe M g hd hg hn)
  let f := fun x => g (M.T x) / M.J x ^ d
  have hf : Continuous f := (hg.comp M.contT).div (M.cont.pow d) (fun x => pow_ne_zero d (M.pos x).ne')
  have hh := mirrorLe M f hd hf (fun x => div_nonneg (hn _) (pow_pos (M.pos x) d).le)
  have hl (x : S d) : f (M.T x) = M.J x ^ d * g x := by
    unfold f
    rw [M.inv, div_eq_iff (pow_ne_zero d (M.pos _).ne'), mul_comm (M.J x ^ d), mul_assoc,
      ← mul_pow, mul_comm (M.J x), M.recip, one_pow, mul_one]
  have hr (y : S d) : M.J y ^ d * f y = g (M.T y) :=
    mul_div_cancel₀ _ (pow_ne_zero d (M.pos y).ne')
  simp_rw [hl,hr] at hh
  exact hh
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


variable (M : Mirror d)
lemma Mirror.density (hd : 2 ≤ d) :
    (sigma d).map M.T = (sigma d).withDensity (fun x => ENNReal.ofReal (M.J x ^ d)) := by
  have hi := (M.cont.pow d).integrable_of_hasCompactSupport (μ := sigma d) (HasCompactSupport.of_compactSpace _)
  have : IsFiniteMeasure ((sigma d).withDensity (fun x => ENNReal.ofReal (M.J x ^ d))) :=
    isFiniteMeasure_withDensity ((lintegral_ofReal_ne_top_iff_integrable hi.1
      (Eventually.of_forall fun x => (pow_pos (M.pos x) d).le)).mpr hi)
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have hf : Continuous (fun x => (f x:ℝ)) := f.continuous.subtype_val
  rw [integral_map M.contT.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (M.J x ^ d))
      (M.cont.pow d).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_pos (M.pos _) d).le]
  exact mirrorEq M _ hd hf (fun x => (f x).property)

lemma Mirror.pull (hd : 2 ≤ d) (f : S d → ℝ) (hf : Measurable f) :
    (∫ x, f (M.T x) ∂sigma d) = ∫ y, M.J y ^ d * f y ∂sigma d := by
  rw [← integral_map M.contT.measurable.aemeasurable hf.aestronglyMeasurable, M.density hd,
    integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (M.J x ^ d))
      (M.cont.pow d).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (pow_pos (M.pos _) d).le]

lemma Mirror.push (hd : 2 ≤ d) (f : S d → ℝ) (hf : Measurable f) :
    (∫ x, M.J x ^ d * f (M.T x) ∂sigma d) = ∫ y, f y ∂sigma d := by
  rw [← M.pull hd (fun x => f (M.T x)) (hf.comp M.contT.measurable)]
  exact integral_congr_ae (Eventually.of_forall fun y => congrArg f (M.inv y))
end CapScale
end
