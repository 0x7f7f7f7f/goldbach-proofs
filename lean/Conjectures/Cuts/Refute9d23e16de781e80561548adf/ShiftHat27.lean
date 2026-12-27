import Conjectures.Cuts.Refute9d23e16de781e80561548adf.ShiftBothChord
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.InterpolationBounds
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedGevrey
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartComplex
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpDerivNorm

open Finset MeasureTheory ComplexConjugate
open scoped ContDiff

namespace P61.Base.ShiftHat
noncomputable section

structure Table where
  I : Type
  s : Finset I
  x : I → ℝ
  w : I → ℂ

def hat (f : ℝ → ℂ) (z : ℝ) : ℂ := ∫ y, f y * e (-z * y)

namespace Table

variable (P Q : Table)

def mass : ℂ := ∑ i ∈ P.s, P.w i
def variation : ℝ := ∑ i ∈ P.s, ‖P.w i‖
def symbol (z : ℝ) : ℂ := ∑ i ∈ P.s, P.w i * e (z * P.x i)
def radius (R : ℝ) : Prop := ∀ i ∈ P.s, |P.x i| ≤ R

theorem symbol_zero : P.symbol 0 = P.mass := by
  simp [symbol, mass, e]

def prod : Table where
  I := P.I × Q.I
  s := P.s ×ˢ Q.s
  x i := P.x i.1 + Q.x i.2
  w i := P.w i.1 * Q.w i.2

theorem prod_symbol (z : ℝ) : (P.prod Q).symbol z = P.symbol z * Q.symbol z := by
  simp only [symbol, prod, sum_product, sum_mul_sum, mul_add, e_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem prod_mass : (P.prod Q).mass = P.mass * Q.mass := by
  simpa only [symbol_zero] using P.prod_symbol Q 0

theorem prod_variation : (P.prod Q).variation = P.variation * Q.variation := by
  simp only [variation, prod, sum_product, sum_mul_sum, norm_mul]

theorem prod_radius {R S : ℝ} (hP : P.radius R) (hQ : Q.radius S) :
    (P.prod Q).radius (R+S) := by
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := mem_product.mp hi
  exact (abs_add_le _ _).trans (add_le_add (hP _ hi₁) (hQ _ hi₂))

theorem combine (S : Finset ℕ) (F : ℕ → Table) (r : ℕ → ℝ)
    (h : ∀ ℓ ∈ S, (F ℓ).radius (r ℓ)) :
    ∃ P : Table, P.radius (∑ ℓ ∈ S, r ℓ) ∧
      P.variation = (∏ ℓ ∈ S, (F ℓ).variation) ∧
      ∀ z, P.symbol z = ∏ ℓ ∈ S, (F ℓ).symbol z := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨⟨Unit, {()}, fun _ => 0, fun _ => 1⟩, ?_⟩
    simp [radius, variation, symbol, e]
  | @insert ℓ S hℓ ih =>
    obtain ⟨T, hr, hv, hz⟩ := ih (fun n hn => h n (mem_insert_of_mem hn))
    refine ⟨(F ℓ).prod T, ?_, ?_, ?_⟩
    · rw [sum_insert hℓ]
      exact (F ℓ).prod_radius T (h ℓ (mem_insert_self ..)) hr
    · rw [prod_variation, hv, prod_insert hℓ]
    · intro z
      rw [prod_symbol, hz, prod_insert hℓ]

def point (M : ℕ) (h : ℝ) (v : ℕ) : ℝ :=
  h / M * ((v : ℝ) - ((M : ℝ) - 1) / 2)

def grid (M : ℕ) (h η : ℝ) : Table where
  I := ℕ
  s := range M
  x := point M h
  w v := e (η * point M h v) / M

theorem grid_radius (M : ℕ) {h : ℝ} (hh : 0 ≤ h) (η : ℝ) :
    (grid M h η).radius (h/2) := by
  change ∀ v ∈ range M, |point M h v| ≤ h/2
  intro v hv
  have hv' : (v : ℝ) + 1 ≤ M := by exact_mod_cast (show v + 1 ≤ M from mem_range.mp hv)
  have hv₀ : 0 ≤ (v : ℝ) := by positivity
  have hM : 0 < (M : ℝ) := by linarith
  rw [point, abs_mul, abs_of_nonneg (div_nonneg hh hM.le)]
  calc
    _ ≤ h / M * ((M : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        (div_nonneg hh hM.le)
    _ = _ := by field_simp

theorem grid_variation {M : ℕ} (hM : 0 < M) (h η : ℝ) :
    (grid M h η).variation = 1 := by
  have hp : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [grid, variation, norm_div, norm_e, Complex.norm_natCast, sum_const, card_range,
    nsmul_eq_mul]
  field_simp

theorem grid_symbol (M : ℕ) (h η z : ℝ) :
    (grid M h η).symbol z = Interpolation.grid M ((z+η)*h) / M := by
  simp only [grid, symbol, Interpolation.grid, sum_div]
  refine sum_congr rfl fun v _ => ?_
  rw [div_mul_eq_mul_div, ← e_add]
  unfold point
  congr 2
  ring

def pair (h x : ℝ) : Table where
  I := Bool
  s := univ
  x b := if b then h/2 else -(h/2)
  w := shiftPair x

theorem pair_radius {h : ℝ} (hh : 0 ≤ h) (x : ℝ) : (pair h x).radius (h/2) := by
  change ∀ b : Bool, b ∈ univ → |if b then h/2 else -(h/2)| ≤ h/2
  intro b _
  cases b <;> simp [abs_of_nonneg (div_nonneg hh (by norm_num : (0:ℝ) ≤ 2))]

theorem pair_variation (h x : ℝ) : (pair h x).variation = 2 := by
  change (∑ b : Bool, ‖shiftPair x b‖) = 2
  rw [Fintype.sum_bool]
  norm_num [shiftPair, norm_e]

theorem pair_symbol (h x z : ℝ) :
    (pair h x).symbol z = e (z * -(h/2)) * (1 - e (z*h+x)) :=
  shiftPair_response _ _ _

theorem pair_mass (h x : ℝ) : (pair h x).mass = 1 - e x := by
  rw [← symbol_zero, pair_symbol, zero_mul, zero_mul, zero_add, show e 0 = 1 by simp [e], one_mul]

def coeff (i : P.I) : ℂ := P.w i / P.mass

theorem normalized (hm : P.mass ≠ 0) : (∑ i ∈ P.s, P.coeff i) = 1 := by
  unfold coeff
  rw [← sum_div]
  exact div_self hm

theorem cost_eq : (∑ i ∈ P.s, ‖P.coeff i‖) = P.variation / ‖P.mass‖ := by
  simp only [coeff, norm_div, variation, sum_div]

theorem cost_le {C : ℝ} (hm : P.mass ≠ 0) (h : P.variation ≤ C * ‖P.mass‖) :
    (∑ i ∈ P.s, ‖P.coeff i‖) ≤ C := by
  rw [P.cost_eq]
  exact (div_le_iff₀ (norm_pos_iff.mpr hm)).mpr h

def G (φ : ℝ → ℝ) (y : ℝ) : ℂ := ∑ i ∈ P.s, P.coeff i * (φ (y + P.x i) : ℂ)

def J (φ : ℝ → ℝ) (ξ y : ℝ) : ℂ := e (ξ * y) * P.G φ y

variable {φ : ℝ → ℝ} {H a R S C : ℝ}

theorem radius_G (hp : P.radius S) (hr : Seed.Radius φ R) (y : ℝ) (hy : P.G φ y ≠ 0) :
    |y| ≤ R + S := by
  by_contra h
  apply hy
  refine sum_eq_zero fun i hi => ?_
  have hz : φ (y + P.x i) = 0 := by
    by_contra hn
    exact h (calc
      |y| = |y + P.x i - P.x i| := by rw [add_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (hr _ hn) (hp _ hi)))
  rw [hz, Complex.ofReal_zero, mul_zero]

theorem radius_J (hp : P.radius S) (hr : Seed.Radius φ R) (ξ y : ℝ)
    (hy : P.J φ ξ y ≠ 0) : |y| ≤ R + S :=
  P.radius_G hp hr y (right_ne_zero_of_mul hy)

private theorem sumBounds (hH : 0 < H) : SumBounds (gevrey H) where
  zero := by simpa using gevrey.const hH 0
  add := fun hf hg => hf.add hg
  scale := fun hf z => hf.mul (gevrey.const hH z)
  mono := fun hf h => hf.mono h

theorem gevrey_G (hf : gevrey H (fun y => (φ y : ℂ)) a)
    (hm : P.mass ≠ 0) (hv : P.variation ≤ C * ‖P.mass‖) :
    gevrey H (P.G φ) (C * a) := by
  refine gevrey.mono ((sumBounds hf.pos).sum P.s
    (fun i y => P.coeff i * (φ (y + P.x i) : ℂ)) (fun i => ‖P.coeff i‖ * a) ?_) ?_
  · intro i _
    have h := hf.affine 1 (P.x i) hf.pos (by simp)
    simpa only [one_mul] using (gevrey.const hf.pos (P.coeff i)).mul h
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (P.cost_le hm hv) hf.nonneg

theorem smooth_J (hf : gevrey H (fun y => (φ y : ℂ)) a)
    (hm : P.mass ≠ 0) (hv : P.variation ≤ C * ‖P.mass‖) (ξ : ℝ) :
    ContDiff ℝ ∞ (P.J φ ξ) := by
  refine ContDiff.mul ?_ (P.gevrey_G hf hm hv).smooth
  unfold e
  exact (ContDiff.mul (Seed.ofReal_smooth_iff.mpr (by fun_prop)) contDiff_const).cexp

def bar : Table := { P with w := fun i => conj (P.w i) }

theorem bar_mass : P.bar.mass = conj P.mass := by
  simp only [mass, bar, map_sum]

theorem bar_variation : P.bar.variation = P.variation := by
  simp [variation, bar]

theorem bar_bar : P.bar.bar = P := by
  simp [bar]

private theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  rw [e, e, ← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem bar_symbol (z : ℝ) : P.bar.symbol (-z) = conj (P.symbol z) := by
  simp only [symbol, bar, neg_mul, e_neg, map_sum, map_mul]

theorem conj_J (φ : ℝ → ℝ) (ξ y : ℝ) : P.bar.J φ (-ξ) y = conj (P.J φ ξ y) := by
  simp only [J, G, coeff, mass, neg_mul, e_neg, map_sum, map_mul, map_div₀,
    Complex.conj_ofReal, bar]

theorem hat_J (hc : Continuous φ) (hr : Seed.Radius φ R) (ξ z : ℝ) :
    hat (P.J φ ξ) z =
      hat (fun y => (φ y : ℂ)) (z-ξ) * P.symbol (z-ξ) / P.mass := by
  let F := fun y : ℝ => (φ y : ℂ) * e (-(z-ξ) * y)
  have hF : Integrable F := by
    have hcont : Continuous F := by unfold F e; fun_prop
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (isCompact_Icc (a := -R) (b := R)) ?_)
    intro y hy
    exact abs_le.mp (hr _ (fun he => hy (by simp [F, he])))
  let c := fun i => P.coeff i * e ((z-ξ) * P.x i)
  have hi (i : P.I) (_ : i ∈ P.s) :
      Integrable (fun y => c i * F (y + P.x i)) :=
    (hF.comp_add_right (P.x i)).const_mul _
  have he (y : ℝ) :
      P.J φ ξ y * e (-z * y) = ∑ i ∈ P.s, c i * F (y + P.x i) := by
    rw [J, G, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    calc
      _ = P.coeff i * (φ (y + P.x i) : ℂ) * (e (ξ*y) * e (-z*y)) := by ring
      _ = P.coeff i * (φ (y + P.x i) : ℂ) *
          (e ((z-ξ) * P.x i) * e (-(z-ξ) * (y + P.x i))) := by
        rw [← e_add, ← e_add]
        congr 2
        ring
      _ = _ := by unfold c F; ring
  unfold hat
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul, integral_add_right_eq_self]
  rw [symbol, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold c coeff F
  ring

theorem interpolate (hr : Seed.Radius φ (1/10)) (hc : Continuous φ)
    (hφ : (∫ y, φ y) = 1) (hp : P.radius (4/11)) (hm : P.mass ≠ 0)
    {ι : Type} [DecidableEq ι] (ζ : ι → ℝ) (i t : ι)
    (hz : t ≠ i → P.symbol (ζ t - ζ i) = 0) :
    (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2), P.J φ (ζ i) y * e (-(ζ t) * y)) =
      if t = i then 1 else 0 := by
  have hs (y : ℝ) (hy : y ∉ Set.Icc (-(1/2 : ℝ)) (1/2)) :
      P.J φ (ζ i) y * e (-(ζ t) * y) = 0 := by
    by_contra hn
    exact hy (abs_le.mp ((P.radius_J hp hr _ _ (left_ne_zero_of_mul hn)).trans (by norm_num)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  change hat (P.J φ (ζ i)) (ζ t) = _
  rw [P.hat_J hc hr]
  by_cases h : t = i
  · rw [ite_eq_left h, h, sub_self, P.symbol_zero]
    have h0 : hat (fun y => (φ y : ℂ)) 0 = 1 := by
      simp [hat, e, integral_complex_ofReal, hφ]
    rw [h0, one_mul, div_self hm]
  · rw [ite_eq_right h, hz h, mul_zero, zero_div]

theorem bump_gevrey {ε : ℝ} (hε : 0 < ε) :
    gevrey 24 (fun y => (Seed.bump ε y : ℂ)) (4 / ∫ t, Seed.raw ε t) := by
  refine ⟨by norm_num, Seed.ofReal_smooth_iff.mpr (Seed.bump_smooth _), fun y n => ?_⟩
  unfold gevreyTerm gevreyWeight
  rw [Seed.ofReal_sum (Seed.bump_smooth ε)]
  exact Seed.bump_sum_le hε y n

theorem bump_interpolate (hp : P.radius (4/11)) (hm : P.mass ≠ 0)
    {ι : Type} [DecidableEq ι] (ζ : ι → ℝ) (i t : ι)
    (hz : t ≠ i → P.symbol (ζ t - ζ i) = 0) :
    (∫ y in Set.Icc (-(1/2 : ℝ)) (1/2),
      P.J (Seed.bump (1/10)) (ζ i) y * e (-(ζ t) * y)) = if t = i then 1 else 0 := by
  have b := Seed.bump_bell (by norm_num : (0:ℝ) < 1/10)
  exact P.interpolate b.radius b.cont b.mass hp hm ζ i t hz

end Table
end
end P61.Base.ShiftHat
