import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RationalTrace
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Torsion

section
namespace HqqTwin
noncomputable section
open UpperHalfPlane PeriodPair

/-- Periods in the order (z,1). The second lattice coordinate is the
integer to split when the first period is doubled. -/
def torus (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro a b hab
    have h : a = 0 := by
      have hi := congrArg Complex.im hab
      simpa [z.im_pos.ne'] using hi
    simpa [h] using hab

namespace HalfPeriod

private def term (z : ℍ) (u v : ℂ) (i : ℤ × ℤ) : ℂ :=
  1 / (u - (i.1 * (z : ℂ) + i.2))^2 - 1 / (v - (i.1 * (z : ℂ) + i.2))^2

/-- Subtract the two convergent series before discarding the common term. -/
private lemma difference (z : ℍ) (u v : ℂ) :
    HasSum (term z u v) (℘[torus z] u - ℘[torus z] v) := by
  have hs := ((torus z).hasSum_weierstrassP u).sub ((torus z).hasSum_weierstrassP v)
  refine (((torus z).latticeEquivProd.symm.toEquiv.hasSum_iff.mpr hs).congr_fun ?_)
  intro i
  have hi : ((torus z).latticeEquivProd.symm i : ℂ) = i.1 * (z : ℂ) + i.2 := by
    rw [(torus z).latticeEquiv_symm_apply]
    simp [torus]
  simp only [term, Function.comp_apply, LinearEquiv.coe_toEquiv, hi, sub_sub_sub_cancel_right]

/-- Use 2n-1 for the odd coset to get the translate by +1/2. -/
private def parity : ((ℤ × ℤ) ⊕ (ℤ × ℤ)) ≃ (ℤ × ℤ) where
  toFun
    | .inl (m,n) => (m, 2*n)
    | .inr (m,n) => (m, 2*n-1)
  invFun i :=
    if i.2 % 2 = 0 then .inl (i.1, i.2 / 2)
    else .inr (i.1, (i.2+1) / 2)
  left_inv := by
    rintro (⟨m,n⟩ | ⟨m,n⟩)
    · simp only [ite_eq_left (show (2*n) % 2 = 0 by omega), show 2*n / 2 = n by omega]
    · simp only [ite_eq_right (show (2*n-1) % 2 ≠ 0 by omega),
        show (2*n-1+1) / 2 = n by omega]
  right_inv := by
    rintro ⟨m,n⟩
    by_cases hn : n % 2 = 0
    · simp only [ite_eq_left hn, show 2*(n / 2) = n by omega]
    · simp only [ite_eq_right hn, show 2*((n+1) / 2)-1 = n by omega]

/-- The only denominator cancelled in this identity is the constant 4. -/
private lemma scale (x : ℂ) : 4 * (1 / (2*x)^2) = 1 / x^2 := by
  rw [mul_pow, one_div, mul_inv_rev, one_div]
  rw [mul_left_comm, show (2 : ℂ)^2 = 4 by norm_num, mul_inv_cancel₀ (by norm_num), mul_one]

private lemma translate (z w : ℍ) (hw : (w : ℂ) = 2*(z : ℂ)) (u v : ℂ)
    (m n k : ℤ) :
    4 * term w (2*u) (2*v) (m, 2*n-k) =
      term z (u+(k : ℂ)/2) (v+(k : ℂ)/2) (m,n) := by
  have he (x : ℂ) :
      2*x - (m * (w : ℂ) + ((2*n-k : ℤ) : ℂ)) =
        2*(x+(k : ℂ)/2 - (m * (z : ℂ) + n)) := by
    rw [hw]
    push_cast
    ring
  unfold term
  rw [mul_sub, he, he, scale, scale]

end HalfPeriod

open HalfPeriod

/-- Index-two distribution for differences of Weierstrass values, including
Mathlib's totalized values at lattice points. -/
theorem half_diff (z w : ℍ) (hw : (w : ℂ) = 2*(z : ℂ)) (u v : ℂ) :
    4 * (℘[torus w] (2*u) - ℘[torus w] (2*v)) =
      (℘[torus z] u - ℘[torus z] v) +
      (℘[torus z] (u+1/2) - ℘[torus z] (v+1/2)) := by
  have ht := parity.hasSum_iff.mpr ((difference w (2*u) (2*v)).mul_left 4)
  apply ht.unique
  apply HasSum.sum
  · refine (difference z u v).congr_fun ?_
    rintro ⟨m,n⟩
    change 4 * term w (2*u) (2*v) (m, 2*n) = term z u v (m,n)
    simpa only [sub_zero, Int.cast_zero, zero_div, add_zero] using translate z w hw u v m n 0
  · refine (difference z (u+1/2) (v+1/2)).congr_fun ?_
    rintro ⟨m,n⟩
    change 4 * term w (2*u) (2*v) (m, 2*n-1) = term z (u+1/2) (v+1/2) (m,n)
    simpa only [Int.cast_one] using translate z w hw u v m n 1

end
end HqqTwin
end

section
namespace HqqTwin
noncomputable section
open UpperHalfPlane PeriodPair WeierstrassCurve Affine

/-- The incoming, outgoing and remaining half-period abscissae, in this order. -/
def cross (z : ℍ) : ℂ :=
  let a := ℘[torus z] ((z : ℂ)/2)
  let b := ℘[torus z] (1/2)
  let c := ℘[torus z] (((z : ℂ)+1)/2)
  (c-b)/(a-b)

namespace HalfPeriod

/-- The sign convention for the lattice vector is (m,n) ↦ m - nz.
Keep this definition independent of the Fricke module. -/
def value (N : ℕ) (v : Fin 2 → ZMod N) (z : ℍ) : ℂ :=
  ℘[torus z] (((((v 0).val : ℤ) : ℂ) - (((v 1).val : ℤ) : ℂ) * (z : ℂ)) / N) /
    (2 * (Real.pi : ℂ))^2

def short (z : ℍ) : Affine ℂ :=
  ⟨0, 0, 0, -ModularForm.E₄ z / 48, -ModularForm.E₆ z / 864⟩

abbrev Vec := Fin 2 → ZMod 4

/-- Exactly the injectivity and abscissa parts of a level-four torsion basis. -/
def BasisAt (z : ℍ) : Prop :=
  ∃ e : Vec →+ (short z).Point, Function.Injective e ∧
    ∀ i ≠ 0, ∃ y h, e i = Point.some (value 4 i z) y h

/-- Root data in a common scale. No assumption on E₆ is needed for the link. -/
structure Roots (a b c r s : ℂ) : Prop where
  ab : a ≠ b
  ac : a ≠ c
  cb : c ≠ b
  sum : a + b + c = 0
  rs : r ≠ s
  r_sq : (r-b)^2 = (a-b)*(c-b)
  s_sq : (s-b)^2 = (a-b)*(c-b)

section LevelFour
variable {z : ℍ} {e : Vec →+ (short z).Point}
  (hi : Function.Injective e)
  (he : ∀ i ≠ 0, ∃ y h, e i = Point.some (value 4 i z) y h)

include hi he in
private lemma x_ne {i j : Vec} (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hij : i ≠ j) (hij' : i ≠ -j) : value 4 i z ≠ value 4 j z := by
  obtain ⟨y, h, hP⟩ := he i hi0
  obtain ⟨y', h', hQ⟩ := he j hj0
  intro hx
  have hpm : e i = e j ∨ e i = -e j := by
    rw [hP, hQ, ← Point.X_eq_iff]
    exact hx
  rw [← map_neg] at hpm
  exact hpm.elim (fun h => hij (hi h)) (fun h => hij' (hi h))

include he in
private lemma is_root {i : Vec} (hi0 : i ≠ 0) (hneg : -i = i) :
    value 4 i z ^ 3 + (short z).a₄ * value 4 i z + (short z).a₆ = 0 := by
  obtain ⟨y, h, hP⟩ := he i hi0
  have hy : -e i = e i := by rw [← map_neg, hneg]
  rw [hP, Point.neg_some, Point.some.injEq] at hy
  have hyy : -y = y := by simpa [short, negY] using hy.2
  have hy0 : y = 0 := by linear_combination -hyy / 2
  have hcurve := (equation_iff _ _).mp h.1
  rw [hy0] at hcurve
  simpa [short] using hcurve.symm

/-- Translating either half of a 2-torsion point by that 2-torsion point
negates the point. Compare the x-coordinate of that secant with the cubic. -/
private lemma secant_sq {r b y : ℂ}
    (hr : (short z).Nonsingular r y) (hb : (short z).Nonsingular b 0)
    (hne : r ≠ b)
    (hadd : Point.some r y hr + Point.some b 0 hb = -Point.some r y hr) :
    (r-b)^2 = 3*b^2 + (short z).a₄ := by
  rw [Point.add_of_X_ne hne, Point.neg_some, Point.some.injEq] at hadd
  have hx := hadd.1
  rw [addX_of_X_ne hne, div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))] at hx
  have hr' : y^2 = r^3 + (short z).a₄*r + (short z).a₆ := by
    simpa [short] using (equation_iff _ _).mp hr.1
  have hb' : b^3 + (short z).a₄*b + (short z).a₆ = 0 := by
    simpa [short] using ((equation_iff _ _).mp hb.1).symm
  simp only [show (short z).a₁ = 0 from rfl, show (short z).a₂ = 0 from rfl] at hx
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination -hx + hr' + hb'

include hi he in
private lemma quarter_sq {i j : Vec} (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (hneg : -j = j) (hadd : i + j = -i) (hij : i ≠ j) :
    (value 4 i z - value 4 j z)^2 = 3 * value 4 j z ^ 2 + (short z).a₄ := by
  have hne := x_ne hi he hi0 hj0 hij (by rwa [hneg])
  obtain ⟨y, h, hP⟩ := he i hi0
  obtain ⟨v, hv, hQ⟩ := he j hj0
  have hn : -e j = e j := by rw [← map_neg, hneg]
  rw [hQ, Point.neg_some, Point.some.injEq] at hn
  have hv' : -v = v := by simpa [short, negY] using hn.2
  have hv0 : v = 0 := by linear_combination -hv' / 2
  subst v
  have heq : e i + e j = -e i := by rw [← map_add, hadd, map_neg]
  rw [hP, hQ] at heq
  exact secant_sq h hv hne heq

end LevelFour

private lemma cubic_roots {a b c d f : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hcb : c ≠ b)
    (ha : a^3+d*a+f = 0) (hb : b^3+d*b+f = 0) (hc : c^3+d*c+f = 0) :
    a+b+c = 0 ∧ 3*b^2+d = (a-b)*(c-b) := by
  have eq (x : ℂ) (hx : x ≠ b) (h : x^3+d*x+f = 0) : x^2+x*b+b^2+d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination h - hb
  have h₁ := eq a hab ha
  have h₂ := eq c hcb hc
  have hs : a+b+c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hac)
    linear_combination h₁ - h₂
  refine ⟨hs, ?_⟩
  linear_combination h₁ - (a-b)*hs

private lemma level_roots {z : ℍ} (h : BasisAt z) :
    Roots (value 4 ![0,2] z) (value 4 ![2,0] z) (value 4 ![2,2] z)
      (value 4 ![1,0] z) (value 4 ![1,2] z) ∧
    (ModularForm.E₆ z ≠ 0 →
      value 4 ![0,2] z ≠ 0 ∧ value 4 ![2,0] z ≠ 0) := by
  obtain ⟨e, hi, he⟩ := h
  have ha := is_root he (i := ![0,2]) (by decide) (by decide)
  have hb := is_root he (i := ![2,0]) (by decide) (by decide)
  have hc := is_root he (i := ![2,2]) (by decide) (by decide)
  have hab := x_ne hi he (i := ![0,2]) (j := ![2,0])
    (by decide) (by decide) (by decide) (by decide)
  have hac := x_ne hi he (i := ![0,2]) (j := ![2,2])
    (by decide) (by decide) (by decide) (by decide)
  have hcb := x_ne hi he (i := ![2,2]) (j := ![2,0])
    (by decide) (by decide) (by decide) (by decide)
  have hrs := x_ne hi he (i := ![1,0]) (j := ![1,2])
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hs, hd⟩ := cubic_roots hab hac hcb ha hb hc
  refine ⟨⟨hab, hac, hcb, hs, hrs, ?_, ?_⟩, ?_⟩
  · exact (quarter_sq hi he (i := ![1,0]) (j := ![2,0])
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd
  · exact (quarter_sq hi he (i := ![1,2]) (j := ![2,0])
      (by decide) (by decide) (by decide) (by decide) (by decide)).trans hd
  · intro h₆
    have nz {x : ℂ} (hx : x^3+(short z).a₄*x+(short z).a₆ = 0) : x ≠ 0 := by
      rintro rfl
      simp [short, h₆] at hx
    exact ⟨nz ha, nz hb⟩

/-- Five unscaled abscissae on the lattice, before dividing by (2π)². -/
def a (z : ℍ) := ℘[torus z] ((z : ℂ)/2)
def b (z : ℍ) := ℘[torus z] (1/2)
def c (z : ℍ) := ℘[torus z] (((z : ℂ)+1)/2)
def r (z : ℍ) := ℘[torus z] (1/4)
def s (z : ℍ) := ℘[torus z] ((2*(z : ℂ)+1)/4)

private lemma shift (z : ℍ) (x : ℂ) :
    ℘[torus z] (x-(z : ℂ)) = ℘[torus z] x :=
  (torus z).weierstrassP_sub_coe x ⟨z, (torus z).ω₁_mem_lattice⟩

private abbrev k : ℂ := (2 * (Real.pi : ℂ))^2

private lemma k_ne : k ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact pow_ne_zero 2 (mul_ne_zero (by norm_num) hp)

private lemma values_four (z : ℍ) :
    value 4 ![0,2] z = a z / k ∧ value 4 ![2,0] z = b z / k ∧
    value 4 ![2,2] z = c z / k ∧ value 4 ![1,0] z = r z / k ∧
    value 4 ![1,2] z = s z / k := by
  have h₁ : (1 : ZMod 4).val = 1 := by decide
  have h₂ : (2 : ZMod 4).val = 2 := by decide
  have ha : (-(2*(z : ℂ)))/4 = (z : ℂ)/2 - z := by ring
  have hb : (2 : ℂ)/4 = 1/2 := by norm_num
  have hc : (2-2*(z : ℂ))/4 = ((z : ℂ)+1)/2 - z := by ring
  have hs : (1-2*(z : ℂ))/4 = (2*(z : ℂ)+1)/4 - z := by ring
  simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂, ZMod.val_zero]
  simp [a, b, c, r, s, k, ha, hb, hc, hs, shift]

private lemma unscale {a b c r s : ℂ} (h : Roots (a/k) (b/k) (c/k) (r/k) (s/k)) :
    Roots a b c r s := by
  have sq (x : ℂ) (hx : (x/k-b/k)^2 = (a/k-b/k)*(c/k-b/k)) :
      (x-b)^2 = (a-b)*(c-b) := by
    rw [← sub_div, ← sub_div, ← sub_div, div_pow, div_mul_div_comm, ← pow_two k] at hx
    exact (div_left_inj₀ (pow_ne_zero 2 k_ne)).mp hx
  have hs := h.sum
  rw [← add_div, ← add_div] at hs
  refine ⟨fun e => h.ab (by rw [e]), fun e => h.ac (by rw [e]),
    fun e => h.cb (by rw [e]), ?_, fun e => h.rs (by rw [e]), sq _ h.r_sq, sq _ h.s_sq⟩
  exact (div_eq_zero_iff.mp hs).resolve_right k_ne

lemma roots {z : ℍ} (h : BasisAt z) : Roots (a z) (b z) (c z) (r z) (s z) ∧
    (ModularForm.E₆ z ≠ 0 → a z ≠ 0 ∧ b z ≠ 0) := by
  have hd := level_roots h
  obtain ⟨ha,hb,hc,hr,hs⟩ := values_four z
  rw [ha,hb,hc,hr,hs] at hd
  refine ⟨unscale hd.1, fun h₆ => ?_⟩
  obtain ⟨ha0,hb0⟩ := hd.2 h₆
  exact ⟨fun e => ha0 (by rw [e, zero_div]), fun e => hb0 (by rw [e, zero_div])⟩

lemma ratio (z : ℍ) : cross z =
    (value 2 ![1,1] z - value 2 ![1,0] z) / (value 2 ![0,1] z - value 2 ![1,0] z) := by
  have h₁ : (1 : ZMod 2).val = 1 := by decide
  have ha : value 2 ![0,1] z = a z / k := by
    have h : -(z : ℂ)/2 = (z : ℂ)/2 - z := by ring
    simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, ZMod.val_zero]
    simp [a, k, h, shift]
  have hb : value 2 ![1,0] z = b z / k := by
    simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, ZMod.val_zero]
    norm_num [b, k]
  have hc : value 2 ![1,1] z = c z / k := by
    have h : (1-(z : ℂ))/2 = ((z : ℂ)+1)/2 - z := by ring
    simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁]
    simp [c, k, h, shift]
  rw [ha,hb,hc, ← sub_div, ← sub_div, div_div_div_cancel_right₀ k_ne]
  rfl

end HalfPeriod
end
end HqqTwin
end

section
namespace HqqTwin
noncomputable section
open UpperHalfPlane PeriodPair WeierstrassCurve Affine

namespace HalfPeriod

/-- Specialize the level-four abscissa formula at the identity change of
variables, before introducing the modular-form library. -/
lemma basisAt_of_abscissa (z : ℍ) (e : Vec →+ (short z).Point)
    (hi : Function.Injective e)
    (hx : ∀ i ≠ 0, ∃ y h, e i = Point.some
      (value 4 i z / (1 : VariableChange ℂ).u.val ^ 2 - (short z).b₂ / 12) y h) :
    BasisAt z := by
  have h₂ : (short z).b₂ = 0 := by simp [short, WeierstrassCurve.b₂]
  simp only [VariableChange.one_def, Units.val_one, one_pow, div_one, h₂,
    zero_div, sub_zero] at hx
  exact ⟨e, hi, hx⟩

private lemma mirror (z : ℍ) (t : ℂ) (ht : t ∈ (torus z).lattice) (u : ℂ) :
    ℘[torus z] (t-u) = ℘[torus z] u := by
  rw [sub_eq_neg_add]
  exact ((torus z).weierstrassP_add_coe (-u) ⟨t, ht⟩).trans
    ((torus z).weierstrassP_neg u)

/-- The two translates of each quarter argument are negatives modulo the lattice. -/
lemma dist {z w : ℍ} (hw : (w : ℂ) = 2*(z : ℂ)) :
    4*(b w - a w) = 2*r z - a z - c z ∧
    4*(c w - a w) = 2*s z - a z - c z := by
  have h1 : (1 : ℂ) ∈ (torus z).lattice := (torus z).ω₂_mem_lattice
  have hz : (z : ℂ) ∈ (torus z).lattice := (torus z).ω₁_mem_lattice
  have hs : (z : ℂ)/2 + 1/2 = ((z : ℂ)+1)/2 := by ring
  have ha : 2*((z : ℂ)/2) = (w : ℂ)/2 := by rw [hw, mul_div_assoc]
  constructor
  · have e := half_diff z w hw (1/4) ((z : ℂ)/2)
    rw [ha, hs, show (2 : ℂ)*(1/4) = 1/2 by norm_num,
      show (1 : ℂ)/4 + 1/2 = 1-1/4 by norm_num, mirror z 1 h1] at e
    unfold a b c r
    linear_combination e
  · let u : ℂ := (2*(z : ℂ)+1)/4
    have h₂ : 2*u = ((w : ℂ)+1)/2 := by unfold u; rw [hw]; ring
    have h₃ : u + 1/2 = ((z : ℂ)+1)-u := by unfold u; ring
    have e := half_diff z w hw u ((z : ℂ)/2)
    rw [ha, hs, h₂, h₃, mirror z _ (add_mem hz h1)] at e
    unfold a c s
    unfold u at e
    linear_combination e

lemma good_ratio {a b c r s : ℂ} (h : Roots a b c r s) (ha : a ≠ 0) (hb : b ≠ 0) :
    Good ((c-b)/(a-b)) := by
  have hd := sub_ne_zero.mpr h.ab
  refine ⟨div_ne_zero (sub_ne_zero.mpr h.cb) hd, ?_, ?_, ?_⟩
  · intro e
    apply h.ac
    have he := (div_eq_iff hd).mp e
    linear_combination -he
  · intro e
    apply hb
    have he := (div_eq_iff hd).mp e
    linear_combination (h.sum - he) / 3
  · intro e
    apply ha
    have he := (div_eq_iff hd).mp e
    linear_combination (h.sum - he) / 3

/-- Eliminating the two square roots before division keeps the proof valid
also at the exceptional cross ratios -1 and 2. -/
lemma link_ratio {a b c r s A B C : ℂ} (h : Roots a b c r s) (hne : A ≠ B)
    (hb : 4*(B-A) = 2*r-a-c) (hc : 4*(C-A) = 2*s-a-c) :
    Link ((c-b)/(a-b)) ((C-B)/(A-B)) := by
  have hrs : r+s = 2*b := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.rs)
    linear_combination h.r_sq - h.s_sq
  have hdiff : 2*(C-B) = s-r := by linear_combination (hc-hb)/2
  have hsum : 2*((B-A)+(C-A)) = 2*b-a-c := by
    linear_combination (hb+hc)/2 + hrs
  have hd : (C-B)^2 = (a-b)*(c-b) := by
    have e : C-B = -(r-b) := by linear_combination (hdiff+hrs)/2
    rw [e, neg_sq, h.r_sq]
  have hp : 16*(A-B)*(A-C) = (a-c)^2 := by
    linear_combination (2*((B-A)+(C-A)) + (2*b-a-c)) * hsum - 4 * hd
  have hab := sub_ne_zero.mpr h.ab
  have hAB := sub_ne_zero.mpr hne
  unfold Link
  rw [show 1 - (c-b)/(a-b) = (a-c)/(a-b) by field_simp; ring,
    show 1 - (C-B)/(A-B) = (A-C)/(A-B) by field_simp; ring]
  field_simp
  linear_combination (a-c)^2 * hd - (a-b)*(c-b) * hp

end HalfPeriod

open HalfPeriod

theorem cross_good_of_basis {z : ℍ} (h : BasisAt z) (h₆ : ModularForm.E₆ z ≠ 0) :
    Good (cross z) := by
  obtain ⟨hr, hn⟩ := roots h
  exact good_ratio hr (hn h₆).1 (hn h₆).2

theorem cross_link_of_basis {z w : ℍ} (hz : BasisAt z) (hw' : BasisAt w)
    (hw : (w : ℂ) = 2*(z : ℂ)) : Link (cross z) (cross w) := by
  obtain ⟨hb,hc⟩ := HalfPeriod.dist hw
  exact link_ratio (roots hz).1 (roots hw').1.ab hb hc

end
end HqqTwin
end

section
namespace HqqTwin
noncomputable section
open UpperHalfPlane WeierstrassCurve

/-- The level-four injection at the identity change of variables. -/
theorem basisAt_four (z : ℍ) : HalfPeriod.BasisAt z := by
  obtain ⟨e, he, hx⟩ := Modular.HqqCM.exists_isTorsionBasis
    (one_smul _ (Modular.HqqCM.weierstrassCurve z)) 4
  exact HalfPeriod.basisAt_of_abscissa z e he.1 hx

theorem cross_link {z w : ℍ} (hw : (w : ℂ) = 2*(z : ℂ)) :
    Link (cross z) (cross w) :=
  cross_link_of_basis (basisAt_four z) (basisAt_four w) hw

theorem cross_good (z : ℍ) (h₆ : ModularForm.E₆ z ≠ 0) : Good (cross z) :=
  cross_good_of_basis (basisAt_four z) h₆

theorem cross_as_ratio (z : ℍ) : cross z =
    (Modular.HqqCM.torsionValue 2 ![1,1] z - Modular.HqqCM.torsionValue 2 ![1,0] z) /
    (Modular.HqqCM.torsionValue 2 ![0,1] z - Modular.HqqCM.torsionValue 2 ![1,0] z) :=
  HalfPeriod.ratio z

end
end HqqTwin
end
