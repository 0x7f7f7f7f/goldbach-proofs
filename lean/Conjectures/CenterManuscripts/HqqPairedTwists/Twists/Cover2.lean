import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover1
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Expansions

-- Twists.Curve.Legendre
section

/-! The Legendre coordinate, the two Eisenstein series and the rational
function j, in the half-period normalization of HqqTwin. -/
namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM HqqTwin.HalfPeriod Modular ModularForm
open WeierstrassCurve Affine
noncomputable section

private theorem cubic_root (z : ℍ) (i : Vec) (hi : i ≠ 0) (he : -i = i) :
    value 4 i z ^ 3 - E₄ z / 48 * value 4 i z - E₆ z / 864 = 0 := by
  obtain ⟨e,_,hp⟩ := basisAt_four z
  obtain ⟨y,h,hy⟩ := hp i hi
  have hneg : -e i = e i := by rw [← map_neg,he]
  rw [hy,Point.neg_some,Point.some.injEq] at hneg
  have hyy : -y = y := by simpa [short,negY] using hneg.2
  have hy0 : y = 0 := by linear_combination -hyy/2
  have hcurve := (equation_iff _ _).mp h.1
  rw [hy0] at hcurve
  simp [short] at hcurve
  linear_combination -hcurve

private abbrev k : ℂ := (2 * (Real.pi : ℂ))^2
private theorem k_ne : k ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hp)

def diff (z : ℍ) := (a z - b z)/k

theorem diff_ne (z : ℍ) : diff z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (root_data z).ab) k_ne

private theorem legendre_aux {A B t D e f : ℂ} (hd : D ≠ 0)
    (ha : A^3 - e/48*A - f/864 = 0) (hb : B^3 - e/48*B - f/864 = 0)
    (h₁ : A = (2-t)*D/3) (h₂ : B = -(1+t)*D/3) :
    e = 16*(1-t+t^2)*D^2 ∧ f = -32*(2-t)*(1+t)*(2*t-1)*D^3 := by
  rw [h₁] at ha
  rw [h₂] at hb
  have h : e = 16*(1-t+t^2)*D^2 := by
    apply mul_left_cancel₀ hd
    linear_combination 48*(hb-ha)
  rw [h] at hb
  exact ⟨h, by linear_combination -864*hb⟩

theorem eisenstein (z : ℍ) :
    E₄ z = 16*(1-cross z+cross z^2)*diff z^2 ∧
    E₆ z = -32*(2-cross z)*(1+cross z)*(2*cross z-1)*diff z^3 := by
  have ha := cubic_root z ![0,2] (by decide) (by decide)
  have hb := cubic_root z ![2,0] (by decide) (by decide)
  have h₁ : (2 : ZMod 4).val = 2 := by decide
  have he : value 4 ![0,2] z = a z / k := by
    have h : -(2*(z : ℂ))/4 = (z : ℂ)/2 - z := by ring
    have e (x : ℂ) : (torus z).weierstrassP (x-(z : ℂ)) = (torus z).weierstrassP x :=
      (torus z).weierstrassP_sub_coe x ⟨z, (torus z).ω₁_mem_lattice⟩
    simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, ZMod.val_zero]
    simp [h,e,a,k]
  have he' : value 4 ![2,0] z = b z / k := by
    simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, ZMod.val_zero]
    norm_num [b,k]
  rw [he] at ha
  rw [he'] at hb
  have hd := sub_ne_zero.mpr (root_data z).ab
  have hs := (root_data z).sum
  have hh : cross z * (a z - b z) = c z - b z := div_mul_cancel₀ _ hd
  have hk := k_ne
  apply legendre_aux (diff_ne z) ha hb
  · rw [diff]
    field_simp
    linear_combination hs + hh
  · rw [diff]
    field_simp
    linear_combination hs + hh

theorem disc_cross (z : ℍ) :
    discriminant z = 16 * diff z^6 * cross z^2 * (1-cross z)^2 := by
  rw [discriminant_eq_E₄_cube_sub_E₆_sq,(eisenstein z).1,(eisenstein z).2]
  ring

theorem j_cross (z : ℍ) :
    jInvariant z = 256*(1-cross z+cross z^2)^3/(cross z^2*(1-cross z)^2) := by
  rw [jInvariant,disc_cross,(eisenstein z).1]
  have hd := diff_ne z
  have h₁ := cross_ne_zero z
  have h₂ := sub_ne_zero.mpr (cross_ne_one z).symm
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem j_twice_cross (z : ℍ) :
    jInvariant z = 16*((cross (twice z))^2-16*cross (twice z)+16)^3 /
      ((cross (twice z))^4*(1-cross (twice z))) := by
  have hd := R_den z
  have h₁ := R_ne_zero z
  have h₂ : 1-R z ≠ 0 := by
    intro e
    apply cross_ne_one z
    rw [← R_sq,← sub_eq_zero.mp e,one_pow]
  have he := sub_ne_zero.mpr (cross_ne_one z).symm
  rw [← R_sq] at he
  have ht : cross (twice z) = 4*R z/(1+R z)^2 :=
    (eq_div_iff (pow_ne_zero 2 hd)).mpr (R_next z)
  have ht' : 1-cross (twice z) = (1-R z)^2/(1+R z)^2 := by rw [ht]; field_simp; ring
  rw [j_cross, ← R_sq,ht',ht]
  field_simp
  ring

end
end HqqPT.Curve

end

-- Twists.Curve.Range
section

/-! The complete range of the Legendre coordinate, including the two
elliptic fibres of the j-line. -/

namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM HqqTwin.HalfPeriod
open Modular Modular.HqqCM
open scoped MatrixGroups
noncomputable section

theorem cross_rot (z : ℍ) : cross (Rot • z) = 1-cross z := by
  obtain ⟨ha,hb,hc⟩ := rotate_abc z
  change (c (Rot • z)-b (Rot • z))/(a (Rot • z)-b (Rot • z)) =
    1-(c z-b z)/(a z-b z)
  rw [ha,hb,hc,← mul_sub,← mul_sub,mul_div_mul_left _ _ (pow_ne_zero 2 z.ne_zero)]
  have h := sub_ne_zero.mpr (root_data z).ab
  rw [← neg_sub (a z) (b z),div_neg]
  field_simp
  ring

theorem cross_T (z : ℍ) : cross (ModularGroup.T • z) = (cross z)⁻¹ := by
  obtain ⟨ha,hb,hc,_⟩ := level_four z
  obtain ⟨ha',hb',hc',_⟩ := level_four (ModularGroup.T • z)
  have ta := transform ModularGroup.T z hc ha' (by decide) (by decide)
  have tb := transform ModularGroup.T z hb hb' (by decide) (by decide)
  have tc := transform ModularGroup.T z ha hc' (by decide) (by decide)
  change (c (ModularGroup.T • z)-b (ModularGroup.T • z))/
    (a (ModularGroup.T • z)-b (ModularGroup.T • z)) = ((c z-b z)/(a z-b z))⁻¹
  rw [ta,tb,tc,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ (pow_ne_zero 2 (denom_ne_zero _ z)),inv_div]

set_option maxHeartbeats 500000 in
private theorem six (x t : ℂ) (hx : x ≠ 0) (hx' : x ≠ 1) (ht : t ≠ 0) (ht' : t ≠ 1)
    (h : 256*(1-x+x^2)^3/(x^2*(1-x)^2) = 256*(1-t+t^2)^3/(t^2*(1-t)^2)) :
    x = t ∨ 1-x = t ∨ x⁻¹ = t ∨ 1-x⁻¹ = t ∨ (1-x)⁻¹ = t ∨ 1-(1-x)⁻¹ = t := by
  have h₁ := sub_ne_zero.mpr hx'.symm
  have h₂ := sub_ne_zero.mpr ht'.symm
  rw [div_eq_div_iff (by exact mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 h₁))
    (by exact mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 h₂))] at h
  have e : (t-x)*(t+x-1)*(t*x-1)*((1-t)*x-1)*(t*(1-x)-1)*((1-t)*(1-x)-1) = 0 := by
    linear_combination -h/256
  simp only [mul_eq_zero] at e
  rcases e with ((((e | e) | e) | e) | e) | e
  · exact .inl (sub_eq_zero.mp e).symm
  · exact .inr (.inl (by linear_combination -e))
  · exact .inr (.inr (.inl (by rw [inv_eq_one_div,div_eq_iff hx]; linear_combination -e)))
  · right; right; right; left
    rw [inv_eq_one_div]
    field_simp
    linear_combination e
  · right; right; right; right; left
    rw [inv_eq_one_div,div_eq_iff h₁]
    linear_combination -e
  · right; right; right; right; right
    rw [inv_eq_one_div]
    field_simp
    linear_combination e

theorem cross_surj {t : ℂ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) : ∃ z, cross z = t := by
  obtain ⟨z,h⟩ := jInvariant_surjective (256*(1-t+t^2)^3/(t^2*(1-t)^2))
  rw [j_cross] at h
  rcases six _ _ (cross_ne_zero z) (cross_ne_one z) h₀ h₁ h with e | e | e | e | e | e
  · exact ⟨z,e⟩
  · exact ⟨Rot • z,by rw [cross_rot,e]⟩
  · exact ⟨ModularGroup.T • z,by rw [cross_T,e]⟩
  · exact ⟨Rot • ModularGroup.T • z,by rw [cross_rot,cross_T,e]⟩
  · exact ⟨ModularGroup.T • Rot • z,by rw [cross_T,cross_rot,e]⟩
  · exact ⟨Rot • ModularGroup.T • Rot • z,by rw [cross_rot,cross_T,cross_rot,e]⟩

theorem cross_twice_surj {t : ℂ} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    ∃ z, cross (twice z) = t := by
  obtain ⟨z,hz⟩ := cross_surj h₀ h₁
  refine ⟨Rot • twice (Rot • z),?_⟩
  rw [rot_twice,rot_rot,hz]

end
end HqqPT.Curve

end

-- Twists.Curve.Cover
section

/-! The four choices of u and both choices of v all occur. The only
possibly omitted points on the projective cubic are killed by 4. -/
namespace HqqPT.Curve
open UpperHalfPlane HqqTwin HqqTwin.CM WeierstrassCurve Affine
open scoped MatrixGroups
noncomputable section

def xx (z : ℍ) : ℂ := 2 * u z
def yy (z : ℍ) : ℂ := 2 * v z * (1+u z^2)

theorem smooth (z : ℍ) : A.Nonsingular (xx z) (yy z) := Chain.smooth (curve z)

theorem xx_eq (z : ℍ) : mapPt z = .some (xx z) (yy z) (smooth z) := mapPt_some z

theorem xx_ne (z : ℍ) : xx z ≠ 0 := mul_ne_zero two_ne_zero (u_ne_zero z)

theorem den_sq (z : ℍ) : 1+u z^2 ≠ 0 := by rw [u_sq]; exact R_den _

theorem yy_ne (z : ℍ) : yy z ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (u_ne_zero (twice z))) (den_sq z)

theorem xx_four (z : ℍ) : xx z^4 = 16 * cross (twice z) := by
  rw [xx,mul_pow,u_four]
  norm_num

theorem u_lower_four (z : ℍ) : u (lower 4 • z)^2 = -u z^2 := by
  rw [u_sq,u_sq,twice_lower4,R_lower_two]

theorem lower16_uv (z : ℍ) :
    u (lower 16 • z) = u z ∧ v (lower 16 • z) = -v z := by
  constructor
  · unfold u
    rw [twice_lower16,twice_lower8,R_invariant (lower 8) (by decide) (by decide),
      R_invariant (lower 4) (by decide) (by decide)]
  · rw [v,twice_lower16]
    exact u_V (twice z)

theorem neg_mapPt (z : ℍ) : mapPt (lower 16 • z) = - mapPt z := by
  obtain ⟨hu,hv⟩ := lower16_uv z
  rw [mapPt_some,mapPt_some,Point.neg_some,Point.some.injEq,Sum.neg_y,hu,hv,mul_neg,neg_mul]
  exact ⟨rfl,rfl⟩

theorem u_surj {x : ℂ} (h₀ : x ≠ 0) (h₁ : x^4 ≠ 1) : ∃ z, u z = x := by
  obtain ⟨z,hz⟩ := cross_twice_surj (pow_ne_zero 4 h₀) h₁
  have h : (u z ^ 2)^2 = (x^2)^2 := by rw [← pow_mul,← pow_mul]; exact (u_four z).trans hz
  obtain ⟨w,hw⟩ : ∃ w, u w^2 = x^2 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
    · exact ⟨z,he⟩
    · exact ⟨lower 4 • z,by rw [u_lower_four,he,neg_neg]⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw with he | he
  · exact ⟨w,he⟩
  · exact ⟨V w,by rw [u_V,he,neg_neg]⟩

theorem xx_surj {x : ℂ} (h₀ : x ≠ 0) (h₁ : x^4 ≠ 16) : ∃ z, xx z = x := by
  have h : (x/2)^4 ≠ 1 := by
    intro e
    rw [div_pow,div_eq_one_iff_eq (by norm_num : (2 : ℂ)^4 ≠ 0)] at e
    exact h₁ (by norm_num at e; exact e)
  obtain ⟨z,hz⟩ := u_surj (div_ne_zero h₀ two_ne_zero) h
  exact ⟨z,by rw [xx,hz,mul_div_cancel₀ _ two_ne_zero]⟩

theorem cover (P : APt) (hne : (4 : ℕ) • P ≠ 0) : ∃ z, mapPt z = P := by
  rw [show (4 : ℕ) = 2*2 by rfl,mul_smul,two_smul,two_smul] at hne
  have hd : P+P ≠ 0 := fun e => hne (by rw [e,zero_add])
  obtain ⟨x,y,h,rfl,hx⟩ := Sum.affine_ne_S (P := P)
    (fun e => hd (by rw [e,zero_add])) (fun e => hd (by rw [e,Sum.S_double]))
  have hy : y ≠ 0 := fun e => hd (Point.add_self_of_Y_eq (by rw [Sum.neg_y,e,neg_zero]))
  have h₁ : x^4 ≠ 16 := by
    intro he
    have hs : (x^2)^2 = 4^2 := by rw [← pow_mul]; norm_num; exact he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h₄ | h₄
    · obtain ⟨w,hw,hw'⟩ := Sum.double_coords h hd
      have hz : Sum.root x y = 0 := by simp [Sum.root,h₄]
      have e : w = 0 := sq_eq_zero_iff.mp (by simpa [hz] using smooth_iff.mp hw)
      apply hne
      rw [hw']
      exact Point.add_self_of_Y_eq (by rw [Sum.neg_y,e,neg_zero])
    · apply hy
      apply sq_eq_zero_iff.mp
      linear_combination smooth_iff.mp h + x*h₄
  obtain ⟨z,hz⟩ := xx_surj hx h₁
  rcases (Point.X_eq_iff (h₁ := smooth z) (h₂ := h)).mp hz with e | e
  · exact ⟨z,(xx_eq z).trans e⟩
  · exact ⟨lower 16 • z,by rw [neg_mapPt,xx_eq,e,neg_neg]⟩

end
end HqqPT.Curve

end

-- Twists.Curve.PrincipalDefs
section

/-! Interior divisors represented by a complete finite list of nonzero
orbits. A list may contain extra representatives of order zero. -/
namespace HqqPT.Curve

open UpperHalfPlane Modular Modular.HqqCM HqqTwin
open scoped MatrixGroups Manifold
noncomputable section

def SameLevel (N : ℕ) (z w : ℍ) : Prop :=
  ∃ γ : SL(2,ℤ), HqqTwin.CM.red N γ = 1 ∧ γ • z = w

def Reps (N : ℕ) (D : ℍ → ℤ) (Z : Finset ℍ) : Prop :=
  ∀ z, D z ≠ 0 → ∃! w, w ∈ Z ∧ SameLevel N z w

def Killed (P : APt) : Prop := ∃ m : ℕ, m ≠ 0 ∧ m • P = 0

/-- A weakly holomorphic form on the principal congruence subgroup.
The second field allows a Laurent expansion with a finite principal part
at each cusp, including pole orders that vary with the sheet. -/
structure Weak (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop where
  invariant : ∀ γ : SL(2,ℤ), HqqTwin.CM.red N γ = 1 →
    ∀ z : ℍ, f (γ • z) = denom γ z ^ k * f z
  expansion : ∀ γ : SL(2,ℤ), ∃ F : QSeriesFunction N,
    ∀ z : ℍ, f (γ • z) = denom γ z ^ k * F z

variable {N : ℕ} {k : ℤ} {f g : ℍ → ℂ}

theorem weak_of_mem_forms {ι : Type*} [MulAction SL(2,ZMod N) ι]
    {F : ι → QSeriesFunction N} (hF : F ∈ forms N ι k) (i : ι) :
    Weak N k (F i) := by
  constructor
  · intro γ hγ z
    have he : (γ : SL(2,ZMod N)) = 1 := Subtype.ext hγ
    have h := hF γ i z
    rwa [he,one_smul] at h
  · intro γ
    let j := (γ : SL(2,ZMod N))⁻¹ • i
    refine ⟨F j, fun z => ?_⟩
    simpa only [j,smul_inv_smul] using hF γ j z

theorem Weak.series (hf : Weak N k f) : ∃ F : QSeriesFunction N, ⇑F = f := by
  obtain ⟨F,h⟩ := hf.expansion 1
  refine ⟨F,funext fun z => ?_⟩
  simpa [ModularGroup.denom_apply] using (h z).symm

theorem Weak.mdifferentiable [NeZero N] (hf : Weak N k f) : MDiff f := by
  obtain ⟨F,rfl⟩ := hf.series
  exact F.mdifferentiable

theorem Weak.mul (hf : Weak N k f) {l : ℤ} (hg : Weak N l g) :
    Weak N (k+l) (f*g) := by
  constructor
  · intro γ hγ z
    rw [Pi.mul_apply,Pi.mul_apply,hf.invariant γ hγ,hg.invariant γ hγ,
      zpow_add₀ (denom_ne_zero γ z),mul_mul_mul_comm]
  · intro γ
    obtain ⟨F,hF⟩ := hf.expansion γ
    obtain ⟨G,hG⟩ := hg.expansion γ
    refine ⟨F*G,fun z => ?_⟩
    change f (γ • z)*g (γ • z) = _ * (F z*G z)
    rw [hF,hG,zpow_add₀ (denom_ne_zero γ z),mul_mul_mul_comm]

theorem Weak.pow (hf : Weak N k f) (m : ℕ) : Weak N (k*m) (f^m) := by
  constructor
  · intro γ hγ z
    rw [Pi.pow_apply,Pi.pow_apply,hf.invariant γ hγ,mul_pow,zpow_mul,zpow_natCast]
  · intro γ
    obtain ⟨F,hF⟩ := hf.expansion γ
    refine ⟨F^m,fun z => ?_⟩
    change f (γ • z)^m = _ * (F z)^m
    rw [hF,mul_pow,zpow_mul,zpow_natCast]

end
end HqqPT.Curve

end

-- Twists.Curve.Series
section

/-! Weak expansions of the elliptic coordinates at every cusp. -/

namespace HqqPT.Curve
open UpperHalfPlane Modular Modular.HqqCM HqqTwin HqqTwin.CM
open Matrix Polynomial
open scoped MatrixGroups Manifold LaurentSeries
noncomputable section

def Expand (N : ℕ) (f : ℍ → ℂ) : Prop := ∃ F : QSeriesFunction N, ∀ z, F z = f z

def AllQ (N : ℕ) (f : ℍ → ℂ) : Prop := ∀ γ : SL(2,ℤ), Expand N fun z => f (γ • z)

variable {N : ℕ} {f g : ℍ → ℂ}

theorem Expand.add (hf : Expand N f) (hg : Expand N g) :
    Expand N (fun z => f z + g z) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F+G, fun z => congrArg₂ (·+·) (hF z) (hG z)⟩

theorem Expand.sub (hf : Expand N f) (hg : Expand N g) :
    Expand N (fun z => f z - g z) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F-G, fun z => congrArg₂ (·-·) (hF z) (hG z)⟩

theorem Expand.mul (hf : Expand N f) (hg : Expand N g) :
    Expand N (fun z => f z * g z) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  exact ⟨F*G, fun z => congrArg₂ (·*·) (hF z) (hG z)⟩

theorem Expand.pow (hf : Expand N f) (m : ℕ) : Expand N (fun z => f z ^ m) := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨F^m,fun z => (map_pow (QSeriesFunction.value z) F m).trans
    (congrArg (· ^ m) (hF z))⟩

theorem Expand.const (N : ℕ) (c : ℂ) : Expand N fun _ => c :=
  ⟨algebraMap ℂ _ c,fun _ => rfl⟩

theorem Expand.div [NeZero N] (hf : Expand N f) (hg : Expand N g)
    (hn : ∀ z, g z ≠ 0) : Expand N (fun z => f z / g z) := by
  obtain ⟨G,hG⟩ := hg
  have hunit := G.isUnit_of_ne_zero (fun z => by rw [hG]; exact hn z)
  obtain ⟨v,hv⟩ := hunit
  have hi : Expand N fun z => (g z)⁻¹ := by
    refine ⟨↑(v⁻¹), fun z => ?_⟩
    have e : (↑(v⁻¹) : QSeriesFunction N) * G = 1 := by rw [← hv]; simp
    apply eq_inv_of_mul_eq_one_left
    rw [← hG]
    exact congrArg (QSeriesFunction.value z) e
  simpa only [div_eq_mul_inv] using hf.mul hi

theorem Expand.mdifferentiable [NeZero N] (hf : Expand N f) : MDiff f := by
  obtain ⟨F,hF⟩ := hf
  rw [← funext hF]
  exact F.mdifferentiable

theorem AllQ.expand (hf : AllQ N f) : Expand N f := by simpa using hf 1

theorem AllQ.const (N : ℕ) (c : ℂ) : AllQ N (fun _ => c) := fun _ => Expand.const N c

theorem AllQ.add (hf : AllQ N f) (hg : AllQ N g) :
    AllQ N (fun z => f z + g z) := fun γ => (hf γ).add (hg γ)
theorem AllQ.sub (hf : AllQ N f) (hg : AllQ N g) :
    AllQ N (fun z => f z - g z) := fun γ => (hf γ).sub (hg γ)
theorem AllQ.mul (hf : AllQ N f) (hg : AllQ N g) :
    AllQ N (fun z => f z * g z) := fun γ => (hf γ).mul (hg γ)
theorem AllQ.div [NeZero N] (hf : AllQ N f) (hg : AllQ N g) (hn : ∀ z, g z ≠ 0) :
    AllQ N (fun z => f z / g z) := fun γ => (hf γ).div (hg γ) fun z => hn (γ • z)
theorem AllQ.pow (hf : AllQ N f) (m : ℕ) :
    AllQ N (fun z => f z ^ m) := fun γ => (hf γ).pow m
theorem AllQ.smul (hf : AllQ N f) (γ : SL(2,ℤ)) :
    AllQ N (fun z => f (γ • z)) := fun δ => by simpa only [mul_smul] using hf (γ*δ)

theorem Expand.invariant [NeZero N] (hf : Expand N f)
    (hi : ∀ γ : SL(2,ℤ), ∀ z : ℍ, f (γ • z) = f z) :
    ∃ p : ℂ[X], ∀ z, f z = p.eval (jInvariant z) := by
  obtain ⟨F,hF⟩ := hf
  have he (γ : SL(2,ℤ)) (z : ℍ) : F (γ • z) = F z := by rw [hF,hF,hi]
  obtain ⟨m,hm⟩ := LaurentSeries.exists_neg_le_orderTop F.series
  obtain ⟨p,_,_,h⟩ := exists_eq_aeval_jFunction (S := ⊤) he hm (fun _ _ => trivial)
  refine ⟨p,fun z => ?_⟩
  rw [← hF,h]
  simp [aeval_eq_sum_range,eval_eq_sum_range]

variable [NeZero N]

private theorem expand_upper {a d e : ℕ} (ha : a ≠ 0) (h : 4*(e*d) = N) (b : ℕ)
    (i : HqqTwin.HalfPeriod.Vec) :
    Expand N (fun z => torsionValue 4 i
      (moebiusAct !![(a : ℤ),(b : ℤ);0,(d : ℤ)] z)) := by
  have he : e ≠ 0 := fun h0 => NeZero.ne N (by rw [← h,h0];simp)
  have ht := Modular.HqqCM.HasQExpansion.comp_moebiusAct_upperTriangular
    (hasQExpansion_torsionValue i) (mul_ne_zero he ha) h b
  exact ⟨ht.toQSeriesFunction,fun _ => rfl⟩

private theorem expand_R {m : ℕ} {Y : MatInt} (hd : Y.det = m)
    (hm : 0 < m) (hl : 4*m ∣ N) : Expand N fun z => R (moebiusAct Y z) := by
  obtain ⟨Z,hZ,γ,hγ⟩ := exists_eq_mul_heckeReps hm hd
  have hpos := det_pos_of_mem_heckeReps hZ
  obtain ⟨a,b,d,ha,_,had,hz⟩ := mem_heckeReps.mp hZ
  obtain ⟨e,he⟩ := hl
  have hn : 4*((e*a)*d) = N := by rw [he,←had];ring
  let M := reduce 4 (γ⁻¹ : SL(2,ℤ))
  have hM (i : HqqTwin.HalfPeriod.Vec) : reduce 4 γ *ᵥ (M *ᵥ i) = i := by
    change red 4 γ *ᵥ (red 4 (γ⁻¹ : SL(2,ℤ)) *ᵥ i) = i
    rw [mulVec_mulVec,← map_mul,← sl_mul,mul_inv_cancel]
    change red 4 (1 : IM) *ᵥ i = i
    rw [map_one,one_mulVec]
  have hs (i : HqqTwin.HalfPeriod.Vec) : Expand N (fun z =>
      torsionValue 4 i (moebiusAct Y z) / denom γ (moebiusAct Z z)^2) := by
    have eq : (fun z => torsionValue 4 i (moebiusAct Y z) / denom γ (moebiusAct Z z)^2) =
        fun z => torsionValue 4 (M *ᵥ i) (moebiusAct Z z) := by
      funext z
      have e := torsionValue_smul γ (M *ᵥ i) (moebiusAct Z z)
      rw [hM] at e
      rw [hγ,moebiusAct_coe_mul γ hpos,e,mul_div_cancel_left₀ _ (pow_ne_zero 2 (denom_ne_zero _ _))]
    rw [eq,hz]
    exact expand_upper ha.ne' hn b _
  have hk : (2*(Real.pi : ℂ))^2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  have h₁ := (hs ![1,0]).sub (hs ![2,0])
  have h₂ := (hs ![2,0]).sub (hs ![0,2])
  have hd' (z : ℍ) : torsionValue 4 ![2,0] (moebiusAct Y z) /
      denom γ (moebiusAct Z z)^2 - torsionValue 4 ![0,2] (moebiusAct Y z) /
      denom γ (moebiusAct Z z)^2 ≠ 0 := by
    obtain ⟨ha',hb',_⟩ := level_four (moebiusAct Y z)
    rw [← sub_div,ha',hb',← sub_div]
    exact div_ne_zero (div_ne_zero (sub_ne_zero.mpr (root_data _).ab.symm) hk)
      (pow_ne_zero 2 (denom_ne_zero _ _))
  convert h₁.div h₂ hd' using 1
  funext z
  obtain ⟨ha',hb',_,hr',_⟩ := level_four (moebiusAct Y z)
  rw [← sub_div,← sub_div,div_div_div_cancel_right₀ (pow_ne_zero 2 (denom_ne_zero _ _)),
    hr',ha',hb',← sub_div,← sub_div,div_div_div_cancel_right₀ hk]
  rfl

theorem allQ_R {m : ℕ} (hm : 0 < m) (hl : 4*m ∣ N) {a : ℍ → ℍ}
    (ha : ∀ z, (a z : ℂ) = (m : ℂ)*z) : AllQ N fun z => R (a z) := by
  intro γ
  let D : MatInt := !![(m : ℤ),0;0,1]
  have hd : D.det = m := by simp [D,det_fin_two]
  have hD (z : ℍ) : a z = moebiusAct D z := by
    ext
    rw [ha,coe_moebiusAct (by rw [hd]; positivity)]
    simp [D]
  simp_rw [hD,← moebiusAct_coe γ,← moebiusAct_mul D (by rw [γ.det_coe];decide)]
  exact expand_R (by rw [det_mul,γ.det_coe,mul_one,hd]) hm hl

theorem allQ_uv (h : 32 ∣ N) : AllQ N u ∧ AllQ N v := by
  have h₁ := allQ_R (m := 2) (by decide) (dvd_trans (by decide) h) (a := twice)
    (by intro z; simp)
  have h₂ := allQ_R (m := 4) (by decide) (dvd_trans (by decide) h) (a := fun z => twice (twice z))
    (by intro z; simp; ring)
  have h₃ := allQ_R (m := 8) (by decide) h (a := fun z => twice (twice (twice z)))
    (by intro z; simp; ring)
  constructor
  · exact (h₂.mul ((AllQ.const N 1).add h₁)).div (AllQ.const N 2) (fun _ => two_ne_zero)
  · exact (h₃.mul ((AllQ.const N 1).add h₂)).div (AllQ.const N 2) (fun _ => two_ne_zero)

end
end HqqPT.Curve

end

-- Twists.Curve.Orders
section

/-! Interior orders attached to the holomorphic numerator and denominator
of a modular function. -/

namespace HqqPT.Curve

open UpperHalfPlane Modular Modular.HqqCM Filter Topology Polynomial
open scoped MatrixGroups Manifold ContDiff
noncomputable section

def ord (f : ℍ → ℂ) (z : ℍ) : ℕ := (orderAt f z).toNat

def signedOrder (f g : ℍ → ℂ) (z : ℍ) : ℤ := (ord f z : ℤ) - ord g z

variable {f g : ℍ → ℂ} {z : ℍ}

theorem ord_of_ne (h : f z ≠ 0) : ord f z = 0 := by
  rw [ord,orderAt_of_ne_zero h]
  rfl

theorem order_mul (hf : MDiff f) (hg : MDiff g) (z : ℍ) :
    orderAt (f*g) z = orderAt f z + orderAt g z := by
  exact analyticOrderAt_mul (hf.contMDiff z).analyticAt_comp_symm
    (hg.contMDiff z).analyticAt_comp_symm

theorem ord_mul_of_ne (hf : MDiff f) (hg : MDiff g)
    (hn : orderAt f z ≠ ⊤) (hm : orderAt g z ≠ ⊤) :
    ord (f*g) z = ord f z + ord g z := by
  rw [ord,ord,ord,order_mul hf hg,ENat.toNat_add hn hm]

theorem order_congr_unit (hf : MDiff f) (hg : MDiff g) (h : g z ≠ 0) :
    orderAt (f*g) z = orderAt f z := by
  rw [order_mul hf hg,orderAt_of_ne_zero h,add_zero]

theorem order_eq (f : ℍ → ℂ) (z : ℍ) :
    orderAt f z = analyticOrderAt (fun w => f (ofComplex w)) (z : ℂ) := rfl

theorem order_finite (hf : MDiff f) (hne : f ≠ 0) (z : ℍ) : orderAt f z ≠ ⊤ := by
  rw [order_eq,ne_eq,analyticOrderAt_eq_top]
  intro h
  have ha : AnalyticOnNhd ℂ (fun w => f (ofComplex w)) (Set.range UpperHalfPlane.coe) := by
    rintro _ ⟨y,rfl⟩
    exact analyticAt_ofComplex hf y
  have hc := isPreconnected_range (show Continuous UpperHalfPlane.coe from
    UpperHalfPlane.mdifferentiable_coe.continuous)
  have eq := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc
    (Set.mem_range_self z) h
  apply hne
  ext w
  simpa using eq (Set.mem_range_self w)

theorem ord_mul (hf : MDiff f) (hg : MDiff g)
    (h₀ : f ≠ 0) (h₁ : g ≠ 0) (z : ℍ) :
    ord (f*g) z = ord f z + ord g z :=
  ord_mul_of_ne hf hg (order_finite hf h₀ z) (order_finite hg h₁ z)

theorem ord_zero_iff (hf : MDiff f) (h₀ : f ≠ 0) (z : ℍ) :
    ord f z = 0 ↔ f z ≠ 0 := by
  rw [← (hf.contMDiff z).orderAt_eq_zero_iff,ord]
  exact ⟨fun h => by simpa [h] using (ENat.natCast_toNat (order_finite hf h₀ z)).symm,
    fun h => by rw [h]; rfl⟩

private theorem comp_ge (hf : MDiff f) {a : ℍ → ℍ} (ha : MDiff a) (z : ℍ) :
    orderAt f (a z) ≤ orderAt (f ∘ a) z := by
  let A := fun w : ℂ => (a (ofComplex w) : ℂ)
  let F := fun w : ℂ => f (ofComplex w)
  have ha' : AnalyticAt ℂ A (z : ℂ) :=
    analyticAt_ofComplex (UpperHalfPlane.mdifferentiable_coe.comp ha) z
  have hz : A z = (a z : ℂ) := by simp [A]
  have hf' : AnalyticAt ℂ F (A z) := hz.symm ▸ analyticAt_ofComplex hf (a z)
  have he : (fun w => (f ∘ a) (ofComplex w)) = F ∘ A := by
    ext w
    simp [F,A]
  rw [order_eq,order_eq,he, hf'.analyticOrderAt_comp ha']
  have hp : 1 ≤ analyticOrderAt (fun w => A w-A z) (z : ℂ) := by
    rw [Order.one_le_iff_ne_zero]
    intro hh
    have hs : AnalyticAt ℂ (fun w => A w-A z) (z : ℂ) := ha'.sub analyticAt_const
    exact (hs.analyticOrderAt_eq_zero.mp hh) (sub_self _)
  rw [hz] at hp ⊢
  exact le_trans (le_of_eq (mul_one _).symm) (mul_le_mul_of_nonneg_left hp zero_le)

theorem order_smul (hf : MDiff f) (γ : SL(2,ℤ)) (z : ℍ) :
    orderAt (fun w => f (γ • w)) z = orderAt f (γ • z) := by
  have hm (δ : SL(2,ℤ)) : MDiff (fun w : ℍ => δ • w) :=
    mdifferentiable_smul (g := δ) (by simp)
  refine le_antisymm ?_ (comp_ge hf (hm γ) z)
  have h := comp_ge (hf.comp_smul γ) (hm γ⁻¹) (γ • z)
  simpa [Function.comp_def] using h

theorem ord_smul (hf : MDiff f) (γ : SL(2,ℤ)) (z : ℍ) :
    ord (fun w => f (γ • w)) z = ord f (γ • z) :=
  congrArg ENat.toNat (order_smul hf γ z)

theorem order_comp_poly (p : ℂ[X]) (hf : MDiff f) (z : ℍ) :
    orderAt (fun w => p.eval (f w)) z =
      analyticOrderAt (fun w => p.eval w) (f z) * orderAt (fun w => f w-f z) z := by
  have ha := analyticAt_ofComplex hf z
  rw [order_eq,order_eq]
  have hp : AnalyticAt ℂ (fun w => p.eval w) (f (ofComplex z)) := by
    apply Differentiable.analyticAt
    fun_prop
  simpa [Function.comp_def] using hp.analyticOrderAt_comp ha

theorem ord_pow (hf : MDiff f) (m : ℕ) (z : ℍ) :
    ord (f^m) z = m * ord f z := by
  have e : orderAt (f^m) z = m • orderAt f z :=
    analyticOrderAt_pow (hf.contMDiff z).analyticAt_comp_symm m
  rw [ord,e,nsmul_eq_mul,ENat.toNat_mul,ENat.toNat_natCast,ord]

theorem mdiff_prod_ne {ι : Type*} {A : ι → ℍ → ℂ} (s : Finset ι)
    (ha : ∀ i ∈ s, MDiff (A i)) (hn : ∀ i ∈ s, A i ≠ 0) : (∏ i ∈ s, A i) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, MDiff (A j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have ht : ∀ j ∈ s, A j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,ne_eq,
      UpperHalfPlane.mul_eq_zero_iff (ha i (by simp)) (MDifferentiable.prod hs)]
    exact not_or.mpr ⟨hn i (by simp),ih hs ht⟩

theorem ord_prod {ι : Type*} {A : ι → ℍ → ℂ} (s : Finset ι)
    (ha : ∀ i ∈ s, MDiff (A i)) (hn : ∀ i ∈ s, A i ≠ 0) (z : ℍ) :
    ord (∏ i ∈ s, A i) z = ∑ i ∈ s, ord (A i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ord_of_ne]
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, MDiff (A j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    have ht : ∀ j ∈ s, A j ≠ 0 := fun j hj => hn j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.sum_insert hi,
      ord_mul (ha i (by simp)) (MDifferentiable.prod hs) (hn i (by simp))
        (mdiff_prod_ne s hs ht),ih hs ht]

end
end HqqPT.Curve

end

-- Twists.Curve.Sheets
section

/-! Finite sheets above the j-line and clearing the common weight of a
numerator and a denominator. The scalar weights may be negative. -/

namespace HqqPT.Curve
open UpperHalfPlane Modular Modular.HqqCM ModularForm HqqTwin HqqTwin.CM
open Finset
open scoped MatrixGroups Manifold
noncomputable section

abbrev Sheets (N : ℕ) := SL(2,ZMod N)

def lift {N : ℕ} (a : Sheets N) : SL(2,ℤ) := Classical.choose (exists_coe_eq a)

theorem red_lift {N : ℕ} (a : Sheets N) : (lift a : Sheets N) = a :=
  Classical.choose_spec (exists_coe_eq a)

def Periodic {E : Type*} (N : ℕ) (f : ℍ → E) : Prop :=
  ∀ γ : SL(2,ℤ), red N γ = 1 → ∀ z, f (γ • z) = f z

def sheet {E : Type*} {N : ℕ} (f : ℍ → E) (i : Sheets N) (z : ℍ) := f (lift i • z)

variable {E : Type*} {N : ℕ}

theorem red_eq (γ : SL(2,ℤ)) : red N γ = 1 ↔ (γ : Sheets N) = 1 :=
  ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem sl_mul_mod (γ δ : SL(2,ℤ)) : ((γ * δ : SL(2,ℤ)) : Sheets N) =
    (γ : Sheets N) * (δ : Sheets N) := by
  apply Subtype.ext
  exact map_mul (red N) (γ : IM) (δ : IM)

theorem sl_inv_mod (γ : SL(2,ℤ)) : ((γ⁻¹ : SL(2,ℤ)) : Sheets N) =
    (γ : Sheets N)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← sl_mul_mod,inv_mul_cancel]
  exact (red_eq _).mp (map_one (red N))

theorem Periodic.congr {f : ℍ → E} (hf : Periodic N f) {γ δ : SL(2,ℤ)}
    (h : (γ : Sheets N) = (δ : Sheets N)) (z : ℍ) : f (γ • z) = f (δ • z) := by
  have e : red N ((γ*δ⁻¹ : SL(2,ℤ)) : IM) = 1 :=
    (red_eq _).mpr (by rw [sl_mul_mod,sl_inv_mod,h,mul_inv_cancel])
  simpa only [mul_smul,inv_smul_smul] using hf _ e (δ • z)

theorem Periodic.sheet_one {f : ℍ → E} (hf : Periodic N f) (z : ℍ) :
    sheet f (1 : Sheets N) z = f z :=
  hf _ ((red_eq _).mpr (red_lift 1)) z

theorem Periodic.sheet_mul {f : ℍ → E} (hf : Periodic N f)
    (a b : Sheets N) (z : ℍ) : sheet f (a*b) z = sheet f a (lift b • z) := by
  unfold sheet
  rw [← mul_smul]
  exact hf.congr (by rw [sl_mul_mod,red_lift,red_lift,red_lift]) z

theorem Periodic.sheet_smul {f : ℍ → E} (hf : Periodic N f)
    (a : Sheets N) (γ : SL(2,ℤ)) (z : ℍ) :
    sheet f a (γ • z) = sheet f (a*(γ : Sheets N)) z := by
  unfold sheet
  rw [← mul_smul]
  exact hf.congr (by rw [sl_mul_mod,red_lift,red_lift]) z

theorem sameLevel_iff {z w : ℍ} :
    SameLevel N z w ↔ ∃ γ : SL(2,ℤ), (γ : Sheets N) = 1 ∧ γ • z = w := by
  simp only [SameLevel,red_eq]

theorem sameLevel_symm {z w : ℍ} (h : SameLevel N z w) : SameLevel N w z := by
  rw [sameLevel_iff] at h ⊢
  obtain ⟨γ,hγ,rfl⟩ := h
  exact ⟨γ⁻¹,by rw [sl_inv_mod,hγ,inv_one],inv_smul_smul _ _⟩

theorem AllQ.prod {ι : Type*} {F : ι → ℍ → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, AllQ N (F i)) : AllQ N (fun z => ∏ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllQ.const N 1
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem AllQ.sum {ι : Type*} {F : ι → ℍ → ℂ} (s : Finset ι)
    (h : ∀ i ∈ s, AllQ N (F i)) : AllQ N (fun z => ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllQ.const N 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def clearWeight (k : ℤ) (f : ℍ → ℂ) (z : ℍ) : ℂ := f z ^ 12 * discriminant z ^ (-k)

private theorem clear_aux (k : ℤ) {d : ℂ} (hd : d ≠ 0) (a b : ℂ) :
    (d^k*a)^12*(d^12*b)^(-k) = a^12*b^(-k) := by
  have e : (d^k)^12 = ((d^12)^k : ℂ) := by
    rw [← zpow_natCast,← zpow_mul,mul_comm k,zpow_mul,zpow_natCast]
  rw [mul_pow,mul_zpow,mul_mul_mul_comm,e,zpow_neg (d^12),
    mul_inv_cancel₀ (zpow_ne_zero _ (pow_ne_zero 12 hd)),one_mul]

variable {k : ℤ} {f : ℍ → ℂ}

theorem Weak.clear_periodic (hf : Weak N k f) : Periodic N (clearWeight k f) := by
  intro γ hγ z
  rw [clearWeight,clearWeight,hf.invariant γ hγ,discriminant_smul]
  exact clear_aux k (denom_ne_zero _ _) _ _

theorem Weak.clear_series [NeZero N] (hf : Weak N k f) : AllQ N (clearWeight k f) := by
  intro γ
  obtain ⟨F,hF⟩ := hf.expansion γ
  have e : (fun z => clearWeight k f (γ • z)) = fun z => F z ^ 12 * discriminant z ^ (-k) := by
    funext z
    rw [clearWeight,hF,discriminant_smul]
    exact clear_aux k (denom_ne_zero _ _) _ _
  rw [e]
  have he : Expand N (fun z => discriminant z ^ (-k)) := by
    refine ⟨levelOneMonomial N 0 0 (-k), fun z => ?_⟩
    simp
  exact (Expand.pow (f := ⇑F) ⟨F,fun _ => rfl⟩ 12).mul he

theorem clear_ne (h : f ≠ 0) (k : ℤ) : clearWeight k f ≠ 0 := by
  intro e
  apply h
  funext z
  have h' := congrFun e z
  simpa [clearWeight,zpow_ne_zero _ (discriminant_ne_zero z)] using h'

set_option maxHeartbeats 600000 in
theorem clear_order [NeZero N] (hf : Weak N k f) (_h : f ≠ 0) (z : ℍ) :
    ord (clearWeight k f) z = 12 * ord f z := by
  let g := fun w => discriminant w ^ (-k)
  have hg : MDiff g := by
    have e : Expand N g := by
      refine ⟨levelOneMonomial N 0 0 (-k),fun w => ?_⟩
      simp [g]
    exact e.mdifferentiable
  have h₁ : MDiff (f^12) := hf.mdifferentiable.pow 12
  have h₂ : g z ≠ 0 := zpow_ne_zero (-k) (discriminant_ne_zero z)
  have he : clearWeight k f = (f^12)*g := by ext; simp [g,clearWeight]
  rw [he,ord,order_congr_unit h₁ hg h₂]
  exact ord_pow hf.mdifferentiable 12 z

end
end HqqPT.Curve

end

-- Twists.Curve.Branches
section

/-! A scalar linear form separates the finitely many distinct translates
of the point-valued map as functions on the upper half-plane. -/
namespace HqqPT.Curve
open Finset UpperHalfPlane HqqTwin HqqTwin.CM WeierstrassCurve Affine
open scoped MatrixGroups Classical Manifold
noncomputable section

variable {N : ℕ} {z w : ℍ}

theorem xy_iff : mapPt z = mapPt w ↔ xx z = xx w ∧ yy z = yy w := by
  rw [xx_eq,xx_eq,Point.some.injEq]

theorem periodic_map (hN : 32 ∣ N) : Periodic N mapPt := by
  intro γ hγ z
  apply mapPt_invariant
  have h : ((γ 1 0 : ℤ) : ZMod N) = 0 := by
    change red N γ 1 0 = 0
    rw [hγ]
    simp
  exact dvd_trans (by exact_mod_cast hN : (32 : ℤ) ∣ (N : ℤ))
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)

variable [NeZero N]

def branches (N : ℕ) [NeZero N] : Finset (Sheets N) :=
  univ.filter (fun i => sheet mapPt i = mapPt)

theorem mem_branches {i : Sheets N} :
    i ∈ branches N ↔ ∀ z, mapPt (lift i • z) = mapPt z := by
  simp [branches,funext_iff,sheet]

def lin (c : ℂ) (z : ℍ) := xx z + c * yy z

omit [NeZero N] in
theorem periodic_lin (hN : 32 ∣ N) (c : ℂ) : Periodic N (lin c) := by
  intro γ hγ z
  obtain ⟨hx,hy⟩ := xy_iff.mp (periodic_map hN γ hγ z)
  rw [lin,lin,hx,hy]

theorem separating (N : ℕ) [NeZero N] :
    ∃ c : ℂ, ∀ i : Sheets N, i ∉ branches N → lin c - sheet (lin c) i ≠ 0 := by
  have one (i : Sheets N) : ∃ t : ℂ, ∀ c : ℂ, c ≠ t →
      i ∉ branches N → lin c - sheet (lin c) i ≠ 0 := by
    by_cases hi : i ∈ branches N
    · exact ⟨0,fun _ _ h => (h hi).elim⟩
    obtain ⟨z,hz⟩ := not_forall.mp (mt mem_branches.mpr hi)
    let w := lift i • z
    refine ⟨(xx z-xx w)/(yy w-yy z),fun c hc _ he => ?_⟩
    have e : xx z + c*yy z = xx w + c*yy w := congrFun (sub_eq_zero.mp he) z
    by_cases hy : yy w = yy z
    · exact hz (xy_iff.mpr ⟨by rw [hy] at e; exact (add_right_cancel e).symm,hy⟩)
    apply hc
    apply (eq_div_iff (sub_ne_zero.mpr hy)).mpr
    linear_combination -e
  choose t ht using one
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (univ.image t)
  exact ⟨c,fun i => ht i c fun e => hc (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)⟩

def branchProduct (N : ℕ) [NeZero N] (f : ℍ → ℂ) : ℍ → ℂ :=
  ∏ i ∈ branches N, sheet f i

variable {f : ℍ → ℂ}

omit [NeZero N] in
theorem sheet_ne (h : f ≠ 0) (i : Sheets N) : sheet f i ≠ 0 := by
  intro e
  apply h
  ext z
  simpa [sheet] using congrFun e ((lift i)⁻¹ • z)

theorem branch_ne (hf : MDiff f) (hn : f ≠ 0) : branchProduct N f ≠ 0 :=
  mdiff_prod_ne (branches N) (fun i _ => hf.comp_smul (lift i)) (fun i _ => sheet_ne hn i)

theorem branch_mdiff (hf : MDiff f) : MDiff (branchProduct N f) :=
  MDifferentiable.prod (fun i _ => hf.comp_smul (lift i))

theorem branch_order (hf : MDiff f) (hn : f ≠ 0) (z : ℍ) :
    ord (branchProduct N f) z = ∑ i ∈ branches N, ord f (lift i • z) := by
  rw [branchProduct,ord_prod (A := sheet f) (branches N)
    (fun i _ => hf.comp_smul (lift i)) (fun i _ => sheet_ne hn i)]
  exact sum_congr rfl (fun i _ => ord_smul hf (lift i) z)

end
end HqqPT.Curve

end
