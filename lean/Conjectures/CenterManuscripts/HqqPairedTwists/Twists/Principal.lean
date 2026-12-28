import Conjectures.CenterManuscripts.HqqDenominatorGuard.Analytic
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover2
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover1
import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaloisAction

-- Twists.Curve.Simple
section

/-! A locally injective holomorphic parameter has order one. Extract a local
root of the unit factor, then apply the inverse function theorem to that
parameter before taking its power. -/
namespace HqqPT.Curve
open Filter Topology
noncomputable section

private theorem small_root {g : ℂ → ℂ} {z : ℂ}
    (hg : AnalyticAt ℂ g z) (h : g z ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u z ∧ u z = 1 ∧ ∀ w, g w ≠ 0 → (u w)^n = g w / g z := by
  let f := fun w => g w / g z
  have hf : AnalyticAt ℂ f z := hg.div analyticAt_const h
  have he : f z = 1 := div_self h
  let u := fun w => Complex.exp (Complex.log (f w) * (n : ℂ)⁻¹)
  have hu : AnalyticAt ℂ u z := by
    have hl : AnalyticAt ℂ (fun w => Complex.log (f w)) z :=
      hf.clog (by rw [he]; exact Complex.one_mem_slitPlane)
    exact (hl.mul analyticAt_const).cexp
  refine ⟨u,hu,by simp [u,he],fun w hw => ?_⟩
  change (Complex.exp (Complex.log (f w) * (n : ℂ)⁻¹))^n = f w
  have h0 : f w ≠ 0 := div_ne_zero hw h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.exp_nat_mul,mul_comm, mul_assoc,inv_mul_cancel₀ hn',mul_one,Complex.exp_log h0]

theorem simple_of_inj {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hz : f z = 0) (hi : ∃ S ∈ 𝓝 z, Set.InjOn f S) :
    analyticOrderAt f z = 1 := by
  obtain ⟨S,hS,hinj⟩ := hi
  have ht : analyticOrderAt f z ≠ ⊤ := by
    intro e
    have e₀ := analyticOrderAt_eq_top.mp e
    have ht' : ∀ᶠ w in 𝓝[≠] z, w ∈ S ∧ w ≠ z ∧ f w = 0 :=
      inter_mem (nhdsWithin_le_nhds hS)
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds e₀))
    obtain ⟨w,hw,hne,he⟩ := ht'.exists
    exact hne (hinj hw (mem_of_mem_nhds hS) (he.trans hz.symm))
  let n := (analyticOrderAt f z).toNat
  have hn : analyticOrderAt f z = n := (ENat.natCast_toNat ht).symm
  have hn0 : n ≠ 0 := by
    intro h
    exact (hf.analyticOrderAt_eq_zero.mp (by rw [hn,h,Nat.cast_zero])) hz
  suffices n = 1 by rw [hn,this,Nat.cast_one]
  by_contra he
  have hn1 : 1 < n := by omega
  obtain ⟨g,hg,hg0,heq⟩ := hf.analyticOrderAt_eq_natCast.mp hn
  obtain ⟨u,hu,hu₀,hpow⟩ := small_root hg hg0 n hn0
  let U := fun w => (w-z)*u w
  have hU0 : U z = 0 := by simp [U]
  have hU : HasStrictDerivAt U 1 z := by
    have ha : AnalyticAt ℂ U z := (analyticAt_id.sub analyticAt_const).mul hu
    have hd : HasDerivAt U 1 z := by
      simpa [U,hu₀,Pi.mul_def] using
        ((hasDerivAt_id z).sub_const z).mul hu.differentiableAt.hasDerivAt
    simpa only [hd.deriv] using ha.hasStrictDerivAt
  have hm : Filter.map U (𝓝 z) = 𝓝 0 := by
    rw [hU.map_nhds_eq one_ne_zero,hU0]
  let T := S ∩ {w | f w = (w-z)^n • g w} ∩ {w | g w ≠ 0}
  have hT : T ∈ 𝓝 z := inter_mem (inter_mem hS heq) (hg.continuousAt.eventually_ne hg0)
  have hV : U '' T ∈ 𝓝 0 := hm ▸ Filter.image_mem_map hT
  let ξ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hξ : IsPrimitiveRoot ξ n := Complex.isPrimitiveRoot_exp n hn0
  have hmul : Tendsto (fun t : ℂ => ξ*t) (𝓝 0) (𝓝 0) := by
    have hh : ContinuousAt (fun t : ℂ => ξ*t) 0 := continuousAt_const.mul continuousAt_id
    simpa using hh.tendsto
  obtain ⟨t,ht0,⟨w,hw,hw'⟩,⟨v,hv,hv'⟩⟩ :
      ∃ t : ℂ, t ≠ 0 ∧ t ∈ U '' T ∧ ξ*t ∈ U '' T := by
    have e : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ t ∈ U '' T ∧ ξ*t ∈ U '' T :=
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (inter_mem hV (hmul hV)))
    exact e.exists
  have hF (x : ℂ) (hx : x ∈ T) : f x = U x ^ n * g z := by
    rw [hx.1.2,smul_eq_mul]
    unfold U
    rw [mul_pow,hpow x hx.2,mul_assoc,div_mul_cancel₀ _ hg0]
  have hvw : v = w := by
    apply hinj hv.1.1 hw.1.1
    rw [hF _ hv,hF _ hw,hv',hw',mul_pow,hξ.pow_eq_one,one_mul]
  rw [hvw,hw'] at hv'
  exact hξ.ne_one hn1 (mul_right_cancel₀ ht0 (hv'.symm.trans (one_mul _).symm))

end
end HqqPT.Curve

end

-- Twists.Curve.LocalInjective
section

/-! A local separation argument at all Legendre parameters. One chooses the
homothety of the two lattices with its square close to 1. Integrality of
the bottom row then forces a translation. -/

namespace HqqPT.Curve
open UpperHalfPlane Modular Modular.HqqCM HqqTwin HqqTwin.CM
open Filter Topology
open scoped MatrixGroups Manifold
noncomputable section

theorem diff_continuous : Continuous diff :=
  (abc_continuous.1.sub abc_continuous.2.1).div_const _

theorem cross_match {z w : ℍ} (h : cross z = cross w) :
    ∃ γ : SL(2,ℤ), γ • z = w ∧ denom γ z ^ 2 = diff w / diff z := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (diff w / diff z) zero_lt_two
  have e : t^2 * diff z = diff w := by rw [ht,div_mul_cancel₀ _ (diff_ne _)]
  have e₄ : t^4 * ModularForm.E₄ z = ModularForm.E₄ w := by
    rw [(eisenstein z).1,(eisenstein w).1,← e,h]
    ring
  have e₆ : t^6 * ModularForm.E₆ z = ModularForm.E₆ w := by
    rw [(eisenstein z).2,(eisenstein w).2,← e,h]
    ring
  obtain ⟨γ,hγ,hg⟩ := exists_smul_eq_and_denom_eq e₄ e₆
  exact ⟨γ,hγ,by rw [hg,ht]⟩

private theorem small_row (γ : SL(2,ℤ)) (z : ℍ)
    (h : ‖denom γ z ^ 2 - 1‖ < z.im^2) : γ 1 0 = 0 := by
  by_contra hn
  have hc : (1 : ℝ) ≤ |((γ 1 0 : ℤ) : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |γ 1 0| from (Int.one_le_abs hn))
  have h₁ : z.im ≤ ‖denom γ z - 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [ModularGroup.denom_apply,abs_mul,abs_of_pos z.im_pos]
    exact le_mul_of_one_le_left z.im_pos.le hc
  have h₂ : z.im ≤ ‖denom γ z + 1‖ := by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp [ModularGroup.denom_apply,abs_mul,abs_of_pos z.im_pos]
    exact le_mul_of_one_le_left z.im_pos.le hc
  rw [show denom γ z ^ 2 - 1 = (denom γ z - 1)*(denom γ z + 1) by ring,norm_mul] at h
  exact h.not_ge (by rw [sq]; exact mul_le_mul h₁ h₂ z.im_pos.le (norm_nonneg _))

private theorem small_translation (γ : SL(2,ℤ)) (z : ℍ) (hc : γ 1 0 = 0)
    (h : ‖((γ • z : ℍ) : ℂ) - z‖ < 1) : γ • z = z := by
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two,hc,mul_zero,sub_zero] at hdet
  have hd : γ 1 1 = 1 ∨ γ 1 1 = -1 := by
    exact Int.isUnit_iff.mp ⟨⟨γ 1 1,γ 0 0,(mul_comm _ _).trans hdet,hdet⟩,rfl⟩
  have he : ∃ n : ℤ, ((γ • z : ℍ) : ℂ)-z = n := by
    rw [coe_specialLinearGroup_apply,hc]
    rcases hd with h' | h'
    · rw [h',mul_one] at hdet
      exact ⟨γ 0 1,by simp [h',hdet]⟩
    · rw [h',mul_neg_one,neg_eq_iff_eq_neg] at hdet
      exact ⟨-γ 0 1,by simp [h',hdet];ring⟩
  obtain ⟨n,hno⟩ := he
  have hn : n = 0 := by
    rw [hno,Complex.norm_intCast] at h
    have : |n| < (1 : ℤ) := by exact_mod_cast h
    obtain ⟨h₁,h₂⟩ := abs_lt.mp this
    omega
  apply UpperHalfPlane.ext
  rw [hn,Int.cast_zero] at hno
  exact sub_eq_zero.mp hno

theorem cross_injOn (x : ℍ) : ∃ S ∈ 𝓝 x, Set.InjOn cross S := by
  have hc : Continuous (fun p : ℍ × ℍ => ‖diff p.2 / diff p.1 - 1‖) :=
    (((diff_continuous.comp continuous_snd).div (diff_continuous.comp continuous_fst)
      (fun p => diff_ne p.1)).sub continuous_const).norm
  have hm : Continuous (fun p : ℍ × ℍ => p.1.im^2) := by fun_prop
  have he : Continuous (fun p : ℍ × ℍ => ‖(p.2 : ℂ) - p.1‖) := by fun_prop
  have e₁ : ∀ᶠ p : ℍ × ℍ in 𝓝 (x,x), ‖diff p.2 / diff p.1 - 1‖ < p.1.im^2 :=
    hc.continuousAt.eventually_lt hm.continuousAt (by
      simp only [div_self (diff_ne x),sub_self,norm_zero]
      exact pow_pos x.im_pos 2)
  have e₂ : ∀ᶠ p : ℍ × ℍ in 𝓝 (x,x), ‖(p.2 : ℂ)-p.1‖ < 1 :=
    he.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp (e₁.and e₂)
  refine ⟨s ∩ t,inter_mem hs ht, fun z hz w hw e => ?_⟩
  obtain ⟨γ,rfl,hγ⟩ := cross_match e
  have h := hst (show (z, γ • z) ∈ s ×ˢ t from ⟨hz.1,hw.2⟩)
  exact (small_translation γ z (small_row γ z (by rw [hγ];exact h.1)) h.2).symm

end
end HqqPT.Curve

end

-- Twists.Curve.Peel
section

/-! Reducing a polynomial on a plane cubic to vertical and non-vertical
lines. A quadratic factor of its norm can be removed in one step, including
when that factor is a double root. -/

namespace HqqPT.Curve

open Polynomial
noncomputable section

abbrev Pol := ℂ[X]

def cubic : Pol := X^3 + C 4 * X
def normPoly (a b : Pol) := a^2 - b^2*cubic

theorem cubic_degree : cubic.natDegree = 3 := by
  unfold cubic
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp

theorem normPoly_large (a : Pol) {b : Pol} (hb : b ≠ 0) :
    normPoly a b ≠ 0 ∧ 3 ≤ (normPoly a b).natDegree := by
  have hc : cubic ≠ 0 := by intro e; simpa [e] using cubic_degree
  have hd : (b^2*cubic).natDegree = 2*b.natDegree+3 := by
    rw [natDegree_mul (pow_ne_zero 2 hb) hc, natDegree_pow, cubic_degree]
  suffices 3 ≤ (normPoly a b).natDegree from
    ⟨fun e => by simp [e] at this, this⟩
  unfold normPoly
  have ha : (a^2).natDegree = 2*a.natDegree := natDegree_pow _ _
  rcases lt_or_gt_of_ne (show (a^2).natDegree ≠ (b^2*cubic).natDegree by omega) with h | h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_sub_eq_left_of_natDegree_lt h]
    omega

theorem normPoly_line {l : Pol} (hl : l.natDegree ≤ 1) :
    (normPoly l 1).natDegree = 3 := by
  rw [normPoly,one_pow,one_mul,natDegree_sub_eq_right_of_natDegree_lt,cubic_degree]
  rw [natDegree_pow,cubic_degree]
  omega

theorem normPoly_mul (a b c d : Pol) :
    normPoly (a*c+b*d*cubic) (a*d+b*c) = normPoly a b * normPoly c d := by
  unfold normPoly
  ring

theorem normPoly_scale (a b q : Pol) :
    normPoly (q*a) (q*b) = q^2*normPoly a b := by
  unfold normPoly
  ring

private theorem quadratic_factor {f : Pol} (hf : f ≠ 0) (hd : 2 ≤ f.natDegree) :
    ∃ x y : ℂ, (X-C x)*(X-C y) ∣ f := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root f (by
    rw [degree_eq_natDegree hf]
    norm_cast
    omega)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr hx
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hf)
  have d := natDegree_mul (X_sub_C_ne_zero x) hq0
  rw [← hq,natDegree_X_sub_C] at d
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root q (by
    rw [degree_eq_natDegree hq0]
    norm_cast
    omega)
  exact ⟨x,y,hq.symm ▸ mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hy)⟩

private theorem interpolate_one (a b : Pol) (t : ℂ) (ht : b.eval t ≠ 0) :
    X - C t ∣ a + b * C (-a.eval t / b.eval t) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_mul, eval_C]
  field_simp
  ring

private theorem cancel_linear {t : ℂ} {a b : Pol} (hb : b.eval t ≠ 0)
    (h : X - C t ∣ b*a) : X-C t ∣ a := by
  rw [dvd_iff_isRoot,IsRoot.def,eval_mul] at h
  exact dvd_iff_isRoot.mpr ((mul_eq_zero.mp h).resolve_left hb)

private theorem interpolate_two (a b : Pol) (x y : ℂ)
    (hx : b.eval x ≠ 0) (hy : b.eval y ≠ 0)
    (h : (X-C x)*(X-C y) ∣ normPoly a b) :
    ∃ l : Pol, l.natDegree ≤ 1 ∧ (X-C x)*(X-C y) ∣ a*l + b*cubic ∧
      (X-C x)*(X-C y) ∣ a+b*l := by
  let c := -a.eval x / b.eval x
  obtain ⟨q,hq⟩ := interpolate_one a b x hx
  let d := -q.eval y / b.eval y
  obtain ⟨p,hp⟩ := interpolate_one q b y hy
  let l := C c + (X-C x)*C d
  change a+b*C c = _ at hq
  change q+b*C d = _ at hp
  have hh : (X-C x)*(X-C y) ∣ a+b*l := by
    refine ⟨p,?_⟩
    unfold l
    linear_combination hq + (X-C x)*hp
  refine ⟨l, ?_, ?_, hh⟩
  · apply le_trans (natDegree_add_le _ _)
    refine max_le (by simp) (le_trans (natDegree_mul_le ..) ?_)
    simp
  have ht : (X-C x)*(X-C y) ∣ b*(a*l+b*cubic) := by
    rw [show b*(a*l+b*cubic) = a*(a+b*l)-normPoly a b by unfold normPoly; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hh a) h
  obtain ⟨v,hv⟩ := cancel_linear hx (dvd_trans (dvd_mul_right _ _) ht)
  rw [hv,mul_left_comm] at ht
  have hd := (mul_dvd_mul_iff_left (X_sub_C_ne_zero x)).mp ht
  rw [hv]
  exact mul_dvd_mul_left _ (cancel_linear hy hd)

/-- For an additive divisor test, scaling by a polynomial in x and clearing a
linear factor in y suffice. The latter has the form y + l(x). -/
theorem polynomial_reduction (P : Pol → Pol → Prop)
    (vertical : ∀ a, P a 0)
    (scale : ∀ a b q, q ≠ 0 → P a b → P (q*a) (q*b))
    (line : ∀ a b l, l.natDegree ≤ 1 → P (a*l+b*cubic) (a+b*l) → P a b)
    (a b : Pol) : P a b := by
  induction n : (normPoly a b).natDegree using Nat.strong_induction_on generalizing a b with
  | ind n ih =>
    subst n
    by_cases hb : b = 0
    · exact hb.symm ▸ vertical a
    obtain ⟨hne,hdeg⟩ := normPoly_large a hb
    by_cases h : ∃ x, a.eval x = 0 ∧ b.eval x = 0
    · obtain ⟨x,hx,hy⟩ := h
      obtain ⟨a',rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot a x from hx)
      obtain ⟨b',rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot b x from hy)
      apply scale _ _ _ (X_sub_C_ne_zero x)
      apply ih _ _ a' b' rfl
      rw [normPoly_scale] at hne ⊢
      rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),
        natDegree_pow,natDegree_X_sub_C]
      omega
    have hu (x : ℂ) (hx : X-C x ∣ normPoly a b) : b.eval x ≠ 0 := by
      intro e
      rw [dvd_iff_isRoot,IsRoot.def,normPoly,eval_sub,eval_pow,eval_mul,eval_pow,e] at hx
      exact h ⟨x,by simpa using hx,e⟩
    obtain ⟨x,y,hq⟩ := quadratic_factor hne (by omega)
    obtain ⟨l,hl,⟨f,hf⟩,⟨g,hg⟩⟩ := interpolate_two a b x y
      (hu x (dvd_trans (dvd_mul_right _ _) hq)) (hu y (dvd_trans (dvd_mul_left _ _) hq)) hq
    have hQ := mul_ne_zero (X_sub_C_ne_zero x) (X_sub_C_ne_zero y)
    apply line a b l hl
    rw [hf,hg]
    apply scale _ _ _ hQ
    apply ih _ _ f g rfl
    have eq := normPoly_mul a b l 1
    rw [mul_one,mul_one,hf,hg,normPoly_scale] at eq
    have hl0 := (normPoly_large l one_ne_zero).1
    have hh : normPoly f g ≠ 0 := right_ne_zero_of_mul
      (ne_of_eq_of_ne eq (mul_ne_zero hne hl0))
    have d := congrArg natDegree eq
    rw [natDegree_mul (pow_ne_zero 2 hQ) hh,natDegree_pow,
      natDegree_mul (X_sub_C_ne_zero x) (X_sub_C_ne_zero y),natDegree_X_sub_C,
      natDegree_X_sub_C,natDegree_mul hne hl0,normPoly_line hl] at d
    omega

end
end HqqPT.Curve

end

-- Twists.Curve.Geometry
section

/-! The affine coordinate x is unramified at every interior point. Pulling
back a polynomial in x thus preserves all its root multiplicities. -/

namespace HqqPT.Curve
open UpperHalfPlane HqqTwin HqqTwin.CM Modular Modular.HqqCM Filter Topology Polynomial
open scoped MatrixGroups Manifold
noncomputable section

theorem allQ_x {N : ℕ} [NeZero N] (h : 32 ∣ N) : AllQ N xx :=
  (AllQ.const N 2).mul (allQ_uv h).1

theorem allQ_y {N : ℕ} [NeZero N] (h : 32 ∣ N) : AllQ N yy :=
  ((AllQ.const N 2).mul (allQ_uv h).2).mul
    ((AllQ.const N 1).add ((allQ_uv h).1.pow 2))

theorem mdiff_x : MDiff xx := (allQ_x (dvd_refl 32)).expand.mdifferentiable
theorem mdiff_y : MDiff yy := (allQ_y (dvd_refl 32)).expand.mdifferentiable

theorem xx_injOn (z : ℍ) : ∃ S ∈ 𝓝 z, Set.InjOn xx S := by
  obtain ⟨S,hS,hi⟩ := cross_injOn (twice z)
  refine ⟨twice ⁻¹' S,continuous_twice.continuousAt hS,?_⟩
  intro a ha b hb e
  have ht : twice a = twice b := by
    apply hi ha hb
    apply mul_left_cancel₀ (by norm_num : (16 : ℂ) ≠ 0)
    rw [← xx_four,← xx_four,e]
  have hm := congrArg UpperHalfPlane.coe ht
  rw [twice_coe,twice_coe] at hm
  exact UpperHalfPlane.ext (mul_left_cancel₀ two_ne_zero hm)

theorem order_x (z : ℍ) : orderAt (fun w => xx w - xx z) z = 1 := by
  rw [order_eq]
  apply simple_of_inj ((analyticAt_ofComplex mdiff_x z).sub analyticAt_const)
    (by simp)
  obtain ⟨S,hS,hi⟩ := xx_injOn z
  have hc : Tendsto ofComplex (𝓝 (z : ℂ)) (𝓝 z) :=
    (chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z)
  have ht : ∀ᶠ t in 𝓝 (z : ℂ), ofComplex t ∈ S := hc hS
  have hm : ∀ᶠ t in 𝓝 (z : ℂ), 0 < t.im :=
    Complex.continuous_im.continuousAt (Ioi_mem_nhds z.im_pos)
  have he := ht.and hm
  refine ⟨{t : ℂ | ofComplex t ∈ S ∧ 0 < t.im},he,?_⟩
  intro a ha b hb e
  have h := congrArg UpperHalfPlane.coe (hi ha.1 hb.1 (sub_left_inj.mp e))
  simpa [ofComplex_apply_of_im_pos ha.2,ofComplex_apply_of_im_pos hb.2] using h

def vertical (p : Pol) (z : ℍ) := p.eval (xx z)

theorem mdiff_vertical (p : Pol) : MDiff (vertical p) := by
  have h : AllQ 32 (vertical p) := by
    unfold vertical
    induction p using Polynomial.induction_on' with
    | add a b ha hb =>
      simpa only [eval_add] using ha.add hb
    | monomial n a =>
      simpa only [eval_monomial] using
        (AllQ.const 32 a).mul ((allQ_x (dvd_refl 32)).pow n)
  exact h.expand.mdifferentiable

open scoped Classical in
theorem order_vertical {p : Pol} (hp : p ≠ 0) (z : ℍ) :
    orderAt (vertical p) z = (p.roots.count (xx z) : ℕ) := by
  induction hdg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    by_cases h : p.eval (xx z) = 0
    · obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot p (xx z) from h)
      have hq := right_ne_zero_of_mul hp
      have hd : q.natDegree < d := by
        rw [natDegree_mul (X_sub_C_ne_zero _) hq,natDegree_X_sub_C] at hdg
        omega
      have hv : vertical ((X-C (xx z))*q) =
          (fun w => xx w - xx z) * vertical q := by
        ext w
        simp [vertical]
      have hm : MDiff (fun w => xx w - xx z) := mdiff_x.sub mdifferentiable_const
      rw [hv,order_mul hm (mdiff_vertical q),order_x,ih _ hd hq rfl,roots_mul hp,roots_X_sub_C]
      simp [add_comm]
    · have he : xx z ∉ p.roots := fun e => h ((mem_roots hp).mp e)
      rw [orderAt_of_ne_zero (show vertical p z ≠ 0 from h),Multiset.count_eq_zero.mpr he,
        Nat.cast_zero]

open scoped Classical in
theorem ord_vertical {p : Pol} (hp : p ≠ 0) (z : ℍ) :
    ord (vertical p) z = p.roots.count (xx z) := by
  rw [ord,order_vertical hp,ENat.toNat_natCast]

theorem vertical_ne {p : Pol} (hp : p ≠ 0) : vertical p ≠ 0 := by
  intro e
  have h := order_vertical hp UpperHalfPlane.I
  rw [e,show orderAt (0 : ℍ → ℂ) UpperHalfPlane.I = ⊤ from
    orderAt_eq_top.mpr (by rfl)] at h
  exact ENat.natCast_ne_top _ h.symm

end
end HqqPT.Curve

end

-- Twists.Curve.Balance
section

/-! We test the weighted sum on all sufficiently large symmetric finite sets.
At an omitted point of the parametrisation the choice of a lift is immaterial
because the point is killed by four. -/

namespace HqqPT.Curve

open HqqTwin UpperHalfPlane Finset
open scoped Manifold Classical
noncomputable section

def pick (P : APt) : ℍ :=
  if h : ∃ z, mapPt z = P then Classical.choose h else UpperHalfPlane.I

theorem pick_eq {P : APt} (h : ∃ z, mapPt z = P) : mapPt (pick P) = P := by
  rw [pick,dite_eq_left h]
  exact Classical.choose_spec h

def valPt (f : ℍ → ℂ) (P : APt) : APt := ord f (pick P) • ((4 : ℕ) • P)

def Balanced (f : ℍ → ℂ) : Prop :=
  ∃ T : Finset APt, ∀ S : Finset APt, T ⊆ S → (∀ P ∈ S, -P ∈ S) →
    ∑ P ∈ S, valPt f P = 0

variable {f g : ℍ → ℂ}

theorem valPt_eq_zero {P : APt} (h : (4 : ℕ) • P = 0) (f : ℍ → ℂ) :
    valPt f P = 0 := by rw [valPt,h,nsmul_zero]

theorem valPt_mul (hf : MDiff f) (hg : MDiff g) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) (P : APt) :
    valPt (f*g) P = valPt f P + valPt g P := by
  rw [valPt,valPt,valPt,ord_mul hf hg hf₀ hg₀,add_nsmul]

theorem Balanced.mul (bf : Balanced f) (bg : Balanced g)
    (hf : MDiff f) (hg : MDiff g) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) : Balanced (f*g) := by
  obtain ⟨A,ha⟩ := bf
  obtain ⟨B,hb⟩ := bg
  refine ⟨A ∪ B,fun S hs hn => ?_⟩
  simp_rw [valPt_mul hf hg hf₀ hg₀]
  rw [sum_add_distrib,ha S (union_subset_iff.mp hs).1 hn,hb S (union_subset_iff.mp hs).2 hn, add_zero]

theorem Balanced.cancel (bfg : Balanced (f*g)) (bg : Balanced g)
    (hf : MDiff f) (hg : MDiff g) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) : Balanced f := by
  obtain ⟨A,ha⟩ := bfg
  obtain ⟨B,hb⟩ := bg
  refine ⟨A ∪ B,fun S hs hn => ?_⟩
  have e := ha S (union_subset_iff.mp hs).1 hn
  simp_rw [valPt_mul hf hg hf₀ hg₀] at e
  rwa [sum_add_distrib,hb S (union_subset_iff.mp hs).2 hn,add_zero] at e

theorem balanced_odd (h : ∀ P, (4 : ℕ) • P ≠ 0 → ord f (pick (-P)) = ord f (pick P)) :
    Balanced f := by
  refine ⟨∅,fun S _ hn => ?_⟩
  refine sum_involution (fun P _ => -P) ?_ ?_ hn (fun P _ => neg_neg P)
  · intro P _
    by_cases e : (4 : ℕ) • P = 0
    · rw [valPt_eq_zero e,valPt,nat_neg,e,neg_zero,nsmul_zero,zero_add]
    rw [valPt,valPt,h P e,nat_neg,nat_neg,add_neg_cancel]
  · intro P _ hne he
    have e : P + P = 0 := by simpa only [he] using neg_add_cancel P
    have e' : (4 : ℕ) • P = 0 := by
      rw [show (4 : ℕ) = 2*2 from rfl,mul_smul,two_smul ℕ P,e,nsmul_zero]
    exact hne (valPt_eq_zero e' f)

end
end HqqPT.Curve

end

-- Twists.Curve.Functions
section

/-! Polynomial functions on the affine model and rational functions
represented after multiplication by a nonzero polynomial denominator. -/

namespace HqqPT.Curve
open Polynomial HqqTwin HqqTwin.CM UpperHalfPlane Modular Modular.HqqCM
open scoped Manifold MatrixGroups
noncomputable section

def pf (a b : Pol) (z : ℍ) : ℂ := a.eval (xx z) + yy z * b.eval (xx z)

theorem mdiff_pf (a b : Pol) : MDiff (pf a b) :=
  (mdiff_vertical a).add (mdiff_y.mul (mdiff_vertical b))

theorem pf_zero (a : Pol) : pf a 0 = vertical a := by
  ext z
  simp [pf,vertical]

theorem pf_mul (a b c d : Pol) :
    pf a b * pf c d = pf (a*c+b*d*cubic) (a*d+b*c) := by
  ext z
  simp only [Pi.mul_apply,pf,eval_add,eval_mul,cubic,eval_X,eval_pow,eval_C]
  linear_combination b.eval (xx z) * d.eval (xx z) * (smooth_iff.mp (smooth z))

theorem pf_scale (a b q : Pol) : vertical q * pf a b = pf (q*a) (q*b) := by
  rw [← pf_zero,pf_mul]
  simp

def PolyFun (f : ℍ → ℂ) : Prop := ∃ a b : Pol, f = pf a b

def Frac (f : ℍ → ℂ) : Prop := ∃ d : ℍ → ℂ, PolyFun d ∧ d ≠ 0 ∧ PolyFun (f*d)

variable {f g : ℍ → ℂ}

theorem PolyFun.mdifferentiable (hf : PolyFun f) : MDiff f := by
  obtain ⟨a,b,rfl⟩ := hf
  exact mdiff_pf a b

theorem PolyFun.add (hf : PolyFun f) (hg : PolyFun g) : PolyFun (f+g) := by
  obtain ⟨a,b,rfl⟩ := hf
  obtain ⟨c,d,rfl⟩ := hg
  refine ⟨a+c,b+d,?_⟩
  ext z
  simp only [Pi.add_apply,pf,eval_add]
  ring

theorem PolyFun.sub (hf : PolyFun f) (hg : PolyFun g) : PolyFun (f-g) := by
  obtain ⟨a,b,rfl⟩ := hf
  obtain ⟨c,d,rfl⟩ := hg
  refine ⟨a-c,b-d,?_⟩
  ext z
  simp only [Pi.sub_apply,pf,eval_sub]
  ring

theorem PolyFun.mul (hf : PolyFun f) (hg : PolyFun g) : PolyFun (f*g) := by
  obtain ⟨a,b,rfl⟩ := hf
  obtain ⟨c,d,rfl⟩ := hg
  exact ⟨_,_,pf_mul a b c d⟩

theorem PolyFun.mul_ne (hf : PolyFun f) (hg : PolyFun g)
    (h₀ : f ≠ 0) (h₁ : g ≠ 0) : f*g ≠ 0 := by
  rw [ne_eq,UpperHalfPlane.mul_eq_zero_iff hf.mdifferentiable hg.mdifferentiable]
  exact not_or.mpr ⟨h₀,h₁⟩

theorem PolyFun.const (c : ℂ) : PolyFun fun _ => c :=
  ⟨C c,0,by ext; simp [pf]⟩

theorem PolyFun.frac (hf : PolyFun f) : Frac f :=
  ⟨1,PolyFun.const 1,one_ne_zero,by rwa [mul_one]⟩

theorem Frac.const (c : ℂ) : Frac fun _ => c := (PolyFun.const c).frac

theorem Frac.add (hf : Frac f) (hg : Frac g) : Frac (fun z => f z + g z) := by
  obtain ⟨a,ha,ha₀,hfa⟩ := hf
  obtain ⟨b,hb,hb₀,hgb⟩ := hg
  refine ⟨a*b,ha.mul hb,ha.mul_ne hb ha₀ hb₀,?_⟩
  change PolyFun ((f+g)*(a*b))
  rw [show (f+g)*(a*b) = (f*a)*b + (g*b)*a by ring]
  exact (hfa.mul hb).add (hgb.mul ha)

theorem Frac.sub (hf : Frac f) (hg : Frac g) : Frac (fun z => f z - g z) := by
  obtain ⟨a,ha,ha₀,hfa⟩ := hf
  obtain ⟨b,hb,hb₀,hgb⟩ := hg
  refine ⟨a*b,ha.mul hb,ha.mul_ne hb ha₀ hb₀,?_⟩
  change PolyFun ((f-g)*(a*b))
  rw [show (f-g)*(a*b) = (f*a)*b - (g*b)*a by ring]
  exact (hfa.mul hb).sub (hgb.mul ha)

theorem Frac.mul (hf : Frac f) (hg : Frac g) : Frac (fun z => f z * g z) := by
  obtain ⟨a,ha,ha₀,hfa⟩ := hf
  obtain ⟨b,hb,hb₀,hgb⟩ := hg
  refine ⟨a*b,ha.mul hb,ha.mul_ne hb ha₀ hb₀,?_⟩
  change PolyFun ((f*g)*(a*b))
  rw [mul_mul_mul_comm]
  exact hfa.mul hgb

theorem Frac.pow (hf : Frac f) (n : ℕ) : Frac (fun z => f z ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Frac.const 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Frac.cancel (hfg : Frac (f*g)) (hg : Frac g) (hg₀ : g ≠ 0)
    (hgm : MDiff g) : Frac f := by
  obtain ⟨a,ha,ha₀,hfga⟩ := hfg
  obtain ⟨b,hb,hb₀,hgb⟩ := hg
  have hn : g*b ≠ 0 := by
    rw [ne_eq,UpperHalfPlane.mul_eq_zero_iff hgm hb.mdifferentiable]
    exact not_or.mpr ⟨hg₀,hb₀⟩
  refine ⟨g*b*a,hgb.mul ha,hgb.mul_ne ha hn ha₀,?_⟩
  rw [show f*(g*b*a) = f*g*a*b by ring]
  exact hfga.mul hb

theorem Frac.poly (hf : Frac f) (p : Pol) : Frac fun z => p.eval (f z) := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb => simpa only [eval_add] using ha.add hb
  | monomial n a => simpa only [eval_monomial] using (Frac.const a).mul (hf.pow n)

theorem poly_x : PolyFun xx := ⟨X,0,by ext; simp [pf]⟩
theorem poly_y : PolyFun yy := ⟨0,1,by ext; simp [pf]⟩

theorem frac_j : Frac jInvariant := by
  let t := fun z => cross (twice z)
  have ht : Frac t := by
    have e : t = fun z => (16 : ℂ)⁻¹ * xx z ^ 4 := by
      ext z
      rw [xx_four,inv_mul_cancel_left₀ (by norm_num : (16 : ℂ) ≠ 0)]
    rw [e]
    exact (Frac.const _).mul (poly_x.frac.pow 4)
  let d := fun z => t z ^ 4 * (1 - t z)
  have hd : ∀ z, d z ≠ 0 := fun z =>
    mul_ne_zero (pow_ne_zero 4 (cross_ne_zero _)) (sub_ne_zero.mpr (cross_ne_one _).symm)
  have hm : MDiff d := by
    have e : AllQ 32 t := by
      have eq : t = fun z => u z ^ 4 := funext fun z => (u_four z).symm
      rw [eq]
      exact (allQ_uv (dvd_refl 32)).1.pow 4
    exact ((e.pow 4).mul ((AllQ.const 32 1).sub e)).expand.mdifferentiable
  apply Frac.cancel (g := d) _ ((ht.pow 4).mul ((Frac.const 1).sub ht))
    (fun e => hd UpperHalfPlane.I (congrFun e _)) hm
  have e : jInvariant * d = fun z => 16*(t z ^ 2 - 16*t z + 16)^3 := by
    ext z
    rw [Pi.mul_apply,j_twice_cross,div_mul_cancel₀ _ (hd z)]
  rw [e]
  exact (Frac.const 16).mul ((((ht.pow 2).sub ((Frac.const 16).mul ht)).add (Frac.const 16)).pow 3)

theorem Frac.invariant {N : ℕ} [NeZero N] (hf : Expand N f)
    (hi : ∀ γ : SL(2,ℤ), ∀ z : ℍ, f (γ • z) = f z) : Frac f := by
  obtain ⟨p,hp⟩ := hf.invariant hi
  rw [show f = fun z => p.eval (jInvariant z) from funext hp]
  exact frac_j.poly p

end
end HqqPT.Curve

end

-- Twists.Curve.Lines
section

/-! Counting all three intersections of a nonvertical line, including
tangency, in the affine Weierstrass group. -/

namespace HqqPT.Curve

open Polynomial HqqTwin WeierstrassCurve Affine
noncomputable section

open scoped Classical in
def linePt (l : Pol) (x : ℂ) : APt :=
  if h : A.Nonsingular x (-l.eval x) then .some _ _ h else 0

def lineNorm (l : Pol) : Pol := cubic-l^2

theorem lineNorm_eval (l : Pol) (x : ℂ) :
    (lineNorm l).eval x = x^3 + 4*x - (l.eval x)^2 := by
  simp [lineNorm,cubic]

theorem lineNorm_monic {l : Pol} (hl : l.natDegree ≤ 1) : (lineNorm l).Monic := by
  have he : (l^2).natDegree < 3 := by rw [natDegree_pow]; omega
  have hd : (lineNorm l).natDegree = 3 := by
    rw [lineNorm,natDegree_sub_eq_left_of_natDegree_lt,cubic_degree]
    rwa [cubic_degree]
  rw [Monic,leadingCoeff,hd,lineNorm,coeff_sub,coeff_eq_zero_of_natDegree_lt he]
  simp [cubic]

theorem lineNorm_deg {l : Pol} (hl : l.natDegree ≤ 1) :
    (lineNorm l).natDegree = 3 := by
  rw [lineNorm,natDegree_sub_eq_left_of_natDegree_lt,cubic_degree]
  rw [natDegree_pow,cubic_degree]
  omega

private theorem as_line {l : Pol} (hl : l.natDegree ≤ 1) :
    ∃ m d : ℂ, ∀ x : ℂ, l.eval x = m*x+d := by
  have eq : l = C (l.coeff 1)*X + C (l.coeff 0) := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  refine ⟨l.coeff 1,l.coeff 0,fun x => ?_⟩
  conv_lhs => rw [eq]
  simp

private theorem line_slope {m d x y z : ℂ}
    (h : ∀ t : ℂ, t^3+4*t-(m*t+d)^2 = (t-x)*(t-y)*(t-z))
    (he : x = y) : -(m*x+d) ≠ A.negY x (-(m*x+d)) ∧
      A.slope x x (-(m*x+d)) (-(m*x+d)) = -m := by
  subst y
  have e : 3*x^2+4 = 2*m*(m*x+d) := by
    linear_combination (h (x+1) - h (x-1))/2
  have hn : m*x+d ≠ 0 := by
    intro e₀
    have hx := h x
    rw [e₀] at e hx
    have hz : x = 0 := by linear_combination (3*hx-x*e)/8
    rw [hz] at e
    norm_num at e
  have hy : -(m*x+d) ≠ A.negY x (-(m*x+d)) := by
    rw [Sum.neg_y,neg_neg]
    intro hc
    apply hn
    linear_combination -hc/2
  refine ⟨hy,?_⟩
  rw [slope_of_Y_ne rfl hy]
  apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
  simp [model_eq,negY]
  linear_combination e

private theorem add_line {m d x y z : ℂ}
    (h : ∀ t : ℂ, t^3+4*t-(m*t+d)^2 = (t-x)*(t-y)*(t-z))
    (hx : A.Nonsingular x (-(m*x+d))) (hy : A.Nonsingular y (-(m*y+d)))
    (hz : A.Nonsingular z (-(m*z+d))) :
    (Point.some x _ hx : APt) + Point.some y _ hy = -Point.some z _ hz := by
  have hs : m^2-x-y = z := by linear_combination -(h 1 + h (-1) - 2*h 0)/2
  by_cases he : x = y
  · obtain ⟨hne,hm⟩ := line_slope h he
    subst y
    rw [Point.add_self_of_Y_ne hne,Point.neg_some,Point.some.injEq,hm]
    simp only [addX,addY,negAddY,model_eq,negY,zero_mul,add_zero,sub_zero,neg_sq,hs]
    constructor <;> first | trivial | ring
  · have hm : A.slope x y (-(m*x+d)) (-(m*y+d)) = -m := by
      rw [slope_of_X_ne he]
      have hn := sub_ne_zero.mpr he
      field_simp
      ring
    rw [Point.add_of_X_ne he,Point.neg_some,Point.some.injEq,hm]
    simp only [addX,addY,negAddY,model_eq,negY,zero_mul,add_zero,sub_zero,neg_sq,hs]
    constructor <;> first | trivial | ring

private theorem three {s : Multiset ℂ} (h : s.card = 3) :
    ∃ x y z : ℂ, s = x ::ₘ y ::ₘ z ::ₘ 0 := by
  have split (a : Multiset ℂ) (ha : a ≠ 0) : ∃ x b, a = x ::ₘ b := by
    induction a using Multiset.induction_on with
    | empty => exact (ha rfl).elim
    | cons x b _ => exact ⟨x,b,rfl⟩
  obtain ⟨x,s,rfl⟩ := split s (by intro e; simp [e] at h)
  obtain ⟨y,s,rfl⟩ := split s (by intro e; simp [e] at h)
  obtain ⟨z,s,rfl⟩ := split s (by intro e; simp [e] at h)
  have hs : s = 0 := Multiset.card_eq_zero.mp (by simpa using h)
  exact ⟨x,y,z,by rw [hs]⟩

theorem line_sum {l : Pol} (hl : l.natDegree ≤ 1) :
    ((lineNorm l).roots.map (linePt l)).sum = 0 := by
  have hs := IsAlgClosed.splits (lineNorm l)
  obtain ⟨x,y,z,he⟩ := three (s := (lineNorm l).roots) (by
    rw [← hs.natDegree_eq_card_roots,lineNorm_deg hl])
  have hf := hs.eq_prod_roots_of_monic (lineNorm_monic hl)
  rw [he] at hf
  obtain ⟨m,d,hmd⟩ := as_line hl
  have h (t : ℂ) : t^3+4*t-(m*t+d)^2 = (t-x)*(t-y)*(t-z) := by
    rw [← hmd,← lineNorm_eval,hf]
    simp [mul_assoc]
  have hn (t : ℂ) (ht : t = x ∨ t = y ∨ t = z) : A.Nonsingular t (-(m*t+d)) := by
    rw [smooth_iff,neg_sq]
    have e := h t
    rcases ht with rfl | rfl | rfl <;> simp at e <;> linear_combination -e
  have e := add_line h (hn x (by simp)) (hn y (by simp)) (hn z (by simp))
  rw [he]
  simp only [Multiset.map_cons,Multiset.map_zero,Multiset.sum_cons,Multiset.sum_zero,add_zero]
  have hp (t : ℂ) (ht : t = x ∨ t = y ∨ t = z) :
      linePt l t = .some t _ (hn t ht) := by
    have hh : A.Nonsingular t (-l.eval t) := by rw [hmd]; exact hn t ht
    rw [linePt,dite_eq_left hh,Point.some.injEq]
    exact ⟨rfl,congrArg Neg.neg (hmd t)⟩
  rw [hp x (by simp),hp y (by simp),hp z (by simp),← add_assoc,e,neg_add_cancel]

end
end HqqPT.Curve

end

-- Twists.Curve.Divisor
section

/-! Abel's relation on the affine cubic. Vertical lines cancel by inversion.
For the other lines the three roots are counted with their full multiplicity,
also at tangencies. Polynomial reduction and clearing denominators then
give the result for all rational functions holomorphic on the open curve. -/

namespace HqqPT.Curve
open Finset Polynomial HqqTwin UpperHalfPlane WeierstrassCurve Affine
open scoped Classical Manifold
noncomputable section

theorem balanced_vertical {a : Pol} (ha : a ≠ 0) : Balanced (vertical a) := by
  apply balanced_odd
  intro P hp
  have hn : (4 : ℕ) • (-P) ≠ 0 := by rw [nat_neg]; exact neg_ne_zero.mpr hp
  have e := (pick_eq (cover (-P) hn)).trans (congrArg Neg.neg (pick_eq (cover P hp))).symm
  rw [xx_eq,xx_eq,Point.neg_some,Point.some.injEq] at e
  rw [ord_vertical ha,ord_vertical ha,e.1]

private theorem line_product (l : Pol) :
    pf l 1 * pf (-l) 1 = vertical (lineNorm l) := by
  rw [pf_mul,← pf_zero,lineNorm]
  congr 1 <;> ring

private theorem line_ne {l : Pol} (hl : l.natDegree ≤ 1) : pf l 1 ≠ 0 := by
  intro e
  apply vertical_ne (lineNorm_monic hl).ne_zero
  rw [← line_product,e,zero_mul]

private theorem line_order {l : Pol} (hl : l.natDegree ≤ 1) (z : ℍ)
    (hz : pf l 1 z = 0) :
    ord (pf l 1) z = (lineNorm l).roots.count (xx z) := by
  have hn : pf (-l) 1 z ≠ 0 := by
    intro e
    simp only [pf,eval_one,eval_neg,mul_one] at hz e
    apply yy_ne z
    linear_combination (hz+e)/2
  have eq := order_congr_unit (mdiff_pf l 1) (mdiff_pf (-l) 1) hn
  rw [line_product] at eq
  rw [← ord_vertical (lineNorm_monic hl).ne_zero,ord,ord,eq]

private theorem on_line {l : Pol} (hl : l.natDegree ≤ 1) {x : ℂ}
    (hx : x ∈ (lineNorm l).roots) : A.Nonsingular x (-l.eval x) := by
  have h := (mem_roots (lineNorm_monic hl).ne_zero).mp hx
  rw [IsRoot.def,lineNorm_eval] at h
  rw [smooth_iff,neg_sq]
  exact (sub_eq_zero.mp h).symm

private theorem line_some {l : Pol} (hl : l.natDegree ≤ 1) {x : ℂ}
    (hx : x ∈ (lineNorm l).roots) :
    linePt l x = .some x _ (on_line hl hx) := by
  rw [linePt,dite_eq_left (on_line hl hx)]

private theorem line_support {l : Pol} (hl : l.natDegree ≤ 1) (P : APt)
    (hn : valPt (pf l 1) P ≠ 0) :
    P ∈ (lineNorm l).roots.toFinset.image (linePt l) := by
  have hp : (4 : ℕ) • P ≠ 0 := fun e => hn (valPt_eq_zero e _)
  have e := pick_eq (cover P hp)
  have hz : pf l 1 (pick P) = 0 := by
    by_contra he
    exact hn (by simp [valPt,ord_of_ne he])
  have hx : xx (pick P) ∈ (lineNorm l).roots := by
    rw [mem_roots (lineNorm_monic hl).ne_zero,IsRoot.def]
    change vertical (lineNorm l) (pick P) = 0
    rw [← line_product,Pi.mul_apply,hz,zero_mul]
  refine mem_image.mpr ⟨_,Multiset.mem_toFinset.mpr hx,?_⟩
  apply Eq.trans _ e
  rw [line_some hl hx,xx_eq,Point.some.injEq]
  simp only [pf,eval_one,mul_one] at hz
  exact ⟨rfl,by linear_combination -hz⟩

private theorem line_value {l : Pol} (hl : l.natDegree ≤ 1) {x : ℂ}
    (hx : x ∈ (lineNorm l).roots) :
    valPt (pf l 1) (linePt l x) =
      (lineNorm l).roots.count x • ((4 : ℕ) • linePt l x) := by
  by_cases hp : (4 : ℕ) • linePt l x = 0
  · rw [valPt_eq_zero hp,hp,nsmul_zero]
  have h := (pick_eq (cover _ hp)).trans (line_some hl hx)
  rw [xx_eq,Point.some.injEq] at h
  have hz : pf l 1 (pick (linePt l x)) = 0 := by simp [pf,h.1,h.2]
  rw [valPt,line_order hl _ hz,h.1]

private theorem sum_count (s : Multiset ℂ) (S : Finset ℂ) (f : ℂ → APt)
    (hS : ∀ x ∈ s, x ∈ S) :
    ∑ x ∈ S, s.count x • ((4 : ℕ) • f x) = (4 : ℕ) • (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hS a (by simp)
    have hs : ∀ x ∈ s, x ∈ S := fun x hx => hS x (by simp [hx])
    have hc (x : ℂ) : (a ::ₘ s).count x • ((4 : ℕ) • f x) =
        (if x = a then (4 : ℕ) • f x else 0) + s.count x • ((4 : ℕ) • f x) := by
      by_cases he : x = a
      · subst x
        simp [add_nsmul,add_comm]
      simp [he]
    simp_rw [hc]
    rw [sum_add_distrib,ih hs,Multiset.map_cons,Multiset.sum_cons,nsmul_add]
    simp [ha]

theorem balanced_line {l : Pol} (hl : l.natDegree ≤ 1) : Balanced (pf l 1) := by
  let T := (lineNorm l).roots.toFinset
  have hi : Set.InjOn (linePt l) (T : Set ℂ) := by
    intro x hx y hy he
    rw [line_some hl (Multiset.mem_toFinset.mp hx),
      line_some hl (Multiset.mem_toFinset.mp hy),Point.some.injEq] at he
    exact he.1
  refine ⟨T.image (linePt l),fun S hs _ => ?_⟩
  rw [← sum_subset hs (fun P _ hp => by
    by_contra hn
    exact hp (line_support hl P hn)),sum_image hi]
  calc
    _ = ∑ x ∈ T, (lineNorm l).roots.count x • ((4 : ℕ) • linePt l x) :=
      sum_congr rfl fun x hx => line_value hl (Multiset.mem_toFinset.mp hx)
    _ = (4 : ℕ) • ((lineNorm l).roots.map (linePt l)).sum :=
      sum_count _ _ _ (fun x hx => Multiset.mem_toFinset.mpr hx)
    _ = 0 := by rw [line_sum hl,nsmul_zero]

theorem balanced_pf (a b : Pol) : pf a b ≠ 0 → Balanced (pf a b) := by
  apply polynomial_reduction (fun r s => pf r s ≠ 0 → Balanced (pf r s)) _ _ _ a b
  · intro p hp
    rw [pf_zero] at hp ⊢
    apply balanced_vertical
    rintro rfl
    exact hp (by ext; simp [vertical])
  · intro a b q hq ih h
    rw [← pf_scale] at h ⊢
    have h₀ : pf a b ≠ 0 := by
      intro e
      exact h (by rw [e,mul_zero])
    exact (balanced_vertical hq).mul (ih h₀) (mdiff_vertical q) (mdiff_pf _ _) (vertical_ne hq) h₀
  · intro a b l hl ih hf
    have e : pf a b * pf l 1 = pf (a*l+b*cubic) (a+b*l) := by rw [pf_mul]; simp
    rw [← e] at ih
    have hn : pf a b * pf l 1 ≠ 0 :=
      PolyFun.mul_ne ⟨a,b,rfl⟩ ⟨l,1,rfl⟩ hf (line_ne hl)
    exact (ih hn).cancel (balanced_line hl) (mdiff_pf _ _) (mdiff_pf _ _) hf (line_ne hl)

theorem PolyFun.balanced {f : ℍ → ℂ} (hf : PolyFun f) (h₀ : f ≠ 0) : Balanced f := by
  obtain ⟨a,b,rfl⟩ := hf
  exact balanced_pf _ _ h₀

theorem Frac.balanced {f : ℍ → ℂ} (hf : Frac f) (hm : MDiff f) (h₀ : f ≠ 0) :
    Balanced f := by
  obtain ⟨d,hd,hd₀,h⟩ := hf
  have hn : f*d ≠ 0 := by
    rw [ne_eq,UpperHalfPlane.mul_eq_zero_iff hm hd.mdifferentiable]
    exact not_or.mpr ⟨h₀,hd₀⟩
  exact (h.balanced hn).cancel (hd.balanced hd₀) hm hd.mdifferentiable h₀ hd₀

end
end HqqPT.Curve

end

-- Twists.Curve.Norm
section

/-! An invariant polynomial in a scalar parameter. Specialising the parameter
to the separating coordinate removes every term except the product over
the desired sheets, with one common nonzero denominator. -/

namespace HqqPT.Curve
open UpperHalfPlane HqqTwin Finset Polynomial
open scoped Classical MatrixGroups Manifold
noncomputable section

variable {N : ℕ} [NeZero N] {f L : ℍ → ℂ}

def family (N m : ℕ) [NeZero N] (f L : ℍ → ℂ) (z : ℍ) : ℂ[X] :=
  ∑ S ∈ powersetCard m (univ : Finset (Sheets N)),
    C (∏ i ∈ S, sheet f i z) * ∏ i ∈ univ \ S, (X-C (sheet L i z))

theorem family_eval (N m : ℕ) [NeZero N] (f L : ℍ → ℂ) (z : ℍ) (t : ℂ) :
    (family N m f L z).eval t =
    ∑ S ∈ powersetCard m (univ : Finset (Sheets N)),
      (∏ i ∈ S, sheet f i z) * ∏ i ∈ univ \ S, (t-sheet L i z) := by
  simp [family,eval_finsetSum,eval_prod]

theorem family_degree (N m : ℕ) [NeZero N] (f L : ℍ → ℂ) (z : ℍ) :
    (family N m f L z).natDegree ≤ Fintype.card (Sheets N) := by
  have hprod (S : Finset (Sheets N)) :
      (∏ i ∈ S, (X-C (sheet L i z))).natDegree ≤ S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi,card_insert_of_notMem hi]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      omega
  unfold family
  apply natDegree_sum_le_of_forall_le
  intro S _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add]
  exact (hprod _).trans (card_le_univ _)

theorem family_invariant (m : ℕ) (hf : Periodic N f) (hl : Periodic N L) (t : ℂ)
    (γ : SL(2,ℤ)) (z : ℍ) : (family N m f L (γ • z)).eval t = (family N m f L z).eval t := by
  rw [family_eval,family_eval]
  let e := Equiv.mulRight (γ : Sheets N)
  refine sum_equiv e.finsetCongr (by simp) ?_
  intro S _
  apply congrArg₂ (· * ·)
  · exact prod_equiv e (by simp) (fun i _ => hf.sheet_smul i γ z)
  · exact prod_equiv e (by simp) (fun i _ => congrArg (t - ·) (hl.sheet_smul i γ z))

theorem family_series (m : ℕ) (hfq : AllQ N f) (hlq : AllQ N L) (t : ℂ) :
    AllQ N (fun z => (family N m f L z).eval t) := by
  simp_rw [family_eval]
  apply AllQ.sum
  intro S _
  apply AllQ.mul
  · exact AllQ.prod S (fun i _ => hfq.smul (lift i))
  · exact AllQ.prod (univ \ S) fun i _ => (AllQ.const N t).sub (hlq.smul (lift i))

theorem prod_eval {ι : Type*} (S : Finset ι) (F : ι → ℍ → ℂ) (z : ℍ) :
    (∏ i ∈ S, F i) z = ∏ i ∈ S, F i z := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi,Pi.mul_apply,ih]

theorem family_at (B : Finset (Sheets N)) (h : ∀ i ∈ B, sheet L i = L) (f : ℍ → ℂ) :
    (fun z => (family N B.card f L z).eval (L z)) =
      (∏ i ∈ B, sheet f i) * ∏ i ∈ univ \ B, (L - sheet L i) := by
  ext z
  rw [family_eval,Pi.mul_apply,prod_eval,prod_eval]
  simp only [Pi.sub_apply]
  refine sum_eq_single_of_mem B (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩) ?_
  intro S hs hne
  have hn : ¬ B ⊆ S := fun e => hne
    (eq_of_subset_of_card_le e (mem_powersetCard.mp hs).2.le).symm
  obtain ⟨i,hi,hi'⟩ := not_subset.mp hn
  apply mul_eq_zero_of_right
  apply prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _,hi'⟩)
  rw [h i hi,sub_self]

end
end HqqPT.Curve

end

-- Twists.Curve.Interpolation
section

/-! Substituting a rational function into a bounded degree polynomial
family. Divided differences use only scalar nodes and never divide by a
function which might vanish at some points. -/

namespace HqqPT.Curve
open Polynomial UpperHalfPlane Finset
open scoped Classical Manifold
noncomputable section

private theorem frac_difference {f g : ℍ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hf : Frac f) (he : ∀ z, f z = a*g z) : Frac g := by
  have h : g = fun z => a⁻¹ * f z := by
    ext z
    rw [he,inv_mul_cancel_left₀ ha]
  rw [h]
  exact (Frac.const _).mul hf

theorem interpolate {L : ℍ → ℂ} (hL : Frac L) (p : ℍ → Pol)
    (d : ℕ) (hd : ∀ z, (p z).natDegree ≤ d) (bad : Finset ℂ)
    (hf : ∀ t ∉ bad, Frac (fun z => (p z).eval t)) :
    Frac (fun z => (p z).eval (L z)) := by
  induction d generalizing p bad with
  | zero =>
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    have h : (fun z => (p z).eval (L z)) = fun z => (p z).eval t := by
      ext z
      have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd z))
      conv_lhs => rw [e,eval_C]
      conv_rhs => rw [e,eval_C]
    rw [h]
    exact hf t ht
  | succ d ih =>
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset bad
    have hv (z : ℍ) : X-C t ∣ p z - C ((p z).eval t) := by
      rw [dvd_iff_isRoot,IsRoot.def]
      simp
    choose q hq using hv
    have he (z : ℍ) (s : ℂ) : (p z).eval s - (p z).eval t = (s-t)*(q z).eval s := by
      simpa using congrArg (fun r : Pol => r.eval s) (hq z)
    have hqd (z : ℍ) : (q z).natDegree ≤ d := by
      by_cases h : q z = 0
      · simp [h]
      have e := natDegree_sub_le (p z) (C ((p z).eval t))
      rw [hq,natDegree_mul (X_sub_C_ne_zero _) h,natDegree_X_sub_C,natDegree_C] at e
      have := hd z
      omega
    have hqf (s : ℂ) (hs : s ∉ insert t bad) : Frac (fun z => (q z).eval s) := by
      obtain ⟨hne,hb⟩ := not_or.mp (mt mem_insert.mpr hs)
      exact frac_difference (sub_ne_zero.mpr hne) ((hf s hb).sub (hf t ht)) (fun z => he z s)
    have e : (fun z => (p z).eval (L z)) =
        fun z => (p z).eval t + (L z-t)*(q z).eval (L z) := by
      ext z
      linear_combination he z (L z)
    rw [e]
    exact (hf t ht).add ((hL.sub (Frac.const t)).mul (ih q hqd (insert t bad) hqf))

variable {N : ℕ} [NeZero N] {f L : ℍ → ℂ}

private theorem family_frac (hf : Periodic N f) (hl : Periodic N L)
    (hfq : AllQ N f) (hlq : AllQ N L) (hr : Frac L) :
    Frac (fun z => (family N (branches N).card f L z).eval (L z)) := by
  refine interpolate hr _ _ (family_degree N (branches N).card f L) ∅ ?_
  intro t _
  exact Frac.invariant (family_series _ hfq hlq t).expand (family_invariant _ hf hl t)

private def common (N : ℕ) [NeZero N] (L : ℍ → ℂ) : ℍ → ℂ :=
  ∏ i ∈ univ \ branches N, (L - sheet L i)

private theorem family_specialize (c : ℂ) (f : ℍ → ℂ) :
    (fun z => (family N (branches N).card f (lin c) z).eval (lin c z)) =
      branchProduct N f * common N (lin c) := by
  refine family_at (branches N) ?_ f
  intro i hi
  ext z
  obtain ⟨hx,hy⟩ := xy_iff.mp (mem_branches.mp hi z)
  rw [sheet,lin,lin,hx,hy]

theorem frac_branch (hN : 32 ∣ N) (hf : Periodic N f) (hq : AllQ N f) :
    Frac (branchProduct N f) := by
  obtain ⟨c,hc⟩ := separating N
  have hq' : AllQ N (lin c) := (allQ_x hN).add ((AllQ.const _ c).mul (allQ_y hN))
  have hr : Frac (lin c) := poly_x.frac.add ((Frac.const c).mul poly_y.frac)
  have hm := hq'.expand.mdifferentiable
  have hn (i : Sheets N) : MDiff (lin c - sheet (lin c) i) := hm.sub (hm.comp_smul (lift i))
  have hd : common N (lin c) ≠ 0 :=
    mdiff_prod_ne _ (fun i _ => hn i) (fun i hi => hc i (mem_sdiff.mp hi).2)
  have ha := family_frac hf (periodic_lin hN c) hq hq' hr
  have hb := family_frac (f := 1) (fun _ _ _ => rfl : Periodic N 1) (periodic_lin hN c)
    (AllQ.const N 1) hq' hr
  rw [family_specialize] at ha hb
  have e : branchProduct N 1 = 1 := prod_eq_one fun _ _ => rfl
  rw [e,one_mul] at hb
  exact ha.cancel hb hd (MDifferentiable.prod (fun i _ => hn i))

end
end HqqPT.Curve

end

-- Twists.Curve.Fibres
section

/-! Separation of level-32 orbits, including the fibres over j = 0 and 1728. -/
namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM HqqTwin.HalfPeriod
open Matrix Modular Modular.HqqCM WeierstrassCurve Affine
open scoped MatrixGroups
noncomputable section

variable {z w : ℍ}

theorem mapPt_iff : mapPt z = mapPt w ↔ u z = u w ∧ v z = v w := by
  constructor
  · intro h
    rw [mapPt_some,mapPt_some,Point.some.injEq] at h
    have he := mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h.1
    have e := h.2
    rw [he] at e
    have hd : 1+u w^2 ≠ 0 := by rw [u_sq]; exact R_den _
    exact ⟨he,mul_left_cancel₀ two_ne_zero (mul_right_cancel₀ hd e)⟩
  · rintro ⟨h₁,h₂⟩
    rw [mapPt,mapPt,h₁,h₂]

private theorem scaled_halves (h : cross z = cross w) {d : ℂ} (hd : d = diff w/diff z) :
    a w = d*a z ∧ b w = d*b z := by
  have hk : (2*(Real.pi : ℂ))^2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  have he := (eq_div_iff (diff_ne z)).mp hd
  rw [diff,diff,← mul_div_assoc] at he
  have he' := (div_left_inj₀ hk).mp he
  have t (y : ℍ) : 3*b y = -(1+cross y)*(a y-b y) := by
    have e : cross y*(a y-b y) = c y-b y := div_mul_cancel₀ _ (sub_ne_zero.mpr (root_data y).ab)
    linear_combination (root_data y).sum + e
  have hb : b w = d*b z := by
    have tj := t z
    rw [h] at tj
    linear_combination (t w - d*tj + (1+cross w)*he')/3
  exact ⟨by linear_combination hb - he',hb⟩

private theorem fix_even (γ : SL(2,ℤ)) (i : Vec) (hi : i ≠ 0) (hn : -i = i)
    (he : torsionValue 4 i (γ • z) = denom γ z ^ 2 * torsionValue 4 i z) :
    red 4 γ *ᵥ i = i := by
  have hv : red 4 γ *ᵥ i ≠ 0 := by
    intro h
    have hi' := congrArg (fun j : Vec => red 4 (γ⁻¹ : SL(2,ℤ)) *ᵥ j) h
    rw [mulVec_mulVec,← map_mul,← sl_mul,inv_mul_cancel,mulVec_zero] at hi'
    change red 4 (1 : IM) *ᵥ i = 0 at hi'
    rw [map_one,one_mulVec] at hi'
    exact hi hi'
  have ht : torsionValue 4 (red 4 γ *ᵥ i) (γ • z) = torsionValue 4 i (γ • z) :=
    (torsionValue_smul γ i z).trans he.symm
  rcases (torsionValue_eq_iff hv hi).mp ht with e | e
  · exact e
  · exact e.trans hn

private theorem two_dvd {n : ℤ} (h : (n : ZMod 4)*2 = 0) : 2 ∣ n := by
  have he : ((n*2 : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  norm_num at hd
  omega

theorem cross_fibre (h : cross z = cross w) :
    ∃ γ : SL(2,ℤ), γ • z = w ∧ (2 : ℤ) ∣ γ 0 1 ∧ (2 : ℤ) ∣ γ 1 0 := by
  obtain ⟨γ,rfl,hd⟩ := cross_match h
  obtain ⟨ha,hb⟩ := scaled_halves h hd
  obtain ⟨h₁,h₂,_⟩ := level_four z
  obtain ⟨h₁',h₂',_⟩ := level_four (γ • z)
  have ea := fix_even (z := z) γ ![0,2] (by decide) (by decide)
    (by rw [h₁',h₁,ha,mul_div_assoc])
  have eb := fix_even (z := z) γ ![2,0] (by decide) (by decide)
    (by rw [h₂',h₂,hb,mul_div_assoc])
  refine ⟨γ,rfl,two_dvd ?_,two_dvd ?_⟩
  · simpa [mulVec,dotProduct,Fin.sum_univ_two] using congrFun ea 0
  · simpa [mulVec,dotProduct,Fin.sum_univ_two] using congrFun eb 1

private theorem four_dvd (γ : SL(2,ℤ)) (ht : (2 : ℤ) ∣ γ 0 1)
    (hb : (2 : ℤ) ∣ γ 1 0) (hs : R (γ • z) = R z) : (4 : ℤ) ∣ γ 1 0 := by
  by_contra hn
  have ho : ¬(2 : ℤ) ∣ γ 0 0 := by
    intro h
    have e := γ.det_coe
    rw [det_fin_two] at e
    have hd := dvd_sub (dvd_mul_of_dvd_left h (γ 1 1)) (dvd_mul_of_dvd_right hb (γ 0 1))
    rw [e] at hd
    exact (by decide : ¬(2 : ℤ) ∣ 1) hd
  have he := R_invariant (lower 2 * γ)
    (by
      change (4 : ℤ) ∣ ((lower 2 : IM) * (γ : IM)) 1 0
      simp [lower,Matrix.mul_apply,Fin.sum_univ_two]
      omega)
    (by
      change (2 : ℤ) ∣ ((lower 2 : IM) * (γ : IM)) 0 1
      simpa [lower,Matrix.mul_apply,Fin.sum_univ_two] using ht) z
  rw [mul_smul,R_lower_two,hs] at he
  apply R_ne_zero z
  linear_combination -he/2

private theorem descend_twice (γ : SL(2,ℤ)) (hg : γ • twice z = twice w)
    (h : (2 : ℤ) ∣ γ 0 1) :
    ∃ δ : SL(2,ℤ), δ • z = w ∧ δ 1 0 = 2*γ 1 0 := by
  obtain ⟨t,ht⟩ := h
  have hd := γ.det_coe
  rw [det_fin_two,ht] at hd
  let δ : SL(2,ℤ) := ⟨!![γ 0 0,t;2*γ 1 0,γ 1 1], by
    simp [det_fin_two]
    linear_combination hd⟩
  refine ⟨δ,?_,rfl⟩
  apply UpperHalfPlane.ext
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  have he := congrArg UpperHalfPlane.coe hg
  rw [coe_specialLinearGroup_apply,twice_coe,twice_coe] at he
  rw [← he,coe_specialLinearGroup_apply,ht,← mul_div_assoc]
  simp [δ]
  congr 1 <;> ring

theorem mapPt_fibres : mapPt z = mapPt w ↔
    ∃ γ : SL(2,ℤ), (32 : ℤ) ∣ γ 1 0 ∧ γ • z = w := by
  constructor
  · intro h
    obtain ⟨hu,hv⟩ := mapPt_iff.mp h
    have h₁ : R (twice z) = R (twice w) := by rw [← u_sq,← u_sq,hu]
    change u (twice z) = u (twice w) at hv
    have h₂ : R (twice (twice z)) = R (twice (twice w)) := by rw [← u_sq,← u_sq,hv]
    have h₃ : R (twice (twice (twice z))) = R (twice (twice (twice w))) := by
      unfold u Chain.half at hv
      rw [h₂] at hv
      exact mul_right_cancel₀ (R_den _) ((div_left_inj₀ (by norm_num : (2:ℂ) ≠ 0)).mp hv)
    obtain ⟨γ,hg,ht,hb⟩ := cross_fibre (z := twice z) (w := twice w)
      (by rw [← R_sq,← R_sq,h₁])
    have h₄ := four_dvd γ ht hb (z := twice z) (by rw [hg,h₁])
    obtain ⟨m,hm⟩ := hb
    obtain ⟨δ,hδ,ht',he⟩ := twice_sl γ hm
    have e : δ • twice (twice z) = twice (twice w) := by rw [← he,hg]
    have h₈ := four_dvd δ ht' (by omega) (z := twice (twice z)) (by rw [e,h₂])
    obtain ⟨n,hn⟩ : (2 : ℤ) ∣ δ 1 0 := by omega
    obtain ⟨ε,hε,ht'',he'⟩ := twice_sl δ hn
    have h₁₆ := four_dvd ε ht'' (by omega) (z := twice (twice (twice z)))
      (by rw [← he',e,h₃])
    obtain ⟨M,hM,hc⟩ := descend_twice γ hg ht
    exact ⟨M,by omega,hM⟩
  · rintro ⟨γ,hγ,rfl⟩
    exact (mapPt_invariant γ hγ z).symm

end
end HqqPT.Curve

end

-- Twists.Curve.Transfer
section

/-! Counting the sheets above a point of X₀(32). We keep the common
multiplicity as the cardinality of the ineffective kernel, avoiding any
choice of signs of representatives. -/

namespace HqqPT.Curve
open UpperHalfPlane HqqTwin HqqTwin.CM Modular Modular.HqqCM Filter Topology Finset
open scoped Classical MatrixGroups Manifold
noncomputable section

theorem branch_fixed (γ : SL(2,ℤ)) (z : ℍ) (hz : γ • z = z)
    (h : ∀ w, mapPt (γ • w) = mapPt w) : ∀ w : ℍ, γ • w = w := by
  let d (w : ℍ) : ℂ := (γ • w : ℍ) - (w : ℂ)
  have hd : MDiff d :=
    (UpperHalfPlane.mdifferentiable_coe.comp_smul γ).sub UpperHalfPlane.mdifferentiable_coe
  have e : d = 0 := by
    by_contra hn
    apply order_finite hd hn z
    rw [orderAt_eq_top]
    obtain ⟨S,hS,hi⟩ := xx_injOn z
    have hg : Continuous (fun w : ℍ => γ • w) :=
      (mdifferentiable_smul (g := γ) (by simp)).continuous
    have hv : ∀ᶠ t in 𝓝 z, γ • t ∈ S :=
      hg.continuousAt (by simpa [hz] using hS)
    filter_upwards [hS,hv] with t ht ht'
    exact sub_eq_zero.mpr (congrArg UpperHalfPlane.coe (hi ht' ht (xy_iff.mp (h _)).1))
  exact fun w => UpperHalfPlane.ext (sub_eq_zero.mp (congrFun e w))

def ineffective (N : ℕ) [NeZero N] : Finset (Sheets N) :=
  univ.filter fun i => ∃ γ : SL(2,ℤ), (γ : Sheets N) = i ∧ ∀ z : ℍ, γ • z = z

variable {N : ℕ} [NeZero N] {z w : ℍ}

theorem ineffective_ne (N : ℕ) [NeZero N] : (ineffective N).card ≠ 0 := by
  apply card_ne_zero.mpr
  exact ⟨1,mem_filter.mpr ⟨mem_univ _,1,(red_eq _).mp (map_one (red N)),one_smul _⟩⟩

private theorem related (hN : 32 ∣ N) (δ : SL(2,ℤ))
    (hδ : ∀ y, mapPt (δ • y) = mapPt y) (z : ℍ) (i : Sheets N) :
    i ∈ branches N ∧ SameLevel N (lift i • z) (δ • z) ↔
    i * (δ : Sheets N)⁻¹ ∈ ineffective N := by
  rw [sameLevel_iff,mem_branches,ineffective,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨hi,γ,hγ,he⟩
    refine ⟨γ * lift i * δ⁻¹,by rw [sl_mul_mod,sl_mul_mod,sl_inv_mod,hγ,red_lift,one_mul],
      branch_fixed _ (δ • z) ?_ ?_⟩
    · rw [mul_smul,inv_smul_smul,mul_smul,he]
    · intro y
      rw [mul_smul,mul_smul,periodic_map hN γ ((red_eq _).mpr hγ),hi]
      simpa using (hδ (δ⁻¹ • y)).symm
  · rintro ⟨ε,hε,he⟩
    have h : ((ε*δ : SL(2,ℤ)) : Sheets N) = (lift i : Sheets N) := by
      rw [sl_mul_mod,hε,red_lift,inv_mul_cancel_right]
    constructor
    · intro y
      rw [← (periodic_map hN).congr h,mul_smul,he,hδ]
    · refine ⟨ε*δ*(lift i)⁻¹,by rw [sl_mul_mod,sl_inv_mod,h,mul_inv_cancel],?_⟩
      rw [mul_smul,inv_smul_smul,mul_smul,he]

def above (N : ℕ) [NeZero N] (z w : ℍ) : Finset (Sheets N) :=
  (branches N).filter fun i => SameLevel N (lift i • z) w

theorem above_card (hN : 32 ∣ N) (z w : ℍ) :
    (above N z w).card = if mapPt w = mapPt z then (ineffective N).card else 0 := by
  split
  · rename_i h
    obtain ⟨δ,hδ,rfl⟩ := mapPt_fibres.mp h.symm
    have hm := related hN δ (mapPt_invariant δ hδ) z
    let e := Equiv.mulRight (δ : Sheets N)⁻¹
    have eq : (above N z (δ • z)).map e.toEmbedding = ineffective N := by
      ext i
      obtain ⟨j,rfl⟩ := e.surjective i
      rw [Finset.mem_map]
      constructor
      · rintro ⟨k,hk,he⟩
        have : k = j := e.injective he
        subst k
        exact (hm _).mp (mem_filter.mp hk)
      · exact fun h => ⟨j,mem_filter.mpr ((hm _).mpr h),rfl⟩
    rw [← eq,card_map]
  · rename_i h
    rw [card_eq_zero]
    exact eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨hb,γ,hγ,rfl⟩ := mem_filter.mp hi
      exact h ((periodic_map hN γ hγ _).trans (mem_branches.mp hb z))

theorem sum_over_reps (hN : 32 ∣ N) {D : ℍ → ℤ} {Z : Finset ℍ}
    (hD : Periodic N D) (hZ : Reps N D Z) (z : ℍ) :
    (∑ i ∈ branches N, D (lift i • z)) =
      ((ineffective N).card : ℤ) * ∑ w ∈ Z, if mapPt w = mapPt z then D w else 0 := by
  have h (y : ℍ) : D y = ∑ w ∈ Z, if SameLevel N y w then D w else 0 := by
    by_cases h₀ : D y = 0
    · rw [h₀]
      symm
      apply sum_eq_zero
      intro w _
      split
      · next e =>
          obtain ⟨γ,hγ,rfl⟩ := e
          exact (hD γ hγ y).trans h₀
      · rfl
    obtain ⟨w,⟨hw,he⟩,hu⟩ := hZ y h₀
    rw [sum_eq_single_of_mem w hw (fun x hx hne => ite_eq_right (fun e => hne (hu x ⟨hx,e⟩))),
      ite_eq_left he]
    obtain ⟨γ,hγ,rfl⟩ := he
    exact (hD γ hγ y).symm
  calc
    _ = ∑ i ∈ branches N, ∑ w ∈ Z, if SameLevel N (lift i • z) w then D w else 0 :=
      sum_congr rfl fun i _ => h _
    _ = _ := by
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter,sum_const,← above,above_card hN,nsmul_eq_mul]
      split <;> simp

end
end HqqPT.Curve

end

-- Twists.Curve.Representatives
section

/-! Finiteness of the interior divisor modulo the principal congruence
subgroup. The product over all sheets gives one polynomial on the j-line.
For each root, all of its lifts are covered by a finite list. -/

namespace HqqPT.Curve
open UpperHalfPlane Modular Modular.HqqCM Polynomial Finset HqqTwin HqqTwin.CM
open scoped MatrixGroups Classical Manifold
noncomputable section

variable {N : ℕ} {z w y : ℍ}

theorem sameLevel_refl (N : ℕ) (z : ℍ) : SameLevel N z z :=
  ⟨1,map_one (red N),one_smul _ _⟩

theorem sameLevel_trans (h : SameLevel N z w) (h' : SameLevel N w y) : SameLevel N z y := by
  rw [sameLevel_iff] at h h' ⊢
  obtain ⟨γ,hγ,rfl⟩ := h
  obtain ⟨δ,hδ,rfl⟩ := h'
  exact ⟨δ*γ,by rw [sl_mul_mod,hδ,hγ,one_mul],mul_smul _ _ _⟩

private def canon (N : ℕ) (z : ℍ) := Classical.epsilon (SameLevel N z)

private theorem canon_spec (N : ℕ) (z : ℍ) : SameLevel N z (canon N z) :=
  Classical.epsilon_spec ⟨z,sameLevel_refl N z⟩

private theorem canon_eq (h : SameLevel N z w) : canon N z = canon N w := by
  have he : SameLevel N z = SameLevel N w := by
    funext y
    exact propext ⟨sameLevel_trans (sameLevel_symm h),sameLevel_trans h⟩
  unfold canon
  rw [he]

variable [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

private theorem support_poly (hf : Weak N k f) (h₀ : f ≠ 0) :
    ∃ p : ℂ[X], p ≠ 0 ∧ ∀ z, f z = 0 → p.eval (jInvariant z) = 0 := by
  let F := clearWeight k f
  let H := ∏ i : Sheets N, sheet F i
  have hp : Periodic N F := hf.clear_periodic
  have hq : AllQ N F := hf.clear_series
  have hN : H ≠ 0 := mdiff_prod_ne univ
    (fun i _ => hq.expand.mdifferentiable.comp_smul (lift i))
    (fun i _ => sheet_ne (clear_ne h₀ k) i)
  have he (z : ℍ) : H z = ∏ i : Sheets N, sheet F i z := prod_eval univ (sheet F) z
  have hu : AllQ N H := by
    rw [funext he]
    exact AllQ.prod univ (fun i _ => hq.smul (lift i))
  have hi (γ : SL(2,ℤ)) (z : ℍ) : H (γ • z) = H z := by
    rw [he,he]
    exact prod_equiv (Equiv.mulRight (γ : Sheets N)) (by simp) (fun i _ => hp.sheet_smul i γ z)
  obtain ⟨p,h⟩ := hu.expand.invariant hi
  refine ⟨p,fun e => hN (by ext z; simp [h z,e]),fun z hz => ?_⟩
  rw [← h,he]
  apply prod_eq_zero (mem_univ 1)
  rw [hp.sheet_one]
  simp [F,clearWeight,hz]

theorem reps_of_poly (D : ℍ → ℤ) {p : ℂ[X]} (hp : p ≠ 0)
    (hs : ∀ z, D z ≠ 0 → p.eval (jInvariant z) = 0) :
    ∃ Z : Finset ℍ, Reps N D Z := by
  choose b hb using jInvariant_surjective
  let T := p.roots.toFinset ×ˢ (univ : Finset (Sheets N))
  let a (i : ℂ × Sheets N) := canon N (lift i.2 • b i.1)
  refine ⟨T.image a,fun z hz => ?_⟩
  have hx : jInvariant z ∈ p.roots := (mem_roots hp).mpr (hs z hz)
  obtain ⟨γ,hγ⟩ := jInvariant_eq_iff.mp (hb (jInvariant z))
  have h : SameLevel N (lift (γ : Sheets N) • b (jInvariant z)) z := by
    rw [sameLevel_iff]
    exact ⟨γ * (lift (γ : Sheets N))⁻¹,by rw [sl_mul_mod,sl_inv_mod,red_lift,mul_inv_cancel],
      by rw [mul_smul,inv_smul_smul,hγ]⟩
  refine ⟨canon N z,⟨mem_image.mpr ⟨⟨jInvariant z,γ⟩,
    mem_product.mpr ⟨Multiset.mem_toFinset.mpr hx,mem_univ _⟩,canon_eq h⟩,canon_spec N z⟩,?_⟩
  rintro w ⟨hw,he⟩
  obtain ⟨⟨x,i⟩,_,rfl⟩ := mem_image.mp hw
  exact canon_eq (sameLevel_trans (canon_spec N (lift i • b x)) (sameLevel_symm he))

theorem exists_reps {l : ℤ} (hf : Weak N k f) (hg : Weak N l g) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) :
    ∃ Z : Finset ℍ, Reps N (signedOrder f g) Z := by
  obtain ⟨a,ha,ha'⟩ := support_poly hf hf₀
  obtain ⟨b,hb,hb'⟩ := support_poly hg hg₀
  apply reps_of_poly _ (mul_ne_zero ha hb)
  intro z hz
  rw [eval_mul]
  by_cases e : f z = 0
  · rw [ha' z e,zero_mul]
  have h : g z = 0 := by
    by_contra h
    exact hz (by rw [signedOrder,ord_of_ne e,ord_of_ne h,sub_self])
  rw [hb' z h,mul_zero]

end
end HqqPT.Curve

end

-- Twists.Curve.Principal
section

/-! The image of an interior principal divisor is torsion. Clearing weight
costs a factor 12, omitting the cusps a factor 4, and the level cover counts
each orbit once for each element of its ineffective kernel. -/

namespace HqqPT.Curve
open HqqTwin UpperHalfPlane Finset
open scoped Manifold Classical MatrixGroups
noncomputable section

variable {N : ℕ} [NeZero N] {k l : ℤ} {f g : ℍ → ℂ}

theorem Weak.ord_periodic (hf : Weak N k f) (h₀ : f ≠ 0) :
    Periodic N (ord f) := by
  intro γ hγ z
  have h := ord_smul hf.clear_series.expand.mdifferentiable γ z
  rw [funext (hf.clear_periodic γ hγ),clear_order hf h₀,clear_order hf h₀] at h
  omega

theorem periodic_signed (hf : Weak N k f) (hg : Weak N l g) (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) :
    Periodic N (signedOrder f g) := by
  intro γ hγ z
  rw [signedOrder,signedOrder,hf.ord_periodic hf₀ γ hγ,hg.ord_periodic hg₀ γ hγ]

def normForm (N : ℕ) [NeZero N] (k : ℤ) (f : ℍ → ℂ) :=
  branchProduct N (clearWeight k f)

theorem Weak.balanced (hN : 32 ∣ N) (hf : Weak N k f) (h₀ : f ≠ 0) :
    Balanced (normForm N k f) :=
  (frac_branch hN hf.clear_periodic hf.clear_series).balanced
    (branch_mdiff hf.clear_series.expand.mdifferentiable)
    (branch_ne hf.clear_series.expand.mdifferentiable (clear_ne h₀ k))

set_option maxHeartbeats 650000 in
theorem norm_order (hN : 32 ∣ N) (hf : Weak N k f) (hg : Weak N l g)
    (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) {Z : Finset ℍ} (hZ : Reps N (signedOrder f g) Z) (z : ℍ) :
    signedOrder (normForm N k f) (normForm N l g) z =
      12 * (ineffective N).card *
        ∑ w ∈ Z, if mapPt w = mapPt z then signedOrder f g w else 0 := by
  have he := sum_over_reps hN (periodic_signed hf hg hf₀ hg₀) hZ z
  rw [mul_assoc,← he,signedOrder,normForm,normForm,
    branch_order hf.clear_series.expand.mdifferentiable (clear_ne hf₀ k),
    branch_order hg.clear_series.expand.mdifferentiable (clear_ne hg₀ l)]
  push_cast
  rw [← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [clear_order hf hf₀,clear_order hg hg₀,signedOrder]
  push_cast
  ring

private theorem int_diff {A : Type*} [AddCommGroup A] (a b : ℕ) (P : A) :
    a • P - b • P = ((a : ℤ) - b) • P := by
  rw [sub_smul,natCast_zsmul,natCast_zsmul]

private theorem int_sum {A ι : Type*} [AddCommGroup A] [DecidableEq A] (Z : Finset ι)
    (D : ι → ℤ) (F : ι → A) (P : A) :
    (∑ w ∈ Z, if F w = P then D w • F w else 0) =
      (∑ w ∈ Z, if F w = P then D w else 0) • P := by
  rw [sum_smul]
  refine sum_congr rfl fun w _ => ?_
  split
  · next e => rw [e]
  · rw [zero_smul]

theorem norm_value (hN : 32 ∣ N) (hf : Weak N k f) (hg : Weak N l g)
    (hf₀ : f ≠ 0) (hg₀ : g ≠ 0) {Z : Finset ℍ} (hZ : Reps N (signedOrder f g) Z) (P : APt) :
    valPt (normForm N k f) P - valPt (normForm N l g) P =
      ((48 : ℤ) * (ineffective N).card) •
        ∑ w ∈ Z, if mapPt w = P then signedOrder f g w • mapPt w else 0 := by
  rw [int_sum Z (signedOrder f g) mapPt P,valPt,valPt,int_diff,← signedOrder]
  have he (d : ℤ) : (48 * ((ineffective N).card : ℤ)) • (d • P) =
      (12 * ((ineffective N).card : ℤ) * d) • ((4 : ℕ) • P) := by
    rw [← natCast_zsmul,← mul_smul,← mul_smul]
    congr 1
    push_cast
    ring
  rw [he]
  by_cases hp : (4 : ℕ) • P = 0
  · rw [hp,zsmul_zero,zsmul_zero]
  rw [norm_order hN hf hg hf₀ hg₀ hZ,pick_eq (cover P hp)]

theorem principal_explicit (hN : 32 ∣ N) (hf : Weak N k f) (hg : Weak N l g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (Z : Finset ℍ) (hZ : Reps N (signedOrder f g) Z) :
    (48 * (ineffective N).card) • (∑ z ∈ Z, signedOrder f g z • mapPt z) = 0 := by
  obtain ⟨A,hA⟩ := hf.balanced hN hf0
  obtain ⟨B,hB⟩ := hg.balanced hN hg0
  let T := A ∪ B ∪ Z.image mapPt
  let S := T ∪ T.image Neg.neg
  have hn : ∀ P ∈ S, -P ∈ S := by
    intro P hp
    rcases mem_union.mp hp with h | h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp h
    exact mem_union_left _ (by simpa using hQ)
  have hs : T ⊆ S := subset_union_left
  have ha := hA S (subset_union_left.trans (subset_union_left.trans hs)) hn
  have hb := hB S (subset_union_right.trans (subset_union_left.trans hs)) hn
  have eq := congrArg₂ (· - ·) ha hb
  rw [← sum_sub_distrib,sub_zero] at eq
  simp_rw [norm_value hN hf hg hf0 hg0 hZ] at eq
  rw [← smul_sum,sum_comm] at eq
  have ez (w : ℍ) (hw : w ∈ Z) : mapPt w ∈ S :=
    hs (mem_union_right _ (mem_image_of_mem _ hw))
  rw [← natCast_zsmul,Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  refine Eq.trans (congrArg _ (sum_congr rfl fun w hw => ?_)) eq
  simp [ez w hw]

theorem principal (hN : 32 ∣ N) (hf : Weak N k f) (hg : Weak N k g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (Z : Finset ℍ) (hZ : Reps N (signedOrder f g) Z) :
    Killed (∑ z ∈ Z, signedOrder f g z • mapPt z) :=
  ⟨48 * (ineffective N).card,mul_ne_zero (by decide) (ineffective_ne N),
    principal_explicit hN hf hg hf0 hg0 Z hZ⟩

theorem principal_linear (hN : 32 ∣ N) (hf : Weak N k f) (hg : Weak N k g)
    (hf0 : f ≠ 0) (hg0 : g ≠ 0) (Z : Finset ℍ) (hZ : Reps N (signedOrder f g) Z)
    (φ : APt →+ ℂ) : ∑ z ∈ Z, (signedOrder f g z : ℂ) * φ (mapPt z) = 0 := by
  obtain ⟨m,hm,he⟩ := principal hN hf hg hf0 hg0 Z hZ
  have h := congrArg φ he
  rw [map_nsmul,map_zero,nsmul_eq_mul] at h
  have h₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  simpa only [map_sum,map_zsmul,zsmul_eq_mul] using (mul_eq_zero.mp h).resolve_left h₀

theorem zeros (hN : 32 ∣ N) (hf : Weak N k f) (hf0 : f ≠ 0) (Z : Finset ℍ)
    (hZ : Reps N (fun z => (ord f z : ℤ)) Z) :
    Killed (∑ z ∈ Z, ord f z • mapPt z) := by
  have h1 : Weak N 0 1 := by
    constructor
    · intro γ _ z
      simp
    · intro γ
      exact ⟨1,fun z => by simp⟩
  have e : signedOrder f 1 = fun z => (ord f z : ℤ) := by
    ext z
    rw [signedOrder,ord_of_ne (show (1 : ℍ → ℂ) z ≠ 0 from one_ne_zero),Nat.cast_zero,sub_zero]
  rw [← e] at hZ
  have hv := principal_explicit hN hf h1 hf0 one_ne_zero Z hZ
  refine ⟨48 * (ineffective N).card,mul_ne_zero (by decide) (ineffective_ne N),?_⟩
  simpa only [e,natCast_zsmul] using hv

end
end HqqPT.Curve

end
