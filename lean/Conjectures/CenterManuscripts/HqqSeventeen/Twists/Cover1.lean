import Conjectures.CenterManuscripts.HqqDenominatorGuard.ModularTransport
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaloisAction

-- Twists.Curve.Defs
section

/-! The elliptic map of level 32, including the elliptic values of the
intermediate level-two coordinates. The quarter-period choice removes the
apparent singularity of the two-step rational expression. -/

namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM Matrix
open scoped MatrixGroups
noncomputable section

/-- The branch of the square root of the Legendre coordinate determined
by the quarter point in the real direction. -/
def R (z : ℍ) : ℂ := (HalfPeriod.r z - HalfPeriod.b z) / (HalfPeriod.b z - HalfPeriod.a z)

def u (z : ℍ) : ℂ := Chain.half (R (twice z)) (R (twice (twice z)))
def v (z : ℍ) : ℂ := u (twice z)

def mapPt (z : ℍ) : APt := Chain.point (u z) (v z)

def W (z : ℍ) : ℍ := Rot • twice (twice (twice (twice (twice z))))

def U (z : ℍ) : ℍ := ⟨(z : ℂ) + 1/4, by simpa using z.im_pos⟩

def lower (n : ℤ) : SL(2,ℤ) :=
  ⟨!![1,0;n,1], by simp [det_fin_two]⟩

def V (z : ℍ) : ℍ := lower 8 • z

@[simp] theorem coe_U (z : ℍ) : (U z : ℂ) = (z : ℂ) + 1/4 := rfl

theorem coe_W (z : ℍ) : (W z : ℂ) = -1/(32*(z : ℂ)) := by
  rw [W,coe_specialLinearGroup_apply]
  simp [Rot,ModularGroup.S,twice_coe]
  ring

theorem coe_lower (n : ℤ) (z : ℍ) : ((lower n • z : ℍ) : ℂ) = z/(n*(z : ℂ)+1) := by
  rw [coe_specialLinearGroup_apply]
  simp [lower]

theorem coe_V (z : ℍ) : (V z : ℂ) = z/(8*(z : ℂ)+1) := by
  rw [V,coe_lower]
  norm_num

open HalfPeriod in
theorem root_data (z : ℍ) : Roots (a z) (b z) (c z) (r z) (s z) :=
  (roots (basisAt_four z)).1

theorem cross_ne_zero (z : ℍ) : cross z ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (root_data z).cb) (sub_ne_zero.mpr (root_data z).ab)

theorem cross_ne_one (z : ℍ) : cross z ≠ 1 := by
  open HalfPeriod in
    change (c z - b z) / (a z - b z) ≠ 1
  intro h
  apply (root_data z).ac
  linear_combination ((div_eq_one_iff_eq (sub_ne_zero.mpr (root_data z).ab)).mp h).symm

theorem R_sq (z : ℍ) : R z ^ 2 = cross z := by
  have h := root_data z
  unfold R
  rw [div_pow, h.r_sq]
  open HalfPeriod in
    change (a z-b z)*(c z-b z)/(b z-a z)^2 = (c z-b z)/(a z-b z)
  rw [← neg_sub (HalfPeriod.a z),neg_sq]
  have hn := sub_ne_zero.mpr h.ab
  field_simp

theorem R_ne_zero (z : ℍ) : R z ≠ 0 := by
  intro h
  exact cross_ne_zero z (by rw [← R_sq,h,zero_pow two_ne_zero])

theorem R_den (z : ℍ) : 1 + R z ≠ 0 := by
  intro e
  have he : R z = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm,e])
  exact cross_ne_one z (by rw [← R_sq, he]; norm_num)

open HalfPeriod in
theorem R_dist (z : ℍ) :
    R z = (b (twice z) - c (twice z))/(b z - a z) ∧
    4*(b (twice z)-a (twice z)) = (1+R z)^2*(b z-a z) := by
  have h := root_data z
  obtain ⟨hb,hc⟩ := HalfPeriod.dist (twice_coe z)
  have hrs : r z + s z = 2*b z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.rs)
    linear_combination h.r_sq - h.s_sq
  constructor
  · have he : r z - b z = b (twice z) - c (twice z) := by
      linear_combination (hc-hb+2*hrs)/4
    rw [R,he]
  · have hd := sub_ne_zero.mpr h.ab.symm
    rw [hb,R]
    field_simp
    linear_combination -h.r_sq

theorem R_next (z : ℍ) : cross (twice z)*(1+R z)^2 = 4*R z := by
  open HalfPeriod in
    change (c (twice z)-b (twice z))/(a (twice z)-b (twice z))*(1+R z)^2 = 4*R z
  have h := sub_ne_zero.mpr (root_data (twice z)).ab
  have hd := sub_ne_zero.mpr (root_data z).ab.symm
  conv_rhs => rw [(R_dist z).1]
  field_simp
  linear_combination -(HalfPeriod.c (twice z)-HalfPeriod.b (twice z)) * (R_dist z).2

theorem u_sq (z : ℍ) : u z^2 = R (twice z) := by
  apply Chain.half_sq
  rw [R_sq,R_next]

theorem u_four (z : ℍ) : u z^4 = cross (twice z) := by
  rw [show u z^4 = (u z^2)^2 by ring,u_sq,R_sq]

theorem u_ne_zero (z : ℍ) : u z ≠ 0 := by
  intro e
  exact R_ne_zero _ (by rw [← u_sq z,e,zero_pow two_ne_zero])

theorem u_ne_one (z : ℍ) : u z ≠ 1 := by
  intro e
  exact cross_ne_one _ (by rw [← u_four z,e,one_pow])

theorem u_den (z : ℍ) : 1 + u z ≠ 0 := by
  intro e
  have h : u z = -1 := eq_neg_of_add_eq_zero_left (by rw [add_comm,e])
  exact cross_ne_one _ (by rw [← u_four z,h]; norm_num)

theorem curve (z : ℍ) : (v z)^2*(1+(u z)^2) = 2*u z := by
  rw [v,u_sq,u_sq]
  unfold u Chain.half
  ring

theorem mapPt_some (z : ℍ) :
    mapPt z = .some _ _ (Chain.smooth (curve z)) := by
  rw [mapPt,Chain.point,dite_eq_left (curve z)]

theorem R_root (z : ℍ) (h : Good (cross (twice z))) :
    R z = Chain.root (cross z) (cross (twice z)) := by
  have hd := sub_ne_zero.mpr h.2.2.2.symm
  rw [Chain.root, eq_div_iff (mul_ne_zero two_ne_zero hd)]
  linear_combination cross (twice z) * R_sq z - R_next z

theorem mapPt_eq (z : ℍ)
    (_ha : Good (cross (twice z)))
    (hb : Good (cross (twice (twice z))))
    (hc : Good (cross (twice (twice (twice z)))))
    (hd : Good (cross (twice (twice (twice (twice z)))))) :
    mapPt z = imagePoint (cross (twice z)) (cross (twice (twice z)))
      (cross (twice (twice (twice z)))) (cross (twice (twice (twice (twice z))))) := by
  unfold mapPt imagePoint v u Chain.coord
  rw [R_root _ hb,R_root _ hc,R_root _ hd]

end
end HqqPT.Curve

end

-- Twists.Curve.Level
section

/-! The transformation of the level-four abscissae. -/

namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM HqqTwin.HalfPeriod Matrix
open Modular Modular.HqqCM
open scoped MatrixGroups
noncomputable section

private abbrev k : ℂ := (2 * (Real.pi : ℂ))^2

private theorem k_ne : k ≠ 0 := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact pow_ne_zero 2 (mul_ne_zero two_ne_zero hp)

private theorem shift (z : ℍ) (x : ℂ) :
    (torus z).weierstrassP (x-(z : ℂ)) = (torus z).weierstrassP x :=
  (torus z).weierstrassP_sub_coe x ⟨z, (torus z).ω₁_mem_lattice⟩

theorem level_four (z : ℍ) :
    torsionValue 4 ![0,2] z = a z / k ∧ torsionValue 4 ![2,0] z = b z / k ∧
    torsionValue 4 ![2,2] z = c z / k ∧ torsionValue 4 ![1,0] z = r z / k ∧
    torsionValue 4 ![1,2] z = s z / k := by
  change value 4 ![0,2] z = a z / k ∧ value 4 ![2,0] z = b z / k ∧
    value 4 ![2,2] z = c z / k ∧ value 4 ![1,0] z = r z / k ∧
    value 4 ![1,2] z = s z / k
  have h₁ : (1 : ZMod 4).val = 1 := by decide
  have h₂ : (2 : ZMod 4).val = 2 := by decide
  have ha : (-(2*(z : ℂ)))/4 = (z : ℂ)/2 - z := by ring
  have hb : (2 : ℂ)/4 = 1/2 := by norm_num
  have hc : (2-2*(z : ℂ))/4 = ((z : ℂ)+1)/2 - z := by ring
  have hs : (1-2*(z : ℂ))/4 = (2*(z : ℂ)+1)/4 - z := by ring
  simp only [value, Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂, ZMod.val_zero]
  simp [a,b,c,r,s,k,ha,hb,hc,hs,shift]

theorem abc_continuous : Continuous a ∧ Continuous b ∧ Continuous c ∧ Continuous r := by
  have h (i : Vec) (x : ℍ → ℂ) (e : ∀ z, torsionValue 4 i z = x z / k) : Continuous x := by
    have eq : x = fun z => torsionValue 4 i z * k :=
      funext fun z => by rw [e,div_mul_cancel₀ _ k_ne]
    rw [eq]
    exact (hasQExpansion_torsionValue i).mdifferentiable.continuous.mul continuous_const
  exact ⟨h ![0,2] a (fun z => (level_four z).1),
    h ![2,0] b (fun z => (level_four z).2.1),
    h ![2,2] c (fun z => (level_four z).2.2.1),
    h ![1,0] r (fun z => (level_four z).2.2.2.1)⟩

theorem transform (γ : SL(2,ℤ)) (z : ℍ) {i j : Vec} {x y : ℂ}
    (hi : torsionValue 4 i z = x / k) (hj : torsionValue 4 j (γ • z) = y / k)
    (hj0 : j ≠ 0) (hv : red 4 γ *ᵥ i = j ∨ red 4 γ *ᵥ i = -j) :
    y = denom γ z ^ 2 * x := by
  have he : torsionValue 4 (red 4 γ *ᵥ i) (γ • z) = torsionValue 4 j (γ • z) := by
    apply (torsionValue_eq_iff _ hj0).mpr hv
    rcases hv with e | e
    · rwa [e]
    · rwa [e,neg_ne_zero]
  have hm : torsionValue 4 (red 4 γ *ᵥ i) (γ • z) = denom γ z^2 * torsionValue 4 i z :=
    torsionValue_smul γ i z
  rw [he,hj,hi,← mul_div_assoc] at hm
  exact (div_left_inj₀ k_ne).mp hm

theorem rotate_abc (z : ℍ) :
    a (Rot • z) = (z : ℂ)^2*b z ∧ b (Rot • z) = (z : ℂ)^2*a z ∧
    c (Rot • z) = (z : ℂ)^2*c z := by
  obtain ⟨ha,hb,hc,_⟩ := level_four z
  obtain ⟨ha',hb',hc',_⟩ := level_four (Rot • z)
  have hd : denom Rot z = (z : ℂ) := by simp [ModularGroup.denom_apply,Rot,ModularGroup.S]
  refine ⟨?_,?_,?_⟩
  · rw [← show denom Rot z ^ 2 = (z : ℂ)^2 from congrArg (· ^ 2) hd]
    exact transform Rot z hb ha' (by decide) (by decide)
  · rw [← show denom Rot z ^ 2 = (z : ℂ)^2 from congrArg (· ^ 2) hd]
    exact transform Rot z ha hb' (by decide) (by decide)
  · rw [← show denom Rot z ^ 2 = (z : ℂ)^2 from congrArg (· ^ 2) hd]
    exact transform Rot z hc hc' (by decide) (by decide)

set_option maxHeartbeats 600000 in
private theorem triangular_red (γ : SL(2,ℤ)) (hl : (4 : ℤ) ∣ γ 1 0)
    (ht : (2 : ℤ) ∣ γ 0 1) :
    red 4 γ *ᵥ ![0,2] = ![0,2] ∧ red 4 γ *ᵥ ![2,0] = ![2,0] ∧
    (red 4 γ *ᵥ ![1,0] = ![1,0] ∨ red 4 γ *ᵥ ![1,0] = -![1,0]) := by
  have h₀ : ((γ 1 0 : ℤ) : ZMod 4) = 0 := by
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hl
  have h₂ : (2 : ZMod 4)*γ 0 1 = 0 := by
    obtain ⟨t,ht⟩ := ht
    rw [ht,Int.cast_mul,Int.cast_ofNat,← mul_assoc,show (2 : ZMod 4)*2=0 by decide,zero_mul]
  have hd := red_det 4 γ
  rw [γ.det_coe,Int.cast_one,det_fin_two] at hd
  have hm : red 4 γ = !![((γ 0 0 : ℤ) : ZMod 4), γ 0 1;0,γ 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h₀
  simp at hd
  rw [h₀,mul_zero,sub_zero] at hd
  rw [hm]
  have aux : ∀ A B D : ZMod 4, 2*B = 0 → A*D = 1 →
      (!![A,B;0,D] *ᵥ ![0,2] = ![0,2] ∧ !![A,B;0,D] *ᵥ ![2,0] = ![2,0] ∧
      (!![A,B;0,D] *ᵥ ![1,0] = ![1,0] ∨ !![A,B;0,D] *ᵥ ![1,0] = -![1,0])) := by
    decide
  exact aux _ _ _ h₂ hd

theorem triangular_abr (γ : SL(2,ℤ)) (hl : (4 : ℤ) ∣ γ 1 0) (ht : (2 : ℤ) ∣ γ 0 1)
    (z : ℍ) :
    a (γ • z) = denom γ z^2*a z ∧ b (γ • z) = denom γ z^2*b z ∧
    r (γ • z) = denom γ z^2*r z := by
  obtain ⟨ha,hb,_,hr,_⟩ := level_four z
  obtain ⟨ha',hb',_,hr',_⟩ := level_four (γ • z)
  obtain ⟨h₁,h₂,h₃⟩ := triangular_red γ hl ht
  exact ⟨transform γ z ha ha' (by decide) (.inl h₁),
    transform γ z hb hb' (by decide) (.inl h₂), transform γ z hr hr' (by decide) h₃⟩

end
end HqqPT.Curve

end

-- Twists.Curve.Action
section

namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM HqqTwin.HalfPeriod Matrix
open Modular Modular.HqqCM
open scoped MatrixGroups
noncomputable section

theorem R_invariant (γ : SL(2,ℤ)) (hl : (4 : ℤ) ∣ γ 1 0)
    (ht : (2 : ℤ) ∣ γ 0 1) (z : ℍ) : R (γ • z) = R z := by
  obtain ⟨ha,hb,hr⟩ := triangular_abr γ hl ht z
  rw [R,hr,hb,ha,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ (pow_ne_zero 2 (denom_ne_zero γ z))]
  rfl

theorem R_reverse (z : ℍ) : R (Rot • twice z) = Chain.rev (R z) := by
  obtain ⟨ha,hb,hc⟩ := rotate_abc z
  obtain ⟨ha',hb',_⟩ := rotate_abc (twice z)
  rw [(R_dist _).1,rot_twice, hb,hc,ha',hb',twice_coe,Chain.rev]
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hd := sub_ne_zero.mpr (root_data (twice z)).ab
  have he : a z - c z = ((R z)^2 - 1)*(b z - a z) := by
    rw [R_sq]
    change a z - c z = ((c z-b z)/(a z-b z)-1)*(b z-a z)
    have hn := sub_ne_zero.mpr (root_data z).ab
    field_simp
    ring
  rw [← mul_sub, ← mul_sub,he]
  have hn := R_den z
  field_simp
  linear_combination (1-R z)*(R_dist z).2

theorem mapPt_W (z : ℍ) : mapPt z + mapPt (W z) = -cusp := by
  have h₁ : twice (W z) = Rot • twice (twice (twice (twice z))) := rot_twice _
  have h₂ : twice (twice (W z)) = Rot • twice (twice (twice z)) := by
    rw [h₁,rot_twice]
  have h₃ : twice (twice (twice (W z))) = Rot • twice (twice z) := by
    rw [h₂,rot_twice]
  apply Chain.point_flip (curve z) (curve (W z)) (u_ne_one z) (u_den z)
    (u_den (twice z)) (u_ne_zero (twice z))
  · change Chain.half (R (twice (W z))) (R (twice (twice (W z)))) = _
    rw [h₂,h₁,R_reverse,R_reverse]
    exact Chain.half_flip (R_den _) (R_den _) (u_den (twice z)) (u_sq (twice z))
  · change Chain.half (R (twice (twice (W z)))) (R (twice (twice (twice (W z))))) = _
    rw [h₃,h₂,R_reverse,R_reverse]
    exact Chain.half_flip (R_den _) (R_den _) (u_den z) (u_sq z)

/-- Conjugation by the dilation z ↦ 2z, recording the new lower-left entry. -/
theorem twice_sl (γ : SL(2,ℤ)) {m : ℤ} (h : γ 1 0 = 2*m) :
    ∃ δ : SL(2,ℤ), δ 1 0 = m ∧ (2 : ℤ) ∣ δ 0 1 ∧
      ∀ z : ℍ, twice (γ • z) = δ • twice z := by
  have hd := γ.det_coe
  rw [det_fin_two,h] at hd
  let δ : SL(2,ℤ) := ⟨!![γ 0 0,2*γ 0 1;m,γ 1 1], by
    simp [det_fin_two]
    linear_combination hd⟩
  refine ⟨δ,rfl,⟨γ 0 1,rfl⟩,fun z => ?_⟩
  apply UpperHalfPlane.ext
  rw [twice_coe,coe_specialLinearGroup_apply,coe_specialLinearGroup_apply,twice_coe]
  simp [δ,h]
  rw [← mul_div_assoc]
  congr 1 <;> ring

theorem mapPt_invariant (γ : SL(2,ℤ)) (h : (32 : ℤ) ∣ γ 1 0) (z : ℍ) :
    mapPt (γ • z) = mapPt z := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨g,hg,ag,eg⟩ := twice_sl γ (m := 16*k) (by rw [hk]; ring)
  obtain ⟨l,hl,al,el⟩ := twice_sl g (m := 8*k) (by rw [hg]; ring)
  obtain ⟨m,hm,am,em⟩ := twice_sl l (m := 4*k) (by rw [hl]; ring)
  have h₁ := R_invariant g (by rw [hg]; exact dvd_mul_of_dvd_left (by decide) k) ag
  have h₂ := R_invariant l (by rw [hl]; exact dvd_mul_of_dvd_left (by decide) k) al
  have h₃ := R_invariant m (by rw [hm]; exact dvd_mul_right _ _) am
  unfold mapPt v u
  rw [eg,el,em,h₁,h₂,h₃]

theorem twice_lower (n : ℤ) (z : ℍ) :
    twice (lower (2*n) • z) = lower n • twice z := by
  apply UpperHalfPlane.ext
  rw [twice_coe,coe_lower,coe_lower,twice_coe,Int.cast_mul,Int.cast_ofNat]
  rw [← mul_div_assoc]
  congr 2
  ring

theorem V_W_U (z : ℍ) : V (W (U z)) = W z := by
  apply UpperHalfPlane.ext
  rw [coe_V,coe_W,coe_W,coe_U]
  have h₁ : (z : ℂ) ≠ 0 := z.ne_zero
  have h₂ : (z : ℂ)+1/4 ≠ 0 := (U z).ne_zero
  let d := 32*((z : ℂ)+1/4)
  have hd : d ≠ 0 := mul_ne_zero (by norm_num) h₂
  have e : 8*((-1 : ℂ)/d)+1 = (32*(z : ℂ))/d := by
    calc
      _ = (8*(-1 : ℂ) + d)/d := by rw [add_div,div_self hd,mul_div_assoc]
      _ = _ := by
        congr 1
        unfold d
        ring
  rw [e,div_div_div_cancel_right₀ hd]

end
end HqqPT.Curve

end

-- Twists.Curve.Spin
section

/-! Multiplication by a square root of -1 on A. We only use compatibility
with negation and duplication, which also suffice for the cusp correction. -/

namespace HqqPT.Curve

open HqqTwin WeierstrassCurve Affine
noncomputable section

variable {t : ℂ}

theorem spin_smooth (ht : t^2 = -1) {x y : ℂ} (h : A.Nonsingular x y) :
    A.Nonsingular (-x) (t*y) := by
  rw [smooth_iff,mul_pow,ht,smooth_iff.mp h]
  ring

def spin (ht : t^2 = -1) : APt → APt
  | .zero => 0
  | .some x y h => .some (-x) (t*y) (spin_smooth ht h)

theorem spin_neg (ht : t^2 = -1) (P : APt) : spin ht (-P) = -spin ht P := by
  cases P with
  | zero => change spin ht (-(0 : APt)) = -(0 : APt); rw [neg_zero]; rfl
  | some x y h =>
    rw [Point.neg_some,spin,spin,Point.neg_some,Point.some.injEq,Sum.neg_y,Sum.neg_y,mul_neg]
    exact ⟨rfl,rfl⟩

theorem spin_sq (ht : t^2 = -1) (P : APt) : spin ht (spin ht P) = -P := by
  cases P with
  | zero => exact (neg_zero : -(0 : APt) = 0).symm
  | some x y h =>
    rw [spin,spin,Point.neg_some,Point.some.injEq,Sum.neg_y,neg_neg,← mul_assoc,← sq,ht,neg_one_mul]
    exact ⟨rfl,rfl⟩

theorem spin_double (ht : t^2 = -1) (P : APt) :
    spin ht (P+P) = spin ht P + spin ht P := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hy : y = A.negY x y
    · have hz : t*y = A.negY (-x) (t*y) := by
        rw [Sum.neg_y,← mul_neg]
        rw [Sum.neg_y] at hy
        exact congrArg (t * ·) hy
      rw [Point.add_self_of_Y_eq hy,spin,Point.add_self_of_Y_eq hz]
      rfl
    have ht0 : t ≠ 0 := by intro e; simp [e] at ht
    have hz : t*y ≠ A.negY (-x) (t*y) := by
      rw [Sum.neg_y,← mul_neg]
      rw [Sum.neg_y] at hy
      exact fun e => hy (mul_left_cancel₀ ht0 e)
    have hm : A.slope (-x) (-x) (t*y) (t*y) = -t*A.slope x x y y := by
      rw [slope_of_Y_ne rfl hz,slope_of_Y_ne rfl hy]
      simp [model_eq,negY,sub_neg_eq_add,← two_mul]
      have hy0 : y ≠ 0 := by intro e; exact hy (by rw [Sum.neg_y,e,neg_zero])
      field_simp
      linear_combination (3*x^2+4)*ht
    rw [Point.add_self_of_Y_ne hy,spin,spin,Point.add_self_of_Y_ne hz,Point.some.injEq,hm]
    simp [model_eq,addY,negAddY,addX,negY,mul_pow,ht]
    <;> constructor <;> ring

theorem spin_four (ht : t^2 = -1) (P : APt) :
    spin ht ((4 : ℕ) • P) = (4 : ℕ) • spin ht P := by
  rw [show (4 : ℕ) = 2*2 by rfl,mul_smul,mul_smul,two_smul,two_smul,two_smul,two_smul,
    spin_double,spin_double]

theorem nat_neg (m : ℕ) (P : APt) : m • (-P) = -(m • P) := by
  rw [← natCast_zsmul,zsmul_neg,natCast_zsmul]

theorem four_flip {X Y : APt} (h : X + Y = -cusp) :
    (4 : ℕ) • Y = -((4 : ℕ) • X) := by
  apply eq_neg_of_add_eq_zero_right
  rw [← nsmul_add,h,nat_neg,show (4 : ℕ) = 2*2 by rfl,mul_smul,two_smul,two_smul,
    Sum.cusp_double,Sum.S_double,neg_zero]

end
end HqqPT.Curve

end

-- Twists.Curve.Symmetry
section

/-! The lower shear acts by a single fourth root on the entire connected
upper half-plane. Fricke conjugates the upper shear to its inverse. -/

namespace HqqPT.Curve

open UpperHalfPlane HqqTwin HqqTwin.CM HqqTwin.HalfPeriod
open Modular Modular.HqqCM WeierstrassCurve Affine
open scoped MatrixGroups
noncomputable section

theorem R_lower_two (z : ℍ) : R (lower 2 • z) = -R z := by
  obtain ⟨ha,hb,_,_,hs⟩ := level_four z
  obtain ⟨ha',hb',_,hr',_⟩ := level_four (lower 2 • z)
  have ta := transform (lower 2) z ha ha' (by decide) (by decide)
  have tb := transform (lower 2) z hb hb' (by decide) (by decide)
  have tr := transform (lower 2) z hs hr' (by decide) (by decide)
  have h := root_data z
  have hrs : r z + s z = 2*b z := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h.rs)
    linear_combination h.r_sq - h.s_sq
  have he : s z-b z = -(r z-b z) := by linear_combination hrs
  rw [R,R,tr,tb,ta,← mul_sub,← mul_sub,
    mul_div_mul_left _ _ (pow_ne_zero 2 (denom_ne_zero _ _)),he,neg_div]

theorem twice_lower4 (z : ℍ) : twice (lower 4 • z) = lower 2 • twice z :=
  twice_lower 2 z

theorem twice_lower8 (z : ℍ) : twice (lower 8 • z) = lower 4 • twice z :=
  twice_lower 4 z

theorem twice_lower16 (z : ℍ) : twice (lower 16 • z) = lower 8 • twice z :=
  twice_lower 8 z

theorem u_V (z : ℍ) : u (V z) = -u z := by
  have h := R_invariant (lower 4) (by decide) (by decide) (twice z)
  unfold u V Chain.half
  rw [twice_lower8,twice_lower4,h,R_lower_two,neg_mul,neg_div]

theorem v_V_sq (z : ℍ) : v (V z)^2 = -v z^2 := by
  rw [v,v,u_sq,u_sq,V,twice_lower8,twice_lower4,R_lower_two]

theorem continuous_twice : Continuous twice := by
  unfold twice
  fun_prop

theorem continuous_R : Continuous R := by
  obtain ⟨ha,hb,_,hr⟩ := abc_continuous
  exact (hr.sub hb).div (hb.sub ha) (fun z => sub_ne_zero.mpr (root_data z).ab.symm)

theorem continuous_u : Continuous u :=
  ((continuous_R.comp (continuous_twice.comp continuous_twice)).mul
    (continuous_const.add (continuous_R.comp continuous_twice))).div_const _

theorem continuous_v : Continuous v := continuous_u.comp continuous_twice

private theorem constant_sign {f : ℍ → ℂ} (hf : Continuous f) (h : ∀ z, f z ^ 2 = -1) :
    ∃ t : ℂ, t^2 = -1 ∧ ∀ z, f z = t := by
  let z₀ : ℍ := UpperHalfPlane.I
  refine ⟨f z₀,h z₀, fun z => ?_⟩
  by_contra he
  let d := fun w => ‖f w - f z₀‖
  have hd : Continuous d := (hf.sub continuous_const).norm
  have h₀ : d z₀ = 0 := by simp [d]
  have hz : 0 < d z := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  obtain ⟨w,hw⟩ := intermediate_value_univ z₀ z hd
    (show d z / 2 ∈ Set.Icc (d z₀) (d z) from ⟨by linarith,by linarith⟩)
  have eq (v : ℍ) : f v = f z₀ ∨ f v = -f z₀ :=
    sq_eq_sq_iff_eq_or_eq_neg.mp ((h v).trans (h z₀).symm)
  rcases eq w with e | e
  · have h' : d w = 0 := by simp [d,e]
    linarith
  · have h' : d w = d z := by unfold d; rw [e,(eq z).resolve_left he]
    linarith

theorem mapPt_V : ∃ t : ℂ, ∃ ht : t^2 = -1, ∀ z, mapPt (V z) = spin ht (mapPt z) := by
  have hv : ∀ z, v z ≠ 0 := fun z => u_ne_zero (twice z)
  have hc : Continuous V := (mdifferentiable_smul (g := lower 8) (by simp)).continuous
  obtain ⟨t,ht,h⟩ := constant_sign
    (f := fun z => v (V z) / v z) ((continuous_v.comp hc).div continuous_v hv) (by
      intro z
      rw [div_pow,v_V_sq,neg_div,div_self (pow_ne_zero 2 (hv z))])
  refine ⟨t,ht,fun z => ?_⟩
  rw [mapPt_some,mapPt_some,spin,Point.some.injEq,u_V,(div_eq_iff (hv z)).mp (h z)]
  constructor <;> ring

theorem mapPt_VV (z : ℍ) : (4 : ℕ) • mapPt (V (V z)) = -(4 • mapPt z) := by
  obtain ⟨t,ht,h⟩ := mapPt_V
  rw [h,h,spin_sq,nat_neg]

private theorem act_U {t : ℂ} {ht : t^2 = -1}
    (h : ∀ z, mapPt (V z) = spin ht (mapPt z)) (z : ℍ) :
    (4 : ℕ) • mapPt (U z) = -spin ht (4 • mapPt z) := by
  have e := congrArg (fun w => (4 : ℕ) • mapPt w) (V_W_U z)
  change (4 : ℕ) • mapPt (V (W (U z))) = 4 • mapPt (W z) at e
  rw [h,← spin_four,four_flip (mapPt_W (U z)),four_flip (mapPt_W z),spin_neg,neg_inj] at e
  rw [← e,spin_sq,neg_neg]

theorem mapPt_UU (z : ℍ) : (4 : ℕ) • mapPt (U (U z)) = -(4 • mapPt z) := by
  obtain ⟨t,ht,h⟩ := mapPt_V
  rw [act_U h,act_U h,spin_neg,neg_neg,spin_sq]

theorem mapPt_UV (z : ℍ) : (4 : ℕ) • mapPt (U (V z)) = 4 • mapPt z := by
  obtain ⟨t,ht,h⟩ := mapPt_V
  rw [act_U h,h,← spin_four,spin_sq,neg_neg]

end
end HqqPT.Curve

end
