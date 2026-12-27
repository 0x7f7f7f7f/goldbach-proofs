import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.GaloisAction
import Conjectures.CenterManuscripts.HqqDenominatorGuard.MarkedLattices
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RationalTrace
import Conjectures.CenterManuscripts.HqqDenominatorGuard.RealClasses

section
/-! The action on either square root of p is the quadratic character
of the multiplier of the standard additive character. -/

namespace HqqTwin

open ZMod

theorem galois_square {p : ℕ} [NeZero p] (hp : p.Prime) (hp8 : p % 8 = 5)
    {a : ℂ} (ha : a ^ 2 = p) (g : ℂ ≃+* ℂ) {k : ZMod p} (hk : k ≠ 0)
    (hact : ∀ t : ZMod p, g (ZMod.stdAddChar t) = ZMod.stdAddChar (k * t)) :
    g a = a ↔ IsSquare k := by
  let _ : Fact p.Prime := ⟨hp⟩
  let χ : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hχ (t : ZMod p) : χ t = (quadraticChar (ZMod p) t : ℂ) := rfl
  have hquad : χ.IsQuadratic :=
    (quadraticChar_isQuadratic (ZMod p)).comp (Int.castRingHom ℂ)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hnon : χ ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
      (quadraticChar_ne_one hchar)
  have hminus : quadraticChar (ZMod p) (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (ZMod.exists_sq_eq_neg_one_iff.mpr (by omega))
  have hsq : gaussSum χ ZMod.stdAddChar ^ 2 = (p : ℂ) := by
    rw [gaussSum_sq hnon hquad (ZMod.isPrimitive_stdAddChar p), hχ, hminus,
      Int.cast_one, one_mul, ZMod.card]
  have hshift : g (gaussSum χ ZMod.stdAddChar) = χ k * gaussSum χ ZMod.stdAddChar := by
    calc
      _ = gaussSum χ (ZMod.stdAddChar.mulShift k) := by
        simp only [gaussSum, map_sum, map_mul, hχ, map_intCast, hact, AddChar.mulShift_apply]
      _ = _ := by
        have he := gaussSum_mulShift_eq χ ZMod.stdAddChar (Units.mk0 k hk)
        rw [hquad.inv] at he
        exact he
  have hsign : g a = χ k * a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ha.trans hsq.symm) with h | h
    · rw [h, hshift]
    · rw [h, map_neg, hshift, mul_neg]
  have ha0 : a ≠ 0 := by
    intro h
    exact (Nat.cast_ne_zero (R := ℂ)).mpr hp.ne_zero
      (ha.symm.trans (by rw [h, zero_pow (by decide : 2 ≠ 0)]))
  rw [hsign, mul_eq_right₀ ha0, hχ, Int.cast_eq_one, quadraticChar_one_iff_isSquare hk]

end HqqTwin
end

section
namespace HqqTwin.CM
noncomputable section
open Matrix UpperHalfPlane
open scoped Classical MatrixGroups

def values (j : ℍ → ℂ) (d : ℕ) : Set ℂ :=
  {x | ∃ z X, Mark d z X ∧ j z = x}

def bright (j : ℍ → ℂ) (p q : ℕ) [Fact p.Prime] (x : ℂ) : Prop :=
  ∃ z X, Mark (p*q) z X ∧ j z = x ∧ Bright p X

/-- The oriented level structure is specified by the two eigenspaces.
Only the mod-2 matrix is needed to transport the path coordinates. -/
structure Charts (d : ℕ) (j t : ℍ → ℂ) : Prop where
  orbit : ∀ {z w : ℍ}, j z = j w ↔ ∃ g : SL(2,ℤ), g • z = w
  same : ∀ (g : SL(2,ℤ)) (z : ℍ) (X : IM), Mark d z X → red 2 g = 1 →
    j (twice (g • z)) = j (twice z) ∧ t (g • z) = t z
  flip : ∀ (z : ℍ) (X : IM), Mark d z X → t (Rot • z) = 1 - t z
  good : ∀ (z : ℍ) (X : IM), Mark d z X → Good (t z)
  link : ∀ z, Link (t z) (t (twice z))

variable {p q d : ℕ} {j t : ℍ → ℂ} {z w : ℍ} {X Y : IM} {x : ℂ}

def rep (j : ℍ → ℂ) (d : ℕ) (x : ℂ) : ℍ :=
  if h : ∃ z : ℍ, ∃ X : IM, Normal d z X ∧ j z = x then h.choose else UpperHalfPlane.I

def next (j : ℍ → ℂ) (d : ℕ) (x : ℂ) : ℂ := j (twice (rep j d x))
def coord (j t : ℍ → ℂ) (d : ℕ) (x : ℂ) : ℂ := t (rep j d x)
def prev (j : ℍ → ℂ) (d : ℕ) (x : ℂ) : ℂ := j (twice (Rot • rep j d x))

namespace Charts
variable (h : Pair p q) (A : Charts (p*q) j t)
include A

lemma j_sl (g : SL(2,ℤ)) (z : ℍ) : j (g • z) = j z :=
  (A.orbit.mpr ⟨g,rfl⟩).symm

lemma regular (hx : Normal (p*q) z X) :
    next j (p*q) (j z) = j (twice z) ∧ coord j t (p*q) (j z) = t z ∧
    prev j (p*q) (j z) = j (twice (Rot • z)) := by
  have H : ∃ z' : ℍ, ∃ Y : IM, Normal (p*q) z' Y ∧ j z' = j z := ⟨z,X,hx,rfl⟩
  unfold next coord prev rep
  rw [dite_eq_left H]
  obtain ⟨Y,hY,hj⟩ := H.choose_spec
  obtain ⟨g,hg⟩ := A.orbit.mp hj.symm
  have e := normal_change hx hY hg
  have h₁ := A.same g z X hx.1 e
  have hs := normal_rotate hx
  obtain ⟨W,hw,_⟩ := hs
  have hg' : red 2 (Rot * g * Rot : SL(2,ℤ)) = 1 := by
    rw [sl_mul, sl_mul, map_mul, map_mul,
      red_rot, e, mul_one, rot_square]
  have h₂ := (A.same _ _ _ hw hg').1
  rw [mul_smul, mul_smul, rot_rot, hg] at h₂
  rw [hg] at h₁
  exact ⟨h₁.1, h₁.2, h₂⟩

include h in
lemma ready (hm : x ∈ values j (p*q)) :
    ∃ z X, Normal (p*q) z X ∧ j z = x ∧ 4 ∣ X 1 0 := by
  obtain ⟨v,Z,hZ,rfl⟩ := hm
  obtain ⟨g,V,hV⟩ := normalize h hZ
  obtain ⟨g',W,_,hW,h4⟩ := normal_ready hV
  exact ⟨_,W,hW,(A.j_sl _ _).trans (A.j_sl _ _),h4⟩

variable [Fact p.Prime]
include h

lemma bright_iff_mark (hx : Mark (p*q) z X) : bright j p q (j z) ↔ Bright p X := by
  refine ⟨?_,fun he => ⟨z,X,hx,rfl,he⟩⟩
  rintro ⟨w,Y,hy,hj,hb⟩
  obtain ⟨g,hg⟩ := A.orbit.mp hj
  have hm := move_sl g w
  rw [hg] at hm
  have e := hy.intertwine hx hm
  have hdet : (red p g).det = 1 := by rw [red_det,g.property,Int.cast_one]
  rw [bright_iff h hy hx (R := red p g) (by rw [hdet]; exact one_ne_zero)
    (Or.inl (by rw [← map_mul,e,map_mul])), hdet]
  simp [hb]

lemma progress (hm : x ∈ values j (p*q)) :
    next j (p*q) x ∈ values j (p*q) ∧
    (bright j p q (next j (p*q) x) ↔ ¬bright j p q x) ∧
    prev j (p*q) (next j (p*q) x) = x ∧
    Good (coord j t (p*q) x) ∧
    Link (coord j t (p*q) x) (coord j t (p*q) (next j (p*q) x)) := by
  obtain ⟨z,X,hx,rfl,h4⟩ := A.ready h hm
  obtain ⟨Y,hy,he⟩ := ready_next hx h4
  obtain ⟨h₁,h₂,_⟩ := A.regular hx
  obtain ⟨_,h₃,h₄⟩ := A.regular hy
  rw [h₁,h₂,h₃,h₄,rot_twice,A.j_sl,A.bright_iff_mark h hx.1,A.bright_iff_mark h hy.1]
  exact ⟨⟨_,_,hy.1,rfl⟩,bright_step h hx.1 hy.1 double double_det he,rfl,
    A.good _ _ hx.1,A.link _⟩

end Charts

end
end HqqTwin.CM
end

section
namespace HqqTwin.CM
noncomputable section
open Matrix UpperHalfPlane
open scoped Classical MatrixGroups

/-- The two consequences of the Galois action at levels p and 2. The
two lifts of the isogeny differ by sign, which is invisible to the
quadratic character and to the mod-2 action. -/
structure Transport (p q : ℕ) [Fact p.Prime] (j t : ℍ → ℂ) : Prop where
  send : ∀ (g : ℂ ≃+* ℂ) (z w : ℍ) (X : IM), Mark (p*q) z X →
    g (j z) = j w →
    ∃ (Y : IM) (U : FM 2) (V : FM p),
      Move Y w w (g (alpha (p*q))) ∧
      IsUnit U ∧ U*red 2 X = red 2 Y*U ∧
      V.det ≠ 0 ∧ (V*red p X = red p Y*V ∨ V*red p X = -(red p Y*V)) ∧
      (∀ v : ZMod p, g (ZMod.stdAddChar v) = ZMod.stdAddChar (V.det*v)) ∧
      (U = 1 → g (j (twice z)) = j (twice w) ∧ g (t z) = t w) ∧
      (E*U = 1 → g (j (twice z)) = j (twice (Rot • w)) ∧ g (t z) = t (Rot • w))

variable {p q d : ℕ} {j t : ℍ → ℂ} {a b x : ℂ} {X Y : IM} {z w : ℍ}

lemma Move.complement (h : Move X z z (1-alpha d)) : Mark d z (1-X) := by
  constructor
  · simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (0:Fin 2) ≠ 1),
      Int.cast_sub,Int.cast_zero,Int.cast_one]
    linear_combination -h.top
  · simp only [Matrix.sub_apply,Matrix.one_apply_eq,Matrix.one_apply_ne (by decide : (1:Fin 2) ≠ 0),
      Int.cast_sub,Int.cast_zero,Int.cast_one]
    linear_combination -h.bot

lemma unsigned [Fact p.Prime] (h : Pair p q) (hx : Mark (p*q) z X)
    (hy : Move Y w w (alpha (p*q)) ∨ Move Y w w (1-alpha (p*q))) {R : FM p}
    (hn : R.det ≠ 0)
    (he : R*red p X = red p Y*R ∨ R*red p X = -(red p Y*R)) :
    R*red p X = red p Y*R := by
  refine he.resolve_right ?_
  intro bad
  have h₁ : X.trace = 1 := (trace_det (prod_pos h) hx).1
  have h₂ : Y.trace = 1 := by
    rcases hy with h0|h0
    · exact (trace_det (prod_pos h) h0).1
    · have ht := (trace_det (prod_pos h) h0.complement).1
      rw [Matrix.trace_sub, Matrix.trace_one] at ht
      simp at ht
      omega
  have tr (A : IM) (hA : A.trace = 1) : (red p A).trace = 1 := by
    rw [trace_fin_two] at hA ⊢
    simpa using congrArg (Int.castRingHom (ZMod p)) hA
  have e := congrArg (fun Q : FM p => (R.adjugate * Q).trace) bad
  rw [← Matrix.mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, trace_smul, tr X h₁,
    mul_neg, trace_neg, trace_mul_comm _ (red p Y * R), Matrix.mul_assoc, mul_adjugate,
    mul_smul_comm, mul_one, trace_smul, tr Y h₂,smul_eq_mul,mul_one] at e
  apply mul_ne_zero (two_ne h) hn
  linear_combination e

lemma roots (h : Pair p q) : ∃ a b : ℂ, a^2 = p ∧ b^2 = -(q : ℂ) ∧ rad (p*q) = a*b := by
  let a := (Real.sqrt p : ℂ)
  have ha : a^2 = (p : ℂ) := by
    rw [show a = (Real.sqrt p : ℂ) by rfl, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    simp
  have hn : a ≠ 0 := by
    intro he
    rw [he, zero_pow two_ne_zero] at ha
    exact (Nat.cast_ne_zero.mpr h.pp.ne_zero) ha.symm
  refine ⟨a,rad (p*q)/a,ha,?_,(mul_div_cancel₀ _ hn).symm⟩
  rw [div_pow, rad_sq, ha, Nat.cast_mul, neg_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr h.pp.ne_zero)]

namespace Charts
variable [Fact p.Prime] (A : Charts (p*q) j t) (h : Pair p q)
  (onto : Function.Surjective j) (T : Transport p q j t)
  (ha : a^2 = p) (hab : rad (p*q) = a*b)
include onto T hab

lemma stable (g : ℂ ≃+* ℂ) (gb : g b = b) (ga : g a = a ∨ g a = -a)
    (hm : x ∈ values j (p*q)) : g x ∈ values j (p*q) := by
  obtain ⟨z,X,hx,rfl⟩ := hm
  obtain ⟨w,hw⟩ := onto (g (j z))
  obtain ⟨Y,_,_,hy,_⟩ := T.send g z w X hx hw.symm
  rcases ga with ga | ga
  · have e : g (alpha (p*q)) = alpha (p*q) := by
      simp only [alpha,hab,map_div₀,map_add,map_one,map_mul,map_ofNat,ga,gb]
    rw [e] at hy
    exact ⟨w,Y,hy,hw⟩
  · have e : g (alpha (p*q)) = 1-alpha (p*q) := by
      simp only [alpha,hab,map_div₀,map_add,map_one,map_mul,map_ofNat,ga,gb]
      ring
    rw [e] at hy
    exact ⟨w,1-Y,hy.complement,hw⟩

include A h ha

lemma fixed (g : ℂ ≃+* ℂ) (gb : g b = b) (ga : g a = a) (hm : x ∈ values j (p*q)) :
    g x ∈ values j (p*q) ∧ (bright j p q (g x) ↔ bright j p q x) ∧
    next j (p*q) (g x) = g (next j (p*q) x) ∧ coord j t (p*q) (g x) = g (coord j t (p*q) x) := by
  obtain ⟨z,X,hx,rfl,_⟩ := A.ready h hm
  have hm' := stable onto T hab g gb (.inl ga) (x := j z) ⟨_,_,hx.1,rfl⟩
  obtain ⟨w,W,hn,hw,_⟩ := A.ready h hm'
  obtain ⟨Y,U,V,hy,hu,hux,hv,hvx,hχ,h₁,_⟩ := T.send g z w X hx.1 hw.symm
  have e : g (alpha (p*q)) = alpha (p*q) := by
    simp only [alpha,hab,map_div₀,map_add,map_one,map_mul,map_ofNat,ga,gb]
  rw [e] at hy
  have eq := unsigned h hx.1 (.inl hy) hv hvx
  have hs := (galois_square h.pp h.p8 ha g hv hχ).mp ga
  have hw' := hy.unique hn.1
  subst Y
  have hu' : U = 1 := by
    rw [hn.2,hx.2] at hux
    exact central_2 _ hux hu
  obtain ⟨e₁,e₂⟩ := h₁ hu'
  obtain ⟨r₁,r₂,_⟩ := A.regular hx
  obtain ⟨s₁,s₂,_⟩ := A.regular hn
  rw [← hw,r₁,r₂,s₁,s₂,A.bright_iff_mark h hx.1,A.bright_iff_mark h hy,
    bright_iff h hx.1 hy hv (Or.inl eq)]
  exact ⟨⟨w,W,hy,rfl⟩,by simp [hs],e₁.symm,e₂.symm⟩

lemma reversed (hf : (values j (p*q)).Finite) (g : ℂ ≃+* ℂ)
    (gb : g b = b) (ga : g a = -a) (hm : x ∈ values j (p*q)) :
    g x ∈ values j (p*q) ∧ (bright j p q (g x) ↔ ¬bright j p q x) ∧
    next j (p*q) (g (next j (p*q) x)) = g x ∧ g (coord j t (p*q) x) = 1 - coord j t (p*q) (g x) := by
  have hm' := stable onto T hab g gb (.inr ga) hm
  obtain ⟨w,W,hn,hw,_⟩ := A.ready h hm'
  obtain ⟨z,X,hx,rfl,_⟩ := A.ready h hm
  obtain ⟨Y,U,V,hy,hu,hux,hv,hvx,hχ,_,h₁⟩ := T.send g z w X hx.1 hw.symm
  have e : g (alpha (p*q)) = 1-alpha (p*q) := by
    simp only [alpha,hab,map_div₀,map_add,map_one,map_mul,map_ofNat,ga,gb]
    ring
  rw [e] at hy
  have eq := unsigned h hx.1 (.inr hy) hv hvx
  have hh : ¬ IsSquare V.det := by
    intro hs
    have hn' := (galois_square h.pp h.p8 ha g hv hχ).mpr hs
    have haz : a ≠ 0 := by
      intro he
      rw [he,zero_pow two_ne_zero] at ha
      exact (Nat.cast_ne_zero.mpr h.pp.ne_zero) ha.symm
    exact haz (by linear_combination ga/2 - hn'/2)
  have hw' : Y = 1-W := by
    rw [← hy.complement.unique hn.1,sub_sub_cancel]
  subst Y
  rw [map_sub,map_one,hn.2,hx.2] at hux
  rw [map_sub,map_one] at eq
  have hu' := interchange_2 U hux hu
  obtain ⟨e₁,e₂⟩ := h₁ hu'
  obtain ⟨r₁,r₂,_⟩ := A.regular hx
  obtain ⟨_,s₂,s₃⟩ := A.regular hn
  have back : next j (p*q) (prev j (p*q) (j w)) = j w := by
    have hi : Set.InjOn (next j (p*q)) (values j (p*q)) := by
      intro a' ha' b' hb' he
      have ea := (A.progress h ha').2.2.1
      have eb := (A.progress h hb').2.2.1
      exact ea.symm.trans ((congrArg _ he).trans eb)
    have surj := (hf.injOn_iff_bijOn_of_mapsTo
      (f := next j (p*q)) (fun _ e => (A.progress h e).1)).mp hi
    obtain ⟨u,hu',eu⟩ := surj.2.2 (show j w ∈ values j (p*q) from ⟨_,_,hn.1,rfl⟩)
    rw [← eu, (A.progress h hu').2.2.1]
  rw [← hw,r₁,r₂,s₂,e₁,e₂,← s₃,back,A.flip w W hn.1,
    A.bright_iff_mark h hx.1,A.bright_iff_mark h hn.1, bright_iff h hx.1 hn.1 hv (Or.inr eq)]
  exact ⟨⟨w,W,hn.1,rfl⟩,by simp [hh],rfl,rfl⟩

end Charts

theorem trace_of_system [Fact p.Prime] (h : Pair p q) (A : Charts (p*q) j t)
    (onto : Function.Surjective j) (T : Transport p q j t)
    (hf : (values j (p*q)).Finite)
    (ho : Odd (hf.subset (Set.inter_subset_left (t := {x | bright j p q x}))).toFinset.card) :
    Trace p q := by
  obtain ⟨a,b,ha,hb,hab⟩ := roots h
  have data : PathData (values j (p*q)) (bright j p q) (next j (p*q)) (coord j t (p*q)) a b := by
    refine ⟨hf,ho,fun _ e => (A.progress h e).1,fun _ e => (A.progress h e).2.1,
      ?_, fun _ e => (A.progress h e).2.2.2.1, fun _ e => (A.progress h e).2.2.2.2,
      fun g gb ga _ e => A.fixed h onto T ha hab g gb ga e,
      fun g gb ga _ e => A.reversed h onto T ha hab hf g gb ga e⟩
    intro i hi k hk he
    have ei := (A.progress h hi).2.2.1
    have ek := (A.progress h hk).2.2.1
    exact ei.symm.trans ((congrArg _ he).trans ek)
  exact data.trace ha hb (by rw [Sum.cusp_double,Sum.S_double])

end
end HqqTwin.CM
end

section
namespace HqqTwin.CM
noncomputable section
open UpperHalfPlane
open scoped Classical

variable {p q d : ℕ} {j t : ℍ → ℂ} {z : ℍ} {X : IM} {x : ℂ}

lemma obtained_form (hd : 0 < d) (hx : Mark d z X) :
    ∃ a b c, TwinReal.Form d z a b c :=
  ⟨_,_,_,mark_shape hd hx⟩

lemma odd_mark (h : Pair p q) {a b c : ℤ} (hf : TwinReal.Form (p*q) z a b c) :
    Mark (p*q) z (formMatrix a b c) := by
  obtain ⟨ha,he,hr⟩ := hf
  refine mark_of_form ha ?_ he hr
  rw [mul_assoc] at he
  have ho : b^2 % 2 = 1 := by have := prod_mod h; omega
  rw [sq,Int.mul_emod] at ho
  by_contra hn
  rw [show b % 2 = 0 by omega] at ho
  contradiction

namespace Charts
variable [Fact p.Prime] (A : Charts (p*q) j t) (h : Pair p q)
include A h

omit [Fact p.Prime] in
theorem fin : (values j (p*q)).Finite := by
  refine (TwinReal.finite (prod_pos h) (j := j) A.orbit).subset ?_
  rintro x ⟨z,X,hx,rfl⟩
  obtain ⟨a,b,c,hf⟩ := obtained_form (prod_pos h) hx
  exact ⟨z,a,b,c,hf,rfl⟩

theorem odd_colour (hf : (values j (p*q)).Finite) :
    Odd (hf.subset (Set.inter_subset_left (t := {x | bright j p q x}))).toFinset.card := by
  let S := hf.subset (Set.inter_subset_left (t := {x | bright j p q x}))
  let R := TwinReal.make (prod_pos h) (j := j) A.orbit
  let u := j (R.point 1)
  let v := j (R.point q)
  have mem (x) : x ∈ S.toFinset ↔ x ∈ values j (p*q) ∧ bright j p q x := by
    simp
  obtain ⟨hu,hv⟩ := TwinReal.representatives R h
  have hx := odd_mark h (z := R.point 1) hu
  have hy := odd_mark h (z := R.point q) hv
  have h₀ : u ∈ S.toFinset := by
    refine (mem _).mpr ⟨⟨_,_,hx,rfl⟩,(A.bright_iff_mark h hx).mpr ?_⟩
    rw [bright_first h hx (by simp [formMatrix])]
    simp [formMatrix]
  have h₁ : ¬bright j p q v := by
    unfold v
    have ne : (q : ZMod p) ≠ 0 := fun he => h.nonsq (by rw [he]; exact IsSquare.zero)
    rw [A.bright_iff_mark h hy, bright_first h hy (by simpa [formMatrix] using ne)]
    simpa [formMatrix] using h.nonsq
  let f (x : ℂ) := j (J • rep j (p*q) x)
  have on (z : ℍ) (X : IM) (hz : Mark (p*q) z X) : f (j z) = j (J • z) := by
    obtain ⟨g,V,hV⟩ := normalize h hz
    have hm : ∃ y, ∃ Y, Normal (p*q) y Y ∧ j y = j z := ⟨_,V,hV,A.j_sl _ _⟩
    unfold f rep
    rw [dite_eq_left hm]
    obtain ⟨_,_,he⟩ := hm.choose_spec
    exact TwinReal.reflect_eq R he
  apply odd_fixed h₀ f
  · intro x hx
    obtain ⟨⟨z,X,hz,rfl⟩,hb⟩ := (mem x).mp hx
    rw [on z X hz]
    have h' := mirror_mark (prod_pos h) hz
    exact (mem _).mpr ⟨⟨_,_,h',rfl⟩,(A.bright_iff_mark h h').mpr
      ((mirror_bright h hz).mpr ((A.bright_iff_mark h hz).mp hb))⟩
  · intro x hx
    obtain ⟨⟨z,X,hz,rfl⟩,_⟩ := (mem x).mp hx
    rw [on z X hz,on _ _ (mirror_mark (prod_pos h) hz),← mul_smul,← sq,J_sq,one_smul]
  · intro x hx
    obtain ⟨⟨z,X,hz,rfl⟩,hb⟩ := (mem x).mp hx
    obtain ⟨a,b,c,hform⟩ := obtained_form (prod_pos h) hz
    rw [on _ _ hz,eq_comm]
    have hr : j z = j (J • z) ↔ j z = u ∨ j z = v :=
      TwinReal.classify R h (z := z) (a := a) (b := b) (c := c) hform (coe_J_smul z)
    exact hr.trans (or_iff_left (fun e => h₁ (e ▸ hb)))

theorem trace_from_transport (onto : Function.Surjective j) (T : Transport p q j t) :
    Trace p q :=
  trace_of_system h A onto T (A.fin h) (A.odd_colour h (A.fin h))

end Charts

end
end HqqTwin.CM
end
