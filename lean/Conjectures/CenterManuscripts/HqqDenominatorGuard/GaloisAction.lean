import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.PrimePairs

section
namespace HqqTwin.Sum
noncomputable section
open Cardinal Polynomial

/-- Change a single generator, then extend through transcendence bases.
Both coefficient rings are countable since they are images of ℚ[X]. -/
private lemma move_generator {x y : ℂ} (hxy : IsConjRoot ℚ x y) :
    ∃ g : ℂ ≃+* ℂ, g x = y := by
  let f := aeval (R := ℚ) x
  let g := aeval (R := ℚ) y
  have hk : RingHom.ker f = RingHom.ker g := by
    unfold f g
    rw [minpoly.ker_aeval_eq_span_minpoly, minpoly.ker_aeval_eq_span_minpoly, hxy]
  let e := (Ideal.quotientKerEquivRange f).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℚ hk).trans (Ideal.quotientKerEquivRange g))
  have he (t : ℚ[X]) : e (f.rangeRestrict t) = g.rangeRestrict t := by
    let j := (Ideal.quotientEquivAlgOfEq ℚ hk).trans (Ideal.quotientKerEquivRange g)
    exact congrArg j ((Ideal.quotientKerEquivRange f).symm_apply_apply t)
  let _ : Countable f.range := Function.Surjective.countable f.rangeRestrict_surjective
  let _ : Countable g.range := Function.Surjective.countable g.rangeRestrict_surjective
  have big : ℵ₀ < #ℂ := by rw [mk_complex]; exact aleph0_lt_continuum
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis f.range ℂ
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis g.range ℂ
  have hs' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 big
  have ht' := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ ht mk_le_aleph0 big
  obtain ⟨i⟩ := Cardinal.eq.mp (hs'.symm.trans ht')
  have hu := ht.comp_equiv i
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let _ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hu
  let r := hs.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s e.toRingEquiv).trans hu.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ r, ?_⟩
  have aux (w : ℚ[X]) : IsAlgClosure.equivOfEquiv ℂ ℂ r (f w) = g w := by
    simpa [r, he] using! IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ r
      (algebraMap f.range _ (f.rangeRestrict w))
  simpa [f, g] using aux X

lemma rational {x : ℂ} (h : ∀ g : ℂ ≃+* ℂ, g x = x) :
    ∃ r : ℚ, (r : ℂ) = x := by
  have alg : IsAlgebraic ℚ x := by
    by_contra hn
    have ht : ¬ IsAlgebraic ℚ (x + 1) := by
      intro ht
      exact hn (by simpa using ht.sub (isAlgebraic_one : IsAlgebraic ℚ (1 : ℂ)))
    have he : IsConjRoot ℚ x (x + 1) := by
      rw [IsConjRoot, minpoly.eq_zero (fun h => hn h.isAlgebraic),
        minpoly.eq_zero (fun h => ht h.isAlgebraic)]
    obtain ⟨g, hg⟩ := move_generator he
    rw [h g] at hg
    exact one_ne_zero (add_left_cancel (show x + 1 = x + 0 by rw [add_zero, ← hg]))
  have hx : x ∈ (⊥ : Subalgebra ℚ ℂ) := by
    by_contra hn
    obtain ⟨y, hne, hxy⟩ := (notMem_iff_exists_ne_and_isConjRoot
      (minpoly.irreducible alg.isIntegral).separable (IsAlgClosed.splits _)).mp hn
    obtain ⟨g, hg⟩ := move_generator hxy
    exact hne ((h g).symm.trans hg)
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hx
  exact ⟨r, by simpa using hr⟩

abbrev cc : ℂ ≃+* ℂ := Complex.conjAe.toRingEquiv

lemma cc_cc (x : ℂ) : cc (cc x) = x := by
  change star (star x) = x
  exact star_star x

lemma cc_root {p : ℕ} {a : ℂ} (ha : a^2 = p) : cc a = a := by
  have hr := congrArg Complex.re ha
  have hi := congrArg Complex.im ha
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im] at hr hi
  have hz : a.im = 0 := by
    have hm : a.re * a.im = 0 := by linarith
    rcases mul_eq_zero.mp hm with hh | hh
    · rw [hh] at hr
      nlinarith [Nat.cast_nonneg (α := ℝ) p]
    · exact hh
  change star a = a
  apply Complex.ext <;> simp [hz]

lemma cc_neg_root {q : ℕ} {b : ℂ} (hb : b^2 = -(q : ℂ)) : cc b = -b := by
  have hr := congrArg Complex.re hb
  have hi := congrArg Complex.im hb
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.natCast_re, Complex.natCast_im] at hr hi
  have hz : b.re = 0 := by
    have hm : b.re * b.im = 0 := by linarith
    rcases mul_eq_zero.mp hm with hh | hh
    · exact hh
    · rw [hh] at hr
      nlinarith [Nat.cast_nonneg (α := ℝ) q]
  change star b = -b
  apply Complex.ext <;> simp [hz]

lemma signs {p q : ℕ} {a b : ℂ} (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (g : ℂ ≃+* ℂ) : (g a = a ∨ g a = -a) ∧ (g b = b ∨ g b = -b) := by
  constructor
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, ha, map_natCast]
  · apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [← map_pow, hb, map_neg, map_natCast]

lemma flip {p q : ℕ} {a b : ℂ} (hp : p.Prime) (ha : a^2 = p) (hb : b^2 = -(q : ℂ)) :
    ∃ g : ℂ ≃+* ℂ, g a = -a ∧ g b = b := by
  have h : ¬ ∀ g : ℂ ≃+* ℂ, g a = a := by
    intro h
    obtain ⟨r,hr⟩ := rational h
    rw [← hr] at ha
    have hsq : r^2 = (p : ℚ) := by exact_mod_cast ha
    exact hp.not_isSquare (Rat.isSquare_natCast_iff.mp
      ((isSquare_iff_exists_sq _).mpr ⟨r, hsq.symm⟩))
  obtain ⟨g,hg⟩ := not_forall.mp h
  obtain ⟨hs,hs'⟩ := signs ha hb g
  have hga := hs.resolve_left hg
  rcases hs' with hgb | hgb
  · exact ⟨g,hga,hgb⟩
  · refine ⟨g.trans cc, ?_, ?_⟩
    · change cc (g a) = -a
      rw [hga, map_neg, cc_root ha]
    · change cc (g b) = b
      rw [hgb, map_neg, cc_neg_root hb, neg_neg]

end
end HqqTwin.Sum
end

section
namespace HqqTwin.Sum
noncomputable section

variable {p q : ℕ}

/-- Clear only the denominator of the first coordinate. The new integer
p (num² - d den²) is a square in ℚ and therefore a square in ℤ. -/
private lemma norm_residue (hp : p.Prime) {x y : ℚ} {d : ℤ}
    (he : x^2 - p*y^2 = d) : IsSquare (d : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let m : ℤ := x.num^2 - d * (x.den : ℤ)^2
  have hs : IsSquare ((p : ℤ) * m) := by
    rw [← Rat.isSquare_intCast_iff]
    refine (isSquare_iff_exists_sq _).mpr ⟨(p : ℚ) * x.den * y, ?_⟩
    have hnum : (x.num : ℚ) = x * x.den :=
      (div_eq_iff (show (x.den : ℚ) ≠ 0 by exact_mod_cast x.den_ne_zero)).mp x.num_div_den
    unfold m
    push_cast
    rw [hnum, ← he]
    ring
  have hd : (p : ℤ) ∣ m := prime.squarefree.dvd_of_isSquare_mul hs
  have heq : (x.num : ZMod p)^2 = (d : ZMod p) * (x.den : ZMod p)^2 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hd
    unfold m at h
    push_cast at h
    exact sub_eq_zero.mp h
  have hden : (x.den : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at heq
    have hnum := (ZMod.intCast_zmod_eq_zero_iff_dvd x.num p).mp (sq_eq_zero_iff.mp heq)
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Int.natCast_dvd.mp hnum)
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)) x.reduced
  exact (isSquare_iff_exists_sq _).mpr ⟨(x.num : ZMod p) / x.den, by
    rw [div_pow, heq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]⟩

private lemma norm_ne_two (h : Pair p q) {x y : ℚ}
    (hn : x^2 - p*y^2 = 2 ∨ x^2 - p*y^2 = -2) : False := by
  let _ : Fact p.Prime := ⟨h.pp⟩
  have hp : p ≠ 2 := by have := h.lp; omega
  have hp8 := h.p8
  rcases hn with hpos | hneg
  · have hr : IsSquare (2 : ZMod p) := by
      simpa using norm_residue h.pp (d := 2) (x := x) (y := y) (by simpa using hpos)
    have := (ZMod.exists_sq_eq_two_iff hp).mp hr
    omega
  · have hr : IsSquare (-2 : ZMod p) := by
      simpa using norm_residue h.pp (d := -2) (x := x) (y := y) (by simpa using hneg)
    have := (ZMod.exists_sq_eq_neg_two_iff hp).mp hr
    omega

/-- In particular the equation v²pq = 1 has no rational solution. -/
lemma quartic_first_ne (h : Pair p q) {u v : ℚ} (he : 1 - u^4 = (p : ℚ)*q*v^2) :
    u ≠ 0 := by
  rintro rfl
  have hv : (p : ℚ)*q*v^2 = 1 := by simpa using he.symm
  have hs : IsSquare (p*q : ℕ) := Rat.isSquare_natCast_iff.mp (by
    rw [Nat.cast_mul]
    refine (isSquare_iff_exists_sq _).mpr ⟨(p : ℚ)*q*v, ?_⟩
    linear_combination -((p : ℚ)*q) * hv)
  have hd : p ∣ q := (Nat.prime_iff.mp h.pp).squarefree.dvd_of_isSquare_mul hs
  have heq := (Nat.prime_dvd_prime_iff_eq h.pp h.qp).mp hd
  have hp8 := h.p8
  have hq8 := h.q8
  omega

/-- Abstract quadratic norm obstruction. Only the action on √p and on r
is required. No chosen automorphism has to square to the identity on ℂ. -/
lemma norm_obstruction (h : Pair p q) {a b r : ℂ} (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (fixed : ∀ g : ℂ ≃+* ℂ, g a = a → g r = r)
    (other : ∀ g : ℂ ≃+* ℂ, g a = -a → (r * g r)^2 = 4) : False := by
  obtain ⟨s, hsa, _⟩ := flip h.pp ha hb
  have compare (g k : ℂ ≃+* ℂ) (he : g a = k a) : g r = k r := by
    have hk := fixed (g.trans k.symm) (by
      change k.symm (g a) = a
      rw [he, k.symm_apply_apply])
    exact k.symm.injective (hk.trans (k.symm_apply_apply r).symm)
  have orbit (g : ℂ ≃+* ℂ) :
      (g a = a ∧ g r = r ∧ g (s r) = s r) ∨
      (g a = -a ∧ g r = s r ∧ g (s r) = r) := by
    rcases (signs ha hb g).1 with he | he
    · refine Or.inl ⟨he, fixed g he, compare (s.trans g) s ?_⟩
      change g (s a) = s a
      rw [hsa, map_neg, he]
    · refine Or.inr ⟨he, compare g s (he.trans hsa.symm), fixed (s.trans g) ?_⟩
      change g (s a) = a
      rw [hsa, map_neg, he, neg_neg]
  obtain ⟨x, hx⟩ := rational (x := (r + s r)/2) (by
    intro g
    rw [map_div₀, map_add, map_ofNat]
    rcases orbit g with ⟨_,hr,hs⟩ | ⟨_,hr,hs⟩
    · rw [hr,hs]
    · rw [hr,hs,add_comm])
  obtain ⟨y, hy⟩ := rational (x := (r - s r)/(2*a)) (by
    intro g
    rw [map_div₀, map_sub, map_mul, map_ofNat]
    rcases orbit g with ⟨hg,hr,hs⟩ | ⟨hg,hr,hs⟩
    · rw [hr,hs,hg]
    · rw [hr,hs,hg, mul_neg, ← neg_sub, neg_div_neg_eq])
  have han : a ≠ 0 := by
    intro hz
    have hn : (p : ℂ) ≠ 0 := by exact_mod_cast h.pp.ne_zero
    exact hn (by simpa [hz] using ha.symm)
  have he : (x : ℂ)^2 - p*(y : ℂ)^2 = r*s r := by
    rw [hx, hy, ← ha]
    field_simp
    ring
  have hh := other s hsa
  rw [← he] at hh
  have hn : (x^2 - (p : ℚ)*y^2)^2 = (2 : ℚ)^2 := by
    have h4 : (x^2 - (p : ℚ)*y^2)^2 = 4 := by exact_mod_cast hh
    norm_num [h4]
  exact norm_ne_two h (sq_eq_sq_iff_eq_or_eq_neg.mp hn)

end
end HqqTwin.Sum
end

section
namespace HqqTwin.Sum
noncomputable section
open WeierstrassCurve Affine

def S : APt := .some 0 0 (smooth_iff.mpr (by norm_num))

lemma S_ne : S ≠ 0 := Point.some_ne_zero _

lemma act_comp (g k : ℂ ≃+* ℂ) (P : APt) :
    action (g.trans k) P = action k (action g P) := by
  cases P <;> rfl

lemma act_cusp (g : ℂ ≃+* ℂ) : action g cusp = cusp := by
  unfold cusp
  rw [action_some, Point.some.injEq]
  constructor <;> rw [map_ofNat]

lemma act_S (g : ℂ ≃+* ℂ) : action g S = S := by
  unfold S
  rw [action_some, Point.some.injEq]
  constructor <;> simp

lemma neg_y (x y : ℂ) : A.negY x y = -y := by simp [model_eq]

lemma S_double : S + S = 0 := by
  apply Point.add_self_of_Y_eq
  rw [neg_y, neg_zero]

lemma S_neg : -S = S := neg_eq_of_add_eq_zero_left S_double

lemma cusp_double : cusp + cusp = S := by
  have h : (4 : ℂ) ≠ A.negY 2 4 := by rw [neg_y]; norm_num
  unfold cusp S
  rw [Point.add_self_of_Y_ne h, Point.some.injEq, slope_of_Y_ne rfl h]
  norm_num [addX, addY, negAddY, negY, model_eq]

lemma act_T {T : APt} (hT : T = cusp ∨ T = -cusp) (g : ℂ ≃+* ℂ) :
    action g T = T := by
  rcases hT with rfl | rfl
  · exact act_cusp g
  · rw [map_neg, act_cusp]

lemma double_T {T : APt} (hT : T = cusp ∨ T = -cusp) : T + T = S := by
  rcases hT with rfl | rfl
  · exact cusp_double
  · rw [← neg_add, cusp_double, S_neg]

lemma affine_ne_S {P : APt} (hp : P ≠ 0) (hs : P ≠ S) :
    ∃ x y : ℂ, ∃ h : A.Nonsingular x y, P = .some x y h ∧ x ≠ 0 := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    refine ⟨x,y,h,rfl,fun hx => hs ?_⟩
    have hy := smooth_iff.mp h
    rw [S, Point.some.injEq]
    exact ⟨hx, sq_eq_zero_iff.mp (by simpa [hx] using hy)⟩

/-- Translating the negative point by S preserves the sign of y/x. -/
lemma sub_coords {x y : ℂ} (h : A.Nonsingular x y) (hx : x ≠ 0)
    {u v : ℂ} (h' : A.Nonsingular u v)
    (he : Point.some u v h' = S - Point.some x y h) :
    u = 4/x ∧ v = 4*y/x^2 := by
  have hn : (0 : ℂ) ≠ x := Ne.symm hx
  rw [sub_eq_add_neg, Point.neg_some, S, Point.add_of_X_ne hn, Point.some.injEq,
    slope_of_X_ne hn] at he
  have hex := smooth_iff.mp h
  have hx' : u = 4/x := by
    rw [he.1]
    simp [model_eq, addX, negY]
    field_simp
    linear_combination hex
  refine ⟨hx', ?_⟩
  have hv := he.2
  unfold addY negAddY at hv
  rw [neg_y, ← he.1, neg_y, hx'] at hv
  rw [hv]
  field_simp
  ring

lemma add_coords {x y : ℂ} (h : A.Nonsingular x y) (hx : x ≠ 0)
    {u v : ℂ} (h' : A.Nonsingular u v)
    (he : Point.some u v h' = S + Point.some x y h) :
    u = 4/x ∧ v = -(4*y/x^2) := by
  have he' : Point.some u v h' = S - (-Point.some x y h) := by
    rw [sub_neg_eq_add, he]
  rw [Point.neg_some] at he'
  obtain ⟨hu,hv⟩ := sub_coords _ hx h' he'
  rw [neg_y] at hv
  exact ⟨hu, by rw [hv]; ring⟩

def root (x y : ℂ) : ℂ := (x^2-4)/(2*y)

lemma root_add_S {x y : ℂ} (h : A.Nonsingular x y) (hx : x ≠ 0)
    {u v : ℂ} (h' : A.Nonsingular u v)
    (he : Point.some u v h' = S + Point.some x y h) :
    root u v = root x y := by
  obtain ⟨hu,hv⟩ := add_coords h hx h' he
  rw [hu,hv]
  unfold root
  by_cases hy : y = 0
  · simp [hy]
  field_simp
  ring

lemma double_coords {x y : ℂ} (h : A.Nonsingular x y)
    (hd : Point.some x y h + Point.some x y h ≠ 0) :
    ∃ w : ℂ, ∃ hw : A.Nonsingular ((root x y)^2) w,
      Point.some x y h + Point.some x y h = .some _ _ hw := by
  have hn : y ≠ A.negY x y := fun hy => hd (Point.add_self_of_Y_eq hy)
  have hy : y ≠ 0 := fun hy => hn (by rw [neg_y, hy, neg_zero])
  have he : A.addX x x (A.slope x x y y) = (root x y)^2 := by
    rw [slope_of_Y_ne rfl hn]
    simp [model_eq, addX, negY, root, sub_neg_eq_add, ← two_mul]
    field_simp
    linear_combination -8*x * (smooth_iff.mp h)
  rw [Point.add_self_of_Y_ne hn, ← he]
  exact ⟨_, _, rfl⟩

/-- A point above the exceptional x-coordinate is one of the two cusps. -/
lemma cusp_of_x {x y : ℂ} (h : A.Nonsingular x y) (hx : x = 2) :
    Point.some x y h = cusp ∨ Point.some x y h = -cusp :=
  (Point.X_eq_iff (h₁ := h) (h₂ := smooth_iff.mpr
    (show (4 : ℂ)^2 = (2 : ℂ)^3 + 4*2 by norm_num))).mp hx

end
end HqqTwin.Sum
end

section
namespace HqqTwin
noncomputable section

namespace Sum
open WeierstrassCurve Affine

variable {p q : ℕ} {a b : ℂ} {Z T : APt}

def Rules (a b : ℂ) (Z T : APt) : Prop :=
  ∀ g : ℂ ≃+* ℂ, g b = b →
    (g a = a → action g Z = Z) ∧ (g a = -a → Z + action g Z = T)

/-- The effect of an arbitrary automorphism is determined by its two signs. -/
lemma act_rule (hz : Rules a b Z T) (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (hT : T = cusp ∨ T = -cusp) (g : ℂ ≃+* ℂ) :
    (g a = a → action g Z = (if g b = b then Z else action cc Z)) ∧
    (g a = -a → action g Z = T - (if g b = b then Z else action cc Z)) := by
  by_cases hgb : g b = b
  · rw [ite_eq_left hgb]
    exact ⟨(hz g hgb).1, fun hg => eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans ((hz g hgb).2 hg))⟩
  rw [ite_eq_right hgb]
  have hgb' := (signs ha hb g).2.resolve_left hgb
  have aux := hz (g.trans cc) (by
    rw [RingEquiv.trans_apply, hgb', map_neg, cc_neg_root hb, neg_neg])
  rw [act_comp] at aux
  have invol (Q : APt) : action cc (action cc Q) = Q := by
    cases Q with
    | zero => rfl
    | some x y h =>
      rw [action_some, action_some, Point.some.injEq, cc_cc, cc_cc]
      exact ⟨rfl, rfl⟩
  constructor
  · intro hg
    have e := congrArg (action cc) (aux.1 (by rw [RingEquiv.trans_apply, hg, cc_root ha]))
    rwa [invol] at e
  · intro hg
    have e := congrArg (action cc) (aux.2 (by
      rw [RingEquiv.trans_apply, hg, map_neg, cc_root ha]))
    rw [map_add, invol, act_T hT] at e
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans e)

def total (Z T : APt) : APt := Z - action cc Z + T

lemma total_action (h : Pair p q) (hz : Rules a b Z T) (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (hT : T = cusp ∨ T = -cusp) (g : ℂ ≃+* ℂ) :
    (g (a*b) = a*b ∧ action g (total Z T) = total Z T) ∨
    (g (a*b) = -(a*b) ∧ action g (total Z T) = S - total Z T) := by
  have H := act_rule hz ha hb hT g
  have H' := act_rule hz ha hb hT (cc.trans g)
  have hb0 : b ≠ 0 := by
    intro he
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast h.qp.ne_zero
    exact hq0 (by simpa [he] using hb.symm)
  have hbn : -b ≠ b := by
    intro he
    apply hb0
    linear_combination -1/2 * he
  simp only [RingEquiv.trans_apply, cc_root ha, cc_neg_root hb, map_neg, act_comp] at H'
  unfold total
  rw [map_mul, map_add, map_sub, act_T hT g]
  rcases signs ha hb g with ⟨ha' | ha', hb' | hb'⟩
  · left
    rw [H.1 ha', H'.1 ha', hb', ha', ite_eq_left rfl, ite_eq_right hbn]
    exact ⟨rfl, rfl⟩
  · right
    rw [H.1 ha', H'.1 ha', hb', ha', neg_neg, ite_eq_right hbn, ite_eq_left rfl, mul_neg]
    refine ⟨rfl, ?_⟩
    rw [← double_T hT]
    abel
  · right
    rw [H.2 ha', H'.2 ha', hb', ha', ite_eq_left rfl, ite_eq_right hbn, neg_mul]
    refine ⟨rfl, ?_⟩
    rw [← double_T hT]
    abel
  · left
    rw [H.2 ha', H'.2 ha', hb', ha', neg_neg, ite_eq_right hbn, ite_eq_left rfl, neg_mul_neg]
    exact ⟨rfl, by abel⟩

lemma total_conj (Z : APt) (hT : T = cusp ∨ T = -cusp) :
    action cc (total Z T) = S - total Z T := by
  have inv : action cc (action cc Z) = Z := by
    cases Z with
    | zero => rfl
    | some x y h =>
      rw [action_some, action_some, Point.some.injEq]
      exact ⟨cc_cc _, cc_cc _⟩
  unfold total
  rw [map_add, map_sub, act_T hT, inv, ← double_T hT]
  abel

/-- If the total were a cusp, translating Z by S would account for
complex conjugation. In that case the doubling square root descends. -/
lemma exclude_cusps (h : Pair p q) (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (hT : T = cusp ∨ T = -cusp) (hz : Rules a b Z T)
    (bad : total Z T = cusp ∨ total Z T = -cusp) : False := by
  have hdiff : action cc Z = Z ∨ action cc Z = S + Z := by
    unfold total at bad
    have hc := cusp_double
    have hd : action cc Z = Z + T - (Z - action cc Z + T) := by abel
    rcases hT with hT' | hT' <;> rw [hT'] at bad hd <;> rcases bad with e | e
    · left
      rw [e] at hd
      exact hd.trans (by abel)
    · right
      rw [e] at hd
      rw [← hc]
      exact hd.trans (by abel)
    · right
      rw [e] at hd
      rw [← S_neg, ← hc]
      exact hd.trans (by abel)
    · left
      rw [e] at hd
      exact hd.trans (by abel)
  obtain ⟨s, hsa, hsb⟩ := flip h.pp ha hb
  have hd : Z + Z ≠ 0 := by
    intro he
    have ht := (hz s hsb).2 hsa
    have he' : action s Z + action s Z = 0 := by rw [← map_add, he, map_zero]
    apply S_ne
    rw [← double_T hT, ← ht, add_add_add_comm, he, he', zero_add]
  have hn : Z ≠ 0 := fun he => hd (by rw [he, add_zero])
  have hs : Z ≠ S := fun he => hd (by rw [he, S_double])
  obtain ⟨x,y,he,rfl,hx⟩ := affine_ne_S hn hs
  let r := root x y
  obtain ⟨w,hw,hdbl⟩ := double_coords he hd
  have hcc : cc r = r := by
    change cc (root x y) = root x y
    rw [root, map_div₀, map_sub, map_pow, map_mul, map_ofNat, map_ofNat]
    change root (cc x) (cc y) = root x y
    rw [action_some] at hdiff
    rcases hdiff with e | e
    · obtain ⟨h1,h2⟩ := Point.some.inj e
      rw [h1,h2]
    · exact root_add_S he hx _ e
  have hfixed (g : ℂ ≃+* ℂ) (hg : g a = a) : g r = r := by
    have e := (act_rule hz ha hb hT g).1 hg
    by_cases hgb : g b = b
    · rw [ite_eq_left hgb, action_some, Point.some.injEq] at e
      simp only [r, root, map_div₀, map_sub, map_mul, map_pow, map_ofNat, e.1, e.2]
    · rw [ite_eq_right hgb, action_some, action_some, Point.some.injEq] at e
      have hgr : g r = cc r := by
        simp only [r, root, map_div₀, map_sub, map_mul, map_pow, map_ofNat, e.1, e.2]
      exact hgr.trans hcc
  have hother (g : ℂ ≃+* ℂ) (hg : g a = -a) : (r * g r)^2 = 4 := by
    have eg := (act_rule hz ha hb hT g).2 hg
    have ee : action g (.some x y he) + action g (.some x y he) =
        S - (.some x y he + (.some x y he : APt)) := by
      rw [eg, ← double_T hT]
      split
      · abel
      · rcases hdiff with e | e
        · rw [e]; abel
        · rw [e]
          rw [show T - (S + Point.some x y he) + (T - (S + Point.some x y he)) =
            T + T - (Point.some x y he + Point.some x y he) - (S + S) by abel,
            S_double, sub_zero]
    have em := congrArg (action g) hdbl
    rw [map_add, ee, hdbl, action_some] at em
    have hr : (root x y)^2 ≠ 0 := by
      intro h0
      have hw0 := smooth_iff.mp hw
      have hz0 : w = 0 := sq_eq_zero_iff.mp (by simpa [h0] using hw0)
      have heS : Point.some _ _ hw = S := by rw [S, Point.some.injEq]; exact ⟨h0,hz0⟩
      rw [heS, sub_self] at em
      exact Point.some_ne_zero _ em.symm
    have eu := (sub_coords hw hr _ em.symm).1
    rw [map_pow] at eu
    change (root x y * g (root x y))^2 = 4
    rw [mul_pow, eu, mul_div_cancel₀ _ hr]
  exact norm_obstruction h ha hb hfixed hother

private lemma extract {P : APt} (h : Pair p q) (ha : a^2 = p) (hb : b^2 = -(q : ℂ))
    (hc : action cc P = S - P)
    (hg : ∀ g : ℂ ≃+* ℂ,
      (g (a*b) = a*b ∧ action g P = P) ∨
      (g (a*b) = -(a*b) ∧ action g P = S - P))
    (hn : ¬ (P = cusp ∨ P = -cusp)) : Quartic p q := by
  have hp0 : P ≠ 0 := by
    intro hz
    rw [hz, map_zero, sub_zero] at hc
    exact S_ne hc.symm
  have hps : P ≠ S := by
    intro hz
    rw [hz, act_S, sub_self] at hc
    exact S_ne hc
  obtain ⟨x,y,he,rfl,hx⟩ := affine_ne_S hp0 hps
  have ht : (a*b)^2 = -(p : ℂ)*q := by rw [mul_pow, ha, hb]; ring
  have ht0 : a*b ≠ 0 := by
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast h.pp.ne_zero
    have hq : (q : ℂ) ≠ 0 := by exact_mod_cast h.qp.ne_zero
    intro hz
    exact mul_ne_zero (neg_ne_zero.mpr hp) hq (ht.symm.trans (by rw [hz]; norm_num))
  have inv (g : ℂ ≃+* ℂ) : g (y/(2*x)) = y/(2*x) ∧
      g ((x-4/x)/(4*(a*b))) = (x-4/x)/(4*(a*b)) := by
    simp only [map_div₀, map_mul, map_ofNat, map_sub]
    rcases hg g with ⟨hd, hp⟩ | ⟨hd, hp⟩
    · rw [action_some, Point.some.injEq] at hp
      rw [map_mul] at hd
      rw [hp.1, hp.2, hd]
      exact ⟨rfl, rfl⟩
    · rw [action_some] at hp
      obtain ⟨h1,h2⟩ := sub_coords he hx _ hp
      rw [map_mul] at hd
      rw [h1,h2,hd]
      constructor
      · field_simp
      · rw [div_div_cancel₀ (by norm_num : (4 : ℂ) ≠ 0), ← neg_sub,
          mul_neg, neg_div_neg_eq]
  obtain ⟨u,hu⟩ := rational (fun g => (inv g).1)
  obtain ⟨v,hv⟩ := rational (fun g => (inv g).2)
  have hur : (u : ℂ)^2 = (x + 4/x)/4 := by
    rw [hu]
    field_simp
    linear_combination 4 * (smooth_iff.mp he)
  have hvr : (v : ℂ) * (4*(a*b)) = x-4/x := (eq_div_iff (by
    exact mul_ne_zero (by norm_num) ht0)).mp hv
  have heq : 1 - (u : ℂ)^4 = (p : ℂ)*q*(v : ℂ)^2 := by
    have h1 := congrArg (fun z : ℂ => z^2) hvr
    change ((v : ℂ) * (4*(a*b)))^2 = (x-4/x)^2 at h1
    rw [mul_pow, mul_pow, ht] at h1
    rw [show (u : ℂ)^4 = ((u : ℂ)^2)^2 by ring, hur]
    have hid : x * (4/x) = 4 := mul_div_cancel₀ _ hx
    linear_combination 1/16 * h1 - 1/4 * hid
  have hrat : 1 - u^4 = (p : ℚ)*q*v^2 := by exact_mod_cast heq
  refine ⟨u,v,quartic_first_ne h hrat,?_,hrat⟩
  intro hz
  rw [hz, Rat.cast_zero, zero_mul] at hvr
  have hxx : x^2 = (2 : ℂ)^2 := by
    have hh := (eq_div_iff hx).mp (sub_eq_zero.mp hvr.symm)
    rw [sq, hh]
    norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxx with ht' | ht'
  · exact hn (cusp_of_x he ht')
  · rw [ht'] at hur
    norm_num at hur
    have hbad : u^2 = (-1 : ℚ) := by exact_mod_cast hur
    nlinarith [sq_nonneg u]

end Sum

open HqqTwin.Sum in
theorem quartic_of_trace {p q : ℕ} (h : Pair p q) (ht : Trace p q) : Quartic p q := by
  obtain ⟨a,b,ha,hb,Z,T,hT,hz⟩ := ht
  exact Sum.extract h ha hb (total_conj Z hT) (total_action h hz ha hb hT)
    (exclude_cusps h ha hb hT hz)

end
end HqqTwin
end
