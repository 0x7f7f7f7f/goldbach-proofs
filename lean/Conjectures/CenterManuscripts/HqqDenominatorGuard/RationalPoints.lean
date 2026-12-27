import Mathlib
import Conjectures.CenterManuscripts.HqqDenominatorGuard.QuadraticBase
import Conjectures.CenterManuscripts.HqqDoubleDensity

namespace HqqCurve

open HqqField WeierstrassCurve Affine

noncomputable section

def E : WeierstrassCurve.Affine K := ⟨0, 0, 0, -D^2, 0⟩

lemma D_ne : D ≠ 0 := by
  intro h
  have he := D_sq
  rw [h] at he
  norm_num at he

lemma positive (u : K) : (0 : ℚ) ≤ (u^2).re := by
  simp only [sq, QuadraticAlgebra.re_mul, Int.cast_ofNat]
  nlinarith [sq_nonneg u.re, sq_nonneg u.im]

lemma sum_ne (u : K) : u^2 + D^2 ≠ 0 := by
  intro h
  have ht := congrArg QuadraticAlgebra.re h
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_zero, D_sq] at ht
  have hd : (3 + D).re = 3 := by
    rw [show (3 : K) = 1+1+1 by norm_num]
    simp only [D, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one, QuadraticAlgebra.re_omega]
    norm_num
  rw [hd] at ht
  linarith [positive u]

instance elliptic : E.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero, show E.Δ = 64*D^6 by
    simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, E]
    ring]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 D_ne)

lemma eq_curve (x y : K) : E.Nonsingular x y ↔ y^2 = x*(x^2-D^2) := by
  rw [← E.equation_iff_nonsingular, equation_iff]
  simp only [E, zero_mul, add_zero]
  ring_nf

lemma negY (x y : K) : E.negY x y = -y := by simp [E, Affine.negY]

lemma double_x {u v : K} (hp : E.Nonsingular u v) (hv : v ≠ 0) :
    (Point.some u v hp + Point.some u v hp).xRep =
      ![((u^2+D^2)/(2*v))^2, 1] := by
  have hn : v ≠ E.negY u v := by
    rw [negY]
    exact fun h => hv (by linear_combination h / 2)
  rw [Point.xRep_add_self_of_Y_ne hp hn]
  congr 1
  have he := (eq_curve _ _).mp hp
  rw [div_pow, mul_pow (2 : K) v, he]
  simp only [b₂, b₄, b₆, b₈, E]
  ring_nf

lemma t_exists {x y s : K} (hx : x ≠ 0) (h : y^2 = x*(x^2-D^2)) (hs : x = s^2) :
    ∃ t : K, t ≠ 0 ∧ t^4 + 4*D^2 = 4*x*t^2 := by
  have h₀ : s ≠ 0 := by rintro rfl; simp at hs; exact hx hs
  let b := y/s
  have hb : b^2 = x^2-D^2 := by
    unfold b
    rw [div_pow, h, ← hs]
    field_simp
  let X := 2*(x+b)
  have ht : X^2 + 4*D^2 = 4*x*X := by
    unfold X
    linear_combination 4*hb
  have hX : X ≠ 0 := by
    intro e
    rw [e] at ht
    simp [D_ne] at ht
  have hy' : (2*s*X)^2 = X*(X^2 + 4*D^2) := by rw [ht, hs]; ring
  obtain ⟨t,he⟩ := dual hX hy'
  rw [← sq] at he
  refine ⟨t, fun e => hX (by rw [he, e]; simp), ?_⟩
  rw [he, ← pow_mul] at ht
  exact ht

/-- The square root on the dual curve yields a half directly. The quadratic
identity for u gives the curve equation and its doubled abscissa at once. -/
theorem half {x y : K} (hp : E.Nonsingular x y) (hx : x ≠ 0) (hs : IsSquare x) :
    ∃ Q : E.Point, Point.some x y hp = Q + Q := by
  obtain ⟨s,hs⟩ := hs
  rw [← sq] at hs
  obtain ⟨t, ht, he⟩ := t_exists hx ((eq_curve _ _).mp hp) hs
  let u := (t^2 + 2*s*t)/2
  let v := t*u
  have hu : u^2-D^2 = t^2*u := by
    rw [hs] at he
    unfold u
    linear_combination -he / 4
  have hu₀ : u ≠ 0 := by
    intro h
    rw [h] at hu
    simp [D_ne] at hu
  have hv : v ≠ 0 := mul_ne_zero ht hu₀
  have hq : E.Nonsingular u v := by
    rw [eq_curve, hu]
    unfold v
    ring
  let Q : E.Point := Point.some u v hq
  have hr : (u^2+D^2)/(2*v) = s := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero hv)]
    have hu' : 2*u = t^2 + 2*s*t := by unfold u; ring
    unfold v
    linear_combination u*hu' - hu
  have hh : (Q+Q).xRep = (Point.some x y hp).xRep := by
    unfold Q
    rw [double_x hq hv, hr, ← hs, Point.xRep_some]
  rcases Point.eq_or_eq_neg_of_xRep_eq_xRep hh with good | good
  · exact ⟨Q, good.symm⟩
  · refine ⟨-Q, ?_⟩
    rw [← neg_add, good, neg_neg]

end

end HqqCurve

namespace HqqCurve

open HqqField WeierstrassCurve Affine
noncomputable section

def realD := (1 + Real.sqrt 13)/2

lemma realD_sq : realD^2 = 3 + realD := by
  unfold realD
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]

def place : K →+* ℝ where
  toFun z := z.re + z.im * realD
  map_zero' := by simp
  map_one' := by
    change ((1 : ℚ) : ℝ) + ((0 : ℚ) : ℝ) * realD = 1
    simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Rat.cast_add, Rat.cast_mul,
      Int.cast_ofNat, Int.cast_one]
    linear_combination - (x.im : ℝ)*y.im * realD_sq

def basis (a b : ℚ) : K := ⟨a-b, 2*b⟩

lemma place_D : place D = realD := by simp [place, D]

lemma place_basis (a b : ℚ) : place (basis a b) = (a : ℝ) + b*Real.sqrt 13 := by
  simp [place, basis, realD]
  ring

lemma rational_coordinates (z : K) :
    z = (z.re : K) + (z.im : K)*D := by
  apply place.injective
  rw [map_add, map_mul, map_ratCast, map_ratCast, place_D]
  rfl

abbrev Pair := {p : K × K // E.Nonsingular p.1 p.2}

def chart (p : Pair) : E.Point := Point.some _ _ p.property

lemma chart_injective : Function.Injective chart := by
  rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,k⟩ he
  simpa [chart] using he

def output (p : Pair) : ℝ :=
  let x := place p.val.1
  let y := place p.val.2
  let r := (3*x^2-realD^2)/(2*y)
  r*(x-(r^2-2*x))-y

/-- The real ordinate of the doubled point is unbounded by the verified
density theorem. In particular this curve cannot have finitely many points. -/
theorem infinite : Infinite E.Point := by
  refine ⟨fun hfin => ?_⟩
  let _ : Finite Pair := Finite.of_injective chart chart_injective
  obtain ⟨B,hB⟩ := (Set.finite_range output).bddAbove
  have dense := Conjectures.CenterManuscripts.HqqDoubleDensity.1
  let U := {p : ℝ × ℝ | B < p.1 + p.2*Real.sqrt 13}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hn : U.Nonempty := ⟨(B+1,0), by simp [U]⟩
  obtain ⟨p, hp, hu⟩ := dense.exists_mem_open hU hn
  rcases hp with ⟨c,e,⟨a,b,i,j,k,l,_,hy,_,ho⟩,rfl⟩
  have he : E.Nonsingular (basis i j) (basis k l) := by
    rw [eq_curve]
    apply place.injective
    rw [map_mul, map_sub, map_pow, map_pow, map_pow, place_basis, place_basis, place_D]
    unfold realD
    convert hy using 1
    ring
  let q : Pair := ⟨(basis i j,basis k l),he⟩
  have hr : output q = (c : ℝ) + e*Real.sqrt 13 := by
    simp only [q, output, place_basis, realD]
    exact ho
  exact (not_lt.mpr (hB ⟨q,hr⟩)) hu

end
end HqqCurve

namespace HqqExtension
noncomputable section

open HqqField QuadraticAlgebra

abbrev L := QuadraticAlgebra K (-1) 0

instance imaginary : Fact (¬ IsSquare (discr (-1 : K) 0)) := by
  constructor
  rintro ⟨y,hy⟩
  have he := congrArg HqqCurve.place hy
  norm_num [discr_def] at he
  rw [map_ofNat] at he
  nlinarith [sq_nonneg (HqqCurve.place y)]

abbrev incl : K →+* L := algebraMap K L
abbrev I : L := omega
abbrev D₀ : L := incl D

lemma I_sq : I^2 = -1 := by
  rw [I, omega_pow_two_eq_add]
  simp

lemma D₀_ne : D₀ ≠ 0 := (map_ne_zero_iff incl incl.injective).mpr HqqCurve.D_ne

lemma D₀_sq : D₀^2 = 3 + D₀ := by
  rw [D₀, ← map_pow, D_sq, map_add, map_ofNat]

abbrev bar : L →+* L := starAlgEquiv.toRingHom

def sigma : L →+* L where
  toFun z := ⟨star z.re, star z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;> simp [star_mul, mul_comm]

@[simp] lemma sigma_incl (a : K) : sigma (incl a) = incl (star a) := by
  apply QuadraticAlgebra.ext <;> simp [sigma, incl]

@[simp] lemma sigma_I : sigma I = I := by
  apply QuadraticAlgebra.ext <;> simp [sigma,I]

lemma sigma_D : sigma D₀ = 1-D₀ := by
  have h : star D = 1-D := by
    apply QuadraticAlgebra.ext <;> simp [D]
  rw [D₀, sigma_incl, h, map_sub, map_one]

lemma product_D : D₀ * sigma D₀ = -3 := by
  rw [sigma_D]
  linear_combination -D₀_sq

def normQ (x : L) : ℚ := norm (norm x : K)

lemma total_norm (x : L) :
    (normQ x : L) = x*bar x*(sigma x*sigma (bar x)) := by
  have he : incl (norm x) = x*bar x := algebraMap_norm_eq_mul_star x
  have hn : incl (algebraMap ℚ K (normQ x)) = incl (norm x * star (norm x)) :=
    congrArg incl (algebraMap_norm_eq_mul_star (norm x : K))
  rw [map_mul, ← sigma_incl, he, map_mul] at hn
  have hmap : algebraMap ℚ K (normQ x) = (normQ x : K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) (normQ x)
  rwa [hmap, map_ratCast] at hn

section Places

variable {F : Type*} [Field F] [CharZero F]

def quadraticPlace (d : F) (h : d^2 = 3+d) : K →+* F where
  toFun z := z.re + z.im*d
  map_zero' := by simp
  map_one' := by
    change ((1 : ℚ) : F) + ((0 : ℚ) : F)*d = 1
    simp
  map_add' _ _ := by simp; ring
  map_mul' x y := by
    simp only [re_mul,im_mul,Rat.cast_add,Rat.cast_mul,Int.cast_ofNat,Int.cast_one]
    linear_combination -(x.im : F)*y.im*h

def extendPlace (f : K →+* F) (i : F) (hi : i^2 = -1) : L →+* F where
  toFun z := f z.re + f z.im*i
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := by simp; ring
  map_mul' x y := by
    simp only [re_mul,im_mul,map_add,map_mul,map_neg,map_one,map_zero]
    linear_combination - f x.im * f y.im * hi

lemma places {x i : F} (hx : x^2 = 13) (hi : i^2 = -1) :
    Nonempty (L →+* F) := by
  have hd : ((1+x)/2)^2 = 3+(1+x)/2 := by linear_combination hx / 4
  exact ⟨extendPlace (quadraticPlace _ hd) i hi⟩

end Places

end
end HqqExtension

namespace HqqCurve

open HqqField WeierstrassCurve Affine
noncomputable section

abbrev Label := Bool × Bool × Bool

def representative (i : Label) : K :=
  (if i.1 then D else 1) * (if i.2.1 then 1+D else 1) * (if i.2.2 then -1 else 1)

theorem lift_unit (u : A) (hu : IsUnit u) :
    ∃ (e f : Bool) (w : K), emb u =
      (if e then 1+D else 1) * (if f then -1 else 1) * w^2 := by
  obtain ⟨z, hz | hz | hz | hz⟩ := unit_classes u hu
  · exact ⟨false, false, emb z, by simp [hz]⟩
  · exact ⟨false, true, emb z, by simp [hz]⟩
  · exact ⟨true, false, emb z, by simp [hz, unitD, d, D, emb]⟩
  · exact ⟨true, true, emb z, by simp [hz, unitD, d, D, emb]; ring⟩

theorem label {x y : K} (he : E.Nonsingular x y) (hx : x ≠ 0) :
    ∃ (i : Label) (w : K), x = representative i * w^2 := by
  have h : y^2 = x*(x^2+emb (-d^2)) := by
    simpa [emb, d, D, sub_eq_add_neg] using (eq_curve _ _).mp he
  obtain ⟨s,_,b,r,hs,hd,_,_,_,_,_,_,hr⟩ := squareclass _ hx h
  have hsd : s ∣ d := (hs.dvd_pow_iff_dvd two_ne_zero).mp (dvd_neg.mp hd)
  rcases unit_or_multiple prime_d hsd with hu | ⟨u,hu,hsu⟩
  · obtain ⟨e,f,z,hz⟩ := lift_unit s hu
    refine ⟨(false,e,f), z*(emb r / emb b), ?_⟩
    rw [hr,hz]
    simp only [representative, Bool.false_eq_true, ite_false]
    ring
  · obtain ⟨e,f,z,hz⟩ := lift_unit u hu
    refine ⟨(true,e,f), z*(emb r / emb b), ?_⟩
    rw [hr, hsu, map_mul, hz, show emb d = D from QuadraticAlgebra.Int.algebraMap_omega]
    simp only [representative, ite_true]
    ring

/-- A chord with nonzero endpoints in the same squareclass cannot meet
the curve at the order-two point with zero abscissa. -/
theorem intercept_ne {x y u v s : K} (hp : E.Nonsingular x y) (hq : E.Nonsingular u v)
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : x ≠ u) (hs : x*u = s^2) : u*y - x*v ≠ 0 := by
  have he : (u*y)^2 - (x*v)^2 = x*u*(x-u)*(x*u+D^2) := by
    rw [mul_pow, mul_pow, (eq_curve _ _).mp hp, (eq_curve _ _).mp hq]
    ring
  intro h
  rw [sub_eq_zero.mp h, sub_self] at he
  have hn : x*u+D^2 ≠ 0 := by rw [hs]; exact sum_ne s
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hu) (sub_ne_zero.mpr hxu)) hn he.symm

theorem same_label {x y u v s : K} (hp : E.Nonsingular x y) (hq : E.Nonsingular u v)
    (hx : x ≠ 0) (hu : u ≠ 0) (hs : x*u = s^2) :
    ∃ R : E.Point, Point.some x y hp + Point.some u v hq = R + R := by
  by_cases hxu : x = u
  · have e : (Point.some x y hp).xRep = (Point.some u v hq).xRep := by simp [hxu]
    rcases Point.eq_or_eq_neg_of_xRep_eq_xRep e with e | e
    · exact ⟨Point.some u v hq, by rw [e]⟩
    · exact ⟨0, by rw [e]; simp⟩
  have hd := sub_ne_zero.mpr hxu
  have ht : s ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hs
    exact mul_ne_zero hx hu hs
  have hz : (u*y - x*v)/((x-u)*s) ≠ 0 :=
    div_ne_zero (intercept_ne hp hq hx hu hxu hs) (mul_ne_zero hd ht)
  have he : E.addX x u (E.slope x u y v) = ((u*y - x*v)/((x-u)*s))^2 := by
    rw [slope_of_X_ne hxu, div_pow, mul_pow, ← hs]
    simp only [Affine.addX, E, zero_mul, add_zero, sub_zero]
    field_simp
    linear_combination u*(x-u)*((eq_curve _ _).mp hp) - x*(x-u)*((eq_curve _ _).mp hq)
  rw [Point.add_of_X_ne hxu]
  refine half _ ?_ ?_
  · rw [he]
    exact pow_ne_zero 2 hz
  · exact ⟨_, by rw [he, sq]⟩

end
end HqqCurve

namespace HqqCurve

open HqqField WeierstrassCurve Affine
noncomputable section

abbrev doubles : AddSubgroup E.Point := (nsmulAddMonoidHom (α := E.Point) 2).range
abbrev Cosets := E.Point ⧸ doubles
abbrev project : E.Point →+ Cosets := QuotientAddGroup.mk' doubles

theorem project_eq {P Q : E.Point} (h : ∃ R : E.Point, P + Q = R + R) :
    project P = project Q := by
  obtain ⟨R, hr⟩ := h
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨R-Q, ?_⟩
  change (2 : ℕ) • (R-Q) = P-Q
  rw [two_nsmul, show R-Q+(R-Q) = R+R-Q-Q by abel, ← hr]
  abel

def T : E.Point := Point.some 0 0 ((eq_curve _ _).mpr (by ring))

def base : E.Point :=
  Point.some (D+1) (D+2) ((eq_curve _ _).mpr (by linear_combination -D_sq))

theorem base_y : D+2 ≠ 0 := by
  intro h
  have he := D_sq
  rw [eq_neg_of_add_eq_zero_left h] at he
  norm_num at he

theorem T_neg : -T = T := by
  unfold T
  rw [Point.neg_some]
  simp [E]

theorem T_double : T + T = 0 := by
  calc
    T + T = T + -T := by rw [T_neg]
    _ = 0 := add_neg_cancel _

theorem base_double_ne : base + base ≠ 0 ∧ base + base ≠ T := by
  have hd : (base+base).xRep = ![(((D+1)^2+D^2)/(2*(D+2)))^2, 1] :=
    double_x _ base_y
  constructor
  · intro e
    apply_fun (fun v => v (1 : Fin 2)) at hd
    rw [e, Point.xRep_zero] at hd
    simp at hd
  · intro e
    apply_fun (fun v => v (0 : Fin 2)) at hd
    rw [e] at hd
    have hn := div_ne_zero (sum_ne (D+1)) (mul_ne_zero two_ne_zero base_y)
    exact (pow_ne_zero 2 hn) (by simpa [T] using hd.symm)

theorem regular {P : E.Point} (h₀ : P ≠ 0) (ht : P ≠ T) :
    ∃ (x y : K) (h : E.Nonsingular x y), x ≠ 0 ∧ P = Point.some x y h := by
  cases P with
  | zero => exact (h₀ rfl).elim
  | some x y h =>
    refine ⟨x,y,h,?_,rfl⟩
    rintro rfl
    have hy : y = 0 := by simpa using (eq_curve _ _).mp h
    subst y
    exact ht rfl

/-- Every mod-two coset has a representative whose abscissa is nonzero. -/
theorem reps (c : Cosets) :
    ∃ (x y : K) (h : E.Nonsingular x y), x ≠ 0 ∧ project (Point.some x y h) = c := by
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective doubles c
  have step (U : E.Point) (h₀ : U ≠ 0) (ht : U ≠ T) (he : project U = project P) :
      ∃ (x y : K) (h : E.Nonsingular x y), x ≠ 0 ∧ project (Point.some x y h) = project P := by
    obtain ⟨x,y,h,hx,rfl⟩ := regular h₀ ht
    exact ⟨x,y,h,hx,he⟩
  have hz : project (base+base) = 0 := by
    simpa using (project_eq (P := base+base) (Q := 0) ⟨base, add_zero _⟩)
  by_cases h₀ : P = 0
  · exact step (base+base) base_double_ne.1 base_double_ne.2 (by rw [h₀, map_zero, hz])
  by_cases ht : P = T
  · apply step (T+(base+base))
    · intro h
      exact base_double_ne.2 ((eq_neg_of_add_eq_zero_right h).trans T_neg)
    · intro h
      exact base_double_ne.1 (add_left_cancel (h.trans (add_zero T).symm))
    · rw [ht, map_add, hz, add_zero]
  exact step P h₀ ht rfl

theorem cosets_embed : ∃ f : Cosets → Label, Function.Injective f := by
  choose x y h hx he using reps
  choose f w hw using fun c => label (h c) (hx c)
  refine ⟨f, fun a b hab => ?_⟩
  have hs : x a * x b = (representative (f b) * w a * w b)^2 := by
    rw [hw a, hw b, hab]
    ring
  rw [← he a, ← he b]
  exact project_eq (same_label (h a) (h b) (hx a) (hx b) hs)

instance finiteCosets : Finite Cosets := by
  obtain ⟨f,hf⟩ := cosets_embed
  exact Finite.of_injective f hf

theorem index_le : doubles.index ≤ 8 := by
  obtain ⟨f,hf⟩ := cosets_embed
  have h := Nat.card_le_card_of_injective f hf
  rw [AddSubgroup.index_eq_card]
  simpa [Label, Nat.card_eq_fintype_card] using h

instance finiteIndex : doubles.FiniteIndex := by
  rw [AddSubgroup.finiteIndex_iff, AddSubgroup.index_eq_card]
  exact Nat.card_pos.ne'

instance finitelyGenerated : AddGroup.FG E.Point := by
  obtain ⟨C, hc⟩ := approx_parallelogram_law E
  exact AddCommGroup.fg_of_descent' finiteIndex
    (fun P => by rw [Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _) hc

end
end HqqCurve

namespace HqqCyclic
noncomputable section

variable {G T : Type} [AddCommGroup G] [AddCommGroup T]

abbrev twice (A : Type) [AddCommGroup A] := nsmulAddMonoidHom (α := A) 2

theorem index_prod (A B : Type) [AddCommGroup A] [AddCommGroup B] :
    (twice (A × B)).range.index = (twice A).range.index * (twice B).range.index := by
  have he : (twice (A × B)).range = (twice A).range.prod (twice B).range := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w.1, rfl⟩, ⟨w.2, rfl⟩⟩
    · rintro ⟨⟨x,hx⟩, ⟨y,hy⟩⟩
      exact ⟨(x,y), Prod.ext hx hy⟩
  rw [he, AddSubgroup.index_prod]

theorem finite_index_eq_ker [Finite T] :
    (twice T).range.index = Nat.card (twice T).ker := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (twice T).range))
  rw [AddSubgroup.card_mul_index, mul_comm, AddSubgroup.card_ker_mul_card_range]

abbrev Free (n : ℕ) := Fin n →₀ ℤ
abbrev Four := Bool × Bool

theorem torsion_lower [Finite T] {n : ℕ} (e : G ≃+ Free n × T)
    (f : Four → G) (hf : Function.Injective f) (ht : ∀ i, f i + f i = 0) :
    4 ≤ Nat.card (twice T).ker := by
  have he (i : Four) : e (f i) + e (f i) = 0 := by rw [← map_add, ht, map_zero]
  have hz (i : Four) : (e (f i)).1 = 0 := by
    ext j
    have h := congrArg (fun x : Free n × T => x.1 j) (he i)
    change (e (f i)).1 j + (e (f i)).1 j = 0 at h
    change (e (f i)).1 j = 0
    omega
  let g : Four → (twice T).ker := fun i => ⟨(e (f i)).2, by
    change (2 : ℕ) • (e (f i)).2 = 0
    rw [two_nsmul]
    exact congrArg Prod.snd (he i)⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    apply e.injective
    exact Prod.ext ((hz i).trans (hz j).symm) (congrArg Subtype.val hij)
  simpa [Four, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g hg

theorem force_one [Infinite G] [Finite T] {n : ℕ} (e : G ≃+ Free n × T)
    (f : Four → G) (hf : Function.Injective f) (ht : ∀ i, f i + f i = 0)
    (hi : (twice G).range.index ≤ 8) : n = 1 := by
  have he : (twice (Free n × T)).range.index = (twice G).range.index := by
    simpa only [twice, AddEquiv.map_range_nsmulAddMonoidHom] using
      (AddSubgroup.index_map_equiv (twice G).range e)
  have hfree : (twice (Free n)).range.index = 2^n := by
    rw [AddSubgroup.index_range_nsmul]
    simp [Free]
  have h := he.le.trans hi
  rw [index_prod, hfree, finite_index_eq_ker] at h
  have low := torsion_lower e f hf ht
  have hn : n ≠ 0 := by
    rintro rfl
    let _ : Subsingleton (Free 0) := by
      constructor
      intro x y
      ext j
      exact Fin.elim0 j
    have hfG : Finite G := Finite.of_injective _ e.injective
    exact (not_finite_iff_infinite.mpr (inferInstance : Infinite G)) hfG
  by_contra hne
  have hg : 2^2 ≤ (2 : ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul hg low
  omega

/-- The finite summand is killed by its order. The remaining subgroup
is generated by the corresponding multiple of a single free generator. -/
theorem line [Finite T] (e : G ≃+ Free 1 × T) :
    ∃ (m : ℕ) (P : G), 0 < m ∧ ¬IsOfFinAddOrder P ∧
      ∀ Q : G, (∃ U : G, m • U = Q) ↔ ∃ n : ℤ, n • P = Q := by
  let m := Nat.card T
  let b : Free 1 := Finsupp.single 0 1
  let Z := e.symm (b, 0)
  let P := m • Z
  have hm : 0 < m := Nat.card_pos
  have hz : e Z = (b, 0) := e.apply_symm_apply _
  refine ⟨m, P, hm, ?_, fun Q => ?_⟩
  · apply injective_zsmul_iff_not_isOfFinAddOrder.mp
    intro i j hij
    have hi := congrArg (fun R => (e R).1 0) hij
    simp [P, map_nsmul, hz, b] at hi
    exact hi.resolve_right hm.ne'
  · constructor
    · rintro ⟨U, rfl⟩
      let n := (e U).1 0
      have hn : n • b = (e U).1 := by
        apply Finsupp.ext
        intro i
        have hi := Subsingleton.elim i (0 : Fin 1)
        simp [n, b, hi]
      refine ⟨n, e.injective ?_⟩
      change e (n • m • Z) = _
      rw [smul_comm n m, map_nsmul, map_zsmul, hz, map_nsmul]
      apply Prod.ext
      · change m • n • b = m • (e U).1
        rw [hn]
      · change m • n • (0 : T) = m • (e U).2
        rw [smul_zero, smul_zero, card_nsmul_eq_zero']
    · rintro ⟨n, rfl⟩
      exact ⟨n • Z, smul_comm m n Z⟩

theorem generator [Infinite G] [AddGroup.FG G]
    (f : Four → G) (hf : Function.Injective f) (ht : ∀ i, f i + f i = 0)
    (hi : (twice G).range.index ≤ 8) :
    ∃ (m : ℕ) (P : G), 0 < m ∧ ¬IsOfFinAddOrder P ∧
      ∀ Q : G, (∃ U : G, m • U = Q) ↔ ∃ n : ℤ, n • P = Q := by
  obtain ⟨n, ι, hι, p, hp, r, ⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let _ (i : ι) : NeZero (p i ^ r i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let _ : Finite (DirectSum ι (fun i => ZMod (p i ^ r i))) :=
    Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  obtain rfl := force_one e f hf ht hi
  exact line e

end
end HqqCyclic

namespace HqqCurve

open HqqField HqqCyclic WeierstrassCurve Affine
noncomputable section

def torsion : Four → E.Point
  | (false, false) => 0
  | (false, true) => T
  | (true, false) => Point.some D 0 ((eq_curve _ _).mpr (by ring))
  | (true, true) => Point.some (-D) 0 ((eq_curve _ _).mpr (by ring))

lemma distinct : Function.Injective torsion := by
  have hd : D ≠ -D := by
    intro h
    apply D_ne
    linear_combination h / 2
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [torsion, T, D_ne, Ne.symm D_ne, hd, Ne.symm hd]

lemma killed (i : Four) : torsion i + torsion i = 0 := by
  have ht : -torsion i = torsion i := by
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;> simp [torsion, T_neg, Point.neg_some] <;> simp [E]
  exact (congrArg (torsion i + ·) ht.symm).trans (add_neg_cancel _)

/-- The index bound, four distinct 2-torsion points and infinitude force free
rank one. Multiplication by a fixed positive integer removes all torsion. -/
theorem rank_one :
    ∃ (m : ℕ) (P : E.Point), 0 < m ∧ ¬IsOfFinAddOrder P ∧
      ∀ Q : E.Point, (∃ U : E.Point, m • U = Q) ↔ ∃ n : ℤ, n • P = Q := by
  let _ := infinite
  exact generator torsion distinct killed index_le

theorem multiply {P : E.Point} {m : ℕ}
    (hg : ∀ Q : E.Point, (∃ U : E.Point, m • U = Q) ↔ ∃ n : ℤ, n • P = Q)
    (k : ℤ) (Q : E.Point) :
    (∃ U : E.Point, (k * (m : ℤ)) • U = Q) ↔ ∃ n : ℤ, n • k • P = Q := by
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨n, hn⟩ := (hg (m • U)).mp ⟨U, rfl⟩
    exact ⟨n, by rw [smul_comm n k, hn, mul_smul, natCast_zsmul]⟩
  · rintro ⟨n, rfl⟩
    obtain ⟨U, hU⟩ := (hg (n • P)).mpr ⟨n, rfl⟩
    exact ⟨U, by rw [mul_smul, natCast_zsmul, hU, smul_comm k n]⟩

end
end HqqCurve
