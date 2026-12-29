import Mathlib

/-!
The Clifford chart is computed over the original commutative base ring.
The minor relations are proved by straightening nested pairs and comparing
the distinct diagonal terms of standard products. Restriction to the open
set follows by polynomial density. The last step computes the kernel of
the incidence matrix explicitly, then uses the given exact sequences.
-/

namespace Cone

abbrev J := Fin 7
abbrev P := {ij : J × J // ij.1 < ij.2}

end Cone

namespace Cone

open Polynomial in
/-- Monic division with the divisor on the left gives a unique scalar
remainder, even if the coefficients do not commute. -/
private theorem linear_remainder {S : Type} [Ring S] (u : S) (f : Polynomial S) :
    ∃! z : S, f - C z ∈ Set.range (fun g : Polynomial S => (X + C u) * g) := by
  rcases subsingleton_or_nontrivial S with h | h
  · exact ⟨0, ⟨0, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩
  let q := X + C u
  have hq : Monic q := monic_X_add_C u
  have hd : q.natDegree = 1 := natDegree_X_add_C u
  have hq1 : q ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hd
    exact zero_ne_one hd
  have hlt := natDegree_modByMonic_lt f hq hq1
  rw [hd] at hlt
  have hr := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt))
  let a := (f %ₘ q).coeff 0
  have he : q * (f /ₘ q) = f - C a := by
    change q * (f /ₘ q) = f - C ((f %ₘ q).coeff 0)
    rw [← hr, modByMonic_eq_sub_mul_div, sub_sub_cancel]
  refine ⟨a, ⟨f /ₘ q, he⟩, ?_⟩
  rintro b ⟨g,hg⟩
  have ha : q ∣ f - C a := ⟨_, he.symm⟩
  have hb : q ∣ f - C b := ⟨g, hg.symm⟩
  have hc := dvd_sub ha hb
  rw [sub_sub_sub_cancel_left, ← map_sub] at hc
  have hz := (modByMonic_eq_zero_iff_dvd hq).mpr hc
  have hd' : 0 < q.degree := by rw [degree_X_add_C]; exact zero_lt_one
  rw [(modByMonic_eq_self_iff hq).mpr (lt_of_le_of_lt degree_C_le hd')] at hz
  exact sub_eq_zero.mp (C_injective (hz.trans (map_zero C).symm))

theorem lattices : (by
  classical
  exact
      ∀ (R C : Type) [CommRing R] [Ring C] [Algebra R C],
        let W := J → R
        let Q := fun x : W => x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2
        let _B := fun x y : W => Q (x + y) - Q x - Q y
        let _h := fun x y : W => x 6*y 0 + x 5*y 1 + x 4*y 2 + x 3*y 3
        let _wedge := fun x y : W => fun j : P =>
          x j.val.1 * y j.val.2 - x j.val.2 * y j.val.1
        let c := fun p : P → R =>
          p ⟨(0,6),by decide⟩ + p ⟨(1,5),by decide⟩ + p ⟨(2,4),by decide⟩
        let _d := fun p : P → R =>
          p ⟨(0,1),by decide⟩ * p ⟨(5,6),by decide⟩ +
          p ⟨(0,2),by decide⟩ * p ⟨(4,6),by decide⟩ +
          p ⟨(0,3),by decide⟩ * p ⟨(3,6),by decide⟩ +
          p ⟨(1,2),by decide⟩ * p ⟨(4,5),by decide⟩ +
          p ⟨(1,3),by decide⟩ * p ⟨(3,5),by decide⟩ +
          p ⟨(2,3),by decide⟩ * p ⟨(3,4),by decide⟩
        let r := algebraMap R C
        ∀ i : W →ₗ[R] C,
          let e := fun j : J => i (fun k => if k = j then 1 else 0)
          let U := fun j : P => e j.val.1 * e j.val.2
          let E := fun p : P → R => ∑ j, p j • U j
          let g := fun t a : R => fun p : P → R => r (t - a - c p) + E p
          let _star := fun t a : R => fun p : P → R => r (t - a) - E p
          let lattice := fun w : R × (P → R) =>
            Set.range (fun f : Polynomial C =>
              ((Polynomial.X : Polynomial C) + Polynomial.C (g 0 w.1 w.2)) * f)
          (∀ x : W, i x * i x = r (Q x)) →
          LinearIndependent R (fun j : Option P => Option.elim j (1 : C) U) →
          (∀ (w : R × (P → R)) (f : Polynomial C), ∃! z : C, f - Polynomial.C z ∈ lattice w) ∧
          Function.Injective lattice) := by
  classical
  intro R C _ _ _ W Q B h wedge c d r i e U E g star lattice _hq hli
  have rem (w : R × (P → R)) (f : Polynomial C) :
      ∃! z : C, f - Polynomial.C z ∈ lattice w :=
    linear_remainder (g 0 w.1 w.2) f
  refine ⟨rem, ?_⟩
  intro x y hxy
  have hx (w : R × (P → R)) :
      Polynomial.X - Polynomial.C (-(g 0 w.1 w.2)) ∈ lattice w := by
    refine ⟨1, ?_⟩
    simp only [mul_one, map_neg, sub_neg_eq_add]
  have hg : g 0 x.1 x.2 = g 0 y.1 y.2 := by
    apply neg_injective
    exact (rem x Polynomial.X).unique (hx x) (by rw [hxy]; exact hx y)
  let coef (w : R × (P → R)) (j : Option P) :=
    Option.elim j (0 - w.1 - c w.2) w.2
  have he (w : R × (P → R)) :
      ∑ j : Option P, coef w j • Option.elim j (1 : C) U = g 0 w.1 w.2 := by
    rw [Fintype.sum_option]
    change (0 - w.1 - c w.2) • (1 : C) + E w.2 = _
    rw [← Algebra.algebraMap_eq_smul_one]
  have hc := Fintype.linearIndependent_iffₛ.mp hli (coef x) (coef y)
    ((he x).trans (hg.trans (he y).symm))
  have hp : x.2 = y.2 := funext fun j => hc (some j)
  have ha : 0 - x.1 - c x.2 = 0 - y.1 - c y.2 := hc none
  rw [hp] at ha
  exact Prod.ext (sub_right_inj.mp (sub_left_inj.mp ha)) hp

end Cone

namespace Cone.Cliff

variable {R C : Type} [CommRing R] [Ring C] [Algebra R C]

def b (j : J) : J → R := fun k => if k = j then 1 else 0

def H (x y : J → R) : R := x 6*y 0 + x 5*y 1 + x 4*y 2 + x 3*y 3

def q (x : J → R) : R := x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2

theorem polar (x y : J → R) : q (x+y) - q x - q y = H x y + H y x := by
  simp only [q, H, Pi.add_apply]
  ring

theorem hdiag (x : J → R) : H x x = q x := by
  unfold q H
  ring

theorem hupper {j k : J} (hjk : j < k) :
    H (b j) (b k) = (0 : R) := by
  have hz (u v : J) (hvu : v ≤ u) : b j u * b k v = (0 : R) := by
    by_cases h : u = j
    · have hne : v ≠ k := ne_of_lt (hvu.trans_lt (h ▸ hjk))
      simp [b, hne]
    · simp [b, h]
  unfold H
  rw [hz 6 0 (by decide), hz 5 1 (by decide), hz 4 2 (by decide), hz 3 3 le_rfl]
  simp

theorem polarized_product (i : (J → R) →ₗ[R] C)
    (hi : ∀ x, i x * i x = algebraMap R C (q x)) (x y : J → R) :
    i x * i y + i y * i x = algebraMap R C (q (x+y) - q x - q y) := by
  rw [map_sub, map_sub, ← hi, ← hi, ← hi, map_add, add_mul, mul_add, mul_add]
  abel

/-- Split all ordered pairs, omitting the zero diagonal. -/
theorem upper_sum (f : J → J → C) (hz : ∀ j, f j j = 0) :
    (∑ j, ∑ k, f j k) =
      ∑ p : P, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  let A (p : J × J) := if p.1 < p.2 then f p.1 p.2 else 0
  let B (p : J × J) := if p.1 < p.2 then f p.2 p.1 else 0
  have hsplit (p : J × J) : f p.1 p.2 = A p + B p.swap := by
    rcases p with ⟨j,k⟩
    rcases lt_trichotomy j k with h|h|h
    · simp [A, B, h, not_lt.mpr h.le]
    · subst k
      simp [A, B, hz]
    · simp [A, B, h, not_lt.mpr h.le]
  have hswap : ∑ p, B (Prod.swap p) = ∑ p, B p :=
    (Equiv.prodComm J J).sum_comp B
  have hflt (p : J × J) : A p + B p =
      if p.1 < p.2 then f p.1 p.2 + f p.2 p.1 else 0 := by
    unfold A B
    split <;> simp
  rw [← Fintype.sum_prod_type' f]
  conv_lhs => simp only [hsplit]
  rw [Finset.sum_add_distrib, hswap, ← Finset.sum_add_distrib]
  simp_rw [hflt]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter fun p : J × J => p.1 < p.2)
    (p := fun p : J × J => p.1 < p.2)
    (fun p => by simp) (fun p => f p.1 p.2 + f p.2 p.1)

theorem expand_map (L : (J → R) →ₗ[R] C) (x : J → R) :
    L x = ∑ j, x j • L (b j) := by
  have h : ∑ j, x j • b j = x := by
    funext k
    simp [Finset.sum_apply, b, mul_ite]
  calc
    L x = L (∑ j, x j • b j) := congrArg L h.symm
    _ = _ := by rw [map_sum]; simp only [map_smul]

/-- An alternating map is determined by its strictly upper triangular entries. -/
theorem expand_alternating (F : (J → R) → (J → R) →ₗ[R] C)
    (ha : ∀ x y, F y x = - F x y) (hd : ∀ x, F x x = 0) (x y : J → R) :
    F y x = ∑ p : P, (x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1) •
      F (b p.val.2) (b p.val.1) := by
  have hright (u v : J → R) : F v u = ∑ k, v k • F (b k) u := by
    rw [ha, expand_map (F u) v, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ha (b k) u, smul_neg, neg_neg]
  let f (j k : J) := (x j * y k) • F (b k) (b j)
  have hz (j : J) : f j j = 0 := by simp [f, hd]
  calc
    F y x = ∑ j, ∑ k, f j k := by
      rw [expand_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hright (b j) y, Finset.smul_sum]
      simp only [smul_smul, f]
    _ = _ := by
      rw [upper_sum f hz]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [f]
      rw [ha (b p.val.2) (b p.val.1), smul_neg, sub_smul, sub_eq_add_neg]

end Cone.Cliff

namespace Cone.Cliff

variable {R C : Type} [CommRing R] [Ring C] [Algebra R C]

def wedge (x y : J → R) (j : P) : R :=
  x j.val.1 * y j.val.2 - x j.val.2 * y j.val.1

def c (p : P → R) : R :=
  p ⟨(0,6),by decide⟩ + p ⟨(1,5),by decide⟩ + p ⟨(2,4),by decide⟩

def d (p : P → R) : R :=
  p ⟨(0,1),by decide⟩ * p ⟨(5,6),by decide⟩ +
  p ⟨(0,2),by decide⟩ * p ⟨(4,6),by decide⟩ +
  p ⟨(0,3),by decide⟩ * p ⟨(3,6),by decide⟩ +
  p ⟨(1,2),by decide⟩ * p ⟨(4,5),by decide⟩ +
  p ⟨(1,3),by decide⟩ * p ⟨(3,5),by decide⟩ +
  p ⟨(2,3),by decide⟩ * p ⟨(3,4),by decide⟩

def B (x y : J → R) : R := q (x+y) - q x - q y

theorem polar_wedge (x y : J → R) : B x y = c (wedge x y) + 2 * H x y := by
  rw [B, polar]
  simp only [H, c, wedge]
  ring

theorem minor_wedge (x y : J → R) :
    d (wedge x y) = c (wedge x y) * H x y + (H x y)^2 - q x * q y := by
  simp only [d, c, wedge, q, H]
  ring

theorem discriminant (x y : J → R) (a : R) :
    (2*a+c (wedge x y))^2 - 4*(a^2+a*c (wedge x y)-d (wedge x y)) =
      (B x y)^2 - 4*q x*q y := by
  rw [minor_wedge, polar_wedge]
  ring

def F (i : (J → R) →ₗ[R] C) (y : J → R) : (J → R) →ₗ[R] C where
  toFun x := i x * i y - algebraMap R C (H x y)
  map_add' x z := by
    have h : H (x+z) y = H x y + H z y := by
      simp only [H, Pi.add_apply]
      ring
    rw [map_add, add_mul, h, map_add]
    abel
  map_smul' r x := by
    have h : H (r • x) y = r * H x y := by
      simp only [H, Pi.smul_apply, smul_eq_mul]
      ring
    change i (r • x) * i y - algebraMap R C (H (r • x) y) =
      r • (i x * i y - algebraMap R C (H x y))
    rw [map_smul, smul_mul_assoc, h, map_mul, smul_sub, ← Algebra.smul_def]

noncomputable def E (i : (J → R) →ₗ[R] C) (p : P → R) : C :=
  ∑ j, p j • (i (b j.val.1) * i (b j.val.2))

theorem eval_wedge (i : (J → R) →ₗ[R] C)
    (hi : ∀ z, i z * i z = algebraMap R C (q z)) (x y : J → R) :
    E i (wedge x y) = i x * i y - algebraMap R C (H x y) := by
  have ha (u v : J → R) : F i v u = - F i u v := by
    change i u * i v - algebraMap R C (H u v) =
      -(i v * i u - algebraMap R C (H v u))
    calc
      _ = i u * i v + i v * i u - algebraMap R C (H u v) - i v * i u := by abel
      _ = _ := by rw [polarized_product i hi, polar, map_add]; abel
  have hd (u : J → R) : F i u u = 0 := by
    change i u * i u - algebraMap R C (H u u) = 0
    rw [hi, hdiag, sub_self]
  change E i (wedge x y) = F i y x
  rw [expand_alternating (F i) ha hd x y, E]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hb : F i (b p.val.2) (b p.val.1) = i (b p.val.1) * i (b p.val.2) := by
    change _ - algebraMap R C (H (b p.val.1) (b p.val.2)) = _
    rw [hupper p.property, map_zero, sub_zero]
  rw [hb]
  rfl

end Cone.Cliff

namespace Cone.Cliff

variable {R C : Type} [CommRing R] [Ring C] [Algebra R C]

theorem cross_product (X Y : C) (qx qy : R)
    (hx : X*X = algebraMap R C qx) (hy : Y*Y = algebraMap R C qy) :
    X*Y*(Y*X) = algebraMap R C (qx*qy) := by
  rw [← mul_assoc, mul_assoc X Y Y, hy, ← Algebra.commutes, mul_assoc, hx,
    ← map_mul, mul_comm qy qx]

/-- Compute the norm using the two products XY and YX. -/
theorem norm_product (X Y : C) (qx qy b α : R)
    (hx : X*X = algebraMap R C qx) (hy : Y*Y = algebraMap R C qy)
    (hxy : X*Y + Y*X = algebraMap R C b) :
    (algebraMap R C α + X*Y)*(algebraMap R C α + Y*X) =
      algebraMap R C (α*(α+b)+qx*qy) := by
  rw [add_mul, mul_add, mul_add, ← Algebra.commutes α (X*Y),
    cross_product X Y qx qy hx hy, map_add, map_mul _ α (α+b), map_add,
    mul_add, ← hxy, mul_add]
  abel

theorem reverse_norm (X Y : C) (qx qy b α : R)
    (hx : X*X = algebraMap R C qx) (hy : Y*Y = algebraMap R C qy)
    (hxy : X*Y + Y*X = algebraMap R C b) :
    (algebraMap R C α + Y*X)*(algebraMap R C α + X*Y) =
      algebraMap R C (α*(α+b)+qx*qy) := by
  rw [norm_product Y X qy qx b α hy hx ((add_comm _ _).trans hxy), mul_comm qy qx]

/-- The commutator of XY with Z is a linear combination of X and Y. -/
theorem commute_vector (X Y Z : C) (u v α : R)
    (hxz : X*Z + Z*X = algebraMap R C u)
    (hyz : Y*Z + Z*Y = algebraMap R C v) :
    (algebraMap R C α + X*Y)*Z =
      Z*(algebraMap R C α + X*Y) + (v • X - u • Y) := by
  rw [add_mul, mul_add, mul_assoc X Y Z, eq_sub_iff_add_eq.mpr hyz,
      mul_sub, ← mul_assoc X Z Y, eq_sub_iff_add_eq.mpr hxz, sub_mul,
      Algebra.commutes α Z, ← Algebra.commutes v X, mul_assoc Z X Y,
      Algebra.smul_def v X, Algebra.smul_def u Y]
  abel

theorem first_vector (X Y : C) (qx b α : R)
    (hx : X*X = algebraMap R C qx)
    (hxy : X*Y + Y*X = algebraMap R C b) :
    X*(algebraMap R C α + Y*X) = (α+b) • X - qx • Y := by
  rw [mul_add, ← mul_assoc X Y X, eq_sub_iff_add_eq.mpr hxy,
      sub_mul, mul_assoc Y X X, hx, ← Algebra.commutes α X, ← Algebra.commutes qx Y, add_smul,
      Algebra.smul_def α X, Algebra.smul_def b X, Algebra.smul_def qx Y]
  abel

theorem second_vector (X Y : C) (qy α : R)
    (hy : Y*Y = algebraMap R C qy) :
    Y*(algebraMap R C α + Y*X) = α • Y + qy • X := by
  rw [mul_add, ← mul_assoc Y Y X, hy, ← Algebra.commutes α Y,
      Algebra.smul_def α Y, Algebra.smul_def qy X]

theorem conjugate (X Y Z : C) (qx qy b u v α k c h D : R)
    (hx : X*X = algebraMap R C qx) (hy : Y*Y = algebraMap R C qy)
    (hxy : X*Y + Y*X = algebraMap R C b)
    (hxz : X*Z + Z*X = algebraMap R C u)
    (hyz : Y*Z + Z*Y = algebraMap R C v)
    (hD : D = α*(α+b)+qx*qy) (hα : α = k-c-h) (hb : b = c+2*h) :
    (algebraMap R C α + X*Y)*Z*(algebraMap R C α + Y*X) =
      D • Z + k • (v • X - u • Y) +
      ((h*v-qy*u) • X + ((c+h)*u-qx*v) • Y) := by
  rw [commute_vector X Y Z u v α hxz hyz, add_mul, mul_assoc Z,
      norm_product X Y qx qy b α hx hy hxy, ← hD, ← Algebra.commutes D Z,
      ← Algebra.smul_def D Z, sub_mul, smul_mul_assoc, smul_mul_assoc,
      first_vector X Y qx b α hx hxy, second_vector X Y qy α hy, hα, hb]
  module

theorem spectral_split (X Y : C) (b α : R)
    (hxy : X*Y + Y*X = algebraMap R C b) :
    b • (algebraMap R C α + X*Y) = (α+b) • (X*Y) + α • (Y*X) := by
  have h : b • algebraMap R C α = α • (X*Y + Y*X) := by
    rw [hxy, Algebra.smul_def, Algebra.smul_def, ← map_mul, ← map_mul, mul_comm]
  rw [smul_add, h, smul_add, add_smul]
  abel

theorem spectral_square (X Y : C) (b : R)
    (hxy : X*Y + Y*X = algebraMap R C b) (hz : X*Y*(Y*X) = 0) :
    X*Y*(X*Y) = b • (X*Y) := by
  calc
    _ = X*Y*(X*Y + Y*X) := by rw [mul_add, hz, add_zero]
    _ = _ := by rw [hxy, ← Algebra.commutes, ← Algebra.smul_def]

end Cone.Cliff

namespace Cone

theorem identities : (by
  classical
  exact
      ∀ (R C : Type) [CommRing R] [Ring C] [Algebra R C],
        let W := J → R
        let Q := fun x : W => x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2
        let B := fun x y : W => Q (x + y) - Q x - Q y
        let h := fun x y : W => x 6*y 0 + x 5*y 1 + x 4*y 2 + x 3*y 3
        let wedge := fun x y : W => fun j : P =>
          x j.val.1 * y j.val.2 - x j.val.2 * y j.val.1
        let c := fun p : P → R =>
          p ⟨(0,6),by decide⟩ + p ⟨(1,5),by decide⟩ + p ⟨(2,4),by decide⟩
        let d := fun p : P → R =>
          p ⟨(0,1),by decide⟩ * p ⟨(5,6),by decide⟩ +
          p ⟨(0,2),by decide⟩ * p ⟨(4,6),by decide⟩ +
          p ⟨(0,3),by decide⟩ * p ⟨(3,6),by decide⟩ +
          p ⟨(1,2),by decide⟩ * p ⟨(4,5),by decide⟩ +
          p ⟨(1,3),by decide⟩ * p ⟨(3,5),by decide⟩ +
          p ⟨(2,3),by decide⟩ * p ⟨(3,4),by decide⟩
        let r := algebraMap R C
        ∀ i : W →ₗ[R] C,
          let e := fun j : J => i (fun k => if k = j then 1 else 0)
          let U := fun j : P => e j.val.1 * e j.val.2
          let E := fun p : P → R => ∑ j, p j • U j
          let g := fun t a : R => fun p : P → R => r (t - a - c p) + E p
          let star := fun t a : R => fun p : P → R => r (t - a) - E p
          (∀ x : W, i x * i x = r (Q x)) →
          ∀ (x y : W) (a t : R),
            let p := wedge x y
            let s := 2*a + c p
            let m := a^2 + a*c p - d p
            let D := t^2 - s*t + m
            E p = i x * i y - r (h x y) ∧
            d p = c p*h x y + (h x y)^2 - Q x*Q y ∧
            s^2 - 4*m = (B x y)^2 - 4*Q x * Q y ∧
            g t a p * star t a p = r D ∧ star t a p * g t a p = r D ∧
            (∀ z : W,
              let T := B y z • x - B x z • y
              let N := (h x y * B y z - Q y * B x z) • x +
                ((c p + h x y) * B x z - Q x * B y z) • y
              g t a p * i z * star t a p = i (D • z + (t - a) • T + N)) ∧
            (Q x = 0 → Q y = 0 →
              let u := a - h x y
              let v := a + c p + h x y
              D = (t-u)*(t-v) ∧
              B x y • g t a p = (t-u) • (i x * i y) + (t-v) • (i y * i x) ∧
              (i x * i y)*(i x * i y) = B x y • (i x * i y) ∧
              (i x * i y)*(i y * i x) = 0)) := by
  intro R C _ _ _ W Q B h wedge c d r i e U E g star hi x y a t p s m D
  let α := t - a - c p - h x y
  have hw : E p = i x * i y - r (h x y) := Cliff.eval_wedge i hi x y
  have hd : d p = c p*h x y + (h x y)^2 - Q x*Q y := Cliff.minor_wedge x y
  have hb : B x y = c p + 2*h x y := Cliff.polar_wedge x y
  have hxy : i x * i y + i y * i x = r (B x y) := Cliff.polarized_product i hi x y
  have hβ : α + B x y = t - a + h x y := by
    rw [hb]
    dsimp only [α]
    ring
  have hD : D = α*(α+B x y)+Q x*Q y := by
    change t^2 - (2*a + c p)*t + (a^2+a*c p-d p) = _
    rw [hd, hb]
    dsimp only [α]
    ring
  have hg : g t a p = r α + i x * i y := by
    change r (t - a - c p) + E p = r (t - a - c p - h x y) + i x * i y
    rw [hw, map_sub r (t-a-c p) (h x y)]
    abel
  have hs : star t a p = r α + i y * i x := by
    change r (t-a) - E p = _
    calc
      _ = r (t-a+h x y) - i x * i y := by rw [hw, map_add r (t-a) (h x y)]; abel
      _ = _ := by rw [← hβ, map_add r α (B x y), ← hxy]; abel
  refine ⟨hw, hd, Cliff.discriminant x y a, ?_, ?_, ?_, ?_⟩
  · rw [hg, hs, hD]
    exact Cliff.norm_product (i x) (i y) (Q x) (Q y) (B x y) α (hi x) (hi y) hxy
  · rw [hg, hs, hD]
    exact Cliff.reverse_norm (i x) (i y) (Q x) (Q y) (B x y) α (hi x) (hi y) hxy
  · intro z T N
    rw [hg, hs]
    simp only [T, N, map_add, map_sub, map_smul]
    exact Cliff.conjugate (i x) (i y) (i z) (Q x) (Q y) (B x y) (B x z) (B y z)
      α (t-a) (c p) (h x y) D (hi x) (hi y) hxy
      (Cliff.polarized_product i hi x z) (Cliff.polarized_product i hi y z) hD rfl hb
  · intro hx hy u v
    have hv : t-v = α := by dsimp only [v, α]; ring
    have hu : t-u = α+B x y := by rw [hβ]; dsimp only [u]; ring
    have hz : i x * i y * (i y * i x) = 0 := by
      rw [Cliff.cross_product (i x) (i y) (Q x) (Q y) (hi x) (hi y), hy, mul_zero, map_zero]
    refine ⟨?_, ?_, Cliff.spectral_square (i x) (i y) (B x y) hxy hz, hz⟩
    · rw [hD, hu, hv, hx, zero_mul, add_zero, mul_comm α]
    · rw [hg, hu, hv]
      exact Cliff.spectral_split (i x) (i y) (B x y) α hxy

end Cone

namespace Cone.Minors
noncomputable section

open MvPolynomial

abbrev Ind := Option P
abbrev Out := Option (Bool × J)
abbrev Deg := Ind →₀ ℕ
abbrev Exp := Out →₀ ℕ

def standard (d : Deg) : Prop :=
  ∀ p q : P, p.val.1 < q.val.1 → q.val.2 < p.val.2 →
    d (some p) ≠ 0 → d (some q) ≠ 0 → False

def term : Ind → Exp
  | none => Finsupp.single none 1
  | some p => Finsupp.single (some (false, p.val.1)) 1 +
      Finsupp.single (some (true, p.val.2)) 1

def diag : Deg →+ Exp := Finsupp.weight term

theorem diag_apply (d : Deg) (o : Out) :
    diag d o = d none * term none o + ∑ p : P, d (some p) * term (some p) o := by
  rw [diag, Finsupp.weight_apply, Finsupp.sum_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_option, Finsupp.smul_apply, smul_eq_mul]

theorem diag_none (d : Deg) : diag d none = d none := by
  simp [diag_apply, term]

theorem diag_fst (d : Deg) (i : J) :
    diag d (some (false, i)) = ∑ p : P, if p.val.1 = i then d (some p) else 0 := by
  simp [diag_apply, term, Finsupp.single_apply, mul_ite]

theorem diag_snd (d : Deg) (i : J) :
    diag d (some (true, i)) = ∑ p : P, if p.val.2 = i then d (some p) else 0 := by
  simp [diag_apply, term, Finsupp.single_apply, mul_ite]

/-- If two arrays with equal row sums differ at an entry, the opposite
inequality occurs elsewhere in that row. We also use this on columns. -/
theorem compensate (d e : Deg) (u : P → J) (p : P) (hp : d (some p) < e (some p))
    (eq : (∑ q : P, if u q = u p then d (some q) else 0) =
      ∑ q : P, if u q = u p then e (some q) else 0) :
    ∃ q, u q = u p ∧ e (some q) < d (some q) := by
  by_contra! h
  refine (Finset.sum_lt_sum ?_ ?_).ne eq
  · intro q _
    by_cases hq : u q = u p
    · simpa only [hq, ite_true] using h q hq
    · simp [hq]
  · exact ⟨p, Finset.mem_univ _, by simpa using hp⟩

def indexSize (p : P) := p.val.1.val + p.val.2.val

theorem no_minimal_diff (d e : Deg) (hd : standard d) (eq : diag d = diag e)
    (p : P) (hp : d (some p) < e (some p))
    (hmin : ∀ q : P, d (some q) ≠ e (some q) → indexSize p ≤ indexSize q) :
    False := by
  obtain ⟨q, hq, hq'⟩ := compensate d e (fun z => z.val.1) p hp
    (by rw [← diag_fst, ← diag_fst, eq])
  obtain ⟨s, hs, hs'⟩ := compensate d e (fun z => z.val.2) p hp
    (by rw [← diag_snd, ← diag_snd, eq])
  change q.val.1 = p.val.1 at hq
  change s.val.2 = p.val.2 at hs
  have ne₁ : q.val.2 ≠ p.val.2 := by
    intro h
    have hqp : q = p := Subtype.ext (Prod.ext hq h)
    subst q
    omega
  have ne₂ : s.val.1 ≠ p.val.1 := by
    intro h
    have hsp : s = p := Subtype.ext (Prod.ext h hs)
    subst s
    omega
  have mq := hmin q hq'.ne'
  have ms := hmin s hs'.ne'
  unfold indexSize at mq ms
  rw [hq] at mq
  rw [hs] at ms
  have h₁ : p.val.1 < s.val.1 := lt_of_le_of_ne (Nat.le_of_add_le_add_right ms) ne₂.symm
  have h₂ : p.val.2 < q.val.2 := lt_of_le_of_ne (Nat.le_of_add_le_add_left mq) ne₁.symm
  exact hd q s (hq.symm ▸ h₁) (hs.symm ▸ h₂) (by omega) (by omega)

/-- Row and column sums determine every standard exponent. At a first
discrepancy, ordered by the sum of the two indices, the compensating
entries in its row and column would form a forbidden nested pair. -/
theorem diag_injective {d e : Deg} (hd : standard d) (he : standard e)
    (eq : diag d = diag e) : d = e := by
  classical
  let F := Finset.univ.filter (fun p : P => d (some p) ≠ e (some p))
  by_cases hF : F.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image F indexSize hF
    have h (q : P) (hq : d (some q) ≠ e (some q)) : indexSize p ≤ indexSize q :=
      hmin q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
    rcases lt_or_gt_of_ne (Finset.mem_filter.mp hp).2 with hp' | hp'
    · exact (no_minimal_diff d e hd eq p hp' h).elim
    · exact (no_minimal_diff e d he eq.symm p hp' fun q hq => h q hq.symm).elim
  · ext o
    cases o with
    | none => rw [← diag_none, ← diag_none, eq]
    | some p =>
      by_contra h
      exact hF ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

end
end Cone.Minors

namespace Cone.Minors
noncomputable section

open MvPolynomial

abbrev Source (R : Type) [CommRing R] := MvPolynomial Ind R
abbrev Target (R : Type) [CommRing R] := MvPolynomial Out R

variable {R : Type} [CommRing R]

def entry (R : Type) [CommRing R] (i j : J) : Source R :=
  if h : i < j then X (some (⟨(i,j),h⟩ : P)) else 0

def relation (R : Type) [CommRing R] : Set (Source R) :=
  {r | ∃ i j s t : J, i < j ∧ j < s ∧ s < t ∧
    r = entry R i j * entry R s t - entry R i s * entry R j t + entry R i t * entry R j s}

def image (R : Type) [CommRing R] (o : Ind) : Target R :=
  Option.elim o (X none) (fun ij =>
    X (some (false, ij.val.1)) * X (some (true, ij.val.2)) -
      X (some (false, ij.val.2)) * X (some (true, ij.val.1)))

def param (R : Type) [CommRing R] : Source R →ₐ[R] Target R :=
  MvPolynomial.aeval (image R)

theorem relation_zero :
    Ideal.span (relation R) ≤ RingHom.ker (param R).toRingHom := by
  rw [Ideal.span_le]
  rintro z ⟨i, j, s, t, hij, hjs, hst, rfl⟩
  change param R _ = 0
  simp only [entry, dite_eq_left hij, dite_eq_left hst, dite_eq_left (hij.trans hjs),
    dite_eq_left (hjs.trans hst), dite_eq_left (hij.trans (hjs.trans hst)), dite_eq_left hjs,
    param, map_add, map_sub, map_mul, MvPolynomial.aeval_X, image, Option.elim_some]
  ring

def cost : Ind → ℕ
  | none => 0
  | some p => (p.val.2.val - p.val.1.val)^2

def energy : Deg →+ ℕ := Finsupp.weight cost

/-- Replacing a nested pair by either other pairing strictly decreases
the sum of the squares of the two lengths. -/
theorem shorter (a b c d : ℕ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (c-a)^2 + (d-b)^2 < (d-a)^2 + (c-b)^2 ∧
    (b-a)^2 + (d-c)^2 < (d-a)^2 + (c-b)^2 := by
  rw [show d - a = (b-a) + (c-b) + (d-c) by omega,
    show c - a = (b-a) + (c-b) by omega,
    show d - b = (c-b) + (d-c) by omega]
  have h : 0 < (b-a) * (d-c) := Nat.mul_pos (by omega) (by omega)
  have h' : 0 ≤ (c-b) * ((b-a) + (c-b) + (d-c)) := Nat.zero_le _
  constructor <;> nlinarith

end
end Cone.Minors

namespace Cone.Minors
noncomputable section

open MvPolynomial

def atom (p : P) : Deg := Finsupp.single (some p) 1

theorem factor_pair {d : Deg} (p q : P) (hpq : p.val.1 < q.val.1)
    (hp : d (some p) ≠ 0) (hq : d (some q) ≠ 0) :
    ∃ f : Deg, d = f + atom p + atom q := by
  have ne : some p ≠ some q := fun h => hpq.ne (congrArg (fun z : P => z.val.1) (Option.some.inj h))
  have hl : atom p + atom q ≤ d := by
    rw [Finsupp.le_def]
    intro i
    rw [Finsupp.add_apply, atom, atom, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h h'
    · exact (ne (h.trans h'.symm)).elim
    · subst i
      omega
    · subst i
      omega
    · simp
  exact ⟨d - (atom p + atom q), by rw [add_assoc, tsub_add_cancel_of_le hl]⟩

theorem energy_pair (f : Deg) (p q : P) :
    energy (f + atom p + atom q) = energy f + (cost (some p) + cost (some q)) := by
  simp only [map_add, atom, energy, Finsupp.weight_single, one_smul, add_assoc]

variable {R : Type} [CommRing R]

theorem replace_pair (f : Deg) (a : R) (p q : P) (hp : p.val.1 < q.val.1)
    (hq : q.val.2 < p.val.2) :
    ∃ u v : Deg, energy u < energy (f + atom p + atom q) ∧
      energy v < energy (f + atom p + atom q) ∧
      monomial (f + atom p + atom q) a - (monomial u a - monomial v a) ∈
        Ideal.span (relation R) := by
  obtain ⟨⟨i,t⟩, hit⟩ := p
  obtain ⟨⟨j,s⟩, hjs⟩ := q
  change i < j at hp
  change s < t at hq
  change j < s at hjs
  have his := hp.trans hjs
  have hjt := hjs.trans hq
  refine ⟨f + atom ⟨(i,s), his⟩ + atom ⟨(j,t), hjt⟩,
    f + atom ⟨(i,j), hp⟩ + atom ⟨(s,t), hq⟩, ?_, ?_, ?_⟩
  · rw [energy_pair, energy_pair]
    exact Nat.add_lt_add_left (shorter i.val j.val s.val t.val hp hjs hq).1 _
  · rw [energy_pair, energy_pair]
    exact Nat.add_lt_add_left (shorter i.val j.val s.val t.val hp hjs hq).2 _
  · let z := entry R i j * entry R s t - entry R i s * entry R j t + entry R i t * entry R j s
    have hz : z ∈ Ideal.span (relation R) :=
      Ideal.subset_span ⟨i, j, s, t, hp, hjs, hq, rfl⟩
    have eq : monomial (f + atom ⟨(i,t), hit⟩ + atom ⟨(j,s), hjs⟩) a -
        (monomial (f + atom ⟨(i,s), his⟩ + atom ⟨(j,t), hjt⟩) a -
         monomial (f + atom ⟨(i,j), hp⟩ + atom ⟨(s,t), hq⟩) a) = monomial f a * z := by
      change i < t at hit
      simp only [atom, monomial_add_single, pow_one, z, entry, dite_eq_left hp,
        dite_eq_left hq, dite_eq_left hit, dite_eq_left hjs, dite_eq_left his, dite_eq_left hjt]
      ring
    rw [eq]
    exact Ideal.mul_mem_left _ _ hz

end
end Cone.Minors

namespace Cone.Minors
noncomputable section

open MvPolynomial

variable {R : Type} [CommRing R]

def normal (f : Source R) : Prop := ∀ d ∈ f.support, standard d

theorem normal_sub {f g : Source R} (hf : normal f) (hg : normal g) : normal (f-g) := by
  intro d hd
  rcases Finset.mem_union.mp (support_sub _ _ _ hd) with h | h
  · exact hf d h
  · exact hg d h

theorem straighten_one (d : Deg) (a : R) :
    ∃ f : Source R, normal f ∧ monomial d a - f ∈ Ideal.span (relation R) := by
  induction d using (measure energy).wf.induction with
  | h d ih =>
    by_cases h : standard d
    · refine ⟨monomial d a, ?_, by simp⟩
      intro e he
      have heq := Finset.mem_singleton.mp (support_monomial_subset he)
      exact heq.symm ▸ h
    unfold standard at h
    push Not at h
    obtain ⟨p, q, hpq, hqp, hp, hq⟩ := h
    obtain ⟨b, rfl⟩ := factor_pair p q hpq hp hq.1
    obtain ⟨u, v, hu, hv, hrel⟩ := replace_pair b a p q hpq hqp
    obtain ⟨f, hf, hu'⟩ := ih u hu
    obtain ⟨g, hg, hv'⟩ := ih v hv
    let I := Ideal.span (relation R)
    refine ⟨f - g, normal_sub hf hg, ?_⟩
    have hsum := I.add_mem hrel (I.sub_mem hu' hv')
    convert hsum using 1
    abel

/-- Every polynomial is congruent to a sum of standard monomials, by
induction on the energy of each of its exponents. -/
theorem straighten (f : Source R) :
    ∃ g : Source R, normal g ∧ f - g ∈ Ideal.span (relation R) := by
  choose g h using fun d => straighten_one d (f.coeff d)
  refine ⟨∑ d ∈ f.support, g d, ?_, ?_⟩
  · intro e he
    obtain ⟨d, _, hd⟩ := Finset.mem_biUnion.mp (support_sum he)
    exact (h d).1 e hd
  · have hs := (Ideal.span (relation R)).sum_mem
      (t := f.support) (f := fun d => monomial d (f.coeff d) - g d) (fun d _ => (h d).2)
    rw [Finset.sum_sub_distrib, ← f.as_sum] at hs
    exact hs

end
end Cone.Minors

namespace Cone.Minors
noncomputable section

open MvPolynomial

def weight : Out → ℕ
  | some (true, i) => i.val
  | _ => 0

def degree : Exp →+ ℕ := Finsupp.weight weight

variable {R : Type} [CommRing R]

/-- Every other term has smaller weight. This version keeps the specified
coefficient even when it is zero or a zero divisor. -/
def leading (f : Target R) (d : Exp) (a : R) : Prop :=
  ∀ z ∈ (f - monomial d a).support, degree z < degree d

theorem leading_monomial (d : Exp) (a : R) : leading (monomial d a) d a := by
  simp [leading]

theorem leading_le {f : Target R} {d : Exp} {a : R} (h : leading f d a)
    (z : Exp) (hz : z ∈ f.support) : degree z ≤ degree d := by
  have hz' : z ∈ ((f - monomial d a) + monomial d a).support := by simpa using hz
  rcases Finset.mem_union.mp (support_add hz') with hl | hm
  · exact (h z hl).le
  · rw [Finset.mem_singleton.mp (support_monomial_subset hm)]

theorem leading_mul {f g : Target R} {d e : Exp} {a b : R}
    (hf : leading f d a) (hg : leading g e b) : leading (f*g) (d+e) (a*b) := by
  have eq : f*g - monomial (d+e) (a*b) =
      (f - monomial d a) * g + monomial d a * (g - monomial e b) := by
    rw [← monomial_mul_monomial]
    ring
  intro z hz
  rw [eq] at hz
  rw [map_add]
  rcases Finset.mem_union.mp (support_add hz) with h | h
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
    rw [map_add]
    exact add_lt_add_of_lt_of_le (hf u hu) (leading_le hg v hv)
  · obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h)
    rw [map_add, Finset.mem_singleton.mp (support_monomial_subset hu)]
    exact Nat.add_lt_add_left (hg v hv) _

theorem leading_image (R : Type) [CommRing R] (o : Ind) :
    leading (image R o) (term o) 1 := by
  cases o with
  | none => exact leading_monomial _ _
  | some p =>
    intro z hz
    simp only [image, Option.elim_some, X, term, monomial_mul_monomial, one_mul] at hz
    rw [sub_right_comm, sub_self, zero_sub, support_neg] at hz
    rw [Finset.mem_singleton.mp (support_monomial_subset hz)]
    simp only [degree, term, map_add, Finsupp.weight_single, one_smul, weight, zero_add]
    exact p.property

end
end Cone.Minors

namespace Cone.Minors
noncomputable section

open MvPolynomial

variable {R : Type} [CommRing R]

theorem leading_param (d : Deg) (a : R) :
    leading (param R (monomial d a)) (diag d) a := by
  induction d using Finsupp.induction₂ with
  | zero =>
    rw [map_zero, ← C_apply]
    change leading (MvPolynomial.aeval (image R) (C a)) 0 a
    rw [aeval_C]
    exact leading_monomial 0 a
  | add_single o n d _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n h =>
      rw [Finsupp.single_add, ← add_assoc, monomial_add_single, pow_one, map_mul,
        map_add, show diag (Finsupp.single o 1) = term o from by
          rw [diag, Finsupp.weight_single, one_smul]]
      rw [show param R (X o) = image R o from MvPolynomial.aeval_X _ _]
      simpa only [mul_one] using leading_mul h (leading_image R o)

theorem top_coeff (d : Deg) (a : R) (z : Exp) (hz : degree (diag d) ≤ degree z) :
    (param R (monomial d a)).coeff z = if diag d = z then a else 0 := by
  have h : z ∉ (param R (monomial d a) - monomial (diag d) a).support :=
    fun h' => (leading_param d a z h').not_ge hz
  rw [mem_support_iff, not_ne_iff, coeff_sub, sub_eq_zero, coeff_monomial] at h
  exact h

/-- For a standard sum the coefficient of any maximal-weight diagonal
term is its original coefficient. Thus the parameterization is injective
on standard sums over every commutative coefficient ring. -/
theorem normal_zero (f : Source R) (hn : normal f) (hz : param R f = 0) : f = 0 := by
  by_contra hf
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image f.support (fun d => degree (diag d))
    (support_nonempty.mpr hf)
  have eq : (param R f).coeff (diag d) = f.coeff d := by
    conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
    rw [Finset.sum_eq_single_of_mem d hd]
    · rw [top_coeff _ _ _ le_rfl, ite_eq_left rfl]
    · intro e he hne
      rw [top_coeff _ _ _ (hmax e he), ite_eq_right]
      exact fun h => hne (diag_injective (hn _ he) (hn _ hd) h)
  rw [hz] at eq
  exact (mem_support_iff.mp hd) (by simpa using eq.symm)

theorem ideal_eq (R : Type) [CommRing R] :
    RingHom.ker (param R).toRingHom = Ideal.span (relation R) := by
  refine le_antisymm ?_ relation_zero
  intro f hf
  change param R f = 0 at hf
  obtain ⟨g, hg, he⟩ := straighten f
  have h : param R (f-g) = 0 := relation_zero he
  rw [map_sub, hf, zero_sub, neg_eq_zero] at h
  simpa only [normal_zero g hg h, sub_zero] using he

end
end Cone.Minors

namespace Cone

/-- Over an infinite field the polynomial obtained by multiplying by the
defining inequality vanishes everywhere. A nonzero multiplier cancels. -/
private theorem vanish_on_principal_open {R L σ : Type} [CommRing R] [Field L] [Infinite L]
    [Algebra R L] (hinj : Function.Injective (algebraMap R L))
    (f : MvPolynomial σ R) (d : MvPolynomial σ L) (hd : d ≠ 0)
    (h : ∀ u : σ → L, MvPolynomial.eval u d ≠ 0 → MvPolynomial.aeval u f = 0) :
    f = 0 := by
  have he : d * MvPolynomial.map (algebraMap R L) f = 0 := by
    apply MvPolynomial.funext
    intro u
    rw [map_mul, map_zero, MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    by_cases hu : MvPolynomial.eval u d = 0
    · rw [hu, zero_mul]
    · rw [h u hu, mul_zero]
  apply MvPolynomial.map_injective (algebraMap R L) hinj
  rw [map_zero]
  exact (mul_eq_zero.mp he).resolve_left hd

private def quadratic {S : Type} [CommRing S] (x : J → S) : S :=
  x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2

private noncomputable def discriminant (L : Type) [Field L] : MvPolynomial (Option (Bool × J)) L :=
  let x := fun i : J => (MvPolynomial.X (some (false,i)) : MvPolynomial (Option (Bool × J)) L)
  let y := fun i : J => (MvPolynomial.X (some (true,i)) : MvPolynomial (Option (Bool × J)) L)
  (quadratic (x+y) - quadratic x - quadratic y)^2 - 4 * quadratic x * quadratic y

private theorem eval_discriminant {L : Type} [Field L] (u : Option (Bool × J) → L) :
    MvPolynomial.eval u (discriminant L) =
      let x := fun i : J => u (some (false,i))
      let y := fun i : J => u (some (true,i))
      (quadratic (x+y) - quadratic x - quadratic y)^2 - 4 * quadratic x * quadratic y := by
  simp [discriminant, quadratic, Pi.add_apply]

private theorem discriminant_ne_zero (L : Type) [Field L] : discriminant L ≠ 0 := by
  let u : Option (Bool × J) → L := fun o =>
    Option.elim o 0 (fun p => if p.1 then (if p.2 = 6 then 1 else 0)
      else (if p.2 = 0 then 1 else 0))
  have hu : MvPolynomial.eval u (discriminant L) = 1 := by
    rw [eval_discriminant]
    simp [u, quadratic, Pi.add_apply]
  intro h
  rw [h, map_zero] at hu
  exact zero_ne_one hu

theorem open_locus : (by
  classical
  exact
      ∀ (R : Type) [CommRing R],
        let A := MvPolynomial (Option P) R
        let Z := MvPolynomial (Option (Bool × J)) R
        let X := fun i j : J => if h : i < j then
          (MvPolynomial.X (some (⟨(i,j),h⟩ : P)) : A) else 0
        let rel := {r : A | ∃ i j s t : J, i < j ∧ j < s ∧ s < t ∧
          r = X i j * X s t - X i s * X j t + X i t * X j s}
        let v := fun (b : Bool) (i : J) => (MvPolynomial.X (some (b,i)) : Z)
        let φ : A →ₐ[R] Z := MvPolynomial.aeval
          (fun o : Option P => Option.elim o (MvPolynomial.X (none : Option (Bool × J)) : Z) (fun ij : P =>
            v false ij.val.1 * v true ij.val.2 - v false ij.val.2 * v true ij.val.1))
        RingHom.ker φ.toRingHom = Ideal.span rel →
        ∀ (L : Type) [Field L] [CharZero L] [Algebra R L],
          Function.Injective (algebraMap R L) →
          let Q := fun x : J → L => x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2
          ∀ f : A, (f ∈ Ideal.span rel ↔
            (∀ (a : L) (x y : J → L),
              (Q (x+y) - Q x - Q y)^2 ≠ 4*Q x*Q y →
              MvPolynomial.aeval
                (fun o : Option P => Option.elim o a (fun ij =>
                  x ij.val.1 * y ij.val.2 - x ij.val.2 * y ij.val.1)) f = 0))) := by
  classical
  intro R _ A Z X rel v φ hker L _ _ _ hinj Q f
  have he (u : Option (Bool × J) → L) :
      MvPolynomial.aeval u (φ f) =
        MvPolynomial.aeval (fun o : Option P => Option.elim o (u none) (fun ij =>
          u (some (false,ij.val.1)) * u (some (true,ij.val.2)) -
          u (some (false,ij.val.2)) * u (some (true,ij.val.1)))) f := by
    let w := fun o : Option P => Option.elim o (u none) (fun ij =>
      u (some (false,ij.val.1)) * u (some (true,ij.val.2)) -
      u (some (false,ij.val.2)) * u (some (true,ij.val.1)))
    have hh : (MvPolynomial.aeval u).comp φ = MvPolynomial.aeval w := by
      apply MvPolynomial.algHom_ext
      intro o
      cases o <;> simp [φ, v, w]
    exact DFunLike.congr_fun hh f
  rw [← hker, RingHom.mem_ker]
  change φ f = 0 ↔ _
  constructor
  · intro h a x y _
    let u : Option (Bool × J) → L := fun o =>
      Option.elim o a (fun p => if p.1 then y p.2 else x p.2)
    have hu := he u
    rw [h, map_zero] at hu
    exact hu.symm
  · intro hz
    apply vanish_on_principal_open hinj (φ f) (discriminant L) (discriminant_ne_zero L)
    intro u hu
    rw [he]
    rw [eval_discriminant] at hu
    exact hz (u none) (fun i => u (some (false,i))) (fun i => u (some (true,i)))
      (sub_ne_zero.mp hu)

end Cone

namespace Cone

private def pairVec {k : Type} [Field k] (i : J) : J → k :=
  fun j => if j = i then 1 else 0

private def altSeven {k : Type} [Field k] (x y : J → k) : k :=
  x 0*y 5 - x 5*y 0 + x 1*y 4 - x 4*y 1 + x 2*y 3 - x 3*y 2

/-- Testing the first six coordinate vectors forces both arguments of a
singular pair onto the last coordinate line. -/
private theorem regular_seven {k : Type} [Field k] (x y : J → k)
    (hli : LinearIndependent k ![x,y]) :
    ∃ u v : J → k, altSeven u y + altSeven x v ≠ 0 := by
  by_contra hn
  simp only [not_exists, ne_eq, not_not] at hn
  have hl (i : J) := hn (pairVec i) 0
  have hr (i : J) := hn 0 (pairVec i)
  have hy (a : J) (ha : a ≠ 6) : y a = 0 := by
    fin_cases a
    · simpa [pairVec, altSeven] using hl 5
    · simpa [pairVec, altSeven] using hl 4
    · simpa [pairVec, altSeven] using hl 3
    · simpa [pairVec, altSeven] using hl 2
    · simpa [pairVec, altSeven] using hl 1
    · simpa [pairVec, altSeven] using hl 0
    · exact (ha rfl).elim
  have hx (a : J) (ha : a ≠ 6) : x a = 0 := by
    fin_cases a
    · simpa [pairVec, altSeven] using hr 5
    · simpa [pairVec, altSeven] using hr 4
    · simpa [pairVec, altSeven] using hr 3
    · simpa [pairVec, altSeven] using hr 2
    · simpa [pairVec, altSeven] using hr 1
    · simpa [pairVec, altSeven] using hr 0
    · exact (ha rfl).elim
  have h6 : y 6 ≠ 0 := by
    intro h
    apply (linearIndependent_fin2.mp hli).1
    change y = 0
    funext a
    by_cases ha : a = 6
    · exact ha.symm ▸ h
    · exact hy a ha
  apply (linearIndependent_fin2.mp hli).2 (x 6 / y 6)
  change (x 6 / y 6) • y = x
  funext a
  by_cases ha : a = 6
  · subst a
    exact div_mul_cancel₀ _ h6
  · simp [hx a ha, hy a ha]

private theorem cells_seven (k : Type) [Field k] [DecidableEq k] :
    Fintype.card {j : P // altSeven (k := k) (pairVec j.val.1) (pairVec j.val.2) = 0} = 18 := by
  have h (j : P) : altSeven (k := k) (pairVec j.val.1) (pairVec j.val.2) = 0 ↔
      j.val.1.val + j.val.2.val ≠ 5 := by
    rcases j with ⟨⟨a, b⟩, hab⟩
    change a < b at hab
    fin_cases a <;> fin_cases b <;> simp [altSeven, pairVec] at hab ⊢
  rw [Fintype.card_congr (Equiv.subtypeEquivRight h)]
  decide

private def pos (a b : J) (h : a < b := by decide) : P := ⟨(a,b), h⟩

private def incoming (j : P) : Finset P :=
  Finset.univ.filter fun i =>
    (i.val.1.val + 1 = j.val.1.val ∧ i.val.2 = j.val.2) ∨
      (i.val.1 = j.val.1 ∧ i.val.2.val + 1 = j.val.2.val)

private def hyperSeven (E : Type) [Field E] : Module.End E (P → E) :=
  (Matrix.of fun j i : P => if
    (i.val.1.val + 1 = j.val.1.val ∧ i.val.2 = j.val.2) ∨
      (i.val.1 = j.val.1 ∧ i.val.2.val + 1 = j.val.2.val)
    then (1 : E) else 0).toLin'

private theorem hyperSeven_apply {E : Type} [Field E] (x : P → E) (j : P) :
    (hyperSeven E) x j = ∑ i ∈ incoming j, x i := by
  simp [hyperSeven, Matrix.toLin'_apply, Matrix.mulVec_apply, dotProduct,
    incoming, Finset.sum_filter, ite_mul]

/-- Each matrix row is the sum over at most two predecessors. -/
private def boxRows : List (P × Finset P) :=
  [(pos 0 1, ∅),
   (pos 0 2, {pos 0 1}),
   (pos 0 3, {pos 0 2}),
   (pos 0 4, {pos 0 3}),
   (pos 0 5, {pos 0 4}),
   (pos 0 6, {pos 0 5}),
   (pos 1 2, {pos 0 2}),
   (pos 1 3, {pos 0 3, pos 1 2}),
   (pos 1 4, {pos 0 4, pos 1 3}),
   (pos 1 5, {pos 0 5, pos 1 4}),
   (pos 1 6, {pos 0 6, pos 1 5}),
   (pos 2 3, {pos 1 3}),
   (pos 2 4, {pos 1 4, pos 2 3}),
   (pos 2 5, {pos 1 5, pos 2 4}),
   (pos 2 6, {pos 1 6, pos 2 5}),
   (pos 3 4, {pos 2 4}),
   (pos 3 5, {pos 2 5, pos 3 4}),
   (pos 3 6, {pos 2 6, pos 3 5}),
   (pos 4 5, {pos 3 5}),
   (pos 4 6, {pos 3 6, pos 4 5}),
   (pos 5 6, {pos 4 6})]

private theorem rows_cover : ∀ j : P, (j, incoming j) ∈ boxRows := by decide

private theorem rows_correct : ∀ t ∈ boxRows, incoming t.1 = t.2 := by decide

private theorem kernel_rows {E : Type} [Field E] (z : P → E) :
    z ∈ LinearMap.ker (hyperSeven E) ↔ ∀ t ∈ boxRows, (∑ i ∈ t.2, z i) = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [hyperSeven_apply, Pi.zero_apply]
  constructor
  · intro hz t ht
    rw [← rows_correct t ht]
    exact hz _
  · intro hz j
    exact hz _ (rows_cover j)

private theorem kernel_equations {E : Type} [Field E] (z : P → E) :
    z ∈ LinearMap.ker (hyperSeven E) ↔
      z (pos 0 1) = 0 ∧
      z (pos 0 2) = 0 ∧
      z (pos 0 3) = 0 ∧
      z (pos 0 4) = 0 ∧
      z (pos 0 5) = 0 ∧
      z (pos 0 2) = 0 ∧
      z (pos 0 3) + z (pos 1 2) = 0 ∧
      z (pos 0 4) + z (pos 1 3) = 0 ∧
      z (pos 0 5) + z (pos 1 4) = 0 ∧
      z (pos 0 6) + z (pos 1 5) = 0 ∧
      z (pos 1 3) = 0 ∧
      z (pos 1 4) + z (pos 2 3) = 0 ∧
      z (pos 1 5) + z (pos 2 4) = 0 ∧
      z (pos 1 6) + z (pos 2 5) = 0 ∧
      z (pos 2 4) = 0 ∧
      z (pos 2 5) + z (pos 3 4) = 0 ∧
      z (pos 2 6) + z (pos 3 5) = 0 ∧
      z (pos 3 5) = 0 ∧
      z (pos 3 6) + z (pos 4 5) = 0 ∧
      z (pos 4 6) = 0 := by
  rw [kernel_rows]
  simp [boxRows, pos]

/-- Once the entries in positions (1,6), (3,6), and (5,6) vanish,
successive two-term equations force every entry of a kernel vector to vanish. -/
private theorem kernel_zero {E : Type} [Field E] (z : P → E)
    (hz : z ∈ LinearMap.ker (hyperSeven E)) (h16 : z (pos 1 6) = 0)
    (h36 : z (pos 3 6) = 0) (h56 : z (pos 5 6) = 0) : z = 0 := by
  obtain ⟨h01, h02, h03, h04, h05, _, e12, _, e14, e06, h13, e23,
    e15, e25, h24, e34, e26, h35, e45, h46⟩ := (kernel_equations z).mp hz
  have h12 : z (pos 1 2) = 0 := by simpa [h03] using e12
  have h14 : z (pos 1 4) = 0 := by simpa [h05] using e14
  have h15 : z (pos 1 5) = 0 := by simpa [h24] using e15
  have h06 : z (pos 0 6) = 0 := by simpa [h15] using e06
  have h23 : z (pos 2 3) = 0 := by simpa [h14] using e23
  have h25 : z (pos 2 5) = 0 := by simpa [h16] using e25
  have h26 : z (pos 2 6) = 0 := by simpa [h35] using e26
  have h34 : z (pos 3 4) = 0 := by simpa [h25] using e34
  have h45 : z (pos 4 5) = 0 := by simpa [h36] using e45
  have hall : ∀ t ∈ boxRows, z t.1 = 0 := by
    simp [boxRows, h01, h02, h03, h04, h05, h06, h12, h13, h14, h15, h16,
      h23, h24, h25, h26, h34, h35, h36, h45, h46, h56]
  funext i
  exact hall _ (rows_cover i)

/-- The three free parameters alternate in sign on their respective diagonals. -/
private def kernelVector {E : Type} [Field E] (c : Fin 3 → E) (j : P) : E :=
  match j.val.1.val, j.val.2.val with
  | 1, 6 | 3, 4 => c 0
  | 2, 5 => -c 0
  | 3, 6 => c 1
  | 4, 5 => -c 1
  | 5, 6 => c 2
  | _, _ => 0

private theorem kernelVector_mem {E : Type} [Field E] (c : Fin 3 → E) :
    kernelVector c ∈ LinearMap.ker (hyperSeven E) := by
  rw [kernel_equations]
  simp [kernelVector, pos]

private theorem hyper_rank (E : Type) [Field E] :
    Module.finrank E ↥(LinearMap.range (hyperSeven E)) = 18 := by
  let pick : Fin 3 → P := ![pos 1 6, pos 3 6, pos 5 6]
  let proj : LinearMap.ker (hyperSeven E) →ₗ[E] (Fin 3 → E) :=
    { toFun := fun z i => z.val (pick i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective proj := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    exact Subtype.ext (kernel_zero z.val z.property
      (congrFun hz 0) (congrFun hz 1) (congrFun hz 2))
  have hs : Function.Surjective proj := by
    intro c
    refine ⟨⟨kernelVector c, kernelVector_mem c⟩, ?_⟩
    funext i
    fin_cases i <;> rfl
  have hdim := (LinearEquiv.ofBijective proj ⟨hi, hs⟩).finrank_eq
  rw [Module.finrank_pi, Fintype.card_fin] at hdim
  have h := (hyperSeven E).finrank_range_add_finrank_ker
  rw [hdim, Module.finrank_pi, show Fintype.card P = 21 by decide] at h
  omega

theorem finish (chart closure : Prop) (hc : chart) (hd : closure) : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field E] [CharZero E],
      let K := J → k
      let e : J → K := fun i j => if j = i then 1 else 0
      let lin := fun x y : K =>
        x 0*y 5 - x 5*y 0 + x 1*y 4 - x 4*y 1 + x 2*y 3 - x 3*y 2
      let regular := ∀ x y : K, LinearIndependent k ![x,y] →
        ∃ u v : K, lin u y + lin x v ≠ 0
      let cells := {j : P // lin (e j.val.1) (e j.val.2) = 0}
      let V := P → E
      let addBox := fun i j : P =>
        (i.val.1.val + 1 = j.val.1.val ∧ i.val.2 = j.val.2) ∨
        (i.val.1 = j.val.1 ∧ i.val.2.val + 1 = j.val.2.val)
      let hyper : Module.End E V :=
        (Matrix.of fun j i : P => if addBox i j then (1 : E) else 0).toLin'
      regular ∧ Fintype.card cells = 18 ∧
      Module.finrank E ↥(LinearMap.range hyper) = 18 ∧
      ∀ (M : Submodule E V) (H : Type) [AddCommGroup H] [Module E H]
        (res : V →ₗ[E] H) (push : H →ₗ[E] V),
        IsCompl M (LinearMap.ker hyper) →
        (regular → Nonempty (H ≃ₗ[E] (cells → E))) →
        push.comp res = hyper →
        let r := res.comp M.subtype
        Function.Bijective r ∧
        ∀ (stalk : k → k → Type)
          [∀ b q, AddCommGroup (stalk b q)] [∀ b q, Module E (stalk b q)],
          ∀ b q : k, ∀ (A D T : Type)
            [AddCommGroup A] [Module E A]
            [AddCommGroup D] [Module E D]
            [AddCommGroup T] [Module E T],
            let L := TensorProduct E (↥M) A
            let N := TensorProduct E H A
            let m := TensorProduct.map r (LinearMap.id : A →ₗ[E] A)
            ∀ (left : D →ₗ[E] N) (radial : N →ₗ[E] T) (right : T →ₗ[E] D)
              (gysin : L →ₗ[E] T) (ev : T →ₗ[E] stalk b q)
              (bd : stalk b q →ₗ[E] L),
              Subsingleton D →
              (regular → LinearMap.range left = LinearMap.ker radial ∧
                LinearMap.range radial = LinearMap.ker right) →
              gysin = radial.comp m →
              (chart → closure → LinearMap.range gysin = LinearMap.ker ev ∧
                LinearMap.range ev = LinearMap.ker bd ∧
                LinearMap.range bd = LinearMap.ker gysin) →
              Function.Bijective radial ∧ Function.Bijective gysin ∧
              Subsingleton (stalk b q)) := by
  classical
  intro k E fk algK charK fe charE K e lin regular cells V addBox hyper
  have hr : regular := regular_seven
  have he : Fintype.card cells = 18 := cells_seven k
  have hh : Module.finrank E ↥(LinearMap.range hyper) = 18 := hyper_rank E
  refine ⟨hr, he, hh, ?_⟩
  intro M H agH modH res push hcompl hH hpush r
  obtain ⟨φ⟩ := hH hr
  have : FiniteDimensional E H := φ.symm.finiteDimensional
  have hdim : Module.finrank E M = Module.finrank E H := by
    let ψ := ((LinearMap.ker hyper).quotientEquivOfIsCompl M hcompl.symm).symm.trans
      hyper.quotKerEquivRange
    rw [ψ.finrank_eq, hh, φ.finrank_eq, Module.finrank_pi, he]
  have hi : Function.Injective r := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have hxk : x.val ∈ LinearMap.ker hyper := by
      change res x.val = 0 at hx
      rw [LinearMap.mem_ker, ← hpush, LinearMap.comp_apply, hx, map_zero]
    exact Subtype.ext (Submodule.disjoint_def.mp hcompl.disjoint _ x.property hxk)
  have hrb : Function.Bijective r :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
  refine ⟨hrb, ?_⟩
  intro stalk agS modS b q A D T agA modA agD modD agT modT L N m
    left radial right gysin ev bd hD hex hcomp hst
  obtain ⟨hl, ht⟩ := hex hr
  have hl0 : left = 0 := by
    apply LinearMap.ext
    intro d
    rw [Subsingleton.elim d 0, map_zero, map_zero]
  have ht0 : right = 0 := LinearMap.ext fun _ => Subsingleton.elim _ _
  have hrad : Function.Bijective radial :=
    ⟨LinearMap.ker_eq_bot.mp (hl.symm.trans (LinearMap.range_eq_bot.mpr hl0)),
     LinearMap.range_eq_top.mp (ht.trans (LinearMap.ker_eq_top.mpr ht0))⟩
  have hm : Function.Bijective m :=
    TensorProduct.map_bijective hrb (g := (LinearMap.id : A →ₗ[E] A)) Function.bijective_id
  have hg : Function.Bijective gysin := by
    rw [hcomp]
    exact hrad.comp hm
  refine ⟨hrad, hg, ?_⟩
  obtain ⟨hge, heb, hbg⟩ := hst hc hd
  have hev : ev = 0 :=
    LinearMap.ker_eq_top.mp (hge.symm.trans (LinearMap.range_eq_top.mpr hg.2))
  have hbd : bd = 0 := by
    apply LinearMap.ext
    intro x
    apply hg.1
    change gysin (bd x) = gysin 0
    rw [map_zero]
    apply LinearMap.mem_ker.mp
    rw [← hbg]
    exact LinearMap.mem_range.mpr ⟨x, rfl⟩
  have hempty : (⊤ : Submodule E (stalk b q)) = ⊥ := by
    rw [← LinearMap.ker_eq_top.mpr hbd, ← heb, hev, LinearMap.range_zero]
  have hz (x : stalk b q) : x = 0 :=
    (Submodule.eq_bot_iff _).mp hempty x Submodule.mem_top
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

end Cone

theorem Conjectures.LanglandsBridges.F4OddOrthogonalConeSecondArmVanishing : (by
  classical
  exact
    let J := Fin 7
    let P := {ij : J × J // ij.1 < ij.2}
    let chart : Prop :=
      ∀ (R C : Type) [CommRing R] [Ring C] [Algebra R C],
        let W := J → R
        let Q := fun x : W => x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2
        let B := fun x y : W => Q (x + y) - Q x - Q y
        let h := fun x y : W => x 6*y 0 + x 5*y 1 + x 4*y 2 + x 3*y 3
        let wedge := fun x y : W => fun j : P =>
          x j.val.1 * y j.val.2 - x j.val.2 * y j.val.1
        let c := fun p : P → R =>
          p ⟨(0,6),by decide⟩ + p ⟨(1,5),by decide⟩ + p ⟨(2,4),by decide⟩
        let d := fun p : P → R =>
          p ⟨(0,1),by decide⟩ * p ⟨(5,6),by decide⟩ +
          p ⟨(0,2),by decide⟩ * p ⟨(4,6),by decide⟩ +
          p ⟨(0,3),by decide⟩ * p ⟨(3,6),by decide⟩ +
          p ⟨(1,2),by decide⟩ * p ⟨(4,5),by decide⟩ +
          p ⟨(1,3),by decide⟩ * p ⟨(3,5),by decide⟩ +
          p ⟨(2,3),by decide⟩ * p ⟨(3,4),by decide⟩
        let r := algebraMap R C
        ∀ i : W →ₗ[R] C,
          let e := fun j : J => i (fun k => if k = j then 1 else 0)
          let U := fun j : P => e j.val.1 * e j.val.2
          let E := fun p : P → R => ∑ j, p j • U j
          let g := fun t a : R => fun p : P → R => r (t - a - c p) + E p
          let star := fun t a : R => fun p : P → R => r (t - a) - E p
          let lattice := fun w : R × (P → R) =>
            Set.range (fun f : Polynomial C =>
              ((Polynomial.X : Polynomial C) + Polynomial.C (g 0 w.1 w.2)) * f)
          (∀ x : W, i x * i x = r (Q x)) →
          LinearIndependent R (fun j : Option P => Option.elim j (1 : C) U) →
          (∀ (w : R × (P → R)) (f : Polynomial C), ∃! z : C, f - Polynomial.C z ∈ lattice w) ∧
          Function.Injective lattice ∧
          ∀ (x y : W) (a t : R),
            let p := wedge x y
            let s := 2*a + c p
            let m := a^2 + a*c p - d p
            let D := t^2 - s*t + m
            E p = i x * i y - r (h x y) ∧
            d p = c p*h x y + (h x y)^2 - Q x*Q y ∧
            s^2 - 4*m = (B x y)^2 - 4*Q x * Q y ∧
            g t a p * star t a p = r D ∧ star t a p * g t a p = r D ∧
            (∀ z : W,
              let T := B y z • x - B x z • y
              let N := (h x y * B y z - Q y * B x z) • x +
                ((c p + h x y) * B x z - Q x * B y z) • y
              g t a p * i z * star t a p = i (D • z + (t - a) • T + N)) ∧
            (Q x = 0 → Q y = 0 →
              let u := a - h x y
              let v := a + c p + h x y
              D = (t-u)*(t-v) ∧
              B x y • g t a p = (t-u) • (i x * i y) + (t-v) • (i y * i x) ∧
              (i x * i y)*(i x * i y) = B x y • (i x * i y) ∧
              (i x * i y)*(i y * i x) = 0)
    let closure : Prop :=
      ∀ (R : Type) [CommRing R],
        let A := MvPolynomial (Option P) R
        let Z := MvPolynomial (Option (Bool × J)) R
        let X := fun i j : J => if h : i < j then
          (MvPolynomial.X (some (⟨(i,j),h⟩ : P)) : A) else 0
        let rel := {r : A | ∃ i j s t : J, i < j ∧ j < s ∧ s < t ∧
          r = X i j * X s t - X i s * X j t + X i t * X j s}
        let v := fun (b : Bool) (i : J) => (MvPolynomial.X (some (b,i)) : Z)
        let φ : A →ₐ[R] Z := MvPolynomial.aeval
          (fun o : Option P => Option.elim o (MvPolynomial.X (none : Option (Bool × J)) : Z) (fun ij : P =>
            v false ij.val.1 * v true ij.val.2 - v false ij.val.2 * v true ij.val.1))
        RingHom.ker φ.toRingHom = Ideal.span rel ∧
        ∀ (L : Type) [Field L] [CharZero L] [Algebra R L],
          Function.Injective (algebraMap R L) →
          let Q := fun x : J → L => x 0*x 6 + x 1*x 5 + x 2*x 4 + (x 3)^2
          ∀ f : A, (f ∈ Ideal.span rel ↔
            (∀ (a : L) (x y : J → L),
              (Q (x+y) - Q x - Q y)^2 ≠ 4*Q x*Q y →
              MvPolynomial.aeval
                (fun o : Option P => Option.elim o a (fun ij =>
                  x ij.val.1 * y ij.val.2 - x ij.val.2 * y ij.val.1)) f = 0))
    chart ∧ closure ∧
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      [Field E] [CharZero E],
      let K := J → k
      let e : J → K := fun i j => if j = i then 1 else 0
      let lin := fun x y : K =>
        x 0*y 5 - x 5*y 0 + x 1*y 4 - x 4*y 1 + x 2*y 3 - x 3*y 2
      let regular := ∀ x y : K, LinearIndependent k ![x,y] →
        ∃ u v : K, lin u y + lin x v ≠ 0
      let cells := {j : P // lin (e j.val.1) (e j.val.2) = 0}
      let V := P → E
      let addBox := fun i j : P =>
        (i.val.1.val + 1 = j.val.1.val ∧ i.val.2 = j.val.2) ∨
        (i.val.1 = j.val.1 ∧ i.val.2.val + 1 = j.val.2.val)
      let hyper : Module.End E V :=
        (Matrix.of fun j i : P => if addBox i j then (1 : E) else 0).toLin'
      regular ∧ Fintype.card cells = 18 ∧
      Module.finrank E ↥(LinearMap.range hyper) = 18 ∧
      ∀ (M : Submodule E V) (H : Type) [AddCommGroup H] [Module E H]
        (res : V →ₗ[E] H) (push : H →ₗ[E] V),
        IsCompl M (LinearMap.ker hyper) →
        (regular → Nonempty (H ≃ₗ[E] (cells → E))) →
        push.comp res = hyper →
        let r := res.comp M.subtype
        Function.Bijective r ∧
        ∀ (stalk : k → k → Type)
          [∀ b q, AddCommGroup (stalk b q)] [∀ b q, Module E (stalk b q)],
          ∀ b q : k, ∀ (A D T : Type)
            [AddCommGroup A] [Module E A]
            [AddCommGroup D] [Module E D]
            [AddCommGroup T] [Module E T],
            let L := TensorProduct E (↥M) A
            let N := TensorProduct E H A
            let m := TensorProduct.map r (LinearMap.id : A →ₗ[E] A)
            ∀ (left : D →ₗ[E] N) (radial : N →ₗ[E] T) (right : T →ₗ[E] D)
              (gysin : L →ₗ[E] T) (ev : T →ₗ[E] stalk b q)
              (bd : stalk b q →ₗ[E] L),
              Subsingleton D →
              (regular → LinearMap.range left = LinearMap.ker radial ∧
                LinearMap.range radial = LinearMap.ker right) →
              gysin = radial.comp m →
              (chart → closure → LinearMap.range gysin = LinearMap.ker ev ∧
                LinearMap.range ev = LinearMap.ker bd ∧
                LinearMap.range bd = LinearMap.ker gysin) →
              Function.Bijective radial ∧ Function.Bijective gysin ∧
              Subsingleton (stalk b q)) := by
  classical
  intro J P chart closure
  have hc : chart := by
    intro R C _ _ _ W Q B h wedge c d r i e U E g star lattice hi li
    obtain ⟨hrem, hinj⟩ := Cone.lattices R C i hi li
    exact ⟨hrem, hinj, Cone.identities R C i hi⟩
  have hd : closure := by
    intro R _ A Z X rel v φ
    have hker : RingHom.ker φ.toRingHom = Ideal.span rel := Cone.Minors.ideal_eq R
    exact ⟨hker, Cone.open_locus R hker⟩
  exact ⟨hc, hd, Cone.finish chart closure hc hd⟩
