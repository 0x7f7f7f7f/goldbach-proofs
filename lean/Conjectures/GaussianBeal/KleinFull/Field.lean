import Conjectures.GaussianBeal.KleinFull.Symbols
import Conjectures.Erdos.Oai14Beal.EdwardsIdentities
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
Changes for KleinFull: complex coefficients, evaluation on arbitrary vectors,
complex lifting, and integrality in the Gaussian integers.
-/
open OAI.NumberTheory.Beal.Tactic.PackedRing
open OAI.NumberTheory.Beal.Edwards
namespace GKlein.Ed
noncomputable section
abbrev G := GaussianInt

def hor10 {R : Type} [CommRing R] (m n : R)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : R) : R :=
  m^10 * c0 + n * (m^9 * c1 + n * (m^8 * c2 + n * (m^7 * c3 + n * (m^6 * c4 + n * (m^5 * c5 + n *
    (m^4 * c6 + n * (m^3 * c7 + n * (m^2 * c8 + n * (m^1 * c9 + n * c10)))))))))

def eval {R : Type} [CommRing R]
    (v : Form R) (m : R) (n : R) : R × R :=
  let a := hor10 m n v.a0 ((10 : ℕ) • v.a1) ((45 : ℕ) • v.a2) ((120 : ℕ) • v.a3) ((210 : ℕ) • v.a4) ((252 : ℕ) • v.a5) ((30 : ℕ) •
    v.a6) ((120 : ℕ) • v.a7) ((45 : ℕ) • v.a8) ((10 : ℕ) • v.a9) v.a10
  let b := hor10 m n v.a1 ((10 : ℕ) • v.a2) ((45 : ℕ) • v.a3) ((120 : ℕ) • v.a4) ((210 : ℕ) • v.a5) ((36 : ℕ) • v.a6) ((210 : ℕ) •
    v.a7) ((120 : ℕ) • v.a8) ((45 : ℕ) • v.a9) ((10 : ℕ) • v.a10) v.a11
  let c := hor10 m n v.a2 ((10 : ℕ) • v.a3) ((45 : ℕ) • v.a4) ((120 : ℕ) • v.a5) ((30 : ℕ) • v.a6) ((252 : ℕ) • v.a7) ((210 : ℕ) •
    v.a8) ((120 : ℕ) • v.a9) ((45 : ℕ) • v.a10) ((10 : ℕ) • v.a11) v.a12
  (m^2 * a + n * ((2 : ℕ) • (m * b)) + n * (n * c), a * c - b^2)

section Klein

variable (P Q : Point)

lemma syzygy : Z P ^ 5 + Y P ^ 3 + X P ^ 2 = 0 := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq0_0 ([P.u, P.v] : List ℂ)

lemma Z_dil (a : ℂ) : Z (dil a P) = a^12 * Z P := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq1_0 ([a, P.u, P.v] : List ℂ)

lemma Y_dil (a : ℂ) : Y (dil a P) = a^20 * Y P := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq2_0 ([a, P.u, P.v] : List ℂ)

lemma X_dil (a : ℂ) : X (dil a P) = a^30 * X P := by
  dsimp only [X, dil]
  ring

lemma hessian :
    Y P * (det P Q)^2 = Z P * polarCoeff2 P Q - polarCoeff1 P Q ^ 2 := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq3_0 ([Q.v, Q.u, P.u, P.v] : List ℂ)

lemma jacobian :
    2 * (det P Q ^ 3 * X P) =
    Z P * (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q)
    - 2 * polarCoeff1 P Q * (Y P * det P Q ^ 2) := by (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq4_0 ([Q.v, Q.u, P.u, P.v] : List ℂ)

lemma transvectant :
    Z P * polarCoeff4 P Q - 4 * polarCoeff1 P Q * polarCoeff3 P Q + 3 * polarCoeff2 P Q ^ 2 = 0 := by
  (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq5_0 ([Q.u, Q.v, P.u, P.v] : List ℂ)

def partner (P : Point) (a b : ℂ) : Point := add (dil a (WZ P)) (dil b (WY P))

lemma det_partner (a b : ℂ) :
    det P (partner P a b) = a * Z P + b * Y P := by
  unfold partner
  (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq6_0 ([a, b, P.u, P.v] : List ℂ)

lemma Z_partner (a b : ℂ) :
    dil (Z P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WZ P)) (dil (-b * X P) P) := by
  unfold partner; apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq7_0 ([a, b, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq7_1 ([a, b, P.u, P.v] : List ℂ)

lemma Y_partner (a b : ℂ) :
    dil (Y P) (partner P a b) =
      add (dil (a * Z P + b * Y P) (WY P)) (dil (a * X P) P) := by
  unfold partner; apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq8_0 ([a, b, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq8_1 ([a, b, P.v, P.u] : List ℂ)

lemma Z_vector :
    dil (Z P) Q = add (dil (det P Q) (WZ P)) (dil (polarCoeff1 P Q) P) := by
  apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq9_0 ([Q.u, Q.v, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq9_1 ([Q.v, Q.u, P.u, P.v] : List ℂ)

lemma Y_vector :
    dil (2 * Y P * det P Q ^ 2) Q =
      add (dil 2 (dil (det P Q ^ 2 * det P Q) (WY P)))
        (dil (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) P) := by
  apply Point.ext <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq10_0 ([Q.v, Q.u, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq10_1 ([Q.v, Q.u, P.u, P.v] : List ℂ)

set_option maxHeartbeats 2400000 in
lemma swap_polar : polar Q P = (polar P Q).swap := by (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq11_0 ([P.u, Q.u, Q.v, P.v] : List ℂ))

set_option maxHeartbeats 2400000 in
lemma scale_polar (a : ℂ) : polar P (dil a Q) = (polar P Q).scale a := by (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZ, chartY, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq12_0 ([a, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq12_1 ([a, Q.u, Q.v, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq12_2 ([a, Q.u, Q.v, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq12_3 ([a, Q.u, Q.v, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq12_4 ([a, Q.u, Q.v, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq12_5 ([a, Q.u, Q.v, P.u, P.v] : List ℂ); exact EdwardsIdentities.eq12_6 ([a, Q.u, P.u, P.v, Q.v] : List ℂ); exact EdwardsIdentities.eq12_7 ([a, P.u, P.v, Q.u, Q.v] : List ℂ); exact EdwardsIdentities.eq12_8 ([a, P.u, P.v, Q.u, Q.v] : List ℂ); exact EdwardsIdentities.eq12_9 ([a, P.u, P.v, Q.u, Q.v] : List ℂ); exact EdwardsIdentities.eq12_10 ([a, P.u, P.v, Q.u, Q.v] : List ℂ); exact EdwardsIdentities.eq12_11 ([a, P.u, P.v, Q.u, Q.v] : List ℂ); exact EdwardsIdentities.eq12_12 ([a, Q.u, Q.v] : List ℂ))

/- Compare the polynomial certificates over an abstract commutative ring.
   Specialization then sees only a single degree-twelve coefficient vector. -/
namespace PolyK

variable {A : Type} [CommRing A]

private def k0 (u v : A) : A :=
  -1728 * (u^11 * v + 11*u^6*v^6 - u*v^11)

private def k1 (u v a b : A) : A :=
  -144 * (11 * a * u^10 * v + 66 * a * u^5 * v^6 - a * v^11 + b * u^11 + 66 * b * u^6 * v^5 - 11 *
    b * u * v^10)

private def k2 (u v a b : A) : A :=
  -144 * (10 * a^2 * u^9 * v + 30 * a^2 * u^4 * v^6 + 2 * a * b * u^10 + 72 * a * b * u^5 * v^5 -
    2 * a * b * v^10 + 30 * b^2 * u^6 * v^4 - 10 * b^2 * u * v^9)

private def k3 (u v a b : A) : A :=
  -144 * (9 * a^3 * u^8 * v + 12 * a^3 * u^3 * v^6 + 3 * a^2 * b * u^9 + 54 * a^2 * b * u^4 * v^5
    + 54 * a * b^2 * u^5 * v^4 - 3 * a * b^2 * v^9 + 12 * b^3 * u^6 * v^3 - 9 * b^3 * u * v^8)

private def k4 (u v a b : A) : A :=
  -144 * (8 * a^4 * u^7 * v + 4 * a^4 * u^2 * v^6 + 4 * a^3 * b * u^8 + 32 * a^3 * b * u^3 * v^5 +
    60 * a^2 * b^2 * u^4 * v^4 + 32 * a * b^3 * u^5 * v^3 - 4 * a * b^3 * v^8 + 4 * b^4 * u^6 *
    v^2 - 8 * b^4 * u * v^7)

private def k5 (u v a b : A) : A :=
  -144 * (7 * a^5 * u^6 * v + a^5 * u * v^6 + 5 * a^4 * b * u^7 + 15 * a^4 * b * u^2 * v^5 + 50 *
    a^3 * b^2 * u^3 * v^4 + 50 * a^2 * b^3 * u^4 * v^3 + 15 * a * b^4 * u^5 * v^2 - 5 * a * b^4 *
    v^7 + b^5 * u^6 * v - 7 * b^5 * u * v^6)

private def k6 (u v a b : A) : A :=
  -144 * (42 * a^6 * u^5 * v + a^6 * v^6 + 42 * a^5 * b * u^6 + 36 * a^5 * b * u * v^5 + 225 * a^4
    * b^2 * u^2 * v^4 + 400 * a^3 * b^3 * u^3 * v^3 + 225 * a^2 * b^4 * u^4 * v^2 + 36 * a * b^5 *
    u^5 * v - 42 * a * b^5 * v^6 + b^6 * u^6 - 42 * b^6 * u * v^5)

private def ky (u v : A) : A :=
  -20736 * (u^20 - 228*u^15*v^5 + 494*u^10*v^10 + 228*u^5*v^15 + v^20)

private def vector (u v a b : A) : Form A :=
  ⟨k0 u v,k1 u v a b,k2 u v a b,k3 u v a b,k4 u v a b,k5 u v a b,k6 u v a b,
   k5 a b u v,k4 a b u v,k3 a b u v,k2 a b u v,k1 a b u v,k0 a b⟩

private lemma vector_complex (P Q : Point) :
    polar P Q = vector P.u P.v Q.u Q.v := by
  refine Form.ext fun i => ?_
  cases i <;> rfl

private lemma step1 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i1 = ((vector u v a b).shear t).get .i1 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_0 ([a,t,b,u,v] : List A)

private lemma step2 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i2 = ((vector u v a b).shear t).get .i2 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_1 ([a,t,b,u,v] : List A)

private lemma step3 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i3 = ((vector u v a b).shear t).get .i3 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_2 ([a,t,b,u,v] : List A)

private lemma step4 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i4 = ((vector u v a b).shear t).get .i4 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_3 ([a,t,b,u,v] : List A)

private lemma step5 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i5 = ((vector u v a b).shear t).get .i5 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_4 ([a,t,b,u,v] : List A)

private lemma step6 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i6 = ((vector u v a b).shear t).get .i6 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_5 ([a,t,b,u,v] : List A)

private lemma step7 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i7 = ((vector u v a b).shear t).get .i7 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_6 ([a,t,b,u,v] : List A)

private lemma step8 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i8 = ((vector u v a b).shear t).get .i8 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_7 ([a,t,b,u,v] : List A)

private lemma step9 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i9 = ((vector u v a b).shear t).get .i9 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_8 ([a,t,b,u,v] : List A)

private lemma step10 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i10 = ((vector u v a b).shear t).get .i10 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_9 ([a,t,b,u,v] : List A)

private lemma step11 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i11 = ((vector u v a b).shear t).get .i11 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_10 ([u,a,t,b,v] : List A)

private lemma step12 (u v a b t : A) :
    (vector u v (a+t*u) (b+t*v)).get .i12 = ((vector u v a b).shear t).get .i12 := by
  simp only [Form.get,Form.shear,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq13_11 ([a,u,b,v,t] : List A)

private lemma shifted (u v a b t : A) :
    vector u v (a+t*u) (b+t*v) = (vector u v a b).shear t := by
  refine Form.ext fun i => ?_
  cases i
  · rfl
  · exact step1 u v a b t
  · exact step2 u v a b t
  · exact step3 u v a b t
  · exact step4 u v a b t
  · exact step5 u v a b t
  · exact step6 u v a b t
  · exact step7 u v a b t
  · exact step8 u v a b t
  · exact step9 u v a b t
  · exact step10 u v a b t
  · exact step11 u v a b t
  · exact step12 u v a b t

private lemma eval_fst (u v a b m n : A) :
    (eval (vector u v a b) m n).1 = k0 (m*u+n*a) (m*v+n*b) := by
  simp only [eval,hor10,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq16_0 ([u,v,a,b,m,n] : List A)

private lemma eval_snd (u v a b m n : A) :
    (eval (vector u v a b) m n).2 = ky (m*u+n*a) (m*v+n*b) * (u*b-v*a)^2 := by
  simp only [eval,hor10,vector,nsmul_eq_mul,Nat.cast_ofNat]
  exact EdwardsIdentities.eq16_1 ([m,n,u,v,a,b] : List A)

end PolyK

lemma shear_polar (a : ℂ) :
    polar P (add Q (dil a P)) = (polar P Q).shear a := by
  rw [PolyK.vector_complex,PolyK.vector_complex]
  exact PolyK.shifted P.u P.v Q.u Q.v a

lemma eval_polar (m n : ℂ) :
    eval (polar P Q) m n =
      (Z (add (dil m P) (dil n Q)), Y (add (dil m P) (dil n Q)) * det P Q ^ 2) := by
  rw [PolyK.vector_complex]
  exact Prod.ext (PolyK.eval_fst P.u P.v Q.u Q.v m n) (PolyK.eval_snd P.u P.v Q.u Q.v m n)

private def chartZRing {A : Type} [CommRing A] (x y z : A) : Form A :=
  ⟨z,
   0,
   y * z,
   (2 : A) * (x * z),
   -((3 : A) * (y^2 * z)),
   -((4 : A) * (x * y * z)),
   (35 : A) * (y^3 * z) + (80 : A) * z^6,
   (6 : A) * (x * y^2 * z),
   -((7 : A) * (y^4 * z)) + (128 : A) * (y * z^6),
   -((8 : A) * (x * y^3 * z)) + (640 : A) * (x * z^6),
   (9 : A) * (y^5 * z) - (2016 : A) * (y^2 * z^6),
   (10 : A) * (x * y^4 * z) - (5120 : A) * (x * y * z^6),
   -((11 : A) * (y^6 * z)) + (11264 : A) * (y^3 * z^6) + (102400 : A) * z^11⟩

private theorem chartZ_ring {A : Type} [CommRing A] (x y z : A) :
    chartZ x y z = chartZRing x y z := by
  simp only [chartZ, chartZRing, nsmul_eq_mul, Nat.cast_ofNat]

private def chartYRing {A : Type} [CommRing A] (x y z : A) : Form A :=
  ⟨z,
   -x,
   -(z^4),
   x * z^3,
   (4 : A) * (y^3 * z^2) + z^7,
   -((12 : A) * (x * y^3 * z)) - x * z^6,
   -((144 : A) * y^6) - (196 : A) * (y^3 * z^5) - (7 : A) * z^10,
   (52 : A) * (x * y^3 * z^4) + x * z^9,
   -((48 : A) * (y^6 * z^3)) + (88 : A) * (y^3 * z^8) + z^13,
   (432 : A) * (x * y^6 * z^2) - (136 : A) * (x * y^3 * z^7) - x * z^12,
   (3456 : A) * (y^9 * z) + (1232 : A) * (y^6 * z^6) - (200 : A) * (y^3 * z^11) - z^16,
   -((20736 : A) * (x * y^9)) - (3312 : A) * (x * y^6 * z^5) + (280 : A) * (x * y^3 * z^10) + x * z^15,
   -((98496 : A) * (y^9 * z^4)) - (6992 : A) * (y^6 * z^9) + (380 : A) * (y^3 * z^14) + z^19⟩

private theorem chartY_ring {A : Type} [CommRing A] (x y z : A) :
    chartY x y z = chartYRing x y z := by
  simp only [chartY, chartYRing, nsmul_eq_mul, Nat.cast_ofNat]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
lemma polar_WZ : polar P (WZ P) = chartZ (X P) (Y P) (Z P) := by rw [chartZ_ring]; (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartZRing, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq14_0 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_1 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_2 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_3 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_4 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_5 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_6 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_7 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_8 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_9 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_10 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq14_11 ([P.u, P.v] : List ℂ))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2400000 in
lemma polar_WY : polar P (WY P) = chartY (X P) (Y P) (Z P) := by rw [chartY_ring]; (refine Form.ext fun i => ?_; cases i <;> dsimp only [Form.get, Form.shear, Form.scale, Form.swap, chartYRing, polar] <;> (try simp only [nsmul_eq_mul, Nat.cast_ofNat]) <;> (try dsimp only [polarCoeff1, polarCoeff2, polarCoeff3, polarCoeff4, polarCoeff5, polarCoeff6, add, dil, det, X, Y, Z, WZ, WY]); exact EdwardsIdentities.eq15_0 ([P.v, P.u] : List ℂ); exact EdwardsIdentities.eq15_1 ([P.v, P.u] : List ℂ); exact EdwardsIdentities.eq15_2 ([P.v, P.u] : List ℂ); exact EdwardsIdentities.eq15_3 ([P.v, P.u] : List ℂ); exact EdwardsIdentities.eq15_4 ([P.v, P.u] : List ℂ); exact EdwardsIdentities.eq15_5 ([P.v, P.u] : List ℂ); exact EdwardsIdentities.eq15_6 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq15_7 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq15_8 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq15_9 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq15_10 ([P.u, P.v] : List ℂ); exact EdwardsIdentities.eq15_11 ([P.v, P.u] : List ℂ))

private lemma scale_one (v : Form ℂ) : v.scale 1 = v := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, one_pow, one_mul]

private theorem neg_chartZ {R : Type} [CommRing R] (x y z : R) :
    (chartZ x y z).scale (-1) = chartZ (-1 * x) y z := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, neg_one_pow_eq_pow_mod_two]
  cases i <;> simp only [Form.get, Slot.deg, chartZ, Nat.reduceMod, pow_zero,
    pow_one, one_mul, neg_mul, smul_neg, neg_neg, neg_add, neg_zero, sub_eq_add_neg, neg_eq_zero]

lemma scale_chartZ (x y z : ℂ) {a : ℂ} (ha : a^2 = 1) :
    (chartZ x y z).scale a = chartZ (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · exact neg_chartZ x y z


private theorem neg_chartY {R : Type} [CommRing R] (x y z : R) :
    (chartY x y z).scale (-1) = chartY (-1 * x) y z := by
  refine Form.ext fun i => ?_
  rw [Form.get_scale, neg_one_pow_eq_pow_mod_two]
  cases i <;> simp only [Form.get, Slot.deg, chartY, Nat.reduceMod, pow_zero,
    pow_one, one_mul, neg_mul, smul_neg, neg_neg, neg_add, neg_zero, sub_eq_add_neg, neg_eq_zero]

lemma scale_chartY (x y z : ℂ) {a : ℂ} (ha : a^2 = 1) :
    (chartY x y z).scale a = chartY (a * x) y z := by
  rcases sq_eq_one_iff.mp ha with rfl | rfl
  · rw [scale_one, one_mul]
  · exact neg_chartY x y z


lemma recoverZ (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (Z P) =
      (chartZ (det P Q * X P) (Y P) (Z P)).shear (polarCoeff1 P Q) := by
  rw [← scale_polar, Z_vector, shear_polar, scale_polar, polar_WZ, scale_chartZ _ _ _ h]

lemma recoverY (h : det P Q ^ 2 = 1) :
    (polar P Q).scale (2 * Y P) =
      ((chartY (det P Q * X P) (Y P) (Z P)).scale 2).shear
        (Z P * polarCoeff3 P Q - polarCoeff1 P Q * polarCoeff2 P Q) := by
  have e := Y_vector P Q
  rw [h, mul_one, one_mul] at e
  rw [← scale_polar, e, shear_polar, scale_polar, scale_polar, polar_WY, scale_chartY _ _ _ h]

end Klein

/-- The two Klein forms have no common zero in the chart with first coordinate one. -/
private lemma z_y_separate (v : ℂ) (hz : Z ⟨1,v⟩ = 0) (hy : Y ⟨1,v⟩ = 0) : False := by
  simp only [Z,Y,one_pow,one_mul,mul_one] at hz hy
  let A := 1 + 11 * v^5 - v^10
  have ez : -1728 * (v * A) = (0 : ℂ) := by
    convert hz using 1
    unfold A
    ring
  have ey : -20736 * (A^2 - 250 * v^5 * A + 3125 * v^10) = (0 : ℂ) := by
    convert hy using 1
    unfold A
    ring
  rcases mul_eq_zero.mp ((mul_eq_zero.mp ez).resolve_left (by norm_num)) with e | e
  · norm_num [e] at hy
  · rw [e] at ey
    have hv : v ≠ 0 := fun h => by norm_num [A,h] at e
    exact (show -20736 * ((0:ℂ)^2 - 250 * v^5 * 0 + 3125 * v^10) ≠ 0 by
      simp [hv]) ey

/-- Solve the homogeneous ratio by a univariate polynomial of degree sixty. -/
private lemma lift_ratio (z y : ℂ) (hz : z ≠ 0) (hy : y ≠ 0) :
    ∃ P : Point, Z P ≠ 0 ∧ Y P ≠ 0 ∧ z^5 * Y P ^ 3 = y^3 * Z P ^ 5 := by
  let t := Polynomial.X (R := ℂ)
  let A := -1728 * (t + 11*t^6 - t^11)
  let B := -20736 * (1 - 228*t^5 + 494*t^10 + 228*t^15 + t^20)
  let F := Polynomial.C (z^5) * B^3 - Polynomial.C (y^3) * A^5
  have deg : F.degree = 60 := by
    unfold F B A t
    compute_degree!
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_root F (by rw [deg]; norm_num)
  let P : Point := ⟨1,v⟩
  have eq : z^5 * Y P ^ 3 = y^3 * Z P ^ 5 := by
    apply sub_eq_zero.mp
    change Polynomial.eval v F = 0 at hv
    simpa only [F,B,A,t,Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_neg,
      Polynomial.eval_X,Polynomial.eval_one,P,Y,Z,one_pow,one_mul,mul_one] using hv
  have ep : Z P ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 5 ≠ 0),mul_zero] at eq
    exact z_y_separate v h ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
      ((mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ hz)))
  refine ⟨P,ep,?_,eq⟩
  intro h
  rw [h,zero_pow (by decide : 3 ≠ 0),mul_zero] at eq
  exact mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ ep) eq.symm

private lemma common_scale (a b : ℂ) (hb : b ≠ 0) (e : a^5 = b^3) :
    ∃ r : ℂ, r^12 = a ∧ r^20 = b := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (a^2 / b) (by decide : 0 < 4)
  refine ⟨r,?_,?_⟩
  · rw [show 12 = 4*3 by decide,pow_mul,hr,div_pow,← pow_mul]
    apply (div_eq_iff (pow_ne_zero _ hb)).mpr
    rw [← e]
    ring
  · rw [show 20 = 4*5 by decide,pow_mul,hr,div_pow,← pow_mul]
    apply (div_eq_iff (pow_ne_zero _ hb)).mpr
    rw [show 2*5 = 5*2 by decide,pow_mul,e]
    ring

theorem lift_complex (x y z : ℂ) (hz : z ≠ 0) (hy : y ≠ 0)
    (he : z^5 + y^3 + x^2 = 0) :
    ∃ P : Point, Z P = z ∧ Y P = y ∧ X P = x := by
  obtain ⟨P,hZ,hY,e⟩ := lift_ratio z y hz hy
  have eq : (z / Z P)^5 = (y / Y P)^3 := by
    rw [div_pow, div_pow]
    exact (div_eq_div_iff (pow_ne_zero _ hZ) (pow_ne_zero _ hY)).mpr e
  obtain ⟨r,hr,hs⟩ := common_scale _ _ (div_ne_zero hy hY) eq
  let S := dil r P
  have h₁ : Z S = z := by unfold S; rw [Z_dil, hr, div_mul_cancel₀ _ hZ]
  have h₂ : Y S = y := by unfold S; rw [Y_dil, hs, div_mul_cancel₀ _ hY]
  have h₃ := syzygy S
  rw [h₁,h₂] at h₃
  rcases eq_or_eq_neg_of_sq_eq_sq (X S) x (add_left_cancel (h₃.trans he.symm)) with hx | hx
  · exact ⟨S,h₁,h₂,hx⟩
  · refine ⟨dil Complex.I S,?_,?_,?_⟩
    · rw [Z_dil,h₁,show 12 = 4*3 by decide,pow_mul,Complex.I_pow_four,one_pow,one_mul]
    · rw [Y_dil,h₂,show 20 = 4*5 by decide,pow_mul,Complex.I_pow_four,one_pow,one_mul]
    · rw [X_dil,hx,show 30 = 4*7+2 by decide,pow_add,pow_mul,Complex.I_pow_four,
        one_pow,one_mul,Complex.I_sq,neg_one_mul,neg_neg]

lemma dil_one (P : Point) : dil 1 P = P := by
  apply Point.ext <;> exact one_mul _

lemma preserves : Preserves GaussianInt.toComplex := by
  constructor
  · exact map_zero _
  · exact map_add _
  · exact map_neg _
  · exact map_sub _
  · exact map_mul _
  · exact map_pow _
  · exact map_nsmul _

set_option maxHeartbeats 2400000 in
lemma map_eval (v : Form G) (m n : G) :
    (((eval v m n).1 : ℂ), ((eval v m n).2 : ℂ)) =
    eval (v.map GaussianInt.toComplex) (m : ℂ) (n : ℂ) := by
  simp only [Form.map, eval, hor10, map_add, map_mul, map_sub, map_pow, map_nsmul]

lemma form_inj {v w : Form G}
    (h : v.map GaussianInt.toComplex = w.map GaussianInt.toComplex) : v = w := by
  refine Form.ext fun i => ?_
  have e := congrArg (·.get i) h
  simp only [Form.get_map] at e
  exact GaussianInt.toComplex_injective e

lemma integral_of_scales {v : Form ℂ} {s t : G} {v₁ v₂ : Form G}
    (cp : IsCoprime s t)
    (hs : v₁.map GaussianInt.toComplex = v.scale s)
    (ht : v₂.map GaussianInt.toComplex = v.scale t) :
    ∃ w : Form G, w.map GaussianInt.toComplex = v := by
  have claim (i : Slot) : ∃ z : G, (z : ℂ) = v.get i := by
    have e₁ := congrArg (·.get i) hs
    have e₂ := congrArg (·.get i) ht
    simp only [Form.get_map, Form.get_scale] at e₁ e₂
    obtain ⟨a, b, e⟩ := (cp.pow : IsCoprime (s^i.deg) (t^i.deg))
    refine ⟨a * v₁.get i + b * v₂.get i, ?_⟩
    have ee := congrArg GaussianInt.toComplex e
    simp only [map_add, map_mul, map_pow, map_one] at ee
    rw [map_add, map_mul, map_mul, e₁, e₂, ← mul_assoc, ← mul_assoc, ← add_mul, ee, one_mul]
  refine ⟨Form.ofFn (fun i => (claim i).choose), Form.ext fun i => ?_⟩
  rw [Form.get_map, Form.get_ofFn]
  exact (claim i).choose_spec

def Integral (P Q : Point) : Prop := ∃ f : Form G, f.map GaussianInt.toComplex = polar P Q

namespace Integral

variable {P Q : Point}

lemma swap (h : Integral P Q) : Integral Q P := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.swap, by rw [Form.map_swap, hf, swap_polar P Q]⟩

lemma scale (h : Integral P Q) (a : G) : Integral P (dil a Q) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.scale a, by rw [preserves.scale, hf, scale_polar]⟩

lemma shear (h : Integral P Q) (a : G) : Integral P (add Q (dil a P)) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.shear a, by rw [preserves.shear, hf, shear_polar]⟩

lemma change_of_coprime (h : Integral P Q) (s t p q : G) (e : IsCoprime s t) :
    Integral (add (dil s P) (dil t Q)) (add (dil p P) (dil q Q)) := by
  let R := add (dil s P) (dil t Q)
  let S := add (dil p P) (dil q Q)
  have hQ : Integral Q R := (h.swap.scale s).shear t
  have hP : Integral P R := by
    have hR : R = add (dil t Q) (dil s P) := by
      apply Point.ext <;> exact add_comm _ _
    rw [hR]
    exact (h.scale t).shear s
  have h₁ : Integral R (dil s S) := by
    have es : dil s S = add (dil (↑(s*q-p*t : G) : ℂ) Q) (dil p R) := by
      apply Point.ext <;> simp only [dil,add,S,R,map_sub,map_mul] <;> ring
    rw [es]
    exact (hQ.swap.scale _).shear _
  have h₂ : Integral R (dil t S) := by
    have et : dil t S = add (dil (↑(t*p-q*s : G) : ℂ) P) (dil q R) := by
      apply Point.ext <;> simp only [dil,add,S,R,map_sub,map_mul] <;> ring
    rw [et]
    exact (hP.swap.scale _).shear _
  obtain ⟨v₁,h₁⟩ := h₁
  obtain ⟨v₂,h₂⟩ := h₂
  rw [scale_polar] at h₁ h₂
  exact integral_of_scales e h₁ h₂

lemma change (h : Integral P Q) (s t p q : G) (e : s*q - t*p = 1) :
    Integral (add (dil s P) (dil t Q)) (add (dil p P) (dil q Q)) :=
  h.change_of_coprime s t p q ⟨q,-p,by rw [mul_comm q,neg_mul,mul_comm p,← sub_eq_add_neg,e]⟩

end Integral

theorem integral_lift_plus (x y z : G) (hz : z ≠ 0) (hy : y ≠ 0)
    (cop : IsCoprime y z) (he : z^5 + y^3 + x^2 = 0) :
    ∃ P Q : Point, det P Q = 1 ∧ Z P = (z:ℂ) ∧ Y P = (y:ℂ) ∧ X P = (x:ℂ) ∧
    ∃ (f : Form G) (h k : G), f.map GaussianInt.toComplex = polar P Q ∧
      f.scale z = (chartZ x y z).shear h ∧ f.scale y = (chartY x y z).shear k := by
  have eq := congrArg GaussianInt.toComplex he
  simp only [map_add, map_pow, map_zero] at eq
  obtain ⟨P,hZ,hY,hX⟩ := lift_complex x y z (mt GaussianInt.toComplex_eq_zero.mp hz)
    (mt GaussianInt.toComplex_eq_zero.mp hy) eq
  obtain ⟨a,b,bez⟩ := cop.symm
  have bez' : (a:ℂ)*Z P + (b:ℂ)*Y P = 1 := by
    rw [hZ,hY]
    simpa only [map_add,map_mul,map_one] using congrArg GaussianInt.toComplex bez
  let Q := partner P a b
  have h₁ : ((chartZ x y z).shear (-b*x)).map GaussianInt.toComplex =
      (polar P Q).scale z := by
    unfold Q
    rw [preserves.shear, preserves.map_chartZ, map_mul, map_neg, ← hX, ← hY, ← hZ,
      ← scale_polar, Z_partner, bez', dil_one, shear_polar, polar_WZ]
  have h₂ : ((chartY x y z).shear (a*x)).map GaussianInt.toComplex =
      (polar P Q).scale y := by
    unfold Q
    rw [preserves.shear, preserves.map_chartY, map_mul, ← hX, ← hY, ← hZ,
      ← scale_polar, Y_partner, bez', dil_one, shear_polar, polar_WY]
  obtain ⟨f,hf⟩ := integral_of_scales cop.symm h₁ h₂
  refine ⟨P,Q,(det_partner P a b).trans bez',hZ,hY,hX,f,-b*x,a*x,hf,?_,?_⟩
  · apply form_inj
    rw [preserves.scale,hf,h₁]
  · apply form_inj
    rw [preserves.scale,hf,h₂]

theorem integral_lift (x y z : G) (hz : z ≠ 0) (hy : y ≠ 0)
    (cop : IsCoprime y z) (he : z^5 + y^3 + x^2 = 0) :
    ∃ P Q : Point, det P Q = 1 ∧ Z P = (z:ℂ) ∧ Y P = (y:ℂ) ∧ X P = (x:ℂ) ∧
    ∃ f : Form G, f.map GaussianInt.toComplex = polar P Q := by
  obtain ⟨P,Q,hd,hz',hy',hx',f,_,_,hf,_⟩ := integral_lift_plus x y z hz hy cop he
  exact ⟨P,Q,hd,hz',hy',hx',f,hf⟩

lemma integral_of_twice_and_square {r : ℂ} {s t : G}
    (h₂ : 2*r = (s:ℂ)) (hsq : r^2 = (t:ℂ)) : ∃ x : G, r = (x:ℂ) := by
  have e : s^2 = 2^2 * t := by
    apply GaussianInt.toComplex_injective
    rw [map_pow,map_mul,map_pow,map_ofNat,← h₂,← hsq,mul_pow]
  have hd : (2 : G) ∣ s :=
    (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨t,e⟩
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) ?_⟩
  rw [h₂,hu,map_mul,map_ofNat]

theorem integral_values (P Q : Point) (h : det P Q = 1) (f : Form G)
    (hf : f.map GaussianInt.toComplex = polar P Q) :
    ∃ x y z : G, Z P = (z:ℂ) ∧ Y P = (y:ℂ) ∧ X P = (x:ℂ) := by
  have hZ : Z P = (f.a0:ℂ) := congrArg Form.a0 hf.symm
  have hb : polarCoeff1 P Q = (f.a1:ℂ) := congrArg Form.a1 hf.symm
  have hc : polarCoeff2 P Q = (f.a2:ℂ) := congrArg Form.a2 hf.symm
  have hd : polarCoeff3 P Q = (f.a3:ℂ) := congrArg Form.a3 hf.symm
  let y := f.a0*f.a2 - f.a1^2
  have hY : Y P = (y:ℂ) := by
    have he := hessian P Q
    rw [h, one_pow, mul_one, hZ, hb, hc] at he
    unfold y
    rw [he,map_sub,map_mul,map_pow]
  have hj := jacobian P Q
  rw [h,one_pow,one_pow,one_mul,mul_one,hZ,hb,hc,hd,hY] at hj
  obtain ⟨x,hX⟩ : ∃ x : G, X P = (x:ℂ) := by
    refine integral_of_twice_and_square
      (s := f.a0*(f.a0*f.a3 - f.a1*f.a2) - 2*f.a1*y)
      (t := -(f.a0^5 + y^3)) ?_ ?_
    · simpa only [map_sub,map_mul,map_ofNat] using hj
    · rw [map_neg,map_add,map_pow,map_pow,← hZ,← hY]
      exact eq_neg_of_add_eq_zero_right (syzygy P)
  exact ⟨x,y,f.a0,hZ,hY,hX⟩

end
end GKlein.Ed
