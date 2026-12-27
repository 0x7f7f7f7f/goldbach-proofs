import Mathlib
import Conjectures.Erdos.P89.GuthKatz

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- WallRay -/
section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
abbrev U := Polynomial ℝ

set_option maxHeartbeats 2000000 in
theorem prop_of_wron {a b : U} (ha : a ≠ 0) (h : wronskian a b = 0) :
    ∃ r : ℝ, b = C r * a := by
  have hne : {x : ℝ | a.eval x ≠ 0}.Nonempty := by
    by_contra! hn
    apply ha
    apply Polynomial.funext
    intro x
    simpa using Set.notMem_empty x ∘ (congrArg (fun s : Set ℝ => x ∈ s) hn |>.mp)
  obtain ⟨l,u,hu,hI⟩ := (isOpen_ne_fun a.continuous continuous_const).exists_Ioo_subset hne
  let f := fun x : ℝ => b.eval x / a.eval x
  have hf (x : ℝ) (hx : x ∈ Set.Ioo l u) : HasDerivAt f 0 x := by
    have e := congrArg (Polynomial.eval x) h
    simp only [wronskian, eval_sub, eval_mul, eval_zero] at e
    have hd := (b.hasDerivAt x).div (a.hasDerivAt x) (hI hx)
    rw [show (derivative b).eval x * a.eval x - b.eval x * (derivative a).eval x = 0 by
      linarith, zero_div] at hd
    exact hd
  obtain ⟨t,ht⟩ := Set.nonempty_Ioo.mpr hu
  refine ⟨f t, Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioo_infinite hu).mono ?_)⟩
  intro x hx
  have eq := isOpen_Ioo.is_const_of_deriv_eq_zero (𝕜 := ℝ) isPreconnected_Ioo
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hf y hy).deriv) hx ht
  simp only [Set.mem_ofPred_eq, eval_mul,eval_C]
  exact (div_eq_iff (hI hx)).mp eq

set_option maxHeartbeats 2000000 in
def G (a b : U) : U :=
  a * derivative (wronskian a b) - 2 * derivative a * wronskian a b

set_option maxHeartbeats 2000000 in
def H (a b : U) : U := 2 * a * wronskian a b + X * G a b

set_option maxHeartbeats 2000000 in
def obs (a b : U) : U := wronskian (G a b) (H a b)

set_option maxHeartbeats 2000000 in
theorem frac_of_obs {a b : U} (ha : a ≠ 0) (h : obs a b = 0) :
    ∃ p q r s : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧
        (C p + C q * X) * b = (C r + C s * X) * a := by
  have hsq := pow_ne_zero 2 ha
  have eg : wronskian (a^2) (wronskian a b) = a * G a b := by
    simp only [G, wronskian, sq, derivative_mul]
    ring
  by_cases hg : G a b = 0
  · obtain ⟨s,hs⟩ := prop_of_wron hsq (eg.trans (by rw [hg,mul_zero]))
    have e : wronskian a (b - C s * X * a) = 0 := by
      rw [show wronskian a (b - C s * X * a) = wronskian a b - C s * a^2 by
        simp only [wronskian, map_sub, derivative_mul, derivative_X, derivative_C]
        ring, hs, sub_self]
    obtain ⟨r,hr⟩ := prop_of_wron ha e
    refine ⟨1,0,r,s,Or.inl one_ne_zero,?_⟩
    rw [map_one,map_zero]
    linear_combination hr
  obtain ⟨t,ht⟩ := prop_of_wron hg h
  have eq : wronskian (a^2) (wronskian a ((X - C t)*b)) = 0 := by
    rw [show wronskian (a^2) (wronskian a ((X-C t)*b)) =
        a * (H a b - C t * G a b) by
      simp only [H, G, wronskian, sq, derivative_mul, map_add, map_sub,
        derivative_C, derivative_X, map_zero, derivative_one]
      ring, ht, sub_self, mul_zero]
  obtain ⟨s,hs⟩ := prop_of_wron hsq eq
  have e : wronskian a ((X - C t)*b - C s * X * a) = 0 := by
    rw [show wronskian a ((X - C t)*b - C s * X * a) =
        wronskian a ((X - C t)*b) - C s * a^2 by
      simp only [wronskian, map_sub, derivative_mul, derivative_X, derivative_C]
      ring, hs, sub_self]
  obtain ⟨r,hr⟩ := prop_of_wron ha e
  refine ⟨-t,1,r,s,Or.inr one_ne_zero,?_⟩
  rw [map_neg,map_one]
  linear_combination hr

set_option maxHeartbeats 2000000 in
theorem single_of_obs {a b : U} (hb : b ≠ 0) (h : obs a b = 0)
    {t u : ℝ} (ht : a.eval t ≠ 0) (hu : a.eval u ≠ 0)
    (hbt : b.eval t = 0) (hbu : b.eval u = 0) : t = u := by
  obtain ⟨p,q,r,s,hpq,e⟩ := frac_of_obs (a := a) (by rintro rfl; simp at ht) h
  have root (x : ℝ) (hx : a.eval x ≠ 0) (hy : b.eval x = 0) : r + s*x = 0 := by
    have he := congrArg (eval x) e
    simpa [hy,hx] using he.symm
  by_contra htu
  have hs : s = 0 := (mul_eq_zero.mp (show s*(t-u) = 0 by
    linarith only [root t ht hbt,root u hu hbu])).resolve_right (sub_ne_zero.mpr htu)
  have hr := root t ht hbt
  simp only [hs,zero_mul,add_zero] at hr
  rw [hr,hs,map_zero,zero_mul,add_zero,zero_mul] at e
  have hz := (mul_eq_zero.mp e).resolve_right hb
  have hp := congrArg (eval 0) hz
  have hq := congrArg (eval 1) hz
  simp at hp
  simp [hp] at hq
  exact hpq.elim (· hp) (· hq)

end Erdos89.Wall

end

noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
theorem obs_change (a b : U) (r s : ℝ) :
    obs a (C r*b + C s*a) = C r^2 * obs a b := by
  have hw : wronskian a (C r*b + C s*a) = C r * wronskian a b := by
    simp only [wronskian, map_add, derivative_mul, derivative_C]
    ring
  have hg : G a (C r*b + C s*a) = C r * G a b := by
    rw [G,hw,G,derivative_mul,derivative_C]
    ring
  have hh : H a (C r*b + C s*a) = C r * H a b := by
    rw [H,hw,hg,H]
    ring
  unfold obs
  rw [hg,hh]
  simp only [wronskian,derivative_mul,derivative_C]
  ring

set_option maxHeartbeats 2000000 in
def jet (A A₁ A₂ B₁ B₂ B₃ : ℝ) :=
  2*A^2*B₁*B₃ - 6*A*B₁^2*A₂ - 3*(A^2*B₂ - 2*A*B₁*A₁)*B₂

set_option maxHeartbeats 1000000 in
set_option maxHeartbeats 2000000 in
theorem obs_eval {a b : U} {t : ℝ} (hb : b.eval t = 0) :
    (obs a b).eval t = -(a.eval t)^2 *
      jet (a.eval t) ((derivative a).eval t) ((derivative (derivative a)).eval t)
        ((derivative b).eval t) ((derivative (derivative b)).eval t)
        ((derivative (derivative (derivative b))).eval t) := by
  simp only [obs,G,H,wronskian,jet,derivative_mul,map_add,map_sub,derivative_X,
    derivative_ofNat,eval_sub,eval_add,eval_mul,eval_zero,eval_one,eval_ofNat,hb]
  ring

set_option maxHeartbeats 2000000 in
theorem w_degree (a b : U) :
    (wronskian a b).natDegree ≤ a.natDegree + b.natDegree := by
  have ha := natDegree_derivative_le a
  have hb := natDegree_derivative_le b
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)

set_option maxHeartbeats 2000000 in
theorem obs_degree {a b : U} {D : ℕ} (ha : a.natDegree ≤ D) (hb : b.natDegree ≤ D) :
    (obs a b).natDegree ≤ 8*D + 1 := by
  have hw := w_degree a b
  have hd := natDegree_derivative_le (wronskian a b)
  have he := natDegree_derivative_le a
  have hg : (G a b).natDegree ≤ 4*D := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
        (by simp; omega))
  apply (w_degree ..).trans
  suffices (H a b).natDegree ≤ 4*D+1 by omega
  apply natDegree_add_le_of_degree_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le le_rfl).trans
      (by simp; omega))
  · exact natDegree_mul_le.trans (by simp; omega)

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
abbrev V := Fin 3 → ℝ
set_option maxHeartbeats 2000000 in
abbrev Poly := MvPolynomial (Fin 3) ℝ

set_option maxHeartbeats 2000000 in
def D (v : V) (f : Poly) : Poly := ∑ i, C (v i) * (pderiv i) f

set_option maxHeartbeats 2000000 in
@[simp] theorem D_add (v : V) (f g : Poly) : D v (f + g) = D v f + D v g := by
  simp [D,mul_add,sum_add_distrib]

set_option maxHeartbeats 2000000 in
@[simp] theorem D_C (v : V) (r : ℝ) : D v (C r) = 0 := by simp [D]

set_option maxHeartbeats 2000000 in
theorem D_mul (v : V) (f g : Poly) : D v (f * g) = D v f * g + f * D v g := by
  simp only [D,pderiv_mul,mul_add,sum_add_distrib,sum_mul,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> ring

set_option maxHeartbeats 2000000 in
@[simp] theorem D_X (v : V) (i) : D v (X i) = C (v i) := by
  simp [D,pderiv_X, Pi.single_apply]

set_option maxHeartbeats 2000000 in
theorem D_comm (v w : V) (f : Poly) : D v (D w f) = D w (D v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [D]
  | add f g hf hg => simp only [D_add,hf,hg]
  | mul_X f i hf =>
    simp only [D_mul,D_add,D_X,D_C,hf]
    ring

set_option maxHeartbeats 2000000 in
theorem add_D (v w : V) (f : Poly) : D (v+w) f = D v f + D w f := by
  simp [D,add_mul,sum_add_distrib]

set_option maxHeartbeats 2000000 in
theorem scale_D (r : ℝ) (v : V) (f : Poly) : D (r • v) f = C r * D v f := by
  simp [D, mul_sum, mul_assoc]

set_option maxHeartbeats 2000000 in
theorem D_cmul (v : V) (r : ℝ) (f : Poly) : D v (C r*f) = C r * D v f := by
  simp [D_mul]

set_option maxHeartbeats 2000000 in
theorem partial_degree (f : Poly) (i : Fin 3) :
    ((pderiv i) f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => unfold totalDegree
  apply Finset.sup_le
  intro s hs
  have he : s + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff, coeff_pderiv] at hs
    exact mem_support_iff.mpr (left_ne_zero_of_mul hs)
  have h := le_totalDegree he
  simp only [Finsupp.sum_fintype _ (fun (_ : Fin 3) (a : ℕ) => a) (by simp),Finsupp.add_apply,sum_add_distrib,
    Finsupp.single_apply] at h ⊢
  simp at h
  change _ ≤ f.totalDegree - 1
  omega

set_option maxHeartbeats 2000000 in
theorem D_degree (f : Poly) (v : V) : (D v f).totalDegree ≤ f.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_C,zero_add]
  exact (partial_degree ..).trans (Nat.sub_le ..)

set_option maxHeartbeats 2000000 in
theorem some_partial {f : Poly} (h : f.totalDegree ≠ 0) :
    ∃ i : Fin 3, pderiv i f ≠ 0 := by
  by_contra! hn
  apply h
  apply totalDegree_eq_zero_iff_eq_C.mpr
  ext s
  rw [coeff_C]
  split_ifs with e
  · rw [e]
  obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp (Ne.symm e)
  have he : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr
    (Nat.one_le_iff_ne_zero.mpr hi)
  have eq := coeff_pderiv (i := i) f (s - Finsupp.single i 1)
  rw [tsub_add_cancel_of_le he,hn,AddMonoidAlgebra.coeff_zero] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_right (by positivity)

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

structure Ray where
  b : V
  v : V
  zero : b 0 = 0
  one : v 0 = 1

namespace Ray

variable (l : Ray)

set_option maxHeartbeats 2000000 in
def atT (t : ℝ) : V := fun i => l.b i + t*l.v i

set_option maxHeartbeats 2000000 in
@[simp] theorem height (t : ℝ) : l.atT t 0 = t := by
  simp [atT,l.zero,l.one]

set_option maxHeartbeats 2000000 in
def On (x : V) := l.atT (x 0) = x

set_option maxHeartbeats 2000000 in
theorem atT_add (t s : ℝ) : l.atT (t+s) = l.atT t + s • l.v := by
  ext i
  simp only [atT,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 2000000 in
theorem eq_of_v {l m : Ray} {x : V} (hl : l.On x) (hm : m.On x) (h : l.v = m.v) :
    l = m := by
  have e : l.b = m.b := by
    funext i
    have a := congrFun (hl.trans hm.symm) i
    dsimp only [atT] at a
    rw [h] at a
    exact add_right_cancel a
  cases l; cases m; congr

set_option maxHeartbeats 2000000 in
def line : Poly →+* U :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i))

set_option maxHeartbeats 2000000 in
@[simp] theorem line_C (a : ℝ) : l.line (C a) = Polynomial.C a := by
  simp [line]

set_option maxHeartbeats 2000000 in
@[simp] theorem line_X (i) : l.line (X i) =
    Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i) := by simp [line]

set_option maxHeartbeats 2000000 in
theorem ev (f : Poly) (t : ℝ) :
    (l.line f).eval t = eval (l.atT t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf => simp [hf,atT]; exact Or.inl (mul_comm ..)

set_option maxHeartbeats 2000000 in
theorem deriv (f : Poly) : Polynomial.derivative (l.line f) = l.line (D l.v f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf,hg]
  | mul_X f i hf =>
    rw [map_mul,Polynomial.derivative_mul,D_mul,map_add,map_mul,map_mul,D_X,hf]
    simp [Polynomial.derivative_mul]

set_option maxHeartbeats 2000000 in
theorem deg (f : Poly) : (l.line f).natDegree ≤ f.totalDegree := by
  have hd (i : Fin 3) :
      (Polynomial.C (l.b i) + Polynomial.X * Polynomial.C (l.v i)).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  conv_lhs => rw [f.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  unfold line
  rw [eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  apply (Polynomial.natDegree_prod_le ..).trans
  apply le_trans _ (le_totalDegree hs)
  apply sum_le_sum
  intro i _
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (s i) (hd i))

set_option maxHeartbeats 2000000 in
def normal (f : Poly) (w : V) : U := l.line (D w f)

set_option maxHeartbeats 2000000 in
theorem normal_combo (f : Poly) (x y z : V) (r s t : ℝ) :
    l.normal f (r • x + s • y + t • z) =
      Polynomial.C r * l.normal f x + Polynomial.C s * l.normal f y +
      Polynomial.C t * l.normal f z := by
  simp only [normal,add_D,scale_D,map_add,map_mul,line_C]

set_option maxHeartbeats 2000000 in
theorem normal_degree (f : Poly) (w : V) :
    (l.normal f w).natDegree ≤ f.totalDegree :=
  (l.deg _).trans (D_degree ..)

end Ray

end Erdos89.Wall

end
end


/- JetTransfer -/
section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
def quad {R : Type} [CommRing R] (a b q r s : R) : R :=
  a^2*q - 2*a*b*r + b^2*s

set_option maxHeartbeats 2000000 in
def cube {R : Type} [CommRing R] (a b i j k l : R) : R :=
  a^3*i - 3*a^2*b*j + 3*a*b^2*k - b^3*l

set_option maxHeartbeats 2000000 in
def test {R : Type} [CommRing R] (c q t u r : R) : R :=
  4*c^2*t - 6*c*q*u + 3*q^2*r

set_option maxHeartbeats 2000000 in
def flec (a b q r s i j k l : U) : U :=
  test (wronskian a b) (quad a b q r s) (cube a b i j k l)
    (quad a b (derivative q) (derivative r) (derivative s))
    (a * derivative (derivative b) - b * derivative (derivative a))

variable {a b q r s i j k l : U} {t : ℝ}

set_option maxHeartbeats 2000000 in
theorem test_deriv {c p v y z : U} (hp : p.eval t = 0) (hv : v.eval t = 0) :
    (derivative (test c p v y z)).eval t =
    4 * (c.eval t)^2 * (derivative v).eval t -
    6 * c.eval t * (derivative p).eval t * y.eval t := by
  simp only [test,sq,map_sub,map_add,derivative_mul,derivative_ofNat,
    eval_mul,eval_sub,eval_add,eval_zero,eval_ofNat,hp,hv]
  ring

set_option maxHeartbeats 2000000 in
theorem flec_deriv (hb : b.eval t = 0) (hq : q.eval t = 0) (hi : i.eval t = 0) :
    (derivative (flec a b q r s i j k l)).eval t =
    2*(a.eval t)^3*(derivative b).eval t *
      jet (a.eval t) (r.eval t) (j.eval t) ((derivative b).eval t)
        ((derivative q).eval t) ((derivative i).eval t) := by
  unfold flec
  rw [test_deriv (by simp [quad,hb,hq]) (by simp [cube,hb,hi])]
  simp only [wronskian,quad,cube,jet,show ∀ p : U, p^3 = p*p*p from fun p => by ring,
    sq,map_sub,map_add,derivative_mul,derivative_ofNat,eval_mul,eval_add,
    eval_sub,eval_zero,eval_ofNat,hb,hq,hi]
  ring

set_option maxHeartbeats 2000000 in
private theorem ddeg {f : U} {n : ℕ} (h : f.natDegree ≤ n) :
    (derivative f).natDegree ≤ n := (natDegree_derivative_le f).trans ((Nat.sub_le ..).trans h)
set_option maxHeartbeats 2000000 in
private theorem mdeg {f g : U} {m n : ℕ} (h : f.natDegree ≤ m) (i : g.natDegree ≤ n) :
    (f*g).natDegree ≤ m+n := natDegree_mul_le.trans (Nat.add_le_add h i)
set_option maxHeartbeats 2000000 in
private theorem pdeg {f : U} {m : ℕ} (n : ℕ) (h : f.natDegree ≤ m) :
    (f^n).natDegree ≤ n*m := natDegree_pow_le.trans (Nat.mul_le_mul_left n h)
set_option maxHeartbeats 2000000 in
private theorem ndeg (n : ℕ) : (n : U).natDegree ≤ 0 := by simp

set_option maxHeartbeats 2000000 in
theorem flec_degree {d : ℕ} (ha : a.natDegree ≤ d) (hb : b.natDegree ≤ d)
    (hq : q.natDegree ≤ d) (hr : r.natDegree ≤ d) (hs : s.natDegree ≤ d)
    (hi : i.natDegree ≤ d) (hj : j.natDegree ≤ d) (hk : k.natDegree ≤ d)
    (hl : l.natDegree ≤ d) : (flec a b q r s i j k l).natDegree ≤ 8*d := by
  have m {u v w : U} (hu : u.natDegree ≤ d) (hv : v.natDegree ≤ d)
      (hw : w.natDegree ≤ d) : (quad a b u v w).natDegree ≤ 3*d := by
    apply natDegree_add_le_of_degree_le
    · apply (natDegree_sub_le _ _).trans
      exact max_le ((mdeg (pdeg 2 ha) hu).trans (by omega))
        ((mdeg (mdeg (mdeg (show (2:U).natDegree ≤ 0 by simp) ha) hb) hv).trans (by omega))
    · exact (mdeg (pdeg 2 hb) hw).trans (by omega)
  have m3 : (3:U).natDegree ≤ 0 := by simp
  have h : (cube a b i j k l).natDegree ≤ 4*d := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_add_le_of_degree_le
      · apply (natDegree_sub_le _ _).trans
        exact max_le ((mdeg (pdeg 3 ha) hi).trans (by omega))
          ((mdeg (mdeg (mdeg m3 (pdeg 2 ha)) hb) hj).trans (by omega))
      · exact (mdeg (mdeg (mdeg m3 ha) (pdeg 2 hb)) hk).trans (by omega)
    · exact (mdeg (pdeg 3 hb) hl).trans (by omega)
  have hv : (wronskian a b).natDegree ≤ 2*d := (w_degree ..).trans (by omega)
  have ht : (a*derivative (derivative b) - b*derivative (derivative a)).natDegree ≤ 2*d :=
    (natDegree_sub_le ..).trans (max_le ((mdeg ha (ddeg (ddeg hb))).trans (by omega))
      ((mdeg hb (ddeg (ddeg ha))).trans (by omega)))
  have hm := m hq hr hs
  apply natDegree_add_le_of_degree_le
  · apply (natDegree_sub_le _ _).trans
    exact max_le ((mdeg (mdeg (show (4:U).natDegree ≤ 0 by simp) (pdeg 2 hv)) h).trans (by omega))
      ((mdeg (mdeg (mdeg (show (6:U).natDegree ≤ 0 by simp) hv) hm)
        (m (ddeg hq) (ddeg hr) (ddeg hs))).trans (by omega))
  · exact (mdeg (mdeg m3 (pdeg 2 hm)) ht).trans (by omega)

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
def N (f : Poly) (x v : V) := eval x (D v f)
set_option maxHeartbeats 2000000 in
def II (f : Poly) (x v w : V) := eval x (D v (D w f))
set_option maxHeartbeats 2000000 in
def III (f : Poly) (x v w z : V) := eval x (D v (D w (D z f)))

variable (f : Poly) (x v w z : V) (a b : ℝ)

set_option maxHeartbeats 2000000 in
theorem flip₂ : II f x v w = II f x w v := by unfold II; rw [D_comm]
set_option maxHeartbeats 2000000 in
theorem flip₃ : III f x v w z = III f x w v z := by unfold III; rw [D_comm v w]
set_option maxHeartbeats 2000000 in
theorem switch₃ : III f x v w z = III f x v z w := by unfold III; rw [D_comm w z]

set_option maxHeartbeats 2000000 in
theorem N_combo : N f x (a • v + b • w) = a*N f x v + b*N f x w := by
  simp only [N,add_D,scale_D,map_add,map_mul,eval_C]

set_option maxHeartbeats 2000000 in
theorem II_combo : II f x z (a • v + b • w) = a*II f x z v + b*II f x z w := by
  simp only [II,add_D,scale_D,D_add,D_cmul,map_add,map_mul,eval_C]

set_option maxHeartbeats 2000000 in
theorem II_square : II f x (a • v + b • w) (a • v + b • w) =
    a^2*II f x v v + 2*a*b*II f x v w + b^2*II f x w w := by
  rw [II_combo,flip₂,flip₂ f x _ w,II_combo,II_combo,flip₂ f x w v]
  ring

set_option maxHeartbeats 2000000 in
theorem III_combo (u : V) : III f x z u (a • v + b • w) =
    a*III f x z u v + b*III f x z u w := by
  simp only [III,add_D,scale_D,D_add,D_cmul,map_add,map_mul,eval_C]

set_option maxHeartbeats 2000000 in
theorem III_square : III f x z (a • v + b • w) (a • v + b • w) =
    a^2*III f x z v v + 2*a*b*III f x z v w + b^2*III f x z w w := by
  rw [III_combo,switch₃,switch₃ f x z _ w,III_combo,III_combo,switch₃ f x z w v]
  ring

set_option maxHeartbeats 2000000 in
theorem III_cube : III f x (a • v + b • w) (a • v + b • w) (a • v + b • w) =
    a^3*III f x v v v + 3*a^2*b*III f x v v w +
    3*a*b^2*III f x v w w + b^3*III f x w w w := by
  rw [III_square,flip₃,flip₃ f x _ v w,flip₃ f x _ w w,switch₃,switch₃ f x v _ w,
    switch₃ f x w _ w,III_combo,III_combo,III_combo,switch₃ f x v w v,
    switch₃ f x w w v,flip₃ f x w v w]
  ring

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
theorem N_three (f : Poly) (x v w z : V) (a b c : ℝ) :
    N f x (a • v + b • w + c • z) = a*N f x v + b*N f x w + c*N f x z := by
  simp only [N,add_D,scale_D,map_add,map_mul,eval_C]

set_option maxHeartbeats 2000000 in
theorem frame (v w e : V) (hv : v 0 = 1) (hw : w 0 = 1) (hn : v ≠ w)
    (hc : ∀ a b c : ℝ, a • v + b • w + c • e = 0 → c = 0) (z : V) :
    ∃ a b c : ℝ, a • v + b • w + c • e = z := by
  have hi : LinearIndependent ℝ ![v,w,e] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,← add_assoc] at hg
    change g 0 • v + g 1 • w + g 2 • e = 0 at hg
    have he := hc _ _ _ hg
    rw [he,zero_smul,add_zero] at hg
    have hh := congrFun hg 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,hw,mul_one,Pi.zero_apply] at hh
    have hg1 : g 1 = -g 0 := by linarith
    rw [hg1,neg_smul,← sub_eq_add_neg,← smul_sub] at hg
    have hg0 := (smul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hn)
    fin_cases i <;> simp [he,hg1,hg0]
  have htop := hi.span_eq_top_of_card_eq_finrank (by simp [V])
  simp only [Matrix.range_cons,Matrix.range_empty,Set.union_empty,Set.singleton_union] at htop
  apply Submodule.mem_span_triple.mp
  rw [htop]
  exact Submodule.mem_top

structure Cross (l m : Ray) (f : Poly) (x : V) : Prop where
  left : l.On x
  right : m.On x
  ne : l ≠ m
  vanish : l.line f = 0
  other : m.line f = 0

namespace Cross

variable {l m : Ray} {f : Poly} {x : V} (c : Cross l m f x)
include c

set_option maxHeartbeats 2000000 in
theorem swap : Cross m l f x := ⟨c.right,c.left,c.ne.symm,c.other,c.vanish⟩

set_option maxHeartbeats 2000000 in
theorem zero : N f x l.v = 0 ∧ II f x l.v l.v = 0 ∧ III f x l.v l.v l.v = 0 := by
  unfold N II III
  rw [← c.left]
  simp only [← Ray.ev,← Ray.deriv,c.vanish,map_zero,Polynomial.eval_zero,and_self]

set_option maxHeartbeats 2000000 in
theorem basis {e : V} (he : N f x e ≠ 0) (z : V) :
    ∃ a b d : ℝ, a • l.v + b • m.v + d • e = z := by
  apply frame _ _ _ l.one m.one (fun h => c.ne (Ray.eq_of_v c.left c.right h)) _ z
  intro a b d h
  have hN := N_three f x l.v m.v e a b d
  rw [h,c.zero.1,c.swap.zero.1] at hN
  rw [show N f x 0 = 0 by simp [N,D]] at hN
  simpa [he] using hN.symm

set_option maxHeartbeats 2000000 in
theorem tangent {e : V} (he : N f x e ≠ 0) {z : V} (hz : N f x z = 0) :
    ∃ a b : ℝ, a • l.v + b • m.v = z := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he z
  rw [N_three,c.zero.1,c.swap.zero.1] at hz
  have hd : d = 0 := by simpa [he] using hz
  exact ⟨a,b,by simp [hd]⟩

set_option maxHeartbeats 2000000 in
theorem contact {e : V} (he : N f x e ≠ 0) {z : V} (hz : N f x z = 0) :
    test (II f x l.v z) (II f x z z) (III f x z z z)
      (III f x l.v z z) (III f x l.v l.v z) = 0 := by
  obtain ⟨a,b,rfl⟩ := c.tangent he hz
  rw [II_combo,II_square,III_cube,III_square,III_combo,c.zero.2.1,
    c.zero.2.2,c.swap.zero.2.1,c.swap.zero.2.2]
  unfold test
  ring

end Cross

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

namespace Ray

variable (l : Ray) (f : Poly) (e w : V)

set_option maxHeartbeats 2000000 in
def second (w u : V) : U := l.line (D w (D u f))
set_option maxHeartbeats 2000000 in
def third (w u v : V) : U := l.line (D w (D u (D v f)))

set_option maxHeartbeats 2000000 in
def contact : U := flec (l.normal f e) (l.normal f w) (l.second f w w)
  (l.second f w e) (l.second f e e) (l.third f w w w) (l.third f w w e)
  (l.third f w e e) (l.third f e e e)

set_option maxHeartbeats 2000000 in
theorem second_degree (u : V) : (l.second f w u).natDegree ≤ f.totalDegree :=
  (l.normal_degree ..).trans (D_degree ..)

set_option maxHeartbeats 2000000 in
theorem third_degree (u v : V) : (l.third f w u v).natDegree ≤ f.totalDegree :=
  (l.second_degree ..).trans (D_degree ..)

set_option maxHeartbeats 2000000 in
theorem contact_degree : (l.contact f e w).natDegree ≤ 8*f.totalDegree :=
  flec_degree (l.normal_degree ..) (l.normal_degree ..) (l.second_degree ..)
    (l.second_degree ..) (l.second_degree ..) (l.third_degree ..) (l.third_degree ..)
    (l.third_degree ..) (l.third_degree ..)

variable {l f e w}

set_option maxHeartbeats 2000000 in
theorem contact_eval {x : V} (h : l.On x) (f : Poly) (e w : V) :
    (l.contact f e w).eval (x 0) =
      let z := N f x e • w + (-N f x w) • e
      test (II f x l.v z) (II f x z z) (III f x z z z)
        (III f x l.v z z) (III f x l.v l.v z) := by
  unfold On at h
  dsimp only
  rw [II_combo,II_square,III_cube,III_square,III_combo]
  simp only [contact,flec,quad,cube,test,normal,second,third,Polynomial.wronskian,Ray.deriv,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Ray.ev,h,N,II,III]
  ring

end Ray

namespace Cross

variable {l m : Ray} {f : Poly} {x e : V} (c : Cross l m f x)

include c

set_option maxHeartbeats 2000000 in
theorem van_contact (he : N f x e ≠ 0) (w : V) :
    (l.contact f e w).eval (x 0) = 0 := by
  rw [Ray.contact_eval c.left]
  apply c.contact he
  rw [N_combo]
  ring

set_option maxHeartbeats 2000000 in
theorem nonflat (he : N f x e ≠ 0) (hz : II f x l.v m.v = 0) (w : V) :
    (Polynomial.wronskian (l.normal f e) (l.normal f w)).eval (x 0) = 0 := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he w
  rw [Ray.normal_combo (f := f)]
  have ei : l.normal f l.v = 0 := by
    rw [Ray.normal,← Ray.deriv,c.vanish,map_zero]
  have ej : (l.normal f m.v).eval (x 0) = 0 := by
    rw [Ray.normal, Ray.ev,c.left]; exact c.swap.zero.1
  have ek : (Polynomial.derivative (l.normal f m.v)).eval (x 0) = 0 := by
    rw [Ray.normal, Ray.deriv, Ray.ev,c.left]; exact hz
  simp only [Polynomial.wronskian,ei,Polynomial.derivative_mul,Polynomial.derivative_C,
    map_add,map_zero,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
    Polynomial.eval_sub,ej,ek]
  ring

end Cross

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

namespace Cross

variable {l m : Ray} {f : Poly} {x e : V} (c : Cross l m f x)
include c

set_option maxHeartbeats 2000000 in
theorem transfer (he : N f x e ≠ 0) (hg : II f x l.v m.v ≠ 0)
    (hf : m.contact f e l.v = 0) :
    (obs (l.normal f e) (l.normal f m.v)).eval (x 0) = 0 := by
  have hz := c.zero
  have hb : (m.normal f l.v).eval (x 0) = 0 := by
    rw [Ray.normal,Ray.ev,c.right]; exact hz.1
  have hq : (m.second f l.v l.v).eval (x 0) = 0 := by
    rw [Ray.second,Ray.ev,c.right]; exact hz.2.1
  have hi : (m.third f l.v l.v l.v).eval (x 0) = 0 := by
    rw [Ray.third,Ray.ev,c.right]; exact hz.2.2
  unfold Ray.contact at hf
  have hd := congrArg (fun p : U => (Polynomial.derivative p).eval (x 0)) hf
  rw [flec_deriv hb hq hi,map_zero,Polynomial.eval_zero] at hd
  have hm := c.right
  have hl := c.left
  unfold Ray.On at hm hl
  simp only [Ray.normal,Ray.second,Ray.third,Ray.deriv,Ray.ev,hm] at hd
  rw [D_comm m.v l.v,D_comm m.v l.v (D l.v f),D_comm m.v l.v (D l.v (D l.v f)),
    D_comm m.v l.v f,D_comm m.v l.v (D l.v f),D_comm m.v l.v f] at hd
  have hc : 2 * (eval x (D e f))^3 * eval x (D l.v (D m.v f)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ he)) hg
  have hx := (mul_eq_zero.mp hd).resolve_left hc
  rw [obs_eval (by rw [Ray.normal,Ray.ev,hl]; exact c.swap.zero.1)]
  simp only [Ray.normal,Ray.deriv,Ray.ev,hl,hx,mul_zero]

set_option maxHeartbeats 2000000 in
theorem transfer_all (he : N f x e ≠ 0) (hg : II f x l.v m.v ≠ 0)
    (hf : m.contact f e l.v = 0) (z : V) :
    (obs (l.normal f e) (l.normal f z)).eval (x 0) = 0 := by
  obtain ⟨a,b,d,rfl⟩ := c.basis he z
  have ei : l.normal f l.v = 0 := by
    rw [Ray.normal,← Ray.deriv,c.vanish,map_zero]
  rw [Ray.normal_combo,ei,mul_zero,zero_add,obs_change,Polynomial.eval_mul,
    c.transfer he hg hf,mul_zero]

end Cross

end Erdos89.Wall

end
end


/- WallBudget -/
section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
def common (p : V → U) (t : ℝ) : Prop := (∀ w, (p w).eval t = 0) → ∀ w, p w = 0

set_option maxHeartbeats 2000000 in
theorem common_outside (p : V → U) (n : ℕ) (h : ∀ w, (p w).natDegree ≤ n) :
    ∃ S : Finset ℝ, S.card ≤ n ∧ ∀ t ∉ S, common p t := by
  by_cases h0 : ∀ w, p w = 0
  · exact ⟨∅, by simp,fun _ _ _ => h0⟩
  push Not at h0
  obtain ⟨w,hw⟩ := h0
  exact ⟨(p w).roots.toFinset, (Multiset.toFinset_card_le ..).trans
    ((card_roots' ..).trans (h w)),fun _ ht hz => (ht (Multiset.mem_toFinset.mpr
    ((mem_roots hw).mpr (hz w)))).elim⟩

structure Sheet where
  f : Poly
  e : V

namespace Sheet

variable (s : Sheet) (l : Ray)

set_option maxHeartbeats 2000000 in
def flat (w : V) := wronskian (l.normal s.f s.e) (l.normal s.f w)
set_option maxHeartbeats 2000000 in
def check (w : V) := obs (l.normal s.f s.e) (l.normal s.f w)

structure Clear (t : ℝ) : Prop where
  t₁ : common (s.flat l) t
  t₂ : common (s.check l) t
  t₃ : common (l.contact s.f s.e) t

set_option maxHeartbeats 2000000 in
theorem filter_out : ∃ S : Finset ℝ, S.card ≤ 18*s.f.totalDegree+1 ∧ ∀ t ∉ S, s.Clear l t := by
  obtain ⟨A,hA,a⟩ := common_outside (s.flat l) (2*s.f.totalDegree)
    (fun w => (w_degree ..).trans (by
      have := l.normal_degree s.f w; have := l.normal_degree s.f s.e; omega))
  obtain ⟨B,hB,b⟩ := common_outside (s.check l) (8*s.f.totalDegree+1)
    (fun _ => obs_degree (l.normal_degree ..) (l.normal_degree ..))
  obtain ⟨C,hC,c⟩ := common_outside (l.contact s.f s.e) (8*s.f.totalDegree) (l.contact_degree s.f s.e)
  refine ⟨A ∪ B ∪ C,(card_union_le ..).trans ?_,fun t ht => ?_⟩
  · have := card_union_le A B
    omega
  · simp only [notMem_union] at ht
    exact ⟨a t ht.1.1,b t ht.1.2,c t ht.2⟩

structure Good (x : V) : Prop where
  onRay : l.On x
  contained : l.line s.f = 0
  nz : N s.f x s.e ≠ 0
  clean : s.Clear l (x 0)

end Sheet

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

structure Gate (P : Poly) where
  atPt : V → Sheet
  atLine : Ray → Sheet
  out : Ray → Finset ℝ
  loss (l : Ray) : (out l).card ≤ 19*P.totalDegree + 1
  good {l : Ray} {x : V} : eval x P = 0 → l.On x → x 0 ∉ out l →
    atPt x = atLine l ∧ (atLine l).Good l x

set_option maxHeartbeats 2000000 in
theorem basic_gate (P : Poly) (hp : P ≠ 0) (hd : P.totalDegree = 0) :
    Nonempty (Gate P) := by
  let s : Sheet := ⟨0,0⟩
  refine ⟨fun _ => s,fun _ => s,fun _ => ∅,by simp,?_⟩
  intro l x he
  exfalso
  apply hp
  rw [totalDegree_eq_zero_iff_eq_C.mp hd] at he ⊢
  rw [eval_C] at he
  rw [he,map_zero]

set_option maxHeartbeats 2000000 in
theorem next_gate (P : Poly) (e : V) (g : Gate (D e P))
    (h : (D e P).totalDegree < P.totalDegree) : Nonempty (Gate P) := by
  let s : Sheet := ⟨P,e⟩
  choose E hE he using s.filter_out
  let out (l : Ray) : Finset ℝ :=
    if l.line P ≠ 0 then (l.line P).roots.toFinset
    else if l.line (D e P) ≠ 0 then (l.line (D e P)).roots.toFinset ∪ E l
    else g.out l
  refine ⟨fun x => if eval x (D e P) ≠ 0 then s else g.atPt x,
    fun l => if l.line (D e P) ≠ 0 then s else g.atLine l,out,?_,?_⟩
  · intro l
    dsimp only [out]
    split
    · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
        ((l.deg _).trans (by omega)))
    split
    · have ha := hE l
      change (E l).card ≤ 18*P.totalDegree+1 at ha
      have hb := ((Polynomial.card_roots' _).trans (l.deg (D e P)))
      have hc := (Multiset.toFinset_card_le _).trans hb
      exact (card_union_le ..).trans (by omega)
    · exact (g.loss l).trans (by omega)
  · intro l x hx hl ho
    change l.atT (x 0) = x at hl
    dsimp only [out] at ho
    by_cases hp : l.line P ≠ 0
    · rw [if_pos hp] at ho
      exact (ho (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr
        ((l.ev _ _).trans (by rw [hl,hx]))))).elim
    rw [if_neg hp] at ho
    by_cases hu : l.line (D e P) ≠ 0
    · rw [if_pos hu,notMem_union] at ho
      have hv : eval x (D e P) ≠ 0 := fun h0 => ho.1 (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hu).mpr ((l.ev _ _).trans (by rw [hl,h0]))))
      rw [if_pos hu,if_pos hv]
      exact ⟨rfl, hl,not_not.mp hp,hv,he _ _ ho.2⟩
    · rw [if_neg hu] at ho
      have hv : eval x (D e P) = 0 := by
        rw [← hl,← l.ev,not_not.mp hu,Polynomial.eval_zero]
      rw [if_neg hu, if_neg (not_ne_iff.mpr hv)]
      exact g.good hv hl ho

set_option maxHeartbeats 2000000 in
theorem gate_exists (P : Poly) (hp : P ≠ 0) : Nonempty (Gate P) := by
  by_cases h : P.totalDegree = 0
  · exact basic_gate P hp h
  obtain ⟨i,hi⟩ := some_partial h
  let e : V := Pi.single i 1
  have eD : D e P = pderiv i P := by simp [D,e,Pi.single_apply]
  have hd : (D e P).totalDegree < P.totalDegree := by
    rw [eD]
    exact (partial_degree ..).trans_lt (by omega)
  exact next_gate P e (Classical.choice (gate_exists (D e P) (eD.symm ▸ hi))) hd
termination_by P.totalDegree

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

set_option maxHeartbeats 2000000 in
def Span (l m k : Ray) : Prop := ∃ a b : ℝ, a • l.v + b • m.v = k.v

variable {P : Poly} (g : Gate P)

namespace Gate

set_option maxHeartbeats 2000000 in
def Rigid (l : Ray) : Prop := ∀ w, (g.atLine l).flat l w = 0

structure Hit (l : Ray) (x : V) : Prop where
  wall : eval x P = 0
  onRay : l.On x
  ok : x 0 ∉ g.out l

structure Join (l m : Ray) (x : V) : Prop where
  left : g.Hit l x
  right : g.Hit m x
  ne : l ≠ m

variable {g} {l m k : Ray} {x y : V}

set_option maxHeartbeats 2000000 in
theorem Hit.good (h : g.Hit l x) : (g.atLine l).Good l x :=
  (g.good h.wall h.onRay h.ok).2

set_option maxHeartbeats 2000000 in
theorem Hit.same (h : g.Hit l x) (i : g.Hit m x) : g.atLine l = g.atLine m :=
  (g.good h.wall h.onRay h.ok).1.symm.trans (g.good i.wall i.onRay i.ok).1

set_option maxHeartbeats 2000000 in
theorem Join.cross (p : g.Join l m x) : Cross l m (g.atLine l).f x := by
  refine ⟨p.left.onRay,p.right.onRay,p.ne,p.left.good.contained,?_⟩
  rw [p.left.same p.right]
  exact p.right.good.contained

set_option maxHeartbeats 2000000 in
theorem Hit.null (h : g.Hit l x) (i : g.Hit m x) :
    ((l.normal (g.atLine l).f m.v).eval (x 0)) = 0 := by
  rw [Ray.normal,Ray.ev,h.onRay,h.same i,← i.onRay,← m.ev,← m.deriv,i.good.contained,
    map_zero,Polynomial.eval_zero]

set_option maxHeartbeats 2000000 in
theorem Join.pencil (p : g.Join l m x) (hk : g.Hit k x) : Span l m k := by
  apply p.cross.tangent p.left.good.nz
  have := p.left.null hk
  rwa [Ray.normal,Ray.ev,p.left.onRay] at this

set_option maxHeartbeats 2000000 in
theorem Join.fixed (p : g.Join l m x) (r : g.Rigid l) (q : g.Join l k y) : Span l m k := by
  have h (z : V) (hz : g.Hit l z) :
      (l.normal (g.atLine l).f (g.atLine l).e).eval (z 0) ≠ 0 := by
    rw [Ray.normal,Ray.ev,hz.onRay]
    exact hz.good.nz
  have hne : l.normal (g.atLine l).f (g.atLine l).e ≠ 0 := by
    intro e
    exact h x p.left (by rw [e,Polynomial.eval_zero])
  obtain ⟨a,ha⟩ := prop_of_wron hne (r k.v)
  have ht := q.left.null q.right
  rw [ha,Polynomial.eval_mul,Polynomial.eval_C] at ht
  have hz := (mul_eq_zero.mp ht).resolve_right (h y q.left)
  apply p.cross.tangent p.left.good.nz
  have hu : (l.normal (g.atLine l).f k.v).eval (x 0) = 0 := by
    rw [ha,hz,map_zero,zero_mul,Polynomial.eval_zero]
  rwa [Ray.normal,Ray.ev,p.left.onRay] at hu

set_option maxHeartbeats 2000000 in
theorem Join.transverse (p : g.Join l m x) (r : ¬g.Rigid l) :
    II (g.atLine l).f x l.v m.v ≠ 0 := fun e =>
  r (p.left.good.clean.t₁ (p.cross.nonflat p.left.good.nz e))

set_option maxHeartbeats 2000000 in
theorem Join.one (p : g.Join l m x) (r : ¬g.Rigid l) (q : g.Join l k y)
    (h : Span l k m) : x = y := by
  have hs := p.left.same p.right
  have hc := p.right.good.clean
  rw [← hs] at hc
  have he := p.left.good.nz
  have hd := p.transverse r
  have hv := p.left.good.clean.t₂ (p.cross.transfer_all he hd
    (hc.t₃ (p.cross.swap.van_contact he) l.v)) m.v
  have hne : l.normal (g.atLine l).f m.v ≠ 0 := by
    intro hz
    apply hd
    have a := congrArg (fun t : U => (Polynomial.derivative t).eval (x 0)) hz
    rw [Ray.normal,Ray.deriv,Ray.ev,p.left.onRay,map_zero,Polynomial.eval_zero] at a
    exact a
  have hu (z : V) (hz : g.Hit l z) :
      (l.normal (g.atLine l).f (g.atLine l).e).eval (z 0) ≠ 0 := by
    rw [Ray.normal,Ray.ev,hz.onRay]
    exact hz.good.nz
  have ht : (l.normal (g.atLine l).f m.v).eval (y 0) = 0 := by
    obtain ⟨a,b,h⟩ := h
    have h₁ := q.left.null q.left
    have h₂ := q.left.null q.right
    rw [← h,Ray.normal,add_D,scale_D,scale_D,map_add,map_mul,map_mul,Ray.line_C,Ray.line_C,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul]
    unfold Ray.normal at h₁ h₂
    rw [h₁,h₂,mul_zero,mul_zero,zero_add]
  have heq := single_of_obs hne hv (hu x p.left) (hu y q.left) (p.left.null p.right) ht
  exact p.left.onRay.symm.trans ((congrArg l.atT heq).trans q.left.onRay)

end Gate

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

set_option maxHeartbeats 2000000 in
def AtMost (S : Finset α) (f : α → β) (B : ℕ) : Prop :=
  ∀ T ⊆ S, (∀ r ∈ T, ∀ s ∈ T, f r = f s) → T.card ≤ B

namespace AtMost

variable {f : α → β} {u : α → γ}

set_option maxHeartbeats 2000000 in
theorem mk [DecidableEq β] (h : ∀ r ∈ S, (S.filter fun s => f s = f r).card ≤ B) : AtMost S f B := by
  intro T hT e
  rcases T.eq_empty_or_nonempty with ht|⟨r,hr⟩
  · simp [ht]
  exact (card_le_card (fun s hs => mem_filter.mpr ⟨hT hs,e s hs r hr⟩)).trans (h r (hT hr))

set_option maxHeartbeats 2000000 in
theorem mono (h : AtMost S f B) (hT : T ⊆ S) : AtMost T f B :=
  fun t ht => h t (ht.trans hT)

set_option maxHeartbeats 2000000 in
theorem refine (h : AtMost S f B) (hu : ∀ r ∈ T, ∀ s ∈ T, u r = u s → f r = f s)
    (hT : T ⊆ S) : AtMost T u B :=
  fun t ht e => h t (ht.trans hT) fun r hr s hs => hu r (ht hr) s (ht hs) (e r hr s hs)

set_option maxHeartbeats 2000000 in
theorem charge (h : AtMost S f B) {A : Finset β} (ha : ∀ r ∈ S, f r ∈ A) : S.card ≤ B*A.card :=
  card_le_mul_card_image_of_maps_to ha _ fun _ _ => h _ (filter_subset ..) fun _ hr _ hs =>
    (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm

set_option maxHeartbeats 2000000 in
theorem price [DecidableEq β] (h : AtMost S f B) (hT : S ⊆ T) : S.card ≤ B*(T.image f).card :=
  h.charge fun _ hr => mem_image_of_mem _ (hT hr)

end AtMost

structure Flags (α γ : Type*) where
  a : α → Ray
  b : α → Ray
  x : α → V
  key : α → γ

namespace Flags

variable (F : Flags α γ)

set_option maxHeartbeats 2000000 in
def first (r : α) := (F.x r,F.a r)
set_option maxHeartbeats 2000000 in
def second (r : α) := (F.x r,F.b r)
set_option maxHeartbeats 2000000 in
def rent (r : α) := (F.key r,F.a r)
set_option maxHeartbeats 2000000 in
def flag (r : α) := (F.x r,F.key r,F.a r)

set_option maxHeartbeats 2000000 in
def family (L : Finset Ray) (x : V) := L.filter (fun l => l.On x)

structure Valid (S : Finset α) (L : Finset Ray) (B : ℕ) : Prop where
  left : ∀ r ∈ S, F.a r ∈ L
  right : ∀ r ∈ S, F.b r ∈ L
  hit : ∀ r ∈ S, (F.a r).On (F.x r)
  hit' : ∀ r ∈ S, (F.b r).On (F.x r)
  ne : ∀ r ∈ S, F.a r ≠ F.b r
  inj : ∀ r ∈ S, ∀ s ∈ S, F.a r = F.a s → F.b r = F.b s → r = s
  plane : ∀ r ∈ S, ∀ s ∈ S, F.a r = F.a s →
    (F.key r = F.key s ↔ Span (F.a r) (F.b r) (F.b s))
  cap : AtMost S F.flag B

variable {F}

set_option maxHeartbeats 2000000 in
theorem Valid.restrict (h : F.Valid S L B) (ht : T ⊆ S) {M : Finset Ray}
    (ha : ∀ r ∈ T, F.a r ∈ M) (hb : ∀ r ∈ T, F.b r ∈ M) : F.Valid T M B :=
  ⟨ha,hb,fun r hr => h.hit r (ht hr),fun r hr => h.hit' r (ht hr),
    fun r hr => h.ne r (ht hr),fun r hr s hs => h.inj r (ht hr) s (ht hs),
    fun r hr s hs => h.plane r (ht hr) s (ht hs),h.cap.mono ht⟩

set_option maxHeartbeats 2000000 in
theorem Valid.mono (h : F.Valid S L B) (ht : T ⊆ S) : F.Valid T L B :=
  h.restrict ht (fun r hr => h.left r (ht hr)) (fun r hr => h.right r (ht hr))

set_option maxHeartbeats 2000000 in
theorem Valid.price [DecidableEq β] (h : F.Valid S L B) {f : α → β} (ht : T ⊆ S)
    (he : ∀ r ∈ T, ∀ s ∈ T, f r = f s → F.x r = F.x s ∧ F.key r = F.key s ∧ F.a r = F.a s) :
    T.card ≤ B*(S.image f).card := by
  apply AtMost.price _ ht
  apply h.cap.refine _ ht
  intro r hr s hs h
  obtain ⟨hx,hk,ha⟩ := he r hr s hs h
  exact Prod.ext hx (Prod.ext hk ha)

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

set_option maxHeartbeats 2000000 in
theorem bad_count (g : Gate P) (l : α → Ray) (x : α → V)
    (ha : ∀ r ∈ S, l r ∈ L) (ho : ∀ r ∈ S, (l r).On (x r))
    (hb : AtMost S (fun r => (x r,l r)) b)
    (hT : T ⊆ S) (h : ∀ r ∈ T, x r 0 ∈ g.out (l r)) :
    T.card ≤ b*((19*P.totalDegree + 1)*L.card) := by
  have ht : AtMost T (fun r => (l r,x r 0)) b := by
    apply hb.refine _ hT
    intro r hr s hs he
    obtain ⟨he,ht⟩ := Prod.mk.inj he
    refine Prod.ext ?_ he
    have e := ho r (hT hr)
    unfold Ray.On at e
    rw [he,ht] at e
    exact e.symm.trans (ho s (hT hs))
  have hh : AtMost (T.image (fun r => (l r,x r 0))) Prod.fst (19*P.totalDegree+1) := by
    apply AtMost.mk
    rintro ⟨u,t⟩ _
    apply le_trans _ (g.loss u)
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hp,hu⟩ := mem_filter.mp hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      change l r = u at hu
      rw [← hu]
      exact h r hr
    · exact fun a ha c hc he => Prod.ext ((mem_filter.mp ha).2.trans
        (mem_filter.mp hc).2.symm) he
  exact (ht.price Subset.rfl).trans (Nat.mul_le_mul_left _ (hh.charge fun p hp => by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
    exact ha r (hT hr)))

set_option maxHeartbeats 2000000 in
theorem Valid.primal (h : F.Valid S L B) (ht : T ⊆ S)
    (hi : ∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r)) :
    T.card ≤ B*(S.image F.first).card := by
  apply h.price ht
  intro r hr s hs he
  obtain ⟨hx,ha⟩ := Prod.mk.inj he
  refine ⟨hx, (h.plane r (ht hr) s (ht hs) ha).mpr ((hi r hr).pencil ?_),ha⟩
  rw [hx]
  exact (hi s hs).right

set_option maxHeartbeats 2000000 in
theorem Valid.dual (h : F.Valid S L B) (ht : T ⊆ S)
    (hi : ∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r))
    (hc : AtMost S F.rent R) :
    T.card ≤ R*L.card + B*(S.image F.rent).card := by
  let A := T.filter fun r => g.Rigid (F.a r)
  let D := T.filter fun r => ¬g.Rigid (F.a r)
  rw [← card_filter_add_card_filter_not (s := T) (fun r => g.Rigid (F.a r))]
  apply Nat.add_le_add
  · have hf : AtMost A F.a R := by
      apply hc.refine _ ((filter_subset ..).trans ht)
      intro r hr s hs he
      obtain ⟨hr,hh⟩ := mem_filter.mp hr
      have hs' := (mem_filter.mp hs).1
      refine Prod.ext ((h.plane r (ht hr) s (ht hs') he).mpr ?_) he
      apply (hi r hr).fixed hh (y := F.x s)
      rw [he]
      exact hi s hs'
    exact hf.charge fun r hr => h.left _ (ht (mem_filter.mp hr).1)
  · apply h.price ((filter_subset ..).trans ht)
    intro r hr s hs he
    obtain ⟨hr,hh⟩ := mem_filter.mp hr
    have hs' := (mem_filter.mp hs).1
    obtain ⟨hk,ha⟩ := Prod.mk.inj he
    refine ⟨(hi r hr).one hh (k := F.b s) ?_ ?_,hk,ha⟩
    · rw [ha]
      exact hi s hs'
    · rw [ha]
      exact (h.plane s (ht hs') r (ht hr) ha.symm).mp hk.symm

end Flags

end Erdos89.Wall

end

noncomputable section
open Finset MvPolynomial
open scoped Classical

namespace Erdos89.Wall

variable {α β γ δ : Type*} {S T : Finset α} {n b B R : ℕ} {L : Finset Ray}

namespace Flags

variable {F : Flags α γ} {P : Poly} {g : Gate P}

set_option maxHeartbeats 2000000 in
theorem Valid.wall (h : F.Valid S L B) (hp : P ≠ 0)
    (hb : AtMost S F.first b) (hb' : AtMost S F.second b)
    (payment : ∀ g : Gate P, ∀ T ⊆ S, (∀ r ∈ T, g.Join (F.a r) (F.b r) (F.x r)) → T.card ≤ n) :
    (S.filter fun r => eval (F.x r) P = 0).card ≤
      2*b*((19*P.totalDegree+1)*L.card) + n := by
  obtain ⟨g⟩ := gate_exists P hp
  let A := S.filter fun r => F.x r 0 ∈ g.out (F.a r)
  let D := S.filter fun r => F.x r 0 ∈ g.out (F.b r)
  let E := S.filter fun r => g.Join (F.a r) (F.b r) (F.x r)
  have ha : A.card ≤ b*((19*P.totalDegree+1)*L.card) :=
    bad_count g F.a F.x h.left h.hit hb (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have hd : D.card ≤ b*((19*P.totalDegree+1)*L.card) :=
    bad_count g F.b F.x h.right h.hit' hb' (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have he : E.card ≤ n := payment _ _ (filter_subset ..) fun _ hr => (mem_filter.mp hr).2
  have hs : S.filter (fun r => eval (F.x r) P = 0) ⊆ A ∪ D ∪ E := by
    intro r hr
    obtain ⟨hr,hz⟩ := mem_filter.mp hr
    simp only [mem_union,A,D,E,mem_filter,hr,true_and]
    by_cases a : F.x r 0 ∈ g.out (F.a r)
    · exact .inl (.inl a)
    by_cases d : F.x r 0 ∈ g.out (F.b r)
    · exact .inl (.inr d)
    exact .inr ⟨⟨hz,h.hit r hr,a⟩,⟨hz,h.hit' r hr,d⟩,h.ne r hr⟩
  apply (card_le_card hs).trans
  apply (card_union_le ..).trans
  have := card_union_le A D
  rw [mul_assoc 2 b, two_mul]
  omega

set_option maxHeartbeats 2000000 in
theorem Valid.ranged (h : F.Valid S L B)
    (hb : ∀ r ∈ S, (family L (F.x r)).card ≤ b) :
    AtMost S F.first b ∧ AtMost S F.second b := by
  constructor
  · apply AtMost.mk
    intro r hr
    apply le_trans _ (hb r hr)
    apply card_le_card_of_injOn F.b
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.right s hs,(Prod.mk.inj he).1 ▸ h.hit' s hs⟩
    intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
      (Prod.mk.inj ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)).2 he
  · apply AtMost.mk
    intro r hr
    apply le_trans _ (hb r hr)
    apply card_le_card_of_injOn F.a
    · intro s hs
      obtain ⟨hs,he⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨h.left s hs,(Prod.mk.inj he).1 ▸ h.hit s hs⟩
    intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1 he
      (Prod.mk.inj ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm)).2

set_option maxHeartbeats 2000000 in
theorem Valid.per_point (h : F.Valid S L B)
    (hb : ∀ r ∈ S, (family L (F.x r)).card ≤ b) : AtMost S F.x (b^2) := by
  apply AtMost.mk
  intro r hr
  apply le_trans _ (Nat.pow_le_pow_left (hb r hr) 2)
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun t => (F.a t,F.b t))
  · intro s hs
    obtain ⟨hs,e⟩ := mem_filter.mp hs
    rw [← e]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h.left _ hs,h.hit _ hs⟩,
      mem_filter.mpr ⟨h.right _ hs,h.hit' _ hs⟩⟩
  · intro s hs t ht he
    exact h.inj _ (mem_filter.mp hs).1 _ (mem_filter.mp ht).1
      (Prod.mk.inj he).1 (Prod.mk.inj he).2

end Flags

end Erdos89.Wall

end
end
