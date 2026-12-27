import Mathlib
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup001
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup008

-- SPDX-License-Identifier: Apache-2.0

section
-- Radial
/- Successive norms for a power basis, and a finite bank of directions. -/
namespace Sixteen.Front
variable {R : Type*} [CommRing R]
structure V2 where
  a : ℤ
  b : ℤ

def V2.eval (v : V2) (x : R) : R :=
  v.a + v.b*x

def V2.down (v : V2) : ℤ :=
  v.a^2 + v.b^2

set_option maxHeartbeats 900000 in
lemma V2.pair (v : V2) (x : R) (hx : x^2+1=0) :
    v.eval x * v.eval (-x) = v.down := by
  rcases v with ⟨a,b⟩
  simp only [V2.eval, V2.down]
  push_cast
  linear_combination (-b^2) * hx

structure V4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def V4.eval (v : V4) (x : R) : R :=
  v.a + v.b*x + v.c*x^2 + v.d*x^3

def V4.down (v : V4) : V2 :=
  ⟨v.a^2 + 2*v.b*v.d - v.c^2,
   2*v.a*v.c - v.b^2 + v.d^2⟩

set_option maxHeartbeats 900000 in
lemma V4.pair (v : V4) (x : R) (hx : x^4+1=0) :
    v.eval x * v.eval (-x) = v.down.eval (x^2) := by
  rcases v with ⟨a,b,c,d⟩
  simp only [V4.eval, V4.down, V2.eval]
  push_cast
  linear_combination (-2*b*d + c^2 - d^2*x^2) * hx

structure V8 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  h : ℤ

def V8.eval (v : V8) (x : R) : R :=
  v.a + v.b*x + v.c*x^2 + v.d*x^3 + v.e*x^4 + v.f*x^5 + v.g*x^6 + v.h*x^7

def V8.down (v : V8) : V4 :=
  ⟨v.a^2 + 2*v.b*v.h - 2*v.c*v.g + 2*v.d*v.f - v.e^2,
   2*v.a*v.c - v.b^2 + 2*v.d*v.h - 2*v.e*v.g + v.f^2,
   2*v.a*v.e - 2*v.b*v.d + v.c^2 + 2*v.f*v.h - v.g^2,
   2*v.a*v.g - 2*v.b*v.f + 2*v.c*v.e - v.d^2 + v.h^2⟩

set_option maxHeartbeats 900000 in
lemma V8.pair (v : V8) (x : R) (hx : x^8+1=0) :
    v.eval x * v.eval (-x) = v.down.eval (x^2) := by
  rcases v with ⟨a,b,c,d,e,f,g,h⟩
  simp only [V8.eval, V8.down, V4.eval]
  push_cast
  linear_combination (-2*b*h + 2*c*g - 2*d*f + e^2 - h^2*x^6 + x^4*(-2*f*h + g^2) + x^2*(-2*d*h + 2*e*g - f^2)) * hx


def V8.norm (v : V8) : ℤ := v.down.down.down

lemma V8.factor (v : V8) (x : R) (hx : x^8+1=0) :
    ∃ y : R, v.eval x * y = (v.norm : R) := by
  have h₄ : (x^2)^4 + 1 = 0 := by rw [← pow_mul]; exact hx
  have h₂ : ((x^2)^2)^2 + 1 = 0 := by rw [← pow_mul]; exact h₄
  refine ⟨v.eval (-x) * v.down.eval (-(x^2)) * v.down.down.eval (-((x^2)^2)),?_⟩
  rw [← mul_assoc, ← mul_assoc,v.pair x hx,v.down.pair _ h₄,v.down.down.pair _ h₂]
  rfl

def V8.add (v w : V8) : V8 :=
  ⟨v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d,v.e+w.e,v.f+w.f,v.g+w.g,v.h+w.h⟩

lemma V8.eval_add (v w : V8) (x : R) : (v.add w).eval x = v.eval x + w.eval x := by
  simp only [V8.add, V8.eval, Int.cast_add]
  ring

def d0 : V8 := ⟨-11,-4,8,10,0,-10,-8,4⟩
def d1 : V8 := ⟨0,3,0,-2,0,0,0,2⟩
def d2 : V8 := ⟨7,-2,-9,-2,7,6,0,-6⟩
def d3 : V8 := ⟨0,2,0,3,0,2,0,0⟩
def d4 : V8 := ⟨0,-28,49,-60,63,-60,49,-28⟩
def d5 : V8 := ⟨0,0,0,2,0,3,0,2⟩
def d6 : V8 := ⟨-7,-6,0,6,7,-2,-9,-2⟩
def d7 : V8 := ⟨0,2,0,0,0,-2,0,3⟩
def clearPoint : V8 :=
  ⟨-1441512298944866257394,-1969432375326621840635,179248091801153170510,-51234281070953995300,196664918520575713780,1029501413939201646300,1807387111813083382010,1877899758964516684540⟩

def badModulus : ℕ := 17 * 33 * 49 * 65 * 81 * 97 * 113 * 129 * 145 * 161 * 177 * 193 * 209 * 225 * 241

def roots : Fin 8 → V8 := ![d0,d1,d2,d3,d4,d5,d6,d7]

theorem roots_one (i : Fin 8) : (roots i).norm = 1 := by
  fin_cases i <;> decide

theorem roots_units (i : Fin 8) : IsUnit ((roots i).eval root16) := by
  obtain ⟨y,hy⟩ := (roots i).factor _ root_equation
  rw [roots_one,Int.cast_one] at hy
  exact ⟨⟨_,y,hy,(mul_comm _ _).trans hy⟩,rfl⟩

end Sixteen.Front

end

section
-- Passage
namespace Sixteen.Front

def descend : List (Fin 8) → V8 → Bool
  | [], v => decide (v.norm.natAbs.Coprime badModulus)
  | i :: l, v => descend l v && descend l (v.add (roots i))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem clear_all : descend [0,1,2,3,4,5,6,7] clearPoint = true := by decide +kernel

end Sixteen.Front

end

section
-- Orbit
/- 256 positions with an available translation at every prime. -/
open NumberField Ideal IsCyclotomicExtension.Rat
namespace Sixteen.Front
noncomputable section
abbrev Vertex := Fin 8 → Bool
def direction (i : Fin 8) : O := (roots i).eval root16
def term (x : Vertex) (i : Fin 8) : O := if x i then direction i else 0
def position (x : Vertex) : O := ∑ i, term x i

theorem vertices : Fintype.card Vertex = 256 := by
  simp [Vertex, Fintype.card_fun]

lemma descend_sound (l : List (Fin 8)) (v : V8) (x : Vertex) (h : descend l v = true) :
    ∃ u : V8, u.eval root16 = v.eval root16 + (l.map (term x)).sum ∧
      u.norm.natAbs.Coprime badModulus := by
  induction l generalizing v with
  | nil => exact ⟨v,by simp,by simpa [descend] using h⟩
  | cons i t ih =>
    rw [descend, Bool.and_eq_true] at h
    cases he : x i with
    | false =>
      obtain ⟨u,hu,hu'⟩ := ih v h.1
      exact ⟨u, by simpa only [List.map_cons,List.sum_cons, term, he, Bool.false_eq_true,
        ite_false,zero_add] using hu, hu'⟩
    | true =>
      obtain ⟨u,hu,hu'⟩ := ih _ h.2
      rw [V8.eval_add,add_assoc] at hu
      exact ⟨u, by simpa only [List.map_cons,List.sum_cons, term, he, ite_true, direction]
        using hu, hu'⟩

theorem all_sound (x : Vertex) :
    ∃ u : V8, u.eval root16 = clearPoint.eval root16 + position x ∧
      u.norm.natAbs.Coprime badModulus := by
  have h := descend_sound (List.ofFn (id : Fin 8 → Fin 8)) clearPoint x clear_all
  rw [List.map_ofFn,List.sum_ofFn] at h
  exact h

local instance : IsCyclotomicExtension {16} ℚ K :=
  CyclotomicField.isCyclotomicExtension 16 ℚ

lemma prime_shape {P : Ideal O} (hp : Prime P) : P.absNorm = 2 ∨ P.absNorm % 16 = 1 := by
  let _ : P.IsPrime := isPrime_of_prime hp
  let _ : P.IsMaximal := IsPrime.isMaximal (isPrime_of_prime hp) hp.ne_zero
  obtain ⟨q, n, hn, hm, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  let _ : Fact q.Prime := ⟨hq⟩
  have hlie : P.LiesOver (span {(q : ℤ)}) := by
    have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
    refine ⟨hmax.eq_of_le (inferInstance : (under ℤ P).IsPrime).ne_top ?_⟩
    rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm
  by_cases hd : q ∣ 16
  · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 4 from hd))
    subst q
    have : IsCyclotomicExtension {2^(3+1)} ℚ K :=
      inferInstanceAs (IsCyclotomicExtension {16} ℚ K)
    left
    rw [← Ideal.pow_inertiaDeg 2 P, inertiaDeg_eq_of_prime_pow 2 3 K P,pow_one]
  right
  have hcast : (P.absNorm : ZMod 16) = 1 := by
    rw [← Ideal.pow_inertiaDeg q P, inertiaDeg_eq_of_not_dvd q K P hd,
      Nat.cast_pow, pow_orderOf_eq_one]
  let _ : Fact (1 < (16 : ℕ)) := ⟨by decide⟩
  rw [← ZMod.val_natCast, hcast, ZMod.val_one]

lemma bad_divisor (n : ℕ) (hn : n ≤ 256) (h : n % 16 = 1) : n ∣ badModulus := by
  have ht : ∀ i : Fin 257, i.val % 16 = 1 → i.val ∣ badModulus := by decide +kernel
  exact ht ⟨n,by omega⟩ h

theorem clear_ne {P : Ideal O} (hp : Prime P) (hd : P.absNorm ∣ badModulus) (x : Vertex) :
    Ideal.Quotient.mk P (clearPoint.eval root16 + position x) ≠ 0 := by
  obtain ⟨v,hv,hc⟩ := all_sound x
  rw [← hv]
  have hn : IsCoprime v.norm (badModulus:ℤ) := Int.isCoprime_iff_nat_coprime.mpr
    (by simpa using hc)
  obtain ⟨a,b,he⟩ := hn
  obtain ⟨y,hy⟩ := v.factor root16 root_equation
  intro hh
  have h₁ := congrArg (Int.castRingHom O) he
  simp only [map_add, map_mul, map_one, Int.coe_castRingHom, Int.cast_natCast] at h₁
  rw [← hy] at h₁
  have hM : (badModulus : O) ∈ P := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,Nat.cast_mul]
    exact P.mul_mem_right _ P.absNorm_mem
  apply (isPrime_of_prime hp).ne_top
  rw [Ideal.eq_top_iff_one, ← h₁]
  exact P.add_mem (P.mul_mem_left _ (P.mul_mem_right _ (Ideal.Quotient.eq_zero_iff_mem.mp hh)))
    (P.mul_mem_left _ hM)

end
end Sixteen.Front

end

section
-- Avoidance
open NumberField Ideal
namespace Sixteen.Front
noncomputable section

theorem avoid {P : Ideal O} (hp : Prime P) {z : O} (hz : Admissible z) :
    ∃ w : O ⧸ P, ∀ j, IsUnit (w + Ideal.Quotient.mk P (z * position j)) := by
  let _ := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  let _ := Ideal.Quotient.field P
  by_cases hm : z ∈ P
  · have hh := (Ideal.Quotient.eq_zero_iff_mem).mpr hm
    exact ⟨1, fun j => by rw [map_mul,hh,zero_mul,add_zero]; exact isUnit_one⟩
  by_cases hP : P.absNorm ≤ 256
  · have he := (prime_shape hp).resolve_left (fun h => hm (hz _ hp (by omega)))
    have hd := bad_divisor _ hP he
    refine ⟨Ideal.Quotient.mk P (z * clearPoint.eval root16),fun j => ?_⟩
    rw [← map_add, ← mul_add, map_mul,isUnit_iff_ne_zero]
    exact mul_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hm) (clear_ne hp hd j)
  let _ : Finite (O ⧸ P) :=
    (Ideal.absNorm_ne_zero_iff P).mp (CMGold.absNorm_pos hp.ne_zero).ne'
  let _ : Fintype (O ⧸ P) := Fintype.ofFinite _
  by_contra! h
  have hs : Function.Surjective (fun j => -Ideal.Quotient.mk P (z * position j)) := by
    intro w
    obtain ⟨j,hj⟩ := h w
    rw [isUnit_iff_ne_zero,not_not] at hj
    exact ⟨j,(eq_neg_of_add_eq_zero_left hj).symm⟩
  have hc := Fintype.card_le_of_surjective _ hs
  have he : Fintype.card (O ⧸ P) = P.absNorm := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [he,vertices] at hc
  exact hP hc

theorem frozen (m : ℕ) {z : O} (hz : Admissible z) :
    ∃ w : O ⧸ frozenLevel m, ∀ j,
      IsUnit (w + Ideal.Quotient.mk (frozenLevel m) (z * position j)) := by
  let b := fun j => Ideal.Quotient.mk (frozenLevel m) (z * position j)
  have h (P : frozenFactors m) : ∃ t : O ⧸ (P : Ideal O),
      ∀ j, IsUnit (t + frozenCRT m (b j) P) := by
    obtain ⟨t,ht⟩ := avoid (frozenFactor_prime P.property) hz
    exact ⟨t, fun j => by dsimp only [b]; rw [frozenCRT_apply]; exact ht j⟩
  choose t ht using h
  refine ⟨(frozenCRT m).symm t, fun j => ?_⟩
  have hh : IsUnit (t + frozenCRT m (b j)) := Pi.isUnit_iff.mpr fun P => ht P j
  simpa only [b, map_add, RingEquiv.symm_apply_apply] using hh.map (frozenCRT m).symm

def flip (i : Fin 8) (x : Vertex) : Vertex := Function.update x i (!x i)

lemma flip_at (i : Fin 8) (x : Vertex) : flip i x i = !x i := by simp [flip]

lemma flip_else (i j : Fin 8) (x : Vertex) (h : j ≠ i) : flip i x j = x j :=
  Function.update_of_ne h _ _

lemma flip_twice (i : Fin 8) : Function.Involutive (flip i) := by
  intro x
  funext j
  by_cases hj : j = i
  · subst j
    rw [flip_at,flip_at,Bool.not_not]
  rw [flip_else i j _ hj,flip_else i j _ hj]

def turn (i : Fin 8) : Equiv.Perm Vertex := (flip_twice i).toPerm

lemma edge (i : Fin 8) (x : Vertex) :
    position (flip i x) - position x = if x i then -direction i else direction i := by
  rw [position,position,← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · cases he : x i <;> simp [term,flip_at,he]
  · intro j _ h
    rw [term,term,flip_else i j _ h, sub_self]
  · simp

theorem unit_edge (i : Fin 8) (x : Vertex) :
    IsUnit (position (flip i x) - position x) := by
  rw [edge]
  have hu : IsUnit (direction i) := roots_units i
  split
  · exact hu.neg
  · exact hu

end
end Sixteen.Front

end

section
-- RadialLines
open scoped ComplexConjugate
namespace Sixteen.Front
noncomputable section

def V8.rotate (v : V8) : V8 := ⟨-v.h,v.a,v.b,v.c,v.d,v.e,v.f,v.g⟩
def V8.back (v : V8) : V8 := ⟨v.a,-v.h,-v.g,-v.f,-v.e,-v.d,-v.c,-v.b⟩

lemma rotate_eval (x : ℂ) (h : x ^ 8 + 1 = 0) (v : V8) :
    v.rotate.eval x = v.eval x * x := by
  simp only [V8.rotate,V8.eval,Int.cast_neg]
  linear_combination -(v.h:ℂ)*h

lemma iter_eval (x : ℂ) (h : x ^ 8 + 1 = 0) (v : V8) (n : ℕ) :
    ((V8.rotate^[n]) v).eval x = v.eval x * x^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', rotate_eval x h, ih, pow_succ, mul_assoc]

lemma back_eval (x : ℂ) (h : x ^ 8 + 1 = 0) (h₁ : ‖x‖ = 1) (v : V8) :
    v.back.eval x = conj (v.eval x) := by
  have hr (n : ℕ) (hn : n ≤ 8) : (conj x)^n = -x^(8-n) := by
    rw [← Complex.inv_eq_conj h₁,inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [mul_neg,← pow_add,Nat.add_sub_of_le hn, eq_neg_of_add_eq_zero_left h,neg_neg]
  simp only [V8.back,V8.eval,Int.cast_neg,map_add,map_mul,map_intCast,map_pow]
  have hr₁ : conj x = -x^7 := by simpa using hr 1 (by decide)
  rw [hr 7 (by decide),hr 6 (by decide),hr 5 (by decide),hr 4 (by decide),hr 3 (by decide),
    hr 2 (by decide),hr₁]
  norm_num
  ring

lemma back_rotate (i : Fin 8) :
    (V8.rotate^[2*i.val]) ((roots i).back) = roots i := by fin_cases i <;> rfl

lemma eval_emb (v : V8) (σ : O →+* ℂ) : σ (v.eval root16) = v.eval (σ root16) := by
  simp only [V8.eval,map_add,map_mul,map_intCast,map_pow]

lemma line_phase (σ : O →+* ℂ) (hi : Function.Injective σ) (i : Fin 8) :
    conj (σ (direction i)) * (σ root16)^(2*i.val) = σ (direction i) := by
  have h : (σ root16)^8+1 = 0 := by
    rw [← map_pow, ← map_one σ, ← map_add,root_equation,map_zero]
  have h₁ := (primitive.map_of_injective hi).norm'_eq_one (by decide)
  rw [direction,eval_emb,← back_eval _ h h₁, ← iter_eval _ h, back_rotate]

lemma direction_ne (σ : O →+* ℂ) (i : Fin 8) : σ (direction i) ≠ 0 :=
  ((roots_units i).map σ).ne_zero

theorem nonparallel (σ : O →+* ℂ) (hi : Function.Injective σ) {i j : Fin 8} (h : i ≠ j) :
    σ (direction i) * conj (σ (direction j)) - σ (direction j) * conj (σ (direction i)) ≠ 0 := by
  intro he
  have e : (σ root16)^(2*i.val) = (σ root16)^(2*j.val) := by
    apply mul_left_cancel₀ (mul_ne_zero (show conj (σ (direction i)) ≠ 0 by
      simpa using direction_ne σ i) (show conj (σ (direction j)) ≠ 0 by
      simpa using direction_ne σ j))
    calc
      _ = (conj (σ (direction i)) * (σ root16)^(2*i.val)) * conj (σ (direction j)) := by ring
      _ = σ (direction j) * conj (σ (direction i)) := by
        rw [line_phase σ hi]; exact sub_eq_zero.mp he
      _ = _ := by conv_lhs => rw [← line_phase σ hi j]
                  ring
  have h' := (primitive.map_of_injective hi).pow_inj (by omega) (by omega) e
  exact h (Fin.ext (by omega))

end
end Sixteen.Front

end

section
-- CubeCost
/- The signed estimate for an arbitrary finite family of unit dilations. -/
open scoped Classical BigOperators ComplexConjugate
open Finset

namespace Sixteen.Front
noncomputable section

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
  (π : O →+ G) (z : O) (U : I → O) (F : Vertex → G → ℝ)

def shift (z : O) (x : Vertex) (i : Fin 8) (u : O) :=
  z * (position (flip i x) - position x) * (u - 1)

def wave (i : Fin 8) (ξ : AddChar G ℂ) : ℝ :=
  ‖𝔼 u, ξ (π (z * direction i * (U u - 1)))‖

def score (ξ : AddChar G ℂ) : ℝ := 𝔼 i, wave π z U i ξ

def coeff (x : Vertex) (i : Fin 8) (ξ : AddChar G ℂ) : ℂ :=
  𝔼 u, ξ (π (shift z x i (U u)))

lemma coeff_norm (x : Vertex) (i : Fin 8) (ξ : AddChar G ℂ) :
    ‖coeff π z U x i ξ‖ = wave π z U i ξ := by
  unfold coeff wave shift
  rw [edge]
  split
  · simp only [mul_neg,neg_mul,map_neg,AddChar.map_neg_eq_inv,AddChar.inv_apply_eq_conj]
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, ← map_sum, norm_div, norm_div, RCLike.norm_conj]

  · rfl

def signed (x : Vertex) (i : Fin 8) (ξ : AddChar G ℂ) : ℝ :=
  (realTransform (F x) ξ * conj (realTransform (F (flip i x)) ξ) * coeff π z U x i ξ).re

def mass (x : Vertex) := ∑ y, F x y
def energy (i : Fin 8) (x : Vertex) :=
  𝔼 ξ, wave π z U i ξ * ‖realTransform (F x) ξ‖^2
def loss (f : G → ℝ) := 𝔼 ξ, score π z U ξ * ‖realTransform f ξ‖^2

lemma loss_eq (x : Vertex) :
    loss π z U (F x) = 𝔼 i, energy π z U F i x := by
  simp only [loss,score,energy,expect_mul]
  rw [expect_comm]

lemma signed_eq (x : Vertex) (i : Fin 8) :
    (𝔼 ξ, signed π z U F x i ξ) =
    𝔼 u, ∑ y, F x y * F (flip i x) (y + π (shift z x i (U u))) := by
  simp only [signed,coeff,Finset.mul_expect,Complex.re_expect]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => edge_orthogonality _ _ _

lemma signed_le (x : Vertex) (i : Fin 8) (ξ : AddChar G ℂ) :
    0 ≤ 2 * signed π z U F x i ξ +
      (wave π z U i ξ * ‖realTransform (F x) ξ‖^2 +
       wave π z U i ξ * ‖realTransform (F (flip i x)) ξ‖^2) := by
  let a := realTransform (F x) ξ
  let b := realTransform (F (flip i x)) ξ
  let c := coeff π z U x i ξ
  have h : -(a * conj b * c).re ≤ ‖a‖ * ‖b‖ * ‖c‖ := by
    refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq ?_)
    rw [norm_mul,norm_mul,RCLike.norm_conj]
  change 0 ≤ 2 * (a * conj b * c).re +
    (wave π z U i ξ * ‖a‖^2 + wave π z U i ξ * ‖b‖^2)
  rw [← coeff_norm π z U x i ξ]
  linarith only [h, mul_nonneg (norm_nonneg c) (sq_nonneg (‖a‖ - ‖b‖))]

variable [Nonempty I]

lemma signed_main {Δ : AddSubgroup G}
    (hs : ∀ x y, y ∉ Δ → F x y = 0) (x : Vertex) (i : Fin 8)
    (hd : ∀ u, π (shift z x i (U u)) ∈ Δ) {ξ : AddChar G ℂ} (ht : trivialOn Δ ξ) :
    (mass F x + mass F (flip i x))^2 = 2*signed π z U F x i ξ +
      (wave π z U i ξ * ‖realTransform (F x) ξ‖^2 +
       wave π z U i ξ * ‖realTransform (F (flip i x)) ξ‖^2) := by
  have he : coeff π z U x i ξ = 1 := by
    have hx (u) := trivialOn_apply ht (hd u)
    simp [coeff,hx]
  rw [signed,← coeff_norm π z U x i ξ,he,
    transform_trivialOn ht (hs x),transform_trivialOn ht (hs (flip i x))]
  simp only [mass,Complex.conj_ofReal,mul_one,← Complex.ofReal_mul,Complex.ofReal_re,norm_one,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  ring

lemma pair_bound (Δ : AddSubgroup G)
    (hs : ∀ x y, y ∉ Δ → F x y = 0) (x : Vertex) (i : Fin 8)
    (hd : ∀ u, π (shift z x i (U u)) ∈ Δ)
    (hz : (𝔼 ξ, signed π z U F x i ξ) = 0) :
    (mass F x + mass F (flip i x))^2 / Fintype.card Δ ≤
      energy π z U F i x + energy π z U F i (flip i x) := by
  rw [div_eq_mul_one_div,← trivialOn_density,Finset.mul_expect]
  conv_rhs => rw [← zero_add (_ + _),← mul_zero (2:ℝ),← hz]
  unfold energy
  rw [Finset.mul_expect,← expect_add_distrib,← expect_add_distrib]
  refine expect_le_expect fun ξ _ => ?_
  by_cases ht : trivialOn Δ ξ
  · rw [ite_eq_left ht,mul_one]
    exact (signed_main π z U F hs x i hd ht).le
  rw [ite_eq_right ht,mul_zero]
  exact signed_le π z U F x i ξ

end
end Sixteen.Front

end

section
-- CubeForce
open scoped Classical BigOperators
open Finset
namespace Sixteen.Front
noncomputable section

variable {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
  (π : O →+ G) (z : O) (U : I → O) (F : Vertex → G → ℝ)

lemma flip_sum (i : Fin 8) (f : Vertex → ℝ) :
    ∑ x, f (flip i x) = ∑ x, f x := Equiv.sum_comp (turn i) f

lemma aggregate (M Y : Vertex → ℝ) {p V : ℝ} (hp : 0 ≤ p) (hv : 0 < V)
    (hm : 256*p*V ≤ ∑ x, M x) (i : Fin 8)
    (h : ∀ x, (M x + M (flip i x))^2/V ≤ Y x + Y (flip i x)) :
    2*p*(∑ x, M x) ≤ ∑ x, Y x := by
  have hu (x : Vertex) :
      4*p*(M x + M (flip i x)) - 4*p^2*V ≤ Y x + Y (flip i x) := by
    apply le_trans _ (h x)
    rw [le_div_iff₀ hv]
    linarith only [sq_nonneg (M x+M (flip i x)-2*p*V)]
  have ht := sum_le_sum (s := univ) (fun x _ => hu x)
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ,vertices,
    sum_add_distrib,flip_sum,sum_add_distrib,flip_sum,Nat.cast_ofNat] at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hm hp]

variable [Nonempty I]

theorem cost_lower (Δ : AddSubgroup G) {p : ℝ} (hp : 0 ≤ p)
    (hs : ∀ x y, y ∉ Δ → F x y = 0)
    (hm : 256*p*Fintype.card Δ ≤ ∑ x, mass F x)
    (hd : ∀ x i u, π (shift z x i (U u)) ∈ Δ)
    (hz : ∀ x i, (𝔼 ξ, signed π z U F x i ξ) = 0) :
    2*p*(∑ x, mass F x) ≤ ∑ x, loss π z U (F x) := by
  have hu (i : Fin 8) := aggregate (mass F) (energy π z U F i) hp
    (show (0:ℝ) < Fintype.card Δ from by positivity) hm i
    (fun x => pair_bound π z U F Δ hs x i (hd x i) (hz x i))
  simp_rw [loss_eq π z U F]
  rw [← expect_sum_comm]
  exact le_expect univ_nonempty fun i _ => hu i

omit [AddCommGroup G] in
lemma mass_nonnegative (h : ∀ x y, 0 ≤ F x y) (x : Vertex) : 0 ≤ mass F x :=
  sum_nonneg fun i _ => h x i

omit [Nonempty I] in
lemma loss_zero (h : ∀ x y, 0 ≤ F x y) (x : Vertex) (hx : mass F x = 0) :
    loss π z U (F x) = 0 := by
  have hu : ∀ y, F x y = 0 := by
    intro y
    apply le_antisymm _ (h x y)
    exact (single_le_sum (f:=F x) (fun k _ => h x k) (mem_univ y)).trans_eq hx
  simp [loss,realTransform,Seven.fiberFourier,hu]

set_option maxRecDepth 4096 in
theorem cost_witness (Δ : AddSubgroup G) {p : ℝ} (hp : 0 < p)
    (h : ∀ x y, 0 ≤ F x y) (hs : ∀ x y, y ∉ Δ → F x y = 0)
    (hm : 256*p*Fintype.card Δ ≤ ∑ x, mass F x)
    (hd : ∀ x i u, π (shift z x i (U u)) ∈ Δ)
    (hz : ∀ x i, (𝔼 ξ, signed π z U F x i ξ) = 0) :
    ∃ x, 0 < mass F x ∧ 2*p*mass F x ≤ loss π z U (F x) := by
  have ht := cost_lower π z U F Δ hp.le hs hm hd hz
  rw [mul_sum] at ht
  by_contra! hn
  have hm' : 0 < ∑ x, mass F x := lt_of_lt_of_le (show 0 < 256*p*(Fintype.card Δ : ℝ) by positivity) hm
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ (univ : Finset Vertex), 0 < mass F x := by
    by_contra! he
    exact hm'.not_ge (sum_nonpos he)
  refine (not_lt_of_ge ht) (sum_lt_sum (fun y _ => ?_) ⟨x,hx,hn x hx'⟩)
  rcases (mass_nonnegative F h y).eq_or_lt with h0|hpos
  · rw [loss_zero π z U F h y h0.symm,← h0,mul_zero]
  exact (hn y hpos).le

end
end Sixteen.Front

end

section
-- Cluster
/- Adapted from the degree-eight cone argument, itself based on
    @zhengjieji, Seven (108bb05fa). The positions are all 256 subset sums. -/
open NumberField CMGold Seven Filter
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen.Front
noncomputable section
set_option maxRecDepth 4096 in
theorem wide_cell {r ε : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hε : 0 < ε) (hε' : 2 * ε < 1) {W : Ideal O} (hW : W ≠ ⊥) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ {Y X h : ℕ}, (Y : ℝ) = (r * T) ^ 8 → (X : ℝ) = T ^ 8 →
      0 < h → (h : ℝ) ≤ δ * T →
      ∀ {d : O}, d ≠ 0 → ConeRayLower d d ε Y X →
      ∀ {S : Finset ℕ}, (∀ p ∈ S, Nat.Prime p) →
      ∀ (φ : ∀ p : S, O →+* ZMod p.val)
        (A : QMod d ≃+* (O ⧸ W) × HalfRing S × HalfRing S),
      (∀ x : O, A (qModMk d x) =
        (Ideal.Quotient.mk W x, splitTuple φ x, splitTuple φ (starO x))) →
      ∀ z : O, (∀ p ∈ S, ¬ p ∣ nrm z) →
      ∀ b : Vertex → O, (∀ j, ht (b j) ≤ δ * T) →
      (∀ j, IsUnit (Ideal.Quotient.mk W (b j))) →
      (∀ j, splitTuple φ (b j) * splitTuple φ (starO z) =
        splitTuple φ (starO (b j)) * splitTuple φ z) →
      ∃ n : ConeIndex, BalancedCell c C T δ h n ∧
        256 * (1 - 2 * ε) * h ^ 8 ≤ (1 + ε) * dedekindZeta_residue K * coneCost W S X *
          ∑ j, ∑ x ∈ coneCell h n, latticeWeight (coneLattice W z (splitTuple φ)) (b j) x := by
  let _ := coneE_finiteIndex W hW
  let _ : Fintype (Oˣ ⧸ coneE W) := Fintype.ofFinite _
  obtain ⟨δ, c, C, hδ, hc, hC, hcell⟩ := cone_prime_cell hr hr' hε hε' (coneE W)
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [hcell] with T hT Y X h hY hX hh hh' d hd hray S hp φ A hA z hz b hb hw hb'
  obtain ⟨hu, hv⟩ := splitTuple_unit φ (fun p => hp p p.property) (fun p => hz p p.property)
  let D := fun j => coneRays A (hw j).unit hu.unit hv.unit
  have hmean (j) : ConeMeanLower d (coneE W) (D j) (coneCost W S X) ε Y X :=
    hray.diagonal hd hW hp φ A hA (hw j).unit hu.unit hv.unit
  obtain ⟨n, hn, hcount⟩ := hT hY hX hh hh' b hb D (coneCost_nonneg W S X) hmean
  rw [vertices, Nat.cast_ofNat] at hcount
  refine ⟨n, hn, ?_⟩
  have hpos := dedekindZeta_residue_pos K
  have hcost := coneCost_nonneg W S X
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun x _ =>
    coneWeight_le_latticeWeight (splitTuple φ) A hA (hw j).unit_spec hu.unit_spec
      hv.unit_spec (hb' j) x
set_option maxRecDepth 4096 in
theorem small_positions {R : Type*} [CommRing R] {W : Ideal O} {d : O} (hd : d ≠ 0)
    (φ : O →+* R) (A : QMod d ≃+* (O ⧸ W) × R × R)
    (hA : ∀ x : O, A (qModMk d x) =
      (Ideal.Quotient.mk W x, φ x, φ (starO x))) (z : O) {a : Vertex → O}
    [Subsingleton R] {w : O ⧸ W}
    (hw : ∀ j, IsUnit (w + Ideal.Quotient.mk W (z * a j))) :
    ∃ b : O, ht b ≤ nrm d ∧ (∀ j, ht (b + z * a j) ≤ nrm d + ht (z * a j)) ∧
      (∀ j, IsUnit (Ideal.Quotient.mk W (b + z * a j))) ∧
      (∀ j, φ (b + z * a j) * φ (starO z) = φ (starO (b + z * a j)) * φ z) := by
  obtain ⟨b, hb, hb₀, hb₁, hb₂⟩ := cone_small_shift hd φ A hA w
  exact ⟨b, hb, fun j => (ht_add_le _ _).trans (add_le_add_left hb _),
    fun j => by rw [map_add, hb₀]; exact hw j, fun _ => Subsingleton.elim ..⟩

set_option maxRecDepth 4096 in
def site (z b : O) (j : Vertex) := b + z * position j

set_option maxRecDepth 4096 in
structure Cluster (m : ℕ) (z : O) (ε δ c C : ℝ) (T h : ℕ) (S : Finset ℕ) where
  hS : splitAllowed m z S
  hbudget : (splitCost m S : ℝ) ≤ shellBudget T
  D : Finset ℕ
  hD : D ⊆ S
  dempty : D = ∅
  hcard : S.card ≤ D.card + 1
  hd : coneLevel (frozenLevel m) D ≠ 0
  hray : ConeRayLower (coneLevel (frozenLevel m) D) (coneLevel (frozenLevel m) D) ε
    (shellY T) (shellX T)
  φ : ∀ p : D, O →+* ZMod p.val
  A : QMod (coneLevel (frozenLevel m) D) ≃+*
    (O ⧸ frozenLevel m) × HalfRing D × HalfRing D
  hA : ∀ x : O, A (qModMk (coneLevel (frozenLevel m) D) x) =
    (Ideal.Quotient.mk (frozenLevel m) x, splitTuple φ x, splitTuple φ (starO x))
  b₀ : O
  hb : ht b₀ ≤ nrm (coneLevel (frozenLevel m) D)
  hpositions : ∀ j, ht (site z b₀ j) ≤ δ * (8 * T)
  hw : ∀ j, IsUnit (Ideal.Quotient.mk (frozenLevel m) (site z b₀ j))
  hcross : ∀ j, splitTuple φ (site z b₀ j) * splitTuple φ (starO z) =
    splitTuple φ (starO (site z b₀ j)) * splitTuple φ z
  n : ConeIndex
  hbal : BalancedCell c C (8 * T) δ h n
  hmass : 256 * (1 - 2 * ε) * h ^ 8 ≤
    (1 + ε) * dedekindZeta_residue K * coneCost (frozenLevel m) D (shellX T) *
    ∑ j, ∑ x ∈ coneCell h n,
      latticeWeight (coneLattice (frozenLevel m) z (splitTuple φ)) (site z b₀ j) x

set_option maxRecDepth 4096 in
theorem select_cluster (m : ℕ) (z : O) (hz : Admissible z) {ε : ℝ} (hε : 0 < ε) (hε' : 2 * ε < 1) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ h : ℕ, 0 < h → (h : ℝ) ≤ δ * (8 * T) →
      ∀ S : Finset ℕ, S = ∅ → splitAllowed m z S → (splitCost m S : ℝ) ≤ shellBudget T →
        Nonempty (Cluster m z ε δ c C T h S) := by
  have hW := frozenLevel_ne m
  obtain ⟨δ, c, C, hδ, hc, hC, hchoose⟩ :=
    wide_cell (r := 7/8) (by norm_num) (by norm_num) hε hε' hW
  have ht : Tendsto (fun T : ℕ => (8 : ℝ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ht' : Tendsto (fun T : ℕ => (4 * δ) * T) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun j => CMGold.ht (z * position j))).bddAbove
  obtain ⟨w, hw⟩ := frozen m hz
  refine ⟨δ, c, C, hδ, hc, hC, ?_⟩
  filter_upwards [shellY_tendsto.eventually (cone_split_eventually hε hW), ht.eventually hchoose,
    shellBudget_small (by positivity : 0 < 4 * δ), ht'.eventually (eventually_ge_atTop B)]
    with T hsplit hcell hsmall hlarge h hh hh' S hSe hs hbudget
  have ha (p) (hp : p ∈ S) : Nat.Prime p ∧ 16 < p ∧ p ≡ 1 [MOD 16] ∧
      ¬p ∣ (frozenLevel m).absNorm := by
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hs p hp
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨D, hD, hcard, hd, hray, φ, A, hA⟩ := hsplit (shellX T)
    (shellBounds T).1 (shellBounds T).2 S ha hbudget
  have hde : D = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
    (Finset.notMem_empty i) (hSe ▸ hD hi)
  let _ : Subsingleton (HalfRing D) := by
    subst D
    exact ⟨fun f g => funext fun i => False.elim (Finset.notMem_empty _ i.1.property)⟩
  obtain ⟨b, hb, hbd, hunit, hcross⟩ :=
    small_positions hd (splitTuple φ) A hA z (a := position) hw
  have hcost : (nrm (coneLevel (frozenLevel m) D) : ℝ) ≤ 4 * δ * T := by
    rw [coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono hs hD)).trans (hbudget.trans hsmall)
  have hpos (j) : CMGold.ht (site z b j) ≤ δ * (8 * T) := by
    refine (hbd j).trans ?_
    have hle : CMGold.ht (z * position j) ≤ 4 * δ * T :=
      (hB (Set.mem_range_self j)).trans hlarge
    linarith only [hle, hcost]
  have hY : (shellY T : ℝ) = (7/8 * (8 * T)) ^ 8 := by
    simp only [shellY, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hX : (shellX T : ℝ) = (8 * T) ^ 8 := by
    simp only [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  obtain ⟨n, hn, hmass⟩ := hcell hY hX hh hh' hd hray
    (fun p hp => (hs p (hD hp)).1) φ A hA z (fun p hp => (hs p (hD hp)).2.2.2.2)
    (site z b) hpos hunit hcross
  exact ⟨⟨hs, hbudget, D, hD, hde, hcard, hd, hray, φ, A, hA, b, hb, hpos, hunit,
    hcross, n, hn, hmass⟩⟩

end
end Sixteen.Front

end
