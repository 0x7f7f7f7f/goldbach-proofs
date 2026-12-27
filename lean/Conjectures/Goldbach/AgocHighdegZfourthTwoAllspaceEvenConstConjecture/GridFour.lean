import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.BoxFour

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-!
# A finite Fourier criterion for the entire additive problem

The unit multiplier is normalized by its own number of terms. Frequencies
use normalized counting measure. Orthogonality below follows the method
of @zhengjieji (Seven, 108bb05fa) and quietsmile (Twenty.Edges,
d6fe13e967b69cbc23e3322f255bc9fac22f90ec), Apache 2.0. Here we use one
indicator, any finite set of unit differences, and the quartic norm.
-/

namespace Qrt2.Edge

open Finset Supply
open scoped Classical ComplexConjugate BigOperators
noncomputable section

abbrev Grid (N : ℕ) := ZMod N × ZMod N × ZMod N × ZMod N

def reduce (N : ℕ) : Triple →+ Grid N where
  toFun x := (x.1,x.2.1,x.2.2.1,x.2.2.2)
  map_zero' := by simp
  map_add' := by intro x y; simp

lemma small_eq_zero {N : ℕ} {x : Triple} (hx : ‖x‖ < (N : ℝ)) (he : reduce N x = 0) :
    x = 0 := by
  have hk (u : ℤ) (hu : ‖u‖ < (N : ℝ)) (hz : (u : ZMod N) = 0) : u = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    simp only [Int.norm_eq_abs] at hu
    have hn : |u| < (N:ℤ) := by exact_mod_cast hu
    rw [abs_lt] at hn
    omega
  simp only [Prod.norm_def,max_lt_iff] at hx
  exact Prod.ext (hk _ hx.1 (congrArg Prod.fst he))
    (Prod.ext (hk _ hx.2.1 (congrArg (fun a => a.2.1) he))
      (Prod.ext (hk _ hx.2.2.1 (congrArg (fun a => a.2.2.1) he))
        (hk _ hx.2.2.2 (congrArg (fun a => a.2.2.2) he))))

variable {N : ℕ} [NeZero N]

abbrev Freq (N : ℕ) := AddChar (Grid N) ℂ

def wave (P : Finset Triple) (ξ : Freq N) : ℂ := ∑ x ∈ P, ξ (reduce N x)

def symbol (z : Triple) (U : Finset Triple) (ξ : Freq N) : ℝ :=
  𝔼 u ∈ U, (ξ (reduce N (prod u z))).re

def score (N : ℕ) [NeZero N] (P U : Finset Triple) (z : Triple) : ℝ :=
  𝔼 ξ : Freq N, symbol z U ξ * ‖wave P ξ‖^2

lemma correlation (P : Finset Triple) (d : Triple) :
    (𝔼 ξ : Freq N, (ξ (reduce N d)).re * ‖wave P ξ‖^2) =
     ∑ x ∈ P, ∑ y ∈ P, if reduce N (x+d-y) = 0 then (1:ℝ) else 0 := by
  have he (ξ : Freq N) :
      (ξ (reduce N d)).re * ‖wave P ξ‖^2 =
      (wave P ξ * conj (wave P ξ) * ξ (reduce N d)).re := by
    rw [Complex.mul_conj, Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq,mul_comm]
  have hp (ξ : Freq N) (x y : Triple) :
      ξ (reduce N x) * conj (ξ (reduce N y)) * ξ (reduce N d) =
        ξ (reduce N (x+d-y)) := by
    rw [map_sub,map_add,AddChar.map_sub_eq_div,AddChar.map_add_eq_mul,
      div_eq_mul_inv,AddChar.inv_apply_eq_conj]
    ring
  simp_rw [he]
  rw [← Complex.re_expect]
  unfold wave
  simp_rw [map_sum,sum_mul,mul_sum,sum_mul,hp]
  rw [expect_sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro x _
  rw [expect_sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro y _
  rw [AddChar.expect_apply_eq_ite]
  split <;> simp

theorem score_eq (P U : Finset Triple) (z : Triple) :
    score N P U z = 𝔼 u ∈ U, ∑ x ∈ P, ∑ y ∈ P,
      if reduce N (x+prod u z-y) = 0 then (1:ℝ) else 0 := by
  unfold score symbol
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => correlation P (prod u z)

theorem parseval {P : Finset Triple} {B : ℝ}
    (hp : ∀ x ∈ P, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) :
    (𝔼 ξ : Freq N, ‖wave P ξ‖^2) = (P.card : ℝ) := by
  have h := correlation (N := N) P 0
  simp only [map_zero, AddChar.map_zero_eq_one, Complex.one_re, one_mul, add_zero] at h
  have hxy (x : Triple) (hx : x ∈ P) (y : Triple) (hy : y ∈ P) :
      reduce N (x-y) = 0 ↔ y=x := by
    constructor
    · intro hz
      have hlt : ‖x-y‖ < (N:ℝ) :=
        (norm_sub_le x y).trans_lt (by linarith [hp x hx,hp y hy])
      exact (sub_eq_zero.mp (small_eq_zero hlt hz)).symm
    · rintro rfl
      simp
  rw [h]
  calc
    _ = ∑ _ ∈ P, (1:ℝ) := by
      apply sum_congr rfl
      intro x hx
      rw [sum_congr rfl (g := fun y => if y=x then (1:ℝ) else 0)
        (fun y hy => by simp only [hxy x hx y hy])]
      simp [hx]
    _ = _ := by simp

theorem hit_of_score {P U : Finset Triple} {z : Triple} {B : ℝ}
    (hp : ∀ x ∈ P, good x ∧ ‖x‖ ≤ B)
    (hu : ∀ u ∈ U, (normForm u).natAbs = 1 ∧ ‖prod u z‖ ≤ B)
    (hn : 3*B < (N:ℝ)) (h : 0 < score N P U z) : Hit z := by
  by_contra hbad
  have hz (u : Triple) (hu' : u ∈ U) (x : Triple) (hx : x ∈ P)
      (y : Triple) (hy : y ∈ P) : reduce N (x+prod u z-y) ≠ 0 := by
    intro he
    have hlt : ‖x+prod u z-y‖ < (N:ℝ) := by
      apply (norm_sub_le _ _).trans_lt
      linarith [(hp x hx).2,(hp y hy).2,(hu u hu').2,norm_add_le x (prod u z)]
    have heq := sub_eq_zero.mp (small_eq_zero hlt he)
    exact hbad (hit_of_edge (hu u hu').1 (hp y hy).1 (hp x hx).1 (heq ▸ by abel))
  have he : score N P U z = 0 := by
    rw [score_eq]
    rw [expect_eq_sum_div_card]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    exact sum_eq_zero fun u h₁ => sum_eq_zero fun x h₂ => sum_eq_zero fun y h₃ =>
      ite_eq_right (hz u h₁ x h₂ y h₃)
  exact (ne_of_gt h) he

end
end Qrt2.Edge

end
section

/-!
Coordinate models of the residue rings and reductions from a larger period.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.GridResidue

open Edge Supply Qrt2.Field

abbrev Ring (m : ℕ) := O ⧸ scalar m

def res (m : ℕ) : Triple →+ Ring m :=
  (Ideal.Quotient.mk (scalar m)).toAddMonoidHom.comp ofTriple

lemma res_mul (m : ℕ) (x y : Triple) : res m (prod x y) = res m x * res m y := by
  change Ideal.Quotient.mk (scalar m) (ofTriple (prod x y)) = _
  rw [ofTriple_mul, map_mul]
  rfl

lemma res_onto (m : ℕ) : Function.Surjective (res m) :=
  Ideal.Quotient.mk_surjective.comp ofTriple_onto

lemma res_eq (m : ℕ) (x y : Triple) : res m x = res m y ↔ scalarCongruent m x y := scalar_eq m x y

lemma reduce_eq (N : ℕ) (x y : Triple) : reduce N x = reduce N y ↔ scalarCongruent N x y := by
  have h (a b : ℤ) : (a:ZMod N) = b ↔ (N:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [reduce, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, h, scalarCongruent]

variable {N m : ℕ} [NeZero N]

def lift (v : Grid N) : Triple := (v.1.val, v.2.1.val, v.2.2.1.val,v.2.2.2.val)

theorem lift_eq (v : Grid N) : reduce N (lift v) = v := by
  simp [reduce, lift]

lemma reduce_onto (N : ℕ) [NeZero N] : Function.Surjective (reduce N) :=
  fun v => ⟨lift v, lift_eq v⟩

lemma grid_card (N : ℕ) [NeZero N] : Fintype.card (Grid N) = N^4 := by
  simp only [Grid,Fintype.card_prod,ZMod.card]
  ring

omit [NeZero N] in
lemma descends (h : m ∣ N) {x y : Triple} (he : reduce N x = reduce N y) :
    res m x = res m y := by
  obtain ⟨a,b,c,d⟩ := (reduce_eq N x y).mp he
  have hd : (m:ℤ) ∣ (N:ℤ) := by exact_mod_cast h
  exact (res_eq _ _ _).mpr ⟨hd.trans a, hd.trans b, hd.trans c,hd.trans d⟩

def project (h : m ∣ N) : Grid N →+ Ring m where
  toFun v := res m (lift v)
  map_zero' := by
    rw [← map_zero (res m)]
    apply descends h
    rw [lift_eq, map_zero]
  map_add' v w := by
    rw [← map_add]
    apply descends h
    rw [lift_eq, map_add, lift_eq, lift_eq]

theorem project_reduce (h : m ∣ N) (x : Triple) : project h (reduce N x) = res m x :=
  descends h (lift_eq _)

lemma project_comp (h : m ∣ N) : (project h).comp (reduce N) = res m :=
  AddMonoidHom.ext (project_reduce h)

lemma project_onto (h : m ∣ N) : Function.Surjective (project h) := by
  intro x
  obtain ⟨v, rfl⟩ := res_onto m x
  exact ⟨reduce N v, project_reduce h v⟩

def equiv (N : ℕ) [NeZero N] : Grid N ≃+ Ring N :=
  AddEquiv.ofBijective (project (dvd_refl N)) ⟨by
    intro v w he
    obtain ⟨x, rfl⟩ := reduce_onto N v
    obtain ⟨y, rfl⟩ := reduce_onto N w
    rw [project_reduce, project_reduce] at he
    exact (reduce_eq N x y).mpr ((res_eq _ _ _).mp he), project_onto _⟩

lemma ring_card (N : ℕ) [NeZero N] : Nat.card (Ring N) = N ^ 4 := by
  rw [Nat.card_congr (equiv N).symm.toEquiv]
  exact (Nat.card_eq_fintype_card).trans (grid_card N)

lemma finite (N : ℕ) [NeZero N] : Finite (Ring N) :=
  Finite.of_equiv (Grid N) (equiv N).toEquiv

end Qrt2.GridResidue

end
end

section

/-!
Unit symmetries on the actual Cartesian grid.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Qrt2.GridResidue

open Edge Supply

def multiplyBy {A : Type*} [CommRing A] (u : Aˣ) : A ≃+ A where
  toFun x := (u:A) * x
  invFun x := (↑(u⁻¹):A) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ x y

variable (N : ℕ) [NeZero N] {g : Triple}

omit [NeZero N] in
theorem unitRes (hg : (normForm g).natAbs = 1) : IsUnit (res N g) := by
  apply isUnit_scalar
  rw [nval,hg]
  exact Nat.coprime_one_left _

def unitAction (hg : (normForm g).natAbs = 1) : Grid N ≃+ Grid N :=
  ((equiv N).trans (multiplyBy (unitRes N hg).unit)).trans (equiv N).symm

lemma equiv_reduce (x : Triple) : equiv N (reduce N x) = res N x :=
  project_reduce (dvd_refl N) x

theorem unitAction_reduce (hg : (normForm g).natAbs = 1) (x : Triple) :
    unitAction N hg (reduce N x) = reduce N (prod g x) := by
  apply (equiv N).injective
  rw [unitAction, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AddEquiv.trans_apply,
    equiv_reduce,equiv_reduce,res_mul]
  rfl

theorem unitAction_injective (hg : (normForm g).natAbs = 1) (x y : Triple) :
    reduce N (prod g x) = reduce N (prod g y) ↔ reduce N x = reduce N y := by
  rw [← unitAction_reduce N hg, ← unitAction_reduce N hg]
  exact (unitAction N hg).injective.eq_iff

end Qrt2.GridResidue

end
end
