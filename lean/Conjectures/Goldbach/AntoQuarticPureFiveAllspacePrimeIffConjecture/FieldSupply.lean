import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SupplyEstimates
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
section

/-!
# A finite Fourier criterion for the entire additive problem

The unit multiplier is normalized by its own number of terms. Frequencies
use normalized counting measure. Orthogonality below follows the method
of @zhengjieji (Seven, 108bb05fa) and quietsmile (Twenty.Edges,
d6fe13e967b69cbc23e3322f255bc9fac22f90ec), Apache 2.0. Here we use one
indicator, any finite set of unit differences, and the actual quartic norm.
-/

namespace Quartic5.Edge

open Finset Supply
open scoped Classical ComplexConjugate BigOperators
noncomputable section

abbrev Grid (N : ℕ) := ZMod N × ZMod N × ZMod N × ZMod N

def reduce (N : ℕ) : Quad →+ Grid N where
  toFun x := (x.1,x.2.1,x.2.2.1,x.2.2.2)
  map_zero' := by simp
  map_add' := by intro x y; simp

lemma small_eq_zero {N : ℕ} {x : Quad} (hx : ‖x‖ < (N : ℝ)) (he : reduce N x = 0) :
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

def wave (P : Finset Quad) (ξ : Freq N) : ℂ := ∑ x ∈ P, ξ (reduce N x)

def symbol (z : Quad) (U : Finset Quad) (ξ : Freq N) : ℝ :=
  𝔼 u ∈ U, (ξ (reduce N (prod u z))).re

def score (N : ℕ) [NeZero N] (P U : Finset Quad) (z : Quad) : ℝ :=
  𝔼 ξ : Freq N, symbol z U ξ * ‖wave P ξ‖^2

lemma correlation (P : Finset Quad) (d : Quad) :
    (𝔼 ξ : Freq N, (ξ (reduce N d)).re * ‖wave P ξ‖^2) =
     ∑ x ∈ P, ∑ y ∈ P, if reduce N (x+d-y) = 0 then (1:ℝ) else 0 := by
  have he (ξ : Freq N) :
      (ξ (reduce N d)).re * ‖wave P ξ‖^2 =
      (wave P ξ * conj (wave P ξ) * ξ (reduce N d)).re := by
    rw [Complex.mul_conj, Complex.re_ofReal_mul,Complex.normSq_eq_norm_sq,mul_comm]
  have hp (ξ : Freq N) (x y : Quad) :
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

theorem score_eq (P U : Finset Quad) (z : Quad) :
    score N P U z = 𝔼 u ∈ U, ∑ x ∈ P, ∑ y ∈ P,
      if reduce N (x+prod u z-y) = 0 then (1:ℝ) else 0 := by
  unfold score symbol
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_congr rfl fun u _ => correlation P (prod u z)

theorem parseval {P : Finset Quad} {B : ℝ}
    (hp : ∀ x ∈ P, ‖x‖ ≤ B) (hn : 2*B < (N:ℝ)) :
    (𝔼 ξ : Freq N, ‖wave P ξ‖^2) = (P.card : ℝ) := by
  have h := correlation (N := N) P 0
  simp only [map_zero, AddChar.map_zero_eq_one, Complex.one_re, one_mul, add_zero] at h
  have hxy (x : Quad) (hx : x ∈ P) (y : Quad) (hy : y ∈ P) :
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

theorem hit_of_score {P U : Finset Quad} {z : Quad} {B : ℝ}
    (hp : ∀ x ∈ P, good x ∧ ‖x‖ ≤ B)
    (h3 : ∀ x ∈ P, InOrder x)
    (ho : ∀ u ∈ U, InOrder u)
    (hu : ∀ u ∈ U, (normForm u).natAbs = 1 ∧ ‖prod u z‖ ≤ B)
    (hn : 3*B < (N:ℝ)) (h : 0 < score N P U z) : Hit z := by
  by_contra hbad
  have hz (u : Quad) (hu' : u ∈ U) (x : Quad) (hx : x ∈ P)
      (y : Quad) (hy : y ∈ P) : reduce N (x+prod u z-y) ≠ 0 := by
    intro he
    have hlt : ‖x+prod u z-y‖ < (N:ℝ) := by
      apply (norm_sub_le _ _).trans_lt
      linarith [(hp x hx).2,(hp y hy).2,(hu u hu').2,norm_add_le x (prod u z)]
    have heq := sub_eq_zero.mp (small_eq_zero hlt he)
    exact hbad (hit_of_edge (hu u hu').1 (hp y hy).1 (hp x hx).1 (ho u hu') (h3 y hy) (h3 x hx) (heq ▸ by abel))
  have he : score N P U z = 0 := by
    rw [score_eq]
    rw [expect_eq_sum_div_card]
    refine div_eq_zero_iff.mpr (Or.inl ?_)
    exact sum_eq_zero fun u h₁ => sum_eq_zero fun x h₂ => sum_eq_zero fun y h₃ =>
      ite_eq_right (hz u h₁ x h₂ y h₃)
  exact (ne_of_gt h) he

theorem hit_box {P U : Finset Quad} {z : Quad} {B : ℕ}
    (hp : P ⊆ countSet 1 0 B)
    (h3 : ∀ x ∈ P, InOrder x)
    (ho : ∀ u ∈ U, InOrder u)
    (hu : ∀ u ∈ U, (normForm u).natAbs = 1 ∧ ‖prod u z‖ ≤ (B:ℝ))
    (hn : 3*B < N) (h : 0 < score N P U z) : Hit z := by
  apply hit_of_score (P := P) (U := U) _ h3 ho hu (by exact_mod_cast hn) h
  intro x hx
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp (hp hx)
  exact ⟨h₂,box_mem.mp h₁⟩

end
end Quartic5.Edge

end

section

/-!
Uniform boundary estimates for the coefficient box.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Supply

theorem cube_card (T : ℕ) : ((box4 T).card:ℝ) = (2*(T:ℝ)+1)^4 := by
  rw [box_card (Nat.cast_nonneg T)]
  simp

theorem cube_subset {U T : ℕ} (h : U ≤ T) : box4 U ⊆ box4 T := by
  intro x hx
  exact box_mem.mpr ((box_mem.mp hx).trans (Nat.cast_le.mpr h))

lemma cube_dif {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) :
    x^4-y^4 ≤ 4*x^3*(x-y) := by
  have hx := hy.trans hxy
  have e : 4*x^3*(x-y)-(x^4-y^4) = (3*x^2+2*x*y+y^2)*(x-y)^2 := by ring
  exact sub_nonneg.mp (e.symm ▸ mul_nonneg (by positivity) (sq_nonneg (x-y)))

lemma cube_loss (T D : ℕ) :
    ((box4 T).card:ℝ) - (box4 ((T-D:ℕ):ℝ)).card ≤ 8 * (2*(T:ℝ)+1)^3 * D := by
  rw [cube_card,cube_card]
  refine (cube_dif (by positivity) (by gcongr; exact Nat.sub_le _ _)).trans ?_
  have hi : (2*(T:ℝ)+1) - (2*((T-D:ℕ):ℝ)+1) ≤ 2*(D:ℝ) := by
    have hs : (T:ℝ) ≤ ((T-D:ℕ):ℝ)+D := by exact_mod_cast show T ≤ T-D+D by omega
    linarith
  apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4 * (2*(T:ℝ)+1)^3)).trans
  exact le_of_eq (by ring)

theorem box_escape (T D : ℕ) (h : Quad) (hh : ‖h‖ ≤ (D:ℝ)) :
    (((box4 T).filter fun x => x+h ∉ box4 T).card:ℝ) ≤ 8 * (2*(T:ℝ)+1)^3 * D := by
  by_cases ht : D ≤ T
  · have hsub : ((box4 T).filter fun x => x+h ∉ box4 T) ⊆
        box4 T \ box4 ((T-D:ℕ):ℝ) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      refine mem_sdiff.mpr ⟨ha, fun he => hb (box_mem.mpr ?_)⟩
      apply (norm_add_le _ _).trans
      have hx' := box_mem.mp he
      rw [Nat.cast_sub ht] at hx'
      linarith
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    rw [card_sdiff_of_subset (cube_subset (Nat.sub_le T D)),
      Nat.cast_sub (card_le_card (cube_subset (Nat.sub_le T D)))]
    exact cube_loss T D
  · refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [cube_card]
    have ht' : T + 1 ≤ D := by omega
    have h1 : (T:ℝ)+1 ≤ D := by exact_mod_cast ht'
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left (show 2*(T:ℝ)+1 ≤ 8*D by
      linarith [Nat.cast_nonneg (α:=ℝ) D]) (show 0 ≤ (2*(T:ℝ)+1)^3 by positivity)]

end Quartic5.Supply

end
end

section

/-!
Coordinate models of the residue rings and reductions from a larger period.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Residue

open Edge Supply Quartic5.Field

abbrev Ring (m : Level) := O ⧸ modulus m

def res (m : Level) : Quad →+ Ring m :=
  (Ideal.Quotient.mk (modulus m)).toAddMonoidHom.comp ofQuad

lemma res_mul (m : Level) (x y : Quad) : res m (prod x y) = res m x * res m y := by
  change Ideal.Quotient.mk (modulus m) (ofQuad (prod x y)) = _
  rw [ofQuad_mul, map_mul]
  rfl

lemma res_onto (m : Level) : Function.Surjective (res m) :=
  Ideal.Quotient.mk_surjective.comp ofQuad_onto

lemma res_eq (m : Level) (x y : Quad) : res m x = res m y ↔ congruent m x y := mod_eq m x y

lemma reduce_eq (N : ℕ) (x y : Quad) : reduce N x = reduce N y ↔ congruent (level N) x y := by
  have h (a b : ℤ) : (a:ZMod N) = b ↔ (N:ℤ) ∣ a-b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  simp only [reduce, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, h, congruent_level]

variable {N : ℕ} {m : Level} [NeZero N]

def lift (v : Grid N) : Quad := (v.1.val, v.2.1.val, v.2.2.1.val, v.2.2.2.val)

theorem lift_eq (v : Grid N) : reduce N (lift v) = v := by
  simp [reduce, lift]

lemma reduce_onto (N : ℕ) [NeZero N] : Function.Surjective (reduce N) :=
  fun v => ⟨lift v, lift_eq v⟩

lemma grid_card (N : ℕ) [NeZero N] : Fintype.card (Grid N) = N^4 := by
  simp only [Grid,Fintype.card_prod,ZMod.card]
  ring

omit [NeZero N] in
lemma descends (h : level N ≤ m) {x y : Quad} (he : reduce N x = reduce N y) :
    res m x = res m y := by
  exact (res_eq _ _ _).mpr (h ((reduce_eq N x y).mp he))

def project (h : level N ≤ m) : Grid N →+ Ring m where
  toFun v := res m (lift v)
  map_zero' := by
    rw [← map_zero (res m)]
    apply descends h
    rw [lift_eq, map_zero]
  map_add' v w := by
    rw [← map_add]
    apply descends h
    rw [lift_eq, map_add, lift_eq, lift_eq]

theorem project_reduce (h : level N ≤ m) (x : Quad) : project h (reduce N x) = res m x :=
  descends h (lift_eq _)

lemma project_comp (h : level N ≤ m) : (project h).comp (reduce N) = res m :=
  AddMonoidHom.ext (project_reduce h)

lemma project_onto (h : level N ≤ m) : Function.Surjective (project h) := by
  intro x
  obtain ⟨v, rfl⟩ := res_onto m x
  exact ⟨reduce N v, project_reduce h v⟩

def equiv (N : ℕ) [NeZero N] : Grid N ≃+ Ring (level N) :=
  AddEquiv.ofBijective (project (show level N ≤ level N from le_rfl)) ⟨by
    intro v w he
    obtain ⟨x, rfl⟩ := reduce_onto N v
    obtain ⟨y, rfl⟩ := reduce_onto N w
    rw [project_reduce, project_reduce] at he
    exact (reduce_eq N x y).mpr ((res_eq _ _ _).mp he), project_onto _⟩

lemma ring_card (m : Level) [NeZero m] : Nat.card (Ring m) = idx m :=
  (Ideal.absNorm_eq_natCard m).symm

lemma finite (m : Level) [NeZero m] : Finite (Ring m) := quot_finite (level_pos m)

lemma scalar_le {m : Level} {N : ℕ} (h : idx m ∣ N) : level N ≤ m :=
  (Ideal.span_singleton_le_iff_mem _).mpr
    (m.mem_of_dvd (Nat.cast_dvd_cast (α := O) h) (Ideal.absNorm_mem m))

end Quartic5.Residue

end
end

section

/-!
Unit symmetries on the actual Cartesian grid.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Residue

open Edge Supply

def multiplyBy {A : Type*} [CommRing A] (u : Aˣ) : A ≃+ A where
  toFun x := (u:A) * x
  invFun x := (↑(u⁻¹):A) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add _ x y

variable (N : ℕ) [NeZero N] {g : Quad}

theorem unitRes (m : Level) (hg : (normForm g).natAbs = 1) : IsUnit (res m g) := by
  apply isUnit_residue
  rw [nval,hg]
  exact Nat.coprime_one_left _

def unitAction (hg : (normForm g).natAbs = 1) : Grid N ≃+ Grid N :=
  ((equiv N).trans (multiplyBy (unitRes (level N) hg).unit)).trans (equiv N).symm

lemma equiv_reduce (x : Quad) : equiv N (reduce N x) = res (level N) x :=
  project_reduce (show level N ≤ level N from le_rfl) x

theorem unitAction_reduce (hg : (normForm g).natAbs = 1) (x : Quad) :
    unitAction N hg (reduce N x) = reduce N (prod g x) := by
  apply (equiv N).injective
  rw [unitAction, AddEquiv.trans_apply, AddEquiv.apply_symm_apply, AddEquiv.trans_apply,
    equiv_reduce,equiv_reduce,res_mul]
  rfl

theorem unitAction_injective (hg : (normForm g).natAbs = 1) (x y : Quad) :
    reduce N (prod g x) = reduce N (prod g y) ↔ reduce N x = reduce N y := by
  rw [← unitAction_reduce N hg, ← unitAction_reduce N hg]
  exact (unitAction N hg).injective.eq_iff

end Quartic5.Residue

end
end
