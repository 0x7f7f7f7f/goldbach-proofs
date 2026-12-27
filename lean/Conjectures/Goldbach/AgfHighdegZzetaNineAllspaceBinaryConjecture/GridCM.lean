import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BoxCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section
namespace NineCM.Edge

open Finset Supply
open scoped Classical ComplexConjugate BigOperators
noncomputable section


abbrev Grid (N : ℕ) := Cubic81.Edge.Grid N × Cubic81.Edge.Grid N

def reduce (N : ℕ) : Triple →+ Grid N :=
  (Cubic81.Edge.reduce N).prodMap (Cubic81.Edge.reduce N)

lemma small_eq_zero {N : ℕ} {x : Triple} (hx : ‖x‖ < (N : ℝ)) (he : reduce N x = 0) :
    x = 0 := by
  rw [Prod.norm_def,max_lt_iff] at hx
  exact Prod.ext (Cubic81.Edge.small_eq_zero hx.1 (congrArg Prod.fst he))
    (Cubic81.Edge.small_eq_zero hx.2 (congrArg Prod.snd he))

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

theorem hit_box {P U : Finset Triple} {z : Triple} {B : ℕ}
    (hp : P ⊆ countSet 1 0 B)
    (hu : ∀ u ∈ U, (normForm u).natAbs = 1 ∧ ‖prod u z‖ ≤ (B:ℝ))
    (hn : 3*B < N) (h : 0 < score N P U z) : Hit z := by
  apply hit_of_score (P := P) (U := U) _ hu (by exact_mod_cast hn) h
  intro x hx
  obtain ⟨h₁,h₂,_⟩ := mem_filter.mp (hp hx)
  exact ⟨h₂,box_mem.mp h₁⟩

end
end NineCM.Edge

end
section

/-!
Coordinate models of the residue rings and reductions from a larger period.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Residue

open Edge Supply NineCM.Field

abbrev Ring (m : ℕ) := O ⧸ modulus m

def res (m : ℕ) : Triple →+ Ring m :=
  (Ideal.Quotient.mk (modulus m)).toAddMonoidHom.comp ofTriple

lemma res_mul (m : ℕ) (x y : Triple) : res m (prod x y) = res m x * res m y := by
  change Ideal.Quotient.mk (modulus m) (ofTriple (prod x y)) = _
  rw [ofTriple_mul, map_mul]
  rfl

lemma res_onto (m : ℕ) : Function.Surjective (res m) :=
  Ideal.Quotient.mk_surjective.comp ofTriple_onto

lemma res_eq (m : ℕ) (x y : Triple) : res m x = res m y ↔ congruent m x y := mod_eq m x y

lemma reduce_eq (N : ℕ) (x y : Triple) : reduce N x = reduce N y ↔ congruent N x y := by

  change (Cubic81.Edge.reduce N x.1,Cubic81.Edge.reduce N x.2) =
    (Cubic81.Edge.reduce N y.1,Cubic81.Edge.reduce N y.2) ↔ _
  rw [Prod.mk.injEq,Cubic81.Residue.reduce_eq,Cubic81.Residue.reduce_eq]
  rfl

variable {N m : ℕ} [NeZero N]

def lift (v : Grid N) : Triple := (Cubic81.Residue.lift v.1,Cubic81.Residue.lift v.2)

theorem lift_eq (v : Grid N) : reduce N (lift v) = v :=
  Prod.ext (Cubic81.Residue.lift_eq v.1) (Cubic81.Residue.lift_eq v.2)

lemma reduce_onto (N : ℕ) [NeZero N] : Function.Surjective (reduce N) :=
  fun v => ⟨lift v, lift_eq v⟩

lemma grid_card (N : ℕ) [NeZero N] : Fintype.card (Grid N) = N^6 := by
  simp only [Grid,Cubic81.Edge.Grid,Fintype.card_prod,ZMod.card]
  ring

omit [NeZero N] in
lemma descends (h : m ∣ N) {x y : Triple} (he : reduce N x = reduce N y) :
    res m x = res m y := by

  obtain ⟨⟨a,b,c⟩,d,e,f⟩ := (reduce_eq N x y).mp he
  have hd : (m:ℤ) ∣ (N:ℤ) := by exact_mod_cast h
  exact (res_eq _ _ _).mpr ⟨⟨hd.trans a,hd.trans b,hd.trans c⟩,hd.trans d,hd.trans e,hd.trans f⟩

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

lemma ring_card (N : ℕ) [NeZero N] : Nat.card (Ring N) = N ^ 6 := by
  rw [Nat.card_congr (equiv N).symm.toEquiv]
  exact (Nat.card_eq_fintype_card).trans (grid_card N)

lemma finite (N : ℕ) [NeZero N] : Finite (Ring N) :=
  Finite.of_equiv (Grid N) (equiv N).toEquiv

end NineCM.Residue

end
end

section

/-!
Unit symmetries on the actual Cartesian grid.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace NineCM.Residue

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
  apply isUnit_residue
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

end NineCM.Residue

end
end
