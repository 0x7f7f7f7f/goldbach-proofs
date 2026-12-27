import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TransferGrid
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RealWindows
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TestProbability
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ChannelTest
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoxAnchor
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Coordinate neighbourhoods of the rational frequencies on the finite grid. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer

variable {N : ℕ}

def near (ξ ρ : Freq N) (r : ℝ) : Prop :=
  ∀ i, ‖ξ (reduce N (axisVec i)) - ρ (reduce N (axisVec i))‖ ≤ r

def major (T : ℕ) (b : ℝ) (Q : ℕ) (ξ : Freq N) : Prop :=
  ∃ ρ : Freq N, addOrderOf ρ ≤ Q ∧ near ξ ρ ((T:ℝ)^b/T)

lemma annihilates_iff (ρ : Freq N) (q : ℕ) :
    addOrderOf ρ ∣ q ↔ ∀ y, ρ (q • y) = 1 := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  constructor
  · intro h y
    simpa only [AddChar.map_nsmul_eq_pow,AddChar.nsmul_apply,AddChar.zero_apply] using DFunLike.congr_fun h y
  · intro h
    ext y
    simpa only [AddChar.map_nsmul_eq_pow,AddChar.nsmul_apply,AddChar.zero_apply] using h y

lemma major_iff [NeZero N] {T Q : ℕ} {b : ℝ} {ξ : Freq N} :
    major T b Q ξ ↔ ∃ q : ℕ, 1 ≤ q ∧ q ≤ Q ∧
      ∃ ρ : Freq N, (∀ y, ρ (q • y) = 1) ∧ near ξ ρ ((T:ℝ)^b/T) := by
  constructor
  · rintro ⟨ρ,hq,hr⟩
    exact ⟨addOrderOf ρ, addOrderOf_pos _, hq, ρ, (annihilates_iff _ _).mp dvd_rfl, hr⟩
  · rintro ⟨q,hq,hQ,ρ,hρ,hr⟩
    exact ⟨ρ, (Nat.le_of_dvd hq ((annihilates_iff ρ q).mpr hρ)).trans hQ, hr⟩

end Quartic5.Sparse

end
end

section

/-! A self-dual presentation of the finite frequency grid. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer

variable {N : ℕ} [NeZero N]

def gridDual (N : ℕ) [NeZero N] : Grid N →+ Freq N where
  toFun x :=
    { toFun := fun y => ZMod.stdAddChar (x.1*y.1 + x.2.1*y.2.1 + x.2.2.1*y.2.2.1 + x.2.2.2*y.2.2.2)
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by
        intro y z
        rw [← AddChar.map_add_eq_mul]
        congr 1
        simp only [Prod.fst_add,Prod.snd_add]
        ring }
  map_zero' := by ext y; simp
  map_add' := by
    intro x z
    ext y
    simp only [AddChar.coe_mk,AddChar.add_apply,← AddChar.map_add_eq_mul,
      Prod.fst_add,Prod.snd_add]
    congr 1
    ring

lemma dual_axis (x : Grid N) (i : Fin 4) :
    gridDual N x (reduce N (axisVec i)) = Fock.step N i x := by
  fin_cases i <;> simp [gridDual, Fock.step, Fock.axis, reduce, axisVec]

lemma near_shift {ξ ρ : Freq N} {r : ℝ} : near ξ ρ r ↔ near (ξ-ρ) 0 r := by
  apply forall_congr'
  intro i
  generalize reduce N (axisVec i) = y
  rw [AddChar.zero_apply,AddChar.sub_apply',div_sub_one (by exact (ρ.val_isUnit y).ne_zero),
    norm_div,AddChar.norm_apply,div_one]

lemma near_move {ξ ρ : Freq N} {r : ℝ} (h : near ξ 0 r) : near (ξ+ρ) ρ r := by
  rwa [near_shift,add_sub_cancel_right]

omit [NeZero N] in
lemma near_sub {ξ ρ ψ : Freq N} {r s : ℝ}
    (hr : near ξ ψ r) (hs : near ρ ψ s) : near ξ ρ (r+s) := by
  intro i
  exact (norm_sub_le_norm_sub_add_norm_sub _ (ψ (reduce N (axisVec i))) _).trans
    (add_le_add (hr i) (by rw [norm_sub_rev]; exact hs i))

lemma short_of_near {x : Grid N} {r : ℝ} (hr : near (gridDual N x) 0 r) :
    ∃ y : Quad, reduce N y = x ∧ ‖y‖ ≤ (N:ℝ)*r/4 := by
  obtain ⟨y,hy,hsmall⟩ := Fock.grid_balanced x
  refine ⟨y,hy,Fock.coord4_le.mpr fun i => ?_⟩
  have h := hr i
  rw [AddChar.zero_apply,dual_axis,← hy] at h
  have hh := (div_le_iff₀ (by exact_mod_cast NeZero.pos N : (0:ℝ) < N)).mp
    ((Fock.step_large i y hsmall).trans h)
  linarith

lemma near_of_short {y : Quad} {r : ℝ} (hr : 8*‖y‖ ≤ (N:ℝ)*r) :
    near (gridDual N (reduce N y)) 0 r := by
  intro i
  rw [dual_axis,AddChar.zero_apply]
  apply (Fock.step_small i y).trans
  rw [div_le_iff₀ (by exact_mod_cast NeZero.pos N : (0:ℝ)<N)]
  nlinarith [Real.pi_lt_four,norm_nonneg y]

theorem dual_inj : Function.Injective (gridDual N) := by
  intro x y h
  have h0 : near (gridDual N (x-y)) 0 0 := by
    rw [map_sub,h,sub_self]
    intro i
    simp
  obtain ⟨v,hv,hs⟩ := short_of_near h0
  have hv0 : v = 0 := norm_le_zero_iff.mp (by simpa using hs)
  exact sub_eq_zero.mp (by rw [← hv,hv0,map_zero])

theorem dual_surj : Function.Surjective (gridDual N) := by
  have h : Fintype.card (Grid N) = Fintype.card (Freq N) := AddChar.card_eq.symm
  exact ((Fintype.bijective_iff_injective_and_card (gridDual N)).mpr ⟨dual_inj,h⟩).2

lemma near_repr {ξ ρ : Freq N} {r : ℝ} (h : near ξ ρ r) :
    ∃ y : Quad, gridDual N (reduce N y) + ρ = ξ ∧ ‖y‖ ≤ (N:ℝ)*r/4 := by
  obtain ⟨x,hx⟩ := dual_surj (ξ-ρ)
  have h0 := near_shift.mp h
  rw [← hx] at h0
  obtain ⟨y,hy,hs⟩ := short_of_near h0
  exact ⟨y, by rw [hy,hx,sub_add_cancel], hs⟩

lemma near_order {ξ : Freq N} {r : ℝ} {q : ℕ}
    (hq : 0 < q) (hk : q • ξ = 0) (hr : (q:ℝ)*r < 4) (hξ : near ξ 0 r) :
    ξ = 0 := by
  obtain ⟨v,hv,hs⟩ := near_repr hξ
  rw [add_zero] at hv
  have hsm : ‖q • v‖ < (N:ℝ) := by
    apply norm_nsmul_le.trans_lt
    calc
      (q:ℝ)*‖v‖ ≤ q*(N*r/4) := by gcongr
      _ = N*(q*r)/4 := by ring
      _ < N := by
        have hh : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
        linarith [mul_lt_mul_of_pos_left hr hh]
  have hz : reduce N (q • v) = 0 := dual_inj (by rw [map_nsmul,map_nsmul,hv,hk,map_zero])
  have he := small_eq_zero hsm hz
  have hv0 : v = 0 := (smul_eq_zero.mp he).resolve_left hq.ne'
  rw [← hv,hv0,map_zero,map_zero]

lemma near_unique {ξ ρ ψ : Freq N} {r : ℝ} {Q : ℕ}
    (hξ : addOrderOf ξ ≤ Q) (hρ : addOrderOf ρ ≤ Q)
    (hr : 0 ≤ r) (hq : (Q:ℝ)^2*r < 2) (h₁ : near ξ ψ r) (h₂ : near ρ ψ r) :
    ξ = ρ := by
  apply sub_eq_zero.mp
  refine near_order (Nat.mul_pos (addOrderOf_pos ξ) (addOrderOf_pos ρ)) ?_ ?_
    (near_shift.mp (near_sub h₁ h₂))
  · rw [smul_sub,mul_comm, mul_smul,addOrderOf_nsmul_eq_zero,smul_zero,
      mul_comm, mul_smul,addOrderOf_nsmul_eq_zero,smul_zero,sub_zero]
  · have hm : ((addOrderOf ξ * addOrderOf ρ : ℕ) : ℝ) ≤ (Q:ℝ)^2 := by
      rw [sq]
      exact_mod_cast Nat.mul_le_mul hξ hρ
    linarith [mul_le_mul_of_nonneg_right hm hr]

end Quartic5.Sparse

end
end

section

/-! Factoring a finite frequency through its additive order. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer

variable {N q : ℕ} [NeZero N]

lemma reduction_multiple {m : ℕ} {x y : Quad} (he : reduce m x = reduce m y) :
    ∃ v : Quad, x-y = m • v := by
  obtain ⟨⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he'⟩⟩ := (Supply.congruent_level _ _ _).mp ((Residue.reduce_eq m x y).mp he)
  refine ⟨(b,c,d,e),?_⟩
  ext <;> simp [hb,hc,hd,he']

omit [NeZero N] in
lemma period_same {ρ : Freq N} (h : addOrderOf ρ ∣ q) {x y : Quad}
    (he : reduce q x = reduce q y) : ρ (reduce N x) = ρ (reduce N y) := by
  obtain ⟨v,hv⟩ := reduction_multiple he
  have hh := (annihilates_iff ρ q).mp h (reduce N v)
  rw [← map_nsmul,← hv,map_sub,AddChar.map_sub_eq_div] at hh
  exact (div_eq_one_iff_eq (ρ.val_isUnit _).ne_zero).mp hh

def factor [NeZero q] (ρ : Freq N) (h : addOrderOf ρ ∣ q) : Freq q where
  toFun y := ρ (reduce N (Residue.lift y))
  map_zero_eq_one' := by
    have he : reduce q (Residue.lift (0 : Grid q)) = reduce q 0 := by rw [Residue.lift_eq,map_zero]
    rw [period_same h he,map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' x y := by
    have he : reduce q (Residue.lift (x+y)) = reduce q (Residue.lift x + Residue.lift y) := by
      rw [map_add,Residue.lift_eq,Residue.lift_eq,Residue.lift_eq]
    rw [period_same h he,map_add,AddChar.map_add_eq_mul]

omit [NeZero N] in
lemma factor_eval [NeZero q] {ρ : Freq N} (h : addOrderOf ρ ∣ q) (v : Quad) :
    factor ρ h (reduce q v) = ρ (reduce N v) :=
  period_same h (Residue.lift_eq _)

lemma factor_order [NeZero q] {ρ : Freq N} (h : addOrderOf ρ ∣ q) :
    addOrderOf (factor ρ h) = addOrderOf ρ := by
  have he (m : ℕ) : addOrderOf (factor ρ h) ∣ m ↔ addOrderOf ρ ∣ m := by
    rw [annihilates_iff,annihilates_iff]
    constructor
    · intro h₁ x
      obtain ⟨y,rfl⟩ := Residue.reduce_onto N x
      simpa only [← map_nsmul,factor_eval] using h₁ (reduce q y)
    · intro h₁ x
      obtain ⟨y,rfl⟩ := Residue.reduce_onto q x
      rw [← map_nsmul,factor_eval,map_nsmul,h₁]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

lemma order_bound (Q : ℕ) :
    #{ρ : Freq N | addOrderOf ρ ≤ Q} ≤ Q.factorial^4 := by
  have : NeZero Q.factorial := ⟨(Nat.factorial_pos Q).ne'⟩
  let S : Finset (Freq N) := {ρ : Freq N | addOrderOf ρ ≤ Q}
  have hρ (ρ : S) : addOrderOf ρ.val ∣ Q.factorial :=
    Nat.dvd_factorial (addOrderOf_pos _) (mem_filter.mp ρ.property).2
  have hinj : Function.Injective (fun ρ : S => factor ρ.val (hρ ρ)) := by
    intro x y hxy
    apply Subtype.ext
    ext z
    obtain ⟨v,rfl⟩ := Residue.reduce_onto N z
    exact (factor_eval (hρ x) v).symm.trans
      ((DFunLike.congr_fun hxy _).trans (factor_eval (hρ y) v))
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe,AddChar.card_eq,Residue.grid_card] at hc
  exact hc

end Quartic5.Sparse

end
end

section

/-! A small power of a character detects a rational centre on the same grid. -/

noncomputable section
open Finset
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer

variable {N : ℕ} [NeZero N]

lemma short_multiple {q : ℕ} (hd : q ∣ N) {x : Grid N} {y : Quad}
    (h : reduce N y = q • x) : ∃ z : Quad, y = q • z := by
  obtain ⟨v,rfl⟩ := Residue.reduce_onto N x
  obtain ⟨w,hw⟩ := reduction_multiple (h.trans (map_nsmul (reduce N) _ v).symm)
  obtain ⟨a,ha⟩ := hd
  rw [ha,mul_smul] at hw
  exact ⟨a • w + v,by rw [smul_add,← hw,sub_add_cancel]⟩

lemma nsmul_norm (q : ℕ) (v : Quad) : ‖q • v‖ = (q:ℝ) * ‖v‖ := by
  simp only [Prod.norm_def,Prod.smul_fst,Prod.smul_snd]
  simp only [Int.norm_eq_abs,nsmul_eq_mul,
    Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast,
    mul_max_of_nonneg _ _ (Nat.cast_nonneg q)]

lemma approximate_order {q : ℕ} {r : ℝ} {ξ : Freq N}
    (hq : 1 ≤ q) (hd : q ∣ N) (h : near (q • ξ) 0 r) :
    ∃ ρ : Freq N, addOrderOf ρ ≤ q ∧ near ξ ρ (2*r) := by
  obtain ⟨y,hy,hs⟩ := near_repr h
  rw [add_zero] at hy
  obtain ⟨x,hx⟩ := dual_surj ξ
  have he : reduce N y = q • x := dual_inj (by rw [map_nsmul,hy,hx])
  obtain ⟨z,rfl⟩ := short_multiple hd he
  rw [nsmul_norm] at hs
  let ρ := ξ - gridDual N (reduce N z)
  have hk : q • ρ = 0 := by
    unfold ρ
    rw [smul_sub,← map_nsmul,← map_nsmul,hy,sub_self]
  refine ⟨ρ,Nat.le_of_dvd hq (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hk),?_⟩
  rw [near_shift,show ξ-ρ = gridDual N (reduce N z) by unfold ρ; abel]
  apply near_of_short
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith [norm_nonneg z]

omit [NeZero N] in
lemma power_near {q : ℕ} {ξ : Freq N} {r : ℝ}
    (h : ∀ i, ‖ξ (reduce N (q • axisVec i)) - 1‖ ≤ r) :
    near (q • ξ) 0 r := by
  intro i
  rw [AddChar.nsmul_apply,AddChar.zero_apply,← AddChar.map_nsmul_eq_pow,← map_nsmul]
  exact h i

end Quartic5.Sparse

end
end

section

/-! Translation pigeonholing in the unit direction.
A large set of differences yields a short and a long return, both in all four coordinates. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer Supply

variable {a b K m N : ℕ} {D : ℝ}

lemma triple_add (u v w : Quad) : prod u (v+w) = prod u v + prod u w := by
  have h := prod_sub u (v+w) w
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma triple_nsmul (x y : Quad) (q : ℕ) : prod x (q • y) = q • prod x y := by
  induction q with
  | zero => simp [prod]
  | succ q ih => rw [succ_nsmul,succ_nsmul,triple_add,ih]

lemma small_axis (i : Fin 4) : ‖axisVec i‖ ≤ 1 := by
  fin_cases i <;> norm_num [axisVec,Prod.norm_def]

lemma small_one : ‖one‖ ≤ 1 := small_axis 0

private lemma ordered_collision {x y : Quad} {i j : ℕ}
    (hij : i < j) (he : x + (i*m) • one = y + (j*m) • one) :
    m ≤ j*m - i*m ∧ x-y = (j*m-i*m) • one := by
  have hs := Nat.mul_le_mul_right m (Nat.succ_le_iff.mpr hij)
  rw [Nat.succ_mul] at hs
  refine ⟨by omega,?_⟩
  have he' : x-y+(i*m) • one = (j*m-i*m) • one + (i*m) • one := by
    rw [← add_smul,Nat.sub_add_cancel (by omega : i*m ≤ j*m)]
    rw [sub_add_eq_add_sub,he,add_sub_cancel_left]
  exact add_right_cancel he'

lemma gap {S : Finset Quad} (hs : S ⊆ box4 (2*(a:ℝ))) (ha : 1 ≤ a)
    (hk : D ≤ (K:ℝ)) (hm : K*m ≤ a) (hbig : 2401*(a:ℝ)^4 < S.card * D) :
    ∃ n : ℕ, m ≤ n ∧ n ≤ K*m ∧ ∃ x ∈ S, ∃ y ∈ S, x-y = n • one := by
  let A := S ×ˢ range (K+1)
  let f (p : Quad × ℕ) := p.1 + (p.2*m) • one
  have hmap (p : Quad × ℕ) (hp : p ∈ A) : f p ∈ box4 (3*(a:ℝ)) := by
    obtain ⟨hx,hi⟩ := mem_product.mp hp
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hl := (Nat.mul_le_mul_right m hi').trans hm
    have he : ‖(p.2*m) • one‖ ≤ (a:ℝ) :=
      norm_nsmul_le.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) small_one).trans
        (Nat.cast_le.mpr hl))
    exact box_mem.mpr ((norm_add_le _ _).trans (by linarith [box_mem.mp (hs hx)]))
  have hcard : (box4 (3*(a:ℝ))).card < A.card := by
    have hv : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hh : ((box4 (3*(a:ℝ))).card:ℝ) ≤ 2401*(a:ℝ)^4 := by
      rw [box_card (by positivity),show 2401*(a:ℝ)^4 = (7*(a:ℝ))^4 by ring]
      have hz : 0 ≤ (⌊3*(a:ℝ)⌋:ℝ) := by exact_mod_cast (Int.floor_nonneg.mpr (by positivity : 0 ≤ 3*(a:ℝ)))
      gcongr
      linarith [Int.floor_le (3*(a:ℝ))]
    have ha' : (S.card : ℝ)*D ≤ A.card := by
      unfold A
      rw [card_product, card_range, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hk.trans (Nat.cast_le.mpr (Nat.le_succ _)))
        (Nat.cast_nonneg _)
    exact_mod_cast (hh.trans_lt (hbig.trans_le ha'))
  obtain ⟨⟨x,i⟩,hxi,⟨y,j⟩,hyj,hne,he⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard hmap
  obtain ⟨hx,hi⟩ := mem_product.mp hxi
  obtain ⟨hy,hj⟩ := mem_product.mp hyj
  have hi' := Nat.mul_le_mul_right m (Nat.le_of_lt_succ (mem_range.mp hi))
  have hj' := Nat.mul_le_mul_right m (Nat.le_of_lt_succ (mem_range.mp hj))
  change x + (i*m) • one = y + (j*m) • one at he
  rcases lt_trichotomy i j with h|rfl|h
  · obtain ⟨hp,hxy⟩ := ordered_collision h he
    exact ⟨_,hp,(Nat.sub_le _ _).trans hj',x,hx,y,hy,hxy⟩
  · exact (hne (Prod.ext (add_right_cancel he) rfl)).elim
  · obtain ⟨hp,hxy⟩ := ordered_collision h he.symm
    exact ⟨_,hp,(Nat.sub_le _ _).trans hi',y,hy,x,hx,hxy⟩

def bad (a b : ℕ) (D : ℝ) (ξ : Freq N) : Finset Quad :=
  (box4 (2*(a:ℝ))).filter fun x =>
    ∀ i, ‖ξ (reduce N (prod x (axisVec i))) - 1‖ ≤ D/b

variable [NeZero N]

lemma diff_norm (ξ : Freq N) (x y : Grid N) :
    ‖ξ (x-y)-1‖ = ‖ξ x - ξ y‖ := by
  rw [AddChar.map_sub_eq_div,div_sub_one (ξ.val_isUnit _).ne_zero,norm_div,
    AddChar.norm_apply,div_one]

lemma bad_gap {ξ : Freq N} {x y : Quad} (hx : x ∈ bad a b D ξ)
    (hy : y ∈ bad a b D ξ) {n : ℕ} (h : x-y = n • one) :
    near (n • ξ) 0 (2*(D/b)) := by
  apply power_near
  intro i
  have he : n • axisVec i = prod x (axisVec i) - prod y (axisVec i) := by
    rw [prod_comm x,prod_comm y,← prod_sub,h,triple_nsmul,prod_comm,one_prod]
  rw [he,map_sub,diff_norm,two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans
    (add_le_add ((mem_filter.mp hx).2 i) (by rw [norm_sub_rev];exact (mem_filter.mp hy).2 i))

lemma returns {ξ : Freq N} (ha : 4*D ≤ a) (hD : 1 ≤ D)
    (h : 2401*(a:ℝ)^4 < (bad a b D ξ).card * D) :
    ∃ q n : ℕ, 1 ≤ q ∧ (q:ℝ) ≤ 2*D ∧ q ≤ a ∧ n ≤ a ∧
      (a:ℝ) ≤ 4*D*n ∧ near (q • ξ) 0 (2*(D/b)) ∧ near (n • ξ) 0 (2*(D/b)) := by
  let k := ⌈D⌉₊
  have hk : D ≤ (k:ℝ) := Nat.le_ceil D
  have hk' : (k:ℝ) ≤ 2*D := by unfold k; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D)]
  have hka : k ≤ a := by exact_mod_cast (show (k:ℝ) ≤ a by linarith)
  have hak : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  have hmap : bad a b D ξ ⊆ box4 (2*(a:ℝ)) := filter_subset _ _
  have h₁ := gap hmap hak hk (show k*1 ≤ a by simpa using hka) h
  obtain ⟨q,hq,hqa,x,hx,y,hy,hxy⟩ := h₁
  have h₂ := gap hmap hak hk (Nat.mul_div_le a k) h
  obtain ⟨n,hn,hna,z,hz,w,hw,hzw⟩ := h₂
  have hkpos : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  have hsmall : q ≤ k := by simpa using hqa
  refine ⟨q,n,hq,(Nat.cast_le.mpr hsmall).trans hk',hsmall.trans hka,hna.trans (Nat.mul_div_le a k),?_,bad_gap hx hy hxy,
    bad_gap hz hw hzw⟩
  have hu := Nat.lt_div_mul_add (a:=a) hkpos
  have hu' : (a:ℝ) < n*k + (k:ℝ) := by
    exact_mod_cast lt_of_lt_of_le hu (Nat.add_le_add_right (Nat.mul_le_mul_right k hn) k)
  nlinarith [mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg n)]

end Quartic5.Sparse

end
end

section

/-! Two simultaneous short returns force a rational approximation. -/
noncomputable section
open Finset
open scoped Classical
namespace Quartic5.Sparse
open Edge Fejer

variable {N q n a b : ℕ} [NeZero N] {D : ℝ} {ξ : Freq N}

lemma two_short_returns {r : ℝ} (hqr : ((n:ℝ)+q)*r < 4)
    (h₁ : near (q • ξ) 0 r) (h₂ : near (n • ξ) 0 r) :
    ∃ y : Quad, gridDual N (reduce N y) = q • ξ ∧
      (n:ℝ)*‖y‖ ≤ q*((N:ℝ)*r/4) := by
  obtain ⟨y,hy,hs⟩ := near_repr h₁
  obtain ⟨z,hz,ht⟩ := near_repr h₂
  rw [add_zero] at hy hz
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hsize : ‖n • y - q • z‖ < (N:ℝ) := by
    apply (norm_sub_le _ _).trans_lt
    rw [nsmul_norm,nsmul_norm]
    calc
      _ ≤ (n:ℝ)*(N*r/4) + q*(N*r/4) := by gcongr
      _ < N := by linarith [mul_lt_mul_of_pos_left hqr hn]
  have he : reduce N (n • y - q • z) = 0 := by
    apply dual_inj
    rw [map_sub,map_nsmul,map_nsmul,map_sub,map_nsmul,map_nsmul,hy,hz,
      smul_comm n q,sub_self,map_zero]
  have hh := sub_eq_zero.mp (small_eq_zero hsize he)
  refine ⟨y,hy,?_⟩
  rw [← nsmul_norm,hh,nsmul_norm]
  exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)

lemma improved_return (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ)) (hD : 0 < D)
    (hsize : 8*a*D ≤ (b:ℝ)) (hq : (q:ℝ) ≤ 2*D)
    (hqa : q ≤ a) (hna : n ≤ a) (hn : (a:ℝ) ≤ 4*D*n)
    (h₁ : near (q • ξ) 0 (2*(D/b))) (h₂ : near (n • ξ) 0 (2*(D/b))) :
    near (q • ξ) 0 (32*D^3/(a*(b:ℝ))) := by
  have hqr : ((n:ℝ)+q)*(2*(D/b)) < 4 := by
    have hv : (n:ℝ)+q ≤ 2*a := by linarith [(Nat.cast_le (α:=ℝ)).mpr hna, (Nat.cast_le (α:=ℝ)).mpr hqa]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 2*(D/b)))
    field_simp
    linarith only [hsize,hb]
  obtain ⟨y,hy,hs⟩ := two_short_returns hqr h₁ h₂
  rw [← hy]
  apply near_of_short
  have he : (a:ℝ)*‖y‖ ≤ 4*D*(2*D*(N*(2*(D/b))/4)) := by
    calc
      _ ≤ (4*D*n)*‖y‖ := by gcongr
      _ = 4*D*(n*‖y‖) := by ring
      _ ≤ 4*D*(q*(N*(2*(D/b))/4)) := by gcongr
      _ ≤ _ := by gcongr
  field_simp at he ⊢
  linarith only [he]

lemma inverse {T : ℕ} {s : ℝ} (ha : 4*D ≤ a) (hD : 1 ≤ D) (hb : 0 < (b:ℝ))
    (hsize : 8*a*D ≤ (b:ℝ)) (hd : T.factorial ∣ N) (hk : 2*D ≤ (T:ℝ))
    (hord : 2*D ≤ (T:ℝ)^s) (hgap : 64*D^3/(a*(b:ℝ)) ≤ (T:ℝ)^s/T)
    (h : 2401*(a:ℝ)^4 < (bad a b D ξ).card * D) :
    major T s ⌊(T:ℝ)^s⌋₊ ξ := by
  obtain ⟨q,n,hq,hq',hqa,hna,hn,h₁,h₂⟩ := returns ha hD h
  have hqt : q ≤ T := by exact_mod_cast hq'.trans hk
  have hqd := (Nat.dvd_factorial hq hqt).trans hd
  have hqa' : q ≤ ⌊(T:ℝ)^s⌋₊ := Nat.le_floor (hq'.trans hord)
  obtain ⟨ρ,hρ,hr⟩ := approximate_order hq hqd
    (improved_return (by linarith) hb (by linarith) hsize hq' hqa hna hn h₁ h₂)
  refine ⟨ρ,hρ.trans hqa',fun i => (hr i).trans (le_trans ?_ hgap)⟩
  exact le_of_eq (by ring)

end Quartic5.Sparse

end
end

section

/-! Bilinear estimates with arbitrary sets of rows and columns. -/
noncomputable section
open Finset
open scoped Classical ComplexConjugate BigOperators
namespace Quartic5.Sparse
open Edge Supply Fejer

variable {N : ℕ} [NeZero N] {α : Type*}

def line (ξ : Freq N) (x : Quad) : AddChar Quad ℂ where
  toFun y := ξ (reduce N (prod x y))
  map_zero_eq_one' := by rw [show prod x 0 = 0 by ext <;> simp [prod],map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' y z := by rw [triple_add,map_add,AddChar.map_add_eq_mul]

omit [NeZero N] in
lemma line_eval (ξ : Freq N) (x y : Quad) : line ξ x y = ξ (reduce N (prod x y)) := rfl

def window (ξ : Freq N) (A : Finset Quad) (y : Quad) : ℂ :=
  ∑ x ∈ A, line ξ x y

def kernel (ξ : Freq N) (Y : Finset α) (f : α → Quad) (x : Quad) : ℂ :=
  ∑ y ∈ Y, line ξ x (f y)

lemma line_norm (ξ : Freq N) (x y : Quad) : ‖line ξ x y‖ = 1 :=
  AddChar.norm_apply ξ _

lemma kernel_norm (ξ : Freq N) (Y : Finset α) (f : α → Quad) (x : Quad) :
    ‖kernel ξ Y f x‖ ≤ Y.card := by
  apply (norm_sum_le _ _).trans
  simp [line_norm]

lemma line_diff (ξ : Freq N) (x z y : Quad) :
    line ξ x y * conj (line ξ z y) = line ξ (x-z) y := by
  simp only [line_eval]
  rw [prod_comm (x-z),prod_sub,prod_comm y x,prod_comm y z,map_sub,
    AddChar.map_sub_eq_div,div_eq_mul_inv,AddChar.inv_apply_eq_conj]

lemma row_estimate (ξ : Freq N) (A : Finset Quad) (Y : Finset α)
    (f : α → Quad) {C : ℝ}
    (h : ∀ x ∈ A, ∑ z ∈ A, ‖kernel ξ Y f (x-z)‖ ≤ C) :
    (∑ y ∈ Y, ‖window ξ A (f y)‖^2) ≤ A.card * C := by
  have he (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ x ∈ A, ∑ z ∈ A, (kernel ξ Y f (x-z)).re := by
      simp only [he,window,map_sum,sum_mul]
      simp only [mul_sum,line_diff,Complex.re_sum,kernel]
      rw [sum_comm]
      refine sum_congr rfl (fun x _ => ?_)
      rw [sum_comm]
    _ ≤ ∑ _x ∈ A, C := sum_le_sum fun x hx =>
      (sum_le_sum fun _ _ => Complex.re_le_norm _).trans (h x hx)
    _ = _ := by rw [sum_const,nsmul_eq_mul]

omit [NeZero N] in
lemma bilinear_sq (ξ : Freq N) (A B : Finset Quad) :
    ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖^2 ≤
      B.card * ∑ y ∈ B, ‖window ξ A y‖^2 := by
  rw [sum_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (f:=fun y => ‖window ξ A y‖))

def signal (A B : Finset Quad) (ξ : Freq N) : ℂ :=
  𝔼 x ∈ A, 𝔼 y ∈ B, ξ (reduce N (prod x y))

omit [NeZero N] in
lemma signal_sum (ξ : Freq N) (A B : Finset Quad) :
    (A.card:ℝ)*B.card*‖signal A B ξ‖ =
      ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖ := by
  have he : (A.card:ℂ)*B.card*signal A B ξ =
      ∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y)) := by
    have hcard (S : Finset Quad) (g : Quad → ℂ) :
        (S.card:ℂ) * (𝔼 x ∈ S, g x) = ∑ x ∈ S, g x := by
      exact card_mul_expect S g
    rw [signal,mul_comm (A.card:ℂ),mul_assoc,hcard,mul_sum]
    exact sum_congr rfl (fun _ _ => hcard _ _)
  rw [← he, norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast]

variable {a b : ℕ} {D : ℝ} {ξ : Freq N}

lemma kernel_small {x : Quad} (hx : x ∈ box4 (2*(a:ℝ))) (h : x ∉ bad a b D ξ)
    (hb : 0 < (b:ℝ)) :
    D * ‖kernel ξ (box4 b) id x‖ ≤ 16 * (2*(b:ℝ)+1)^4 := by
  have hn : ¬∀ i, ‖line ξ x (axisVec i) - 1‖ ≤ D/b :=
    fun h' => h (mem_filter.mpr ⟨hx,h'⟩)
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have hs := Fock.sum_shift (box4 b) (axisVec i) (fun y => (line_norm ξ x y).le)
  simp_rw [AddChar.map_add_eq_mul] at hs
  rw [← sum_mul,← mul_sub_one,norm_mul] at hs
  have hh : ‖∑ y ∈ box4 b, line ξ x y‖ * ‖line ξ x (axisVec i)-1‖ ≤ 16*(2*(b:ℝ)+1)^3 := by
    linarith only [hs,Fock.overlap_le b (small_axis i)]
  calc
    _ ≤ (‖line ξ x (axisVec i)-1‖*b) * ‖kernel ξ (box4 b) id x‖ :=
      mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp hi).le (norm_nonneg _)
    _ = ‖∑ y ∈ box4 b, line ξ x y‖ * ‖line ξ x (axisVec i)-1‖ * b := by
      unfold kernel
      simp only [id_eq]
      ring
    _ ≤ 16*(2*(b:ℝ)+1)^3 * b := mul_le_mul_of_nonneg_right hh hb.le
    _ ≤ _ := by
      rw [show (2*(b:ℝ)+1)^4 = (2*(b:ℝ)+1)^3 * (2*(b:ℝ)+1) by ring,← mul_assoc]
      gcongr
      linarith

end Quartic5.Sparse

end
end

section

/-! The minor arcs for independent semiprime windows. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Supply

variable {N : ℕ} [NeZero N] {a b T : ℕ} {D s : ℝ} {ξ : Freq N} {A B : Finset Quad}

lemma minor_row (hA : A ⊆ box4 a) (hb : 0 < (b:ℝ)) (hD : 0 < D)
    (hs : (bad a b D ξ).card * D ≤ 2401*(a:ℝ)^4) (x : Quad) (hx : x ∈ A) :
    ∑ z ∈ A, ‖kernel ξ (box4 b) id (x-z)‖ ≤
      (2417*(2*(a:ℝ)+1)^4 * (2*(b:ℝ)+1)^4)/D := by
  let W := bad a b D ξ
  have hw : #{z ∈ A | x-z ∈ W} ≤ W.card := by
    refine card_le_card_of_injOn (fun z => x-z)
      (fun _ hz => (mem_filter.mp hz).2) ?_
    exact fun y _ z _ h => sub_right_injective h
  have h1 : (#{z ∈ A | x-z ∈ W} : ℝ)*D ≤ 2401*(a:ℝ)^4 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hD.le).trans hs
  have ha : (A.card:ℝ) ≤ (2*(a:ℝ)+1)^4 :=
    (Nat.cast_le.mpr (card_le_card hA)).trans_eq (Fock.box_card_nat a)
  have hc : (a:ℝ)^4 ≤ (2*(a:ℝ)+1)^4 := by gcongr; linarith
  rw [le_div_iff₀ hD,mul_comm _ D,mul_sum]
  calc
    _ ≤ ∑ z ∈ A, ((if x-z ∈ W then D else 0)+16) * (2*(b:ℝ)+1)^4 := by
      refine sum_le_sum fun z hz => ?_
      by_cases he : x-z ∈ W
      · rw [ite_eq_left he]
        have hh := kernel_norm ξ (box4 b) id (x-z)
        rw [Fock.box_card_nat] at hh
        gcongr
        linarith
      · rw [ite_eq_right he,zero_add]
        apply kernel_small (a:=a) _ he hb
        exact box_mem.mpr ((norm_sub_le x z).trans (by
          linarith [box_mem.mp (hA hx),box_mem.mp (hA hz)]))
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
        sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [h1,ha,hc]

omit [NeZero N] in
lemma normalized_square {Z : ℝ}
    (h : ‖∑ x ∈ A, ∑ y ∈ B, ξ (reduce N (prod x y))‖^2 ≤
      B.card * (A.card * Z)) (hZ : 0 ≤ Z) :
    (A.card:ℝ) * B.card * ‖signal A B ξ‖^2 ≤ Z := by
  by_cases hz : (A.card:ℝ) * B.card = 0
  · simpa only [hz,zero_mul] using hZ
  rw [← signal_sum] at h
  refine (mul_le_mul_iff_right₀ (lt_of_le_of_ne (by positivity) (Ne.symm hz))).mp ?_
  convert h using 1 <;> ring

lemma minor_signal (hA : A ⊆ box4 a) (hB : B ⊆ box4 b)
    (ha : 4*D ≤ a) (hD : 1 ≤ D) (hb : 0 < (b:ℝ))
    (hsize : 8*a*D ≤ (b:ℝ)) (hd : T.factorial ∣ N) (hk : 2*D ≤ (T:ℝ))
    (hord : 2*D ≤ (T:ℝ)^s) (hgap : 64*D^3/(a*(b:ℝ)) ≤ (T:ℝ)^s/T)
    (hξ : ¬ major T s ⌊(T:ℝ)^s⌋₊ ξ) :
    (A.card:ℝ) * B.card * ‖signal A B ξ‖^2 ≤
      2417*(2*(a:ℝ)+1)^4 * (2*(b:ℝ)+1)^4 / D := by
  have hs : (bad a b D ξ).card * D ≤ 2401*(a:ℝ)^4 :=
    le_of_not_gt (fun h => hξ (inverse ha hD hb hsize hd hk hord hgap h))
  have hD' : 0 < D := by linarith
  refine normalized_square ((bilinear_sq ..).trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => sq_nonneg _)).trans
    (row_estimate ξ A (box4 b) id (minor_row hA hb hD' hs))

end Quartic5.Sparse

end
end

section

/-! The powers used in the two bilinear ranges. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators Topology
namespace Quartic5.Sparse
open Edge Supply

variable {t C s v : ℝ} {T : ℕ} {A B : Finset Quad}

lemma later_power (K : ℝ) {p q : ℝ} (hp : p < q) :
    ∀ᶠ T : ℕ in atTop, K*(T:ℝ)^p ≤ (T:ℝ)^q := by
  have hh := ((tendsto_rpow_atTop (sub_pos.mpr hp)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop K)
  filter_upwards [hh,eventually_gt_atTop 0] with T h ht
  change K ≤ (T:ℝ)^(q-p) at h
  rw [rpow_sub (by positivity : 0 < (T:ℝ))] at h
  exact (le_div_iff₀ (by positivity)).mp h

lemma eventually_log_sq {p : ℝ} (K : ℝ) (hp : 0 < p) (hv : 0 < v) :
    ∀ᶠ T : ℕ in atTop, K * (log T)^2 ≤ v*(T:ℝ)^p := by
  have hh := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) hp).const_mul_left K).bound hv
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh] with T h
  change ‖K * (log T)^(2:ℝ)‖ ≤ v*‖(T:ℝ)^p‖ at h
  rw [rpow_two,Real.norm_of_nonneg (by positivity : 0 ≤ (T:ℝ)^p),Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

lemma mass_scale (hT : 0 < T) (p : ℝ) :
    (T:ℝ)^4 * (T:ℝ)^(-4+p) = (T:ℝ)^p := by
  rw [← rpow_natCast,← rpow_add (by positivity : 0 < (T:ℝ))]
  congr 1
  norm_num

structure Sample (T : ℕ) (C d : ℝ) (P : Finset Quad) : Prop where
  small : ∀ x ∈ P, ‖x‖ ≤ C*d
  prime : ∀ x ∈ P, good x ∧ (T:ℝ) ^ (0.1:ℝ) < (normForm x).natAbs
  dense : d^4 ≤ C*log T*P.card
  large : (T:ℝ) ^ (0.405:ℝ) ≤ d

lemma Pair.unpack (hT : 1 ≤ (T:ℝ)) (h : Pair t C T A B) :
    ∃ a b : ℝ, a*b=T ∧ a ≤ (T:ℝ)^(0.435:ℝ) ∧ (T:ℝ)^(0.565:ℝ) ≤ b ∧
      Sample T C a A ∧ Sample T C b B ∧ (∀ x∈A, ∀ i, 0.9*a ≤ ‖Semi.pointsAt (Semi.coeff x) i‖) := by
  obtain ⟨a,b,ha,hb,he,hl,hu,hA,hB,hc,hd⟩ := h
  have hb' : (T:ℝ)^(0.565:ℝ) ≤ b := by
    apply (mul_le_mul_iff_right₀ ha).mp
    calc
      _ ≤ (T:ℝ)^(0.435:ℝ)*(T:ℝ)^(0.565:ℝ) := by gcongr
      _ = a*b := by
        rw [← rpow_add (by linarith : 0 < (T:ℝ)),he]
        norm_num
  exact ⟨a,b,he,hu,hb',⟨fun x hx => (hA x hx).1,fun x hx =>
    ⟨(hA x hx).2.1,(hA x hx).2.2.1⟩,hc,hl⟩,⟨fun y hy => (hB y hy).1,
      fun y hy => (hB y hy).2,hd,(rpow_le_rpow_of_exponent_le hT (by norm_num :
        (0.405:ℝ) ≤ 0.565)).trans hb'⟩,fun x hx => (hA x hx).2.2.2⟩

variable {d : ℝ} {P : Finset Quad}

lemma Sample.one_le (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : 1 ≤ d :=
  (one_le_rpow hT (by norm_num : (0:ℝ) ≤ 0.405)).trans h.large

lemma Sample.pos (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : 0 < d :=
  zero_lt_one.trans_le (h.one_le hT)

lemma Sample.card_pos (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) : (0:ℝ) < P.card := by
  have hp := (pow_pos (h.pos hT) 4).trans_le h.dense
  by_contra! he
  rw [le_antisymm he (Nat.cast_nonneg _),mul_zero] at hp
  exact lt_irrefl _ hp

def rad (C d : ℝ) : ℕ := ⌈(C+1)*d⌉₊

lemma Sample.rad_bounds (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) (hC : 0 < C) :
    d ≤ (rad C d:ℝ) ∧ (rad C d:ℝ) ≤ (C+2)*d ∧ P ⊆ box4 (rad C d) := by
  have hd := h.one_le hT
  have hp : 0 < d := by linarith
  have hc := Nat.le_ceil ((C+1)*d)
  have he := Nat.ceil_lt_add_one (show 0 ≤ (C+1)*d by positivity)
  unfold rad
  refine ⟨by nlinarith,by linarith,fun x hx => box_mem.mpr ((h.small x hx).trans ?_)⟩
  linarith

def densityCost (C : ℝ) := (2*C+5)^4 * C

lemma Sample.rad_volume (h : Sample T C d P) (hT : 1 ≤ (T:ℝ)) (hC : 0 < C) :
    (2*(rad C d:ℝ)+1)^4 ≤ densityCost C * log T * P.card := by
  have hh := (h.rad_bounds hT hC).2.1
  calc
    _ ≤ ((2*C+5)*d)^4 := by gcongr; linarith [h.one_le hT]
    _ = (2*C+5)^4*d^4 := mul_pow _ _ _
    _ ≤ (2*C+5)^4 * (C*log T*P.card) := by have := h.dense; gcongr
    _ = _ := by unfold densityCost; ring

def minorCost (C : ℝ) := 2417*(densityCost C)^2

lemma minor_parameters (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100) :
    ∀ᶠ T : ℕ in atTop, ∀ a b : ℝ, a*b=T →
    a ≤ (T:ℝ)^(0.435:ℝ) → (T:ℝ)^(0.565:ℝ) ≤ b →
    (T:ℝ)^(0.405:ℝ) ≤ a → ∀ m n : ℕ, a ≤ m → (m:ℝ) ≤ (C+2)*a → b ≤ n →
    let D := (T:ℝ)^(s/10)
    4*D ≤ m ∧ 1 ≤ D ∧ (0:ℝ) < n ∧ 8*m*D ≤ (n:ℝ) ∧ 2*D ≤ (T:ℝ) ∧
      2*D ≤ (T:ℝ)^s ∧ 64*D^3/(m*(n:ℝ)) ≤ (T:ℝ)^s/T := by
  filter_upwards [eventually_gt_atTop 1,
    later_power 4 (show s/10 < 0.405 by linarith),
    later_power 2 (show s/10 < s by linarith),
    later_power 64 (show s/10 * (3:ℝ) < s by linarith),
    later_power (8*(C+2)) (show 0.435 + s/10 < 0.565 by linarith)] with T ht h₁ h₂ h₃ h₄
  intro a b hab haa hbb hla m n ham hma hbn D
  have ht' : (1:ℝ) < T := by exact_mod_cast ht
  have ht₀ : (0:ℝ) < T := by linarith
  have ha : 0 < a := (rpow_pos_of_pos ht₀ _).trans_le hla
  have hb : 0 < b := (rpow_pos_of_pos ht₀ _).trans_le hbb
  have hmn : (T:ℝ) ≤ m*(n:ℝ) := hab ▸ mul_le_mul ham hbn hb.le (by positivity)
  refine ⟨h₁.trans (hla.trans ham),one_le_rpow ht'.le (by positivity),hb.trans_le hbn,
    ?_,h₂.trans ((rpow_le_rpow_of_exponent_le ht'.le (show s ≤ 1 by linarith)).trans_eq
      (rpow_one _)),h₂,?_⟩
  · rw [rpow_add ht₀] at h₄
    calc
      _ ≤ 8*((C+2)*(T:ℝ)^(0.435:ℝ))*D := by unfold D; gcongr; exact hma.trans (by gcongr)
      _ = 8*(C+2)*((T:ℝ)^(0.435:ℝ)*D) := by ring
      _ ≤ _ := h₄.trans (hbb.trans hbn)
  · rw [rpow_mul ht₀.le,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at h₃
    exact div_le_div₀ (by positivity) h₃ ht₀ hmn

end Quartic5.Sparse

end
end

section

/-! Uniform power saving on the complement of the arcs of denominator at most T^s. -/

noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Supply

variable {t C s v : ℝ} {T N : ℕ} [NeZero N] {A B : Finset Quad}

theorem off_arcs (t : ℝ) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N →
      ∀ A B, Pair t C T A B → ∀ ξ : Freq N, ¬ major T s ⌊(T:ℝ)^s⌋₊ ξ →
        ‖signal A B ξ‖^2 ≤ minorCost C * (log T)^2 / (T:ℝ)^(s/10) := by
  filter_upwards [minor_parameters hC hs hs',eventually_gt_atTop 1] with T hm ht
  intro N hn hd A B hAB ξ hξ
  have hT : 1 ≤ (T:ℝ) := by exact_mod_cast ht.le
  have hlog : 0 < log T := log_pos (by exact_mod_cast ht)
  obtain ⟨a,b,he,haa,hbb,hA,hB,_⟩ := hAB.unpack hT
  obtain ⟨ha,hma,hxa⟩ := hA.rad_bounds hT hC
  obtain ⟨hb,_,hxb⟩ := hB.rad_bounds hT hC
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hm a b he haa hbb hA.large _ _ ha hma hb
  have hu := minor_signal hxa hxb h₁ h₂ h₃ h₄ hd h₅ h₆ h₇ hξ
  refine (mul_le_mul_iff_right₀ (mul_pos (hA.card_pos hT) (hB.card_pos hT))).mp ?_
  refine hu.trans ?_
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ 2417*(densityCost C * log T * A.card) * (densityCost C * log T * B.card) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hA.rad_volume hT hC) (by norm_num))
        (hB.rad_volume hT hC) (by positivity) (by unfold densityCost; positivity)
    _ = _ := by unfold minorCost; ring

def volume (E : Finset (Freq N)) : ℝ := 𝔼 ξ : Freq N, if ξ ∈ E then (1:ℝ) else 0

def energy (T : ℕ) (U : Finset (Freq N)) (f : Freq N → ℂ) : ℝ :=
  (T:ℝ)^4 * (𝔼 ξ : Freq N, if ξ ∈ U then ‖f ξ‖^2 else 0)

def tail (E : Finset (Freq N)) (T : ℕ) (s : ℝ) (Q : ℕ) :=
  E.filter (fun ξ => ¬ major T s Q ξ)

lemma energy_sup (T : ℕ) {E U : Finset (Freq N)} (hsub : U ⊆ E) {K : ℝ}
    (hK : 0 ≤ K) {f : Freq N → ℂ} (hf : ∀ ξ ∈ U, ‖f ξ‖^2 ≤ K) :
    energy T U f ≤ (T:ℝ)^4 * volume E * K := by
  rw [energy,volume,mul_assoc,expect_mul]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  by_cases hξ : ξ ∈ U
  · simp only [ite_eq_left hξ,ite_eq_left (hsub hξ),one_mul,hf ξ hξ]
  · by_cases he : ξ ∈ E <;> simp [hξ,he,hK]

theorem minor_limit (t : ℝ) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/100)
    (hv : 0 < v) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], T.factorial ∣ N →
      ∀ E : Finset (Freq N), volume E ≤ (T:ℝ)^(-4+s/100) →
      ∀ A B, Pair t C T A B →
        energy T (tail E T s ⌊(T:ℝ)^s⌋₊) (signal A B) ≤ v := by
  filter_upwards [off_arcs t hC hs hs',
    eventually_log_sq (minorCost C) (show 0 < s/10-s/100 by linarith) hv,
    eventually_gt_atTop 1] with T hu hlog ht
  intro N hn hd E hE A B hAB
  have ht' : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hK : 0 ≤ minorCost C * (log T)^2 / (T:ℝ)^(s/10) := by unfold minorCost; positivity
  refine (energy_sup T (filter_subset _ _) hK (f:=signal A B)
    (fun ξ hξ => hu N hd A B hAB ξ (mem_filter.mp hξ).2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by positivity)) hK).trans ?_
  rw [mass_scale (by omega)]
  rw [rpow_sub ht'] at hlog
  apply le_trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlog (by positivity : 0 ≤ (T:ℝ)^(s/10))) (by positivity))
  exact le_of_eq (by field_simp)

end Quartic5.Sparse

end
end

section

/-! The contribution of all frequencies outside the bounded-denominator arcs. -/
noncomputable section
open Finset Filter
open scoped Classical BigOperators
namespace Quartic5.Sparse
open Edge Fejer

def Saturated (t η τ : ℝ) (z : Quad) {m N T : ℕ} [NeZero m] [NeZero N]
    (j : Orders.Label m) (E : Finset (Freq N)) : Prop :=
  ∀ ξ ∈ E, 1-2*τ ≤ ‖Cell.adjusted z (poolLabel (Orders.labelMap m)) (pool3 t η T) ξ j‖

def Goal (t : ℝ) : Prop :=
  ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ {s τ η C δ : ℝ} {z : Quad} {m : ℕ} [NeZero m],
    0 < s → s ≤ 1/10^6 → 0 < τ → τ ≤ τ₀ → regular η → η ≤ τ/100 →
    0 < C → 0 < δ → z ≠ 0 →
    ∃ Q₀ : ℕ, ∀ Q : ℕ, Q₀ ≤ Q → ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ (j : Orders.Label m) (E : Finset (Freq N)),
        volume E ≤ (T:ℝ)^(-4+s/100) → Saturated (T:=T) t η τ z j E →
        ∀ A B : Finset Quad, Pair t C T A B →
          energy T (tail E T s Q) (signal A B) ≤ δ

end Quartic5.Sparse

end
end

section

/-!
The uniform class measure has negligible energy off the small-denominator arcs.
Average along each of the four coordinate lines, with step M. Away from
these arcs one of the four averages has small absolute value, and the
physical costs of all four translations are controlled by the box boundary.
-/
open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Sparse
open Edge Supply Fejer

variable {N M T Q L : ℕ} [NeZero N] {b : ℝ}

private def pointsOn (M L : ℕ) (i : Fin 4) :=
  (range L).image fun j => j • (M • axisVec i)

private lemma axis_length (i : Fin 4) : ‖axisVec i‖ = 1 := by
  fin_cases i <;> norm_num [axisVec,Prod.norm_def]

private lemma points_average [NeZero M] (i : Fin 4) (L : ℕ) (ξ : Freq N)
    (hh : 4 ≤ (L:ℝ) * ‖ξ (reduce N (M • axisVec i))-1‖) :
    averaging (pointsOn M L i) ξ ≤ 1/4 := by
  let z := ξ (reduce N (M • axisVec i))
  have hM : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hi : Function.Injective (fun j : ℕ => j • (M • axisVec i)) := by
    intro j k he
    have h := congrArg norm he
    simp only [nsmul_norm,axis_length,mul_one] at h
    exact_mod_cast mul_right_cancel₀ hM.ne' h
  have hz : ‖z‖ = 1 := AddChar.norm_apply _ _
  have hp : 0 < ‖z-1‖ := by
    by_contra! h
    linarith only [hh,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) L) h]
  have hL : 0 < L := by by_contra! h; norm_num [Nat.eq_zero_of_le_zero h] at hh
  have hb : ‖∑ j ∈ range L, z^j‖ ≤ (1/2:ℝ)*L := by
    apply le_of_mul_le_mul_right _ hp
    rw [← norm_mul,geom_sum_mul]
    have hu := norm_sub_le (z^L) 1
    rw [norm_pow,hz,one_pow,show ‖(1:ℂ)‖ = 1 by simp] at hu
    change 4 ≤ (L:ℝ)*‖z-1‖ at hh
    linarith only [hh,hu]
  rw [averaging,pointsOn,expect_image hi.injOn,expect_eq_sum_div_card,card_range,norm_div,
    Complex.norm_natCast]
  have he (j : ℕ) : ξ (reduce N (j • M • axisVec i)) = z^j := by
    rw [map_nsmul,AddChar.map_nsmul_eq_pow]
  simp only [he]
  refine le_trans (pow_le_pow_left₀ (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (L:ℝ))).mpr hb) 2) ?_
  norm_num

private def axisLength (T : ℕ) (b : ℝ) := ⌈8*(T:ℝ)/(T:ℝ)^b⌉₊

private lemma points_some (hT : 0 < T) (M : ℕ) (b : ℝ) (i : Fin 4) :
    (pointsOn M (axisLength T b) i).Nonempty :=
  (nonempty_range_iff.mpr (Nat.ceil_pos.mpr (by positivity)).ne').image _

private lemma points_common (M : Level) (L : ℕ) (i : Fin 4) {x : Quad} (hx : x ∈ pointsOn (idx M) L i) :
    Residue.res M x = 0 := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hx
  rw [map_nsmul,map_nsmul,res_period,smul_zero]

private lemma points_radius (hT : 0 < T) (hM : 16*(M:ℝ) ≤ (T:ℝ)^(b/2))
    (i : Fin 4) {x : Quad} (hx : x ∈ pointsOn M (axisLength T b) i) :
    ‖x‖ ≤ (Supply.pad (b/4) T:ℝ)/2 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hs := (Nat.lt_ceil.mp (mem_range.mp hj)).le
  have ht : 0 < (T:ℝ) := by positivity
  rw [nsmul_norm,nsmul_norm,axis_length,mul_one]
  refine le_trans (mul_le_mul_of_nonneg_right hs (by positivity)) ?_
  rw [Supply.pad]
  refine le_trans ?_ (div_le_div_of_nonneg_right (Nat.le_ceil _) (by norm_num))
  rw [show (1:ℝ)-2*(b/4)=1-b/2 by ring, rpow_sub ht, rpow_one]
  have he : (T:ℝ)^b = (T:ℝ)^(b/2) * (T:ℝ)^(b/2) := by
    rw [← rpow_add ht,add_halves]
  rw [he]
  field_simp
  linarith

private lemma outside_average [NeZero M] (hT : 0 < T) (hd : M ∣ N) (hQ : M ≤ Q)
    {ξ : Freq N} (hξ : ¬ major T b Q ξ) :
    ∃ i : Fin 4, averaging (pointsOn M (axisLength T b) i) ξ ≤ 1/4 := by
  have hh : ∃ i, ((T:ℝ)^b/T)/2 < ‖ξ (reduce N (M • axisVec i))-1‖ := by
    by_contra! h
    obtain ⟨ρ,hρ,hn⟩ := approximate_order (NeZero.pos M) hd (power_near h)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hn
    exact hξ ⟨ρ,hρ.trans hQ,hn⟩
  obtain ⟨i,hi⟩ := hh
  refine ⟨i,points_average i _ ξ ?_⟩
  have hL : 8*(T:ℝ)/(T:ℝ)^b ≤ (axisLength T b:ℝ) := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul hL hi.le (by positivity) (by positivity))
  field_simp
  norm_num


private lemma axis_tail [NeZero M] (hT : 0 < T) (hd : M ∣ N) (hQ : M ≤ Q)
    (J : Freq N → ℂ) :
    (𝔼 ξ, if major T b Q ξ then (0:ℝ) else ‖J ξ‖^2) ≤
      ∑ i : Fin 4, 2 * Balance.miss (averaging (pointsOn M (axisLength T b) i)) J := by
  simp only [Balance.miss,mul_expect,← expect_sum_comm]
  refine expect_le_expect fun ξ _ => ?_
  split
  · exact sum_nonneg fun _ _ => by positivity
  rename_i hξ
  obtain ⟨i,hi⟩ := outside_average hT hd hQ hξ
  refine le_trans ?_ (single_le_sum (fun _ _ => by positivity) (mem_univ i))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _)
    (by nlinarith only [hi,sq_nonneg (1/4 - averaging (pointsOn M (axisLength T b) i) ξ)])

theorem box_tail (M : Level) [NeZero M] {b δ : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (Q : ℕ) (hQ : idx M ≤ Q) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T<N → T.factorial ∣ N →
      ∀ x : Residue.Ring M,
      (𝔼 ξ : Freq N, if major T b Q ξ then (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤
        δ * share M T := by
  have htend := (tendsto_rpow_atTop (half_pos hb)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hη : 0 < b/4 := by positivity
  filter_upwards [htend.eventually (eventually_ge_atTop (16*(idx M:ℝ))),
    pad_relative hη M (show 0 < δ/8 by positivity),eventually_ge_atTop (idx M)] with T hM hpad hT
  intro N _ hN hd x
  have ht := (idx_pos (level_pos M)).trans_le hT
  have hv := (Nat.dvd_factorial (idx_pos (level_pos M)) hT).trans hd
  refine (axis_tail ht hv hQ (Edge.wave (N:=N) (bulk M T x))).trans ?_
  have hcost (i : Fin 4) : Balance.miss
      (averaging (N:=N) (pointsOn (idx M) (axisLength T b) i)) (Edge.wave (bulk M T x)) ≤
      δ/8 * share M T := by
    refine le_trans (adjust_miss (points_some ht (idx M) b i) hN x ht (pad_le hη ht) ?_ ?_) hpad
    · intro v hv w hw
      exact (norm_sub_le v w).trans
        (by linarith only [points_radius ht hM i hv,points_radius ht hM i hw])
    · intro v hv w hw
      rw [points_common M _ _ hv,points_common M _ _ hw]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcost i) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring)

end Quartic5.Sparse

end
end
