import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.PairLaw
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SparseOuter

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SparseOuter in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Coordinate neighbourhoods of the rational frequencies on the finite grid. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace NineCM.Sparse
open Edge Fejer Band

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

end NineCM.Sparse

end
end

section

/-! A self-dual presentation of the finite frequency grid. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace NineCM.Sparse
open Edge Fejer Band

variable {N : ℕ} [NeZero N]

def gridDual (N : ℕ) [NeZero N] : Grid N →+ Freq N where
  toFun x := ((Cubic81.Sparse.gridDual N x.1).compAddMonoidHom (AddMonoidHom.fst _ _)) +
    ((Cubic81.Sparse.gridDual N x.2).compAddMonoidHom (AddMonoidHom.snd _ _))
  map_zero' := by ext y; simp
  map_add' := by
    intro x z
    ext y
    simp only [Prod.fst_add,Prod.snd_add,map_add,AddChar.add_apply,
      AddChar.compAddMonoidHom_apply]
    ring

private theorem dual_l (x : Grid N) (i : Fin 3) :
    gridDual N x (reduce N (Cubic81.Fejer.axisVec i,0)) =
      Cubic81.Sparse.gridDual N x.1 (Cubic81.Edge.reduce N (Cubic81.Fejer.axisVec i)) := by
  change _ * Cubic81.Sparse.gridDual N x.2 (Cubic81.Edge.reduce N 0) = _
  rw [map_zero,AddChar.map_zero_eq_one,mul_one]
  rfl

private theorem dual_r (x : Grid N) (i : Fin 3) :
    gridDual N x (reduce N (0,Cubic81.Fejer.axisVec i)) =
      Cubic81.Sparse.gridDual N x.2 (Cubic81.Edge.reduce N (Cubic81.Fejer.axisVec i)) := by
  change Cubic81.Sparse.gridDual N x.1 (Cubic81.Edge.reduce N 0) * _ = _
  rw [map_zero,AddChar.map_zero_eq_one,one_mul]
  rfl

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
    ∃ y : Triple, reduce N y = x ∧ ‖y‖ ≤ (N:ℝ)*r/4 := by
  have hl : Cubic81.Sparse.near (Cubic81.Sparse.gridDual N x.1) 0 r := by
    intro i
    rw [AddChar.zero_apply,← dual_l x]
    have h := hr (Fin.castAdd 3 i)
    rw [AddChar.zero_apply] at h
    fin_cases i <;> exact h
  have hu : Cubic81.Sparse.near (Cubic81.Sparse.gridDual N x.2) 0 r := by
    intro i
    rw [AddChar.zero_apply,← dual_r x]
    have h := hr (Fin.natAdd 3 i)
    rw [AddChar.zero_apply] at h
    fin_cases i <;> exact h
  obtain ⟨a,ha,ha'⟩ := Cubic81.Sparse.short_of_near hl
  obtain ⟨b,hb,hb'⟩ := Cubic81.Sparse.short_of_near hu
  exact ⟨(a,b),Prod.ext ha hb,max_le ha' hb'⟩

lemma near_of_short {y : Triple} {r : ℝ} (hr : 8*‖y‖ ≤ (N:ℝ)*r) :
    near (gridDual N (reduce N y)) 0 r := by
  intro i
  have hl := Cubic81.Sparse.near_of_short (N:=N) (y:=y.1)
    ((mul_le_mul_of_nonneg_left (le_max_left ‖y.1‖ ‖y.2‖) (by norm_num : (0:ℝ) ≤ 8)).trans hr)
  have hu := Cubic81.Sparse.near_of_short (N:=N) (y:=y.2)
    ((mul_le_mul_of_nonneg_left (le_max_right ‖y.1‖ ‖y.2‖) (by norm_num : (0:ℝ) ≤ 8)).trans hr)
  have hs : (∃ j, axisVec i = (Cubic81.Fejer.axisVec j,0)) ∨
      ∃ j, axisVec i = (0,Cubic81.Fejer.axisVec j) := by
    fin_cases i
    · exact .inl ⟨0,rfl⟩
    · exact .inl ⟨1,rfl⟩
    · exact .inl ⟨2,rfl⟩
    · exact .inr ⟨0,rfl⟩
    · exact .inr ⟨1,rfl⟩
    · exact .inr ⟨2,rfl⟩
  rcases hs with ⟨j,hj⟩ | ⟨j,hj⟩
  · rw [hj,dual_l]
    exact hl j
  rw [hj,dual_r]
  exact hu j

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
    ∃ y : Triple, gridDual N (reduce N y) + ρ = ξ ∧ ‖y‖ ≤ (N:ℝ)*r/4 := by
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

end NineCM.Sparse

end
end

section

/-! Factoring a finite frequency through its additive order. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace NineCM.Sparse
open Edge Fejer Band

variable {N q : ℕ} [NeZero N]

lemma reduction_multiple {m : ℕ} {x y : Triple} (he : reduce m x = reduce m y) :
    ∃ v : Triple, x-y = m • v := by
  obtain ⟨a,ha⟩ := Cubic81.Sparse.reduction_multiple (x:=x.1) (y:=y.1) (m:=m)
    (congrArg Prod.fst he)
  obtain ⟨b,hb⟩ := Cubic81.Sparse.reduction_multiple (x:=x.2) (y:=y.2) (m:=m)
    (congrArg Prod.snd he)
  exact ⟨(a,b),Prod.ext ha hb⟩

omit [NeZero N] in
lemma period_same {ρ : Freq N} (h : addOrderOf ρ ∣ q) {x y : Triple}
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
lemma factor_eval [NeZero q] {ρ : Freq N} (h : addOrderOf ρ ∣ q) (v : Triple) :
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
    #{ρ : Freq N | addOrderOf ρ ≤ Q} ≤ Q.factorial^6 := by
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

end NineCM.Sparse

end
end

section

/-! A small power of a character detects a rational centre on the same grid. -/

noncomputable section
open Finset
open scoped Classical
namespace NineCM.Sparse
open Edge Fejer Band

variable {N : ℕ} [NeZero N]

lemma short_multiple {q : ℕ} (hd : q ∣ N) {x : Grid N} {y : Triple}
    (h : reduce N y = q • x) : ∃ z : Triple, y = q • z := by
  obtain ⟨v,rfl⟩ := Residue.reduce_onto N x
  obtain ⟨w,hw⟩ := reduction_multiple (h.trans (map_nsmul (reduce N) _ v).symm)
  obtain ⟨a,ha⟩ := hd
  rw [ha,mul_smul] at hw
  exact ⟨a • w + v,by rw [smul_add,← hw,sub_add_cancel]⟩

lemma nsmul_norm (q : ℕ) (v : Triple) : ‖q • v‖ = (q:ℝ) * ‖v‖ := by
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

end NineCM.Sparse

end
end
