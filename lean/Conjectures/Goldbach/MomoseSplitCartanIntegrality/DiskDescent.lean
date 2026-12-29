import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SectionSpaces
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalOrders
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspEvaluation
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.DiskPoints

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.DiskDescent in the Goldbach archive (Apache-2.0).

section DiskDescendFactor

/-!
Clear finitely many local denominators in a tensor. Testing all rational
contractions allows us to take the coordinates of any basis of L over ℚ.
-/

noncomputable section
open TensorProduct CuspMove
open scoped TensorProduct Classical

namespace DiskDescend

variable {A L F : Type} [CommRing A] [Algebra ℚ A] [Field L] [CharZero L]
    [Field F] [Algebra ℚ F] (e : A →ₐ[ℚ] F) (v : A)

/-- After multiplication by a rational local unit the tensor is divisible by v. -/
def DividesAt (x : L ⊗[ℚ] A) : Prop :=
  ∃ s : A, e s ≠ 0 ∧ ∃ y : L ⊗[ℚ] A, x * (1 ⊗ₜ[ℚ] s) = y * (1 ⊗ₜ[ℚ] v)

variable {e v}

theorem DividesAt.add {x y : L ⊗[ℚ] A} (hx : DividesAt e v x) (hy : DividesAt e v y) :
    DividesAt e v (x+y) := by
  obtain ⟨s,hs,a,ha⟩ := hx
  obtain ⟨t,ht,b,hb⟩ := hy
  refine ⟨s*t,by rw [map_mul]; exact mul_ne_zero hs ht,
    a * (1 ⊗ₜ[ℚ] t) + b * (1 ⊗ₜ[ℚ] s),?_⟩
  have he : (1 ⊗ₜ[ℚ] (s*t) : L ⊗[ℚ] A) = (1 ⊗ₜ[ℚ] s) * (1 ⊗ₜ[ℚ] t) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  rw [he,add_mul,add_mul]
  congr 1
  · rw [← mul_assoc,ha,mul_right_comm]
  · rw [mul_comm (1 ⊗ₜ[ℚ] s : L ⊗[ℚ] A) (1 ⊗ₜ[ℚ] t),← mul_assoc,hb,mul_right_comm]

theorem DividesAt.tmul (c : L) {a : A} (h : ∃ s : A, e s ≠ 0 ∧ ∃ b : A, a*s = b*v) :
    DividesAt e v (c ⊗ₜ[ℚ] a) := by
  obtain ⟨s,hs,b,hb⟩ := h
  exact ⟨s,hs,c ⊗ₜ[ℚ] b,by rw [Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul,hb]⟩

theorem DividesAt.sum {ι : Type*} (S : Finset ι) (f : ι → L ⊗[ℚ] A)
    (h : ∀ i, DividesAt e v (f i)) : DividesAt e v (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨1,by rw [map_one]; exact one_ne_zero,0,by rw [zero_mul,zero_mul]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem factor_of_contract {x : L ⊗[ℚ] A}
    (h : ∀ g : L →ₗ[ℚ] ℚ, ∃ s : A, e s ≠ 0 ∧ ∃ b : A, contract g x * s = b*v) :
    DividesAt e v x := by
  let c := Module.Free.chooseBasis ℚ L
  let u := TensorProduct.equivFinsuppOfBasisLeft (N := A) c x
  have he : u.sum (fun i a => c i ⊗ₜ[ℚ] a) = x := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact LinearEquiv.symm_apply_apply _ _
  rw [← he,Finsupp.sum]
  apply DividesAt.sum
  intro i
  apply DividesAt.tmul
  unfold u
  rw [TensorProduct.equivFinsuppOfBasisLeft_apply]
  exact h (c.coord i)

end DiskDescend

end
end DiskDescendFactor

section DiskDescendOrder

/-! Descent through one simple zero at an interior disk point. -/

noncomputable section
open PowerSeries DiskDivision DiskOrder
open scoped LaurentSeries

namespace DiskDescend

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    {ρ : ℝ} {x y : L⸨X⸩} {z a : L} {n : ℕ}

theorem vanish (hz : z ≠ 0) (hzρ : ‖z‖ < ρ) (hv : HasValue ρ z x a)
    (h : LaurentOrder ρ z x n) (hn : 0 < n) : a = 0 := by
  by_contra ha
  obtain ⟨d,F,hF,ho⟩ := hv.order_zero hz ha
  exact hn.ne ((ho.unique (h.hasOrder hz hzρ hF.eq) hzρ.le))

theorem cancel_simple (hz : z ≠ 0) (hzρ : ‖z‖ < ρ) (hv : HasValue ρ z x a)
    (hy : LaurentOrder ρ z y 1) (h : LaurentOrder ρ z (x*y) (n+1)) :
    LaurentOrder ρ z x n := by
  obtain ⟨d,F,hF,_⟩ := hv
  obtain ⟨e,G,hG,H,hH,hn,he⟩ := hy
  obtain ⟨Q,hQ,hq,heq⟩ := h.hasOrder hz hzρ (hF.mul hG).eq
  have hlin : (X - C z : PowerSeries L) ≠ 0 := by
    intro hzero
    have h1 := congrArg (coeff 1) hzero
    simp [coeff_C] at h1
  rw [he,pow_one,mul_left_comm F,pow_succ',mul_assoc] at heq
  have hFH : HasOrder ρ (F * H) z n := ⟨Q,hQ,hq,mul_left_cancel₀ hlin heq⟩
  exact ⟨d,F,hF,order_cancel hzρ hF.restricted hH hn hFH⟩

end DiskDescend

end
end DiskDescendOrder

section DiskDescendTrace

/-!
Descent of simultaneous residue equations. Pair a residue with an arbitrary
element of its number field and sum over all the embeddings before applying
the rational linear functional. No continuity of that functional is needed.
-/

noncomputable section
open TensorProduct CuspMove
open scoped TensorProduct Classical

namespace DiskDescend

variable {A L : Type} [CommRing A] [Algebra ℚ A] [Field L] [CharZero L]

/-- Extension of an L-valued evaluation on A to the scalar extension. -/
def evaluate (e : A →ₐ[ℚ] L) : L ⊗[ℚ] A →ₐ[L] L :=
  Algebra.TensorProduct.lift (AlgHom.id L L) e (fun _ _ => Commute.all _ _)

theorem evaluate_tmul (e : A →ₐ[ℚ] L) (c : L) (a : A) :
    evaluate e (c ⊗ₜ[ℚ] a) = c * e a := rfl

theorem contract_mul (g : L →ₗ[ℚ] ℚ) (x : L ⊗[ℚ] A) (s : A) :
    contract g (x * (1 ⊗ₜ[ℚ] s)) = contract g x * s := by
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul,map_zero,zero_mul]
  | tmul c a =>
    rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,contract_tmul,contract_tmul,smul_mul_assoc]
  | add x y hx hy =>
    rw [add_mul,map_add,hx,hy,map_add,add_mul]

variable {F : Type} [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [IsAlgClosed L]

/-- Trace of a contraction, with an arbitrary multiplier in the residue field. -/
theorem trace_contract (e : A →ₐ[ℚ] F) (g : L →ₗ[ℚ] ℚ) (x : L ⊗[ℚ] A) (t : F) :
    Algebra.trace ℚ F (e (contract g x) * t) =
      g (∑ ι : F →ₐ[ℚ] L, evaluate (ι.comp e) x * ι t) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [contract_tmul,map_smul,smul_mul_assoc,map_smul,smul_eq_mul]
    simp only [evaluate_tmul,AlgHom.comp_apply,mul_assoc,← map_mul]
    rw [← Finset.mul_sum,← trace_eq_sum_embeddings]
    rw [mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    simp only [map_add,add_mul,Finset.sum_add_distrib,hx,hy]

theorem residue_zero (e : A →ₐ[ℚ] F) {x : L ⊗[ℚ] A}
    (h : ∀ ι : F →ₐ[ℚ] L, evaluate (ι.comp e) x = 0) (g : L →ₗ[ℚ] ℚ) :
    e (contract g x) = 0 := by
  apply (traceForm_nondegenerate ℚ F).1
  intro t
  rw [Algebra.traceForm_apply, trace_contract]
  simp only [h, zero_mul, Finset.sum_const_zero, map_zero]

end DiskDescend

end
end DiskDescendTrace

section DiskDescendValue

/-! Tensor evaluation and Laurent evaluation agree after clearing any pole. -/

noncomputable section
open TensorProduct CuspMove DiskOrder
open scoped TensorProduct LaurentSeries

namespace DiskDescend

variable {A L : Type} [CommRing A] [Algebra ℚ A]
    [NormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    {ρ : ℝ} {z : L} (e : A →ₐ[ℚ] ℚ⸨X⸩)

theorem extension_one (a : A) :
    extension e L (1 ⊗ₜ[ℚ] a) = LaurentSeries.mapRingHom (algebraMap ℚ L) (e a) := by
  rw [extension_tmul,one_smul]

theorem tensor_value (ev : A →ₐ[ℚ] L) (hzρ : ‖z‖ ≤ ρ)
    (hv : ∀ a : A, HasValue ρ z (LaurentSeries.mapRingHom (algebraMap ℚ L) (e a)) (ev a))
    (x : L ⊗[ℚ] A) : HasValue ρ z (extension e L x) (evaluate ev x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    simpa only [map_zero] using HasValue.const ρ z (0 : L)
  | tmul c a =>
    rw [extension_tmul,LaurentSeries.smul_eq_algebraMap_mul,LaurentSeries.algebraMap_apply,
      evaluate_tmul]
    exact (HasValue.const ρ z c).mul (hv a) hzρ
  | add x y hx hy =>
    rw [map_add,map_add]
    exact hx.add hy hzρ

end DiskDescend

end
end DiskDescendValue

section DiskDescendStep

/-!
An order bound at every conjugate implies one common rational divisibility
after a unit denominator is cleared. The quotient has one less zero at the
same points. All embeddings can have different actual orders.
-/

noncomputable section
open TensorProduct CuspMove DiskOrder
open scoped TensorProduct LaurentSeries

namespace DiskDescend

variable {A F L : Type} [CommRing A] [Algebra ℚ A] [Field F] [Algebra ℚ F]
    [NormedField L] [CharZero L]

def Across (e : A →ₐ[ℚ] ℚ⸨X⸩) (π : A →ₐ[ℚ] F) (u : A) (ρ : ℝ)
    (x : L ⊗[ℚ] A) (n : ℕ) : Prop :=
  ∀ ι : F →ₐ[ℚ] L, ∃ z : L, z ≠ 0 ∧ ‖z‖ < ρ ∧
    (∀ a : A, HasValue ρ z (LaurentSeries.mapRingHom (algebraMap ℚ L) (e a)) (ι (π a))) ∧
    LaurentOrder ρ z (LaurentSeries.mapRingHom (algebraMap ℚ L) (e u)) 1 ∧
    ∃ k : ℕ, n ≤ k ∧ LaurentOrder ρ z (extension e L x) k

variable [FiniteDimensional ℚ F] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    {e : A →ₐ[ℚ] ℚ⸨X⸩} {π : A →ₐ[ℚ] F} {u : A} {ρ : ℝ}
    {x : L ⊗[ℚ] A} {n : ℕ}

theorem Across.residue (h : Across e π u ρ x (n+1)) (g : L →ₗ[ℚ] ℚ) :
    π (contract g x) = 0 := by
  refine residue_zero π ?_ g
  intro ι
  obtain ⟨z,hz,hzρ,hv,_,k,hk,ho⟩ := h ι
  exact vanish hz hzρ (tensor_value e (ι.comp π) hzρ.le hv x) ho (by omega)

theorem Across.step (h : Across e π u ρ x (n+1))
    (hu : ∀ f : A, π f = 0 → ∃ s : A, π s ≠ 0 ∧ ∃ b : A, f*s = b*u) :
    ∃ s : A, π s ≠ 0 ∧ ∃ y : L ⊗[ℚ] A,
      x * (1 ⊗ₜ[ℚ] s) = y * (1 ⊗ₜ[ℚ] u) ∧ Across e π u ρ y n := by
  have hd : DividesAt π u x := factor_of_contract fun g => hu _ (h.residue g)
  obtain ⟨s,hs,y,he⟩ := hd
  refine ⟨s,hs,y,he,fun ι => ?_⟩
  obtain ⟨z,hz,hzρ,hv,hU,k,hk,ho⟩ := h ι
  cases k with
  | zero => omega
  | succ k =>
    refine ⟨z,hz,hzρ,hv,hU,k,by omega,?_⟩
    have hs' := (hv s).order_zero hz ((map_ne_zero_iff ι ι.injective).mpr hs)
    have hxy := congrArg (extension e L) he
    rw [map_mul,map_mul,extension_one,extension_one] at hxy
    apply cancel_simple hz hzρ (tensor_value e (ι.comp π) hzρ.le hv y) hU
    rw [← hxy]
    exact ho.mul hs' hzρ.le

end DiskDescend

end
end DiskDescendStep

section DiskDescendPlace

/-!
Induction on the lower bound for the order at every conjugate of a point.
The rational local parameter is fixed throughout the induction.
-/

noncomputable section
open TensorProduct CuspMove DiskOrder Curve
open scoped TensorProduct LaurentSeries

namespace DiskDescend

variable {K F : Type} [Field K] [Algebra ℚ K] [IsFunctionField ℚ K]
    [Field F] [Algebra ℚ F] {o P : Place ℚ K}
    [IsFractionRing o.affineRing K] [IsDedekindDomain o.affineRing]
    (hP : P ≠ o) (π : o.affineRing →ₐ[ℚ] F)
    (hk : ∀ a : o.affineRing, π a = 0 ↔ P.1 (a : K) < 1)
    {u : o.affineRing} (hu : P.ord (u : K) = 1)

include hP hk hu in
theorem divide_once (f : o.affineRing) (hf : π f = 0) :
    ∃ s : o.affineRing, π s ≠ 0 ∧ ∃ b : o.affineRing, f*s = b*u := by
  by_cases he : f = 0
  · exact ⟨1,by rw [map_one]; exact one_ne_zero,0,by rw [he,zero_mul,zero_mul]⟩
  have hne : (f : K) ≠ 0 := fun h => he (Subtype.ext h)
  have hpos := (P.valuation_lt_one_iff hne).mp ((hk f).mp hf)
  obtain ⟨s,b,hs,_,hm⟩ := unit_presentation hP π hk hne hu
  obtain ⟨j,hj⟩ : ∃ j : ℕ, (P.ord (f : K)).toNat = j+1 :=
    ⟨(P.ord (f : K)).toNat - 1,by omega⟩
  refine ⟨s,hs,u^j*b,?_⟩
  rw [hm,hj,pow_succ,mul_right_comm]

omit [IsFunctionField ℚ K] [IsFractionRing o.affineRing K] [IsDedekindDomain o.affineRing] in
include hP hk hu in
theorem increase {a b s : o.affineRing} (hs : π s ≠ 0) (he : a*s = b*u)
    {n : ℕ} (hb : b = 0 ∨ (n : ℤ) ≤ P.ord (b : K)) :
    a = 0 ∨ ((n+1 : ℕ) : ℤ) ≤ P.ord (a : K) := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have hs₀ : s ≠ 0 := fun h => hs (by rw [h,map_zero])
  have hb₀ : b ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    exact mul_ne_zero ha hs₀ he
  have ha' : (a : K) ≠ 0 := fun h => ha (Subtype.ext h)
  have hb' : (b : K) ≠ 0 := fun h => hb₀ (Subtype.ext h)
  have hs' : (s : K) ≠ 0 := fun h => hs₀ (Subtype.ext h)
  have hu' : (u : K) ≠ 0 := Valuation.ne_zero_of_ord_eq_one hu
  have hs₁ : P.1 (s : K) = 1 :=
    le_antisymm (s.property P hP) (not_lt.mp (fun h => hs ((hk s).mpr h)))
  have hsz := (P.1.ord_eq_zero_iff hs').mpr hs₁
  have hk' : (a : K) * (s : K) = (b : K) * (u : K) := congrArg Subtype.val he
  have ho := congrArg P.1.ord hk'
  rw [P.1.ord_mul ha' hs',P.1.ord_mul hb' hu',hsz,add_zero,show P.1.ord (u : K) = 1 from hu] at ho
  rw [Nat.cast_add,Nat.cast_one,show P.ord (a : K) = P.ord (b : K) + 1 from ho]
  exact add_le_add (hb.resolve_left hb₀) le_rfl

variable {L : Type} [NormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L] [FiniteDimensional ℚ F]
    {e : o.affineRing →ₐ[ℚ] ℚ⸨X⸩} {ρ : ℝ}

include hP hk hu in
theorem ord_of_across {n : ℕ} {x : L ⊗[ℚ] o.affineRing} (h : Across e π u ρ x n)
    (g : L →ₗ[ℚ] ℚ) : contract g x = 0 ∨ (n : ℤ) ≤ P.ord (contract g x).val := by
  induction n generalizing x with
  | zero =>
    right
    rw [Nat.cast_zero]
    exact P.valuation_le_one_iff.mp ((contract g x).property P hP)
  | succ n ih =>
    obtain ⟨s,hs,y,he,hy⟩ := h.step (divide_once hP π hk hu)
    have he' := congrArg (contract g) he
    rw [contract_mul,contract_mul] at he'
    exact increase hP π hk hu hs he' (ih hy)

end DiskDescend

end
end DiskDescendPlace

section DiskDescend

/-!
Descent of a disk vanishing condition to every rational contraction of
a section. It suffices to have one suitable parameter per embedding of
the residue field. The actual vanishing orders need not coincide.
-/

noncomputable section
open CuspField DiskPoint DiskOrder CuspMove CuspEval
open scoped TensorProduct LaurentSeries

namespace DiskDescend

variable {K : Type} [Field K] [Algebra ℚ K] {p ℓ : ℕ} [NeZero p] [Fact ℓ.Prime]
    (D : Model p K) (r : Relation p D.x D.y) (P : Closed D)
    {ρ : ℝ} {z : ℂ_[ℓ]} {n : ℕ}

private theorem rational_value (hρ : ρ < 1) (hz : z ≠ 0) (hr : ‖z‖ < ρ)
    (ι : P.F →ₐ[ℚ] ℂ_[ℓ])
    (hv : ∀ a : D.o.affineRing, D.evalAffine r hz (hr.trans hρ) a = ι (P.evalA r a))
    (a : D.o.affineRing) :
    HasValue ρ z (expansion D ℂ_[ℓ] a) (ι (P.evalA r a)) := by
  obtain ⟨d,hd⟩ := D.affine_iff.mp a.property
  have hp := (D.mem_V.mp hd).2
  refine ⟨d,clearRat ℓ d (D.e a),⟨D.restricted_clearAffine r ℓ a d
    ((norm_nonneg z).trans_lt hr) hρ,coe_clearRat ℓ hp⟩,?_⟩
  rw [D.diskValue_evalAffine r hz (hr.trans hρ) a hp,hv]

private theorem parameter_order (hρ : ρ < 1) (hz : z ≠ 0) (hr : ‖z‖ < ρ)
    (ι : P.F →ₐ[ℚ] ℂ_[ℓ])
    (hv : ∀ a : D.o.affineRing, HasValue ρ z (expansion D ℂ_[ℓ] a) (ι (P.evalA r a)))
    {u : D.o.affineRing} (hu : u ≠ 0) (hu₁ : P.pt.ord (u : K) = 1) :
    LaurentOrder ρ z (expansion D ℂ_[ℓ] u) 1 := by
  let ev := ι.comp (P.evalA r)
  have hk (a : D.o.affineRing) : ev a = 0 ↔ P.pt.1 (a : K) < 1 := by
    change ι (P.evalA r a) = 0 ↔ _
    rw [map_eq_zero_iff ι ι.injective,P.evalA_zero_iff]
  obtain ⟨d,F,hF,_⟩ := hv u
  have h := DiskOrder.hasOrder D r (P.off_cusps r).1 ev hk hz hr hρ hv hu hF.eq
  rw [hu₁] at h
  exact ⟨d,F,hF,h⟩

/-- Every rational linear extraction of coefficients vanishes to order
at least n at P, provided all embeddings see at least n disk zeros. -/
theorem ord_contract (hρ : ρ < 1) {x : ℂ_[ℓ] ⊗[ℚ] D.o.affineRing}
    (h : ∀ ι : P.F →ₐ[ℚ] ℂ_[ℓ], ∃ (z : ℂ_[ℓ]) (hz : z ≠ 0) (hr : ‖z‖ < ρ),
      (∀ a : D.o.affineRing, D.evalAffine r hz (hr.trans hρ) a = ι (P.evalA r a)) ∧
      ∃ k : ℕ, n ≤ k ∧ LaurentOrder ρ z
        (extension (D.e.comp D.o.affineRing.val) ℂ_[ℓ] x) k)
    (g : ℂ_[ℓ] →ₗ[ℚ] ℚ) :
    contract g x = 0 ∨ (n : ℤ) ≤ P.pt.ord (contract g x).val := by
  have := D.functionField r
  obtain ⟨hfrac,hded,_⟩ := D.affine_structure r
  obtain ⟨u,hu,_,hu₁⟩ := P.exists_zero r
  have ha : Across (D.e.comp D.o.affineRing.val) (P.evalA r) u ρ x n := by
    intro ι
    obtain ⟨w,hw,hr,hv,ho⟩ := h ι
    have hev := rational_value D r P hρ hw hr ι hv
    exact ⟨w,hw,hr,hev,parameter_order D r P hρ hw hr ι hev hu hu₁,ho⟩
  exact ord_of_across (P.off_cusps r).1 (P.evalA r) (P.evalA_zero_iff r) hu₁ ha g

end DiskDescend

end
end DiskDescend
