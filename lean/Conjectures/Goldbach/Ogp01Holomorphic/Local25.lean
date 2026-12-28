import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local22
import Conjectures.Goldbach.Ogp01Holomorphic.Local23
import Conjectures.Goldbach.Ogp01Holomorphic.Local24
import Mathlib
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.ComputeDegree
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Dwork.Lift
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
open R51
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] [Mesh p] (C : ChartFine p E ν) (D : Scale p)
variable (k : ℕ) (h : Valid Ω p)
open R41
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def bigIndex (Z : ZMod p → Scale p) (z : ℂ_[p]) :=
  ∑ a ∈ univ.erase 0, (machine k h).euler (Z a) z
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem bigIndex_nonzero {Z : ZMod p → Scale p} (g : Z 1 = D)
    {z : ℂ_[p]} {s : ℤ} (a : ∀ L, 0 ≤ s*(machine k h).euler L z)
    (b : 0 < s*(machine k h).euler D z) : bigIndex k h Z z ≠ 0 := by
  have e : 0 < s*bigIndex k h Z z := by
    rw [bigIndex,Finset.mul_sum]
    exact sum_pos' (fun _ _ => a _) ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩,g.symm ▸ b⟩
  exact right_ne_zero_of_mul e.ne'
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable {z : ℂ_[p]} (hz : z≠0)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def indices (S : Finset (Blocks Ω k)) : Set (Big Ω k) := some '' (S : Set (Blocks Ω k))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem indices_excl (S : Finset (Blocks Ω k)) : none∉indices S := by
  rintro ⟨i,_,e⟩
  contradiction
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem indices_one {S : Finset (Blocks Ω k)} {i : Blocks Ω k} :
    some i∈indices S ↔ i∈S := by
  simp only [indices,Set.mem_image,Option.some.injEq,exists_eq_right,Finset.mem_coe]
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem aff_onto (S : Finset (Blocks Ω k)) (i : Blocks Ω k) (e : i∉S) :
    OntoFine (machine k h) D z (indices S) (some i) := by
  have g := mt indices_one.mp e
  intro y a
  rw [carriedFine] at a
  obtain ⟨x,b,m,t,l⟩ := relative_onto D h (highOn (indices S) (some i)) hz a.1 e
    (fun v w => (low_add _ _ g _).mp (a.2.1 v w))
    (fun j d => a.2.2 _ (indices_one.mpr d))
  refine ⟨x,(carriedFine _ _ _ _ _).mpr ⟨b,m,?_⟩,l⟩
  rintro _ ⟨j,d,rfl⟩
  exact t j d
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem last_onto (k : ℕ) :
    OntoFine (machine k h) D z (indices univ) none := by
  let S := indices (univ : Finset (Blocks Ω k))
  intro y a
  rw [carriedFine] at a
  obtain ⟨x,b,m,t,l⟩ := toric_onto D h (highOn S none) (fun _ q => q.2) hz a.1
    (fun v w => (low_add _ _ (indices_excl univ) _).mp (a.2.1 v w))
    (fun j => a.2.2 _ (indices_one.mpr (mem_univ j)))
  refine ⟨x,(carriedFine _ _ _ _ _).mpr ⟨b,m,?_⟩,l⟩
  rintro _ ⟨j,_,rfl⟩
  exact t j
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable {z : ℂ_[p]} (hz : z≠0)
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cut_blocks (S : Finset (Blocks Ω k)) :
    eCharFine (machine k h) D z ∅ = eCharFine (machine k h) D z (indices S) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [indices,coe_empty,Set.image_empty]
  | @insert i S e ih =>
    have b := eChar_stepFine (machine k h) D (some i) z (indices S) hz
      (affine_ready _ _) (mt indices_one.mp e) (aff_onto D h hz _ _ e)
    rw [ih,b]
    simp only [indices,coe_insert,Set.image_insert_eq]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem final_step (Ω : Spec) [Fact (Divisible Ω)] (k : ℕ) :
    insert none (indices (univ : Finset (Blocks Ω k)))=Set.univ := by
  apply Set.eq_univ_of_forall
  rintro (_|i)
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ (indices_one.mpr (mem_univ i))
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cut_all (k : ℕ) :
    eCharFine (machine k h) D z ∅ = eCharFine (machine k h) D z Set.univ := by
  have b := eChar_stepFine (machine k h) D none z (indices univ) hz
    (affine_ready _ _) (indices_excl _) (last_onto D h hz _)
  rw [final_step] at b
  exact (cut_blocks D h hz univ).trans b
end
end
section
noncomputable section
variable {Ω : Spec} [dv : Fact (Divisible Ω)]
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
variable {z : ℂ_[p]} (hz : z≠0)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def orient (Ω : Spec) (k : ℕ) := (-1:ℤ)^Fintype.card (Big Ω k)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem square_orient (Ω : Spec) (k : ℕ) : orient Ω k*orient Ω k=1 := by
  rw [orient,← mul_pow,neg_mul_neg,one_mul,one_pow]
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wide_rank (k : ℕ) :
    orient Ω k * (machine k h).euler D z = totalRankFine (machine k h) D z := by
  have e := cut_all D h hz k
  rw [char_startFine _ _ _ hz,char_endFine _ _ _ hz] at e
  have l : (machine k h).euler D z = orient Ω k*(totalRankFine (machine k h) D z:ℤ) := by
    apply Int.cast_injective (α:=ℂ_[p])
    simpa only [orient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
      Int.cast_natCast] using e
  rw [l,← mul_assoc,square_orient,one_mul]
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem positive_term {x : Box ℂ_[p] (BigKey Ω k)} (a : R48.CycleFine (machine k h) D x)
    (l : (machine k h).frob D x=z • x) (u : x≠0) :
    0<orient Ω k*(machine k h).euler D z := by
  rw [wide_rank _ _ hz]
  exact_mod_cast rank_posFine _ _ _ hz a l u
end
end
end GLPrime.DW
end
-- Dwork.Moments
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R28Linear R41 R40.PAdic.Scale
section
open R28Linear
noncomputable section
variable {Ω : Spec}
variable {I A R : Type} [Field I] [Field A] [CommRing R] [LinearOrder R]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev dim (Ω : Spec) := Fintype.card Ω.Axis
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def eqv (Ω : Spec) : Ω.Axis ≃ Fin (dim Ω) := Fintype.equivFin _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def mainPhase (Ω : Spec) (z : Fin (dim Ω) → I) := R45.phase Ω.home (z ∘ eqv Ω)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def perturb (Ω : Spec) (b : I) (z : Fin (dim Ω) → I) :=
  mainPhase Ω z + b^(mult Ω.T.p) * coordinates (dim Ω) (fun i => (z i)^Ω.T.S)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def liftPhase (Ω : Spec) (k : Nat) (b : I) (z : Fin k → Fin (dim Ω) → I) :=
  b^Ω.T.K + rowsPhase (blockDot (dim Ω)) (perturb Ω) b k (fun _ => 0) z
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def moment (Ω : Spec) [DecidableEq I] (D : Grid I) (χ : I → A) (k : Nat) :=
  sigma D.points fun b => if b = 0 then 0 else
    sigma (vectorGrid (vectorGrid D (dim Ω)) k).points fun z => χ (liftPhase Ω k b z)
variable [DecidableEq I] (M : StarModel A R) {χ : I → A}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem moment_eq (Ω : Spec) (D : Grid I) (e : Additive M χ) (k : Nat) :
    moment Ω D χ k = amplified D (vectorGrid D (dim Ω)) (blockDot (dim Ω)) χ (perturb Ω)
      (fun b => b^Ω.T.K) (fun _ => 0) k := by
  unfold moment amplified liftPhase
  apply congrArg (sigma D.points)
  funext b
  simp only [e.plus,sLeft,M.rowsPhaseTrace _ e]
variable [IsStrictOrderedRing R]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem moment_bound (Ω : Spec) (D : Grid I) (e : Additive M χ) (k : Nat) :
    M.sq (moment Ω D χ k) ≤ (weight D R)^((dim Ω)*k+(dim Ω+2)) := by
  classical
  rw [moment_eq M Ω D e]
  exact M.amplifiedBound D (vectorGrid D (dim Ω)) e (blockDotSpans (dim Ω)) _ _ _ _ (dim Ω) (vectorSize D (dim Ω))
end
end
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale
variable {F : Type} [Field F]
open R28Linear
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem adjacent {k : ℕ} (b : F) (a : Fin (dim Ω) → F) (x : Fin (k+1) → Fin (dim Ω) → F) :
    rowsPhase (blockDot (dim Ω)) (perturb Ω) b (k+1) a x =
      b*blockDot (dim Ω) a (x 0) + (∑ i, perturb Ω b (x i)) +
        ∑ i : Fin k, b*blockDot (dim Ω) (x i.castSucc) (x i.succ) := by
  induction k generalizing a with
  | zero =>
    simp [rowsPhase, Finset.univ_eq_empty]
  | succ k ih =>
    rw [Fin.sum_univ_succ (n:=k),Fin.sum_univ_succ (n:=k+1),rowsPhase,ih]
    simp only [Fin.castSucc_zero,Fin.succ_castSucc]
    abel
end
end
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Stack (Ω : Spec) (k : ℕ) (F : Type) := Fin (k+1) → Fin (dim Ω) → F
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def board (b : F) (x : Stack Ω k F) : Big Ω k → F
  | none => b
  | some (i,v) => x i (eqv Ω v)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def cells (Ω : Spec) (k : ℕ) (F : Type) [Field F] : F × Stack Ω k F ≃ (Big Ω k → F) where
  toFun z := board z.1 z.2
  invFun f := (f none,fun i a => f (some (i,(eqv Ω).symm a)))
  left_inv := by
    rintro ⟨b,x⟩
    simp [board]
  right_inv := by
    intro f
    funext j
    cases j with
    | none => rfl
    | some v => simp [board]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem keep_board {K : Type} [Field K] [DecidableEq F] (b : F) (x : Stack Ω k F) :
    allowedValue torus K (board b x)=if b=0 then 0 else 1 := by
  rw [allowedValue,Fintype.prod_option]
  simp [board,keep,torus]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem inside_term (b : F) (x : Stack Ω k F) (i : Fin (k+1)) :
    (∑ j, monomial (amp (Sum.inl (i,j))) (board b x)) = mainPhase Ω (x i) := by
  simp only [amp,spread_mono]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pure_term (b : F) (x : Stack Ω k F) (i : Fin (k+1)) :
    (∑ v, monomial (amp (Sum.inr (Sum.inl (i,v)))) (board b x)) =
      b^(mult Ω.T.p) * coordinates (dim Ω) (fun j => (x i j)^Ω.T.S) := by
  rw [coordinate_sum,← (eqv Ω).sum_comp,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [amp,monomial_add,monomial_atom,monomial_atom]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem char_sum {F K I : Type} [Field F] [Field K] (ψ : AddChar F K) (s : Finset I)
    (a b : I → F) (e : ∀ i, ψ (a i) = ψ (b i)) :
    ψ (∑ i ∈ s, a i) = ψ (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [sum_insert h,sum_insert h,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,e,ih]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem tie_term {K : Type} [Field K] (ψ : AddChar F K)
    (g : ∀ u, ψ (u ^ mult Ω.T.p) = ψ u)
    (b : F) (x : Stack Ω k F) (i : Fin k) :
    ψ (∑ v, monomial (tie i v) (board b x)) =
      ψ (b * blockDot (dim Ω) (x i.castSucc) (x i.succ)) := by
  rw [dot_sum,← (eqv Ω).sum_comp,Finset.mul_sum]
  apply char_sum
  intro v
  rw [← g (b * _),mul_pow,mul_pow]
  simp only [tie,monomial_add,monomial_atom,mul_assoc]
  rfl
end
end
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic.Scale R28Linear
variable {F : Type} [Field F] {k p : ℕ}
open R41 R40.PAdic
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem amp_eq {K : Type} [Field K] (ψ : AddChar F K)
    (g : ∀ u, ψ (u ^ mult Ω.T.p) = ψ u) (b : F) (x : Stack Ω k F) :
    ψ (phase amp (board b x)) = ψ (liftPhase Ω (k+1) b x) := by
  have z : blockDot (dim Ω) (fun _ => 0) (x 0) = 0 := by rw [dot_sum];simp
  rw [phase,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_unique,inside_term,pure_term]
  have w : ψ (∑ i : Fin k, ∑ v, monomial (amp (.inr (.inr (.inl (i,v))))) (board b x)) =
      ψ (∑ i : Fin k, b*blockDot (dim Ω) (x i.castSucc) (x i.succ)) :=
    char_sum _ _ _ _ (tie_term ψ g b x)
  have y : monomial (amp (.inr (.inr (.inr default)))) (board b x) = b^Ω.T.K := by
    rw [amp,monomial_atom]
    rfl
  simp only [y,liftPhase,adjacent,z,mul_zero,zero_add,perturb,sum_add_distrib,
    AddChar.map_add_eq_mul,w]
  ac_rfl
variable [hp : Fact p.Prime] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
  {z : ℂ_[p]} (h : IsPrimitiveRoot z p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem absolute_frob (x : F) : absolute h F (x^p) = absolute h F x := by
  letI : CharP F p := charP_of_injective_algebraMap' (ZMod p) p
  have g : Algebra.trace (ZMod p) F (x^p) = Algebra.trace (ZMod p) F x := by
    apply (algebraMap (ZMod p) F).injective
    have u := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) F x
    have e := congrArg (frobenius F p) u.symm
    rw [map_sum] at e
    simp only [map_pow, frobenius_def] at e
    rw [FiniteField.algebraMap_trace_eq_sum_pow,e,← map_pow,ZMod.pow_card]
  rw [absolute_apply,absolute_apply,g]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem absolute_inv (e : p = Ω.T.p) (x : F) :
    absolute h F (x ^ mult Ω.T.p) = absolute h F x := by
  rw [← e]
  by_cases u : p = 2
  · have t : mult p = p*p := by rw [u];decide
    rw [t,pow_mul,absolute_frob,absolute_frob]
  by_cases r : p = 3
  · have t : mult p = p := by rw [r];decide
    rw [t,absolute_frob]
  have t : mult p = 1 := by simp [mult,u,r]
  rw [t,pow_one]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem finite_eq (e : p = Ω.T.p) (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    finiteSum torus (@amp Ω k) h F =
      moment Ω (R40.fieldGrid F) (absolute h F) (k+1) := by
  rw [finiteSum,← (cells Ω k F).sum_comp,Fintype.sum_prod_type]
  simp only [cells,Equiv.coe_fn_mk,keep_board,amp_eq _ (absolute_inv h e),moment,R41.complete]
  apply sum_congr rfl
  intro b _
  split
  · simp
  simp
variable [Mesh p]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem actual_moment (k : ℕ) (D : Scale p) (hp' : Valid Ω p) (m : ℕ) (hm : 0 < m)
    [Fintype (GaloisField p m)] [DecidableEq (GaloisField p m)] :
    R42.Traced (parity p (allowable (@torus Ω k)) * (machine k hp').frob D ^ m)
      (moment Ω (R40.fieldGrid (GaloisField p m))
        (absolute (D.unity_primitiveFine hp.out.two_le) (GaloisField p m)) (k+1)) := by
  rw [← finite_eq _ hp'.char]
  obtain ⟨L⟩ := ordinary_lift p m hm
  apply ChartFine.traced _ _ m hm L _ (GaloisField.finrank p hm.ne')
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne']
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p q : ℕ} {V J : Type} [Fintype J]
variable {E : Region V} {ν : J → V → ℕ}
variable [Fintype V] {r : V → ℕ}
open R40.PAdic R42
variable [hp : Fact p.Prime] [Mesh p] (C : ChartFine p E ν) (D : Scale p)
variable (k : ℕ) (h : Valid Ω p)
open R41
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem moments [∀ n : ℕ, Fintype (GaloisField p n)] [∀ n : ℕ, DecidableEq (GaloisField p n)] :
    Expansion (fun n => moment Ω (R40.fieldGrid (GaloisField p n))
        (absolute (D.unity_primitiveFine hp.out.two_le) (GaloisField p n)) (k+1))
      (fun z => ((machine k h).euler D z:ℂ_[p])) :=
  (machine k h).expansion D (fun n hn => actual_moment k D h n hn)
end
end
section
noncomputable section
variable {Ω : Spec}
open AddChar R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
variable {K : Type} [Field K] {z : K} (h : IsPrimitiveRoot z p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def averaged (Ω : Spec) (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod p) F] (k : ℕ) : ℤ :=
  ∑ b : F, if b=0 then 0 else ∑ x : Fin k → Fin (dim Ω) → F, penalty p (liftPhase Ω k b x)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem moment_twist (Ω : Spec) (k : ℕ) :
    ∑ a ∈ univ.erase 0, moment Ω (fieldGrid F) (twisted h F a) k = (averaged Ω p F k : K) := by
  simp only [moment,complete,averaged,Int.cast_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  split
  · simp
  rw [sum_comm, Int.cast_sum]
  exact sum_congr rfl (fun _ _ => twist_sum h _)
end
end
end GLPrime.DW
end
-- Dwork.Averages
section
section
noncomputable section
namespace R40.PAdic.Scale
open R41 Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p) (large : 2 ≤ p)
include large in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem turnFine {a : ZMod p} (ha : a ≠ 0) :
    ∃ E : Scale p, E.unity = D.unity^a.val := by
  let _ := residue_char p
  let _ := ZMod.algebra (Resid p) p
  have hq : ((Fintype.card (ZMod p)-1:ℕ) : Resid p) ≠ 0 := by
    rw [ZMod.card,Nat.cast_sub hp.out.pos,Nat.cast_one,CharP.cast_eq_zero (Resid p) p,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  obtain ⟨L⟩ := lift_exists (algebraMap (ZMod p) (Resid p)) hq
  have u : incl p (L.z a)^(p-1) = 1 := by
    rw [← map_pow,← map_pow,show p-1=Fintype.card (ZMod p)-1 by rw [ZMod.card],FiniteField.pow_card_sub_one_eq_one a ha,
      map_one,map_one]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (D.pi * incl p (L.z a)) (by decide : 0 < 24)
  let E : Scale p := ⟨t,by rw [pow_mul,ht,mul_pow,D.pi_root,u,mul_one]⟩
  have hx : E.pi = D.pi * incl p (L.z a) := ht
  have ew : E.w = D.w := by
    rw [w,hx,norm_mul,torsion_norm (by have := hp.out.one_lt;omega) u,mul_one]
    rfl
  have b : D.Near E.unity (L.z a) := by
    have e := E.unity_nearFine large
    unfold Near at *
    rwa [map_one,mul_one,hx,ew] at e
  obtain ⟨n,_,en⟩ := (D.unity_primitiveFine large).eq_pow_of_pow_eq_one
    (E.unity_primitiveFine large).pow_eq_one
  rw [← en] at b
  have e := b.agree ((D.unity_nearFine large).pow n)
  rw [L.back,nsmul_eq_mul,mul_one,map_natCast,← map_natCast L.e] at e
  have eq : (n:ZMod p) = (a.val:ZMod p) := (L.e.injective e).symm.trans
    (ZMod.natCast_zmod_val _).symm
  refine ⟨E,?_⟩
  rw [← en]
  exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq)
    (D.unity_primitiveFine large).pow_eq_one
end R40.PAdic.Scale
end
end
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R28Linear R41 R40.PAdic.Scale
open R42 R43 R40
section
noncomputable section
variable {Ω : Spec}
open R40 R28Linear Finset
variable {p : ℕ} [hp : Fact p.Prime]
variable (F : Type) [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod p) F]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem individual_bound {z : ℂ} (h : IsPrimitiveRoot z p) {a : ZMod p}
    (ha : a ≠ 0) (k : ℕ) :
    ‖moment Ω (fieldGrid F) (twisted h F a) k‖ ≤
      Real.sqrt ((Fintype.card F : ℝ)^((dim Ω)*k+(dim Ω+2))) := by
  have c : a.val.Coprime p :=
    ZMod.val_coe_unit_coprime (Units.mk0 a ha)
  have he := h.pow_of_coprime _ c
  have t : twisted h F a = (absolute he F : F → ℂ) := by
    funext x
    rw [twist_pow,absolute_apply]
  apply Real.le_sqrt_of_sq_le
  rw [t,Complex.sq_norm]
  have b := moment_bound standard Ω (fieldGrid F) (usable he) k
  rw [wtGrid] at b
  exact b
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem averaged_bound (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F]
    [DecidableEq F] [Algebra (ZMod p) F] (k : ℕ) :
    (averaged Ω p F k : ℝ)^2 ≤ ((p:ℝ)-1)^2 * (Fintype.card F:ℝ)^((dim Ω)*k+(dim Ω+2)) := by
  obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ p
  have e : ‖(averaged Ω p F k : ℂ)‖ ≤ ((p:ℝ)-1)*Real.sqrt ((Fintype.card F:ℝ)^((dim Ω)*k+(dim Ω+2))) := by
    rw [← moment_twist h Ω]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (fun i hi => individual_bound (Ω:=Ω) F h (mem_erase.mp hi).1 k)).trans
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,
      nsmul_eq_mul,Nat.cast_sub (Fact.out : p.Prime).pos,Nat.cast_one]
  have f := pow_le_pow_left₀ (norm_nonneg _) e 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at f
  exact f
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def broad (Ω : Spec) (p : ℕ) [Fact p.Prime] (k m : ℕ) := averaged Ω p (GaloisField p m) k
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wide_bound (k m : ℕ) (hm : 0 < m) :
    (broad Ω p k m : ℝ)^2 ≤ ((p:ℝ)-1)^2 * ((p:ℝ)^((dim Ω)*k+(dim Ω+2)))^m := by
  have b := averaged_bound (Ω:=Ω) p (GaloisField p m) k
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hm.ne',Nat.cast_pow,pow_right_comm] at b
  exact b
end
end
section
noncomputable section
variable {Ω : Spec}
open R40 Filter Topology Finset
variable {p : ℕ} [hp : Fact p.Prime] (D : PAdic.Scale p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem both_sides (Ω : Spec) (large : 2 ≤ p) :
    ∃ E : ZMod p → PAdic.Scale p, E 1 = D ∧
      ∀ k n : ℕ, 0 < n →
      ∑ a ∈ univ.erase (0:ZMod p), moment Ω (fieldGrid (GaloisField p n))
        (absolute ((E a).unity_primitiveFine large) (GaloisField p n)) k =
        (broad Ω p k n : ℂ_[p]) := by
  have ex (a : ZMod p) : ∃ E : PAdic.Scale p, (a=1 → E=D) ∧
      (a ≠ 0 → E.unity = D.unity^a.val) := by
    by_cases e : a=1
    · exact ⟨D,fun _ => rfl,fun _ => by rw [e,ZMod.val_one,pow_one]⟩
    by_cases f : a=0
    · exact ⟨D,fun _ => rfl,fun g => False.elim (g f)⟩
    obtain ⟨E,h⟩ := D.turnFine large f
    exact ⟨E,fun g => False.elim (e g),fun _ => h⟩
  choose E h using ex
  refine ⟨E,(h 1).1 rfl,?_⟩
  intro k n _
  unfold broad
  rw [← moment_twist (D.unity_primitiveFine large) Ω]
  apply sum_congr rfl
  intro a ha
  have e : twisted (D.unity_primitiveFine large) (GaloisField p n) a =
      (absolute ((E a).unity_primitiveFine large) (GaloisField p n) : GaloisField p n → ℂ_[p]) := by
    funext x
    rw [twist_pow,absolute_apply,(h a).2 (mem_erase.mp ha).1]
  rw [e]
end
end
section
noncomputable section
variable {Ω : Spec}
open R40.PAdic R41 R42 R43
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wide_spectrum :
    ∃ Z : ZMod p → Scale p, Z 1=D ∧ ∀ k : ℕ, Expands (broad Ω p (k+1)) (bigIndex k h Z) := by
  have l : 2 ≤ p := hp.out.two_le
  obtain ⟨Z,e,t⟩ := both_sides D Ω l
  refine ⟨Z,e,fun k => ?_⟩
  let f (a : ZMod p) (n : ℕ) :=
    moment Ω (R40.fieldGrid (GaloisField p n))
      (absolute ((Z a).unity_primitiveFine l) (GaloisField p n)) (k+1)
  let b (a : ZMod p) (z : ℂ_[p]) := ((machine k h).euler (Z a) z:ℂ_[p])
  have v := Expansion.sum (univ.erase 0) f b (fun a _ => moments (Z a) k h)
  apply agree v
  · intro n hn
    rw [Finset.sum_apply]
    exact t _ n hn
  intro z _
  simp only [Finset.sum_apply,b,bigIndex,Int.cast_sum]
end
end
section
noncomputable section
variable {Ω : Spec}
open Module Module.End Finset
variable {k p : ℕ}
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def HasRoot (z : ℂ_[p]) :=
  ∃ x : Box ℂ_[p] (Tile Ω), x≠0 ∧ R48.CycleFine (curveChart h) D x ∧ (curveChart h).frob D x=z • x
end
end
end GLPrime.DW
end
-- Dwork.Stretch
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
variable {Ω : Spec} {k p : ℕ}
open R46 (pick has_readFine)
variable {Ω : Spec} {p : ℕ}
namespace Stretch
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def factor (Ω : Spec) := mult Ω.T.p
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def lifted (Ω : Spec) (j : Ω.Seed) (i : Ω.Axis) := factor Ω * Ω.home j i
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def Light (Ω : Spec) :=
  ∀ j, load (fun _ => Ω.T.U) (lifted Ω j) ≤ Ω.T.L
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev enlarge (e : Light Ω) : Spec where
  Axis := Ω.Axis
  Seed := Ω.Seed
  axF := Ω.axF
  axD := Ω.axD
  sdF := Ω.sdF
  sdD := Ω.sdD
  home := lifted Ω
  band _ := True
  T := Ω.T
  cost := e
  stable := by intros; exact Iff.rfl
  close := by intros; exact Iff.rfl
  anchor := Ω.anchor
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem factor_pos (Ω : Spec) : 0 < factor Ω := mult_pos _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem all_dvd (e : Light Ω) : Divisible (enlarge e) :=
  fun _ _ => dvd_mul_right _ _
variable (e : Light Ω)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem new_valid [Mesh p] (h : Valid Ω p) : Valid (enlarge e) p := ⟨h.char,h.size⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def times (u : Ω.Axis → ℤ) (i : Ω.Axis) := (factor Ω:ℤ)*u i
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem times_inj : Function.Injective (times (Ω:=Ω)) := by
  intro u v t
  have b : (factor Ω:ℤ) ≠ 0 := by exact_mod_cast (factor_pos Ω).ne'
  exact funext (fun i => mul_left_cancel₀ b (congrFun t i))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem times_iff (f : Ω.Axis → Bool) (u : Ω.Axis → ℤ) :
    flat Ω f (times u) ↔ flat Ω f u := by
  have g : 0 < (factor Ω:ℤ) := by exact_mod_cast factor_pos Ω
  simp only [flat,allowable,Bool.false_eq_true,false_or,times]
  apply forall_congr'
  intro i
  split
  · change (0 < (factor Ω:ℤ)*u i) ↔ 0 < u i
    exact mul_pos_iff_of_pos_left g
  exact mul_nonneg_iff_of_pos_left g
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def embedKey (x : Small Ω) : Small Ω :=
  ⟨x.face,times x.pos,(times_iff _ _).mpr x.valid⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem embed_inj : Function.Injective (embedKey (Ω:=Ω)) := by
  intro x y h
  have a := congrArg Key.face h
  exact Key.ext a (times_inj (congrArg Key.pos h))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def push {K : Type} [Zero K] (u : Small Ω → K) (x : Small Ω) :=
  if h : ∃ y, embedKey y=x then u h.choose else 0
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem push_eval {K : Type} [Zero K] (u : Small Ω → K) (x : Small Ω) :
    push u (embedKey x) = u x := by
  have h : ∃ y, embedKey y = embedKey x := ⟨x,rfl⟩
  rw [push,dite_eq_left h,embed_inj h.choose_spec]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem push_off {K : Type} [Zero K] (u : Small Ω → K) {x : Small Ω}
    (h : ¬∃ y, embedKey y=x) : push u x = 0 := by rw [push,dite_eq_right h]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_push {K : Type} [NontriviallyNormedField K] (u : Small Ω → K)
    (f : Ω.Axis → Bool) (v : Ω.Axis → ℤ) :
    read (push u) f (times v) = read u f v := by
  by_cases b : flat Ω f v
  · rw [read_valid _ ((times_iff _ _).mpr b),read_valid _ b]
    exact push_eval u ⟨f,v,b⟩
  rw [read_invalid _ (mt (times_iff _ _).mp b),read_invalid _ b]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem read_off {K : Type} [NontriviallyNormedField K] (u : Small Ω → K)
    (f : Ω.Axis → Bool) (v : Ω.Axis → ℤ) (h : ¬∃ y, times y = v) :
    read (push u) f v = 0 := by
  by_cases b : flat Ω f v
  · rw [read_valid _ b]
    exact push_off _ (fun ⟨y,t⟩ => h ⟨y.pos,congrArg Key.pos t⟩)
  exact read_invalid _ b
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem exists_iff (x : Small Ω) :
    (∃ y, embedKey y = x) ↔ ∃ y, times y = x.pos := by
  constructor
  · exact fun ⟨y,t⟩ => ⟨y.pos,congrArg Key.pos t⟩
  rintro ⟨y,t⟩
  exact ⟨⟨x.face,y,(times_iff _ _).mp (by rw [t];exact x.valid)⟩,Key.ext rfl t⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem shove_times (u : Ω.Axis → ℤ) (j : Ω.Seed) :
    shove (times u) (lifted Ω j) = times (shove u (Ω.home j)) := by
  funext i
  simp only [times,shove,lifted,Nat.cast_mul,mul_add]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem shove_off {u : Ω.Axis → ℤ} (h : ¬∃ y, times y=u) (j : Ω.Seed) :
    ¬∃ y, times y = shove u (lifted Ω j) := by
  rintro ⟨y,t⟩
  refine h ⟨fun i => y i-Ω.home j i,?_⟩
  funext i
  have a := congrFun t i
  simp only [shove,times,lifted,Nat.cast_mul] at a
  rw [times,mul_sub,a,add_sub_cancel_right]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem direct_push {K : Type} [NontriviallyNormedField K] (u : Small Ω → K)
    (f : Ω.Axis → Bool) (v : Ω.Axis → ℤ) (i : Ω.Axis) (c : K) :
    direct (lifted Ω) i c (read (push u) f) (times v) =
      (factor Ω:K) * direct Ω.home i c (read u f) v := by
  rw [direct,direct,read_push,mul_add,Finset.mul_sum]
  congr 1
  · rw [times,Int.cast_mul,Int.cast_natCast,mul_assoc]
  refine sum_congr rfl (fun j _ => ?_)
  rw [leg,leg,shove_times,read_push,lifted,Nat.cast_mul]
  ring
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem direct_off {K : Type} [NontriviallyNormedField K] (u : Small Ω → K)
    (f : Ω.Axis → Bool) (v : Ω.Axis → ℤ) (i : Ω.Axis) (c : K) (h : ¬∃ y, times y = v) :
    direct (lifted Ω) i c (read (push u) f) v = 0 := by
  rw [direct,read_off _ _ _ h,mul_zero,zero_add]
  exact sum_eq_zero fun j _ => by rw [leg,read_off _ _ _ (shove_off h j),mul_zero]
end Stretch
end GLPrime.DW
end
end
-- Dwork.Frobenius
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
variable {Ω : Spec} {k p : ℕ}
open R46 (pick has_readFine)
variable {Ω : Spec} {p : ℕ}
namespace Stretch
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem move_lifted (a : Ω.Seed → ℕ) (i : Ω.Axis) :
    move (lifted Ω) a i = factor Ω * move Ω.home a i := by
  simp only [move,lifted,Finset.mul_sum,mul_assoc]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem shift {a : Ω.Seed → ℕ} {u v : Ω.Axis → ℤ} :
    Step (lifted Ω) p a (times u) (times v) ↔ Step Ω.home p a u v := by
  have g : (factor Ω:ℤ) ≠ 0 := by exact_mod_cast (factor_pos Ω).ne'
  unfold Step
  apply forall_congr'
  intro i
  rw [move_lifted,Nat.cast_mul,times,times,← mul_add,mul_left_comm (p:ℤ),
    mul_right_inj' g]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem shift_only {a : Ω.Seed → ℕ} {u v : Ω.Axis → ℤ}
    (h : Step (lifted Ω) p a u (times v)) :
    ∃ y, times y = u := by
  refine ⟨fun i => (p:ℤ)*v i-move Ω.home a i,?_⟩
  funext i
  have q := h i
  rw [move_lifted,Nat.cast_mul,times,mul_left_comm (p:ℤ)] at q
  rw [times,mul_sub,← q,add_sub_cancel_right]
variable {K : Type} [NontriviallyNormedField K] (hp : 0 < p) (a : Ω.Seed → ℕ)
    (f : Small Ω → K)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pick_eval (x : Small Ω) :
    pick (flat Ω) (lifted Ω) hp a (push f) (embedKey x) =
    pick (flat Ω) Ω.home hp a f x := by
  rw [pick,pick]
  by_cases e : ∃ y, (jump (flat Ω) Ω.home hp a).hit x y
  · obtain ⟨y,t⟩ := e
    have r : (jump (flat Ω) (lifted Ω) hp a).hit (embedKey x) (embedKey y) :=
      ⟨t.1,shift.mpr t.2⟩
    rw [Slot.get _ r,Slot.get _ t,push_eval]
  rw [Slot.off _ e]
  by_cases u : ∃ y, (jump (flat Ω) (lifted Ω) hp a).hit (embedKey x) y
  · obtain ⟨y,r⟩ := u
    rw [Slot.get _ r]
    apply push_off
    rintro ⟨v,rfl⟩
    exact e ⟨v,r.1,shift.mp r.2⟩
  exact Slot.off _ u _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem pick_off (x : Small Ω) (e : ¬∃ y, embedKey y = x) :
    pick (flat Ω) (lifted Ω) hp a (push f) x = 0 := by
  rw [pick]
  by_cases u : ∃ y, (jump (flat Ω) (lifted Ω) hp a).hit x y
  · obtain ⟨y,r⟩ := u
    rw [Slot.get _ r]
    apply push_off
    rintro ⟨v,rfl⟩
    exact e ((exists_iff x).mpr (shift_only r.2))
  exact Slot.off _ u _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem weight_larger (x : Small Ω) :
    degree (fun _ => 1) x ≤ degree (fun _ => 1) (embedKey x) := by
  apply sum_le_sum
  intro i _
  simp only [embedKey,times,one_mul,Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_left _ (factor_pos Ω)
end Stretch
end GLPrime.DW
end
end
-- Dwork.Extend
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
variable {Ω : Spec} {k p : ℕ}
open R46 (pick has_readFine)
variable {Ω : Spec} {p : ℕ}
namespace Stretch
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
    (e : Light Ω) (x : Box ℂ_[p] (Small Ω))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def rescaled : ChartFine p (flat Ω) (lifted Ω) := plain (new_valid e h)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev W := (plain h).space D
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem same_weight : (rescaled h e).space D = W D h := rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem origin_size (t : Small Ω) :
    ‖push ((W D h).get x) t‖ ≤ ‖(W D h).val t‖*‖x‖ := by
  by_cases b : ∃ u, embedKey u=t
  · obtain ⟨u,rfl⟩ := b
    rw [push_eval]
    apply ((W D h).size x u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [W,ChartFine.norm_space,ChartFine.norm_space]
    exact pow_le_pow_right₀ (base_largeFine D).le (Nat.add_le_add_right (weight_larger u) 0)
  rw [push_off _ b,norm_zero]
  positivity
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def extend := (W D h).build _ (origin_size D h x)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem evaluate :
    (W D h).get (extend (Ω:=Ω) D h x) = push ((W D h).get x) := Weight.build_get _ _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem preserved (a : High x) : High (extend (Ω:=Ω) D h x) := by
  intro v i f
  apply mul_left_cancel₀ ((W D h).nz v)
  rw [mul_zero,← Weight.get,evaluate]
  by_cases t : ∃ u, embedKey u = v
  · obtain ⟨u,rfl⟩ := t
    rw [push_eval,Weight.get,a u i f,mul_zero]
  exact push_off _ t
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem nonzero (a : x≠0) : extend (Ω:=Ω) D h x ≠ 0 := by
  intro b
  apply a
  apply (W D h).ext
  intro i
  rw [← push_eval ((W D h).get x) i,← evaluate,b,Weight.get_zero,Weight.get_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem top (a : CycleFine (plain h) D x) :
    CycleFine (rescaled h e) D (extend (Ω:=Ω) D h x) := by
  refine ⟨preserved D h x a.1, fun i => ?_⟩
  apply (diff_nullFine _ _ _).mpr
  intro v b
  change direct (lifted Ω) i D.pi (read ((W D h).get (extend (Ω:=Ω) D h x)) (raised i v)) v.pos = 0
  rw [evaluate]
  by_cases s : ∃ u : Small Ω, embedKey u = v
  · obtain ⟨u,rfl⟩ := s
    change direct _ _ _ (read _ (raised i u)) (times u.pos) = 0
    rw [direct_push (Ω:=Ω) _ _ u.pos i D.pi, (diff_nullFine _ _ _).mp (a.2 i) u b,mul_zero]
  exact direct_off (Ω:=Ω) _ _ _ i _ (mt (exists_iff _).mpr s)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem total_eval (v : Small Ω) :
    (W D h).get (((rescaled h e).packet D).total (extend (Ω:=Ω) D h x)) (embedKey v) =
    (W D h).get (((plain h).packet D).total x) v := by
  have a := has_readFine (rescaled h e) D (extend (Ω:=Ω) D h x) (embedKey v)
  change HasSum (fun j => piece D j * pick (flat Ω) (lifted Ω) hp.out.pos j
    ((W D h).get (extend (Ω:=Ω) D h x)) (embedKey v)) _ at a
  simp only [evaluate,pick_eval] at a
  exact a.unique (has_readFine (plain h) D x v)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem total_off (v : Small Ω) (s : ¬∃ u, embedKey u = v) :
    (W D h).get (((rescaled h e).packet D).total (extend (Ω:=Ω) D h x)) v = 0 := by
  have a := has_readFine (rescaled h e) D (extend (Ω:=Ω) D h x) v
  change HasSum (fun j => piece D j * pick (flat Ω) (lifted Ω) hp.out.pos j
    ((W D h).get (extend (Ω:=Ω) D h x)) v) _ at a
  simp only [evaluate,pick_off _ _ _ v s,mul_zero] at a
  exact a.unique hasSum_zero
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem eigen {z : ℂ_[p]} (a : (plain h).frob D x = z • x) :
    (rescaled h e).frob D (extend (Ω:=Ω) D h x) = z • extend (Ω:=Ω) D h x := by
  apply ((rescaled h e).space D).ext
  intro v
  rw [frob_getFine,Weight.get_smul,same_weight,evaluate]
  by_cases t : ∃ u : Small Ω, embedKey u = v
  · obtain ⟨u,rfl⟩ := t
    rw [total_eval,push_eval]
    have g := congrArg (fun y => ((plain h).space D).get y u) a
    rw [frob_getFine,Weight.get_smul] at g
    exact g
  rw [total_off _ _ _ _ _ t,push_off _ t,mul_zero,mul_zero]
end Stretch
end GLPrime.DW
end
end
-- Dwork.Amplify
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R49 (Fits Principal Minor wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (Root focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
variable {Ω : Spec} {k p : ℕ}
open R42 R43
variable [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Valid Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sent_plain [Fact (Divisible Ω)] {z : ℂ_[p]} (hz : z≠0)
    {Z : ZMod p → Scale p} (e : Z 1=D) (k : ℕ)
    {x : Box ℂ_[p] (Small Ω)} (a : CycleFine (plain h) D x)
    (l : (plain h).frob D x=z • x) (u : x≠0) :
    bigIndex k h Z (z^(k+1)) ≠ 0 := by
  obtain ⟨v,b,g,m⟩ := tensor_lift h D x hz l u k
  have s := cover_cycle h D x v m a (pow_ne_zero _ hz) g
  refine bigIndex_nonzero D k h e (s:=orient Ω k) (fun L => ?_)
    (positive_term D h (pow_ne_zero _ hz) s g b)
  rw [wide_rank _ _ (pow_ne_zero _ hz)]
  exact Int.natCast_nonneg _
open Stretch
variable {a : ℂ_[p] → ℤ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem stretch_sends (r : Light Ω)
    (t : ∀ z≠0, a z<0 → HasRoot D h z) :
    Sends a (broad (enlarge r) p) := by
  letI : Fact (Divisible (enlarge r)) := ⟨all_dvd r⟩
  obtain ⟨Z,e,v⟩ := wide_spectrum D (new_valid r h)
  intro n
  refine ⟨n+1,Nat.le_succ _,bigIndex n (new_valid r h) Z,v n,fun z hz m => ?_⟩
  obtain ⟨x,b,g,w⟩ := t z hz m
  have l : (plain h).frob D (fill x) = z • fill x := by rw [frob_fill,w,fill_scale]
  exact sent_plain D (new_valid r h) hz e n (x:=extend (Ω:=Ω) D h (fill x))
    (top D h r (fill x) (fill_cycle h D x g)) (eigen D h r _ l)
    (nonzero D h (fill x) (fill_nz _ b))
omit [Mesh p] in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem squeeze (s : Sends a (broad Ω p)) {x : ℂ} (d : coord a x < 0) :
    ‖x‖^2 ≤ (p:ℝ)^dim Ω := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  by_cases hx : x = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  refine root_cut (C:=(p:ℝ)^(dim Ω+2)) (by positivity) ?_
  intro n
  obtain ⟨k,hk,c,hc,t⟩ := s n
  have u := square_bound (by positivity) (wide_bound (Ω:=Ω) (p:=p) k)
  have l := present (a:=c) hc u.growth
  have z := l.descend u (by positivity) d hx t
  refine ⟨k,hk,?_⟩
  have y := pow_le_pow_left₀ (by positivity) z 2
  rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm k,pow_mul,pow_add,pow_mul,
    mul_comm _ ((p:ℝ)^(dim Ω+2))] at y
  exact y
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cycle_bound (r : Light Ω) (t : ∀ z≠0, a z<0 → HasRoot D h z)
    {x : ℂ} (d : coord a x < 0) : ‖x‖^2 ≤ (p:ℝ)^dim Ω :=
  squeeze (stretch_sends D h r t) d
end GLPrime.DW
end
end
-- Dwork.Relax
section
namespace GLPrime.DW
open R44 R40.PAdic Finset Filter Topology
open R45 hiding Axis Seed home Blocks Big Term inside torus gain tie amp home_cost amp_cost machine BigKey depth depth_step falls big_pushes elevate
open R46 (pick rule_oneFine has_readFine rawCut raw_limitFine)
open R47 hiding band_shove core_ready curve_link wide_link
open R48 (High CycleFine high_getFine diff_nullFine direct_zero)
open R54 (previous)
open R49 (row_zero wall wall_iff wall_closed read_witness diff_witnessFine)
open R50 (focus spot_preserves spot_range Marked Stay stay_iff marked_iff stay_proj)
open R49 (Principal Fits Minor)
open R50 (Root)
open R51
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
structure Room (Ω : Spec) (p : ℕ) [Mesh p] where
  fine : Valid Ω p
  light : Stretch.Light Ω
  a : ℕ
  alo : 1 ≤ a
  price : ∀ j, load (fun _ => a) (Ω.home j) ≤ p*(24*pitch p)
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Room Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev Board (Ω : Spec) (p : ℕ) [Fact p.Prime] [Mesh p] := Box ℂ_[p] (Tile Ω)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def cost (x : (Tile Ω)) := ∑ i, (x.pos i).natAbs
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem original_cost (x : (Tile Ω)) : degree (curveChart h.fine).r x = cost x := by
  change level (fun _ => 1) x.pos=_
  simp [level,cost]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def loose : ChartFine p (core Ω) Ω.home where
  r := fun _ => h.a
  positive := fun _ => by have := h.alo; omega
  step := (curveChart h.fine).step
  price := h.price
  large := (curveChart h.fine).large
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem loose_cost (x : (Tile Ω)) : degree (loose h).r x = h.a*cost x := by
  rw [cost,Finset.mul_sum]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev fineW := (curveChart h.fine).space D
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev wideW := (loose h).space D
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fine_norm (x : (Tile Ω)) : ‖(fineW D h).val x‖ = baseFine D^cost x := by
  rw [fineW,ChartFine.norm_space,ChartFine.charge,original_cost h]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wide_norm (x : (Tile Ω)) : ‖(wideW D h).val x‖ = baseFine D^(h.a*cost x) := by
  rw [wideW,ChartFine.norm_space,ChartFine.charge,loose_cost]
  rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem wide_le (x : (Tile Ω)) : ‖(fineW D h).val x‖ ≤ ‖(wideW D h).val x‖ := by
  rw [fine_norm,wide_norm]
  exact pow_le_pow_right₀ (base_largeFine D).le (Nat.le_mul_of_pos_left _ (by have := h.alo;omega))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def relax (x : Board Ω p) :=
  (wideW D h).build ((fineW D h).get x) (B:=‖x‖) (fun i => ((fineW D h).size x i).trans
    (mul_le_mul_of_nonneg_right (wide_le D h i) (norm_nonneg _)))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relaxed (x : Board Ω p) :
    (wideW D h).get (relax D h x) = (fineW D h).get x := Weight.build_get _ _ _
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_inj : Function.Injective (relax D h) := by
  intro x y e
  have r := congrArg (wideW D h).get e
  rw [relaxed,relaxed] at r
  exact (fineW D h).ext (congrFun r)
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Room Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def GrowthAt (x : Board Ω p) (n : ℕ) (M : ℝ) :=
  ∀ v, ‖(wideW D h).get x v‖ ≤ (baseFine D)^(n*cost v)*M
include h in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem bridge_cost {a : Ω.Seed → ℕ} {x y : Tile Ω} {n : ℕ}
    (hn : 1 ≤ n) (b : n+1 ≤ h.a)
    (e : Step Ω.home p a x.pos y.pos) :
    (n+1)*cost y ≤ 25*pitch p*order a + n*cost x := by
  have pr (j) : load (fun _ => n+1) (Ω.home j) ≤ p*(24*pitch p) :=
    le_trans (sum_le_sum (fun _ _ => Nat.mul_le_mul_right _ b)) (h.price j)
  have l := (e.level_bound (fun _ => n+1)).trans (Nat.add_le_add_left (low_load pr a) _)
  have d (v : Tile Ω) : level (fun _ => n+1) v.pos=(n+1)*cost v := by
    rw [cost,Finset.mul_sum]
    rfl
  rw [d,d,Nat.mul_assoc p (24*pitch p)] at l
  apply Nat.le_of_mul_le_mul_left _ hp.out.pos
  rw [mul_add,add_comm (p * _)]
  apply l.trans
  rw [← mul_assoc p n]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    have := Nat.mul_le_mul_right n hp.out.two_le
    omega
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem piece_cross {a : Ω.Seed → ℕ} {x y : Tile Ω} {n : ℕ}
    (hn : 1 ≤ n) (b : n+1 ≤ h.a)
    (e : (((loose h).packet D).flow.rule 1 a).hit x y) :
    ‖piece D a‖ * baseFine D ^ ((n+1)*cost y) ≤ baseFine D ^ (n*cost x) := by
  have m := bridge_cost h hn b (((loose h).first D a x y).mp e).2
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (base_largeFine D).le m) (norm_nonneg _)).trans
  rw [pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (base_posFine D).le _) (piece_boundFine D hp.out.two_le a)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem regains {x : Board Ω p} {n : ℕ} {M : ℝ}
    (hn : 1 ≤ n) (b : n+1 ≤ h.a) (u : 0 ≤ M) (g : GrowthAt D h x (n+1) M) :
    GrowthAt D h ((loose h).frob D x) n M := by
  intro i
  rw [wideW,frob_getFine]
  have r := base_posFine D
  rw [norm_mul]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (toll_le _))
  let F := (loose h).packet D
  refine le_of_tendsto (F.read_sum x i).norm (.of_forall fun s => ?_)
  refine R42.ultra_sum _ _ (by positivity) (fun a _ => ?_)
  by_cases l : ∃ j, (F.flow.rule 1 a).hit i j
  · obtain ⟨j,e⟩ := l
    rw [(F.flow.rule 1 a).get e,norm_mul]
    apply (mul_le_mul_of_nonneg_left (g j) (norm_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (piece_cross D h hn b e) u
  rw [(F.flow.rule 1 a).off l,mul_zero,norm_zero]
  positivity
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem regains_steps (x : Board Ω p) (j n : ℕ) (hn : 1 ≤ n) (hj : n+j = h.a) :
    GrowthAt D h (((loose h).frob D ^ j) x) n ‖x‖ := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,one_apply_eq_self]
    rw [Nat.add_zero] at hj
    subst n
    intro v
    rw [← wide_norm D h]
    exact (wideW D h).size x v
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact regains D h hn (by omega) (norm_nonneg x) (ih _ (by omega) (by omega))
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Room Ω p)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_zero : relax D h 0=0 := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,Weight.get_zero,Weight.get_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_iff (x : Board Ω p) (v : (Tile Ω)) : relax D h x v=0 ↔ x v=0 := by
  rw [← row_zero (wideW D h),relaxed,row_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_marked (x : Board Ω p) (B : Faces Ω.Axis) :
    Marked B (relax D h x) ↔ Marked B x := by
  simp only [Marked,ne_eq,relax_iff]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_diff (i : Ω.Axis) (x : Board Ω p) :
    R47.diffFine (loose h) D i (relax D h x) = relax D h (R47.diffFine (curveChart h.fine) D i x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,wideW,fineW,diff_getFine,diff_getFine]
  rw [show ((loose h).space D).get (relax D h x)=_ from relaxed D h x]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_total (x : Board Ω p) :
    ((loose h).packet D).total (relax D h x) = relax D h (((curveChart h.fine).packet D).total x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed]
  have g := ((loose h).packet D).read_sum (relax D h x) v
  rw [show ((loose h).packet D).S.U.get (relax D h x)=_ from relaxed D h x] at g
  exact g.unique (((curveChart h.fine).packet D).read_sum x v)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_frob (x : Board Ω p) :
    (loose h).frob D (relax D h x) = relax D h ((curveChart h.fine).frob D x) := by
  apply (wideW D h).ext
  intro v
  rw [relaxed,ChartFine.frob,ChartFine.frob,mul_apply_eq_comp,mul_apply_eq_comp,relax_total,
    adjusted.read _ (fun _ => rfl),adjusted.read _ (fun _ => rfl),relaxed]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem smooth (x : Board Ω p) : ∃ y, ((loose h).frob D ^ (h.a-1)) x=relax D h y := by
  let f := ((loose h).frob D ^ (h.a-1)) x
  have l (i) : ‖(wideW D h).get f i‖ ≤ ‖(fineW D h).val i‖*‖x‖ := by
    rw [fine_norm]
    simpa only [one_mul] using regains_steps D h x (h.a-1) 1 le_rfl
      (by have := h.alo;omega) i
  let y := (fineW D h).build _ l
  refine ⟨y,?_⟩
  apply (wideW D h).ext
  intro i
  rw [relaxed]
  exact congrFun (Weight.build_get _ _ _) i |>.symm
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem relax_power (n : ℕ) (x : Board Ω p) :
    ((loose h).frob D ^ n) (relax D h x) = relax D h (((curveChart h.fine).frob D ^ n) x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
  | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,relax_frob]
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Room Ω p)
variable (C : ChartFine p (core Ω) Ω.home) (S : Set Ω.Axis) (i : Ω.Axis) (B : Faces Ω.Axis)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev fixed := Stay S (R47.diffFine C D) B
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fixed_stable : Keeps (fixed D C S B) (C.frob D).toLinearMap := by
  intro x r
  change C.frob D x ∈ fixed D C S B
  rw [fixed,stay_iff,marked_iff] at r ⊢
  refine ⟨?_,fun j e => ?_⟩
  · rw [← mul_apply_eq_comp,(section_frobFine C D B).eq,mul_apply_eq_comp,r.1]
  rw [← mul_apply_eq_comp,(diff_linkFine C D j core_ready).eq,mul_apply_eq_comp,r.2 j e,map_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fixed_relax (x : Board Ω p) :
    relax D h x ∈ fixed D (loose h) S B ↔ x ∈ fixed D (curveChart h.fine) S B := by
  rw [fixed,fixed,stay_iff,stay_iff,relax_marked]
  exact and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ => by
    rw [relax_diff,← (relax_inj D h).eq_iff (a:=(R47.diffFine (curveChart h.fine) D j) x) (b:=0),relax_zero])
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def Pre :=
  ∀ y∈fixed D (curveChart h.fine) S (lowOn S i),
    ∃ x∈fixed D (loose h) S (highOn S i), R47.diffFine (loose h) D i x = relax D h y
end
end
section
noncomputable section
variable {Ω : Spec}
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Room Ω p)
variable {z : ℂ_[p]} (hz : z≠0) {S : Set Ω.Axis} {i : Ω.Axis}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem iterate_pre (B : Faces Ω.Axis) (C : ChartFine p (core Ω) Ω.home) (n : ℕ)
    {y : Board Ω p} (hz : z≠0) (a : y ∈ carrierFine C D z S B) :
    ∃ w ∈ fixed D C S B, (C.frob D ^ n) w = y := by
  induction n generalizing y with
  | zero => exact ⟨y,a.2,by rw [pow_zero,one_apply_eq_self]⟩
  | succ n ih =>
    have m : Keeps (carrierFine C D z S B) (C.frob D).toLinearMap := by
      intro x b
      exact ⟨carried_byFine C D z (Commute.refl _) b.1,fixed_stable D C S B _ b.2⟩
    obtain ⟨u,r,v⟩ := previous m hz a a.1
    obtain ⟨w,s,t⟩ := ih r
    refine ⟨w,s,?_⟩
    rw [pow_succ',mul_apply_eq_comp,t]
    exact v
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem fixed_power (B : Faces Ω.Axis) (C : ChartFine p (core Ω) Ω.home) (n : ℕ)
    {y : Board Ω p} (a : y ∈ fixed D C S B) :
    (C.frob D ^ n) y ∈ fixed D C S B := by
  induction n with
  | zero => rwa [pow_zero,one_apply_eq_self]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact fixed_stable D C S B _ ih
include hz in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem Pre.onto (l : Pre D h S i) : OntoFine (curveChart h.fine) D z S i := by
  intro y a
  have := box_ultra (K:=ℂ_[p]) (I:=(Tile Ω))
  obtain ⟨R⟩ := (focus ((curveChart h.fine).approx D) hz).1
  obtain ⟨t,g,r⟩ := iterate_pre D (lowOn S i) (curveChart h.fine) (h.a-1) hz a
  obtain ⟨x,m,e⟩ := l t g
  obtain ⟨u,w⟩ := smooth D h x
  have k := fixed_power D (highOn S i) (loose h) (h.a-1) m
  rw [w,fixed_relax] at k
  have v : R47.diffFine (curveChart h.fine) D i u=y := by
    apply relax_inj D h
    rw [← relax_diff,← w,← mul_apply_eq_comp,
      ((diff_linkFine (loose h) D i core_ready).pow_right (h.a-1)).eq,
      mul_apply_eq_comp,e,relax_power,r]
  have b := stay_proj R (section_frobFine (curveChart h.fine) D (highOn S i))
    (A:=R47.diffFine (curveChart h.fine) D) (fun j _ => curve_link h.fine D j) u k
  exact ⟨R.P u,⟨R.into _,b⟩,by
    rw [← R.follows (curve_link h.fine D i),v,R.fix _ a.1]⟩
end
end
end GLPrime.DW
end
-- Dwork.Target
section
noncomputable section
namespace GLPrime.DW
open R44 R40.PAdic R51 Module Finset
open R45 hiding Axis Seed home
open R47 (raised set_self set_else diff_swapFine diff_linkFine)
open R49 (diff_witnessFine)
variable {Ω : Spec} {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (h : Room Ω p)
variable {z : ℂ_[p]} {S : Set Ω.Axis} {i : Ω.Axis}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def Cleared (S : Set Ω.Axis) : Prop :=
  ∀ z : ℂ_[p], z ≠ 0 → eCharFine (curveChart h.fine) D z ∅ = eCharFine (curveChart h.fine) D z S
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem cleared_empty : Cleared D h ∅ := fun _ _ => rfl
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem Cleared.more (a : Cleared D h S) (e : i ∉ S) (u : Pre D h S i) :
    Cleared D h (insert i S) := fun z hz =>
  (a z hz).trans (eChar_stepFine _ _ _ _ _ hz core_ready e (u.onto _ _ hz))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
abbrev held (z : ℂ_[p]) (S : Set Ω.Axis) (F : Faces Ω.Axis) :=
  carrierFine (curveChart h.fine) D z S F
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem last_maps (e : i ∉ S) (z : ℂ_[p]) (x : Board Ω p)
    (a : x ∈ held D h z S (highOn S i)) :
    R47.diffFine (curveChart h.fine) D i x ∈ held D h z S (lowOn S i) := by
  rw [held, carriedFine] at a ⊢
  refine ⟨carried_byFine _ _ _ (curve_link h.fine D i) a.1,?_,?_⟩
  · intro v t
    obtain ⟨r,w,l,k,_⟩ := diff_witnessFine _ _ _ _ _ t
    have g := a.2.1 w l
    rw [k] at g
    exact (low_add _ _ e _).mpr ⟨r,g⟩
  intro j t
  rw [← mul_apply_eq_comp,(diff_swapFine _ _ _ core_ready i).eq,mul_apply_eq_comp,a.2.2 j t,map_zero]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem last_kernel (e : insert i S = Set.univ) {x : Board Ω p}
    (m : x ∈ held D h z S (highOn S i)) (g : x ≠ 0)
    (r : R47.diffFine (curveChart h.fine) D i x = 0) : HasRoot D h.fine z := by
  have t := (higher_iffFine (curveChart h.fine) D i z S).mpr ⟨m,r⟩
  rw [e] at t
  have a := fixed_stable D (curveChart h.fine) Set.univ (allOn Set.univ)
  obtain ⟨y,k,u,l⟩ := R54.extract (z:=z) a t.2 g t.1
  have r : y ∈ R50.Root ((curveChart h.fine).frob D) z := by
    rw [R50.Root,Module.End.mem_maxGenEigenspace]
    refine ⟨1,?_⟩
    rw [pow_one]
    exact sub_eq_zero.mpr l
  exact ⟨y,u,((carrier_endFine _ _ _).mp ⟨r,k⟩).2,l⟩
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem low_scalar (e : insert i S = Set.univ) (x : Board Ω p)
    (m : x ∈ held D h z S (lowOn S i)) :
    parity p (core Ω) x = (-((-1:ℂ_[p])^dim Ω)) • x := by
  apply box_ext
  intro v
  rw [signed,Equiv.refl_apply]
  change _ = -((-1:ℂ_[p])^dim Ω) * x v
  by_cases t : x v = 0
  · rw [t,mul_zero,mul_zero]
  have g := m.2.1 v t
  have j (a) : raised i v a = true := by
    have q : a ∈ insert i S := e.symm ▸ Set.mem_univ _
    rw [raised]
    by_cases b : a=i
    · subst a
      exact set_self _ _ _
    rw [set_else b _ _]
    exact g.1 _ ((Set.mem_insert_iff.mp q).resolve_left b)
  have w := flip_sign (p:=p) i v g.2
  have l : sign ℂ_[p] (raised i v) = (-1:ℂ_[p])^dim Ω := by
    simp only [sign,j,ite_true,prod_const,card_univ,dim]
  rw [← l, w,neg_neg]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem high_scalar (e : insert i S = Set.univ) (x : Board Ω p)
    (m : x ∈ held D h z S (highOn S i)) :
    parity p (core Ω) x = ((-1:ℂ_[p])^dim Ω) • x := by
  apply end_signFine
  intro v j b
  by_contra t
  have m' := (high_insert i S v.face).mp (m.2.1 v t)
  rw [e] at m'
  exact Bool.false_ne_true (b.symm.trans (m' j (Set.mem_univ _)))
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem sign_formula (hz : z ≠ 0) (a : Cleared D h S) (e : insert i S = Set.univ) :
    ((-1:ℤ)^dim Ω) * (curveChart h.fine).euler D z =
      (finrank ℂ_[p] (held D h z S (highOn S i)) : ℤ) -
      (finrank ℂ_[p] (held D h z S (lowOn S i)) : ℤ) := by
  have := finite_carrierFine (curveChart h.fine) D z S hz (allOn S)
  have := finite_carrierFine (curveChart h.fine) D z S hz (lowOn S i)
  have := finite_carrierFine (curveChart h.fine) D z S hz (highOn S i)
  have b := (p_shortFine (curveChart h.fine) D i z S).trace
    (parity_stableFine _ _ _ _ _) (B:=(parity p (core Ω)).toLinearMap)
      (fun w _ => cut_parityFine i w)
  have l := a z hz
  rw [char_startFine _ _ _ hz,eCharFine,b,tr_scalar _ _ _ (low_scalar D h e),
    tr_scalar _ _ _ (high_scalar D h e)] at l
  apply Int.cast_injective (α:=ℂ_[p])
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_sub,
    Int.cast_natCast,held]
  rw [l,mul_add,neg_mul,mul_neg,← mul_assoc,← mul_assoc,← mul_pow,neg_mul_neg,
    one_mul,one_pow,one_mul,add_comm,sub_eq_add_neg]
  simp only [one_mul,held]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem gain_root (hz : z ≠ 0) (a : Cleared D h S) (e : insert i S = Set.univ)
    (g : i ∉ S) (b : 0 < ((-1:ℤ)^dim Ω) * (curveChart h.fine).euler D z) :
    HasRoot D h.fine z := by
  rw [sign_formula D h hz a e,sub_pos] at b
  have t : finrank ℂ_[p] (held D h z S (lowOn S i)) <
      finrank ℂ_[p] (held D h z S (highOn S i)) := by exact_mod_cast b
  have := finite_carrierFine (curveChart h.fine) D z S hz (lowOn S i)
  obtain ⟨x,m,u,r⟩ := R64.large_kernel (R47.diffFine (curveChart h.fine) D i).toLinearMap
    (last_maps D h g z) t
  exact last_kernel D h e m u r
end GLPrime.DW
end
-- Dwork.Ceiling
section
noncomputable section
namespace GLPrime.DW
open R40.PAdic R42 R43 R45 Filter Finset
variable {Ω : Spec} {p : ℕ} [hp : Fact p.Prime] [R44.Mesh p] {a : ℂ_[p] → ℤ} {f : ℕ → ℤ}
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
def direction (Ω : Spec) : ℤ := -((-1:ℤ)^dim Ω)
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem direction_sq (Ω : Spec) : direction Ω * direction Ω = 1 := by
  rw [direction,neg_mul_neg,← mul_pow,neg_mul_neg,one_mul,one_pow]
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 550000 in
theorem ceiling (D : Scale p) (h : Room Ω p) {S : Set Ω.Axis} {i : Ω.Axis}
    (l : Cleared D h S) (e : insert i S = Set.univ) (g : i ∉ S)
    (u : ∀ n : ℕ, 0 < n → Traced (parity p (core Ω) * (curveChart h.fine).frob D ^ n)
        ((direction Ω * f n : ℤ) : ℂ_[p])) :
    OGP.Dw.BoundedBelow p (dim Ω) f := by
  let C := curveChart h.fine
  let a (z : ℂ_[p]) := direction Ω * C.euler D z
  have b : Expands f a := by
    have t := (C.expansion D u).mul (direction Ω : ℂ_[p])
    refine R45.agree t (fun n _ => ?_) (fun z _ => ?_)
    · simp only [Pi.smul_apply,smul_eq_mul,← Int.cast_mul,← mul_assoc,direction_sq,one_mul]
    simp only [a,Pi.smul_apply,smul_eq_mul,Int.cast_mul]
  have t : ∀ z≠0, a z < 0 → HasRoot D h.fine z := by
    intro z hz v
    apply gain_root D h hz l e g
    change direction Ω * (curveChart h.fine).euler D z < 0 at v
    rwa [direction,neg_mul,neg_lt_zero] at v
  exact ⟨a,b,fun _ d => cycle_bound D h.fine h.light t d⟩
end GLPrime.DW
end
-- OddBox.Layout
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
class Design (f : Family) where
  T : Tune
  odd : 2 < T.p
  ample : T.U * (mult T.p*f.degreeBound) ≤ T.L
theorem odd_transport {p : ℕ} (h : Odd p) (x y : ℤ) (d : ℕ) (e : 2 ∣ d)
    (t : x + (d:ℤ) = (p:ℤ)*y) :
    (∃ n : ℤ, x=2*n+1) ↔ ∃ n : ℤ, y=2*n+1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_mul,one_mul,mul_assoc] at t
  constructor <;> rintro ⟨n,a⟩
  · exact ⟨(y-1)/2,by omega⟩
  exact ⟨(x-1)/2,by omega⟩
variable [b : Design f] (m : f.G → ℕ)
abbrev layout : Spec where
  Axis := f.V
  Seed := Seed m
  axF := inferInstance
  axD := inferInstance
  sdF := inferInstance
  sdD := inferInstance
  home := powers m
  band := band
  T := b.T
  cost := fun j => (load_le m j b.T.U).trans ((Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _
    (mult_pos b.T.p))).trans b.ample)
  stable := (spec m).stable
  close := by
    intro p hp l a u v e
    let : Fact p.Prime := ⟨hp⟩
    have q := b.odd
    refine forall_congr' fun i => forall_congr' fun h => ?_
    exact odd_transport (hp.odd_of_ne_two (by omega)) _ _ _ (dvd_sum
      (fun j _ => dvd_mul_of_dvd_left (powers_even m j h) _)) (e i)
  anchor := none
theorem light : Stretch.Light (layout m) := by
  intro j
  change (∑ i, b.T.U * (mult b.T.p * powers m j i)) ≤ b.T.L
  simp only [← Nat.mul_assoc]
  apply (load_le m j (b.T.U * mult b.T.p)).trans
  rw [Nat.mul_assoc]
  exact b.ample
end GLPrime.DW.Family
end
end
-- OddBox.Moments
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
variable {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p)
def slack (p : ℕ) [Fact p.Prime] [Mesh p] := (flexible_loss p (Rows.charge p)).choose
theorem factorial_limit (n : ℕ) :
    ‖D.basis n‖ ≤ baseFine D^(n+slack p) := by
  rw [rate]
  exact pow_le_pow_right₀ (base_largeFine D).le ((flexible_loss p (Rows.charge p)).choose_spec n)
theorem gaussian_limit (h : 2 < p) (n : ℕ) :
    ‖D.gauss n‖ ≤ baseFine D^(2*n+slack p) ∧
    ‖(D.gauss n)⁻¹‖ ≤ baseFine D^(2*n+slack p) := by
  have e : ‖(4:ℂ_[p])‖ = 1 := by
    rw [show (4:ℂ_[p])=2*2 by norm_num,norm_mul,two_unit h,one_mul]
  rw [Scale.gauss,norm_inv,norm_div,norm_mul,norm_inv,norm_pow,norm_neg,e,one_pow,
    inv_one,one_mul,inv_div]
  constructor
  · exact (div_le_self (norm_nonneg _) (basis_lower D _)).trans (factorial_limit D _)
  exact (div_le_self (norm_nonneg _) (basis_lower D _)).trans
    ((factorial_limit D n).trans (pow_le_pow_right₀ (base_largeFine D).le (by omega)))
def surplus (p : ℕ) [Fact p.Prime] [Mesh p] := slack p+2+Rows.charge p
theorem odd_limit (h : 2 < p) (n : ℕ) :
    ‖D.odd n‖ ≤ baseFine D^(2*n+surplus p) ∧
    ‖(D.odd n)⁻¹‖ ≤ baseFine D^(2*n+surplus p) := by
  obtain ⟨u,v⟩ := gaussian_limit D h (n+1)
  rw [Scale.odd,norm_inv,norm_mul,norm_mul,norm_neg,two_unit h,one_mul,
    mul_inv_rev,← norm_inv,← norm_inv]
  constructor
  · exact (mul_le_of_le_one_left (norm_nonneg _) D.w_lt.le).trans
      (u.trans (pow_le_pow_right₀ (base_largeFine D).le (by unfold surplus; omega)))
  rw [surplus,← Nat.add_assoc,pow_add,Rows.charge,rate_pi]
  exact mul_le_mul_of_nonneg_right
    (v.trans (pow_le_pow_right₀ (base_largeFine D).le (by omega))) (norm_nonneg _)
end GLPrime.DW.Family
end
end
-- OddBox.Room
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
def stretchFee (f : Family) := 2*(f.degreeBound+1)
def outward (f : Family) (p : ℕ) [Mesh p] := pitch p / (f.degreeBound+1)
def needed (f : Family) (p : ℕ) :=
  ∑ i, required p (stretchFee f) (f.pair i) (input f) (input f)
structure Enough (f : Family) [b : Design f] (p : ℕ) [Mesh p] : Prop where
  char : p = b.T.p
  size : pitch p = b.T.L
  speed : budget f (input f) ≤ outward f p
  reserve : needed f p ≤ pitch p
theorem can_fit (f : Family) (p : ℕ) [hp : Fact p.Prime] (h : 2 < p) :
    ∃ b : Design f, ∃ m : Mesh p, @Enough f b p m := by
  let n := budget f (input f) * (f.degreeBound+1) + needed f p + mult p*f.degreeBound
  obtain ⟨T,e,g,b⟩ := Tune.large p hp.out n
  have a : T.U*(mult T.p*f.degreeBound) ≤ T.L := by
    rw [e]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans g
  letI v : Design f := ⟨T,by rwa [e],a⟩
  letI m : Mesh p := ⟨T.L,T.Lpos⟩
  refine ⟨v,m,e.symm,rfl,(Nat.le_div_iff_mul_le (show 0 < f.degreeBound+1 by omega)).mpr ?_,?_⟩
  · exact le_trans (by unfold n;omega) b
  exact le_trans (by unfold n;omega) b
variable [b : Design f] {p : ℕ} [Mesh p] (q : Enough f p)
include q in
theorem margin_size : input f ≤ outward f p :=
  (Nat.le_add_right _ _).trans q.speed
include q in
theorem enough : pitch p ≤ stretchFee f * outward f p := by
  have e := margin_size q
  rw [input] at e
  have u := Nat.le_mul_of_pos_right (f.degreeBound+1) (by omega : 0 < outward f p)
  have g := Nat.mod_lt (pitch p) (show 0 < f.degreeBound+1 by omega)
  have t := Nat.div_add_mod (pitch p) (f.degreeBound+1)
  rw [stretchFee,Nat.mul_assoc]
  unfold outward at *
  omega
include q in
theorem fit_block (i : f.I) :
    required p (stretchFee f) (f.pair i) (input f) (input f) ≤ pitch p :=
  (single_le_sum (f:=fun i => required p (stretchFee f) (f.pair i) (input f) (input f))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans q.reserve
include q in
theorem enough_parameter : input f * f.R.natDegree ≤ pitch p := by
  apply le_trans (Nat.mul_le_mul (margin_size q)
    (show f.R.natDegree ≤ f.degreeBound+1 by unfold degreeBound; omega))
  exact Nat.div_mul_le_self _ _
def roomFine (m : f.G → ℕ) (a : Enough f p) : Room (layout m) p where
  fine := ⟨a.char,a.size⟩
  light := light m
  a := outward f p + slope f
  alo := by have e := margin_size a; rw [input] at e; omega
  price := by
    intro j
    apply (load_le m j _).trans
    have u := margin_size a
    rw [input] at u
    have v := Nat.div_mul_le_self (pitch p) (f.degreeBound+1)
    change outward f p * (f.degreeBound+1) ≤ _ at v
    have w := Nat.mul_le_mul_right f.degreeBound (by omega : slope f ≤ outward f p)
    rw [Nat.mul_succ] at v
    rw [Nat.add_mul]
    have y := Nat.le_mul_of_pos_left (24*pitch p) (show 0<p from a.char.symm ▸ b.T.prime.pos)
    omega
theorem largeFine (m : f.G → ℕ) (h : Room (layout m) p) : 2 < p := by
  rw [h.fine.char]
  exact b.odd
end GLPrime.DW.Family
end
end
-- OddBox.Weights
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 R47 R51 Finset
open R45 (ChartFine)
variable {f : Family} [Design f] {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (m : f.G → ℕ)
  (h : Room (layout m) p)
def extraFine (f : Family) (p : ℕ) [Fact p.Prime] [Mesh p] := (surplus p)*Fintype.card f.G
theorem weight_boundFine (h : 2 < p) (b : f.V → Bool) (w : f.Addr) :
    ‖weight D b w‖ ≤ baseFine D^(extraFine f p+slope f*mass w) ∧
    ‖(weight D b w)⁻¹‖ ≤ baseFine D^(extraFine f p+slope f*mass w) := by
  have one (g : f.G) :
      ‖weightAt D (b (ga g)) (w (ga g))‖ ≤ baseFine D^(8*mass w+(surplus p)) ∧
      ‖(weightAt D (b (ga g)) (w (ga g)))⁻¹‖ ≤ baseFine D^(8*mass w+(surplus p)) := by
    have a : w (ga g) ≤ mass w := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_univ _)
    unfold weightAt
    split
    · unfold surplus
      have u := gaussian_limit D h (w (ga g))
      exact u.imp (fun x => x.trans (pow_le_pow_right₀ (base_largeFine D).le (by omega)))
        (fun x => x.trans (pow_le_pow_right₀ (base_largeFine D).le (by omega)))
    have u := odd_limit D h (w (ga g))
    exact u.imp (fun x => x.trans (pow_le_pow_right₀ (base_largeFine D).le (by omega)))
      (fun x => x.trans (pow_le_pow_right₀ (base_largeFine D).le (by omega)))
  have e : baseFine D^(extraFine f p+slope f*mass w) =
      ∏ _ : f.G, baseFine D^(8*mass w+(surplus p)) := by
    rw [prod_const,card_univ,← pow_mul]
    unfold extraFine OGP.Dw.Family.slope
    congr 1
    ring
  rw [e,weight,norm_prod,← Finset.prod_inv_distrib,norm_prod]
  exact ⟨prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun g _ => (one g).1),
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun g _ => (one g).2)⟩
abbrev gallery (m : f.G → ℕ) (p : ℕ) [Mesh p] :=
  ChartFine p (core (layout m)) (powers m)
def arraysFine (C : gallery m p) (x : Board (layout m) p) :=
  table m D ((C.space D).get x)
theorem arrays_extFine (C : gallery m p) {x y : Board (layout m) p}
    (e : ∀ b, arraysFine D m C x b = arraysFine D m C y b) : x = y :=
  (C.space D).ext (congrFun (table_ext m D e))
theorem arrays_zeroFine (C : gallery m p) (b : f.faces) : arraysFine D m C 0 b = 0 := by
  funext w
  erw [arraysFine,table,Weight.get]
  change _ * (_ * 0) = 0
  simp
theorem arrays_markedFine (C : gallery m p) (x : Board (layout m) p) (B : f.faces → Prop) :
    R50.Marked B x ↔ ∀ b, ¬ B b → arraysFine D m C x b = 0 := by
  constructor
  · intro v b a
    funext w
    have r : x (stamp m b w) = 0 := by
      by_contra t
      exact a (v _ t)
    erw [arraysFine,table,(R49.row_zero _ _ _).mpr r,mul_zero]
    rfl
  intro v y a
  by_contra e
  have q := congrFun (v y.face e) (addr m y)
  change (weight D y.face (addr m y))⁻¹ * (C.space D).get x (stamp m y.face (addr m y)) = 0 at q
  rw [stamp_addr m y] at q
  exact a ((R49.row_zero _ _ _).mp
    ((mul_eq_zero.mp q).resolve_left (inv_ne_zero (weight_ne D y.face _))))
theorem fine_tameFine (x : Board (layout m) p) (b : f.faces) :
    tameFine D (input f) (arraysFine D m (curveChart h.fine) x b) := by
  obtain ⟨n,l⟩ := pow_unbounded_of_one_lt ‖x‖ (base_largeFine D)
  refine ⟨extraFine f p + Fintype.card f.V + n,fun w => ?_⟩
  have k := (fineW D h).size x (stamp m b w)
  erw [fine_norm D h (stamp m b w)] at k
  have e := (weight_boundFine D (largeFine m h) b w).2
  change ‖(weight D b w)⁻¹ * (fineW D h).get x (stamp m b w)‖ ≤ _
  rw [norm_mul]
  apply (mul_le_mul e (k.trans (mul_le_mul_of_nonneg_left l.le
    (pow_nonneg (base_posFine _).le _))) (norm_nonneg _) (pow_nonneg (base_posFine _).le _)).trans
  rw [← pow_add,← pow_add]
  apply pow_le_pow_right₀ (base_largeFine D).le
  rw [input,Nat.add_mul]
  have v : cost (Ω:=layout m) (stamp m b w) ≤ 2*mass w + Fintype.card f.V := (stamp_cost m b w).2
  omega
theorem tame_wideFine (a : outward f p + slope f ≤ h.a) {X : f.faces → f.Store p}
    (x : ∀ b, tameFine D (outward f p) (X b)) :
    ∃ y : Board (layout m) p, ∀ b, arraysFine D m (loose h) y b = X b := by
  choose n e using x
  let B := baseFine D^(extraFine f p + ∑ b, n b)
  have k (v : Tile (layout m)) :
      ‖realize m D X v‖ ≤ ‖(wideW D h).val v‖ * B := by
    erw [wide_norm,realize,norm_mul]
    apply (mul_le_mul (weight_boundFine D (largeFine m h) v.face (addr m v)).1 (e v.face (addr m v))
      (norm_nonneg _) (pow_nonneg (base_posFine _).le _)).trans
    unfold B
    rw [← pow_add,← pow_add]
    apply pow_le_pow_right₀ (base_largeFine D).le
    have h₀ := Nat.mul_le_mul a (show mass (addr m v) ≤ cost v from addr_cost m v)
    rw [Nat.add_mul] at h₀
    have d : n v.face ≤ ∑ b, n b := single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (mem_univ (α:=f.faces) v.face)
    omega
  let y := (wideW D h).build (realize m D X) (B:=B) k
  refine ⟨y,fun b => ?_⟩
  change table m D ((wideW D h).get y) b = _
  rw [show (wideW D h).get y = _ from Weight.build_get _ _ k,table_realize]
end GLPrime.DW.Family
end
-- OddBox.Preimage
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 R47 R51 Finset
variable {f : Family} [Design f] {p : ℕ} [hp : Fact p.Prime] [Mesh p] (D : Scale p) (m : f.G → ℕ)
  (h : Room (layout m) p)
variable (C : gallery m p) {v : f.V} {S : Set f.V}
theorem diff_table_offFine (x : Board (layout m) p) {b : f.faces} (e : b v = true) :
    arraysFine D m C (R47.diffFine C D v x) b = 0 := by
  funext w
  erw [arraysFine,table,diff_getFine]
  rw [show (stamp m b w).face v = true from e,ite_eq_left rfl,mul_zero]
  rfl
theorem diff_table_onFine (x : Board (layout m) p) {b : f.faces} (e : b v = false)
    (a : Formula D m v) :
    arraysFine D m C (R47.diffFine C D v x) b =
      delta D m v (arraysFine D m C x (setAt v true b)) := by
  funext w
  erw [arraysFine,table,diff_getFine]
  rw [show (stamp m b w).face v = false from e,ite_eq_right (by decide)]
  have k := a ((C.space D).get x) b w e
  exact (congrArg ((weight D b w)⁻¹ * ·) k).trans
    (inv_mul_cancel_left₀ (weight_ne D b w) _)
theorem fixed_iffFine (B : f.faces → Prop) (b : ∀ e, B e → allOn S e)
    (a : ∀ v ∈ S, Formula D m v) (x : Board (layout m) p) :
    x ∈ fixed D C S B ↔
      (∀ e, ¬ B e → arraysFine D m C x e = 0) ∧ (∀ e, arraysFine D m C x e ∈ old D m S) := by
  rw [fixed,R50.stay_iff,arrays_markedFine]
  refine and_congr_right fun g => ⟨fun t e => ?_,fun t v k => ?_⟩
  · rw [old_iff]
    intro v h
    cases u : e v
    · have j : ¬ B e := fun d => Bool.false_ne_true (u.symm.trans (b e d v h))
      rw [g e j,map_zero]
    have q := diff_table_onFine D m C x (set_self v false e) (a v h)
    rw [t v h,arrays_zeroFine,set_twice,set_no u] at q
    exact q.symm
  apply arrays_extFine D m C
  intro e
  rw [arrays_zeroFine]
  cases d : e v
  · rw [diff_table_onFine D m C x d (a v k)]
    exact (old_iff D m S _).mp (t _) v k
  exact diff_table_offFine _ _ _ _ d
theorem tame_zeroFine (r : ℕ) : tameFine D r (0 : f.Store p) := by
  refine ⟨0,fun w => ?_⟩
  rw [Pi.zero_apply,norm_zero]
  exact pow_nonneg (base_posFine _).le _
theorem lifts_preFine (e : v ∉ S) (a : ∀ j ∈ S, Formula D m j) (c : Formula D m v)
    (b : outward f p + slope f ≤ h.a) (l : LiftsFine D m S v (input f) (outward f p)) :
    Pre D h S v := by
  intro y g
  let Y := arraysFine D m (curveChart h.fine) y
  obtain ⟨g₁,g₂⟩ := (fixed_iffFine D m (curveChart h.fine) (lowOn S v) (fun _ z => z.1) a y).mp g
  have solv (d : f.faces) :
      ∃ z ∈ old D m S, tameFine D (outward f p) z ∧ delta D m v z = Y d ∧ (¬lowOn S v d → z = 0) := by
    by_cases t : lowOn S v d
    · obtain ⟨z,s,u,w⟩ := l _ (g₂ d) (fine_tameFine D m h y d)
      exact ⟨z,s,u,w,fun j => False.elim (j t)⟩
    exact ⟨0,(old D m S).zero_mem,tame_zeroFine D _,(map_zero _).trans (g₁ d t).symm,fun _ => rfl⟩
  choose Z z₁ z₂ z₃ z₄ using solv
  let X (d : f.faces) := if d v then Z (setAt v false d) else 0
  have t (d) : tameFine D (outward f p) (X d) := by
    unfold X
    split
    · exact z₂ _
    exact tame_zeroFine D _
  obtain ⟨x,r⟩ := tame_wideFine D m h b t
  refine ⟨x,?_,?_⟩
  · apply (fixed_iffFine D m (loose h) (highOn S v) (fun _ z => z.1) a x).mpr
    constructor
    · intro d k
      rw [r]; unfold X
      split
      next u =>
        apply z₄
        intro z
        have j := ((low_add v S e _).mp z).2
        rw [set_twice,set_no u] at j
        exact k j
      rfl
    intro d
    rw [r]; unfold X
    split
    · exact z₁ _
    exact (old D m S).zero_mem
  apply arrays_extFine D m (loose h)
  intro d
  have r' : arraysFine D m (loose h) (relax D h y) d = Y d :=
    congrArg (fun z => table m D z d) (relaxed D h y)
  rw [r']
  cases u : d v
  · rw [diff_table_onFine D m (loose h) x u c,r]; unfold X; rw [set_self,ite_eq_left rfl,set_twice,set_no u,z₃]
  rw [diff_table_offFine D m (loose h) x u]
  exact (g₁ d (fun q => Bool.false_ne_true (q.2.symm.trans u))).symm
theorem clearFine (q : Enough f p) (init : m f.root = 1)
    (u : Live p f.R) (w : ∀ g, ‖(m g : ℂ_[p])‖ = 1)
    (a : ∀ v : f.V, v ≠ none → Formula D m v) :
    Cleared D (roomFine m q) (OGP.Dw.Family.other f) := by
  have l : 2 < p := largeFine m (roomFine m q)
  have b : outward f p + slope f ≤ (roomFine m q).a := le_rfl
  have step : ∀ (s : Set f.V) v, v ∉ s →
      LiftsFine D m s v (input f) (outward f p) →
      (none ∉ insert v s → Cleared D (roomFine m q) s) →
      (none ∉ insert v s → Cleared D (roomFine m q) (insert v s)) := by
    intro s v e t c z
    have h : ∀ i ∈ insert v s, Formula D m i :=
      fun i g => a i (fun m => z (m ▸ g))
    exact Cleared.more _ _ (c z) e (lifts_preFine _ _ _ e
      (fun i k => h i (Set.mem_insert_of_mem _ k)) (h v (Set.mem_insert _ _)) b t)
  have d := eliminationFine D m (input f) (outward f p) (stretchFee f) q.speed
    (fit_block q) (enough q) l init u (enough_parameter q) w
    (fun s => none ∉ s → Cleared D (roomFine m q) s) (fun _ => cleared_empty _ _)
    (fun s v e t c => step s v e t (fun z => c (fun y => z (Set.mem_insert_of_mem _ y))))
  exact d (fun k => k rfl)
end GLPrime.DW.Family
end
-- OddBox.Finite
section
noncomputable section
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R41 R42 R44 R45 Finset Filter Topology
variable {f : Family} [Design f] {p n d : ℕ} [hp : Fact p.Prime] [Mesh p] (m : f.G → ℕ)
  {F : Type} [Field F] [Fintype F] [DecidableEq F] (L : Lift p F)
variable (D : Scale p) (C : gallery m p)
include L in
theorem pool_tallyFine (two : ringChar F ≠ 2) (h : Fintype.card F = p^n) (d : ℕ) :
    (layoutFine D C.table C.large).pool (tally m ℂ_[p] (p^n)) n d =
      ∑ x : f.V → F, charMask p x * D.box L n d (fun j => monomial (small m j) x) := by
  rw [convert_poolFine,← h]
  simp only [eval_tally m L two,D.box_expand,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro k _
  rw [mul_left_comm]
variable [Algebra (ZMod p) F]
include L in
theorem tally_limitFine (two : ringChar F ≠ 2) (h : Fintype.card F = p^n)
    (e : Module.finrank (ZMod p) F = n) :
    Tendsto ((layoutFine D C.table C.large).pool (tally m ℂ_[p] (p^n)) n) atTop
      (𝓝 (total m (D.unity_primitiveFine C.large) F)) := by
  have a : Nat.card F=p^n := by rw [← Fintype.card_eq_nat_card,h]
  apply Tendsto.congr (fun d => (pool_tallyFine m L D C two h d).symm)
  exact tendsto_finsetSum _ fun x _ =>
    (D.box_limFine C.large L e a (fun j => monomial (small m j) x)).const_mul _
include L in
theorem tracedFine (two : ringChar F ≠ 2) (hn : 0 < n) (h : Fintype.card F = p^n)
    (e : Module.finrank (ZMod p) F = n) :
    Traced (parity p (core (layout m)) * C.frob D ^ n)
      (total m (D.unity_primitiveFine C.large) F) := by
  classical
  have a : 1 < p^n := one_lt_pow₀ hp.out.one_lt hn.ne'
  apply (C.packet D).traced hn signed (fun _ => sign_le _ _) (fun _ => rfl)
    adjusted (fun _ => toll_le _) _ _ (tally_limitFine m L D C two h e)
  · intro k i j y
    rw [((C.first D k i j).mp y).1]
  intro k
  simp only [Equiv.refl_apply,combine]
  exact select_tally m _ (pow_pos hp.out.pos n) a k
theorem actualFine (q : 2 < p) (hn : 0 < n) [Fintype (GaloisField p n)] [DecidableEq (GaloisField p n)] :
    Traced (parity p (core (layout m)) * C.frob D ^ n)
      (total m (D.unity_primitiveFine C.large) (GaloisField p n)) := by
  obtain ⟨L⟩ := ordinary_lift p n hn
  apply tracedFine m L D C _ hn _ (GaloisField.finrank p hn.ne')
  · rw [ringChar.eq (GaloisField p n) p]
    omega
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne']
end GLPrime.DW.Family
end
-- OddBox.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Family
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows
variable {f : Family}
theorem odd_estimate (Z : OGP.Dw.Pencil) (w : ℕ) {p : ℕ} [hp : Fact p.Prime] (q : 2 < p)
    (u : Live p Z.R) :
    OGP.Dw.BoundedBelow p (w+1+2*(w+2)) (Z.terms w p) := by
  classical
  obtain ⟨b,mh,a⟩ := can_fit (Z.system w) p q
  letI := b
  letI := mh
  let D := chooseScale p
  let m := Z.mult w p
  let r := roomFine m a
  let C := curveChart r.fine
  have c := clearFine D m a rfl u (Z.units w) (formulas D m (Z.good w))
  rw [← Z.size w]
  apply ceiling D r c (all_other _) (fun e => e rfl)
  intro n hn
  letI := Fintype.ofFinite (GaloisField p n)
  have t := actualFine m D C q hn
  rw [Z.total_count w q] at t
  have d : direction (layout m) = (-1:ℤ)^w := Z.orient w (p:=p)
  rw [Z.terms_eq,d,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,← mul_assoc]
  rw [Fintype.card_eq_nat_card,GaloisField.card _ _ hn.ne',Nat.cast_pow] at t
  exact t
end GLPrime.DW.Family
end
end
-- Residue.Live
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Reduction
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
variable {p : ℕ} [hp : Fact p.Prime]
abbrev red (p : ℕ) := mapRingHom (Int.castRingHom (ZMod p))
abbrev Fr (p : ℕ) [Fact p.Prime] := FractionRing ((ZMod p)[X])
abbrev embedding (p : ℕ) [Fact p.Prime] := algebraMap ((ZMod p)[X]) (Fr p)
abbrev special (p : ℕ) [Fact p.Prime] := (embedding p).comp (red p)
theorem embed_inj (p : ℕ) [Fact p.Prime] : Function.Injective (embedding p) :=
  IsFractionRing.injective _ _
theorem live_iff (p : ℕ) [Fact p.Prime] (P : ℤ[X]) :
    Live p P ↔ special p P ≠ 0 := (map_ne_zero_iff _ (embed_inj p)).symm
theorem live_mul {P Q : ℤ[X]} (a : Live p P) (b : Live p Q) : Live p (P*Q) := by
  rw [live_iff] at *
  rw [map_mul]
  exact mul_ne_zero a b
theorem live_trans {P : ℤ[X]} (b : Live p P) (a : ℤ) : Live p (trans a P) := by
  change (taylor a P).map _ ≠ _
  rw [map_taylor,ne_eq,taylor_eq_zero]
  exact b
theorem live_ne {P : ℤ[X]} (a : Live p P) : P ≠ 0 := fun e =>
  (live_iff p P).mp a (by rw [e,map_zero])
theorem nonzero_resultant {F : Type} [Field F] {P Q : F[X]} (m : P.Monic)
    (e : IsCoprime P Q) {n : ℕ} (b : Q.natDegree ≤ n) :
    resultant P Q P.natDegree n ≠ 0 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le b
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl,m.coeff_natDegree,one_pow,one_mul]
  exact resultant_ne_zero _ _ e
theorem live_bez {P Q : Poly} (m : P.Monic)
    (e : IsCoprime (P.map (special p)) (Q.map (special p))) :
    ∃ R, Live p R ∧ Bez P Q R := by
  obtain ⟨a,b,_,_,h⟩ := exists_mul_add_mul_eq_C_resultant P Q le_rfl (Nat.le_succ _)
    (Or.inr (Nat.succ_ne_zero _))
  refine ⟨resultant P Q P.natDegree (Q.natDegree+1),?_,a,b,by rw [mul_comm a,mul_comm b];exact h⟩
  rw [live_iff,← resultant_map_map,← m.natDegree_map (special p)]
  exact nonzero_resultant (m.map _) e (natDegree_map_le.trans (Nat.le_succ _))
def Smooth (p : ℕ) [Fact p.Prime] (P : Poly) := (P.map (special p)).Separable
theorem smooth_bez {P : Poly} (m : P.Monic) (e : Smooth p P) :
    ∃ R, Live p R ∧ Bez P (derivative P) R := by
  apply live_bez m
  rw [← derivative_map]
  exact e
end GLPrime.Reduction
end
end
-- Residue.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Reduction
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
variable {p : ℕ} [hp : Fact p.Prime]
theorem lift_factor {P : Polynomial ((ZMod p)[X])} (m : P.Monic) {g : (Fr p)[X]}
    (a : g ∣ P.map (embedding p)) (b : g.Monic) :
    ∃ Q : Polynomial ((ZMod p)[X]), Q.map (embedding p) = g := by
  obtain ⟨Q,h⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (Fr p) m a
  rw [b.leadingCoeff,C_1,mul_one] at h
  exact ⟨_,h⟩
theorem factor_mod (P B : Polynomial ((ZMod p)[X])) (m : P.Monic)
    (s : (P.map (embedding p)).Separable) :
    ∃ Q : Polynomial ((ZMod p)[X]), Q.Monic ∧ (Q.map (embedding p)).Separable ∧
      (∃ D, P=D*Q ∧ D ∣ B) ∧ IsCoprime (Q.map (embedding p)) (B.map (embedding p)) := by
  classical
  obtain ⟨d,q,u,v,e,h,a,b⟩ := extract_aux _ (B.map (embedding p)) (m.map _) s
  obtain ⟨D,rfl⟩ := lift_factor m (dvd_of_mul_right_eq _ e.symm) u
  obtain ⟨Q,rfl⟩ := lift_factor m (dvd_of_mul_left_eq _ e.symm) v
  refine ⟨Q,monic_of_injective (embed_inj p) v,b,⟨D,?_,?_⟩,a⟩
  · apply Polynomial.map_injective (embedding p) (embed_inj p)
    rwa [Polynomial.map_mul]
  exact (map_dvd_map (embedding p) (embed_inj p) (monic_of_injective (embed_inj p) u)).mp h
omit hp in
theorem red_surjective (p : ℕ) : Function.Surjective (red p) :=
  map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective
theorem factor (P B : Poly) (m : P.Monic) (s : Smooth p P) :
    ∃ Q : Poly, Q.Monic ∧ Smooth p Q ∧
      (∃ D, P.map (red p)=D*Q.map (red p) ∧ D ∣ B.map (red p)) ∧
      ∃ R, Live p R ∧ Bez Q B R := by
  rw [Smooth,special,← Polynomial.map_map] at s
  obtain ⟨q,h,a,d,t⟩ := factor_mod _ (B.map (red p)) (m.map _) s
  have u : q ∈ lifts (red p) := (mem_lifts _).mpr (map_surjective _ (red_surjective p) q)
  obtain ⟨Q,rfl,_,e⟩ := lifts_and_natDegree_eq_and_monic u h
  refine ⟨Q,e,?_,d,live_bez e ?_⟩
  · rw [Smooth,special,← Polynomial.map_map];exact a
  rw [special,← Polynomial.map_map,← Polynomial.map_map]
  exact t
end GLPrime.Reduction
end
end
-- Residue.Points
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Reduction
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] [CharP F p]
def scalarMap (p : ℕ) (F : Type) [Field F] [CharP F p] := ZMod.castHom (dvd_refl p) F
def point (p : ℕ) {F : Type} [Field F] [CharP F p] (s : F) :=
  eval₂RingHom (scalarMap p F) s
def pair (p : ℕ) {F : Type} [Field F] [CharP F p] (s y : F) :=
  eval₂RingHom (point p s) y
theorem point_eq (s : F) : (point p s).comp (red p) = atS s := by
  ext <;> simp [point,red,atS]
theorem pair_at (s y : F) (P : Poly) :
    pair p s y (P.map (red p)) = atXY s y P := by
  change eval₂ _ _ _ = eval₂ _ _ _
  rw [eval₂_map,point_eq]
theorem values {P B Q : Poly}
    (d : ∃ D, P.map (red p) = D*Q.map (red p) ∧ D ∣ B.map (red p)) (s y : F) :
    ∃ z : F, atXY s y P = z * atXY s y Q ∧ z ∣ atXY s y B := by
  obtain ⟨D,a,b⟩ := d
  refine ⟨pair p s y D,?_,?_⟩
  · rw [← pair_at (p:=p),← pair_at (p:=p) s y Q,a,map_mul]
  rw [← pair_at (p:=p)]
  exact map_dvd (pair p s y) b
theorem stays {R : ℤ[X]} (u : Live p R) :
    R.map (Int.castRingHom F) ≠ 0 := by
  have e : (scalarMap p F).comp (Int.castRingHom (ZMod p)) = Int.castRingHom F := by
    ext <;> simp
  rw [← e,← Polynomial.map_map]
  exact (Polynomial.map_ne_zero_iff (scalarMap p F).injective).mpr u
variable [Fintype F] [DecidableEq F]
theorem lost_count {R : ℤ[X]} (u : Live p R) :
    (univ.filter (fun s : F => atS s R = 0)).card ≤ R.natDegree := by
  apply le_trans _ (natDegree_map_le (f:=Int.castRingHom F))
  apply card_le_degree_of_subset_roots
  intro s hs
  rw [mem_roots (stays u),IsRoot.def,eval_map]
  exact (mem_filter.mp hs).2
end GLPrime.Reduction
end
end
-- Residue.Build
section
noncomputable section
open Finset Filter
open scoped Classical Real Topology
namespace GLPrime.Reduction
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Field F] [CharP F p] [Fintype F] [DecidableEq F]
theorem roots_shift_at {H B Q : Poly} {s : F} {R : ℤ[X]} (b : Bez Q B R)
    (d : ∃ D, H.map (red p)=D*Q.map (red p) ∧ D ∣ B.map (red p)) (a : ℤ) (N : ℕ) (e : atS (s+a) R ≠ 0) :
    nroots s (tri a N Q) = marked H B (s+a) := by
  let z := (s+a)^N
  have t (y : F) : (atXY (s+a) y H = 0 ∧ atXY (s+a) y B ≠ 0) ↔
      atXY (s+a) y Q = 0 := by
    obtain ⟨z,h,v⟩ := values d (s+a) y
    rw [h,mul_eq_zero]
    constructor
    · rintro ⟨f,g⟩
      exact f.resolve_left (fun k => g (zero_dvd_iff.mp (k ▸ v)))
    exact fun g => ⟨Or.inr g,b.open_ne e g⟩
  unfold nroots marked
  apply card_bij' (fun y _ => y+z) (fun y _ => y-z)
  · intro y h
    simp only [mem_filter,mem_univ,true_and,tri_at,t] at h ⊢
    exact h
  · intro y h
    simp only [mem_filter,mem_univ,true_and,tri_at,t] at h ⊢
    rwa [show y-z+(s+(a:F))^N=y from sub_add_cancel _ _]
  · exact fun _ _ => add_sub_cancel_right _ _
  exact fun _ _ => sub_add_cancel _ _
def ModelsAt (p : ℕ) (Z : Pencil) (a : ℤ) (H B E : Poly) (Δ : ℤ[X]) :=
  ∀ {F : Type} [Field F] [CharP F p] [Fintype F] [DecidableEq F] (s : F), atS s Z.R ≠ 0 →
    atS (s+a) Δ ≠ 0 ∧ nroots s Z.Y.P = marked H B (s+a) ∧
    OGP.Dw.trace s Z.E.P = OGP.Dw.trace (s+a) E
theorem build_at (H B E : Poly) (Δ : ℤ[X]) (d : Live p Δ)
    (m : H.Monic) (u : Smooth p H) (v : E.Monic) (w : Smooth p E) (k : E.natDegree = 3) :
    ∃ (Z : Pencil) (a : ℤ), Live p Z.R ∧ ModelsAt p Z a H B E Δ := by
  obtain ⟨Q,z,r,t,D,e,j⟩ := factor H B m u
  obtain ⟨S,hS,y⟩ := smooth_bez z r
  obtain ⟨T,hT,c⟩ := smooth_bez v w
  let R := (Δ * D * S * T)^2
  have hr : Live p R := by
    unfold R
    rw [sq]
    have t := live_mul (live_mul (live_mul d e) hS) hT
    exact live_mul t t
  have hn := live_ne hr
  have hl : 0 ≤ R.leadingCoeff := by unfold R; rw [leadingCoeff_pow]; exact sq_nonneg _
  have dy : S ∣ R := dvd_pow (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by decide)
  have dc : T ∣ R := dvd_pow (dvd_mul_left _ _) (by decide)
  obtain ⟨N,hq,he⟩ := ((translate_outer _ z).and (translate_outer _ v)).exists
  obtain ⟨a,ha,hq',he'⟩ := ((eventual_translate R hl).and ((tri_pos _ hq).and
    (tri_pos _ he))).exists
  obtain ⟨L₁,G₁,g₁⟩ := (y.scale dy).tri_diff a N
  obtain ⟨L₂,G₂,g₂⟩ := (c.scale dc).tri_diff a N
  let Y : Block (trans a R) := ⟨tri a N Q,tri_monic _ _ z,false,by simp,L₁,G₁,g₁⟩
  let U : Block (trans a R) := ⟨tri a N E,tri_monic _ _ v,true,
    fun _ => as_cubic (tri_monic _ _ v) ((tri_degree _ _ v).trans k),L₂,G₂,g₂⟩
  have nz : trans a R ≠ 0 := mt (taylor_eq_zero a R).mp hn
  let Z : Pencil := ⟨trans a R,nz,Y,U,rfl,rfl,ha,hq',he'⟩
  refine ⟨Z,a,live_trans hr a,?_⟩
  intro F _ _ _ _ s p
  change atS s (trans a R) ≠ 0 at p
  rw [trans_at] at p
  have l : atS (s+a) Δ ≠ 0 ∧ atS (s+a) D ≠ 0 := by
    unfold R at p
    simp only [map_mul,map_pow,ne_eq,mul_eq_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
      not_or] at p
    exact p.1.1
  exact ⟨l.1,roots_shift_at j t a N l.2,trace_shift _ _ _ _⟩
end GLPrime.Reduction
end
end
-- TateLine.Route
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Tate
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral
variable {p : ℕ} [hp : Fact p.Prime]
def atLine (A B : ℤ[X]) {F : Type} [CommRing F] (s : F) := tnf (atS s A) (atS s B)
structure Route where
  d : ℕ
  A : ℤ[X]
  B : ℤ[X]
  large : 5 ≤ d
  aux : 5 ∣ d ∨ 7 ∣ d
  nonempty : ∀ p : ℕ, p.Prime → Live p (tnf A B).Δ
  order : ∀ {F : Type} [Field F] [DecidableEq F] (s : F)
    (h : (atLine A B s).Δ ≠ 0), addOrderOf (tnfOrigin _ _ h) = d
  unique : ∀ {F : Type} [Field F] (s t : F), (atLine A B s).Δ ≠ 0 →
    atLine A B s = atLine A B t → s = t
  onto : ∀ {F : Type} [Field F] [DecidableEq F] (a b : F) (h : (tnf a b).Δ ≠ 0),
    addOrderOf (tnfOrigin a b h) = d → ∃ s, atLine A B s = tnf a b
namespace Route
variable (L : Route)
abbrev curve {R : Type} [CommRing R] (s : R) := atLine L.A L.B s
abbrev model := tnf L.A L.B
def disc := L.model.Δ
def cover (M : ℕ) : Poly := L.model.Φ (M:ℤ)
def exclude (M : ℕ) : Poly := ∏ j ∈ Ico 1 (L.d*M), L.model.ΨSq (j:ℤ)
theorem disc_live (p : ℕ) [hp : Fact p.Prime] : Live p L.disc := L.nonempty p hp.out
theorem map_model {R : Type} [CommRing R] (f : ℤ[X] →+* R) :
    L.model.map f = L.curve (f X) := by
  have e : f = atS (f X) := by
    ext <;> simp [atS]
  have t (a : ℤ[X]) : atS (f X) a = f a := congrArg (· a) e.symm
  ext <;> simp [model,curve,atLine,tnf,WeierstrassCurve.map,t]
theorem disc_at {R : Type} [CommRing R] (f : ℤ[X] →+* R) :
    f L.disc = (L.curve (f X)).Δ := by
  rw [disc,← L.map_model f,WeierstrassCurve.map_Δ]
theorem cover_monic (M : ℕ) : (L.cover M).Monic := by
  simpa only [C_0,zero_mul,sub_zero,cover] using L.model.monic_Φ_sub_C_mul_ΨSq (M:ℤ) 0
theorem cover_map {R : Type} [CommRing R] (f : ℤ[X] →+* R) (M : ℕ) :
    (L.cover M).map f = (L.curve (f X)).Φ (M:ℤ) := by
  rw [cover,← L.map_model f,WeierstrassCurve.map_Φ]
variable {F : Type} [Field F] [DecidableEq F] {s : F}
theorem elliptic (u : (L.curve s).Δ ≠ 0) : (L.curve s).IsElliptic :=
  (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr u)
theorem origin (u : (L.curve s).Δ ≠ 0) : (L.curve s).toAffine.Nonsingular 0 0 :=
  tnf_nonsingular_zero _ _ u
theorem origin_order (u : (L.curve s).Δ ≠ 0) :
    addOrderOf (Point.some 0 0 (L.origin u)) = L.d := L.order s u
theorem origin_two (u : (L.curve s).Δ ≠ 0) :
    2 • (Point.some 0 0 (L.origin u) : (L.curve s).toAffine.Point) ≠ 0 := by
  intro h
  have e := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [L.origin_order u] at e
  have := Nat.le_of_dvd (by decide) e
  have := L.large
  omega
theorem cover_smooth (M : ℕ) (m : ¬p ∣ M) : Smooth p (L.cover M) := by
  classical
  have u : (L.curve (special p X)).Δ ≠ 0 := by
    rw [← L.disc_at]
    exact (live_iff p L.disc).mp (L.disc_live p)
  haveI := L.elliptic u
  have c : (M : Fr p) ≠ 0 := by
    rw [← map_natCast (special p),← live_iff]
    rw [Live,Polynomial.map_natCast,← C_eq_natCast,ne_eq,C_eq_zero,ZMod.natCast_eq_zero_iff]
    exact m
  rw [Smooth,L.cover_map]
  simpa only [C_0,zero_mul,sub_zero] using separable_Φ_sub _ c (L.origin u) (L.origin_two u)
theorem cover_at (M : ℕ) (s x : F) :
    atXY s x (L.cover M) = ((L.curve s).Φ (M:ℤ)).eval x := by
  have e := L.cover_map (atS s) M
  rw [atS_X] at e
  rw [← e,eval_map]
  rfl
theorem exclude_at (M : ℕ) (s x : F) :
    atXY s x (L.exclude M) = ∏ j ∈ Ico 1 (L.d*M), ((L.curve s).ΨSq (j:ℤ)).eval x := by
  rw [exclude,map_prod]
  apply prod_congr rfl
  intro j _
  have e := L.map_model (atS s)
  rw [atS_X] at e
  rw [← e,WeierstrassCurve.map_ΨSq,eval_map]
  rfl
end Route
end GLPrime.Tate
end
end
-- TateLine.Marked
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology
namespace GLPrime.Tate.Route
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral
variable (L : Route)
variable {F : Type} [Field F] [DecidableEq F] {s x y : F} {M : ℕ}
theorem exclude_iff (m : 0 < M) (u : (L.curve s).Δ ≠ 0)
    (v : (L.curve s).toAffine.Nonsingular x y)
    (a : M • Point.some x y v = Point.some 0 0 (L.origin u)) :
    addOrderOf (Point.some x y v) = L.d*M ↔ atXY s x (L.exclude M) ≠ 0 := by
  have b : (L.d*M) • Point.some x y v = 0 := by
    rw [mul_smul,a,← L.origin_order u]
    exact addOrderOf_nsmul_eq_zero _
  rw [addOrderOf_eq_iff (Nat.mul_pos (by have := L.large;omega) m : 0 < L.d*M),and_iff_right b,L.exclude_at,prod_ne_zero_iff]
  simp only [mem_Ico,ne_eq,eval_ΨSq_eq_zero_iff_nsmul _ v]
  exact forall_congr' fun j => ⟨fun h l => h l.2 l.1,fun h l d => h ⟨d,l⟩⟩
def labelled (M : ℕ) (s x y : F) : Prop :=
  OrdAt (L.curve s) (L.d*M) x y ∧ MulAt (L.curve s) M x y 0 0
theorem marked_iff (m : 0 < M) (e : (M:F) ≠ 0) (u : (L.curve s).Δ ≠ 0) (x : F) :
    (atXY s x (L.cover M) = 0 ∧ atXY s x (L.exclude M) ≠ 0) ↔ ∃ y, L.labelled M s x y := by
  haveI := L.elliptic u
  have d := eval_Φ_sub_eq_zero_iff (L.curve s) e (L.origin u) (L.origin_two u) x
  rw [C_0,zero_mul,sub_zero] at d
  rw [L.cover_at,d]
  constructor
  · rintro ⟨⟨y,v,t⟩,w⟩
    exact ⟨y,⟨v,(L.exclude_iff m u v t).mpr w⟩,v,L.origin u,t⟩
  rintro ⟨y,⟨v,t⟩,_,_,w⟩
  exact ⟨⟨y,v,w⟩,(L.exclude_iff m u v w).mp t⟩
theorem marked_unique (u : (L.curve s).Δ ≠ 0)
    {y' : F} (a : L.labelled M s x y) (b : L.labelled M s x y') : y = y' := by
  haveI := L.elliptic u
  obtain ⟨v,_,r⟩ := a.2
  obtain ⟨v',_,t⟩ := b.2
  have k := eq_of_xCoord_eq (L.curve s) (L.origin u) (L.origin_two u) r t
    (by rw [Point.xCoord_some,Point.xCoord_some])
  exact (Point.some.injEq _ _ _ _ _ _ |>.mp k).2
variable [Fintype F]
open Classical in
theorem marked_card (m : 0 < M) (e : (M:F) ≠ 0) (u : (L.curve s).Δ ≠ 0) :
    (univ.filter fun xy : F × F => L.labelled M s xy.1 xy.2).card =
      marked (L.cover M) (L.exclude M) s := by
  unfold marked
  apply card_bij (fun xy _ => xy.1)
  · rintro ⟨x,y⟩ h
    exact mem_filter.mpr ⟨mem_univ _,(L.marked_iff m e u x).mpr ⟨y,(mem_filter.mp h).2⟩⟩
  · rintro ⟨x,y⟩ h ⟨x',y'⟩ h' t
    change x=x' at t
    subst x'
    exact Prod.ext rfl (L.marked_unique u (x:=x) (mem_filter.mp h).2 (mem_filter.mp h').2)
  intro x h
  obtain ⟨y,a⟩ := (L.marked_iff m e u x).mp (mem_filter.mp h).2
  exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,a⟩,rfl⟩
theorem marked_le (M : ℕ) (s : F) : marked (L.cover M) (L.exclude M) s ≤ M^2 := by
  have h : (L.curve s).Φ (M:ℤ) ≠ 0 := by
    have a := (L.cover_monic M).map (atS s)
    rw [cover_map,atS_X] at a
    exact a.ne_zero
  have v : ((L.curve s).Φ (M:ℤ)).natDegree = M^2 := by rw [natDegree_Φ];simp
  rw [← v]
  apply card_le_degree_of_subset_roots
  intro x hx
  rw [mem_roots h,IsRoot.def,← L.cover_at]
  exact (mem_filter.mp hx).2.1
end GLPrime.Tate.Route
end
end
-- TateLine.Level
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology
namespace GLPrime.Tate.Route
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral
variable (L : Route)
variable {M : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
def markWeight (M : ℕ) (s : F) : ℤ :=
  if (L.curve s).Δ ≠ 0 then (marked (L.cover M) (L.exclude M) s:ℤ) else 0
def integral (F : Type) [Field F] [Fintype F] [DecidableEq F] (M : ℕ) (g : ℤ → ℤ) : ℤ :=
  ∑ s : F, L.markWeight M s * g (traceFrob (L.curve s))
abbrev OpenSet (F : Type) [Field F] := {s : F // (L.curve s).Δ ≠ 0}
theorem cover_all (a b : F) (h : (tnf a b).Δ ≠ 0)
    (u : OrdAt (tnf a b) L.d 0 0) : ∃ s : L.OpenSet F, L.curve s.1 = tnf a b := by
  obtain ⟨ns,o⟩ := u
  obtain ⟨s,w⟩ := L.onto a b h o
  exact ⟨⟨s,by change (atLine L.A L.B s).Δ ≠ 0; rwa [w]⟩,w⟩
open Classical in
theorem ell_integral (g : ℤ → ℤ) (m : 0 < M) (e : (M:F) ≠ 0) :
    ellSumLevel F (L.d*M) g = (variableChangeCard (Fintype.card F):ℤ) * L.integral F M g := by
  have t := sum_coords (T:=L.OpenSet F) (N₀:=L.d) (M:=M) (N:=L.d*M) (fun t => L.curve t.val)
    (fun t => t.property) (fun t => ⟨_,_,rfl⟩)
    (fun t t' h _ => Subtype.ext (L.unique _ _ t.property h))
    (L.cover_all) (by have := L.large;omega) m.ne' rfl (fun W => g (traceFrob W))
    (fun C W _ => congrArg g (traceFrob_variableChange' _ _))
  rw [card_variableChange] at t
  refine Eq.trans ?_ (t.trans ?_)
  · rw [ellSumLevel,ellSum,sum_filter]
    exact sum_congr rfl fun a _ => by rw [levelPointCount_eq _ (by have := Nat.mul_le_mul L.large m;omega : L.d*M ≠ 1)]
  congr 1
  have r : L.integral F M g = ∑ s : L.OpenSet F,
      (marked (L.cover M) (L.exclude M) s.1:ℤ) * g (traceFrob (L.curve s.1)) := by
    rw [← sum_subtype (p:=fun s : F => (L.curve s).Δ ≠ 0) (univ.filter (fun s : F => (L.curve s).Δ ≠ 0)) (by simp) (fun s => (marked (L.cover M) (L.exclude M) s:ℤ) * g (traceFrob (L.curve s))),
      sum_filter,integral]
    exact sum_congr rfl fun s _ => by simp only [markWeight,ite_mul,zero_mul]
  rw [r]
  apply sum_congr rfl
  intro t _
  rw [← L.marked_card m e t.property,mul_comm]
  unfold labelled
  congr!
variable {p n : ℕ} [hp : Fact p.Prime]
theorem quotient (g : ℤ → ℤ) (m : 0 < M) (e : ¬p ∣ M) (hn : 0 < n) :
    (ellSumLevel (GaloisField p n) (L.d*M) g:ℂ) / (variableChangeCard (p^n):ℂ) =
      (L.integral (GaloisField p n) M g:ℂ) := by
  have a : 1 < p^n := one_lt_pow₀ hp.out.one_lt hn.ne'
  have b : (variableChangeCard (p^n):ℂ) ≠ 0 := by
    exact_mod_cast (show variableChangeCard (p^n) ≠ 0 from
      (Nat.mul_pos (by omega : 0 < p^n-1) (pow_pos (by omega : 0 < p^n) 3)).ne')
  have r : (M:GaloisField p n) ≠ 0 := fun t => e ((CharP.cast_eq_zero_iff _ p M).mp t)
  rw [L.ell_integral _ m r,card_eq hn,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ b]
end GLPrime.Tate.Route
end
end
-- TateLine.Fibre
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Tate
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral
namespace Route
variable (L : Route)
variable {p : ℕ} [hp : Fact p.Prime]
def qa := L.A^2 + 4*L.B
def qb := 8*L.A*L.B
def qc := 16*L.B^2
def fibre : Poly := cubic L.qa L.qb L.qc
theorem fibre_monic : L.fibre.Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 3
  · unfold fibre cubic
    compute_degree!
  simp [fibre,cubic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
theorem fibre_degree : L.fibre.natDegree = 3 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold fibre cubic
    compute_degree!
  simp [fibre,cubic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
theorem fibre_disc : cubicDisc L.qa L.qb L.qc = 2^8*L.disc := by
  rw [disc,model,tnf_Δ,cubicDisc,qa,qb,qc]
  ring
theorem fibre_smooth (q : 2 < p) : Smooth p L.fibre := by
  have d : special p (cubicDisc L.qa L.qb L.qc) ≠ 0 := by
    rw [L.fibre_disc,map_mul,map_pow]
    have b : special p 2 ≠ 0 := by
      rw [← live_iff,Live,Polynomial.map_ofNat]
      have a : (2:ZMod p) ≠ 0 := by
        rw [← Nat.cast_ofNat,ne_eq,ZMod.natCast_eq_zero_iff]
        exact fun e => q.not_ge (Nat.le_of_dvd (by decide) e)
      rw [← C_ofNat,ne_eq,C_eq_zero]
      exact a
    exact mul_ne_zero (pow_ne_zero _ b) ((live_iff p L.disc).mp (L.disc_live p))
  obtain ⟨l,r,h⟩ := cubic_bez L.qa L.qb L.qc
  have e := congrArg (Polynomial.map (special p)) h
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,← derivative_map] at e
  let a := special p (cubicDisc L.qa L.qb L.qc)
  refine ⟨C a⁻¹ * l.map (special p),C a⁻¹ * r.map (special p),?_⟩
  rw [mul_assoc,mul_assoc,← mul_add]
  unfold fibre
  rw [e,← C_mul,inv_mul_cancel₀ d,C_1]
variable {F : Type} [Field F] {s : F}
def shift (s : F) (h : (2:F) ≠ 0) : VariableChange F :=
  ⟨(Units.mk0 2 h)⁻¹,0,-atS s L.A/2,-atS s L.B/2⟩
theorem shift_formula (s : F) (h : (2:F) ≠ 0) :
    L.shift s h • L.curve s =
    (⟨0,atS s L.qa,0,atS s L.qb,atS s L.qc⟩ : WeierstrassCurve F) := by
  ext <;> simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,
    variableChange_a₄,variableChange_a₆,shift,inv_inv,Units.val_mk0,curve,atLine,tnf,
    qa,qb,qc,map_pow,map_mul,map_add,map_ofNat] <;>
    field_simp <;> ring
variable [Fintype F] [DecidableEq F]
theorem trace_at (e : 2 < ringChar F) (h : (L.curve s).Δ ≠ 0) :
    OGP.Dw.trace s L.fibre = traceFrob (L.curve s) := by
  have t : (2:F) ≠ 0 := by
    rw [← Nat.cast_ofNat,ne_eq,CharP.cast_eq_zero_iff F (ringChar F)]
    exact fun d => e.not_ge (Nat.le_of_dvd (by decide) d)
  let C := L.shift s t
  haveI := L.elliptic h
  rw [← traceFrob_variableChange (L.curve s) C,traceFrob_eq_neg_sum e.ne' _ _ _]
  · change _ = -∑ x : F, quadraticChar F (x ^ 3 + (L.shift s t • L.curve s).a₂ * x ^ 2 +
      (L.shift s t • L.curve s).a₄ * x + (L.shift s t • L.curve s).a₆)
    rw [shift_formula]
    simp only [OGP.Dw.trace,fibre,cubic,map_add,map_mul,map_pow,atXY_X,atXY_C]
  · rw [show C = L.shift s t from rfl,shift_formula]
  rw [show C = L.shift s t from rfl,shift_formula]
theorem pencil {M : ℕ} (b : ¬p ∣ M) (q : 2 < p) :
    ∃ (Z : Pencil) (a : ℤ), Live p Z.R ∧
      ModelsAt p Z a (L.cover M) (L.exclude M) L.fibre L.disc :=
  build_at _ _ _ _ (L.disc_live p) (L.cover_monic _) (L.cover_smooth _ b)
    L.fibre_monic (L.fibre_smooth q) L.fibre_degree
end Route
end GLPrime.Tate
end
end
-- TateLine.Error
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology
namespace GLPrime.Tate.Route
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral
variable (L : Route)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {M w : ℕ} {Z : Pencil} {a : ℤ}
  (g : ModelsAt p Z a (L.cover M) (L.exclude M) L.fibre L.disc)
theorem hasse (s : F) (u : (L.curve s).Δ ≠ 0) :
    |(traceFrob (L.curve s):ℝ)| ≤ 2*Real.sqrt (Fintype.card F) := by
  haveI := L.elliptic u
  have h : traceFrob (L.curve s) ^ 2 ≤ 4*(Fintype.card F : ℤ) := by
    rw [traceFrob,sub_sq_comm,← Nat.card_eq_fintype_card]
    exact (L.curve s).hasse_bound
  have d : (traceFrob (L.curve s):ℝ)^2 ≤ 4*(Fintype.card F:ℝ) := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
  norm_num
  exact d
theorem each_bound (M w : ℕ) (s : F) :
    |(L.markWeight M s:ℝ) * (traceFrob (L.curve s):ℝ)^w| ≤
      (M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w := by
  unfold markWeight
  split
  · rename_i h
    rw [Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_pow]
    exact mul_le_mul (by exact_mod_cast L.marked_le M s)
      (pow_le_pow_left₀ (abs_nonneg _) (L.hasse s h) _) (by positivity) (by positivity)
  simp only [Int.cast_zero,zero_mul,abs_zero]
  positivity
variable [CharP F p]
include g in
theorem exact_value (w : ℕ) (s : F) (e : 2 < ringChar F) (h : atS s Z.R ≠ 0) :
    Z.value w s = L.markWeight M (s+a) * traceFrob (L.curve (s+a))^w := by
  obtain ⟨r,t,v⟩ := g s h
  rw [L.disc_at,atS_X] at r
  have u := v.trans (L.trace_at e r)
  rw [Pencil.value,ite_eq_right h,t,u,markWeight,ite_eq_left r]
include g in
theorem count_error (w : ℕ) (e : 2 < ringChar F) (b : Live p Z.R) :
    |(Z.count w F:ℝ) - (L.integral F M (·^w):ℝ)| ≤
      (Z.R.natDegree:ℝ) * ((M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) := by
  let u (s : F) := L.markWeight M s * traceFrob (L.curve s)^w
  have y : L.integral F M (·^w) = ∑ s : F, u (s+a) := (Equiv.sum_comp (Equiv.addRight (a:F)) u).symm
  let T := univ.filter fun s : F => atS s Z.R = 0
  let v (s : F) := (Z.value w s:ℝ) - (u (s+a):ℝ)
  rw [y,Pencil.count,Int.cast_sum,Int.cast_sum,← sum_sub_distrib]
  change |∑ s, v s| ≤ _
  rw [← sum_subset (show T ⊆ univ from subset_univ _) (f:=v) (by
    intro s _ t
    have h : atS s Z.R ≠ 0 := fun h => t (mem_filter.mpr ⟨mem_univ _,h⟩)
    unfold v u
    rw [L.exact_value g w s (by omega) h,sub_self])]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g:=fun _ => (M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) ?_).trans ?_
  · intro s hs
    have z := (mem_filter.mp hs).2
    rw [show v s = -((L.markWeight M (s+a):ℝ) * (traceFrob (L.curve (s+a)):ℝ)^w) by
      simp [v,u,Pencil.value,z],abs_neg]
    exact L.each_bound M w _
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast GLPrime.Reduction.lost_count (F:=F) b) (by positivity)
end GLPrime.Tate.Route
end
end
-- TateLine.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology
namespace GLPrime.Tate.Route
open OGP.Geo OGP.Dw OGP.Dw.Rows Polynomial
open GLPrime.DW.Family (Live)
open GLPrime.Reduction
open WeierstrassCurve WeierstrassCurve.Affine RamanujanPetersson
  RamanujanPeterssonGeneral
variable (L : Route)
open OGP.Spec
variable {w : ℕ} {A : Multiset ℂ}
variable (p M : ℕ) [Fact p.Prime]
def mixed (d i n : ℕ) : ℂ :=
  (L.integral (GaloisField p n) M
    (fun t => t^d * symTrace i t (p^n:ℤ)):ℂ)
def ordinary (w n : ℕ) : ℂ := (L.integral (GaloisField p n) M (·^w):ℂ)
theorem ordinary_eq (w : ℕ) : ordinary L p M w = mixed L p M w 0 := by
  funext n
  simp [ordinary,mixed,symTrace]
theorem mix_start (d : ℕ) : mixed L p M (d+1) 0 = mixed L p M d 1 := by
  funext n
  simp [mixed,symTrace,pow_succ]
theorem mix_step (d i n : ℕ) :
    mixed L p M (d+1) (i+1) n =
    mixed L p M d (i+2) n + (p:ℂ)^n * mixed L p M d i n := by
  simp only [mixed,integral,Int.cast_sum,Int.cast_mul,Int.cast_pow,
    symTrace,Int.cast_sub,Int.cast_natCast,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring
variable {p M : ℕ} [Fact p.Prime]
def Roster (p M : ℕ) [Fact p.Prime] := ∀ w, ∃ A, Fits p w (mixed L p M 0 w) A
theorem Roster.transfer (r : Roster L p M) (d i : ℕ) {A : Multiset ℂ}
    (h : Fits p (d+i) (mixed L p M 0 (d+i)) A) :
    ∃ B, A ≤ B ∧ Fits p (d+i) (mixed L p M d i) B := by
  induction d generalizing i A with
  | zero =>
    rw [zero_add] at h ⊢
    exact ⟨A,le_rfl,h⟩
  | succ d ih =>
    cases i with
    | zero =>
      rw [Nat.add_zero,mix_start] at *
      exact ih 1 h
    | succ i =>
      rw [show d+1+(i+1)=d+(i+2) by omega] at h ⊢
      obtain ⟨B,e,b⟩ := ih (i+2) h
      obtain ⟨U,u⟩ := r (d+i)
      obtain ⟨V,_,v⟩ := ih i u
      rw [show d+(i+2)=d+i+2 by omega] at b ⊢
      refine ⟨_,e.trans (Multiset.le_add_right _ _),(b.combine v).change ?_⟩
      exact fun n _ => (mix_step L p M d i n).symm
theorem Roster.raw_sum (r : Roster L p M) (h : Fits p w (mixed L p M 0 w) A) :
    ∃ B, A ≤ B ∧ Fits p w (ordinary L p M w) B := by
  rw [ordinary_eq]
  exact Roster.transfer L r w 0 h
end GLPrime.Tate.Route
end
end
