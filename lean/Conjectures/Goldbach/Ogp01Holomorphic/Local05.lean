import Conjectures.Goldbach.Mihailescu2004CatalanConjectureUniqueSolution.Book002Stickelberger
import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Ogp01Holomorphic.Local03
import Conjectures.Goldbach.Ogp01Holomorphic.Local04
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Cyclotomy.Symbol
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open ZMod (stdAddChar)
variable {R : Type*} [CommRing R] [IsDomain R] [Fact p.Prime] [CharP R p]
omit [IsDomain R] in
lemma residue_frob (f : Integers →+* R) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (h : Odd p) :
    f (crystal hs) ^ p = f (signValue hs p) * f (crystal hs) := by
  rw [← map_mul,← crystal_shift hp hs p]
  conv_lhs => rw [crystal,map_sum,sum_pow_char]
  rw [map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← map_pow,mul_pow,sign_odd_power hs _ h,lamp_pow]
lemma residue_legendre (f : Integers →+* R) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (h : Odd p) (hd : ¬p ∣ N) : f (signValue hs p) = (legendreSym p (-(N:ℤ)):R) := by
  have he : f (crystal hs) ^ 2 = -(N:R) := by rw [← map_pow,crystal_sq hp hs ho,map_neg,map_natCast]
  have hn : f (crystal hs) ≠ 0 := by
    intro hz
    rw [hz,zero_pow two_ne_zero,eq_neg_iff_add_eq_zero,zero_add] at he
    exact hd ((CharP.cast_eq_zero_iff R p N).mp he)
  have hv := congrArg (ZMod.castHom (dvd_refl p) R) (legendreSym.eq_pow p (-(N:ℤ)))
  rw [map_intCast,map_pow,map_intCast,Int.cast_neg,Int.cast_natCast] at hv
  apply mul_right_cancel₀ hn
  rw [← residue_frob f hp hs h,hv,← he,← pow_mul,← pow_succ]
  have ht := Nat.mod_add_div p 2
  rw [Nat.odd_iff.mp h] at ht
  congr 1
  omega
omit [NeZero N] in
lemma sign_int (hs : ψ^2 = 1) (x : ZMod N) :
    ∃ a : ℤ, a ∈ ({0,1,-1} : Set ℤ) ∧ signValue hs x = a := by
  rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hs x with h|h|h
  · exact ⟨0,by simp,Subtype.ext (by simpa [signValue] using h)⟩
  · exact ⟨1,by simp,Subtype.ext (by simpa [signValue] using h)⟩
  exact ⟨-1,by simp,Subtype.ext (by simpa [signValue] using h)⟩
lemma odd_prime_symbol (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (h : Odd p) : ψ p = (legendreSym p (-(N:ℤ)):ℂ) := by
  have hpr : p.Prime := Fact.out
  by_cases hd : p ∣ N
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_prime_iff_not_dvd hpr).mp (not_not.mpr hd)),
      (legendreSym.eq_zero_iff p _).mpr (by simpa [ZMod.natCast_eq_zero_iff] using hd),Int.cast_zero]
  obtain ⟨Q,hQ,hc⟩ := residue_exists hpr
  let f := Ideal.Quotient.mk Q
  have he := residue_legendre f hp hs ho h hd
  obtain ⟨a,ha,ha'⟩ := sign_int hs (p:ZMod N)
  rw [ha',map_intCast] at he
  have hb : legendreSym p (-(N:ℤ)) ∈ ({0,1,-1} : Set ℤ) := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    simpa using jacobiSym.trichotomy (-(N:ℤ)) p
  have hh : ringChar (Integers ⧸ Q) ≠ 2 := by
    rw [ringChar.eq (Integers ⧸ Q) p]
    have := Nat.odd_iff.mp h
    omega
  rw [← Int.cast_injOn_of_ringChar_ne_two hh ha hb he]
  change Integers.val (signValue hs _) = _
  rw [ha',map_intCast]
end GLPrime.Registry
end
end
-- Cyclotomy.Reciprocity
section
namespace GLPrime.BaseCyclotomyReciprocity
noncomputable abbrev OddBase (v : ℕ) := Odd v
end GLPrime.BaseCyclotomyReciprocity
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open jacobiSym ZMod
lemma odd_symbol (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hn : Odd n) : ψ n = (jacobiSym (-(N:ℤ)) n:ℂ) := by
  induction n using Nat.recOnMul with
  | zero => simp at hn
  | one => simp [one_right]
  | prime p hp' =>
    have : Fact p.Prime := ⟨hp'⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym,odd_prime_symbol hp hs ho hn]
  | mul m n hm hn' =>
    obtain ⟨hm₁,hn₁⟩ := Nat.odd_mul.mp hn
    rw [Nat.cast_mul,map_mul,hm hm₁,hn' hn₁,
      jacobiSym.mul_right' _ hm₁.pos.ne' hn₁.pos.ne',Int.cast_mul]
lemma jacobi_neg (m : ℕ) (hn : Odd n) :
    jacobiSym (-(m:ℤ)) n = χ₄ n * jacobiSym m n := by
  rw [← jacobiSym.at_neg_one hn,← jacobiSym.mul_left,neg_one_mul]
lemma negative_reciprocity (hm : m % 4 = 3) (hn : Odd n) :
    jacobiSym (-(m:ℤ)) n = jacobiSym n m := by
  rw [jacobi_neg _ hn,← quadratic_reciprocity_if (show m % 2 = 1 by omega)
    (Nat.odd_iff.mp hn)]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn) with h|h
  · simp [χ₄_nat_one_mod_four h,h]
  simp [χ₄_nat_three_mod_four h,hm,h]
lemma jacobi_succ (a : ℕ) (m : ℕ) : jacobiSym (↑(a*m+1)) m = 1 := by
  rw [← jacobiSym.one_left m]
  apply jacobiSym.mod_left'
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_comm,Int.add_mul_emod_self_right]
lemma qa_test (hm : m % 4 = 1) :
    jacobiSym (-(m:ℤ)) (2*m+1) = -1 := by
  have hn : GLPrime.BaseCyclotomyReciprocity.OddBase (2*m+1) := ⟨_,rfl⟩
  rw [jacobi_neg _ hn,χ₄_nat_three_mod_four (by omega),
    quadratic_reciprocity_one_mod_four hm hn,jacobi_succ,mul_one]
lemma even_test (hm : m % 2 = 1) :
    jacobiSym (-(↑(2*m):ℤ)) (2*(2*m)+1) = -1 := by
  have hn : GLPrime.BaseCyclotomyReciprocity.OddBase (2*(2*m)+1) := ⟨_,rfl⟩
  rw [jacobi_neg _ hn,χ₄_nat_one_mod_four (by omega),Nat.cast_mul,Nat.cast_ofNat,
    jacobiSym.mul_left,at_two hn,quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr hm)
      (by omega),χ₈_nat_eq_if_mod_eight]
  simp only [show 2*(2*m)+1 = 4*m+1 by ring,jacobi_succ]
  split_ifs <;> omega
lemma level_sign (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    (-(N:ℤ)) % 4 = 0 ∨ (-(N:ℤ)) % 4 = 1 := by
  have hn : GLPrime.BaseCyclotomyReciprocity.OddBase (2*N+1) := ⟨_,rfl⟩
  have hh := odd_symbol hp hs ho hn
  have ht : (↑(2*N+1):ZMod N) = 1 := by simp [ZMod.natCast_self]
  rw [ht,map_one] at hh
  have he : jacobiSym (-(N:ℤ)) (2*N+1) ≠ -1 := by
    intro h
    rw [h] at hh
    norm_num at hh
  have h₁ : N % 4 ≠ 1 := fun h => he (qa_test h)
  have h₂ : N % 4 ≠ 2 := by
    intro h
    apply he
    generalize N = m at *
    nth_rw 1 2 [show m=2*(m/2) by omega]
    exact even_test (by omega)
  omega
lemma jacobi_one_of_reduced (hd : (-(d:ℤ)) % 4 = 0 ∨ (-(d:ℤ)) % 4 = 1)
    (hn : Odd n) (h : (n:ZMod d) = 1) : jacobiSym (-(d:ℤ)) n = 1 := by
  rcases hd with hd|hd
  · have he : 4 * ((-(d:ℤ))/4).natAbs = d := by omega
    have hh : n % d = 1 % d := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)
    rw [← jacobiSym.div_four_left hd (Nat.odd_iff.mp hn),jacobiSym.mod_right _ hn,he,hh]
    simpa only [he] using ((jacobiSym.mod_right ((-(d:ℤ))/4)
      (by decide : GLPrime.BaseCyclotomyReciprocity.OddBase 1)).symm.trans (jacobiSym.one_right _))
  rw [negative_reciprocity (by omega) hn,← jacobiSym.one_left d]
  exact jacobiSym.mod_left' ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h))
end GLPrime.Registry
end
end
-- Cyclotomy.Fundamental
section
namespace GLPrime.BaseCyclotomyFundamental
noncomputable abbrev OddBase (v : ℕ) := Odd v
end GLPrime.BaseCyclotomyFundamental
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open DirichletCharacter
variable [NeZero N] {ψ : DirichletCharacter ℂ N} {p : ℕ}
open jacobiSym ZMod
lemma odd_representative (u : (ZMod N)ˣ) :
    ∃ n : ℕ, Odd n ∧ (n:ZMod N) = u := by
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective u.val
  by_cases h : Odd n
  · exact ⟨n,h,hn⟩
  have hn' : n.Coprime N := (ZMod.isUnit_iff_coprime _ _).mp (hn.symm ▸ u.isUnit)
  have h₂ : ¬ 2 ∣ N := by
    intro hN
    have hh : 2 ∣ n := by rw [Nat.odd_iff] at h;omega
    have ht := Nat.dvd_gcd hh hN
    rw [hn'.gcd_eq_one] at ht
    omega
  exact ⟨n+N,by rw [Nat.odd_iff] at h ⊢;omega,by simp [hn,ZMod.natCast_self]⟩
lemma remove_square (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    {d : ℕ} (he : N=p^2*d) (hd : (-(d:ℤ)) % 4 = 0 ∨ (-(d:ℤ)) % 4 = 1) :
    ψ.FactorsThrough d := by
  have h : d ∣ N := by rw [he];exact dvd_mul_left _ _
  refine (factorsThrough_iff_ker_unitsMap h).mpr fun u hu => ?_
  obtain ⟨n,hn,hn'⟩ := odd_representative u
  have huv : (n:ZMod d) = 1 := by
    rw [MonoidHom.mem_ker,Units.ext_iff,unitsMap_val,Units.val_one,← hn',ZMod.cast_natCast h] at hu
    exact hu
  have hcop := (ZMod.isUnit_iff_coprime _ N).mp (hn'.symm ▸ u.isUnit)
  have ht : (p:ℤ).gcd n = 1 := by
    simpa [Int.gcd] using (hcop.symm.of_dvd_left (show p ∣ N by rw [he,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).gcd_eq_one
  rw [MonoidHom.mem_ker,Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,← hn',
    odd_symbol hp hs ho hn,show -(N:ℤ) = (p:ℤ)^2*(-(d:ℤ)) by rw [he];push_cast;ring,
    jacobiSym.mul_left,jacobiSym.sq_one' ht,jacobi_one_of_reduced hd hn huv,one_mul,Int.cast_one]
theorem fundamental (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Int.IsFundamentalDiscr (-(N:ℤ)) := by
  refine Int.isFundamentalDiscr_iff_forall_prime.mpr ⟨level_sign hp hs ho,?_⟩
  rintro p hpr ⟨e,he,hd⟩
  have he' : e < 0 := by
    by_contra! h
    have : 0 ≤ -(N:ℤ) := by rw [he];positivity
    have := NeZero.pos N
    omega
  have hn : N = p^2*e.natAbs := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs he
  have hh := remove_square hp hs ho hn (by rw [show -(e.natAbs:ℤ)=e by omega];exact hd)
  have hv : N ≤ e.natAbs := hp ▸ (show ψ.conductor ≤ e.natAbs from Nat.sInf_le hh)
  have hl : 1 < p^2 := one_lt_pow₀ hpr.one_lt two_ne_zero
  have ht : e.natAbs < p^2 * e.natAbs := by
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hl (show 0 < e.natAbs by omega)
  omega
lemma at_two_value (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (h : ¬2 ∣ N) :
    ψ (2:ZMod N) = if N % 8 = 7 then 1 else -1 := by
  have ht := level_sign hp hs ho
  have hn : N % 4 = 3 := by omega
  have hm : GLPrime.BaseCyclotomyFundamental.OddBase (N+2) := Nat.odd_iff.mpr (by omega)
  have he := odd_symbol hp hs ho hm
  rw [Nat.cast_add,natCast_self,zero_add,Nat.cast_ofNat,negative_reciprocity hn hm] at he
  have hh : jacobiSym (↑(N+2)) N = jacobiSym 2 N := by
    apply jacobiSym.mod_left'
    rw [Nat.cast_add,Nat.cast_ofNat,Int.add_emod_left]
  rw [he,hh,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),χ₈_nat_eq_if_mod_eight]
  split_ifs <;> norm_num <;> omega
end GLPrime.Registry
end
end
-- Quadratic.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
structure OrderData (K : Type*) [Field K] [NumberField K] (N : ℕ) where
  A : ℤ
  B : ℤ
  disc : B^2 + 4*A = -(N:ℤ)
  model : QuadraticAlgebra ℤ A B ≃ₐ[ℤ] 𝓞 K
lemma asNumberField (E : Type) [Field E] [s : Algebra ℚ E] [h : FiniteDimensional ℚ E] :
    NumberField E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  refine @NumberField.mk E _ this ?_
  have he : DivisionRing.toRatAlgebra = s := Subsingleton.elim _ _
  rw [he]
  exact h
lemma order_exists [NeZero N] (h : Int.IsFundamentalDiscr (-(N:ℤ))) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), Nonempty (OrderData K N) := by
  let a := -(N:ℤ) / 4
  let b := -(N:ℤ) % 4
  have hd : QuadraticAlgebra.discr a b = -(N:ℤ) := by
    have hh := h.emod_four_eq_zero_or_one
    rw [QuadraticAlgebra.discr_def]
    change b=0 ∨ b=1 at hh
    have hx : b + 4*a = -(N:ℤ) := Int.emod_add_mul_ediv _ _
    rcases hh with h'|h' <;> rw [h'] at hx ⊢ <;> norm_num at hx ⊢ <;> omega
  have hd' : QuadraticAlgebra.discr (a:ℚ) (b:ℚ) = -(N:ℚ) := by
    simpa [QuadraticAlgebra.discr_def] using congrArg (Int.cast (R:=ℚ)) hd
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (a:ℚ) (b:ℚ))) := ⟨by
    rintro ⟨x,hx⟩
    rw [hd'] at hx
    have : (0:ℚ) < N := by exact_mod_cast NeZero.pos N
    nlinarith [sq_nonneg x]⟩
  let K := QuadraticAlgebra ℚ a b
  have : NumberField K := asNumberField K
  exact ⟨K,inferInstance,inferInstance,
    ⟨⟨a,b,hd,QuadraticAlgebra.Int.algEquivIntegralClosure (hd.symm ▸ h)⟩⟩⟩
namespace OrderData
variable (O : OrderData K N)
def frame := (QuadraticAlgebra.basis O.A O.B).map O.model.toLinearEquiv
def ω := O.frame 1
lemma b_zero : O.frame 0 = 1 := by
  rw [frame,Module.Basis.map_apply,QuadraticAlgebra.basis_apply_zero]
  exact map_one O.model
lemma b_one : O.ω = O.model QuadraticAlgebra.omega := by
  rw [ω,frame,Module.Basis.map_apply,QuadraticAlgebra.basis_apply_one]
  rfl
lemma relation : O.ω^2 = (O.A : 𝓞 K) + O.B * O.ω := by
  rw [O.b_one,sq,← map_mul,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  simp
include O in
lemma rank : Module.finrank ℤ (𝓞 K) = 2 := by
  simpa using Module.finrank_eq_card_basis O.frame
end OrderData
end GLPrime.Registry
end
end
-- Quadratic.Infinity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open NumberField.InfinitePlace NumberField.Units
namespace OrderData
include O
lemma degree : Module.finrank ℚ K = 2 := (RingOfIntegers.rank K).symm.trans O.rank
lemma discr_eq : discr K = -(N:ℤ) := by
  rw [← NumberField.discr_eq_discr _ O.frame]
  change Algebra.discr ℤ (O.model ∘ QuadraticAlgebra.basis O.A O.B) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv,Algebra.discr_quadraticAlgebra]
  exact O.disc
lemma places : nrRealPlaces K = 0 ∧ nrComplexPlaces K = 1 := by
  have he := card_add_two_mul_card_eq_rank K
  rw [O.degree] at he
  have hn := NumberField.sign_discr K
  rw [O.discr_eq] at hn
  by_cases h : nrComplexPlaces K = 0
  · rw [h,pow_zero] at hn
    have := Int.sign_eq_one_iff_pos.mp hn
    omega
  omega
lemma places_card : Fintype.card (InfinitePlace K) = 1 := by
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces,O.places.1,O.places.2,zero_add]
lemma unit_rank : NumberField.Units.rank K = 0 := by
  rw [NumberField.Units.rank,O.places_card]
lemma reg : regulator K = 1 := by
  obtain ⟨w,hw⟩ := Fintype.card_eq_one_iff.mp O.places_card
  have hs : IsEmpty {v // v ≠ w} := ⟨fun v => v.property (hw _)⟩
  have ht : IsEmpty (Fin (NumberField.Units.rank K)) := by rw [O.unit_rank];infer_instance
  rw [regulator_eq_det K w (Equiv.equivOfIsEmpty _ _),Matrix.det_isEmpty,abs_one]
lemma unit_card : Nat.card (𝓞 K)ˣ = torsionOrder K := by
  have hh := closure_fundSystem_sup_torsion_eq_top K
  have hv : Set.range (fundSystem K) = ∅ := by
    ext u
    simp only [Set.mem_range,Set.notMem_empty,iff_false,not_exists]
    intro i
    have ht := i.isLt
    have := O.unit_rank
    omega
  rw [hv,Subgroup.closure_empty,bot_sup_eq] at hh
  rw [torsionOrder,hh]
  exact Nat.card_congr (Subgroup.topEquiv).symm.toEquiv
lemma residue : dedekindZeta_residue K =
    (2 * π * classNumber K)/(Nat.card (𝓞 K)ˣ * Real.sqrt N) := by
  rw [dedekindZeta_residue_def,O.reg,O.places.1,O.places.2,O.discr_eq,
    O.unit_card,Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  simp
end OrderData
end GLPrime.Registry
end
end
-- Quadratic.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
lemma norm_kernel [NeZero p] (f : 𝓞 K →+* ZMod p) : absNorm (RingHom.ker f) = p := by
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨n,map_natCast f n⟩
  rw [Ideal.absNorm_eq_natCard,Nat.card_congr
    (RingHom.quotientKerEquivOfSurjective hs).toEquiv,Nat.card_eq_fintype_card,ZMod.card]
lemma norm_to_kernel (hp : p.Prime) (hi : absNorm I = p) :
    ∃ f : 𝓞 K →+* ZMod p, I = RingHom.ker f := by
  have hf := (Ideal.absNorm_ne_zero_iff I).mp (hi ▸ hp.ne_zero)
  let _ := Fintype.ofFinite (𝓞 K ⧸ I)
  rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card] at hi
  let e := (ZMod.ringEquivOfPrime (𝓞 K ⧸ I) hp hi).symm
  refine ⟨e.toRingHom.comp (Ideal.Quotient.mk I),?_⟩
  ext x
  rw [RingHom.mem_ker,RingHom.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem]
omit [NumberField K] in
lemma same_kernel [NeZero p] {f g : 𝓞 K →+* ZMod p}
    (h : RingHom.ker f = RingHom.ker g) : f = g := by
  ext x
  obtain ⟨n,hn⟩ := ZMod.natCast_zmod_surjective (f x)
  have ht : x-(n:𝓞 K) ∈ RingHom.ker f := by rw [RingHom.mem_ker,map_sub,map_natCast,hn,sub_self]
  rw [h,RingHom.mem_ker,map_sub,map_natCast,hn,sub_eq_zero] at ht
  exact ht.symm
namespace OrderData
def Root {R : Type*} [CommRing R] (z : R) := z^2 = (O.A:R) + O.B*z
lemma root_hom {R : Type*} [CommRing R] (f : 𝓞 K →+* R) : O.Root (f O.ω) := by
  simpa [Root] using congrArg f O.relation
lemma hom_root {R : Type*} [CommRing R] {z : R} (h : O.Root z) :
    ∃ f : 𝓞 K →+* R, f O.ω = z := by
  let x : {u : R // u*u = O.A • 1 + O.B • u} :=
    ⟨z,by simpa only [Root,zsmul_eq_mul,mul_one,← sq] using h⟩
  let f := QuadraticAlgebra.lift x
  refine ⟨f.toRingHom.comp O.model.symm.toRingEquiv.toRingHom,?_⟩
  simp [O.b_one,f,x]
lemma coordinates (z : 𝓞 K) : ∃ a b : ℤ, z = (a : 𝓞 K) + b*O.ω := by
  refine ⟨O.frame.repr z 0,O.frame.repr z 1,?_⟩
  simpa only [Fin.sum_univ_two,O.b_zero,zsmul_eq_mul,mul_one,ω] using
    (O.frame.sum_repr z).symm
lemma hom_ext {R : Type*} [CommRing R] {f g : 𝓞 K →+* R} (h : f O.ω = g O.ω) : f = g := by
  ext z
  obtain ⟨a,b,rfl⟩ := O.coordinates z
  simp [h]
end OrderData
end GLPrime.Registry
end
end
-- Quadratic.Pattern
section
namespace GLPrime.BaseQuadraticPattern
alias neg_sqBase := neg_sq
end GLPrime.BaseQuadraticPattern
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [Fact p.Prime] [NeZero N]
inductive Pattern {α : Type*} (z : ℂ) (q : α → Prop) : Prop where
  | empty (h : z = -1) (no : ∀ x, ¬ q x)
  | single (h : z = 0) (x : α) (hx : q x) (uniq : ∀ y, q y → y=x)
  | double (h : z = 1) (x y : α) (hx : q x) (hy : q y) (hne : x≠y)
omit [NeZero N] in
lemma OrderData.pattern {z : ℂ} (h : Pattern z (O.Root (R:=ZMod p))) :
    Pattern z (fun P : Ideal (𝓞 K) => absNorm P = p) := by
  have hp : p.Prime := Fact.out
  cases h with
  | empty hv hn =>
    apply Pattern.empty hv
    intro P hP
    obtain ⟨f,_⟩ := norm_to_kernel hp hP
    exact hn _ (O.root_hom f)
  | single hv x hx hu =>
    obtain ⟨f,hf⟩ := O.hom_root hx
    refine Pattern.single hv _ (norm_kernel f) ?_
    intro P hP
    obtain ⟨g,rfl⟩ := norm_to_kernel hp hP
    rw [O.hom_ext ((hu _ (O.root_hom g)).trans hf.symm)]
  | double hv x y hx hy hxy =>
    obtain ⟨f,hf⟩ := O.hom_root hx
    obtain ⟨g,hg⟩ := O.hom_root hy
    refine Pattern.double hv _ _ (norm_kernel f) (norm_kernel g) fun hfg => hxy ?_
    rw [← hf,← hg,same_kernel hfg]
omit [NeZero N] in
lemma OrderData.disc_mod (p : ℕ) :
    (O.B:ZMod p)^2 + 4*O.A = -(N:ZMod p) := by
  simpa using congrArg (Int.cast (R:=ZMod p)) O.disc
lemma odd_two_ne (h : Odd p) : (2:ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have he : (2:ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat (n:=2),Ne,ZMod.natCast_eq_zero_iff]
    have hh := Nat.odd_iff.mp h
    have ht : 2 < p := by have := hp.two_le;omega
    exact Nat.not_dvd_of_pos_of_lt (by norm_num) ht
  exact he
omit [NeZero N] in
lemma OrderData.root_odd (h : Odd p) (x : ZMod p) :
    O.Root x ↔ (2*x-O.B)^2 = -(N:ZMod p) := by
  have he := odd_two_ne h
  rw [Root,← O.disc_mod]
  constructor
  · intro hh
    linear_combination 4*hh
  intro hh
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  linear_combination hh
omit [NeZero N] in
lemma OrderData.onto_odd (h : Odd p) :
    Function.Bijective (fun x : ZMod p => 2*x-O.B) := by
  have he := odd_two_ne h
  exact (Equiv.subRight (O.B:ZMod p)).bijective.comp (isUnit_iff_ne_zero.mpr he).unit.mulLeft_bijective
lemma OrderData.odd_pattern (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (h : Odd p) :
    Pattern (ψ p) (O.Root (R:=ZMod p)) := by
  rw [odd_prime_symbol hp hs ho h]
  let D := -(N:ℤ)
  have ht := O.onto_odd h
  by_cases hd : (D:ZMod p) = 0
  · obtain ⟨x,hx⟩ := ht.2 0
    have he (z : ZMod p) : O.Root z ↔ 2*z-O.B=0 := by
      rw [O.root_odd h,← Int.cast_natCast,← Int.cast_neg,hd,sq_eq_zero_iff]
    refine Pattern.single (by rw [(legendreSym.eq_zero_iff p D).mpr hd,Int.cast_zero])
      x ((he x).mpr hx) ?_
    exact fun y hy => ht.1 (((he y).mp hy).trans hx.symm)
  by_cases hu : IsSquare (D:ZMod p)
  · obtain ⟨t,ht'⟩ := hu
    have hn : t ≠ 0 := by intro he;rw [he,mul_zero] at ht';exact hd ht'
    obtain ⟨x,hx⟩ := ht.2 t
    obtain ⟨y,hy⟩ := ht.2 (-t)
    dsimp only at hx hy
    refine Pattern.double (by rw [(legendreSym.eq_one_iff p hd).mpr ⟨t,ht'⟩,Int.cast_one])
      x y ?_ ?_ ?_
    · rw [O.root_odd h,hx,sq,← ht'];simp [D]
    · rw [O.root_odd h,hy,GLPrime.BaseQuadraticPattern.neg_sqBase,sq,← ht'];simp [D]
    intro he
    rw [he,hy] at hx
    exact ZMod.ne_neg_self h hn hx.symm
  refine Pattern.empty (by rw [(legendreSym.eq_neg_one_iff p).mpr hu,Int.cast_neg,Int.cast_one]) ?_
  intro x hx
  apply hu
  exact ⟨2*x-O.B,by simpa [D,sq] using ((O.root_odd h _).mp hx).symm⟩
end GLPrime.Registry
end
end
-- Quadratic.Two
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [Fact p.Prime] [NeZero N]
lemma square_mod_eight (m : ℤ) (hm : ¬2 ∣ m) : m^2 % 8 = 1 := by
  rw [sq,Int.mul_emod]
  rcases show m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 by omega with h|h|h|h <;>
    rw [h] <;> norm_num
namespace OrderData
lemma two_pattern (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Pattern (ψ 2) (O.Root (R:=ZMod 2)) := by
  have he : ∀ x : ZMod 2, x^2 = x := by decide
  have hf : (O.B:ZMod 2) = 0 ↔ 2 ∣ N := by
    have h := O.disc_mod 2
    rw [he,show (4:ZMod 2)=0 by decide,zero_mul,add_zero] at h
    rw [h,neg_eq_zero,ZMod.natCast_eq_zero_iff]
  by_cases hN : 2 ∣ N
  · have hh (x : ZMod 2) : O.Root x ↔ x = (O.A : ZMod 2) := by
      rw [Root,he,hf.mpr hN,zero_mul,add_zero]
    have hv : ψ 2 = 0 := by
      apply MulChar.map_nonunit
      rw [← Nat.cast_ofNat (n:=2),ZMod.isUnit_prime_iff_not_dvd Nat.prime_two]
      exact not_not.mpr hN
    exact Pattern.single hv _ ((hh _).mpr rfl) (fun y => (hh y).mp)
  have hb : (O.B:ZMod 2) = 1 := (sign_cases _).resolve_left (mt hf.mp hN)
  have hv : ¬ (2:ℤ) ∣ O.B := fun h => zero_ne_one
    (((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h).symm.trans hb)
  have hh (x : ZMod 2) : O.Root x ↔ N % 8 = 7 := by
    rw [Root,he,hb,one_mul,eq_comm,add_eq_right,ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := O.disc
    have := square_mod_eight O.B hv
    omega
  rw [at_two_value hp hs ho hN]
  split
  · next h => exact Pattern.double rfl 0 1 ((hh _).mpr h) ((hh _).mpr h) zero_ne_one
  next h => exact Pattern.empty rfl (fun x => mt (hh x).mp h)
include O in
lemma prime_pattern (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (p : ℕ) (h : p.Prime) :
    Pattern (ψ p) (fun P : Ideal (𝓞 K) => absNorm P = p) := by
  have : Fact p.Prime := ⟨h⟩
  apply O.pattern
  rcases h.eq_two_or_odd with rfl|h'
  · simpa using O.two_pattern hp hs ho
  exact O.odd_pattern hp hs ho (Nat.odd_iff.mpr h')
end OrderData
end GLPrime.Registry
end
end
-- Quadratic.Above
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
def rational (K : Type*) [Field K] (n : ℕ) : Ideal (𝓞 K) :=
  Ideal.span {(n:𝓞 K)}
include O in
lemma OrderData.norm_rat (m : ℕ) : absNorm (rational K m) = m^2 := by
  rw [rational,Ideal.absNorm_span_natCast,O.rank]
lemma rat_nonzero (K : Type*) [Field K] [NumberField K] (hm : 0 < m) :
    rational K m ≠ 0 := by
  simp [rational,hm.ne']
lemma norm_dvd_eq (hd : I ∣ J) (h : absNorm I = absNorm J) (hn : absNorm I ≠ 0) : I = J := by
  obtain ⟨A,rfl⟩ := hd
  rw [map_mul] at h
  have ha : absNorm A = 1 := (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn)
    (h.symm.trans (mul_one _).symm))
  rw [Ideal.absNorm_eq_one_iff.mp ha,← Ideal.one_eq_top,mul_one]
lemma within_rat (hi : absNorm I = p) : I ∣ rational K p := by
  rw [← hi,Ideal.dvd_iff_le]
  exact Ideal.span_singleton_absNorm_le _
lemma norm_prime (hp : p.Prime) (hi : absNorm I = p) : Prime I := by
  have hn : I ≠ ⊥ := by intro h;rw [h,Ideal.absNorm_bot] at hi;exact hp.ne_zero hi.symm
  apply (Ideal.prime_iff_isPrime hn).mpr
  exact Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr (hi.symm ▸ hp))
lemma above (hp : p.Prime) (h : p ∣ absNorm I) :
    ∃ A : Ideal (𝓞 K), Prime A ∧ A ∣ rational K p ∧ A ∣ I := by
  obtain ⟨A,ha,ht,hi⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I h
  have hh : (p:𝓞 K) ∈ A := by
    have ha' : (p:ℤ) ∈ A.under ℤ := by rw [ht];exact Ideal.subset_span (by simp)
    simpa [Ideal.under] using ha'
  refine ⟨A,?_,Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hh),hi⟩
  have hn : A ≠ ⊥ := by
    intro ht
    rw [ht,Ideal.mem_bot,Nat.cast_eq_zero] at hh
    exact hp.ne_zero hh
  exact (Ideal.prime_iff_isPrime hn).mpr ha.isPrime
include O in
lemma OrderData.complement_norm (hp : p.Prime) (hi : absNorm I = p) :
    ∃ J : Ideal (𝓞 K), absNorm J = p ∧ rational K p = I * J := by
  obtain ⟨J,h⟩ := within_rat hi
  have he := O.norm_rat p
  rw [h,map_mul,hi,sq] at he
  exact ⟨J,Nat.eq_of_mul_eq_mul_left hp.pos he,h⟩
include O in
lemma OrderData.distinct_product (hp : p.Prime) (hi : absNorm I = p) (hj : absNorm J = p)
    (hij : I ≠ J) : rational K p = I*J := by
  obtain ⟨Q,hQ,he⟩ := O.complement_norm hp hi
  have hd := within_rat hj
  rw [he] at hd
  rcases (norm_prime hp hj).dvd_or_dvd hd with ht|ht
  · exact (hij (norm_dvd_eq ht (hj.trans hi.symm) (hj.symm ▸ hp.ne_zero)).symm).elim
  exact he.trans (congrArg (I * ·) (norm_dvd_eq ht (hj.trans hQ.symm) (hj.symm ▸ hp.ne_zero)).symm)
include O in
lemma OrderData.inert (hp : p.Prime) (h : ∀ P : Ideal (𝓞 K), absNorm P ≠ p) :
    Prime (rational K p) := by
  obtain ⟨A,ha,hd,_⟩ := above (K:=K) (I:=rational K p) hp
    (by rw [O.norm_rat,sq];exact dvd_mul_right _ _)
  have hn := map_dvd absNorm hd
  rw [O.norm_rat] at hn
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hn
  interval_cases k
  · rw [pow_zero] at he
    rw [Ideal.absNorm_eq_one_iff.mp he,← Ideal.one_eq_top] at ha
    exact (ha.not_isUnit isUnit_one).elim
  · rw [pow_one] at he;exact (h A he).elim
  rw [← norm_dvd_eq hd (he.trans (O.norm_rat p).symm) (by rw [he];exact pow_ne_zero _ hp.ne_zero)]
  exact ha
inductive Splitting (K : Type*) [Field K] [NumberField K] (p : ℕ) (v : ℂ) : Prop where
  | inert (hv : v = -1) (h : Prime (rational K p))
  | ram (hv : v = 0) (P : Ideal (𝓞 K)) (hn : absNorm P = p) (he : rational K p = P * P)
  | split (hv : v = 1) (P Q : Ideal (𝓞 K)) (hn : absNorm P = p) (hm : absNorm Q = p)
      (hd : P ≠ Q) (he : rational K p = P * Q)
include O in
lemma OrderData.splitting [NeZero N] (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    {p : ℕ} (ht : p.Prime) : Splitting K p (ψ p) := by
  cases O.prime_pattern hp hs ho _ ht with
  | empty h hn => exact .inert h (O.inert ht hn)
  | single h P hn hu =>
    obtain ⟨Q,hq,he⟩ := O.complement_norm ht hn
    rw [hu _ hq] at he
    exact .ram h P hn he
  | double h P Q hn hm hd => exact .split h P Q hn hm hd (O.distinct_product ht hn hm hd)
end GLPrime.Registry
end
end
-- Quadratic.Coverage
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
lemma prime_dvd_eq (hP : Prime P) (hQ : Prime Q) (h : P ∣ Q) : P = Q :=
  le_antisymm (Ideal.dvd_iff_le.mp (((hP.dvd_prime_iff_associated hQ).mp h).symm.dvd))
    (Ideal.dvd_iff_le.mp h)
lemma inert_cover (hp : p.Prime) (hr : Prime (rational K p)) (h : p ∣ absNorm I) :
    rational K p ∣ I := by
  obtain ⟨A,ha,hd,hi⟩ := above hp h
  rwa [prime_dvd_eq ha hr hd] at hi
lemma two_cover (hp : p.Prime) (hP : absNorm P = p) (hQ : absNorm Q = p)
    (he : rational K p = P*Q) (h : p ∣ absNorm I) : P ∣ I ∨ Q ∣ I := by
  obtain ⟨A,ha,hd,hi⟩ := above hp h
  rw [he] at hd
  rcases ha.dvd_or_dvd hd with ht|ht
  · left;rwa [prime_dvd_eq ha (norm_prime hp hP) ht] at hi
  right;rwa [prime_dvd_eq ha (norm_prime hp hQ) ht] at hi
lemma two_inter (hp : p.Prime) (hP : absNorm P = p) (hQ : absNorm Q = p)
    (hne : P ≠ Q) : P*Q ∣ I ↔ P ∣ I ∧ Q ∣ I := by
  constructor
  · exact fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩
  rintro ⟨hi,hj⟩
  obtain ⟨A,rfl⟩ := hi
  rcases (norm_prime hp hQ).dvd_or_dvd hj with ha|ha
  · exact (hne (prime_dvd_eq (norm_prime hp hQ) (norm_prime hp hP) ha).symm).elim
  exact mul_dvd_mul_left _ ha
def fiberOf (K : Type*) [Field K] [NumberField K] (m : ℕ) : Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq m).toFinset
@[simp] theorem fiber_mem : I ∈ fiberOf K m ↔ absNorm I = m := by simp [fiberOf]
lemma fiber_one (K : Type*) [Field K] [NumberField K] : fiberOf K 1 = {1} := by
  ext I
  simp [Ideal.absNorm_eq_one_iff,Ideal.one_eq_top]
def weightSum (F : Ideal (𝓞 K) →* ℂ) (m : ℕ) : ℂ :=
  ∑ I ∈ fiberOf K m, F I
@[simp] theorem weight_one (F : Ideal (𝓞 K) →* ℂ) : weightSum F 1 = 1 := by
  rw [weightSum,fiber_one,sum_singleton,map_one]
lemma fiber_mul (F : Ideal (𝓞 K) →* ℂ) (hP : 0 < absNorm P) (m : ℕ) :
    (∑ I ∈ fiberOf K (absNorm P*m), if P ∣ I then F I else 0) = F P * weightSum F m := by
  rw [← sum_filter,weightSum,mul_sum]
  have hn : P ≠ 0 := by intro ht;rw [ht] at hP;simp at hP
  symm
  refine sum_bij (fun I _ => P * I) ?_ ?_ ?_ ?_
  · exact fun I hi => mem_filter.mpr ⟨fiber_mem.mpr (by rw [map_mul,fiber_mem.mp hi]),dvd_mul_right _ _⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hn he
  · intro I hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    obtain ⟨J,rfl⟩ := ht
    rw [fiber_mem,map_mul] at hi
    exact ⟨J,fiber_mem.mpr (Nat.eq_of_mul_eq_mul_left hP hi),rfl⟩
  exact fun I _ => (map_mul F _ _).symm
end GLPrime.Registry
end
end
-- Quadratic.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable (F : Ideal (𝓞 K) →* ℂ) {v : ℂ}
lemma fiber_at_p (hP : absNorm P = p) (hp : p.Prime) (n : ℕ) :
    (∑ I ∈ fiberOf K (p*n), if P ∣ I then F I else 0) = F P * weightSum F n := by
  simpa only [hP] using fiber_mul F (hP.symm ▸ hp.pos : 0 < absNorm P) n
lemma fiber_at_p_sq (hP : absNorm P = p^2) (hp : p.Prime) (n : ℕ) :
    (∑ I ∈ fiberOf K (p*n), if P ∣ I then F I else 0) =
    if p ∣ n then F P * weightSum F (n/p) else 0 := by
  split
  next hd =>
    obtain ⟨j,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp.pos,← mul_assoc,← sq,← hP]
    exact fiber_mul F (by rw [hP];exact pow_pos hp.pos _) j
  next hn =>
    refine sum_eq_zero fun I hi => ite_eq_right fun h => hn ?_
    have hh := map_dvd absNorm h
    rw [fiber_mem.mp hi,hP,sq] at hh
    exact (Nat.dvd_of_mul_dvd_mul_left hp.pos hh)
include O in
lemma inert_euler (hp : p.Prime) (hr : Prime (rational K p)) (n : ℕ) :
    weightSum F (p*n) = if p ∣ n then F (rational K p) * weightSum F (n/p) else 0 := by
  rw [← fiber_at_p_sq F (O.norm_rat _) hp n,weightSum]
  refine sum_congr rfl fun I hi => Eq.symm (ite_eq_left ?_)
  exact inert_cover hp hr (by rw [fiber_mem.mp hi];exact dvd_mul_right _ _)
lemma ram_euler (hp : p.Prime) (hn : absNorm P = p) (he : rational K p = P*P)
    (n : ℕ) : weightSum F (p*n) = F P * weightSum F n := by
  rw [← fiber_at_p F hn hp,weightSum]
  refine sum_congr rfl fun I hi => Eq.symm (ite_eq_left ?_)
  exact or_self_iff.mp (two_cover hp hn hn he (by rw [fiber_mem.mp hi];exact dvd_mul_right _ _))
include O in
lemma split_euler (hp : p.Prime) (hn : absNorm P = p) (hm : absNorm Q = p) (hd : P ≠ Q)
    (he : rational K p = P*Q) (n : ℕ) :
    weightSum F (p*n) = (F P+F Q)*weightSum F n -
      if p ∣ n then F (rational K p) * weightSum F (n/p) else 0 := by
  rw [add_mul,← fiber_at_p F hn hp,← fiber_at_p F hm hp,← fiber_at_p_sq F (O.norm_rat _) hp,
    ← sum_add_distrib,← sum_sub_distrib,weightSum,he]
  refine sum_congr rfl fun I hi => ?_
  rw [two_inter hp hn hm hd]
  rcases two_cover hp hn hm he (I:=I)
    (by rw [fiber_mem.mp hi];exact dvd_mul_right _ _) with H|H <;> simp [H]
include O in
theorem weight_recurrence (hp : p.Prime) (hs : Splitting K p v) (n : ℕ) :
    weightSum F (p*n) = weightSum F p * weightSum F n -
      if p ∣ n then v * F (rational K p) * weightSum F (n/p) else 0 := by
  cases hs with
  | inert hv hr =>
    have hh := inert_euler O F hp hr 1
    rw [mul_one,ite_eq_right hp.not_dvd_one] at hh
    rw [inert_euler O F hp hr,hh,hv]
    split <;> ring
  | ram hv P hn he =>
    have hh := ram_euler F hp hn he 1
    rw [mul_one,weight_one,mul_one] at hh
    rw [ram_euler F hp hn he,hh,hv]
    split <;> ring
  | split hv P Q hn hm hd he =>
    have hh := split_euler O F hp hn hm hd he 1
    rw [mul_one,ite_eq_right hp.not_dvd_one,weight_one,mul_one,sub_zero] at hh
    rw [split_euler O F hp hn hm hd he,hh,hv,one_mul]
end GLPrime.Registry
end
end
-- Quadratic.Coefficients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open DirichletCharacter ArithmeticFunction
def idealCount (K : Type*) [Field K] [NumberField K] :=
  weightSum (1 : Ideal (𝓞 K) →* ℂ)
lemma idealCount_card (n : ℕ) : idealCount K n =
    (Nat.card {I : Ideal (𝓞 K) // absNorm I = n}:ℂ) := by
  simp only [idealCount,weightSum,MonoidHom.one_apply,sum_const,nsmul_eq_mul,mul_one,fiberOf]
  rw [← Set.ncard_eq_toFinset_card _ _,Set.ncard_def]
  rfl
@[simp] theorem idealCount_one (K : Type*) [Field K] [NumberField K] : idealCount K 1 = 1 :=
  weight_one _
include O in
lemma count_prime (hp : p.Prime) (hs : Splitting K p z) :
    idealCount K p = 1+z := by
  let F := (1 : Ideal (𝓞 K) →* ℂ)
  cases hs with
  | inert hv hr =>
    simpa [hv,F,idealCount,hp.not_dvd_one] using inert_euler O F hp hr 1
  | ram hv P hn he =>
    simpa [hv,F,idealCount] using ram_euler F hp hn he 1
  | split hv P Q hn hm hd he =>
    simpa [hv,F,idealCount,hp.not_dvd_one] using split_euler O F hp hn hm hd he 1
include O in
lemma count_step (hp : p.Prime) (hs : Splitting K p z) (m : ℕ) :
    idealCount K (p*m) = (1+z) * idealCount K m -
      if p ∣ m then z * idealCount K (m/p) else 0 := by
  rw [← count_prime O hp hs]
  simpa only [idealCount,MonoidHom.one_apply,mul_one] using weight_recurrence O 1 hp hs m
include O in
lemma count_power (hp : p.Prime) (hs : Splitting K p z) (hm : ¬ p ∣ m) (k : ℕ) :
    idealCount K (p^k*m) = (∑ j ∈ range (k+1), z^j) * idealCount K m := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => rw [pow_one,count_step O hp hs,ite_eq_right hm];simp [sum_range_succ]
  | more k h₀ h₁ =>
    rw [pow_succ',mul_assoc,count_step O hp hs,ite_eq_left
      (dvd_mul_of_dvd_left (dvd_pow_self p (Nat.succ_ne_zero _)) _),h₁,
      show (p^(k+1)*m)/p = p^k*m by rw [pow_succ',mul_assoc,Nat.mul_div_cancel_left _ hp.pos],
      h₀]
    simp only [sum_range_succ,pow_succ]
    ring
lemma zeta_power (hp : p.Prime) (k : ℕ) :
    ψ.zetaMul (p^k) = ∑ j ∈ range (k+1), ψ p ^ j := by
  refine (coe_zeta_mul_apply (f:=toArithmeticFunction (ψ ·)) (x:=p^k)).trans ?_
  simp only [toArithmeticFunction,coe_mk,
    Nat.sum_divisors_prime_pow hp,pow_eq_zero_iff',hp.ne_zero,ne_eq,false_and,ite_false,
    Nat.cast_pow,map_pow]
include O in
lemma ideal_count [NeZero N] (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hn : n ≠ 0) :
    idealCount K n = ψ.zetaMul n := by
  induction n using Nat.recOnPrimePow with
  | zero => contradiction
  | one => rw [idealCount_one,ψ.isMultiplicative_zetaMul.map_one]
  | prime_pow_mul m p k ht hm _ ih =>
    rw [count_power O ht (O.splitting hp hs ho ht) hm,
      ψ.isMultiplicative_zetaMul.map_mul_of_coprime ((ht.coprime_iff_not_dvd.mpr hm).pow_left k),
      zeta_power ht,ih (right_ne_zero_of_mul hn)]
end GLPrime.Registry
end
end
-- Quadratic.Residue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open DirichletCharacter ArithmeticFunction
variable [NeZero N]
omit [NeZero N] in
lemma convolution_zeta (ψ : DirichletCharacter ℂ N) :
    LSeries.convolution (1:ℕ → ℂ) (fun n => ψ n) = ψ.zetaMul := by
  have hh : toArithmeticFunction (1:ℕ → ℂ) = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    ext n
    by_cases h : n=0
    · simp [h]
    simp [toArithmeticFunction,h]
  rw [LSeries.convolution,hh]
  rfl
include O in
theorem quadratic_zeta (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) {s : ℂ}
    (h : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * ψ.LFunction s := by
  rw [ψ.LFunction_eq_LSeries h,← LSeries_one_eq_riemannZeta h,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr h) (ψ.LSeriesSummable_of_one_lt_re h),
    convolution_zeta]
  apply LSeries_congr
  intro n hn
  exact (idealCount_card _).symm.trans (ideal_count O hp hs ho hn)
include O in
lemma quadratic_one (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hψ : ψ ≠ 1) :
    ψ.LFunction 1 = (dedekindZeta_residue K:ℂ) := by
  have h0 : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 (1:ℂ)) := by
    simpa using (Complex.continuous_ofReal.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ)))
  have h1 : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h0,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact show (t:ℂ) ≠ 1 by exact_mod_cast (show 1 < t from ht).ne'
  have hh := (riemannZeta_residue_one.comp h1).mul
    ((ψ.differentiableAt_LFunction 1 (.inr hψ)).continuousAt.tendsto.comp h0)
  rw [one_mul] at hh
  refine tendsto_nhds_unique (hh.congr' ?_) (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Function.comp_apply,quadratic_zeta O hp hs ho
    (show 1 < (t:ℂ).re from ht),mul_assoc]
include O in
theorem quadratic_zero (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hψ : ψ ≠ 1) :
    ‖ψ.LFunction 0‖ = 2 * (classNumber K:ℝ) / Nat.card (𝓞 K)ˣ := by
  have he := odd_norm hp hs ho hψ
  rw [quadratic_one O hp hs ho hψ,Complex.norm_real,
    Real.norm_of_nonneg (dedekindZeta_residue_pos K).le,O.residue] at he
  apply mul_left_cancel₀ Real.pi_ne_zero
  rw [he]
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  field_simp
end GLPrime.Registry
end
end
-- Residue.Units
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
section
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
lemma lift_unit (h : ∀ x, IsUnit (f x) → IsUnit x) (hs : Function.Surjective f) :
    Function.Surjective (Units.map f.toMonoidHom) := by
  intro u
  obtain ⟨x,hx⟩ := hs u.val
  have hh : IsUnit x := h x (hx.symm ▸ u.isUnit)
  exact ⟨hh.unit,Units.ext (by simpa using hx)⟩
def unit_fiber (h : ∀ x, IsUnit (f x) → IsUnit x) :
    (Units.map f.toMonoidHom).ker ≃ f.toAddMonoidHom.ker := by
  have hu (x : f.toAddMonoidHom.ker) : IsUnit (x.val+1) := by
    apply h
    rw [map_add,show f x.val = 0 from x.property,map_one,zero_add]
    exact isUnit_one
  refine ⟨fun x => ⟨(x.val:R)-1,?_⟩,fun y => ⟨(hu y).unit,?_⟩,?_,?_⟩
  · have he : f (x.val:R) = 1 := congrArg Units.val (show Units.map f.toMonoidHom x.val = 1 from x.property)
    change f (_ - 1) = 0
    rw [map_sub,he,map_one,sub_self]
  · apply MonoidHom.mem_ker.mpr
    apply Units.ext
    change f ((hu y).unit:R) = 1
    rw [(hu y).unit_spec,map_add,show f y.val = 0 from y.property,map_one,zero_add]
  · intro x
    apply Subtype.ext
    apply Units.ext
    simp
  intro y
  apply Subtype.ext
  simp
lemma count_units (h : ∀ x, IsUnit (f x) → IsUnit x) (hs : Function.Surjective f) :
    Nat.card Rˣ * Nat.card S = Nat.card R * Nat.card Sˣ := by
  have ha := AddSubgroup.card_ker_mul_card_of_surjective (f:=f.toAddMonoidHom) hs
  have hb := Subgroup.card_ker_mul_card_of_surjective (lift_unit f h hs)
  rw [← ha,← hb,Nat.card_congr (unit_fiber f h)]
  ring
end
def idealPhi (I : Ideal (𝓞 K)) := Nat.card (𝓞 K ⧸ I)ˣ
omit [NumberField K] in
lemma phi_mul (h : IsCoprime I J) : idealPhi (I*J) = idealPhi I * idealPhi J := by
  let e := Ideal.quotientMulEquivQuotientProd I J h
  rw [idealPhi,Nat.card_congr (Units.mapEquiv e.toMulEquiv).toEquiv,
    Nat.card_congr (MulEquiv.prodUnits).toEquiv,Nat.card_prod]
  rfl
lemma phi_old (hi : I ≠ 0) (hd : I ^ 2 ≤ J*I) :
    idealPhi (J*I) = absNorm J * idealPhi I := by
  have h : J*I ≤ I := Ideal.mul_le_right
  have hs (x : 𝓞 K ⧸ J*I) : IsUnit (Ideal.Quotient.factor h x) → IsUnit x := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk]
    intro hx
    have hh := (Ideal.Quotient.isUnit_mk_pow_iff_isUnit_mk I two_ne_zero).mpr hx
    simpa only [Ideal.Quotient.factor_mk] using hh.map (Ideal.Quotient.factor hd)
  have he := count_units _ hs (Ideal.Quotient.factor_surjective h)
  rw [← Ideal.absNorm_eq_natCard,← Ideal.absNorm_eq_natCard,map_mul] at he
  have hn : absNorm I ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff] using hi
  apply mul_right_cancel₀ hn
  exact he.trans (mul_right_comm _ _ _)
lemma phi_increase (hi : I ≠ 0) (h : J ∣ I) :
    idealPhi (J*I) = absNorm J * idealPhi I := by
  apply phi_old hi
  rw [sq]
  exact Ideal.dvd_iff_le.mp (mul_dvd_mul_right h I)
lemma prime_max (hp : Prime P) : P.IsMaximal :=
  ((Ideal.prime_iff_isPrime hp.ne_zero).mp hp).isMaximal hp.ne_zero
lemma phi_prime (hp : Prime P) : idealPhi P = absNorm P - 1 := by
  have : P.IsMaximal := prime_max hp
  have hf : Finite (𝓞 K ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp
    (by simpa [Ideal.absNorm_eq_zero_iff] using hp.ne_zero)
  let _ := Ideal.Quotient.field P
  rw [idealPhi,Ideal.absNorm_eq_natCard,Nat.card_units]
lemma coprime_prime (hp : Prime P) (hd : ¬ P ∣ I) : IsCoprime P I := by
  have h : P < P ⊔ I := lt_of_le_of_ne le_sup_left (by
    intro he
    apply hd
    exact Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq he.symm))
  exact Ideal.isCoprime_iff_sup_eq.mpr ((prime_max hp).1.2 _ h)
end GLPrime.Registry
end
end
-- Residue.Ramified
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
lemma phi_one (K : Type*) [Field K] [NumberField K] : idealPhi (1 : Ideal (𝓞 K)) = 1 := by
  have hc : Nat.card (𝓞 K ⧸ (1 : Ideal (𝓞 K))) = 1 := by
    rw [← Ideal.absNorm_eq_natCard,map_one]
  have hs := (Nat.card_eq_one_iff_unique.mp hc).1
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
lemma ram_dvd_iff (hp : p.Prime) (hP : absNorm P = p) (he : rational K p = P * P) :
    p ∣ absNorm I ↔ P ∣ I := by
  refine ⟨fun h => or_self_iff.mp (two_cover hp hP hP he h),?_⟩
  intro hi
  rw [← hP]
  exact map_dvd absNorm hi
lemma phi_ram_step (hp : p.Prime) (hP : absNorm P = p) (he : rational K p = P * P)
    (hi : I ≠ 0) (ht : idealPhi I = (absNorm I).totient) :
    idealPhi (P*I) = (absNorm (P*I)).totient := by
  rw [map_mul,hP]
  by_cases hd : p ∣ absNorm I
  · rw [Nat.totient_mul_of_dvd hd,phi_increase hi ((ram_dvd_iff hp hP he).mp hd),hP,ht]
  have hp' := norm_prime hp hP
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hd,
    phi_mul (coprime_prime hp' (mt (ram_dvd_iff hp hP he).mpr hd)),phi_prime hp',hP,ht]
lemma phi_ramified (hi : I ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ absNorm I →
      ∃ P : Ideal (𝓞 K), absNorm P = p ∧ rational K p = P * P) :
    idealPhi I = (absNorm I).totient := by
  have hn : 0 < absNorm I := Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using hi)
  clear hi
  generalize he : absNorm I = n at hn
  induction n using Nat.strong_induction_on generalizing I with
  | ind n ih =>
    by_cases ht : n = 1
    · rw [Ideal.absNorm_eq_one_iff.mp (he.trans ht),← Ideal.one_eq_top,ht,Nat.totient_one,phi_one]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht
    obtain ⟨P,hP,hc⟩ := h p hp (he.symm ▸ hd)
    obtain ⟨J,rfl⟩ := (ram_dvd_iff hp hP hc).mp (he.symm ▸ hd)
    rw [map_mul,hP] at he
    have hj : 0 < absNorm J := Nat.pos_of_mul_pos_left (he.symm ▸ hn : 0 < p * absNorm J)
    have hj' : J ≠ 0 := by intro hz;rw [hz,map_zero] at hj;omega
    rw [← he,← hP,← map_mul]
    refine phi_ram_step hp hP hc hj' (ih _ ?_ ?_ rfl hj)
    · rw [← he]
      exact lt_mul_of_one_lt_left hj hp.one_lt
    intro r hr hd'
    exact h r hr (by rw [map_mul];exact dvd_mul_of_dvd_right hd' _)
end GLPrime.Registry
end
end
-- Residue.Raising
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
lemma rat_mul (K : Type*) [Field K] (m n : ℕ) :
    rational K (m*n) = rational K m * rational K n := by
  rw [rational,rational,rational,Nat.cast_mul,Ideal.span_singleton_mul_span_singleton]
lemma rat_dvd (K : Type*) [Field K] (h : m ∣ n) :
    rational K m ∣ rational K n := by
  obtain ⟨a,rfl⟩ := h
  rw [rat_mul]
  exact dvd_mul_right _ _
lemma coprime_rat (K : Type*) [Field K] [NumberField K] (h : m.Coprime n) :
    IsCoprime (rational K m) (rational K n) := by
  rw [Ideal.isCoprime_iff_sup_eq,rational,rational,Ideal.sup_eq_top_iff_isCoprime]
  simpa using h.isCoprime.map (Int.castRingHom (𝓞 K))
lemma phi_both (hi : I ≠ 0) (hP : P ∣ I) (hQ : Q ∣ I) (hq : Q ≠ 0) :
    idealPhi (P*Q*I) = absNorm (P*Q)*idealPhi I := by
  rw [mul_assoc,phi_increase (mul_ne_zero hq hi) (dvd_mul_of_dvd_right hP _),
    map_mul,phi_increase hi hQ,mul_assoc]
include O in
lemma phi_repeat (hi : I ≠ 0) (hp : p.Prime) (hs : Splitting K p z) (hd : rational K p ∣ I ^ 2) :
    idealPhi (rational K p*I) = p^2 * idealPhi I := by
  rw [← O.norm_rat p]
  have ha {P Q : Ideal (𝓞 K)} (hP : absNorm P = p) (hQ : absNorm Q = p)
      (he : rational K p = P * Q) :
      idealPhi (rational K p * I) = absNorm (rational K p) * idealPhi I := by
    rw [he] at hd ⊢
    exact phi_both hi ((norm_prime hp hP).dvd_of_dvd_pow (dvd_of_mul_right_dvd hd))
      ((norm_prime hp hQ).dvd_of_dvd_pow (dvd_of_mul_left_dvd hd)) (norm_prime hp hQ).ne_zero
  cases hs with
  | inert _ hr => exact phi_increase hi (hr.dvd_of_dvd_pow hd)
  | ram _ P hn he => exact ha hn hn he
  | split _ P Q hn hm _ he => exact ha hn hm he
include O in
lemma phi_fresh (hp : p.Prime) (hs : Splitting K p z) (hz : z ≠ 0) :
    (idealPhi (rational K p):ℂ) = ((p:ℂ)-1)*(p-z) := by
  cases hs with
  | inert hv hr =>
    rw [phi_prime hr,O.norm_rat,hv,Nat.cast_sub (one_le_pow₀ hp.one_le)]
    push_cast
    ring
  | ram hv => exact (hz hv).elim
  | split hv P Q hn hm hd he =>
    have hP := norm_prime hp hn
    have hQ := norm_prime hp hm
    have hc := coprime_prime hP (fun h => hd (prime_dvd_eq hP hQ h))
    rw [he,phi_mul hc,phi_prime hP,phi_prime hQ,hn,hm,hv,Nat.cast_mul,Nat.cast_sub hp.one_le,
      Nat.cast_one]
end GLPrime.Registry
end
end
-- Residue.Modulus
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
namespace OrderData
def δ : 𝓞 K := 2*O.ω - O.B
def different : Ideal (𝓞 K) := Ideal.span {O.δ}
def modIdeal (M : ℕ) := O.different * rational K (M/N)
def scalar (M : ℕ) : 𝓞 K := O.δ * (↑(M/N):𝓞 K)
omit [NeZero N] in
lemma delta_sq : O.δ ^ 2 = -(N:𝓞 K) := by
  have hd := congrArg (Int.cast (R:=𝓞 K)) O.disc
  push_cast at hd
  rw [δ]
  linear_combination 4*O.relation + hd
omit [NeZero N] in
lemma different_sq : O.different ^ 2 = rational K N := by
  rw [different,sq,Ideal.span_singleton_mul_span_singleton,← sq,O.delta_sq,
    Ideal.span_singleton_neg,rational]
omit [NeZero N] in
lemma different_norm : absNorm O.different = N := by
  have h := congrArg absNorm O.different_sq
  rw [map_pow,O.norm_rat] at h
  exact (Nat.pow_left_injective (n:=2) two_ne_zero) h
omit [NeZero N] in
lemma mod_principal (M : ℕ) : O.modIdeal M = Ideal.span {O.scalar M} := by
  rw [modIdeal,rational,different,Ideal.span_singleton_mul_span_singleton,scalar]
omit [NeZero N] in
lemma mod_norm (M : ℕ) : absNorm (O.modIdeal M) = N * (M/N)^2 := by
  rw [modIdeal,map_mul,O.norm_rat,O.different_norm]
omit [NeZero N] in
lemma mod_times (h : N ∣ M) : O.different * O.modIdeal M = rational K M := by
  rw [modIdeal,← mul_assoc,← sq,O.different_sq,← rat_mul,Nat.mul_div_cancel' h]
omit [NeZero N] in
lemma mod_divides (h : N ∣ M) : O.modIdeal M ∣ rational K M := by
  rw [← O.mod_times h]
  exact dvd_mul_left _ _
omit [NeZero N] in
lemma mod_square (h : N ∣ M) : O.modIdeal M ^ 2 = rational K M * rational K (M/N) := by
  rw [sq,← O.mod_times h,modIdeal]
  ring
omit [NeZero N] in
lemma mod_ne (hm : 0 < M) (h : N ∣ M) : O.modIdeal M ≠ 0 :=
  ne_zero_of_dvd_ne_zero (rat_nonzero _ hm) (O.mod_divides h)
lemma mod_base : O.modIdeal N = O.different := by
  rw [modIdeal,Nat.div_self (NeZero.pos N),rational,Nat.cast_one,Ideal.span_singleton_one,
    ← Ideal.one_eq_top,mul_one]
lemma mod_raise (h : N ∣ M) (p : ℕ) : O.modIdeal (M*p) = rational K p * O.modIdeal M := by
  obtain ⟨k,rfl⟩ := h
  rw [modIdeal,modIdeal,Nat.mul_assoc,Nat.mul_div_cancel_left _ (NeZero.pos N),
    Nat.mul_div_cancel_left _ (NeZero.pos N),rat_mul]
  ring
end OrderData
end GLPrime.Registry
end
end
-- Residue.Formula
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
namespace OrderData
lemma phi_base (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    idealPhi (O.modIdeal N) = Nat.totient N := by
  have hd := O.mod_ne (NeZero.pos _) (dvd_refl N)
  have hh : absNorm (O.modIdeal N) = N := by rw [O.mod_base,O.different_norm]
  refine (phi_ramified hd ?_).trans (congrArg _ hh)
  intro p ht h
  rw [hh] at h
  have he : ψ p = 0 := ψ.map_nonunit (fun hu =>
    (ZMod.isUnit_prime_iff_not_dvd ht).mp hu h)
  cases O.splitting hp hs ho ht with
  | inert hv => rw [he] at hv;norm_num at hv
  | ram hv P hn hx => exact ⟨P,hn,hx⟩
  | split hv => rw [he] at hv;norm_num at hv
lemma phi_level (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (h : N ∣ m) (hm : 0 < m) (ht : p.Prime) :
    (idealPhi (O.modIdeal (m*p)):ℂ) =
      (if p ∣ m then (p:ℂ)^2 else (p-1:ℂ)*(p-ψ p)) * idealPhi (O.modIdeal m) := by
  rw [O.mod_raise h]
  have hv := O.splitting hp hs ho ht
  split
  next hd =>
    have h' : rational K p ∣ O.modIdeal m ^ 2 := by
      rw [O.mod_square h]
      exact dvd_mul_of_dvd_left (rat_dvd _ hd) _
    rw [phi_repeat O (O.mod_ne hm h) ht hv h',Nat.cast_mul,Nat.cast_pow]
  next hd =>
    have hu := (ZMod.isUnit_prime_iff_not_dvd (n:=N) ht).mpr
      (fun hpN => hd (hpN.trans h))
    have hc := (coprime_rat K (ht.coprime_iff_not_dvd.mpr hd)).of_isCoprime_of_dvd_right
      (O.mod_divides h)
    rw [phi_mul hc,Nat.cast_mul,phi_fresh O ht hv (hu.map ψ).ne_zero]
theorem full_boundary [NeZero M] (h : N ∣ M) (hp : ψ.IsPrimitive)
    (hs : ψ^2 = 1) (ho : ψ.Odd) (hψ : ψ ≠ 1) :
    boundary (ψ.changeLevel h) = -(idealPhi (O.modIdeal M):ℂ) * ψ.LFunction 0 := by
  refine boundary_propagate hψ (fun m => -(idealPhi (O.modIdeal m):ℂ)*ψ.LFunction 0)
    ?_ ?_ h
  · rw [boundary_conductor hp hs hψ,O.phi_base hp hs ho]
  intro m p hm hpos ht
  rw [O.phi_level hp hs ho hm hpos ht]
  ring
end OrderData
theorem even_boundary [NeZero M] (h : N ∣ M) (hp : ψ.IsPrimitive)
    (hs : ψ^2 = 1) (he : ψ.Even) (hψ : ψ ≠ 1) :
    boundary (ψ.changeLevel h) = 0 := by
  refine boundary_propagate hψ (fun _ => 0) ?_ (by simp) h
  rw [boundary_conductor hp hs hψ,even_zero he hψ,mul_zero]
end GLPrime.Registry
end
end
-- Residue.Dimension
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
variable [NeZero M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (C : Atlas M ι) {l : ℤ}
theorem Atlas.even_zero (h : N ∣ M) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1)
    (he : ψ.Even) (hψ : ψ ≠ 1) (hM : 5 ≤ M) (hl : 2 ≤ l) :
    C.rankSum l (ψ.changeLevel h) = 0 := by
  have ht := C.balance hM hl (mt (DirichletCharacter.changeLevel_eq_one_iff h).mp hψ)
  rw [even_boundary h hp hs he hψ,neg_zero] at ht
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
theorem Atlas.odd_dimension (h : N ∣ M) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1)
    (ho : ψ.Odd) (hψ : ψ ≠ 1) (hM : 5 ≤ M) (hl : 2 ≤ l) :
    ‖C.rankSum l (ψ.changeLevel h)‖ * Nat.card (𝓞 K)ˣ =
    (classNumber K:ℝ) * idealPhi (O.modIdeal M) := by
  have ht := C.balance hM hl (mt (DirichletCharacter.changeLevel_eq_one_iff h).mp hψ)
  rw [O.full_boundary h hp hs ho hψ,neg_mul,neg_neg] at ht
  have hn := congrArg norm ht
  rw [norm_mul,norm_mul,Complex.norm_two,Complex.norm_natCast,quadratic_zero O hp hs ho hψ] at hn
  have hu : (Nat.card (𝓞 K)ˣ:ℝ) ≠ 0 := by
    rw [O.unit_card]
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  field_simp at hn
  linarith
end GLPrime.Registry
end
end
-- Ray.Extension
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
section
variable {G H : Type} [CommGroup G] [CommGroup H]
abbrev complex_divisible : DivisibleBy (Additive ℂˣ) ℤ := by
  let _ : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn u => by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul:ℂ) (Nat.pos_of_ne_zero hn)
    have hz' : z ≠ 0 := fun he => u.toMul.ne_zero (hz.symm.trans (by rw [he,zero_pow hn]))
    refine ⟨Additive.ofMul (Units.mk0 z hz'),?_⟩
    change Additive.ofMul ((Units.mk0 z hz') ^ n) = Additive.ofMul u.toMul
    exact congrArg Additive.ofMul (Units.ext (by simpa using hz))
  exact AddGroup.divisibleByIntOfDivisibleByNat _
theorem extend_group (i : G →* H) (hi : Function.Injective i) (g : G →* ℂˣ) :
    ∃ f : H →* ℂˣ, ∀ x, f (i x) = g x := by
  let _ := complex_divisible
  have hin : Function.Injective (MonoidHom.toAdditive i).toIntLinearMap :=
    fun _ _ h => congrArg Additive.ofMul (hi h)
  have h := (Module.Baer.of_divisible (Additive ℂˣ)).injective
  obtain ⟨f,hf⟩ := h.out _ hin (MonoidHom.toAdditive g).toIntLinearMap
  exact ⟨MonoidHom.toAdditive.symm f.toAddMonoidHom,fun x => hf (Additive.ofMul x)⟩
variable {A : Type*} [CommMonoid A]
def fractions (i : A →* G) (f : A →* ℂˣ) : Subgroup (G × ℂˣ) where
  carrier := {z | ∃ x y, z = (i x / i y, f x / f y)}
  one_mem' := ⟨1,1,by simp;rfl⟩
  inv_mem' := by rintro _ ⟨x,y,rfl⟩;exact ⟨y,x,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x,y,rfl⟩ ⟨s,t,rfl⟩
    exact ⟨x*s,y*t,by simp [div_mul_div_comm]⟩
theorem extend_fractions (i : A →* G) (g : A →* ℂˣ)
    (hi : ∀ x y, i x = i y → g x = g y) :
    ∃ f : G →* ℂˣ, ∀ x, f (i x) = g x := by
  let H := fractions i g
  let j := (MonoidHom.fst G ℂˣ).comp H.subtype
  let r := (MonoidHom.snd G ℂˣ).comp H.subtype
  have hj : Function.Injective j := by
    rintro ⟨_,x,y,rfl⟩ ⟨_,a,b,rfl⟩ he
    change i x / i y = i a / i b at he
    apply Subtype.ext
    refine Prod.ext he (show g x / g y = g a / g b from ?_)
    rw [div_eq_div_iff_mul_eq_mul,← map_mul,← map_mul]
    apply hi
    rw [map_mul,map_mul]
    exact div_eq_div_iff_mul_eq_mul.mp he
  obtain ⟨f,hf⟩ := extend_group j hj r
  refine ⟨f,fun x => ?_⟩
  exact hf ⟨(i x,g x),x,1,by simp⟩
end
end GLPrime.Registry
end
end
-- Ray.Dual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
section
variable {H G : Type} [CommGroup H] [CommGroup G]
abbrev CharGroup (G : Type) [CommGroup G] := G →* ℂˣ
lemma dual_card (G : Type) [CommGroup G] [Finite G] : Nat.card (CharGroup G) = Nat.card G :=
  CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
abbrev Along (i : H →* G) (u : CharGroup H) := {g : CharGroup G // g.comp i = u}
lemma card_solution (r : G →* H) (hr : Function.Surjective r) (u : H) :
    Nat.card {x // r x = u} * Nat.card H = Nat.card G := by
  obtain ⟨f,hf⟩ := hr u
  let e : {x // r x = u} ≃ r.ker := {
    toFun := fun t => ⟨t.val/f,MonoidHom.mem_ker.mpr (by
      rw [div_eq_mul_inv,map_mul,map_inv,show r t.val=u from t.property,hf,mul_inv_cancel])⟩
    invFun := fun t => ⟨t.val*f,show r (t.val*f) = u from by
      rw [map_mul,show r t.val = 1 from t.property,one_mul,hf]⟩
    left_inv := fun _ => Subtype.ext (div_mul_cancel _ _)
    right_inv := fun _ => Subtype.ext (mul_div_cancel_right _ _)
  }
  rw [Nat.card_congr e,Subgroup.card_ker_mul_card_of_surjective hr]
lemma along_card [Finite G] [Finite H] {i : H →* G} (hi : Function.Injective i)
    (u : CharGroup H) : Nat.card (Along i u) * Nat.card H = Nat.card G := by
  let r : CharGroup G →* CharGroup H := MonoidHom.compHom' i
  have hr : Function.Surjective r := by
    intro t
    obtain ⟨f,hf⟩ := extend_group i hi t
    exact ⟨f,MonoidHom.ext hf⟩
  exact (congrArg (fun k => Nat.card (Along i u) * k) (dual_card H).symm).trans
    ((card_solution r hr u).trans (dual_card G))
end
end GLPrime.Registry
end
end
-- Ray.Phase
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
section
variable {R : Type*} [CommRing R] {J : Ideal R} {x : R}
lemma coprime_element :
    IsCoprime (Ideal.span {x}) J ↔ IsUnit (mk J x) := by
  rw [Ideal.isCoprime_iff_exists,isUnit_iff_exists_inv]
  constructor
  · rintro ⟨a,ha,b,hb,he⟩
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp ha
    refine ⟨mk J c,?_⟩
    have hh := congrArg (mk J) he
    simpa only [map_add,map_mul,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero,map_one] using hh
  rintro ⟨y,hy⟩
  obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x*c,Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),1-x*c,?_,by ring⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,map_mul,hy,sub_self]
end
abbrev reducedUnits (F : Ideal (𝓞 K)) := Units.map (mk F).toMonoidHom
abbrev required (e : 𝓞 K →+* ℂ) (l : ℕ) := (Units.map e.toMonoidHom ^ l)⁻¹
abbrev Phase (F : Ideal (𝓞 K)) (e : 𝓞 K →+* ℂ) (l : ℕ) :=
  Along (reducedUnits F) (required e l)
def phaseValue (v : Phase F e l) : 𝓞 K →* ℂ :=
  ((MulChar.ofUnitHom v.val).toMonoidHom.comp (mk F).toMonoidHom) * e.toMonoidHom ^ l
omit [NumberField K] in
lemma phase_val (v : Phase F e l) (x : 𝓞 K) :
    phaseValue v x = MulChar.ofUnitHom v.val (mk F x) * (e x)^l := rfl
lemma phase_units (v : Phase F e l) (u : (𝓞 K)ˣ) : phaseValue v u = 1 := by
  rw [phase_val]
  have ht : v.val (reducedUnits F u) = required e l u := DFunLike.congr_fun v.property u
  have hv : MulChar.ofUnitHom v.val (mk F u) = (↑(required e l u):ℂ) := by
    rw [← ht]
    exact MulChar.equivToUnitHom_symm_coe v.val (reducedUnits F u)
  rw [hv]
  exact Units.inv_mul (Units.map e.toMonoidHom u ^ l)
lemma phase_ne (v : Phase F e l) {x : 𝓞 K} (hx : x ≠ 0) (h : IsUnit (mk F x))
    (hi : Function.Injective e) : phaseValue v x ≠ 0 := by
  rw [phase_val]
  exact mul_ne_zero ((h.map (MulChar.ofUnitHom v.val)).ne_zero)
    (pow_ne_zero _ (fun he => hx (hi (he.trans (map_zero _).symm))))
end GLPrime.Registry
end
end
-- Ray.Principal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
def primeTo (F : Ideal (𝓞 K)) : Submonoid (𝓞 K) where
  carrier := {x | x ≠ 0 ∧ IsUnit (mk F x)}
  one_mem' := ⟨one_ne_zero,by rw [map_one];exact isUnit_one⟩
  mul_mem' := fun hx hy => ⟨mul_ne_zero hx.1 hy.1,by rw [map_mul];exact hx.2.mul hy.2⟩
def generates (F : Ideal (𝓞 K)) : primeTo F →* (Ideal (𝓞 K))⁰ where
  toFun x := ⟨Ideal.span {x.val},mem_nonZeroDivisors_iff_ne_zero.mpr (by
    rw [Ideal.zero_eq_bot,Ne,Ideal.span_singleton_eq_bot];exact x.property.1)⟩
  map_one' := Subtype.ext (by
    change Ideal.span {(1:𝓞 K)} = (1 : Ideal (𝓞 K))
    rw [Ideal.one_eq_top,Ideal.span_singleton_one])
  map_mul' x y := Subtype.ext (Ideal.span_singleton_mul_span_singleton x.val y.val).symm
def onElements (v : Phase F e l) (hi : Function.Injective e) : primeTo F →* ℂˣ where
  toFun x := Units.mk0 (phaseValue v x.val) (phase_ne v x.property.1 x.property.2 hi)
  map_one' := Units.ext (map_one (phaseValue v))
  map_mul' x y := Units.ext (map_mul (phaseValue v) x.val y.val)
lemma onElements_eq (v : Phase F e l) (hi : Function.Injective e)
    (x y : primeTo F) (h : generates F x = generates F y) :
    onElements v hi x = onElements v hi y := by
  have hh : Ideal.span {x.val} = Ideal.span {y.val} := congrArg Subtype.val h
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hh
  apply Units.ext
  change phaseValue v x.val = phaseValue v y.val
  rw [← hu,map_mul,phase_units,mul_one]
lemma fractional_inj : Function.Injective (FractionalIdeal.mk0 (R:=𝓞 K) K) := by
  intro I J h
  apply Subtype.ext
  apply FractionalIdeal.coeIdeal_injective (K:=K)
  exact congrArg Units.val h
lemma lift_phase (v : Phase F e l) (hi : Function.Injective e) :
    ∃ φ : (Ideal (𝓞 K))⁰ →* ℂˣ, ∀ x : primeTo F, (φ (generates F x):ℂ) = phaseValue v x.val := by
  let r := FractionalIdeal.mk0 (R:=𝓞 K) K
  obtain ⟨f,hf⟩ := extend_fractions (r.comp (generates F)) (onElements v hi)
    (fun x y h => onElements_eq v hi x y (fractional_inj h))
  exact ⟨f.comp r,fun x => congrArg Units.val (hf x)⟩
end GLPrime.Registry
end
end
-- Ray.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
def away (F : Ideal (𝓞 K)) (φ : (Ideal (𝓞 K))⁰ →* ℂˣ) : Ideal (𝓞 K) →* ℂ where
  toFun I := if h : I ∈ (Ideal (𝓞 K))⁰ then
    if IsCoprime I F then (φ ⟨I,h⟩:ℂ) else 0 else 0
  map_one' := by
    rw [dite_eq_left (one_mem _),ite_eq_left (isCoprime_one_left)]
    exact congrArg Units.val (map_one φ)
  map_mul' I J := by
    by_cases hi : I ∈ (Ideal (𝓞 K))⁰
    · by_cases hj : J ∈ (Ideal (𝓞 K))⁰
      · rw [dite_eq_left (mul_mem hi hj),dite_eq_left hi,dite_eq_left hj,IsCoprime.mul_left_iff]
        have he := congrArg Units.val (map_mul φ ⟨I,hi⟩ ⟨J,hj⟩)
        by_cases h₁ : IsCoprime I F <;> by_cases h₂ : IsCoprime J F <;>
          simp only [h₁,h₂,and_self,and_true,and_false,ite_false,ite_true,zero_mul,mul_zero]
        exact he
      have ht : J = 0 := not_not.mp (mt mem_nonZeroDivisors_iff_ne_zero.mpr hj)
      subst J
      simp
    have ht : I = 0 := not_not.mp (mt mem_nonZeroDivisors_iff_ne_zero.mpr hi)
    subst I
    simp
omit [NumberField K] in
lemma away_value (F : Ideal (𝓞 K)) (φ : (Ideal (𝓞 K))⁰ →* ℂˣ)
    (I : (Ideal (𝓞 K))⁰) (h : IsCoprime I.val F) :
    away F φ I.val = (φ I:ℂ) := by
  simp only [away,MonoidHom.coe_mk,OneHom.coe_mk,dite_eq_left I.property,ite_eq_left h]
lemma away_ne (F : Ideal (𝓞 K)) (φ : (Ideal (𝓞 K))⁰ →* ℂˣ) (I : Ideal (𝓞 K)) :
    away F φ I ≠ 0 ↔ I ≠ 0 ∧ IsCoprime I F := by
  by_cases hi : I ∈ (Ideal (𝓞 K))⁰
  · by_cases hc : IsCoprime I F
    · rw [away_value F φ ⟨I,hi⟩ hc]
      exact iff_of_true (Units.ne_zero _) ⟨mem_nonZeroDivisors_iff_ne_zero.mp hi,hc⟩
    simp [away,hc]
  have ht : I = 0 := not_not.mp (mt mem_nonZeroDivisors_iff_ne_zero.mpr hi)
  simp [away,ht]
structure Ray (F : Ideal (𝓞 K)) (e : 𝓞 K →+* ℂ) (l : ℕ) where
  localPart : MulChar (𝓞 K ⧸ F) ℂ
  value : Ideal (𝓞 K) →* ℂ
  support : ∀ I, value I ≠ 0 ↔ I ≠ 0 ∧ IsCoprime I F
  principal : ∀ x, value (Ideal.span {x}) = localPart (mk F x) * e x ^ l
abbrev Labels (F : Ideal (𝓞 K)) (e : 𝓞 K →+* ℂ) (l : ℕ) :=
  Phase F e l × CharGroup (ClassGroup (𝓞 K))
end GLPrime.Registry
end
end
-- Ray.Build
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
def chosen (hi : Function.Injective e) (v : Phase F e l) := (lift_phase v hi).choose
def idealMap (hi : Function.Injective e) (x : Labels F e l) : (Ideal (𝓞 K))⁰ →* ℂˣ :=
  chosen hi x.1 * x.2.comp ClassGroup.mk0
lemma principal_class (x : primeTo F) : ClassGroup.mk0 (generates F x) = 1 :=
  (ClassGroup.mk0_eq_one_iff (generates F x).property).mpr ⟨x.val,rfl⟩
lemma principal_eq (hi : Function.Injective e) (hl : 0 < l) (x : Labels F e l) (z : 𝓞 K) :
    away F (idealMap hi x) (Ideal.span {z}) = phaseValue x.1 z := by
  by_cases hz : z=0
  · rw [hz,phase_val,map_zero e,zero_pow hl.ne',mul_zero]
    simp [away]
  by_cases hu : IsUnit (mk F z)
  · let y : primeTo F := ⟨z,hz,hu⟩
    refine (away_value F (idealMap hi x) (generates F y) (coprime_element.mpr hu)).trans ?_
    simp only [idealMap,MonoidHom.mul_apply,MonoidHom.comp_apply,principal_class,map_one,mul_one]
    exact (lift_phase x.1 hi).choose_spec y
  rw [phase_val,MulChar.map_nonunit _ hu,zero_mul]
  by_contra h
  exact hu (coprime_element.mp ((away_ne _ _ _).mp h).2)
def buildRay (hi : Function.Injective e) (hl : 0 < l) (x : Labels F e l) : Ray F e l where
  localPart := MulChar.ofUnitHom x.1.val
  value := away F (idealMap hi x)
  support := away_ne _ _
  principal := principal_eq hi hl x
lemma class_inj (hi : Function.Injective e) (hF : F ≠ 0) {v : Phase F e l}
    {u t : CharGroup (ClassGroup (𝓞 K))}
    (h : away F (idealMap hi (v,u)) = away F (idealMap hi (v,t))) : u = t := by
  ext a
  obtain ⟨I,rfl,hc⟩ := ClassGroup.exists_mk0_eq_and_isCoprime a hF
  have he := DFunLike.congr_fun h I.val
  rw [away_value _ _ _ hc,away_value _ _ _ hc] at he
  have hx := Units.ext he
  simp only [idealMap,MonoidHom.mul_apply,MonoidHom.comp_apply,mul_right_inj] at hx
  rw [hx]
lemma Ray.local_inj {r s : Ray F e l} (hi : Function.Injective e) (ht : F ≠ 1)
    (h : r.value = s.value) : r.localPart = s.localPart := by
  have : Nontrivial (𝓞 K ⧸ F) := Ideal.Quotient.nontrivial_iff.mpr (by rwa [← Ideal.one_eq_top])
  apply DFunLike.ext
  intro t
  by_cases hu : IsUnit t
  · obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective t
    have hx : e x ≠ 0 := by
      intro hx
      have ht := hi (hx.trans (map_zero _).symm)
      rw [ht,map_zero] at hu
      exact not_isUnit_zero hu
    apply mul_right_cancel₀ (pow_ne_zero l hx)
    rw [← r.principal,← s.principal,h]
  rw [MulChar.map_nonunit _ hu,MulChar.map_nonunit _ hu]
lemma build_injective (hi : Function.Injective e) (hl : 0 < l) (hF : F ≠ 0) (ht : F ≠ 1) :
    Function.Injective (fun x : Labels F e l => (buildRay hi hl x).value) := by
  rintro ⟨u,a⟩ ⟨v,b⟩ h
  have he : MulChar.equivToUnitHom.symm u.val = MulChar.equivToUnitHom.symm v.val :=
    Ray.local_inj hi ht h
  have huv : u=v := Subtype.ext (MulChar.equivToUnitHom.symm.injective he)
  subst v
  exact congrArg (u,·) (class_inj hi hF h)
end GLPrime.Registry
end
end
-- Ray.Conjugation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
namespace OrderData
def bar : 𝓞 K ≃ₐ[ℤ] 𝓞 K :=
  (O.model.symm.trans QuadraticAlgebra.starAlgEquiv).trans O.model
lemma bar_model (x : QuadraticAlgebra ℤ O.A O.B) :
    O.bar (O.model x) = O.model (star x) := by
  simp [bar]
lemma bar_omega : O.bar O.ω = (O.B : 𝓞 K) - O.ω := by
  rw [O.b_one,O.bar_model,← map_intCast O.model,← map_sub]
  congr 1
  ext <;> simp
lemma bar_delta : O.bar O.δ = -O.δ := by
  simp only [δ,map_sub,map_mul,map_ofNat,map_intCast,O.bar_omega]
  ring
lemma norm_formula (x : 𝓞 K) : (↑(Algebra.norm ℤ x):𝓞 K) = x * O.bar x := by
  obtain ⟨z,rfl⟩ := O.model.surjective x
  rw [O.bar_model,← map_mul,Algebra.norm_eq_of_algEquiv,Algebra.norm_quadraticAlgebra_apply,
    ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  simp
lemma delta_image (e : 𝓞 K →+* ℂ) : e O.δ ^ 2 = -(N:ℂ) := by
  rw [← map_pow,O.delta_sq,map_neg,map_natCast]
variable [NeZero N]
lemma delta_conj (e : 𝓞 K →+* ℂ) : conj (e O.δ) = -e O.δ := by
  have he : conj (e O.δ) ^ 2 = e O.δ ^ 2 := by rw [← map_pow,O.delta_image,map_neg,map_natCast]
  apply (eq_or_eq_neg_of_sq_eq_sq _ _ he).resolve_left
  intro hx
  have hv := congrArg Complex.re (O.delta_image e)
  rw [sq,Complex.mul_re,Complex.conj_eq_iff_im.mp hx,Complex.neg_re,Complex.natCast_re] at hv
  have ht : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  nlinarith [sq_nonneg (e O.δ).re]
lemma image_bar (e : 𝓞 K →+* ℂ) (x : 𝓞 K) : e (O.bar x) = conj (e x) := by
  have hw : e (O.bar O.ω) = conj (e O.ω) := by
    have hd := O.delta_conj e
    simp only [δ,map_sub,map_mul,map_ofNat,map_intCast] at hd
    rw [O.bar_omega,map_sub,map_intCast]
    linear_combination -hd / 2
  obtain ⟨a,b,rfl⟩ := O.coordinates x
  simp [hw]
include O in
lemma real_norm (e : 𝓞 K →+* ℂ) (x : 𝓞 K) : (Algebra.norm ℤ x : ℝ) = ‖e x‖ ^ 2 := by
  have h := congrArg e (O.norm_formula x)
  rw [map_intCast,map_mul,O.image_bar,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
include O in
lemma norm_embedding (e : 𝓞 K →+* ℂ) (x : 𝓞 K) :
    (absNorm (Ideal.span {x}):ℝ) = ‖e x‖ ^ 2 := by
  rw [Ideal.absNorm_span_singleton,Nat.cast_natAbs,Int.cast_abs,O.real_norm e,abs_of_nonneg (sq_nonneg _)]
end OrderData
end GLPrime.Registry
end
end
-- Ray.Counting
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
namespace OrderData
lemma norm_product (e : 𝓞 K →+* ℂ) (x : 𝓞 K) :
    x * O.bar x = (absNorm (Ideal.span {x}):𝓞 K) := by
  have h : Algebra.norm ℤ x = (absNorm (Ideal.span {x}):ℤ) := by
    have ht := (O.real_norm e x).trans (O.norm_embedding e x).symm
    exact_mod_cast ht
  rw [← O.norm_formula,h,Int.cast_natCast]
include O in
lemma norm_unit (e : 𝓞 K →+* ℂ) (x : (𝓞 K)ˣ) : ‖e x‖ = 1 := by
  have h := O.norm_embedding e x
  rw [Ideal.span_singleton_eq_top.mpr x.isUnit,Ideal.absNorm_top,Nat.cast_one] at h
  nlinarith [norm_nonneg (e x)]
lemma triple (h : N * 3 ∣ M) : rational K 3 ∣ O.modIdeal M := by
  obtain ⟨k,rfl⟩ := h
  rw [modIdeal,Nat.mul_assoc,Nat.mul_div_cancel_left _ (NeZero.pos N),rat_mul]
  exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
lemma big_mod (h : N * 3 ∣ M) : O.modIdeal M ≠ 1 := by
  have hd := map_dvd absNorm (O.triple h)
  rw [O.norm_rat] at hd
  intro he
  rw [he,map_one] at hd
  norm_num at hd
lemma red_inj (e : 𝓞 K →+* ℂ) (h : N * 3 ∣ M) :
    Function.Injective (reducedUnits (O.modIdeal M)) := by
  intro x y hx
  apply Units.ext
  have hh : Ideal.Quotient.mk (O.modIdeal M) x = Ideal.Quotient.mk (O.modIdeal M) y := congrArg Units.val hx
  have hd := map_dvd absNorm ((O.triple h).trans
    (Ideal.dvd_span_singleton.mpr (Ideal.Quotient.eq.mp hh)))
  rw [O.norm_rat] at hd
  by_contra he
  have hn : absNorm (Ideal.span {(x:𝓞 K)-y}) ≠ 0 := by
    simp [Ideal.absNorm_eq_zero_iff,sub_ne_zero.mpr he]
  have hl : (9:ℝ) ≤ absNorm (Ideal.span {(x:𝓞 K)-y}) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
  rw [O.norm_embedding e,map_sub] at hl
  have ht := norm_sub_le (e x) (e y)
  rw [O.norm_unit e,O.norm_unit e] at ht
  nlinarith [norm_nonneg (e x-e y)]
omit [NeZero N] in
include O in
lemma units_finite : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by
  rw [O.unit_card]; exact NumberField.Units.torsionOrder_ne_zero K)
end OrderData
variable [NeZero M]
theorem OrderData.count_labels (e : 𝓞 K →+* ℂ) (l : ℕ) (h : N * 3 ∣ M) :
    Nat.card (Labels (O.modIdeal M) e l) * Nat.card (𝓞 K)ˣ =
    classNumber K * idealPhi (O.modIdeal M) := by
  have := O.units_finite
  have : Finite (𝓞 K ⧸ O.modIdeal M) := Ideal.finiteQuotientOfFreeOfNeBot _
    (O.mod_ne (NeZero.pos M) ((dvd_mul_right _ _).trans h))
  rw [Labels,Nat.card_prod,dual_card,mul_comm _ (Nat.card (ClassGroup (𝓞 K))),mul_assoc,
    Phase,along_card (O.red_inj e h),Nat.card_eq_fintype_card (α:=ClassGroup (𝓞 K))]
  rfl
theorem Atlas.trace_count {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Atlas M ι)
    (e : 𝓞 K →+* ℂ) (l : ℕ) (h : N * 3 ∣ M) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1)
    (ho : ψ.Odd) (hψ : ψ ≠ 1) (hM : 5 ≤ M) (hl : 1 ≤ l) :
    ‖C.rankSum (l+1) (ψ.changeLevel ((dvd_mul_right _ _).trans h))‖ =
    Nat.card (Labels (O.modIdeal M) e l) := by
  have hu : (Nat.card (𝓞 K)ˣ:ℝ) ≠ 0 := by
    rw [O.unit_card]
    exact_mod_cast NumberField.Units.torsionOrder_ne_zero K
  apply mul_right_cancel₀ hu
  rw [C.odd_dimension O _ hp hs ho hψ hM (by omega)]
  exact_mod_cast (O.count_labels e l h).symm
end GLPrime.Registry
end
end
-- Ray.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
lemma phi_pos (hF : F ≠ 0) : 0 < idealPhi F := by
  have : Finite (𝓞 K ⧸ F) := Ideal.finiteQuotientOfFreeOfNeBot F hF
  exact Nat.card_pos
lemma principal_pow (hI : I ≠ 0) : ∃ x : 𝓞 K, I ^ classNumber K = Ideal.span {x} := by
  let A : (Ideal (𝓞 K))⁰ := ⟨I,mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩
  have hh : ClassGroup.mk0 (A ^ classNumber K) = 1 := by
    rw [map_pow,classNumber,pow_card_eq_one]
  exact (ClassGroup.mk0_eq_one_iff (A ^ classNumber K).property).mp hh |>.principal
lemma local_pow (hF : F ≠ 0) (v : MulChar (𝓞 K ⧸ F) ℂ) {x : 𝓞 K ⧸ F} (hu : IsUnit x) :
    v x ^ idealPhi F = 1 := by
  have : Finite (𝓞 K ⧸ F) := Ideal.finiteQuotientOfFreeOfNeBot F hF
  have h : x ^ idealPhi F = 1 := congrArg Units.val (pow_card_eq_one' (x:=hu.unit))
  rw [← map_pow,h,map_one]
namespace Ray
variable (r : Ray F e l) {s : Ray F e l}
lemma power (hF : F ≠ 0) (hI : r.value I ≠ 0) :
    ∃ x : 𝓞 K, I ^ classNumber K = Ideal.span {x} ∧
      r.value I ^ (classNumber K * idealPhi F) = e x ^ (l * idealPhi F) := by
  obtain ⟨hi,hc⟩ := (r.support I).mp hI
  obtain ⟨x,hx⟩ := principal_pow hi
  have hu : IsUnit (Ideal.Quotient.mk F x) := coprime_element.mp (hx ▸ (hc.pow_left (m:=classNumber K)))
  refine ⟨x,hx,?_⟩
  rw [pow_mul,← map_pow,hx,r.principal,mul_pow,local_pow hF _ hu,one_mul,pow_mul]
include O in
lemma norm_sq [NeZero N] (hF : F ≠ 0) (hI : r.value I ≠ 0) :
    ‖r.value I‖ ^ 2 = (absNorm I:ℝ) ^ l := by
  obtain ⟨x,hx,he⟩ := r.power hF hI
  apply (pow_left_inj₀ (by positivity) (by positivity)
    (mul_pos (classNumber_pos K) (phi_pos hF)).ne').mp
  rw [← pow_mul,mul_comm 2,pow_mul,← norm_pow,he,norm_pow,← pow_mul,mul_comm _ 2,
    pow_mul,← O.norm_embedding,← hx,map_pow,Nat.cast_pow]
  simp only [← pow_mul]
  ring_nf
variable {r}
lemma primes_equal (hi : Function.Injective e) (hl : 0 < l) (hF : F ≠ 0) (hP : Prime P)
    (hQ : Prime Q) (hv : r.value P ≠ 0) (he : r.value P ^ 2 = s.value Q ^ 2) : P = Q := by
  have hw : s.value Q ≠ 0 := fun h => pow_ne_zero 2 hv (he.trans (by rw [h];ring))
  obtain ⟨x,hx,he₁⟩ := r.power hF hv
  obtain ⟨y,hy,he₂⟩ := s.power hF hw
  have hx' : x ^ (l * idealPhi F * 2) = y ^ (l * idealPhi F * 2) := by
    apply hi
    rw [map_pow,map_pow,pow_mul,pow_mul (e y) (l * idealPhi F),← he₁,← he₂,
      ← pow_mul,← pow_mul,mul_comm _ 2,pow_mul,pow_mul (s.value Q) 2,he]
  have hd : P ^ (classNumber K * (l * idealPhi F * 2)) =
      Q ^ (classNumber K * (l * idealPhi F * 2)) := by
    rw [pow_mul,pow_mul Q,hx,hy,Ideal.span_singleton_pow,Ideal.span_singleton_pow,hx']
  have hi' : 0 < classNumber K * (l * idealPhi F * 2) :=
    mul_pos (classNumber_pos K) (mul_pos (mul_pos hl (phi_pos hF)) (by decide))
  exact prime_dvd_eq hP hQ (hP.dvd_of_dvd_pow (hd ▸ dvd_pow_self P hi'.ne' :
    P ∣ Q ^ (classNumber K * (l * idealPhi F * 2))))
end Ray
end GLPrime.Registry
end
end
-- Ray.Separation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
namespace Ray
variable {r s : Ray F e l} {v : ℂ}
lemma at_zero (r : Ray F e l) : r.value 0 = 0 := by
  by_contra h
  exact ((r.support 0).mp h).1 rfl
lemma agree_split (hi : Function.Injective e) (hl : 0 < l) (hF : F ≠ 0)
    (hP : Prime P) (hQ : Prime Q) (hd : P ≠ Q)
    (ha : r.value P + r.value Q = s.value P + s.value Q)
    (hb : r.value P * r.value Q = s.value P * s.value Q) : r.value P = s.value P := by
  have he : (r.value P - s.value P) * (r.value P - s.value Q) = 0 := by
    linear_combination r.value P * ha - hb
  rcases mul_eq_zero.mp he with hx|hx
  · exact sub_eq_zero.mp hx
  by_cases hv : r.value P = 0
  · rw [hv]
    symm
    by_contra h
    exact (r.support P).mpr ((s.support P).mp h) hv
  exact (hd (primes_equal hi hl hF hP hQ hv (congrArg (· ^ 2) (sub_eq_zero.mp hx)))).elim
include O in
lemma split_values (hi : Function.Injective e) (hl : 0 < l) (hF : F ≠ 0)
    (ha : weightSum r.value = weightSum s.value) (hp : p.Prime)
    (hn : absNorm P = p) (hm : absNorm Q = p) (hd : P ≠ Q)
    (he : rational K p = P*Q) :
    r.value P = s.value P ∧ r.value Q = s.value Q := by
  have hx (F : Ideal (𝓞 K) →* ℂ) : weightSum F p = F P + F Q := by
    simpa [hp.not_dvd_one] using split_euler O F hp hn hm hd he 1
  have hv := congrFun ha p
  rw [hx,hx] at hv
  have hw := congrFun ha (p*p)
  rw [split_euler O _ hp hn hm hd he,split_euler O s.value hp hn hm hd he,ha,hv,
    if_pos (dvd_refl _),if_pos (dvd_refl _),Nat.div_self hp.pos,weight_one,he,
    map_mul,map_mul,mul_one,mul_one,sub_right_inj] at hw
  have ht := agree_split hi hl hF (norm_prime hp hn) (norm_prime hp hm) hd hv hw
  exact ⟨ht,add_left_cancel (ht ▸ hv)⟩
include O in
lemma agree_prime (hi : Function.Injective e) (hl : 0 < l) (hF : F ≠ 0)
    (ha : weightSum r.value = weightSum s.value) (hI : Prime I)
    (hp : p.Prime) (ht : p ∣ absNorm I) (hc : Splitting K p v) :
    r.value I = s.value I := by
  cases hc with
  | inert hv hr =>
    rw [← prime_dvd_eq hr hI (inert_cover hp hr ht)]
    have he := congrFun ha (p*p)
    simpa [inert_euler O r.value hp hr,inert_euler O s.value hp hr,Nat.div_self hp.pos] using he
  | ram hv P hn he =>
    rw [← prime_dvd_eq (norm_prime hp hn) hI ((ram_dvd_iff hp hn he).mp ht)]
    have hh := congrFun ha (p*1)
    rw [ram_euler _ hp hn he,ram_euler s.value hp hn he,weight_one,weight_one,
      mul_one,mul_one] at hh
    exact hh
  | split hv P Q hn hm hd he =>
    have hh := split_values O hi hl hF ha hp hn hm hd he
    rcases two_cover hp hn hm he ht with h|h
    · rwa [← prime_dvd_eq (norm_prime hp hn) hI h,hh.1]
    rw [← prime_dvd_eq (norm_prime hp hm) hI h,hh.2]
include O in
theorem equal_value (hi : Function.Injective e) (hl : 0 < l) (hF : F ≠ 0)
    (ha : weightSum r.value = weightSum s.value)
    (hc : ∀ p : ℕ, p.Prime → ∃ v, Splitting K p v) : r.value = s.value := by
  refine MonoidHom.ext fun I => ?_
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => rw [r.at_zero,s.at_zero]
  | h₂ I hu =>
    rw [Ideal.isUnit_iff.mp hu,← Ideal.one_eq_top,map_one,map_one]
  | h₃ I P hn hp ih =>
    have ht : absNorm P ≠ 1 := fun h => hp.not_isUnit
      (Ideal.isUnit_iff.mpr (Ideal.absNorm_eq_one_iff.mp h))
    obtain ⟨p,ht,hd⟩ := Nat.exists_prime_and_dvd ht
    obtain ⟨v,hv⟩ := hc p ht
    rw [map_mul,map_mul,ih,agree_prime O hi hl hF ha hp ht hd hv]
end Ray
include O in
theorem theta_injective [NeZero N] (hi : Function.Injective e) (hl : 0 < l)
    (hF : F ≠ 0) (ht : F ≠ 1) (hp : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Function.Injective fun x : Labels F e l => weightSum (buildRay hi hl x).value :=
  fun _ _ h => build_injective hi hl hF ht (Ray.equal_value O hi hl hF h
    (fun _ hq => ⟨_,O.splitting hp hs ho hq⟩))
end GLPrime.Registry
end
end
-- Ray.Support
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable {M : ℕ}
namespace OrderData
lemma mod_coprime (h : N ∣ M) : IsCoprime I (O.modIdeal M) ↔ (absNorm I).Coprime M := by
  constructor
  · intro hc
    by_contra h'
    obtain ⟨p,hp,hi,hm⟩ := Nat.Prime.not_coprime_iff_dvd.mp h'
    obtain ⟨P,ht,hh,hp'⟩ := above hp hi
    have hd : P ∣ O.modIdeal M ^ 2 := by
      rw [O.mod_square h]
      exact dvd_mul_of_dvd_left (hh.trans (rat_dvd K hm)) _
    exact ht.not_isUnit (hc.isUnit_of_dvd' hp' (ht.dvd_of_dvd_pow hd))
  intro hc
  exact ((coprime_rat K hc).of_isCoprime_of_dvd_left (within_rat rfl)).of_isCoprime_of_dvd_right
    (O.mod_divides h)
lemma mod_unit (h : N ∣ M) (n : ℕ) :
    IsUnit ((n:𝓞 K ⧸ O.modIdeal M)) ↔ n.Coprime M := by
  rw [← map_natCast (Ideal.Quotient.mk (O.modIdeal M)),← coprime_element,
    O.mod_coprime h,← rational,O.norm_rat,Nat.coprime_pow_left_iff (by decide : 0 < 2)]
def reduce (h : N ∣ M) : ZMod M →+* (𝓞 K ⧸ O.modIdeal M) :=
  ZMod.castHom (ringChar.dvd (R:=𝓞 K ⧸ O.modIdeal M) (x:=M) (by
    rw [← map_natCast (Ideal.Quotient.mk (O.modIdeal M)),Ideal.Quotient.eq_zero_iff_mem,
      ← Ideal.dvd_span_singleton]
    exact O.mod_divides h)) _
lemma reduce_unit [NeZero M] (h : N ∣ M) (x : ZMod M) :
    IsUnit (O.reduce h x) ↔ IsUnit x := by
  obtain ⟨n,rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast,O.mod_unit h,ZMod.isUnit_iff_coprime]
end OrderData
namespace Ray
variable (r : Ray (O.modIdeal M) e l)
lemma active (h : N ∣ M) (I : Ideal (𝓞 K)) :
    r.value I ≠ 0 ↔ I ≠ 0 ∧ (absNorm I).Coprime M := by
  rw [r.support,O.mod_coprime h]
lemma vanish (h : N ∣ M) (hn : ¬n.Coprime M) : weightSum r.value n = 0 := by
  apply sum_eq_zero
  intro I hi
  by_contra hn'
  exact hn ((fiber_mem.mp hi) ▸ ((active O r h I).mp hn').2)
def central [NeZero M] (h : N ∣ M) : DirichletCharacter ℂ M where
  toFun x := r.localPart (O.reduce h x)
  map_one' := by simp
  map_mul' := by intros; simp
  map_nonunit' := fun x hx => MulChar.map_nonunit _ (mt (O.reduce_unit h x).mp hx)
lemma central_apply [NeZero M] (h : N ∣ M) (n : ℕ) :
    central O r h n = r.localPart (n:𝓞 K ⧸ O.modIdeal M) := by
  change r.localPart (O.reduce h (↑n:ZMod M)) = _
  rw [map_natCast]
lemma rational_value [NeZero M] (h : N ∣ M) (n : ℕ) :
    r.value (rational K n) = central O r h n * (n:ℂ)^l := by
  rw [rational,r.principal,map_natCast e,map_natCast (Ideal.Quotient.mk _),central_apply]
end Ray
end GLPrime.Registry
end
end
-- Ray.Derived
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
namespace OrderData
omit [NeZero N] in
lemma bar_mem (x : 𝓞 K) (hx : x ∈ O.modIdeal M) : O.bar x ∈ O.modIdeal M := by
  rw [O.mod_principal,Ideal.mem_span_singleton] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  exact ⟨-O.bar y,by rw [scalar,map_mul,map_mul,O.bar_delta,map_natCast];ring⟩
def inducedBar (M : ℕ) : (𝓞 K ⧸ O.modIdeal M) →+* (𝓞 K ⧸ O.modIdeal M) :=
  Ideal.Quotient.lift (O.modIdeal M)
    ((Ideal.Quotient.mk _).comp O.bar.toRingHom)
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (O.bar_mem _ hx))
omit [NeZero N] in
lemma bar_apply (x : 𝓞 K) : O.inducedBar M (Ideal.Quotient.mk _ x) =
    Ideal.Quotient.mk (O.modIdeal M) (O.bar x) := rfl
end OrderData
namespace Ray
variable (r : Ray (O.modIdeal M) e l)
def raisedLocal (hm : 0 < m) : MulChar (𝓞 K ⧸ O.modIdeal M) ℂ where
  toFun x := r.localPart x ^ (2*m) / r.localPart (x*O.inducedBar M x) ^ m
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul,mul_pow,map_mul (O.inducedBar M),mul_mul_mul_comm x y,map_mul r.localPart,mul_pow,
      div_mul_div_comm]
  map_nonunit' x hx := by
    rw [MulChar.map_nonunit _ hx,zero_pow (by positivity : 2*m ≠ 0),zero_div]
def raisedValue (m : ℕ) : Ideal (𝓞 K) →* ℂ where
  toFun I := r.value I ^ (2*m) / r.localPart (absNorm I:𝓞 K ⧸ O.modIdeal M) ^ m
  map_one' := by rw [map_one,map_one,Nat.cast_one,map_one,one_pow,one_pow,div_one]
  map_mul' x y := by
    rw [map_mul,mul_pow,map_mul,Nat.cast_mul,map_mul r.localPart,mul_pow,div_mul_div_comm]
omit [NeZero N] in
lemma raised_support (h : N ∣ M) (hm : 0 < m) (I : Ideal (𝓞 K)) :
    raisedValue O r m I ≠ 0 ↔ I ≠ 0 ∧ IsCoprime I (O.modIdeal M) := by
  rw [← r.support I]
  change r.value I ^ (2*m) / r.localPart (absNorm I:𝓞 K ⧸ O.modIdeal M) ^ m ≠ 0 ↔ _
  constructor
  · exact fun hx h => hx (by rw [h,zero_pow (by positivity : 2*m ≠ 0),zero_div])
  intro hi
  have hu := (O.mod_unit h _).mpr ((active O r h I).mp hi).2
  exact div_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ (hu.map r.localPart).ne_zero)
def derived (h : N ∣ M) (hm : 0 < m) : Ray (O.modIdeal M) e (2*m*l) where
  localPart := raisedLocal O r hm
  value := raisedValue O r m
  support := raised_support O r h hm
  principal x := by
    change r.value _ ^ (2*m) / r.localPart _ ^ m =
      r.localPart _ ^ (2*m) / r.localPart (_*O.inducedBar _ _) ^ m * _
    rw [r.principal,mul_pow,O.bar_apply,← map_mul (Ideal.Quotient.mk _),O.norm_product e,
      map_natCast (Ideal.Quotient.mk _),← pow_mul,mul_comm l,div_mul_eq_mul_div]
lemma derived_apply (h : N ∣ M) (hm : 0 < m) (I : Ideal (𝓞 K)) :
    (derived O r h hm).value I =
      r.value I ^ (2*m) / r.localPart (absNorm I:𝓞 K ⧸ O.modIdeal M) ^ m := rfl
end Ray
end GLPrime.Registry
end
end
-- Ray.Cosine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open GLPrime.Line
lemma cosine_step (t : ℝ) (j : ℕ) :
    (2 * Real.cos t:ℝ) * (2 * Real.cos (((j:ℝ)+1)*t)) =
      2 * Real.cos (((j:ℝ)+2)*t) + 2 * Real.cos (j*t) := by
  have h₁ := Real.cos_add (((j:ℝ)+1)*t) t
  have h₂ := Real.cos_sub (((j:ℝ)+1)*t) t
  rw [show ((j:ℝ)+1)*t+t = ((j:ℝ)+2)*t by ring] at h₁
  rw [show ((j:ℝ)+1)*t-t = j*t by ring] at h₂
  linear_combination -2*h₁ - 2*h₂
lemma cosine_powers {t : ℝ} (hx : z*w=1) (hs : z+w=↑(2 * Real.cos t)) (m : ℕ) :
    z^m+w^m = ↑(2 * Real.cos (m*t)) := by
  induction m using Nat.twoStepInduction with
  | zero => simp;ring
  | one => simpa using hs
  | more j hj hj' =>
    have h : z^(j+2) + w^(j+2) = (z+w)*(z^(j+1)+w^(j+1)) - (z^j+w^j) := by
      simp only [pow_succ]
      linear_combination -(z^j+w^j)*hx
    rw [h,hs,hj,hj',← Complex.ofReal_mul,← Complex.ofReal_sub]
    push_cast
    simpa only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_one,
      Complex.ofReal_ofNat,Complex.ofReal_cos] using
      congrArg Complex.ofReal (eq_sub_of_add_eq (cosine_step t j).symm).symm
lemma norm_times_conj (h : ‖z‖ ^ 2 = a) : z * conj z = a := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
lemma cosine_sum (ha : 0 < a) (hx : ‖x‖ ^ 2 = a^2) (hy : ‖y‖ ^ 2 = a^2) :
    x/y+y/x = ↑(2 * Real.cos (CM.angle (‖x+y‖/a))) := by
  have hx' : ‖x‖ = a := by nlinarith [norm_nonneg x]
  have hy' : ‖y‖ = a := by nlinarith [norm_nonneg y]
  have hz : x ≠ 0 := norm_pos_iff.mp (hx'.symm ▸ ha)
  have hw : y ≠ 0 := norm_pos_iff.mp (hy'.symm ▸ ha)
  have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hu : ‖x+y‖/a/2 ≤ 1 := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2),div_le_iff₀ ha]
    linarith [norm_add_le x y]
  have hl : -1 ≤ ‖x+y‖/a/2 := le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
  rw [CM.angle,Real.cos_two_mul,Real.cos_arccos hl hu]
  have hb : x*conj x = (a:ℂ)^2 := by exact_mod_cast norm_times_conj hx
  have hc : y*conj y = (a:ℂ)^2 := by exact_mod_cast norm_times_conj hy
  have hd := norm_times_conj (z:=x+y) rfl
  rw [map_add,Complex.ofReal_pow] at hd
  push_cast
  have hb' : conj x = (a:ℂ)^2/x := (eq_div_iff hz).mpr ((mul_comm _ _).trans hb)
  have hc' : conj y = (a:ℂ)^2/y := (eq_div_iff hw).mpr ((mul_comm _ _).trans hc)
  rw [hb',hc'] at hd
  field_simp at hd ⊢
  linear_combination hd
theorem cosine_ratio (ha : 0 < a) (hx : ‖x‖ ^ 2 = a^2) (hy : ‖y‖ ^ 2 = a^2) (m : ℕ) :
    (x/y)^m+(y/x)^m = ↑(2 * Real.cos (m*CM.angle (‖x+y‖/a))) := by
  have hz : x ≠ 0 := fun h => by rw [h,norm_zero] at hx;nlinarith
  have hw : y ≠ 0 := fun h => by rw [h,norm_zero] at hy;nlinarith
  exact cosine_powers (by field_simp) (cosine_sum ha hx hy) _
end GLPrime.Registry
end
end
-- Ray.Parameters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Line
open HolShift (absolute)
variable [NeZero M] (r : Ray (O.modIdeal M) e l)
lemma half_power (p l : ℕ) : ((p:ℝ)^((l:ℝ)/2))^2 = (p:ℝ)^l := by
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_ofNat,div_mul_cancel₀ _
    (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
lemma even_power (p m l : ℕ) :
    Complex.ofReal ((p:ℝ)^((((2*m*l+1:ℕ):ℝ)-1) / 2)) = ((p:ℂ)^l)^m := by
  push_cast
  rw [show ((2*(m:ℝ)*l+1)-1)/2 = l*m by ring,← Nat.cast_mul,Real.rpow_natCast,
    Complex.ofReal_pow,Complex.ofReal_natCast,pow_mul]
lemma ratio_algebra (hx : x ≠ 0) (hy : y ≠ 0) (h : x*y = z*w) (m : ℕ) :
    (x^(2*m)/z^m + y^(2*m)/z^m)/w^m = (x/y)^m+(y/x)^m := by
  rw [add_div,div_div,div_div,← mul_pow,← h,mul_pow,pow_mul,pow_mul y 2,div_pow,div_pow]
  field_simp
  ring
namespace Ray
lemma norm_at_prime (h : N ∣ M) (hp : p.Prime) (hc : p.Coprime M) (hn : absNorm P = p) :
    ‖r.value P‖^2 = ((p:ℝ)^((l:ℝ)/2))^2 := by
  have hi : r.value P ≠ 0 := (active O r h _).mpr ⟨(norm_prime hp hn).ne_zero,hn.symm ▸ hc⟩
  rw [norm_sq O r (O.mod_ne (NeZero.pos M) h) hi,hn,half_power]
omit [NeZero N] [NeZero M] in
include O in
lemma split_first (s : Ray F e l) (hp : p.Prime) (hn : absNorm P = p) (hm : absNorm Q = p)
    (hd : P ≠ Q) (he : rational K p = P*Q) :
    weightSum s.value p = s.value P + s.value Q := by
  simpa [hp.not_dvd_one] using split_euler O s.value hp hn hm hd he 1
lemma split_mode (h : N ∣ M) (hm : 0 < m) (hp : p.Prime) (hc : p.Coprime M)
    (hn : absNorm P = p) (hq : absNorm Q = p) (hd : P ≠ Q) (he : rational K p = P*Q) :
    normalized (2*m*l+1) (weightSum (derived O r h hm).value) p =
      ↑(2 * Real.cos (m*CM.angle (absolute (l+1) (weightSum r.value) p))) := by
  have hh := rational_value O r h p
  rw [he,map_mul,central_apply] at hh
  rw [normalized,split_first O _ hp hn hq hd he,derived_apply,derived_apply,
    hn,hq,even_power,ratio_algebra ((active O r h _).mpr ⟨(norm_prime hp hn).ne_zero,hn.symm ▸ hc⟩) ((active O r h _).mpr ⟨(norm_prime hp hq).ne_zero,hq.symm ▸ hc⟩) hh,absolute,normalized,split_first O _ hp hn hq hd he,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),Nat.cast_add,
    Nat.cast_one,add_sub_cancel_right]
  exact cosine_ratio (by exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hp.pos) _))
    (norm_at_prime O r h hp hc hn) (norm_at_prime O r h hp hc hq) _
omit [NeZero N] [NeZero M] in
include O in
lemma inert_first (s : Ray F e l) (hp : p.Prime) (hr : Prime (rational K p)) :
    weightSum s.value p = 0 := by
  simpa [hp.not_dvd_one] using inert_euler O s.value hp hr 1
theorem mode (h : N ∣ M) (hm : 0 < m) (hp : p.Prime) (hc : p.Coprime M)
    (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    normalized (2*m*l+1) (weightSum (derived O r h hm).value) p =
      if ψ p = 1 then ↑(2 * Real.cos (m*CM.angle (absolute (l+1) (weightSum r.value) p))) else 0 := by
  cases O.splitting hψ hs ho hp with
  | inert hv hr =>
    rw [normalized,inert_first O _ hp hr,hv]
    norm_num
  | ram hv P hn he =>
    exact ((IsUnit.map ψ ((ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right h))).ne_zero hv).elim
  | split hv P Q hn hq hd he =>
    rw [ite_eq_left hv]
    exact split_mode O r h hm hp hc hn hq hd he
end Ray
end GLPrime.Registry
end
end
-- Ray.Multiplication
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open GLPrime.Local
variable {M p : ℕ} {χ : DirichletCharacter ℂ M} {c : ℕ → ℂ} {l : ℕ}
structure EulerLaw (χ : DirichletCharacter ℂ M) (l : ℕ) (c : ℕ → ℂ) : Prop where
  one : c 1 = 1
  prime : ∀ p : ℕ, p.Prime → ∀ n : ℕ,
    c (p*n) = c p * c n - if p ∣ n then χ p * (p:ℂ)^l * c (n/p) else 0
namespace EulerLaw
variable (f : EulerLaw χ l c)
include f
lemma step (hp : p.Prime) (i n : ℕ) :
    c (p^(i+2)*n) = c p * c (p^(i+1)*n) - χ p * (p:ℂ)^l * c (p^i*n) := by
  have hd : p ∣ p^(i+1)*n := by rw [pow_succ',mul_assoc];exact dvd_mul_right _ _
  rw [pow_succ',mul_assoc,f.prime _ hp,ite_eq_left hd,pow_succ',mul_assoc,
    Nat.mul_div_cancel_left _ hp.pos]
lemma recurrence (hp : p.Prime) (i : ℕ) :
    c (p^(i+2)) = c p * c (p^(i+1)) - χ p * (p:ℂ)^l * c (p^i) := by
  simpa using f.step hp i 1
lemma factor (hp : p.Prime) (hn : p.Coprime n) (i : ℕ) : c (p^i*n) = c (p^i)*c n := by
  induction i using Nat.twoStepInduction with
  | zero => rw [pow_zero,one_mul,f.one,one_mul]
  | one => rw [pow_one,f.prime p hp,ite_eq_right (hp.coprime_iff_not_dvd.mp hn),sub_zero]
  | more i hi hj =>
    rw [f.step hp,f.recurrence hp,hi,hj]
    ring
lemma pair (hp : p.Prime) (i j : ℕ) :
    c (p^(i+1))*c (p^(j+1)) =
      c (p^(i+j+2)) + (χ p*(p:ℂ)^l)*c (p^i)*c (p^j) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero,pow_zero,f.one,pow_one,f.recurrence hp]
    ring
  | succ j ih =>
    rw [f.recurrence hp j,show i+(j+1)+2 = (i+1)+j+2 by omega]
    linear_combination ih (i+1) - c (p^(j+1))*f.recurrence hp i
lemma product (hp : p.Prime) (i j : ℕ) :
    c (p^i)*c (p^j) = ∑ s ∈ range (min i j+1),
      (χ p*(p:ℂ)^l)^s * c (p^(i+j-2*s)) := by
  induction j generalizing i with
  | zero => simp [f.one]
  | succ j ih =>
    cases i with
    | zero => simp [f.one]
    | succ i =>
      rw [show min (i+1) (j+1) = min i j + 1 by omega,sum_range_succ',
        f.pair hp,show i+1+(j+1)-2*0 = i+j+2 by omega,pow_zero,one_mul,add_comm]
      refine congrArg (· + c (p^(i+j+2))) ?_
      rw [mul_assoc,ih,mul_sum]
      exact sum_congr rfl fun s _ => by rw [show i+1+(j+1)-2*(s+1) = i+j-2*s by omega,
        pow_succ',mul_assoc (χ p*(p:ℂ)^l)]
theorem hecke (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    c m * c n = ∑ r ∈ (m.gcd n).divisors, χ r*(r:ℂ)^l*c (m*n/r^2) := by
  induction m using Nat.strong_induction_on generalizing n with
  | ind m ih =>
    by_cases hm' : m = 1
    · simp [hm',f.one]
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hm'
    obtain ⟨i,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    have hi : i ≠ 0 := fun he => hu (by simpa [he] using hd)
    have hh : u < p^i*u := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hm)
      (one_lt_pow₀ hp.one_lt hi)
    have hu := hp.coprime_iff_not_dvd.mpr hu
    have hv := hp.coprime_iff_not_dvd.mpr hv
    rw [f.factor hp hu,f.factor hp hv,mul_mul_mul_comm,f.product hp,
      ih u hh v (Nat.pos_of_mul_pos_left hm) (Nat.pos_of_mul_pos_left hn),
      split_sum hp hu hv,sum_mul]
    refine sum_congr rfl fun s hs => ?_
    rw [mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have he := (Nat.mem_divisors.mp hr).1
    have he' : r^2 ∣ u*v := by
      rw [sq]
      exact mul_dvd_mul (he.trans (Nat.gcd_dvd_left _ _)) (he.trans (Nat.gcd_dvd_right _ _))
    have hc := (hu.mul_right hv).of_dvd_right (Nat.div_dvd_of_dvd he')
    rw [quotient_split hp (Nat.lt_succ_iff.mp (mem_range.mp hs)) hr,f.factor hp hc]
    simp only [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,mul_pow]
    ring
end EulerLaw
end GLPrime.Registry
end
end
-- Ray.Law
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP GLPrime.Line
open HolShift (absolute)
variable [NeZero M] (r : Ray (O.modIdeal M) e l)
namespace Ray
def neb (ψ : DirichletCharacter ℂ N) (h : N ∣ M) : DirichletCharacter ℂ M :=
  ψ.changeLevel h * central O r h
lemma neb_nat (ψ : DirichletCharacter ℂ N) (h : N ∣ M) (n : ℕ) :
    neb O r ψ h n = ψ n * central O r h n := by
  rw [neb,MulChar.mul_apply]
  by_cases hn : n.Coprime M
  · congr 1
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ h hn.isCoprime
  rw [MulChar.map_nonunit (central O r h) (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
    mul_zero,mul_zero]
theorem eulerLaw (h : N ∣ M) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    EulerLaw (neb O r ψ h) l (weightSum r.value) where
  one := weight_one _
  prime p hp n := by
    rw [weight_recurrence O _ hp (O.splitting hψ hs ho hp),neb_nat,rational_value O r h]
    simp only [mul_assoc]
theorem full_hecke (h : N ∣ M) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    EulerLaw ((neb O r ψ h).changeLevel (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)))
      l (weightSum r.value) where
  one := weight_one _
  prime p hp n := by
    rw [(eulerLaw O r h hψ hs ho).prime p hp]
    congr 1
    have he : ((neb O r ψ h).changeLevel (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))) p =
        neb O r ψ h p := by
      let χ := neb O r ψ h
      have hd : M ∣ M^2 := dvd_pow_self _ (by decide)
      by_cases hc : p.Coprime M
      · simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hd
          (hc.pow_right 2).isCoprime
      rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp
          (show ¬ p.Coprime (M^2) by simp [Nat.coprime_pow_right_iff,hc])),
        MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
    rw [he]
theorem supported (h : N ∣ M) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd)
    (hp : p.Prime) (hc : p.Coprime M) (hv : ψ p ≠ 1) : weightSum r.value p = 0 := by
  cases O.splitting hψ hs ho hp with
  | inert _ hr => exact inert_first O r hp hr
  | ram ht _ _ _ =>
    exact ((IsUnit.map ψ ((ZMod.isUnit_iff_coprime _ _).mpr (hc.of_dvd_right h))).ne_zero ht).elim
  | split ht _ _ _ _ _ _ => exact (hv ht).elim
end Ray
end GLPrime.Registry
end
end
-- Theta.Estimates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open NumberField
open scoped NumberField Matrix nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {ψ : DirichletCharacter ℂ N}
variable (O : OrderData K N)
open Ideal (absNorm)
variable {I J P Q : Ideal (𝓞 K)}
open Ideal.Quotient (mk)
variable {e : 𝓞 K →+* ℂ} {l : ℕ} {F : Ideal (𝓞 K)}
variable [NeZero N] {M : ℕ}
open OGP DM GLPrime.Dihedral
variable {c d : ℕ → ℂ} {B : ℝ}
omit [NeZero N] in
lemma count_card (n : ℕ) : ‖idealCount K n‖ = (fiberOf K n).card := by
  simp [idealCount,weightSum,MonoidHom.one_apply]
include O in
lemma count_bounded (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hn : n ≠ 0) :
    ((fiberOf K n).card:ℝ) ≤ n := by
  rw [← count_card,ideal_count O hψ hs ho hn]
  refine le_trans ?_ (Nat.cast_le.mpr (Nat.card_divisors_le_self n))
  open ArithmeticFunction DirichletCharacter in
    rw [zetaMul,coe_zeta_mul_apply]
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun r _ => ?_)
    (by simp))
  simp only [toArithmeticFunction,ArithmeticFunction.coe_mk]
  split
  · simp
  exact ψ.norm_le_one _
include O in
lemma count_pp (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) (hp : p.Prime) (j : ℕ) :
    ((fiberOf K (p^j)).card:ℝ) ≤ j+1 := by
  rw [← count_card,ideal_count O hψ hs ho (pow_ne_zero _ hp.ne_zero),zeta_power hp]
  refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum (g:=fun _ => (1:ℝ)) fun i _ => ?_)
    (by simp))
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (ψ.norm_le_one _)
def PlaneBound (K : Type) [Field K] [NumberField K] (l : ℕ) (c : ℕ → ℂ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖c n‖ ≤ B * (fiberOf K n).card * (n:ℝ) ^ ((l:ℝ)/2)
namespace PlaneBound
lemma zero (hh : PlaneBound K l c) (hl : 0 < l) : c 0 = 0 := by
  obtain ⟨B,hB,h⟩ := hh
  have ht := h 0
  rw [Nat.cast_zero,Real.zero_rpow (by positivity : (l:ℝ)/2 ≠ 0),mul_zero] at ht
  exact norm_le_zero_iff.mp ht
include O in
lemma planar (hh : PlaneBound K l c) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Planar (l+1) c := by
  obtain ⟨B,hB,h⟩ := hh
  intro p hp
  refine ⟨B,hB,fun j => ?_⟩
  have hn : (0:ℝ) < ↑(p^j) := by exact_mod_cast pow_pos hp.pos _
  rw [normalized,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right,div_le_iff₀ (by positivity)]
  exact (h _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (count_pp O hψ hs ho hp j) hB.le) (by positivity))
include O in
lemma polynomial (hh : PlaneBound K l c) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ B * (n:ℝ) ^ (l+1) := by
  obtain ⟨B,hB,h⟩ := hh
  refine ⟨B,hB,fun n hn => ?_⟩
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [pow_succ',← mul_assoc]
  refine (h _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (count_bounded O hψ hs ho (by omega)) hB.le) ?_ (by positivity) (by positivity))
  rw [← Real.rpow_natCast (n:ℝ) l]
  exact Real.rpow_le_rpow_of_exponent_le ht (by linarith [Nat.cast_nonneg (α:=ℝ) l])
include O in
lemma fourier (hh : PlaneBound K l c) (hψ : ψ.IsPrimitive) (hs : ψ^2 = 1) (ho : ψ.Odd) :
    Fourier c := by
  obtain ⟨B,hB,h⟩ := hh.polynomial O hψ hs ho
  intro z hz
  have ht : ‖Real.exp (-2 * π * z.im)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_lt_one_iff]
    have := Real.pi_pos
    nlinarith [mul_pos this hz]
  refine Summable.of_norm_bounded_eventually
    ((summable_pow_mul_geometric_of_norm_lt_one (l+1) ht).mul_left B) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 1] with n hn
  change ‖term c z n‖ ≤ B * ((n:ℝ) ^ (l+1) * _)
  rw [← mul_assoc,term,norm_mul,Complex.norm_exp,← Real.exp_nat_mul]
  have he : (2 * (π:ℂ) * Complex.I * n * z).re = n * (-2 * π * z.im) := by
    simp [Complex.mul_re,Complex.mul_im];ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (h _ hn) (Real.exp_pos _).le
end PlaneBound
end GLPrime.Registry
end
end
-- Poisson.Decay
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry.Heat
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {ι κ : Type*} {u v t : ℂ} {s D c : ℝ} {l : ℕ}
open Complex (I)
def Decay (f : ι → ℂ) :=
  ∀ a : ℝ, 0 < a → Summable fun i => Real.exp (-a * ‖f i‖^2)
lemma decay_int (a : ℝ) (ha : 0 < a) :
    Summable fun n : ℤ => Real.exp (-a * (n:ℝ)^2) := by
  have h : Summable fun n : ℕ => Real.exp (-a * (n:ℝ)^2) := by
    have hs := summable_geometric_of_lt_one (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hs
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    have hn : (n:ℝ) ≤ n^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    rw [mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonpos_left hn (neg_nonpos.mpr ha.le)
  rw [summable_int_iff_summable_nat_and_neg]
  simpa using And.intro h h
lemma decay_int_cast : Decay (fun n : ℤ => (n:ℂ)) := by
  intro a ha
  simpa using decay_int a ha
variable {f : ι → ℂ} {g : κ → ℂ}
lemma Decay.scale (h : Decay f) (hu : u ≠ 0) : Decay (fun i => u * f i) := by
  intro a ha
  refine (h (a * ‖u‖^2) (by positivity)).congr (fun i => ?_)
  rw [norm_mul,mul_pow]
  ring_nf
lemma Decay.shift (h : Decay f) (u : ℂ) : Decay (fun i => u + f i) := by
  intro a ha
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_)
    ((h (a/2) (by positivity)).mul_left (Real.exp (a * ‖u‖^2)))
  rw [← Real.exp_add,Real.exp_le_exp]
  have h₁ : ‖f i‖ ≤ ‖u+f i‖ + ‖u‖ := by simpa using norm_sub_le (u+f i) u
  have h₂ : ‖f i‖^2 ≤ 2*(‖u+f i‖^2 + ‖u‖^2) := by
    nlinarith [sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h₁,sq_nonneg (‖u+f i‖-‖u‖)]
  nlinarith [mul_le_mul_of_nonneg_left h₂ ha.le]
def point (b D : ℝ) (i : ℤ × ℤ) : ℂ := i.1 + (b + I * D) * i.2
lemma point_sq (b D : ℝ) (i : ℤ × ℤ) :
    ‖point b D i‖^2 = ((i.1:ℝ)+b*i.2)^2 + (D*i.2)^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp [point,Complex.mul_re,Complex.mul_im];ring
lemma point_lower (hD : 0 < D) (m n b : ℝ) :
    m^2+n^2 ≤ (2+(2*b^2+1)/D^2)*((m+b*n)^2+(D*n)^2) := by
  have h₁ : m^2+n^2 ≤ 2*(m+b*n)^2+(2*b^2+1)*n^2 := by nlinarith [sq_nonneg (m+2*b*n)]
  refine h₁.trans ?_
  have ht : (2*b^2+1)*n^2 = (2*b^2+1)/D^2*(D*n)^2 := by field_simp
  rw [ht]
  have h₂ : 0 ≤ (2*b^2+1)/D^2 := by positivity
  nlinarith [mul_nonneg h₂ (sq_nonneg (m+b*n)),sq_nonneg (D*n)]
lemma decay_point (b : ℝ) (hD : 0 < D) : Decay (point b D) := by
  intro a ha
  let C := 2+(2*b^2+1)/D^2
  have hc : 0 < C := by unfold C;positivity
  have hh := decay_int (a/C) (by positivity)
  have ht := hh.mul_of_nonneg hh (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun i => (Real.exp_pos _).le) (fun i => ?_) ht
  rw [← Real.exp_add,Real.exp_le_exp,point_sq]
  have h := point_lower hD (i.1:ℝ) (i.2:ℝ) b
  change _ ≤ C * _ at h
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ a/C by positivity)
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at he
  linarith
end GLPrime.Registry.Heat
end
end
