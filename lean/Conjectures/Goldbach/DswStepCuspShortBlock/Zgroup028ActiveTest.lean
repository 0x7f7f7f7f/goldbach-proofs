import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup027GaussProduct
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup007Bruhat
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup022NormCircle

section zActiveTest

/-! Reduction to scalar endpoints in the presence of an active constraint. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h D : K} {f : Arr K → ℂ}
  {ψ : K → ℂ} {m : ℕ} {L : Dual K} {E : Frame K m}

def axis (a : K) : Arr K := ⟨a,0,0,0⟩

omit [Fintype K] in
lemma assemble_axis (a : K) : assemble (axis a) = Arr.scalar a := by
  simp [assemble,axis,Arr.scalar]

lemma active_matrix (ha : ¬Inactive L E) (he : Orth L E) (ho : Odd (Fintype.card K))
    (hψ : Good ψ) (f : Arr K → ℂ) :
    matrixTest ψ L m f = ∑ a, f (Arr.scalar a) *
      (if FreeAt L E a 1 then ((Fintype.card K:ℂ)^(m+(nulls L E).card))^2 *
        ψ (phase L E (a^2) a 1) else 0) := by
  rw [matrixTest,← sum_subset (subset_univ (univ.image (@axis K _)))]
  · rw [sum_image (show Function.Injective (@axis K _) from
      fun _ _ h => congrArg Arr.a h).injOn]
    refine sum_congr rfl fun a _ => ?_
    rw [he.four_eq ho hψ,assemble_axis]
    simp [passes_iff ha,axis,Arr.scalar,Arr.det,sq]
  intro M _ hn
  have hz : ¬passes L E M := by
    intro hp
    obtain ⟨_,hb,hc,hd⟩ := (passes_iff ha M).mp hp
    apply hn
    exact mem_image.mpr ⟨M.a,mem_univ _,by (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [axis,hb,hc,hd]⟩
  rw [he.four_eq ho hψ,ite_eq_right hz,mul_zero]

lemma active_binary (ha : ¬Inactive L E) (he : Orth L E) (ho : Odd (Fintype.card K))
    (hψ : Good ψ) (hd : D ≠ 0) (h : K) (f : Arr K → ℂ) :
    binaryTest ψ L m D h f = ∑ a, fibre D h f a 0 *
      (if FreeAt L E a 1 then signed D ^ (m+(nulls L E).card) *
        ψ (phase L E (a^2) a 1) else 0) := by
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [he.evaluate ho hψ hd]
    simp [allowed,allowed_zero,binorm]
  intro b _ hb
  have hz : ¬allowed L E a b 1 := fun hv => hb (hv.1.side ha hv.2)
  rw [he.evaluate ho hψ hd,ite_eq_right hz,mul_zero]

lemma active_identity (ha : ¬Inactive L E) (he : Orth L E) (ho : Odd (Fintype.card K))
    (hψ : Good ψ) (hn : qSign K D = -1) (hh : h ≠ 0) (hf : Supported h f) :
    matrixTest ψ L m f = (Fintype.card K:ℂ)^(m+1) * binaryTest ψ L m 1 h f +
      signed D ^ (m+1) * binaryTest ψ L m D h f := by
  rw [active_matrix ha he ho hψ,active_binary ha he ho hψ one_ne_zero,
    active_binary ha he ho hψ (nonsquare_ne hn),mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hu : FreeAt L E a 1
  · by_cases hv : a=0
    · subst a
      simp [-DSWBlock.Cover.scalar_zero,fibre,binorm,hf.unit 0 (by simpa using Ne.symm hh),Ne.symm hh]
    simp only [hu,ite_true,hu.rank hv he ha,signed_one]
    rw [← fibre_scalar hn hf a]
    have hs : (signed D ^ (m+1))^2 = ((Fintype.card K:ℂ)^(m+1))^2 := by
      rw [← pow_mul,mul_comm,pow_mul,signed_sq (nonsquare_ne hn),← pow_mul,mul_comm,pow_mul]
    linear_combination -(fibre D h f a 0 * ψ (phase L E (a^2) a 1)) * hs
  simp [hu]

end DSWBlock.Transfer

end

end zActiveTest

section zTransferTest

/-! Transfer from matrix sums to binary sums against every additive
character of the determinant. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {h D : K} {f : Arr K → ℂ}
  {ψ : K → ℂ} {m : ℕ} {L : Dual K} {E : Frame K m}

lemma matched_powers (hd : D ≠ 0) (m : ℕ) :
    signed D ^ (m+1) * signed D ^ m = ((Fintype.card K:ℂ)^m)^2 * signed D := by
  rw [pow_succ,mul_right_comm,← sq,← pow_mul,mul_comm m,pow_mul,signed_sq hd,
    ← pow_mul,mul_comm 2,pow_mul]

lemma inactive_identity (hi : Inactive L E) (he : Orth L E) (ho : Odd (Fintype.card K))
    (hψ : Good ψ) (hn : qSign K D = -1) (hf : Balanced h f) :
    matrixTest ψ L m f = (Fintype.card K:ℂ)^(m+1) * binaryTest ψ L m 1 h f +
      signed D ^ (m+1) * binaryTest ψ L m D h f := by
  have hd := nonsquare_ne hn
  rw [hi.matrix he ho hψ hf.1,hi.binary he ho hψ one_ne_zero,hi.binary he ho hψ hd]
  by_cases h₀ : (nulls L E).Nonempty
  · have hc := coupling_zero he hi h₀
    rw [test_zero hc _ _ ((trace_total f).trans hf.2.1),
      test_zero hc _ _ (Balanced.fibre_total ho one_ne_zero hf),
      test_zero hc _ _ (Balanced.fibre_total ho hd hf)]
    ring
  rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,Nat.add_zero,test_pair ho hn hf.1,
    signed_one,← mul_assoc (signed D ^ _),matched_powers hd,pow_succ]
  ring

theorem character_transfer (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hn : qSign K D = -1) (hh : h ≠ 0) (hf : Balanced h f) (L : Dual K) (m : ℕ) :
    matrixTest ψ L m f = (Fintype.card K:ℂ)^(m+1) * binaryTest ψ L m 1 h f +
      signed D ^ (m+1) * binaryTest ψ L m D h f := by
  obtain ⟨E,he⟩ := has_frame ho L m
  by_cases hi : Inactive L E
  · exact inactive_identity hi he ho hψ hn hf
  exact active_identity hi he ho hψ hn hh hf.1

end DSWBlock.Transfer

end

end zTransferTest

section zSeparate

/-! Additive characters detect individual polynomial values in any
finite weighted distribution. No degree bound is needed. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {ψ : K → ℂ} {H P : K[X]}

lemma separate (hψ : Good ψ) (h : H ≠ P) : ∃ L : Dual K, ψ (L H) ≠ ψ (L P) := by
  obtain ⟨a,ha⟩ := hψ.nontrivial
  obtain ⟨n,hn⟩ : ∃ n, H.coeff n ≠ P.coeff n := by
    by_contra! he
    exact h (by ext n; exact he n)
  let L := (a / (H.coeff n - P.coeff n)) • lcoeff K n
  have ht : L H = a + L P := by
    have hh : L (H-P)=a := by
      simp only [L,LinearMap.smul_apply,lcoeff_apply,coeff_sub,smul_eq_mul]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    rw [map_sub] at hh
    exact sub_eq_iff_eq_add.mp hh
  have hv : ψ (L P) ≠ 0 := norm_ne_zero_iff.mp (by rw [hψ.norm]; exact one_ne_zero)
  exact ⟨L,by rw [ht,hψ.add]; exact fun he => ha (mul_right_cancel₀ hv (he.trans (one_mul _).symm))⟩

lemma extract {ι : Type} (hψ : Good ψ) (s : Finset ι) (p : ι → K[X]) (w : ι → ℂ)
    (h : ∀ L : Dual K, ∑ i ∈ s, w i * ψ (L (p i)) = 0) (H : K[X]) :
    ∑ i ∈ s, (if p i=H then w i else 0) = 0 := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    by_cases hs : ∀ i ∈ s, p i=H
    · have hh := h 0
      exact
        (show (∑ i ∈ s, if p i=H then w i else 0) =
          ∑ i ∈ s, w i * ψ ((0:Dual K) (p i)) from
            sum_congr rfl fun i hi => by simp [hs i hi,char_zero hψ]).trans hh
    push Not at hs
    obtain ⟨j,hj,hj'⟩ := hs
    obtain ⟨M,hM⟩ := separate hψ hj'.symm
    let v (i : ι) := w i * (ψ (M (p i)) - ψ (M (p j)))
    have hv (L : Dual K) : ∑ i ∈ s.erase j, v i * ψ (L (p i)) = 0 := by
      have ht : ∑ i ∈ s, v i * ψ (L (p i)) = 0 := by
        calc
          _ = ∑ i ∈ s, (w i * ψ ((L+M) (p i)) - w i * ψ (L (p i)) * ψ (M (p j))) := by
            refine sum_congr rfl fun i _ => ?_
            rw [LinearMap.add_apply,hψ.add]
            dsimp [v]
            ring
          _ = _ := by rw [sum_sub_distrib,← sum_mul,h,h,zero_mul,sub_zero]
      rw [← sum_erase_add _ _ hj] at ht
      simpa only [v,sub_self,mul_zero,zero_mul,add_zero] using ht
    have hu := ih _ (erase_ssubset hj) v hv
    rw [← sum_erase_add _ _ hj,ite_eq_right hj',add_zero]
    apply mul_right_cancel₀ (sub_ne_zero.mpr hM)
    rw [sum_mul,zero_mul]
    refine Eq.trans ?_ hu
    exact sum_congr rfl fun i _ => by by_cases he : p i=H <;> simp [he,v]

end DSWBlock.Transfer

end

end zSeparate

section zExtractThree

/-! Applying extraction to an equality of three weighted distributions. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {ψ : K → ℂ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

def measure (p : ι → K[X]) (w : ι → ℂ) (F : K[X] → ℂ) := ∑ i, w i * F (p i)
def delta (H : K[X]) (P : K[X]) := if P=H then (1:ℂ) else 0

lemma triple (p : ι → K[X]) (r s : κ → K[X]) (w : ι → ℂ) (u v : κ → ℂ)
    (A B : ℂ) (F : K[X] → ℂ) :
    measure (Sum.elim p (Sum.elim r s)) (Sum.elim w (Sum.elim
      (fun i => -A * u i) (fun i => -B * v i))) F =
      measure p w F - (A * measure r u F + B * measure s v F) := by
  simp only [measure,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_assoc,← mul_sum]
  ring

lemma extract_three (hψ : Good ψ) (p : ι → K[X]) (r s : κ → K[X]) (w : ι → ℂ)
    (u v : κ → ℂ) (A B : ℂ) (H : K[X])
    (he : ∀ L : Dual K, measure p w (ψ ∘ L) =
      A * measure r u (ψ ∘ L) + B * measure s v (ψ ∘ L)) :
    measure p w (delta H) = A * measure r u (delta H) + B * measure s v (delta H) := by
  apply sub_eq_zero.mp
  rw [← triple]
  let pt := Sum.elim p (Sum.elim r s)
  let wt := Sum.elim w (Sum.elim (fun i => -A * u i) (fun i => -B * v i))
  have hu (L : Dual K) : measure pt wt (ψ ∘ L) = 0 := by
    rw [show measure pt wt _ = _ from triple p r s w u v A B (ψ ∘ L),he L,sub_self]
  simpa only [measure,delta,mul_ite,mul_one,mul_zero] using extract hψ univ pt wt hu H

end DSWBlock.Transfer

end

end zExtractThree

section zNormParameters

/-! Polynomial variables for the split and nonsplit quadratic extensions,
and for the matrix ring. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] {ψ : K → ℂ} {m : ℕ}

abbrev PairData (K : Type) [Field K] (m : ℕ) := (K × K) × U K m × U K m
abbrev FourData (K : Type) [Field K] (m : ℕ) := Arr K × Arr (U K m)

def pairValue (D : K) (z : PairData K m) :=
  binorm (C D) (component z.1.1 1 z.2.1) (component z.1.2 0 z.2.2)

def entries (M : Arr K) (Z : Arr (U K m)) : Arr K[X] :=
  ⟨component M.a 1 Z.a,component M.b 0 Z.b,component M.c 0 Z.c,component M.d 0 Z.d⟩

def fourValue (z : FourData K m) := (assemble (entries z.1 z.2)).det
def fourWeight (f : Arr K → ℂ) (z : FourData K m) := f (assemble z.1)

def pairArr (T : Type) : Arr T ≃ (T × T) × T × T where
  toFun M := ((M.a,M.b),M.c,M.d)
  invFun x := ⟨x.1.1,x.1.2,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype K]

def pairWeight (D h : K) (f : Arr K → ℂ) (z : PairData K m) :=
  fibre D h f z.1.1 z.1.2

lemma binary_measure (hψ : Good ψ) (L : Dual K) (D h : K) (f : Arr K → ℂ) (m : ℕ) :
    measure (pairValue (m := m) D) (pairWeight D h f) (ψ ∘ L) =
      binaryTest ψ L m D h f := by
  simp only [measure,Fintype.sum_prod_type,pairWeight,pairValue,Function.comp_apply,
    binaryTest,binary,unary]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sum_mul,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← hψ.add,binorm,map_sub,lcmul,sub_eq_add_neg,one_mul,neg_mul]

lemma four_expand (hψ : Good ψ) (L : Dual K) (M : Arr K) (m : ℕ) :
    ∑ Z : Arr (U K m), ψ (L (fourValue (M,Z))) = four ψ L m M := by
  let lam (u a b : K) (p : U K m × U K m) :=
    ψ (L ((component a u p.1)^2)) * ψ (-L ((component b 0 p.2)^2))
  have h (a b u : K) :
      binary ψ L m 1 a b u = ∑ p : U K m × U K m, lam u a b p := by
    simp only [binary,unary,lam,one_mul,neg_one_mul,Fintype.sum_prod_type,sum_mul,mul_sum]
    exact sum_comm
  simp only [four,h]
  rw [show (∑ p, lam 1 M.a M.b p) * (∑ p, lam 0 M.c M.d p) =
    ∑ z : (U K m × U K m) × U K m × U K m, lam 1 M.a M.b z.1 * lam 0 M.c M.d z.2 by
      conv_rhs => rw [Fintype.sum_prod_type]
      rw [sum_mul]; simp_rw [mul_sum]]
  refine Fintype.sum_equiv (pairArr _) _ _ fun Z => ?_
  simp only [pairArr,Equiv.coe_fn_mk,fourValue,assemble_det,entries,binorm,one_mul,
    map_add,map_neg,sub_eq_add_neg,lam,hψ.add]

lemma four_measure (hψ : Good ψ) (L : Dual K) (f : Arr K → ℂ) (m : ℕ) :
    measure (fourValue (m := m)) (fourWeight f) (ψ ∘ L) = matrixTest ψ L m f := by
  rw [measure,Fintype.sum_prod_type,matrixTest]
  refine sum_congr rfl fun M _ => ?_
  simp only [fourWeight,Function.comp_apply,← mul_sum,four_expand hψ]

end DSWBlock.Transfer

end

end zNormParameters

section zNormIdentity

/-! The exact matrix-to-norm identity for a prescribed determinant. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ} {h D : K} {f : Arr K → ℂ}

def solutions (m : ℕ) (H : K[X]) (D : K) :=
  univ.filter (fun z : PairData K m => pairValue D z=H)

def matrices (m : ℕ) (H : K[X]) :=
  univ.filter (fun z : FourData K m => fourValue z=H)

theorem norm_identity (ho : Odd (Fintype.card K)) (hψ : Good ψ)
    (hn : qSign K D = -1) (hh : h ≠ 0) (hf : Balanced h f) (H : K[X]) (m : ℕ) :
    (∑ z ∈ matrices m H, f (assemble z.1)) =
      (Fintype.card K:ℂ)^(m+1) * (∑ z ∈ solutions m H 1, fibre 1 h f z.1.1 z.1.2) +
      signed D ^ (m+1) * (∑ z ∈ solutions m H D, fibre D h f z.1.1 z.1.2) := by
  have ht := extract_three hψ (fourValue (m := m)) (pairValue (m := m) 1)
    (pairValue D) (fourWeight f) (pairWeight 1 h f) (pairWeight D h f)
    ((Fintype.card K:ℂ)^(m+1)) (signed D ^ (m+1)) H
    (fun L => by
      rw [four_measure hψ,binary_measure hψ,binary_measure hψ]
      exact character_transfer ho hψ hn hh hf L m)
  simpa only [measure,delta,mul_ite,mul_one,mul_zero,solutions,matrices,
    sum_filter,fourWeight,pairWeight] using ht

end DSWBlock.Transfer

end

end zNormIdentity

section zComponent

/-! The independent coordinates at zero, at infinity, and on the
intervening coefficients of a polynomial of positive length. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Transfer
variable {K : Type} [Field K] {m : ℕ} {a b x : K} {p q : U K m}

lemma inside_zero (p : U K m) (i : ℕ) (hi : m ≤ i) : p.val.coeff i=0 :=
  (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp p.property) i hi

@[simp] lemma low (a b : K) (p : U K m) : (component a b p).coeff 0=a := by
  simp [component,ends]

lemma next (a b : K) (p : U K m) (i : ℕ) :
    (component a b p).coeff (i+1) = (if i=m then b else 0) + p.val.coeff i := by
  simp [component,ends]

@[simp] lemma top (a b : K) (p : U K m) : (component a b p).coeff (m+1)=b := by
  rw [next,ite_eq_left rfl,inside_zero p m le_rfl,add_zero]

lemma within (a b : K) (p : U K m) : (component a b p).natDegree ≤ m+1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  rintro (_|i) hi
  · omega
  rw [next,ite_eq_right (show i ≠ m by omega),inside_zero _ _ (by omega),zero_add]

lemma component_inj (e : component a b p = component x b q) : a=x ∧ p=q := by
  have h := congrArg (fun z : K[X] => z.coeff 0) e
  simp only [low] at h
  subst x
  have hv := mul_left_cancel₀ X_ne_zero (add_left_cancel e)
  exact ⟨rfl,Subtype.ext hv⟩

lemma component_surj {A : K[X]} (hd : A.natDegree ≤ m+1) (ht : A.coeff (m+1)=b) :
    ∃ p : U K m, component (A.coeff 0) b p = A := by
  let p := (A-C b * X^(m+1)).divX
  have hp : p ∈ degreeLT K m := by
    rw [mem_degreeLT,degree_lt_iff_coeff_zero]
    intro i hi
    rw [show p=_ from rfl,coeff_divX,coeff_sub,coeff_C_mul_X_pow]
    by_cases he : i=m
    · rw [he,ht,ite_eq_left rfl,sub_self]
    rw [natDegree_le_iff_coeff_eq_zero.mp hd (i+1) (by omega),
      ite_eq_right (by omega),sub_zero]
  refine ⟨⟨p,hp⟩,?_⟩
  ext i
  cases i with
  | zero => exact low _ _ _
  | succ i =>
    rw [next]
    change _ + p.coeff i=_
    simp only [p,coeff_divX,coeff_sub,coeff_C_mul_X_pow,Nat.succ_inj]
    ring

end DSWBlock.Transfer

end

end zComponent

section zPairDivisor

/-! After adjoining a square root every solution of a binary norm
equation is determined by a monic divisor of the right-hand side. -/
noncomputable section
open Polynomial Finset
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
variable {K F : Type} [Field K] [Field F] {m : ℕ} {H : K[X]} {D : K}
  {r : F} (σ : K →+* F)

def factor (r : F) (z : PairData K m) :=
  (component z.1.1 1 z.2.1).map σ + C r * (component z.1.2 0 z.2.2).map σ

lemma factor_monic (r : F) (z : PairData K m) : (factor σ r z).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one (m+1)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [factor,coeff_add,coeff_C_mul,coeff_map,coeff_map,
      natDegree_le_iff_coeff_eq_zero.mp (within _ _ _) _ hi,
      natDegree_le_iff_coeff_eq_zero.mp (within _ _ _) _ hi,
      map_zero,mul_zero,add_zero]
  simp [factor,coeff_map]

lemma factor_mul (hr : r^2=σ D) (z : PairData K m) :
    factor σ r z * factor σ (-r) z = (pairValue D z).map σ := by
  simp only [factor,pairValue,binorm,Polynomial.map_sub,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,map_neg]
  rw [← hr,map_pow]
  ring

lemma factor_inj (ht : (2:F) ≠ 0) (hn : r ≠ 0) {z y : PairData K m}
    (h : factor σ r z=factor σ r y) (h' : factor σ (-r) z=factor σ (-r) y) :
    z=y := by
  simp only [factor,map_neg] at h h'
  have hu : (component z.1.1 1 z.2.1).map σ = (component y.1.1 1 y.2.1).map σ := by
    apply mul_left_cancel₀ (show (2:F[X]) ≠ 0 by simpa only [map_ofNat] using (C_ne_zero.mpr ht))
    linear_combination h + h'
  rw [hu] at h
  have hv := mul_left_cancel₀ (C_ne_zero.mpr hn) (add_left_cancel h)
  have hx := component_inj (Polynomial.map_injective σ σ.injective hu)
  have hy := component_inj (Polynomial.map_injective σ σ.injective hv)
  exact Prod.ext (Prod.ext hx.1 hy.1) (Prod.ext hx.2 hy.2)

variable [Fintype K] [Fintype F]

lemma solution_count (ht : (2:F) ≠ 0) (hn : r ≠ 0) (hr : r^2=σ D)
    (hH : H ≠ 0) (m : ℕ) :
    (solutions m H D).card ≤ (divs (H.map σ)).card := by
  have he (z) (hz : z ∈ solutions m H D) :
      factor σ r z * factor σ (-r) z = H.map σ := by
    rw [factor_mul σ hr,(mem_filter.mp hz).2]
  refine card_le_card_of_injOn (factor σ r) (fun z hz =>
    (divs_mem (Polynomial.map_ne_zero hH)).mpr ⟨factor_monic σ r z,_,(he z hz).symm⟩) ?_
  intro z hz y hy hzy
  apply factor_inj σ ht hn hzy
  apply mul_left_cancel₀ (factor_monic σ r z).ne_zero
  rw [he z hz,hzy,he y hy]

end DSWBlock.Transfer

end

end zPairDivisor

section zQuadField

/-! One quadratic extension serves for both binary forms, including
the monic divisor budget used for the solution counts. -/
noncomputable section
open Polynomial Finset AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Transfer
open Plane
variable {K : Type} [Field K] [Fintype K]

structure Quad (K : Type) [Field K] [Fintype K] where
  D : K
  sign : qSign K D = -1
  F : Type
  [field : Field F]
  [finite : Fintype F]
  σ : K →+* F
  r : F
  sq : r^2 = σ D
  count : Fintype.card F = Fintype.card K ^ 2

instance (Q : Quad K) : Field Q.F := Q.field
instance (Q : Quad K) : Fintype Q.F := Q.finite

theorem quad_exists (ho : Odd (Fintype.card K)) : Nonempty (Quad K) := by
  obtain ⟨D,hD⟩ := quadraticChar_exists_neg_one (char_ne_two ho)
  let P : K[X] := X^2-C D
  have hp : Irreducible P := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun b he => quadraticChar_neg_one_iff_not_isSquare.mp hD ⟨b,he.symm.trans (sq _)⟩)
  let : Fact (Irreducible P) := ⟨hp⟩
  let := fin hp.ne_zero
  refine ⟨⟨D,by rw [qSign,hD,Int.cast_neg,Int.cast_one],AdjoinRoot P,
    of P,root P,?_,?_⟩⟩
  · have h : mk P (X^2-C D) = 0 := mk_self
    rw [map_sub,map_pow,mk_X,mk_C] at h
    exact sub_eq_zero.mp h
  rw [← Fintype.card_congr (residueEquiv hp.ne_zero),Fintype.card_coe,CuspWindow.count,
    show P.natDegree = 2 from natDegree_X_pow_sub_C _]

namespace Quad
variable (Q : Quad K) {H : K[X]}

def weight (H : K[X]) := ((divs (H.map Q.σ)).card:ℝ)

lemma odd (ho : Odd (Fintype.card K)) : Odd (Fintype.card Q.F) := by
  rw [Q.count]
  exact ho.pow

lemma root_ne : Q.r ≠ 0 := by
  intro he
  have hv := Q.sq
  rw [he,zero_pow (by decide)] at hv
  exact nonsquare_ne Q.sign (Q.σ.injective (hv.symm.trans (map_zero _).symm))

lemma split_count (ho : Odd (Fintype.card K)) (hH : H ≠ 0) (m : ℕ) :
    ((solutions m H 1).card:ℝ) ≤ Q.weight H := by
  unfold weight
  exact_mod_cast solution_count Q.σ (two_ne (Q.odd ho)) one_ne_zero
    (by simp : (1:Q.F)^2=Q.σ 1) hH m

lemma nonsplit_count (ho : Odd (Fintype.card K)) (hH : H ≠ 0) (m : ℕ) :
    ((solutions m H Q.D).card:ℝ) ≤ Q.weight H := by
  unfold weight
  exact_mod_cast solution_count Q.σ (two_ne (Q.odd ho)) Q.root_ne Q.sq hH m

end Quad
end DSWBlock.Transfer

end

end zQuadField

section zRootCases

/-! Each characteristic polynomial comes from the quadratic torus, or
has two distinct roots in the ground field. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
namespace Basis
variable (B : Basis K E)

omit [Module.Finite K E] in
lemma base_square (deg : DegreeTwo K E) (ho : Odd (Fintype.card K)) (x : K) :
    IsSquare ((algebraMap K E) x) := by
  by_cases hx : x=0
  · rw [hx,map_zero]; exact IsSquare.zero
  have he : Odd (Fintype.card E) := by rw [deg.card]; exact ho.pow
  rw [FiniteField.isSquare_iff (Plane.char_ne_two he) ((map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hx),deg.card]
  obtain ⟨k,hk⟩ := ho
  have hn : Fintype.card K ^ 2 / 2 = (Fintype.card K-1)*(k+1) := by
    rw [hk,show 2*k+1-1=2*k by omega,show (2*k+1)^2=2*(2*k*(k+1))+1 by ring]
    omega
  rw [hn,pow_mul,← map_pow,FiniteField.pow_card_sub_one_eq_one x hx,map_one,one_pow]

lemma cases (ho : Odd (Fintype.card K)) (u : Kˣ) (t : K) :
    (∃ z, B.key z=(u,t)) ∨
    (∃ x y : Kˣ, u=x*y ∧ t=(x:K)+y ∧ x ≠ y) := by
  obtain ⟨s,hs⟩ := base_square B.deg ho (t^2-4*(u:K))
  simp only [map_sub,map_pow,map_mul,map_ofNat] at hs
  have ho' : Odd (Fintype.card E) := by rw [B.deg.card]; exact ho.pow
  have hn := Transfer.two_ne ho'
  let z := ((algebraMap K E) t+s)/2
  let w := ((algebraMap K E) t-s)/2
  have hp : z*w=(algebraMap K E) (u:K) := by
    unfold z w
    field_simp
    linear_combination hs
  have ht : z+w=(algebraMap K E) t := by unfold z w; field_simp; ring
  have hu : (algebraMap K E) (u:K) ≠ 0 := (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr u.ne_zero
  have hz := left_ne_zero_of_mul (hp ▸ hu : z*w ≠ 0)
  by_cases he : (bar K E) z=w
  · left
    refine ⟨Units.mk0 _ hz,(B.key_iff ..).mpr ?_⟩
    simp only [Units.val_mk0,he,hp,ht,and_self]
  have hfix : (bar K E) z=z := by
    have h₁ := congrArg (bar K E) hp
    have h₂ := congrArg (bar K E) ht
    rw [map_mul,bar_scalar,← hp] at h₁
    rw [map_add,bar_scalar,← ht] at h₂
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (sub_ne_zero.mpr he)
    rw [mul_zero]
    linear_combination (bar K E) z*h₂ - h₁
  have hw := right_ne_zero_of_mul (hp ▸ hu : z*w ≠ 0)
  have hwf : (bar K E) w=w := by
    rw [show w=(algebraMap K E) t-z by rw [← ht,add_sub_cancel_left], map_sub,bar_scalar,hfix]
  obtain ⟨x,hx⟩ := (fixed_iff _).mp hfix
  obtain ⟨y,hy⟩ := (fixed_iff _).mp hwf
  right
  refine ⟨Units.mk0 x (fun e => hz (by rw [← hx,e,map_zero])),
    Units.mk0 y (fun e => hw (by rw [← hy,e,map_zero])),?_,?_,?_⟩
  · exact Units.ext ((algebraMap K E).injective (show (algebraMap K E) (u:K)=(algebraMap K E) (x*y) by rw [map_mul,hx,hy,hp]))
  · exact (algebraMap K E).injective (by change (algebraMap K E) t=(algebraMap K E) (x+y); rw [map_add,hx,hy,ht])
  intro h
  apply he
  rw [hfix,← hx,← hy,show x=y from congrArg Units.val h]

end Basis
end DSWBlock.Lin

end

end zRootCases

section zTorusClass

/-! A sum over the nonsplit torus computes a cuspidal character on
the big cell. The rational points contribute twice at a repeated root. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V}
namespace Basis
variable (B : Basis K E)

def fiber (p : Kˣ × K) := univ.filter fun z : Eˣ => B.key z=p

lemma fiber_key (z : Eˣ) :
    B.fiber (B.key z) = {z,conjU K z} := by
  ext w
  simp [fiber,B.key_eq]

def weight (ρ : Representation ℂ (Lin K) V) (G : ℂ → ℂ) (z : Eˣ) :=
  if (bar K E) (z:E)=z then 2*G (-(mult ρ:ℂ)) else G (ρ.character (B.tor z))

lemma weight_key (h : Cusp ρ) (G : ℂ → ℂ) (z : Eˣ) :
    B.weight ρ G z = (if (bar K E) (z:E)=z then (2:ℂ) else 1) *
      G (cls ρ (B.key z).1 (B.key z).2) := by
  by_cases hz : (bar K E) (z:E)=z
  · obtain ⟨x,rfl⟩ := (rational _).mp hz
    rw [weight,ite_eq_left hz,ite_eq_left hz,B.key_fixed]
    simp [h.cls_pair]
  rw [weight,ite_eq_right hz,ite_eq_right hz,one_mul,char_big ρ (B.big_tor hz)]
  rfl

lemma sum_fiber (ho : Odd (Fintype.card K)) (h : Cusp ρ) (G : ℂ → ℂ) (hG : G 0=0)
    (u : Kˣ) (t : K) :
    2*G (cls ρ u t) = ∑ z ∈ B.fiber (u,t), B.weight ρ G z := by
  by_cases he : ∃ z, B.key z=(u,t)
  · obtain ⟨z,hz⟩ := he
    rw [← hz,B.fiber_key]
    by_cases hf : (bar K E) (z:E)=z
    · have h' : conjU K z=z := Units.ext hf
      rw [h',insert_eq_of_mem (mem_singleton_self _),sum_singleton,B.weight_key h,ite_eq_left hf,hz]
    have hn : z ≠ conjU K z := fun e => hf (congrArg Units.val e.symm)
    have hm : (bar K E) (conjU K z:E) ≠ conjU K z := by
      rw [conjU_coe,B.deg.invol]; exact Ne.symm hf
    rw [sum_insert (by simpa using hn),sum_singleton,B.weight_key h,B.weight_key h,
      B.key_conj,ite_eq_right hf,ite_eq_right hm,hz,one_mul,two_mul]
  have h₀ : B.fiber (u,t)=∅ := by
    ext z
    simp [fiber,show B.key z ≠ (u,t) from fun e => he ⟨z,e⟩]
  obtain ⟨x,y,rfl,rfl,hne⟩ := (B.cases ho u t).resolve_left he
  rw [h₀,sum_empty,h.cls_pair,ite_eq_right hne,hG,mul_zero]

lemma sum_classes (ho : Odd (Fintype.card K)) (h : Cusp ρ) (G : ℂ → ℂ) (hG : G 0=0) :
    2*(∑ u, ∑ t, G (cls ρ u t)) = ∑ z, B.weight ρ G z := by
  rw [← Fintype.sum_prod_type (fun p : Kˣ × K => G (cls ρ p.1 p.2)),mul_sum]
  have aux (p : Kˣ × K) : 2*G (cls ρ p.1 p.2) = ∑ z ∈ B.fiber p, B.weight ρ G z :=
    B.sum_fiber ho h G hG p.1 p.2
  simp only [aux,fiber,sum_filter]
  rw [sum_comm]
  simp

end Basis
end DSWBlock.Lin

end

end zTorusClass

section zCuspMoments

/-! Two moments of the character, separated into triangular and big cells. -/
noncomputable section
open Finset Module
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}

lemma Cusp.small_sum (h : Cusp ρ) (G : ℂ → ℂ) (hG : G 0=0) :
    (∑ x, ∑ y, ∑ b, G (ρ.character (small x y b))) =
      Fintype.card Kˣ * (G (finrank ℂ V) + Fintype.card Kˣ * G (-(mult ρ:ℂ))) := by
  have aux (x : Kˣ) : (∑ y, ∑ b, G (ρ.character (small x y b))) =
      G (finrank ℂ V) + Fintype.card Kˣ * G (-(mult ρ:ℂ)) := by
    rw [sum_eq_single_of_mem x (mem_univ _),units_sum]
    · simp [h.small_val,add_comm]
    intro y _ hy
    simp [h.small_val,Ne.symm hy,hG]
  simp [aux,mul_add]

lemma Cusp.big_sum (B : Basis K E) (ho : Odd (Fintype.card K)) (h : Cusp ρ)
    (G : ℂ → ℂ) (hG : G 0=0) :
    2*(∑ c, ∑ u, ∑ a, ∑ t, G (ρ.character (big c u a t))) =
      (Fintype.card K:ℂ) * Fintype.card Kˣ * ∑ z, B.weight ρ G z := by
  simp only [char_big_cell,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [← B.sum_classes ho h G hG]
  ring

lemma Cusp.moments (B : Basis K E) (ho : Odd (Fintype.card K)) (h : Cusp ρ)
    (G : ℂ → ℂ) (hG : G 0=0) :
    2*(∑ a, G (ρ.character a)) =
      2*(Fintype.card Kˣ:ℂ) * (G (finrank ℂ V) + Fintype.card Kˣ * G (-(mult ρ:ℂ))) +
      (Fintype.card K:ℂ)*Fintype.card Kˣ * ∑ z, B.weight ρ G z := by
  rw [cells_sum,mul_add,h.small_sum G hG,h.big_sum B ho G hG,mul_assoc 2]

omit [FiniteDimensional ℂ V] in
lemma Eig.average_char (h : Eig g μ ρ v) [ρ.IsIrreducible] : ∑ a, ρ.character a=0 := by
  have he : (∑ a, ρ a : Module.End ℂ V)=0 := by
    apply h.cyclic
    intro b
    rw [← mul_apply_eq_comp,sum_mul]
    simp only [← map_mul,LinearMap.sum_apply]
    exact (Equiv.sum_comp (Equiv.mulRight b) (fun x => ρ x v)).trans h.average
  simp only [Representation.character,← map_sum,he,map_zero]

lemma Cusp.squares (h : Cusp ρ) [ρ.IsIrreducible] :
    ∑ a, (ρ.character a)^2=(Fintype.card (Lin K):ℂ) := by
  let := invertibleOfNonzero (show (Nat.card (Lin K):ℂ) ≠ 0 by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hx := ρ.char_orthonormal ρ
  have he : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
  simp only [h.inverse,ite_eq_left he,Nat.card_eq_fintype_card,← sq] at hx
  have hn : (Fintype.card (Lin K):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ (inv_ne_zero hn)
  rw [hx,inv_mul_cancel₀ hn]

end DSWBlock.Lin

end

end zCuspMoments

section zDeficit

/-! The torus function whose Fourier coefficients measure the differences
between the expected and actual multiplicities of characters. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

lemma rational_sum (f : Eˣ → ℂ) :
    (∑ z : Eˣ, if (bar K E) (z:E)=z then f z else 0) = ∑ u, f (incl K E u) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun u _ => incl K E u) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun u _ => mem_filter.mpr ⟨mem_univ _,(rational _).mpr ⟨u,rfl⟩⟩
  · exact fun _ _ _ _ e => Units.ext ((algebraMap K E).injective (congrArg Units.val e))
  intro z hz
  obtain ⟨u,hu⟩ := (rational z).mp (mem_filter.mp hz).2
  exact ⟨u,mem_univ _,hu⟩

def deficit (ρ : Representation ℂ (Lin K) V) (z : Eˣ) := -B.weight ρ id z

lemma explicit (h : Cusp ρ) (z : Eˣ) :
    B.deficit ρ z =
      (if (bar K E) (z:E)=z then ((Fintype.card K:ℂ)+1)*mult ρ else 0) - ρ.character (B.tor z) := by
  rw [deficit,weight]
  split
  · rename_i hz
    obtain ⟨u,rfl⟩ := (rational _).mp hz
    have he : ρ.character (center u)=Module.finrank ℂ V := by
      simpa [ρ.char_one] using h.scalar u 1
    rw [B.tor_incl,he,h.dimension,units_cast,id_eq]
    ring
  rw [id_eq,zero_sub]

lemma deficit_inv (h : Cusp ρ) (z : Eˣ) : B.deficit ρ z⁻¹=B.deficit ρ z := by
  simp only [B.explicit h,map_inv,h.inverse,Units.val_inv_eq_inv_val,map_inv₀,inv_inj]

omit [FiniteDimensional ℂ V] in
lemma deficit_one (ρ : Representation ℂ (Lin K) V) :
    B.deficit ρ 1=2*mult ρ := by simp [deficit,weight]

lemma deficit_sum [ρ.IsIrreducible] (ho : Odd (Fintype.card K)) (h : Cusp ρ)
    (hv : Eig g μ ρ v) : ∑ z, B.deficit ρ z = 0 := by
  have hx := h.moments B ho id rfl
  simp only [id_eq,hv.average_char,mul_zero,h.dimension,mul_neg,add_neg_cancel,
    zero_add] at hx
  rw [← neg_eq_zero]
  simp only [deficit,sum_neg_distrib,neg_neg]
  exact (mul_eq_zero.mp hx.symm).resolve_left
    (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

omit [FiniteDimensional ℂ V] in
lemma adjust (ρ : Representation ℂ (Lin K) V) :
    (∑ z, B.deficit ρ z ^ 2) = (∑ z, B.weight ρ (fun a => a^2) z) +
      Fintype.card Kˣ * (2*(mult ρ:ℂ)^2) := by
  have he (z : Eˣ) : B.deficit ρ z ^ 2 = B.weight ρ (fun a => a^2) z +
      (if (bar K E) (z:E)=z then 2*(mult ρ:ℂ)^2 else 0) := by
    simp only [deficit,weight,id_eq]
    split <;> ring
  simp only [he,sum_add_distrib,rational_sum (K:=K) (E:=E) (fun _ => 2*(mult ρ:ℂ)^2),
    sum_const,card_univ,nsmul_eq_mul]

lemma deficit_square [ρ.IsIrreducible] (ho : Odd (Fintype.card K)) (h : Cusp ρ) :
    ∑ z, B.deficit ρ z ^ 2=2*(Fintype.card Eˣ:ℂ) := by
  have hx := h.moments B ho (fun a => a^2) (by simp)
  rw [h.squares,h.dimension,card_cast,units_cast] at hx
  rw [B.adjust,units_cast K,units_cast E,B.deg.card,Nat.cast_pow]
  have hn : (Fintype.card K:ℂ) * ((Fintype.card K:ℂ)-1) ≠ 0 := by
    rw [← units_cast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  apply mul_left_cancel₀ hn
  linear_combination -hx

end DSWBlock.Lin.Basis

end

end zDeficit
