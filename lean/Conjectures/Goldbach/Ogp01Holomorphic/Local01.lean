import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Local.Sheets
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {u v w' d r s R S t B D : ℤ} {hMN : M ∣ N}
lemma lower_char (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hd : u*d-v*w'=1) (hw : (N:ℤ) ∣ w') (hz : 0 < z.im) :
    series a ((u*z+v)/(w'*z+d)) = ψ (d:ZMod M) * (w'*z+d)^k * series a z := by
  have he : IsCoprime d (N:ℤ) := by
    obtain ⟨t,rfl⟩ := hw
    exact ⟨u,-v*t,by linear_combination hd⟩
  rw [f.modular _ _ _ _ hd hw _ hz,hχ,DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hMN he]
def entry (p k : ℕ) (a : ℕ → ℂ) (u v w d : ℤ) (z : ℂ) :=
  series a (((u:ℂ)*z+v)/(p*((w:ℂ)*z+d))) / ((w:ℂ)*z+d)^k
def sheet (p k : ℕ) (a : ℕ → ℂ) (b c : ℤ) (z : ℂ) :=
  entry p k a (1+b*c) b c 1 z
lemma sheet_zero (p k : ℕ) (a : ℕ → ℂ) (b : ℤ) (z : ℂ) :
    sheet p k a b 0 z = lower p (series a) (b+z) := by
  simp [sheet,entry,lower,add_comm]
lemma entry_right (p k : ℕ) (a : ℕ → ℂ) (he : u*d-v*w'=1) (b c : ℤ) (hz : 0 < z.im) :
    sheet p k a b c ((u*z+v)/(w'*z+d)) =
      ((w':ℂ)*z+d)^k * entry p k a
        ((1+b*c)*u+b*w') ((1+b*c)*v+b*d) (c*u+w') (c*v+d) z := by
  have hn := raw_ne he hz
  have h (x y : ℤ) : (x:ℂ)*((u*z+v)/(w'*z+d))+y =
      (((x*u+y*w':ℤ):ℂ)*z+((x*v+y*d:ℤ):ℂ))/((w':ℂ)*z+d) := by
    rw [eq_div_iff hn,add_mul,mul_assoc,div_mul_cancel₀ _ hn]
    push_cast
    ring
  rw [sheet,entry,entry,h,h]
  simp only [one_mul]
  rw [← mul_div_assoc,div_div_div_cancel_right₀ hn,div_pow,
    div_div_eq_mul_div,← mul_div_assoc,mul_comm _ (((w':ℂ)*z+d)^k)]
lemma entry_lower [NeZero p] (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (he : r*S-s*R=1) (hR : (M:ℤ) ∣ R) (hD : (M:ℤ) ∣ D)
    (ht : s*(1+B*D)-r*B = p*t) (hz : 0 < z.im) :
    entry p k a r s R S z = ψ (S:ZMod M)*sheet p k a B D z := by
  let U := r-s*D
  let W := (p:ℤ)*(R-S*D)
  let V := S*(1+B*D)-R*B
  have hdet : U*V-t*W = 1 := by
    unfold U V W
    linear_combination he + (R-S*D)*ht
  have hw : (N:ℤ) ∣ W := by
    rw [hN,Nat.cast_mul]
    exact mul_dvd_mul dvd_rfl (dvd_sub hR (dvd_mul_of_dvd_right hD _))
  have hv : (V:ZMod M) = S := by
    unfold V
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hR,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hD]
    ring
  have h₀ : (1+B*D)*1-B*D = 1 := by ring
  have hd : (D:ℂ)*z+1 ≠ 0 := by simpa using raw_ne h₀ hz
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  let x := (((1+B*D:ℤ):ℂ)*z+B)/(p*((D:ℂ)*z+1))
  have hx : 0 < x.im := by
    have hu := shr_pos p (raw_pos h₀ hz)
    simpa only [x,div_div,Int.cast_one,mul_comm (p:ℂ)] using hu
  have h₁ : (W:ℂ)*x+V = ((R:ℂ)*z+S)/(D*z+1) := by
    unfold W V x
    push_cast
    field_simp
    ring
  have h₂ : (U:ℂ)*x+t = ((r:ℂ)*z+s)/(p*(D*z+1)) := by
    have hj : (s:ℂ)*(1+B*D)-r*B = p*t := by exact_mod_cast ht
    unfold U x
    push_cast
    field_simp
    linear_combination -(D*z+1)*hj
  have hL := lower_char f hχ hdet hw hx
  rw [hv,h₁,h₂,show ((r:ℂ)*z+s)/(p*(D*z+1)) = ((r:ℂ)*z+s)/p/(D*z+1)
    from (div_div ..).symm,div_div_div_cancel_right₀ hd,div_div,div_pow] at hL
  rw [entry,sheet,entry,Int.cast_one,hL]
  have hn := raw_ne he hz
  change _ = _ * (series a x / _)
  field_simp
end GLPrime.Local
end
end
-- Local.Projective
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {ι : Type} {B D : ι → ℤ} {hMN : M ∣ N} {u v W d : ℤ}
def first (p : ℕ) (B D : ℤ) := (1+(B:ZMod p)*D)
def Distinct (p : ℕ) (B D : ι → ℤ) :=
  ∀ i j, first p (B i) (D i)*B j = B i*first p (B j) (D j) → i=j
def Complete (p M : ℕ) (B D : ι → ℤ) :=
  ∀ r s : ZMod p, (r ≠ 0 ∨ s ≠ 0) → (p ∣ M → r ≠ 0) →
    ∃ i, s*first p (B i) (D i) = r*B i
lemma projective (hD : ∀ i, (M:ℤ) ∣ D i) (ha : Distinct p B D)
    (hc : Complete p M B D) [Fintype ι] [Fact p.Prime]
    (he : u*d-v*W=1) (hw : (M:ℤ) ∣ W) :
    ∃ e : Equiv.Perm ι, ∀ i, (p:ℤ) ∣
      ((1+B i*D i)*v+B i*d)*(1+B (e i)*D (e i)) -
      ((1+B i*D i)*u+B i*W)*B (e i) := by
  let a i := first p (B i) (D i)
  let r (i : ι) : ZMod p := a i*u + B i*W
  let s (i : ι) : ZMod p := a i*v + B i*d
  have he' : (u:ZMod p)*d-v*W=1 := by exact_mod_cast congrArg (Int.cast (R:=ZMod p)) he
  have hr (i) : r i*d - s i*W = a i := by
    unfold r s
    linear_combination a i*he'
  have hs (i) : s i*u - r i*v = (B i:ZMod p) := by
    unfold r s
    linear_combination (B i:ZMod p)*he'
  have hl (i) : r i ≠ 0 ∨ s i ≠ 0 := by
    by_contra! h
    have ht : a i - B i*D i = 1 := by unfold a first;ring
    rw [← hr,← hs,h.1,h.2] at ht
    simp at ht
  have ht (i) (hp : p ∣ M) : r i ≠ 0 := by
    have hp' : (p:ℤ) ∣ M := by exact_mod_cast hp
    have hw' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hp' hw)
    have hd' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hp' (hD i))
    intro h
    have h' := hr i
    rw [h,hw'] at h'
    simp [a,first,hd'] at h'
  choose g hg using fun i => hc (r i) (s i) (hl i) (ht i)
  have hgi : Function.Injective g := by
    intro i j hij
    have hi := hg i
    have hj := hg j
    rw [hij] at hi
    have hv : r i*s j-s i*r j = 0 := by
      have hv' : first p (B (g j)) (D (g j))-(B (g j):ZMod p)*D (g j) = 1 := by
        unfold first;ring
      linear_combination (r i-s i*D (g j))*hj - (r j-s j*D (g j))*hi -
        (r i*s j-s i*r j)*hv'
    refine ha i j ?_
    change a i*B j = B i*a j
    rw [← hr,← hr,← hs,← hs]
    linear_combination (u*d-(v:ZMod p)*W)*hv
  let e := Equiv.ofBijective g ⟨hgi,Finite.surjective_of_injective hgi⟩
  refine ⟨e,fun i => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr (hg i)
def trace (p k : ℕ) (a : ℕ → ℂ) [Fintype ι] (B D : ι → ℤ) (z : ℂ) :=
  ∑ i, sheet p k a (B i) (D i) z
theorem trace_rule [Fintype ι] [Fact p.Prime] (f : Form N k χ a)
    (hχ : χ = DirichletCharacter.changeLevel hMN ψ) (hN : N = p*M)
    (hD : ∀ i, (M:ℤ) ∣ D i) (ha : Distinct p B D) (hc : Complete p M B D) :
    Rule M k (neb ψ) (trace p k a B D) := by
  intro u v W d he hw z hz
  obtain ⟨e,ht⟩ := projective hD ha hc he hw
  unfold trace
  rw [← Equiv.sum_comp e (fun j => sheet p k a (B j) (D j) z),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨t,ht⟩ := ht i
  have hd : ((1+B i*D i)*u+B i*W)*(D i*v+d) -
      ((1+B i*D i)*v+B i*d)*(D i*u+W) = 1 := by
    linear_combination he
  have hu : ((D i*v+d:ℤ):ZMod M) = d := by
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hD i),zero_mul,zero_add]
  rw [entry_right _ _ _ he _ _ hz,entry_lower f hχ hN hd
    (dvd_add (dvd_mul_of_dvd_left (hD i) _) hw) (hD _) ht hz,hu,neb]
  ring
end GLPrime.Local
end
end
-- Local.Level
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable [Fact p.Prime] {hMN : M ∣ N}
def finiteRows (j : ZMod p) : ℤ := j.val
lemma finite_trace (f : Form N k χ a) (hd : p ∣ N) (hz : 0 < z.im) :
    trace p k a (finiteRows (p:=p)) 0 z = p*a p*series a z := by
  have hp := Fact.out (p:=p.Prime)
  unfold trace
  simp only [Pi.zero_apply,sheet_zero,finiteRows,Int.cast_natCast]
  rw [trace_thin f.summ p hz,mul_assoc]
  refine congrArg ((p:ℂ)* ·) ?_
  rw [series,series,← tsum_mul_left]
  exact tsum_congr fun m => by rw [term,term,thin_eq f hp hd,mul_assoc]
lemma finite_distinct (p : ℕ) [Fact p.Prime] :
    Distinct p (finiteRows (p:=p)) 0 := by
  intro i j h
  simpa [first,finiteRows] using h.symm
lemma finite_complete (hd : p ∣ M) :
    Complete p M (finiteRows (p:=p)) 0 := by
  intro r s _ hr
  refine ⟨s/r,?_⟩
  simp [first,finiteRows,mul_div_cancel₀ _ (hr hd)]
lemma lower_rule (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hd : p ∣ M) (ha : a p ≠ 0) :
    Rule M k (neb ψ) (series a) := by
  have hp : p ∣ N := hN.symm ▸ dvd_mul_right _ _
  have he := trace_rule (D:=(0:ZMod p → ℤ)) f hχ hN (fun _ => dvd_zero _) (finite_distinct p) (finite_complete hd)
  intro u v W d h hw z hz
  have hv := he _ _ _ _ h hw z hz
  rw [finite_trace f hp (raw_pos h hz),finite_trace f hp hz] at hv
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  refine mul_left_cancel₀ (mul_ne_zero hp' ha) ?_
  linear_combination hv
omit [Fact p.Prime] in
lemma char_equal (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hd : p ∣ M) (n : ℕ) : χ n = ψ n := by
  by_cases hc : n.Coprime M
  · have hn : n.Coprime N := hN.symm ▸ (hc.of_dvd_right hd).mul_right hc
    rw [hχ]
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hMN hn.isCoprime
  have hn : ¬n.Coprime N := fun h => hc (h.of_dvd_right hMN)
  rw [MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
    MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp hc)]
theorem descend (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hd : p ∣ M) (ha : a p ≠ 0) : Form M k ψ a := by
  refine ⟨Nat.pos_of_dvd_of_pos hMN f.level,f.weight,f.zero,f.one,f.summ,f.bound,
    lower_rule f hχ hN hd ha,fun m n hm hn => ?_⟩
  simp only [f.hecke m n hm hn,char_equal hχ hN hd]
end GLPrime.Local
end
end
-- Local.Full
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {r t : ℤ}
def fullB (p : ℕ) (t : ℤ) : Option (ZMod p) → ℤ
  | none => t
  | some i => finiteRows i
def fullD (p M : ℕ) : Option (ZMod p) → ℤ
  | none => M
  | some _ => 0
lemma full_dvd (p M : ℕ) (i : Option (ZMod p)) : (M:ℤ) ∣ fullD p M i := by
  cases i <;> simp [fullD]
lemma choice_eq (h : (p:ℤ)*r-t*M=1) : first p t M = 0 := by
  have he : 1 + t*(M:ℤ) = p*r := by linear_combination -h
  have hh := congrArg (Int.cast (R:=ZMod p)) he
  simpa [first,ZMod.natCast_self] using hh
lemma choice_unit (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] : (t:ZMod p) ≠ 0 := by
  have ht := choice_eq h
  intro hz
  simp [first,hz] at ht
lemma full_distinct (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] :
    Distinct p (fullB p t) (fullD p M) := by
  have h₀ (i) : first p (finiteRows (p:=p) i) 0 = 1 := by simp [first]
  intro i j hj
  cases i <;> cases j <;>
    simp [fullB,fullD,h₀,choice_eq h,choice_unit h,(choice_unit h).symm] at hj ⊢
  simpa [finiteRows] using hj.symm
lemma full_complete (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] :
    Complete p M (fullB p t) (fullD p M) := by
  intro x y _ _
  by_cases hx : x = 0
  · exact ⟨none,by simp [fullB,fullD,hx,choice_eq h]⟩
  refine ⟨some (y/x),?_⟩
  simp [fullB,fullD,finiteRows,first,mul_div_cancel₀ _ hx]
def enlarged (p M k : ℕ) (a : ℕ → ℂ) (t : ℤ) (z : ℂ) :=
  p*a p * series a z + sheet p k a t M z
lemma enlarged_rule (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*r-t*M=1) [Fact p.Prime] :
    Rule M k (neb ψ) (enlarged p M k a t) := by
  have hf := trace_rule f hχ hN (full_dvd p M) (full_distinct h) (full_complete h)
  have he (z : ℂ) (hz : 0 < z.im) :
      trace p k a (fullB p t) (fullD p M) z = enlarged p M k a t z := by
    rw [trace,Fintype.sum_option,enlarged,add_comm]
    refine congrArg (· + sheet p k a t M z) ?_
    exact finite_trace f (hN.symm ▸ dvd_mul_right _ _) hz
  intro u v W d hd hw z hz
  have hu := hf _ _ _ _ hd hw z hz
  rwa [he _ hz,he _ (raw_pos hd hz)] at hu
end GLPrime.Local
end
end
-- Local.Involution
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {r t : ℤ} [NeZero p]
def atkin (p M : ℕ) (r t : ℤ) (z : ℂ) :=
  ((r:ℂ)*p*z+t)/(p*(M*z+1))
lemma atkin_formula (p M : ℕ) (r t : ℤ) (z : ℂ) :
    atkin p M r t z = ((r:ℂ)*(p*z)+t)/(M*(p*z)+p) := by
  rw [atkin]
  congr 1 <;> ring
lemma atkin_pos (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    0 < (atkin p M r t z).im := by
  rw [atkin_formula]
  have hd : r*(p:ℤ)-t*M=1 := by rwa [mul_comm]
  simpa only [Int.cast_natCast] using raw_pos hd (dil_pos p hz)
lemma atkin_rule (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im)
    (hg : Rule M k (neb ψ) F) :
    F (atkin p M r t z) = ψ p * p^k * (M*z+1)^k * F (p*z) := by
  have hd : r*(p:ℤ)-t*M=1 := by rwa [mul_comm]
  have hc := hg _ _ _ _ hd dvd_rfl _ (dil_pos p hz)
  simp only [neb,Int.cast_natCast] at hc
  rw [atkin_formula,hc,show (M:ℂ)*(p*z)+p = p*(M*z+1) by ring,mul_pow]
  ring
omit [NeZero p] in
lemma atkin_sheet (h : (p:ℤ)*r-t*M=1) (a : ℕ → ℂ) (k : ℕ) (z : ℂ) :
    sheet p k a t M z = series a (atkin p M r t z) / (M*z+1)^k := by
  rw [sheet,entry,show 1+t*(M:ℤ)=r*p by linear_combination -h]
  simp only [Int.cast_mul,Int.cast_natCast,Int.cast_one,atkin]
lemma atkin_square (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    sheet p k a t M (atkin p M r t z) = ψ p * p^k * (M*z+1)^k * series a z := by
  let U := (p:ℤ)*r^2+t*M
  let V := t*(r+1)
  let W := (p:ℤ)*M*(r+1)
  let D := (M:ℤ)*t+p
  have hd : U*D-V*W = 1 := by
    unfold U V W D
    linear_combination ((p:ℤ)*r-t*M+1)*h
  have hw : (N:ℤ) ∣ W := by rw [hN,Nat.cast_mul];exact dvd_mul_right _ _
  have he : (D:ZMod M) = p := by simp [D,ZMod.natCast_self]
  have h₁ := lower_char f hχ hd hw hz
  rw [he] at h₁
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hn (y : ℂ) (hy : 0 < y.im) : (M:ℂ)*y+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hy
  have hv := hn z hz
  have hw' := hn _ (atkin_pos h hz)
  have h₂ : (M:ℂ)*atkin p M r t z + 1 = ((W:ℂ)*z+D)/(p*(M*z+1)) := by
    rw [atkin,eq_div_iff (mul_ne_zero hp hv),add_mul,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero hp hv)]
    unfold W D
    push_cast
    ring
  have h₃ : atkin p M r t (atkin p M r t z) = ((U:ℂ)*z+V)/((W:ℂ)*z+D) := by
    rw [atkin,div_eq_div_iff (mul_ne_zero hp hw') (raw_ne hd hz),h₂,atkin]
    have hpv := mul_ne_zero hp hv
    apply mul_right_cancel₀ hpv
    rw [mul_right_comm (_ + _) _ _,add_mul,mul_assoc,div_mul_cancel₀ _ hpv,
      mul_assoc (_ + _) ((p:ℂ) * _),mul_assoc (p:ℂ),div_mul_cancel₀ _ hpv]
    unfold W D U V
    push_cast
    ring
  rw [atkin_sheet h,h₃,h₁,h₂,div_pow]
  have h₄ := raw_ne hd hz
  field_simp
  rw [mul_pow]
  ring
omit [NeZero p] in
lemma trace_dilate [Fact p.Prime] (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    ψ p * p^k * enlarged p M k a t (p*z) =
      p*a p*sheet p k a t M z + ψ p*p^k*series a z := by
  have e := atkin_rule h hz (enlarged_rule f hχ hN h)
  have hn : (M:ℂ)*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hz
  rw [enlarged,atkin_square f hχ hN h hz] at e
  rw [atkin_sheet h]
  apply mul_right_cancel₀ (pow_ne_zero k hn)
  rw [add_mul,mul_assoc _ (_ / _),div_mul_cancel₀ _ (pow_ne_zero k hn)]
  linear_combination -e
end GLPrime.Local
end
end
-- Local.Expansion
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
open scoped Manifold
variable {r t : ℤ}
lemma slash_im (M : ℕ) :
    (z/(M*z+1)).im = z.im/‖(M:ℂ)*z+1‖^2 := by
  rw [Complex.div_im,Complex.normSq_eq_norm_sq]
  simp only [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
    Complex.natCast_im,Complex.one_im,Complex.one_re]
  ring
lemma atkin_im (h : (p:ℤ)*r-t*M=1) (hz : 0 < z.im) :
    (atkin p M r t z).im = z.im / (‖(M:ℂ)*z+1‖^2*p) := by
  have hd : (M:ℂ)*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hz
  have he : atkin p M r t z = (t+z/(M*z+1))/p := by
    rw [atkin,show (p:ℂ)*(M*z+1) = (M*z+1)*p by ring,← div_div]
    refine congrArg (· / (p:ℂ)) ?_
    rw [div_eq_iff hd,add_mul,div_mul_cancel₀ _ hd]
    have hv : (p:ℂ)*r-t*M=1 := by exact_mod_cast h
    linear_combination z*hv
  rw [he,← Complex.ofReal_natCast (n:=p),Complex.div_ofReal_im,Complex.add_im,Complex.intCast_im,
    zero_add,slash_im M,div_div]
lemma sheet_moderate [NeZero p] (f : Form N k χ a) (h : (p:ℤ)*r-t*M=1) :
    ∃ C, Moderate k C (sheet p k a t M) := by
  obtain ⟨A,hA⟩ := form_bound f
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hn (z : ℂ) (hz : 0 < z.im) : (M:ℂ)*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=M) (by ring) hz
  have hc := hA.pos
  refine ⟨A*(p:ℝ)^((k:ℝ)/2),by positivity,fun z hz => ?_,fun z hz => ?_⟩
  · rw [show sheet p k a t M = _ from funext (atkin_sheet h a k)]
    have hg : DifferentiableAt ℂ (atkin p M r t) z := by
      have ht : DifferentiableAt ℂ (fun u : ℂ => (r:ℂ)*p*u+t) z := by fun_prop
      have hu : DifferentiableAt ℂ (fun u : ℂ => (p:ℂ)*(M*u+1)) z := by fun_prop
      exact ht.div hu (mul_ne_zero (by exact_mod_cast NeZero.ne p) (hn z hz))
    have hu : DifferentiableAt ℂ (fun u : ℂ => ((M:ℂ)*u+1)^k) z := by fun_prop
    exact ((hA.holo _ (atkin_pos h hz)).comp _ hg).div hu (pow_ne_zero _ (hn z hz))
  have hv := hA.growth _ (atkin_pos h hz)
  have hd := norm_pos_iff.mpr (hn z hz)
  rw [atkin_im h hz,Real.div_rpow hz.le (by positivity),Real.mul_rpow (sq_nonneg _) hp.le,
    ← Real.rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(k/2)=k by push_cast;ring,
    Real.rpow_natCast] at hv
  rw [atkin_sheet h,norm_div,norm_pow]
  have hu : 0 < (p:ℝ)^((k:ℝ)/2) := by positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hv
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact hv.trans_eq (by ring)
lemma combo_moderate {A : ℝ} (h : Moderate k C F) (hg : Moderate k A G) (x y : ℂ) :
    ∃ B, Moderate k B fun z => (x*F z + G z) / y := by
  have hc := h.pos
  have ha := hg.pos
  refine ⟨(‖x‖*C+A)/‖y‖ + 1,by positivity,fun z hz => ?_,fun z hz => ?_⟩
  · exact (((h.holo _ hz).const_mul _).add (hg.holo _ hz)).div_const _
  rw [norm_div,div_mul_eq_mul_div]
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)) ?_
  rw [add_mul,norm_mul,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.growth z hz) (norm_nonneg _)) (hg.growth z hz)
end GLPrime.Local
end
end
-- Local.Fourier
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
open scoped Manifold
variable {β : ℂ}
lemma q_expansion (hk : 2 ≤ k) (hm : Moderate k C F) (he : Rule M k (neb ψ) F) :
    ∃ b, b 0 = 0 ∧ Fourier b ∧ ∀ z : ℂ, 0 < z.im → series b z = F z := by
  let g : ℍ → ℂ := fun z => F z
  have hp : Function.Periodic (g ∘ ofComplex) ((1:ℝ):ℂ) := by
    apply periodic_comp_ofComplex
    intro z
    have ht := he 1 1 0 1 (by simp) (dvd_zero _) _ z.im_pos
    simpa [g,coe_vadd,neb,add_comm] using ht
  have hd : MDiff g := by
    rw [mdifferentiable_iff]
    have hf : DifferentiableOn ℂ F {z | 0 < z.im} :=
      fun z hz => (hm.holo z hz).differentiableWithinAt
    refine hf.congr ?_
    intro z hz
    simp [g,ofComplex_apply_of_im_pos (show 0 < z.im from hz)]
  have h₀ : IsZeroAtImInfty g := by
    rw [isZeroAtImInfty_iff]
    intro ε hε
    refine ⟨max 1 (C/ε),fun z hz => ?_⟩
    have h₁ := (le_max_left _ _).trans hz
    have h₂ := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hz)
    have hv : z.im ≤ z.im^((k:ℝ)/2) := Real.self_le_rpow_of_one_le h₁
      (by have : (2:ℝ) ≤ k := by exact_mod_cast hk
          linarith)
    have h := hm.growth _ z.im_pos
    rw [coe_im] at h
    apply le_of_mul_le_mul_right _ z.im_pos
    exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (h.trans (h₂.trans_eq (mul_comm ..)))
  have hb := h₀.isBoundedAtImInfty
  let b := fun n => (qExpansion 1 g).coeff n
  have hs (z : ℂ) (hz : 0 < z.im) : HasSum (term b z) (F z) := by
    change HasSum (fun n => term b z n) (F z)
    simpa only [term_eq,b,g] using hasSum_qExpansion one_pos hp hd hb ⟨z,hz⟩
  refine ⟨b,?_,fun z hz => (hs z hz).summable,fun z hz => (hs z hz).tsum_eq⟩
  exact (qExpansion_coeff_zero one_pos (analyticAt_cuspFunction_zero one_pos hp hd hb) hp).trans
    h₀.valueAtInfty_eq_zero
def Restored (p : ℕ) (a b : ℕ → ℂ) (β : ℂ) : Prop :=
  ∀ n : ℕ, b n = a n + β * DM.stretch p b n
lemma recover [NeZero p] (f : Form N k χ a) (hb : Fourier b)
    (he : ∀ z : ℂ, 0 < z.im → series b z - β*series b (p*z) = series a z) :
    Restored p a b β := by
  let c := fun n => b n - β * DM.stretch p b n
  have hc (z : ℍ) : HasSum (fun n => c n • Function.Periodic.qParam 1 z ^ n) (waveFun a z) := by
    have hv := (hb _ z.im_pos).hasSum.sub ((stretch_sum hb p z.im_pos).mul_left β)
    have h := he _ z.im_pos
    unfold series at h
    rw [raise] at hv
    unfold series at hv
    rw [h] at hv
    change HasSum _ (∑' i, term a z i)
    refine hv.congr_fun fun i => ?_
    rw [← term_eq]
    simp only [term,c]
    ring
  have hu := @qExpansion_coeff_unique (ℍ → ℂ) ⟨id, Function.injective_id⟩ 1 (waveFun a) c
    one_pos (analyticAt_cuspFunction_zero (f:=waveFun a) (h:=1) one_pos
      (OGP.periodic a) f.wave.holo f.wave.bdd) hc
  intro n
  exact eq_add_of_sub_eq ((hu n).trans (f.wave.coeff n).symm)
end GLPrime.Local
end
end
-- Local.Restored
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {β : ℂ} {i l r s : ℕ}
lemma Restored.coprime (hb : Restored p a b β) (hn : ¬p ∣ n) : b n = a n := by
  simpa [DM.stretch,hn] using hb n
lemma Restored.multiple (hb : Restored p a b β) (hp : p.Prime) (m : ℕ) :
    b (p*m) = a (p*m) + β*b m := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [hb (p*m),stretch_eq]
lemma Restored.one (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a) :
    b 1 = 1 := (hb.coprime hp.not_dvd_one).trans f.one
lemma Restored.prime (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a) :
    b p = a p + β := by simpa [hb.one hp f] using hb.multiple hp 1
lemma Restored.factor (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hn : p.Coprime n) (i : ℕ) : b (p^i*n) = b (p^i)*a n := by
  induction i with
  | zero => rw [pow_zero,one_mul,hb.one hp f,one_mul,hb.coprime (hp.coprime_iff_not_dvd.mp hn)]
  | succ i ih =>
    rw [pow_succ',mul_assoc,hb.multiple hp,hb.multiple hp,← mul_assoc,← pow_succ',
      f.mul _ _ (hn.pow_left _),ih]
    ring
lemma Restored.recurrence (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hd : p ∣ N) (i : ℕ) :
    b (p^(i+2)) = (a p + β)*b (p^(i+1)) - (a p*β)*b (p^i) := by
  have he := hb.multiple hp (p^i)
  rw [← pow_succ',ramified_pow f hp hd] at he
  have hv := hb.multiple hp (p^(i+1))
  rw [← pow_succ',ramified_pow f hp hd] at hv
  rw [hv,pow_succ (a p) (i+1)]
  linear_combination -(a p)*he
lemma Restored.pair (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hd : p ∣ N) (i j : ℕ) :
    b (p^(i+1))*b (p^(j+1)) = b (p^(i+j+2)) + (a p*β)*b (p^i)*b (p^j) := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero,pow_zero,hb.one hp f,pow_one,hb.prime hp f,hb.recurrence hp f hd]
    ring
  | succ j ih =>
    rw [hb.recurrence hp f hd (j),show i+(j+1)+2 = (i+1)+j+2 by omega]
    linear_combination ih (i+1) - b (p^(j+1))*hb.recurrence hp f hd i
theorem Restored.product (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hd : p ∣ N) (i j : ℕ) :
    b (p^i)*b (p^j) = ∑ s ∈ range (min i j+1), (a p*β)^s * b (p^(i+j-2*s)) := by
  induction j generalizing i with
  | zero => simp [hb.one hp f]
  | succ j ih =>
    cases i with
    | zero => simp [hb.one hp f]
    | succ i =>
      rw [show min (i+1) (j+1) = min i j + 1 by omega,sum_range_succ',
        hb.pair hp f hd,show i+1+(j+1)-2*0 = i+j+2 by omega,pow_zero,one_mul,add_comm]
      refine congrArg (· + b (p^(i+j+2))) ?_
      rw [mul_assoc,ih,mul_sum]
      exact sum_congr rfl fun s _ => by rw [show i+1+(j+1)-2*(s+1) = i+j-2*s by omega,
        pow_succ',mul_assoc (a p*β)]
end GLPrime.Local
end
end
-- Local.Hecke
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {β : ℂ} {i l r s : ℕ}
lemma gcd_split (hm : p.Coprime m) (hn : p.Coprime n) (i j : ℕ) :
    Nat.gcd (p^i*m) (p^j*n) = p^(min i j) * Nat.gcd m n := by
  rcases le_total i j with h|h
  · rw [min_eq_left h,show p^j=p^i*p^(j-i) by rw [← pow_add,Nat.add_sub_of_le h],mul_assoc,Nat.gcd_mul_left,
      (hm.pow_left _).gcd_mul_left_cancel_right]
  rw [min_eq_right h,show p^i=p^j*p^(i-j) by rw [← pow_add,Nat.add_sub_of_le h],mul_assoc,
    Nat.gcd_mul_left,Nat.gcd_comm,(hn.pow_left _).gcd_mul_left_cancel_right,Nat.gcd_comm]
lemma split_sum (hp : p.Prime) (hm : p.Coprime m) (hn : p.Coprime n) (i j : ℕ)
    (g : ℕ → ℂ) :
    (∑ d ∈ (Nat.gcd (p^i*m) (p^j*n)).divisors, g d) =
      ∑ s ∈ range (min i j+1), ∑ r ∈ (m.gcd n).divisors, g (p^s*r) := by
  have hc := (hm.of_dvd_right (Nat.gcd_dvd_left m n)).pow_left (min i j)
  rw [gcd_split hm hn,hc.divisors_mul,sum_map]
  let f (d : ℕ × ℕ) := g (d.1*d.2)
  refine (sum_attach ((p^(min i j)).divisors ×ˢ (m.gcd n).divisors) f).trans ?_
  rw [sum_product,Nat.sum_divisors_prime_pow hp]
lemma quotient_split (hp : p.Prime) (hs : s ≤ min i j) (hr : r ∈ (m.gcd n).divisors) :
    (p^i*m*(p^j*n))/(p^s*r)^2 = p^(i+j-2*s)*(m*n/r^2) := by
  have hr' := (Nat.mem_divisors.mp hr).1
  have hh : r^2 ∣ m*n := by
    rw [sq]
    exact mul_dvd_mul (hr'.trans (Nat.gcd_dvd_left _ _)) (hr'.trans (Nat.gcd_dvd_right _ _))
  have h₁ := Nat.pos_of_mem_divisors hr
  have := hp.pos
  symm
  apply Nat.eq_div_of_mul_eq_right (by positivity)
  rw [mul_pow,← pow_mul,mul_mul_mul_comm,Nat.mul_div_cancel' hh,← pow_add,
    Nat.mul_comm s 2,Nat.add_sub_of_le (by omega),mul_mul_mul_comm (p^i) m,← pow_add]
lemma char_free (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hc : p.Coprime m) : χ m = ψ m := by
  by_cases ht : m.Coprime M
  · have hn : m.Coprime N := hN.symm ▸ hc.symm.mul_right ht
    rw [hχ]
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hMN hn.isCoprime
  have hn : ¬m.Coprime N := fun h => ht (h.of_dvd_right hMN)
  rw [MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp hn),
    MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp ht)]
theorem Restored.hecke (hb : Restored p a b β) (hp : p.Prime) (f : Form N k χ a)
    (hχ : χ = DirichletCharacter.changeLevel hMN ψ) (hN : N = p*M)
    (hβ : a p*β = ψ p * (p:ℂ)^(k-1)) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    b m * b n = ∑ r ∈ (m.gcd n).divisors, ψ r*(r:ℂ)^(k-1)*b (m*n/r^2) := by
  obtain ⟨i,u,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hu := hp.coprime_iff_not_dvd.mpr hu
  have hv := hp.coprime_iff_not_dvd.mpr hv
  have hd : p ∣ N := hN.symm ▸ dvd_mul_right _ _
  rw [hb.factor hp f hu,hb.factor hp f hv,mul_mul_mul_comm,hb.product hp f hd,
    f.hecke u v (Nat.pos_of_mul_pos_left hm) (Nat.pos_of_mul_pos_left hn),
    split_sum hp hu hv,sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have he := (Nat.mem_divisors.mp hr).1
  have he' : r^2 ∣ u*v := by
    rw [sq]
    exact mul_dvd_mul (he.trans (Nat.gcd_dvd_left _ _)) (he.trans (Nat.gcd_dvd_right _ _))
  have hc := hu.of_dvd_right (he.trans (Nat.gcd_dvd_left _ _))
  have hc' := (hu.mul_right hv).of_dvd_right (Nat.div_dvd_of_dvd he')
  rw [quotient_split hp (Nat.lt_succ_iff.mp (mem_range.mp hs)) hr,hb.factor hp f hc',
    hβ,char_free hχ hN hc]
  simp only [Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,mul_pow]
  ring
end GLPrime.Local
end
end
-- Local.Clean
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
variable {hMN : M ∣ N} {β : ℂ} {i l r s : ℕ}
open HolShift
lemma partner (a : ℕ → ℂ) (hp : p.Prime) (ψ : DirichletCharacter ℂ M)
    (ha : root k p < ‖a p‖) :
    ∃ β : ℂ, a p*β = ψ p*(p:ℂ)^(k-1) ∧ p*a p-β ≠ 0 := by
  have hr := root_pos k hp
  have h₀ := norm_pos_iff.mp (hr.trans ha)
  refine ⟨ψ p*(p:ℂ)^(k-1) / a p,mul_div_cancel₀ _ h₀,?_⟩
  intro he
  have hh := (eq_div_iff h₀).mp (sub_eq_zero.mp he)
  have hv := congrArg norm hh
  rw [norm_mul,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,← root_sq] at hv
  have hk := (mul_le_of_le_one_left (sq_nonneg (root k p)) (ψ.norm_le_one p))
  have hh' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  nlinarith [mul_le_mul_of_nonneg_right hh' (sq_nonneg ‖a p‖)]
variable [Fact p.Prime] {t v : ℤ}
def cleaned (p M k : ℕ) (a : ℕ → ℂ) (t : ℤ) (β : ℂ) (z : ℂ) :=
  enlarged p M k a t z / (p*a p-β)
lemma clean_rule (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*v-t*M=1) (β : ℂ) :
    Rule M k (neb ψ) (cleaned p M k a t β) := by
  intro u v W d hd hw z hz
  rw [cleaned,cleaned,enlarged_rule f hχ hN h _ _ _ _ hd hw z hz,mul_div_assoc]
lemma clean_moderate (f : Form N k χ a) (h : (p:ℤ)*v-t*M=1) (β : ℂ) :
    ∃ C, Moderate k C (cleaned p M k a t β) := by
  obtain ⟨_,hC⟩ := form_bound f
  obtain ⟨_,hA⟩ := sheet_moderate f h
  exact combo_moderate hC hA _ _
lemma clean_diff (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (h : (p:ℤ)*v-t*M=1) (ha : a p ≠ 0)
    (hβ : a p*β = ψ p*(p:ℂ)^(k-1)) (hc : p*a p-β ≠ 0) (hz : 0 < z.im) :
    cleaned p M k a t β z - β*cleaned p M k a t β (p*z) = series a z := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out (p:=p.Prime)).ne_zero
  have hv := trace_dilate f hχ hN h hz
  have he : ψ p * p^k = p*a p*β := by
    rw [mul_assoc,hβ,mul_left_comm,← pow_succ',Nat.sub_add_cancel (by have := f.weight;omega)]
  rw [he] at hv
  rw [cleaned,cleaned,← mul_div_assoc,← sub_div,div_eq_iff hc,enlarged]
  apply mul_left_cancel₀ (mul_ne_zero hp ha)
  linear_combination -hv
theorem produce (f : Form N k χ a) (hχ : χ = DirichletCharacter.changeLevel hMN ψ)
    (hN : N = p*M) (hpM : p.Coprime M) (ha : root k p < ‖a p‖) :
    ∃ b β, Form M k ψ b ∧ (∀ n : ℕ, ¬p ∣ n → b n = a n) ∧ a p+β = b p ∧ a p*β = ψ p * (p:ℂ)^(k-1) := by
  have hp := Fact.out (p:=p.Prime)
  have ha' := norm_pos_iff.mp ((root_pos k hp).trans ha)
  obtain ⟨β,hβ,hc⟩ := partner a hp ψ ha
  obtain ⟨t,v,h⟩ := special hpM
  obtain ⟨C,hC⟩ := clean_moderate f h β
  have hg := clean_rule f hχ hN h β
  obtain ⟨b,h₀,hb,he⟩ := q_expansion f.weight hC hg
  have hr : Restored p a b β := by
    refine recover f hb (fun z hz => ?_)
    rw [he z hz,he _ (dil_pos p hz)]
    exact clean_diff f hχ hN h ha' hβ hc hz
  refine ⟨b,β,⟨Nat.pos_of_dvd_of_pos hMN f.level,f.weight,h₀,hr.one hp f,hb,
    ⟨C,hC.pos,fun z hz => ?_⟩,?_,hr.hecke hp f hχ hN hβ⟩,fun n hn => hr.coprime hn,(hr.prime hp f).symm,hβ⟩
  · rw [he z hz]
    exact hC.growth _ hz
  intro u v W d hd hw z hz
  rw [he _ (raw_pos hd hz),he z hz]
  exact hg u v W d hd hw z hz
end GLPrime.Local
end
end
-- Local.Main
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift
theorem descend_large (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N)
    (ha : 1 < absolute k a p) :
    ∃ M : ℕ, M ∣ N ∧ p.Coprime M ∧ ∃ (ψ : DirichletCharacter ℂ M) (b : ℕ → ℂ) (β : ℂ),
      Form M k ψ b ∧ (∀ n : ℕ, ¬p ∣ n → b n = a n) ∧ a p + β = b p ∧
      a p * β = ψ p * (p:ℂ)^(k-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hr := root_pos k hp
  have ha' : root k p < ‖a p‖ := by
    rw [← abs_mul_root f.weight hp]
    exact lt_mul_of_one_lt_left hr ha
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    obtain ⟨M,hN⟩ := hd
    by_cases hc : χ.FactorsThrough M
    · obtain ⟨hMN,ψ,hχ⟩ := hc
      by_cases hm : p ∣ M
      · have ht : M < N := by
          have hu := Nat.pos_of_dvd_of_pos hMN f.level
          rw [hN]
          exact lt_mul_of_one_lt_left hu hp.one_lt
        have g := descend f hχ hN hm (norm_pos_iff.mp (hr.trans ha'))
        obtain ⟨Q,hQ,hu,h⟩ := ih M ht g hm
        exact ⟨Q,hQ.trans hMN,hu,h⟩
      have ht := hp.coprime_iff_not_dvd.mpr hm
      exact ⟨M,hMN,ht,ψ,produce f hχ hN ht ha'⟩
    exact (ha.ne' (primitive f hN hc)).elim
theorem GoodPrime.bad (h : GoodPrime) (f : Form N k χ a) (hp : p.Prime)
    (hd : p ∣ N) : absolute k a p ≤ 1 := by
  by_contra! ha
  obtain ⟨M,_,ht,ψ,b,β,g,_,he,hv⟩ := descend_large f hp hd ha
  have hr := h.roots g hp ht he hv
  rw [← abs_mul_root f.weight hp] at hr
  exact (lt_mul_of_one_lt_left (root_pos k hp) ha).ne hr.symm
theorem GoodPrime.local_bounds (h : GoodPrime) : LocalHyp := by
  intro N k χ a f p hp j
  by_cases hd : p ∣ N
  · exact ramified_local f hp hd (h.bad f hp hd) j
  exact h.powers f hp (hp.coprime_iff_not_dvd.mpr hd) j
end GLPrime.Local
end
end
-- PrimeMass.Fragment
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
def amount (S : Finset ℕ) := ∑ p ∈ S, log p
end GLPrime.Mass
end
end
-- PrimeMass.Discard
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
lemma saving (hδ : 0 < δ) (C : ℝ) (n : ℕ) :
    ∀ᶠ X : ℝ in atTop, C * log X ^ n ≤ X^δ := by
  have ha : 0 < |C|+1 := by positivity
  filter_upwards [eventually_gt_atTop 1,
    (isLittleO_log_rpow_rpow_atTop (n:ℝ) hδ).bound (one_div_pos.mpr ha)] with X hx hv
  have hx' := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  simp only [Real.rpow_natCast,Real.norm_of_nonneg (pow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _),one_div] at hv
  rw [inv_mul_eq_div,le_div_iff₀ ha] at hv
  exact (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C] : C ≤ |C|+1)
    (pow_nonneg hl.le n)).trans (by linarith only [hv])
end GLPrime.Mass
end
end
-- Rms.Minor
section
noncomputable section
open Finset Filter OGP.Grid OGP.Model MaassReduction HolShift
open scoped Real Classical ComplexConjugate
open Real (exp log)
namespace GLPrime.Circle
variable {p M : ℕ} {α X T : ℝ} {g : ℕ → ℂ}
structure Large (X : ℝ) : Prop where
  base : 2 ≤ X
  height : 200 ≤ log X
  window : log X ^ (24:ℕ) ≤ floorW X
  wide : floorW X ≤ ceilingZ X
  gap : ceilingZ X ^ (4:ℕ) < X
lemma large : ∀ᶠ X : ℝ in atTop, Large X := by
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 200,
    center_grow.eventually_ge_atTop 24,Edge.large_z] with X hx hl hy hw
  change 24 ≤ log (log X) at hy
  have hx₀ : 0 < X := by linarith
  have hl₀ : 0 < log X := by linarith
  refine ⟨hx,hl,?_,hw,?_⟩
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hl₀,floorW]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  · rw [ceilingZ,← Real.exp_nat_mul]
    refine lt_of_lt_of_eq (Real.exp_lt_exp.mpr ?_) (Real.exp_log hx₀)
    rw [← mul_div_assoc,div_lt_iff₀ (sq_pos_of_pos (by linarith : 0 < log (log X)))]
    push_cast
    nlinarith only [mul_lt_mul_of_pos_left (by nlinarith only [hy] :
      4 < log (log X) ^ 2) hl₀]
namespace Large
lemma pos (h : Large X) : 0 < X := by linarith [h.base]
lemma lp (h : Large X) : 0 < log X := by linarith [h.height]
lemma lo (h : Large X) : 1 ≤ log X := by linarith [h.height]
end Large
end GLPrime.Circle
end
end
-- AngleLaw.Statements
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {X : ℝ} {N p u : ℕ} {h : ℤ}
def valid (N : ℕ) (X : ℝ) (h : ℤ) := (good N X).filter fun p : ℕ => 0 < (p:ℤ)+h
def cap (X : ℝ) := exp (log X ^ (1/4:ℝ))
lemma mem_valid (hx : 0 ≤ X) :
    p ∈ valid N X h ↔ p.Prime ∧ ¬p ∣ N ∧ (p:ℝ) ≤ X ∧ 0 < (p:ℤ)+h := by
  rw [valid,mem_filter,mem_good hx]
  tauto
end GLPrime.Law
end
end
-- AngleLaw.Prime
section
noncomputable section
open Finset Filter OGP.Gain.Pairs GoldbachSubexp
open ArithmeticFunction (vonMangoldt_apply_prime vonMangoldt_nonneg)
open HolShift.Prime
open scoped Real Classical ArithmeticFunction
open Real (log exp)
namespace GLPrime.Law.AP
variable {q b p N H : ℕ} {S : Finset ℕ} {X Y : ℝ} {h : ℤ}
def line (S : Finset ℕ) (q b : ℕ) := S.filter (fun n => n % q=b)
def allLine (H q b : ℕ) := line (range (H+1)) q b
def density (q b : ℕ) : ℝ := if b.Coprime q then (q.totient:ℝ)⁻¹ else 0
def primary (q b : ℕ) (Y : ℝ) := Y*density q b
lemma density_nn (q b : ℕ) : 0 ≤ density q b := by unfold density; positivity
lemma density_le (hq : 0 < q) (b : ℕ) : density q b ≤ 1 := by
  unfold density
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.totient_pos.mpr hq)
  exact zero_le_one
lemma total_tail (hH : 16 ≤ H) :
    ∑ n ∈ range (H+1), (Λ n-mark n) ≤ 2*√H*log H^2 := by
  have ht := prime_tail (1 : DirichletCharacter ℂ 1) 0 hH
  simp only [twistedArchCoeff,GoldbachSmoothing.twistedCoefficient,Pi.mul_apply,
    tw,phase,DirichletCharacter.modOne_eq_one',Complex.ofReal_zero,zero_mul,one_mul,
    Complex.cpow_zero,mul_one,← real_pl] at ht
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← Real.sqrt_eq_rpow] at ht
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans ht
lemma prime_tail_on (hH : 16 ≤ H) (hs : S ⊆ range (H+1)) :
    |(∑ n ∈ S, mark n) - (∑ n ∈ S, Λ n)| ≤ 2*√H*log H^2 := by
  have hn (n : ℕ) : 0 ≤ Λ n-mark n := by
    unfold mark
    split
    next hp => rw [vonMangoldt_apply_prime hp,sub_self]
    rw [sub_zero]
    exact vonMangoldt_nonneg
  rw [abs_sub_comm,← sum_sub_distrib,abs_of_nonneg (sum_nonneg fun n _ => hn n)]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => hn n)).trans (total_tail hH)
lemma raw :
    ∃ C : ℝ, 0 < C ∧ ∀ H q b : ℕ, 16 ≤ H → 0 < q → b < q → b.Coprime q →
    |(∑ p ∈ allLine H q b, mark p) - primary q b H| ≤
      C*√H*(log (2*q*H))^2 := by
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError grh_goldbach
  refine ⟨2+C,by positivity,?_⟩
  intro H q b hH hq hb hc
  have h₁ := h q b H hq hc (by omega)
  rw [Nat.mod_eq_of_lt hb] at h₁
  have h₂ := prime_tail_on hH (show allLine H q b ⊆ range (H+1) from filter_subset _ _)
  have hv : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hw : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hl : log H^2 ≤ log (2*q*H)^2 := by
    apply pow_le_pow_left₀ (Real.log_nonneg hw) _ 2
    exact Real.log_le_log (by linarith) (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [primary,density,ite_eq_left hc,← div_eq_mul_inv,add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h₂.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))) h₁)
lemma included (hx : 0 ≤ Y) :
    line (valid N Y h) q b ⊆ allLine ⌊Y⌋₊ q b := by
  intro p hp
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have ht := ((mem_valid hx).mp hp).2.2.1
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ht)),hb⟩
lemma missing (hN : 0 < N) (hn : N ≤ √X) (hh : ↑h.natAbs ≤ √X) (hy : 0 ≤ Y)
    (hp : p ∈ allLine ⌊Y⌋₊ q b) (ha : p ∉ line (valid N Y h) q b) (hr : p.Prime) :
    (p:ℝ) ≤ √X := by
  by_contra! hs
  obtain ⟨hp,hb⟩ := mem_filter.mp hp
  have hv : (p:ℝ) ≤ Y := (Nat.le_floor_iff hy).mp (Nat.lt_succ_iff.mp (mem_range.mp hp))
  have ht : h.natAbs < p := Nat.cast_lt.mp (hh.trans_lt hs)
  have hw : ¬ p ∣ N := fun hd => hs.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hN hd)).trans hn)
  exact ha (mem_filter.mpr ⟨(mem_valid hy).mpr ⟨hr,hw,hv,by omega⟩,hb⟩)
lemma thin_count (hx : 1 ≤ X)
    (hs : ∀ n ∈ S, n.Prime → (n:ℝ) ≤ √X) :
    (∑ n ∈ S, mark n) ≤ √X * log X := by
  let T := S.filter Nat.Prime
  have he : (∑ n ∈ S, mark n) = ∑ n ∈ T, log n := by rw [sum_filter]; rfl
  have ht : T ⊆ Icc 1 ⌊√X⌋₊ := by
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor (hs n hn hp)⟩
  have hl : √X ≤ X := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  rw [he]
  refine (sum_le_card_nsmul _ _ (log X) ?_).trans ?_
  · intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact Real.log_le_log (Nat.cast_pos.mpr hp.pos) ((hs n hn hp).trans hl)
  rw [nsmul_eq_mul]
  have hc := card_le_card ht
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans
    (Nat.floor_le (Real.sqrt_nonneg X))) (Real.log_nonneg hx)
lemma drop_cost (hx : 1 ≤ X) (hN : 0 < N) (hn : N ≤ √X)
    (hh : ↑h.natAbs ≤ √X) (hy : 0 ≤ Y) (q b : ℕ) :
    |(∑ p ∈ line (valid N Y h) q b, log p) - ∑ n ∈ allLine ⌊Y⌋₊ q b, mark n| ≤
      √X*log X := by
  have he : (∑ p ∈ line (valid N Y h) q b, log p) =
      ∑ p ∈ line (valid N Y h) q b, mark p :=
    sum_congr rfl fun p hp => (ite_eq_left ((mem_valid hy).mp (mem_filter.mp hp).1).1).symm
  rw [he,abs_sub_comm,← sum_sdiff_eq_sub (included hy),abs_of_nonneg
    (sum_nonneg fun n _ => mark_nn n)]
  exact thin_count hx fun _ hp =>
    missing hN hn hh hy (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
end GLPrime.Law.AP
end
end
-- AngleLaw.Progressions
section
noncomputable section
open Finset Filter OGP.Gain.Pairs HolShift.Prime
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.AP
variable {N q H b : ℕ} {X Y C : ℝ} {h : ℤ}
lemma absorb : ∀ᶠ X : ℝ in atTop, √X * (log X)^4 ≤ X^(3/4:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),log_power_small (by norm_num : (0:ℝ)<1/4) 4]
    with X hx hl
  rw [Real.sqrt_eq_rpow,show (3:ℝ)/4 = 1/2+1/4 by norm_num,Real.rpow_add hx]
  exact mul_le_mul_of_nonneg_left hl (by positivity)
lemma not_unit (hx : 1 ≤ X) (hq : 0 < q) (hr : (q:ℝ) ≤ √X) (hc : ¬b.Coprime q) :
    |(∑ n ∈ allLine H q b, mark n) - primary q b H| ≤ √X * log X := by
  rw [primary,density,ite_eq_right hc,mul_zero,sub_zero,abs_of_nonneg
    (sum_nonneg fun n _ => mark_nn n)]
  apply thin_count hx
  intro n hn hp
  have hv : n ≡ b [MOD q] := by
    have he := (mem_filter.mp hn).2
    exact he.trans (Nat.mod_eq_of_lt (he ▸ Nat.mod_lt n hq)).symm
  have hd : n ∣ q := by
    by_contra h
    exact hc (hv.gcd_eq.symm.trans (hp.coprime_iff_not_dvd.mpr h))
  exact (Nat.cast_le.mpr (Nat.le_of_dvd hq hd)).trans hr
lemma short (hx : 1 ≤ X) (hs : 16 ≤ √X) (hH : H < 16) (hq : 0 < q) (b : ℕ) :
    |(∑ n ∈ allLine H q b, mark n) - primary q b H| ≤ √X * log X + √X := by
  have hh : (H:ℝ) ≤ √X := (by exact_mod_cast hH.le : (H:ℝ) ≤ 16).trans hs
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (sum_nonneg fun n _ => mark_nn n)]
    exact thin_count hx fun n hn _ => (Nat.cast_le.mpr (Nat.lt_succ_iff.mp
      (mem_range.mp (mem_filter.mp hn).1))).trans hh
  rw [primary,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (density_nn _ _))]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (density_le hq b)).trans hh
lemma big_log (hx : 2 ≤ X) (hH : 16 ≤ H) (hh : (H:ℝ) ≤ X)
    (hq : 0 < q) (hr : (q:ℝ) ≤ √X) :
    (log (2*q*H))^2 ≤ (3*log X)^2 := by
  have h₁ : 1 ≤ (H:ℝ) := by exact_mod_cast (by omega : 1 ≤ H)
  have h₂ : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hb : 1 ≤ 2*(q:ℝ)*H := one_le_mul_of_one_le_of_one_le (by linarith) h₁
  have hu : (q:ℝ) ≤ X := hr.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  refine pow_le_pow_left₀ (Real.log_nonneg hb) ?_ 2
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity)]
  linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hx,
    Real.log_le_log (by positivity) hu,Real.log_le_log (by positivity) hh]
lemma adjust (hq : 0 < q) (hy : 0 ≤ Y) (b : ℕ) :
    |primary q b ⌊Y⌋₊ - primary q b Y| ≤ 1 := by
  rw [primary,primary,← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le hy)),
    abs_of_nonneg (density_nn _ _)]
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (Nat.floor_le hy)) (density_le hq b)).trans
    (by linarith only [Nat.lt_floor_add_one Y])
lemma attend (hc : 0 < C) (hl : 9*C+10 ≤ log X) (hs : 16 ≤ √X) :
    √X*log X + (√X*log X + √X + C*√X*(3*log X)^2 + 1) ≤ √X*log X^4 := by
  have h₁ : 1 ≤ log X := by linarith
  have h₂ : log X ≤ log X ^ 2 := le_self_pow₀ h₁ (by decide)
  have hv : 2*log X + 2 + 9*C*log X^2 ≤ log X^4 := by
    have hm : 9*C+10 ≤ log X^2 := hl.trans h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hm (sq_nonneg (log X))]
  linarith only [hs,mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg X)]
theorem progressions :
    ∀ᶠ X : ℝ in atTop, ∀ (N : ℕ) (h : ℤ), 0 < N → (N:ℝ) ≤ √X → (h.natAbs:ℝ) ≤ √X →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ √X → ∀ b < q, ∀ Y : ℝ, 0 ≤ Y → Y ≤ X →
    |(∑ p ∈ line (valid N Y h) q b, log p) - primary q b Y| ≤ X^(3/4:ℝ) := by
  obtain ⟨C,hC,hu⟩ := raw
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_sqrt_atTop.eventually_ge_atTop 16,
    Real.tendsto_log_atTop.eventually_ge_atTop (9*C+10),absorb]
    with X hx hs hl ha N h hn hn' hh q hq hr b hb Y hy hy'
  have hx₁ : 1 ≤ X := by linarith
  have hx₂ := Real.log_nonneg hx₁
  have ht : |(∑ n ∈ allLine ⌊Y⌋₊ q b, mark n) - primary q b ⌊Y⌋₊| ≤
      √X*log X + √X + C*√X*(3*log X)^2 := by
    rcases lt_or_ge ⌊Y⌋₊ 16 with he|he
    · exact (short hx₁ hs he hq b).trans (le_add_of_nonneg_right (by positivity))
    by_cases hbc : b.Coprime q
    · have hv := (Nat.floor_le hy).trans hy'
      refine (hu _ q b he hq hb hbc).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hC.le)
        (big_log hx he hv hq hr) (sq_nonneg _) (by positivity)
    exact (not_unit hx₁ hq hr hbc).trans
      ((le_add_of_nonneg_right (Real.sqrt_nonneg X)).trans (le_add_of_nonneg_right (by positivity)))
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add (drop_cost hx₁ hn hn' hh hy q b)
    ((abs_sub_le _ _ _).trans (add_le_add ht (adjust hq hy b)))) ?_)
  exact (attend hC hl hs).trans ha
end GLPrime.Law.AP
end
end
-- PrimeMass.AP
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Plain
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open GLPrime.Law GLPrime.Law.AP
lemma valid_one (hy : 0 ≤ y) : p ∈ valid 1 y 0 ↔ p.Prime ∧ (p:ℝ) ≤ y := by
  rw [mem_valid hy]
  exact ⟨fun H => ⟨H.1,H.2.2.1⟩,fun H =>
    ⟨H.1,H.1.not_dvd_one,H.2,by simpa using H.1.pos⟩⟩
end GLPrime.Mass.Plain
end
end
-- PrimeMass.Compensate
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Abel
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain.Pairs
open HolShift
variable {H : ℕ} {F G : ℕ → ℝ} {α : ℝ}
def Error (G : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
    Prime.total G H ≤ C / (center H)^2 * Prime.theta H
def scale (n : ℕ) := 1 + unionMass plain (primes n)
def toll (n : ℕ) := 1 / (scale n)^2
lemma scale_ge (n : ℕ) : 1 ≤ scale n :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
lemma scale_pos (n : ℕ) : 0 < scale n := zero_lt_one.trans_le (scale_ge n)
lemma scale_mono : Monotone scale := by
  intro i j h
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (primes_mono (Nat.cast_le.mpr h))
    (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
lemma toll_desc : Antitone toll := by
  intro i j h
  exact one_div_le_one_div_of_le (pow_pos (scale_pos i) 2)
    (pow_le_pow_left₀ (scale_pos i).le (scale_mono h) 2)
lemma scale_step (n : ℕ) :
    scale (n+1) = scale n + Prime.price (n+1) * Prime.mark (n+1) := by
  simp only [scale,Prime.mass_eq,plain,mul_one]
  rw [sum_range_succ _ (n+1),add_assoc]
lemma toll_bound (H : ℕ) :
    unionMass toll (primes H) ≤ 1 - 1/scale H := by
  induction H with
  | zero => simp [scale,primes,unionMass]
  | succ n ih =>
    have ht : 1/scale (n+1) + Prime.price (n+1) * (Prime.mark (n+1) * toll (n+1)) ≤
        1/scale n := by
      have hv : Prime.price (n+1) * Prime.mark (n+1) = scale (n+1) - scale n := by
        linarith only [scale_step n]
      rw [← mul_assoc,hv,toll]
      have h₁ := scale_pos n
      have h₂ := scale_pos (n+1)
      field_simp
      nlinarith [sq_nonneg (scale n-scale (n+1))]
    rw [Prime.mass_eq] at ih ⊢
    rw [sum_range_succ _ (n+1)]
    linarith only [ih,ht]
lemma toll_mass :
    ∀ᶠ H : ℕ in atTop, 1 / (center H)^2 * Prime.theta H ≤ 4 * Prime.total toll H := by
  obtain ⟨C,_,hc⟩ := plain_mertens
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,centers.eventually_ge_atTop (C+1),
    centers.eventually_gt_atTop 0] with H hh hy hy'
  have ht : scale H ≤ 2 * center H := by
    rw [scale]
    linarith only [(abs_le.mp hh).2,hy]
  have hu : 1/(center H)^2 ≤ 4*toll H := by
    have hp := scale_pos H
    rw [toll,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le ht 2]
  rw [Prime.theta,Prime.total,Prime.total,mul_sum,mul_sum]
  refine sum_le_sum fun p H' => ?_
  rw [plain,mul_one,mul_comm _ (Prime.mark p),mul_left_comm 4]
  exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_left
    (toll_desc (Nat.lt_succ_iff.mp (mem_range.mp H'))) (by norm_num))) (Prime.mark_nn p)
lemma Error.bounded (h : Error G) :
    ∃ K : ℝ, ∀ᶠ y : ℝ in atTop, unionMass G (primes y) ≤ K := by
  obtain ⟨C,hC,hc⟩ := h
  have hh : ∀ᶠ H : ℕ in atTop, Prime.total (fun p => G p - (C*4)*toll p) H ≤ 0 := by
    filter_upwards [hc,toll_mass] with H hg ht
    rw [Prime.total]
    simp_rw [mul_sub,mul_left_comm (Prime.mark _) (C*4),sum_sub_distrib,← mul_sum]
    apply sub_nonpos.mpr
    change Prime.total G H ≤ C*4*Prime.total toll H
    refine hg.trans ?_
    rw [mul_assoc,← mul_assoc,show C/(center H)^2 = C*(1/(center H)^2) by ring,
      mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ht hC.le
  obtain ⟨K,hk⟩ := Prime.abel hh
  refine ⟨K+C*4,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually hk] with y hy
  have hv := toll_bound ⌊y⌋₊
  have ht : unionMass toll (primes ⌊y⌋₊) ≤ 1 :=
    hv.trans (sub_le_self _ (one_div_pos.mpr (scale_pos _)).le)
  have he : primes (⌊y⌋₊:ℝ) = primes y := by simp [primes]
  simp only [unionMass,sub_div,mul_div_assoc,sum_sub_distrib,← mul_sum] at hy
  rw [← he,unionMass]
  unfold unionMass at ht
  linarith only [hy,mul_le_mul_of_nonneg_left ht hC.le]
end GLPrime.Mass.Abel
end
end
-- PrimeMass.Few
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Abel
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain OGP.Gain.Pairs
open HolShift
variable {H : ℕ} {F G : ℕ → ℝ} {α c ε : ℝ}
def bad (σ : ℕ → Prop) (F : ℕ → ℝ) (c : ℝ) (p : ℕ) : ℝ :=
  if σ p ∧ F p < c then 1 else 0
def Few (σ : ℕ → Prop) (F : ℕ → ℝ) :=
  ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ H : ℕ in atTop,
    Prime.total (bad σ F c) H ≤ α * Prime.theta H
end GLPrime.Mass.Abel
end
end
-- PrimeMass.Costs
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Layer
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Gain OGP.Gain.Pairs HolShift
variable {H m : ℕ} {θ : ℕ → ℝ} {t : ℝ}
def cutoff (H : ℕ) := ⌊center H ^ 2⌋₊
lemma cutoff_size : ∀ᶠ H : ℕ in atTop,
    0 < center H ∧ 2 ≤ cutoff H ∧ center H ^ 2 ≤ 2 * cutoff H := by
  filter_upwards [centers.eventually_ge_atTop 2] with H h
  have hh : (2:ℝ) ≤ center H ^ 2 := by nlinarith
  have hm : 2 ≤ cutoff H := Nat.le_floor (by push_cast;exact hh)
  exact ⟨by linarith,hm,by
    unfold cutoff
    linarith [Nat.lt_floor_add_one (center H ^ 2)]⟩
lemma absorb_const (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ H : ℕ in atTop, (cutoff H:ℝ)*A ≤ Prime.theta H := by
  filter_upwards [logs.eventually (saving one_pos 1 2),
    tendsto_natCast_atTop_atTop.eventually (saving one_pos (2*A) 1),
    Prime.pnt (by norm_num : (0:ℝ) < 1/2)] with H ht h hp
  rw [Real.rpow_one,one_mul] at ht
  rw [Real.rpow_one,pow_one] at h
  have hg : (cutoff H:ℝ) ≤ center H ^ 2 := Nat.floor_le (sq_nonneg _)
  have hh : center H ^ 2 ≤ log H := ht
  linarith only [mul_le_mul_of_nonneg_right (hg.trans hh) ha,h,(abs_le.mp hp).1]
end GLPrime.Mass.Layer
end
end
-- PrimeMass.Rate
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Layer
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP.Model OGP.Gain.Pairs HolShift
variable {k H : ℕ} {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {a : ℕ → ℂ}
  {χ : DirichletCharacter ℂ N} {F : ℕ → ℝ}
def mu := 8/(3*π)
lemma mu_pos : 0 < mu := by unfold mu; positivity
end GLPrime.Mass.Layer
end
end
-- PrimeMass.Quadratic
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
structure Quad (f : ℕ) where
  pos : 0 < f
  six : 6 ∣ f
  ψ : DirichletCharacter ℂ f
  nontrivial : ψ ≠ 1
  order : ψ^2 = 1
namespace Quad
variable (Q : Quad f)
def label (n : ℕ) : ℕ := if n.Coprime f then (if Q.ψ n = 1 then 1 else 3) else 0
def classes (a : ℕ) := (range f).filter fun b => Q.label b = a
lemma dichotomy {n : ℕ} (hn : n.Coprime f) : Q.ψ n = 1 ∨ Q.ψ n = -1 := by
  have hu := (ZMod.isUnit_iff_coprime n f).mpr hn
  refine sq_eq_one_iff.mp ?_
  rw [← Q.ψ.pow_apply' (by decide : (2:ℕ) ≠ 0),Q.order,MulChar.one_apply hu]
include Q in
lemma free {p : ℕ} (hp : p.Prime) (hd : p.Coprime f) : 5 ≤ p := by
  by_contra! hh
  have hv : p ∣ 6 := by interval_cases p <;> first | decide | exact absurd hp (by decide)
  exact hp.coprime_iff_not_dvd.mp hd (dvd_trans hv Q.six)
lemma min_eq {p : ℕ} (hp : p.Prime) : min p (Q.label p) = Q.label p := by
  apply min_eq_right
  unfold label
  by_cases hd : p.Coprime f
  · have := Q.free hp hd
    rw [ite_eq_left hd]
    split <;> omega
  · rw [ite_eq_right hd];omega
lemma label_mod (n : ℕ) : Q.label (n % f) = Q.label n := by
  have he : (n % f : ℕ).Coprime f ↔ n.Coprime f := by
    unfold Nat.Coprime
    rw [show (n % f : ℕ).gcd f = n.gcd f from (Nat.gcd_rec f n).symm.trans (Nat.gcd_comm f n)]
  have hv : ((n % f:ℕ):ZMod f) = n := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod _ _)
  simp only [label,he,hv]
lemma class_mem {a b : ℕ} (ha : a = 1 ∨ a = 3) (hb : b ∈ Q.classes a) :
    b < f ∧ b.Coprime f := by
  obtain ⟨ht,hh⟩ := mem_filter.mp hb
  refine ⟨mem_range.mp ht,?_⟩
  by_contra hn
  simp [label,hn] at hh
  omega
lemma sum_zero : (∑ b ∈ range f, (Q.ψ b).re) = 0 := by
  let _ : NeZero f := ⟨Q.pos.ne'⟩
  have he : (∑ b ∈ range f, Q.ψ b) = ∑ x : ZMod f, Q.ψ x := by
    refine Finset.sum_nbij' (fun b => (b : ZMod f)) (fun x => x.val)
      ?_ ?_ ?_ ?_ ?_
    · intro _ _; simp
    · intro x _; simp [ZMod.val_lt]
    · intro b hb; exact ZMod.val_natCast_of_lt (mem_range.mp hb)
    · intro x _; simp
    · intro _ _; rfl
  rw [← Complex.re_sum,he,MulChar.sum_eq_zero_of_ne_one Q.nontrivial,Complex.zero_re]
lemma class_card {a : ℕ} (ha : a = 1 ∨ a = 3) : (Q.classes a).card * (2:ℝ) = f.totient := by
  let s : ℝ := if a = 1 then 1 else -1
  have he (b : ℕ) : (if Q.label b = a then (2:ℝ) else 0) =
      (if f.Coprime b then 1 else 0) + s*(Q.ψ b).re := by
    by_cases hd : b.Coprime f
    · rw [ite_eq_left hd.symm,label,ite_eq_left hd]
      rcases Q.dichotomy hd with h|h <;> rcases ha with rfl|rfl <;> norm_num [s,h]
    have hv : Q.ψ b = 0 := Q.ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime b f).mp hd)
    have ht : ¬ f.Coprime b := mt Nat.Coprime.symm hd
    rcases ha with rfl|rfl <;> norm_num [label,hd,hv,ht]
  have hg := sum_congr (s₁ := range f) rfl fun b _ => he b
  rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum,Q.sum_zero,mul_zero, add_zero,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hg
  exact hg
end Quad
end GLPrime.Mass
end
end
-- PrimeMass.ClassAP
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open GLPrime.Law GLPrime.Law.AP
variable (Q : Quad f)
lemma decompose (N a : ℕ) :
    (∑ p ∈ (Icc 2 N).filter (fun p => p.Prime ∧ min p (Q.label p) = a), log p) =
    ∑ b ∈ Q.classes a, amount (line (valid 1 N 0) f b) := by
  have hv : valid 1 N 0 = (Icc 2 N).filter Nat.Prime := by
    ext p
    rw [Plain.valid_one (Nat.cast_nonneg _),mem_filter,mem_Icc,Nat.cast_le]
    exact ⟨fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩, fun h => ⟨h.2,h.1.2⟩⟩
  rw [hv]
  simp only [amount,line,filter_filter,sum_filter]
  rw [sum_comm (s := Q.classes a)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases he : Q.label p = a
    · have hm : p % f ∈ Q.classes a :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ Q.pos),(Q.label_mod p).trans he⟩
      rw [sum_eq_single_of_mem (p % f) hm]
      · rw [Q.min_eq hp];simp [hp,he]
      · intro b _ hb
        simp [hb.symm]
    · rw [ite_eq_right (by simp [hp,Q.min_eq hp,he])]
      symm
      refine sum_eq_zero fun b hb => ite_eq_right ?_
      rintro ⟨_,rfl⟩
      exact he ((Q.label_mod p).symm.trans (mem_filter.mp hb).2)
  · simp [hp]
lemma theta_error {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      |(∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (Q.label p) = a), log p) -
        n/2| ≤ B * (n:ℝ)^(3/4:ℝ) := by
  have ht : (0:ℝ) < f.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr Q.pos)
  have hc := Q.class_card ha
  have hp : (0:ℝ) < (Q.classes a).card := by linarith
  refine ⟨(Q.classes a).card,hp,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually progressions,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (f:ℝ)]
    with n hh hf
  have hf' : (f:ℝ) ≤ √(n:ℝ) := hf
  have h1 : (1:ℝ) ≤ f := by exact_mod_cast Q.pos
  have hs : (n:ℝ)/2 = ∑ _b ∈ Q.classes a, (n:ℝ)/f.totient := by
    rw [sum_const,nsmul_eq_mul,← hc]
    field_simp
  rw [Q.decompose,hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨hb',hc'⟩ := Q.class_mem ha hb
  simpa only [amount,primary,density,ite_eq_left hc',div_eq_mul_inv] using
    hh 1 0 one_pos (by simpa only [Nat.cast_one] using h1.trans hf') (by simp)
      f Q.pos hf' b hb' n (Nat.cast_nonneg _) le_rfl
end GLPrime.Mass.Quad
end
end
-- PrimeMass.Colour
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass.Quad
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
variable (Q : Quad f)
def sigma (p : ℕ) := Q.label p = 1
end GLPrime.Mass.Quad
end
end
-- PrimeMass.Multiplication
section
noncomputable section
open Finset Filter
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Mass
variable {X x y z R B C E : ℝ} {M N n q a b p d r : ℕ} {P D : Finset ℕ}
variable {β δ η θ A Y w : ℝ} {f v i : ℕ} {σ : ℕ → Prop} {T : ℕ → ℝ}
open OGP OGP.Gain.Pairs OGP.Model HolShift
variable {k : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
def Quad.Supports (Q : Quad f) (a : ℕ → ℂ) :=
  ∃ M : ℕ, ∀ p, M < p → p.Prime → ¬ Q.sigma p → a p = 0
lemma supports (hc : HasCM a) : ∃ f, ∃ Q : Quad f, Q.Supports a := by
  obtain ⟨q,hq,ψ,hψ,h₂,M,ht⟩ := hc
  have hf : 0 < 6*q := by omega
  let _ : NeZero (6*q) := ⟨hf.ne'⟩
  have hd : q ∣ 6*q := dvd_mul_left _ _
  let ψ' := DirichletCharacter.changeLevel hd ψ
  have h₁ : ψ' ≠ 1 := mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp hψ
  have h₃ : ψ'^2 = 1 := by
    unfold ψ'
    rw [← map_pow,h₂,map_one]
  let Q : Quad (6*q) := ⟨hf,dvd_mul_right _ _,ψ',h₁,h₃⟩
  refine ⟨_,Q,max M (6*q),?_⟩
  intro p hp hp' hs
  have hu := hp'.coprime_iff_not_dvd.mpr (fun h =>
    (Nat.le_of_dvd hf h).not_gt ((le_max_right _ _).trans_lt hp))
  have he : Q.ψ p = ψ p := by
    simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hu.isCoprime
  have hn : ψ p ≠ 1 := by
    intro h
    apply hs
    unfold Quad.sigma Quad.label
    rw [ite_eq_left hu,he,ite_eq_left h]
  by_contra h
  have hh := ht p ((le_max_left _ _).trans hp.le) hp'
  exact hn (mul_left_cancel₀ h (hh.trans (mul_one (a p)).symm))
def CMInput : Prop := ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
  Form N k χ a → ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a →
    Abel.Error (fun p => 2/π * plain p - absolute k a p) ∧
    Abel.Error (fun p => absolute k a p - 2/π * plain p) ∧
    Abel.Few Q.sigma (absolute k a)
theorem CMInput.primes (h : CMInput) : CMPrime := by
  intro N k χ a hf hc δ hd
  obtain ⟨f,Q,hq⟩ := supports hc
  obtain ⟨K,hK⟩ := (h _ _ _ _ hf _ Q hq).2.1.bounded
  obtain ⟨C,_,hC⟩ := plain_mertens
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hK.and hC),
    OGP.Model.center_top hd ((2/π)*C + K)] with H hh hs
  obtain ⟨hk,hc⟩ := hh
  simp only [unionMass,sub_div,mul_div_assoc,sum_sub_distrib,← mul_sum] at hk
  unfold unionMass at hc ⊢
  linarith only [hk,hs,mul_le_mul_of_nonneg_left (abs_le.mp hc).2
    (by positivity : 0 ≤ 2/π)]
end GLPrime.Mass
end
end
-- Registry.PowerSums
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
variable {wgt : ℂ → ℂ}
def peak (z x : ℂ) := (1+x/z)/2
lemma peak_self (hz : z ≠ 0) : peak z z = 1 := by
  rw [peak,div_self hz]
  norm_num
lemma peak_other (hz : z ≠ 0) (hx : ‖x‖ ≤ ‖z‖) (he : x ≠ z) :
    ‖peak z x‖ < 1 := by
  have ht : ‖x/z‖ ≤ 1 := by rw [norm_div];exact (div_le_one (norm_pos_iff.mpr hz)).mpr hx
  have hu : 0 < ‖1-x/z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (Ne.symm fun h => he ((div_eq_one_iff_eq hz).mp h)))
  have hw := parallelogram_law_with_norm ℝ 1 (x/z)
  rw [norm_one] at hw
  rw [peak,norm_div,Complex.norm_ofNat,div_lt_iff₀ (by norm_num : (0:ℝ)<2)]
  nlinarith [norm_nonneg (x/z)]
lemma maximal (hs : Summable wgt)
    (hd : ∀ x, wgt x ≠ 0 → ‖wgt x‖ = ‖x‖^3)
    (hx : wgt x ≠ 0) :
    ∃ z, wgt z ≠ 0 ∧ z ≠ 0 ∧ ∀ y, wgt y ≠ 0 → ‖y‖ ≤ ‖z‖ := by
  have h := hs.norm.tendsto_cofinite_zero.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))
  have hu : {y | ¬ ‖wgt y‖ < ‖wgt x‖}.Finite := h
  let s := hu.toFinset
  have hm : x ∈ s := by simp [s]
  obtain ⟨z,hz,hg⟩ := s.exists_max_image (fun y => ‖wgt y‖) ⟨x,hm⟩
  have ht := (norm_pos_iff.mpr hx).trans_le (hg _ hm)
  have hk := norm_pos_iff.mp ht
  have hl : z ≠ 0 := by
    intro he
    rw [hd _ hk,he,norm_zero] at ht
    norm_num at ht
  refine ⟨z,hk,hl,fun y hy => ?_⟩
  have hm' : ‖wgt y‖ ≤ ‖wgt z‖ := by
    by_cases ha : ‖wgt y‖ < ‖wgt x‖
    · exact ha.le.trans (hg _ hm)
    exact hg y (hu.mem_toFinset.mpr ha)
  rw [hd _ hy,hd _ hk] at hm'
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hm'
lemma peak_sum (h : ∀ j : ℕ, HasSum (fun x => wgt x*x^j) 0) (z : ℂ) (n j : ℕ) :
    HasSum (fun x => wgt x*x^j * peak z x ^ n) 0 := by
  induction n generalizing j with
  | zero => simpa using h j
  | succ n ih =>
    have ha := ((ih j).add ((ih (j+1)).div_const z)).div_const 2
    simp only [zero_div,add_zero] at ha
    refine ha.congr_fun fun x => ?_
    dsimp only [peak]
    rw [pow_succ,pow_succ]
    ring
theorem vanish (h : ∀ j : ℕ, HasSum (fun x => wgt x*x^j) 0)
    (hd : ∀ x, wgt x ≠ 0 → ‖wgt x‖ = ‖x‖^3) (x : ℂ) : wgt x = 0 := by
  have hs : Summable wgt := by simpa using (h 0).summable
  by_contra hx
  obtain ⟨z,ht,hz,hg⟩ := maximal hs hd hx
  let f (n : ℕ) (y : ℂ) := wgt y * peak z y ^ n
  let g (y : ℂ) := if z = y then wgt z else 0
  have hh (y : ℂ) : Tendsto (fun n => f n y) atTop (𝓝 (g y)) := by
    by_cases he : z = y
    · subst y; simp [f,g,peak_self hz]
    by_cases hy : wgt y = 0
    · simp [f,g,he,hy]
    have ha := peak_other hz (hg _ hy) (Ne.symm he)
    simpa [g,he] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ha).const_mul (wgt y)
  have hi (n : ℕ) (y : ℂ) : ‖f n y‖ ≤ ‖wgt y‖ := by
    by_cases he : y = z
    · simp [f,he,peak_self hz]
    by_cases hy : wgt y = 0
    · simp [f,hy]
    unfold f
    rw [norm_mul,norm_pow]
    apply mul_le_of_le_one_right (by positivity)
    exact pow_le_one₀ (norm_nonneg _) (peak_other hz (hg _ hy) he).le
  have hu := tendsto_tsum_of_dominated_convergence hs.norm hh (Eventually.of_forall hi)
  have he (n : ℕ) : ∑' y, f n y = 0 := by simpa [f] using (peak_sum h z n 0).tsum_eq
  simp_rw [he] at hu
  have ht' := tendsto_nhds_unique hu tendsto_const_nhds
  exact ht (by simpa [g] using ht')
variable {ι κ : Type*} {f : ι → ℂ} {g : κ → ℂ}
def mass (f : ι → ℂ) (x : ℂ) := if x ∈ Set.range f then x^3 else 0
lemma mass_sum (hf : Function.Injective f) (j : ℕ)
    (h : HasSum (fun i => f i ^ (3+j)) z) : HasSum (fun x => mass f x*x^j) z := by
  apply (hf.hasSum_iff (by intro x hx;simp only [mass,ite_eq_right hx,zero_mul])).mp
  simp only [Function.comp_def,mass,Set.mem_range_self,ite_true,← pow_add]
  exact h
theorem matching (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ j : ℕ, ∃ z : ℂ, HasSum (fun i => f i ^ (3+j)) z ∧
      HasSum (fun i => g i ^ (3+j)) z)
    (i : ι) (hi : f i ≠ 0) : ∃ k, g k = f i := by
  let u (x : ℂ) := mass f x - mass g x
  have hs (j : ℕ) : HasSum (fun x => u x * x^j) 0 := by
    obtain ⟨z,h₁,h₂⟩ := h j
    simpa only [u,sub_mul,sub_self] using (mass_sum hf j h₁).sub (mass_sum hg j h₂)
  have ht (x : ℂ) : u x ≠ 0 → ‖u x‖ = ‖x‖^3 := by
    by_cases h₁ : x ∈ Set.range f <;> by_cases h₂ : x ∈ Set.range g <;>
      simp only [u,mass,h₁,h₂,ite_true,ite_false] <;> simp [norm_pow]
  by_contra hn
  have hv := vanish hs ht (f i)
  have hh : f i ∉ Set.range g := hn
  simp only [u,mass,Set.mem_range_self,ite_true,ite_eq_right hh,sub_zero] at hv
  exact pow_ne_zero _ hi hv
end GLPrime.Registry
end
end
-- Line.Disk
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
def point (x t : ℝ) : ℂ := ⟨x,t⟩
def anchor (t : ℝ) := point (5/4) t
lemma point_eq (x t : ℝ) : point x t = (x:ℂ)+t*I := by apply Complex.ext <;> simp [point]
lemma point_sub (x y t : ℝ) : point x t - point y t = (↑(x-y):ℂ) := by
  apply Complex.ext <;> simp [point]
lemma outer_mem (h₁ : 19/20 ≤ σ) (h₂ : σ ≤ 5/4) (t : ℝ) :
    point σ t ∈ closedBall (anchor t) (83/100*(2/5)) := by
  rw [mem_closedBall_iff_norm,anchor,point_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  linarith
structure Disk (F : ℂ → ℂ) (t B : ℝ) : Prop where
  size : 1 ≤ B
  analytic : AnalyticOnNhd ℂ F (closedBall (anchor t) (2/5))
  free : ∀ z : ℂ, 1 < z.re → F z ≠ 0
  bound : ∀ z ∈ closedBall (anchor t) (2/5), ‖F z‖ ≤ Real.exp B * ‖F (anchor t)‖
lemma Disk.base (h : Disk F t B) : F (anchor t) ≠ 0 :=
  h.free _ (by norm_num [anchor,point])
lemma Disk.order (h : Disk F t B) (hz : z ∈ closedBall (anchor t) (2/5)) (he : F z = 0) :
    1 ≤ analyticOrderNatAt F z := by
  have hc : anchor t ∈ closedBall (anchor t) (2/5) := mem_closedBall_self (by norm_num)
  have ht : analyticOrderAt F (anchor t) ≠ ⊤ := by
    rw [(h.analytic _ hc).analyticOrderAt_eq_zero.mpr h.base]
    exact ENat.zero_ne_top
  have hh := h.analytic.analyticOrderAt_ne_top_of_isPreconnected
    (convex_closedBall _ _).isPreconnected hc hz ht
  apply Nat.pos_of_ne_zero
  intro hs
  apply (h.analytic _ hz).analyticOrderAt_ne_zero.mpr he
  rw [← Nat.cast_analyticOrderNatAt hh,hs,Nat.cast_zero]
lemma Disk.fraction (h : Disk F t B) :
    ∃ Z : Finset ℂ,
      (∀ z, z ∈ Z ↔ z ∈ closedBall (anchor t) (22/25*(2/5)) ∧ F z = 0) ∧
      (∑ z ∈ Z, (analyticOrderNatAt F z:ℝ)) ≤ B / Real.log (12/11) ∧
      ∀ s ∈ closedBall (anchor t) (83/100*(2/5)), F s ≠ 0 →
        ‖logDeriv F s - ∑ z ∈ Z, (analyticOrderNatAt F z:ℂ)/(s-z)‖ ≤ 325500 * B := by
  have hb : 2 ≤ Real.exp B := le_trans (by linarith [h.size] : 2 ≤ B+1)
    (Real.add_one_le_exp B)
  obtain ⟨Z,hZ,hc,he⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
    (by norm_num : (0:ℝ)<2/5) h.analytic h.base hb
    (fun z hz => h.bound z (closedBall_subset_closedBall (by norm_num :
      (24:ℝ)/25*(2/5) ≤ 2/5) hz))
  rw [Real.log_exp] at hc
  simp only [Real.log_exp,show (130200:ℝ)/(2/5)=325500 by norm_num] at he
  exact ⟨Z,fun z => by rw [← Finset.mem_coe,hZ]; rfl,hc,he⟩
lemma re_nn (h : Disk F t B) (hs : 1 < s.re) (he : F z = 0) :
    0 ≤ ((analyticOrderNatAt F z:ℂ)/(s-z)).re := by
  have hz : z.re ≤ 1 := le_of_not_gt fun h' => h.free z h' he
  rw [Complex.div_re,Complex.natCast_re,Complex.natCast_im,zero_mul,zero_div, add_zero,Complex.sub_re]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hz.trans hs.le)))
    (normSq_nonneg _)
lemma Disk.penalty (h : Disk F t B) (hσ : 1 < σ) (hσ' : σ ≤ 5/4)
    {Z : Finset ℂ} (hz : ∀ z ∈ Z, F z = 0 ∧ z ∈ closedBall (anchor t) (22/25*(2/5))) :
    (∑ z ∈ Z, ((analyticOrderNatAt F z:ℂ)/(point σ t-z)).re)
      - (logDeriv F (point σ t)).re ≤ 325500 * B := by
  obtain ⟨S,hS,_,he⟩ := h.fraction
  have hs : Z ⊆ S := fun z H => (hS z).mpr (hz z H).symm
  have hr : 1 < (point σ t).re := hσ
  have ha := he _ (outer_mem (by linarith) hσ' t) (h.free _ hr)
  have hv := (neg_le_abs ((logDeriv F (point σ t) - ∑ z ∈ S,
    (analyticOrderNatAt F z:ℂ)/(point σ t-z)).re)).trans
    ((abs_re_le_norm _).trans ha)
  rw [Complex.sub_re,Complex.re_sum,neg_sub] at hv
  exact le_trans (sub_le_sub (show
    (∑ z ∈ Z, ((analyticOrderNatAt F z:ℂ)/(point σ t-z)).re) ≤
      ∑ z ∈ S, ((analyticOrderNatAt F z:ℂ)/(point σ t-z)).re from
    sum_le_sum_of_subset_of_nonneg hs fun z H _ => re_nn h hr ((hS z).mp H).2) le_rfl) hv
lemma Disk.upper (h : Disk F t B) (hσ : 1 < σ) (hσ' : σ ≤ 5/4) :
    -(logDeriv F (point σ t)).re ≤ 325500 * B := by
  simpa only [sum_empty,zero_sub] using h.penalty (Z:=∅) hσ hσ' (by simp)
end GLPrime.Line
end
end
-- Line.Separation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
def test (δ : ℝ) := 1+20*δ
lemma test_gt (h : 0 < δ) : 1 < test δ := by unfold test;linarith
lemma test_le (h : δ ≤ 1/100) : test δ ≤ 5/4 := by unfold test;linarith
lemma Disk.no_zero (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (ht : δ*B ≤ 1/100000000)
    (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ)) (hx : 1-2*δ ≤ x) :
    F (point x t) ≠ 0 := by
  intro hz
  have hle : x ≤ 1 := le_of_not_gt fun h' => h.free _ h' hz
  have hz' : point x t ∈ closedBall (anchor t) (22/25*(2/5)) :=
    closedBall_subset_closedBall (by norm_num : (83:ℝ)/100*(2/5) ≤ 22/25*(2/5))
      (outer_mem (by linarith) (by linarith) _)
  have hp := h.penalty (test_gt hd) (test_le hd') (Z:={point x t})
    (by intro z H;rw [mem_singleton.mp H];exact ⟨hz,hz'⟩)
  have hn : (1:ℝ) ≤ analyticOrderNatAt F (point x t) :=
    by exact_mod_cast h.order (closedBall_subset_closedBall (by norm_num :
      (22:ℝ)/25*(2/5) ≤ 2/5) hz') hz
  rw [sum_singleton,point_sub,Complex.div_ofReal_re,Complex.natCast_re] at hp
  have hm : 1/(22*δ) ≤ analyticOrderNatAt F (point x t)/(test δ-x:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by unfold test;linarith)]
    unfold test
    nlinarith
  have hh : 1/(22*δ) ≤ 1/(25*δ)+325500*B := by linarith only [hm,hc,hp]
  field_simp at hh
  nlinarith only [hh,ht]
lemma Disk.sep (h : Disk F t B) (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hc : ∀ y : ℝ, |y-t| ≤ 1 → ∀ x : ℝ, 1-2*δ ≤ x → F (point x y) ≠ 0)
    (hσ : 1-δ ≤ σ) (hσ' : σ ≤ 5/4) :
    F (point σ t) ≠ 0 ∧ ‖logDeriv F (point σ t)‖ ≤ 326000*B/δ := by
  have hn := hc t (by simp) σ (by linarith)
  refine ⟨hn,?_⟩
  obtain ⟨Z,hZ,hm,he⟩ := h.fraction
  have hb := he _ (outer_mem (by linarith) hσ' t) hn
  have hu : (∑ z ∈ Z, (analyticOrderNatAt F z:ℝ)) ≤ 12*B := by
    have hp := Real.log_pos (by norm_num : (1:ℝ) < 12/11)
    refine hm.trans ((div_le_iff₀ hp).mpr ?_)
    rw [mul_comm (12:ℝ),mul_assoc]
    exact le_mul_of_one_le_right (by linarith [h.size]) (by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 12/11)])
  have ht (z) (H : z ∈ Z) : δ ≤ ‖point σ t-z‖ := by
    by_contra! hl
    have h₁ := (abs_re_le_norm _).trans_lt hl
    have h₂ := (abs_im_le_norm _).trans_lt hl
    rw [Complex.sub_re] at h₁
    rw [Complex.sub_im] at h₂
    change |σ-z.re| < δ at h₁
    change |t-z.im| < δ at h₂
    exact hc z.im (by rw [abs_sub_comm];linarith) z.re
      (by linarith only [hσ,(abs_lt.mp h₁).2]) ((hZ z).mp H).2
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hb ((norm_sum_le _ _).trans ?_)).trans
    (show 325500*B+12*B/δ ≤ 326000*B/δ from ?_))
  · refine le_trans ?_ (div_le_div_of_nonneg_right hu hd.le)
    rw [sum_div]
    refine sum_le_sum fun z H => ?_
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (ht z H)
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hd' (by linarith [h.size] : 0 ≤ B),h.size]
end GLPrime.Line
end
end
-- Line.Affine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Metric
variable {r : ℝ}
def contract (r : ℝ) (s : ℂ) := 1 + (r:ℂ)*(s-1)
def offset (r x : ℝ) := 1+(x-1)/r
lemma contract_at (r x t : ℝ) :
    contract r (point x t) = point (1+r*(x-1)) (r*t) := by
  apply Complex.ext <;> simp [contract,point]
lemma contract_re (r : ℝ) (s : ℂ) : (contract r s).re = 1+r*(s.re-1) := by
  simp [contract]
lemma contract_im (r : ℝ) (s : ℂ) : (contract r s).im = r*s.im := by
  simp [contract]
lemma contract_offset (hr : 0 < r) (x t : ℝ) :
    contract r (point (offset r x) (t/r)) = point x t := by
  rw [contract_at,offset,add_sub_cancel_left,mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']
  congr 1
  ring
lemma contract_deriv (r : ℝ) (s : ℂ) :
    HasDerivAt (contract r) (r:ℂ) s := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' s).sub_const 1).const_mul (r:ℂ)).const_add 1
lemma contract_analytic (r : ℝ) (s : ℂ) : AnalyticAt ℂ (contract r) s :=
  (show Differentiable ℂ (contract r) from fun z => (contract_deriv r z).differentiableAt).analyticAt s
lemma recover (hr : 0 < r) (h : AnalyticAt ℂ (F ∘ contract r) z) :
    AnalyticAt ℂ F (contract r z) := by
  have hu : contract r⁻¹ ∘ contract r = id := by
    ext x
    simp [contract,inv_mul_cancel_left₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  have hv : (F ∘ contract r) ∘ contract r⁻¹ = F := by
    ext x
    simp [contract,mul_inv_cancel_left₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)]
  have ha := contract_analytic r⁻¹ (contract r z)
  have hh : AnalyticAt ℂ (F ∘ contract r) (contract r⁻¹ (contract r z)) := by
    rw [show contract r⁻¹ (contract r z) = z from congrFun hu z]
    exact h
  simpa only [hv] using hh.comp ha
lemma scaled_deriv (hr : 0 < r) (h : AnalyticAt ℂ (F ∘ contract r) z) :
    logDeriv (F ∘ contract r) z = (r:ℂ) * logDeriv F (contract r z) := by
  rw [logDeriv_comp (recover hr h).differentiableAt (contract_deriv _ _).differentiableAt,
    (contract_deriv _ _).deriv,mul_comm]
def Fine (F : ℂ → ℂ) (t B : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ Disk (F ∘ contract r) (t/r) (r*B)
lemma thin (hr : 0 < r) (hs : 1 ≤ r*B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/100000000) : δ/r ≤ 1/100 := by
  have hh : δ ≤ r*(δ*B) := by
    rw [mul_left_comm]; exact le_mul_of_one_le_right hd.le hs
  rw [div_le_iff₀ hr]
  nlinarith only [hh,hr,hb]
lemma test_scaled (_hr : 0 < r) : offset r (test δ) = test (δ/r) := by
  rw [offset,test,test,add_sub_cancel_left,mul_div_assoc]
lemma point_mem (ht : 19/20 ≤ x) (ht' : x ≤ 5/4) (t : ℝ) :
    point x t ∈ closedBall (anchor t) (2/5) :=
  closedBall_subset_closedBall (by norm_num : (83:ℝ)/100*(2/5) ≤ 2/5) (outer_mem ht ht' t)
lemma Fine.upper (h : Fine F t B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/100000000) :
    -(logDeriv F (point (test δ) t)).re ≤ 325500*B := by
  obtain ⟨r,hr,_,h⟩ := h
  have hl := test_gt (div_pos hd hr)
  have hu := test_le (thin hr h.size hd hb)
  have he := h.upper hl hu
  rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) hu _)),← test_scaled hr,
    contract_offset hr,Complex.re_ofReal_mul] at he
  exact le_of_mul_le_mul_left (by linarith only [he]) hr
lemma Fine.no_zero (h : Fine F t B) (hd : 0 < δ)
    (hb : δ*B ≤ 1/100000000) (hc : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ))
    (hx : 1-2*δ ≤ x) : F (point x t) ≠ 0 := by
  obtain ⟨r,hr,_,h⟩ := h
  have hl := test_gt (div_pos hd hr)
  have hd' := thin hr h.size hd hb
  have he : (logDeriv (F ∘ contract r) (point (test (δ/r)) (t/r))).re ≤ 1/(25*(δ/r)) := by
    rw [scaled_deriv hr (h.analytic _ (point_mem (by linarith) (test_le hd') _)),
      ← test_scaled hr,contract_offset hr,Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hc hr.le).trans_eq (by field_simp)
  have hx' : 1-2*(δ/r) ≤ offset r x := by
    rw [offset,← mul_div_assoc]
    field_simp
    linarith
  have hb' : δ/r*(r*B) ≤ 1/100000000 := by rw [← mul_assoc,div_mul_cancel₀ _ hr.ne'];exact hb
  have ht := h.no_zero (div_pos hd hr) hd' hb' he hx'
  rw [Function.comp_apply,contract_offset hr] at ht
  exact ht
lemma Fine.est (h : Fine F t B) (hd : 0 < δ) (hb : δ*B ≤ 1/100000000)
    (hc : ∀ y : ℝ, |y-t| ≤ 1 → ∀ x : ℝ, 1-2*δ ≤ x → F (point x y) ≠ 0)
    (hσ : 1-δ ≤ σ) (hσ' : σ ≤ 1+δ) :
    AnalyticAt ℂ (-logDeriv F) (point σ t) ∧ ‖logDeriv F (point σ t)‖ ≤ 326000*B/δ := by
  obtain ⟨r,hr,hr',h⟩ := h
  have hd' := thin hr h.size hd hb
  have hl : 1-δ/r ≤ offset r σ := by unfold offset;field_simp;linarith
  have hu : offset r σ ≤ 5/4 := by
    unfold offset
    have : (σ-1)/r ≤ δ/r := div_le_div_of_nonneg_right (by linarith) hr.le
    linarith
  have hv (y : ℝ) (hy : |y-t/r| ≤ 1) (x : ℝ) (hx : 1-2*(δ/r) ≤ x) :
      (F ∘ contract r) (point x y) ≠ 0 := by
    rw [Function.comp_apply,contract_at]
    refine hc _ ?_ _ ?_
    · have h' := mul_le_mul_of_nonneg_left hy hr.le
      rw [← abs_of_pos hr,← abs_mul,mul_sub,abs_of_pos hr,mul_div_cancel₀ _ hr.ne',mul_one] at h'
      exact h'.trans hr'
    · have h' := mul_le_mul_of_nonneg_left hx hr.le
      rw [mul_sub,mul_left_comm r 2,mul_div_cancel₀ _ hr.ne'] at h'
      linarith
  obtain ⟨hn,he⟩ := h.sep (div_pos hd hr) hd' hv hl hu
  have ha := h.analytic _ (point_mem (by linarith) hu _)
  have hf := recover hr ha
  rw [contract_offset hr] at hf
  rw [Function.comp_apply,contract_offset hr] at hn
  rw [scaled_deriv hr ha,contract_offset hr,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hr] at he
  refine ⟨(hf.deriv.div hf hn).neg,le_of_mul_le_mul_left (he.trans ?_) hr⟩
  have hu' := h.size
  have hB : 0 < B := pos_of_mul_pos_right (by linarith) hr.le
  field_simp
  exact hr'
end GLPrime.Line
end
end
-- Line.Barrier
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Metric
structure Region (F : ℂ → ℂ) (H δ B : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ 1/100
  data (t : ℝ) (ht : |t| ≤ H+1) : Fine F t B
  relative : δ*B ≤ 1/100000000
  real_le (t : ℝ) (ht : |t| ≤ H+1) : (logDeriv F (point (test δ) t)).re ≤ 1/(25*δ)
lemma Region.est (h : Region F H δ B) (hs : 1-δ ≤ s.re) (hs' : s.re ≤ 1+δ) (ht : |s.im| ≤ H) :
    AnalyticAt ℂ (-logDeriv F) s ∧ ‖logDeriv F s‖ ≤ 326000*B/δ := by
  have ha := h.data _ (ht.trans (le_add_of_nonneg_right one_pos.le))
  have hc (y) (hy : |y-s.im| ≤ 1) (x) (hx : 1-2*δ ≤ x) : F (point x y) ≠ 0 := by
    have hu : |y| ≤ H+1 := by linarith [abs_sub_abs_le_abs_sub y s.im]
    exact (h.data _ hu).no_zero h.pos h.relative (h.real_le _ hu) hx
  exact ha.est h.pos h.relative hc hs hs'
end GLPrime.Line
end
end
-- Line.Weight
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open ArithmeticFunction
open scoped ArithmeticFunction
def weight (σ : ℝ) (n : ℕ) := Λ n / (n:ℝ)^σ
def scalar (a : ℕ → ℂ) (n : ℕ) : ℂ := (Λ n:ℂ) * a n
def turn (t : ℝ) (n : ℕ) := (n:ℂ)^(-(t:ℂ)*Complex.I)
def project (a : ℕ → ℂ) (t : ℝ) (n : ℕ) := (a n * turn t n).re
lemma turn_unit (t : ℝ) (hn : 0 < n) : ‖turn t n‖ = 1 := by
  unfold turn
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos
    (by exact_mod_cast hn)]
  simp [Complex.mul_re]
lemma turn_zero (n : ℕ) : turn 0 n = 1 := by simp [turn]
lemma turn_double (t : ℝ) (hn : 0 < n) : turn (2*t) n = turn t n ^ 2 := by
  rw [turn,turn,sq,← Complex.cpow_add _ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  push_cast
  congr 1
  ring
lemma weight_nn (σ : ℝ) (n : ℕ) : 0 ≤ weight σ n :=
  div_nonneg vonMangoldt_nonneg (by positivity)
lemma weights (hs : 1 < σ) : Summable (weight σ) := by
  have ha := LSeriesSummable_vonMangoldt (s:=(σ:ℂ)) hs
  rw [LSeriesSummable,← summable_norm_iff] at ha
  refine ha.congr (fun n => ?_)
  rw [LSeries.norm_term_eq,weight]
  split
  next e => simp [e]
  next =>
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
    rfl
lemma scalar_term (σ : ℝ) (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    LSeries.term (scalar a) (point σ t) n = (weight σ n:ℂ) * (a n * turn t n) := by
  by_cases hn : n = 0
  · simp [hn,weight]
  rw [LSeries.term_of_ne_zero hn,point_eq,Complex.cpow_add _ _
    (by exact_mod_cast hn : (n:ℂ) ≠ 0),scalar,weight,Complex.ofReal_div,
    Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast,turn,
    neg_mul,Complex.cpow_neg]
  ring
lemma term_abs (σ : ℝ) (a : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    ‖LSeries.term (scalar a) (point σ t) n‖ = weight σ n * ‖a n‖ := by
  by_cases hn : n = 0
  · simp [hn,weight]
  rw [scalar_term σ,norm_mul,norm_mul,turn_unit t (Nat.pos_of_ne_zero hn),mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nn _ _)]
lemma terms_summable (hs : 1 < σ) (ha : ∀ n : ℕ, ‖a n‖ ≤ M) (t : ℝ) :
    Summable fun n => ‖LSeries.term (scalar a) (point σ t) n‖ :=
  ((weights hs).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _) fun n =>
    (term_abs σ _ _ _).le.trans (mul_le_mul_of_nonneg_left (ha n) (weight_nn _ _))
lemma series_le (hs : 1 < σ) (ha : ∀ n : ℕ, ‖a n‖ ≤ M) (t : ℝ) :
    ‖LSeries (scalar a) (point σ t)‖ ≤ (∑' n, weight σ n) * M := by
  refine (norm_tsum_le_tsum_norm (terms_summable hs ha t)).trans ?_
  rw [← tsum_mul_right]
  exact (terms_summable hs ha t).tsum_le_tsum (fun n =>
    (term_abs σ _ _ _).le.trans (mul_le_mul_of_nonneg_left (ha n) (weight_nn _ _)))
    ((weights hs).mul_right M)
def hasMoment (σ : ℝ) (v : ℕ → ℝ) (u : ℝ) : Prop :=
  HasSum (fun n => weight σ n * v n) u
lemma projected (hs : 1 < σ) (ha : ∀ n : ℕ, ‖a n‖ ≤ M) (t : ℝ) :
    hasMoment σ (project a t) (LSeries (scalar a) (point σ t)).re := by
  have h := summable_norm_iff.mp (terms_summable hs ha t)
  have hu := Complex.hasSum_re h.hasSum
  simpa only [hasMoment,project,scalar_term σ,LSeries,Complex.re_ofReal_mul] using hu
lemma hasMoment.add {f g : ℕ → ℝ} (hf : hasMoment σ f x) (hg : hasMoment σ g y) :
    hasMoment σ (fun n => f n + g n) (x+y) := by
  simp only [hasMoment,mul_add]
  exact HasSum.add hf hg
lemma hasMoment.mul {f : ℕ → ℝ} (hf : hasMoment σ f x) (c : ℝ) :
    hasMoment σ (fun n => c*f n) (c*x) := by
  simp only [hasMoment,mul_left_comm (weight σ _) c]
  exact HasSum.mul_left c hf
lemma hasMoment.nn {f : ℕ → ℝ} (hf : hasMoment σ f x) (ha : ∀ n, 0 ≤ f n) : 0 ≤ x :=
  (tsum_nonneg (fun n => mul_nonneg (weight_nn σ n) (ha n))).trans_eq (HasSum.tsum_eq hf)
lemma hasMoment.sum {ι : Type*} {S : Finset ι} {f : ι → ℕ → ℝ} {y : ι → ℝ}
    (hf : ∀ i ∈ S, hasMoment σ (f i) (y i)) :
    hasMoment σ (fun n => ∑ i ∈ S, f i n) (∑ i ∈ S, y i) := by
  simp only [hasMoment,mul_sum]
  exact hasSum_sum hf
end GLPrime.Line
end
end
-- Line.Pole
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped ArithmeticFunction
variable {v : ℕ → ℝ} {c : ℝ}
def Pole (v : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → ∃ x : ℝ, hasMoment σ v x ∧ x ≤ c/(σ-1)+C
def delta (r : ZMod q) (n : ℕ) : ℝ := if (n : ZMod q) = r then 1 else 0
lemma delta_series {r : ZMod q} (hs : 1 < σ) :
    hasMoment σ (delta r) (LSeries (fun n => (residueClass r n:ℂ)) (σ:ℂ)).re := by
  have he (n) : scalar (fun n => (delta r n:ℂ)) n = (residueClass r n:ℂ) := by
    simp only [scalar,delta,residueClass,Set.indicator_apply,Set.mem_ofPred_eq]
    split <;> simp
  have h : ∀ n, ‖(delta r n:ℂ)‖ ≤ 1 := by intro n;unfold delta;split <;> simp
  simpa only [hasMoment,project,turn_zero,mul_one,Complex.ofReal_re,point_eq,
    Complex.ofReal_zero,zero_mul,add_zero,show scalar (fun n => (delta r n:ℂ)) =
      (fun n => (residueClass r n:ℂ)) from funext he] using projected hs h 0
lemma delta_pole [NeZero q] {r : ZMod q} (hr : IsUnit r) : Pole (delta r) (q.totient:ℝ)⁻¹ := by
  let u (x : ℝ) := (LFunctionResidueClassAux r (x:ℂ)).re
  have hc : ContinuousOn u (Set.Icc 1 2) := by
    apply Complex.continuous_re.comp_continuousOn
    exact (continuousOn_LFunctionResidueClassAux r).comp Complex.continuous_ofReal.continuousOn
      fun _ h => h.1
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨|C|+1,by positivity,?_⟩
  intro σ hs hs'
  refine ⟨_,delta_series hs,?_⟩
  have hy : u σ ≤ C := hC (Set.mem_image_of_mem u ⟨hs.le,hs'⟩)
  unfold u at hy
  rw [eqOn_LFunctionResidueClassAux hr (by exact hs : (σ:ℂ) ∈ {s : ℂ | 1 < s.re}),
    Complex.sub_re,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.div_ofReal_re,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.ofReal_re] at hy
  linarith only [hy,le_abs_self C]
lemma all_pole : Pole (fun _ => 1) 1 := by
  have h : (0:ZMod 1) = 1 := Subsingleton.elim _ _
  have hv : delta (0:ZMod 1) = (fun _ => 1) := by
    funext n
    exact ite_eq_left (Subsingleton.elim _ _)
  have hg := delta_pole (show IsUnit (0:ZMod 1) by rw [h];exact isUnit_one)
  simpa only [hv,Nat.totient_one,Nat.cast_one,inv_one] using hg
lemma pole_sum {ι : Type*} {v : ι → ℕ → ℝ} {S : Finset ι}
    (h : ∀ i ∈ S, Pole (v i) c) : Pole (fun n => ∑ i ∈ S, v i n) (S.card*c) := by
  unfold Pole at h
  choose! C hc h using h
  refine ⟨(∑ i ∈ S, C i)+1,add_pos_of_nonneg_of_pos
    (sum_nonneg fun i H => (hc i H).le) one_pos,?_⟩
  intro σ hs hs'
  choose! x hx hb using fun i H => h i H σ hs hs'
  refine ⟨_,hasMoment.sum hx,le_trans (sum_le_sum hb) ?_⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_div_assoc]
  linarith
lemma weight_size :
    ∃ C : ℝ, 0 < C ∧ ∀ σ : ℝ, 1 < σ → σ ≤ 2 → (∑' n, weight σ n) ≤ 1/(σ-1)+C := by
  obtain ⟨C,hC,hc⟩ := all_pole
  refine ⟨C,hC,fun σ hs hs' => ?_⟩
  obtain ⟨x,hx,hb⟩ := hc σ hs hs'
  simpa only [mul_one] using (HasSum.tsum_eq hx).le.trans hb
end GLPrime.Line
end
end
-- Line.Regular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {g f : ℕ → ℝ} {K J : ℝ}
def Upper (σ : ℝ) (v : ℕ → ℝ) (M : ℝ) :=
  ∃ x : ℝ, hasMoment σ v x ∧ x ≤ M
lemma Upper.add (h : Upper σ f M) (h' : Upper σ g B) :
    Upper σ (fun n => f n + g n) (M+B) := by
  obtain ⟨_,ha,hb⟩ := h
  obtain ⟨_,hc,hd⟩ := h'
  exact ⟨_,ha.add hc,add_le_add hb hd⟩
lemma Upper.mul (h : Upper σ f M) {c : ℝ} (hc : 0 ≤ c) :
    Upper σ (fun n => c*f n) (c*M) := by
  obtain ⟨_,ha,hb⟩ := h
  exact ⟨_,ha.mul c,mul_le_mul_of_nonneg_left hb hc⟩
lemma Upper.mono (h : Upper σ f M) (hu : M ≤ B) : Upper σ f B := by
  obtain ⟨_,ha,hb⟩ := h
  exact ⟨_,ha,hb.trans hu⟩
lemma Upper.sum {ι : Type*} {S : Finset ι} {v : ι → ℕ → ℝ}
    (h : ∀ i ∈ S, Upper σ (v i) M) :
    Upper σ (fun n => ∑ i ∈ S, v i n) (S.card*M) := by
  unfold Upper at h
  choose! x hx hb using h
  exact ⟨_,hasMoment.sum hx,(sum_le_sum hb).trans_eq (by rw [sum_const,nsmul_eq_mul])⟩
lemma Upper.positive (h : Upper σ f M) (hp : hasMoment σ g (-x))
    (hs : ∀ n : ℕ, 0 ≤ f n + 4*g n) : 4*x ≤ M := by
  obtain ⟨y,hy,hb⟩ := h
  linarith only [(hy.add (hp.mul 4)).nn hs,hb]
def Matches (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 1 < s.re → s.re ≤ 5/4 → -logDeriv F s = LSeries (scalar a) s
def Extension (a : ℕ → ℂ) (H B : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, Matches F a ∧ ∀ t : ℝ, |t| ≤ H → Fine F t B
def cost (C : ℝ) (j m q : ℕ) (t : ℝ) := C*((m:ℝ)+1)^j*(1+log (q+1)+log (2+|t|))
def Flexible (a : ℕ → ℂ) (C : ℝ) (j m q : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, Matches F a ∧ ∀ t : ℝ, Fine F t (cost C j m q t)
lemma Disk.grow (h : Disk F t B) (hb : B ≤ M) : Disk F t M :=
  ⟨h.size.trans hb,h.analytic,h.free,fun z hz => (h.bound z hz).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (norm_nonneg _))⟩
lemma Fine.grow (h : Fine F t B) (hb : B ≤ M) : Fine F t M :=
  let ⟨r,h₁,h₂,hd⟩ := h
  ⟨r,h₁,h₂,hd.grow (mul_le_mul_of_nonneg_left hb h₁.le)⟩
lemma Flexible.localize (h : Flexible a C j m q)
    (hb : ∀ t : ℝ, |t| ≤ H → cost C j m q t ≤ B) : Extension a H B := by
  obtain ⟨F,hf,hv⟩ := h
  exact ⟨F,hf,fun t ht => (hv t).grow (hb t ht)⟩
lemma Matches.moment (h : Matches F a) (ha : ∀ n : ℕ, ‖a n‖ ≤ M)
    (hs : 1 < σ) (hs' : σ ≤ 5/4) (t : ℝ) :
    hasMoment σ (project a t) (-(logDeriv F (point σ t)).re) := by
  rw [← Complex.neg_re,h _ hs hs']
  exact projected hs ha _
lemma Extension.upper (h : Extension a H B) (ha : ∀ n : ℕ, ‖a n‖ ≤ M)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000) (ht : |t| ≤ H) :
    Upper (test δ) (project a t) (325500*B) := by
  obtain ⟨_,hf,hv⟩ := h
  exact ⟨_,hf.moment ha (test_gt hd) (test_le hd') t,(hv t ht).upper hd hb⟩
structure Good (a : ℕ → ℂ) (H δ B : ℝ) : Prop where
  witness : ∃ F : ℂ → ℂ, Matches F a ∧ Region F H δ B
lemma Extension.good (h : Extension a T B) (ha : ∀ n : ℕ, ‖a n‖ ≤ M)
    (ht : H+1 ≤ T) (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (he : ∀ t : ℝ, |t| ≤ H+1 → ∃ g : ℕ → ℝ, Upper (test δ) g (4/(25*δ)) ∧
      ∀ n, 0 ≤ g n + 4*project a t n) : Good a H δ B := by
  obtain ⟨F,hf,hv⟩ := h
  refine ⟨F,hf,hd,hd',fun t h₁ => hv t (h₁.trans ht),hb,?_⟩
  intro t h₁
  obtain ⟨_,hh,hp⟩ := he t h₁
  have hu := hh.positive (hf.moment ha (test_gt hd) (test_le hd') t) hp
  rw [show (4:ℝ)/(25*δ)=4*(1/(25*δ)) by ring] at hu
  exact le_of_mul_le_mul_left hu (by norm_num)
end GLPrime.Line
end
end
-- Series.Mellin
section
noncomputable section
open Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
open MeasureTheory Asymptotics Set
def count (a : ℕ → ℂ) (n : ℕ) := ∑ i ∈ Finset.Icc 1 n, a i
def residue (a : ℕ → ℂ) (c : ℂ) (t : ℝ) := count a ⌊t⌋₊ - c*t
def tail (a : ℕ → ℂ) (c : ℂ) (s : ℂ) :=
  ∫ t in Ioi (1:ℝ), residue a c t * (t:ℂ)^(-(s+1))
structure Saving (a : ℕ → ℂ) (c : ℂ) (d B : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  main : ‖c‖ ≤ B
  bound (n : ℕ) (hn : 0 < n) : ‖count a n - c*n‖ ≤ B*(n:ℝ)^(1-d)
lemma Saving.nn (h : Saving a c d B) : 0 ≤ B := (norm_nonneg _).trans h.main
lemma Saving.error (h : Saving a c d B) (ht : 1 ≤ t) :
    ‖residue a c t‖ ≤ (2*B)*t^(1-d) := by
  have hd : 0 ≤ 1-d := sub_nonneg.mpr h.small
  have hu := Nat.floor_le (zero_le_one.trans ht)
  have hv : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr ht
  have hw : ‖((⌊t⌋₊:ℕ):ℂ) - (t:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hu)]
    linarith [Nat.lt_floor_add_one t]
  rw [residue,show count a ⌊t⌋₊ - c*t =
    (count a ⌊t⌋₊ - c*⌊t⌋₊) + c*((⌊t⌋₊:ℂ) - t) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,two_mul,add_mul]
  exact add_le_add ((h.bound _ hv).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) hu hd) h.nn)) (mul_le_mul h.main
      (hw.trans (Real.one_le_rpow ht hd)) (norm_nonneg _) h.nn)
lemma residue_meas (a : ℕ → ℂ) (c : ℂ) : Measurable (residue a c) :=
  ((measurable_of_countable (count a)).comp Nat.measurable_floor).sub
    (measurable_const.mul Complex.measurable_ofReal)
lemma tail_mellin (a : ℕ → ℂ) (c s : ℂ) :
    tail a c s = mellin ((Ioi 1).indicator (residue a c)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi (show (0:ℝ) ≤ 1 by norm_num))]
  unfold tail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring
lemma Saving.diff (h : Saving a c d B) (hs : 1-d < s.re) : DifferentiableAt ℂ (tail a c) s := by
  let g := (Ioi 1).indicator (residue a c)
  have hm : Measurable g := (residue_meas a c).indicator measurableSet_Ioi
  have hd : 0 ≤ 1-d := sub_nonneg.mpr h.small
  have ht (x : ℝ) : ‖g x‖ ≤ ‖(2*B)*x^(1-d)‖ := by
    by_cases hh : 1 < x
    · rw [show g x = residue a c x from indicator_of_mem hh _]
      exact (h.error hh.le).trans (Real.le_norm_self _)
    simp only [g,indicator_of_notMem (show x ∉ Ioi 1 from hh),norm_zero,norm_nonneg]
  have hl : LocallyIntegrableOn g (Ioi 0) :=
    (((continuous_const (y:=2*B)).mul (Real.continuous_rpow_const hd)).locallyIntegrable.mono
      hm.aestronglyMeasurable (.of_forall ht)).locallyIntegrableOn _
  have htop : g =O[atTop] (fun x : ℝ => x^(-(-(1-d)))) := by
    refine isBigO_iff.mpr ⟨2*B,Eventually.of_forall (fun x => ?_)⟩
    rw [neg_neg]
    simpa only [norm_mul,Real.norm_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.nn)]
      using ht x
  have hb : g =O[𝓝[>] 0] (fun x : ℝ => x^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with x hx
    simp [g,not_lt.mpr hx.le]
  have hD := mellin_differentiableAt_of_isBigO_rpow hl htop
    (by rw [Complex.neg_re];linarith : (-s).re < -(1-d)) hb (by simp : -s.re-1 < (-s).re)
  rw [show tail a c = fun z => mellin g (-z) from funext (tail_mellin a c)]
  exact hD.comp s differentiableAt_id.neg
lemma Saving.tail_le (h : Saving a c d B) (hs : 1-d < s.re) :
    ‖tail a c s‖ ≤ 2*B/(s.re+d-1) := by
  have he : -(s.re+d)< -1 := by linarith
  have hi := (integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (2*B)
  refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hu : 0 < t := zero_lt_one.trans ht
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.neg_re,
      Complex.add_re,Complex.one_re]
    refine (mul_le_mul_of_nonneg_right (h.error ht.le) (by positivity)).trans_eq ?_
    rw [mul_assoc,← Real.rpow_add hu]
    congr 2
    ring
  · rw [integral_const_mul,integral_Ioi_rpow_of_lt he zero_lt_one,Real.one_rpow]
    have hz : s.re+d-1 ≠ 0 := by linarith
    have hw : -(s.re+d)+1 ≠ 0 := by linarith
    field_simp
    ring
lemma Saving.analytic (h : Saving a c d B) (hs : 1-d < s.re) :
    AnalyticAt ℂ (tail a c) s :=
  DifferentiableOn.analyticAt (s:={z : ℂ | 1-d < z.re})
    (fun _ hz => (h.diff hz).differentiableWithinAt)
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
end GLPrime.Line.Series
end
end
-- Series.Continue
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
open MeasureTheory Asymptotics
variable {e : Bool}
lemma Saving.linear (h : Saving a c d B) (ht : 1 ≤ t) : ‖count a ⌊t⌋₊‖ ≤ 3*B*t := by
  have hh := h.error ht
  refine (norm_le_norm_sub_add _ (c*t)).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ t)]
  have he : t^(1-d) ≤ t := Real.rpow_le_self_of_one_le ht (by linarith [h.pos])
  refine (add_le_add (hh.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (by norm_num) h.nn))) (mul_le_mul_of_nonneg_right h.main
    (by linarith : 0 ≤ t))).trans_eq ?_
  ring
lemma Saving.order (h : Saving a c d B) :
    (fun n => ∑ k ∈ Icc 1 n, a k) =O[atTop] fun n : ℕ => (n:ℝ)^(1:ℝ) := by
  refine isBigO_iff.mpr ⟨3*B,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hv := h.linear (by exact_mod_cast hn : (1:ℝ) ≤ n)
  rw [Nat.floor_natCast] at hv
  rw [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact hv
lemma Saving.integrable (h : Saving a c d B) (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => count a ⌊t⌋₊ * (t:ℂ)^(-(s+1))) (Set.Ioi 1) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).const_mul (3*B)
  have hm : Measurable (fun t : ℝ => count a ⌊t⌋₊) :=
    (measurable_of_countable (count a)).comp Nat.measurable_floor
  have hi' := integrableOn_Ioi_cpow_of_lt (by simp;linarith : (-(s+1)).re < -1) zero_lt_one
  refine hi.mono' (hm.aestronglyMeasurable.mul hi'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hu : 0 < t := zero_lt_one.trans ht
  rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hu,Complex.neg_re,Complex.add_re,Complex.one_re]
  refine (mul_le_mul_of_nonneg_right (h.linear ht.le) (by positivity)).trans_eq ?_
  rw [mul_assoc,show -s.re=1+(-(s.re+1)) by ring,Real.rpow_add hu,Real.rpow_one]
lemma Saving.match (h : Saving a c d B) (hs : 1 < s.re) (ha : LSeriesSummable a s) :
    LSeries a s = s*(tail a c s + c/(s-1)) := by
  have hz : (-s).re < -1 := by rw [Complex.neg_re];linarith
  rw [LSeries_eq_mul_integral _ zero_le_one hs ha h.order,tail]
  congr 1
  have he : (∫ t in Set.Ioi (1:ℝ), residue a c t * (t:ℂ)^(-(s+1))) =
      ∫ t in Set.Ioi (1:ℝ), count a ⌊t⌋₊ * (t:ℂ)^(-(s+1)) - c*(t:ℂ)^(-s) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hu : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    simp only [residue,sub_mul,mul_assoc]
    congr 2
    rw [show -s = 1 + (-(s+1)) by ring,Complex.cpow_add _ _ hu,Complex.cpow_one]
  rw [he,integral_sub (h.integrable hs) ((integrableOn_Ioi_cpow_of_lt hz zero_lt_one).const_mul c),
    integral_const_mul,integral_Ioi_cpow_of_lt hz zero_lt_one,Complex.ofReal_one,Complex.one_cpow]
  unfold count
  rw [show -s+1=-(s-1) by ring,neg_div_neg_eq]
  ring
def factor (e : Bool) (s : ℂ) : ℂ := if e then s-1 else 1
def value (a : ℕ → ℂ) (c : ℂ) (e : Bool) (s : ℂ) :=
  s * (factor e s * tail a c s + c)
lemma factor_ne (e : Bool) (hs : 1 < s.re) : factor e s ≠ 0 := by
  have hh : s ≠ 1 := fun he => by simp [he] at hs
  unfold factor
  split
  · exact sub_ne_zero.mpr hh
  exact one_ne_zero
lemma value_eq (h : Saving a c d B) (he : e = false → c = 0)
    (hs : 1 < s.re) (ha : LSeriesSummable a s) :
    value a c e s = factor e s * LSeries a s := by
  rw [h.match hs ha,value,factor]
  cases e with
  | false => simp [he rfl]
  | true =>
    have hs' : s-1 ≠ 0 := factor_ne true hs
    simp only [ite_true]
    field_simp
lemma Saving.value_analytic (h : Saving a c d B) (hs : 1-d < s.re) :
    AnalyticAt ℂ (value a c e) s := by
  have ht := h.analytic hs
  unfold value factor
  split <;> fun_prop
end GLPrime.Line.Series
end
end
-- Series.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
def current (a : ℕ → ℂ) (p j : ℕ) (s : ℂ) := LSeries.term a s (p^j)
def excess (a : ℕ → ℂ) (p : ℕ) (s : ℂ) :=
  ∑' j, current a p (j+1) s
def difference (a : ℕ → ℂ) (p : ℕ) (s : ℂ) :=
  Complex.log (1+excess a p s) - LSeries.term a s p
structure Euler (a : ℕ → ℂ) (A : ℝ) : Prop where
  lower : 1 ≤ A
  zero : a 0 = 0
  one : a 1 = 1
  mult : ∀ m n : ℕ, m.Coprime n → a (m*n) = a m*a n
  powers : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖a (p^j)‖ ≤ A^j
  sparse : ∀ p : ℕ, p.Prime → (p:ℝ) < (4*A)^2 → ∀ j : ℕ, 0 < j → a (p^j) = 0
  converges : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s
lemma Euler.pos (h : Euler a A) : 0 < A := zero_lt_one.trans_le h.lower
lemma current_deriv (a : ℕ → ℂ) (p j : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (current a p j) s :=
  (LSeries.hasDerivAt_term a _ s).differentiableAt
lemma Euler.prime (h : Euler a A) (hp : p.Prime) : ‖a p‖ ≤ A := by
  simpa using h.powers _ hp 1
def limit (A : ℝ) (p : ℕ) := min (1/4) (A*(p:ℝ)^(-(3/4:ℝ)))
lemma limit_nn (hA : 0 ≤ A) (p : ℕ) : 0 ≤ limit A p := by unfold limit;positivity
lemma limit_le (A : ℝ) (p : ℕ) : limit A p ≤ 1/4 := min_le_left _ _
lemma limit_lt (A : ℝ) (p : ℕ) : limit A p < 1 := lt_of_le_of_lt (limit_le A p) (by norm_num)
lemma Euler.bound (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) (j : ℕ) :
    ‖current a p j s‖ ≤ limit A p ^ j := by
  have hv := h.pos
  have hu : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hn := zero_lt_one.trans hu
  by_cases hh : (p:ℝ) < (4*A)^2
  · by_cases hj : j = 0
    · simp [current,hj,h.one]
    rw [current,LSeries.term_def₀ h.zero,h.sparse _ hp hh j (Nat.pos_of_ne_zero hj),
      zero_mul,norm_zero]
    exact pow_nonneg (limit_nn hv.le p) _
  have ht : A*(p:ℝ)^(-(3/4:ℝ)) ≤ 1/4 := by
    have h₀ : 4*A ≤ (p:ℝ)^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hn.le).mpr (le_of_not_gt hh)
    rw [Real.rpow_neg hn.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [mul_comm,one_mul]
    exact h₀.trans (Real.rpow_le_rpow_of_exponent_le hu.le (by norm_num))
  rw [current,LSeries.term_def₀ h.zero,norm_mul,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast pow_pos hp.pos j),Complex.neg_re,
    Nat.cast_pow,← Real.rpow_natCast_mul hn.le,mul_comm (j:ℝ),
    Real.rpow_mul_natCast hn.le,limit,min_eq_right ht,mul_pow]
  exact mul_le_mul (h.powers _ hp _) (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hu.le (by linarith)) _) (by positivity) (by positivity)
lemma Euler.current_sum (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    Summable fun j => current a p j s :=
  (summable_geometric_of_lt_one (limit_nn h.pos.le p) (limit_lt A p)).of_norm_bounded
    (h.bound hp hs)
lemma Euler.rest (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) (u : ℕ) :
    ‖∑' j, current a p (j+u) s‖ ≤ 2*limit A p^u := by
  have ht := (summable_geometric_of_lt_one (limit_nn h.pos.le p)
    (limit_lt A p)).mul_right (limit A p^u)
  have hh (j : ℕ) : ‖current a p (j+u) s‖ ≤ limit A p^j * limit A p^u :=
    (h.bound hp hs _).trans_eq (pow_add _ _ _)
  have hn := ht.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hh ht).trans ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one (limit_nn h.pos.le p) (limit_lt A p)]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (limit_nn h.pos.le p) u)
  rw [inv_le_iff_one_le_mul₀ (by linarith [limit_lt A p])]
  linarith [limit_le A p]
lemma Euler.excess_le (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    ‖excess a p s‖ ≤ 2*limit A p := by simpa only [excess,pow_one] using h.rest hp hs 1
lemma Euler.half (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    ‖excess a p s‖ ≤ 1/2 := (h.excess_le hp hs).trans (by linarith [limit_le A p])
lemma Euler.difference_bound (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    ‖difference a p s‖ ≤ (6*A^2)*(p:ℝ)^(-(3/2:ℝ)) := by
  let v := excess a p s
  have hv : ‖v‖ ≤ 1/2 := h.half hp hs
  have hu : ‖Complex.log (1+v) - v‖ ≤ (2*limit A p)^2 := by
    refine (Complex.norm_log_one_add_sub_self_le (by linarith : ‖v‖ < 1)).trans ?_
    rw [← div_eq_mul_inv,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by linarith : 0 < 1-‖v‖)]
    refine (pow_le_pow_left₀ (norm_nonneg v) (h.excess_le hp hs) 2).trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have he : v - LSeries.term a s p = ∑' j, current a p (j+2) s := by
    have ht := (summable_nat_add_iff 1).mpr (h.current_sum hp hs)
    unfold v excess
    rw [Summable.tsum_eq_zero_add ht]
    simp only [current,zero_add,pow_one,add_sub_cancel_left]
  have hr := h.rest hp hs 2
  rw [← he] at hr
  refine (norm_sub_le_norm_sub_add_norm_sub _ v _).trans ((add_le_add hu hr).trans ?_)
  have hb : limit A p ≤ A*(p:ℝ)^(-(3/4:ℝ)) := min_le_right _ _
  have hn : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h₂ := pow_le_pow_left₀ (limit_nn h.pos.le p) hb 2
  rw [mul_pow,← Real.rpow_mul_natCast hn.le,show -(3/4:ℝ)*((2:ℕ):ℝ) = -(3/2:ℝ) by norm_num] at h₂
  linarith only [h₂]
end GLPrime.Line.Series
end
end
-- Series.Residual
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {ψ : DirichletCharacter ℂ q}
def remainder (a : ℕ → ℂ) (s : ℂ) := ∑' p : Nat.Primes, difference a p s
def budget (A : ℝ) := 6*A^2 * ∑' p : Nat.Primes, (p:ℝ)^(-(3/2:ℝ))
lemma budget_nn (A : ℝ) : 0 ≤ budget A := by
  unfold budget
  exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
lemma Euler.positive (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    0 < (1+excess a p s).re := by
  rw [Complex.add_re,Complex.one_re]
  have ht := (Complex.abs_re_le_norm _).trans (h.half hp hs)
  linarith [(abs_le.mp ht).1]
lemma Euler.excess_analytic (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    AnalyticAt ℂ (excess a p) s := by
  have hu := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (limit_nn h.pos.le p) (limit_lt A p))
  have ho : IsOpen {w : ℂ | 3/4 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun j => current a p (j+1)) hu
    (fun _ _ _ => (current_deriv _ _ _ _).differentiableWithinAt) ho
    (fun j _ hz => h.bound hp hz (j+1))).analyticAt (ho.mem_nhds hs)
lemma Euler.difference_analytic (h : Euler a A) (hp : p.Prime) (hs : 3/4 < s.re) :
    AnalyticAt ℂ (difference a p) s := by
  have hx : AnalyticAt ℂ (fun s => LSeries.term a s p) s :=
    (show Differentiable ℂ (fun s => LSeries.term a s p) from
      fun s => (LSeries.hasDerivAt_term a p s).differentiableAt).analyticAt s
  exact ((analyticAt_const.add (h.excess_analytic hp hs)).clog (Or.inl
    (h.positive hp hs))).sub hx
lemma sum_primes : Summable fun p : Nat.Primes => (p:ℝ)^(-(3/2:ℝ)) :=
  Nat.Primes.summable_rpow.mpr (by norm_num)
lemma Euler.rem_analytic (h : Euler a A) (hs : 3/4 < s.re) :
    AnalyticAt ℂ (remainder a) s := by
  have ho : IsOpen {w : ℂ | 3/4 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (Complex.differentiableOn_tsum_of_summable_norm
    (F:=fun p : Nat.Primes => difference a p) (sum_primes.mul_left (6*A^2))
    (fun p _ hz => (h.difference_analytic p.property hz).differentiableAt.differentiableWithinAt)
    ho (fun p _ hz => h.difference_bound p.property hz)).analyticAt (ho.mem_nhds hs)
lemma Euler.rem_sum (h : Euler a A) (hs : 3/4 < s.re) :
    HasSum (fun p : Nat.Primes => difference a p s) (remainder a s) :=
  ((sum_primes.mul_left (6*A^2)).of_norm_bounded (fun p => h.difference_bound p.property hs)).hasSum
lemma Euler.rem_le (h : Euler a A) (hs : 3/4 < s.re) :
    ‖remainder a s‖ ≤ budget A := by
  have ha := (h.rem_sum hs).summable.norm
  rw [remainder,budget,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum
    (fun p => h.difference_bound p.property hs) (sum_primes.mul_left _))
end GLPrime.Line.Series
end
end
