import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.Inertia
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.GaloisCharacters
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.TorsionSpecialization in the Goldbach archive (Apache-2.0).

section DivisionDegree

/-!
A degree bound with its top coefficient, allowed to vanish after
specialization. Used below at residue characteristic two as well.
-/

open Polynomial
noncomputable section
namespace KummerDegree

variable {K : Type} [Field K] {A B : K[X]} {m n : ℕ} {a b : K}

structure Top (A : K[X]) (n : ℕ) (a : K) : Prop where
  le : A.natDegree ≤ n
  eq : A.coeff n = a

namespace Top

theorem mul (h : Top A m a) (k : Top B n b) : Top (A*B) (m+n) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add h.le k.le), by
    rw [coeff_mul_add_eq_of_natDegree_le h.le k.le,h.eq,k.eq]⟩

theorem add (h : Top A n a) (k : Top B n b) : Top (A+B) n (a+b) :=
  ⟨(natDegree_add_le _ _).trans (max_le h.le k.le),by rw [coeff_add,h.eq,k.eq]⟩

theorem sub (h : Top A n a) (k : Top B n b) : Top (A-B) n (a-b) :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.le k.le),by rw [coeff_sub,h.eq,k.eq]⟩

theorem add_low (h : Top A n a) (k : Top B m b) (hlo : m < n) : Top (A+B) n a :=
  ⟨(natDegree_add_le _ _).trans (max_le h.le (k.le.trans hlo.le)), by
    rw [coeff_add,h.eq,coeff_eq_zero_of_natDegree_lt (k.le.trans_lt hlo),add_zero]⟩

theorem sub_low (h : Top A n a) (k : Top B m b) (hlo : m < n) : Top (A-B) n a :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.le (k.le.trans hlo.le)), by
    rw [coeff_sub,h.eq,coeff_eq_zero_of_natDegree_lt (k.le.trans_lt hlo),sub_zero]⟩

theorem power (h : Top A n a) (i : ℕ) : Top (A^i) (i*n) (a^i) := by
  induction i with
  | zero => simp only [pow_zero,zero_mul];exact ⟨by simp,by simp⟩
  | succ i ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact ih.mul h

theorem const (a : K) : Top (C a) 0 a := ⟨by simp,by simp⟩

theorem scalar (h : Top A n a) (c : K) : Top (C c * A) n (c*a) := by
  simpa only [zero_add] using (const c).mul h

theorem coord : Top (X : K[X]) 1 1 := ⟨by simp,by simp⟩

theorem change (h : Top A m a) (hn : m = n) (hc : a = b) : Top A n b := hn ▸ hc ▸ h

end Top

variable {i j : ℕ}

structure Bounds (A B : K[X]) (i : ℕ) : Prop where
  pos : 0 < i
  num : Top A (i^2) 1
  den : Top B (i^2-1) ((i:K)^2)

theorem pair_bounds {A' B' : K[X]} (h : Bounds A B i) (k : Bounds A' B' j) :
    Top (A*A') (i^2+j^2) 1 ∧
    Top (A*B'+B*A') (i^2+j^2-1) ((i:K)^2+j^2) ∧
    Top (B*B') (i^2+j^2-2) ((i:K)^2*j^2) := by
  have hi := pow_pos h.pos 2
  have hj := pow_pos k.pos 2
  refine ⟨(h.num.mul k.num).change rfl (one_mul _),?_,(h.den.mul k.den).change (by omega) rfl⟩
  have f : Top (A*B') (i^2+j^2-1) ((j:K)^2) :=
    (h.num.mul k.den).change (by omega) (one_mul _)
  have g : Top (B*A') (i^2+j^2-1) ((i:K)^2) :=
    (h.den.mul k.num).change (by omega) (mul_one _)
  exact (f.add g).change rfl (add_comm _ _)

end KummerDegree

end
end DivisionDegree

section DivisionStep

/-! Degree bookkeeping under the symmetric addition formulas. -/

open Polynomial WeierstrassCurve
noncomputable section
namespace KummerDegree
variable {K : Type} [Field K] (E : Affine K)
    {S T U A B A' B' : K[X]} {i j n : ℕ} {b c : K}

def first (S T U : K[X]) : K[X] :=
  S^2 - C E.b₄ * (S*U) - C E.b₆ * (T*U) - C E.b₈ * U^2

def second (S T U : K[X]) : K[X] :=
  C 2 * (T*S) + C E.b₂ * (S*U) + C E.b₄ * (T*U) + C E.b₆ * U^2

def third (S T U : K[X]) : K[X] := T^2 - C 4 * (S*U)

theorem basic_bounds (hn : 2 ≤ n) (hs : Top S n 1) (ht : Top T (n-1) b)
    (hu : Top U (n-2) c) :
    Top (first E S T U) (2*n) 1 ∧ Top (second E S T U) (2*n-1) (2*b) ∧
    Top (third S T U) (2*n-2) (b^2-4*c) := by
  have hsu := hs.mul hu
  have htu := ht.mul hu
  have huu := hu.power 2
  refine ⟨?_,?_,?_⟩
  · have h₁ := (hs.power 2).sub_low (hsu.scalar E.b₄) (by omega)
    have h₂ := h₁.sub_low (htu.scalar E.b₆) (by omega)
    exact (h₂.sub_low (huu.scalar E.b₈) (by omega)).change rfl (one_pow _)
  · have h₁ := ((ht.mul hs).scalar 2).add_low (hsu.scalar E.b₂) (by omega)
    have h₂ := h₁.add_low (htu.scalar E.b₄) (by omega)
    exact (h₂.add_low (huu.scalar E.b₆) (by omega)).change (by omega) (by rw [mul_one])
  · have h₁ : Top (T^2) (2*n-2) (b^2) := (ht.power 2).change (by omega) rfl
    have h₂ : Top (C 4 * (S*U)) (2*n-2) (4*c) := (hsu.scalar 4).change (by omega) (by rw [one_mul])
    exact h₁.sub h₂

theorem double_bounds (h : Bounds A B i) :
    Bounds (first E (A*A) (A*B+B*A) (B*B)) (second E (A*A) (A*B+B*A) (B*B)) (i+i) := by
  obtain ⟨hs,ht,hu⟩ := pair_bounds h h
  have hn := pow_pos h.pos 2
  obtain ⟨h₁,h₂,_⟩ := basic_bounds E (by omega) hs ht hu
  have he : 2*(i^2+i^2) = (i+i)^2 := by ring
  refine ⟨Nat.add_pos_left h.pos _,h₁.change he rfl,h₂.change (by rw [he]) ?_⟩
  push_cast
  ring

theorem odd_bounds (h : Bounds A B (i+1)) (k : Bounds A' B' i) :
    let S := A*A'
    let T := A*B'+B*A'
    let U := B*B'
    Bounds (second E S T U - X * third S T U) (third S T U) (i+1+i) := by
  obtain ⟨hs,ht,hu⟩ := pair_bounds h k
  have hi := pow_pos k.pos 2
  have hi' := pow_pos h.pos 2
  obtain ⟨_,h₂,h₃⟩ := basic_bounds E (by omega) hs ht hu
  have he : 2*((i+1)^2+i^2) = (i+1+i)^2+1 := by ring
  have hpos : 0 < i+1+i := by omega
  have hd := pow_pos hpos 2
  have hden : Top (third (A*A') (A*B'+B*A') (B*B')) ((i+1+i)^2-1) (((i+1+i:ℕ):K)^2) :=
    h₃.change (by omega) (by push_cast;ring)
  have e := (Top.coord.mul hden).change (show 1+((i+1+i)^2-1) = (i+1+i)^2 by omega) (one_mul _)
  have f := h₂.change (show 2*((i+1)^2+i^2)-1 = (i+1+i)^2 by omega) rfl
  exact ⟨hpos,(f.sub e).change rfl (by push_cast;ring),hden⟩

end KummerDegree

end
end DivisionStep

section DivisionOrbit

/-! Construct a multiplication map on the projective abscissa directly
from the symmetric addition law, including points at infinity. -/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace KummerDegree

variable {K : Type} [Field K] {E : Affine K}
    {A B A' B' : K[X]} {i j : ℕ}

def Represents (E : Affine K) (A B : K[X]) (i : ℕ) : Prop :=
  ∀ P : E.Point, P ≠ 0 → ∃ c : K,
    A.eval (P.xRep 0) = c * (i • P).xRep 0 ∧ B.eval (P.xRep 0) = c * (i • P).xRep 1

theorem Represents.pair (h : Represents E A B i) (k : Represents E A' B' j)
    (P : E.Point) (hp : P ≠ 0) :
    let S := A*A'
    let T := A*B'+B*A'
    let U := B*B'
    let Q := ((i • P)+(j • P)).sym2x ((i • P)-(j • P))
    ∃ c : K, (first E S T U).eval (P.xRep 0) = c * Q 0 ∧
      (second E S T U).eval (P.xRep 0) = c * Q 1 ∧
      (third S T U).eval (P.xRep 0) = c * Q 2 := by
  obtain ⟨a,h₁,h₂⟩ := h P hp
  obtain ⟨b,k₁,k₂⟩ := k P hp
  obtain ⟨t,_,he⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (i • P) (j • P)
  have hcoord (r : Fin 3) := congrFun he r
  simp only [Pi.smul_apply,smul_eq_mul] at hcoord
  refine ⟨(a*b)^2*t,?_,?_,?_⟩
  all_goals
    rw [mul_assoc,hcoord]
    simp only [first,second,third,eval_mul,eval_add,eval_sub,eval_pow,eval_C,h₁,h₂,k₁,k₂]
    simp [addSubMap,Point.sym2x]
    ring

theorem Represents.double (h : Represents E A B i) :
    Represents E (first E (A*A) (A*B+B*A) (B*B))
      (second E (A*A) (A*B+B*A) (B*B)) (i+i) := by
  intro P hp
  obtain ⟨c,he,hf,_⟩ := h.pair h P hp
  refine ⟨c,?_,?_⟩
  · rw [he,sub_self,add_smul]
    simp [Point.sym2x]
  · rw [hf,sub_self,add_smul]
    simp [Point.sym2x]

theorem Represents.odd (h : Represents E A B (i+1)) (k : Represents E A' B' i) :
    let S := A*A'
    let T := A*B'+B*A'
    let U := B*B'
    Represents E (second E S T U - X * third S T U) (third S T U) (i+1+i) := by
  intro S T U P hp
  obtain ⟨c,_,he,hf⟩ := h.pair k P hp
  have hx : P.xRep 1 = 1 := by
    cases P with
    | zero => exact (hp rfl).elim
    | some => rfl
  have hdiff : (i+1) • P - i • P = P := by rw [add_smul,one_smul,add_sub_cancel_left]
  rw [hdiff] at he hf
  refine ⟨c,?_,?_⟩
  · dsimp only [S,T,U]
    rw [eval_sub,eval_mul,eval_X,he,hf,add_smul (i+1) i]
    simp [Point.sym2x,hx]
    ring
  · dsimp only [S,T,U]
    rw [hf,add_smul (i+1) i]
    simp [Point.sym2x,hx]

theorem represents_one (E : Affine K) : Represents E X 1 1 := by
  intro P hp
  refine ⟨1,by simp,?_⟩
  cases P with
  | zero => exact (hp rfl).elim
  | some => simp

theorem multiplication (E : Affine K) (n : ℕ) (hn : 0 < n) :
    ∃ A B, Bounds A B n ∧ Represents E A B n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n = 1
    · subst n
      exact ⟨X,1,⟨hn,by simpa using (Top.coord (K := K)),by simpa using Top.const (1:K)⟩,
        represents_one E⟩
    obtain ⟨A,B,hg,H⟩ := ih (n/2) (by omega) (by omega)
    rcases show n = n/2+n/2 ∨ n = n/2+1+n/2 by omega with h | h
    · rw [h]
      exact ⟨_,_,double_bounds E hg,H.double⟩
    obtain ⟨A',B',hg',H'⟩ := ih (n/2+1) (by omega) (by omega)
    rw [h]
    exact ⟨_,_,odd_bounds E hg' hg,H'.odd H⟩

theorem division_polynomial (E : Affine K) (n : ℕ) (hn : 0 < n) (hu : (n : K) ≠ 0) :
    ∃ D : K[X], D ≠ 0 ∧ D.natDegree ≤ n^2-1 ∧
      ∀ P : E.Point, n • P = 0 → P ≠ 0 → D.eval (P.xRep 0) = 0 := by
  obtain ⟨A,B,hg,H⟩ := multiplication E n hn
  refine ⟨B,?_,hg.den.le,?_⟩
  · intro h
    have hc := hg.den.eq
    rw [h,coeff_zero] at hc
    exact pow_ne_zero 2 hu hc.symm
  · intro P ht hp
    obtain ⟨c,_,he⟩ := H P hp
    rw [he,ht]
    simp

end KummerDegree

end
end DivisionOrbit

section TorsionSize

/-!
A cardinality constraint sharp enough to identify two specializations.
The abscissae of nonzero n-torsion are roots of a nonzero polynomial
of degree at most n²−1. Two choices of sign give fewer than 2n² points,
so an injected group of order n² fills the entire torsion group.
-/

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section
namespace KummerDegree

abbrev Tors (G : Type) [AddCommGroup G] (n : ℕ) := AddSubgroup.torsionBy G (n:ℤ)

variable {K : Type} [Field K] {E : Affine K} {n : ℕ}

private theorem sign_fiber (P Q : E.Point) (hp : P ≠ 0) (hq : Q ≠ 0)
    (he : P.xRep 0 = Q.xRep 0) : P = Q ∨ P = -Q := by
  apply Point.xRep_eq_xRep_iff.mp
  funext i
  fin_cases i
  · exact he
  · cases P <;> cases Q <;> first | rfl | contradiction

private theorem bound_of_double {G S : Type} [AddCommGroup G] [Finite S] (f : G → Option S)
    (hzero : ∀ P, f P = none ↔ P = 0)
    (hs : ∀ P Q, f P = f Q → P = Q ∨ P = -Q) :
    Finite G ∧ Nat.card G ≤ 2 * Nat.card S + 1 := by
  let g (x : S) := Function.invFun f (some x)
  let ψ : Option (S × Bool) → G
    | none => 0
    | some (x,false) => g x
    | some (x,true) => -g x
  have hψ : Function.Surjective ψ := by
    intro P
    cases h : f P with
    | none => exact ⟨none,((hzero P).mp h).symm⟩
    | some x =>
      have he : f (g x) = some x := Function.invFun_eq ⟨P,h⟩
      rcases hs P (g x) (h.trans he.symm) with heq | heq
      · exact ⟨some (x,false),heq.symm⟩
      · exact ⟨some (x,true),heq.symm⟩
  letI := Fintype.ofFinite S
  have hf := Finite.of_surjective ψ hψ
  refine ⟨hf,?_⟩
  simpa [Nat.card_eq_fintype_card,Nat.mul_comm] using Nat.card_le_card_of_surjective ψ hψ

theorem torsion_bound (E : Affine K) (hn : 0 < n) (hu : (n:K) ≠ 0) :
    Finite (Tors E.Point n) ∧ Nat.card (Tors E.Point n) < 2*n^2 := by
  obtain ⟨D,hD,hd,hr⟩ := division_polynomial E n hn hu
  let S := D.roots.toFinset
  let H := Tors E.Point n
  have hmem (P : H) (hp : P.val ≠ 0) : P.val.xRep 0 ∈ S :=
    Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hD).mpr
      (hr _ (AddSubgroup.torsionBy.nsmul_iff.mp P.property) hp)
  let f (P : H) : Option S := if h : P.val ≠ 0 then some ⟨P.val.xRep 0,hmem P h⟩ else none
  have hzero (P : H) : f P = none ↔ P = 0 := by
    by_cases hp : P.val = 0
    · have : P = 0 := Subtype.ext hp
      simp [f,hp,this]
    · have : P ≠ 0 := fun h => hp (congrArg Subtype.val h)
      simp [f,hp,this]
  have hs (P Q : H) (he : f P = f Q) : P = Q ∨ P = -Q := by
    by_cases hp : P.val = 0
    · have hz : P = 0 := Subtype.ext hp
      exact Or.inl (hz.trans ((hzero Q).mp (he.symm.trans ((hzero P).mpr hz))).symm)
    by_cases hq : Q.val = 0
    · have hz : Q = 0 := Subtype.ext hq
      exact Or.inl (((hzero P).mp (he.trans ((hzero Q).mpr hz))).trans hz.symm)
    simp only [f,dif_pos hp,dif_pos hq,Option.some.injEq,Subtype.mk.injEq] at he
    rcases sign_fiber _ _ hp hq he with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  obtain ⟨hf,hc⟩ := bound_of_double f hzero hs
  have hl : Nat.card S ≤ n^2-1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' D).trans hd)
  refine ⟨hf,hc.trans_lt ?_⟩
  have := pow_pos hn 2
  omega

theorem fills_torsion {G : Type} [AddCommGroup G] (f : G →+ E.Point)
    (hf : Function.Injective f) (hc : Nat.card G = n^2) (hn : 0 < n) (hu : (n:K) ≠ 0)
    (hk : ∀ x, n • f x = 0) : f.range = Tors E.Point n := by
  obtain ⟨ht,hb⟩ := torsion_bound E hn hu
  have hle : f.range ≤ Tors E.Point n := by
    rintro _ ⟨x,rfl⟩
    exact AddSubgroup.torsionBy.nsmul_iff.mpr (hk x)
  have he : Nat.card f.range = n^2 := (Nat.card_congr (Equiv.ofInjective f hf)).symm.trans hc
  apply AddSubgroup.eq_of_le_of_card_ge hle
  obtain ⟨m,hm⟩ := AddSubgroup.card_dvd_of_le hle
  rw [he] at hm ⊢
  rw [hm] at hb ⊢
  have hm' : m < 2 := Nat.lt_of_mul_lt_mul_left (by rw [Nat.mul_comm 2] at hb;exact hb)
  exact (Nat.mul_le_mul_left _ (show m ≤ 1 by omega)).trans (Nat.mul_one _).le

end KummerDegree

end
end TorsionSize

section FrobSpecialization

/-!
Over a common good special fibre, a uniformly bounded power of the
action on either full torsion group is ordinary coordinate Frobenius.
Thus the operators on the two generic fibres are conjugate.
-/

open IsLocalRing WeierstrassCurve WeierstrassCurve.Affine
open MazurLine MazurQuotient KummerDegree
open scoped Classical
noncomputable section
namespace MazurLocal.GoodInertia

def modelPower := Nat.factorial 12 * Nat.factorial 12

theorem modelPower_pos : 0 < modelPower :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}
    {W : Affine v.integer} [W.IsElliptic] {p n q : ℕ}
    {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F} [E.IsElliptic]
    {σ : L ≃ₐ[F] L}

private theorem special_full (hp : p.Prime) (hu : v (p : L) = 1)
    (ρ : MTorsion E (p^n) →+ (special v W).Point) (hρ : Function.Injective ρ)
    (hc : Nat.card (MTorsion E (p^n)) = (p^n)^2) :
    ∃ e : MTorsion E (p^n) ≃+ Tors (special v W).Point (p^n), ∀ X, (e X).val = ρ X := by
  have hunit : (p : ResidueField v.integer) ≠ 0 := by
    rw [←map_natCast (residue v.integer),ne_eq,reduction_zero v]
    change ¬ v (v.integer.subtype (p : v.integer)) < 1
    rw [map_natCast,hu]
    exact lt_irrefl _
  have hk (X : MTorsion E (p^n)) : p^n • ρ X = 0 := by
    rw [←map_nsmul,AddSubgroup.torsionBy.nsmul,map_zero]
  have hfill := fills_torsion ρ hρ hc (pow_pos hp.pos n)
    (by rw [Nat.cast_pow];exact pow_ne_zero _ hunit) hk
  let f := ρ.codRestrict (Tors (special v W).Point (p^n))
    (fun X => AddSubgroup.torsionBy.nsmul_iff.mpr (hk X))
  have hi : Function.Injective f := fun _ _ he => hρ (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro Y
    have hY : Y.val ∈ ρ.range := le_of_eq hfill.symm Y.property
    obtain ⟨X,hX⟩ := hY
    exact ⟨X,Subtype.ext hX⟩
  exact ⟨AddEquiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

theorem action_on_special (hp : p.Prime) (hlarge : 11 ≤ p) (hu : v (p : L) = 1)
    (hc : Nat.card (MTorsion E (p^n)) = (p^n)^2)
    (hj : (generic v W).j = algebraMap F L E.j)
    (hw : ModelPeriod (algebraMap F L E.j) (generic v W))
    (hv : ∀ x, v (σ x) = v x) (hs : Raises v σ q) :
    ∃ e : MTorsion E (p^n) ≃+ Tors (special v W).Point (p^n),
      ∀ X, coords (e (torsionAction E (p^n) (σ^modelPower) X)).val =
        raised (q^modelPower) (coords (e X).val) := by
  have hj' : (generic v W).j = (E.map (algebraMap F L)).j :=
    hj.trans (WeierstrassCurve.map_j E (algebraMap F L)).symm
  obtain ⟨f,C,hC,hf⟩ := model_equiv v W _ hj'
  have hW := FixedEquation.of_map (hw σ (σ.commutes E.j))
  have hfix : FixedChange (σ^modelPower) C := by
    rw [modelPower,pow_mul]
    exact fixed_change hC (FixedEquation.base _ E) hW
  obtain ⟨ρ,hρ,hred⟩ := torsion_specialization (n := n) v W hp hlarge hu
    f.toAddMonoidHom f.injective
  obtain ⟨e,he⟩ := special_full hp hu ρ hρ hc
  have haction := hs.power hv modelPower
  refine ⟨e,fun X => ?_⟩
  rw [he,he]
  generalize (σ ^ modelPower) = γ at hfix haction ⊢
  generalize (q ^ modelPower) = l at haction ⊢
  obtain ⟨hz,hxy⟩ := hfix.compatible (E := E) f hf X.val
  exact Red.raise (hred X) (hred (torsionAction E (p^n) γ X)) haction hz hxy

variable {D : Type} [Field D] [Algebra D L] {A : WeierstrassCurve D} [A.IsElliptic]
    {τ : L ≃ₐ[D] L}

theorem intertwine (hp : p.Prime) (hlarge : 11 ≤ p) (hu : v (p : L) = 1)
    (hc : Nat.card (MTorsion E (p^n)) = (p^n)^2)
    (ha : Nat.card (MTorsion A (p^n)) = (p^n)^2)
    (hj : v (algebraMap F L E.j) ≤ 1) (hk : v (algebraMap D L A.j) ≤ 1)
    (hne : v (algebraMap F L E.j - algebraMap D L A.j) < 1)
    (hv : ∀ x, v (σ x) = v x) (hs : Raises v σ q)
    (hv' : ∀ x, v (τ x) = v x) (hs' : Raises v τ q) :
    ∃ e : MTorsion E (p^n) ≃+ MTorsion A (p^n),
      ∀ X, e (torsionAction E (p^n) (σ^modelPower) X) =
        torsionAction A (p^n) (τ^modelPower) (e X) := by
  obtain ⟨U,V,hU,hV,hUj,hVj,he,hUp,hVp⟩ := match_models v hj hk hne
  obtain ⟨f,hf⟩ := action_on_special hp hlarge hu hc hUj hUp hv hs
  have hg := action_on_special hp hlarge hu ha hVj hVp hv' hs'
  rw [←he] at hg
  obtain ⟨g,hg⟩ := hg
  refine ⟨f.trans g.symm,fun X => ?_⟩
  apply g.injective
  apply Subtype.ext
  apply coords_injective
  simp only [AddEquiv.trans_apply,AddEquiv.apply_symm_apply,hf,hg]

end MazurLocal.GoodInertia

end
end FrobSpecialization

section BasisSize

/-!
The order of a full torsion group from one cyclic subgroup and a
generator of the quotient. The two factors are actual cyclic groups,
so the count does not require choosing any residue representatives.
-/

open scoped Classical
noncomputable section
namespace MazurTate

variable {G : Type} [AddCommGroup G] {m : ℕ} {R T : G}

theorem LineBasis.second (c : LineBasis m R T) : addOrderOf T = m :=
  Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero c.killed)
    (c.rank ▸ addOrderOf_map_dvd (project R) T)

theorem LineBasis.card (c : LineBasis m R T) :
    Nat.card (AddSubgroup.torsionBy G (m : ℤ)) = m^2 := by
  let H := AddSubgroup.torsionBy G (m : ℤ)
  let S := AddSubgroup.zmultiples T
  let U := AddSubgroup.zmultiples R
  let f : S × U →+ G := S.subtype.coprod U.subtype
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    rintro ⟨X,Y⟩ he
    change X.val + Y.val = 0 at he
    have hy : project R Y.val = 0 := project_zero_iff.mpr Y.property
    have hx := congrArg (project R) he
    rw [map_add,hy,add_zero,map_zero] at hx
    obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp X.property
    rw [←hi,map_zsmul,←addOrderOf_dvd_iff_zsmul_eq_zero,c.rank] at hx
    have hz : X.val = 0 := by
      rw [←hi,←addOrderOf_dvd_iff_zsmul_eq_zero,c.second]
      exact hx
    rw [hz,zero_add] at he
    exact Prod.ext (Subtype.ext hz) (Subtype.ext he)
  have hr : f.range = H := by
    ext P
    constructor
    · rintro ⟨⟨X,Y⟩,rfl⟩
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      change m • (X.val + Y.val) = 0
      obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp X.property
      obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp Y.property
      have ho : m • R = 0 := c.order ▸ addOrderOf_nsmul_eq_zero R
      rw [smul_add,←hi,←hj,smul_comm m i,smul_comm m j,c.killed,ho,smul_zero,smul_zero,zero_add]
    · intro hp
      obtain ⟨i,j,he⟩ := c.span _ (AddSubgroup.torsionBy.nsmul_iff.mp hp)
      exact ⟨(⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨i,rfl⟩⟩,
        ⟨_,AddSubgroup.mem_zmultiples_iff.mpr ⟨j,rfl⟩⟩),he.symm⟩
  change Nat.card H = _
  rw [←hr,←Nat.card_congr (AddMonoidHom.ofInjective hf).toEquiv,Nat.card_prod,
    show Nat.card S = addOrderOf T from Nat.card_zmultiples _,
    show Nat.card U = addOrderOf R from Nat.card_zmultiples _,c.order,c.second,sq]

end MazurTate

end
end BasisSize

section FrobRatio

/-!
A CM value supplies an exponent independent of the field of the varying
branch, the torsion level and the residue characteristic. This bound
will be absorbed by a fixed increase in the working precision.
-/

open MazurLine MazurTate WeierstrassCurve CMPeriod
open MazurLocal.GoodInertia
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {p : ℕ}

def CMValue (p : ℕ) (x : L) : Prop :=
  ∃ (F : IntermediateField ℚ L) (_ : NumberField F) (A : WeierstrassCurve F) (_ : A.IsElliptic)
    (d : ℕ), algebraMap F L A.j = x ∧ ¬IsSquare (-(d : ZMod p)) ∧
      Nonempty (Certificate (A.baseChange L) d)

def RatioBound (p : ℕ) (x : L) (a : ℕ) : Prop :=
  ∀ {B Γ : Type} [Field B] [Algebra B L] [LinearOrderedCommGroupWithZero Γ]
    (E : WeierstrassCurve B) [E.IsElliptic] {r q : ℕ} {R T : Points E},
    LineBasis (p^(r+1)) R T → ∀ χ : Characters (p^(r+1)) R,
    ∀ v : Valuation L Γ, v (p:L) = 1 → v (algebraMap B L E.j) ≤ 1 →
    v x ≤ 1 → v (algebraMap B L E.j - x) < 1 →
    ∀ σ : L ≃ₐ[B] L, (∀ y, v (σ y) = v y) → Raises v σ q → χ.ratio (σ^a) = 1

theorem conjugate_fixed_pow {F : Type} [Field F] [Algebra F L]
    {A : WeierstrassCurve F} {P : Points A} {τ : L ≃ₐ[F] L}
    (h : conjugate A τ P = P) (j : ℕ) : conjugate A (τ^j) P = P := by
  induction j with
  | zero => rw [pow_zero,conjugate_one]
  | succ j ih => rw [pow_succ,conjugate_mul,h,ih]

private theorem compare_ratio {B F : Type} [Field B] [Field F] [Algebra B L] [Algebra F L]
    {E : WeierstrassCurve B} {A : WeierstrassCurve F} {d r : ℕ} {R T : Points E}
    (c : Certificate (A.baseChange L) d) (χ : Characters (p^(r+1)) R)
    (basis : LineBasis (p^(r+1)) R T) (hp : p.Prime) (hns : ¬IsSquare (-(d:ZMod p)))
    (σ : L ≃ₐ[B] L) (τ : L ≃ₐ[F] L) (b g j : ℕ) (hg : g = auxiliaryPower A d)
    (e : MTorsion E (p^(r+1)) ≃+ MTorsion A (p^(r+1)))
    (he : ∀ X, e (torsionAction E (p^(r+1)) ((σ^b)^j) X) =
      torsionAction A (p^(r+1)) ((τ^g)^j) (e X)) :
    χ.ratio (σ^(b*j*2)) = 1 := by
  subst g
  rw [pow_mul,pow_mul]
  exact ratio_from_cm c χ basis hp (r := r) rfl hns ((σ^b)^j) ((τ^auxiliaryPower A d)^j)
    (fun P hP => conjugate_fixed_pow (auxiliary_fixed τ P hP) j) e he

private def HasCommonExponent (j : ℕ) : Prop :=
  ∀ {B F Γ : Type} [Field B] [Field F] [Algebra B L] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] {E : WeierstrassCurve B} [E.IsElliptic]
    {A : WeierstrassCurve F} [A.IsElliptic] {v : Valuation L Γ} {p n q : ℕ}
    {σ : L ≃ₐ[B] L} {τ : L ≃ₐ[F] L},
    p.Prime → 11 ≤ p → v (p : L) = 1 →
    Nat.card (MTorsion E (p^n)) = (p^n)^2 → Nat.card (MTorsion A (p^n)) = (p^n)^2 →
    v (algebraMap B L E.j) ≤ 1 → v (algebraMap F L A.j) ≤ 1 →
    v (algebraMap B L E.j - algebraMap F L A.j) < 1 →
    (∀ x, v (σ x) = v x) → Raises v σ q →
    (∀ x, v (τ x) = v x) → Raises v τ q →
    ∃ e : MTorsion E (p^n) ≃+ MTorsion A (p^n),
      ∀ X, e (torsionAction E (p^n) (σ^j) X) = torsionAction A (p^n) (τ^j) (e X)

private theorem has_common_exponent : ∃ j : ℕ, 0 < j ∧ HasCommonExponent j := by
  refine ⟨modelPower,modelPower_pos,?_⟩
  intro B F Γ _ _ _ _ _ E _ A _ v p n q σ τ
  exact intertwine (E := E) (A := A) (v := v) (σ := σ) (τ := τ)
    (p := p) (n := n) (q := q)

set_option maxRecDepth 8192 in
theorem CMValue.ratio_bound {x : L} (hx : CMValue p x) (hp : p.Prime) (hl : 11 ≤ p) :
    ∃ a, 0 < a ∧ RatioBound p x a := by
  obtain ⟨F,hF,A,hA,d,rfl,hns,⟨c⟩⟩ := hx
  let g := auxiliaryPower A d
  let b := fieldPower F * g
  have hg : 0 < g := auxiliaryPower_pos c.positive (c.card d c.positive)
  have hb : 0 < b := Nat.mul_pos (fieldPower_pos F) hg
  obtain ⟨j,hj₀,common⟩ := has_common_exponent
  refine ⟨b * j * 2,Nat.mul_pos (Nat.mul_pos hb hj₀) (by decide),?_⟩
  intro B Γ _ _ _ E _ r q R T basis χ v hu hj hk hne σ hv hs
  obtain ⟨τ,hτ⟩ := lift_power F σ
  have he (y : L) : (τ^g) y = (σ^b) y := by
    rw [show b = fieldPower F * g from rfl,pow_mul]
    exact equal_power_actions _ _ hτ g y
  have hvp (i : ℕ) (y : L) : v ((σ^i) y) = v y := by
    induction i with
    | zero => rw [pow_zero];rfl
    | succ i ih => rw [pow_succ',AlgEquiv.mul_apply,hv,ih]
  have hv' (y : L) : v ((τ^g) y) = v y := by rw [he,hvp]
  have hs' : Raises v (τ^g) (q^b) := fun y hy => by
    rw [he]
    exact hs.power hv b y hy
  obtain ⟨e,he'⟩ := common (E := E) (A := A) (σ := σ^b) (τ := τ^g)
    (n := r+1) hp hl hu basis.card
    (c.card _ (pow_pos hp.pos _)) hj hk hne (hvp b) (hs.power hv b) hv' hs'
  exact compare_ratio c χ basis hp hns σ τ b g j rfl e he'

end MazurQuotient

end
end FrobRatio

section GoodInertia

/-! The good-reduction inertia bound over the fixed algebraic closure.
Point.map here unfolds to the same action as MazurQuotient.conjugate. -/

open scoped Classical
open MazurLine MazurTate WeierstrassCurve WeierstrassCurve.Affine

namespace MazurQuotient

/-- No extension of v to a completion, or separate proof of invariance of
v under σ, is needed. The exponent is prime to p for residue characteristic
ℓ different from p and p at least eleven. -/
theorem good_inertia {B Γ : Type} [Field B] [CharZero B] [Algebra B L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}
    {p n ℓ : ℕ} {b : B} {R T : ((ofJ b).toAffine.baseChange L).Point}
    (hp : p.Prime) (hlarge : 11 ≤ p) (hu : v (p : L) = 1) (hℓ : v (ℓ : L) < 1)
    (hb : v (algebraMap B L b) ≤ 1) (h : LineBasis (p^n) R T)
    {σ : L ≃ₐ[B] L} (hσ : ∀ y : L, v y ≤ 1 → v (σ y - y) < 1)
    (X : ((ofJ b).toAffine.baseChange L).Point) (hX : p^n • X = 0) :
    Point.map (W' := (ofJ b).toAffine) (σ ^ (12*ℓ)).toAlgHom X = X :=
  MazurLocal.GoodInertia.fixed v (E := ofJ b) hp hlarge hu hℓ
    (by rw [WeierstrassCurve.ofJ_j]; exact hb) h σ hσ X hX

end MazurQuotient

end GoodInertia
