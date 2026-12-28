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
import Conjectures.Goldbach.Ogp01Holomorphic.Local25
import Mathlib
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.ComputeDegree
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- TateLine.Modular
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
open OGP.Spec RamanujanPeterssonNebentypus
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {M p w : ℕ} [hp : Fact p.Prime] {A : Multiset ℂ}
theorem moment_eq (m : 0 < M) (e : ¬p ∣ M) (w n : ℕ) (d : 0 < n) :
    ((ellSumLevel (GaloisField p n) (L.d*M) (symTr (w+2) (p^n)):ℂ) /
      (variableChangeCard (p^n):ℂ)) = mixed L p M 0 w n := by
  rw [L.quotient _ m e d]
  simp [mixed,integral,symTr]
theorem modular_fits (m : 0 < M) (e : ¬p ∣ M) (T D : V →ₗ[ℂ] V)
    (ha : ∀ n, LinearMap.trace ℂ V (heckeSeq T D p (w+2) n) = ps A n)
    (hb : ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
        ‖LinearMap.trace ℂ V (heckeSeq T D p (w+2) n) +
            2 * ((ellSumLevel (GaloisField p n) (L.d*M)
              (symTr (w+2) (p ^ n)) : ℂ) / (variableChangeCard (p ^ n) : ℂ)) -
            2 * ((bigMain p (w+2)).map (· ^ n)).sum‖ ≤
          C * (n + 1) ^ d * ramanujanRadius p (w+2) ^ n) :
    Fits p w (mixed L p M 0 w) A := by
  obtain ⟨C,d,z,h⟩ := hb
  obtain ⟨c,t⟩ := main_term p w
  refine ⟨c,Small.poly (rad_pos w).le C z d (fun n hn => ?_)⟩
  have a := h n hn
  rwa [ha,L.moment_eq m e w n hn,t,ram_radius] at a
theorem aux_dvd (M : ℕ) : 5 ∣ L.d*M ∨ 7 ∣ L.d*M :=
  L.aux.imp (fun h => dvd_mul_of_dvd_left h M) (fun h => dvd_mul_of_dvd_left h M)
theorem large_level (m : 0 < M) : 5 ≤ L.d*M :=
  L.large.trans (Nat.le_mul_of_pos_right L.d m)
theorem base_nodiv (e : ¬p ∣ L.d*M) : ¬p ∣ M :=
  fun h => e (dvd_mul_of_dvd_right h _)
theorem rows (m : 0 < M) (e : ¬p ∣ L.d*M) : Roster L p M := by
  haveI : NeZero (L.d*M) := ⟨by have := L.large_level m;omega⟩
  intro w
  obtain ⟨V,i1,i2,i3,T,D,k,_,b⟩ :=
    modular_side_parity (L.d*M) (L.large_level m) (L.aux_dvd _) w p e
  obtain ⟨A,t⟩ := power_trace T D k p (w+2)
  exact ⟨A,L.modular_fits m (L.base_nodiv e) T D t b⟩
theorem distinguished (m : 0 < M) (e : ¬p ∣ L.d*M)
    {χ : DirichletCharacter ℂ (L.d*M)}
    (f : NebentypusCuspForm (L.d*M) (w+2) χ) (a : f.toCuspForm ≠ 0)
    (c : ℂ) (hc : IsHeckeEigenformAtχ f p c) :
    ∃ (A : Multiset ℂ) (x y : ℂ), Fits p w (ordinary L p M w) A ∧ x ∈ A ∧ y ∈ A ∧
      x+y = (χ p)⁻¹*c ∧ x*y = (p:ℂ)^(w+1:ℕ)*(χ p)⁻¹ := by
  haveI : NeZero (L.d*M) := ⟨by have := L.large_level m;omega⟩
  obtain ⟨V,i1,i2,i3,T,D,k,t,b⟩ :=
    modular_side_parity (L.d*M) (L.large_level m) (L.aux_dvd _) w p e
  obtain ⟨v,n,h₁,h₂⟩ := t χ (character_neg_one_eq_centralScalar w f a) f c a hc
  obtain ⟨A,hA,x,y,j,l,q⟩ := RamanujanPeterssonNebentypus.exists_multiset_trace_heckeSeq
    T D k p (w+2) _ _ v n h₁ h₂
  have h := L.modular_fits (w:=w) (A:=A) m (L.base_nodiv e) T D hA b
  obtain ⟨B,u,r⟩ := Roster.raw_sum L (L.rows m e) h
  refine ⟨B,x,y,r,Multiset.mem_of_le (q.trans u) (by simp),
    Multiset.mem_of_le (q.trans u) (by simp),j,?_⟩
  rw [show (w:ℤ)+2-1 = (↑(w+1:ℕ):ℤ) by omega,zpow_natCast] at l
  exact l
end GLPrime.Tate.Route
end
end
-- TateLine.Geometric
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
open R43 OGP.Spec
variable {A : Multiset ℂ}
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [Fintype F] [DecidableEq F]
  {M w : ℕ} {Z : Pencil} {a : ℤ}
  (g : ModelsAt p Z a (L.cover M) (L.exclude M) L.fibre L.disc)
include g in
theorem close (b : 2 < p) (d : Live p Z.R) :
    Small (radius p w) (fun n => lifted Z w p n - ordinary L p M w n) := by
  have pp : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_lt.le
  have t : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr pp
  apply Small.of_bound (rad_pos w).le
  refine ⟨Z.R.natDegree*((M:ℝ)^2*2^w),by positivity,fun n hn => ?_⟩
  have u := L.count_error (F:=GaloisField p n) g w (by rw [ringChar.eq _ p];exact b)
    d
  rw [card_eq hn,Nat.cast_pow,root_ident,← mul_assoc,← mul_assoc] at u
  dsimp only
  rw [lifted,ordinary,← Complex.ofReal_intCast,← Complex.ofReal_intCast,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact u.trans (by
    rw [mul_assoc (Z.R.natDegree:ℝ) ((M:ℝ)^2) (2^w)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ t (Nat.le_succ w)) n)
      (by positivity))
variable [CharP F p]
include g in
theorem count_size (w : ℕ) (e : 2 < ringChar F) :
    |(Z.count w F:ℝ)| ≤ (Fintype.card F:ℝ) * ((M:ℝ)^2 * (2*Real.sqrt (Fintype.card F))^w) := by
  rw [Pencil.count,Int.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro s _
  by_cases b : atS s Z.R = 0
  · rw [Pencil.value,ite_eq_left b,Int.cast_zero,abs_zero]
    positivity
  rw [L.exact_value g w s (by omega) b,Int.cast_mul,Int.cast_pow,card_univ]
  exact L.each_bound _ _ _
include g in
theorem geom_growth (w : ℕ) (b : 2 < p) : Growth (Z.terms w p) := by
  suffices Bound ((p:ℝ)^(w+2)*p*root p w) (fun n => (Z.terms w p n:ℂ)) from this.growth
  refine ⟨(M:ℝ)^2*2^w,by positivity,fun n hn => ?_⟩
  have u := L.count_size (F:=GaloisField p n) g w (by rw [ringChar.eq _ p];exact b)
  rw [card_eq hn,Nat.cast_pow,root_ident] at u
  dsimp only
  rw [Pencil.terms_eq,Int.cast_mul,Int.cast_pow,Int.cast_pow,Int.cast_natCast,
    norm_mul,norm_pow,norm_pow,Complex.norm_natCast,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ ((p:ℝ)^n)^(w+2))).trans
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_comm n]
  exact le_of_eq (by ring)
include g in
theorem geom_bound (b : 2 < p) (d : Live p Z.R)
    (h : Fits p w (ordinary L p M w) A) (x : ℂ) (e : x ∈ A) (k : x ≠ pole p w) :
    ‖x‖ ≤ radius p w := by
  obtain ⟨c,t⟩ := h.approx (L.close g b d)
  let s := stretch p w
  have z : 0 < ‖s‖ := by rw [show s = stretch p w from rfl,stretch_norm]; positivity
  have q : Small (‖s‖ * radius p w) (fun n =>
      ps (A.map (s * ·)) n + 2 * (Z.terms w p n:ℂ) - c*(s * pole p w)^n) := by
    refine (t.pow_mul z).congr fun n _ => ?_
    rw [ps_times,terms_lifted,mul_pow]
    unfold s
    ring
  have y : (‖s‖*radius p w)^2 = (p:ℝ)^(w+1+2*(w+2)) := by
    rw [mul_pow,rad_sq,stretch_norm,← pow_mul,← pow_add]
    congr 1
    omega
  have t := OGP.Spec.compare _ (mul_pos z (rad_pos w)).le y (GLPrime.DW.Family.odd_estimate Z w b d) (L.geom_growth g w b) q
    (x:=s*x) (Multiset.mem_map.mpr ⟨x,e,rfl⟩) (fun v =>
      k (mul_left_cancel₀ (norm_pos_iff.mp z) v))
  rw [norm_mul] at t
  exact le_of_mul_le_mul_left t z
end GLPrime.Tate.Route
end
end
-- TateLine.Seven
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
variable {F : Type} [Field F] [DecidableEq F] {a b : F} (h : (tnf a b).Δ ≠ 0)
include h in
theorem four (d : F) (ha : a ≠ 1) (hb : b=d*(a-1)) :
    ∃ z, (4 : ℕ) • tnfOrigin a b h =
      Point.some (d^2-d) (-(d-1)*(d^2-d)-a*(d^2-d)-b) z := by
  obtain ⟨u,t⟩ := three_smul_origin h
  rw [show (4:ℕ) = 3+1 by rfl,succ_nsmul',t,tnfOrigin]
  have hx : (0 : F) ≠ 1-a := Ne.symm (sub_ne_zero.mpr ha.symm)
  have hs : (tnf a b).toAffine.slope 0 (1-a) 0 (a-b-1) = d-1 := by
    rw [slope_of_X_ne hx,div_eq_iff (sub_ne_zero.mpr hx)]
    rw [hb]
    ring
  have he : (tnf a b).toAffine.addX 0 (1-a) (d-1) = d^2-d := by
    rw [WeierstrassCurve.Affine.addX,hb]
    simp only [tnf]
    ring
  refine tnf_add_some (fun hh => hx hh.1) ?_ ?_
  · rw [hs,he]
  rw [hs,WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY,he,tnf_negY]
  ring
include h in
theorem avoid_one (e : addOrderOf (tnfOrigin a b h) = 7) : a ≠ 1 := by
  rintro rfl
  obtain ⟨u,t⟩ := three_smul_origin h
  have z : (4:ℕ) • tnfOrigin 1 b h = 0 := by
    rw [show (4:ℕ)=3+1 by rfl,succ_nsmul,add_eq_zero_iff_eq_neg,t,
      tnfOrigin,Point.neg_some,Point.some.injEq,tnf_negY]
    constructor <;> ring
  have k := addOrderOf_dvd_of_nsmul_eq_zero z
  rw [e] at k
  exact (by decide : ¬7 ∣ 4) k
include h in
theorem seven_iff : addOrderOf (tnfOrigin a b h) = 7 ↔
    ∃ d : F, a=1+d-d^2 ∧ b=d*(a-1) := by
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  have t (d : F) (ha : a ≠ 1) (hb : b=d*(a-1)) :
      addOrderOf (tnfOrigin a b h) = 7 ↔ a=1+d-d^2 := by
    rw [addOrderOf_eq_prime_iff]
    obtain ⟨x,ex⟩ := three_smul_origin h
    obtain ⟨z,ez⟩ := four h d ha hb
    rw [show (7:ℕ) = 4+3 by rfl,add_nsmul,add_eq_zero_iff_eq_neg,ex,ez,
      Point.neg_some,Point.some.injEq,tnf_negY]
    simp only [origin_ne_zero h,ne_eq,not_false_eq_true,and_true]
    constructor
    · rintro ⟨b₀,_⟩
      linear_combination b₀
    intro u
    rw [hb,u]
    constructor <;> ring
  constructor
  · intro g
    have a₀ := avoid_one h g
    have b₀ : b=(b/(a-1))*(a-1) := (div_mul_cancel₀ b (sub_ne_zero.mpr a₀)).symm
    exact ⟨_,(t _ a₀ b₀).mp g,b₀⟩
  rintro ⟨d,u,v⟩
  exact (t d (fun z => tnf_b_ne_zero h (by rw [v,z,sub_self,mul_zero])) v).mpr u
end GLPrime.Tate
end
end
-- TateLine.Lines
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
def A₇ : ℤ[X] := 1+X-X^2
def B₇ : ℤ[X] := X*(A₇-1)
theorem line_five (p : ℕ) (h : p.Prime) : Live p (tnf (X:ℤ[X]) (X-1)).Δ := by
  haveI : Fact p.Prime := ⟨h⟩
  have e : (tnf (X:ℤ[X]) (X-1)).Δ = -((X-1)^5 * (X^2 + (9*X-11))) := by
    rw [tnf_Δ]
    ring
  have a : Monic ((X:ℤ[X])-1) := by simpa using monic_X_sub_C (1:ℤ)
  have b : Monic ((X:ℤ[X])^2 + (9*X-11)) := monic_X_pow_add (by compute_degree!)
  rw [e,Live,Polynomial.map_neg]
  exact neg_ne_zero.mpr (((a.pow 5).mul b).map _).ne_zero
theorem line_seven (p : ℕ) (h : p.Prime) : Live p (tnf A₇ B₇).Δ := by
  haveI : Fact p.Prime := ⟨h⟩
  have e : (tnf A₇ B₇).Δ = X^7 * (X-1)^7 * (X^3 + (1+5*X-8*X^2)) := by
    rw [tnf_Δ]
    unfold B₇ A₇
    ring
  have a : Monic ((X:ℤ[X])-1) := by simpa using monic_X_sub_C (1:ℤ)
  have b : Monic ((X:ℤ[X])^3 + (1+5*X-8*X^2)) := monic_X_pow_add (by compute_degree!)
  rw [e,Live]
  exact ((((monic_X_pow 7).mul (a.pow 7)).mul b).map _).ne_zero
def five : Route where
  d := 5
  A := X
  B := X-1
  large := by decide
  aux := Or.inl dvd_rfl
  nonempty := line_five
  order := fun s h => (five_iff h).mpr (by rw [map_sub,map_one])
  unique := by
    intro F _ s t _ e
    have k := congrArg WeierstrassCurve.a₁ e
    simpa only [atLine,tnf,atS_X] using k
  onto := by
    intro F _ _ a b h e
    exact ⟨a,by rw [atLine,map_sub,atS_X,map_one,← (five_iff h).mp e]⟩
theorem seven_values {F : Type} [Field F] (s : F) :
    atS s B₇ = s * (atS s A₇ - 1) := by rw [B₇,map_mul,atS_X,map_sub,map_one]
theorem seven_parameter {F : Type} [Field F] (s : F) :
    atS s A₇ = 1+s-s^2 := by rw [A₇,map_sub,map_pow,map_add,map_one,atS_X]
def seven : Route where
  d := 7
  A := A₇
  B := B₇
  large := by decide
  aux := Or.inr dvd_rfl
  nonempty := line_seven
  order := fun s h => (seven_iff h).mpr ⟨s,seven_parameter s,seven_values s⟩
  unique := by
    intro F _ s t h e
    have k : atS s A₇ = atS t A₇ := congrArg WeierstrassCurve.a₁ e
    have l : atS s B₇ = atS t B₇ := congrArg WeierstrassCurve.a₂ e
    have d : atS s A₇ - 1 ≠ 0 := fun u => tnf_b_ne_zero h (by rw [seven_values,u,mul_zero])
    rw [seven_values,seven_values,← k] at l
    exact mul_right_cancel₀ d l
  onto := by
    intro F _ _ a b h e
    obtain ⟨s,u,v⟩ := (seven_iff h).mp e
    exact ⟨s,by rw [atLine,seven_values,seven_parameter,← u,← v]⟩
theorem exists_route (p : ℕ) [hp : Fact p.Prime] : ∃ L : Route, ¬p ∣ L.d := by
  by_cases h : p = 5
  · exact ⟨seven,by rw [h]; exact (by decide : ¬5 ∣ 7)⟩
  exact ⟨five,fun e => h ((Nat.prime_dvd_prime_iff_eq hp.out (by decide : Nat.Prime 5)).mp e)⟩
end GLPrime.Tate
end
end
-- TateLine.Power
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Tate
open OGP OGP.Spec RamanujanPeterssonNebentypus 
open HolShift
variable {p N k w : ℕ} [hp : Fact p.Prime]
variable {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
def Comparison (L : Route) (p N w : ℕ) [Fact p.Prime] :=
  ∀ {A : Multiset ℂ}, Fits p w (L.ordinary p N w) A →
    ∀ x ∈ A, x ≠ pole p w → ‖x‖ ≤ radius p w
theorem odd_comparison (L : Route) (w : ℕ) (b : 2 < p) (d : ¬p ∣ N) :
    Comparison L p N w := by
  obtain ⟨Z,j,u,g⟩ := L.pencil d b
  exact fun h => L.geom_bound g b u h
variable (f : Form N k χ a)
include f in
theorem raise (l : k = w+2) (L : Route) (d : ¬p ∣ L.d*N) :
    ∃ (ψ : DirichletCharacter ℂ (L.d*N)) (g : NebentypusCuspForm (L.d*N) (w+2) ψ),
      g.toCuspForm ≠ 0 ∧ IsHeckeEigenformAtχ g p (a p) ∧ ψ p = χ p := by
  have c := hp.out.coprime_iff_not_dvd.mpr d
  haveI : NeZero (L.d*N) := ⟨by have := L.large_level f.level;omega⟩
  have m : N ∣ L.d*N := dvd_mul_left _ _
  have u : (w:ℤ)+2 = (k:ℤ) := by omega
  rw [u]
  refine ⟨DirichletCharacter.changeLevel m χ,restrictNebentypusCuspForm m f.neb,?_,
    isHeckeEigenformAtχ_restrict m f.neb p (a p) c (f.eigen hp.out),?_⟩
  · apply Form.nonzero
    rw [coeffχ_restrictNebentypusCuspForm,f.coeff,f.one]
  have b := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ m
    (Nat.isCoprime_iff_coprime.mpr c)
  exact_mod_cast b
include f in
theorem powers (l : k = w+2) (L : Route) (d : ¬p ∣ L.d*N) (t : Comparison L p N w) :
    ∀ n : ℕ, wt k a (p^n) ≤ (n+1:ℝ)^2 := by
  obtain ⟨ψ,G,n,h,v⟩ := raise f l L d
  obtain ⟨A,x,y,H,a₁,a₂,e,b⟩ := L.distinguished f.level d G n (a p) h
  rw [v] at e b
  haveI : NeZero N := ⟨f.level.ne'⟩
  have u := Form.char_p (hp.out.coprime_iff_not_dvd.mpr (L.base_nodiv d)) χ
  have z := norm_pos_iff.mp (show 0 < ‖χ p‖ by rw [u];norm_num)
  have s : χ p * x + χ p * y = a p := by rw [← mul_add,e,mul_inv_cancel_left₀ z]
  have m : (χ p * x)*(χ p * y) = χ p*(p:ℂ)^(k-1) := by
    rw [mul_mul_mul_comm,b,show k-1=w+1 by omega]
    field_simp
  have b₁ : x ≠ pole p w := by
    intro o
    apply f.off_pole hp.out s m
    rw [norm_mul,u,one_mul,o,pole_sq,l]
  have b₂ : y ≠ pole p w := by
    intro o
    apply f.off_pole hp.out ((add_comm _ _).trans s) ((mul_comm _ _).trans m)
    rw [norm_mul,u,one_mul,o,pole_sq,l]
  exact f.good_power hp.out s m
    (show ‖χ p*x‖ ≤ radius p w by rw [norm_mul,u,one_mul];exact t H x a₁ b₁)
    (by rw [norm_mul,u,one_mul];exact t H y a₂ b₂)
    (by rw [rad_sq,show k-1=w+1 by omega])
include f in
theorem odd_powers (d : ¬p ∣ N) (b : 2 < p) :
    ∀ n : ℕ, wt k a (p^n) ≤ (n+1:ℝ)^2 := by
  obtain ⟨L,u⟩ := exists_route p
  exact powers f (w:=k-2) (Nat.sub_add_cancel f.weight).symm L
    (fun h => (hp.out.dvd_mul.mp h).elim u d) (odd_comparison L _ b d)
include f in
theorem odd_prime (d : ¬p ∣ N) (b : 2 < p) : absolute k a p ≤ 2 := by
  have e := odd_powers f d b 1
  rw [pow_one,Nat.cast_one,one_add_one_eq_two] at e
  exact le_of_sq_le_sq e (by norm_num)
end GLPrime.Tate
end
end
-- Bessel.Numbers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
def count (j n s : ℕ) := (n-s).choose s * (j+s).ascFactorial (n-2*s)
theorem count_zero {n s : ℕ} (h : n < 2*s) (j : ℕ) : count j n s = 0 := by
  rw [count,Nat.choose_eq_zero_of_lt (by omega : n-s < s),zero_mul]
theorem count_first (j n : ℕ) : count j n 0 = j.ascFactorial n := by simp [count]
theorem count_end (j s : ℕ) : count j (2*s) s = 1 := by
  rw [count,Nat.sub_self,Nat.ascFactorial_zero,show 2*s-s=s by omega,Nat.choose_self,mul_one]
theorem start_rise (j n : ℕ) : j.ascFactorial (n+1) = j * (j+1).ascFactorial n := by
  rw [Nat.ascFactorial_succ,← Nat.succ_ascFactorial]
theorem split_factor (s l j : ℕ) :
    (s+l+2).choose (s+1)*(j+s+1+l) =
      (j+(2*s+l+1)+1)*(s+l+1).choose (s+1)+(s+l+1).choose s*(j+s) := by
  have h := Nat.choose_succ_right_eq (s+l+1) s
  rw [show s+l+1-s=l+1 by omega] at h
  rw [Nat.choose_succ_succ (s+l+1) s]
  nlinarith
theorem count_step (j n s : ℕ) :
    count j (n+2) (s+1) = (j+n+1)*count j (n+1) (s+1) + count j n s := by
  rcases lt_trichotomy n (2*s) with h|h|h
  · rw [count_zero (by omega : n+2 < 2*(s+1)),count_zero (by omega : n+1 < 2*(s+1)),
      count_zero h,mul_zero,add_zero]
  · subst n
    rw [show 2*s+2 = 2*(s+1) by omega,count_end,count_zero (by omega : 2*s+1 < 2*(s+1)),
      count_end,mul_zero,zero_add]
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [count,count,count,show 2*s+l+1+2-(s+1)=s+l+2 by omega,
    show 2*s+l+1+1-(s+1)=s+l+1 by omega,show 2*s+l+1-s=s+l+1 by omega,
    show 2*s+l+1+2-2*(s+1)=l+1 by omega,
    show 2*s+l+1+1-2*(s+1)=l by omega,show 2*s+l+1-2*s=l+1 by omega,
    ← Nat.add_assoc j s 1,Nat.ascFactorial_succ,start_rise,
    ← Nat.mul_assoc,split_factor]
  ring
end GLPrime.DW.Bessel
end
end
-- Bessel.Pieces
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (c : ℂ_[p]) (A : End ℂ_[p] M)
def piece (j n s : ℕ) (x : M) :=
  (c ^ (n-2*s) * (count j n s : ℂ_[p])) • (A^s) x
def P (j n : ℕ) (x : M) := ∑ s ∈ range (n+1), piece c A j n s x
theorem piece_zero {n s : ℕ} (h : n < 2*s) (j : ℕ) (x : M) :
    piece c A j n s x = 0 := by rw [piece,count_zero h,Nat.cast_zero,mul_zero,zero_smul]
theorem piece_first (j n : ℕ) (x : M) :
    piece c A j (n+1) 0 x = (((j+n:ℕ):ℂ_[p]) * c) • piece c A j n 0 x := by
  simp only [piece,count_first,Nat.ascFactorial_succ,mul_zero,tsub_zero,pow_succ,
    Nat.cast_mul,smul_smul]
  congr 1
  ring
theorem piece_step (j n s : ℕ) (x : M) :
    piece c A j (n+2) (s+1) x = (((j+n+1:ℕ):ℂ_[p])*c) • piece c A j (n+1) (s+1) x
      + A (piece c A j n s x) := by
  by_cases h : 2*s < n
  · rw [piece,piece,piece,count_step,Nat.cast_add,Nat.cast_mul,
      show n+2-2*(s+1)=n-2*s by omega,show n+1-2*(s+1)=n-2*s-1 by omega,
      map_smul,smul_smul,pow_succ' A,mul_apply_eq_comp,← add_smul]
    congr 1
    have e : c^(n-2*s) = c^(n-2*s-1)*c := by rw [← pow_succ]; congr 1; omega
    rw [e]
    ring
  · rw [piece_zero c A (by omega : n+1 < 2*(s+1)),smul_zero,zero_add,piece,piece,
      count_step,count_zero (by omega : n+1 < 2*(s+1)),mul_zero,zero_add,
      show n+2-2*(s+1)=n-2*s by omega,map_smul,pow_succ' A,mul_apply_eq_comp]
@[simp] theorem P_zero (j : ℕ) (x : M) : P c A j 0 x = x := by simp [P,piece,count_first]
theorem P_one (j : ℕ) (x : M) : P c A j 1 x = ((j:ℂ_[p])*c) • x := by
  rw [P,sum_range_succ,piece_zero c A (show 1 < 2*1 by decide),add_zero,sum_range_one,
    piece_first]
  simp [piece,count_first]
theorem P_step (j n : ℕ) (x : M) :
    P c A j (n+2) x = (((j+n+1:ℕ):ℂ_[p])*c) • P c A j (n+1) x + A (P c A j n x) := by
  rw [P,sum_range_succ',piece_first]
  simp only [piece_step]
  rw [sum_add_distrib,← smul_sum,← map_sum,P,sum_range_succ' (piece c A j (n+1) · x),P,smul_add,add_right_comm,
    Nat.add_assoc j n 1]
  rw [sum_range_succ (piece c A j n · x),piece_zero c A (by omega : n < 2*(n+1)),add_zero]
  rw [sum_range_succ (fun s => piece c A j (n+1) (s+1) x) (n+1),
    piece_zero c A (by omega : n+1 < 2*(n+1+1)),add_zero]
end GLPrime.DW.Bessel
end
end
-- Bessel.Tolls
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable [Mesh p] {D : Scale p} (g : Meter D M) {r l : ℕ}
variable {c : ℂ_[p]} {A : End ℂ_[p] M}
def extra (p : ℕ) [Fact p.Prime] [Mesh p] := (flexible_loss p (charge p)).choose
theorem basis_fit (D : Scale p) (n : ℕ) : ‖D.basis n‖ ≤ baseFine D ^ (n+extra p) := by
  rw [rate]
  exact pow_le_pow_right₀ (base_largeFine D).le ((flexible_loss p (charge p)).choose_spec n)
theorem rise_fit (hc : ‖c‖ = ‖D.c‖) (j n : ℕ) :
    ‖c^n*(j.ascFactorial n:ℂ_[p])‖ ≤ baseFine D ^ (n+extra p) := by
  apply le_trans _ (basis_fit D n)
  apply le_trans _ (up_norm D j n)
  rw [up,norm_mul,norm_mul,norm_pow,norm_pow,hc]
theorem toll (hc : ‖c‖ = ‖D.c‖) (ar : g.HasCost A r) (hr : 1 ≤ r)
    (j n : ℕ) {x : M} (u : g.ok l x) : g.ok (l+extra p+r*n) (P c A j n x) := by
  apply g.sum
  intro s hs
  by_cases h : n < 2*s
  · rw [piece_zero c A h]
    exact g.zero _
  rw [piece,count,Nat.cast_mul,mul_left_comm,mul_smul]
  apply g.small (IsUltrametricDist.norm_natCast_le_one _ _)
  refine g.mono ?_ (g.scale (rise_fit hc (j+s) (n-2*s)) (g.power ar s u))
  have a := Nat.mul_le_mul_left r (show s+(n-2*s) ≤ n by omega)
  rw [Nat.mul_add] at a
  have b := Nat.mul_le_mul_right (n-2*s) hr
  omega
end GLPrime.DW.Bessel
end
end
-- Bessel.Drive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (c : ℂ_[p]) (A : End ℂ_[p] M) (H : ℕ → M)
def driven (n : ℕ) := ∑ i ∈ range (n+1), P c A (i+1) (n-i) (H i)
@[simp] theorem driven_zero : driven c A H 0 = H 0 := by simp [driven]
theorem driven_one : driven c A H 1 = H 1 + c • driven c A H 0 := by
  rw [driven,driven_zero,sum_range_succ,sum_range_one,tsub_zero,tsub_self,P_zero,P_one]
  simp [add_comm]
theorem driven_step (n : ℕ) :
    driven c A H (n+2) = H (n+2) + (((n+2:ℕ):ℂ_[p])*c) • driven c A H (n+1)
        + A (driven c A H n) := by
  rw [driven,sum_range_succ,tsub_self,P_zero,add_comm,add_assoc]
  congr 1
  rw [sum_range_succ,show n+2-(n+1)=1 by omega,P_one,
    driven,sum_range_succ _ (n+1),tsub_self,P_zero,smul_add,driven,map_sum,smul_sum, add_right_comm _ (_ • H (n+1)),← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+2-i=n-i+2 by omega,show n+1-i=n-i+1 by omega,P_step,
    show i+1+(n-i)+1=n+2 by omega]
variable [Mesh p] {D : Scale p} (g : Meter D M) {r l : ℕ}
theorem driven_ok (hc : ‖c‖ = ‖D.c‖) (ar : g.HasCost A r) (hr : 1 ≤ r)
    (u : g.RowsAt r l H) : g.RowsAt r (l+extra p) (driven c A H) := by
  intro n
  apply g.sum
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  refine g.mono ?_ (toll g hc ar hr (i+1) (n-i) (u i))
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left r h
  omega
end GLPrime.DW.Bessel
end
end
-- Bessel.Edge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (D : Scale p) (A J : End ℂ_[p] M) (F : ℕ → M)
def edge : ℕ → M
  | 0 => 0
  | n+1 => driven (-D.c) (-A) (D.c • F) n
@[simp] theorem edge_nil : edge D A F 0 = 0 := rfl
@[simp] theorem edge_one : edge D A F 1 = D.c • F 0 := by rw [edge,driven_zero,Pi.smul_apply]
theorem edge_step (n : ℕ) :
    edge D A F (n+2) = D.c • (F (n+1) - (n+1) • edge D A F (n+1)) - A (edge D A F n) := by
  cases n with
  | zero =>
    rw [edge_nil,edge.eq_2 D A F 1,driven_one,edge.eq_2 D A F 0,map_zero,sub_zero,Pi.smul_apply,
      neg_smul,Nat.zero_add,one_smul,smul_sub,sub_eq_add_neg]
  | succ n =>
    rw [edge,driven_step,edge,edge,Pi.smul_apply,LinearMap.neg_apply,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ_[p] (n+1+1),mul_neg,neg_smul,mul_comm _ D.c,
      mul_smul,sub_eq_add_neg,sub_eq_add_neg]
def rearSource : ℕ → M
  | 0 => 0
  | n+1 => (A^(n+1)) (F n)
def rear (n : ℕ) := (J^n) (edge D A (rearSource A F) n)
@[simp] theorem rear_nil : rear D A J F 0 = 0 := by rw [rear,edge_nil,map_zero]
@[simp] theorem rear_one : rear D A J F 1 = 0 := by
  rw [rear,edge_one,rearSource,smul_zero,map_zero]
theorem left_pair (h : J*A = 1) (n : ℕ) (x : M) :
    (J^(n+1)) (A x) = (J^n) x := by
  rw [pow_succ,mul_apply_eq_comp,← mul_apply_eq_comp J A,h,one_apply_eq_self]
theorem iterate_pair (h : J*A = 1) (n : ℕ) (x : M) :
    (J^n) ((A^n) x) = x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' A,mul_apply_eq_comp,left_pair A J h,ih]
theorem rear_step (a : A*J = 1) (b : J*A = 1) (n : ℕ) :
    A (rear D A J F (n+2)) =
      D.c • (F n - (n+1) • rear D A J F (n+1)) - rear D A J F n := by
  rw [rear,pow_succ' J,mul_apply_eq_comp,← mul_apply_eq_comp A J,a,one_apply_eq_self,
    edge_step,map_sub,map_smul,map_sub,map_nsmul,rearSource.eq_2 A F n,
    iterate_pair A J b,left_pair A J b]
  rfl
end GLPrime.DW.Bessel
end
end
-- Bessel.Bounds
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable [Mesh p] {D : Scale p} (g : Meter D M)
variable {A J : End ℂ_[p] M} {F : ℕ → M} {r l : ℕ}
theorem neg_cost (a : g.HasCost A r) : g.HasCost (-A) r := fun h => g.neg (a h)
theorem edge_bound (hr : 1 ≤ r) (a : g.HasCost A r) (f : g.RowsAt r l F) :
    g.RowsAt r (l+charge p+extra p) (edge D A F) := by
  intro n
  cases n with
  | zero => exact g.zero _
  | succ n =>
    rw [edge,Nat.mul_succ]
    exact g.mono (by omega)
      (driven_ok (-D.c) (-A) (D.c • F) g (norm_neg _) (neg_cost g a) hr (g.rows_invPi f) n)
theorem rear_bound (hr : 1 ≤ r) (a : g.HasCost A r) (b : g.HasCost J r) (f : g.RowsAt r l F) :
    g.RowsAt (3*r) (l+charge p+extra p) (rear D A J F) := by
  have w : g.RowsAt (2*r) l (rearSource A F) := by
    intro n
    cases n with
    | zero => exact g.zero _
    | succ n =>
      refine g.mono ?_ (g.power a (n+1) (f n))
      rw [Nat.mul_assoc,Nat.mul_succ]
      omega
  have u : g.HasCost A (2*r) := fun h => g.mono (by omega) (a h)
  intro n
  rw [rear,Nat.mul_assoc]
  refine g.mono ?_ (g.power b n (edge_bound g (by omega) u w n))
  rw [Nat.mul_assoc]
  omega
end GLPrime.DW.Bessel
end
end
-- Bessel.Stripe
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Bessel
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
variable (D : Scale p) (A J : End ℂ_[p] M) (H : ℕ → ℕ → M)
def stripe : ℕ → ℕ → M
  | 0, y => rear D A J (H 0) y
  | x+1, 0 => edge D A (fun x => H (x+1) 0) (x+1)
  | x+1, y+1 => -stripe x y
theorem stripe_x (x : ℕ) : stripe D A J H x 0 = edge D A (fun x => H (x+1) 0) x := by
  cases x <;> simp [stripe]
theorem stripe_y (y : ℕ) : stripe D A J H 0 y = rear D A J (H 0) y := rfl
theorem stripe_s (x y : ℕ) :
    stripe D A J H (x+1) (y+1) = -stripe D A J H x y := by rw [stripe]
theorem stripe_eq (a : A*J = 1) (b : J*A = 1) (h : ∀ x y, H (x+1) (y+1) = -H x y)
    (x y : ℕ) :
    x • stripe D A J H x y - y • stripe D A J H x y +
      D.pi • (stripe D A J H (x+1) y - A (stripe D A J H x (y+1))) = H (x+1) y := by
  induction x generalizing y with
  | zero =>
    cases y with
    | zero => rw [zero_smul,sub_self,zero_add,stripe_x,stripe_y,edge_one,rear_one,
        map_zero,sub_zero,Scale.c,smul_inv_smul₀ D.pi_ne]
    | succ y =>
      rw [zero_smul,zero_sub,stripe_s,stripe_y,stripe_y,stripe_y,rear_step D A J _ a b,
        h,show ∀ u v : M, -u - (v-u) = -v from fun u v => by abel,smul_neg,Scale.c,smul_inv_smul₀ D.pi_ne]
      abel
  | succ x ih =>
    cases y with
    | zero =>
      rw [zero_smul,sub_zero,stripe_x,stripe_x,stripe_s,stripe_x,map_neg,edge_step,
        sub_neg_eq_add,sub_add_cancel,Scale.c,smul_inv_smul₀ D.pi_ne,add_sub_cancel]
    | succ y =>
      rw [stripe_s,stripe_s,stripe_s,h,← ih y,map_neg,show ∀ u v : M, -u - -v = -(u-v) from fun u v => by abel,smul_neg,
        succ_nsmul,succ_nsmul,smul_neg,smul_neg]
      abel
variable [Mesh p] (g : Meter D M) {l r : ℕ}
theorem stripe_ok (hr : 1 ≤ r) (a : g.HasCost A r) (b : g.HasCost J r)
    (h : ∀ x y, g.ok (l+r*(x+y)) (H x y)) (x y : ℕ) :
    g.ok (l+r+charge p+extra p+3*r*(x+y)) (stripe D A J H x y) := by
  induction x generalizing y with
  | zero =>
    have u : g.RowsAt r l (H 0) := by simpa only [Meter.RowsAt,zero_add] using h 0
    rw [zero_add,stripe_y]
    exact g.mono (by omega) (rear_bound g hr a b u y)
  | succ x ih =>
    cases y with
    | zero =>
      have u : g.RowsAt r (l+r) (fun x => H (x+1) 0) := by
        intro x
        have a0 := h (x+1) 0
        rw [add_zero,Nat.mul_succ,← add_assoc,add_right_comm] at a0
        exact a0
      rw [stripe_x,add_zero,Nat.mul_assoc]
      exact g.mono (by omega) (edge_bound g hr a u (x+1))
    | succ y =>
      rw [stripe_s]
      refine g.mono ?_ (g.neg (ih y))
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
end GLPrime.DW.Bessel
end
end
-- Normal.Falling
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
theorem rise_sub (j y n : ℕ) :
    ‖rise ((j:ℂ_[p])-(y:ℂ_[p])) n‖ ≤ ‖(n.factorial:ℂ_[p])‖ := by
  have e : y ≤ j + p^n*y := le_add_left (Nat.le_mul_of_pos_left y (pow_pos hp.out.pos n))
  let k := j+p^n*y-y
  have h : ‖(j:ℂ_[p])-(y:ℂ_[p])‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le (IsUltrametricDist.norm_natCast_le_one _ _) (IsUltrametricDist.norm_natCast_le_one _ _)
  have u := rise_lipschitz h k rfl n
  have v : (j:ℂ_[p])-(y:ℂ_[p])-(k:ℂ_[p]) = -((p:ℂ_[p])^n*y) := by
    rw [show k = j+p^n*y-y from rfl,Nat.cast_sub e,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring
  rw [v,norm_neg,norm_mul,norm_pow] at u
  have a := IsUltrametricDist.norm_add_le_max (rise ((j:ℂ_[p])-(y:ℂ_[p])) n - rise (k:ℂ_[p]) n) (rise (k:ℂ_[p]) n)
  rw [sub_add_cancel] at a
  exact a.trans (max_le (u.trans ((mul_le_of_le_one_right (by positivity)
    (IsUltrametricDist.norm_natCast_le_one _ _)).trans (factor_lower n))) (rise_integral k n))
theorem rise_start (x : ℂ_[p]) (n : ℕ) : rise (x-1) (n+1) = rise x n * (x-1) := by
  rw [rise,prod_range_succ',rise,Nat.cast_zero,add_zero]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_succ]
  ring
theorem fit [Mesh p] (D : Scale p) (j y n : ℕ) :
    ‖(-D.c)^n * rise ((j:ℂ_[p])-(y:ℂ_[p])) n‖ ≤ baseFine D ^ (n+extra p) := by
  apply le_trans _ (basis_fit D n)
  rw [norm_mul,norm_pow,norm_neg,Scale.basis,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (rise_sub _ _ _) (by positivity)
end GLPrime.DW.Normal
end
end
-- Normal.Coefficients
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
def coef (c z : ℂ_[p]) (n d : ℕ) :=
  (n.choose d:ℂ_[p]) * (c^(n-d) * rise z (n-d))
theorem head (c z : ℂ_[p]) (n : ℕ) :
    coef c z (n+1) 0 = (c*(z+n))*coef c z n 0 := by
  simp only [coef,Nat.choose_zero_right,Nat.cast_one,tsub_zero,rise_succ,pow_succ]
  ring
theorem binom (d m : ℕ) (z : ℂ_[p]) :
    (((d+m+1+1).choose (d+1):ℕ):ℂ_[p]) * (z+m) =
      (z+((d+m+1:ℕ):ℂ_[p])) * ((d+m+1).choose (d+1):ℂ_[p]) +
        ((d+m+1).choose d:ℂ_[p]) * (z-1) := by
  have e := congrArg (Nat.cast (R:=ℂ_[p])) (Nat.choose_succ_right_eq (d+m+1) d)
  rw [show d+m+1-d=m+1 by omega,Nat.cast_mul,Nat.cast_mul,Nat.cast_succ,Nat.cast_succ] at e
  rw [Nat.choose_succ_succ (d+m+1) d,Nat.cast_add,Nat.cast_succ,Nat.cast_add]
  linear_combination -e
theorem coef_step (c z : ℂ_[p]) (n d : ℕ) (h : d ≤ n) :
    coef c z (n+1) (d+1) = (c*(z+n))*coef c z n (d+1) + coef c (z-1) n d := by
  rcases h.eq_or_lt with h|h
  · subst n
    simp [coef,Nat.choose_eq_zero_of_lt, rise_zero]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_lt h
  simp only [coef,show d+m+1+1-(d+1)=m+1 by omega,show d+m+1-(d+1)=m by omega,
    show d+m+1-d=m+1 by omega]
  rw [rise_succ z,rise_start,pow_succ]
  linear_combination (c^m*c*rise z m) * binom d m z
end GLPrime.DW.Normal
end
end
-- Normal.Transport
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable (D : Scale p) (A : End ℂ_[p] M)
def turn (t : ℕ) : End ℂ_[p] (ℕ → M) where
  toFun z y := D.c • (y • z y - t • z y) + A (z (y+1))
  map_add' u v := by
    ext y
    simp only [Pi.add_apply,smul_add,map_add,smul_sub]
    abel
  map_smul' a z := by
    ext y
    simp only [Pi.smul_apply,RingHom.id_apply,map_smul,smul_add,smul_sub]
    rw [smul_comm y,smul_comm t,smul_comm D.c a,smul_comm D.c a]
theorem turn_at (t : ℕ) (Z : ℕ → M) (y : ℕ) :
    turn D A t Z y = D.c • (y • Z y - t • Z y) + A (Z (y+1)) := rfl
theorem turn_cast (j n : ℕ) (Z : ℕ → M) (y : ℕ) :
    turn D A (j+n) Z y = (-D.c * ((j:ℂ_[p])-(y:ℂ_[p])+n)) • Z y + A (Z (y+1)) := by
  rw [turn_at,← Nat.cast_smul_eq_nsmul ℂ_[p],← Nat.cast_smul_eq_nsmul ℂ_[p] (j+n),
    ← sub_smul,smul_smul,Nat.cast_add]
  congr 2
  ring
def term (j : ℕ) (Z : ℕ → M) (n y d : ℕ) : M :=
  coef (-D.c) ((j:ℂ_[p])-(y:ℂ_[p])) n d • (A^d) (Z (y+d))
def flow (j n : ℕ) (Z : ℕ → M) (y : ℕ) : M :=
  ∑ d ∈ range (n+1), term D A j Z n y d
@[simp] theorem flow_nil (j : ℕ) (Z : ℕ → M) : flow D A j 0 Z = Z := by
  ext y
  simp [flow,term,coef,rise_zero]
theorem term_step (j n y : ℕ) (Z : ℕ → M) (d : ℕ) (h : d ≤ n) :
    term D A j Z (n+1) y (d+1) =
      (-D.c * ((j:ℂ_[p])-(y:ℂ_[p])+n)) • term D A j Z n y (d+1) +
        A (term D A j Z n (y+1) d) := by
  rw [term,term,term,coef_step _ _ _ _ h,map_smul,add_smul,smul_smul,
    pow_succ' A,mul_apply_eq_comp,Nat.cast_succ,sub_add_eq_sub_sub,show y+1+d=y+(d+1) by omega]
theorem flow_step (j n : ℕ) (Z : ℕ → M) :
    flow D A j (n+1) Z = turn D A (j+n) (flow D A j n Z) := by
  ext y
  rw [turn_cast,flow,sum_range_succ']
  rw [sum_congr rfl (fun d hd => term_step D A j n y Z d (Nat.le_of_lt_succ (mem_range.mp hd))),
    sum_add_distrib,← smul_sum,← map_sum]
  have e : term D A j Z (n+1) y 0 =
      (-D.c * ((j:ℂ_[p])-(y:ℂ_[p])+n)) • term D A j Z n y 0 := by
    rw [term,term,head,smul_smul]
  rw [e,add_right_comm,← smul_add,← sum_range_succ',sum_range_succ _ (n+1)]
  have u : term D A j Z n y (n+1) = 0 := by
    simp [term,coef,Nat.choose_eq_zero_of_lt]
  rw [u,add_zero]
  rfl
end GLPrime.DW.Normal
end
end
-- Normal.Extension
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable (D : Scale p) (A : End ℂ_[p] M)
def combine (K : ℕ → ℕ → M) (t : ℕ) : ℕ → M :=
  ∑ j ∈ range (t+1), flow D A j (t-j) (K j)
theorem combine_nil (K : ℕ → ℕ → M) : combine D A K 0 = K 0 := by simp [combine]
theorem combine_step (K : ℕ → ℕ → M) (t : ℕ) :
    combine D A K (t+1) = turn D A t (combine D A K t) + K (t+1) := by
  rw [combine,sum_range_succ,Nat.sub_self,flow_nil,combine,map_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [show t+1-i=t-i+1 by omega,flow_step,show i+(t-i)=t by omega]
def source (H : ℕ → ℕ → M) (Z : ℕ → M) : ℕ → ℕ → M
  | 0 => Z
  | t+1 => fun y => -(D.c • H t (y+1))
def extend (H : ℕ → ℕ → M) (Z : ℕ → M) := combine D A (source D H Z)
@[simp] theorem initial (H : ℕ → ℕ → M) (Z : ℕ → M) :
    extend D A H Z 0 = Z := by rw [extend,combine_nil,source]
theorem advance (H : ℕ → ℕ → M) (Z : ℕ → M) (t y : ℕ) :
    extend D A H Z (t+1) y = D.c • (y • extend D A H Z t y - t • extend D A H Z t y) +
      A (extend D A H Z t (y+1)) - D.c • H t (y+1) := by
  rw [extend,combine_step,Pi.add_apply,turn_at,source.eq_2]
  exact (sub_eq_add_neg _ _).symm
end GLPrime.DW.Normal
end
end
-- Normal.Control
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable [Mesh p] {D : Scale p} (g : Meter D M) {l r : ℕ} {A : End ℂ_[p] M}
theorem flow_ok (a : g.HasCost A r) {Z : ℕ → M} (h : g.RowsAt r l Z)
    (j n y : ℕ) :
    g.ok (l+r*y+(2*r+1)*n+extra p) (flow D A j n Z y) := by
  apply g.sum
  intro d hd
  rw [term,coef,mul_smul]
  apply g.small (IsUltrametricDist.norm_natCast_le_one _ _)
  refine g.mono ?_ (g.scale (fit D j y (n-d)) (g.power a d (h (y+d))))
  have b := Nat.mul_le_mul_left r (Nat.le_of_lt_succ (mem_range.mp hd))
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,one_mul]
  omega
theorem combine_ok (a : g.HasCost A r) {K : ℕ → ℕ → M}
    (h : ∀ t, g.RowsAt r (l+(2*r+1)*t) (K t)) (t y : ℕ) :
    g.ok (l+r*y+(2*r+1)*t+extra p) (combine D A K t y) := by
  rw [combine,Finset.sum_apply]
  apply g.sum
  intro j hj
  refine g.mono ?_ (flow_ok g a (h j) j (t-j) y)
  have b := Nat.mul_le_mul_left (2*r+1) (Nat.le_of_lt_succ (mem_range.mp hj))
  rw [Nat.mul_sub]
  omega
theorem extend_ok (a : g.HasCost A r) {Z : ℕ → M} {H : ℕ → ℕ → M}
    (h : ∀ t y, g.ok (l+r*(t+y)) (H t y)) (z : g.RowsAt r l Z) (t y : ℕ) :
    g.ok (l+charge p+extra p+(2*r+1)*(t+y)) (extend D A H Z t y) := by
  have w : ∀ j, g.RowsAt r (l+charge p+(2*r+1)*j) (source D H Z j) := by
    intro j y
    cases j with
    | zero => exact g.mono (by omega) (z y)
    | succ j =>
      rw [source]
      refine g.mono ?_ (g.neg (g.invPi (h j (y+1))))
      rw [Nat.mul_add,Nat.mul_succ,Nat.mul_succ,Nat.add_mul,Nat.mul_assoc,one_mul]
      omega
  refine g.mono ?_ (combine_ok g a w t y)
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right y (show r ≤ 2*r+1 by omega)
  omega
end GLPrime.DW.Normal
end
end
-- Normal.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable (D : Scale p) (S A : End ℂ_[p] M)
def wall : End ℂ_[p] (ℕ → M) where
  toFun z y := z y + S (z (y+1))
  map_add' u v := by ext y; simp only [Pi.add_apply,map_add]; abel
  map_smul' a z := by ext y; simp only [Pi.smul_apply,RingHom.id_apply,map_smul,smul_add]
theorem wall_at (z : ℕ → M) (y : ℕ) : wall S z y = z y + S (z (y+1)) := rfl
def shift1 : End ℂ_[p] (ℕ → M) where
  toFun z y := z (y+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem wall_shift (z : ℕ → M) : wall S (shift1 (p:=p) z) = shift1 (p:=p) (wall S z) := rfl
def Clear (H : ℕ → ℕ → M) := wall S (H 0) = 0 ∧ ∀ t,
  wall S (H (t+1)) = -(D.c • ((t+1) • H t))
theorem clear_iff (Z : ℕ → ℕ → M) :
    Clear D S Z ↔ ∀ t y, t • Z (t-1) y + D.pi • (Z t y + S (Z t (y+1))) = 0 := by
  have e (t : ℕ) :
      (∀ y, t • Z (t-1) y + D.pi • (Z t y + S (Z t (y+1))) = 0) ↔
        wall S (Z t) = -(D.c • (t • Z (t-1))) := by
    rw [funext_iff]
    apply forall_congr'
    intro y
    rw [Pi.neg_apply,Pi.smul_apply,Pi.smul_apply,wall_at,Scale.c,← smul_neg,
      eq_inv_smul_iff₀ D.pi_ne,eq_neg_iff_add_eq_zero,add_comm]
  simp_rw [e]
  constructor
  · rintro ⟨h,f⟩ (_|t)
    · simpa using h
    exact f t
  intro h
  exact ⟨by simpa using h 0,fun t => h (t+1)⟩
theorem wall_turn (a : Commute S A) (t : ℕ) (Z : ℕ → M) :
    wall S (turn D A (t+1) Z) = turn D A t (wall S Z) - D.c • Z := by
  ext y
  have e (x : M) : S (A x) = A (S x) := LinearMap.congr_fun a.eq x
  simp only [wall_at,turn_at,Pi.smul_apply,Pi.sub_apply,map_smul,map_add,map_sub,map_nsmul,
    smul_add,smul_sub,succ_nsmul,e]
  abel
theorem wall_start (a : Commute S A) {Z : ℕ → M} (z : wall S Z = 0) :
    wall S (turn D A 0 Z) = -(D.c • Z) := by
  have e : turn D A 0 Z = turn D A (0+1) Z + D.c • Z := by
    ext y
    simp only [turn_at,Pi.smul_apply,Pi.add_apply,smul_sub,zero_smul,
      Nat.zero_add,one_smul,smul_zero]
    abel
  rw [e,map_add,wall_turn D S A a,map_smul,z,map_zero,smul_zero,zero_sub,add_zero]
theorem advance_eq (H : ℕ → ℕ → M) (Z : ℕ → M) (t : ℕ) :
    extend D A H Z (t+1) = turn D A t (extend D A H Z t) - D.c • shift1 (p:=p) (H t) := by
  ext y
  exact advance D A H Z t y
end GLPrime.DW.Normal
end
end
-- Normal.Preserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable (D : Scale p) (S A : End ℂ_[p] M)
variable {H : ℕ → ℕ → M} {Z : ℕ → M}
theorem preserve (a : Commute S A) (h : Clear D S H) (z : wall S Z = 0) :
    Clear D S (extend D A H Z) := by
  refine ⟨by rw [initial,z],?_⟩
  intro t
  induction t with
  | zero =>
    rw [advance_eq,initial,map_sub,wall_start D S A a z,map_smul,wall_shift,h.1,
      map_zero,smul_zero,sub_zero,Nat.zero_add,one_smul]
  | succ t ih =>
    rw [advance_eq D A H Z (t+1),map_sub,wall_turn D S A a,ih,map_smul,wall_shift,h.2,
      map_neg,map_smul,map_nsmul,map_neg,map_smul,map_nsmul,advance_eq D A H Z t,
      succ_nsmul _ (t+1),smul_sub (t+1),smul_comm (t+1) D.c]
    simp only [smul_add,smul_sub,smul_neg]
    abel
theorem at_wall (h : Clear D S H) (t y : ℕ) :
    H t y + S (H t (y+1)) = -(D.c • (t • H (t-1) y)) := by
  cases t with
  | zero =>
    rw [zero_smul,smul_zero,neg_zero]
    exact congrFun h.1 y
  | succ t => exact congrFun (h.2 t) y
end GLPrime.DW.Normal
end
end
-- Normal.Tangent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable (D : Scale p) (S A : End ℂ_[p] M)
variable {H E : ℕ → ℕ → M}
def Tangent (E H : ℕ → ℕ → M) := ∀ t y,
  y • E t (y-1) + D.pi • (A (E t y) + S (E (t+1) y)) = H t y
theorem tangent_iff (z : Clear D S E) (t y : ℕ) :
    (y+1) • E t y + D.pi • (A (E t (y+1)) + S (E (t+1) (y+1))) = H t (y+1) ↔
    E (t+1) y = D.c • (y • E t y - t • E t y) + A (E t (y+1)) - D.c • H t (y+1) := by
  have b := eq_sub_of_add_eq' (at_wall D S z (t+1) y)
  rw [b,Nat.add_sub_cancel,add_comm _ (D.pi • _),← eq_sub_iff_add_eq,
    ← eq_inv_smul_iff₀ D.pi_ne]
  simp only [Scale.c,smul_sub,succ_nsmul,smul_add]
  constructor <;> intro q
  · apply sub_eq_zero.mp
    have w := sub_eq_zero.mpr q
    apply neg_eq_zero.mp
    convert w using 1
    abel
  · rw [q]
    abel
theorem determined (z : Clear D S E) (q : Tangent D S A E H) :
    E = extend D A H (E 0) := by
  funext t
  induction t with
  | zero => exact (initial D A H _).symm
  | succ t ih =>
    funext y
    rw [(tangent_iff D S A (H:=H) z t y).mp (q t (y+1)),advance,ih]
end GLPrime.DW.Normal
end
end
-- Normal.Axis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Normal
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
variable (D : Scale p) (S A : End ℂ_[p] M)
variable {H : ℕ → ℕ → M} {Z : ℕ → M}
theorem axis (a : Commute S A) (h : Clear D S H) (z : wall S Z = 0)
    (t : ℕ) : A (extend D A H Z t 0) + S (extend D A H Z (t+1) 0) = D.c • H t 0 := by
  have e := preserve D S A a h z
  have c (x : M) : S (A x) = A (S x) := LinearMap.congr_fun a.eq x
  induction t with
  | zero =>
    rw [advance,zero_smul,sub_zero,smul_zero,zero_add,map_sub,c,map_smul,
      ← add_sub_assoc,← map_add,at_wall D S e,zero_smul,smul_zero,neg_zero,map_zero,
      zero_sub]
    have b := at_wall D S h 0 0
    rw [zero_smul,smul_zero,neg_zero,add_eq_zero_iff_eq_neg] at b
    rw [b,smul_neg]
  | succ t ih =>
    rw [advance D A H Z (t+1) 0,zero_smul,zero_sub,map_sub,map_add,c,map_smul,map_smul,
      map_neg,map_nsmul,smul_neg,← add_sub_assoc,← add_assoc,add_right_comm,← map_add,
      at_wall D S e,map_neg,map_smul,map_nsmul,Nat.add_sub_cancel,← neg_add,← smul_add,
      ← smul_add,ih,smul_comm (t+1) D.c,← smul_neg,← smul_sub]
    have b := at_wall D S h (t+1) 0
    rw [Nat.add_sub_cancel] at b
    rw [← b,add_sub_cancel_right]
theorem solves (a : Commute S A) (h : Clear D S H) (z : wall S Z = 0) :
    Tangent D S A (extend D A H Z) H := by
  intro t y
  cases y with
  | zero => rw [zero_smul,zero_add,axis D S A a h z,Scale.c,smul_inv_smul₀ D.pi_ne]
  | succ y => exact (tangent_iff D S A (preserve D S A a h z) t y).mpr (advance D A H Z t y)
end GLPrime.DW.Normal
end
end
-- Wings.First
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
variable [Mesh p] {D : Scale p} (g : Meter D M) {S A : End ℂ_[p] M}
variable {l r : ℕ}
def Onto (S : End ℂ_[p] M) := ∀ {l x}, g.ok l x → ∃ y, g.ok l y ∧ S y = x
theorem row (s : Onto g S) {W : ℕ → M} (h : g.RowsAt r l W) :
    ∃ X : ℕ → M, g.RowsAt r l X ∧ wall S X = W := by
  let pick (x : M) (i : ℕ) := if a : g.ok i x then (s a).choose else 0
  have good {x : M} {i : ℕ} (a : g.ok i x) : g.ok i (pick x i) ∧ S (pick x i) = x := by
    rw [show pick x i = (s a).choose from dif_pos a]
    exact (s a).choose_spec
  let X : ℕ → M := Nat.rec (motive:=fun _ => M) 0 (fun n x => pick (W n-x) (l+r*n))
  have b : g.RowsAt r l X := by
    intro n
    induction n with
    | zero => exact g.zero _
    | succ n ih =>
      rw [Nat.mul_succ]
      exact g.mono (by omega) (good (g.sub (h n) ih)).1
  refine ⟨X,b,?_⟩
  ext n
  exact add_eq_of_eq_sub' (good (g.sub (h n) (b n))).2
theorem normalized (s : Onto g S) {H : ℕ → ℕ → M} (h : g.Table r r l H) :
    ∃ W, g.Table r r l W ∧ ∀ t, wall S (W t) = H t - if t=0 then 0 else W (t-1) := by
  let pick (K : ℕ → M) (i : ℕ) := if a : g.RowsAt r i K then (row g s a).choose else 0
  have good {K : ℕ → M} {i : ℕ} (a : g.RowsAt r i K) :
      g.RowsAt r i (pick K i) ∧ wall S (pick K i) = K := by
    rw [show pick K i = (row g s a).choose from dif_pos a]
    exact (row g s a).choose_spec
  let W : ℕ → ℕ → M := Nat.rec (motive:=fun _ => ℕ → M) (pick (H 0) (l+r*0))
    (fun t Z => pick (H (t+1)-Z) (l+r*(t+1)))
  have aux (t : ℕ) (u : g.RowsAt r (l+r*t) (W t)) :
      g.RowsAt r (l+r*(t+1)) (W (t+1)) ∧ wall S (W (t+1)) = H (t+1) - W t :=
    good (g.rows_sub (h (t+1)) (g.rows_mono u le_rfl (Nat.add_le_add_left
      (Nat.mul_le_mul_left r (Nat.le_succ t)) l)))
  have b : g.Table r r l W := by
    intro t
    induction t with
    | zero => exact (good (h 0)).1
    | succ t ih => exact (aux t ih).1
  refine ⟨W,b,?_⟩
  rintro (_|t)
  · rw [if_pos rfl,sub_zero]
    exact (good (h 0)).2
  rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel]
  exact (aux t (b t)).2
end GLPrime.DW.Wings
end
end
-- Wings.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
variable [Mesh p] {D : Scale p} (g : Meter D M) {S A : End ℂ_[p] M}
variable {l r : ℕ}
def Ueq (D : Scale p) (S : End ℂ_[p] M) (X H : ℕ → ℕ → M) :=
  ∀ t y, t • X (t-1) y + D.pi • (X t y + S (X t (y+1))) = H t y
theorem restore (s : Onto g S) {H : ℕ → ℕ → M} (h : g.Table r r l H) :
    ∃ L X, g.Table (r+1) (r+1) L X ∧ Ueq D S X H := by
  let K (t : ℕ) := (D.basis t)⁻¹ • D.c • H t
  have k : g.Table r r (l+charge p) K := by
    intro t y
    exact g.mono (by omega) (g.small (inv_basis D t) (g.invPi (h t y)))
  obtain ⟨W,b,u⟩ := normalized g s k
  let X (t : ℕ) := D.basis t • W t
  refine ⟨l+charge p+extra p,X,?_,?_⟩
  · intro t y
    refine g.mono ?_ (g.scale (basis_fit D t) (b t y))
    rw [Nat.add_mul,Nat.add_mul,one_mul,one_mul]
    omega
  intro t y
  change _ + D.pi • wall S (X t) y = H t y
  have a : wall S (X t) = D.c • H t - D.basis t • (if t=0 then 0 else W (t-1)) := by
    change wall S (_ • _) = _
    rw [map_smul,u,smul_sub]
    unfold K
    rw [smul_inv_smul₀ (D.basis_ne _)]
  rw [a,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_sub,Scale.c,smul_inv_smul₀ D.pi_ne]
  cases t with
  | zero => rw [if_pos rfl,Pi.zero_apply,smul_zero,smul_zero,zero_smul,zero_add,sub_zero]
  | succ t =>
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,D.basis_succ,← Nat.cast_succ,
      mul_smul,mul_smul,Scale.c,smul_inv_smul₀ D.pi_ne]
    unfold X
    rw [Pi.smul_apply,Nat.cast_smul_eq_nsmul]
    abel
end GLPrime.DW.Wings
end
end
-- Wings.Triple
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
abbrev Triple (M : Type) := ℕ → ℕ → ℕ → M
variable (D : Scale p) (A : End ℂ_[p] M)
def du (E : Triple M) (t y x : ℕ) :=
  t • E (t-1) y x + D.pi • (E t y x + E t (y+1) (x+1))
def dy (E : Triple M) (t y x : ℕ) :=
  y • E t (y-1) x + D.pi • (A (E t y x) + E (t+1) y (x+1))
def dx (E : Triple M) (t y x : ℕ) :=
  x • E t y (x-1) + D.pi • (E t y x + E (t+1) (y+1) x)
theorem du_clear (E : Triple M) :
    du D E = 0 ↔ Clear D (Y ℂ_[p] M) E := by
  rw [clear_iff,funext_iff]
  apply forall_congr'
  intro t
  exact funext_iff
theorem dy_eq (E H : Triple M) :
    dy D A E = H ↔ Tangent D (Y ℂ_[p] M) (lift ℂ_[p] M A) E H := by
  rw [Tangent,funext_iff]
  apply forall_congr'
  intro t
  exact funext_iff
theorem repair (n : ℕ) (F : ℕ → M) : n • F (n-1+1) = n • F n := by
  cases n <;> simp
theorem commute_u (E : Triple M) : du D (dx D E) = dx D (du D E) := by
  funext t y x
  simp only [du,dx,smul_add,Nat.add_sub_cancel]
  rw [smul_comm t x,smul_comm t D.pi,smul_comm t D.pi,smul_comm x D.pi,smul_comm x D.pi,
    repair t (fun i => E i (y+1) x),repair x (E t (y+1)),succ_nsmul,succ_nsmul]
  simp only [smul_add]
  abel
theorem commute_y (E : Triple M) : dy D A (dx D E) = dx D (dy D A E) := by
  funext t y x
  simp only [dy,dx,smul_add,Nat.add_sub_cancel,map_add,map_smul,map_nsmul]
  rw [smul_comm y x,smul_comm y D.pi,smul_comm y D.pi,smul_comm x D.pi,smul_comm x D.pi,
    repair y (fun i => E (t+1) i x),repair x (E (t+1) y),succ_nsmul,succ_nsmul]
  simp only [smul_add]
  abel
end GLPrime.DW.Wings
end
end
-- Wings.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
variable (D : Scale p) (A : End ℂ_[p] M)
variable {E H : Triple M}
theorem cross (E : Triple M) (t y x : ℕ) :
    dx D E t y (x+1) - dy D A E t (y+1) x =
      x • E t y x - y • E t y x + D.pi • (E t y (x+1) - A (E t (y+1) x)) := by
  simp only [dx,dy,Nat.add_sub_cancel,succ_nsmul,smul_add,smul_sub]
  abel
theorem agree_zero (u : du D E = 0) (v : du D H = 0)
    (b : ∀ x y, E 0 y (x+1) = H 0 y (x+1)) : E 0 = H 0 := by
  funext y x
  have e : E 0 y x + E 0 (y+1) (x+1) = 0 :=
    congrFun (congrFun ((du_clear D E).mp u).1 y) x
  have h : H 0 y x + H 0 (y+1) (x+1) = 0 :=
    congrFun (congrFun ((du_clear D H).mp v).1 y) x
  rw [b] at e
  exact add_right_cancel (e.trans h.symm)
theorem reduce_x (u : du D E = 0) (v : dy D A E = 0)
    (h : du D H = 0) (a : dy D A H = 0)
    (b : ∀ x y, x • E 0 y x - y • E 0 y x +
        D.pi • (E 0 y (x+1) - A (E 0 (y+1) x)) = H 0 y (x+1)) :
    dx D E = H := by
  have u' : du D (dx D E) = 0 := by
    rw [commute_u,u]
    ext t y x
    simp [dx]
  have v' : dy D A (dx D E) = 0 := by
    rw [commute_y,v]
    ext t y x
    simp [dx]
  have q : dx D E 0 = H 0 := by
    apply agree_zero D u' h
    intro x y
    have w := cross D A E 0 y x
    rw [v,Pi.zero_apply,Pi.zero_apply,Pi.zero_apply,sub_zero,b] at w
    exact w
  have r := determined D _ _ ((du_clear D _).mp u') ((dy_eq D A _ _).mp v')
  have s := determined D _ _ ((du_clear D _).mp h) ((dy_eq D A _ _).mp a)
  rw [q] at r
  exact r.trans s.symm
end GLPrime.DW.Wings
end
end
-- Wings.SolveX
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
variable (D : Scale p) (A : End ℂ_[p] M)
variable (J : End ℂ_[p] M) (H : Triple M)
def floorRow (y x : ℕ) : M := stripe D A J (fun x y => H 0 y x) x y
def endRow : Triple M := extend D (lift ℂ_[p] M A) 0 (floorRow D A J H)
theorem solution (a : A*J = 1) (b : J*A = 1) (h : du D H = 0) (v : dy D A H = 0) :
    du D (endRow D A J H) = 0 ∧ dy D A (endRow D A J H) = 0 ∧
      dx D (endRow D A J H) = H := by
  have e : wall (Y ℂ_[p] M) (floorRow D A J H) = 0 := by
    funext y x
    change floorRow D A J H y x + floorRow D A J H (y+1) (x+1) = 0
    rw [floorRow,floorRow,stripe_s,add_neg_cancel]
  have k : Clear D (Y ℂ_[p] M) (0:Triple M) := by simp [Clear]
  have c := (lift_commute (A)).symm
  have w := (du_clear D (endRow D A J H)).mpr (preserve D _ _ c k e)
  have u := (dy_eq D A (endRow D A J H) 0).mpr (solves D _ _ c k e)
  refine ⟨w,u,reduce_x D A w u h v ?_⟩
  intro x y
  rw [endRow,initial]
  apply stripe_eq D A J _ a b _ x y
  intro x y
  exact eq_neg_of_add_eq_zero_right (congrFun (congrFun ((du_clear D _).mp h).1 y) x)
end GLPrime.DW.Wings
end
end
-- Wings.Plane
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
variable [Mesh p] {D : Scale p} (g : Meter D M) {S A : End ℂ_[p] M}
variable {l r : ℕ}
def plane (r : ℕ) : Meter D (ℕ → M) where
  ok n x := g.RowsAt r n x
  zero _ := g.rows_zero
  mono e b := g.rows_mono b le_rfl e
  plus h b := g.rows_plus h b
  scale e b := g.rows_scale e b
theorem plane_cost (a : g.HasCost A r) : (plane g r).HasCost (lift ℂ_[p] M A) r :=
  fun h => g.rows_map a h
theorem onto_step (r : ℕ) : Onto (plane g r) (Y ℂ_[p] M) := by
  intro l x a
  let X : ℕ → M := Nat.rec (motive:=fun _ => M) 0 (fun n _ => x n)
  refine ⟨X,?_,rfl⟩
  rintro (_|n)
  · exact g.zero _
  rw [Nat.mul_succ]
  exact g.mono (by omega) (a n)
theorem solve_y (c : Commute S A) (a : g.HasCost A r) {H : ℕ → ℕ → M}
    (h : g.Table r r l H) (u : Clear D S H) :
    ∃ L X, g.Table (2*r+1) (2*r+1) L X ∧ Clear D S X ∧ Tangent D S A X H := by
  refine ⟨l+charge p+extra p,extend D A H 0,?_,preserve D S A c u (map_zero _),
    solves D S A c u (map_zero _)⟩
  intro t y
  rw [add_assoc _ (_ * t),← Nat.mul_add]
  refine extend_ok g a ?_ g.rows_zero t y
  intro i j
  rw [Nat.mul_add,← Nat.add_assoc]
  exact h i j
def Cube (r l : ℕ) (H : Triple M) := (plane g r).Table r r l H
theorem cube_raise {H : Triple M} {t : ℕ} (e : r ≤ t) (h : (plane g r).Table t t l H) :
    Cube g t l H := fun i j => g.rows_mono (h i j) e le_rfl
end GLPrime.DW.Wings
end
end
-- Wings.Costs
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Wings
open R40.PAdic R44 Rows Module
open OGP.Dw.Rows
variable {p : ℕ} [hp : Fact p.Prime]
variable {M : Type} [AddCommGroup M] [Module ℂ_[p] M]
open Bessel
open Normal
variable [Mesh p] {D : Scale p} (g : Meter D M) {S A : End ℂ_[p] M}
variable {l r : ℕ}
variable {J : End ℂ_[p] M} {H : Triple M}
theorem u_pre (h : Cube g r l H) :
    ∃ L X, Cube g (r+1) L X ∧ du D X = H := by
  obtain ⟨L,X,b,u⟩ := restore (plane g r) (onto_step g r) h
  refine ⟨L,X,cube_raise g (by omega) b,?_⟩
  funext t y
  exact u t y
theorem y_pre (a : g.HasCost A r) (h : Cube g r l H) (u : du D H = 0) :
    ∃ L X, Cube g (2*r+1) L X ∧ du D X = 0 ∧ dy D A X = H := by
  obtain ⟨L,X,b,k,v⟩ := solve_y (plane g r) (lift_commute A).symm (plane_cost g a) h
    ((du_clear D H).mp u)
  exact ⟨L,X,cube_raise g (by omega) b,(du_clear D _).mpr k,(dy_eq D A _ _).mpr v⟩
theorem x_pre (a : g.HasCost A r) (b : g.HasCost J r) (hr : 1 ≤ r) (ia : A*J = 1)
    (ib : J*A = 1) (h : Cube g r l H) (u : du D H = 0) (v : dy D A H = 0) :
    ∃ L X, Cube g (2*(3*r)+1) L X ∧ du D X = 0 ∧ dy D A X = 0 ∧ dx D X = H := by
  let L := l+r+charge p+extra p
  have t : (plane g (3*r)).RowsAt (3*r) L (floorRow D A J H) := by
    intro y x
    rw [Nat.add_assoc L,← Nat.mul_add,Nat.add_comm y x]
    refine stripe_ok D A J _ g hr a b ?_ x y
    intro i j
    rw [Nat.mul_add,← Nat.add_assoc,add_right_comm]
    simpa only [mul_zero,add_zero] using h 0 j i
  have d : g.HasCost A (3*r) := fun w => g.mono (by omega) (a w)
  have c : (plane g (3*r)).Table (2*(3*r)+1) (2*(3*r)+1) (L+charge p+extra p)
      (endRow D A J H) := by
    intro i j
    rw [add_assoc _ (_*i),← Nat.mul_add]
    exact extend_ok _ (plane_cost g d) (fun _ _ => (plane g _).zero _) t i j
  exact ⟨_,_,cube_raise g (by omega) c,solution D A J H ia ib u v⟩
end GLPrime.DW.Wings
end
end
-- Slots.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
abbrev E (f : Family) (p : ℕ) [Fact p.Prime] := End ℂ_[p] (f.Store p)
def down (p : ℕ) [Fact p.Prime] (v : f.V) : E f p where
  toFun x w := w v • x (Function.update w v (w v-1))
  map_add' x y := by ext w; simp [smul_add]
  map_smul' c x := by funext w; exact smul_comm (w v) c _
def take (p : ℕ) [Fact p.Prime] (v : f.V) (j : ℕ) : E f p :=
  pull p (fun w => Function.update w v j)
def join (p : ℕ) [Fact p.Prime] (v : f.V) : (ℕ → f.Store p) →ₗ[ℂ_[p]] f.Store p where
  toFun X w := X (w v) (Function.update w v 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem join_take (v : f.V) (x : f.Store p) : join p v (fun j => take p v j x) = x := by
  ext w
  simp [join,take,pull_at]
theorem take_next (v : f.V) (x : f.Store p) (n : ℕ) :
    take p v n (step p v x) = take p v (n+1) x := by
  ext w
  simp [take,step,pull_at,bump]
theorem take_down (v : f.V) (x : f.Store p) (n : ℕ) :
    take p v n (down p v x) = n • take p v (n-1) x := by
  ext w
  simp [take,pull_at,down]
theorem join_next (v : f.V) (X : ℕ → f.Store p) :
    step p v (join p v X) = join p v (fun j => X (j+1)) := by
  ext w
  simp [step,pull_at,join,bump]
theorem join_down (v : f.V) (X : ℕ → f.Store p) :
    down p v (join p v X) = join p v (fun j => j • X (j-1)) := by
  ext w
  simp [join,down]
structure Far (F : E f p) (v : f.V) : Prop where
  enter : ∀ j x, take p v j (F x) = F (take p v j x)
  leave : ∀ X, F (join p v X) = join p v (fun j => F (X j))
theorem far_step (e : v ≠ u) : Far (step p u) v := by
  constructor
  · intro j x
    ext w
    exact congrArg x (replace_bump e _ _)
  intro X
  ext w
  change X (bump u w v) (Function.update (bump u w) v 0) = X (w v) (bump u (Function.update w v 0))
  rw [bump_else e]
  exact congrArg (X (w v)) (replace_bump e _ _).symm
theorem far_down (e : v ≠ u) : Far (down p u) v := by
  constructor
  · intro j x
    ext w
    simp only [take,pull_at,down,LinearMap.coe_mk,AddHom.coe_mk,Function.update_of_ne e.symm]
    rw [Function.update_comm e]
  intro X
  ext w
  simp only [down,join,LinearMap.coe_mk,AddHom.coe_mk,Function.update_of_ne e,Function.update_of_ne e.symm]
  rw [Function.update_comm e]
end GLPrime.DW.Slots
end
end
-- Slots.Apart
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable {F G : E f p}
theorem Far.one (v : f.V) : Far (1:E f p) v := ⟨fun _ _ => rfl,fun _ => rfl⟩
theorem Far.add (a : Far F v) (b : Far G v) : Far (F+G) v := by
  constructor
  · intro j x; rw [LinearMap.add_apply,map_add,a.enter,b.enter,LinearMap.add_apply]
  intro X
  rw [LinearMap.add_apply,a.leave,b.leave,← map_add]
  rfl
theorem Far.mul (a : Far F v) (b : Far G v) : Far (F*G) v := by
  constructor
  · intro j x; rw [mul_apply_eq_comp,a.enter,b.enter,mul_apply_eq_comp]
  intro X
  rw [mul_apply_eq_comp,b.leave,a.leave]
  rfl
theorem Far.scale (a : Far F v) (c : ℂ_[p]) : Far (c • F) v := by
  constructor
  · intro j x;rw [LinearMap.smul_apply,map_smul,a.enter,LinearMap.smul_apply]
  intro X
  rw [LinearMap.smul_apply,a.leave,← map_smul]
  rfl
theorem Far.poly (a : Far F v) (P : ℤ[X]) : Far (plug F P) v := by
  constructor
  · intro j x
    exact plug_pass _ (a.enter j) P x
  intro X
  have e : ∀ Z, join p v (lift ℂ_[p] _ F Z) = F (join p v Z) :=
    fun Z => (a.leave Z).symm
  rw [← plug_pass _ e]
  congr 1
  funext i
  let z := LinearMap.proj (R:=ℂ_[p]) (φ:=fun _ : ℕ => f.Store p) i
  exact plug_pass z (S:=lift ℂ_[p] _ F) (T:=F) (fun _ => rfl) P X
theorem Far.with_step (a : Far F v) : Commute F (step p v) := by
  ext x w
  have h := a.enter (w v+1) x
  have k := a.enter (w v) (step p v x)
  rw [take_next,← h] at k
  have e := congrFun k w
  rw [take,pull_at,take,pull_at,Function.update_eq_self] at e
  exact e
theorem Far.with_down (a : Far F v) : Commute F (down p v) := by
  ext x w
  have k := a.enter (w v) (down p v x)
  rw [take_down,map_nsmul,← a.enter] at k
  have e := congrFun k w
  rw [take,pull_at,Pi.smul_apply,take,pull_at,Function.update_eq_self] at e
  exact e
end GLPrime.DW.Slots
end
end
-- Slots.Lower
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable (D : Scale p) (u : f.V)
def lower := D.c • down p u
theorem lower_at (x : f.Store p) (w : f.Addr) :
    lower D u x w = D.c • (w u • x (Function.update w u (w u-1))) := rfl
theorem lower_vanish (n : ℕ) (x : f.Store p) (w : f.Addr) (h : w u < n) :
    (lower D u ^ n) x w = 0 := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,lower_at]
    by_cases e : w u = 0
    · rw [e,zero_smul,smul_zero]
    rw [ih _ (by rw [Function.update_self]; omega),smul_zero,smul_zero]
theorem lower_value (n : ℕ) (x : f.Store p) (w : f.Addr) (h : n ≤ w u) :
    (lower D u ^ n) x w =
      up D (w u+1-n) n • x (Function.update w u (w u-n)) := by
  induction n generalizing w with
  | zero => simp [up]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,lower_at,ih _ (by rw [Function.update_self]; omega),
      Function.update_self,Function.update_idem,← Nat.cast_smul_eq_nsmul ℂ_[p],
      smul_smul,smul_smul,show w u-1+1-n=w u+1-(n+1) by omega,
      show w u-1-n=w u-(n+1) by omega,up,up,pow_succ,Nat.ascFactorial_succ,
      show w u+1-(n+1)+n=w u by omega,Nat.cast_mul]
    congr 1
    ring
variable [Mesh p]
def stable (r l : ℕ) (x : f.Store p) := ∀ k : ℕ, normedFine D r l ((lower D u ^ k) x)
theorem stable_norm {r l : ℕ} {x : f.Store p} (a : stable D u r l x) :
    normedFine D r l x := by simpa using a 0
theorem norm_stable {r l : ℕ} {x : f.Store p} (a : normedFine D r l x) :
    stable D u (r+1) (l+Bessel.extra p) x := by
  intro k w
  by_cases h : k ≤ w u
  · rw [lower_value D u k x w h,norm_smul]
    apply (mul_le_mul ((up_norm D _ _).trans (Bessel.basis_fit D _)) (a _)
      (norm_nonneg _) (pow_nonneg (base_posFine D).le _)).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ (base_largeFine D).le
    have z := mass_update u (w u-k) w
    have b := Nat.mul_le_mul_left r (show mass (Function.update w u (w u-k)) ≤ mass w by omega)
    rw [Nat.add_mul,one_mul]
    omega
  rw [lower_vanish D u k x w (by omega),norm_zero]
  exact pow_nonneg (base_posFine D).le _
end GLPrime.DW.Slots
end
end
-- Slots.Rewind
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable (D : Scale p) (u : f.V)
def headOp : E f p := 1 + lower D u
theorem head_at (x : f.Store p) (w : f.Addr) :
    headOp D u x w = x w + D.c • (w u • x (Function.update w u (w u-1))) := rfl
theorem head_inj : Function.Injective (headOp D u) := by
  intro x y h
  funext w
  generalize e : w u = n
  induction n generalizing w with
  | zero =>
    have b := congrFun h w
    rw [head_at,head_at,e,zero_smul,zero_smul,smul_zero,add_zero,add_zero] at b
    exact b
  | succ n ih =>
    have b := congrFun h w
    rw [head_at,head_at,e,ih (Function.update w u (n+1-1)) (by rw [Function.update_self,Nat.add_sub_cancel])] at b
    exact add_right_cancel b
def rewind (x : f.Store p) : f.Store p := by
  let T (w : f.Addr) : ℕ → ℂ_[p] := Nat.rec (motive:=fun _ => ℂ_[p])
    (x (Function.update w u 0))
    (fun i b => x (Function.update w u (i+1)) - D.c • ((i+1) • b))
  exact fun w => T w (w u)
theorem rewind_at (x : f.Store p) (w : f.Addr) (n : ℕ) :
    rewind D u x (Function.update w u (n+1)) =
      x (Function.update w u (n+1)) - D.c • ((n+1) • rewind D u x (Function.update w u n)) := by
  simp only [rewind,Function.update_self,Function.update_idem]
theorem rewind_law (x : f.Store p) : headOp D u (rewind D u x) = x := by
  funext w
  rw [head_at]
  have b := rewind_at D u x w
  cases e : w u with
  | zero =>
    rw [zero_smul,smul_zero,add_zero]
    simp only [rewind,e]
    change x (Function.update w u 0) = x w
    rw [← e,Function.update_eq_self]
  | succ n =>
    have r := b n
    rw [show Function.update w u (n+1) = w by rw [← e,Function.update_eq_self]] at r
    rw [r,Nat.add_sub_cancel,sub_add_cancel]
def revOp : E f p where
  toFun := rewind D u
  map_add' x y := head_inj D u (by rw [map_add,rewind_law,rewind_law,rewind_law])
  map_smul' c x := head_inj D u (by rw [map_smul,rewind_law,rewind_law];rfl)
theorem head_rev (x : f.Store p) : headOp D u (revOp D u x) = x := rewind_law D u x
theorem rev_head (x : f.Store p) : revOp D u (headOp D u x) = x :=
  head_inj D u (head_rev D u _)
end GLPrime.DW.Slots
end
end
-- Slots.Control
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable (D : Scale p) (u : f.V)
variable [Mesh p] {r l : ℕ} {x : f.Store p}
theorem rev_bound (a : stable D u r l x) : stable D u r l (revOp D u x) := by
  intro k w
  let d := baseFine D ^ (l+r*mass w)
  have t (n : ℕ) : ∀ i : ℕ, w u < i+n → ‖(lower D u ^ i) (revOp D u x) w‖ ≤ d := by
    induction n with
    | zero =>
      intro i h
      rw [lower_vanish D u i _ w h,norm_zero]
      exact pow_nonneg (base_posFine D).le _
    | succ n ih =>
      intro i h
      have e : (lower D u ^ i) (revOp D u x) w =
          (lower D u ^ i) x w - (lower D u ^ (i+1)) (revOp D u x) w := by
        apply eq_sub_of_add_eq
        rw [pow_succ,mul_apply_eq_comp,← Pi.add_apply,← map_add]
        change (lower D u ^ i) (headOp D u (revOp D u x)) w = _
        rw [head_rev]
      rw [e,sub_eq_add_neg]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans
      rw [norm_neg]
      exact max_le (a i w) (ih _ (by omega))
  exact t (w u+1) k (by omega)
theorem stable_step (e : v ≠ u) (a : stable D u r l x) :
    stable D u r (l+r) (step p v x) := by
  intro i
  have h : Commute (lower D u) (step p v) := ((far_down e).scale D.c).with_step
  have e0 := LinearMap.congr_fun (h.pow_left i).eq x
  rw [mul_apply_eq_comp,mul_apply_eq_comp] at e0
  rw [e0]
  exact normed_stepFine D (a i) v
end GLPrime.DW.Slots
end
end
-- Slots.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable (D : Scale p) (u v : f.V)
abbrev multR (f : Family) (p : ℕ) [Fact p.Prime] := plug (f.baseS p) f.R
def rootU : E f p := down p u + D.pi • (1 + multR f p * step p v)
def rootV : E f p := down p v + D.pi • (multR f p * step p u)
def recip : E f p := -(revOp D u * step p v)
theorem rootU_at (x : f.Store p) :
    rootU D u v x = down p u x + D.pi • (x + multR f p (step p v x)) := rfl
theorem rootV_at (x : f.Store p) :
    rootV D u v x = down p v x + D.pi • multR f p (step p u x) := rfl
theorem recip_at (x : f.Store p) : recip D u v x = -(revOp D u (step p v x)) := rfl
theorem far_U {z : f.V} (a : z ≠ u) (b : z ≠ v) (c : z ≠ none) :
    Far (rootU D u v) z :=
  (far_down a).add (((Far.one z).add (((far_step c).poly _).mul (far_step b))).scale _)
theorem far_V {z : f.V} (a : z ≠ u) (b : z ≠ v) (c : z ≠ none) :
    Far (rootV D u v) z :=
  (far_down b).add ((((far_step c).poly _).mul (far_step a)).scale _)
theorem root_iff (x : f.Store p) :
    rootU D u v x = 0 ↔ headOp D u x = -(multR f p (step p v x)) := by
  rw [rootU_at,add_comm,← eq_neg_iff_add_eq_zero,← eq_inv_smul_iff₀ D.pi_ne,smul_neg,
    eq_neg_iff_add_eq_zero]
  change _ ↔ x + D.pi⁻¹ • down p u x = _
  rw [eq_neg_iff_add_eq_zero,add_right_comm]
end GLPrime.DW.Slots
end
end
-- Slots.Reciprocal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable (D : Scale p) {x : f.Store p}
theorem free_eq {F G : E f p} (a : Commute F G) (x : f.Store p) :
    F (G x) = G (F x) := LinearMap.congr_fun a.eq x
theorem stepR (v : f.V) (x : f.Store p) :
    step p v (multR f p x) = multR f p (step p v x) :=
  plug_pass _ (step_step _ _) _ _
theorem head_R (a : u ≠ none) (x : f.Store p) :
    headOp D u (multR f p x) = multR f p (headOp D u x) := by
  have b : Far (headOp D u) none :=
    (Far.one none).add ((far_down a.symm).scale _)
  exact plug_pass _ (free_eq b.with_step) _ _
theorem left_inv (h : rootU D u v x = 0) : recip D u v (multR f p x) = x := by
  rw [recip_at,stepR,← map_neg,← (root_iff D u v x).mp h,rev_head]
theorem right_inv (a : u ≠ none) (h : rootU D u v x = 0) : multR f p (recip D u v x) = x := by
  apply head_inj D u
  rw [head_R D a,recip_at,map_neg,head_rev,(root_iff D u v _).mp h,map_neg]
theorem stays (a : u ≠ none) (h : rootU D u v x = 0) :
    rootU D u v (recip D u v x) = 0 := by
  rw [root_iff,← stepR,right_inv D a h,recip_at,map_neg,head_rev]
theorem past {F : E f p} (a : u ≠ none) (c : Commute F (rootU D u v))
    (e : Commute F (f.baseS p)) (h : rootU D u v x = 0) (z : F x = 0) :
    F (recip D u v x) = 0 := by
  have q : rootU D u v (F (recip D u v x)) = 0 := by
    rw [free_eq c.symm,stays D a h,map_zero]
  rw [← left_inv D q,← plug_pass F (free_eq e) f.R,right_inv D a h,z,map_zero]
end GLPrime.DW.Slots
end
end
-- Slots.Commute
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Slots
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
variable (D : Scale p) {x : f.Store p}
theorem base_step (v : f.V) : Commute (step p v) (f.baseS p) := by
  ext x : 1; exact step_step _ _ x
theorem base_R (f : Family) (p : ℕ) [Fact p.Prime] : Commute (multR f p) (f.baseS p) := by
  symm
  ext x : 1
  exact stepR _ x
theorem base_U (a : u ≠ none) (v : f.V) : Commute (rootU D u v) (f.baseS p) :=
  (far_down a.symm).with_step.add_left
    (((Commute.one_left _).add_left ((base_R f p).mul_left (base_step v))).smul_left _)
theorem base_V (b : v ≠ none) (u : f.V) : Commute (rootV D u v) (f.baseS p) :=
  (far_down b.symm).with_step.add_left (((base_R f p).mul_left (base_step u)).smul_left _)
theorem bracket (v : f.V) (x : f.Store p) :
    step p v (down p v x) = down p v (step p v x) + x := by
  ext w
  simp only [down,step,pull_at,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,bump,
    Function.update_self,Function.update_idem,Nat.add_sub_cancel,Function.update_eq_self,
    succ_nsmul]
  cases h : w v with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel,show Function.update w v (n+1) = w by rw [← h,Function.update_eq_self]]
theorem root_cross (a : u ≠ none) (b : v ≠ none) (e : u ≠ v) :
    Commute (rootV D u v) (rootU D u v) := by
  ext x : 1
  have d (t : f.V) (s : t ≠ none) (z : f.Store p) :
      down p t (multR f p z) = multR f p (down p t z) :=
    plug_pass _ (free_eq (far_down s.symm).with_step) _ _
  rw [mul_apply_eq_comp,mul_apply_eq_comp,rootU_at,rootV_at,rootV_at,rootU_at]
  simp only [map_add,map_smul,d u a,d v b,stepR,bracket,
    free_eq (far_down (p:=p) e).with_down,smul_add,step_step u v]
  abel
end GLPrime.DW.Slots
end
end
-- Prior.Space
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Prior
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
structure Space (D : Scale p) (u v : f.V) where
  V : Submodule ℂ_[p] (f.Store p)
  a : u ≠ none
  b : v ≠ none
  e : u ≠ v
  ker : ∀ x ∈ V, rootU D u v x = 0
  step_ok : ∀ x ∈ V, f.baseS p x ∈ V
  rev_ok : ∀ x ∈ V, recip D u v x ∈ V
variable (L : Space D u v)
def start (D : Scale p) (a : u ≠ none) (b : v ≠ none) (e : u ≠ v) : Space D u v where
  V := LinearMap.ker (rootU D u v) ⊓ LinearMap.ker (rootV D u v)
  a := a
  b := b
  e := e
  ker _ h := h.1
  step_ok := by
    intro x h
    have r : rootU D u v x = 0 := h.1
    have s : rootV D u v x = 0 := h.2
    exact ⟨(free_eq (base_U D a v) x).trans (by rw [r,map_zero]),
      (free_eq (base_V D b u) x).trans (by rw [s,map_zero])⟩
  rev_ok _ h := ⟨stays D a h.1,past D a (root_cross D a b e) (base_V D b u) h.1 h.2⟩
structure Compatible (D : Scale p) (u v : f.V) (F : E f p) : Prop where
  B : Commute F (f.baseS p)
  U : Commute F (rootU D u v)
def adjoin {F : E f p} (c : Compatible D u v F) : Space D u v where
  V := L.V ⊓ LinearMap.ker F
  a := L.a
  b := L.b
  e := L.e
  ker x h := L.ker x h.1
  step_ok x h := ⟨L.step_ok _ h.1,(free_eq c.B x).trans
    (by rw [show F x = 0 from h.2,map_zero])⟩
  rev_ok x h := ⟨L.rev_ok _ h.1,past D L.a c.U c.B (L.ker _ h.1) h.2⟩
def S := (f.baseS p).restrict L.step_ok
def J := (recip D u v).restrict L.rev_ok
theorem S_val (x : L.V) : (S L x).val = f.baseS p x.val := rfl
theorem J_val (x : L.V) : (J L x).val = recip D u v x.val := rfl
theorem plug_val (P : ℤ[X]) (x : L.V) :
    (plug (S L) P x).val = plug (f.baseS p) P x.val :=
  plug_pass L.V.subtype (S:=S L) (T:=f.baseS p) (S_val L) _ _
theorem J_R : J L * plug (S L) f.R = 1 := by
  ext x : 1
  apply Subtype.ext
  rw [mul_apply_eq_comp,J_val,plug_val]
  exact left_inv D (L.ker x.val x.property)
theorem R_J : plug (S L) f.R * J L = 1 := by
  ext x : 1
  apply Subtype.ext
  rw [mul_apply_eq_comp,plug_val,J_val]
  exact right_inv D L.a (L.ker x.val x.property)
end GLPrime.DW.Prior
end
end
-- Prior.Unused
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Prior
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
variable (L : Space D u v)
variable {z : f.V} {F : E f p}
structure Free (z : f.V) : Prop where
  off : z ≠ none
  enter : ∀ n x, x ∈ L.V → take p z n x ∈ L.V
  leave : ∀ X : ℕ → f.Store p, (∀ n, X n ∈ L.V) → join p z X ∈ L.V
theorem start_free (D : Scale p) (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    (o : z ≠ none) (j : z ≠ u) (k : z ≠ v) : Free (start D a b e) z := by
  have r := far_U D u v j k o
  have s := far_V D u v j k o
  constructor
  · exact o
  · intro n x h
    change _ ∈ LinearMap.ker (rootU D u v) ⊓ LinearMap.ker (rootV D u v)
    exact ⟨(r.enter n x).symm.trans (by rw [show rootU D u v x = 0 from h.1,map_zero]),
      (s.enter n x).symm.trans (by rw [show rootV D u v x = 0 from h.2,map_zero])⟩
  intro X h
  have c : (fun j => rootU D u v (X j)) = 0 := funext (fun i => (h i).1)
  have d : (fun j => rootV D u v (X j)) = 0 := funext (fun i => (h i).2)
  exact ⟨(r.leave X).trans (by rw [c,map_zero]),(s.leave X).trans (by rw [d,map_zero])⟩
theorem still_free (c : Compatible D u v F) (b : Far F z) (h : Free L z) :
    Free (adjoin L c) z := by
  refine ⟨h.off,?_,?_⟩
  · intro n x t
    exact ⟨h.enter n x t.1,(b.enter n x).symm.trans (by rw [show F x = 0 from t.2,map_zero])⟩
  intro X t
  have w : (fun j => F (X j)) = 0 := funext (fun i => (t i).2)
  exact ⟨h.leave X (fun i => (t i).1),(b.leave X).trans (by rw [w,map_zero])⟩
theorem compatible (c : Commute F (f.baseS p)) (a : Far F u) (b : Far F v) :
    Compatible D u v F := by
  refine ⟨c,a.with_down.add_right (((Commute.one_right _).add_right
    (Commute.mul_right ?_ b.with_step)).smul_right _)⟩
  ext x : 1
  exact plug_pass _ (free_eq c) _ _
end GLPrime.DW.Prior
end
end
-- Prior.Meter
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Prior
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
variable (L : Space D u v)
variable [Mesh p] {r l : ℕ}
def raw (f : Family) (D : Scale p) (r : ℕ) : Meter D (f.Store p) where
  ok n x := normedFine D r n x
  zero n w := by
    change ‖(0:ℂ_[p])‖ ≤ _
    rw [norm_zero]
    exact pow_nonneg (base_posFine _).le _
  mono e h := normed_monoFine D h le_rfl e
  plus := by
    intro k x y h t w
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h w) (t w))
  scale := by
    intro k s x c b h w
    change ‖c * x w‖ ≤ _
    rw [norm_mul,show k+s+r*mass w = s+(k+r*mass w) by omega,pow_add]
    exact mul_le_mul b (h w) (norm_nonneg _) (pow_nonneg (base_posFine D).le _)
def gauge (r : ℕ) : Meter D L.V where
  ok n x := stable D u r n x.val
  zero := by
    intro n k
    change normedFine D _ _ ((lower D u ^ k) (0:f.Store p))
    rw [map_zero]
    exact (raw f D r).zero _
  mono := fun e b i => normed_monoFine D (b i) le_rfl e
  plus := by
    intro l x y a b k
    rw [Submodule.coe_add,map_add]
    exact (raw f D r).plus (a k) (b k)
  scale := by
    intro l r' x c h b k
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact (raw f D r).scale h (b k)
theorem S_cost (r : ℕ) : (gauge L r).HasCost (S L) r := by
  intro l x h
  exact stable_step D u L.a.symm h
theorem J_cost (r : ℕ) : (gauge L r).HasCost (J L) r := by
  intro l x h
  change stable D u _ _ (J L x).val
  rw [J_val,recip_at]
  have a := rev_bound D u (stable_step D u L.e.symm h)
  intro k
  rw [map_neg]
  exact (raw f D r).neg (a k)
theorem factor_cost (P Q : ℤ[X]) (r : ℕ) :
    (gauge L r).HasCost (plug (S L) P) (r*P.natDegree) ∧
    (gauge L r).HasCost (plug (S L) Q * J L) (r+r*Q.natDegree) := by
  refine ⟨plug_costFine _ _ (S_cost L r) P,?_⟩
  intro l x h
  rw [mul_apply_eq_comp,← Nat.add_assoc]
  exact plug_costFine _ _ (S_cost L r) Q (J_cost L r h)
end GLPrime.DW.Prior
end
end
-- Prior.Factor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Prior
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
variable (L : Space D u v)
theorem J_comm (P : ℤ[X]) : Commute (J L) (plug (S L) P) := by
  change J L * plug (S L) P = plug (S L) P * J L
  calc
    _ = J L * plug (S L) P * (plug (S L) f.R * J L) := by rw [R_J,mul_one]
    _ = _ := by
      rw [← mul_assoc,mul_assoc _ (plug _ P),← map_mul,mul_comm P,map_mul,
        ← mul_assoc,J_R,one_mul]
theorem factor_inv {P Q : ℤ[X]} (e : P*Q = f.R) :
    plug (S L) P * (plug (S L) Q * J L) = 1 ∧
    plug (S L) Q * J L * plug (S L) P = 1 := by
  constructor
  · rw [← mul_assoc,← map_mul,e,R_J]
  rw [mul_assoc,(J_comm L P).eq,← mul_assoc,← map_mul,mul_comm Q,e,R_J]
variable [Mesh p] {r l : ℕ}
theorem factor_together {P Q : ℤ[X]} (e : P*Q = f.R) {d : ℕ}
    (a : r*P.natDegree ≤ d) (b : r+r*Q.natDegree ≤ d) :
    ∃ T : End ℂ_[p] L.V, (gauge L r).HasCost (plug (S L) P) d ∧
      (gauge L r).HasCost T d ∧ plug (S L) P * T = 1 ∧ T * plug (S L) P = 1 := by
  have w := factor_cost L P Q r
  exact ⟨_,fun h => (gauge L r).mono (Nat.add_le_add_left a _) (w.1 h),
    fun h => (gauge L r).mono (Nat.add_le_add_left b _) (w.2 h),factor_inv L e⟩
end GLPrime.DW.Prior
end
end
-- Prior.Read
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Prior
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
variable (L : Space D u v)
variable [Mesh p] {r l : ℕ}
open Bessel
theorem take_size (z : f.V) {x : f.Store p} (h : normedFine D r l x) (i : ℕ) :
    normedFine D r (l+r*i) (take p z i x) := by
  intro w
  apply (h (Function.update w z i)).trans
  apply pow_le_pow_right₀ (base_largeFine D).le
  have b := mass_update z i w
  have s := Nat.mul_le_mul_left r (show mass (Function.update w z i) ≤ mass w+i by omega)
  rw [Nat.mul_add] at s
  omega
theorem join_size (z : f.V) {X : ℕ → f.Store p} (h : ∀ i, normedFine D r (l+r*i) (X i)) :
    normedFine D r l (join p z X) := by
  intro w
  apply (h (w z) (Function.update w z 0)).trans
  have b := mass_update z 0 w
  rw [add_zero] at b
  rw [add_assoc,Nat.add_comm (r*w z),← Nat.mul_add,b]
theorem read_size {x : f.Store p} (h : normedFine D r l x) (w z : f.V) (t i : ℕ) :
    normedFine D r (l+r*t+r*i) (take p z i (take p w t x)) :=
  take_size z (take_size w h t) i
theorem join_two {X : ℕ → ℕ → f.Store p} (w z : f.V)
    (h : ∀ t i, normedFine D r (l+r*t+r*i) (X t i)) :
    normedFine D r l (join p w (fun t => join p z (X t))) :=
  join_size _ (fun t => join_size _ (h t))
theorem read_boost {x : L.V} {j : ℕ} (h : normedFine D r l x.val) (a : l+extra p ≤ j) :
    (gauge L (r+1)).ok j x :=
  (gauge L (r+1)).mono a (norm_stable D u h)
theorem join_relax {x : L.V} {s : ℕ} (h : (gauge L r).ok l x) (a : r ≤ s) :
    normedFine D s l x.val := normed_monoFine D (stable_norm D u h) a le_rfl
end GLPrime.DW.Prior
end
end
-- OpenPart.Two
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.OpenPart
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
def pack (p : ℕ) [Fact p.Prime] (u v : f.V) :
    Array2 (f.Store p) →ₗ[ℂ_[p]] f.Store p where
  toFun X := join p u (fun t => join p v (X t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def read (p : ℕ) [Fact p.Prime] (u v : f.V) :
    f.Store p →ₗ[ℂ_[p]] Array2 (f.Store p) where
  toFun x t y := take p v y (take p u t x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem pack_at (u v : f.V) (X : Array2 (f.Store p)) :
    pack p u v X = join p u (fun t => join p v (X t)) := rfl
theorem read_at (u v : f.V) (x : f.Store p) (t y : ℕ) :
    read p u v x t y = take p v y (take p u t x) := rfl
theorem pack_read (u v : f.V) (x : f.Store p) : pack p u v (read p u v x) = x := by
  change join p u (fun t => join p v (fun y => take p v y (take p u t x))) = x
  simp only [join_take]
variable (X : Array2 (f.Store p))
theorem pack_u (u v : f.V) :
    step p u (pack p u v X) = pack p u v (fun t => X (t+1)) := join_next u (fun t => join p v (X t))
theorem pack_v (e : u ≠ v) :
    step p v (pack p u v X) = pack p u v (fun t y => X t (y+1)) := by
  simp only [pack_at]
  rw [(far_step e).leave]
  simp only [join_next]
theorem pack_du (u v : f.V) :
    down p u (pack p u v X) = pack p u v (fun t y => t • X (t-1) y) := by
  simp only [pack_at]
  rw [join_down]
  simp only [← map_nsmul]
  rfl
theorem pack_dv (e : u ≠ v) :
    down p v (pack p u v X) = pack p u v (fun t y => y • X t (y-1)) := by
  simp only [pack_at]
  rw [(far_down e).leave]
  simp only [join_down]
theorem pack_other {F : E f p} (a : Far F u) (b : Far F v) :
    F (pack p u v X) = pack p u v (fun t y => F (X t y)) := by
  simp only [pack_at]
  rw [a.leave]
  simp only [b.leave]
theorem pack_poly (a : u ≠ none) (b : v ≠ none) (P : ℤ[X]) :
    plug (f.baseS p) P (pack p u v X) = pack p u v (fun t y => plug (f.baseS p) P (X t y)) :=
  pack_other X ((far_step a).poly _) ((far_step b).poly _)
end GLPrime.DW.OpenPart
end
end
-- OpenPart.Back
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.OpenPart
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
theorem unpack_U (D : Scale p) (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    (x : f.Store p) (t y : ℕ) :
    read p u v (rootU D u v x) t y =
      t • read p u v x (t-1) y +
        D.pi • (read p u v x t y + multR f p (read p u v x t (y+1))) := by
  rw [rootU_at,map_add,map_smul,map_add,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    Pi.add_apply,Pi.add_apply]
  have r : Far (multR f p) u := (far_step a).poly _
  have s : Far (multR f p) v := (far_step b).poly _
  simp only [read_at,take_down,map_nsmul,r.enter,s.enter,
    (far_step (p:=p) e).enter,take_next]
theorem push_U (D : Scale p) (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    {H X : Array2 (f.Store p)} (h : Ueq D (multR f p) X H) :
    rootU D u v (pack p u v X) = pack p u v H := by
  rw [rootU_at,pack_du,pack_v _ e,multR,pack_poly _ a b,← map_add,← map_smul,← map_add]
  exact congrArg (pack p u v) (funext fun t => funext (h t))
theorem pull_null (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    (n : rootU D u v x = 0) : Clear D (multR f p) (read p u v x) := by
  rw [clear_iff]
  intro t y
  rw [← unpack_U D a b e,n,map_zero]
  rfl
theorem push_null (a : u ≠ none) (b : v ≠ none) (e : u ≠ v) {X : Array2 (f.Store p)}
    (n : Clear D (multR f p) X) : rootU D u v (pack p u v X) = 0 := by
  have w : Ueq D (multR f p) X 0 := (clear_iff D _ _).mp n
  rw [push_U D a b e w,map_zero]
theorem push_V (D : Scale p) (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    {H X : Array2 (f.Store p)} (h : Tangent D (multR f p) 0 X H) :
    rootV D u v (pack p u v X) = pack p u v H := by
  rw [rootV_at,pack_dv _ e,pack_u,multR,pack_poly _ a b,← map_smul,← map_add]
  apply congrArg (pack p u v)
  funext t y
  simpa only [Pi.smul_apply,Pi.add_apply,multR,LinearMap.zero_apply,zero_add] using h t y
end GLPrime.DW.OpenPart
end
end
-- OpenPart.Start
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.OpenPart
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open Family (Live solve_live)
variable [Mesh p] {r : ℕ}
theorem read_table (u v : f.V) {l : ℕ} (h : normedFine D r l x) :
    (raw f D r).Table r r l (read p u v x) :=
  fun t y => read_size h u v t y
theorem pack_size (u v : f.V) {l s : ℕ} {X : Array2 (f.Store p)}
    (a : r ≤ s) (h : (raw f D r).Table s s l X) :
    normedFine D s l (pack p u v X) :=
  join_two u v (fun t y => normed_monoFine D (h t y) a le_rfl)
theorem open_first (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    (i : Live p f.R) (d : r*f.R.natDegree ≤ pitch p) (h : tameFine D r x) :
    ∃ y, tameFine D (r+1) y ∧ rootU D u v y = x := by
  obtain ⟨l,g⟩ := h
  have s : Onto (raw f D r) (multR f p) := fun h => solve_live D f.R i d h
  obtain ⟨L,X,k,t⟩ := restore (raw f D r) s (read_table u v g)
  exact ⟨_,⟨_,pack_size u v (by omega) k⟩,(push_U D a b e t).trans (pack_read u v x)⟩
theorem open_second (a : u ≠ none) (b : v ≠ none) (e : u ≠ v)
    (n : rootU D u v x = 0) (h : tameFine D r x) :
    ∃ y, tameFine D (2*r+1) y ∧ rootU D u v y = 0 ∧ rootV D u v y = x := by
  obtain ⟨l,g⟩ := h
  have zero : (raw f D r).HasCost 0 r := fun _ => (raw f D r).zero _
  obtain ⟨L,X,k,q,t⟩ := solve_y (raw f D r) (Commute.zero_right (multR f p))
    zero (read_table u v g) (pull_null a b e n)
  exact ⟨_,⟨_,pack_size u v (by omega) k⟩,push_null a b e q,
    (push_V D a b e t).trans (pack_read u v x)⟩
end GLPrime.DW.OpenPart
end
end
-- Kloosterman.Triple
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
structure Trio (f : Family) where
  t : f.V
  y : f.V
  x : f.V
  t0 : t ≠ none
  y0 : y ≠ none
  x0 : x ≠ none
  ty : t ≠ y
  tx : t ≠ x
  yx : y ≠ x
variable (C : Trio f) (D : Scale p) (A : ℤ[X])
def Trio.out (z : f.V) := z ≠ C.t ∧ z ≠ C.y ∧ z ≠ C.x
def Trio.ft : E f p := down p C.t + D.pi • (1+step p C.y * step p C.x)
def Trio.fy : E f p := down p C.y + D.pi • (plug (f.baseS p) A + step p C.t * step p C.x)
def Trio.fx : E f p := down p C.x + D.pi • (1+step p C.t * step p C.y)
theorem Trio.far {z : f.V} (e : z ≠ none) (a : C.out z) :
    Far (C.ft D) z ∧ Far (C.fy D A) z ∧ Far (C.fx D) z := by
  obtain ⟨h,k,w⟩ := a
  exact ⟨(far_down h).add (((Far.one z).add ((far_step k).mul (far_step w))).scale _),
    (far_down k).add ((((far_step e).poly A).add ((far_step h).mul (far_step w))).scale _),
    (far_down w).add (((Far.one z).add ((far_step h).mul (far_step k))).scale _)⟩
theorem Trio.base :
    Commute (C.ft D) (f.baseS p) ∧ Commute (C.fy D A) (f.baseS p) ∧
      Commute (C.fx D) (f.baseS p) := by
  have a : Commute (plug (f.baseS p) A) (f.baseS p) := by
    symm
    ext x : 1
    exact plug_pass _ (step_step _ _) _ _
  exact ⟨(far_down C.t0.symm).with_step.add_left
      (((Commute.one_left _).add_left ((base_step C.y).mul_left (base_step C.x))).smul_left _),
    (far_down C.y0.symm).with_step.add_left
      ((a.add_left ((base_step C.t).mul_left (base_step C.x))).smul_left _),
    (far_down C.x0.symm).with_step.add_left
      (((Commute.one_left _).add_left ((base_step C.t).mul_left (base_step C.y))).smul_left _)⟩
def Trio.pack3 (p : ℕ) [Fact p.Prime] : Triple (f.Store p) →ₗ[ℂ_[p]] f.Store p where
  toFun X := join p C.t (fun t => pack p C.y C.x (X t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def Trio.read3 (p : ℕ) [Fact p.Prime] : f.Store p →ₗ[ℂ_[p]] Triple (f.Store p) where
  toFun H t := read p C.y C.x (take p C.t t H)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem Trio.pack3_at (X : Triple (f.Store p)) :
    C.pack3 p X = join p C.t (fun t => pack p C.y C.x (X t)) := rfl
theorem Trio.read3_at (H : f.Store p) (t y x : ℕ) :
    C.read3 p H t y x = take p C.x x (take p C.y y (take p C.t t H)) := rfl
theorem Trio.pack_read (H : f.Store p) : C.pack3 p (C.read3 p H) = H := by
  rw [pack3_at]
  change join p C.t (fun t => pack p C.y C.x (read p C.y C.x (take p C.t t H))) = H
  simp only [OpenPart.pack_read,join_take]
end GLPrime.DW.Kloosterman
end
end
-- Kloosterman.Push
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
namespace Trio
variable (C : Trio f) (D : Scale p) (A : ℤ[X])
variable (X : Triple (f.Store p))
theorem pack_t : step p C.t (C.pack3 p X) = C.pack3 p (fun t => X (t+1)) := by
  rw [pack3_at,pack3_at,join_next]
theorem pack_y : step p C.y (C.pack3 p X) = C.pack3 p (fun t y => X t (y+1)) := by
  rw [pack3_at,pack3_at,(far_step C.ty).leave]
  simp only [pack_u]
theorem pack_x : step p C.x (C.pack3 p X) = C.pack3 p (fun t y x => X t y (x+1)) := by
  rw [pack3_at,pack3_at,(far_step C.tx).leave]
  simp only [pack_v _ C.yx]
theorem pack_dt : down p C.t (C.pack3 p X) = C.pack3 p (fun t y x => t • X (t-1) y x) := by
  rw [pack3_at,pack3_at,join_down]
  simp only [← map_nsmul]
  rfl
theorem pack_dy : down p C.y (C.pack3 p X) = C.pack3 p (fun t y x => y • X t (y-1) x) := by
  rw [pack3_at,pack3_at,(far_down C.ty).leave]
  simp only [pack_du]
theorem pack_dx : down p C.x (C.pack3 p X) = C.pack3 p (fun t y x => x • X t y (x-1)) := by
  rw [pack3_at,pack3_at,(far_down C.tx).leave]
  simp only [pack_dv _ C.yx]
theorem pack_A : plug (f.baseS p) A (C.pack3 p X) =
    C.pack3 p (fun t y x => plug (f.baseS p) A (X t y x)) := by
  rw [pack3_at,pack3_at,((far_step C.t0).poly A).leave]
  simp only [pack_poly _ C.y0 C.x0]
theorem push_t : C.ft D (C.pack3 p X) = C.pack3 p (du D X) := by
  simp only [ft,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,one_apply_eq_self,
    pack_dt,pack_x,pack_y,← map_add,← map_smul]
  rfl
theorem push_y : C.fy D A (C.pack3 p X) = C.pack3 p (dy D (plug (f.baseS p) A) X) := by
  simp only [fy,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    pack_dy,pack_x,pack_t,pack_A,← map_add,← map_smul]
  rfl
theorem push_x : C.fx D (C.pack3 p X) = C.pack3 p (dx D X) := by
  simp only [fx,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,one_apply_eq_self,
    pack_dx,pack_y,pack_t,← map_add,← map_smul]
  rfl
end Trio
end GLPrime.DW.Kloosterman
end
end
-- Kloosterman.Pull
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
namespace Trio
variable (C : Trio f) (D : Scale p) (A : ℤ[X])
theorem pull_t (X : f.Store p) : C.read3 p (C.ft D X) = du D (C.read3 p X) := by
  funext t y x
  simp only [read3_at,ft,du,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    one_apply_eq_self,map_add,map_smul,take_down,map_nsmul,(far_step (p:=p) C.ty).enter,
    (far_step (p:=p) C.tx).enter,(far_step (p:=p) C.yx).enter,take_next]
theorem pull_y (X : f.Store p) :
    C.read3 p (C.fy D A X) = dy D (plug (f.baseS p) A) (C.read3 p X) := by
  funext t y x
  simp only [read3_at,fy,dy,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp,
    map_add,map_smul,take_down,map_nsmul,(far_down (p:=p) C.ty).enter,
    (far_step (p:=p) C.tx).enter,(far_step (p:=p) C.yx).enter,take_next,((far_step (p:=p) C.t0).poly A).enter,
    ((far_step (p:=p) C.y0).poly A).enter,((far_step (p:=p) C.x0).poly A).enter]
end Trio
end GLPrime.DW.Kloosterman
end
end
-- Kloosterman.Restricted
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
namespace Trio
variable (C : Trio f) (L : Space D u v)
structure Loose : Prop where
  t : Free L C.t
  y : Free L C.y
  x : Free L C.x
def forget (Z : Triple L.V) : Triple (f.Store p) := fun t y x => (Z t y x).val
theorem forget_inj : Function.Injective (forget L) := by
  intro X Y h
  funext t y x
  exact Subtype.ext (congrFun (congrFun (congrFun h t) y) x)
theorem forget_zero : forget L 0 = 0 := rfl
def grab (a : C.Loose L) (X : L.V) : Triple L.V := fun t y x =>
  ⟨_,a.x.enter x _ (a.y.enter y _ (a.t.enter t _ X.property))⟩
theorem forget_grab (a : C.Loose L) (X : L.V) :
    forget L (C.grab L a X) = C.read3 p X.val := rfl
theorem in_old (a : C.Loose L) (Z : Triple L.V) :
    C.pack3 p (forget L Z) ∈ L.V := by
  rw [pack3_at]
  apply a.t.leave
  intro t
  rw [pack_at]
  apply a.y.leave
  intro y
  exact a.x.leave _ (fun x => (Z t y x).property)
theorem forget_du (Z : Triple L.V) : forget L (du D Z) = du D (forget L Z) := rfl
theorem forget_dx (Z : Triple L.V) : forget L (dx D Z) = dx D (forget L Z) := rfl
theorem forget_dy (A : ℤ[X]) (Z : Triple L.V) :
    forget L (dy D (plug (S L) A) Z) = dy D (plug (f.baseS p) A) (forget L Z) := by
  funext t y x
  simp only [forget,dy,Submodule.coe_add,Submodule.coe_smul_of_tower,plug_val]
theorem initial_t (a : C.Loose L) {X : L.V} (n : C.ft D X.val = 0) :
    du D (C.grab L a X) = 0 := by
  apply forget_inj L
  rw [forget_du,forget_grab,← pull_t,n,map_zero,forget_zero]
theorem initial_y (A : ℤ[X]) (a : C.Loose L) {X : L.V} (n : C.fy D A X.val = 0) :
    dy D (plug (S L) A) (C.grab L a X) = 0 := by
  apply forget_inj L
  rw [forget_dy,forget_grab,← pull_y,n,map_zero,forget_zero]
end Trio
end GLPrime.DW.Kloosterman
end
end
-- Kloosterman.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
namespace Trio
variable (C : Trio f) (L : Space D u v)
variable [Mesh p] {r l d : ℕ}
theorem grab_ok (a : C.Loose L) {X : L.V} (b : normedFine D r l X.val) (e : r ≤ d) :
    Cube (gauge L (r+1)) d (l+Bessel.extra p) (C.grab L a X) := by
  intro t y x
  refine read_boost L (take_size C.x (read_size b C.t C.y t y) x) ?_
  have := Nat.mul_le_mul_right t e
  have := Nat.mul_le_mul_right y e
  have := Nat.mul_le_mul_right x e
  omega
theorem packed_ok {Z : Triple L.V} (e : r ≤ d) (h : Cube (gauge L r) d l Z) :
    normedFine D d l (C.pack3 p (forget L Z)) := by
  rw [pack3_at]
  apply join_size
  intro t
  exact join_two _ _ (fun y x => join_relax L (h t y x) e)
theorem push_t_zero {Z : Triple L.V} (h : du D Z = 0) :
    C.ft D (C.pack3 p (forget L Z)) = 0 := by
  rw [push_t,← forget_du,h,forget_zero,map_zero]
theorem push_y_zero (A : ℤ[X]) {Z : Triple L.V} (h : dy D (plug (S L) A) Z = 0) :
    C.fy D A (C.pack3 p (forget L Z)) = 0 := by
  rw [push_y,← forget_dy,h,forget_zero,map_zero]
end Trio
end GLPrime.DW.Kloosterman
end
end
-- Kloosterman.Lifts
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
namespace Trio
variable (C : Trio f) (L : Space D u v)
variable [Mesh p] {r l d : ℕ}
variable {X : L.V}
theorem lift_t (a : C.Loose L) (h : tameFine D r X.val) :
    ∃ z ∈ L.V, tameFine D (r+1) z ∧ C.ft D z = X.val := by
  obtain ⟨l,b⟩ := h
  obtain ⟨l',Z,g,q⟩ := u_pre _ (C.grab_ok L a b le_rfl)
  refine ⟨_,C.in_old L a Z,⟨_,C.packed_ok L le_rfl g⟩,?_⟩
  rw [push_t,← forget_du,q,forget_grab,pack_read]
theorem lift_y (a : C.Loose L) {A : ℤ[X]} (e : r+1 ≤ d) (c : (r+1)*A.natDegree ≤ d)
    (n : C.ft D X.val = 0) (h : tameFine D r X.val) :
    ∃ z ∈ L.V, tameFine D (2*d+1) z ∧ C.ft D z = 0 ∧ C.fy D A z = X.val := by
  obtain ⟨l,b⟩ := h
  have m : (gauge L (r+1)).HasCost (plug (S L) A) d := fun h =>
    (gauge L _).mono (Nat.add_le_add_left c _) (plug_costFine _ _ (S_cost L _) A h)
  obtain ⟨l',Z,g,q,s⟩ := y_pre _ m (C.grab_ok L a b (by omega : r ≤ d)) (C.initial_t L a n)
  refine ⟨_,C.in_old L a Z,⟨_,C.packed_ok L (by omega) g⟩,C.push_t_zero L q,?_⟩
  rw [push_y,← forget_dy,s,forget_grab,pack_read]
theorem lift_x (a : C.Loose L) {A B : ℤ[X]} (k : A*B = f.R)
    (c : (r+1)*A.natDegree ≤ d) (w : (r+1)+(r+1)*B.natDegree ≤ d)
    (n : C.ft D X.val = 0) (m : C.fy D A X.val = 0) (h : tameFine D r X.val) :
    ∃ z ∈ L.V, tameFine D (2*(3*d)+1) z ∧ C.ft D z = 0 ∧ C.fy D A z = 0 ∧ C.fx D z = X.val := by
  obtain ⟨l,b⟩ := h
  obtain ⟨T,ca,cb,ia,ib⟩ := factor_together L k c w
  obtain ⟨l',Z,g,q,s,t⟩ := x_pre _ ca cb (by omega) ia ib
    (C.grab_ok L a b (by omega : r ≤ d)) (C.initial_t L a n) (C.initial_y L A a m)
  refine ⟨_,C.in_old L a Z,⟨_,C.packed_ok L (by omega) g⟩,C.push_t_zero L q,
    C.push_y_zero L A s,?_⟩
  rw [push_x,← forget_dx,t,forget_grab,pack_read]
end Trio
end GLPrime.DW.Kloosterman
end
end
-- Kloosterman.Extend
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Kloosterman
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
namespace Trio
variable (C : Trio f) (L : Space D u v)
variable (A : ℤ[X]) (a : C.out u) (b : C.out v)
def addTrio (a : C.out u) (b : C.out v) : Space D u v :=
  let t := C.far D A L.a a
  let r := C.far D A L.b b
  let g := C.base D A
  adjoin (adjoin (adjoin L (compatible g.1 t.1 r.1))
    (compatible g.2.1 t.2.1 r.2.1)) (compatible g.2.2 t.2.2 r.2.2)
theorem mem_add (x : f.Store p) :
    x ∈ (C.addTrio L A a b).V ↔ x ∈ L.V ∧ C.ft D x = 0 ∧ C.fy D A x = 0 ∧ C.fx D x = 0 :=
  ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,fun h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩⟩
theorem free_add {z : f.V} (h : Free L z) (g : C.out z) :
    Free (C.addTrio L A a b) z := by
  have q := C.far D A h.off g
  unfold addTrio
  dsimp only
  apply still_free _ _ q.2.2
  apply still_free _ _ q.2.1
  apply still_free _ _ q.1
  exact h
end Trio
end GLPrime.DW.Kloosterman
end
end
-- Marker.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Marker
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
variable (L : Space D u v) (i : f.I)
def place (X : Array2 L.V) : f.Store p :=
  pack p (ax i true) (ax i false) (applyAll L.V.subtype X)
def grab (b : ∀ z, Free L (ax i z)) (x : L.V) : Array2 L.V := fun j k =>
  ⟨_,(b false).enter k _ ((b true).enter j _ x.property)⟩
theorem read_grab (b : ∀ z, Free L (ax i z)) (x : L.V) :
    applyAll L.V.subtype (grab L i b x) = slice i x.val := by
  funext j k w
  apply congrArg x.val
  exact Function.update_comm (show ax i false ≠ ax i true by simp [ax]) _ _ _
theorem place_grab (b : ∀ z, Free L (ax i z)) (x : L.V) :
    place L i (grab L i b x) = x.val := pack_read (ax i true) (ax i false) x.val
theorem place_mem (b : ∀ z, Free L (ax i z)) (X : Array2 L.V) :
    place L i X ∈ L.V := by
  rw [place,pack_at]
  exact (b true).leave _ (fun j => (b false).leave _ (fun k => (X j k).property))
def atOrigin := (pull p (OGP.Dw.Family.put i 0 0)).comp L.V.subtype
theorem slice_place (X : Array2 L.V) : slice i (place L i X) = applyAll (atOrigin L i) X := by
  funext j k w
  have h (a : f.Addr) : place L i X a = (X (a (ax i true)) (a (ax i false))).val (OGP.Dw.Family.put i 0 0 a) := by
    change (X (a (ax i true)) (Function.update a (ax i true) 0 (ax i false))).val (OGP.Dw.Family.put i 0 0 a) = _
    rw [Function.update_of_ne (show ax i false ≠ ax i true by simp [ax])]
  change place L i X (OGP.Dw.Family.put i j k w) = (X j k).val (OGP.Dw.Family.put i 0 0 w)
  rw [h,put_j,put_k,put_put]
theorem atOrigin_S (x : L.V) :
    atOrigin L i (S L x) = f.baseS p (atOrigin L i x) :=
  pull_step (fun z => Ne.symm (outer_none i z)) 0 0 x.val
theorem place_eq (t : Bool) (X : Array2 L.V) :
    pairOp D i t (place L i X) =
      place L i (blockOp D (S L) (f.pair i).P (f.pair i).odd t X) := by
  apply slice_injective i
  have e := slice_diff D (fun _ => 0) i t (place L i X)
  change slice i (pairOp D i t (place L i X)) = _ at e
  rw [e,slice_place,slice_place]
  funext j k
  exact (block_pass D _ (atOrigin_S L i) _ _ _ X j k).symm
end GLPrime.DW.Marker
end
end
-- Marker.Norm
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Marker
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
variable (L : Space D u v) (i : f.I)
variable (b : ∀ z, Free L (ax i z)) {x : L.V}
theorem grab_null (h : pairOp D i true x.val = 0) :
    DU D (S L) (f.pair i).P (f.pair i).odd (grab L i b x) = 0 := by
  have e := slice_diff D (fun _ => 0) i true x.val
  change slice i (pairOp D i true x.val) = _ at e
  rw [h,onPair,block_true] at e
  funext j k
  apply Subtype.ext
  have w := DU_pass D L.V.subtype (S:=S L) (T:=f.baseS p) (S_val L)
    (f.pair i).P (f.pair i).odd (grab L i b x) j k
  rw [read_grab,← e] at w
  exact w
variable [Mesh p] {r t l : ℕ}
theorem grab_ok (h : normedFine D r l x.val) :
    (gauge L (r+1)).Table (r+1) (r+1) (l+Bessel.extra p) (grab L i b x) := by
  intro j k
  refine read_boost L (read_size h (ax i true) (ax i false) j k) ?_
  rw [Nat.add_mul,Nat.add_mul,one_mul,one_mul]
  omega
theorem place_ok (e : r ≤ t) {X : Array2 L.V}
    (h : (gauge L r).Table t t l X) : normedFine D t l (place L i X) :=
  join_two _ _ (fun j k => join_relax L (h j k) e)
end GLPrime.DW.Marker
end
end
-- Marker.Mark
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Marker
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine)
variable {p : ℕ} [hp : Fact p.Prime] {f : Family}
variable {u v : f.V}
open Slots
variable {D : Scale p}
open Prior Normal Wings
variable {x : f.Store p}
open OpenPart
variable (L : Space D u v) (i : f.I)
variable (b : ∀ z, Free L (ax i z)) {x : L.V}
variable [Mesh p] {r t d : ℕ}
theorem price_ge {Q : ℤ[X]} (P : Block Q) (r : ℕ) : r ≤ P.price r r :=
  (P.width_le _).trans ((Nat.le_add_right _ _).trans (P.price_le _ _))
include b in
theorem first (o : (f.pair i).odd = false) (c : (f.pair i).price (r+1) (r+1) ≤ t)
    (h : tameFine D r x.val) :
    ∃ y ∈ L.V, tameFine D t y ∧ pairOp D i true y = x.val := by
  obtain ⟨l,h⟩ := h
  have n : (f.pair i).odd = true → 2 < p := by simp [o]
  obtain ⟨X,_,a,g⟩ := first_pre _ (f.pair i) _ (S_cost L _) n c (grab_ok L i b h)
  refine ⟨_,place_mem L i b X,⟨_,place_ok L i ((price_ge _ _).trans c) a⟩,?_⟩
  rw [place_eq,block_true,g,place_grab]
include b in
theorem second (o : (f.pair i).odd = false) (c : (f.pair i).price (r+1) (r+1) ≤ t)
    (k : required p d (f.pair i) (r+1) (r+1) ≤ pitch p) (e : pitch p ≤ d*t)
    (n : pairOp D i true x.val = 0) (h : tameFine D r x.val) :
    ∃ y ∈ L.V, tameFine D t y ∧ pairOp D i true y = 0 ∧ pairOp D i false y = x.val := by
  obtain ⟨l,h⟩ := h
  have n' : (f.pair i).odd = true → 2 < p := by simp [o]
  obtain ⟨X,_,a,g,y⟩ := second_pre _ _ (f.pair i) _ (S_cost L _) (J_cost L _) (J_R L)
    (R_J L) n' c k e (grab_ok L i b h) (grab_null L i b n)
  refine ⟨_,place_mem L i b X,⟨_,place_ok L i ((price_ge _ _).trans c) a⟩,?_,?_⟩
  · rw [place_eq,block_true,g]
    rfl
  rw [place_eq,block_false,y,place_grab]
end GLPrime.DW.Marker
end
end
-- Binary.Chart
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.DW.Binary
open OGP.Dw (Family)
open OGP.Dw.Family OGP.Dw.Rows
open R40.PAdic R44 Rows Polynomial Module
open Family (normedFine tameFine normed_monoFine normed_stepFine Live)
open Slots Prior Kloosterman
structure Chart where
  R : ℤ[X]
  A : ℤ[X]
  B : ℤ[X]
  cofactor : ℤ[X]
  eq : A * cofactor = R
  mark : Block R
  regular : mark.odd = false
  posR : positiveCoeffs R
  posA : positiveCoeffs A
  posB : positiveCoeffs B
  posM : ∀ j, positiveCoeffs (mark.P.coeff j)
variable (Z : Chart) (w : ℕ)
abbrev Label (w : ℕ) := Bool ⊕ Fin w × Option Bool
def system : Family where
  G := Label w
  I := Unit
  gf := inferInstance
  gi := inferInstance
  bf := inferInstance
  bi := inferInstance
  root := .inl true
  R := Z.R
  active := fun _ => true
  initial := rfl
  pair := fun _ => Z.mark
def gate (b : Bool) : (system Z w).V := ga (.inl b)
def flag (b : Bool) : (system Z w).V := ax () b
def slot (i : Fin w) (b : Option Bool) : (system Z w).V := ga (.inr (i,b))
def triple (i : Fin w) : Trio (system Z w) where
  t := slot Z w i none
  y := slot Z w i (some true)
  x := slot Z w i (some false)
  t0 := by intro h; cases h
  y0 := by intro h; cases h
  x0 := by intro h; cases h
  ty := by intro h; cases h
  tx := by intro h; cases h
  yx := by intro h; cases h
theorem size : Fintype.card (system Z w).V = w+1+2*(w+2) := by
  change Fintype.card (Option (Label w ⊕ Unit × Bool)) = _
  simp only [Label,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,Fintype.card_unit]
  omega
theorem distinct : gate Z w true ≠ gate Z w false := by intro h; cases h
theorem off (b : Bool) : gate Z w b ≠ none := by intro h; cases h
theorem mark_off (b : Bool) : flag Z w b ≠ none := by intro h; cases h
theorem mark_ne : flag Z w true ≠ flag Z w false := by intro h; cases h
theorem fresh (i : Fin w) (b : Bool) : (triple Z w i).out (gate Z w b) := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h
variable {p : ℕ} [hp : Fact p.Prime] (D : Scale p)
def action : (system Z w).V → E (system Z w) p
  | none => 0
  | some (.inl (.inl true)) => rootU D (gate Z w true) (gate Z w false)
  | some (.inl (.inl false)) => rootV D (gate Z w true) (gate Z w false)
  | some (.inl (.inr (i,none))) => (triple Z w i).ft D
  | some (.inl (.inr (i,some true))) => (triple Z w i).fy D Z.A
  | some (.inl (.inr (i,some false))) => (triple Z w i).fx D
  | some (.inr (i,b)) => pairOp D i b
end GLPrime.DW.Binary
end
end
