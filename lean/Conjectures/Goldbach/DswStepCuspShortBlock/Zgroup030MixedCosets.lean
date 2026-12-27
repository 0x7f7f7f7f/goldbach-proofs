import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup029TorusFourier

section zMixedCosets

/-! Representatives for the nonsplit torus modulo scalars. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)


def pointMat : Pt K → Lin K
  | none => swap K
  | some x => lift ⟨1,0,x,1⟩ (by simp [Arr.det])

def coset (p : Pt K) := B.den (pointMat p)

lemma coset_pair (p : Pt K) :
    ((B.tor (B.coset p)).val.c,(B.tor (B.coset p)).val.d)=column p := by
  have he : B.den (B.tor (B.coset p))=B.den (pointMat p) := by
    have h := B.den_tor 1 (B.coset p)
    rw [B.den_one,one_mul,one_mul] at h
    exact h
  obtain ⟨hc,hd⟩ := B.den_inj he
  rw [hc,hd]
  cases p <;> rfl

lemma coset_exists (w : Eˣ) : ∃ p : Pt K, ∃ u : Kˣ, incl K E u*B.coset p=w := by
  obtain ⟨c,d⟩ := B.tor_form w
  have hn : ((B.tor w).val.c,(B.tor w).val.d) ≠ 0 := by
    rintro he
    rw [Prod.mk_eq_zero] at he
    exact det_ne (B.tor w) (by simp [Arr.det,he])
  obtain ⟨u,hu⟩ := normalize hn
  let p := proj ((B.tor w).val.c,(B.tor w).val.d)
  refine ⟨p,u,?_⟩
  have hv : rescale u ((B.tor (B.coset p)).val.c,(B.tor (B.coset p)).val.d)=
      ((B.tor w).val.c,(B.tor w).val.d) := by rw [B.coset_pair]; exact hu
  have he := (B.tor_form (B.coset p)).2
  apply Units.ext
  rw [rescale,Prod.mk.injEq] at hv
  rw [Units.val_mul,← d,← hv.1,← hv.2,map_mul,map_mul,← he]
  change (algebraMap K E) (u:K)*_=_
  ring

lemma coset_bij : Function.Bijective (fun z : Pt K × Kˣ => incl K E z.2 * B.coset z.1) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro w
    obtain ⟨p,u,h⟩ := B.coset_exists w
    exact ⟨(p,u),h⟩
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_units,Fintype.card_units,B.deg.card]
  have := Fintype.card_pos (α:=K)
  exact (Nat.sub_eq_of_eq_add (by
    rw [Nat.add_mul,one_mul,Nat.mul_sub_one]
    have := Nat.le_self_pow (show 2 ≠ 0 by decide) (Fintype.card K)
    rw [sq] at *
    omega)).symm

lemma push_sum {f : Lin K → ℂ} (hf : Orbit f) (a : Lin K) :
    B.push f a=Fintype.card Kˣ*∑ p, f (a*B.tor (B.coset p)) := by
  let e := Equiv.ofBijective _ B.coset_bij
  rw [push,← Equiv.sum_comp e (fun z => f (a*B.tor z)),Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  change (∑ u, f (a*B.tor (incl K E u*B.coset p)))=_
  simp only [map_mul,B.tor_incl,← mul_assoc,← center_comm]
  simp only [mul_assoc,hf.underCenter,sum_const,nsmul_eq_mul,card_univ]

end DSWBlock.Lin.Basis

end

end zMixedCosets

section zMixedFactors

/-! The forward and backward kernels on the affine orbits. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

variable {f : Lin K → ℂ}

def factor (t : Kˣ) := t/detU (B.tor (B.coset (some t)))

lemma factor_bound {χ : MulChar K ℂ} (hn : χ ≠ 1) :
    ‖∑ t : Kˣ, χ (B.factor t:K)‖ ≤ 2*Real.sqrt (Fintype.card K) := by
  have he (t : Kˣ) : (B.factor t:K)=(t:K)/Algebra.norm K ((algebraMap K E) (t:K)*B.r+1) := by
    rw [factor,Units.val_div_eq_div_val]
    congr 1
    apply (algebraMap K E).injective
    rw [B.tor_det,B.deg.norm,show (B.coset (some (t:K)):E)=(algebraMap K E) (t:K)*B.r+1 by
      simp [coset,pointMat,den]]
  simp only [he]
  exact skew_scale B.deg B.away hn

lemma factor_inv_bound {χ : MulChar K ℂ} (hn : χ ≠ 1) :
    ‖∑ t : Kˣ, χ (↑(B.factor t)⁻¹:K)‖ ≤ 2*Real.sqrt (Fintype.card K) := by
  have he : ∀ u : Kˣ, χ (↑u⁻¹:K)=χ⁻¹ (u:K) := fun _ => by simp [MulChar.inv_apply']
  simp only [he]
  exact B.factor_bound (inv_ne_one.mpr hn)

lemma forward (hf : Orbit f) (x t : Kˣ) :
    B.push f (pair x*scale t)=B.push f (scale (x*B.factor t)) := by
  rw [B.push_scale hf]
  have he : B.den (pair x*scale t)=B.coset (some t) := Units.ext (by
    simp [coset,den,Arr.dil,pointMat])
  have hd : detU (pair x*scale t)=x*t := Units.ext (by simp [Arr.det,Arr.dil])
  rw [ratioU,he,hd,factor,mul_div_assoc]

lemma backward (hf : Orbit f) (x t : Kˣ) :
    f (scale x*B.tor (B.coset (some t)))=f (pair (x*(B.factor t)⁻¹)) := by
  obtain ⟨hc,hd⟩ := Prod.mk.inj (B.coset_pair (some (t:K)))
  change (B.tor _).val.c=(t:K) at hc
  change (B.tor _).val.d=1 at hd
  rw [hf.aff (by simp [Arr.dil,hc]) (by simp [Arr.dil,hd]),← aff_unit f (x*(B.factor t)⁻¹)]
  congr 1
  rw [dist,Units.val_mul,Arr.det_mul]
  simp [Arr.dil,hc,hd,factor,div_eq_mul_inv,mul_assoc]
  left
  simp [Arr.det]

lemma push_eval (hf : Orbit f) (x : Kˣ) : B.push f (scale x)=Fintype.card Kˣ*
    (f (swap K)+((∑ t : Kˣ, f (pair (x*(B.factor t)⁻¹)))+f 1)) := by
  rw [B.push_sum hf,Fintype.sum_option,units_sum (K:=K)]
  have hd : (B.tor (B.coset none)).val.d=0 := (Prod.mk.inj (B.coset_pair none)).2
  have hc : (B.tor (B.coset (some 0))).val.c=0 := (Prod.mk.inj (B.coset_pair (some 0))).1
  rw [hf.second (g:=scale x*B.tor (B.coset none)) (by simp [Arr.dil,hd]),
    hf.first (g:=scale x*B.tor (B.coset (some 0))) (by simp [Arr.dil,hc])]
  simp only [B.backward hf]

end DSWBlock.Lin.Basis

end

end zMixedFactors

section zMixedMellin

/-! Mellin coefficients of the mixed operator on translation orbits. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

variable {f : Lin K → ℂ} {χ : MulChar K ℂ}

lemma mellin_twist (χ : MulChar K ℂ) (F : Kˣ → ℂ) (t : Kˣ) :
    mellin χ (fun u => F (u*t))=χ t*mellin χ F := by
  rw [mellin,mellin,mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun u => ?_
  change χ (↑u⁻¹:K) * F (u*t)=χ t*(χ (↑(u*t)⁻¹:K)*F (u*t))
  rw [← mul_assoc,← map_mul,← Units.val_mul,mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul]

lemma mellin_scale (χ : MulChar K ℂ) (F : Kˣ → ℂ) (c : ℂ) :
    mellin χ (fun u => c*F u)=c*mellin χ F := by
  simp only [mellin,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma push_mellin (hf : Orbit f) (hn : χ ≠ 1) :
    mellin χ (fun u => B.push f (scale u))=
      Fintype.card Kˣ*((∑ t : Kˣ, χ (↑(B.factor t)⁻¹:K))*mellin χ (fun u => f (pair u))) := by
  simp only [B.push_eval hf,mellin_scale,mellin_add,mellin_scalar hn,zero_add,add_zero,
    mellin_sum,mellin_twist χ (fun u => f (pair u)),← sum_mul]

def JointEq (μ : ℂ) (f : Lin K → ℂ) :=
  ∀ a : Lin K, (∑ t : Kˣ, B.push f (a*scale t))=μ*f a

def ceiling (K : Type) [Field K] [Fintype K] := (Fintype.card Kˣ:ℝ)*(4*Fintype.card K)

lemma large_ne_zero (hh : ceiling K < ‖μ‖) : μ ≠ 0 := by
  intro h
  rw [h,norm_zero] at hh
  exact (show 0 ≤ ceiling K by unfold ceiling; positivity).not_gt hh

lemma mode (hf : Orbit f) (hn : χ ≠ 1) (he : B.JointEq μ f) :
    (∑ t : Kˣ, χ (B.factor t:K))*
      (Fintype.card Kˣ*((∑ t : Kˣ, χ (↑(B.factor t)⁻¹:K))*mellin χ (fun u => f (pair u)))) =
        μ*mellin χ (fun u => f (pair u)) := by
  have hx := congrArg (mellin χ) (funext fun u => he (pair u))
  simp only [B.forward hf,mellin_sum,mellin_scale,mellin_twist χ (fun u => B.push f (scale u)),
    ← sum_mul,B.push_mellin hf hn] at hx
  exact hx

lemma mode_bound (hn : χ ≠ 1) : ‖(∑ t : Kˣ, χ (B.factor t:K))*
    (Fintype.card Kˣ*(∑ t : Kˣ, χ (↑(B.factor t)⁻¹:K)))‖ ≤ ceiling K := by
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ 2*Real.sqrt (Fintype.card K) *
        (Fintype.card Kˣ*(2*Real.sqrt (Fintype.card K))) :=
      mul_le_mul (B.factor_bound hn)
        (mul_le_mul_of_nonneg_left (B.factor_inv_bound hn) (by positivity))
        (by positivity) (by positivity)
    _ = ceiling K := by
      unfold ceiling
      linear_combination 4*(Fintype.card Kˣ:ℝ)*Real.sq_sqrt (show (0:ℝ) ≤ Fintype.card K by positivity)

end DSWBlock.Lin.Basis

end

end zMixedMellin

section zMixedVanish

/-! An oversized eigenvalue would generate a cuspidal representation. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

variable {f : Lin K → ℂ}

lemma push_constant (hf : Orbit f) (he : B.JointEq μ f) (hl : ceiling K < ‖μ‖)
    (g : Lin K) : B.push f g=B.push f 1 := by
  have hc (x y : Kˣ) : f (pair x)=f (pair y) := by
    refine mellin_const (fun z => f (pair z)) (fun χ hn => ?_) x y
    have ht := B.mode hf hn he
    rw [← mul_assoc (Fintype.card Kˣ:ℂ),← mul_assoc] at ht
    by_contra ha
    exact hl.not_ge ((mul_right_cancel₀ ha ht) ▸ B.mode_bound hn)
  rw [B.push_scale hf g,← scale_one,B.push_eval hf,B.push_eval hf]
  simp only [hc _ 1]

lemma joint_vanish (hf : Orbit f) (he : B.JointEq μ f) (hl : ceiling K < ‖μ‖)
    (hz : ∑ h, f h=0) (a : Lin K) : f a=0 := by
  have hp (x : Lin K) : f x=f a := by
    apply mul_left_cancel₀ (large_ne_zero hl)
    rw [← he,← he]
    simp only [B.push_constant hf he hl]
  have ht : (∑ x, f x)=∑ _ : Lin K, f a := sum_congr rfl fun x _ => hp x
  rw [ht,sum_const,card_univ,nsmul_eq_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def JointVec (μ : ℂ) (ρ : Representation ℂ (Lin K) V) (v : V) :=
  (∑ t, ∑ w : Eˣ, ρ (scale t*B.tor w) v) = μ • v

omit [FiniteDimensional ℂ V] in
lemma eq_dual (he : B.JointVec μ ρ v) (ℓ : Module.Dual ℂ V) :
    B.JointEq μ (fun a => ℓ (unip ρ (ρ a v))) := by
  intro a
  have hx (t : Kˣ) (w : Eˣ) : ρ (a * scale t * B.tor w) v = ρ a (ρ (scale t*B.tor w) v) := by
    rw [mul_assoc,map_mul,mul_apply_eq_comp]
  unfold JointVec at he
  simp only [push,hx,← map_sum,he,map_smul,smul_eq_mul]

omit [FiniteDimensional ℂ V] in
lemma to_cusp [ρ.IsIrreducible] {ν : ℂ} (hv : Eig g ν ρ v) (he : B.JointVec μ ρ v)
    (hl : ceiling K < ‖μ‖) : Cusp ρ := by
  refine ⟨fun z => sub_eq_zero.mp (hv.cyclic ?_),hv.cyclic ?_⟩
  · intro a
    rw [LinearMap.sub_apply,one_apply_eq_self,← mul_apply_eq_comp,← map_mul,
      center_comm,map_mul,mul_apply_eq_comp,hv.central,sub_self]
  intro a
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun ℓ =>
    B.joint_vanish (hv.orbit ℓ) (B.eq_dual he ℓ) hl ?_ a
  rw [← map_sum,← map_sum,hv.average,map_zero,map_zero]

end DSWBlock.Lin.Basis

end

end zMixedVanish

section zMixedEigen

/-! Spectral bound for the product of the two torus sums. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin.Basis
open Hyper Mixed
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}
variable (B : Basis K E)

open Module

omit [FiniteDimensional ℂ V] in
lemma restrict (h : B.JointVec μ ρ v) (S : Subrepresentation ρ) (hv : v ∈ S) :
    B.JointVec μ S.toRepresentation (⟨v,hv⟩ : S.toSubmodule) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum]
  exact h

omit [FiniteDimensional ℂ V] in
lemma quotient (h : B.JointVec μ ρ v) (S : Subrepresentation ρ) :
    B.JointVec μ S.quotient (S.toSubmodule.mkQ v) := by
  change (∑ t, ∑ w : Eˣ, S.toSubmodule.mkQ (ρ (scale t*B.tor w) v))=μ • S.toSubmodule.mkQ v
  unfold JointVec at h
  simp only [← map_sum,h,map_smul]

theorem mixed_eigen (ho : Odd (Fintype.card K)) {ν : ℂ} (hv : Eig g ν ρ v) (h : B.JointVec μ ρ v) :
    ‖μ‖ ≤ Fintype.card Kˣ*(4*(Fintype.card K:ℝ)) := by
  by_contra! hl
  suffices aux : ∀ n : ℕ, ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      {τ : Representation ℂ (Lin K) W} {w : W}, finrank ℂ W=n → Eig g ν τ w →
      B.JointVec μ τ w → False from aux _ rfl hv h
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ τ w hn he hj
    by_cases hs : ∀ S : Subrepresentation τ, S=⊥ ∨ S=⊤
    · let : Nontrivial (Subrepresentation τ) :=
        ⟨⊥,⊤,fun e => he.ne (show w ∈ (⊥ : Subrepresentation τ) by rw [e]; exact Submodule.mem_top)⟩
      let : τ.IsIrreducible := ⟨hs⟩
      have hc := B.to_cusp he hj hl
      have hm : B.joint τ=μ := smul_left_injective ℂ he.ne ((B.joint_eval ho hc he).symm.trans hj)
      exact hl.not_ge (hm ▸ B.joint_bound ho hc he)
    push Not at hs
    obtain ⟨S,h₀,h₁⟩ := hs
    subst n
    by_cases hw : w ∈ S
    · have hx : S.toSubmodule ≠ ⊤ := fun e => h₁ (Subrepresentation.toSubmodule_injective e)
      exact ih _ (Submodule.finrank_lt hx) rfl (he.restrict S hw) (B.restrict hj S hw)
    · have hx : S.toSubmodule ≠ ⊥ := fun e => h₀ (Subrepresentation.toSubmodule_injective e)
      have hp := Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hx)
      have hlt : finrank ℂ (W ⧸ S.toSubmodule) < finrank ℂ W := by
        rw [← S.toSubmodule.finrank_quotient_add_finrank]
        exact Nat.lt_add_of_pos_right hp
      exact ih _ hlt rfl (he.quotient S hw) (B.quotient hj S)

end DSWBlock.Lin.Basis

end

end zMixedEigen

section zPairCircle

/-! Eliminating the diagonal parameter leaves an affine norm circle,
disjoint from zero. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {g : Lin K}

def base (g : Lin K) : K := g.val.det / g.val.a
def radius (g : Lin K) : K := base g ^ 2 - g.val.d*base g

def onCircle (g : Lin K) (z : E) :=
  (z - (algebraMap K E) (base g)) * (bar K E) (z - (algebraMap K E) (base g)) = (algebraMap K E) (radius g)

omit [Fintype K] in
lemma Full.base_ne (hg : Full g) : base g ≠ 0 := div_ne_zero (det_ne _) hg.1

omit [Fintype K] in
lemma Full.base_mul (hg : Full g) : base g * g.val.a=g.val.det := div_mul_cancel₀ _ hg.1

omit [Fintype K] in
lemma Full.radius_ne (hg : Full g) : radius g ≠ 0 := by
  have hn : base g ≠ g.val.d := by
    intro he
    have hx := hg.base_mul
    rw [he,Arr.det] at hx
    exact mul_ne_zero hg.2.1 hg.2.2.1 (by linear_combination hx)
  rw [radius,sq,← sub_mul]
  exact mul_ne_zero (sub_ne_zero.mpr hn) hg.base_ne

lemma Full.char_bound (hg : Full g) (hd : DegreeTwo K E) {χ : MulChar E ℂ} (hn : χ ≠ 1) :
    ‖∑ z ∈ univ.filter (fun x : Eˣ => onCircle g (x:E)), χ (z:E)‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  obtain ⟨b,hb⟩ := FiniteField.norm_surjective K E (radius g)
  have he : b * (bar K E) b = (algebraMap K E) (radius g) := by rw [← hd.norm,hb]
  have hc : CircleData K ((algebraMap K E) (base g)) b := by
    refine ⟨bar_scalar _,(map_ne_zero_iff _ (algebraMap K E).injective).mpr hg.base_ne,?_,?_⟩
    · apply left_ne_zero_of_mul
      rw [he]
      exact (map_ne_zero_iff _ (algebraMap K E).injective).mpr hg.radius_ne
    rw [he,← map_pow,(algebraMap K E).injective.ne_iff,radius]
    exact fun e => mul_ne_zero hg.2.2.2 hg.base_ne (by linear_combination e)
  have hx := circle_bound hd hc hn
  rw [sum_filter,units_sum] at hx
  simpa only [he,ite_self,MulChar.map_zero,add_zero,← sum_filter,onCircle] using! hx

namespace Basis
variable (B : Basis K E)

lemma criterion (hg : Full g) (z : Eˣ) (t : Kˣ) :
    B.key z=(t*detU g,(t:K)*g.val.a+g.val.d) ↔
      t=(B.key z).1/detU g ∧ onCircle g (z:E) := by
  have ha : (algebraMap K E) (base g) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K E).injective).mpr hg.base_ne
  rw [Prod.ext_iff,eq_div_iff_mul_eq']
  have aux (he : (B.key z).1=t*detU g) :
      (B.key z).2=(t:K)*g.val.a+g.val.d ↔ onCircle g (z:E) := by
    have hn : (z:E)*(bar K E) z=(algebraMap K E) (t:K)*(algebraMap K E) g.val.det := by
      rw [← B.tor_det,show detU (B.tor z)=_ from he,Units.val_mul,map_mul,detU_coe]
    rw [onCircle,map_sub,bar_scalar,radius,map_sub,map_pow,map_mul]
    change tr (B.tor z)=(t:K)*g.val.a+g.val.d ↔ _
    rw [← (algebraMap K E).injective.eq_iff,B.tor_tr,map_add,map_mul]
    have hp : (algebraMap K E) (base g)*(algebraMap K E) g.val.a=(algebraMap K E) g.val.det := by rw [← map_mul,hg.base_mul]
    constructor
    · intro e
      linear_combination hn - (algebraMap K E) (base g)*e - (algebraMap K E) (t:K)*hp
    intro e
    apply mul_left_cancel₀ ha
    linear_combination hn - e - (algebraMap K E) (t:K)*hp
  exact ⟨fun h => ⟨h.1.symm,(aux h.1).mp h.2⟩,fun h => ⟨h.1.symm,(aux h.1.symm).mpr h.2⟩⟩

end Basis
end DSWBlock.Lin

end

end zPairCircle

section zCircleTrace

/-! The cuspidal trace on a full coset is half a character sum on
the affine norm circle. -/
noncomputable section
open Finset
open scoped Classical
namespace DSWBlock.Lin
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ (Lin K) V} {g : Lin K} {μ : ℂ} {v : V}

def circle (g : Lin K) (E : Type) [Field E] [Fintype E] [Algebra K E] [Module.Finite K E] :=
  univ.filter (fun x : Eˣ => onCircle g (x:E))

omit [Fintype K] [FiniteDimensional ℂ V] in
lemma Full.char_scale (hg : Full g) (ρ : Representation ℂ (Lin K) V) (t : Kˣ) :
    ρ.character (scale t*g)=cls ρ (t*detU g) ((t:K)*g.val.a+g.val.d) := by
  have hd : detU (scale t*g)=t*detU g := Units.ext (by simp)
  rw [char_big ρ (by simp [Arr.dil,hg.2.2.1]),hd]
  simp [tr,Arr.dil]

namespace Basis
variable (B : Basis K E)

lemma circle_trace (ho : Odd (Fintype.card K)) (hg : Full g) (h : Cusp ρ) :
    2*(∑ t, ρ.character (scale t*g))=∑ z ∈ circle g E, B.weight ρ id z := by
  have aux (t : Kˣ) : 2*ρ.character (scale t*g)=
      ∑ z ∈ B.fiber (t*detU g,(t:K)*g.val.a+g.val.d), B.weight ρ id z := by
    rw [hg.char_scale]
    exact B.sum_fiber ho h id rfl ..
  rw [mul_sum]
  simp only [aux,fiber,circle,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [B.criterion hg,ite_and,sum_ite_eq',mem_univ,ite_true]

lemma circle_norm [ρ.IsIrreducible] (ho : Odd (Fintype.card K)) (hg : Full g)
    (h : Cusp ρ) (hv : Eig g μ ρ v) :
    ‖∑ z ∈ circle g E, B.weight ρ id z‖ ≤ 2 * Real.sqrt (Fintype.card K) * 2 := by
  let := Fintype.ofFinite (MulChar E ℂ)
  obtain ⟨c,hc,hm,he⟩ := B.expansion ho h hv
  simp only [he,sum_neg_distrib,norm_neg]
  rw [sum_comm]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2 * Real.sqrt (Fintype.card K) by positivity))
  rw [mul_sum]
  refine sum_le_sum fun χ _ => ?_
  by_cases hn : χ=1
  · simp [hn,hc]
  rw [← sum_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hg.char_bound B.deg hn) (norm_nonneg _)

include B in
theorem cusp_bound (ho : Odd (Fintype.card K)) (hg : Full g) : CuspBound g := by
  intro W _ _ _ σ _ w a h hv
  have hm := B.circle_norm ho hg h hv
  rw [← B.circle_trace ho hg h,hv.trace (B.mult_one ho h hv),norm_mul,Complex.norm_ofNat] at hm
  linarith

end Basis

theorem Full.eigen_bound (hg : Full g) (ho : Odd (Fintype.card K)) (he : Eig g μ ρ v) :
    ‖μ‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  obtain ⟨Q⟩ := Transfer.quad_exists (K:=K) ho
  let := Q.σ.toAlgebra
  let : Module.Finite K Q.F := Module.Finite.of_finite
  have hd : Hyper.DegreeTwo K Q.F := by
    apply Nat.pow_right_injective (a:=Fintype.card K) Fintype.one_lt_card
    change Fintype.card K ^ Module.finrank K Q.F=Fintype.card K^2
    rw [← Module.card_eq_pow_finrank,Q.count]
  obtain ⟨r,hr⟩ := hd.has_point
  exact he.bound hg ((⟨hd,r,hr⟩ : Basis K Q.F).cusp_bound ho hg)

end DSWBlock.Lin

end

end zCircleTrace

section zPairSpectrum

/-! The diagonal contribution is supported in the two eigenspaces
at 0 and −2. It can be included at its natural weight. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin

lemma mode_estimate {μ x y : ℂ} {q : ℝ} (hq : 2 ≤ q) (hμ : ‖μ‖ ≤ 2*Real.sqrt q)
    (hy : μ*(μ*y) = -2*(μ*y)) :
    ‖μ*x+y‖^2 ≤ 4*q*‖x‖^2 + 4*‖y‖^2 := by
  by_cases hz : y=0
  · rw [hz,norm_zero,add_zero,norm_mul,mul_pow,zero_pow (by decide),mul_zero,add_zero]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h := pow_le_pow_left₀ (norm_nonneg _) hμ 2
    rw [mul_pow,Real.sq_sqrt (by linarith)] at h
    norm_num at h
    exact h
  have hn : ‖μ‖ ≤ 2 := by
    by_cases hm : μ=0
    · simp [hm]
    rw [mul_right_cancel₀ (mul_ne_zero hm hz) hy,norm_neg,Complex.norm_ofNat]
  have he : ‖μ*x+y‖ ≤ 2*‖x‖+‖y‖ := by
    refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg ‖x‖),sq_nonneg (2*‖x‖-‖y‖)]

theorem pair_spectrum {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {T : Module.End ℂ V} (ht : T.IsSymmetric)
    {q : ℝ} (hq : 2 ≤ q)
    (he : ∀ μ x, T.HasEigenvector μ x → ‖μ‖ ≤ 2*Real.sqrt q)
    (x d : V) (hd : T (T d)=(-2:ℂ) • T d) :
    ‖T x+d‖^2 ≤ 4*q*‖x‖^2 + 4*‖d‖^2 := by
  let b := ht.eigenvectorBasis rfl
  have ha (v : V) : ‖v‖^2 = ∑ i, ‖b.repr v i‖^2 :=
    (congrArg (· ^2) (b.repr.norm_map v).symm).trans (EuclideanSpace.norm_sq_eq _)
  rw [ha,ha x,ha d,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := congrArg (fun y => b.repr y i) hd
  have hb (v : V) : b.repr (T v) i=(ht.eigenvalues rfl i : ℂ)*b.repr v i :=
    ht.eigenvectorBasis_apply_self_apply rfl v i
  simp only [hb,map_smul,PiLp.smul_apply,smul_eq_mul] at hi
  rw [map_add,PiLp.add_apply,hb]
  exact mode_estimate hq (he _ _ (ht.hasEigenvector_eigenvectorBasis rfl i)) hi

end DSWBlock.Lin

end

end zPairSpectrum

section zPairSpace

/-! Functions on ordered pairs as a subspace of the right regular representation. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin
variable {K : Type} [Field K]

abbrev Func (K : Type) [Field K] := EuclideanSpace ℂ (Lin K)

def rightRep (K : Type) [Field K] : Representation ℂ (Lin K) (Func K) where
  toFun g :=
    { toFun := fun f => WithLp.toLp 2 fun x => f (x*g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; change f (x*1)=f x; rw [mul_one]
  map_mul' a b := by ext f x; exact congrArg (fun t => f t) (mul_assoc x a b).symm

@[simp] lemma right_apply (g : Lin K) (f : Func K) (x : Lin K) :
    rightRep K g f x=f (x*g) := rfl

lemma app_sum {α : Type} (s : Finset α) (f : α → Func K) (x : Lin K) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,PiLp.add_apply,ih]

variable [Fintype K]

lemma right_inner (g : Lin K) (f h : Func K) :
    ⟪rightRep K g f,h⟫_ℂ=⟪f,rightRep K g⁻¹ h⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (by intro x; simp)

def pairs (K : Type) [Field K] [Fintype K] : Submodule ℂ (Func K) := {
  carrier := {f | (∀ z, rightRep K (center z) f=f) ∧
    (∀ t, rightRep K (scale t) f=f) ∧ ∑ g, rightRep K g f=0}
  zero_mem' := by simp
  , add_mem' := by
    rintro _ _ ⟨hu,hv,ha⟩ ⟨hx,hy,hb⟩
    exact ⟨fun t => by rw [map_add,hu,hx],fun t => by rw [map_add,hv,hy],
      by simp only [map_add,sum_add_distrib,ha,hb,add_zero]⟩
  smul_mem' := by
    rintro c _ ⟨hu,hv,ha⟩
    exact ⟨fun t => by rw [map_smul,hu],fun t => by rw [map_smul,hv],
      by simp only [map_smul,← smul_sum,ha,smul_zero]⟩
}

lemma adj_pairs (g : Lin K) {f : Func K} (hf : f ∈ pairs K) :
    adjOp (rightRep K) g f ∈ pairs K := by
  refine ⟨fun z => ?_,adj_mem (rightRep K) g f,?_⟩
  · simp only [adjOp,LinearMap.sum_apply,map_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_apply_eq_comp,← map_mul,center_comm,map_mul,mul_apply_eq_comp,hf.1]
  simp only [adjOp,LinearMap.sum_apply,map_sum,← mul_apply_eq_comp,← map_mul]
  rw [sum_comm]
  exact sum_eq_zero fun t _ => (Equiv.sum_comp (Equiv.mulRight (scale t*g))
    (fun a => rightRep K a f)).trans hf.2.2

def adjacency (g : Lin K) : Module.End ℂ (pairs K) :=
  (adjOp (rightRep K) g).restrict (fun _ h => adj_pairs g h)

lemma adj_apply (g : Lin K) (f : Func K) (x : Lin K) :
    adjOp (rightRep K) g f x = ∑ t, f (x*scale t*g) := by
  rw [adjOp,LinearMap.sum_apply,app_sum]
  simp only [right_apply,mul_assoc]

end DSWBlock.Lin

end

end zPairSpace

section zPairSelfAdjoint

/-! The inverse double coset agrees with the original one. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin
variable {K : Type} [Field K] {g : Lin K}

lemma Full.inverse_coset (hg : Full g) :
    ∃ z t : Kˣ, g⁻¹=center z * (scale t*g*scale t) := by
  let a := Units.mk0 _ hg.1
  let d := Units.mk0 _ hg.2.2.2
  let z := a/d
  let t := -d/a
  refine ⟨(detU g)⁻¹*z,t,?_⟩
  apply mul_left_cancel (a:=center (detU g))
  rw [← mul_assoc,center_mul,mul_inv_cancel_left]
  apply Units.ext
  rw [val_adj]
  have ha := hg.1
  have hd := hg.2.2.2
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [Arr.adj,Arr.scalar,Arr.dil,z,t,a,d] <;> field_simp

variable [Fintype K] {f h : Func K}

lemma right_scale (t : Kˣ) (g : Lin K) (hf : f ∈ pairs K) :
    ⟪rightRep K (scale t*g) h,f⟫_ℂ = ⟪rightRep K g h,f⟫_ℂ := by
  rw [map_mul,mul_apply_eq_comp,right_inner]
  have he : (scale t)⁻¹=scale t⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [scale_mul,mul_inv_cancel,scale_one]
  rw [he,hf.2.1]

lemma Full.reverse (hg : Full g) (hf : f ∈ pairs K) (hh : h ∈ pairs K) :
    ⟪rightRep K g f,h⟫_ℂ=⟪f,rightRep K g h⟫_ℂ := by
  obtain ⟨z,t,he⟩ := hg.inverse_coset
  rw [right_inner,he,center_comm,map_mul,mul_apply_eq_comp,hh.1,map_mul,
    mul_apply_eq_comp,hh.2.1,← inner_conj_symm, right_scale t g hf,inner_conj_symm]

lemma Full.symmetric (hg : Full g) : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=↥(pairs K)) (adjacency g) := by
  intro f h
  change ⟪adjOp (rightRep K) g f.val,h.val⟫_ℂ=⟪f.val,adjOp (rightRep K) g h.val⟫_ℂ
  rw [adjOp,LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [right_scale t g h.property,hg.reverse f.property h.property]
  rw [← inner_conj_symm,← right_scale t g f.property,inner_conj_symm]

lemma Full.adj_eigen (hg : Full g) (ho : Odd (Fintype.card K))
    (μ : ℂ) (v : pairs K) (he : (adjacency g).HasEigenvector μ v) :
    ‖μ‖ ≤ 2 * Real.sqrt (Fintype.card K) := by
  refine hg.eigen_bound ho (ρ:=rightRep K) (v:=v.val)
    ⟨fun e => he.2 (Subtype.ext e),v.property.1,v.property.2.1,v.property.2.2,?_⟩
  have hx := congrArg Subtype.val he.apply_eq_smul
  change adjOp (rightRep K) g v.val = μ • v.val at hx
  rw [adjOp,LinearMap.sum_apply] at hx
  exact hx

lemma norm_sub {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (S : Submodule ℂ V) (A : Module.End ℂ V) (hs : ∀ x ∈ S, A x ∈ S)
    (ht : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=↥S) (A.restrict hs))
    (q : ℝ) (hq : 2 ≤ q)
    (he : ∀ μ v, Module.End.HasEigenvector (A.restrict hs) μ v → ‖μ‖ ≤ 2*Real.sqrt q)
    {x d : V} (hx : x ∈ S) (hd : d ∈ S) (h : A (A d)=(-2:ℂ) • A d) :
    ‖A x+d‖^2 ≤ 4*q*‖x‖^2+4*‖d‖^2 := by
  let y : S := ⟨d,hd⟩
  have hy : (A.restrict hs) (A.restrict hs y)=(-2:ℂ) • A.restrict hs y := by
    apply Subtype.ext
    exact h
  exact pair_spectrum ht hq he ⟨x,hx⟩ y hy

theorem Full.adj_norm (hg : Full g) (ho : Odd (Fintype.card K))
    (hf : f ∈ pairs K) (hh : h ∈ pairs K)
    (hd : adjOp (rightRep K) g (adjOp (rightRep K) g h) = (-2:ℂ) • adjOp (rightRep K) g h) :
    ‖adjOp (rightRep K) g f+h‖^2 ≤ 4*Fintype.card K*‖f‖^2+4*‖h‖^2 :=
  norm_sub (V:=Func K) (pairs K) (adjOp (rightRep K) g) (fun _ h => adj_pairs g h)
    hg.symmetric (Fintype.card K) (by exact_mod_cast (show 2 ≤ Fintype.card K from Fintype.one_lt_card))
    (hg.adj_eigen ho) hf hh hd

end DSWBlock.Lin

end

end zPairSelfAdjoint

section zMixedOperator

/-! The product operator on the space of centered pairs. -/
noncomputable section
open Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Lin.Basis
open Hyper
variable {K E : Type} [Field K] [Fintype K] [Field E] [Fintype E] [Algebra K E]
  [Module.Finite K E]
variable (B : Basis K E) {f h : Func K}

def mixedOp : Module.End ℂ (Func K) := ∑ w : Eˣ, adjOp (rightRep K) (B.tor w)

lemma mixed_mem : ∀ f ∈ pairs K, B.mixedOp f ∈ pairs K := by
  intro f hf
  rw [mixedOp,LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun w _ => adj_pairs _ hf

def torOp : Module.End ℂ (Func K) := ∑ w : Eˣ, rightRep K (B.tor w)

lemma tor_inner (f h : Func K) : ⟪B.torOp f,h⟫_ℂ=⟪f,B.torOp h⟫_ℂ := by
  rw [torOp,LinearMap.sum_apply,LinearMap.sum_apply,sum_inner,inner_sum]
  simp only [right_inner,← map_inv]
  exact Equiv.sum_comp (Equiv.inv Eˣ) (fun z => ⟪f,rightRep K (B.tor z) h⟫_ℂ)

lemma mixed_inner (f : Func K) (hh : h ∈ pairs K) :
    ⟪B.mixedOp f,h⟫_ℂ=Fintype.card Kˣ*⟪B.torOp f,h⟫_ℂ := by
  simp only [mixedOp,adjOp,LinearMap.sum_apply,sum_inner,right_scale _ _ hh,
    sum_const,card_univ,nsmul_eq_mul,torOp,mul_sum]

def pairOp : Module.End ℂ (pairs K) := B.mixedOp.restrict B.mixed_mem

lemma pair_symm : LinearMap.IsSymmetric (𝕜:=ℂ) (E:=↥(pairs K)) B.pairOp := by
  intro x y
  change ⟪B.mixedOp x.val,y.val⟫_ℂ=⟪x.val,B.mixedOp y.val⟫_ℂ
  rw [B.mixed_inner _ y.property,← inner_conj_symm x.val (B.mixedOp y.val),
    B.mixed_inner _ x.property,map_mul,map_natCast,inner_conj_symm,B.tor_inner]

lemma pair_eigen (ho : Odd (Fintype.card K)) (μ : ℂ) (v : pairs K)
    (he : B.pairOp.HasEigenvector μ v) : ‖μ‖ ≤ ceiling K := by
  have h : Eig 1 (Fintype.card Kˣ) (rightRep K) v.val :=
    ⟨fun e => he.2 (Subtype.ext e),v.property.1,v.property.2.1,v.property.2.2,by
      simp only [mul_one,v.property.2.1,sum_const,card_univ,Nat.cast_smul_eq_nsmul]⟩
  apply B.mixed_eigen ho h
  have hx := congrArg Subtype.val he.apply_eq_smul
  change B.mixedOp v.val=μ • v.val at hx
  simp only [mixedOp,adjOp,LinearMap.sum_apply] at hx
  rw [JointVec,sum_comm]
  exact hx

end DSWBlock.Lin.Basis

end

end zMixedOperator
