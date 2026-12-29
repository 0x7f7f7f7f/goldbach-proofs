import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TestProducts
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalParameters
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TorsionLines
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateTraces
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.GaloisCharacters
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.LocalReciprocity

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.VerticalIsogenies in the Goldbach archive (Apache-2.0).

section PowerDisk

/-! At all p-adic embeddings each quotient invariant lies again in
the punctured disk. Now the period relation has exponent p^(r+1). -/

open MazurLine MazurTate TateCurvesTheta WeierstrassCurve IntermediateField
open scoped Classical
noncomputable section

namespace MazurQuotient
variable {F : Type} [Field F] [NumberField F] [Algebra F L]
    {p n : ℕ} [hp : Fact p.Prime]

def restrictField (F : Type) [Field F] [NumberField F] [Algebra F L]
    (ι : L →ₐ[ℚ] ℂ_[p]) : F →ₐ[ℚ] ℂ_[p] :=
  ι.comp (IsScalarTower.toAlgHom ℚ F L)

def overField (F : Type) [Field F] [NumberField F] [Algebra F L] (ι : L →ₐ[ℚ] ℂ_[p]) :
    letI : Algebra F ℂ_[p] := (restrictField F ι).toRingHom.toAlgebra
    L →ₐ[F] ℂ_[p] :=
  letI : Algebra F ℂ_[p] := (restrictField F ι).toRingHom.toAlgebra
  { ι.toRingHom with commutes' := fun _ => rfl }

structure PowerDisk (F : Type) [Field F] [Algebra F L] (p n : ℕ) [Fact p.Prime] where
  large : 2 < p
  left : F
  right : F
  params : ∀ ι : L →ₐ[ℚ] ℂ_[p], ∃ s t : TateParameter ℂ_[p],
    s.tateJ = ι (algebraMap F L left) ∧ t.tateJ = ι (algebraMap F L right) ∧
      s.q^(p^n) = t.q

namespace DiskFamily

variable {d : DiskFamily F p} {P D : Points d.curve}

theorem FixedLine.marking (hP : d.FixedLine P) (ι : L →ₐ[ℚ] ℂ_[p]) :
    letI : Algebra F ℂ_[p] := (restrictField F ι).toRingHom.toAlgebra
    Nonempty (Marking (d.s (restrictField F ι)) (d.t (restrictField F ι)) p P (overField F ι)) := by
  let σ := restrictField F ι
  letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
  have h := tame d.large
  have := (d.t σ).tateCurve_isElliptic h.2
  have hj : (d.t σ).tateCurve.j = algebraMap F ℂ_[p] d.curve.j := by
    rw [←(d.t σ).tateJ_eq_j h.2,d.right]
    unfold curve
    rw [ofJ_j]
    rfl
  obtain ⟨a⟩ := model_exists d.curve _ (overField F ι) hj
  have hod := hp.out.odd_of_ne_two (ne_of_gt d.large)
  refine ⟨⟨a,h,hp.out,hod,d.period σ,?_⟩⟩
  apply a.period_line h hp.out hod (d.period σ) hP.order
  intro A B C hF
  rw [hP.value A B C hF,d.left]
  rfl

def FixedLine.powerDisk (hP : d.FixedLine P) {r : ℕ} {b : L} (hD : Branch p r P D b) :
    PowerDisk F⟮b⟯ p (r+1) where
  large := d.large
  left := pointOf F b
  right := algebraMap F F⟮b⟯ d.second
  params ι := by
    let σ := restrictField F ι
    letI : Algebra F ℂ_[p] := σ.toRingHom.toAlgebra
    obtain ⟨a⟩ := hP.marking ι
    obtain ⟨u,hu,hj,_⟩ := a.root_of_branch hD
    exact ⟨u,d.t σ,hj.symm,d.right σ,Marking.above_period hu (d.period σ)⟩

end DiskFamily

namespace PowerDisk
variable (d : PowerDisk F p n)

theorem norm_large (ι : L →ₐ[ℚ] ℂ_[p]) : 1 < ‖ι (algebraMap F L d.left)‖ := by
  obtain ⟨s,t,hs,_,_⟩ := d.params ι
  rw [←hs,←specialize_j,TateUnit.norm_j (norm_pos_iff.mpr s.q.ne_zero) s.norm_lt_one]
  exact one_lt_inv₀ (norm_pos_iff.mpr s.q.ne_zero) |>.mpr s.norm_lt_one

end PowerDisk
end MazurQuotient

end
end PowerDisk

section PeriodTransport

/-!
Two embeddings inducing the same absolute value give two isometric
maps on a single completion. A period whose j is algebraic belongs to
the image of this completion, by solving the inverse j problem there.
-/

open TateCurvesTheta UniformSpace
open scoped Classical
noncomputable section
namespace MazurTate

variable {C K : Type} [NormedField C] [NormedField K]

abbrev isometricAlgebra (f : C →+* K) (hf : Isometry f) : NormedAlgebra C K where
  toAlgebra := f.toAlgebra
  norm_smul_le := by
    intro x y
    change ‖f x * y‖ ≤ ‖x‖ * ‖y‖
    rw [norm_mul,hf.norm_map_of_map_zero (map_zero f)]

variable [CompleteSpace C] [IsUltrametricDist C]
    [CompleteSpace K] [IsUltrametricDist K] [CharZero K]

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem map_period (f : C →+* K) (hf : Isometry f) (s : TateParameter C) :
    ∃ t : TateParameter K, (t.q : K) = f (s.q : C) ∧ t.tateJ = f s.tateJ := by
  letI := isometricAlgebra f hf
  exact ⟨s.baseChange K,s.baseChange_q_coe K,(s.algebraMap_tateJ K).symm⟩

theorem pull_period (f : C →+* K) (hf : Isometry f) (s : TateParameter K)
    {a : C} (he : s.tateJ = f a) :
    ∃ u : TateParameter C, f (u.q : C) = (s.q : K) ∧ u.tateJ = a := by
  have h12 : (12 : C) ≠ 0 := by
    intro h
    apply (show (12 : K) ≠ 0 by norm_num)
    simpa only [map_ofNat,map_zero] using congrArg f h
  have hn := s.one_lt_norm_tateJ (by norm_num)
  rw [he,hf.norm_map_of_map_zero (map_zero f)] at hn
  obtain ⟨u,hu⟩ := TateParameter.exists_tateParameter_tateJ_eq h12 hn
  obtain ⟨v,hv,hj⟩ := map_period f hf u
  rw [hu,←he] at hj
  rw [v.tateJ_injective s (by norm_num) hj] at hv
  exact ⟨u,hv.symm,hu⟩

structure Transports {L : Type} [Field L] (ι τ : L →+* K) (W : K → K) : Prop where
  period : ∀ (s : TateParameter K) (a : L), s.tateJ = ι a →
    ∃ t : TateParameter K, t.tateJ = τ a ∧ W (s.q : K) = (t.q : K) ∧
      (∀ m : ℕ, W ((s.q : K)^m) = (t.q : K)^m) ∧
      (∀ ζ : L, W ((s.q : K) * ι ζ) = (t.q : K) * τ ζ)

variable {L : Type} [Field L]

theorem transports_of_lifts {ι τ : L →+* K} (f g : C →+* K) (hf : Isometry f)
    (hg : Isometry g) (lift : L → C) (hι : ∀ a, ι a = f (lift a)) (hτ : ∀ a, τ a = g (lift a)) :
    ∃ W : K → K, Transports ι τ W := by
  let W := g ∘ Function.invFun f
  have hw (x : C) : W (f x) = g x := congrArg g (Function.leftInverse_invFun f.injective x)
  refine ⟨W,⟨?_⟩⟩
  intro s a he
  obtain ⟨u,hq,hu⟩ := pull_period f hf s (he.trans (hι a))
  obtain ⟨t,ht,hj⟩ := map_period g hg u
  refine ⟨t,by rw [hj,hu,hτ],by rw [←hq,hw,ht],?_,?_⟩
  · intro m
    rw [←hq,←map_pow,hw,ht,map_pow]
  · intro ζ
    rw [←hq,hι,←map_mul,hw,ht,hτ,map_mul]

theorem exists_transport (ι τ : L →+* K) (hn : ∀ x, ‖τ x‖ = ‖ι x‖) :
    ∃ W : K → K, Transports ι τ W := by
  letI : NormedField L := NormedField.induced L K ι ι.injective
  have hi : Isometry ι := (AddMonoidHomClass.isometry_iff_norm ι).mpr (fun _ => rfl)
  have ht : Isometry τ := (AddMonoidHomClass.isometry_iff_norm τ).mpr hn
  let f := Completion.extensionHom ι hi.continuous
  let g := Completion.extensionHom τ ht.continuous
  have hf : Isometry f := hi.completion_extension
  have hg : Isometry g := ht.completion_extension
  letI := isometricAlgebra f hf
  haveI : IsUltrametricDist (Completion L) := IsUltrametricDist.of_normedAlgebra' K
  exact transports_of_lifts f g hf hg (fun x : L => (x : Completion L))
    (fun a => (Completion.extensionHom_coe ι hi.continuous a).symm)
    (fun a => (Completion.extensionHom_coe τ ht.continuous a).symm)

end MazurTate

end
end PeriodTransport

section TraceComposition

/-! Iterating cyclic traces. If the kernel is generated by P of order
a b, first trace over the multiples of bP, then over the image of P. -/

open scoped Classical
noncomputable section

namespace MazurQuotient

variable {M N T K : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup T]
    [Field K] {a b : ℕ} {P : M}

theorem cycle_mul (a b : ℕ) (P : M) (u : M → K) (X : M) :
    cycle (a*b) P u X =
      ∑ j : Fin b, cycle a (b • P) u (X + j.val • P) := by
  unfold cycle
  rw [←Equiv.sum_comp (finProdFinEquiv : Fin a × Fin b ≃ Fin (a*b)),
    Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  change u (X + (j.val+b*i.val) • P) = _
  rw [add_smul,Nat.mul_comm b,mul_smul,add_assoc]

theorem HasTrace.comp {f : M →+ N} {g : N →+ T} {u : M → K} {v : N → K} {w : T → K}
    (h : HasTrace a (b • P) f u v) (k : HasTrace b (f P) g v w) (hk : g (f P) = 0) :
    HasTrace (a*b) P (g.comp f) u w := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨t,ht,hg⟩ := k
  refine ⟨s*t,mul_ne_zero hs ht,?_⟩
  intro A B hA hB
  change g (f A) ≠ 0 at hA
  change g (f B) ≠ 0 at hB
  have nz (X : M) (hX : g (f X) ≠ 0) (i : ℕ) : f (X+i • P) ≠ 0 := by
    intro hz
    apply hX
    simpa only [map_add,map_nsmul,hk,smul_zero,add_zero,map_zero] using congrArg g hz
  rw [cycle_mul,cycle_mul,←Finset.sum_sub_distrib,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,mul_assoc,←hg _ _ hA hB]
  unfold cycle
  rw [←Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←map_nsmul,←map_add,←map_add]
  exact he _ _ (nz _ hA i.val) (nz _ hB i.val)

theorem order_divisor (ho : addOrderOf P = a*b) (ha : 0 < a) :
    addOrderOf (a • P) = b := by
  rw [addOrderOf_nsmul_of_dvd ha.ne' (by rw [ho];exact dvd_mul_right _ _),ho,Nat.mul_div_cancel_left _ ha]

theorem order_image (ho : addOrderOf P = a*b) (ha : 0 < a)
    (f : M →+ N) (g : N →+ M) (h : ∀ X, g (f X) = a • X) (hk : f (b • P) = 0) :
    addOrderOf (f P) = b := by
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [←map_nsmul,hk])
  · rw [←order_divisor ho ha,←h]
    exact addOrderOf_map_dvd g _

end MazurQuotient

end
end TraceComposition

section Vertical

/-! The image of torsion in the covering group. Under a power
quotient, the inverse image of this subgroup is again of this form. -/

namespace MazurTate
open MazurQuotient

variable {U G H : Type} [AddCommGroup U] [AddCommGroup G] [AddCommGroup H]
    {q t : U} {π : U →+ G} {ρ : U →+ H} {p m r : ℕ} {P : G} {v : U}

def Vertical (π : U →+ G) (m : ℕ) (P : G) : Prop :=
  ∃ u, m • u = 0 ∧ π u = P

theorem Vertical.of_mem (hv : m • v = 0) (he : P ∈ AddSubgroup.zmultiples (π v)) :
    Vertical π m P := by
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp he
  exact ⟨i • v,by rw [smul_comm,hv,smul_zero],(map_zsmul π i v).trans hi⟩

theorem Vertical.span (h : Vertical π m P) (ho : addOrderOf P = m) (hm : 0 < m)
    (hv : m • v = 0) (gen : ∀ w, m • w = 0 → w ∈ AddSubgroup.zmultiples v) :
    AddSubgroup.zmultiples P = AddSubgroup.zmultiples (π v) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp (gen u hu)
  have he : π u ∈ AddSubgroup.zmultiples (π v) :=
    AddSubgroup.mem_zmultiples_iff.mpr ⟨i,by rw [←map_zsmul,hi]⟩
  have hk : m • π v = 0 := by rw [←map_nsmul,hv,map_zero]
  have hf := isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m,hm,hk⟩
  letI : Finite (AddSubgroup.zmultiples (π v)) := hf.finite_zmultiples
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr he)
  rw [Nat.card_zmultiples,Nat.card_zmultiples,ho]
  exact Nat.le_of_dvd hm (addOrderOf_dvd_of_nsmul_eq_zero hk)

theorem QuotientPair.vertical_of_up {f : H →+ G} {g : G →+ H}
    (e : QuotientPair p ρ π f g) (c : Cover q π) (d : Cover t ρ)
    (ht : p • q = t) (h : Vertical ρ m (g P)) : Vertical π (p*m) P := by
  obtain ⟨u,rfl⟩ := c.surj P
  obtain ⟨w,hw,he⟩ := h
  rw [e.up,←map_nsmul] at he
  obtain ⟨i,hi⟩ := (d.ker (p • u-w)).mp (by rw [map_sub,he,sub_self])
  refine ⟨u-i • q,?_,by rw [map_sub,map_zsmul,c.at_period,smul_zero,sub_zero]⟩
  rw [mul_comm,mul_smul,smul_sub,smul_comm p i,ht,hi,sub_sub_cancel,hw]

theorem Cover.orientation_power (c : Cover q π) (hp : p.Prime)
    (ho : addOrderOf P = p * p^r) (hv : p • v = 0)
    (gen : ∀ w, p • w = 0 → w ∈ AddSubgroup.zmultiples v) :
    AddSubgroup.zmultiples (p^r • P) = AddSubgroup.zmultiples (π v) ∨
      ∃ u, (p*p^r) • u = q ∧ AddSubgroup.zmultiples P = AddSubgroup.zmultiples (π u) := by
  have hd := order_divisor (ho.trans (Nat.mul_comm _ _)) (pow_pos hp.pos r)
  rcases c.orientation hp hd hv gen with h | ⟨w,⟨hw,hq⟩,_⟩
  · exact Or.inl h
  obtain ⟨u,⟨hu,he⟩,_⟩ := c.branch_span hp hw hq.symm
  exact Or.inr ⟨u,by rw [mul_smul,hu,hw],he.symm⟩

end MazurTate

end Vertical

section PeriodAction

/-!
Normalize the conjugate of a period point by the inverse quotient
character. The resulting point differs from the original by a vertical
point. The invariant of the quotient recovers its exact parameter.
-/

open MazurLine MazurTate TateCurvesTheta WeierstrassCurve
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {m : ℕ}

theorem zsmul_nsmul_comm {G : Type*} [AddCommGroup G] (i : ℤ) (n : ℕ) (x : G) :
    i • n • x = n • i • x := by
  rw [← natCast_zsmul, ← natCast_zsmul, ← mul_zsmul, ← mul_zsmul, Int.mul_comm]

theorem inv_smul_of_killed {G : Type} [AddCommGroup G] (u : (ZMod m)ˣ)
    (hm : 0 < m) (x : G) (hx : m • x = 0) :
    (u⁻¹).val.val • u.val.val • x = x := by
  have : NeZero m := ⟨hm.ne'⟩
  have e : (u⁻¹).val.val * u.val.val ≡ 1 [MOD m] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,Nat.cast_one,Units.inv_mul]
  rw [←mul_smul]
  exact (nsmul_eq_nsmul_iff_modEq.mpr (e.of_dvd (addOrderOf_dvd_of_nsmul_eq_zero hx))).trans
    (one_smul ℕ x)

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {R T : Points E} {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] [IsAlgClosed K] [Algebra F K] {ι : L →ₐ[F] K}
    {s w : TateParameter K} {W : K → K}

theorem Characters.normalize (χ : Characters m R) (σ : L ≃ₐ[F] L)
    (hm : 0 < m) (ht : m • T = 0) :
    ∃ (S : Points E) (j : ℤ), S = T + j • R ∧
      S ∈ AddSubgroup.zmultiples (conjugate E σ T) ∧ conjugate E σ T = (χ.quotient σ).val.val • S := by
  let a := χ.quotient σ
  let S := (a⁻¹).val.val • conjugate E σ T
  have he : project R S = project R T := by
    dsimp only [S]
    rw [map_nsmul,χ.modLine σ T ht]
    exact inv_smul_of_killed a hm _ (by rw [←map_nsmul,ht,map_zero])
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp
    (project_zero_iff.mp (show project R (S-T) = 0 by rw [map_sub,he,sub_self]))
  refine ⟨S,j,by rw [hj,add_comm,sub_add_cancel],?_,?_⟩
  · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨((a⁻¹).val.val : ℤ),by rw [natCast_zsmul]⟩
  · have e := inv_smul_of_killed a⁻¹ hm (conjugate E σ T) (by rw [←map_nsmul,ht,map_zero])
    rw [inv_inv] at e
    exact e.symm

theorem Model.conjugate_period (a : Model E s.tateCurve ι) (h : TameResidueChar K)
    (hm : 0 < m) (hod : Odd m) (hR : Vertical (parametrization s h) m (a.f R))
    (χ : Characters m R) (σ : L ≃ₐ[F] L)
    (hW : Transports ι.toRingHom (ι.toRingHom.comp σ.toRingEquiv.toRingHom) W)
    (hw : w.q^m = s.q) (hT : a.f T = parametrization s h (Additive.ofMul w.q)) :
    ∃ t : TateParameter K, W (w.q : K) = (t.q : K) ∧
      (∀ ζ : L, W ((w.q : K) * ι ζ) = (t.q : K) * ι (σ ζ)) ∧
      a.f (conjugate E σ T) = (χ.quotient σ).val.val • parametrization s h (Additive.ofMul t.q) := by
  have ho : addOrderOf T = m := by
    rw [←addOrderOf_injective _ a.inj T,hT]
    exact (cover s h).order (show m • Additive.ofMul w.q = Additive.ofMul s.q from hw)
  have ht : m • T = 0 := by rw [←ho,addOrderOf_nsmul_eq_zero]
  have ev := a.evaluate_down h ho hm hod hw (congrArg AddSubgroup.zmultiples hT)
  obtain ⟨b,hb,hj⟩ := ev.descend (a.frame h)
  obtain ⟨S,j,hS,hs,he⟩ := χ.normalize σ hm ht
  obtain ⟨v,hv,hf⟩ := hR
  let u := Additive.ofMul w.q + j • v
  have hu : m • u = Additive.ofMul s.q := by
    dsimp only [u]
    rw [nsmul_add, ← zsmul_nsmul_comm j m v, hv, zsmul_zero, add_zero]
    exact hw
  have hfS : a.f S = parametrization s h u := by
    dsimp only [u]
    rw [hS,map_add,map_zsmul,hT,←hf,←map_zsmul,←map_add]
  have hoS : addOrderOf S = m := by
    rw [←addOrderOf_injective _ a.inj S,hfS]
    exact (cover s h).order hu
  have hi := (hb.conj σ).replace ((addOrderOf_injective _ (conjugate_inj σ) T).trans ho)
    hoS hm hs
  have hu' : u.toMul^m = s.q := congrArg Additive.toMul hu
  have hn : ‖(u.toMul : K)‖ ^ m < 1 := by
    rw [←norm_pow,←Units.val_pow_eq_pow_val,hu']
    exact s.norm_lt_one
  let t : TateParameter K := ⟨u.toMul,lt_of_not_ge fun hl => hn.not_ge (one_le_pow₀ hl)⟩
  have et := a.evaluate_down (s := t) h hoS hm hod hu' (congrArg AddSubgroup.zmultiples hfS)
  obtain ⟨A,B,C,hF⟩ := a.frame h
  have hj' : ι (σ b) = t.tateJ := by rw [←hi _ _ _ hF]; exact et A B C hF
  obtain ⟨t',ht',he',_,hmul⟩ := hW.period w b hj.symm
  have eq := t'.tateJ_injective t h.2 (ht'.trans hj')
  subst t'
  refine ⟨t,he',hmul,?_⟩
  rw [he,map_nsmul,hfS]
  rfl

end MazurQuotient

end
end PeriodAction

section VerticalTrace

/-!
A cyclic subgroup of order p^n with quotient parameter q^(p^n)
is necessarily the vertical subgroup. At a step with a nonvertical
order-p kernel the whole remaining subgroup comes from a period root.
-/

open MazurLine MazurQuotient TateCurvesTheta WeierstrassCurve
open scoped Classical
noncomputable section
namespace MazurTate

variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] [IsAlgClosed K] {p m : ℕ} {s t : TateParameter K}
    {P : s.tateCurve.toAffine.Point}

def Reaches (s : TateParameter K) (m : ℕ) (P : s.tateCurve.toAffine.Point)
    (t : TateParameter K) : Prop :=
  ∃ (f : s.tateCurve.toAffine.Point →+ t.tateCurve.toAffine.Point)
    (g : t.tateCurve.toAffine.Point →+ s.tateCurve.toAffine.Point),
      (∀ X, g (f X) = m • X) ∧ f P = 0 ∧ HasTrace m P f x x

omit [CharZero K] [IsAlgClosed K] in
theorem reaches_one (ho : addOrderOf P = 1) : Reaches s 1 P s := by
  have hz := addOrderOf_nsmul_eq_zero P
  rw [ho,one_smul] at hz
  refine ⟨AddMonoidHom.id _,AddMonoidHom.id _,fun X => (one_smul ℕ X).symm,hz,
    1,one_ne_zero,?_⟩
  intro A B _ _
  simp [cycle,hz]

omit [CharZero K] [IsAlgClosed K] in
theorem Reaches.comp {u : TateParameter K}
    (f : s.tateCurve.toAffine.Point →+ t.tateCurve.toAffine.Point)
    (g : t.tateCurve.toAffine.Point →+ s.tateCurve.toAffine.Point)
    (hgf : ∀ X, g (f X) = p • X)
    (h : HasTrace p (m • P) f x x) (h' : Reaches t m (f P) u) :
    Reaches s (p*m) P u := by
  obtain ⟨φ,ψ,he,hk,ht⟩ := h'
  refine ⟨φ.comp f,g.comp ψ,?_,hk,h.comp ht hk⟩
  intro X
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,he,map_nsmul,hgf,
    Nat.mul_comm p,mul_smul]

omit [CharZero K] [IsAlgClosed K] in
theorem reaches_down (h : TameResidueChar K) (hm : 0 < m) (ho : addOrderOf P = m)
    (ht : t.q ^ m = s.q) (hs : AddSubgroup.zmultiples P =
      AddSubgroup.zmultiples (parametrization s h (Additive.ofMul t.q))) :
    Reaches s m P t := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨φ,ψ,e⟩ := quotient_pair (cover s h) (cover t h) (m := m) ht
  have hmem : P ∈ AddSubgroup.zmultiples (parametrization s h (Additive.ofMul t.q)) := by
    rw [←hs]
    exact AddSubgroup.mem_zmultiples _
  have hk : P ∈ φ.ker := by rw [e.kernel_down (cover s h) (cover t h)];exact hmem
  have hq := (cover s h).order (show m • Additive.ofMul t.q = Additive.ofMul s.q from ht)
  exact ⟨φ,ψ,e.up_down (cover s h),hk,(e.trace_down ht).reindex hq ho hm hmem⟩

omit [CharZero K] [IsAlgClosed K] in
theorem exists_small_quotient (h : TameResidueChar K) (hm : 1 < m)
    (ho : addOrderOf P = m) {v : Additive Kˣ} (hv : m • v = Additive.ofMul s.q)
    (hs : AddSubgroup.zmultiples P = AddSubgroup.zmultiples (parametrization s h v)) :
    ∃ t : TateParameter K, Reaches s m P t ∧ t.q ≠ s.q ^ m := by
  have hv' : v.toMul^m = s.q := congrArg Additive.toMul hv
  have hn : ‖(v.toMul : K)‖ ^ m < 1 := by
    rw [←norm_pow,←Units.val_pow_eq_pow_val,hv']
    exact s.norm_lt_one
  let t : TateParameter K := ⟨v.toMul,lt_of_not_ge fun he => hn.not_ge (one_le_pow₀ he)⟩
  exact ⟨t,reaches_down h (by omega) ho hv' hs,
    (period_asymmetric (s := t) (t := s) hm hv').symm⟩

theorem quotient_choice (h : TameResidueChar K) (hp : p.Prime) (r : ℕ) (s : TateParameter K)
    (P : s.tateCurve.toAffine.Point) (ho : addOrderOf P = p^r) :
    ∃ t : TateParameter K, Reaches s (p^r) P t ∧
      (t.q = s.q^(p^r) → Vertical (parametrization s h) (p^r) P) := by
  induction r generalizing s with
  | zero =>
    rw [pow_zero] at ho ⊢
    have hz := addOrderOf_nsmul_eq_zero P
    rw [ho,one_smul] at hz
    exact ⟨s,reaches_one ho,fun _ => ⟨0,smul_zero _,(map_zero _).trans hz.symm⟩⟩
  | succ r ih =>
    rw [pow_succ'] at ho ⊢
    have : NeZero p := ⟨hp.ne_zero⟩
    obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K p
    obtain ⟨v,hv,h0,hgen⟩ := root_on_circle z hz hp.pos
    rcases (cover s h).orientation_power hp ho h0 hgen with he | ⟨u,hu,he⟩
    · let w : TateParameter K := ⟨s.q^p,by
        rw [Units.val_pow_eq_pow_val,norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) s.norm_lt_one hp.ne_zero⟩
      have hw : s.q^p = w.q := rfl
      obtain ⟨g,f,e⟩ := quotient_pair (cover w h) (cover s h) (m := p) hw
      have hmem : p^r • P ∈ AddSubgroup.zmultiples (parametrization s h v) := by
        rw [←he]
        exact AddSubgroup.mem_zmultiples _
      have hk : f (p^r • P) = 0 := by
        rw [←AddMonoidHom.mem_ker,e.kernel_up (cover w h) (cover s h) hw h0 hgen]
        exact hmem
      have h₁ := order_divisor (ho.trans (Nat.mul_comm _ _)) (pow_pos hp.pos _)
      have h₂ : addOrderOf (parametrization s h v) = p := by
        rw [←Nat.card_zmultiples,←he,Nat.card_zmultiples,h₁]
      have tr := (e.trace_up hw v.toMul (by rw [hv]; exact hz)).reindex h₂ h₁ hp.pos hmem
      have hf := e.down_up (cover s h)
      obtain ⟨t,ht,hcond⟩ := ih w (f P) (order_image ho hp.pos f g hf hk)
      refine ⟨t,Reaches.comp f g hf tr ht,?_⟩
      intro htq
      apply e.vertical_of_up (cover s h) (cover w h) hw
      apply hcond
      rw [htq,pow_mul,hw]
    · have hgt : 1 < p * p^r := by rw [←pow_succ']; exact one_lt_pow₀ hp.one_lt (by omega)
      obtain ⟨t,ht,hne⟩ := exists_small_quotient h hgt ho hu he
      exact ⟨t,ht,fun hq => (hne hq).elim⟩

end MazurTate

end
end VerticalTrace

section DualLine

/-! Recover the dual line directly on the quotient curve. The
invariant of the dual kernel is the original j. Its uniqueness is
a statement about the full prime-power trace. -/

open MazurLine TateCurvesTheta MazurTate WeierstrassCurve
open scoped Classical
noncomputable section

namespace MazurTate

variable {K : Type} [Field K] {G : Type} [AddCommGroup G] {π : Additive Kˣ →+ G}
    {q v : Additive Kˣ} {m : ℕ}

theorem Cover.root_order (c : Cover q π) (hm : 0 < m) (hv : m • v = 0)
    (hz : IsPrimitiveRoot (v.toMul : K) m) : addOrderOf (π v) = m := by
  apply Nat.dvd_antisymm
  · exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [←map_nsmul,hv,map_zero])
  · apply hz.dvd_of_pow_eq_one
    have he : addOrderOf (π v) • v = 0 := by
      apply c.injective_torsion hm
      · rw [smul_comm,hv,smul_zero]
      · exact smul_zero _
      · rw [map_nsmul,addOrderOf_nsmul_eq_zero,map_zero]
    exact congrArg (fun w : Additive Kˣ => (w.toMul : K)) he

end MazurTate

namespace MazurQuotient
variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [CharZero K] [IsAlgClosed K] [Algebra F K] {ι : L →ₐ[F] K}
    {s t : TateParameter K} {p n m : ℕ} {P : Points E}

theorem Model.vertical_of_invariant (a : Model E s.tateCurve ι) (h : TameResidueChar K)
    (hp : p.Prime) (hod : Odd p) (hst : s.q^(p^n) = t.q)
    (ho : addOrderOf P = p^n) (he : Evaluates ι (p^n) P t.tateJ) :
    Vertical (parametrization s h) (p^n) (a.f P) := by
  have hfp := (addOrderOf_injective _ a.inj P).trans ho
  obtain ⟨w,⟨f,g,hgf,hk,tr⟩,hw⟩ := quotient_choice h hp n s _ hfp
  have := w.tateCurve_isElliptic h.2
  obtain ⟨A,B,C,hF⟩ := a.frame h
  have hq := a.equation ho (pow_pos hp.pos _) hod.pow f g hgf hk rfl tr A B C hF
  have hi := he _ _ _ hF
  rw [invariant_map,hq,←w.tateJ_eq_j h.2] at hi
  have eq := w.tateJ_injective t h.2 hi
  exact hw ((congrArg TateParameter.q eq).trans hst.symm)

theorem Model.root_lift (a : Model E s.tateCurve ι) (h : TameResidueChar K)
    (hm : 0 < m) {v : Additive Kˣ} (hv : m • v = 0)
    (hz : IsPrimitiveRoot (v.toMul : K) m) :
    ∃ R : Points E, addOrderOf R = m ∧ a.f R = parametrization s h v := by
  have he : m • parametrization s h v = 0 := by rw [←map_nsmul,hv,map_zero]
  obtain ⟨R,hR⟩ := a.lift m (finite_torsion s h hm) _ he
  refine ⟨R,?_,hR⟩
  rw [←addOrderOf_injective _ a.inj R,hR]
  exact (cover s h).root_order hm hv hz

theorem Model.dual_line (a : Model E s.tateCurve ι) (h : TameResidueChar K)
    (hp : p.Prime) (hod : Odd p) (hst : s.q^(p^n) = t.q)
    {y : F} (hy : t.tateJ = algebraMap F K y) :
    ∃ R : Points E, addOrderOf R = p^n ∧ HasInvariant (p^n) R (algebraMap F L y) ∧
      ∀ σ : L ≃ₐ[F] L, AddSubgroup.zmultiples (conjugate E σ R) = AddSubgroup.zmultiples R := by
  have hm := pow_pos hp.pos n
  have : NeZero (p^n) := ⟨hm.ne'⟩
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (p^n)
  obtain ⟨v,hval,hv,gen⟩ := root_on_circle z hz hm
  have hz' : IsPrimitiveRoot (v.toMul : K) (p^n) := by rw [hval];exact hz
  obtain ⟨R,hR,he⟩ := a.root_lift h hm hv hz'
  have ev := a.evaluate_up h hR hm hod.pow hst v.toMul hz' (congrArg AddSubgroup.zmultiples he)
  have hi : HasInvariant (p^n) R (algebraMap F L y) := by
    intro A B C hF
    exact ι.injective ((ev A B C hF).trans (hy.trans (ι.commutes y).symm))
  refine ⟨R,hR,hi,?_⟩
  intro σ
  have hc := hi.conj σ
  rw [σ.commutes] at hc
  have ht : Evaluates ι (p^n) (conjugate E σ R) t.tateJ := by
    intro A B C hF
    rw [hc A B C hF,ι.commutes,hy]
  have ho := (addOrderOf_injective _ (conjugate_inj σ) R).trans hR
  have hor := (addOrderOf_injective _ a.inj (conjugate E σ R)).trans ho
  have vert := a.vertical_of_invariant h hp hod hst ho ht
  apply reflect_span a.inj
  rw [he]
  exact vert.span hor hm hv gen

end MazurQuotient

end
end DualLine

section CyclotomicLine

/-!
Compare a period root w and its product with a primitive root of unity.
Their difference in the group is a vertical point. The power by which
the local automorphism acts on that point measures the ratio of the
line character to the quotient character.
-/

open MazurLine MazurTate TateCurvesTheta WeierstrassCurve
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {m : ℕ} {R : Points E} {K : Type} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] [IsAlgClosed K] [Algebra F K] {ι : L →ₐ[F] K}
    {s : TateParameter K}

theorem prim_pow_equal {x : L} (hx : IsPrimitiveRoot x m) (hm : 0 < m) {i j : ℕ} :
    x^i = x^j ↔ (i : ZMod m) = (j : ZMod m) := by
  have hf := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,hx.pow_eq_one⟩
  rw [hf.pow_eq_pow_iff_modEq,←hx.eq_orderOf,ZMod.natCast_eq_natCast_iff]

theorem prim_ratio {x y : L} (hx : IsPrimitiveRoot x m) (hy : IsPrimitiveRoot y m)
    (hm : 0 < m) {a b : (ZMod m)ˣ} (he : x ^ a.val.val = y ^ b.val.val) :
    y = x ^ (a/b).val.val := by
  have : NeZero m := ⟨hm.ne'⟩
  have h₁ : y ^ (b.val.val * (b⁻¹).val.val) = y^1 := by
    rw [prim_pow_equal hy hm,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
      Nat.cast_one,Units.mul_inv]
  rw [pow_one,pow_mul,←he,←pow_mul] at h₁
  rw [←h₁,prim_pow_equal hx hm,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val,div_eq_mul_inv]
  rfl

theorem prim_character_pow {ζ : L} (hz : IsPrimitiveRoot ζ m) (hm : 0 < m)
    (σ : L ≃ₐ[F] L) (a : (ZMod m)ˣ) (he : σ ζ = ζ ^ a.val.val) (k : ℕ) :
    (σ ^ k) ζ = ζ ^ (a^k).val.val := by
  have : NeZero m := ⟨hm.ne'⟩
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    change ζ = _
    apply (pow_one ζ).symm.trans
    rw [prim_pow_equal hz hm,Nat.cast_one,ZMod.natCast_zmod_val]
    rfl
  | succ k ih =>
    rw [pow_succ,pow_succ,AlgEquiv.mul_apply,he,map_pow,ih,←pow_mul,
      prim_pow_equal hz hm,Nat.cast_mul,ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rfl

omit [IsAlgClosed K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K] in
theorem parameter_of_power {x : Kˣ} (hm : 0 < m) (hx : x^m = s.q) :
    ∃ w : TateParameter K, w.q = x := by
  have hn : ‖(x : K)‖^m < 1 := by
    rw [←norm_pow,←Units.val_pow_eq_pow_val,hx]
    exact s.norm_lt_one
  exact ⟨⟨x,lt_of_not_ge fun he => hn.not_ge (one_le_pow₀ he)⟩,rfl⟩

theorem Model.ratio_at_period (a : Model E s.tateCurve ι) (h : TameResidueChar K)
    (hm : 0 < m) (hod : Odd m) (ho : addOrderOf R = m)
    (hr : Vertical (parametrization s h) m (a.f R)) (χ : Characters m R)
    (σ : L ≃ₐ[F] L) (hn : ∀ x : L, ‖ι (σ x)‖ = ‖ι x‖)
    (ζ : L) (hz : IsPrimitiveRoot ζ m) :
    σ ζ = ζ ^ (χ.ratio σ).val.val := by
  obtain ⟨W,hW⟩ := exists_transport ι.toRingHom (ι.toRingHom.comp σ.toRingEquiv.toRingHom) hn
  obtain ⟨u,hu⟩ := root_exists (Additive.ofMul s.q) hm
  obtain ⟨w,hw⟩ := parameter_of_power (s := s) (x := u.toMul) hm hu
  have hw' : w.q^m = s.q := by rw [hw]; exact hu
  obtain ⟨T,_,hT⟩ := a.period_lift h hm hw'
  have hzσ := hz.map_of_injective σ.injective
  obtain ⟨v,hv,h0,hgen⟩ := root_on_circle (ι ζ) (hz.map_of_injective ι.injective) hm
  obtain ⟨v',hv',h0',_⟩ := root_on_circle (ι (σ ζ)) (hzσ.map_of_injective ι.injective) hm
  have hspan := hr.span ((addOrderOf_injective _ a.inj R).trans ho) hm h0 hgen
  have hmem : parametrization s h v ∈ AddSubgroup.zmultiples (a.f R) := by
    rw [hspan]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have hi' : a.f (i • R) = parametrization s h v := by rw [map_zsmul,hi]
  have hmz : (w.q*v.toMul)^m = s.q := by
    have he : v.toMul^m = 1 := congrArg Additive.toMul h0
    rw [mul_pow,hw',he,mul_one]
  obtain ⟨w',hwz⟩ := parameter_of_power hm hmz
  have hwz' : w'.q^m = s.q := by rw [hwz,hmz]
  have hT' : a.f (T+i • R) = parametrization s h (Additive.ofMul w'.q) := by
    rw [map_add,hT,hi',←map_add,hwz]
    rfl
  obtain ⟨t,_,htmul,ht⟩ := a.conjugate_period h hm hod hr χ σ hW hw' hT
  obtain ⟨t',he,_,ht'⟩ := a.conjugate_period h hm hod hr χ σ hW hwz' hT'
  have het : t'.q = t.q * v'.toMul := by
    apply Units.ext
    rw [←he,hwz,Units.val_mul,hv,htmul,Units.val_mul,hv']
  have htq : Additive.ofMul t'.q = Additive.ofMul t.q + v' := congrArg Additive.ofMul het
  rw [map_add,map_add,ht,htq,map_add,smul_add] at ht'
  have heq := add_left_cancel ht'
  rw [map_zsmul, χ.act, zsmul_nsmul_comm i _ R, map_nsmul, hi'] at heq
  have hiuv : (χ.line σ).val.val • v = (χ.quotient σ).val.val • v' := by
    apply (cover s h).injective_torsion hm
    · rw [← mul_nsmul, mul_nsmul', h0, nsmul_zero]
    · rw [← mul_nsmul, mul_nsmul', h0', nsmul_zero]
    · rw [map_nsmul,map_nsmul,heq]
  apply prim_ratio hz hzσ hm (a := χ.line σ) (b := χ.quotient σ)
  apply ι.injective
  change ι (ζ ^ (χ.line σ).val.val) = ι (σ ζ ^ (χ.quotient σ).val.val)
  rw [map_pow,map_pow,←hv,←hv']
  exact congrArg (fun z : Additive Kˣ => (z.toMul : K)) hiuv

end MazurQuotient

end
end CyclotomicLine

section LineOpen

/-! An explicit finite extension over which the ratio character is trivial. -/

open MazurLine MazurTate IntermediateField WeierstrassCurve.Affine
open scoped Classical
noncomputable section

namespace MazurQuotient

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {m : ℕ} {R T : Points E}

private def coordinates (P : Points E) : Finset L :=
  match P with
  | .zero => ∅
  | .some x y _ => {x,y}

private theorem conjugate_fixed (σ : L ≃ₐ[F] L) (P : Points E)
    (h : ∀ x ∈ coordinates P, σ x = x) : conjugate E σ P = P := by
  cases P with
  | zero => rfl
  | some x y hxy =>
    have hx := h x (by simp [coordinates])
    have hy := h y (by simp [coordinates])
    exact Point.some.injEq .. |>.mpr ⟨hx,hy⟩

theorem Characters.open_kernel [NumberField F] [NeZero m] (χ : Characters m R) (h : LineBasis m R T) :
    IsOpen (χ.ratio.ker : Set (L ≃ₐ[F] L)) := by
  let S := coordinates R ∪ coordinates T
  let B := adjoin F (S : Set L)
  haveI : FiniteDimensional F B := finiteDimensional_adjoin (S := (S : Set L))
    (fun x _ => (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top)
  apply ArtinProduct.kernel_open_of_fixing χ.ratio B
  intro σ hσ
  have he : ∀ x ∈ S, σ x = x := fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff B σ).mp hσ x (subset_adjoin F _ hx)
  apply χ.ratio_eq_one h σ
  · exact conjugate_fixed σ R (fun x hx => he x (Finset.mem_union_left _ hx))
  · exact conjugate_fixed σ T (fun x hx => he x (Finset.mem_union_right _ hx))

end MazurQuotient

end
end LineOpen

section PowerCharacter

/-!
On the quotient curve, choose the dual line only once. Its characters
can then be compared to the action on roots of unity at each embedding,
including places whose ramification index is divisible by p.
-/

open MazurLine MazurTate TateCurvesTheta WeierstrassCurve
open scoped Classical
noncomputable section
namespace MazurQuotient

variable {F : Type} [Field F] [Algebra F L] {E : WeierstrassCurve F}
    {m : ℕ} {R : Points E} {K : Type} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [CharZero K] [IsAlgClosed K] [Algebra F K] {ι : L →ₐ[F] K}
    {s : TateParameter K}

theorem Model.line_basis (a : Model E s.tateCurve ι) (h : TameResidueChar K)
    (hm : 0 < m) (ho : addOrderOf R = m) (hr : Vertical (parametrization s h) m (a.f R)) :
    ∃ T : Points E, LineBasis m R T := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,hu⟩ := root_exists (Additive.ofMul s.q) hm
  obtain ⟨w,hw⟩ := parameter_of_power (s := s) (x := u.toMul) hm hu
  have hw' : w.q^m = s.q := by rw [hw]; exact hu
  obtain ⟨T,_,ht⟩ := a.period_lift h hm hw'
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  obtain ⟨v,_,hv,gen⟩ := root_on_circle z hz hm
  have hor := (addOrderOf_injective _ a.inj R).trans ho
  have hs := hr.span hor hm hv gen
  have hv' : addOrderOf (parametrization s h v) = m := by
    rw [←Nat.card_zmultiples,←hs,Nat.card_zmultiples,hor]
  have c := (cover s h).lineBasis hv' hu hv gen
  have he : a.f T = parametrization s h u := by rw [ht,hw];rfl
  refine ⟨T,LineBasis.restrict a.inj ?_⟩
  rw [he]
  refine ⟨hor,c.killed,?_,?_⟩
  · exact (congrArg (fun S : AddSubgroup s.tateCurve.toAffine.Point =>
      addOrderOf (QuotientAddGroup.mk' S (parametrization s h u))) hs).trans c.rank
  · intro X hx
    obtain ⟨i,j,hij⟩ := c.span _ hx
    have hm' : parametrization s h v ∈ AddSubgroup.zmultiples (a.f R) := by
      rw [hs]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hm'
    exact ⟨i,j*k,by rw [mul_smul,hk,hij]⟩

namespace PowerDisk
variable [NumberField F] {p n : ℕ} [hp : Fact p.Prime] (d : PowerDisk F p n)

abbrev curve := ofJ d.left

structure Dual (R : Points d.curve) : Prop where
  order : addOrderOf R = p^n
  value : HasInvariant (p^n) R (algebraMap F L d.right)
  stable : ∀ σ : L ≃ₐ[F] L, AddSubgroup.zmultiples (conjugate d.curve σ R) =
    AddSubgroup.zmultiples R

theorem dual_exists : ∃ R : Points d.curve, d.Dual R := by
  let i : L →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  letI : Algebra F ℂ_[p] := (restrictField F i).toRingHom.toAlgebra
  obtain ⟨s,t,hs,ht,he⟩ := d.params i
  have h := tame d.large
  have := s.tateCurve_isElliptic h.2
  have hj : s.tateCurve.j = algebraMap F ℂ_[p] d.curve.j := by
    rw [←s.tateJ_eq_j h.2,hs]
    unfold curve
    rw [ofJ_j]
    rfl
  obtain ⟨a⟩ := model_exists _ _ (overField F i) hj
  obtain ⟨R,ho,hi,hr⟩ := a.dual_line h hp.out (hp.out.odd_of_ne_two (ne_of_gt d.large)) he
    (y := d.right) ht
  exact ⟨R,ho,hi,hr⟩

variable {d} {R : Points d.curve}

theorem Dual.vertical (hR : d.Dual R) (i : L →ₐ[ℚ] ℂ_[p]) :
    letI : Algebra F ℂ_[p] := (restrictField F i).toRingHom.toAlgebra
    ∃ (s : TateParameter ℂ_[p]) (a : Model d.curve s.tateCurve (overField F i)),
      Vertical (parametrization s (tame d.large)) (p^n) (a.f R) := by
  letI : Algebra F ℂ_[p] := (restrictField F i).toRingHom.toAlgebra
  obtain ⟨s,t,hs,ht,he⟩ := d.params i
  have h := tame d.large
  have := s.tateCurve_isElliptic h.2
  have hj : s.tateCurve.j = algebraMap F ℂ_[p] d.curve.j := by
    rw [←s.tateJ_eq_j h.2,hs]
    unfold curve
    rw [ofJ_j]
    rfl
  obtain ⟨a⟩ := model_exists _ _ (overField F i) hj
  refine ⟨s,a,a.vertical_of_invariant h hp.out
    (hp.out.odd_of_ne_two (ne_of_gt d.large)) he hR.order ?_⟩
  intro A B C hF
  rw [hR.value A B C hF,ht]
  rfl

theorem Dual.basis (hR : d.Dual R) : ∃ T, LineBasis (p^n) R T := by
  let i : L →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  letI : Algebra F ℂ_[p] := (restrictField F i).toRingHom.toAlgebra
  obtain ⟨s,a,hr⟩ := hR.vertical i
  exact a.line_basis (tame d.large) (pow_pos hp.out.pos _) hR.order hr

theorem Dual.on_disk (hR : d.Dual R) (χ : Characters (p^n) R)
    (i : L →ₐ[ℚ] ℂ_[p]) (σ : L ≃ₐ[F] L) (hn : ∀ x : L, ‖i (σ x)‖ = ‖i x‖)
    (ζ : L) (hz : IsPrimitiveRoot ζ (p^n)) (k : ℕ) :
    (σ^k) ζ = ζ ^ ((χ.ratio^k) σ).val.val := by
  letI : Algebra F ℂ_[p] := (restrictField F i).toRingHom.toAlgebra
  obtain ⟨s,a,hr⟩ := hR.vertical i
  have hm := pow_pos hp.out.pos n
  have he := a.ratio_at_period (tame d.large) hm
    (hp.out.odd_of_ne_two (ne_of_gt d.large)).pow hR.order hr χ σ hn ζ hz
  rw [MonoidHom.pow_apply]
  exact prim_character_pow hz hm σ (χ.ratio σ) he k

end PowerDisk
end MazurQuotient

end
end PowerCharacter
