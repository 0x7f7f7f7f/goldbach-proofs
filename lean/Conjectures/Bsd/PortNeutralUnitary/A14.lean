import Conjectures.Bsd.PortNeutralUnitary.A13

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Coh.Codomain.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Rational
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable (W : Coh)

def pushForm (A : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.transport (W.post A f.ker) (f.outOf ((W.η.ob A).proj f.ker))

def codomain (A B : W.C.Ob) (f : W.G.Arr) : W.C.Ob :=
  W.pushForm ((Sheet.HasPlus.plus A B)) (f.copair (W.η.ob B).id)
variable [W.Strict] {A B C : W.C.Ob} {f g : W.G.Arr}
section
variable (s : f.src = W.η.ob A) (e : f.Epi) (k : W.Reg A f.ker)
include s e k

theorem isom_post_pushForm :
    W.Isom (W.post A f.ker) (W.pushForm A f) (f.outOf ((W.η.ob A).proj f.ker)) :=
  W.transport_isom k.bundle_post (by rw [Arr.src_outOf, Ob.tgt_proj, k.eta_post])
    (Arr.iso_outOf e (by exact Ob.epi_proj (W.η.ob A) f.ker) (by exact Eq.trans s (Eq.symm (Ob.src_proj (W.η.ob A) f.ker))) (by (focus (rewrite [Ob.ker_proj]; rotate_left; exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob A).full) s) (le_refl (W.η.ob A).full)); try with_reducible rfl))))

theorem d_pushForm :
    W.d (W.pushForm A f) = W.d A - W.deg A f.ker := by
  rw [← (W.isom_post_pushForm s e k).d, k.d_post]

private theorem pushForm_spec :
    W.Integral A (W.pushForm A f) f ∧ (W.lift A (W.pushForm A f) f).Epi := by
  let p := (W.η.ob A).proj f.ker
  have eq : (Sheet.Arr.comp (f.outOf p) p) = f :=
    Arr.outOf_comp (by unfold p; exact Ob.epi_proj (W.η.ob A) f.ker) (by unfold p; exact Eq.trans s (Eq.symm (Ob.src_proj (W.η.ob A) f.ker))) (by unfold p; (focus (rewrite [Ob.ker_proj]; rotate_left; exact le_trans (Arr.ker_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ (W.η.ob A).full) s) (le_refl (W.η.ob A).full)); try with_reducible rfl)))
  unfold p at eq
  have i := W.isom_post_pushForm s e k
  have I := i.toIntegral
  refine ⟨?_, ?_⟩
  · simpa only [eq] using I.comp k.integral_proj
  · have L := I.lift_comp k.integral_proj
    rw [eq, k.lift_proj] at L
    rw [L]
    exact i.iso_lift.epi.comp (by exact epi_proj W A f.ker) (by exact Eq.trans (tgt_proj W A f.ker) (Eq.symm (src_lift W (W.post A f.ker) (pushForm W A f) (f.outOf ((W.η.ob A).proj f.ker)))))

theorem integral_pushForm : W.Integral A (W.pushForm A f) f :=
  (W.pushForm_spec s e k).1

theorem epi_pushForm : (W.lift A (W.pushForm A f) f).Epi :=
  (W.pushForm_spec s e k).2
end
variable {W}

omit [W.Strict] in
theorem Integral.cancel_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (s : g.src = W.η.ob B) :
    W.Integral A C ((Sheet.Arr.comp g f)) ↔ W.Integral B C g := by
  rw [← i.eta_lift]
  exact W.integral_cancel_epi i.left i.right (by exact Arr.on_iff.mpr ⟨src_lift W A B f, tgt_lift W A B f⟩) e s

omit [W.Strict] in
theorem Integral.below_of_epi (i : W.Integral A B f) (e : (W.lift A B f).Epi)
    (j : W.Integral A C f) : W.Below B C := by
  constructor
  rw [← i.cancel_epi e (by exact Ob.src_id (W.η.ob B)), Arr.id_comp i.on.tgt]
  exact j

theorem Integral.pushForm_below (i : W.Integral A B f) (e : f.Epi) :
    W.Below (W.pushForm A f) B :=
  (W.integral_pushForm i.on.src e i.rational.reg_ker).below_of_epi
    (W.epi_pushForm i.on.src e i.rational.reg_ker) i

theorem Integral.pushForm_eq (i : W.Integral A B f) (e : (W.lift A B f).Epi) :
    W.pushForm A f = B := by
  have p : f.Epi := by rw [← i.eta_lift]; exact W.η.epi_arrT e
  exact (i.pushForm_below p).antisymm
    (i.below_of_epi e (W.integral_pushForm i.on.src p i.rational.reg_ker))

private theorem ker_copair_id {S : Sheet} (f : S.Arr) :
    (f.copair f.tgt.id).ker = (-f).graph := by
  apply Cut.ext; intro
  (focus (rewrite [Arr.mem_ker, Arr.mem_graph, Arr.src_neg, Arr.tgt_neg, Arr.src_copairP, Ob.src_id,
    Arr.copair_apply, Arr.neg_apply, Ob.src_id, Ob.id_apply, neg_eq_iff_add_eq_zero]; rotate_left; (expose_names; exact Cut.wt_mem (Arr.apply_mem (f.src.snd f.tgt) x) (Eq.mpr (congrArg (fun x => x.full ≤ f.tgt.full) (Ob.tgt_snd f.src f.tgt)) (le_refl f.tgt.full))); exact Eq.symm (Ob.tgt_id f.tgt); try with_reducible rfl))
  exact Iff.rfl
namespace Rational
variable (h : W.Rational A B f)
include h

omit [W.Strict] in
private theorem epi_copair_id : (f.copair (W.η.ob B).id).Epi :=
  Arr.Epi.copair_right (by exact Arr.Iso.epi (Ob.iso_id (W.η.ob B))) h.on.tgt

theorem integral_copair :
    W.Integral ((Sheet.HasPlus.plus A B)) (W.codomain A B f) (f.copair (W.η.ob B).id) :=
  have k := h.copair (W.integral_id h.right).rational
  W.integral_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem epi_copair :
    (W.lift ((Sheet.HasPlus.plus A B)) (W.codomain A B f) (f.copair (W.η.ob B).id)).Epi :=
  have k := h.copair (W.integral_id h.right).rational
  W.epi_pushForm k.on.src h.epi_copair_id k.reg_ker

theorem d_codomain : W.d (W.codomain A B f) = W.d B + W.pole A B f := by
  have k := h.copair (W.integral_id h.right).rational
  rw [codomain, W.d_pushForm k.on.src h.epi_copair_id k.reg_ker,
    ← h.on.tgt, ker_copair_id, W.d_plus, ← h.pole_neg, pole]
  ring

theorem integral_codomain : W.Integral A (W.codomain A B f) f := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inl h.left h.right)
  (focus (rewrite [Arr.copair_inl] at i; rotate_left; exact (Arr.on_iff.mp hf).left; exact Ob.src_id (W.η.ob B); try with_reducible rfl))
  exact i

theorem below_codomain : W.Below B (W.codomain A B f) := by
  have hf := h.on
  have i := h.integral_copair.comp (W.integral_inr h.left h.right)
  (focus (rewrite [Arr.copair_inr] at i; rotate_left; exact (Arr.on_iff.mp hf).left; exact Ob.src_id (W.η.ob B); exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Ob.tgt_id (W.η.ob B))); try with_reducible rfl))
  exact ⟨i⟩

theorem epi_lift_copair :
    ((W.lift A (W.codomain A B f) f).copair (W.incl B (W.codomain A B f))).Epi := by
  rw [incl, ← h.integral_codomain.lift_copair h.below_codomain.toIntegral]
  exact h.epi_copair

theorem integral_postcomp_iff (j : W.Integral B C g) :
    W.Integral A C ((Sheet.Arr.comp g f)) ↔ W.Integral (W.codomain A B f) C g := by
  refine ⟨fun i => ?_, fun k => k.comp h.integral_codomain⟩
  have hf := h.on
  have hg := j.on
  (focus (rewrite [← h.integral_copair.cancel_epi h.epi_copair (hg.src.trans h.below_codomain.eta),
    Arr.comp_copair, Arr.comp_id]; rotate_left; exact (Arr.on_iff.mp hg).left; exact Eq.trans (Arr.on_iff.mp hf).right (Eq.symm (Ob.tgt_id (W.η.ob B))); try with_reducible rfl))
  exact i.copair j

theorem integral_codomain_iff (k : W.Below B C) :
    W.Integral A C f ↔ W.Below (W.codomain A B f) C :=
  ⟨fun i => h.integral_copair.below_of_epi h.epi_copair (i.copair k.toIntegral),
   h.integral_codomain.grow⟩
end Rational

theorem Integral.codomain_eq (i : W.Integral A B f) : W.codomain A B f = B :=
  ((i.rational.integral_codomain_iff i.right.below).mp i).antisymm
    i.rational.below_codomain
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
end

-- C03.Coh.Forms.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Comm
open Conjectures.Bsd.SeedC03.Coh.Below
open Conjectures.Bsd.SeedC03.Coh.Rational
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet
variable {W : Coh} {A B C D : W.C.Ob} {X : W.G.Cut} {f : W.G.Arr}

theorem Comm.eta (h : W.Comm A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem Comm.r (h : W.Comm A B) : W.r A = W.r B := by rw [Coh.r,Coh.r,h.eta]

theorem formDist_comm (W : Coh) (A B) : W.formDist A B = W.formDist B A := add_comm _ _

variable [W.Strict]

theorem Below.comm (h : W.Below A B) : W.Comm A B := ⟨h.toIntegral.rational⟩

theorem Bundle.comm (a : W.Bundle A) : W.Comm A A := a.below.comm

@[simp] theorem comm_self : W.Comm A A ↔ W.Bundle A := ⟨fun h => h.left, Bundle.comm⟩

private theorem inv_id {S : Sheet} [S.Ab] (Z : S.Ob) : Z.id.inv = Z.id :=
  Z.iso_id.inv_eq_of_left rfl (Arr.comp_id rfl)
namespace Comm
variable (h : W.Comm A B)
include h

theorem symm : W.Comm B A := by
  have k := h.inv (by exact Ob.iso_id (W.η.ob A))
  rw [inv_id, h.eta] at k
  exact ⟨k⟩

theorem trans (k : W.Comm B C) : W.Comm A C := by
  have r := k.toRational.comp h.toRational
  rw [Arr.id_comp h.on.tgt] at r
  exact ⟨r⟩

theorem gap_nonneg : 0 ≤ W.formGap A B := h.pole_nonneg

theorem gap_le_iff : W.formGap A B ≤ 0 ↔ W.Below A B :=
  h.pole_le_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_zero_iff : W.formGap A B = 0 ↔ W.Below A B :=
  h.pole_zero_iff.trans ⟨Below.mk,Below.toIntegral⟩

theorem gap_triangle (k : W.Comm B C) :
    W.formGap A C ≤ W.formGap A B + W.formGap B C := by
  have le := k.pole_comp h.toRational
  rw [Arr.id_comp h.on.tgt, add_comm] at le
  exact le

theorem gap_symm :
    W.formGap B A = W.formGap A B + (W.d B - W.d A) := by
  rw [formGap, formGap, ← h.pole_inv (by exact Ob.iso_id (W.η.ob A)), inv_id, h.eta]

theorem d_le_gap : W.d A - W.d B ≤ W.formGap A B := by
  linarith [h.gap_symm, h.symm.gap_nonneg]

theorem dist_nonneg : 0 ≤ W.formDist A B := add_nonneg h.gap_nonneg h.symm.gap_nonneg

theorem gap_le_dist : W.formGap A B ≤ W.formDist A B :=
  le_add_of_nonneg_right h.symm.gap_nonneg

theorem d_le_dist : |W.d A - W.d B| ≤ W.formDist A B := by
  have l := h.d_le_gap.trans h.gap_le_dist
  have r := h.symm.d_le_gap.trans h.symm.gap_le_dist
  rw [W.formDist_comm] at r
  exact abs_le.mpr ⟨by linarith, l⟩

theorem dist_triangle (k : W.Comm B C) :
    W.formDist A C ≤ W.formDist A B + W.formDist B C := by
  unfold formDist
  linarith [h.gap_triangle k, k.symm.gap_triangle h.symm]
end Comm

theorem Below.formGap (h : W.Below A B) : W.formGap A B = 0 := h.comm.gap_zero_iff.mpr h

theorem Below.formGap_symm (h : W.Below A B) : W.formGap B A = W.d B - W.d A := by
  rw [h.comm.gap_symm,h.formGap,zero_add]

theorem Below.formDist (h : W.Below A B) : W.formDist A B = W.d B - W.d A := by
  rw [Coh.formDist,h.formGap,h.formGap_symm,zero_add]

theorem Bundle.formGap_self (a : W.Bundle A) : W.formGap A A = 0 := a.below.formGap

theorem Bundle.formDist_self (a : W.Bundle A) : W.formDist A A = 0 := by
  rw [a.below.formDist,sub_self]

theorem Comm.eq_of_dist_le (h : W.Comm A B) (le : W.formDist A B ≤ 0) : A = B := by
  have k := h.gap_le_iff.mp (h.gap_le_dist.trans le)
  rw [W.formDist_comm] at le
  exact k.antisymm (h.symm.gap_le_iff.mp (h.symm.gap_le_dist.trans le))

theorem Comm.dist_zero_iff (h : W.Comm A B) : W.formDist A B = 0 ↔ A = B :=
  ⟨fun e => h.eq_of_dist_le e.le, by rintro rfl; exact h.left.formDist_self⟩

theorem Below.comm_left (h : W.Below A C) (k : W.Below B C) : W.Comm A B :=
  h.comm.trans k.comm.symm

theorem Below.comm_right (h : W.Below C A) (k : W.Below C B) : W.Comm A B :=
  h.comm.symm.trans k.comm
namespace Comm
variable (h : W.Comm A B)
include h

private theorem glb :
    let M := W.domain A B (W.η.ob A).id
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M) := by
  have b := h.toRational.below
  refine ⟨b, ⟨?_⟩, fun D d e => (h.integral_iff d).mp ?_⟩
  · rw [b.eta]
    exact h.toRational.integral
  · rw [← d.eta]
    exact e.toIntegral

private theorem lub :
    let M := W.codomain A B (W.η.ob A).id
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D) :=
  ⟨⟨h.integral_codomain⟩, h.below_codomain, fun _ d e =>
    (h.integral_codomain_iff e).mp d.toIntegral⟩

private theorem meet_spec :
    W.Below (W.meet A B) A ∧ W.Below (W.meet A B) B ∧
      (∀ D, W.Below D A → W.Below D B → W.Below D (W.meet A B)) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below M A ∧ W.Below M B ∧ (∀ D, W.Below D A → W.Below D B → W.Below D M)) ⟨_,h.glb⟩

private theorem join_spec :
    W.Below A (W.join A B) ∧ W.Below B (W.join A B) ∧
      (∀ D, W.Below A D → W.Below B D → W.Below (W.join A B) D) :=
  Classical.epsilon_spec (p := fun M =>
    W.Below A M ∧ W.Below B M ∧ (∀ D, W.Below A D → W.Below B D → W.Below M D)) ⟨_,h.lub⟩

theorem meet_left : W.Below (W.meet A B) A := h.meet_spec.1

theorem meet_right : W.Below (W.meet A B) B := h.meet_spec.2.1

theorem join_left : W.Below A (W.join A B) := h.join_spec.1

theorem join_right : W.Below B (W.join A B) := h.join_spec.2.1
end Comm

theorem Below.meet (h : W.Below C A) (k : W.Below C B) : W.Below C (W.meet A B) :=
  (h.comm_right k).meet_spec.2.2 _ h k

theorem Below.join (h : W.Below A C) (k : W.Below B C) : W.Below (W.join A B) C :=
  (h.comm_left k).join_spec.2.2 _ h k
namespace Comm
variable (h : W.Comm A B)
include h

theorem below_meet : W.Below C (W.meet A B) ↔ W.Below C A ∧ W.Below C B :=
  ⟨fun x => ⟨x.trans h.meet_left, x.trans h.meet_right⟩, fun x => x.1.meet x.2⟩

theorem join_below : W.Below (W.join A B) C ↔ W.Below A C ∧ W.Below B C :=
  ⟨fun x => ⟨h.join_left.trans x, h.join_right.trans x⟩, fun x => x.1.join x.2⟩

theorem meet_comm : W.meet A B = W.meet B A :=
  (h.meet_right.meet h.meet_left).antisymm (h.symm.meet_right.meet h.symm.meet_left)

theorem join_comm : W.join A B = W.join B A :=
  (h.symm.join_right.join h.symm.join_left).antisymm (h.join_right.join h.join_left)

theorem domain_eq : W.domain A B (W.η.ob A).id = W.meet A B :=
  (h.glb.1.meet h.glb.2.1).antisymm (h.glb.2.2 _ h.meet_left h.meet_right)

theorem codomain_eq : W.codomain A B (W.η.ob A).id = W.join A B :=
  (h.lub.2.2 _ h.join_left h.join_right).antisymm (h.lub.1.join h.lub.2.1)

theorem gap_meet : W.formGap A B = W.d A - W.d (W.meet A B) := by
  rw [Coh.formGap,h.pole_eq,h.domain_eq]

theorem gap_join : W.formGap A B = W.d (W.join A B) - W.d B := by
  rw [Coh.formGap, ← h.codomain_eq, h.d_codomain, add_sub_cancel_left]

theorem d_meet : W.d (W.meet A B) = W.d A - W.formGap A B := by
  rw [h.gap_meet, sub_sub_cancel]

theorem d_join : W.d (W.join A B) = W.d B + W.formGap A B := by
  rw [h.gap_join, add_sub_cancel]

theorem valuation : W.d (W.join A B) + W.d (W.meet A B) = W.d A + W.d B := by
  rw [h.d_join, h.d_meet]; ring

theorem dist_eq : W.formDist A B = W.d (W.join A B) - W.d (W.meet A B) := by
  rw [Coh.formDist,h.gap_join,h.symm.gap_meet,← h.meet_comm]; ring

theorem integral_meet :
    W.Integral C (W.meet A B) f ↔ W.Integral C A f ∧ W.Integral C B f := by
  refine ⟨fun i => ⟨i.grow h.meet_left,i.grow h.meet_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.domain_eq, ← h.integral_comp_iff i, Arr.id_comp i.on.tgt]
  exact j

theorem integral_join :
    W.Integral (W.join A B) C f ↔ W.Integral A C f ∧ W.Integral B C f := by
  refine ⟨fun i => ⟨i.shrink h.join_left,i.shrink h.join_right⟩,fun ⟨i,j⟩ => ?_⟩
  rw [← h.codomain_eq, ← h.integral_postcomp_iff j, Arr.comp_id i.on.src]
  exact i

theorem epi_join :
    ((W.incl A (W.join A B)).copair (W.incl B (W.join A B))).Epi := by
  rw [← h.codomain_eq]
  exact h.epi_lift_copair

theorem im_meet :
    ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im =
      W.sat ((Sheet.HasPlus.plus A B)) (W.η.ob A).id.graph := by
  rw [h.sat_graph, h.domain_eq, incl, incl, h.meet_left.eta]

theorem saturated_meet :
    W.Saturated ((Sheet.HasPlus.plus A B)) ((W.incl (W.meet A B) A).pair (W.incl (W.meet A B) B)).im := by
  rw [h.im_meet]
  exact h.graph.saturated

theorem meet_mono (x : W.Below A C) (y : W.Below B D) :
    W.Below (W.meet A B) (W.meet C D) :=
  (h.meet_left.trans x).meet (h.meet_right.trans y)

theorem join_mono (x : W.Below A C) (y : W.Below B D) :
    W.Below (W.join A B) (W.join C D) :=
  have k := x.comm.symm.trans (h.trans y.comm)
  (x.trans k.join_left).join (y.trans k.join_right)
end Comm
namespace Below
variable (h : W.Below A C) (k : W.Below B C)
include h k

theorem meet_below : W.Below (W.meet A B) C :=
  (h.comm_left k).meet_left.trans h

theorem im_meet :
    (W.incl (W.meet A B) C).im = (W.incl A C).im ⊓ (W.incl B C).im := by
  have m := h.comm_left k
  refine le_antisymm (le_inf (m.meet_left.im_mono h) (m.meet_right.im_mono k)) ?_
  have i := h.fullCut.inf k.fullCut
  rw [← i.im_incl, ← i.below.below_iff (h.meet_below k), m.below_meet,
    i.below.below_iff h, i.below.below_iff k, i.im_incl]
  exact ⟨inf_le_left,inf_le_right⟩

theorem im_join :
    (W.incl (W.join A B) C).im = (W.incl A C).im ⊔ (W.incl B C).im := by
  have m := h.comm_left k
  have j := h.join k
  (focus (rewrite [← m.epi_join.im_comp (show _ = (W.incl (W.join A B) C).src by exact Eq.trans (Eq.trans (Arr.tgt_copair (W.incl A (W.join A B)) (W.incl B (W.join A B))) (tgt_incl_bundle W A (W.join A B))) (Eq.symm (src_incl_bundle W (W.join A B) C))),
    Arr.comp_copair, j.incl_incl m.join_left, j.incl_incl m.join_right, Arr.im_copair]; rotate_left; exact Eq.trans (tgt_incl_bundle W A C) (Eq.symm (tgt_incl_bundle W B C)); exact Eq.trans (tgt_incl_bundle W A (W.join A B)) (Eq.symm (tgt_incl_bundle W B (W.join A B))); try with_reducible rfl))

theorem gap_im :
    W.charge.gap (W.incl A C).im (W.incl B C).im = W.formGap A B := by
  rw [Charge.gap, ← h.im_meet k, h.charge_im, (h.meet_below k).charge_im,
    (h.comm_left k).gap_meet]

theorem d1_im :
    W.charge.d1 (W.incl A C).im (W.incl B C).im = W.formDist A B := by
  rw [Charge.d1, h.gap_im k, k.gap_im h, Coh.formDist]
end Below

theorem Below.pole_between (h : W.Below A C) (k : W.Below B D) (i : W.Integral C D f) :
    W.pole A B f = W.charge.gap ((W.lift C D f).map (W.incl A C).im) (W.incl B D).im := by
  have b := k.comm.symm
  have j := i.shrink h
  have eq := b.pole_precomp j
  have meet : W.meet D B = B := b.meet_right.antisymm (k.meet k.left.below)
  rwa [Arr.id_comp j.on.tgt, b.domain_eq, meet, ← i.lift_incl h, Arr.im_comp] at eq
namespace FullCut
variable {U V : W.C.Cut} (h : W.FullCut A U) (k : W.FullCut A V)
include h k

theorem comm : W.Comm (A.sub U) (A.sub V) := h.below.comm_left k.below

theorem meet_sub : W.meet (A.sub U) (A.sub V) = A.sub (U ⊓ V) := by
  rw [← (h.below.meet_below k.below).im_inj (h.inf k).below, h.below.im_meet k.below,
    h.im_incl, k.im_incl, (h.inf k).im_incl]

theorem join_sub : W.join (A.sub U) (A.sub V) = A.sub (U ⊔ V) := by
  rw [← (h.below.join k.below).im_inj (h.sup k).below, h.below.im_join k.below,
    h.im_incl, k.im_incl, (h.sup k).im_incl]

theorem formGap : W.formGap (A.sub U) (A.sub V) = W.charge.gap U V := by
  rw [← h.below.gap_im k.below, h.im_incl, k.im_incl]

theorem formDist : W.formDist (A.sub U) (A.sub V) = W.charge.d1 U V := by
  rw [← h.below.d1_im k.below, h.im_incl, k.im_incl]
end FullCut
namespace Below
variable (h : W.Below A B)
include h

theorem meet_left : W.meet A B = A :=
  h.comm.meet_left.antisymm (h.left.below.meet h)

theorem meet_right : W.meet B A = A :=
  h.comm.meet_comm.symm.trans h.meet_left

theorem join_right : W.join A B = B :=
  (h.join h.right.below).antisymm h.comm.join_right

theorem join_left : W.join B A = B :=
  h.comm.join_comm.symm.trans h.join_right
end Below

theorem comm_iff_lower :
    W.Comm A B ↔ ∃ C, W.Below C A ∧ W.Below C B :=
  ⟨fun h => ⟨_, h.meet_left, h.meet_right⟩, fun ⟨_,h,k⟩ => h.comm_right k⟩

theorem comm_iff_upper :
    W.Comm A B ↔ ∃ C, W.Below A C ∧ W.Below B C :=
  ⟨fun h => ⟨_, h.join_left, h.join_right⟩, fun ⟨_,h,k⟩ => h.comm_left k⟩
namespace Rational
variable (r : W.Rational A B f)
include r

theorem change_left (h : W.Comm A C) : W.Rational C B f := by
  have k := r.comp h.symm.toRational
  rwa [Arr.comp_id (r.on.src.trans h.eta)] at k

theorem change_right (h : W.Comm B C) : W.Rational A C f := by
  have k := h.toRational.comp r
  rwa [Arr.id_comp r.on.tgt] at k

theorem change (h : W.Comm A C) (k : W.Comm B D) : W.Rational C D f :=
  (r.change_left h).change_right k

theorem pole_left (h : W.Comm A C) :
    W.pole C B f ≤ W.pole A B f + W.formGap C A := by
  have le := r.pole_comp h.symm.toRational
  rw [Arr.comp_id (r.on.src.trans h.eta)] at le
  exact le

theorem pole_right (h : W.Comm B C) :
    W.pole A C f ≤ W.pole A B f + W.formGap B C := by
  have le := h.pole_comp r
  rw [Arr.id_comp r.on.tgt, add_comm] at le
  exact le

theorem pole_change (h : W.Comm A C) (k : W.Comm B D) :
    W.pole C D f ≤ W.pole A B f + W.formGap C A + W.formGap B D :=
  ((r.change_left h).pole_right k).trans (add_le_add (r.pole_left h) le_rfl)
end Rational
namespace Comm
variable (h : W.Comm A B)
include h

theorem host_iff : W.Host A X ↔ W.Host B X :=
  h.meet_left.host_iff.symm.trans h.meet_right.host_iff

theorem reg_iff : W.Reg A X ↔ W.Reg B X :=
  h.meet_left.reg_iff.symm.trans h.meet_right.reg_iff

theorem visible_iff : W.Visible A X ↔ W.Visible B X :=
  h.meet_left.visible_iff.symm.trans h.meet_right.visible_iff

theorem rational_iff (k : W.Comm C D) : W.Rational A C f ↔ W.Rational B D f :=
  ⟨fun r => r.change h k, fun r => r.change h.symm k.symm⟩
variable (x : W.Reg A X)
include x

theorem deg_le_gap : W.deg A X - W.deg B X ≤ W.formGap A B := by
  rw [h.gap_meet]
  have y := h.meet_left.reg_iff.mpr x
  linarith [h.meet_left.deg_diff_le y, h.meet_right.deg_le y]

theorem deg_le_dist : |W.deg A X - W.deg B X| ≤ W.formDist A B := by
  have l := (h.deg_le_gap x).trans h.gap_le_dist
  have r := (h.symm.deg_le_gap (h.reg_iff.mp x)).trans h.symm.gap_le_dist
  rw [W.formDist_comm] at r
  exact abs_le.mpr ⟨by linarith,l⟩
end Comm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- C03.Limit.FullCut.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
namespace BLink.FullCut
variable {a b : L.BLink} {F H : ∀ i, (W i).C.Cut} {G K : V.C.Cut}

def sub (h : a.FullCut F G) : L.BLink := ⟨_, _, _, h.pass⟩

omit [UPTheory] in
open Conjectures.Bsd.SeedC03.HeckeWeil.AR in
private theorem of_eta {S : Coh} {X} {A} (b : S.Bundle A)
    (l : X ≤ A.full) (e : S.η.ob (A.sub X) = S.η.ob A) :
    S.FullCut A X :=
  ⟨b, l, eq_of_len_eq (by exact Map.cut_le_full S.η (Map.dom_all S.η A) l) (by rw [← S.r_sub l, Coh.r, e]; rfl)⟩

theorem full_src (h : a.FullCut F G) :
    ∀ᶠ i in U, (W i).FullCut (a.src i) (F i) := by
  filter_upwards [a.bundle_src, h.host, h.sub.eta_src, a.eta_src] with i b l e e'
  exact of_eta b l (e.trans e'.symm)

theorem full_tgt (h : a.FullCut F G) : V.FullCut a.tgt G :=
  of_eta a.bundle_tgt h.le (h.sub.eta_tgt.trans a.eta_tgt.symm)
variable [L.BundleLaws]

theorem charge (h : a.FullCut F G) :
    Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G)) := by
  rw [← V.d_sub h.le]
  exact h.sub.d.congr' (h.host.mono fun i l => (W i).d_sub l)
variable [∀ i, (W i).Strict] [V.Strict]

theorem mono (h : a.FullCut F G) (k : a.FullCut H K)
    (l : ∀ᶠ i in U, F i ≤ H i) : G ≤ K :=
  (h.full_tgt.below_iff k.full_tgt).mp
    (h.sub.below k.sub rfl (by
      filter_upwards [h.full_src, k.full_src, l] with i x y r
      exact (x.below_iff y).mpr r))

theorem of_below (e : b.g = a.g)
    (lo : ∀ᶠ i in U, (W i).Below (b.src i) (a.src i)) :
    a.FullCut (fun i => ((W i).incl (b.src i) (a.src i)).im) (V.incl b.tgt a.tgt).im where
  host := lo.mono fun _ _ => Below.im_le ..
  le := Below.im_le ..
  pass := by
    rw [(b.below a e lo).sub_im, ← e]
    exact b.pass.congr (lo.mono fun _ h => h.sub_im.symm)

theorem total_of_adm (h : ∀ᶠ i in U, (W i).FullCut (a.src i) (F i))
    (adm : Adm U W (fun i => (a.src i).sub (F i))) :
    ∃ G, a.FullCut F G := by
  let b := L.mkBLink adm a.g ((h.and a.eta_src).mono fun _ p => p.1.eta_sub.trans p.2)
  exact ⟨_, (of_below (b := b) (a := a) rfl (h.mono fun _ p => p.below)).congr
    (h.mono fun _ p => p.im_incl)⟩
variable [∀ i, (W i).Metric]

theorem total (h : a.FullCut F G) (lo : ∀ᶠ i in U, F i ≤ H i)
    (hi : ∀ᶠ i in U, H i ≤ (a.src i).full) :
    ∃ K, a.FullCut H K := by
  have z := ((h.full_src.and lo).and hi).mono fun _ p => p.1.1.of_le p.1.2 p.2
  exact total_of_adm z (h.sub.adm.of_between a.adm
    (((h.full_src.and lo).and z).mono fun _ p => (p.1.1.below_iff p.2).mpr p.1.2)
    (z.mono fun _ p => p.below))

omit [UPTheory] [Small.{1} ι] [L.BundleLaws] [V.Strict] in
private theorem between
    {A B C : ∀ i, (W i).C.Ob} {X : ∀ i, (W i).G.Cut}
    (a : Adm.Pieces U W A X) (c : Adm.Pieces U W C X)
    (lo : ∀ᶠ i in U, (W i).Below (A i) (B i))
    (hi : ∀ᶠ i in U, (W i).Below (B i) (C i)) :
    Adm.Pieces U W B X := by
  have r := (lo.and a.reg).mono fun _ p => p.1.reg_iff.mp p.2
  exact ⟨r,
    a.pre.of_between c.pre
      ((lo.and a.reg).mono fun _ p => p.1.pre p.2)
      ((hi.and r).mono fun _ p => p.1.pre p.2),
    a.post.of_between c.post
      ((lo.and a.reg).mono fun _ p => p.1.post p.2)
      ((hi.and r).mono fun _ p => p.1.post p.2)⟩

omit [L.BundleLaws] [V.Strict] in
private theorem idPieces {b : L.BLink}
    (h : ∀ᶠ i in U, (W i).η.ob (a.src i) = (W i).η.ob (b.src i)) :
    Adm.Pieces U W (b.plus b).src (fun i => ((W i).η.ob (a.src i)).id.graph) := by
  apply (b.adm.pieces_graph b.adm (f := fun i => (b.src i).id)
    (Eventually.of_forall fun i => by exact Arr.on_iff.mpr ⟨Ob.src_id (b.src i), Ob.tgt_id (b.src i)⟩)).congr
  filter_upwards [h] with i hi
  rw [(W i).η.arr_idT, hi]

omit [V.Strict] in
private theorem gap_between (s t : L.BLink) (e : a.g = b.g)
    (sa : ∀ᶠ i in U, (W i).Below (s.src i) (a.src i))
    (sb : ∀ᶠ i in U, (W i).Below (s.src i) (b.src i))
    (ta : ∀ᶠ i in U, (W i).Below (a.src i) (t.src i))
    (tb : ∀ᶠ i in U, (W i).Below (b.src i) (t.src i)) :
    Tendsto (fun i => (W i).formGap (a.src i) (b.src i)) U (𝓝 (V.formGap a.tgt b.tgt)) := by
  have p : Adm.Pieces U W (a.plus b).src (fun i => ((W i).η.ob (a.src i)).id.graph) :=
    between (idPieces (b := s) (a := a) (sa.mono fun _ h => h.eta.symm))
      (idPieces (b := t) (a := a) (ta.mono fun _ h => h.eta))
      ((sa.and sb).mono fun _ h => h.1.plus h.2)
      ((ta.and tb).mono fun _ h => h.1.plus h.2)
  have r := BLink.recover_of_adm (a := a.plus b) (a.id_eta b e).graph p.reg p.pre p.post
  exact a.d.sub r.lim
variable {R : ∀ i, (W i).C.Cut} {S : V.C.Cut}
    (h : a.FullCut F G) (k : a.FullCut H K) (z : a.FullCut R S)
    (lh : ∀ᶠ i in U, R i ≤ F i) (lk : ∀ᶠ i in U, R i ≤ H i)
include h k z lh lk

theorem gap :
    Tendsto (fun i => (W i).charge.gap (F i) (H i)) U (𝓝 (V.charge.gap G K)) := by
  have l := gap_between (a := h.sub) (b := k.sub) z.sub a rfl
    (((z.full_src.and h.full_src).and lh).mono fun _ p => (p.1.1.below_iff p.1.2).mpr p.2)
    (((z.full_src.and k.full_src).and lk).mono fun _ p => (p.1.1.below_iff p.1.2).mpr p.2)
    (h.full_src.mono fun _ p => p.below) (k.full_src.mono fun _ p => p.below)
  rw [← h.full_tgt.formGap k.full_tgt]
  exact l.congr' ((h.full_src.and k.full_src).mono fun _ p => p.1.formGap p.2)

theorem inf : a.FullCut (F ⊓ H) (G ⊓ K) := by
  obtain ⟨M, m⟩ := z.total (H := F ⊓ H) ((lh.and lk).mono fun _ p => le_inf p.1 p.2)
    (h.host.mono fun _ p => inf_le_left.trans p)
  have c := tendsto_nhds_unique (h.charge.sub m.charge) (h.gap k z lh lk)
  have x := h.full_tgt.inf k.full_tgt
  have e := V.eq_of_charge_le
    (le_inf (m.mono h (Eventually.of_forall fun _ => inf_le_left))
      (m.mono k (Eventually.of_forall fun _ => inf_le_right)))
    x.le (m.full_tgt.eta.trans x.eta.symm) (sub_right_inj.mp c).ge
  rwa [← e]

theorem sup : a.FullCut (F ⊔ H) (G ⊔ K) := by
  obtain ⟨M, m⟩ := h.total (H := F ⊔ H) (Eventually.of_forall fun _ => le_sup_left)
    ((h.host.and k.host).mono fun _ p => sup_le p.1 p.2)
  have g := h.gap k z lh lk
  simp only [Charge.gap_eq_sup] at g
  have c := tendsto_nhds_unique (m.charge.sub k.charge) g
  have x := h.full_tgt.sup k.full_tgt
  have e := V.eq_of_charge_le
    (sup_le (h.mono m (Eventually.of_forall fun _ => le_sup_left))
      (k.mono m (Eventually.of_forall fun _ => le_sup_right)))
    m.le (x.eta.trans m.full_tgt.eta.symm) (sub_left_inj.mp c).le
  rwa [e]
end BLink.FullCut
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.FullOps.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
namespace BLink.FullCut
variable [L.BundleLaws] [∀ i, (W i).Strict] [V.Strict]
variable {a b : L.BLink} {F H : ∀ i, (W i).C.Cut} {G K : V.C.Cut}

theorem incl (h : a.FullCut F G) :
    h.sub.Arr a (fun i => (a.src i).incl (F i)) (a.tgt.incl G) := by
  rw [← h.full_tgt.incl]
  exact (BLink.Arr.incl h.sub a rfl (h.full_src.mono fun _ p => p.below)).congr
    (h.full_src.mono fun _ p => p.incl)

theorem image [∀ i, (W i).Metric] {f g} (h : a.Arr b f g)
    (m : ∀ᶠ i in U, (f i).Mono)
    (e : ∀ᶠ i in U, ((W i).η.arr (f i)).Epi) :
    b.FullCut (fun i => (f i).im) g.im := by
  have full := ((b.bundle_src.and h.host).and e).mono fun _ p =>
    p.1.1.fullCut_im p.1.2.tgt p.2
  let u := fun i => (f i).into ((b.src i).incl (f i).im)
  have on : ∀ᶠ i in U, (Sheet.Arr.On (u i) (a.src i) ((b.src i).sub (f i).im)) := by
    filter_upwards [h.host] with i t; unfold u; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_into (f i) ((b.src i).incl (f i).im)) (Arr.on_iff.mp t).left, Eq.trans (Arr.tgt_into (f i) ((b.src i).incl (f i).im)) (Ob.src_incl (b.src i) (f i).im)⟩
  have iso : ∀ᶠ i in U, (u i).Iso := by
    filter_upwards [m, h.host, full] with i n t z
    exact Arr.iso_into n (by exact Ob.mono_incl (b.src i) (f i).im) (by exact Eq.trans (Arr.on_iff.mp t).right (Eq.symm (Ob.tgt_incl (b.src i) (f i).im))) (Ob.im_incl z.le).symm
  obtain ⟨K, k⟩ := total_of_adm full (a.adm.of_iso ((on.and iso).mono fun _ p => ⟨_, p⟩))
  have v := a.arr_self k.sub on
  have eq := (k.incl.comp v).eq_of h (by
    filter_upwards [h.host, full] with i t z
    exact Arr.comp_into (by exact Ob.mono_incl (b.src i) (f i).im) (by exact Eq.trans (Arr.on_iff.mp t).right (Eq.symm (Ob.tgt_incl (b.src i) (f i).im))) (Ob.im_incl z.le).ge)
  rw [← eq, (v.iso iso).epi.im_comp (v.tgt.trans (by rfl)), Ob.im_incl k.le]
  exact k

omit [∀ i, (W i).Strict] [V.Strict] in
theorem congr₂ (h : a.FullCut F G) (ev : ∀ᶠ i in U, F i = H i) (e : G = K) :
    a.FullCut H K :=
  e ▸ h.congr ev

theorem full (a : L.BLink) :
    a.FullCut (fun i => (a.src i).full) a.tgt.full := by
  refine (of_below (b := a) (a := a) rfl (a.bundle_src.mono fun _ b => b.below)).congr₂ ?_ ?_
  · filter_upwards [a.bundle_src] with i x
    rw [incl_self _ x, Ob.im_id]
  · rw [incl_self _ a.bundle_tgt, Ob.im_id]

theorem box (h : a.FullCut F G) (k : b.FullCut H K) :
    (a.plus b).FullCut (fun i => (a.src i).box (b.src i) (F i) (H i))
      (a.tgt.box b.tgt G K) := by
  have aux {S : Coh} [S.Strict] {A B X Y} (x : S.FullCut A X) (y : S.FullCut B Y) :
      (S.incl ((Sheet.HasPlus.plus (A.sub X) (B.sub Y))) ((Sheet.HasPlus.plus A B))).im = A.box B X Y := by
    rw [x.below.incl_plus y.below, Arr.im_plusP, x.im_incl, y.im_incl]; simp
  exact (of_below (b := h.sub.plus k.sub) (a := a.plus b) rfl
    ((h.full_src.and k.full_src).mono fun _ p => p.1.below.plus p.2.below)).congr₂
    ((h.full_src.and k.full_src).mono fun _ p => aux p.1 p.2)
    (aux h.full_tgt k.full_tgt)

theorem mul (h : a.FullCut F G) (k : b.FullCut H K) :
    (a * b).FullCut (F * H) (G * K) := by
  have aux {S : Coh} [S.Strict] {A B X Y} (x : S.FullCut A X) (y : S.FullCut B Y) :
      (S.incl (A.sub X * B.sub Y) (A * B)).im = X * Y := by
    rw [x.below.incl_mul y.below, Arr.im_mul, x.im_incl, y.im_incl]
  exact (of_below (b := h.sub * k.sub) (a := a * b) rfl
    ((h.full_src.and k.full_src).mono fun _ p => p.1.below.mul p.2.below)).congr₂
    ((h.full_src.and k.full_src).mono fun _ p => aux p.1 p.2)
    (aux h.full_tgt k.full_tgt)

theorem comap_incl (h : a.FullCut F G) (k : a.FullCut H K)
    (l : ∀ᶠ i in U, F i ≤ H i) :
    k.sub.FullCut (fun i => ((a.src i).incl (H i)).comap (F i))
      ((a.tgt.incl K).comap G) := by
  have aux {S : Coh} [S.Strict] {A X Y} (x : S.FullCut A X) (y : S.FullCut A Y)
      (le : X ≤ Y) :
      (S.incl (A.sub X) (A.sub Y)).im = (A.incl Y).comap X := by
    rw [← ((x.below_iff y).mpr le).comap_im y.below, x.im_incl, y.incl]
  have both := (h.full_src.and k.full_src).and l
  exact (of_below (b := h.sub) (a := k.sub) rfl
    (both.mono fun _ p => (p.1.1.below_iff p.1.2).mpr p.2)).congr₂
    (both.mono fun _ p => aux p.1.1 p.1.2 p.2)
    (aux h.full_tgt k.full_tgt (h.mono k l))
end BLink.FullCut
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end
end

-- C03.Limit.ArrowProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.ArrowProofs
open Sheet Filter Topology
section
variable {S : Sheet} [S.Tensor] {f g : S.Arr} {A B C D : S.Ob}

theorem graphRight [S.Rectangle] (h : (Sheet.Arr.On f A B)) (C : S.Ob) :
    (f * C.id).graph = (A.plusMul B C).map (f.graph * C.full) := by
  (focus (rewrite [Arr.graph, Arr.graph, ← C.im_id, ← Arr.im_mul, ← Arr.im_comp, Ob.plusMul_pair]; rotate_left; exact Eq.trans (Ob.tgt_id f.src) (Arr.on_iff.mp h).left; exact (Arr.on_iff.mp h).right; exact Ob.tgt_id C; exact Eq.trans (Eq.trans (Ob.src_id f.src) (Arr.on_iff.mp h).left) (Eq.symm (Arr.on_iff.mp h).left); try with_reducible rfl))
  simp [Ob.id_mul]

theorem viaSwap (h : (Sheet.Arr.On f A B)) (k : (Sheet.Arr.On g C D)) :
    (Sheet.Arr.comp (((Sheet.Arr.comp (D.swap B) (g * f)))) (A.swap C)) = f * g := by
  (focus (rewrite [Ob.swap_nat_on k h, Arr.comp_assoc, Ob.swap_swap, Arr.comp_id]; rotate_left; exact Eq.trans (Arr.src_mul f g) (Eq.trans (congrArg (fun x => x * g.src) (Arr.on_iff.mp h).left) (congrArg (fun x => A * x) (Arr.on_iff.mp k).left)); try with_reducible rfl))

theorem viaComp (h : (Sheet.Arr.On f A B)) (k : (Sheet.Arr.On g C D)) :
    (Sheet.Arr.comp (B.id * g) (f * C.id)) = f * g := by
  (focus (rewrite [← Arr.comp_mul_comp, Arr.id_comp, Arr.comp_id]; rotate_left; exact (Arr.on_iff.mp k).left; exact (Arr.on_iff.mp h).right; exact Eq.trans (Arr.on_iff.mp h).right (Eq.symm (Ob.src_id B)); exact Eq.trans (Ob.tgt_id C) (Eq.symm (Arr.on_iff.mp k).left); try with_reducible rfl))

theorem vertical (h : (Sheet.Arr.On f A B)) (k : (Sheet.Arr.On g C D)) :
    (Sheet.Arr.comp (B.id * g) (f * C.id)) = (Sheet.Arr.comp (f * D.id) (A.id * g)) := by
  (focus (rewrite [viaComp h k, ← Arr.comp_mul_comp, Arr.comp_id, Arr.id_comp]; rotate_left; exact (Arr.on_iff.mp k).right; exact (Arr.on_iff.mp h).left; exact Eq.trans (Ob.tgt_id A) (Eq.symm (Arr.on_iff.mp h).left); exact Eq.trans (Arr.on_iff.mp k).right (Eq.symm (Ob.src_id D)); try with_reducible rfl))
end
section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable [L.FractionLaws] [L.CutLaws]
variable {x y z x' y' : L.TLink} {F : ∀ i, (W i).C.Cut} {G : V.C.Cut}
variable {f g : ∀ i, (W i).C.Arr} {f' g' : V.C.Arr}
variable {a b : L.BLink}

theorem both {f f' g g'} (u : x.Arr y f f') (ev : ∀ᶠ i in U, f i = g i) (eq : f' = g') :
    x.Arr y g g' :=
  eq ▸ u.congr ev
variable [∀ i, (W i).Strict] [V.Strict]

omit [L.FractionLaws] [L.CutLaws] in
theorem pm (a b c : L.BLink) :
    (a.plus b * c).Arr ((a*c).plus (b*c))
      (fun i => (a.src i).plusMul (b.src i) (c.src i))
      (a.tgt.plusMul b.tgt c.tgt) :=
  ((BLink.Arr.fst a b).mul (BLink.Arr.id c)).pair
    ((BLink.Arr.snd a b).mul (BLink.Arr.id c))

theorem right (u : x.Arr y f f') (z : L.TLink) :
    (x * z).Arr (y * z)
      (fun i => f i * (z.src i).id) (f' * z.tgt.id) where
  host := u.host.mono fun _ p => p.mul ⟨rfl, rfl⟩
  on := u.on.mul ⟨rfl, rfl⟩
  graph := by
    have d : (x.plus y * z).Arr ((x*z).plus (y*z))
        (fun i => (x.src i).plusMul (y.src i) (z.src i))
        (x.tgt.plusMul y.tgt z.tgt) := by
      refine TLink.Arr.square (pm x.num y.num z.num) ?_ (Ob.plusMul_on ..)
        (Ob.plusMul_nat_on x.q_on y.q_on z.q_on)
      filter_upwards [x.p_on, y.p_on, z.p_on] with i p q r
      exact ⟨Ob.plusMul_on .., Ob.plusMul_nat_on p q r⟩
    rw [graphRight u.on]
    exact (map d (u.graph.mul (TLink.Cut.full z))).congr
      (u.host.mono fun _ p => (graphRight p _).symm)

theorem rightB (u : x.Arr y f f') (z : L.BLink) :
    (x.mulRight z).Arr (y.mulRight z)
      (fun i => f i * (z.src i).id) (f' * z.tgt.id) where
  host := u.host.mono fun _ p => p.mul ⟨rfl, rfl⟩
  on := u.on.mul ⟨rfl, rfl⟩
  graph := by
    have d : (TLink.mulRight (x.plus y) z).Arr ((x.mulRight z).plus (y.mulRight z))
        (fun i => (x.src i).plusMul (y.src i) (z.src i))
        (x.tgt.plusMul y.tgt z.tgt) := by
      refine TLink.Arr.square (pm x.num y.num z) ?_ (Ob.plusMul_on ..)
        (Ob.plusMul_nat_on x.q_on y.q_on ⟨rfl, rfl⟩)
      filter_upwards [x.p_on, y.p_on] with i p q
      exact ⟨Ob.plusMul_on .., Ob.plusMul_nat_on p q ⟨rfl, rfl⟩⟩
    rw [graphRight u.on]
    exact (map d (u.graph.mulRight z)).congr
      (u.host.mono fun _ p => (graphRight p _).symm)

theorem left (u : x.Arr y f f') (z : L.TLink) :
    (z * x).Arr (z * y) (fun i => (z.src i).id * f i) (z.tgt.id * f') :=
  both (comp (comp (TLink.Arr.swap y z) (right u z)) (TLink.Arr.swap z x))
    (u.host.mono fun _ p => viaSwap ⟨rfl, rfl⟩ p) (viaSwap ⟨rfl, rfl⟩ u.on)

theorem mul (u : x.Arr y f f') (v : x'.Arr y' g g') :
    (x * x').Arr (y * y') (f*g) (f'*g') :=
  both (comp (left v y) (right u x'))
    ((u.host.and v.host).mono fun _ p => viaComp p.1 p.2) (viaComp u.on v.on)

theorem leftB (v : a.Arr b g g') (x : L.TLink) :
    (x.mulRight a).Arr (x.mulRight b)
      (fun i => (x.src i).id * g i) (x.tgt.id * g') := by
  refine TLink.Arr.square ((BLink.Arr.id x.num).mul v) ?_
    (Arr.On.mul ⟨rfl, rfl⟩ v.on) (vertical x.q_on v.on)
  filter_upwards [v.host, x.p_on] with i on p
  exact ⟨Arr.On.mul ⟨rfl, rfl⟩ on, vertical p on⟩

theorem mulR (u : x.Arr y f f') (v : a.Arr b g g') :
    (x.mulRight a).Arr (y.mulRight b) (f*g) (f'*g') :=
  both (comp (leftB v y) (rightB u a))
    ((u.host.and v.host).mono fun _ p => viaComp p.1 p.2) (viaComp u.on v.on)

theorem mulL (v : a.Arr b g g') (u : x.Arr y f f') :
    (x.mulLeft a).Arr (y.mulLeft b) (g*f) (g'*f') :=
  both (comp (comp (TLink.Arr.swapRight y b) (mulR u v)) (TLink.Arr.swapLeft a x))
    ((v.host.and u.host).mono fun _ p => viaSwap p.1 p.2) (viaSwap v.on u.on)

theorem laws [L.BundleLaws] : L.ArrowLaws where
  total x y := total x y
  map := map
  comap := comap
  plus := plus
  comp := comp
  mul := mul
  mul_left := mulL
  mul_right := mulR
  incl {x F G} h := by
    refine TLink.Arr.square h.lift.incl ?_ (Ob.incl_on ..)
      (x.q_on.incl_subMap (by rw [Arr.map_comap]; exact inf_le_right))
    filter_upwards [x.p_on] with i p
    exact ⟨(Ob.incl_on ..), p.incl_subMap (by rw [Arr.map_comap]; exact inf_le_right)⟩
  proj {x F G} h := by
    refine TLink.Arr.square (BLink.Arr.id x.num) ?_ (Ob.proj_on ..)
      (Arr.comp_id h.quot.q_on.src).symm
    filter_upwards [h.quot.p_on] with i p
    exact ⟨(Ob.proj_on ..), (Arr.comp_id p.src).symm⟩
end

theorem arrowTheory : ArrowTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  exact laws
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra.ArrowProofs
end
end

-- Cat.Structural.Shear.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr
open Ob
variable {C : Sheet} {X Y : C.Ob} {f : C.Arr}

def shear (f : C.Arr) : C.Arr :=
  (f.src.fst f.tgt).pair (f.copair f.tgt.id)

@[simp] theorem src_shear (f : C.Arr) : f.shear.src = (Sheet.HasPlus.plus f.src f.tgt) := rfl

@[simp] theorem tgt_shear (f : C.Arr) : f.shear.tgt = (Sheet.HasPlus.plus f.src f.tgt) := rfl

theorem On.shear (hf : (Sheet.Arr.On f X Y)) :
    (Sheet.Arr.On f.shear ((Sheet.HasPlus.plus X Y)) ((Sheet.HasPlus.plus X Y))) := by exact on_iff.mpr ⟨Eq.trans (src_shear f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (on_iff.mp hf).right)), Eq.trans (tgt_shear f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus X x) (on_iff.mp hf).right))⟩

theorem shear_zip (f : C.Arr) (x y : C.El) :
    f.shear (f.src.zip f.tgt x y) = f.src.zip f.tgt x (f x + y) := by
  unfold shear
  rw [Arr.pair_apply (by rfl)]
  simp [zip] <;> rfl

theorem On.shear_zip (hf : (Sheet.Arr.On f X Y)) (x y : C.El) :
    f.shear (X.zip Y x y) = X.zip Y x (f x + y) := by
  rw [← hf.src, ← hf.tgt, Arr.shear_zip]

theorem shear_neg (f : C.Arr) :
    (Sheet.Arr.comp f.shear ((-f).shear)) = ((Sheet.HasPlus.plus f.src f.tgt)).id := by
  have h : (Sheet.Arr.On (-f) f.src f.tgt) := by exact on_iff.mpr ⟨Eq.refl (-f).src, Eq.refl (-f).tgt⟩
  refine Arr.ext_zip (by exact on_iff.mpr ⟨Eq.trans (src_comp (shear f) (shear (-f))) (Eq.trans (src_shear (-f)) (Eq.trans (congrArg (fun x => HasPlus.plus x (-f).tgt) (src_neg f)) (congrArg (fun x => HasPlus.plus f.src x) (tgt_neg f)))), Eq.trans (Eq.trans (tgt_comp (shear f) (shear (-f))) (tgt_shear f)) (Eq.symm (tgt_id (HasPlus.plus f.src f.tgt)))⟩) ⟨rfl,rfl⟩ fun x _ y _ => ?_
  rw [comp_apply, h.shear_zip, shear_zip, neg_apply, add_neg_cancel_left, id_zipP]

theorem neg_shear (f : C.Arr) :
    (Sheet.Arr.comp ((-f).shear) f.shear) = ((Sheet.HasPlus.plus f.src f.tgt)).id := by
  have h : (Sheet.Arr.On (-f) f.src f.tgt) := by exact on_iff.mpr ⟨Eq.refl (-f).src, Eq.refl (-f).tgt⟩
  refine Arr.ext_zip (by exact on_iff.mpr ⟨Eq.trans (src_comp (shear (-f)) (shear f)) (src_shear f), Eq.trans (Eq.trans (tgt_comp (shear (-f)) (shear f)) (Eq.trans (tgt_shear (-f)) (Eq.trans (congrArg (fun x => HasPlus.plus x (-f).tgt) (src_neg f)) (congrArg (fun x => HasPlus.plus f.src x) (tgt_neg f))))) (Eq.symm (tgt_id (HasPlus.plus f.src f.tgt)))⟩) ⟨rfl,rfl⟩ fun x _ y _ => ?_
  rw [comp_apply, shear_zip, h.shear_zip, neg_apply, neg_add_cancel_left, id_zipP]

@[simp] theorem iso_shear (f : C.Arr) : f.shear.Iso :=
  ⟨mono_of_left_inv f.neg_shear, epi_of_right_inv f.shear_neg⟩

@[simp] theorem inv_shear (f : C.Arr) : f.shear.inv = (-f).shear :=
  f.iso_shear.inv_eq_of_right rfl f.shear_neg

theorem On.shear_inl (hf : (Sheet.Arr.On f X Y)) :
    (Sheet.Arr.comp f.shear (X.inl Y)) = X.id.pair f := by
  obtain ⟨rfl,rfl⟩ := hf
  (focus (rewrite [Arr.shear, pair_comp, fst_inl, copair_inl]; rotate_left; exact Eq.refl f.src; exact src_id f.tgt; exact Eq.trans (src_fstP f.src f.tgt) (Eq.symm (Eq.trans (src_copairP f f.tgt.id) (congrArg (fun x => HasPlus.plus f.src x) (src_id f.tgt)))); try with_reducible rfl))

theorem On.map_shear (hf : (Sheet.Arr.On f X Y)) :
    f.shear.map (X.box Y X.full ⊥) = f.graph := by
  rw [← im_inl, ← im_comp, hf.shear_inl, graph, hf.src]

theorem shear_square {g a b : C.Arr}
    (ha : (Sheet.Arr.On a f.src g.src)) (hb : (Sheet.Arr.On b f.tgt g.tgt))
    (e : (Sheet.Arr.comp b f) = (Sheet.Arr.comp g a)) :
    (Sheet.Arr.comp (((Sheet.HasPlus.plus a b))) f.shear) = (Sheet.Arr.comp g.shear (((Sheet.HasPlus.plus a b)))) := by
  refine Arr.ext_zip (X := f.src) (Y := f.tgt) (Z := (Sheet.HasPlus.plus g.src g.tgt))
    (by exact on_iff.mpr ⟨Eq.trans (src_comp (HasPlus.plus a b) (shear f)) (src_shear f), Eq.trans (tgt_comp (HasPlus.plus a b) (shear f)) (Eq.trans (tgt_plusP a b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.tgt) (on_iff.mp ha).right) (congrArg (fun x => HasPlus.plus g.src x) (on_iff.mp hb).right)))⟩) (by exact on_iff.mpr ⟨Eq.trans (src_comp (shear g) (HasPlus.plus a b)) (Eq.trans (src_plusP a b) (Eq.trans (congrArg (fun x => HasPlus.plus x b.src) (on_iff.mp ha).left) (congrArg (fun x => HasPlus.plus f.src x) (on_iff.mp hb).left))), Eq.trans (tgt_comp (shear g) (HasPlus.plus a b)) (tgt_shear g)⟩) fun x _ y _ => ?_
  rw [comp_apply, shear_zip, ha.plus_zip hb, map_add, comp_apply, ha.plus_zip hb,
    shear_zip, ← comp_apply, e, comp_apply]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr
end
end
end

-- Cat.Tensor.Extra.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
variable {C : Sheet} [C.Tensor]

def Invertible (X : C.Ob) : Prop :=
  ∃ Y : C.Ob, ∃ f : C.Arr, ((Sheet.Arr.On f (X*Y) 1)) ∧ f.Iso

def cross [C.Rectangle] (X Y : C.Ob) (U V : C.Cut) : C.Cut :=
  U * Y.full ⊔ X.full * V
variable [C.Tag]

inductive Colors : C.Ob → Set ℝ → Prop
  | tag {s : Set ℝ} (X : C.Ob) {r : ℝ} : r ∈ s → Colors (X.tag r) s
  | one (s) : Colors 1 s
  | of_zero (h : (0 : C.Ob).Central) (s) : Colors 0 s
  | mul {X Y s} : Colors X s → Colors Y s → Colors (X*Y) s

@[simp] theorem colors_one (s : Set ℝ) : Colors (1 : C.Ob) s := .one s

@[simp] theorem colors_zero [C.Ab] [C.StrictZero] (s : Set ℝ) : Colors (0 : C.Ob) s :=
  .of_zero central_zero s

@[simp] theorem colors_tag (X : C.Ob) (r : ℝ) : (X.tag r).Colors {r} :=
  .tag _ (Set.mem_singleton _)
variable {X Y : C.Ob} {s t : Set ℝ}

theorem Colors.mono (p : X.Colors s) (h : s ⊆ t) : X.Colors t := by
  induction p with
  | tag X hr => exact .tag _ (h hr)
  | one => exact .one _
  | of_zero e => exact .of_zero e _
  | mul _ _ ihx ihy => exact .mul (ihx h) (ihy h)

theorem Colors.mul_union (p : X.Colors s) (q : Y.Colors t) :
    (X*Y).Colors (s ∪ t) :=
  .mul (p.mono Set.subset_union_left) (q.mono Set.subset_union_right)

theorem Colors.apart_tag (p : X.Colors s) (Y : C.Ob) {r : ℝ} (hr : r ∉ s) :
    X.Apart (Y.tag r) := by
  induction p with
  | tag X hr' => exact tag_apart X Y fun h => hr (h ▸ hr')
  | one => exact one_apart _
  | of_zero e => exact e _
  | mul _ _ ihx ihy => exact (ihx hr).mul_left (ihy hr)

theorem Colors.apart (p : X.Colors s) (q : Y.Colors t) (h : Disjoint s t) :
    X.Apart Y := by
  induction q with
  | tag Y hr => exact p.apart_tag Y (fun hr' => Set.disjoint_left.mp h hr' hr)
  | one => exact apart_one _
  | of_zero e => exact (e X).symm
  | mul _ _ ihx ihy => exact (ihx h).mul_right (ihy h)

theorem Colors.central (p : X.Colors ∅) : X.Central := by
  generalize hs : (∅ : Set ℝ) = s at p
  induction p with
  | tag X hr => rw [←hs] at hr; cases hr
  | one => exact central_one
  | of_zero e => exact e
  | mul _ _ ihx ihy => exact (ihx hs).mul (ihy hs)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end
end

-- Cat.Tensor.Cross.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Arr.Epi
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Ob Arr Cut
variable {C : Sheet} [C.Tensor] [C.Rectangle]
  {X Y : C.Ob} {U V U' V' : C.Cut} {f g : C.Arr}
namespace Ob

theorem cross_le_full (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V ≤ (X*Y).full :=
  sup_le (mul_le_full hu le_rfl) (mul_le_full le_rfl hv)

theorem cross_mono (X Y : C.Ob) (hu : U ≤ U') (hv : V ≤ V') :
    X.cross Y U V ≤ X.cross Y U' V' :=
  sup_le_sup (mul_le_mul_left hu _) (mul_le_mul_right hv _)

@[simp] theorem cross_bot_left (X Y : C.Ob) (V : C.Cut) :
    X.cross Y ⊥ V = X.full * V := by simp [cross]

@[simp] theorem cross_bot_right (X Y : C.Ob) (U : C.Cut) :
    X.cross Y U ⊥ = U * Y.full := by simp [cross]

theorem cross_full_left (X : C.Ob) (hv : V ≤ Y.full) :
    X.cross Y X.full V = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_left (mul_le_mul_right hv _)]

theorem cross_full_right (hu : U ≤ X.full) (Y : C.Ob) :
    X.cross Y U Y.full = (X*Y).full := by
  rw [cross, full_mul, sup_of_le_right (mul_le_mul_left hu _)]

theorem cross_unit_left (Y : C.Ob) (V : C.Cut) :
    (1 : C.Ob).cross Y ⊥ V = V := by rw [cross_bot_left, full_one, one_mul]

theorem cross_unit_right (X : C.Ob) (U : C.Cut) :
    X.cross 1 U ⊥ = U := by rw [cross_bot_right, full_one, mul_one]

theorem cross_assoc (X Y Z : C.Ob) (U V W : C.Cut) :
    (X*Y).cross Z (X.cross Y U V) W =
      X.cross (Y*Z) U (Y.cross Z V W) := by
  simp only [cross,full_mul,sup_mul_cut,mul_sup_cut,sup_assoc,mul_assoc]

theorem cross_sup_sup (X Y : C.Ob) (U U' V V' : C.Cut) :
    X.cross Y (U ⊔ U') (V ⊔ V') =
      X.cross Y U V ⊔ X.cross Y U' V' := by
  simp only [cross,sup_mul_cut,mul_sup_cut]
  exact sup_sup_sup_comm ..

theorem cross_sup_left (X Y : C.Ob) (U U' V : C.Cut) :
    X.cross Y (U ⊔ U') V = X.cross Y U V ⊔ X.cross Y U' V := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_sup_right (X Y : C.Ob) (U V V' : C.Cut) :
    X.cross Y U (V ⊔ V') = X.cross Y U V ⊔ X.cross Y U V' := by
  rw [← cross_sup_sup, sup_idem]

theorem cross_finset_sup_sup {ι : Type*}
    (X Y : C.Ob) (s : Finset ι) (U V : ι → C.Cut) :
    X.cross Y (s.sup U) (s.sup V) =
      s.sup (fun i => X.cross Y (U i) (V i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => simp only [Finset.sup_insert, cross_sup_sup, ih]

theorem mul_le_cross (X : C.Ob) (U : C.Cut) (hv : V ≤ Y.full) :
    U*V ≤ X.cross Y U V :=
  (mul_le_mul_right hv _).trans le_sup_left

theorem map_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).map (X.cross Y U V) = Y.cross X V U := by
  rw [cross, map_sup, map_swap_mul hu le_rfl, map_swap_mul le_rfl hv, sup_comm, cross]

theorem comap_swap_cross (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    (X.swap Y).comap (Y.cross X V U) = X.cross Y U V := by
  rw [comap_swap, map_swap_cross hv hu]

theorem Apart.cross_comm (p : X.Apart Y) (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y U V = Y.cross X V U := by
  rw [← map_swap_cross hu hv, p.swap, map_id, inf_of_le_left (cross_le_full hu hv)]
end Ob
namespace Arr

theorem map_mul_cross (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.map U * g.im ⊔ f.im * g.map V := by
  rw [cross, map_sup, map_mul_cut hu le_rfl, map_mul_cut le_rfl hv,
      map_full rfl, map_full rfl]

theorem map_mul_cross_le (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) ≤
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [map_mul_cross hu hv]
  exact sup_le_sup (mul_le_mul_right (by exact im_le_full g) _) (mul_le_mul_left (by exact im_le_full f) _)

theorem Epi.map_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      f.tgt.cross g.tgt (f.map U) (g.map V) := by
  rw [Arr.map_mul_cross hu hv, ef.im, eg.im]
  rfl

theorem cross_le_comap_mul (f g : C.Arr) (U V : C.Cut) :
    f.src.cross g.src (f.comap U) (g.comap V) ≤
      (f*g).comap (f.tgt.cross g.tgt U V) := by
  (focus (rewrite [← map_le_iff_le_comap]; rotate_left; exact le_trans (cross_le_full (comap_le_full f U) (comap_le_full g V)) (Eq.mpr (congrArg (fun x => (f.src * g.src).full ≤ x.full) (src_mul f g)) (le_refl (f.src * g.src).full)); try with_reducible rfl))
  refine (map_mul_cross_le (by exact comap_le_full f U) (by exact comap_le_full g V)).trans ?_
  rw [Arr.map_comap,Arr.map_comap]
  exact cross_mono _ _ inf_le_right inf_le_right

theorem cross_le_ker_mul (f g : C.Arr) :
    f.src.cross g.src f.ker g.ker ≤ (f*g).ker :=
  sup_le (ker_mul_le ..) (mul_ker_le ..)
namespace Epi
variable [C.Reg] [C.RightExact]

theorem ker_mul (ef : f.Epi) (eg : g.Epi) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  (focus (rewrite [mul_eq_comp', ker_comp, eg.ker_id_mul,
       ef.comap_mul_id_mul, comap_full rfl]; rotate_left; exact le_refl f.tgt.full; exact ker_le_full g; exact Eq.trans (Eq.trans (tgt_mul f g.src.id) (congrArg (fun x => f.tgt * x) (tgt_id g.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id g) (congrArg (fun x => x * g.src) (src_id f.tgt)))); try with_reducible rfl))
  rfl

theorem comap_mul_cross (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) =
      f.src.cross g.src (f.comap U) (g.comap V) := by
  have h := ef.map_mul_cross eg (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  rw [← h, comap_map_of_le _ (by exact le_trans (cross_le_full (comap_le_full f U) (comap_le_full g V)) (Eq.mpr (congrArg (fun x => (f.src * g.src).full ≤ x.full) (src_mul f g)) (le_refl (f.src * g.src).full)))]
  rw [ef.ker_mul eg]
  exact cross_mono _ _ (ker_le_comap ..) (ker_le_comap ..)

theorem comap_mul_id_cross (ef : f.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) =
      f.src.cross Y (f.comap U) V := by
  have h := ef.comap_mul_cross Y.epi_id hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hv] at h

theorem comap_id_mul_cross (eg : g.Epi)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) =
      X.cross g.src U (g.comap V) := by
  have h := X.epi_id.comap_mul_cross eg hu hv
  rwa [src_id,tgt_id,comap_id,inf_of_le_left hu] at h
end Epi

theorem Epi.comap_mul_mul (ef : f.Epi) (eg : g.Epi)
    (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (U*V) =
      (f*g).ker ⊔ f.comap U * g.comap V := by
  have h := map_mul_cut (f.comap_le_full U) (g.comap_le_full V)
  rw [ef.map_comap hu, eg.map_comap hv] at h
  (focus (rewrite [← h, comap_map, inf_of_le_left]; rotate_left; exact Eq.mpr (congrArg (fun x => f.comap U * g.comap V ≤ x.full) (src_mul f g)) (mul_le_full (comap_le_full f U) (comap_le_full g V)); try with_reducible rfl))

theorem ker_mul [C.Reg] [C.Biexact] (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  obtain ⟨p,i,m,e,h,rfl⟩ := f.exists_epi_mono_fact
  obtain ⟨q,j,n,d,k,rfl⟩ := g.exists_epi_mono_fact
  (focus (rewrite [comp_mul_comp, (h.mul k).ker_comp, h.ker_comp, k.ker_comp,
       src_comp, src_comp, e.ker_mul d]; rotate_left; exact n; exact m; exact Eq.trans (Eq.trans (tgt_mul p q) (Eq.trans (congrArg (fun x => x * q.tgt) m) (congrArg (fun x => i.src * x) n))) (Eq.symm (src_mul i j)); exact m; exact n; try with_reducible rfl))
section
variable [C.Reg] [C.RightExact]

theorem Epi.comap_id_mul_cyl (e : g.Epi) (hu : U ≤ X.full) :
    (X.id * g).comap (U * g.tgt.full) =
      X.cross g.src U g.ker := by
  rw [← cross_bot_right, e.comap_id_mul_cross hu bot_le, comap_bot]

theorem Epi.comap_mul_id_cyl (e : f.Epi) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.full * V) =
      f.src.cross Y f.ker V := by
  rw [← cross_bot_left, e.comap_mul_id_cross bot_le hv, comap_bot]

theorem comap_mul_id_cross_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ f.tgt.full) :
    (f * g.src.id).comap (f.tgt.cross g.src U g.ker) =
      f.src.cross g.src (f.comap U) g.ker := by
  (focus (rewrite [← eg.comap_id_mul_cyl, ← comap_comp, ← cylinder_comm,
       comap_comp, h.comap_mul_id, eg.comap_id_mul_cyl]; rotate_left; exact comap_le_full f U; exact hu; exact Eq.trans (Eq.trans (tgt_mul f.src.id g) (congrArg (fun x => x * g.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f g.tgt.id) (congrArg (fun x => f.src * x) (src_id g.tgt)))); exact Eq.trans (Eq.trans (tgt_mul f g.src.id) (congrArg (fun x => f.tgt * x) (tgt_id g.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id g) (congrArg (fun x => x * g.src) (src_id f.tgt)))); exact hu; try with_reducible rfl))

theorem comap_id_mul_cross_ker (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ g.tgt.full) :
    (f.src.id * g).comap (f.src.cross g.tgt f.ker V) =
      f.src.cross g.src f.ker (g.comap V) := by
  (focus (rewrite [← ef.comap_mul_id_cyl, ← comap_comp, cylinder_comm,
       comap_comp, h.comap_id_mul, ef.comap_mul_id_cyl]; rotate_left; exact comap_le_full g V; exact hv; exact Eq.trans (Eq.trans (tgt_mul f g.src.id) (congrArg (fun x => f.tgt * x) (tgt_id g.src))) (Eq.symm (Eq.trans (src_mul f.tgt.id g) (congrArg (fun x => x * g.src) (src_id f.tgt)))); exact Eq.trans (Eq.trans (tgt_mul f.src.id g) (congrArg (fun x => x * g.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f g.tgt.id) (congrArg (fun x => f.src * x) (src_id g.tgt)))); exact hv; try with_reducible rfl))

theorem cross_inf_ker (eg : g.Epi) (h : g.tgt.Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) :
    X.cross g.src (U ⊓ U') g.ker =
      X.cross g.src U g.ker ⊓ X.cross g.src U' g.ker := by
  (focus (rewrite [← eg.comap_id_mul_cyl, h.inf_mul_full hu hu', comap_inf,
       eg.comap_id_mul_cyl, eg.comap_id_mul_cyl]; rotate_left; exact hu'; exact hu; exact le_trans inf_le_left hu; try with_reducible rfl))

theorem cross_ker_inf (ef : f.Epi) (h : f.tgt.Flat)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    f.src.cross Y f.ker (V ⊓ V') =
      f.src.cross Y f.ker V ⊓ f.src.cross Y f.ker V' := by
  (focus (rewrite [← ef.comap_mul_id_cyl, h.full_mul_inf hv hv', comap_inf,
       ef.comap_mul_id_cyl, ef.comap_mul_id_cyl]; rotate_left; exact hv'; exact hv; exact le_trans inf_le_left hv; try with_reducible rfl))
end
end Arr
section
variable [C.Ab] [C.RightExact]

theorem Ob.Flat.cross_inf_left (h : (Y.quot V).Flat)
    (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  simpa only [src_proj, ker_proj hv] using cross_inf_ker (epi_proj Y V) h hu hu'

theorem Ob.Flat.cross_inf_right (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  simpa only [src_proj, ker_proj hu] using cross_ker_inf (epi_proj X U) h hv hv'

theorem Ob.Flat.comap_mul_id_cross (h : (Y.quot V).Flat)
    (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  simpa only [src_proj, ker_proj hv] using comap_mul_id_cross_ker (epi_proj Y V) h hu

theorem Ob.Flat.comap_id_mul_cross (h : (X.quot U).Flat)
    (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  simpa only [src_proj, ker_proj hu] using comap_id_mul_cross_ker (epi_proj X U) h hv

theorem Ob.Flat.cross_finset_inf'_left (h : (Y.quot V).Flat)
    {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => h.cross_inf_left a b hv) hs hu

theorem Ob.Flat.cross_finset_inf'_right (h : (X.quot U).Flat)
    {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => h.cross_inf_right hu) hs hv
end
section

private theorem modularRect {L : Type*} [Lattice L] [IsModularLattice L]
    {a b c d e : L} (he : e ≤ a) (hd : d ≤ b)
    (h : (a ⊔ b) ⊓ c = e ⊔ d) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ e := by
  have h' : (b ⊔ c) ⊓ (a ⊔ b) = b ⊔ e := by
    rw [sup_inf_assoc_of_le _ le_sup_right, inf_comm, h,
        sup_comm e, ← sup_assoc, sup_of_le_left hd]
  rw [inf_sup_assoc_of_le _ he, ← h', inf_comm _ (a ⊔ b),
      ← inf_assoc, inf_of_le_left (show a ≤ a ⊔ b from le_sup_left)]
variable [C.PureRects]
namespace Cut
variable {P Q : C.Cut}

theorem inf_sup_rect_left
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*Q ⊓ (U'*Q ⊔ P*V) = (U ⊓ U') * Q ⊔ U*V := by
  rw [inf_mul_cut (hu.trans hp) (hu'.trans hp) hq]
  apply modularRect (mul_le_mul_right hv _) (mul_le_mul_right hv _)
  rw [← sup_mul_cut, mul_inf_mul_cut ((sup_le hu hu').trans hp) hp hq (hv.trans hq),
      inf_of_le_left (sup_le hu hu'), inf_of_le_right hv, sup_mul_cut]

theorem inf_sup_rect_right
    (hu : U ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    P*V ⊓ (P*V' ⊔ U*Q) = P * (V ⊓ V') ⊔ U*V := by
  rw [mul_inf_cut hp (hv.trans hq) (hv'.trans hq)]
  apply modularRect (mul_le_mul_left hu _) (mul_le_mul_left hu _)
  rw [← mul_sup_cut, mul_inf_mul_cut hp (hu.trans hp) ((sup_le hv hv').trans hq) hq,
      inf_of_le_right hu, inf_of_le_left (sup_le hv hv'), mul_sup_cut]

theorem inf_sup_rect
    (hu : U ≤ P) (hu' : U' ≤ P) (hv : V ≤ Q) (hv' : V' ≤ Q)
    (hp : P ≤ X.full) (hq : Q ≤ Y.full) :
    U*V ⊓ (U'*Q ⊔ P*V') = (U ⊓ U')*V ⊔ U*(V ⊓ V') := by
  conv => lhs; lhs; rw [← inf_of_le_left (mul_le_mul_right hv U)]
  rw [inf_assoc, inf_sup_rect_left hu hu' hv' hp hq,
      sup_comm _ (U*V'), inf_sup_rect_right inf_le_left hv hv' (hu.trans hp) hq, sup_comm]

theorem mul_inf_cross (hu : U ≤ X.full) (hu' : U' ≤ X.full)
    (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    U*V ⊓ X.cross Y U' V' = (U ⊓ U')*V ⊔ U*(V ⊓ V') :=
  inf_sup_rect hu hu' hv hv' le_rfl le_rfl
end Cut
namespace Ob

theorem cross_inf_left (hu : U ≤ X.full) (hu' : U' ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (U ⊓ U') V = X.cross Y U V ⊓ X.cross Y U' V := by
  symm
  unfold cross
  rw [sup_comm (U * Y.full), sup_inf_assoc_of_le _ le_sup_right,
      inf_sup_rect_left hu hu' hv le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc,
      sup_of_le_left (mul_le_mul_left hu V), sup_comm]

theorem cross_inf_right (hu : U ≤ X.full) (hv : V ≤ Y.full) (hv' : V' ≤ Y.full) :
    X.cross Y U (V ⊓ V') = X.cross Y U V ⊓ X.cross Y U V' := by
  symm
  unfold cross
  rw [sup_inf_assoc_of_le _ le_sup_left, sup_comm _ (X.full * V'),
      inf_sup_rect_right hu hv hv' le_rfl le_rfl,
      sup_comm _ (U*V), ← sup_assoc, sup_of_le_left (mul_le_mul_right hv U)]

theorem cross_finset_inf'_left {ι : Type*} {s : Finset ι} {U : ι → C.Cut} (hs : s.Nonempty)
    (hu : ∀ i ∈ s, U i ≤ X.full) (hv : V ≤ Y.full) :
    X.cross Y (s.inf' hs U) V = s.inf' hs (fun i => X.cross Y (U i) V) :=
  inf'_of_local_inf (fun P => X.cross Y P V) (fun _ _ a b => cross_inf_left a b hv) hs hu

theorem cross_finset_inf'_right {ι : Type*} {s : Finset ι} {V : ι → C.Cut} (hs : s.Nonempty)
    (hu : U ≤ X.full) (hv : ∀ i ∈ s, V i ≤ Y.full) :
    X.cross Y U (s.inf' hs V) = s.inf' hs (fun i => X.cross Y U (V i)) :=
  inf'_of_local_inf (X.cross Y U) (fun _ _ => cross_inf_right hu) hs hv
end Ob
namespace Arr

theorem comap_mul_id_cross (hu : U ≤ f.tgt.full) (hv : V ≤ Y.full) :
    (f * Y.id).comap (f.tgt.cross Y U V) = f.src.cross Y (f.comap U) V := by
  have e : (f * Y.id).map ((f * Y.id).comap (f.tgt.cross Y U V)) =
      (f * Y.id).map (f.src.cross Y (f.comap U) V) := by
    rw [Arr.map_comap, im_mul, im_id, mul_inf_cross (by exact im_le_full f) hu le_rfl hv]
    have h := map_mul_cross (comap_le_full f U) (g := Y.id) hv
    rw [src_id, map_id, im_id, Arr.map_comap, inf_of_le_left hv] at h
    rw [h, inf_of_le_right hv]
  have e := congrArg (f * Y.id).comap e
  rw [comap_map_of_le (ker_le_comap ..) (by exact comap_le_full (f * Y.id) (cross f.tgt Y U V)), comap_map_of_le _ (by exact le_trans (cross_le_full (comap_le_full f U) hv) (Eq.mpr (congrArg (fun x => (f.src * Y).full ≤ x.full) (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y)))) (le_refl (f.src * Y).full)))] at e
  · exact e
  rw [ker_mul_id]
  exact (mul_le_mul_left (ker_le_comap ..) _).trans le_sup_left

theorem comap_id_mul_cross (hu : U ≤ X.full) (hv : V ≤ g.tgt.full) :
    (X.id * g).comap (X.cross g.tgt U V) = X.cross g.src U (g.comap V) := by
  have h := swap_map_comap_mul g X.id (g.tgt.cross X V U)
  rw [src_id, tgt_id, map_swap_cross hv hu, comap_mul_id_cross hv hu,
      map_swap_cross (by exact comap_le_full g V) hu] at h
  exact h.symm

theorem comap_mul_cross (hu : U ≤ f.tgt.full) (hv : V ≤ g.tgt.full) :
    (f*g).comap (f.tgt.cross g.tgt U V) = f.src.cross g.src (f.comap U) (g.comap V) := by
  (focus (rewrite [mul_eq_comp, comap_comp, comap_mul_id_cross, comap_id_mul_cross]; rotate_left; exact comap_le_full f U; exact hv; exact hu; exact hv; exact Eq.trans (Eq.trans (tgt_mul f.src.id g) (congrArg (fun x => x * g.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f g.tgt.id) (congrArg (fun x => f.src * x) (src_id g.tgt)))); try with_reducible rfl))

theorem ker_mul_pure (f g : C.Arr) :
    (f*g).ker = f.src.cross g.src f.ker g.ker := by
  rw [ker, ker, ker, ← comap_mul_cross bot_le bot_le, cross_bot_left, mul_bot_cut]

theorem map_mul_cross_eq (hu : U ≤ f.src.full) (hv : V ≤ g.src.full) :
    (f*g).map (f.src.cross g.src U V) =
      (f*g).im ⊓ f.tgt.cross g.tgt (f.map U) (g.map V) := by
  (focus (rewrite [map_mul_cross, im_mul, mul_inf_cross,
       inf_of_le_right (map_le_im ..), inf_of_le_right (map_le_im ..)]; rotate_left; exact im_le_full f; exact map_le_full f U; exact im_le_full g; exact map_le_full g V; exact hu; exact hv; try with_reducible rfl))
end Arr
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Limit.CutProof.lean
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Filter Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
open Sheet Filter Topology
open BLink.FullCut
section
variable {ι : Type*} [Small.{1} ι] [UPTheory]
variable {U : Ultrafilter ι} {W : ι → Coh} {V : Coh} {L : Ultra U W V}
variable {x y : L.TLink} {F H : ∀ i, (W i).C.Cut} {G K : V.C.Cut}

private theorem bound (h : x.Cut F G) :
    ∀ᶠ i in U, F i ≤ (x.p i).tgt.full := by
  filter_upwards [h.host, x.frac.host] with i l e; rwa [e.2.1.tgt]

private theorem le_q (h : x.Cut F G) : G ≤ x.q.tgt.full := x.frac.on.tgt.symm ▸ h.le

private theorem ker_le (x : L.TLink) (F : ∀ i, (W i).C.Cut) :
    ∀ᶠ i in U, (x.p i).ker ≤ (x.p i).comap (F i) :=
  .of_forall fun _ => Arr.ker_le_comap ..
variable [L.BundleLaws]

private theorem cutCharge (h : x.Cut F G) :
    Tendsto (fun i => (W i).charge (F i)) U (𝓝 (V.charge G)) := by
  have aux {S : Coh} {p : S.C.Arr} {X} (e : p.Epi) (l : X ≤ p.tgt.full) :
      S.charge (p.comap X) - S.charge p.ker = S.charge X := by
    rw [Charge.comap, e.im, inf_eq_right.mpr l, add_sub_cancel_right]
  rw [← aux x.frac.epi (le_q h)]
  exact (h.lift.charge.sub x.frac.ker.charge).congr'
    ((x.frac.host.and (bound h)).mono fun _ p => aux p.1.2.2 p.2)
variable [∀ i, (W i).Core] [V.Core]

private theorem cutTotal (x : L.TLink) (l : ∀ᶠ i in U, F i ≤ (x.src i).full) :
    ∃ G, x.Cut F G := by
  obtain ⟨K, k⟩ := x.frac.ker.total (ker_le x F) (by
    filter_upwards [x.frac.host] with i e
    rw [← e.2.1.src]
    exact Arr.comap_le_full ..)
  refine ⟨x.q.map K, l, x.frac.on.tgt ▸ x.q.map_le_full K, ?_⟩
  rw [Arr.comap_map, x.frac.on.src, inf_eq_left.mpr k.le,
    sup_eq_right.mpr (x.frac.ker.mono k (ker_le x F))]
  exact k

private theorem cutFull (x : L.TLink) :
    x.Cut (fun i => (x.src i).full) x.tgt.full where
  host := .of_forall fun _ => le_rfl
  le := le_rfl
  lift := by
    refine (full x.num).congr₂ ?_ ?_
    · filter_upwards [x.frac.host] with i e; rw [Arr.comap_full e.2.1.tgt, e.2.1.src]
    · rw [Arr.comap_full x.frac.on.tgt, x.frac.on.src]

private theorem transportFull {a b : L.BLink} {f g}
    (u : a.Arr b f g) (iso : ∀ᶠ i in U, (f i).Iso) (h : a.FullCut F G) :
    b.FullCut (fun i => (f i).map (F i)) (g.map G) := by
  refine (image (u.comp h.incl) ?_ ?_).congr₂ ?_ ?_
  · filter_upwards [u.host, iso] with i on e
    exact e.mono.comp (by exact Ob.mono_incl (a.src i) (F i)) (by exact Eq.trans (Ob.tgt_incl (a.src i) (F i)) (Eq.symm (Arr.on_iff.mp on).left))
  · filter_upwards [u.host, iso, h.full_src] with i on e z
    rw [Sheet.Map.arr_compT _ (by exact Eq.trans (Ob.tgt_incl (a.src i) (F i)) (Eq.symm (Arr.on_iff.mp on).left)), z.eta_incl, Arr.comp_id (by exact Eq.trans ((W i).η.src_arr (f i)) (congrArg (fun x => (W i).η.5 x) (Arr.on_iff.mp on).left))]
    exact Map.epi_arr (W i).η (Arr.Iso.epi e) (Map.dom_all (W i).η (f i).src) (Map.dom_all (W i).η (f i).tgt)
  · filter_upwards [h.host, u.host] with i hi f
    rw [Arr.im_comp, Ob.im_incl hi]
  · rw [Arr.im_comp, Ob.im_incl h.le]
variable [L.FractionLaws]

private theorem cutBox (h : x.Cut F G) (k : y.Cut H K) :
    (x.plus y).Cut
      (fun i => (x.src i).box (y.src i) (F i) (H i)) (x.tgt.box y.tgt G K) where
  host := .of_forall fun _ => Ob.box_le_full ..
  le := Ob.box_le_full ..
  lift := (h.lift.box k.lift).congr₂
    ((x.frac.host.and y.frac.host).mono fun _ p =>
      (p.1.2.1.comap_plus_boxP p.2.2.1 ..).symm)
    (x.frac.on.comap_plus_boxP y.frac.on ..).symm

private theorem cutMul (h : x.Cut F G) (k : y.Cut H K) :
    (x * y).Cut (F * H) (G * K) where
  host := (h.host.and k.host).mono fun _ p => Cut.mul_le_full p.1 p.2
  le := Cut.mul_le_full h.le k.le
  lift := by
    refine ((x*y).frac.ker.sup (h.lift.mul k.lift)
      (x.frac.ker.mul y.frac.ker) ?_ ?_).congr₂ ?_ ?_
    · exact .of_forall fun _ =>
        (mul_le_mul_right (Arr.ker_le_full _) _).trans (Arr.ker_mul_le ..)
    · exact .of_forall fun _ =>
        mul_le_mul' (Arr.ker_le_comap ..) (Arr.ker_le_comap ..)
    · filter_upwards [x.frac.host, y.frac.host, bound h, bound k] with i p q l m
      exact (p.2.2.comap_mul_mul q.2.2 l m).symm
    · exact (x.frac.epi.comap_mul_mul y.frac.epi (le_q h) (le_q k)).symm

omit [UPTheory] in
private theorem liftGraph {S : Sheet} {a b c d : S.Ob} {p q f g : S.Arr}
    (hp : (Sheet.Arr.On p a c)) (hq : (Sheet.Arr.On q b d))
    (hf : (Sheet.Arr.On f a b)) (hg : (Sheet.Arr.On g c d))
    (e : (Sheet.Arr.comp g p) = (Sheet.Arr.comp q f)) :
    f.shear.map (a.box b a.full q.ker) = ((Sheet.HasPlus.plus p q)).comap g.graph := by
  rw [← f.iso_shear.epi.map_comap (U := ((Sheet.HasPlus.plus p q)).comap g.graph) (by exact le_trans (Arr.comap_le_full (HasPlus.plus p q) g.graph) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (Arr.shear f).tgt.full) (Eq.trans (Arr.src_plusP p q) (Eq.trans (congrArg (fun x => HasPlus.plus x q.src) (Arr.on_iff.mp hp).left) (congrArg (fun x => HasPlus.plus a x) (Arr.on_iff.mp hq).left)))) (congrArg (fun x => (HasPlus.plus a b).full ≤ x.full) (Eq.trans (Arr.tgt_shear f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (Arr.on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus a x) (Arr.on_iff.mp hf).right))))) (le_refl (HasPlus.plus a b).full)))]
  congr 1
  (focus (rewrite [← Arr.comap_comp, Arr.shear_square _ _ e.symm, Arr.comap_comp,
      ← hg.map_shear, g.iso_shear.mono.comap_map, hp.comap_plus_boxP hq,
      Arr.comap_full, hp.src, Arr.comap_bot]; rotate_left; exact (Arr.on_iff.mp hp).right; exact le_trans (Ob.box_le_full c.full ⊥) (Eq.mpr (congrArg (fun x => (c.plus d).full ≤ x.full) (Eq.trans (Arr.src_shear g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (Arr.on_iff.mp hg).left) (congrArg (fun x => HasPlus.plus c x) (Arr.on_iff.mp hg).right)))) (le_refl (c.plus d).full)); exact Eq.trans (Eq.trans (Arr.tgt_plusP p q) (Eq.trans (congrArg (fun x => HasPlus.plus x q.tgt) (Arr.on_iff.mp hp).right) (congrArg (fun x => HasPlus.plus c x) (Arr.on_iff.mp hq).right))) (Eq.symm (Eq.trans (Arr.src_shear g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) (Arr.on_iff.mp hg).left) (congrArg (fun x => HasPlus.plus c x) (Arr.on_iff.mp hg).right)))); exact Arr.on_iff.mpr ⟨Eq.trans (Arr.on_iff.mp hp).left (Eq.symm (Arr.on_iff.mp hf).left), Eq.trans (Arr.on_iff.mp hp).right (Eq.symm (Arr.on_iff.mp hg).left)⟩; exact Arr.on_iff.mpr ⟨Eq.trans (Arr.on_iff.mp hq).left (Eq.symm (Arr.on_iff.mp hf).right), Eq.trans (Arr.on_iff.mp hq).right (Eq.symm (Arr.on_iff.mp hg).right)⟩; exact Eq.trans (Eq.trans (Arr.tgt_shear f) (Eq.trans (congrArg (fun x => HasPlus.plus x f.tgt) (Arr.on_iff.mp hf).left) (congrArg (fun x => HasPlus.plus a x) (Arr.on_iff.mp hf).right))) (Eq.symm (Eq.trans (Arr.src_plusP p q) (Eq.trans (congrArg (fun x => HasPlus.plus x q.src) (Arr.on_iff.mp hp).left) (congrArg (fun x => HasPlus.plus a x) (Arr.on_iff.mp hq).left)))); try with_reducible rfl))

private theorem cutSquare {f f' g g'}
    (u : x.num.Arr y.num f f')
    (s : ∀ᶠ i in U, ((Sheet.Arr.On (g i) (x.src i) (y.src i))) ∧ (Sheet.Arr.comp (g i) (x.p i)) = (Sheet.Arr.comp (y.p i) (f i)))
    (on : (Sheet.Arr.On g' x.tgt y.tgt)) (comm : (Sheet.Arr.comp g' x.q) = (Sheet.Arr.comp y.q f')) :
    x.Arr y g g' where
  host := s.mono fun _ p => p.1
  on := on
  graph := by
    have sh : (x.num.plus y.num).Arr (x.num.plus y.num)
        (fun i => (f i).shear) f'.shear := by
      rw [Arr.shear, u.src, u.tgt]
      refine ((BLink.Arr.fst x.num y.num).pair (u.copair (BLink.Arr.id y.num))).congr ?_
      filter_upwards [u.host] with i h
      rw [Arr.shear, h.src, h.tgt]
    refine ⟨?_, ?_, (transportFull sh (.of_forall fun _ => Arr.iso_shear _)
      ((full x.num).box y.frac.ker)).congr₂ ?_ ?_⟩
    · filter_upwards [s] with i h
      simp only [TLink.src_plusP, ← h.1.src, ← h.1.tgt]
      exact Arr.graph_le_full _
    · rw [TLink.tgt_plusP, ← on.src, ← on.tgt]
      exact Arr.graph_le_full _
    · filter_upwards [x.frac.host, y.frac.host, u.host, s] with i p q h t
      exact liftGraph p.2.1 q.2.1 h t.1 t.2
    · exact liftGraph x.frac.on y.frac.on u.on on comm

private theorem cuts : L.CutLaws where
  total x := cutTotal x
  mono {x _ _ _ _} h k e := by
    have m := h.lift.mono k.lift (e.mono fun _ p => Arr.comap_mono _ p)
    rw [← x.frac.epi.map_comap (le_q h), ← x.frac.epi.map_comap (le_q k)]
    exact Arr.map_mono _ m
  charge := cutCharge
  bot x := ⟨.of_forall fun _ => bot_le, bot_le, x.frac.ker⟩
  full := cutFull
  sup {x F H _ _} h k := {
    host := (h.host.and k.host).mono fun _ p => sup_le p.1 p.2
    le := sup_le h.le k.le
    lift := (h.lift.sup k.lift x.frac.ker (ker_le x F) (ker_le x H)).congr₂
      (x.frac.host.mono fun _ p => (p.2.2.comap_sup ..).symm) (x.frac.epi.comap_sup ..).symm
  }
  inf {x F H _ _} h k := {
    host := h.host.mono fun _ p => inf_le_left.trans p
    le := inf_le_left.trans h.le
    lift := (h.lift.inf k.lift x.frac.ker (ker_le x F) (ker_le x H)).congr₂
      (.of_forall fun _ => (Arr.comap_inf ..).symm) (Arr.comap_inf ..).symm
  }
  box := cutBox
  mul := cutMul
  mul_left a {x _ _} h := {
    host := h.host.mono fun _ p => Cut.mul_le_full le_rfl p
    le := Cut.mul_le_full le_rfl h.le
    lift := ((full a).mul h.lift).congr₂
      ((x.frac.host.and (bound h)).mono fun _ p => (p.1.2.2.comap_id_mul _ p.2).symm)
      (x.frac.epi.comap_id_mul _ (le_q h)).symm
  }
  mul_right a {x _ _} h := {
    host := h.host.mono fun _ p => Cut.mul_le_full p le_rfl
    le := Cut.mul_le_full h.le le_rfl
    lift := (h.lift.mul (full a)).congr₂
      ((x.frac.host.and (bound h)).mono fun _ p => (p.1.2.2.comap_mul_id p.2 _).symm)
      (x.frac.epi.comap_mul_id (le_q h) _).symm
  }
  square := cutSquare
end

theorem cutTheory : CutTheory := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact cuts
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Ultra
end
end

-- Cat.Maps.Ext.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} {F G : C.Map D}

theorem ext (dom : ∀ X, F.Dom X ↔ G.Dom X) (arr : ∀ f, F.arr f = G.arr f) : F = G := by
  have ed := funext fun X => propext (dom X)
  have eo : F.ob = G.ob := by
    funext X
    simpa only [src_arr, Ob.src_id] using congrArg Arr.src (arr X.id)
  have ea := funext arr
  cases F; cases G
  cases ed; cases eo; cases ea; rfl

theorem ext_total [F.Total] [G.Total] (arr : ∀ f, F.arr f = G.arr f) : F = G :=
  ext (fun X => iff_of_true (F.dom_all X) (G.dom_all X)) arr

theorem cut_eq_of_arr [C.Reg] [F.Total] [G.Total] [F.PP] [G.PP]
    (arr : ∀ f, F.arr f = G.arr f) (U : C.Cut) : F.cut U = G.cut U := by
  induction U using Cut.induction_sup with
  | single X U h =>
    rw [← Ob.im_incl h, F.cut_im (F.dom_all _) (F.dom_all _),
      G.cut_im (G.dom_all _) (G.dom_all _), arr]
  | sup _ _ ha hb =>
    rw [F.cut_sup, G.cut_sup, ha, hb]

theorem PP.ext {p q : F.PP} (cut : ∀ U, p.cut U = q.cut U) : p = q := by
  have e := funext cut
  cases p; cases q; cases e; rfl

theorem PP.unique [C.Reg] [F.Total] (p q : F.PP) : p = q :=
  PP.ext (@cut_eq_of_arr _ _ F F _ _ _ p q (fun _ => rfl))
variable [C.Tensor] [D.Tensor]

theorem Sym.ext {s t : F.Sym}
    (hu : s.unit = t.unit)
    (hm : ∀ X Y, s.split X Y = t.split X Y) :
    s = t := by
  have em := funext (fun X => funext (hm X))
  rcases s with ⟨⟨⟩,_⟩
  rcases t with ⟨⟨⟩,_⟩
  cases hu; cases em; rfl

theorem Sym.unique_strict [F.Total] (s t : F.Sym)
    (hs : @StrictMul _ _ _ _ F s) (ht : @StrictMul _ _ _ _ F t) : s = t :=
  Sym.ext (hs.unit_one.trans ht.unit_one.symm) fun X Y =>
    (hs.split_id X Y (F.dom_all _) (F.dom_all _)).trans
      (ht.split_id X Y (F.dom_all _) (F.dom_all _)).symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- C03.Coh.Comp.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Map
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
open Sheet
variable {U W V Z : Coh} [U.Strict] [W.Strict] [V.Strict] [Z.Strict]

theorem ext' {F G : W.Map V} (hc : F.c = G.c) (hg : F.g = G.g) : F = G := by
  rcases F with @⟨c, g, ct, cp, cs, cs', gt, gp, gs, gs', _⟩
  rcases G with @⟨d, h, dt, dp, ds, ds', ht, hp, hs, hs', _⟩
  cases hc; cases hg
  have ec := Sheet.Map.Sym.unique_strict cs ds cs'.toStrictMul ds'.toStrictMul
  have eg := Sheet.Map.Sym.unique_strict gs hs gs'.toStrictMul hs'.toStrictMul
  have pc := Sheet.Map.PP.unique cp dp
  have pg := Sheet.Map.PP.unique gp hp
  cases ec; cases eg; cases pc; cases pg
  rfl

theorem ext {F G : W.Map V}
    (hc : ∀ f, F.c.arr f = G.c.arr f)
    (hg : ∀ f, F.g.arr f = G.g.arr f) :
    F = G :=
  ext' (Sheet.Map.ext_total hc) (Sheet.Map.ext_total hg)

theorem Over.g_eq {F : W.Map V} {g : W.G.Map V.G}
    [g.Total] [g.PP] (h : F.Over g) : F.g = g :=
  Sheet.Map.ext_total h.arr

theorem over_of_eq {F : W.Map V} {g : W.G.Map V.G}
    [g.Total] [g.PP] (h : F.g = g) : F.Over g where
  ob x := congrArg (fun f => f.ob x) h
  arr x := congrArg (fun f => f.arr x) h
  cut := Sheet.Map.cut_eq_of_arr (fun x => congrArg (fun f => f.arr x) h)

def id (W : Coh) [W.Strict] : W.Map W where
  c := W.C.idMap
  g := W.G.idMap
  eta_ob _ := rfl
  eta_arr _ := rfl
  rk _ := rfl
  d _ := rfl
  bundle h := h
  roof _ := rfl

def comp (G : W.Map V) (F : U.Map W) : U.Map V where
  c := G.c.comp F.c
  g := G.g.comp F.g
  eta_ob _ := (G.eta_ob _).trans (congrArg G.g.ob (F.eta_ob _))
  eta_arr _ := (G.eta_arr _).trans (congrArg G.g.arr (F.eta_arr _))
  rk _ := (G.rk _).trans (F.rk _)
  d _ := (G.d _).trans (F.d _)
  bundle h := G.bundle (F.bundle h)
  roof _ := (congrArg G.c.arr (F.roof _)).trans (G.roof _)
variable (W)

@[simp] theorem id_c_ob (x) : (id W).c.ob x = x := rfl

@[simp] theorem id_c_arr (x) : (id W).c.arr x = x := rfl

@[simp] theorem id_c_cut (x) : (id W).c.cut x = x := rfl

@[simp] theorem id_g_ob (x) : (id W).g.ob x = x := rfl

@[simp] theorem id_g_arr (x) : (id W).g.arr x = x := rfl

@[simp] theorem id_g_cut (x) : (id W).g.cut x = x := rfl
variable {W} (H : V.Map Z) (G : W.Map V) (F : U.Map W)

@[simp] theorem comp_c_ob (x) : (G.comp F).c.ob x = G.c.ob (F.c.ob x) := rfl

@[simp] theorem comp_c_arr (x) : (G.comp F).c.arr x = G.c.arr (F.c.arr x) := rfl

@[simp] theorem comp_c_cut (x) : (G.comp F).c.cut x = G.c.cut (F.c.cut x) := rfl

@[simp] theorem comp_g_ob (x) : (G.comp F).g.ob x = G.g.ob (F.g.ob x) := rfl

@[simp] theorem comp_g_arr (x) : (G.comp F).g.arr x = G.g.arr (F.g.arr x) := rfl

@[simp] theorem comp_g_cut (x) : (G.comp F).g.cut x = G.g.cut (F.g.cut x) := rfl

@[simp] theorem comp_id : F.comp (id U) = F := by apply ext <;> intro <;> rfl

@[simp] theorem id_comp : (id W).comp F = F := by apply ext <;> intro <;> rfl

theorem comp_assoc : (H.comp G).comp F = H.comp (G.comp F) := by apply ext <;> intro <;> rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Map
end
end
end

-- C03.Strong.Comp.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Coh.Strong
open Conjectures.Bsd.SeedC03.Sheet
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
open Sheet
variable {U W V Z : Coh} [U.Strict] [W.Strict] [V.Strict] [Z.Strict]

theorem toMap_injective : Function.Injective (toMap : W.Strong V → W.Map V) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h; cases h; rfl

theorem ext {F G : W.Strong V}
    (hc : ∀ f, F.c.arr f = G.c.arr f)
    (hg : ∀ f, F.g.arr f = G.g.arr f) :
    F = G :=
  toMap_injective (Coh.Map.ext hc hg)

def id (W : Coh) [W.Strict] : W.Strong W where
  toMap := Coh.Map.id W
  P_fin _ _ _ _ _ _ := rfl

def comp (G : W.Strong V) (F : U.Strong W) : U.Strong V where
  toMap := G.toMap.comp F.toMap
  P_fin {A} h _ p t nn le := by
    refine (G.P_fin (F.bundle h) (p.map F.g.cut) t nn ?_).trans (F.P_fin h p t nn le)
    intro i
    rw [F.eta_ob, ← F.g.cut_full (F.g.dom_all _)]
    exact F.g.cut_mono (le i)

theorem id_toMap : (id W).toMap = Coh.Map.id W := rfl

theorem comp_toMap (G : W.Strong V) (F : U.Strong W) :
    (G.comp F).toMap = G.toMap.comp F.toMap := rfl
variable (W)

@[simp] theorem id_c_ob (x) : (id W).c.ob x = x := rfl

@[simp] theorem id_c_arr (x) : (id W).c.arr x = x := rfl

@[simp] theorem id_c_cut (x) : (id W).c.cut x = x := rfl

@[simp] theorem id_g_ob (x) : (id W).g.ob x = x := rfl

@[simp] theorem id_g_arr (x) : (id W).g.arr x = x := rfl

@[simp] theorem id_g_cut (x) : (id W).g.cut x = x := rfl
variable {W} (H : V.Strong Z) (G : W.Strong V) (F : U.Strong W)

@[simp] theorem comp_c_ob (x) : (G.comp F).c.ob x = G.c.ob (F.c.ob x) := rfl

@[simp] theorem comp_c_arr (x) : (G.comp F).c.arr x = G.c.arr (F.c.arr x) := rfl

@[simp] theorem comp_c_cut (x) : (G.comp F).c.cut x = G.c.cut (F.c.cut x) := rfl

@[simp] theorem comp_g_ob (x) : (G.comp F).g.ob x = G.g.ob (F.g.ob x) := rfl

@[simp] theorem comp_g_arr (x) : (G.comp F).g.arr x = G.g.arr (F.g.arr x) := rfl

@[simp] theorem comp_g_cut (x) : (G.comp F).g.cut x = G.g.cut (F.g.cut x) := rfl

@[simp] theorem comp_id : F.comp (id U) = F := by apply ext <;> intro <;> rfl

@[simp] theorem id_comp : (id W).comp F = F := by apply ext <;> intro <;> rfl

theorem comp_assoc : (H.comp G).comp F = H.comp (G.comp F) := by apply ext <;> intro <;> rfl
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh.Strong
end
end
end
