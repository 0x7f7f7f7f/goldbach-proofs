import Conjectures.Bsd.PortNeutralUnitary.A04

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Coh.Integral.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Coh.Integral
open Conjectures.Bsd.SeedC03.Coh.Below
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Arr Ob
variable (W : Coh)
variable {A B C D : W.C.Ob} {f g : W.G.Arr} {i : W.C.Arr}

structure Isom (A B : W.C.Ob) (f : W.G.Arr) : Prop extends W.Integral A B f where
  iso_lift : (W.lift A B f).Iso

theorem integral (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) (e : W.η.arr i = f) : W.Integral A B f := by
  subst f
  exact ⟨ha, hb, by exact on_iff.mpr ⟨Eq.trans (W.η.src_arr i) (congrArg (fun x => W.η.5 x) (on_iff.mp hi).left), Eq.trans (W.η.tgt_arr i) (congrArg (fun x => W.η.5 x) (on_iff.mp hi).right)⟩, i, hi, rfl⟩

theorem integral_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) : W.Integral A B (W.η.arr i) := W.integral ha hb hi rfl

theorem lift_on (A B f) : (Sheet.Arr.On (W.lift A B f) A B) := by
  unfold Coh.lift
  split
  · rename_i h; exact h.lift.choose_spec.1
  exact on_iff.mpr ⟨src_zero A B, tgt_zero A B⟩

@[simp] theorem src_lift (A B f) : (W.lift A B f).src = A := (lift_on ..).src

@[simp] theorem tgt_lift (A B f) : (W.lift A B f).tgt = B := (lift_on ..).tgt

variable {W} in
theorem Integral.eta_lift (h : W.Integral A B f) :
    W.η.arr (W.lift A B f) = f := by
  rw [Coh.lift, dite_eq_left h]
  exact h.lift.choose_spec.2

theorem lift_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) (e : W.η.arr i = f) : W.lift A B f = i :=
  hb.ext (lift_on ..) hi ((W.integral ha hb hi e).eta_lift.trans e.symm)

theorem lift_eta (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) : W.lift A B (W.η.arr i) = i := W.lift_eq ha hb hi rfl

theorem integral_id (ha : W.Bundle A) : W.Integral A A (W.η.ob A).id :=
  W.integral ha ha (by exact on_iff.mpr ⟨src_id A, tgt_id A⟩) (W.η.arr_idT A)

theorem lift_id (ha : W.Bundle A) : W.lift A A (W.η.ob A).id = A.id :=
  W.lift_eq ha ha (by exact on_iff.mpr ⟨src_id A, tgt_id A⟩) (W.η.arr_idT A)

theorem integral_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.Integral A B ((W.η.ob A).zero (W.η.ob B)) :=
  W.integral ha hb (by exact on_iff.mpr ⟨src_zero A B, tgt_zero A B⟩) (W.η.arr_zeroT ..)

theorem lift_zero (ha : W.Bundle A) (hb : W.Bundle B) :
    W.lift A B ((W.η.ob A).zero (W.η.ob B)) = A.zero B :=
  W.lift_eq ha hb (by exact on_iff.mpr ⟨src_zero A B, tgt_zero A B⟩) (W.η.arr_zeroT ..)

theorem integral_and_lift (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) (e : W.η.arr i = f) :
    W.Integral A B f ∧ W.lift A B f = i :=
  ⟨W.integral ha hb hi e, W.lift_eq ha hb hi e⟩
namespace Integral
variable {W}

private theorem comp_both (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C ((Sheet.Arr.comp f g)) ∧
      W.lift A C ((Sheet.Arr.comp f g)) = (Sheet.Arr.comp ((W.lift B C f)) ((W.lift A B g))) := by
  apply W.integral_and_lift k.left h.right (by exact on_iff.mpr ⟨Eq.trans (src_comp (W.lift B C f) (W.lift A B g)) (src_lift W A B g), Eq.trans (tgt_comp (W.lift B C f) (W.lift A B g)) (tgt_lift W B C f)⟩)
  (focus (rewrite [W.η.arr_compT, h.eta_lift, k.eta_lift]; rotate_left; exact Eq.trans (tgt_lift W A B g) (Eq.symm (src_lift W B C f)); try with_reducible rfl))

theorem comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.Integral A C ((Sheet.Arr.comp f g)) :=
  (comp_both h k).1

theorem lift_comp (h : W.Integral B C f) (k : W.Integral A B g) :
    W.lift A C ((Sheet.Arr.comp f g)) = (Sheet.Arr.comp ((W.lift B C f)) ((W.lift A B g))) :=
  (comp_both h k).2

private theorem add_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) ∧
      W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by exact on_iff.mpr ⟨Eq.trans (src_add (W.lift A B f) (W.lift A B g)) (src_lift W A B f), Eq.trans (tgt_add (W.lift A B f) (W.lift A B g)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_addT, h.eta_lift, k.eta_lift]; rotate_left; exact par_iff.mpr ⟨Eq.trans (src_lift W A B f) (Eq.symm (src_lift W A B g)), Eq.trans (tgt_lift W A B f) (Eq.symm (tgt_lift W A B g))⟩; try with_reducible rfl))

theorem add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f + g) :=
  (add_both h k).1

theorem lift_add (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f + g) = (W.lift A B f) + (W.lift A B g) :=
  (add_both h k).2

private theorem neg_both (h : W.Integral A B f) :
    W.Integral A B (-f) ∧
      W.lift A B (-f) = -(W.lift A B f) := by
  apply W.integral_and_lift h.left h.right (by exact on_iff.mpr ⟨Eq.trans (src_neg (W.lift A B f)) (src_lift W A B f), Eq.trans (tgt_neg (W.lift A B f)) (tgt_lift W A B f)⟩)
  rw [W.η.arr_negT, h.eta_lift]

theorem neg (h : W.Integral A B f) :
    W.Integral A B (-f) :=
  (neg_both h).1

theorem lift_neg (h : W.Integral A B f) :
    W.lift A B (-f) = -(W.lift A B f) :=
  (neg_both h).2

private theorem sub_both (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) ∧
      W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) := by
  apply W.integral_and_lift h.left h.right (by exact on_iff.mpr ⟨Eq.trans (src_sub (W.lift A B f) (W.lift A B g)) (src_lift W A B f), Eq.trans (tgt_sub (W.lift A B f) (W.lift A B g)) (tgt_lift W A B f)⟩)
  (focus (rewrite [W.η.arr_subT, h.eta_lift, k.eta_lift]; rotate_left; exact par_iff.mpr ⟨Eq.trans (src_lift W A B f) (Eq.symm (src_lift W A B g)), Eq.trans (tgt_lift W A B f) (Eq.symm (tgt_lift W A B g))⟩; try with_reducible rfl))

theorem sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.Integral A B (f - g) :=
  (sub_both h k).1

theorem lift_sub (h : W.Integral A B f) (k : W.Integral A B g) :
    W.lift A B (f - g) = (W.lift A B f) - (W.lift A B g) :=
  (sub_both h k).2

theorem mono_lift (h : W.Integral A B f) :
    (W.lift A B f).Mono ↔ f.Mono :=
  (h.left.mono_iff (W.src_lift A B f)).symm.trans (by rw [h.eta_lift])

theorem d_le (h : W.Integral A B f) (i : f.Iso) : W.d A ≤ W.d B :=
  h.left.d_le (W.lift_on A B f) (by rwa [h.eta_lift])

theorem isom (h : W.Integral A B f) (i : f.Iso) (e : W.d B ≤ W.d A) :
    W.Isom A B f :=
  ⟨h, h.left.iso (W.lift_on A B f) (by rwa [h.eta_lift]) e⟩
end Integral

theorem isom (ha : W.Bundle A)
    (hi : (Sheet.Arr.On i A B)) (iso : i.Iso) (e : W.η.arr i = f) :
    W.Isom A B f := by
  obtain ⟨h, eq⟩ := W.integral_and_lift ha (ha.of_iso hi iso) hi e
  exact ⟨h, by rwa [eq]⟩

theorem isom_eta (ha : W.Bundle A)
    (hi : (Sheet.Arr.On i A B)) (iso : i.Iso) :
    W.Isom A B (W.η.arr i) := W.isom ha hi iso rfl

theorem isom_id (ha : W.Bundle A) : W.Isom A A (W.η.ob A).id :=
  W.isom ha (by exact on_iff.mpr ⟨src_id A, tgt_id A⟩) (iso_id A) (W.η.arr_idT _)
namespace Isom
variable {W}

theorem iso (h : W.Isom A B f) : f.Iso :=
  h.eta_lift ▸ W.η.iso_arrT h.iso_lift

theorem d (h : W.Isom A B f) : W.d A = W.d B :=
  W.d_iso (by exact on_iff.mpr ⟨src_lift W A B f, tgt_lift W A B f⟩) h.iso_lift

theorem r (h : W.Isom A B f) : W.r A = W.r B :=
  W.r_iso (by exact on_iff.mpr ⟨src_lift W A B f, tgt_lift W A B f⟩) h.iso_lift

theorem comp (h : W.Isom B C g) (k : W.Isom A B f) :
    W.Isom A C ((Sheet.Arr.comp g f)) := by
  refine ⟨h.toIntegral.comp k.toIntegral, ?_⟩
  rw [h.lift_comp k.toIntegral]
  exact h.iso_lift.comp k.iso_lift (by exact Eq.trans (tgt_lift W A B f) (Eq.symm (src_lift W B C g)))

theorem inv (h : W.Isom A B f) : W.Isom B A f.inv := by
  apply W.isom h.right (by exact on_iff.mpr ⟨Eq.trans (src_inv (W.lift A B f)) (tgt_lift W A B f), Eq.trans (tgt_inv (W.lift A B f)) (src_lift W A B f)⟩) h.iso_lift.inv
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]

theorem lift_inv (h : W.Isom A B f) :
    W.lift B A f.inv = (W.lift A B f).inv := by
  apply W.lift_eq h.right h.left (by exact on_iff.mpr ⟨Eq.trans (src_inv (W.lift A B f)) (tgt_lift W A B f), Eq.trans (tgt_inv (W.lift A B f)) (src_lift W A B f)⟩)
  rw [W.η.arr_invT h.iso_lift, h.eta_lift]
variable [W.Strict]

theorem eq (h : W.Isom A B (W.η.ob A).id) : A = B := by
  have eq := Strict.compare h.iso_lift
    (by rw [h.eta_lift, src_lift])
    (fun n => (n (by rw [src_lift]; exact h.left)).elim)
  simpa only [tgt_id, src_lift, tgt_lift] using congrArg Arr.tgt eq.symm

theorem tgt_unique (h : W.Isom A B f) (k : W.Isom A C f) : B = C := by
  have p := k.comp h.inv
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact p.eq

theorem src_unique (h : W.Isom A C f) (k : W.Isom B C f) : A = B :=
  h.inv.tgt_unique k.inv
end Isom
section
variable [W.Strict]

theorem transport_isom (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (i : f.Iso) :
    W.Isom A (W.transport A f) f := by
  have ex : ∃ B, ∃ g, ((Sheet.Arr.On g A B)) ∧ g.Iso ∧ W.η.arr g = f := by
    obtain ⟨g,s,m,e,-⟩ := Strict.rename (epi_id A) ha i hf
    exact ⟨_, g, ⟨s,rfl⟩, m, e⟩
  obtain ⟨g,h,m,e⟩ := Classical.epsilon_spec ex
  exact W.isom ha h m e

variable {W} in
theorem Isom.transport_eq (h : W.Isom A B f) : W.transport A f = B :=
  (W.transport_isom h.left h.on.src h.iso).tgt_unique h

theorem transport_id (ha : W.Bundle A) :
    W.transport A (W.η.ob A).id = A :=
  (W.isom_id ha).transport_eq

theorem transport_comp (ha : W.Bundle A)
    (hf : f.src = W.η.ob A) (mid : f.tgt = g.src) (i : f.Iso) (j : g.Iso) :
    W.transport A ((Sheet.Arr.comp g f)) = W.transport (W.transport A f) g := by
  have h := W.transport_isom ha hf i
  exact ((W.transport_isom h.right (mid.symm.trans h.on.tgt) j).comp h).transport_eq
end

theorem incl_bundle_on (A B) : (Sheet.Arr.On (W.incl A B) A B) := lift_on ..

@[simp] theorem src_incl_bundle (A B) : (W.incl A B).src = A := (incl_bundle_on ..).src

@[simp] theorem tgt_incl_bundle (A B) : (W.incl A B).tgt = B := (incl_bundle_on ..).tgt

theorem below (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) (e : W.η.arr i = (W.η.ob A).id) : W.Below A B :=
  ⟨W.integral ha hb hi e⟩

theorem incl_eq (ha : W.Bundle A) (hb : W.Bundle B)
    (hi : (Sheet.Arr.On i A B)) (e : W.η.arr i = (W.η.ob A).id) : W.incl A B = i :=
  W.lift_eq ha hb hi e

theorem incl_self (ha : W.Bundle A) : W.incl A A = A.id := W.lift_id ha
variable {W}

theorem Bundle.below (ha : W.Bundle A) : W.Below A A := ⟨W.integral_id ha⟩

@[simp] theorem below_self : W.Below A A ↔ W.Bundle A :=
  ⟨fun h => h.left, Bundle.below⟩
namespace Below

theorem eta (h : W.Below A B) : W.η.ob A = W.η.ob B := h.on.tgt

theorem r (h : W.Below A B) : W.r A = W.r B :=
  congrArg Ob.rk h.eta

theorem eta_incl (h : W.Below A B) :
    W.η.arr (W.incl A B) = (W.η.ob A).id :=
  h.eta_lift

theorem mono_incl (h : W.Below A B) : (W.incl A B).Mono :=
  h.mono_lift.mpr (mono_id _)

theorem d_le (h : W.Below A B) : W.d A ≤ W.d B :=
  h.toIntegral.d_le (iso_id _)

theorem eq_of_d [W.Strict] (h : W.Below A B) (d : W.d B ≤ W.d A) : A = B :=
  (h.isom (iso_id _) d).eq

theorem antisymm [W.Strict] (h : W.Below A B) (k : W.Below B A) : A = B :=
  h.eq_of_d k.d_le

theorem trans (h : W.Below A B) (k : W.Below B C) : W.Below A C := by
  have p := k.toIntegral.comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact ⟨p⟩

instance : Trans W.Below W.Below W.Below := ⟨trans⟩

theorem incl_incl (k : W.Below B C) (h : W.Below A B) :
    (Sheet.Arr.comp (W.incl B C) (W.incl A B)) = W.incl A C := by
  have p := k.lift_comp h.toIntegral
  rw [id_comp h.on.tgt] at p
  exact p.symm
end Below
namespace Integral

theorem shrink (h : W.Integral B C f) (k : W.Below A B) :
    W.Integral A C f := by
  have p := h.comp k.toIntegral
  rwa [k.eta, comp_id h.on.src] at p

theorem grow (h : W.Integral A B f) (k : W.Below B C) :
    W.Integral A C f := by
  have p := k.toIntegral.comp h
  rwa [id_comp h.on.tgt] at p

theorem mono (h : W.Integral B C f) (k : W.Below A B) (l : W.Below C D) :
    W.Integral A D f :=
  (h.shrink k).grow l

theorem lift_incl (h : W.Integral B C f) (k : W.Below A B) :
    (Sheet.Arr.comp (W.lift B C f) (W.incl A B)) = W.lift A C f := by
  apply Eq.symm
  apply W.lift_eq k.left h.right (by exact on_iff.mpr ⟨Eq.trans (src_comp (W.lift B C f) (W.incl A B)) (src_incl_bundle W A B), Eq.trans (tgt_comp (W.lift B C f) (W.incl A B)) (tgt_lift W B C f)⟩)
  (focus (rewrite [W.η.arr_compT, h.eta_lift, k.eta_incl, k.eta, comp_id h.on.src]; rotate_left; exact Eq.trans (tgt_incl_bundle W A B) (Eq.symm (src_lift W B C f)); try with_reducible rfl))

theorem incl_lift (h : W.Integral A B f) (k : W.Below B C) :
    (Sheet.Arr.comp (W.incl B C) (W.lift A B f)) = W.lift A C f := by
  have p := k.lift_comp h
  rw [id_comp h.on.tgt] at p
  exact p.symm
end Integral

theorem Isom.below (h : W.Isom A B f) (k : W.Integral A C f) :
    W.Below B C := by
  have p := k.comp h.inv.toIntegral
  rw [h.iso.comp_inv, h.on.tgt] at p
  exact ⟨p⟩

theorem Integral.below (h : W.Integral A C f) (k : W.Isom B C f) :
    W.Below A B := by
  have p := k.inv.toIntegral.comp h
  rw [k.iso.inv_comp, h.on.src] at p
  exact ⟨p⟩

theorem Isom.below_iff (h : W.Isom A B f) :
    W.Below B C ↔ W.Integral A C f :=
  ⟨h.toIntegral.grow, h.below⟩

theorem Isom.below_iff_left (h : W.Isom B C f) :
    W.Below A B ↔ W.Integral A C f :=
  ⟨h.toIntegral.shrink, fun k => k.below h⟩

theorem Isom.below_congr (h : W.Isom A B f) (k : W.Isom C D f) :
    W.Below A C ↔ W.Below B D :=
  k.below_iff_left.trans h.below_iff.symm
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end

-- Cat.UP.LinkArr.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.HeckeWeil.AR
open scoped Topology
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.UP
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}

theorem arr_of (l m : F.UPLink) (h : ∀ᶠ i in (U : Filter _), (Sheet.Arr.On (f i) (l.src i) (m.src i)))
    (e : l.toLink.arr m.toLink (UP.arr U f) = a) : l.Arr m f a :=
  ⟨h,e⟩

theorem Arr.square (h : l.Arr m f a) :
    (Sheet.Arr.comp a l.iso) = (Sheet.Arr.comp m.iso (F.arr (UP.arr U f))) := by
  rw [← h.transport]
  exact Link.arr_iso _ _ h.up_on.src

theorem arr_of_square (h : ∀ᶠ i in (U : Filter _), (Sheet.Arr.On (f i) (l.src i) (m.src i)))
    (s : a.src = l.tgt)
    (e : (Sheet.Arr.comp a l.iso) = (Sheet.Arr.comp m.iso (F.arr (UP.arr U f)))) :
    l.Arr m f a :=
  arr_of _ _ h (Link.arr_eq _ _ (UP.arr_on h).src s e)
namespace Arr

theorem id (l : F.UPLink) :
    l.Arr l (fun i => (l.src i).id) l.tgt.id := by
  refine arr_of _ _ (.of_forall fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_id (l.src x), Ob.tgt_id (l.src x)⟩)) ?_
  rw [UP.arr_id l.fits]
  exact Link.arr_id _

theorem zero (l m : F.UPLink) :
    l.Arr m (fun i => (l.src i).zero (m.src i)) (l.tgt.zero m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_zero (l.src x) (m.src x), Ob.tgt_zero (l.src x) (m.src x)⟩)) ?_
  rw [UP.arr_zero l.fits m.fits]
  exact Link.arr_zero _ _

theorem add (h : l.Arr m f a) (k : l.Arr m g b) :
    l.Arr m (fun i => f i + g i) (a + b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_add (f i) (g i)) (Arr.on_iff.mp hi).left, Eq.trans (Arr.tgt_add (f i) (g i)) (Arr.on_iff.mp hi).right⟩
  · rw [UP.arr_add h.fits k.fits,
      Link.arr_add l.toLink m.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem sub (h : l.Arr m f a) (k : l.Arr m g b) :
    l.Arr m (fun i => f i - g i) (a - b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_sub (f i) (g i)) (Arr.on_iff.mp hi).left, Eq.trans (Arr.tgt_sub (f i) (g i)) (Arr.on_iff.mp hi).right⟩
  · rw [UP.arr_sub h.fits k.fits,
      Link.arr_sub l.toLink m.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem comp (h : m.Arr n f a) (k : l.Arr m g b) :
    l.Arr n (fun i => (Sheet.Arr.comp (f i) (g i))) ((Sheet.Arr.comp a b)) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_comp (f i) (g i)) (Arr.on_iff.mp ki).left, Eq.trans (Arr.tgt_comp (f i) (g i)) (Arr.on_iff.mp hi).right⟩
  · rw [UP.arr_comp h.fits k.fits,
      Link.arr_comp l.toLink m.toLink n.toLink k.up_on h.up_on,
      h.transport, k.transport]

theorem pair (h : l.Arr m f a) (k : l.Arr n g b) :
    l.Arr (m.plus n) (fun i => (f i).pair (g i)) (a.pair b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    simp only [src_plusP]
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_pair (f i) (g i)) (Arr.on_iff.mp hi).left, Eq.trans (Arr.tgt_pairP (f i) (g i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g i).tgt) (Arr.on_iff.mp hi).right) (congrArg (fun x => HasPlus.plus (m.src i) x) (Arr.on_iff.mp ki).right))⟩
  · rw [UP.arr_pair h.fits k.fits, toLink_plus,
      Link.arr_pair l.toLink m.toLink n.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem copair (h : l.Arr n f a) (k : m.Arr n g b) :
    (l.plus m).Arr n (fun i => (f i).copair (g i)) (a.copair b) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    simp only [src_plusP]
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_copairP (f i) (g i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g i).src) (Arr.on_iff.mp hi).left) (congrArg (fun x => HasPlus.plus (l.src i) x) (Arr.on_iff.mp ki).left)), Eq.trans (Arr.tgt_copair (f i) (g i)) (Arr.on_iff.mp hi).right⟩
  · rw [UP.arr_copair h.fits k.fits, toLink_plus,
      Link.arr_copair l.toLink m.toLink n.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem plus (h : l.Arr n f a) (k : m.Arr p g b) :
    (l.plus m).Arr (n.plus p) (fun i => (Sheet.HasPlus.plus (f i) (g i))) ((Sheet.HasPlus.plus a b)) := by
  apply arr_of
  · filter_upwards [h.host,k.host] with i hi ki
    simp only [src_plusP]
    exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_plusP (f i) (g i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g i).src) (Arr.on_iff.mp hi).left) (congrArg (fun x => HasPlus.plus (l.src i) x) (Arr.on_iff.mp ki).left)), Eq.trans (Arr.tgt_plusP (f i) (g i)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g i).tgt) (Arr.on_iff.mp hi).right) (congrArg (fun x => HasPlus.plus (n.src i) x) (Arr.on_iff.mp ki).right))⟩
  · rw [UP.arr_plusP h.fits k.fits, toLink_plus, toLink_plus,
      Link.arr_plusP l.toLink m.toLink n.toLink p.toLink h.up_on k.up_on,
      h.transport, k.transport]

theorem neg (h : l.Arr m f a) : l.Arr m (fun i => -f i) (-a) := by
  apply arr_of
  · exact h.host.mono fun i hi => by exact Arr.on_iff.mpr ⟨Eq.trans (Arr.src_neg (f i)) (Arr.on_iff.mp hi).left, Eq.trans (Arr.tgt_neg (f i)) (Arr.on_iff.mp hi).right⟩
  · rw [UP.arr_neg h.fits, Link.arr_neg _ _ h.up_on, h.transport]

theorem fst (l m : F.UPLink) :
    (l.plus m).Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plusP]; (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_fstP (l.src x) (m.src x), Ob.tgt_fst (l.src x) (m.src x)⟩)) ?_
  rw [UP.arr_fst l.fits m.fits, toLink_plus]
  exact Link.arr_fst _ _

theorem snd (l m : F.UPLink) :
    (l.plus m).Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plusP]; (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_sndP (l.src x) (m.src x), Ob.tgt_snd (l.src x) (m.src x)⟩)) ?_
  rw [UP.arr_snd l.fits m.fits, toLink_plus]
  exact Link.arr_snd _ _

theorem inl (l m : F.UPLink) :
    l.Arr (l.plus m) (fun i => (l.src i).inl (m.src i)) (l.tgt.inl m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plusP]; (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_inl (l.src x) (m.src x), Ob.tgt_inlP (l.src x) (m.src x)⟩)) ?_
  rw [UP.arr_inl l.fits m.fits, toLink_plus]
  exact Link.arr_inl _ _

theorem inr (l m : F.UPLink) :
    m.Arr (l.plus m) (fun i => (l.src i).inr (m.src i)) (l.tgt.inr m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => by simp only [src_plusP]; (expose_names; exact Arr.on_iff.mpr ⟨Ob.src_inr (l.src x) (m.src x), Ob.tgt_inrP (l.src x) (m.src x)⟩)) ?_
  rw [UP.arr_inr l.fits m.fits, toLink_plus]
  exact Link.arr_inr _ _

theorem iso (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Iso) :
    a.Iso := h.transport ▸ Link.iso_arr _ _ h.up_on (UP.arr_iso h.fits e)
variable [F.MidExact]

theorem mono (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Mono) :
    a.Mono := h.transport ▸ Link.mono_arr _ _ h.up_on (UP.arr_mono h.fits e)

theorem epi (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Epi) :
    a.Epi := h.transport ▸ Link.epi_arr _ _ h.up_on (UP.arr_epi h.fits e)

theorem exact_of (h : l.Arr m f a) (k : m.Arr n g b)
    (e : ∀ᶠ i in (U : Filter _), Exact (f i) (g i)) :
    Exact a b := by
  rw [← h.transport, ← k.transport]
  exact Link.exact_arr _ _ _ h.up_on k.up_on (UP.arr_exact h.fits k.fits e)
end Arr

def cmp (l m : F.UPLink) : D.Arr := l.toLink.cmp m.toLink

@[simp] theorem src_cmp (l m : F.UPLink) : (l.cmp m).src = l.tgt :=
  Link.src_cmp ..

@[simp] theorem tgt_cmp (l m : F.UPLink) : (l.cmp m).tgt = m.tgt :=
  Link.tgt_cmp ..

@[simp] theorem cmp_self (l : F.UPLink) : l.cmp l = l.tgt.id :=
  Link.cmp_self _

theorem src_ae_iff :
    (∀ᶠ i in (U : Filter _), l.src i = m.src i) ↔ l.toLink.src = m.toLink.src :=
  ⟨ob_congr, ob_reflect l.fits m.fits⟩

theorem arr_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    l.Arr m (fun i => (l.src i).id) (l.cmp m) := by
  refine arr_of _ _ (h.mono fun i hi => by exact Arr.on_iff.mpr ⟨Eq.trans (Eq.trans (Ob.src_id (l.src i)) hi) (Eq.symm hi), Eq.trans (Ob.tgt_id (l.src i)) hi⟩) ?_
  rw [UP.arr_id l.fits]
  exact Link.arr_id_cmp _ _ rfl

theorem iso_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    (l.cmp m).Iso := Link.iso_cmp _ _ (src_ae_iff.mp h)

theorem eq_of_cmp (h : l.src = m.src) (e : l.cmp m = l.tgt.id) :
    l = m :=
  ext_link h (Link.eq_of_cmp (by simp only [src_toLink,h]) e)

theorem toLink_eq
    (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i)
    (e : l.iso = m.iso) :
    l.toLink = m.toLink :=
  Link.ext (src_ae_iff.mp h) e

theorem eq_of_mono (h : l.src = m.src) (i : l.Arr n f a) (j : m.Arr n f a)
    (ma : a.Mono) : l = m := by
  refine ext h (ma.cancel ?_ ?_ (i.square.trans j.square.symm))
  · exact (tgt_iso l).trans i.src.symm
  · exact (tgt_iso m).trans j.src.symm

theorem Arr.cmp (i : l.Arr m f a) (j : n.Arr p f b) :
    (Sheet.Arr.comp b (l.cmp n)) = (Sheet.Arr.comp (m.cmp p) a) := by
  rw [← i.transport, ← j.transport, UPLink.cmp, UPLink.cmp,
    Link.arr_cmp _ _ _ (i.up_on.src.symm.trans j.up_on.src),
    Link.cmp_arr _ _ _ i.up_on.tgt]
section
open Sheet.Arr Ob

theorem eq_of_epi (h : l.src = m.src) (i : n.Arr l f a) (j : n.Arr m f a)
    (ea : a.Epi) : l = m := by
  apply eq_of_cmp h
  have t := i.tgt
  refine ea.cancel (by exact Eq.trans t (Eq.symm (src_cmp l m))) (by exact Eq.trans t (Eq.symm (src_id l.tgt))) ?_
  have s := i.src
  (focus (rewrite [← i.cmp j, cmp_self, id_comp, comp_id]; rotate_left; exact s; exact t; try with_reducible rfl))

theorem Cut.cmp [F.PP] (i : l.Cut A u) (j : m.Cut A v)
    (h : ∀ᶠ t in (U : Filter _), l.src t = m.src t) :
    (l.cmp m).map u = v :=
  ((arr_cmp h).map i).unique (j.congr (i.host.mono fun _ ht => by rw [Ob.map_id, inf_eq_left.mpr ht]))

theorem cmp_iso (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    (Sheet.Arr.comp (l.cmp m) l.iso) = m.iso := Link.cmp_iso _ _ (src_ae_iff.mp h)

theorem cmp_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) (n : F.UPLink) :
    (Sheet.Arr.comp (m.cmp n) (l.cmp m)) = l.cmp n := Link.cmp_cmp _ _ _ (src_ae_iff.mp h)

theorem inv_cmp (h : ∀ᶠ i in (U : Filter _), l.src i = m.src i) :
    (l.cmp m).inv = m.cmp l := Link.inv_cmp _ _ (src_ae_iff.mp h)

theorem cmp_plus
    (h : ∀ᶠ i in (U : Filter _), l.src i = n.src i)
    (k : ∀ᶠ i in (U : Filter _), m.src i = p.src i) :
    (l.plus m).cmp (n.plus p) = (Sheet.HasPlus.plus (l.cmp n) (m.cmp p)) := by
  rw [cmp, toLink_plus, toLink_plus]
  exact Link.cmp_plus _ _ _ _ (src_ae_iff.mp h) (src_ae_iff.mp k)

theorem eq_zero (h : l.src = fun _ => 0) (k : l.tgt = 0) : l = 0 := by
  apply ext_link h
  rw [toLink_zero]
  exact Link.eq_zero (by simp [h]) k

theorem eq_plus (h : n.src = fun i => (Sheet.HasPlus.plus (l.src i) (m.src i)))
    (fst : n.Arr l (fun i => (l.src i).fst (m.src i)) (l.tgt.fst m.tgt))
    (snd : n.Arr m (fun i => (l.src i).snd (m.src i)) (l.tgt.snd m.tgt)) :
    n = l.plus m := by
  apply ext_link h
  rw [toLink_plus]
  apply Link.eq_plus
  · rw [src_toLink, h, UP.ob_plus l.fits m.fits]; rfl
  · rw [src_toLink, src_toLink, ← UP.arr_fst l.fits m.fits]
    exact fst.transport
  · rw [src_toLink, src_toLink, ← UP.arr_snd l.fits m.fits]
    exact snd.transport

theorem Arr.inv (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter _), (f i).Iso) :
    m.Arr l (fun i => (f i).inv) a.inv := by
  have t := arr_self m l (f := fun i => (f i).inv) (h.host.mono fun _ hi => by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_inv (f x)) (on_iff.mp hi).right, Eq.trans (tgt_inv (f x)) (on_iff.mp hi).left⟩))
  refine ⟨t.host, (h.iso e).epi.cancel (h.tgt.trans (by exact Eq.symm (src_arr m l fun i => (f i).inv))) (by exact Eq.symm (src_inv a)) ?_⟩
  rw [(h.iso e).inv_comp, h.src]
  exact (t.comp h).unique ((Arr.id l).congr ((e.and h.host).mono fun i hi => by
    rw [hi.1.inv_comp, hi.2.src]))

theorem exists_step (l : F.UPLink) {x : D.Ob}
    (hf : ∀ᶠ i in (U : Filter _), (Sheet.Arr.On (f i) (l.src i) (X i)))
    (ha : (Sheet.Arr.On a l.tgt x))
    (ef : ∀ᶠ i in (U : Filter _), (f i).Iso) (ea : a.Iso) :
    ∃ m : F.UPLink, m.src = X ∧ m.tgt = x ∧ l.Arr m f a := by
  have hx := l.fits.of_le (Y := X) (by
    filter_upwards [hf,ef] with i h e
    rw [← h.tgt, ← h.src]
    exact e.rk_eq.ge)
  have onF : (Sheet.Arr.On (UP.arr U f) l.toLink.src (UP.ob U X)) := UP.arr_on hf
  have isoF := UP.arr_iso (.of_on l.fits hx hf) ef
  refine ⟨ofLink (l.toLink.step (UP.arr U f) a) hx
    ((l.toLink.src_step onF.src ha.src isoF ea).trans onF.tgt).symm, rfl,
    (l.toLink.tgt_step onF.src ha.src isoF ea).trans ha.tgt,
    arr_of _ _ hf ?_⟩
  rw [toLink_ofLink]
  exact l.toLink.arr_step onF.src ha.src isoF ea
end
section
variable [∀ i, (C i).Reg]
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [D.Tensor]
variable [F.Sym]

theorem Arr.mul (h : l.Arr n f a) (k : m.Arr p g b) :
    (l * m).Arr (n * p) (fun i => f i * g i) (a * b) := by
  refine arr_of _ _ ((h.host.and k.host).mono fun _ t => t.1.mul t.2) ?_
  rw [UP.arr_mul h.fits k.fits, toLink_mul, toLink_mul,
    Link.arr_mul _ _ _ _ h.up_on k.up_on, h.transport, k.transport]

theorem Arr.one : (1 : F.UPLink).Arr 1 (fun _ => 1) 1 := by
  refine arr_of _ _ (.of_forall fun _ => Sheet.Arr.one_on) ?_
  rw [UP.arr_one, toLink_one, Link.arr_one]

theorem Arr.swap (l m : F.UPLink) :
    (l * m).Arr (m * l) (fun i => (l.src i).swap (m.src i)) (l.tgt.swap m.tgt) := by
  refine arr_of _ _ (.of_forall fun _ => Ob.swap_on ..) ?_
  rw [UP.arr_swap l.fits m.fits, toLink_mul, toLink_mul]
  exact Link.arr_swap ..

theorem cmp_mul
    (h : ∀ᶠ i in (U : Filter _), l.src i = n.src i)
    (k : ∀ᶠ i in (U : Filter _), m.src i = p.src i) :
    (l * m).cmp (n * p) = l.cmp n * m.cmp p := by
  rw [cmp, toLink_mul, toLink_mul]
  exact Link.cmp_mul _ _ _ _ (src_ae_iff.mp h) (src_ae_iff.mp k)
end
namespace Arr

theorem unique_of (h : l.Arr m f a) (k : l.Arr m g b)
    (e : ∀ᶠ i in (U : Filter ι), f i = g i) : a = b :=
  (h.congr e).unique k

theorem id_of (l : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), l.src i = X i) :
    l.Arr l (fun i => (X i).id) l.tgt.id :=
  (id l).congr (e.mono fun _ hi => congrArg _ hi)

theorem shortExact [F.ExactOn] (h : l.Arr m f a) (k : m.Arr n g b)
    (q : ∀ᶠ i in (U : Filter ι), ShortExact (f i) (g i)) : ShortExact a b := by
  rw [← h.transport, ← k.transport]
  exact Link.shortExact_arr _ _ _ h.up_on k.up_on (UP.arr_shortExact h.fits k.fits q)
end Arr
section
variable (l m n p : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i)

theorem arr_id_cmp : l.arr m (fun i => (l.src i).id) = l.cmp m := by
  rw [arr_def, UP.arr_id l.fits]
  exact Link.arr_id_cmp _ _ rfl
include e

theorem Arr.id_cmp : l.Arr m (fun i => (l.src i).id) (l.cmp m) where
  host := e.mono fun _ hi => ⟨rfl, hi⟩
  eq := l.arr_id_cmp m
end

theorem Arr.cmp_left (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter ι), n.src i = l.src i) :
    n.Arr m f ((Sheet.Arr.comp a (n.cmp l))) :=
  (h.comp (.id_cmp n l e)).congr (by
    filter_upwards [e, h.host] with i ei hi
    rw [ei, ← hi.src]
    simp)

theorem Arr.cmp_right (h : l.Arr m f a) (e : ∀ᶠ i in (U : Filter ι), m.src i = n.src i) :
    l.Arr n f ((Sheet.Arr.comp (m.cmp n) a)) :=
  ((Arr.id_cmp m n e).comp h).congr (by
    filter_upwards [h.host] with i hi
    rw [← hi.tgt]
    simp)

theorem Cut.map_cmp [F.PP] (h : l.Cut A u) (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i) :
    m.Cut A ((l.cmp m).map u) :=
  ((Arr.id_cmp l m e).map h).congr
    (h.host.mono fun _ hi => by rw [Ob.map_id, inf_eq_left.mpr hi])

def Same (l m : F.UPLink) : Prop := l.toLink = m.toLink
namespace Same

theorem refl (l : F.UPLink) : Same l l := rfl

theorem symm (h : l.Same m) : m.Same l := Eq.symm h

theorem trans (h : l.Same m) (k : m.Same n) : l.Same n := Eq.trans h k

theorem toLink (h : l.Same m) : l.toLink = m.toLink := h

theorem src (h : l.Same m) : ∀ᶠ i in (U : Filter ι), l.src i = m.src i :=
  UP.ob_reflect l.fits m.fits (congrArg Link.src h.toLink)

theorem tgt (h : l.Same m) : l.tgt = m.tgt := congrArg Link.tgt h.toLink

theorem iso (h : l.Same m) : l.iso = m.iso := congrArg Link.iso h.toLink

theorem cmp (h : l.Same m) : l.cmp m = l.tgt.id := by
  unfold UPLink.cmp
  rw [← h.toLink]
  exact Link.cmp_self _

theorem ext (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i) (h : l.iso = m.iso) :
    l.Same m := Link.ext (UP.ob_congr e) h

theorem of_cmp (e : ∀ᶠ i in (U : Filter ι), l.src i = m.src i)
    (h : l.cmp m = l.tgt.id) : l.Same m :=
  Link.eq_of_cmp (UP.ob_congr e) h

theorem of_id (h : l.Arr m (fun i => (l.src i).id) l.tgt.id) : l.Same m :=
  of_cmp (h.host.mono fun _ hi => hi.tgt) (by rw [← arr_id_cmp, h.eq])

theorem of_mono (h : l.Arr n f a) (k : m.Arr n f a) (b : a.Mono) :
    l.Same m :=
  Link.ext_mono (h.up_on.src.symm.trans k.up_on.src)
    (h.transport.trans k.transport.symm) (k.transport.symm ▸ b)

theorem of_epi (h : n.Arr l f a) (k : n.Arr m f a) (b : a.Epi) :
    l.Same m :=
  Link.ext_epi (h.up_on.tgt.symm.trans k.up_on.tgt) k.up_on.tgt
    (h.transport.trans k.transport.symm) (k.transport.symm ▸ b)

theorem eq (h : l.Same m) (e : l.src = m.src) : l = m :=
  ext_link e h.toLink

theorem arr (h : l.Same m) (k : n.Same p) : l.arr n = m.arr p := by
  funext f
  rw [arr_def, arr_def, h.toLink, k.toLink]

theorem plus (h : l.Same m) (k : n.Same p) : (l.plus n).Same (m.plus p) := by
  unfold Same
  rw [toLink_plus, toLink_plus, h.toLink, k.toLink]

theorem cut [F.PP] (h : l.Same m) : l.cut = m.cut := by
  funext A
  unfold UPLink.cut
  rw [h.toLink]
  exact congrArg _ (UP.cut_congr (h.src.mono fun i ei => by rw [ei]))
variable [∀ i, (C i).Tensor] [∀ i, (C i).Rectangle] [∀ i, (C i).ProductLength]
variable [∀ i, (C i).Reg] [D.Tensor] [F.Sym]

theorem mul (h : l.Same m) (k : n.Same p) : (l*n).Same (m*p) := by
  unfold Same
  rw [toLink_mul, toLink_mul, h.toLink, k.toLink]
end Same

theorem Arr.same (h : l.Arr n f a) (e : l.Same m) (d : n.Same p) :
    m.Arr p f a where
  host := by
    filter_upwards [h.host, e.src, d.src] with i hi ei di
    rwa [← ei, ← di]
  eq := by rw [← e.arr d]; exact h.eq

theorem Cut.same [F.PP] (h : l.Cut A u) (e : l.Same m) : m.Cut A u where
  host := by
    filter_upwards [h.host, e.src] with i hi ei
    rwa [← ei]
  eq := by rw [← e.cut]; exact h.eq
section
variable (l : F.UPLink) (e : ∀ᶠ i in (U : Filter ι), l.src i = X i)

def replaceSrc : F.UPLink :=
  ofLink l.toLink (l.fits.congr e) (UP.ob_congr e).symm

@[simp] theorem src_replaceSrc : (l.replaceSrc e).src = X := rfl

@[simp] theorem tgt_replaceSrc : (l.replaceSrc e).tgt = l.tgt := rfl

@[simp] theorem iso_replaceSrc : (l.replaceSrc e).iso = l.iso := rfl

@[simp] theorem toLink_replaceSrc : (l.replaceSrc e).toLink = l.toLink :=
  toLink_ofLink ..

theorem same_replaceSrc : l.Same (l.replaceSrc e) :=
  (l.toLink_replaceSrc e).symm
end
section
variable (l : F.UPLink) {y : D.Ob} (h : (Sheet.Arr.On a l.tgt y)) (j : a.Iso)

def post : F.UPLink :=
  { l with
    tgt := y
    iso := (Sheet.Arr.comp a l.iso)
    iso_on := h.comp l.iso_on
    isIso := j.comp l.isIso (l.tgt_iso.trans h.src.symm) }

@[simp] theorem src_post : (l.post h j).src = l.src := rfl

@[simp] theorem tgt_post : (l.post h j).tgt = y := rfl

@[simp] theorem iso_post : (l.post h j).iso = (Sheet.Arr.comp a l.iso) := rfl

@[simp] theorem cmp_post : l.cmp (l.post h j) = a := by
  have : (Sheet.Arr.comp (l.cmp (l.post h j)) l.iso) = (Sheet.Arr.comp a l.iso) :=
    cmp_iso (l := l) (m := l.post h j) (.of_forall fun _ => rfl)
  exact l.isIso.epi.cancel (by exact Eq.trans (tgt_iso l) (Eq.symm (src_cmp l (l.post h j)))) (by exact Eq.trans (tgt_iso l) (Eq.symm (Arr.on_iff.mp h).left)) this

theorem arr_post : l.Arr (l.post h j) (fun i => (l.src i).id) a := by
  have t := Arr.id_cmp l (l.post h j) (.of_forall fun _ => rfl)
  rwa [l.cmp_post] at t
end

theorem Cut.post [F.PP] {y : D.Ob} (g : l.Cut A u)
    (h : (Sheet.Arr.On a l.tgt y)) (j : a.Iso) :
    (l.post h j).Cut A (a.map u) := by
  have t := g.map_cmp (m := l.post h j) (.of_forall fun _ => rfl)
  rwa [l.cmp_post] at t

theorem Arr.post {y : D.Ob} (k : l.Arr m g b)
    (h : (Sheet.Arr.On a m.tgt y)) (j : a.Iso) :
    l.Arr (m.post h j) g ((Sheet.Arr.comp a b)) := by
  have t := k.cmp_right (n := m.post h j) (.of_forall fun _ => rfl)
  rwa [m.cmp_post] at t

theorem Arr.pre {y : D.Ob} (k : l.Arr m g b)
    (h : (Sheet.Arr.On a l.tgt y)) (j : a.Iso) :
    (l.post h j).Arr m g ((Sheet.Arr.comp b a.inv)) := by
  have t := k.cmp_left (n := l.post h j) (.of_forall fun _ => rfl)
  rwa [← inv_cmp (l := l) (m := l.post h j) (.of_forall fun _ => rfl), l.cmp_post] at t

theorem exists_up_step (l : F.UPLink) {y : D.Ob} (hy : Fits U Y)
    (hf : ∀ᶠ i in (U : Filter ι), (Sheet.Arr.On (f i) (l.src i) (Y i)))
    (hi : (UP.arr U f).Iso) (ha : (Sheet.Arr.On a l.tgt y)) (hj : a.Iso) :
    ∃ m : F.UPLink, m.src = Y ∧ m.tgt = y ∧ l.Arr m f a := by
  have q := UP.arr_on hf
  let s := l.toLink.step (UP.arr U f) a
  have hs : s.src = UP.ob U Y :=
    (l.toLink.src_step q.src ha.src hi hj).trans q.tgt
  refine ⟨ofLink s hy hs.symm, rfl, (l.toLink.tgt_step q.src ha.src hi hj).trans ha.tgt,
    hf, ?_⟩
  rw [arr_def, toLink_ofLink]
  exact l.toLink.arr_step q.src ha.src hi hj

theorem exists_back (l : F.UPLink) {y : D.Ob} (hy : Fits U Y)
    (hf : ∀ᶠ i in (U : Filter ι), (Sheet.Arr.On (f i) (Y i) (l.src i)))
    (hi : (UP.arr U f).Iso) (ha : (Sheet.Arr.On a y l.tgt)) (hj : a.Iso) :
    ∃ m : F.UPLink, m.src = Y ∧ m.tgt = y ∧ m.Arr l f a := by
  have q := UP.arr_on hf
  let s := l.toLink.step (UP.arr U f).inv a.inv
  have hs : (UP.arr U f).inv.src = l.toLink.src := by exact Eq.trans (Eq.trans (Arr.src_inv (UP.arr U f)) (Arr.on_iff.mp q).right) (Eq.symm (src_toLink l))
  have ht : a.inv.src = l.toLink.tgt := by exact Eq.trans (Eq.trans (Arr.src_inv a) (Arr.on_iff.mp ha).right) (Eq.symm (tgt_toLink l))
  have e : s.src = UP.ob U Y :=
    (l.toLink.src_step hs ht hi.inv hj.inv).trans (by exact Eq.trans (Arr.tgt_inv (UP.arr U f)) (Arr.on_iff.mp q).left)
  refine ⟨ofLink s hy e.symm, rfl, (l.toLink.tgt_step hs ht hi.inv hj.inv).trans (by exact Eq.trans (Arr.tgt_inv a) (Arr.on_iff.mp ha).left),
    hf, ?_⟩
  rw [arr_def, toLink_ofLink, ← hi.inv_inv, Link.arr_inv _ _ ⟨hs, by exact Eq.trans (Eq.trans (Arr.tgt_inv (UP.arr U f)) (Arr.on_iff.mp q).left) (Eq.symm (Eq.trans (Link.src_step l.toLink (Eq.trans (Eq.trans (Arr.src_inv (UP.arr U f)) (Arr.on_iff.mp q).right) (Eq.symm (src_toLink l))) (Eq.trans (Eq.trans (Arr.src_inv a) (Arr.on_iff.mp ha).right) (Eq.symm (tgt_toLink l))) (Arr.Iso.inv hi) (Arr.Iso.inv hj)) (Eq.trans (Arr.tgt_inv (UP.arr U f)) (Arr.on_iff.mp q).left)))⟩ hi.inv]
  exact (congrArg Sheet.Arr.inv (l.toLink.arr_step hs ht hi.inv hj.inv)).trans hj.inv_inv
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map.UPLink
end
end
end

-- Cat.FactorIso.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr
variable {C : Sheet} {f i p : C.Arr}

theorem ker_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).ker = f.ker := by rw [← m.ker_comp (tgt_into f i), comp_into m t h]

theorem im_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).im = i.comap f.im := by
  have k : (f.into i).im ≤ i.src.full := by simpa using (f.into i).im_le_full
  have a := m.comap_map k
  rw [← im_comp, comp_into m t h] at a
  exact a.symm

theorem im_outOf (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).im = f.im := by rw [← e.im_comp (src_outOf f p).symm, outOf_comp e s h]

theorem ker_outOf (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).ker = p.map f.ker := by
  have k : (f.outOf p).ker ≤ p.tgt.full := by simpa using (f.outOf p).ker_le_full
  have a := e.map_comap k
  rw [← ker_comp (src_outOf f p).symm, outOf_comp e s h] at a
  exact a.symm

theorem mono_into (a : f.Mono) (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    (f.into i).Mono := by rw [Mono, ker_into m t h, a.ker]

theorem epi_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im = i.im) :
    (f.into i).Epi := by rw [Epi, im_into m t h.le, h, comap_im, tgt_into]

theorem iso_into (a : f.Mono) (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im = i.im) :
    (f.into i).Iso := ⟨mono_into a m t h.le, epi_into m t h⟩

theorem mono_outOf (e : p.Epi) (s : f.src = p.src) (h : f.ker = p.ker) :
    (f.outOf p).Mono := by rw [Mono, ker_outOf e s h.ge, h, map_ker]

theorem epi_outOf (a : f.Epi) (e : p.Epi) (s : f.src = p.src) (h : p.ker ≤ f.ker) :
    (f.outOf p).Epi := by rw [Epi, im_outOf e s h, a.im, tgt_outOf]

theorem iso_outOf (a : f.Epi) (e : p.Epi) (s : f.src = p.src) (h : f.ker = p.ker) :
    (f.outOf p).Iso := ⟨mono_outOf e s h, epi_outOf a e s h.ge⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Arr
end
end
end

-- Cat.Maps.Sub.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
open Ob Arr
variable {C D E : Sheet} (F : C.Map D)
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem dom_mono [F.ClosedSub] (m : f.Mono) (d : F.Dom f.tgt) :
    F.Dom f.src := ClosedSub.sub_closed m d

theorem dom_epi [F.ClosedQuot] (e : f.Epi) (d : F.Dom f.src) :
    F.Dom f.tgt := ClosedQuot.quot_closed e d

theorem dom_sub [C.Reg] [F.ClosedSub] (d : F.Dom X) (U) :
    F.Dom (X.sub U) := F.dom_mono (mono_incl X U) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) d)

theorem dom_quot [C.Coker] [F.ClosedQuot] (d : F.Dom X) (U) :
    F.Dom (X.quot U) := F.dom_epi (epi_proj X U) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj X U)) d)

theorem dom_cell [C.Ab] [F.ClosedSub] [F.ClosedQuot] (d : F.Dom X) (L H) :
    F.Dom (X.cell L H) := by unfold cell; exact dom_quot F (dom_sub F d H) ((X.incl H).comap L)

instance (priority := 100) [F.Total] : F.ClosedSub where
  sub_closed _ _ := F.dom_all _

instance (priority := 100) [F.Total] : F.ClosedQuot where
  quot_closed _ _ := F.dom_all _

instance [F.ClosedSub] : F.incl.ClosedSub where
  sub_closed := F.dom_mono

instance [F.ClosedQuot] : F.incl.ClosedQuot where
  quot_closed := F.dom_epi

instance (G : D.Map E) [F.MidExact] [F.ClosedSub] [G.ClosedSub] :
    (G.comp F).ClosedSub where
  sub_closed m d := by
    have h := F.dom_mono m d.1
    refine ⟨h, ?_⟩
    simpa only [Sheet.Map.src_arr] using G.dom_mono (F.mono_arr m h d.1) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr f_1)) ((comp_dom G F f_1.tgt).mp d).right))

instance (G : D.Map E) [F.MidExact] [F.ClosedQuot] [G.ClosedQuot] :
    (G.comp F).ClosedQuot where
  quot_closed e d := by
    have h := F.dom_epi e d.1
    refine ⟨h, ?_⟩
    simpa only [Sheet.Map.tgt_arr] using G.dom_epi (F.epi_arr e d.1 h) (by (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.src_arr f_1)) ((comp_dom G F f_1.src).mp d).right))

theorem arr_into [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im)
    (d : F.Dom f.src) (e : F.Dom i.src) (k : F.Dom i.tgt) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) := by
  symm
  apply into_eq (by exact mono_arr F m e k) (by exact Eq.trans (Eq.trans (F.tgt_arr (f.into i)) (congrArg (fun x => F.5 x) (tgt_into f i))) (Eq.symm (F.src_arr i)))
  (focus (rewrite [← arr_comp, comp_into]; rotate_left; exact m; exact t; exact h; exact tgt_into f i; exact Eq.mpr (congrArg (fun x => F.1 x) (src_into f i)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_into f i)) e; exact k; try with_reducible rfl))

theorem arr_outOf [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker)
    (d : F.Dom i.src) (e : F.Dom i.tgt) (k : F.Dom f.tgt) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) := by
  symm
  apply outOf_eq (by exact epi_arr F m d e) (by exact Eq.trans (F.tgt_arr i) (Eq.symm (Eq.trans (F.src_arr (f.outOf i)) (congrArg (fun x => F.5 x) (src_outOf f i)))))
  (focus (rewrite [← arr_comp, outOf_comp]; rotate_left; exact m; exact s; exact h; exact Eq.symm (src_outOf f i); exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_outOf f i)) k; try with_reducible rfl))
namespace Link
variable {F}

theorem arr_into [F.MidExact] (l m n : F.Link) (hf : (Sheet.Arr.On f l.src n.src))
    (hi : (Sheet.Arr.On i m.src n.src)) (a : i.Mono) (h : f.im ≤ i.im) :
    l.arr m (f.into i) = (l.arr n f).into (m.arr n i) := by
  symm
  apply into_eq (by exact mono_arr m n (on_iff.mpr ⟨(on_iff.mp hi).left, (on_iff.mp hi).right⟩) a) (by exact Eq.trans (tgt_arr l m (f.into i)) (Eq.symm (src_arr m n i)))
  (focus (rewrite [← arr_comp, comp_into]; rotate_left; exact a; exact Eq.trans (on_iff.mp hf).right (Eq.symm (on_iff.mp hi).right); exact h; exact on_iff.mpr ⟨Eq.trans (src_into f i) (on_iff.mp hf).left, Eq.trans (tgt_into f i) (on_iff.mp hi).left⟩; exact on_iff.mpr ⟨(on_iff.mp hi).left, (on_iff.mp hi).right⟩; try with_reducible rfl))

theorem arr_outOf [F.MidExact] (l m n : F.Link) (hf : (Sheet.Arr.On f n.src m.src))
    (hi : (Sheet.Arr.On i n.src l.src)) (a : i.Epi) (h : i.ker ≤ f.ker) :
    l.arr m (f.outOf i) = (n.arr m f).outOf (n.arr l i) := by
  symm
  apply outOf_eq (by exact epi_arr n l (on_iff.mpr ⟨(on_iff.mp hi).left, (on_iff.mp hi).right⟩) a) (by exact Eq.trans (tgt_arr n l i) (Eq.symm (src_arr l m (f.outOf i))))
  (focus (rewrite [← arr_comp, outOf_comp]; rotate_left; exact a; exact Eq.trans (on_iff.mp hf).left (Eq.symm (on_iff.mp hi).left); exact h; exact on_iff.mpr ⟨(on_iff.mp hi).left, (on_iff.mp hi).right⟩; exact on_iff.mpr ⟨Eq.trans (src_outOf f i) (on_iff.mp hi).right, Eq.trans (tgt_outOf f i) (on_iff.mp hf).right⟩; try with_reducible rfl))
variable {j : D.Arr}

theorem exists_link_mono_of (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : (F.arr i).Mono) (b : j.Mono) (h : l.iso.map (F.arr i).im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  rw [← im_comp] at h
  refine ⟨⟨i.src, j.src, d, _, ?_, iso_into (by exact Mono.comp (Iso.mono l.isIso) a (Eq.trans (Eq.trans (F.tgt_arr i) (congrArg (fun x => F.5 x) t)) (Eq.symm (src_iso l)))) b (by exact Eq.trans (Eq.trans (tgt_comp l.iso (F.arr i)) (tgt_iso l)) (Eq.symm t')) h⟩, rfl, rfl, ?_⟩
  · exact on_iff.mpr ⟨Eq.trans (src_into (l.iso.comp (F.arr i)) j) (Eq.trans (src_comp l.iso (F.arr i)) (F.src_arr i)), tgt_into (l.iso.comp (F.arr i)) j⟩
  · exact arr_eq _ _ rfl rfl (comp_into b (by exact Eq.trans (Eq.trans (tgt_comp l.iso (F.arr i)) (tgt_iso l)) (Eq.symm t')) h.le)

theorem exists_link_epi_of (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : (F.arr i).Epi) (b : j.Epi) (h : l.iso.map (F.arr i).ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  have h' : ((Sheet.Arr.comp j l.iso)).ker = (F.arr i).ker := by
    (focus (rewrite [ker_comp, ← h, Mono.comap_map]; rotate_left; exact Iso.mono l.isIso; exact le_trans (ker_le_full (F.arr i)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ l.iso.src.full) (Eq.trans (F.src_arr i) (congrArg (fun x => F.5 x) s))) (congrArg (fun x => (F.5 l.src).full ≤ x.full) (src_iso l))) (le_refl (F.5 l.src).full)); exact Eq.trans (tgt_iso l) (Eq.symm s'); try with_reducible rfl))
  refine ⟨⟨i.tgt, j.tgt, d, _, ?_, iso_outOf (by exact Epi.comp b (Iso.epi l.isIso) (Eq.trans (tgt_iso l) (Eq.symm s'))) a (by exact Eq.trans (Eq.trans (src_comp j l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr i) (congrArg (fun x => F.5 x) s)))) h'⟩, rfl, rfl, ?_⟩
  · exact on_iff.mpr ⟨Eq.trans (src_outOf (j.comp l.iso) (F.arr i)) (F.tgt_arr i), Eq.trans (tgt_outOf (j.comp l.iso) (F.arr i)) (tgt_comp j l.iso)⟩
  · exact arr_eq _ _ s s' (outOf_comp a (by exact Eq.trans (Eq.trans (src_comp j l.iso) (src_iso l)) (Eq.symm (Eq.trans (F.src_arr i) (congrArg (fun x => F.5 x) s)))) h'.ge).symm
variable [F.PP]

theorem exists_link_mono (l : F.Link) (t : i.tgt = l.src) (t' : j.tgt = l.tgt)
    (a : i.Mono) (b : j.Mono) (h : l.cut i.im = j.im)
    (d : F.Dom i.src) : ∃ m : F.Link, m.src = i.src ∧ m.tgt = j.src ∧ m.arr l i = j := by
  (focus (rewrite [cut_eq, F.cut_im] at h; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => F.1 x) t) l.dom; exact le_trans (im_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ l.src.full) t) (le_refl l.src.full)); try with_reducible rfl))
  exact l.exists_link_mono_of t t' (by exact Map.mono_arr F a d (Eq.mpr (congrArg (fun x => F.1 x) t) l.dom)) b h d

theorem exists_link_epi (l : F.Link) (s : i.src = l.src) (s' : j.src = l.tgt)
    (a : i.Epi) (b : j.Epi) (h : l.cut i.ker = j.ker)
    (d : F.Dom i.tgt) : ∃ m : F.Link, m.src = i.tgt ∧ m.tgt = j.tgt ∧ l.arr m i = j := by
  (focus (rewrite [cut_eq, F.cut_ker] at h; rotate_left; exact Eq.mpr (congrArg (fun x => F.1 x) s) l.dom; exact d; exact le_trans (ker_le_full i) (Eq.mpr (congrArg (fun x => x.full ≤ l.src.full) s) (le_refl l.src.full)); try with_reducible rfl))
  exact l.exists_link_epi_of s s' (by exact Map.epi_arr F a (Eq.mpr (congrArg (fun x => F.1 x) s) l.dom) d) b h d
section
variable [C.Reg] [D.Reg]

def sub (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.sub U ∧ m.tgt = l.tgt.sub (l.cut U) ∧
    m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)

private theorem sub_spec (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U ∧ (l.sub U).tgt = l.tgt.sub (l.cut U) ∧
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := by
  unfold sub
  have h := l.exists_link_mono (i := l.src.incl U) (j := l.tgt.incl (l.cut U))
    (by exact tgt_incl l.src U) (by exact tgt_incl l.tgt (l.cut U)) (by exact mono_incl l.src U) (by exact mono_incl l.tgt (l.cut U))
    (by (focus (rewrite [im_incl_inf, cut_inf_src, im_incl]; rotate_left; exact cut_le_full l U; try with_reducible rfl))) (by exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl l.src U)) d)
  rw [src_incl, src_incl] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).src = l.src.sub U := (l.sub_spec d).1

@[simp] theorem tgt_sub (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).tgt = l.tgt.sub (l.cut U) := (l.sub_spec d).2.1

theorem arr_incl (l : F.Link) (d : F.Dom (l.src.sub U)) :
    (l.sub U).arr l (l.src.incl U) = l.tgt.incl (l.cut U) := (l.sub_spec d).2.2

theorem arr_incl_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.sub U)) :
    (l.sub U).arr l (X.incl U) = l.tgt.incl (l.cut U) := by
  subst X
  exact l.arr_incl d

theorem eq_sub {l m : F.Link} (h : m.src = l.src.sub U)
    (e : m.arr l (l.src.incl U) = l.tgt.incl (l.cut U)) : m = (l.sub U) := by
  have d := h ▸ m.dom
  exact ext_mono (by exact Eq.trans h (Eq.symm (src_sub l d))) (e.trans (l.arr_incl d).symm) (by (focus (rewrite [arr_incl]; rotate_left; exact d; try with_reducible rfl)); exact mono_incl l.tgt (l.cut U))

@[simp] theorem sub_inf (l : F.Link) (U : C.Cut) :
    l.sub (U ⊓ l.src.full) = l.sub U := by
  unfold sub
  rw [Ob.sub_inf, incl_inf, cut_inf_src]
end
section
variable [C.Coker] [D.Coker]

def quot (l : F.Link) (U : C.Cut) : F.Link :=
  Classical.epsilon fun m => m.src = l.src.quot U ∧ m.tgt = l.tgt.quot (l.cut U) ∧
    l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)

private theorem quot_spec (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U ∧ (l.quot U).tgt = l.tgt.quot (l.cut U) ∧
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := by
  unfold quot
  have h := l.exists_link_epi (i := l.src.proj U) (j := l.tgt.proj (l.cut U))
    (by exact src_proj l.src U) (by exact src_proj l.tgt (l.cut U)) (by exact epi_proj l.src U) (by exact epi_proj l.tgt (l.cut U))
    (by (focus (rewrite [ker_proj_inf, cut_inf_src, ker_proj]; rotate_left; exact cut_le_full l U; try with_reducible rfl))) (by exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj l.src U)) d)
  rw [tgt_proj, tgt_proj] at h
  exact Classical.epsilon_spec h

@[simp] theorem src_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).src = l.src.quot U := (l.quot_spec d).1

@[simp] theorem tgt_quot (l : F.Link) (d : F.Dom (l.src.quot U)) :
    (l.quot U).tgt = l.tgt.quot (l.cut U) := (l.quot_spec d).2.1

theorem arr_proj (l : F.Link) (d : F.Dom (l.src.quot U)) :
    l.arr (l.quot U) (l.src.proj U) = l.tgt.proj (l.cut U) := (l.quot_spec d).2.2

theorem arr_proj_of (l : F.Link) (h : X = l.src) (d : F.Dom (X.quot U)) :
    l.arr (l.quot U) (X.proj U) = l.tgt.proj (l.cut U) := by
  subst X
  exact l.arr_proj d

theorem eq_quot {l m : F.Link} (h : m.src = l.src.quot U)
    (e : l.arr m (l.src.proj U) = l.tgt.proj (l.cut U)) : m = (l.quot U) := by
  have d := h ▸ m.dom
  exact ext_epi (by exact Eq.trans h (Eq.symm (src_quot l d))) (by exact Eq.trans (tgt_proj l.src U) (Eq.symm (src_quot l d))) (e.trans (l.arr_proj d).symm) (by (focus (rewrite [arr_proj]; rotate_left; exact d; try with_reducible rfl)); exact epi_proj l.tgt (l.cut U))

@[simp] theorem quot_inf (l : F.Link) (U : C.Cut) :
    l.quot (U ⊓ l.src.full) = l.quot U := by
  unfold quot
  rw [Ob.quot_inf, proj_inf, cut_inf_src]
end

theorem arr_subMap [C.Reg] [D.Reg] (l m : F.Link)
    (t : (Sheet.Arr.On f l.src m.src)) (h : f.map U ≤ V)
    (d : F.Dom (l.src.sub U)) (e : F.Dom (m.src.sub V)) :
    (l.sub U).arr (m.sub V) (f.subMap U V) = (l.arr m f).subMap (l.cut U) (m.cut V) := by
  symm
  apply subMap_eq (by exact Eq.trans (Eq.trans (tgt_arr (sub l U) (sub m V) (f.subMap U V)) (tgt_sub m e)) (Eq.symm (congrArg (fun x => x.sub (m.cut V)) (tgt_arr l m f))))
  (focus (rewrite [tgt_arr, src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, t.incl_subMap]; rotate_left; exact h; exact on_iff.mpr ⟨Eq.trans (src_incl l.src U) (Eq.symm (src_sub l d)), tgt_incl l.src U⟩; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_subMap f U V) (congrArg (fun x => x.sub U) (on_iff.mp t).left)) (Eq.symm (src_sub l d)), Eq.trans (Eq.trans (tgt_subMap f U V) (congrArg (fun x => x.sub V) (on_iff.mp t).right)) (Eq.symm (src_sub m e))⟩; exact on_iff.mpr ⟨Eq.trans (src_incl m.src V) (Eq.symm (src_sub m e)), tgt_incl m.src V⟩; exact d; exact e; try with_reducible rfl))

theorem arr_quotMap [C.Coker] [D.Coker] (l m : F.Link)
    (t : (Sheet.Arr.On f l.src m.src)) (h : f.map U ≤ V)
    (d : F.Dom (l.src.quot U)) (e : F.Dom (m.src.quot V)) :
    (l.quot U).arr (m.quot V) (f.quotMap U V) = (l.arr m f).quotMap (l.cut U) (m.cut V) := by
  symm
  apply quotMap_eq (by exact Eq.trans (Eq.trans (src_arr (quot l U) (quot m V) (f.quotMap U V)) (tgt_quot l d)) (Eq.symm (congrArg (fun x => x.quot (l.cut U)) (src_arr l m f))))
  (focus (rewrite [src_arr, tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, t.quotMap_proj]; rotate_left; exact h; exact on_iff.mpr ⟨(on_iff.mp t).left, (on_iff.mp t).right⟩; exact on_iff.mpr ⟨src_proj m.src V, Eq.trans (tgt_proj m.src V) (Eq.symm (src_quot m e))⟩; exact on_iff.mpr ⟨src_proj l.src U, Eq.trans (tgt_proj l.src U) (Eq.symm (src_quot l d))⟩; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_quotMap f U V) (congrArg (fun x => x.quot U) (on_iff.mp t).left)) (Eq.symm (src_quot l d)), Eq.trans (Eq.trans (tgt_quotMap f U V) (congrArg (fun x => x.quot V) (on_iff.mp t).right)) (Eq.symm (src_quot m e))⟩; exact e; exact d; try with_reducible rfl))

theorem cmp_sub [C.Reg] [D.Reg] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.sub U)) :
    (l.sub U).cmp (m.sub U) = (l.cmp m).subMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.sub U) := h ▸ d
  (focus (rewrite [← arr_id_cmp (X := l.src.sub U), ← subMap_id,
    arr_subMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; rotate_left; exact Eq.refl l.src; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id l.src) h) (Eq.symm h), Eq.trans (tgt_id l.src) h⟩; exact Eq.trans (congrArg (fun x => x.sub U) h) (Eq.symm (Eq.trans (src_sub l d) (congrArg (fun x => x.sub U) h))); try with_reducible rfl))

theorem cmp_quot [C.Coker] [D.Coker] (l m : F.Link)
    (h : l.src = m.src) (d : F.Dom (l.src.quot U)) :
    (l.quot U).cmp (m.quot U) = (l.cmp m).quotMap (l.cut U) (m.cut U) := by
  have e : F.Dom (m.src.quot U) := h ▸ d
  (focus (rewrite [← arr_id_cmp (X := l.src.quot U), ← quotMap_id,
    arr_quotMap _ _ _ (by rw [map_id]; exact inf_le_left) d e, arr_id_cmp]; rotate_left; exact Eq.refl l.src; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_id l.src) h) (Eq.symm h), Eq.trans (tgt_id l.src) h⟩; exact Eq.trans (congrArg (fun x => x.quot U) h) (Eq.symm (Eq.trans (src_quot l d) (congrArg (fun x => x.quot U) h))); try with_reducible rfl))
section
variable [C.Ab] [D.Ab] {L H : C.Cut}

def cell (l : F.Link) (L H : C.Cut) : F.Link :=
  (l.sub H).quot ((l.src.incl H).comap L)

@[simp] theorem src_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).src = l.src.cell L H := by
  unfold Ob.cell at *
  (focus (rewrite [cell, src_quot, src_sub]; rotate_left; exact d; exact Eq.mpr (congrArg (fun x => F.1 (x.quot ((l.src.incl H).comap L))) (src_sub l d)) e; try with_reducible rfl))

@[simp] theorem tgt_cell (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.cell L H).tgt = l.tgt.cell (l.cut L) (l.cut H) := by
  unfold Ob.cell at *
  (focus (rewrite [cell, tgt_quot, tgt_sub, cut_comap _ l, arr_incl]; rotate_left; exact d; exact on_iff.mpr ⟨Eq.trans (src_incl l.src H) (Eq.symm (src_sub l d)), tgt_incl l.src H⟩; exact d; exact Eq.mpr (congrArg (fun x => F.1 (x.quot ((l.src.incl H).comap L))) (src_sub l d)) e; try with_reducible rfl))

theorem arr_cls (l : F.Link)
    (d : F.Dom (l.src.sub H)) (e : F.Dom (l.src.cell L H)) :
    (l.sub H).arr (l.cell L H) (l.src.cls L H) = l.tgt.cls (l.cut L) (l.cut H) := by
  unfold Ob.cell at e
  (focus (rewrite [cell, cls, arr_proj_of, tgt_sub, cut_comap _ l, arr_incl, cls]; rotate_left; exact d; exact on_iff.mpr ⟨Eq.trans (src_incl l.src H) (Eq.symm (src_sub l d)), tgt_incl l.src H⟩; exact d; exact Eq.symm (src_sub l d); exact e; try with_reducible rfl))
end
end Link
variable [F.PP]
section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_incl (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.arr (X.incl U) = (F.ob X).incl (F.cut U) := StrictSub.incl X U d e u

theorem ob_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.ob (X.sub U) = (F.ob X).sub (F.cut U) := by
  simpa using congrArg Arr.src (F.arr_incl d e u)

theorem link_sub (d : F.Dom X) (e : F.Dom (X.sub U)) (u : U ≤ X.full) :
    F.link (X.sub U) = (F.link X).sub U := by
  apply Link.eq_sub (by exact Eq.trans (src_link F e) (Eq.symm (congrArg (fun x => x.sub U) (src_link F d))))
  (focus (rewrite [src_link, link_arr, arr_incl, tgt_link, link_cut]; rotate_left; exact d; exact u; exact d; exact d; exact e; exact u; exact on_iff.mpr ⟨src_incl X U, tgt_incl X U⟩; exact e; exact d; exact d; try with_reducible rfl))

instance (G : D.Map E) [E.Reg] [G.PP] [G.StrictSub] :
    (G.comp F).StrictSub where
  incl _ _ d e u := by
    have s := e.2
    (focus (rewrite [ob_sub] at s; rotate_left; (expose_names; exact ((comp_dom G F x).mp d).left); (expose_names; exact ((comp_dom G F (x.sub x_1)).mp e).left); exact u; try with_reducible rfl))
    (focus (rewrite [comp_arr, F.arr_incl, G.arr_incl, comp_ob, comp_cut]; rotate_left; (expose_names; exact ((comp_dom G F x).mp d).right); exact s; (expose_names; exact cut_le_full F ((comp_dom G F x).mp d).left u); (expose_names; exact ((comp_dom G F x).mp d).left); (expose_names; exact ((comp_dom G F (x.sub x_1)).mp e).left); exact u; try with_reducible rfl))
end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Reg] :
    (inclusion P).StrictSub where
  incl _ _ _ _ _ := rfl
section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_proj (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.arr (X.proj U) = (F.ob X).proj (F.cut U) := StrictQuot.proj X U d e u

theorem ob_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.ob (X.quot U) = (F.ob X).quot (F.cut U) := by
  simpa using congrArg Arr.tgt (F.arr_proj d e u)

theorem link_quot (d : F.Dom X) (e : F.Dom (X.quot U)) (u : U ≤ X.full) :
    F.link (X.quot U) = (F.link X).quot U := by
  apply Link.eq_quot (by exact Eq.trans (src_link F e) (Eq.symm (congrArg (fun x => x.quot U) (src_link F d))))
  (focus (rewrite [src_link, link_arr, arr_proj, tgt_link, link_cut]; rotate_left; exact d; exact u; exact d; exact d; exact e; exact u; exact on_iff.mpr ⟨src_proj X U, tgt_proj X U⟩; exact d; exact e; exact d; try with_reducible rfl))

instance (G : D.Map E) [E.Coker] [G.PP] [G.StrictQuot] :
    (G.comp F).StrictQuot where
  proj _ _ d e u := by
    have s := e.2
    (focus (rewrite [ob_quot] at s; rotate_left; (expose_names; exact ((comp_dom G F x).mp d).left); (expose_names; exact ((comp_dom G F (x.quot x_1)).mp e).left); exact u; try with_reducible rfl))
    (focus (rewrite [comp_arr, F.arr_proj, G.arr_proj, comp_ob, comp_cut]; rotate_left; (expose_names; exact ((comp_dom G F x).mp d).right); exact s; (expose_names; exact cut_le_full F ((comp_dom G F x).mp d).left u); (expose_names; exact ((comp_dom G F x).mp d).left); (expose_names; exact ((comp_dom G F (x.quot x_1)).mp e).left); exact u; try with_reducible rfl))
end

instance (P : C.Ob → Prop) [AdditiveDomain P] [C.Coker] :
    (inclusion P).StrictQuot where
  proj _ _ _ _ _ := rfl

theorem arr_subMap [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.sub U)) (t : F.Dom (f.tgt.sub V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) := by
  symm
  apply subMap_eq (by exact Eq.trans (Eq.trans (F.tgt_arr (f.subMap U V)) (Eq.trans (congrArg (fun x => F.5 x) (tgt_subMap f U V)) (ob_sub F e t v))) (Eq.symm (congrArg (fun x => x.sub (F.cut V)) (F.tgt_arr f))))
  (focus (rewrite [Sheet.Map.tgt_arr, Sheet.Map.src_arr, ← arr_incl, ← arr_incl, ← arr_comp, ← arr_comp, incl_subMap]; rotate_left; exact h; exact tgt_incl f.src U; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl f.src U)) s; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl f.src U)) d; exact e; exact Eq.trans (tgt_subMap f U V) (Eq.symm (src_incl f.tgt V)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_subMap f U V)) s; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_subMap f U V)) t; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl f.tgt V)) e; exact d; exact s; exact u; exact e; exact t; exact v; try with_reducible rfl))

theorem arr_quotMap [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V)
    (d : F.Dom f.src) (e : F.Dom f.tgt) (s : F.Dom (f.src.quot U)) (t : F.Dom (f.tgt.quot V))
    (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) := by
  symm
  apply quotMap_eq (by exact Eq.trans (Eq.trans (F.src_arr (f.quotMap U V)) (Eq.trans (congrArg (fun x => F.5 x) (src_quotMap f U V)) (ob_quot F d s u))) (Eq.symm (congrArg (fun x => x.quot (F.cut U)) (F.src_arr f))))
  (focus (rewrite [Sheet.Map.src_arr, Sheet.Map.tgt_arr, ← arr_proj, ← arr_proj, ← arr_comp, ← arr_comp, quotMap_proj]; rotate_left; exact h; exact Eq.symm (src_proj f.tgt V); exact d; exact e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj f.tgt V)) t; exact Eq.trans (tgt_proj f.src U) (Eq.symm (src_quotMap f U V)); exact Eq.mpr (congrArg (fun x => F.1 x) (src_proj f.src U)) d; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_proj f.src U)) s; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_quotMap f U V)) t; exact e; exact t; exact v; exact d; exact s; exact u; try with_reducible rfl))
section
variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_cls (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) := by
  unfold Ob.cell at k
  (focus (rewrite [cls, arr_proj, ob_sub, cut_comap, arr_incl, cls]; rotate_left; exact d; exact e; exact v; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X V)) e; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X V)) d; exact le_trans u (Eq.mpr (congrArg (fun x => X.full ≤ x.full) (tgt_incl X V)) (le_refl X.full)); exact d; exact e; exact v; exact e; exact k; exact le_trans (comap_le_full (X.incl V) U) (Eq.mpr (congrArg (fun x => x.full ≤ (X.sub V).full) (src_incl X V)) (le_refl (X.sub V).full)); try with_reducible rfl))

theorem ob_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) := by
  simpa using congrArg Arr.tgt (F.arr_cls d e k u v)

theorem link_cell (d : F.Dom X) (e : F.Dom (X.sub V)) (k : F.Dom (X.cell U V))
    (v : V ≤ X.full) :
    F.link (X.cell U V) = (F.link X).cell U V := by
  unfold Ob.cell at k
  (focus (rewrite [Ob.cell, link_quot, link_sub, Link.cell, src_link]; rotate_left; exact d; exact d; exact e; exact v; exact e; exact k; exact le_trans (comap_le_full (X.incl V) U) (Eq.mpr (congrArg (fun x => x.full ≤ (X.sub V).full) (src_incl X V)) (le_refl (X.sub V).full)); try with_reducible rfl))
end
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end
end

-- Cat.Maps.TotalSub.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Map
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
variable {C D : Sheet} (F : C.Map D) [F.Total]
variable {X : C.Ob} {U V : C.Cut} {f i : C.Arr}

theorem arr_intoT [F.MidExact] (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    F.arr (f.into i) = (F.arr f).into (F.arr i) :=
  F.arr_into m t h (F.dom_all _) (F.dom_all _) (F.dom_all _)

theorem arr_outOfT [F.MidExact] (m : i.Epi) (s : f.src = i.src) (h : i.ker ≤ f.ker) :
    F.arr (f.outOf i) = (F.arr f).outOf (F.arr i) :=
  F.arr_outOf m s h (F.dom_all _) (F.dom_all _) (F.dom_all _)
variable [F.PP]
section
variable [C.Reg] [D.Reg] [F.StrictSub]

theorem arr_inclT (u : U ≤ X.full) : F.arr (X.incl U) = (F.ob X).incl (F.cut U) :=
  F.arr_incl (F.dom_all _) (F.dom_all _) u

theorem ob_subT (u : U ≤ X.full) : F.ob (X.sub U) = (F.ob X).sub (F.cut U) :=
  F.ob_sub (F.dom_all _) (F.dom_all _) u

theorem link_subT (u : U ≤ X.full) : F.link (X.sub U) = (F.link X).sub U :=
  F.link_sub (F.dom_all _) (F.dom_all _) u
end
section
variable [C.Coker] [D.Coker] [F.StrictQuot]

theorem arr_projT (u : U ≤ X.full) : F.arr (X.proj U) = (F.ob X).proj (F.cut U) :=
  F.arr_proj (F.dom_all _) (F.dom_all _) u

theorem ob_quotT (u : U ≤ X.full) : F.ob (X.quot U) = (F.ob X).quot (F.cut U) :=
  F.ob_quot (F.dom_all _) (F.dom_all _) u

theorem link_quotT (u : U ≤ X.full) : F.link (X.quot U) = (F.link X).quot U :=
  F.link_quot (F.dom_all _) (F.dom_all _) u
end

theorem arr_subMapT [C.Reg] [D.Reg] [F.StrictSub] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.subMap U V) = (F.arr f).subMap (F.cut U) (F.cut V) :=
  F.arr_subMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem arr_quotMapT [C.Coker] [D.Coker] [F.StrictQuot] (h : f.map U ≤ V) (u : U ≤ f.src.full) (v : V ≤ f.tgt.full) :
    F.arr (f.quotMap U V) = (F.arr f).quotMap (F.cut U) (F.cut V) :=
  F.arr_quotMap h (F.dom_all _) (F.dom_all _) (F.dom_all _) (F.dom_all _) u v
variable [C.Ab] [D.Ab] [F.StrictSub] [F.StrictQuot]

theorem arr_clsT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.arr (X.cls U V) = (F.ob X).cls (F.cut U) (F.cut V) :=
  F.arr_cls (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem ob_cellT (u : U ≤ X.full) (v : V ≤ X.full) :
    F.ob (X.cell U V) = (F.ob X).cell (F.cut U) (F.cut V) :=
  F.ob_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) u v

theorem link_cellT (U : C.Cut) (v : V ≤ X.full) : F.link (X.cell U V) = (F.link X).cell U V :=
  F.link_cell (F.dom_all _) (F.dom_all _) (F.dom_all _) v
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Map
end
end

-- Cat.Maps.TensorComp.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Map
open Conjectures.Bsd.SeedC03.Sheet.Map.Link
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob
variable {C D E : Sheet} [C.Tensor] [D.Tensor] [E.Tensor]

class TensorDomain (P : C.Ob → Prop) : Prop where
  one : P 1
  mul {X Y} : P X → P Y → P (X * Y)

instance : TensorDomain (C := C) (fun _ => True) := ⟨trivial, fun _ _ => trivial⟩

instance (F : C.Map D) [F.Sym] : TensorDomain F.Dom := ⟨F.dom_one, F.dom_mul⟩
namespace Map
section
variable (P : C.Ob → Prop) [AdditiveDomain P] [TensorDomain P]

instance : (inclusion P).Sym where
  dom_one := TensorDomain.one (P := P)
  dom_mul := TensorDomain.mul (P := P)
  unit := 1
  split X Y := (X * Y).id
  unit_on := by exact on_iff.mpr ⟨Eq.trans src_one (Eq.symm (inclusion_ob P 1)), tgt_one⟩
  split_on _ _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (src_id (x * x_1)) (Eq.symm (inclusion_ob P (x * x_1))), Eq.trans (tgt_id (x * x_1)) (Eq.symm (Eq.trans (congrArg (fun x => x * (inclusion P).ob x_1) (inclusion_ob P x)) (congrArg (fun x_2 => x * x_2) (inclusion_ob P x_1))))⟩)
  unit_iso := by exact iso_one
  split_iso _ _ _ _ := by (expose_names; exact iso_id (x * x_1))
  split_one_mul _ _ := by simp
  split_mul_one _ _ := by simp
  split_assoc _ _ _ _ _ _ := by simp [← id_mul, mul_assoc]
  natural _ _ _ _ _ _ := by simp
  swap _ _ _ _ := by simp

@[simp] theorem inclusion_unit : (inclusion P).unit = 1 := rfl

@[simp] theorem inclusion_split (X Y) : (inclusion P).split X Y = (X * Y).id := rfl

instance : (inclusion P).StrictMul where
  unit_one := rfl
  split_id _ _ _ _ := rfl

omit [TensorDomain P] in
instance [C.Tag] : (inclusion P).StrictTag where
  enter _ _ _ := rfl

instance [C.Tag] [C.Ab] : (inclusion P).Strict where

instance [C.Rectangle] : (inclusion P).Rect where
  split_cut _ _ _ _ _ _ _ _ := by
    simp only [inclusion_split, inclusion_cut]
    (focus (rewrite [map_id, inf_eq_left.mpr]; rotate_left; (expose_names; exact Cut.mul_le_full h_2 h_3); try with_reducible rfl))
end
variable {X Y : C.Ob}
section
variable (G : D.Map E) (F : C.Map D) [F.Sym] [G.Sym]

private theorem dom_ob_one : G.Dom (F.ob 1) := by
  simpa using (G.dom_iso_iff F.iso_unit).mpr (by exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_unit F)) (dom_one G))

private theorem dom_ob_mul (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    G.Dom (F.ob (X * Y)) := by
  simpa using (G.dom_iso_iff (F.iso_split d.1 e.1)).mpr (by exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F X Y)) (dom_mul G ((comp_dom G F X).mp d).right ((comp_dom G F Y).mp e).right))

private theorem unit_link :
    (Sheet.Arr.comp G.unit (G.arr F.unit)) = (G.link (F.ob 1)).arr 1 F.unit := by
  symm
  apply Link.arr_eq _ _ (by exact Eq.trans (src_unit F) (Eq.symm (src_link G (dom_ob_one G F)))) (by exact Eq.trans (Eq.trans (src_comp G.unit (G.arr F.unit)) (Eq.trans (G.src_arr F.unit) (congrArg (fun x => G.5 x) (src_unit F)))) (Eq.symm (tgt_link G (dom_ob_one G F))))
  (focus (rewrite [iso_link, comp_id, Link.iso_one]; rotate_left; exact Eq.trans (src_comp G.unit (G.arr F.unit)) (Eq.trans (G.src_arr F.unit) (congrArg (fun x => G.5 x) (src_unit F))); exact dom_ob_one G F; try with_reducible rfl))

private theorem split_link (d : (G.comp F).Dom X) (e : (G.comp F).Dom Y) :
    (Sheet.Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) =
    (G.link (F.ob (X * Y))).arr (G.link (F.ob X) * G.link (F.ob Y)) (F.split X Y) := by
  symm
  apply Link.arr_eq _ _ (by exact Eq.trans (src_split F X Y) (Eq.symm (src_link G (dom_ob_mul G F ((comp_dom G F X).mpr ⟨((comp_dom G F X).mp d).left, ((comp_dom G F X).mp d).right⟩) ((comp_dom G F Y).mpr ⟨((comp_dom G F Y).mp e).left, ((comp_dom G F Y).mp e).right⟩))))) (by exact Eq.trans (Eq.trans (src_comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) (Eq.trans (G.src_arr (F.split X Y)) (congrArg (fun x => G.5 x) (src_split F X Y)))) (Eq.symm (tgt_link G (dom_ob_mul G F ((comp_dom G F X).mpr ⟨((comp_dom G F X).mp d).left, ((comp_dom G F X).mp d).right⟩) ((comp_dom G F Y).mpr ⟨((comp_dom G F Y).mp e).left, ((comp_dom G F Y).mp e).right⟩)))))
  (focus (rewrite [iso_link, comp_id, iso_mul_link]; rotate_left; exact ((comp_dom G F X).mp d).right; exact ((comp_dom G F Y).mp e).right; exact Eq.trans (src_comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) (Eq.trans (G.src_arr (F.split X Y)) (congrArg (fun x => G.5 x) (src_split F X Y))); exact dom_ob_mul G F ((comp_dom G F X).mpr ⟨((comp_dom G F X).mp d).left, ((comp_dom G F X).mp d).right⟩) ((comp_dom G F Y).mpr ⟨((comp_dom G F Y).mp e).left, ((comp_dom G F Y).mp e).right⟩); try with_reducible rfl))

omit [C.Tensor] [D.Tensor] [E.Tensor] [F.Sym] [G.Sym] in
private theorem comp_id_link_aux (d : (G.comp F).Dom X) :
    ((G.comp F).ob X).id = (G.link (F.ob X)).arr (G.link (F.ob X)) (F.ob X).id := by
  (focus (rewrite [Link.arr_id_of, tgt_link, comp_ob]; rotate_left; exact ((comp_dom G F X).mp d).right; exact Eq.symm (src_link G ((comp_dom G F X).mp d).right); try with_reducible rfl))

instance : (G.comp F).Sym where
  dom_one := by exact (comp_dom G F 1).mpr ⟨dom_one F, dom_ob_one G F⟩
  dom_mul _ _ := by (expose_names; exact (comp_dom G F (X_1 * Y_1)).mpr ⟨dom_mul F ((comp_dom G F X_1).mp h).left ((comp_dom G F Y_1).mp h_1).left, dom_ob_mul G F ((comp_dom G F X_1).mpr ⟨((comp_dom G F X_1).mp h).left, ((comp_dom G F X_1).mp h).right⟩) ((comp_dom G F Y_1).mpr ⟨((comp_dom G F Y_1).mp h_1).left, ((comp_dom G F Y_1).mp h_1).right⟩)⟩)
  unit := (Sheet.Arr.comp G.unit (G.arr F.unit))
  split X Y := (Sheet.Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y)))
  unit_on := by exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp G.unit (G.arr F.unit)) (Eq.trans (G.src_arr F.unit) (congrArg (fun x => G.5 x) (src_unit F)))) (Eq.symm (comp_ob G F 1)), Eq.trans (tgt_comp G.unit (G.arr F.unit)) (tgt_unit G)⟩
  split_on _ _ := by (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (G.split (F.ob x) (F.ob x_1)) (G.arr (F.split x x_1))) (Eq.trans (G.src_arr (F.split x x_1)) (congrArg (fun x => G.5 x) (src_split F x x_1)))) (Eq.symm (comp_ob G F (x * x_1))), Eq.trans (Eq.trans (tgt_comp (G.split (F.ob x) (F.ob x_1)) (G.arr (F.split x x_1))) (tgt_split G (F.ob x) (F.ob x_1))) (Eq.symm (Eq.trans (congrArg (fun x => x * (comp G F).ob x_1) (comp_ob G F x)) (congrArg (fun x_2 => G.ob (F.ob x) * x_2) (comp_ob G F x_1))))⟩)
  unit_iso := by exact Iso.comp (iso_unit G) (iso_arr G (iso_unit F) (Eq.mpr (congrArg (fun x => G.1 x) (src_unit F)) (dom_ob_one G F))) (Eq.trans (Eq.trans (G.tgt_arr F.unit) (congrArg (fun x => G.5 x) (tgt_unit F))) (Eq.symm (src_unit G)))
  split_iso _ _ _ _ := by (expose_names; exact Iso.comp (iso_split G ((comp_dom G F x).mp h).right ((comp_dom G F x_1).mp h_1).right) (iso_arr G (iso_split F ((comp_dom G F x).mp h).left ((comp_dom G F x_1).mp h_1).left) (Eq.mpr (congrArg (fun x => G.1 x) (src_split F x x_1)) (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩)))) (Eq.trans (Eq.trans (G.tgt_arr (F.split x x_1)) (congrArg (fun x => G.5 x) (tgt_split F x x_1))) (Eq.symm (src_split G (F.ob x) (F.ob x_1)))))
  split_one_mul _ _ := by
    (focus (rewrite [unit_link, comp_id_link_aux, ← Link.arr_mul, split_link, ← Link.arr_comp,
      split_one_mul, one_mul, one_mul]; rotate_left; (expose_names; exact ((comp_dom G F x).mp h).left); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_split F 1 x) (congrArg (fun x => F.5 x) (one_mul x))) (Eq.symm (Eq.trans (src_link G (dom_ob_mul G F ((comp_dom G F 1).mpr ⟨dom_one F, dom_ob_one G F⟩) ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩))) (congrArg (fun x => F.5 x) (one_mul x)))), Eq.trans (tgt_split F 1 x) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob 1)) (link G (F.ob x))) (Eq.trans (congrArg (fun x_1 => x_1 * (link G (F.ob x)).src) (src_link G (dom_ob_one G F))) (congrArg (fun x => F.ob 1 * x) (src_link G ((comp_dom G F x).mp h).right)))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul F.unit (F.ob x).id) (Eq.trans (congrArg (fun x_1 => x_1 * (F.ob x).id.src) (src_unit F)) (congrArg (fun x => F.ob 1 * x) (src_id (F.ob x))))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob 1)) (link G (F.ob x))) (Eq.trans (congrArg (fun x_1 => x_1 * (link G (F.ob x)).src) (src_link G (dom_ob_one G F))) (congrArg (fun x => F.ob 1 * x) (src_link G ((comp_dom G F x).mp h).right))))), Eq.trans (Eq.trans (tgt_mul F.unit (F.ob x).id) (Eq.trans (Eq.trans (congrArg (fun x_1 => x_1 * (F.ob x).id.tgt) (tgt_unit F)) (congrArg (fun x => 1 * x) (tgt_id (F.ob x)))) (one_mul (F.ob x)))) (Eq.symm (Eq.trans (Link.src_mul 1 (link G (F.ob x))) (Eq.trans (Eq.trans (congrArg (fun x_1 => x_1 * (link G (F.ob x)).src) (Link.src_one G)) (congrArg (fun x => 1 * x) (src_link G ((comp_dom G F x).mp h).right))) (one_mul (F.ob x)))))⟩); exact (comp_dom G F 1).mpr ⟨dom_one F, dom_ob_one G F⟩; (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); exact on_iff.mpr ⟨Eq.trans (src_unit F) (Eq.symm (src_link G (dom_ob_one G F))), Eq.trans (tgt_unit F) (Eq.symm (Link.src_one G))⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (src_id (F.ob x)) (Eq.symm (src_link G ((comp_dom G F x).mp h).right)), Eq.trans (tgt_id (F.ob x)) (Eq.symm (src_link G ((comp_dom G F x).mp h).right))⟩); (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); try with_reducible rfl))
  split_mul_one _ _ := by
    (focus (rewrite [unit_link, comp_id_link_aux, ← Link.arr_mul, split_link, ← Link.arr_comp,
      split_mul_one, mul_one, mul_one]; rotate_left; (expose_names; exact ((comp_dom G F x).mp h).left); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_split F x 1) (congrArg (fun x => F.5 x) (mul_one x))) (Eq.symm (Eq.trans (src_link G (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F 1).mpr ⟨dom_one F, dom_ob_one G F⟩))) (congrArg (fun x => F.5 x) (mul_one x)))), Eq.trans (tgt_split F x 1) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob 1))) (Eq.trans (congrArg (fun x => x * (link G (F.ob 1)).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_1 => F.ob x * x_1) (src_link G (dom_ob_one G F))))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (F.ob x).id F.unit) (Eq.trans (congrArg (fun x => x * F.unit.src) (src_id (F.ob x))) (congrArg (fun x_1 => F.ob x * x_1) (src_unit F)))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob 1))) (Eq.trans (congrArg (fun x => x * (link G (F.ob 1)).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_1 => F.ob x * x_1) (src_link G (dom_ob_one G F)))))), Eq.trans (Eq.trans (tgt_mul (F.ob x).id F.unit) (Eq.trans (Eq.trans (congrArg (fun x => x * F.unit.tgt) (tgt_id (F.ob x))) (congrArg (fun x_1 => F.ob x * x_1) (tgt_unit F))) (mul_one (F.ob x)))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) 1) (Eq.trans (Eq.trans (congrArg (fun x => x * Link.src 1) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_1 => F.ob x * x_1) (Link.src_one G))) (mul_one (F.ob x)))))⟩); (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); exact (comp_dom G F 1).mpr ⟨dom_one F, dom_ob_one G F⟩; (expose_names; exact on_iff.mpr ⟨Eq.trans (src_id (F.ob x)) (Eq.symm (src_link G ((comp_dom G F x).mp h).right)), Eq.trans (tgt_id (F.ob x)) (Eq.symm (src_link G ((comp_dom G F x).mp h).right))⟩); exact on_iff.mpr ⟨Eq.trans (src_unit F) (Eq.symm (src_link G (dom_ob_one G F))), Eq.trans (tgt_unit F) (Eq.symm (Link.src_one G))⟩; (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); try with_reducible rfl))
  split_assoc _ _ _ _ _ _ := by
    (focus (rewrite [split_link, split_link, split_link, split_link, comp_id_link_aux, comp_id_link_aux,
      ← Link.arr_mul, ← Link.arr_mul, ← Link.arr_comp, ← Link.arr_comp,
      split_assoc, mul_assoc, mul_assoc]; rotate_left; (expose_names; exact ((comp_dom G F x).mp h).left); (expose_names; exact ((comp_dom G F x_1).mp h_1).left); (expose_names; exact ((comp_dom G F x_2).mp h_2).left); (expose_names; exact on_iff.mpr ⟨Eq.trans (src_split F x (x_1 * x_2)) (Eq.symm (src_link G (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F (x_1 * x_2)).mpr ⟨dom_mul F ((comp_dom G F x_1).mp h_1).left ((comp_dom G F x_2).mp h_2).left, dom_ob_mul G F ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩) ((comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩)⟩)))), Eq.trans (tgt_split F x (x_1 * x_2)) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob (x_1 * x_2)))) (Eq.trans (congrArg (fun x => x * (link G (F.ob (x_1 * x_2))).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_3 => F.ob x * x_3) (src_link G (dom_ob_mul G F ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩) ((comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩)))))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (F.ob x).id (F.split x_1 x_2)) (Eq.trans (congrArg (fun x => x * (F.split x_1 x_2).src) (src_id (F.ob x))) (congrArg (fun x_3 => F.ob x * x_3) (src_split F x_1 x_2)))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob (x_1 * x_2)))) (Eq.trans (congrArg (fun x => x * (link G (F.ob (x_1 * x_2))).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_3 => F.ob x * x_3) (src_link G (dom_ob_mul G F ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩) ((comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩))))))), Eq.trans (Eq.trans (tgt_mul (F.ob x).id (F.split x_1 x_2)) (Eq.trans (congrArg (fun x => x * (F.split x_1 x_2).tgt) (tgt_id (F.ob x))) (congrArg (fun x_3 => F.ob x * x_3) (tgt_split F x_1 x_2)))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob x_1) * link G (F.ob x_2))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_1) * link G (F.ob x_2)).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_3 => F.ob x * x_3) (Eq.trans (Link.src_mul (link G (F.ob x_1)) (link G (F.ob x_2))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_2)).src) (src_link G ((comp_dom G F x_1).mp h_1).right)) (congrArg (fun x => F.ob x_1 * x) (src_link G ((comp_dom G F x_2).mp h_2).right))))))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_split F (x * x_1) x_2) (congrArg (fun x => F.5 x) (mul_assoc x x_1 x_2))) (Eq.symm (Eq.trans (src_link G (dom_ob_mul G F ((comp_dom G F (x * x_1)).mpr ⟨dom_mul F ((comp_dom G F x).mp h).left ((comp_dom G F x_1).mp h_1).left, dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩)⟩) ((comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩))) (congrArg (fun x => F.5 x) (mul_assoc x x_1 x_2)))), Eq.trans (tgt_split F (x * x_1) x_2) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob (x * x_1))) (link G (F.ob x_2))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_2)).src) (src_link G (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩)))) (congrArg (fun x_3 => F.ob (x * x_1) * x_3) (src_link G ((comp_dom G F x_2).mp h_2).right)))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (Eq.trans (src_mul (F.split x x_1) (F.ob x_2).id) (Eq.trans (congrArg (fun x => x * (F.ob x_2).id.src) (src_split F x x_1)) (congrArg (fun x_3 => F.ob (x * x_1) * x_3) (src_id (F.ob x_2))))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob (x * x_1))) (link G (F.ob x_2))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_2)).src) (src_link G (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩)))) (congrArg (fun x_3 => F.ob (x * x_1) * x_3) (src_link G ((comp_dom G F x_2).mp h_2).right))))), Eq.trans (Eq.trans (tgt_mul (F.split x x_1) (F.ob x_2).id) (Eq.trans (Eq.trans (congrArg (fun x => x * (F.ob x_2).id.tgt) (tgt_split F x x_1)) (congrArg (fun x_3 => F.ob x * F.ob x_1 * x_3) (tgt_id (F.ob x_2)))) (mul_assoc (F.ob x) (F.ob x_1) (F.ob x_2)))) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x) * link G (F.ob x_1)) (link G (F.ob x_2))) (Eq.trans (Eq.trans (congrArg (fun x => x * (link G (F.ob x_2)).src) (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob x_1))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_1)).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_3 => F.ob x * x_3) (src_link G ((comp_dom G F x_1).mp h_1).right))))) (congrArg (fun x_3 => F.ob x * F.ob x_1 * x_3) (src_link G ((comp_dom G F x_2).mp h_2).right))) (mul_assoc (F.ob x) (F.ob x_1) (F.ob x_2)))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (src_id (F.ob x)) (Eq.symm (src_link G ((comp_dom G F x).mp h).right)), Eq.trans (tgt_id (F.ob x)) (Eq.symm (src_link G ((comp_dom G F x).mp h).right))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (src_split F x_1 x_2) (Eq.symm (src_link G (dom_ob_mul G F ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩) ((comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩)))), Eq.trans (tgt_split F x_1 x_2) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x_1)) (link G (F.ob x_2))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_2)).src) (src_link G ((comp_dom G F x_1).mp h_1).right)) (congrArg (fun x => F.ob x_1 * x) (src_link G ((comp_dom G F x_2).mp h_2).right)))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (src_split F x x_1) (Eq.symm (src_link G (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩)))), Eq.trans (tgt_split F x x_1) (Eq.symm (Eq.trans (Link.src_mul (link G (F.ob x)) (link G (F.ob x_1))) (Eq.trans (congrArg (fun x => x * (link G (F.ob x_1)).src) (src_link G ((comp_dom G F x).mp h).right)) (congrArg (fun x_3 => F.ob x * x_3) (src_link G ((comp_dom G F x_1).mp h_1).right)))))⟩); (expose_names; exact on_iff.mpr ⟨Eq.trans (src_id (F.ob x_2)) (Eq.symm (src_link G ((comp_dom G F x_2).mp h_2).right)), Eq.trans (tgt_id (F.ob x_2)) (Eq.symm (src_link G ((comp_dom G F x_2).mp h_2).right))⟩); (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); (expose_names; exact (comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩); (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); (expose_names; exact (comp_dom G F (x_1 * x_2)).mpr ⟨dom_mul F ((comp_dom G F x_1).mp h_1).left ((comp_dom G F x_2).mp h_2).left, dom_ob_mul G F ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩) ((comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩)⟩); (expose_names; exact (comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩); (expose_names; exact (comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩); (expose_names; exact (comp_dom G F (x * x_1)).mpr ⟨dom_mul F ((comp_dom G F x).mp h).left ((comp_dom G F x_1).mp h_1).left, dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩)⟩); (expose_names; exact (comp_dom G F x_2).mpr ⟨((comp_dom G F x_2).mp h_2).left, ((comp_dom G F x_2).mp h_2).right⟩); (expose_names; exact (comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩); (expose_names; exact (comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩); try with_reducible rfl))
  natural _ _ _ _ _ _ := by
    (focus (rewrite [comp_arr, comp_arr, comp_arr, ← comp_assoc, G.split_nat_src, Sheet.Map.tgt_arr, Sheet.Map.tgt_arr,
      comp_assoc, comp_assoc, ← G.arr_comp, ← G.arr_comp, F.split_nat]; rotate_left; (expose_names; exact ((comp_dom G F x.src).mp h).left); (expose_names; exact ((comp_dom G F x.tgt).mp h_1).left); (expose_names; exact ((comp_dom G F x_1.src).mp h_2).left); (expose_names; exact ((comp_dom G F x_1.tgt).mp h_3).left); (expose_names; exact Eq.trans (Eq.trans (F.tgt_arr (x * x_1)) (congrArg (fun x => F.5 x) (tgt_mul x x_1))) (Eq.symm (src_split F x.tgt x_1.tgt))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.src_arr (x * x_1)) (congrArg (fun x => F.5 x) (src_mul x x_1)))) (dom_ob_mul G F ((comp_dom G F x.src).mpr ⟨((comp_dom G F x.src).mp h).left, ((comp_dom G F x.src).mp h).right⟩) ((comp_dom G F x_1.src).mpr ⟨((comp_dom G F x_1.src).mp h_2).left, ((comp_dom G F x_1.src).mp h_2).right⟩))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.tgt_arr (x * x_1)) (congrArg (fun x => F.5 x) (tgt_mul x x_1)))) (dom_ob_mul G F ((comp_dom G F x.tgt).mpr ⟨((comp_dom G F x.tgt).mp h_1).left, ((comp_dom G F x.tgt).mp h_1).right⟩) ((comp_dom G F x_1.tgt).mpr ⟨((comp_dom G F x_1.tgt).mp h_3).left, ((comp_dom G F x_1.tgt).mp h_3).right⟩))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F x.tgt x_1.tgt)) (dom_mul G ((comp_dom G F x.tgt).mp h_1).right ((comp_dom G F x_1.tgt).mp h_3).right)); (expose_names; exact Eq.trans (tgt_split F x.src x_1.src) (Eq.symm (Eq.trans (src_mul (F.arr x) (F.arr x_1)) (Eq.trans (congrArg (fun x => x * (F.arr x_1).src) (F.src_arr x)) (congrArg (fun x_2 => F.ob x.src * x_2) (F.src_arr x_1)))))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F x.src x_1.src)) (dom_ob_mul G F ((comp_dom G F x.src).mpr ⟨((comp_dom G F x.src).mp h).left, ((comp_dom G F x.src).mp h).right⟩) ((comp_dom G F x_1.src).mpr ⟨((comp_dom G F x_1.src).mp h_2).left, ((comp_dom G F x_1.src).mp h_2).right⟩))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F x.src x_1.src)) (dom_mul G ((comp_dom G F x.src).mp h).right ((comp_dom G F x_1.src).mp h_2).right)); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (tgt_mul (F.arr x) (F.arr x_1)) (Eq.trans (congrArg (fun x => x * (F.arr x_1).tgt) (F.tgt_arr x)) (congrArg (fun x_2 => F.ob x.tgt * x_2) (F.tgt_arr x_1))))) (dom_mul G ((comp_dom G F x.tgt).mp h_1).right ((comp_dom G F x_1.tgt).mp h_3).right)); (expose_names; exact F.src_arr x); (expose_names; exact F.src_arr x_1); (expose_names; exact ((comp_dom G F x.src).mp h).right); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr x)) ((comp_dom G F x.tgt).mp h_1).right); (expose_names; exact ((comp_dom G F x_1.src).mp h_2).right); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (F.tgt_arr x_1)) ((comp_dom G F x_1.tgt).mp h_3).right); try with_reducible rfl))
  swap _ _ _ _ := by
    (focus (rewrite [comp_ob, comp_ob, comp_arr, ← comp_assoc, G.split_swap, comp_assoc, comp_assoc,
      ← G.arr_comp, ← G.arr_comp, F.split_swap]; rotate_left; (expose_names; exact ((comp_dom G F x).mp h).left); (expose_names; exact ((comp_dom G F x_1).mp h_1).left); (expose_names; exact Eq.trans (Eq.trans (F.tgt_arr (x.swap x_1)) (congrArg (fun x => F.5 x) (tgt_swap x x_1))) (Eq.symm (src_split F x_1 x))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.src_arr (x.swap x_1)) (congrArg (fun x => F.5 x) (src_swap x x_1)))) (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (Eq.trans (F.tgt_arr (x.swap x_1)) (congrArg (fun x => F.5 x) (tgt_swap x x_1)))) (dom_ob_mul G F ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩) ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F x_1 x)) (dom_mul G ((comp_dom G F x_1).mp h_1).right ((comp_dom G F x).mp h).right)); (expose_names; exact Eq.trans (tgt_split F x x_1) (Eq.symm (src_swap (F.ob x) (F.ob x_1)))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F x x_1)) (dom_ob_mul G F ((comp_dom G F x).mpr ⟨((comp_dom G F x).mp h).left, ((comp_dom G F x).mp h).right⟩) ((comp_dom G F x_1).mpr ⟨((comp_dom G F x_1).mp h_1).left, ((comp_dom G F x_1).mp h_1).right⟩))); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F x x_1)) (dom_mul G ((comp_dom G F x).mp h).right ((comp_dom G F x_1).mp h_1).right)); (expose_names; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_swap (F.ob x) (F.ob x_1))) (dom_mul G ((comp_dom G F x_1).mp h_1).right ((comp_dom G F x).mp h).right)); (expose_names; exact ((comp_dom G F x).mp h).right); (expose_names; exact ((comp_dom G F x_1).mp h_1).right); try with_reducible rfl))

theorem comp_unit : (G.comp F).unit = (Sheet.Arr.comp G.unit (G.arr F.unit)) := rfl

theorem comp_split (X Y) :
    (G.comp F).split X Y = (Sheet.Arr.comp (G.split (F.ob X) (F.ob Y)) (G.arr (F.split X Y))) := rfl

instance [F.StrictMul] [G.StrictMul] : (G.comp F).StrictMul where
  unit_one := by (focus (rewrite [comp_unit, unit_eq_one, unit_eq_one, arr_one, comp_one]; rotate_left; exact src_one; try with_reducible rfl))
  split_id _ _ d e := by
    rw [comp_split, F.split_id d.1 e.1, G.split_id d.2 e.2,
      G.arr_id (G.dom_mul d.2 e.2), G.ob_mul d.2 e.2, id_comp (tgt_id _)]
    rfl

omit [F.Sym] [G.Sym] in
instance [C.Tag] [D.Tag] [E.Tag] [F.StrictTag] [G.StrictTag] :
    (G.comp F).StrictTag where
  enter _ _ _ := by (focus (rewrite [comp_arr, F.arr_enter, G.arr_enter, comp_ob]; rotate_left; (expose_names; exact ((comp_dom G F x).mp h).right); (expose_names; exact ((comp_dom G F x).mp h).left); try with_reducible rfl))

instance [C.Tag] [D.Tag] [E.Tag] [C.Ab] [D.Ab] [E.Ab]
    [F.PP] [G.PP] [F.Strict] [G.Strict] : (G.comp F).Strict where
end
variable [C.Rectangle] [D.Rectangle] (F : C.Map D) [F.Sym] [F.PP] {U V : C.Cut}

theorem split_cut [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    (F.split X Y).map (F.cut (U * V)) = F.cut U * F.cut V :=
  Rect.split_cut _ _ d e _ _ u v

theorem unit_cut : F.unit.map (F.cut 1) = 1 := by
  (focus (rewrite [← full_one, cut_full, map_full, Epi.im, tgt_unit, full_one]; rotate_left; exact Iso.epi (iso_unit F); exact src_unit F; exact dom_one F; try with_reducible rfl))
namespace Link
variable {F}

theorem cut_one : (1 : F.Link).cut 1 = 1 := by
  (focus (rewrite [cut_eq, iso_one, unit_cut]; rotate_left; exact le_trans Cut.one_le_full (Eq.mpr (congrArg (fun x => full 1 ≤ x.full) (src_one F)) (le_refl (full 1))); try with_reducible rfl))

theorem cut_mul [F.Rect] (l m : F.Link) (u : U ≤ l.src.full) (v : V ≤ m.src.full) :
    (l * m).cut (U * V) = l.cut U * m.cut V := by
  (focus (rewrite [cut_eq, cut_eq, cut_eq, iso_mul, map_comp, split_cut, map_mul_cut]; rotate_left; exact Eq.mpr (congrArg (fun x => F.cut U ≤ x.full) (src_iso l)) (Map.cut_le_full F l.dom u); exact Eq.mpr (congrArg (fun x => F.cut V ≤ x.full) (src_iso m)) (Map.cut_le_full F m.dom v); exact l.dom; exact m.dom; exact u; exact v; exact v; exact u; exact Eq.mpr (congrArg (fun x => U * V ≤ x.full) (src_mul l m)) (Cut.mul_le_full u v); try with_reducible rfl))
end Link

theorem cut_one [F.StrictMul] : F.cut 1 = 1 := by
  (focus (rewrite [← full_one, cut_full, ob_one, full_one]; rotate_left; exact dom_one F; try with_reducible rfl))

theorem cut_mul_of [F.StrictMul] [F.Rect] (d : F.Dom X) (e : F.Dom Y)
    (u : U ≤ X.full) (v : V ≤ Y.full) :
    F.cut (U * V) = F.cut U * F.cut V := by
  (focus (rewrite [← F.split_cut d e, split_id, ← F.ob_mul, map_id, inf_eq_left.mpr]; rotate_left; exact cut_le_full F (dom_mul F d e) (Cut.mul_le_full u v); exact d; exact e; exact d; exact e; exact u; exact v; try with_reducible rfl))

theorem cut_mul [F.StrictMul] [F.Rect] [F.Total] (U V : C.Cut) :
    F.cut (U * V) = F.cut U * F.cut V := by
  induction U using Cut.induction_sup with
  | sup _ _ h k => rw [Cut.sup_mul_cut, cut_sup, h, k, cut_sup, Cut.sup_mul_cut]
  | single X U u =>
    induction V using Cut.induction_sup with
    | sup _ _ h k => rw [Cut.mul_sup_cut, cut_sup, h, k, cut_sup, Cut.mul_sup_cut]
    | single Y V v => exact F.cut_mul_of (F.dom_all X) (F.dom_all Y) u v

theorem split_cut_im {f g : C.Arr}
    (d : F.Dom f.src) (e : F.Dom f.tgt) (k : F.Dom g.src) (v : F.Dom g.tgt) :
    (F.split f.tgt g.tgt).map (F.cut (f.im * g.im)) = F.cut f.im * F.cut g.im := by
  (focus (rewrite [← im_mul, cut_im, ← im_comp, ← split_nat, Epi.im_comp, im_mul, cut_im, cut_im]; rotate_left; exact k; exact v; exact d; exact e; exact Iso.epi (iso_split F d k); exact Eq.trans (tgt_split F f.src g.src) (Eq.symm (Eq.trans (src_mul (F.arr f) (F.arr g)) (Eq.trans (congrArg (fun x => x * (F.arr g).src) (F.src_arr f)) (congrArg (fun x => F.ob f.src * x) (F.src_arr g))))); exact d; exact e; exact k; exact v; exact Eq.mpr (congrArg (fun x => F.1 x) (src_mul f g)) (dom_mul F d k); exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_mul f g)) (dom_mul F e v); try with_reducible rfl))

instance (priority := 100) [C.Reg] [F.ClosedSub] : F.Rect where
  split_cut X Y _ _ U V u v := by
    rw [← im_incl u, ← im_incl v]
    simpa only [tgt_incl] using F.split_cut_im (f := X.incl U) (g := Y.incl V)
      (by (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl X U)) (dom_sub F h U))) (by (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl X U)) h)) (by (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (src_incl Y V)) (dom_sub F h_1 V))) (by (expose_names; exact Eq.mpr (congrArg (fun x => F.1 x) (tgt_incl Y V)) h_1))

instance [E.Rectangle] (G : D.Map E) [G.Sym] [G.PP] [F.Rect] [G.Rect] :
    (G.comp F).Rect where
  split_cut X Y d e U V u v := by
    have k : G.Dom (F.ob (X * Y)) := ((G.comp F).dom_mul d e).2
    have t : F.cut (U * V) ≤ (F.split X Y).src.full := by rw [src_split]; exact cut_le_full F (dom_mul F ((comp_dom G F X).mp d).left ((comp_dom G F Y).mp e).left) (Cut.mul_le_full u v)
    (focus (rewrite [comp_split, map_comp, comp_cut, ← G.cut_map, F.split_cut, G.split_cut, comp_cut,
      comp_cut]; rotate_left; exact ((comp_dom G F X).mp d).right; exact ((comp_dom G F Y).mp e).right; exact cut_le_full F ((comp_dom G F X).mp d).left u; exact cut_le_full F ((comp_dom G F Y).mp e).left v; exact ((comp_dom G F X).mp d).left; exact ((comp_dom G F Y).mp e).left; exact u; exact v; exact Eq.mpr (congrArg (fun x => G.1 x) (src_split F X Y)) k; exact Eq.mpr (congrArg (fun x => G.1 x) (tgt_split F X Y)) (dom_mul G ((comp_dom G F X).mp d).right ((comp_dom G F Y).mp e).right); exact t; try with_reducible rfl))
end Map
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end
