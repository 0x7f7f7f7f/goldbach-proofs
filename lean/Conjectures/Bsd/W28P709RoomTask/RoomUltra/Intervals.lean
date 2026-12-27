import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Recovery

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)
open Filter Topology
open scoped Classical


namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame

variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    {g : u.D.Map G} [g.Total] [g.PP] [g.Sym]
    [G.Length] [G.Complete] [FreeUl U] [g.LengthPreserving]

abbrev Rec (x : Frame g) :=
  DegRecover U x.l.Cut (fun i => W.D (x.a i)) ((c g).D x)

variable {x : Frame g} {A B : ι → W.G.Cut} {a b : G.Cut}

theorem segment_H (p : x.Rec A a) (q : x.Rec B b) (e : ∀ᶠ i in U, A i ≤ B i) (t : ℝ) :
    Tendsto (fun i => ((W.D (x.a i)).onSeg (A i) (B i)).H t) U
      (𝓝 ((((c g).D x).onSeg a b).H t)) := by
  let d i := W.D (x.a i)
  let D := (c g).D x
  let X i := ((d i).onSeg (A i) (B i)).hi t
  have s : ∀ᶠ i in U, (d i).Segment (A i) (B i) := by
    filter_upwards [x.src_full,p.ev,q.ev,e] with i f h k l using f.segment h k l
  have r : ∀ᶠ i in U, ((d i).onSeg (A i) (B i)).Reg (X i) :=
    s.mono fun _ h => h.closedLaw.hi_reg t
  have reg : ∀ᶠ i in U, (d i).Reg (X i) := r.mono fun _ h => h.1
  let Y := x.l.cut X
  have xy : x.l.Cut X Y :=
    ⟨(reg.and x.src_full).mono fun _ h => h.2.le h.1, rfl⟩
  have k : D.Segment a b := x.fullOn.segment p.reg q.reg (p.rep.mono q.rep e)
  have opt := k.closedLaw.hi_opt t
  obtain ⟨Z,z,hz⟩ := (relax g x).recover_between x.lat
    (x.src_full.mono fun _ h => h.toLaw) p q opt.1.1 opt.1.2.1 opt.1.2.2
  have low : Tendsto (fun i => (d i).score t (Z i)) U (𝓝 ((D.onSeg a b).H t)) := by
    rw [← opt.2]
    exact z.lim.sub (z.rep.conv.const_mul t)
  have le : ∀ᶠ i in U, (d i).score t (Z i) + t * len (X i) ≤ (d i).deg (X i) := by
    filter_upwards [s,z.ev,e] with i si ri ei
    exact le_sub_iff_add_le.mp ((si.score_le ⟨ri,hz i ei⟩ t).trans_eq
      (si.closedLaw.hi_opt t).2.symm)
  obtain ⟨v,hv,lim⟩ := (relax g x).finite_limit reg (low.add (xy.conv.const_mul t)) le
  obtain ⟨hy,vy⟩ := (relax g x).lower xy reg lim
  have upper : D.deg Y - t * len Y ≤ (D.onSeg a b).H t :=
    k.score_le ⟨hy,p.rep.mono xy (r.mono fun _ h => h.2.1),
      xy.mono q.rep (r.mono fun _ h => h.2.2)⟩ t
  have eq : v - t * len Y = (D.onSeg a b).H t :=
    le_antisymm ((sub_le_sub vy le_rfl).trans upper) (le_sub_iff_add_le.mpr hv)
  rw [← show v - t * len Y = (((c g).D x).onSeg a b).H t from eq]
  exact (lim.sub (xy.conv.const_mul t)).congr' (s.mono fun _ h => (h.closedLaw.hi_opt t).2)

theorem segment_lim (p : x.Rec A a) (q : x.Rec B b) (e : ∀ᶠ i in U, A i ≤ B i) :
    Tendsto (fun i => (W.D (x.a i)).seg (A i) (B i)) U (𝓝 (((c g).D x).seg a b)) := by
  have s : ∀ᶠ i in U, (W.D (x.a i)).Segment (A i) (B i) := by
    filter_upwards [x.src_full,p.ev,q.ev,e] with i f h k l using f.segment h k l
  have k := x.fullOn.segment p.reg q.reg (p.rep.mono q.rep e)
  apply SLaw.tendsto_iff.mpr
  constructor
  · intro t
    rw [k.call]
    exact ((segment_H p q e t).sub (p.lim.sub (p.rep.conv.const_mul t))).congr'
      (s.mono fun _ h => (h.call t).symm)
  · intro t
    rw [k.put]
    exact ((segment_H p q e t).sub (q.lim.sub (q.rep.conv.const_mul t))).congr'
      (s.mono fun _ h => (h.put t).symm)

theorem adm_pre (p : x.Rec A a) : Adm U (fun _ => W) (fun i => W.pre (x.a i) (A i)) := by
  have r : ∀ᶠ i in U, W.Reg (x.a i) (A i) := p.ev
  exact ⟨r.mono fun _ h => h.bundle_pre, SLaw.UI.of_tendsto
    ((segment_lim x.recover_bot p (.of_forall fun _ => bot_le)).congr'
      (r.mono fun _ h => h.slope_pre.symm))⟩

theorem adm_post (p : x.Rec A a) : Adm U (fun _ => W) (fun i => W.post (x.a i) (A i)) := by
  have r : ∀ᶠ i in U, W.Reg (x.a i) (A i) := p.ev
  refine ⟨r.mono fun _ h => h.bundle_post, SLaw.UI.of_tendsto
    ((segment_lim p x.recover_top p.rep.host).congr' ?_)⟩
  filter_upwards [r,x.eta] with i h e
  rw [← e,h.slope_post]

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end