import Conjectures.Bsd.W28P709RoomTask.RoomUltra.RectCuts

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
    [G.Length] [G.Complete] [FreeUl U] [g.LengthPreserving] [G.Ab]
variable {x y : Frame g} {X Y S T : ι → W.G.Cut} {a b s t : G.Cut}

theorem stable_right (x : Frame g) (p : y.Rec Y b) :
    (x.mul y).Stable (fun i => (W.η.ob (x.a i)).full * Y i) := by
  have u : ∀ᶠ i in U, W.Reg (y.a i) (Y i) := p.ev
  refine stable_exact (j := fun i => (x.a i).id * W.inc (y.a i) (Y i))
    (k := fun i => (x.a i).id * W.proj (y.a i) (Y i))
    (.of_forall fun i => (Arr.on_self _).mul (W.inc_on ..))
    (.of_forall fun i => (Arr.on_self _).mul (W.proj_on ..)) ?_ ?_
    (stable_top (x.mul (preOf p))) (stable_bot (x.mul (postOf p))) ?_ ?_ ?_
  · exact u.mono fun _ h => h.saturated.shortExact_mul' _
  · exact (x.adm.bundle.and u).mono fun _ h => h.1.reg_full.mul h.2
  · exact (x.adm.bundle.and u).mono fun _ h => h.2.right_comap h.1
  · exact (x.adm.bundle.and u).mono fun _ h => h.2.right_map h.1
  · exact (x.adm.bundle.and u).mono fun _ h => h.2.right_degree h.1

theorem stable_rectangle (p : x.Rec X a) (q : y.Rec Y b) :
    (x.mul y).Stable (fun i => X i * Y i) := by
  have r : ∀ᶠ i in U, W.Reg (x.a i) (X i) := p.ev
  have v : ∀ᶠ i in U, W.Reg (y.a i) (Y i) := q.ev
  refine stable_exact (j := fun i => W.inc (x.a i) (X i) * (y.a i).id)
    (k := fun i => W.proj (x.a i) (X i) * (y.a i).id)
    (.of_forall fun i => (W.inc_on ..).mul (Arr.on_self _))
    (.of_forall fun i => (W.proj_on ..).mul (Arr.on_self _)) ?_ ?_
    (stable_right (preOf p) q) (stable_bot ((postOf p).mul y)) ?_ ?_ ?_
  · exact r.mono fun _ h => h.saturated.shortExact_mul _
  · exact (r.and v).mono fun _ h => h.1.mul h.2
  · exact (r.and v).mono fun _ h => h.1.left_comap h.1 le_rfl h.2
  · exact (r.and v).mono fun _ h => h.1.left_zero h.2
  · exact (r.and v).mono fun _ h => h.1.left_degree h.2

theorem stable_strips (p : x.Rec X a) (p' : x.Rec S s) (e : ∀ᶠ i in U, X i ≤ S i)
    (q : y.Rec Y b) (q' : y.Rec T t) (d : ∀ᶠ i in U, Y i ≤ T i) :
    (x.mul y).Stable (fun i => X i * T i ⊔ S i * Y i) := by
  have r : ∀ᶠ i in U, W.Reg (x.a i) (X i) := p.ev
  have v : ∀ᶠ i in U, W.Reg (y.a i) (Y i) := q.ev
  have r' : ∀ᶠ i in U, W.Reg (x.a i) (S i) := p'.ev
  have v' : ∀ᶠ i in U, W.Reg (y.a i) (T i) := q'.ev
  obtain ⟨_,h⟩ := stable_image p p' e
  refine stable_exact (j := fun i => W.inc (x.a i) (X i) * (y.a i).id)
    (k := fun i => W.proj (x.a i) (X i) * (y.a i).id)
    (.of_forall fun i => (W.inc_on ..).mul (Arr.on_self _))
    (.of_forall fun i => (W.proj_on ..).mul (Arr.on_self _)) ?_ ?_
    (stable_right (preOf p) q') (stable_rectangle h q) ?_ ?_ ?_
  · exact r.mono fun _ k => k.saturated.shortExact_mul _
  · filter_upwards [r,r',v,v'] with i a b c d using (a.mul d).sup (b.mul c)
  · filter_upwards [r,r',e,v,v',d] with i a b f c d w using a.bent_comap b f c d w
  · filter_upwards [r,r',v,v'] with i a b c d using a.bent_map b c d
  · filter_upwards [r,r',e,v,v',d] with i a b f c d w using a.bent_degree b f c d w

variable [G.Rectangle] [g.Rect]

theorem recover_mul (p : x.Rec X a) (q : y.Rec Y b) :
    (x.mul y).Rec (fun i => X i * Y i) (a * b) :=
  (stable_rectangle p q).rec (UPLink.Cut.mul (x.l.tensorLink_spec y.l) p.rep q.rep)

theorem rectangle (h : (c g).Reg x a) (k : (c g).Reg y b) :
    (c g).Reg (x.mul y) (a * b) ∧
      (c g).deg (x.mul y) (a * b) = (c g).deg x a * len b + len a * (c g).deg y b := by
  obtain ⟨X,p⟩ := (relax g x).upper h
  obtain ⟨Y,q⟩ := (relax g y).upper k
  have e := recover_mul (x := x) (y := y) p q
  have r : ∀ᶠ i in U, W.Reg (x.a i) (X i) := p.ev
  have v : ∀ᶠ i in U, W.Reg (y.a i) (Y i) := q.ev
  refine ⟨e.reg,tendsto_nhds_unique e.lim (((p.lim.mul q.rep.conv).add (p.rep.conv.mul q.lim)).congr' ?_)⟩
  filter_upwards [r,v] with i hi ki
  exact ((hi.deg_mul ki).trans (add_comm ..)).symm

theorem strips (h : (c g).Reg x a) (h' : (c g).Reg x s) (ha : a ≤ s)
    (k : (c g).Reg y b) (k' : (c g).Reg y t) (hb : b ≤ t) :
    (c g).deg (x.mul y) (a * b) + (c g).deg (x.mul y) (a * t ⊔ s * b) =
      (c g).deg (x.mul y) (a * t) + (c g).deg (x.mul y) (s * b) := by
  obtain ⟨X,hx⟩ := (relax g x).upper h
  obtain ⟨S,hs⟩ := (relax g x).upper h'
  obtain ⟨Y,hy⟩ := (relax g y).upper k
  obtain ⟨T,ht⟩ := (relax g y).upper k'
  obtain ⟨p,p'⟩ := (relax g x).recover_inf_sup x.lat
    (x.src_full.mono fun _ h => h.toLaw) hx hs ha
  obtain ⟨q,q'⟩ := (relax g y).recover_inf_sup y.lat
    (y.src_full.mono fun _ h => h.toLaw) hy ht hb
  have z := recover_mul (x := x) (y := y) p q
  have v := recover_mul (x := x) (y := y) p q'
  have w := recover_mul (x := x) (y := y) p' q
  have e : ∀ᶠ i in U, (X ⊓ S) i ≤ (X ⊔ S) i := .of_forall fun _ => inf_le_sup
  have f : ∀ᶠ i in U, (Y ⊓ T) i ≤ (Y ⊔ T) i := .of_forall fun _ => inf_le_sup
  have d := (stable_strips (x := x) (y := y) p p' e q q' f).rec (v.rep.sup w.rep)
  refine tendsto_nhds_unique ((z.lim.add d.lim).congr' ?_) (v.lim.add w.lim)
  filter_upwards [p.ev,p'.ev,q.ev,q'.ev,e,f] with i a b c d e f
  have m : W.Reg (x.a i) ((X ⊓ S) i) := a
  exact (congrArg (_ + ·) (m.deg_bend b e c d f)).trans (add_sub_cancel ..)

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end