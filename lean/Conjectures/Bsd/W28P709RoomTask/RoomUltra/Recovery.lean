import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Degrees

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

open Conjectures.Bsd.SeedC03.Deg

namespace Conjectures.Bsd.SeedC03.Deg
variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M} {R : (∀ i, L i) → M → Prop}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}

variable [LenZero M] [PseudoMetricSpace M] [DistRank M]

/-- Lipschitz cone centered on any regular x. The put of the left
segment and call of the right segment measure errors. -/
theorem FullOn.deg_le_cone (h : D.FullOn u) (hx : D.Reg x) {y : M} (hy : D.Reg y) (t : ℝ) :
    D.deg y ≤ D.deg x + ((D.seg ⊥ x).put (-t) + (D.seg x u).call t) + t * d1 x y := by
  rw [(h.left hx).put, (h.right hx).call]
  have hl := (h.left hx).score_le ⟨h.inf hx hy, bot_le, inf_le_left⟩ (-t)
  have hr := (h.right hx).score_le ⟨h.sup hx hy, le_sup_left,
    sup_le (h.le hx) (h.le hy)⟩ t
  rw [d1_eq_sub]
  unfold score at hl hr ⊢
  linear_combination hl + hr + h.supermod hx hy

end Conjectures.Bsd.SeedC03.Deg
namespace Conjectures.Bsd.RadcomC09C10.DegRelax

variable {ι : Type*} {L : ι → Type*} {M : Type*}
variable [∀ i, ValLat (L i)] [∀ i, OrderBot (L i)] [ValLat M] [OrderBot M]
variable {U : Ultrafilter ι} {us : ∀ i, L i} {u : M} {R : (∀ i, L i) → M → Prop}
variable {d : ∀ i, Deg (L i) ℝ} {D : Deg M ℝ}
variable {xs : ∀ i, L i} {x : M} {ts : ι → ℝ} {t : ℝ}

variable [∀ i, LenZero (L i)] [∀ i, PseudoMetricSpace (L i)] [∀ i, DistRank (L i)]
variable [PseudoMetricSpace M]
variable (h : DegRelax U R d D)
    (hc : ∀ ⦃xs x ys y⦄, R xs x → R ys y →
      Tendsto (fun i => d1 (xs i) (ys i)) U (𝓝 (dist x y)))
    (hs : ∀ᶠ i in U, (d i).FullOn (us i))
    (ui : SLaw.UI (fun i => (d i).slope) U)
    (ht : R us u) (hb : R ⊥ ⊥)
include h hc hs

/-- At a cut, UI of both intervals implies recovery (no global UI
needed in hypothesis). -/
theorem recover_of_ui (hx : R xs x) (ev : ∀ᶠ i in U, (d i).Reg (xs i))
    (left : SLaw.UI (fun i => (d i).seg ⊥ (xs i)) U)
    (right : SLaw.UI (fun i => (d i).seg (xs i) (us i)) U) :
    DegRecover U R d D xs x := by
  obtain ⟨a,ha⟩ := left.ultralimit
  obtain ⟨b,hb⟩ := right.ultralimit
  have hd : Tendsto (fun i => (d i).deg (xs i)) U (𝓝 a.moment) := by
    refine (SLaw.slMoment ha).congr' ?_
    filter_upwards [hs, ev] with i hi hi' using
      (hi.left hi').moment.trans (by rw [hi.deg_bot, sub_zero])
  obtain ⟨hx',hle⟩ := h.lower hx ev hd
  suffices D.deg x ≤ a.moment from
    ⟨hx,hx',ev,(hle.antisymm this) ▸ hd⟩
  obtain ⟨ys, hy⟩ := h.upper hx'
  have hxy : Tendsto (fun i => d1 (xs i) (ys i)) U (𝓝 0) := by
    have z := hc hx hy.rep
    rwa [dist_self] at z
  have hcone (t : ℝ) : D.deg x ≤ a.moment + (a.put (-t) + b.call t) := by
    have lim := (hd.add ((SLaw.slPut ha (-t)).add (SLaw.slCall hb t))).add (hxy.const_mul t)
    rw [mul_zero, add_zero] at lim
    apply le_of_tendsto_of_tendsto hy.lim lim
    filter_upwards [hs,ev,hy.ev] with i hi hi' hy' using hi.deg_le_cone hi' hy' t
  simpa only [add_zero] using ge_of_tendsto ((a.put_neg_tail.add b.call_tail).const_add a.moment)
    (.of_forall hcone)

include ui ht in

theorem recover_top_of_ui : DegRecover U R d D us u :=
  recover_of_ui h hc hs ht (hs.mono fun _ hi => hi.top)
    (ui.congr (hs.mono fun _ hi => hi.seg.symm))
    ((SLaw.UI.const 0 _).congr (hs.mono fun _ hi => (hi.seg_self hi.top).symm))

include ui hb in
theorem recover_bot_of_ui : DegRecover U R d D ⊥ ⊥ :=
  recover_of_ui h hc hs hb (hs.mono fun _ hi => hi.bot)
    ((SLaw.UI.const 0 _).congr (hs.mono fun _ hi => (hi.seg_self hi.bot).symm))
    (ui.congr (hs.mono fun _ hi => hi.seg.symm))

end Conjectures.Bsd.RadcomC09C10.DegRelax

namespace Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
variable {ι : Type} {U : Ultrafilter ι} {W : Coh} [W.Core]
    {u : UPBundle U (fun _ => W.G)} {G : Sheet} [G.Tensor]
    {g : u.D.Map G} [g.Total] [g.PP] [g.Sym]

    [G.Length] [G.Ranked] [FreeUl U] [g.LengthPreserving]

variable (x : Frame g)

theorem src_full : ∀ᶠ i in U, (W.D (x.a i)).FullOn (x.l.src i).full :=
  (x.adm.bundle.and x.eta).mono fun _ z => z.2 ▸ z.1.fullOn

theorem recover_top :
    DegRecover U x.l.Cut (fun i => W.D (x.a i)) ((c g).D x)
      (fun i => (x.l.src i).full) x.l.tgt.full :=
  (relax g x).recover_top_of_ui (fun {_ _ _ _} h k => h.distance k) x.src_full x.adm.ui x.l.full_rep

theorem recover_bot :
    DegRecover U x.l.Cut (fun i => W.D (x.a i)) ((c g).D x) ⊥ ⊥ :=
  (relax g x).recover_bot_of_ui (fun {_ _ _ _} h k => h.distance k) x.src_full x.adm.ui x.l.bot_rep

theorem lat : RepLat x.l.Cut :=
  ⟨fun p q => p.sup q,fun p q => p.inf q⟩

theorem fullOn : ((c g).D x).FullOn x.l.tgt.full where
  toLaw := (relax g x).law x.lat (x.src_full.mono fun _ h => h.toLaw) x.recover_bot
  closed := closed_hypograph g x
  bdd := (relax g x).bounded
  host := ⟨_,fun _ h => host g x h⟩
  top := x.recover_top.reg
  le := host g x

theorem d_lim : Tendsto (fun i => W.d (x.a i)) U (𝓝 ((c g).d x)) := by
  apply x.recover_top.lim.congr'
  filter_upwards [x.eta] with i hi
  rw [← hi,Coh.D_deg,W.deg_full]

theorem rk_lim : Tendsto (fun i => W.r (x.a i)) U (𝓝 (len x.l.tgt.full)) := by
  apply x.l.full_rep.conv.congr'
  filter_upwards [x.eta] with i hi
  rw [← hi]
  rfl

theorem closed : (c g).Closed := fun {x} _ => (fullOn x).toGood

end Conjectures.Bsd.RadcomC09C10.Ultra.Raw.Frame
end