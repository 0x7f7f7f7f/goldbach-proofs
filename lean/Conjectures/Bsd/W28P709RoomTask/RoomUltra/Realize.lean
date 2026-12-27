import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Products

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Envelope/Realization
section
namespace Conjectures.Bsd.SeedC03
open Sheet Sheet.Arr Sheet.Ob

namespace Coh

variable (W : Coh) {A B : W.C.Ob} {f : W.C.Arr}

theorem epi_of_saturated_im (t : f.tgt = B) (s : W.Saturated B f.im)
    (e : (W.η.arr f).Epi) : f.Epi := by
  rw [Epi, ← s.sat_eq (W.η.cut_imT f), e.im,
    show (W.η.arr f).tgt = W.η.ob B by rw [Map.tgt_arr,t], W.sat_full, t]

variable {W} {g : W.G.Arr}

theorem Integral.saturated_iff (h : W.Integral A B g) :
    W.Saturated B (W.lift A B g).im ↔
    W.deg A g.ker + W.deg B g.im = W.d A := by
  rw [W.saturated_im_iff (W.lift_on ..) h.right, h.eta_lift]

theorem Integral.epi_lift (h : W.Integral A B g)
    (s : W.Saturated B (W.lift A B g).im) (e : g.Epi) :
    (W.lift A B g).Epi :=
  W.epi_of_saturated_im (W.tgt_lift ..) s (by rwa [h.eta_lift])

end Coh

namespace Envelope.Realization

variable {W : Coh} {S : Shell W.G} {c : Chart S ℝ}
  {P : S.Box S S} {I : S.F} (r : Realization W c P I)
  {A B : S.F} {f : W.G.Arr} {X : W.G.Cut}

theorem d (a : S.Ok A) : W.d (r.send A) = c.d A := by
  rw [← W.deg_full, Chart.d, ← r.eta a]
  exact r.deg ((r.reg a).mp (r.bundle a).reg_full)

theorem metric (h : r.Onto) (cm : W.G.Complete) (hc : c.Closed) :
    W.Metric where
  complete := cm
  closed := by
    intro _ b
    obtain ⟨A,a,rfl⟩ := h b
    have e : {p : W.G.Cut × ℝ | W.Reg (r.send A) p.1 ∧ p.2 ≤ W.deg (r.send A) p.1} =
        {p | c.Reg A p.1 ∧ p.2 ≤ c.deg A p.1} := by
      ext p
      rw [Set.mem_ofPred, Set.mem_ofPred, r.reg a]
      exact and_congr_right fun q => by rw [r.deg q]
    rw [e]; exact (hc a).closed
  bdd := by
    intro _ b
    obtain ⟨A,a,rfl⟩ := h b
    obtain ⟨d,hd⟩ := (hc a).bdd
    refine ⟨d, fun X g => ?_⟩
    have q := (r.reg a).mp g
    rw [r.deg q]; exact hd q

theorem rational (h : c.Rational A B f) : W.Rational (r.send A) (r.send B) f :=
  ⟨r.bundle h.ok_src, r.bundle h.ok_tgt,
    by rw [r.eta h.ok_src, r.eta h.ok_tgt]; exact h.on,
    by rw [hp_ob_eq, ← r.plus h.ok_src h.ok_tgt, r.reg (S.ok_plus h.ok_src h.ok_tgt)]; exact h.reg⟩

theorem pole (h : c.Rational A B f) :
    W.pole (r.send A) (r.send B) f = c.pole A B f := by
  rw [Coh.pole, Chart.pole, r.d h.ok_src, hp_ob_eq, ← r.plus h.ok_src h.ok_tgt, r.deg h.reg]

variable [W.Strict]

theorem integral (h : c.Integral A B f) : W.Integral (r.send A) (r.send B) f :=
  (r.rational h.toRational).pole_zero_iff.mp ((r.pole h.toRational).trans h.pole_eq)

theorem saturated_iff (h : c.Integral A B f) :
    W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im ↔
    c.deg A f.ker + c.deg B f.im = c.d A := by
  have g := r.integral h
  rw [g.saturated_iff, r.deg ((r.reg h.ok_src).mp g.rational.reg_ker),
    r.deg ((r.reg h.ok_tgt).mp g.rational.reg_im), r.d h.ok_src]

theorem saturated (h : c.Tight A B f) :
    W.Saturated (r.send B) (W.lift (r.send A) (r.send B) f).im :=
  (r.saturated_iff h.toIntegral).mpr h.deg_ker_im

theorem epi_lift (h : c.Tight A B f) (e : f.Epi) :
    (W.lift (r.send A) (r.send B) f).Epi :=
  (r.integral h.toIntegral).epi_lift (r.saturated h) e

theorem isom (h : c.Isom A B f) : W.Isom (r.send A) (r.send B) f :=
  have g := r.integral h.toIntegral
  ⟨g, g.mono_lift.mpr h.iso.mono, r.epi_lift h.toTight h.iso.epi⟩

variable {q : S.Shapes}

theorem move (hf : c.Full q) (a : S.Ok A) (s : f.src = S.η A) (i : f.Iso) :
    r.send (q.move A f) = W.transport (r.send A) f :=
  (r.isom (hf.move a s i)).transport_eq.symm

end Envelope.Realization
end Conjectures.Bsd.SeedC03
end

end
