import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Launch
import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Presentation

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C03/Envelope/Port
section
namespace Conjectures.Bsd.SeedC03.Envelope
open Sheet Sheet.Ob Sheet.Arr

variable {B G : Sheet}

variable [B.Tensor]
  [G.Ab] [G.Tensor] [G.Biexact] [G.Rectangle] [G.StrictZero] [G.Tag]
  [G.Length] [G.Ranked] [G.ProductLength]

def replace {W : Coh} {Q : B.Map W.G} [Q.Sym] {d : B.Ob → ℝ}
    (p : Port W Q d) (r : W.Replacement) : Port r.o.coh Q d where
  j := r.c.comp p.j
  eta X := (r.eta_ob _).trans (p.eta X)
  shadow f := (r.eta_arr _).trans (p.shadow f)
  unit := by
    rw [Map.unit_eq_one, ← id_one, id_comp (by rw [Map.tgt_arr,Map.tgt_unit,Map.ob_one]), Map.comp_unit, Map.arr_compT,
      r.eta_unit, r.eta_arr, p.unit]
    all_goals rw [Map.tgt_arr,Map.tgt_unit,Map.src_unit]
  split X Y := by
    rw [Map.split_idT, id_comp (by rw [Map.tgt_arr,Map.tgt_split,Map.ob_mulT]), Map.comp_split, Map.arr_compT, r.eta_split,
      r.eta_arr, p.split]
    all_goals rw [Map.tgt_arr,Map.tgt_split,Map.src_split]
  degree X := (r.d _).trans (p.degree X)
  bundle X := (r.bundle _).mpr (p.bundle X)
  spans {A} b := by
    obtain ⟨l,rfl⟩ := Map.EssSurj.ess_surj (F := r.c) A
    obtain ⟨X,i,h,s⟩ := p.spans ((r.bundle _).mp (b.of_mono l.iso_on l.isIso.mono))
    exact ⟨X, Arr.comp l.iso (r.c.arr i), ⟨by rw [src_comp,Map.src_arr,h.src]; rfl,l.iso_on.tgt⟩, l.isIso.comp (r.c.iso_arrT s) (by rw [Map.tgt_arr,h.tgt]; exact l.iso_on.src.symm)⟩

theorem Seaworthy.port
    [B.Reg] [B.Biexact]
    {Q : B.Map G} [Q.Total] [Q.PP] [Q.Sym] [Q.Faithful]
    {d : B.Ob → ℝ} (h : Seaworthy Q d)
    :
    ∃ (O : Coh.Over G) (_ : O.coh.Strict), Nonempty (Port O.coh Q d) := by
  let := regRectangleP709 B
  obtain ⟨D, _, _, _, _, j, _, _, _, _, _, _, _, _, _, inj, -⟩ :=
    Sheet.Abel.tensor B
  obtain ⟨η, _, _, e⟩ := Sheet.Abel.extend_aux j Q inj.injOn (fun _ _ => Q.dom_all _) (fun H _ _ => ⟨H.regPP⟩)
  obtain ⟨_, s⟩ := Sheet.Abel.extend_sym e
  obtain ⟨q, qd⟩ := h.add.charge
  obtain ⟨w,v,-⟩ := Sheet.Abel.charge j q
  let l : Launch Q d D := {
    ready := h
    j := j
    η := η
    ob X := e.ob X (j.dom_all _)
    arr f := e.arr f (j.dom_all _) (j.dom_all _)
    sym := s
    q := w
    charge X := by
      rw [← qd, Charge.obj, ← j.cut_fullT]
      exact v (j.dom_all X) le_rfl
  }
  obtain ⟨r⟩ := Coh.SF.New.present l.makeOver.coh
  exact ⟨r.o, r.strict, ⟨replace l.port r⟩⟩

section

namespace Port

variable {W : Coh} [W.Strict] {Q : B.Map W.G} [Q.Total] [Q.Sym] {d : B.Ob → ℝ}
  (p : Port W Q d)

theorem one [Q.StrictMul] : p.j.ob 1 = 1 := by
  have e := p.unit
  rw [Q.unit_eq_one, W.η.unit_eq_one, ← id_one, id_comp (by rw [Map.tgt_arr,Map.tgt_unit,W.η.ob_one])] at e
  exact (W.isom (p.bundle _) ⟨p.j.src_unit,p.j.tgt_unit⟩ p.j.iso_unit
    (by rw [p.eta, Q.ob_one]; exact e)).eq

theorem mul [Q.StrictMul] (X Y) :
    p.j.ob (X * Y) = p.j.ob X * p.j.ob Y := by
  have e := p.split X Y
  rw [Q.split_idT, W.η.split_idT, id_comp (by rw [Map.tgt_arr,Map.tgt_split,W.η.ob_mulT])] at e
  exact (W.isom (p.bundle _) ⟨p.j.src_split X Y,p.j.tgt_split X Y⟩ (p.j.iso_splitT X Y)
    (by rw [p.eta, Q.ob_mulT]; exact e)).eq

theorem plus [Q.StrictAdd] (X Y) :
    p.j.ob (HasPlus.plus X Y) = HasPlus.plus (p.j.ob X) (p.j.ob Y) := by
  apply Coh.Isom.eq
  apply W.isom (p.bundle _) ⟨p.j.src_addator X Y,p.j.tgt_addator X Y⟩ (p.j.iso_addatorT X Y)
  rw [Map.addator, W.η.arr_pairT (by rw [Map.src_arr,Map.src_arr,src_fst,src_snd]), p.shadow, p.shadow, p.eta, Q.ob_plusT]
  exact Q.addator_eq_idT X Y

end Port
end
end Conjectures.Bsd.SeedC03.Envelope
end

end
