import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Exact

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


namespace Conjectures.Bsd.SeedC03.Coh.Reg

variable {W : Coh} [W.Core] {A B : W.C.Ob} {X Y S T : W.G.Cut}

theorem left_comap (h : W.Reg A X) (s : W.Reg A S) (a : X ≤ S) (b : W.Reg B Y) :
    (W.η.arr (W.inc A X * B.id)).comap (S * Y) = (W.η.ob (W.pre A X)).full * Y := by
  have e : ((W.η.ob A).incl X).comap S = ((W.η.ob A).incl X).src.full := by
    apply le_antisymm (Arr.comap_le_full ..)
    rw [← Arr.comap_im ((W.η.ob A).incl X),Ob.im_incl h.le]
    exact Arr.comap_mono _ a
  rw [W.η.arr_mulT,h.eta_inc,W.η.arr_idT,
    Arr.comap_mul_mul (by rw [Ob.tgt_incl]; exact s.le) b.le,
    Arr.ker_mul_id,(Ob.mono_incl ..).ker,Cut.bot_mul_cut,sup_eq_right.mpr bot_le,
    e,Ob.comap_id,inf_eq_left.mpr b.le,Ob.src_incl,h.eta_pre]

theorem left_map (h : W.Reg A X) (s : W.Reg A S) (b : W.Reg B Y) :
    (W.η.arr (W.proj A X * B.id)).map (S * Y) = (W.η.arr (W.proj A X)).map S * Y := by
  rw [W.η.arr_mulT,W.η.arr_idT,h.eta_proj,
    Arr.map_mul_id (by rw [Ob.src_proj]; exact s.le) b.le]

theorem left_zero (h : W.Reg A X) (b : W.Reg B Y) :
    (W.η.arr (W.proj A X * B.id)).map (X * Y) = ⊥ := by
  rw [h.left_map h b,h.eta_proj,Ob.map_proj_self,Cut.bot_mul_cut]

theorem left_degree (h : W.Reg A X) (b : W.Reg B Y) :
    W.deg (A * B) (X * Y) =
      W.deg (W.pre A X * B) ((W.η.ob (W.pre A X)).full * Y) +
        W.deg (W.post A X * B) ⊥ := by
  rw [h.deg_mul b,b.deg_full_mul h.bundle_pre,h.r_pre,h.d_pre,
    (h.bundle_post.mul b.bundle).deg_bot,add_zero]

theorem bent_comap (h : W.Reg A X) (s : W.Reg A S) (a : X ≤ S)
    (k : W.Reg B Y) (t : W.Reg B T) (b : Y ≤ T) :
    (W.η.arr (W.inc A X * B.id)).comap (X * T ⊔ S * Y) =
      (W.η.ob (W.pre A X)).full * T := by
  exact le_antisymm
    ((Arr.comap_mono _ (sup_le (mul_le_mul' a le_rfl) (mul_le_mul' le_rfl b))).trans_eq
      (h.left_comap s a t))
    ((h.left_comap h le_rfl t).symm.le.trans (Arr.comap_mono _ le_sup_left))

theorem bent_map (h : W.Reg A X) (s : W.Reg A S) (k : W.Reg B Y) (t : W.Reg B T) :
    (W.η.arr (W.proj A X * B.id)).map (X * T ⊔ S * Y) =
      (W.η.arr (W.proj A X)).map S * Y := by
  rw [Arr.map_sup,h.left_zero t,sup_eq_right.mpr bot_le,h.left_map s k]

theorem bent_degree (h : W.Reg A X) (s : W.Reg A S) (a : X ≤ S)
    (k : W.Reg B Y) (t : W.Reg B T) (b : Y ≤ T) :
    W.deg (A * B) (X * T ⊔ S * Y) =
      W.deg (W.pre A X * B) ((W.η.ob (W.pre A X)).full * T) +
      W.deg (W.post A X * B) ((W.η.arr (W.proj A X)).map S * Y) := by
  rw [h.deg_bend s a k t b,h.deg_mul t,s.deg_mul k,h.deg_mul k,
    t.deg_full_mul h.bundle_pre,h.r_pre,h.d_pre,h.eta_proj,
    (h.reg_proj_map s).deg_mul k,h.deg_proj_map s a]
  have e : len (((W.η.ob A).proj X).map S) = len S - len X := by
    rw [Arr.len_map (by rw [Ob.src_proj]; exact s.le),Ob.ker_proj h.le,gap_eq,inf_eq_right.mpr a]
  rw [e]
  ring


theorem right_comap (h : W.Reg B Y) (a : W.Bundle A) :
    (W.η.arr (A.id * W.inc B Y)).comap ((W.η.ob A).full * Y) =
      (W.η.ob (A * W.pre B Y)).full := by
  rw [W.η.arr_mulT,W.η.arr_idT,h.eta_inc,W.η.ob_mulT,h.eta_pre]
  have eq : ((W.η.ob A).id * (W.η.ob B).incl Y).im = (W.η.ob A).full * Y := by
    rw [Arr.im_mul,Ob.im_id,Ob.im_incl h.le]
  rw [← eq,Arr.comap_im,Arr.src_mul,Ob.src_incl]
  rfl

theorem right_map (h : W.Reg B Y) (a : W.Bundle A) :
    (W.η.arr (A.id * W.proj B Y)).map ((W.η.ob A).full * Y) = ⊥ := by
  rw [W.η.arr_mulT,W.η.arr_idT,h.eta_proj,Arr.map_id_mul le_rfl (by rw [Ob.src_proj]; exact h.le),
    Ob.map_proj_self,Cut.mul_bot_cut]

theorem right_degree (h : W.Reg B Y) (a : W.Bundle A) :
    W.deg (A * B) ((W.η.ob A).full * Y) =
      W.deg (A * W.pre B Y) (W.η.ob (A * W.pre B Y)).full +
      W.deg (A * W.post B Y) ⊥ := by
  rw [h.deg_full_mul a,W.deg_full,(a.mul h.bundle_post).deg_bot,add_zero,
    W.d_mul' A h.bundle_pre,h.r_pre,h.d_pre]

end Conjectures.Bsd.SeedC03.Coh.Reg
end