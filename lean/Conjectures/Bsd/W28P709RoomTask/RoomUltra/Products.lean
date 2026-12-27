import Conjectures.Bsd.W28P709RoomTask.RoomUltra.Additive

/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.RadcomC09C10
open Conjectures.Bsd.RadcomC06Faithful (Monster)

open Conjectures.Bsd.SeedC10C13b

-- C09/Chart/Box
section
namespace Conjectures.Bsd.SeedC03
open Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Arr Sheet.Ob

variable {G : Sheet} [G.Tensor] [G.Rectangle]
  {f g : G.Arr}

namespace Sheet.Arr.On

theorem graph_mul_id {X Y : G.Ob} (h : Arr.On f X Y) (Z : G.Ob) :
    (f * Z.id).graph = (X.plusMul Y Z).map (f.graph * Z.full) := by
  rw [graph, graph, ← im_id Z, ← im_mul, ← im_comp, plusMul_pair, src_mul,
    src_id, Tensor.id_mul]
  all_goals first | exact h.src | exact h.tgt | rfl

theorem graph_id_mul {X Y : G.Ob} (h : Arr.On f X Y) (Z : G.Ob) :
    (Z.id * f).graph = (Z.mulPlus X Y).map (Z.full * f.graph) := by
  rw [graph, graph, ← im_id Z, ← im_mul, ← im_comp, mulPlus_pair, src_mul,
    src_id, Tensor.id_mul]
  all_goals first | exact h.src | exact h.tgt | rfl

end Sheet.Arr.On
end Conjectures.Bsd.SeedC03
namespace Conjectures.Bsd.SeedC10C13b
open Sheet Sheet.Arr Sheet.Ob
variable {G : Sheet} [G.Tensor] [G.Rectangle] {f g : G.Arr}

private theorem sub_eq_zero_iff_eq {x y : ℝ} : x - y = 0 ↔ x = y := by constructor <;> intro h <;> linarith
namespace Chart.Boxed

variable [G.Length] {S T R : Shell G} {c : Chart S ℝ} {d : Chart T ℝ} {e : Chart R ℝ}
  {P : S.Box T R}
  (hb : c.Boxed d e P) (hc : c.Law) (hd : d.Law)
  {A A' : S.F} {B B' : T.F}
include hb hc hd

theorem d_box (a : S.Ok A) (b : T.Ok B) :
    e.d (P.box A B) = c.d A * (T.η B).rk + (S.η A).rk * d.d B := by
  rw [Chart.d, P.eta_box, full_mul, hb.deg_mul (hc.full a) (hd.full b)]
  rfl

theorem pole_mul_id (hf : c.Rational A A' f) (b : T.Ok B) :
    e.pole (P.box A B) (P.box A' B) (f * (T.η B).id) =
      c.pole A A' f * (T.η B).rk := by
  rw [pole, hb.d_box hc hd hf.ok_src b, hf.on.graph_mul_id,
    (hb.plusMul hf.ok_src hf.ok_tgt b).eq (hb.reg_mul hf.reg (hd.full b)),
    hb.deg_mul hf.reg (hd.full b), len_graph, hf.on.src, c.deg_graph]
  unfold Chart.d Ob.rk
  ring

theorem pole_id_mul (a : S.Ok A) (hg : d.Rational B B' g) :
    e.pole (P.box A B) (P.box A B') ((S.η A).id * g) =
      (S.η A).rk * d.pole B B' g := by
  rw [pole, hb.d_box hc hd a hg.ok_src, hg.on.graph_id_mul,
    (hb.mulPlus a hg.ok_src hg.ok_tgt).eq (hb.reg_mul (hc.full a) hg.reg),
    hb.deg_mul (hc.full a) hg.reg, len_graph, hg.on.src, d.deg_graph]
  unfold Chart.d Ob.rk
  ring

variable (he : e.Law)
include he

omit hc in
private theorem rational_mul_id (hf : c.Rational A A' f) (b : T.Ok B) :
    e.Rational (P.box A B) (P.box A' B) (f * (T.η B).id) := by
  have := hf.on
  refine ⟨P.ok hf.ok_src b, P.ok hf.ok_tgt b, by simp [on_iff, hf.on.src, hf.on.tgt, P.eta_box], ?_⟩
  rw [hf.on.graph_mul_id]
  exact (hb.plusMul hf.ok_src hf.ok_tgt b).map he (hb.reg_mul hf.reg (hd.full b))

omit hd in
private theorem rational_id_mul (a : S.Ok A) (hg : d.Rational B B' g) :
    e.Rational (P.box A B) (P.box A B') ((S.η A).id * g) := by
  have := hg.on
  refine ⟨P.ok a hg.ok_src, P.ok a hg.ok_tgt, by simp [on_iff, hg.on.src, hg.on.tgt, P.eta_box], ?_⟩
  rw [hg.on.graph_id_mul]
  exact (hb.mulPlus a hg.ok_src hg.ok_tgt).map he (hb.reg_mul (hc.full a) hg.reg)

theorem rational (hf : c.Rational A A' f) (hg : d.Rational B B' g) :
    e.Rational (P.box A B) (P.box A' B') (f * g) := by
  have := hf.on
  have := hg.on
  have h := (hb.rational_id_mul hc he hf.ok_tgt hg).comp he
    (hb.rational_mul_id hd he hf hg.ok_src)
  rw [← comp_mul_comp (f := (S.η A').id) (g := f) (h := g) (k := (T.η B).id) hf.on.tgt hg.on.src.symm, id_comp hf.on.tgt, comp_id hg.on.src] at h
  exact h

theorem pole_le (hf : c.Rational A A' f) (hg : d.Rational B B' g) :
    e.pole (P.box A B) (P.box A' B') (f * g) ≤
      c.pole A A' f * (T.η B).rk + (S.η A').rk * d.pole B B' g := by
  have := hf.on
  have := hg.on
  have h := (hb.rational_id_mul hc he hf.ok_tgt hg).pole_comp he
    (hb.rational_mul_id hd he hf hg.ok_src)
  rw [← comp_mul_comp (f := (S.η A').id) (g := f) (h := g) (k := (T.η B).id) hf.on.tgt hg.on.src.symm, id_comp hf.on.tgt, comp_id hg.on.src, hb.pole_mul_id hc hd hf hg.ok_src,
    hb.pole_id_mul hc hd hf.ok_tgt hg] at h
  exact h

theorem integral (hf : c.Integral A A' f) (hg : d.Integral B B' g) :
    e.Integral (P.box A B) (P.box A' B') (f * g) := by
  apply (hb.rational hc hd he hf.toRational hg.toRational).integral_of_nonpos he
  simpa only [hf.pole_eq, hg.pole_eq, zero_mul, mul_zero, add_zero] using
    hb.pole_le hc hd he hf.toRational hg.toRational

theorem isom (hf : c.Isom A A' f) (hg : d.Isom B B' g) :
    e.Isom (P.box A B) (P.box A' B') (f * g) := by
  apply (hb.integral hc hd he hf.toIntegral hg.toIntegral).isom_of_inv he (hf.iso.mul hg.iso)
  have e : (f * g).inv = f.inv * g.inv := by
    apply (hf.iso.mul hg.iso).inv_eq_of_right
    · rw [tgt_mul,src_mul,tgt_inv,tgt_inv]
    · rw [← comp_mul_comp (tgt_inv _) (tgt_inv _),hf.iso.comp_inv,hg.iso.comp_inv,tgt_mul,Tensor.id_mul]
  rw [e]
  exact hb.integral hc hd he (hf.inv hc).toIntegral (hg.inv hd).toIntegral

theorem change {X Y : G.Ob} (ha : c.Isom A A' X.id) (hb' : d.Isom B B' Y.id) :
    e.Isom (P.box A B) (P.box A' B') (X * Y).id := by
  rw [Tensor.id_mul]
  exact hb.isom hc hd he ha hb'

theorem isom_plusMul (a : S.Ok A) (a' : S.Ok A') (b : T.Ok B) :
    e.Isom (P.box (S.plus A A') B) (R.plus (P.box A B) (P.box A' B))
      ((S.η A).plusMul (S.η A') (T.η B)) :=
  let j := hd.integral_id b
  let m := hb.plusMul a a' b
  ((hb.integral hc hd he (hc.integral_fst a a') j).pair he
      (hb.integral hc hd he (hc.integral_snd a a') j)).isom he m.iso (m.d_eq he).le

theorem isom_mulPlus (a : S.Ok A) (b : T.Ok B) (b' : T.Ok B') :
    e.Isom (P.box A (T.plus B B')) (R.plus (P.box A B) (P.box A B'))
      ((S.η A).mulPlus (T.η B) (T.η B')) :=
  let i := hc.integral_id a
  let m := hb.mulPlus a b b'
  ((hb.integral hc hd he i (hd.integral_fst b b')).pair he
      (hb.integral hc hd he i (hd.integral_snd b b'))).isom he m.iso (m.d_eq he).le

omit hc hd he in

theorem cell {X X₀ Y Y₀ : G.Cut}
    (x₀ : c.Reg A X₀) (x : c.Reg A X) (lx : X₀ ≤ X)
    (y₀ : d.Reg B Y₀) (y : d.Reg B Y) (ly : Y₀ ≤ Y) :
    e.deg (P.box A B) (X * Y) - e.deg (P.box A B) (X₀ * Y ⊔ X * Y₀) =
      (c.deg A X - c.deg A X₀) * (len Y - len Y₀) +
      (len X - len X₀) * (d.deg B Y - d.deg B Y₀) := by
  have h := hb.strips x₀ x lx y₀ y ly
  rw [hb.deg_mul x₀ y₀, hb.deg_mul x₀ y, hb.deg_mul x y₀] at h
  rw [hb.deg_mul x y]
  linear_combination -h

variable [G.Reg] [G.Biexact]

omit he in

theorem defect (hf : c.Rational A A' f) (hg : d.Rational B B' g) :
    e.deg (P.box A B) (f*g).ker + e.deg (P.box A' B') (f*g).im - e.d (P.box A B) =
      (c.deg A f.ker + c.deg A' f.im - c.d A) * len g +
      len f * (d.deg B g.ker + d.deg B' g.im - d.d B) := by
  have h := hb.cell (hf.ker hc) (hc.full hf.ok_src) (hc.le (hf.ker hc))
      (hg.ker hd) (hd.full hg.ok_src) (hd.le (hg.ker hd))
  have fLen : len (S.η A).full - len f.ker = len f := sub_eq_of_eq_add
    (hf.on.src ▸ f.len_add_ker.symm)
  have gLen : len (T.η B).full - len g.ker = len g := sub_eq_of_eq_add
    (hg.on.src ▸ g.len_add_ker.symm)
  rw [fLen, gLen] at h
  unfold Chart.d
  rw [ker_mul, hf.on.src, hg.on.src, Ob.cross, P.eta_box, full_mul,
    im_mul, hb.deg_mul (hf.im hc) (hg.im hd), len_im, len_im]
  linear_combination -h

theorem tight (hf : c.Tight A A' f) (hg : d.Tight B B' g) :
    e.Tight (P.box A B) (P.box A' B') (f*g) := by
  refine ⟨hb.integral hc hd he hf.toIntegral hg.toIntegral, ?_⟩
  rw [← sub_eq_zero_iff_eq, hb.defect hc hd hf.toRational hg.toRational,
    hf.deg_ker_im, hg.deg_ker_im, sub_self, sub_self, zero_mul, mul_zero, zero_add]

end Chart.Boxed
end Conjectures.Bsd.SeedC10C13b
end

end
