import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.C07Clip

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Adapted from openai/math, Apache-2.0, 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/RankCircuits/Square/WC/Clip.lean.
   Size estimates use both branches of the defining conditional for clip.
   The existence of an optimizer is unnecessary in this part. -/
noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.Cut7
open Conjectures.Bsd.ShaAvArenaV2.NSA
open ScaleExt
variable {r h G : W1.Scale} {x y z : Hy ℝ}

theorem lift_mod (l : r ≤ h) (e : r.Mod x) : h.Mod x := by
  obtain ⟨m,hm⟩ := mod_iff.mp l
  obtain ⟨n,hn⟩ := mod_iff.mp e
  apply mod_iff.mpr
  refine ⟨m * n, ?_⟩
  rw [pow_mul]
  exact hn.trans (pow_le_pow_left₀ (v_pos _).le ((le_abs_self _).trans hm) n)

theorem dominated (a : 0 ≤ x) (b : x ≤ y) (e : r.Mod y) : r.Mod x := by
  obtain ⟨m,hm⟩ := mod_iff.mp e
  apply mod_iff.mpr
  refine ⟨m, ?_⟩
  rw [abs_of_nonneg a]
  exact b.trans ((le_abs_self _).trans hm)

theorem between (a : x ≤ y) (b : y ≤ z) (u : r.Mod x) (v : r.Mod z) : r.Mod y := by
  rcases le_total 0 y with h | h
  · exact dominated h b v
  · have ht := dominated (neg_nonneg.mpr h) (neg_le_neg a) (mod_neg u)
    simpa using mod_neg ht

theorem mod_res (l : h ≤ G) (m : h.Mod x) : h.Mod (res G x).val := by
  have e : G.Tiny (x - (res G x).val) := res_approx (lift_mod l m)
  have er : h.Mod (x - (res G x).val) := by
    apply mod_iff.mpr
    refine ⟨0, ?_⟩
    simpa only [pow_zero,inv_one] using (tiny_iff.mp e 0).le
  simpa only [sub_sub_cancel] using mod_sub m er

theorem negligible (l : r < h) (e : r.Mod (h.v * x)) : r.Tiny x := by
  intro bad
  obtain ⟨n,hn⟩ := bad
  obtain ⟨m,hm⟩ := mod_iff.mp e
  rw [abs_one, abs_of_pos (v_pos r), max_eq_right (two_le_v r)] at hn
  rw [abs_mul, abs_of_pos (v_pos h)] at hm
  have hh : r.Mod h.v := by
    apply mod_iff.mpr
    refine ⟨n + m, ?_⟩
    rw [abs_of_pos (v_pos h), pow_add]
    calc
      h.v ≤ h.v * (r.v ^ n * |x|) := le_mul_of_one_le_right (v_pos h).le hn
      _ = r.v ^ n * (h.v * |x|) := by ring
      _ ≤ r.v ^ n * r.v ^ m := mul_le_mul_of_nonneg_left hm (pow_nonneg (v_pos _).le _)
  exact l hh

theorem le_error {a b c d : G.R}
    (hab : r.LeMod a.val b.val) (hcd : c - d ≤ a - b) : r.LeMod c.val d.val := by
  have hle : c.val - d.val ≤ a.val - b.val := hcd
  apply tiny_of_abs_le (x := max (c.val - d.val) 0) (y := max (a.val - b.val) 0) hab
  rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
  exact max_le_max hle le_rfl

theorem coarsen_tiny (l : r ≤ h) (e : h.Tiny x) : r.Tiny x := by
  obtain ⟨n,hn⟩ := mod_iff.mp l
  apply tiny_iff.mpr
  intro m
  refine (tiny_iff.mp e (n*m)).trans_le ?_
  rw [pow_mul]
  exact inv_anti₀ (pow_pos (v_pos r) _) (pow_le_pow_left₀ (v_pos r).le
    ((le_abs_self _).trans hn) m)

theorem le_sum (a : r.LeMod x y) (b : r.LeMod y z) : r.LeMod x z := by
  have u : r.Tiny (max (x-y) 0 + max (y-z) 0) := tiny_add a b
  have h0 : 0 ≤ max (x-y) 0 + max (y-z) 0 :=
    (le_max_right _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
  apply tiny_of_abs_le u
  rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg h0]
  exact max_le (by linarith only [le_max_left (x-y) 0,le_max_left (y-z) 0]) h0

end Conjectures.Bsd.ShaInitialV2.W2.Cut7

namespace Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle

open Conjectures.Bsd.ShaInitialV2.W2.HX HXSys HXSys.Obj HXSys.Obj.Sub

variable {G : W1.Scale} {κC : Sig G} {C : HXSys G κC} {κH : Sig G} {H : HXSys G κH}
  {t : Roof G} {W : Curve C H t} {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'}

open Cut7 ScaleExt
open Conjectures.Bsd.ShaAvArenaV2.NSA

variable (a b) [W.Sound]

theorem clip_bot_nonneg (k : t.Speed) : 0 ≤ a.clip ⊥ k := by
  by_cases h : ∃ V, a.Best ⊥ V k
  · simpa only [Sound.mark_bot] using h.choose_spec.c07_mark_le_clip
  · unfold Best at h
    rw [clip, dite_eq_right h]

theorem clip_upper (U : X.Sub) (k : t.Speed) : t.r.Mod (max (a.clip U k) 0).val :=
  a.c07_clip_upper U k

theorem clip_bot_mod (k : t.Speed) : t.r.Mod (a.clip ⊥ k).val := by
  simpa only [max_eq_left (a.clip_bot_nonneg k)] using a.clip_upper ⊥ k

theorem d_upper (U : X.Sub) (k : t.Speed := t.fast) :
    t.r.Mod (max (a.d U k) 0).val := by
  have h : a.d U k ≤ a.clip U k := sub_le_self _ (a.clip_bot_nonneg k)
  exact dominated (show 0 ≤ (max (a.d U k) 0).val from le_max_right (a.d U k) 0)
    (show (max (a.d U k) 0).val ≤ (max (a.clip U k) 0).val from max_le_max h le_rfl) (a.clip_upper U k)

theorem mod_vol (k : t.Speed := t.fast) : t.r.Mod (a.vol k).val := by
  have htop : t.r.Mod (a.clip ⊤ k).val := by
    by_cases h : ∃ V, a.Best ⊤ V k
    · exact between (show (a.mark ⊤).val ≤ (a.clip ⊤ k).val from h.choose_spec.c07_mark_le_clip)
        (show (a.clip ⊤ k).val ≤ (max (a.clip ⊤ k) 0).val from le_max_left (a.clip ⊤ k) 0)
        (Sound.mark_top a) (a.clip_upper ⊤ k)
    · unfold Best at h
      rw [clip, dite_eq_right h]
      exact mod_zero _
  exact mod_sub htop (a.clip_bot_mod k)

omit [W.Sound] in
theorem c07_mod_rate (k : t.Speed) : t.h.Mod k.rate.val := by
  have hh : t.h.Mod t.h.v := mod_iff.mpr ⟨1, by rw [pow_one, abs_of_pos (v_pos _)]⟩
  exact dominated (show 0 ≤ k.rate.val from k.nonneg)
    (show k.rate.val ≤ (res G t.h.v).val from k.le) (mod_res t.h_le_G hh)

theorem mod_clip (U : X.Sub) (k : t.Speed) : t.h.Mod (a.clip U k).val := by
  have l := Roof.le_of_lt_scale t.gaps.2.1
  by_cases h : ∃ V, a.Best U V k
  · have low := h.choose_spec.c07_le_clip ⊥
    rw [Sound.mark_bot, delta_bot, zero_sub] at low
    exact between (show (-(k.rate * U.dim)).val ≤ (a.clip U k).val from low)
      (show (a.clip U k).val ≤ (max (a.clip U k) 0).val from le_max_left (a.clip U k) 0)
      (mod_neg (mod_mul (c07_mod_rate k) (lift_mod l (a.mod_sub_dim U))))
      (lift_mod l (a.clip_upper U k))
  · unfold Best at h
    rw [clip, dite_eq_right h]
    exact mod_zero _

theorem mod_d (U : X.Sub) (k : t.Speed := t.fast) : t.h.Mod (a.d U k).val :=
  mod_sub (a.mod_clip U k) (a.mod_clip ⊥ k)

theorem mod_pole (f : Hom X Y) (k : t.Speed := t.fast) : t.h.Mod (a.pole b f k).val :=
  mod_sub (a.mod_d ⊤ k) ((a.prod b).mod_d f.graph k)

theorem mod_cap : t.r.Mod a.cap.val := a.clip_bot_mod _

namespace Best
variable {a} {U V : X.Sub} {k : t.Speed}

theorem affordable (h : a.Best U V k) : t.h.Mod (a.mark V).val :=
  between (show (a.clip U k).val ≤ (a.mark V).val from a.c07_clip_le_mark h)
    (show (a.mark V).val ≤ (max (a.mark V) 0).val from le_max_left (a.mark V) 0)
    (a.mod_clip U k) (lift_mod (Roof.le_of_lt_scale t.gaps.2.1) (Sound.mark_upper a V))

theorem close (h : a.Best U V t.fast) (hm : t.r.Mod (a.d U).val) :
    t.r.Tiny (U.delta V).val := by
  have mc : t.r.Mod (a.clip U t.fast).val := by
    have hd : t.r.Mod (a.d U + a.clip ⊥ t.fast).val :=
      mod_add hm (a.clip_bot_mod t.fast)
    rwa [d, sub_add_cancel] at hd
  have mp : t.r.Mod (t.fast.rate * U.delta V).val := by
    have low := mul_nonneg t.fast.nonneg (delta_nonneg U V)
    have high : t.fast.rate * U.delta V ≤ max (a.mark V) 0 - a.clip U t.fast := by
      rw [h.clip]
      linarith only [le_max_left (a.mark V) (0:G.R)]
    exact dominated (show 0 ≤ (t.fast.rate * U.delta V).val from low)
      (show (t.fast.rate * U.delta V).val ≤ (max (a.mark V) 0 - a.clip U t.fast).val from high)
      (mod_sub (Sound.mark_upper a V) mc)
  have e : G.Tiny (t.h.v - t.fast.rate.val) := res_approx t.h_mod_G
  have q := tiny_mul_mod e (mod_mem (U.delta V).property)
  have q' := mod_of_tiny (coarsen_tiny t.r_le_G q)
  apply negligible t.gaps.2.1
  change t.r.Mod (t.fast.rate.val * (U.delta V).val) at mp
  change t.r.Mod ((t.h.v - t.fast.rate.val) * (U.delta V).val) at q'
  rw [sub_mul] at q'
  simpa only [sub_add_cancel] using mod_add q' mp

end Best
end Conjectures.Bsd.ShaInitialV2.W2.Square.Curve.Bundle
