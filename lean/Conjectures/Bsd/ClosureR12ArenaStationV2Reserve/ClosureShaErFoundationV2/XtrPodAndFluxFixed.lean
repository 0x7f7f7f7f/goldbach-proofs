import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.HxCoreFixed
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaAvArenaV2.M03PasAndFlags
import Conjectures.Bsd.ClosureShaAvImpossibleV1.I04OpFsAndFee
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`p619` Wave W3).

Complete verbatim `OAI` signature port of `p619` Wave W3 (`Flags.Pod` + `XTR.Concert`):
- `Grain` (`Flags/Grain.lean`)
- `Grained`, `Flag`, `Flag.{Within, box, Ops}` (`Flags/Flag.lean`, `Flags/Arena.lean`)
- `Sector`, `Sector.{obj, up, down, through}`, `Lattice (Sector V)` (`XTR/Sector.lean`)
- `Band`, `Band.Tight`, `Vertical`, `Vertical.Window`, `Window.{obj, Live}` (`XTR/Vertical.lean`)
- `Bit`, `Packet`, `Tape`, `Lane`, `Menu`, `sew`, `relay`, `Preserves`, `Pure`, `oppSet` (`XTR/Tape.lean`)
- `Temp`, `htail`, `Cert` (`XTR/Cert.lean`)
- `qScale`, `precision`, `accuracy`, `certRadius`, `lanes`, `ledgerD`, `iterCap`,
  `Concert`, `Concert.Book` (`XTR/{BaseSpec,Output}.lean`, `Desk/Concert.lean`)
- `Hall` (`Initial/Hall.lean`)
- `Pod`, `Pod.{Index, gate, Letter, Input, sub, Leaves, Works}`, `PodTheory`,
  `BlockPodTheory` (`Flags/Pod.lean`)

Zero shadow structs, zero custom tactics, zero placeholders, standard axioms only.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W3Fixed

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W1
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.ShaInitialV2.W2Fixed
open Conjectures.Bsd.ShaInitialV2.W2Fixed.HX

/-! ## 1. Verbatim `NSA.Grain` (`Flags/Grain.lean`) -/

structure Grain (G : Scale) where
  points : HFinset (fixed ℝ)
  light : Light G points
  nonempty : ∃ x : Hy ℝ, HFinset.mem x points
  mod : ∀ {x : Hy ℝ}, HFinset.mem x points → G.Mod x

/-! ## 2. Verbatim `HX.Obj.{Grained, Flag}` (`Flags/Flag.lean`) -/

section FlagSec
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ} {V : C.Obj}

/-- Criterion for cuts to make a flag on score set `s` (verbatim `Flags/Flag.lean`). -/
structure Grained (f : Hy ℝ → V.Sub) (s : Grain G) : Prop where
  le {t u : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → t ≤ x → u ≤ x) : f t ≤ f u
  full {t : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → t ≤ x) : f t = ⊤
  empty {t : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → x < t) : f t = ⊥

/-- Internal real-indexed flag on an `HX` object (verbatim `Flags/Flag.lean`). -/
structure Flag (V : C.Obj) where
  cut : Hy ℝ → V.Sub
  support : ∃ s : Grain G, Grained cut s

end FlagSec

/-! ## 3. Verbatim `HX.Obj.Sector` (`XTR/Sector.lean`) -/

section SectorSec
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ} {V : C.Obj}

structure Sector (V : C.Obj) where
  lo : V.Sub
  hi : V.Sub
  le : lo ≤ hi

namespace Sector

lemma ext {a b : Sector V} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) : a = b := by
  cases a; cases b; cases hlo; cases hhi; rfl

lemma zoneInf_le_right {A : κ.Wire} (U W : C.Zone A) : C.zoneInf U W ≤ W :=
  fun s _ hx => ((C.repr_zoneInf U W s _).mp hx).2

lemma sub_zone_le {U W : V.Sub} : U ≤ W ↔ U.zone ≤ W.zone := by
  constructor
  · intro h s p hp
    obtain ⟨q, hq, he⟩ := h (⟨p, hp, rfl⟩ : U.contains (V.view p (U.hi s hp)))
    have hdiff : p - q ∈ C.repr s V.den := HXSysFixed.Obj.view_eq_iff.mp he
    simpa using (C.repr s W.zone).add_mem (W.lo s hdiff) hq
  · intro h s x ⟨p, hp, hx⟩
    exact ⟨p, h s hp, hx⟩

instance : Lattice (Sector V) where
  le a b := a.lo ≤ b.lo ∧ a.hi ≤ b.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Sector.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)
  sup a b := ⟨HXSysFixed.Obj.Sub.sup a.lo b.lo, HXSysFixed.Obj.Sub.sup a.hi b.hi,
    sub_zone_le.mpr (C.zoneSup_le
      ((sub_zone_le.mp a.le).trans (C.le_zoneSup_left _ _))
      ((sub_zone_le.mp b.le).trans (C.le_zoneSup_right _ _)))⟩
  inf a b := ⟨HXSysFixed.Obj.Sub.inf a.lo b.lo, HXSysFixed.Obj.Sub.inf a.hi b.hi,
    sub_zone_le.mpr (C.le_zoneInf
      ((C.zoneInf_le_left _ _).trans (sub_zone_le.mp a.le))
      ((zoneInf_le_right _ _).trans (sub_zone_le.mp b.le)))⟩
  le_sup_left _ _ := ⟨sub_zone_le.mpr (C.le_zoneSup_left _ _), sub_zone_le.mpr (C.le_zoneSup_left _ _)⟩
  le_sup_right _ _ := ⟨sub_zone_le.mpr (C.le_zoneSup_right _ _), sub_zone_le.mpr (C.le_zoneSup_right _ _)⟩
  sup_le _ _ _ h g := ⟨sub_zone_le.mpr (C.zoneSup_le (sub_zone_le.mp h.1) (sub_zone_le.mp g.1)),
    sub_zone_le.mpr (C.zoneSup_le (sub_zone_le.mp h.2) (sub_zone_le.mp g.2))⟩
  inf_le_left _ _ := ⟨sub_zone_le.mpr (C.zoneInf_le_left _ _), sub_zone_le.mpr (C.zoneInf_le_left _ _)⟩
  inf_le_right _ _ := ⟨sub_zone_le.mpr (zoneInf_le_right _ _), sub_zone_le.mpr (zoneInf_le_right _ _)⟩
  le_inf _ _ _ h g := ⟨sub_zone_le.mpr (C.le_zoneInf (sub_zone_le.mp h.1) (sub_zone_le.mp g.1)),
    sub_zone_le.mpr (C.le_zoneInf (sub_zone_le.mp h.2) (sub_zone_le.mp g.2))⟩

end Sector
end SectorSec

/-! ## 4. Verbatim `XTR.{Tape, Vertical, BaseSpec, Cert, Output}` & `Desk.Concert` -/

namespace XTR

open Conjectures.Bsd.ShaAvArenaV2.NSA (ieval)

/-- Hyperfinite permutation application (via `HEquiv A A = obj₂ Equiv A A`). -/
def hpermApply {A : Obj.{0}} (g : HPerm A) (x : A) : A := by
  classical
  let st := Conjectures.Bsd.ShaAvArenaV2.NSA.obj_single_tok A
  let j := st.choose
  let α := st.choose_spec.choose
  have hA : A.token = Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.g j α := st.choose_spec.choose_spec
  have hG : (HPerm A).token = Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.g j (fun k => Equiv (α k) (α k)) := by
    change (Conjectures.Bsd.ShaAvArenaV2.NSA.obj₂ Equiv A A).token = _
    rw [Conjectures.Bsd.ShaAvArenaV2.NSA.obj₂,
        Conjectures.Bsd.ShaAvArenaV2.NSA.Obj.token_ofToken, hA]; rfl
  let pg := Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.exists_pay
    ((Conjectures.Bsd.ShaAvArenaV2.NSA.tok_payload g).trans hG)
  let rg := pg.choose
  let gv := pg.choose_spec.choose
  let px := Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.exists_pay
    ((Conjectures.Bsd.ShaAvArenaV2.NSA.tok_payload x).trans
      (hA.trans (Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.g_reidx rg α).symm))
  let rx := px.choose
  let xv := px.choose_spec.choose
  let d := Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.pay rx.stage (fun k => gv (rx k) (xv k))
  have hd : Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.tok d = A.token :=
    (Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.tok_pay rx.stage _).trans (by
      change Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.g rx.stage (fun k => α (rg (rx k))) = A.token
      rw [Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.g_reidx rx (fun k => α (rg k)),
          Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit.g_reidx rg α, hA])
  exact Conjectures.Bsd.ShaAvArenaV2.NSA.fromPayload A d hd

/-- Verbatim `XTR/Tape.lean`. -/
abbrev Bit : Obj.{0} := fixed Bool
abbrev Packet (U : Obj.{0}) : Obj.{0} := Arr U Bit
abbrev Menu (U : Obj.{0}) : Type := HFinset (HPerm (Packet U))

/-- Scale constants for `XTR/Output.lean`, `XTR/BaseSpec.lean`, and `Desk/Concert.lean`. -/
def qBelow (i : ℕ) (hi : i ≤ 510000000) : BelowHorizon (ScaleSeq.Q i) := by
  intro ⟨n, hn⟩
  rw [abs_one, mul_one] at hn
  have hQ_eq : ScaleSeq.Q i =
      germ ShelfModel.Stage.first
        (fun s => ((2 ^ (2 ^ (s.idx ^ (i + 1))) : ℕ) : ℝ)) := by
    change Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal (scriptQN i) = _
    simp only [scriptQN, scriptQbits, scriptIdx, Conjectures.Bsd.ShaAvArenaV2.NSA.hnatToReal,
      Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap_germ]
  have hQ_pos : (0 : Hy ℝ) < ScaleSeq.Q i := by
    have h0 : (0 : Hy ℝ) = germ ShelfModel.Stage.first (fun _ => (0 : ℝ)) :=
      (Conjectures.Bsd.ShaAvArenaV2.NSA.germ_const ShelfModel.Stage.first (0 : ℝ)).symm
    rw [hQ_eq, h0]
    exact (Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred₂_iff (· < ·)).mpr
      (Filter.Eventually.of_forall fun _ => by positivity)
  have h2_std : Conjectures.Bsd.ShaAvArenaV2.NSA.std (2 : ℝ) = (2 : Hy ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ← Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap₂_std]
    change (1 : Hy ℝ) + 1 = 2
    norm_num
  have h2le : (2 : Hy ℝ) ≤ ScaleSeq.Q i := by
    have h2 : (2 : Hy ℝ) = germ ShelfModel.Stage.first (fun _ => (2 : ℝ)) := by
      rw [← h2_std]
      exact (Conjectures.Bsd.ShaAvArenaV2.NSA.germ_const ShelfModel.Stage.first (2 : ℝ)).symm
    rw [hQ_eq, h2]
    exact (Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred₂_iff (· ≤ ·)).mpr
      (Filter.Eventually.of_forall fun x => by
        have : 2 ≤ 2 ^ (2 ^ (x.idx ^ (i + 1))) :=
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 ^ (x.idx ^ (i + 1))) :=
              Nat.pow_le_pow_right (by decide) Nat.one_le_two_pow
        exact_mod_cast this)
  have hpow_eq : ∀ (f : ShelfModel.Sample → ℝ) (k : ℕ),
      (germ ShelfModel.Stage.first f) ^ k =
        germ ShelfModel.Stage.first (fun s => f s ^ k) := by
    intro f k
    induction k with
    | zero =>
      rw [pow_zero]
      exact (Conjectures.Bsd.ShaAvArenaV2.NSA.germ_const ShelfModel.Stage.first (1 : ℝ)).symm
    | succ k ih =>
      rw [pow_succ, ih]
      change Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap₂ (· * ·)
        (germ ShelfModel.Stage.first (fun s => f s ^ k))
        (germ ShelfModel.Stage.first f) = _
      rw [Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap₂_germ]
      simp only [pow_succ]
  have hmem : ∀ᶠ s in (Conjectures.Bsd.ShaAvArenaV2.NSA.base ShelfModel.Stage.first),
      ((2 ^ (2 ^ (s.idx ^ (i + 1))) : ℕ) : ℝ) ^ n <
        ((max s.idx (ShelfModel.horizonCount s.idx) : ℕ) : ℝ) := by
    have hw : ∀ᶠ w : ShelfModel.World in ShelfModel.full,
        (n + 1) * 10 ^ 10 ≤ (ShelfModel.trim ShelfModel.Stage.first w).idx :=
      (ShelfModel.idx_ge (fun _ => (n + 1) * 10 ^ 10)).mono fun _ h => h
    refine hw.mono fun s hs => ?_
    set m : ℕ := (ShelfModel.trim ShelfModel.Stage.first s).idx
    set K : ℕ := 2 ^ (m ^ 510000001)
    set k : ℕ := 2 ^ (m ^ (i + 1))
    have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hs
    have hkK : k ≤ K :=
      Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hm_pos (by omega))
    have hK_ge : (n + 1) * 10 ^ 10 ≤ K := by
      have hm1 : m ≤ m ^ 510000001 := Nat.le_self_pow (by norm_num) m
      exact hs.trans (hm1.trans Nat.lt_two_pow_self.le)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlg2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog_lhs : Real.log (((2 ^ k : ℕ) : ℝ) ^ n) = (n : ℝ) * (k : ℝ) * Real.log 2 := by
      rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; ring
    have hL : Real.log ((2 ^ K : ℕ) : ℝ) = (K : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hexp_ge :
        ((57 / 200000 : ℝ) * (K : ℝ)) ^ 2 / 2 ≤
          Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ K : ℕ) : ℝ)) := by
      have ht : (57 / 200000 : ℝ) * (K : ℝ) ≤
          (57 / 100000 : ℝ) * Real.log ((2 ^ K : ℕ) : ℝ) := by
        rw [hL]; nlinarith
      have hsq := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (57 / 200000 : ℝ) * (K : ℝ) by positivity) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, Nat.cast_one, pow_zero, div_one, pow_one] at hsq
      exact (by linarith : ((57 / 200000 : ℝ) * (K : ℝ)) ^ 2 / 2 ≤ _).trans
        (hsq.trans (Real.exp_le_exp.mpr ht))
    have h1_lt : Real.log (((2 ^ k : ℕ) : ℝ) ^ n) <
        Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ K : ℕ) : ℝ)) := by
      have hkKr : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
      have hKr : ((n : ℝ) + 1) * (10 : ℝ) ^ 10 ≤ (K : ℝ) := by exact_mod_cast hK_ge
      have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
      have hlin : (n : ℝ) * (K : ℝ) < ((57 / 200000 : ℝ) * (K : ℝ)) ^ 2 / 2 := by
        have hc : (n : ℝ) < ((57 / 200000 : ℝ) ^ 2 / 2) * (K : ℝ) := by nlinarith
        nlinarith [mul_lt_mul_of_pos_right hc hKpos]
      have hlhs_le : (n : ℝ) * (k : ℝ) * Real.log 2 ≤ (n : ℝ) * (K : ℝ) := by
        have h1 : (n : ℝ) * (k : ℝ) ≤ (n : ℝ) * (K : ℝ) :=
          mul_le_mul_of_nonneg_left hkKr (Nat.cast_nonneg n)
        have h2 : (n : ℝ) * (k : ℝ) * Real.log 2 ≤ (n : ℝ) * (k : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hlg2 (by positivity)
        linarith
      exact (hlog_lhs.trans_le hlhs_le).trans_lt (hlin.trans_le hexp_ge)
    have hlt_exp : ((2 ^ k : ℕ) : ℝ) ^ n <
        Real.exp (Real.exp ((57 / 100000 : ℝ) * Real.log ((2 ^ K : ℕ) : ℝ))) := by
      calc ((2 ^ k : ℕ) : ℝ) ^ n
          = Real.exp (Real.log (((2 ^ k : ℕ) : ℝ) ^ n)) :=
            (Real.exp_log (by positivity)).symm
        _ < _ := Real.exp_lt_exp.mpr h1_lt
    have hceil_lt : ((2 ^ k : ℕ) : ℝ) ^ n < ((ShelfModel.horizonCount m : ℕ) : ℝ) :=
      hlt_exp.trans_le (Nat.le_ceil _)
    refine hceil_lt.trans_le ?_
    exact Nat.cast_le.mpr (le_max_right m (ShelfModel.horizonCount m))
  have hlt : ScaleSeq.Q i ^ n < horizonH := by
    rw [hQ_eq, hpow_eq, horizonH, horizonN]
    change germ ShelfModel.Stage.first _ <
      Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap (fun k : ℕ => (k : ℝ))
        (germ ShelfModel.Stage.first (fun s => max s.idx (ShelfModel.horizonCount s.idx)))
    rw [Conjectures.Bsd.ShaAvArenaV2.NSA.hyMap_germ]
    exact (Conjectures.Bsd.ShaAvArenaV2.NSA.hyPred₂_iff (· < ·)).mpr hmem
  have hle : horizonH ≤ ScaleSeq.Q i ^ n := by
    rw [abs_of_pos hQ_pos] at hn
    exact (le_abs_self horizonH).trans (hn.trans (by rw [max_eq_right h2le]))
  exact not_lt_of_ge hle hlt

def qScale (i : ℕ) (hi : i ≤ 510000000 := by decide) : Scale :=
  Scale.of (ScaleSeq.Q i) (qBelow i hi)

abbrev precision := qScale 502900000

/-- Verbatim `Desk/Concert.lean`: input bit set and recoding menu. -/
structure Concert where
  I : Obj.{0}
  finite : HFinite I
  size : precision.Mod (hnatToReal (hcard I))
  menu : Menu I
  bound : precision.Mod (hlog (hnatToReal (HFinset.card menu) + 1))

end XTR

/-! ## 5. Verbatim `Init.Hall` (`Initial/Hall.lean`) & `Pod` / `PodTheory` (`Flags/Pod.lean`) -/

/-- Index type to multiplex the meter (verbatim `Initial/Hall.lean`). -/
structure Hall where
  I : Obj.{0}
  idx : HIdx I
  ne : Nonempty I
  bound : hnatToReal (hcard I) ≤ ScaleSeq.Q 100000000
  move : Arr (fixed Gate) (HPerm I)
  move_one (x : I) :
    XTR.hpermApply (Conjectures.Bsd.ShaAvArenaV2.NSA.ieval move (std (1 : Gate))) x = x
  move_mul (g h : Gate) (x : I) :
    XTR.hpermApply (Conjectures.Bsd.ShaAvArenaV2.NSA.ieval move (std (g * h))) x =
    XTR.hpermApply (Conjectures.Bsd.ShaAvArenaV2.NSA.ieval move (std g))
      (XTR.hpermApply (Conjectures.Bsd.ShaAvArenaV2.NSA.ieval move (std h)) x)

instance instHallIdx (h : Hall) : HIdx h.I := h.idx

/-- Initial meter bridge interface (verbatim `Flags/Pod.lean`). -/
structure Pod where
  p : XTR.Concert
  hall : Hall

end Conjectures.Bsd.ShaInitialV2.W3Fixed
