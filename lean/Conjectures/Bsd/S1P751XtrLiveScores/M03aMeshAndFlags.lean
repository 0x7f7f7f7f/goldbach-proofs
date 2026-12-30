import Conjectures.Bsd.S1P751XtrLiveScores.M02HxOps

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Mesh integral calculus, Grain helpers, Flag cone operations, and Sector.see
   for HXSysGlobal.Obj.Flag (matching R12EngineLift.Flag). -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W2.HX (Obs Knobs Sig)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps
open scoped Classical

/-! ## 1. Real mesh integral calculus (`ErXtrClean.Mesh.integral`) -/

section MeshCalc

private theorem reindexGerm {α : Type} {x : Hy α} {j : Stage} {f : Sample → α}
    (h : x = germ j f) (r : Reidx j) : x = germ r.stage (fun k => f (r k)) :=
  h.trans (congrArg (germEquiv α).symm (g_reidx r f).symm)

private theorem mod_max {G : Scale} {a b : Hy ℝ} (ha : G.Mod a) (hb : G.Mod b) :
    G.Mod (max a b) := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem mesh_pos : (0 : Hy ℝ) < Mesh.mesh := by
  unfold Mesh.mesh
  have h1 : (0 : Hy ℝ) < W1.horizonH :=
    (by norm_num : (0 : Hy ℝ) < |(1 : Hy ℝ)|).trans
      (ErXtrClean.XTR.Lab.mod_horizon (mod_one ledgerD))
  exact inv_pos.mpr h1

private theorem abs_germ (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

theorem mesh_tiny (G : Scale) : G.Tiny Mesh.mesh := by
  unfold Mesh.mesh
  apply tiny_iff.mpr
  intro n
  have hm : G.Mod (G.v ^ n) := ScaleExt.mod_iff.mpr ⟨n, by
    rw [abs_of_pos (pow_pos (v_pos G) n)]⟩
  have hlt := ErXtrClean.XTR.Lab.mod_horizon hm
  have hpos : 0 < W1.horizonH :=
    (by norm_num : (0 : Hy ℝ) < |(1 : Hy ℝ)|).trans
      (ErXtrClean.XTR.Lab.mod_horizon (mod_one ledgerD))
  have hv : 0 < G.v ^ n := pow_pos (v_pos G) n
  rw [abs_inv, abs_of_pos hpos]
  rw [abs_of_pos hv] at hlt
  exact inv_strictAnti₀ hv hlt

theorem ticks_mem {e a b : ℝ} (he : 0 < e) {i : ℤ} :
    i ∈ Mesh.ticks e a b ↔ a < (i : ℝ) * e ∧ (i : ℝ) * e ≤ b := by
  rw [Mesh.ticks, Finset.mem_Ioc, Int.floor_lt, Int.le_floor, div_lt_iff₀ he, le_div_iff₀ he]

theorem floor_mul_bounds {e : ℝ} (he : 0 < e) (x : ℝ) :
    (⌊x / e⌋ : ℝ) * e ≤ x ∧ x < ((⌊x / e⌋ : ℝ) + 1) * e :=
  ⟨(le_div_iff₀ he).mp (Int.floor_le _), (div_lt_iff₀ he).mp (Int.lt_floor_add_one _)⟩

theorem ticks_mass_le {e b : ℝ} (he : 0 < e) (hb : 0 ≤ b) :
    ((Mesh.ticks e (-b) b).card : ℝ) * e ≤ 2 * b + e := by
  rw [Mesh.ticks, Int.card_Ioc]
  have h1 := floor_mul_bounds he (-b)
  have h2 := floor_mul_bounds he b
  have hle : ⌊-b / e⌋ ≤ ⌊b / e⌋ := Int.floor_mono (div_le_div_of_nonneg_right (by linarith) he.le)
  have hcast : ((⌊b / e⌋ - ⌊-b / e⌋).toNat : ℝ) = (⌊b / e⌋ : ℝ) - (⌊-b / e⌋ : ℝ) := by
    have hz : ((⌊b / e⌋ - ⌊-b / e⌋).toNat : ℤ) = ⌊b / e⌋ - ⌊-b / e⌋ := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hz
  rw [hcast]
  nlinarith

theorem integralAt_add (e b : ℝ) (f g : ℝ → ℝ) :
    Mesh.integralAt e b (fun x => f x + g x) = Mesh.integralAt e b f + Mesh.integralAt e b g := by
  unfold Mesh.integralAt
  simp only [mul_add, Finset.sum_add_distrib]

theorem integralAt_sub (e b : ℝ) (f g : ℝ → ℝ) :
    Mesh.integralAt e b (fun x => f x - g x) = Mesh.integralAt e b f - Mesh.integralAt e b g := by
  unfold Mesh.integralAt
  simp only [mul_sub, Finset.sum_sub_distrib]

theorem integralAt_const_mul (e b c : ℝ) (f : ℝ → ℝ) :
    Mesh.integralAt e b (fun x => c * f x) = c * Mesh.integralAt e b f := by
  unfold Mesh.integralAt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem integralAt_mono {e b : ℝ} (he : 0 < e) {f g : ℝ → ℝ}
    (h : ∀ i ∈ Mesh.ticks e (-b) b, f (i * e) ≤ g (i * e)) :
    Mesh.integralAt e b f ≤ Mesh.integralAt e b g :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) he.le

theorem integralAt_abs_le {e b : ℝ} (he : 0 < e) (f : ℝ → ℝ) :
    |Mesh.integralAt e b f| ≤ Mesh.integralAt e b (fun x => |f x|) := by
  unfold Mesh.integralAt
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_pos he]

theorem lineSum_at {b : Hy ℝ} {u : Arr (fixed ℝ) (fixed ℝ)} {j : Stage}
    {es bs : Sample → ℝ} {fs : Sample → ℝ → ℝ}
    (he : Mesh.mesh = germ j es) (hb : b = germ j bs)
    (hu : payload u = pay j fs) :
    Mesh.lineSum b u = germ j (fun k => Mesh.integralAt (es k) (bs k) (fs k)) := by
  unfold Mesh.lineSum
  let st := hy_pair_germ Mesh.mesh b
  let j0 := st.choose
  let es0 := st.choose_spec.choose
  let bs0 := st.choose_spec.choose_spec.choose
  have he0 : Mesh.mesh = germ j0 es0 := st.choose_spec.choose_spec.choose_spec.1.symm
  have hb0 : b = germ j0 bs0 := st.choose_spec.choose_spec.choose_spec.2.symm
  let t := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j0) (fixedTok ℝ j0)))
  let r := t.choose
  let fs0 := t.choose_spec.choose
  have hu0 : payload u = pay r.stage fs0 := t.choose_spec.choose_spec.symm
  let m := r.stage.joint j
  let q1 := Reidx.grow (Stage.le_joint_left r.stage j)
  let q2 := Reidx.grow (Stage.le_joint_right r.stage j)
  have hfeq := pay_eq.mp ((payAt hu0 q1).symm.trans (payAt hu q2))
  have heeq := (germ_eq ..).mp ((reindexGerm (reindexGerm he0 r) q1).symm.trans (reindexGerm he q2))
  have hbeq := (germ_eq ..).mp ((reindexGerm (reindexGerm hb0 r) q1).symm.trans (reindexGerm hb q2))
  have h1 : germ r.stage (fun k => Mesh.integralAt (es0 (r k)) (bs0 (r k)) (fs0 k)) =
      germ m (fun k => Mesh.integralAt (es0 (r (q1 k))) (bs0 (r (q1 k))) (fs0 (q1 k))) :=
    reindexGerm rfl q1
  have h2 : germ j (fun k => Mesh.integralAt (es k) (bs k) (fs k)) =
      germ m (fun k => Mesh.integralAt (es (q2 k)) (bs (q2 k)) (fs (q2 k))) :=
    reindexGerm rfl q2
  rw [h1, h2]
  apply germ_eq.mpr
  filter_upwards [heeq, hbeq, hfeq] with k h1k h2k h3k
  rw [h1k, h2k, h3k]

/-- Key uniqueness theorem for `Mesh.lineSum`: any two representations on valid supports give the same residue. -/
theorem lineSum_eqMod_of_represents {G : Scale} {f : Hy ℝ → G.R} {b1 b2 : Hy ℝ}
    {u1 u2 : Arr (fixed ℝ) (fixed ℝ)}
    (hs1 : Mesh.Supported f b1) (hs2 : Mesh.Supported f b2)
    (hr1 : Mesh.Represents b1 f u1) (hr2 : Mesh.Represents b2 f u2) :
    G.EqMod (Mesh.lineSum b1 u1) (Mesh.lineSum b2 u2) := by
  let b := max (max b1 b2) 0
  have hb_mod : G.Mod b := mod_max (mod_max hs1.1 hs2.1) (mod_zero G)
  have hb_nn : 0 ≤ b := le_max_right _ _
  have hb1 : b1 ≤ b := (le_max_left b1 b2).trans (le_max_left _ 0)
  have hb2 : b2 ≤ b := (le_max_right b1 b2).trans (le_max_left _ 0)
  obtain ⟨j1, es1, bs1, he1, hb1_eq⟩ := hy_pair_germ Mesh.mesh b1
  obtain ⟨j2, bs2, bs, hb2_eq, hb_eq⟩ := hy_pair_germ b2 b
  let j0 := j1.joint j2
  let r1 := Reidx.grow (Stage.le_joint_left j1 j2)
  let r2 := Reidx.grow (Stage.le_joint_right j1 j2)
  have he' := reindexGerm he1.symm r1
  have hb1' := reindexGerm hb1_eq.symm r1
  have hb2' := reindexGerm hb2_eq.symm r2
  have hb' := reindexGerm hb_eq.symm r2
  obtain ⟨q1, f1, hf1⟩ := exists_pay ((tok_payload u1).trans (arrTok (fixedTok ℝ j0) (fixedTok ℝ j0)))
  obtain ⟨q2, f2, hf2⟩ := exists_pay ((tok_payload u2).trans (arrTok (fixedTok ℝ q1.stage) (fixedTok ℝ q1.stage)))
  let j := q2.stage
  have hej := reindexGerm (reindexGerm he' q1) q2
  have hb1j := reindexGerm (reindexGerm hb1' q1) q2
  have hb2j := reindexGerm (reindexGerm hb2' q1) q2
  have hbj := reindexGerm (reindexGerm hb' q1) q2
  have hf1j := payAt hf1.symm q2
  have hf2j := hf2.symm
  let es := fun k => es1 (r1 (q1 (q2 k)))
  let b1s := fun k => bs1 (r1 (q1 (q2 k)))
  let b2s := fun k => bs2 (r2 (q1 (q2 k)))
  let bss := fun k => bs (r2 (q1 (q2 k)))
  let g1 := fun k => f1 (q2 k)
  let g2 := fun k => f2 k
  rw [lineSum_at hej hb1j hf1j, lineSum_at hej hb2j hf2j]
  -- At every stage `k`, bound `|integralAt (es k) (b1s k) (g1 k) - integralAt (es k) (b2s k) (g2 k)|`
  -- by `((ticks (es k) (-bss k) (bss k)).card * es k) * max_i |diff i|`.
  let diffAt (k : Sample) (i : ℤ) : ℝ :=
    (if -b1s k < (i : ℝ) * es k ∧ (i : ℝ) * es k ≤ b1s k then g1 k ((i : ℝ) * es k) else 0) -
    (if -b2s k < (i : ℝ) * es k ∧ (i : ℝ) * es k ≤ b2s k then g2 k ((i : ℝ) * es k) else 0)
  have hpos_ev : ∀ᶠ k in base j, 0 < es k := by
    have hp := mesh_pos
    rw [hej, show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm] at hp
    exact (hyPred₂_iff (· < ·)).mp hp
  have hle1_ev : ∀ᶠ k in base j, b1s k ≤ bss k := by
    rw [hb1j, hbj] at hb1; exact (hyPred₂_iff (· ≤ ·)).mp hb1
  have hle2_ev : ∀ᶠ k in base j, b2s k ≤ bss k := by
    rw [hb2j, hbj] at hb2; exact (hyPred₂_iff (· ≤ ·)).mp hb2
  have hnn_ev : ∀ᶠ k in base j, 0 ≤ bss k := by
    rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm, hbj] at hb_nn
    exact (hyPred₂_iff (· ≤ ·)).mp hb_nn
  -- Pick maximizing tick `i_max k ∈ ticks (es k) (-bss k) (bss k)` of `|diffAt k i|`.
  let bestTick (k : Sample) : ℤ :=
    let S := Mesh.ticks (es k) (-bss k) (bss k)
    if h : S.Nonempty then (Finset.exists_max_image S (fun i => |diffAt k i|) h).choose else 0
  let iMax : Hy ℤ := germ j bestTick
  have hdiff_tiny : G.Tiny (germ j (fun k => |diffAt k (bestTick k)|)) := by
    -- Check the 4 cases of whether `tick iMax` is in `(-b1, b1]` and/or `(-b2, b2]`.
    have htick_eq : Mesh.tick iMax = germ j (fun k => (bestTick k : ℝ) * es k) := by
      unfold Mesh.tick; rw [hej]; change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) (germ j bestTick)) _ = _
      rw [hyMap_germ, hyMap₂_germ]
    have hu1_eq : (ieval u1 (Mesh.tick iMax) : Hy ℝ) = germ j (fun k => g1 k ((bestTick k : ℝ) * es k)) :=
      fixedPay (evalPay (fixedTok ℝ j) hf1j (payFixed (Mesh.tick iMax) htick_eq))
    have hu2_eq : (ieval u2 (Mesh.tick iMax) : Hy ℝ) = germ j (fun k => g2 k ((bestTick k : ℝ) * es k)) :=
      fixedPay (evalPay (fixedTok ℝ j) hf2j (payFixed (Mesh.tick iMax) htick_eq))
    have hterm1 : G.EqMod
        (germ j (fun k => if -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k
          then g1 k ((bestTick k : ℝ) * es k) else 0))
        (f (Mesh.tick iMax)).val := by
      by_cases h1 : -b1 < Mesh.tick iMax ∧ Mesh.tick iMax ≤ b1
      · have hev : ∀ᶠ k in base j, -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k := by
          have ha := h1.1; have hb' := h1.2
          rw [htick_eq, hb1j] at ha hb'
          have hneg : -germ j b1s = germ j (fun k => -b1s k) := hyMap_germ (fun x : ℝ => -x) _ _
          rw [hneg] at ha
          exact ((hyPred₂_iff (· < ·)).mp ha).and ((hyPred₂_iff (· ≤ ·)).mp hb')
        have hge : germ j (fun k => if -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k
            then g1 k ((bestTick k : ℝ) * es k) else 0) = ieval u1 (Mesh.tick iMax) := by
          rw [hu1_eq]; exact germ_eq.mpr (hev.mono fun k hk => ite_eq_left hk)
        rw [hge]; exact hr1 iMax h1.1 h1.2
      · have hf0 : f (Mesh.tick iMax) = 0 := hs1.2 _ h1
        have hev : ∀ᶠ k in base j, ¬ (-b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k) := by
          have hneg : -germ j b1s = germ j (fun k => -b1s k) := hyMap_germ (fun x : ℝ => -x) _ _
          have hc : (∀ᶠ k in base j, -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k) ∨
              (∀ᶠ k in base j, ¬ (-b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k)) :=
            (Ultrafilter.eventually_or (f := uf.map (trim j))).mp (Eventually.of_forall fun _ => Classical.em _)
          refine hc.resolve_left fun hpos => h1 ?_
          rw [htick_eq, hb1j, hneg]
          exact ⟨(hyPred₂_iff (· < ·)).mpr (hpos.mono fun _ h => h.1),
            (hyPred₂_iff (· ≤ ·)).mpr (hpos.mono fun _ h => h.2)⟩
        have hge : germ j (fun k => if -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k
            then g1 k ((bestTick k : ℝ) * es k) else 0) = 0 := by
          rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
          exact germ_eq.mpr (hev.mono fun k hk => ite_eq_right hk)
        rw [hge, hf0]; exact eqMod_refl 0
    have hterm2 : G.EqMod
        (germ j (fun k => if -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k
          then g2 k ((bestTick k : ℝ) * es k) else 0))
        (f (Mesh.tick iMax)).val := by
      by_cases h2 : -b2 < Mesh.tick iMax ∧ Mesh.tick iMax ≤ b2
      · have hev : ∀ᶠ k in base j, -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k := by
          have ha := h2.1; have hb' := h2.2
          rw [htick_eq, hb2j] at ha hb'
          have hneg : -germ j b2s = germ j (fun k => -b2s k) := hyMap_germ (fun x : ℝ => -x) _ _
          rw [hneg] at ha
          exact ((hyPred₂_iff (· < ·)).mp ha).and ((hyPred₂_iff (· ≤ ·)).mp hb')
        have hge : germ j (fun k => if -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k
            then g2 k ((bestTick k : ℝ) * es k) else 0) = ieval u2 (Mesh.tick iMax) := by
          rw [hu2_eq]; exact germ_eq.mpr (hev.mono fun k hk => ite_eq_left hk)
        rw [hge]; exact hr2 iMax h2.1 h2.2
      · have hf0 : f (Mesh.tick iMax) = 0 := hs2.2 _ h2
        have hev : ∀ᶠ k in base j, ¬ (-b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k) := by
          have hneg : -germ j b2s = germ j (fun k => -b2s k) := hyMap_germ (fun x : ℝ => -x) _ _
          have hc : (∀ᶠ k in base j, -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k) ∨
              (∀ᶠ k in base j, ¬ (-b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k)) :=
            (Ultrafilter.eventually_or (f := uf.map (trim j))).mp (Eventually.of_forall fun _ => Classical.em _)
          refine hc.resolve_left fun hpos => h2 ?_
          rw [htick_eq, hb2j, hneg]
          exact ⟨(hyPred₂_iff (· < ·)).mpr (hpos.mono fun _ h => h.1),
            (hyPred₂_iff (· ≤ ·)).mpr (hpos.mono fun _ h => h.2)⟩
        have hge : germ j (fun k => if -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k
            then g2 k ((bestTick k : ℝ) * es k) else 0) = 0 := by
          rw [show (0 : Hy ℝ) = germ j (fun _ => 0) from (germ_const _ _).symm]
          exact germ_eq.mpr (hev.mono fun k hk => ite_eq_right hk)
        rw [hge, hf0]; exact eqMod_refl 0
    have hdiff_eq : germ j (fun k => diffAt k (bestTick k)) =
        germ j (fun k => if -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k
          then g1 k ((bestTick k : ℝ) * es k) else 0) -
        germ j (fun k => if -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k
          then g2 k ((bestTick k : ℝ) * es k) else 0) :=
      (hyMap₂_germ (· - ·) _ _ _).symm
    have hsub_tiny : G.Tiny (germ j (fun k => diffAt k (bestTick k))) := by
      rw [hdiff_eq]
      have hsub : (germ j fun k => if -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k
          then g1 k ((bestTick k : ℝ) * es k) else 0) -
        (germ j fun k => if -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k
          then g2 k ((bestTick k : ℝ) * es k) else 0) =
        ((germ j fun k => if -b1s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b1s k
            then g1 k ((bestTick k : ℝ) * es k) else 0) - (f (Mesh.tick iMax)).val) +
        -((germ j fun k => if -b2s k < (bestTick k : ℝ) * es k ∧ (bestTick k : ℝ) * es k ≤ b2s k
            then g2 k ((bestTick k : ℝ) * es k) else 0) - (f (Mesh.tick iMax)).val) := by ring
      rw [hsub]
      exact tiny_add hterm1 (tiny_neg hterm2)
    have habs : germ j (fun k => |diffAt k (bestTick k)|) = |germ j (fun k => diffAt k (bestTick k))| :=
      (abs_germ j (fun k => diffAt k (bestTick k))).symm
    rw [habs]
    exact tiny_of_abs_le hsub_tiny (by rw [abs_abs])
  have hbound : |germ j (fun k => Mesh.integralAt (es k) (b1s k) (g1 k)) -
      germ j (fun k => Mesh.integralAt (es k) (b2s k) (g2 k))| ≤
      (2 * b + Mesh.mesh) * germ j (fun k => |diffAt k (bestTick k)|) := by
    have hlhs : |germ j (fun k => Mesh.integralAt (es k) (b1s k) (g1 k)) -
        germ j (fun k => Mesh.integralAt (es k) (b2s k) (g2 k))| =
        germ j (fun k => |Mesh.integralAt (es k) (b1s k) (g1 k) - Mesh.integralAt (es k) (b2s k) (g2 k)|) := by
      rw [show (germ j fun k => Mesh.integralAt (es k) (b1s k) (g1 k)) -
          (germ j fun k => Mesh.integralAt (es k) (b2s k) (g2 k)) =
          germ j (fun k => Mesh.integralAt (es k) (b1s k) (g1 k) - Mesh.integralAt (es k) (b2s k) (g2 k)) from
        hyMap₂_germ (· - ·) _ _ _, abs_germ]
    have hrhs : (2 * b + Mesh.mesh) * germ j (fun k => |diffAt k (bestTick k)|) =
        germ j (fun k => (2 * bss k + es k) * |diffAt k (bestTick k)|) := by
      rw [hbj, hej, show (2 : Hy ℝ) = germ j (fun _ => 2) from (germ_const _ _).symm]
      change hyMap₂ (· * ·) (hyMap₂ (· + ·) (hyMap₂ (· * ·) _ _) _) _ = _
      rw [hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
    rw [hlhs, hrhs]
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hpos_ev, hle1_ev, hle2_ev, hnn_ev] with k hpos hl1 hl2 hnn
    have hrest (c : ℝ) (hc : c ≤ bss k) (g : ℝ → ℝ) :
        Mesh.integralAt (es k) c g =
          ∑ i ∈ Mesh.ticks (es k) (-bss k) (bss k),
            es k * (if -c < (i : ℝ) * es k ∧ (i : ℝ) * es k ≤ c then g ((i : ℝ) * es k) else 0) := by
      have hf : (Mesh.ticks (es k) (-bss k) (bss k)).filter
          (fun i : ℤ => -c < (i : ℝ) * es k ∧ (i : ℝ) * es k ≤ c) = Mesh.ticks (es k) (-c) c := by
        ext i
        rw [Finset.mem_filter, ticks_mem hpos, ticks_mem hpos, and_iff_right_iff_imp]
        exact fun ⟨hx, hy⟩ => ⟨(neg_le_neg hc).trans_lt hx, hy.trans hc⟩
      unfold Mesh.integralAt
      rw [← hf, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by split <;> ring
    rw [hrest (b1s k) hl1 (g1 k), hrest (b2s k) hl2 (g2 k), ← Finset.sum_sub_distrib]
    have hsum_eq : ∑ i ∈ Mesh.ticks (es k) (-bss k) (bss k),
        (es k * (if -b1s k < (i : ℝ) * es k ∧ (i : ℝ) * es k ≤ b1s k then g1 k ((i : ℝ) * es k) else 0) -
         es k * (if -b2s k < (i : ℝ) * es k ∧ (i : ℝ) * es k ≤ b2s k then g2 k ((i : ℝ) * es k) else 0)) =
        ∑ i ∈ Mesh.ticks (es k) (-bss k) (bss k), es k * diffAt k i :=
      Finset.sum_congr rfl fun i _ => by simp only [diffAt, mul_sub]
    rw [hsum_eq]
    by_cases hne : (Mesh.ticks (es k) (-bss k) (bss k)).Nonempty
    · have hmax : ∀ i ∈ Mesh.ticks (es k) (-bss k) (bss k), |diffAt k i| ≤ |diffAt k (bestTick k)| := by
        intro i hi
        dsimp only [bestTick]
        rw [dite_eq_left hne]
        exact (Finset.exists_max_image (Mesh.ticks (es k) (-bss k) (bss k)) (fun i => |diffAt k i|) hne).choose_spec.2 i hi
      calc
        |∑ i ∈ Mesh.ticks (es k) (-bss k) (bss k), es k * diffAt k i|
            ≤ ∑ i ∈ Mesh.ticks (es k) (-bss k) (bss k), |es k * diffAt k i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Mesh.ticks (es k) (-bss k) (bss k), es k * |diffAt k (bestTick k)| := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_of_pos hpos]
            exact mul_le_mul_of_nonneg_left (hmax i hi) hpos.le
        _ = ((Mesh.ticks (es k) (-bss k) (bss k)).card : ℝ) * es k * |diffAt k (bestTick k)| := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * bss k + es k) * |diffAt k (bestTick k)| :=
            mul_le_mul_of_nonneg_right (ticks_mass_le hpos hnn) (abs_nonneg _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      exact mul_nonneg (by linarith) (abs_nonneg _)
  have hmod_fac : G.Mod (2 * b + Mesh.mesh) :=
    mod_add (mod_mul (mod_two G) hb_mod) (mod_of_tiny (mesh_tiny G))
  have hprod_tiny : G.Tiny ((2 * b + Mesh.mesh) * germ j (fun k => |diffAt k (bestTick k)|)) := by
    rw [mul_comm]; exact tiny_mul_mod hdiff_tiny hmod_fac
  exact tiny_of_abs_le hprod_tiny (hbound.trans (le_abs_self _))

theorem lineSum_mod {G : Scale} {f : Hy ℝ → G.R} {b : Hy ℝ} {u : Arr (fixed ℝ) (fixed ℝ)}
    (hs : Mesh.Supported f b) (hr : Mesh.Represents b f u) :
    G.Mod (Mesh.lineSum b u) := by
  obtain ⟨j2, es2, bs2, he2, hb2⟩ := hy_pair_germ Mesh.mesh b
  obtain ⟨r2, us2, hu2⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j2) (fixedTok ℝ j2)))
  have he2' := reindexGerm he2.symm r2
  have hb2' := reindexGerm hb2.symm r2
  rw [lineSum_at he2' hb2' hu2.symm]
  let best (k : Sample) : ℤ :=
    let S := Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))
    if h : S.Nonempty then (Finset.exists_max_image S (fun i => |us2 k (i * es2 (r2 k))|) h).choose else 0
  let i0 : Hy ℤ := germ r2.stage best
  have htick : Mesh.tick i0 = germ r2.stage (fun k => (best k : ℝ) * es2 (r2 k)) := by
    unfold Mesh.tick; rw [he2']; change hyMap₂ (· * ·) (hyMap (fun z : ℤ => (z : ℝ)) _) _ = _
    rw [hyMap_germ, hyMap₂_germ]
  have hu_i0 : (ieval u (Mesh.tick i0) : Hy ℝ) = germ r2.stage (fun k => us2 k ((best k : ℝ) * es2 (r2 k))) :=
    fixedPay (evalPay (fixedTok ℝ r2.stage) hu2.symm (payFixed (Mesh.tick i0) htick))
  have hM_mod : G.Mod (germ r2.stage (fun k => if (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
      then |us2 k ((best k : ℝ) * es2 (r2 k))| else 0)) := by
    by_cases hne_ev : ∀ᶠ k in base r2.stage, (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
    · have heq' : germ r2.stage (fun k => if (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
          then |us2 k ((best k : ℝ) * es2 (r2 k))| else 0) = |ieval u (Mesh.tick i0)| := by
        rw [hu_i0, abs_germ]
        exact germ_eq.mpr (hne_ev.mono fun k hk => ite_eq_left hk)
      rw [heq']
      have hpos_ev : ∀ᶠ k in base r2.stage, 0 < es2 (r2 k) := by
        have hp := mesh_pos; rw [he2', show (0 : Hy ℝ) = germ r2.stage (fun _ => 0) from (germ_const _ _).symm] at hp
        exact (hyPred₂_iff (· < ·)).mp hp
      have hmem_ev : ∀ᶠ k in base r2.stage,
          -bs2 (r2 k) < (best k : ℝ) * es2 (r2 k) ∧ (best k : ℝ) * es2 (r2 k) ≤ bs2 (r2 k) := by
        filter_upwards [hne_ev, hpos_ev] with k hk hp
        have hmem : best k ∈ Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k)) := by
          dsimp only [best]; rw [dite_eq_left hk]
          exact (Finset.exists_max_image (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k)))
            (fun i => |us2 k ((i : ℝ) * es2 (r2 k))|) hk).choose_spec.1
        exact (ticks_mem hp).mp hmem
      have hneg : -b = germ r2.stage (fun k => -bs2 (r2 k)) := by rw [hb2']; exact hyMap_germ (fun x : ℝ => -x) _ _
      have ha : -b < Mesh.tick i0 := by rw [hneg, htick]; exact (hyPred₂_iff (· < ·)).mpr (hmem_ev.mono fun _ h => h.1)
      have hb' : Mesh.tick i0 ≤ b := by rw [hb2', htick]; exact (hyPred₂_iff (· ≤ ·)).mpr (hmem_ev.mono fun _ h => h.2)
      have hmu : G.Mod (ieval u (Mesh.tick i0)) := by
        have h := mod_add (mod_of_tiny (hr i0 ha hb')) (mod_mem (f (Mesh.tick i0)).property)
        change G.Mod (ieval u (Mesh.tick i0) - (f (Mesh.tick i0)).val + (f (Mesh.tick i0)).val) at h
        rwa [sub_add_cancel] at h
      exact mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp hmu)
    · have hno : ∀ᶠ k in base r2.stage, ¬ (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty := by
        have hc : (∀ᶠ k in base r2.stage, (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty) ∨
            (∀ᶠ k in base r2.stage, ¬ (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty) :=
          (Ultrafilter.eventually_or (f := uf.map (trim r2.stage))).mp (Eventually.of_forall fun _ => Classical.em _)
        exact hc.resolve_left hne_ev
      have h0 : germ r2.stage (fun k => if (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
          then |us2 k ((best k : ℝ) * es2 (r2 k))| else 0) = 0 := by
        rw [show (0 : Hy ℝ) = germ r2.stage (fun _ => 0) from (germ_const _ _).symm]
        exact germ_eq.mpr (hno.mono fun k hk => ite_eq_right hk)
      rw [h0]; exact mod_zero G
  have hfac : G.Mod (2 * max b 0 + Mesh.mesh) :=
    mod_add (mod_mul (mod_two G) (mod_max hs.1 (mod_zero G))) (mod_of_tiny (mesh_tiny G))
  obtain ⟨n, hn⟩ := mod_iff.mp (mod_mul hfac hM_mod)
  refine mod_iff.mpr ⟨n, le_trans ?_ hn⟩
  have hle : |germ r2.stage (fun k => Mesh.integralAt (es2 (r2 k)) (bs2 (r2 k)) (us2 k))| ≤
      (2 * max b 0 + Mesh.mesh) *
      germ r2.stage (fun k => if (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
        then |us2 k ((best k : ℝ) * es2 (r2 k))| else 0) := by
    have hl : |germ r2.stage (fun k => Mesh.integralAt (es2 (r2 k)) (bs2 (r2 k)) (us2 k))| =
        germ r2.stage (fun k => |Mesh.integralAt (es2 (r2 k)) (bs2 (r2 k)) (us2 k)|) := abs_germ _ _
    have hr' : (2 * max b 0 + Mesh.mesh) *
        germ r2.stage (fun k => if (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
          then |us2 k ((best k : ℝ) * es2 (r2 k))| else 0) =
        germ r2.stage (fun k => (2 * max (bs2 (r2 k)) 0 + es2 (r2 k)) *
          (if (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
            then |us2 k ((best k : ℝ) * es2 (r2 k))| else 0)) := by
      rw [hb2', he2', show (0 : Hy ℝ) = germ r2.stage (fun _ => 0) from (germ_const _ _).symm,
        show (2 : Hy ℝ) = germ r2.stage (fun _ => 2) from (germ_const _ _).symm]
      change hyMap₂ (· * ·) (hyMap₂ (· + ·) (hyMap₂ (· * ·) _ (hyMap₂ max _ _)) _) _ = _
      rw [hyMap₂_germ, hyMap₂_germ, hyMap₂_germ, hyMap₂_germ]
    rw [hl, hr']
    have hpos_ev : ∀ᶠ k in base r2.stage, 0 < es2 (r2 k) := by
      have hp := mesh_pos; rw [he2', show (0 : Hy ℝ) = germ r2.stage (fun _ => 0) from (germ_const _ _).symm] at hp
      exact (hyPred₂_iff (· < ·)).mp hp
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hpos_ev] with k hpos
    by_cases hk : (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).Nonempty
    · rw [ite_eq_left hk]
      have hnn : 0 ≤ bs2 (r2 k) := by
        obtain ⟨i, hi⟩ := hk
        have hm := (ticks_mem hpos).mp hi
        linarith
      rw [max_eq_left hnn]
      calc
        |Mesh.integralAt (es2 (r2 k)) (bs2 (r2 k)) (us2 k)|
            ≤ Mesh.integralAt (es2 (r2 k)) (bs2 (r2 k)) (fun x => |us2 k x|) := integralAt_abs_le hpos _
        _ ≤ ∑ _ ∈ Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k)),
              es2 (r2 k) * |us2 k ((best k : ℝ) * es2 (r2 k))| := by
            refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ hpos.le
            dsimp only [best]; rw [dite_eq_left hk]
            exact (Finset.exists_max_image (Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k)))
              (fun j => |us2 k ((j : ℝ) * es2 (r2 k))|) hk).choose_spec.2 i hi
        _ = ((Mesh.ticks (es2 (r2 k)) (-bs2 (r2 k)) (bs2 (r2 k))).card : ℝ) * es2 (r2 k) *
              |us2 k ((best k : ℝ) * es2 (r2 k))| := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (2 * bs2 (r2 k) + es2 (r2 k)) * |us2 k ((best k : ℝ) * es2 (r2 k))| :=
            mul_le_mul_of_nonneg_right (ticks_mass_le hpos hnn) (abs_nonneg _)
    · rw [ite_eq_right hk, mul_zero]
      unfold Mesh.integralAt
      rw [Finset.not_nonempty_iff_eq_empty.mp hk, Finset.sum_empty, abs_zero]
  exact hle.trans (le_abs_self _)

theorem mesh_integral_eq {G : Scale} {f : Hy ℝ → G.R} {b : Hy ℝ} {u : Arr (fixed ℝ) (fixed ℝ)}
    (hs : Mesh.Supported f b) (hr : Mesh.Represents b f u) :
    Mesh.integral f = res G (Mesh.lineSum b u) := by
  have h1 : ∃ c, Mesh.Supported f c := ⟨b, hs⟩
  unfold Mesh.integral
  rw [dite_eq_left h1]
  obtain ⟨j1, bs, hb⟩ := hy_single_germ b
  obtain ⟨r, us, hu⟩ := exists_pay ((tok_payload u).trans (arrTok (fixedTok ℝ j1) (fixedTok ℝ j1)))
  have hbr := reindexGerm hb.symm r
  let vs : Sample → ℝ → ℝ := fun k x => if -bs (r k) < x ∧ x ≤ bs (r k) then us k x else 0
  let v : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ r.stage) (fixedTok ℝ r.stage)) vs
  have hv_pay : payload v = pay r.stage vs := payPack _ _
  have hv : Mesh.Represents h1.choose f v := by
    intro i _ _
    by_cases hi : -b < Mesh.tick i ∧ Mesh.tick i ≤ b
    · have hev_eq : (ieval v (Mesh.tick i) : Hy ℝ) = ieval u (Mesh.tick i) := by
        obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r.stage))
        have hte : Mesh.tick i = germ q.stage ts := fixedPay (x := (Mesh.tick i : fixed ℝ)) hts.symm
        have h1' := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hv_pay q) hts.symm)
        have h2' := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu.symm q) hts.symm)
        rw [h1', h2']
        have hneg : -b = germ q.stage (fun k => -bs (r (q k))) := by
          rw [reindexGerm hbr q]; exact hyMap_germ (fun x : ℝ => -x) _ _
        have ha := hi.1; have hb' := hi.2
        rw [hneg, hte] at ha; rw [reindexGerm hbr q, hte] at hb'
        exact germ_eq.mpr ((((hyPred₂_iff (· < ·)).mp ha).and ((hyPred₂_iff (· ≤ ·)).mp hb')).mono
          fun k hk => ite_eq_left hk)
      rw [hev_eq]; exact hr i hi.1 hi.2
    · have hf0 : f (Mesh.tick i) = 0 := hs.2 _ hi
      have hev0 : (ieval v (Mesh.tick i) : Hy ℝ) = 0 := by
        obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ r.stage))
        have hte : Mesh.tick i = germ q.stage ts := fixedPay (x := (Mesh.tick i : fixed ℝ)) hts.symm
        have h1' := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hv_pay q) hts.symm)
        rw [h1', show (0 : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        have hneg : -b = germ q.stage (fun k => -bs (r (q k))) := by
          rw [reindexGerm hbr q]; exact hyMap_germ (fun x : ℝ => -x) _ _
        have hc : (∀ᶠ k in base q.stage, -bs (r (q k)) < ts k ∧ ts k ≤ bs (r (q k))) ∨
            (∀ᶠ k in base q.stage, ¬ (-bs (r (q k)) < ts k ∧ ts k ≤ bs (r (q k)))) :=
          (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp (Eventually.of_forall fun _ => Classical.em _)
        have hno := hc.resolve_left fun hpos => hi (by
          rw [hneg, reindexGerm hbr q, hte]
          exact ⟨(hyPred₂_iff (· < ·)).mpr (hpos.mono fun _ h => h.1),
            (hyPred₂_iff (· ≤ ·)).mpr (hpos.mono fun _ h => h.2)⟩)
        exact germ_eq.mpr (hno.mono fun k hk => ite_eq_right hk)
      rw [hev0, hf0]; exact eqMod_refl 0
  have h2 : ∃ w, Mesh.Represents h1.choose f w := ⟨v, hv⟩
  rw [dite_eq_left h2]
  have heq := lineSum_eqMod_of_represents h1.choose_spec hs h2.choose_spec hr
  exact res_of_eqMod (eqMod_trans heq (res_approx (lineSum_mod hs hr)))

theorem mesh_integral_stair {G : Scale} {a : Hy ℝ} (ma : G.Mod a) (w : G.R) :
    Mesh.integral (fun t : Hy ℝ => (if t ≤ a then w else 0) - (if t ≤ 0 then w else 0)) =
      res G a * w := by
  let b : Hy ℝ := max |a| 1
  have mb : G.Mod b := mod_max (mod_iff.mpr (by simpa [abs_abs] using mod_iff.mp ma)) (mod_one G)
  have ha_le : |a| ≤ b := le_max_left _ _
  have h1_le : 1 ≤ b := le_max_right _ _
  have hsupp : Mesh.Supported (fun t : Hy ℝ => (if t ≤ a then w else 0) - (if t ≤ 0 then w else 0)) b := by
    refine ⟨mb, fun t ht => ?_⟩
    rcases le_or_gt t (-b) with h | h
    · have hta : t ≤ a := h.trans (by linarith [(abs_le.mp ha_le).1])
      have ht0 : t ≤ 0 := h.trans (by linarith)
      simp [hta, ht0]
    · have hgt : b < t := by by_contra hle; exact ht ⟨h, not_lt.mp hle⟩
      have hna : ¬ t ≤ a := not_le.mpr (((abs_le.mp ha_le).2).trans_lt hgt)
      have hn0 : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_lt (by linarith) hgt)
      simp [hna, hn0]
  obtain ⟨j, as, ws, ha_eq, hw_eq⟩ := hy_pair_germ a w.val
  let us : Sample → ℝ → ℝ := fun k t => (if t ≤ as k then ws k else 0) - (if t ≤ 0 then ws k else 0)
  let u : Arr (fixed ℝ) (fixed ℝ) := pack (arrTok (fixedTok ℝ j) (fixedTok ℝ j)) us
  have hu_pay : payload u = pay j us := payPack _ _
  have hrep : Mesh.Represents b (fun t : Hy ℝ => (if t ≤ a then w else 0) - (if t ≤ 0 then w else 0)) u := by
    intro i _ _
    obtain ⟨q, ts, hts⟩ := exists_pay ((tok_payload (I := fixed ℝ) (Mesh.tick i)).trans (fixedTok ℝ j))
    have hte : Mesh.tick i = germ q.stage ts := fixedPay (x := (Mesh.tick i : fixed ℝ)) hts.symm
    have hue := fixedPay (evalPay (fixedTok ℝ q.stage) (payAt hu_pay q) hts.symm)
    rw [hue]
    have hite (c : Hy ℝ) (cs : Sample → ℝ) (hc : c = germ q.stage cs) :
        germ q.stage (fun k => if ts k ≤ cs k then ws (q k) else 0) =
          (if Mesh.tick i ≤ c then w else 0).val := by
      by_cases hle : Mesh.tick i ≤ c
      · rw [ite_eq_left hle, reindexGerm hw_eq.symm q]
        rw [hte, hc] at hle
        exact germ_eq.mpr (((hyPred₂_iff (· ≤ ·)).mp hle).mono fun k hk => ite_eq_left hk)
      · rw [ite_eq_right hle, show ((0 : G.R).val : Hy ℝ) = germ q.stage (fun _ => 0) from (germ_const _ _).symm]
        have hgt : ∀ᶠ k in base q.stage, ¬ ts k ≤ cs k := by
          have hc' : (∀ᶠ k in base q.stage, ts k ≤ cs k) ∨ (∀ᶠ k in base q.stage, ¬ ts k ≤ cs k) :=
            (Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp (Eventually.of_forall fun _ => Classical.em _)
          exact hc'.resolve_left fun hle' => hle (by rw [hte, hc]; exact (hyPred₂_iff (· ≤ ·)).mpr hle')
        exact germ_eq.mpr (hgt.mono fun k hk => ite_eq_right hk)
    have hsub : germ q.stage (fun k => us (q k) (ts k)) =
        germ q.stage (fun k => if ts k ≤ as (q k) then ws (q k) else 0) -
        germ q.stage (fun k => if ts k ≤ 0 then ws (q k) else 0) :=
      (hyMap₂_germ (· - ·) _ _ _).symm
    rw [hsub, hite a (fun k => as (q k)) (reindexGerm ha_eq.symm q),
      hite 0 (fun _ => 0) (germ_const _ _).symm]
    exact eqMod_refl _
  rw [mesh_integral_eq hsupp hrep]
  obtain ⟨j2, es2, bs2, he2, hb2⟩ := hy_pair_germ Mesh.mesh b
  let m := j.joint j2
  let q1 := Reidx.grow (Stage.le_joint_left j j2)
  let q2 := Reidx.grow (Stage.le_joint_right j j2)
  rw [lineSum_at (reindexGerm he2.symm q2) (reindexGerm hb2.symm q2) (payAt hu_pay q1)]
  apply res_of_eqMod
  have ha_m : a = germ m (fun k => as (q1 k)) := reindexGerm ha_eq.symm q1
  have hw_m : w.val = germ m (fun k => ws (q1 k)) := reindexGerm hw_eq.symm q1
  have he_m : Mesh.mesh = germ m (fun k => es2 (q2 k)) := reindexGerm he2.symm q2
  have hb_m : b = germ m (fun k => bs2 (q2 k)) := reindexGerm hb2.symm q2
  have hpos_ev : ∀ᶠ k in base m, 0 < es2 (q2 k) := by
    have hp := mesh_pos; rw [he_m, show (0 : Hy ℝ) = germ m (fun _ => 0) from (germ_const _ _).symm] at hp
    exact (hyPred₂_iff (· < ·)).mp hp
  have ha_ev : ∀ᶠ k in base m, |as (q1 k)| ≤ bs2 (q2 k) := by
    have h := ha_le
    rw [ha_m, hb_m, abs_germ] at h
    exact (hyPred₂_iff (· ≤ ·)).mp h
  have h1_ev : ∀ᶠ k in base m, 1 ≤ bs2 (q2 k) := by
    have h := h1_le
    rw [show (1 : Hy ℝ) = germ m (fun _ => 1) from (germ_const _ _).symm, hb_m] at h
    exact (hyPred₂_iff (· ≤ ·)).mp h
  have hbound : |germ m (fun k => Mesh.integralAt (es2 (q2 k)) (bs2 (q2 k)) (us (q1 k))) - a * w.val| ≤
      2 * Mesh.mesh * |w.val| := by
    have hl : |germ m (fun k => Mesh.integralAt (es2 (q2 k)) (bs2 (q2 k)) (us (q1 k))) - a * w.val| =
        germ m (fun k => |Mesh.integralAt (es2 (q2 k)) (bs2 (q2 k)) (us (q1 k)) - as (q1 k) * ws (q1 k)|) := by
      rw [ha_m, hw_m]
      have hmul : germ m (fun k => as (q1 k)) * germ m (fun k => ws (q1 k)) =
          germ m (fun k => as (q1 k) * ws (q1 k)) := hyMap₂_germ (· * ·) _ _ _
      rw [hmul, show (germ m fun k => Mesh.integralAt (es2 (q2 k)) (bs2 (q2 k)) (us (q1 k))) -
          (germ m fun k => as (q1 k) * ws (q1 k)) =
          germ m (fun k => Mesh.integralAt (es2 (q2 k)) (bs2 (q2 k)) (us (q1 k)) - as (q1 k) * ws (q1 k)) from
        hyMap₂_germ (· - ·) _ _ _, abs_germ]
    have hr' : 2 * Mesh.mesh * |w.val| = germ m (fun k => 2 * es2 (q2 k) * |ws (q1 k)|) := by
      rw [he_m, hw_m, abs_germ, show (2 : Hy ℝ) = germ m (fun _ => 2) from (germ_const _ _).symm]
      change hyMap₂ (· * ·) (hyMap₂ (· * ·) _ _) _ = _
      rw [hyMap₂_germ, hyMap₂_germ]
    rw [hl, hr']
    apply (hyPred₂_iff (· ≤ ·)).mpr
    filter_upwards [hpos_ev, ha_ev, h1_ev] with k hpos ha_k h1_k
    have hstep (c : ℝ) (hc : |c| ≤ bs2 (q2 k)) :
        ∑ i ∈ Mesh.ticks (es2 (q2 k)) (-bs2 (q2 k)) (bs2 (q2 k)),
          es2 (q2 k) * (if (i : ℝ) * es2 (q2 k) ≤ c then ws (q1 k) else 0) =
        ((⌊c / es2 (q2 k)⌋ : ℝ) - (⌊-bs2 (q2 k) / es2 (q2 k)⌋ : ℝ)) * es2 (q2 k) * ws (q1 k) := by
      have hf : (Mesh.ticks (es2 (q2 k)) (-bs2 (q2 k)) (bs2 (q2 k))).filter
          (fun i : ℤ => (i : ℝ) * es2 (q2 k) ≤ c) = Mesh.ticks (es2 (q2 k)) (-bs2 (q2 k)) c := by
        ext i; rw [Finset.mem_filter, ticks_mem hpos, ticks_mem hpos]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans (abs_le.mp hc).2⟩, h2⟩⟩
      have hite : ∀ i ∈ Mesh.ticks (es2 (q2 k)) (-bs2 (q2 k)) (bs2 (q2 k)),
          es2 (q2 k) * (if (i : ℝ) * es2 (q2 k) ≤ c then ws (q1 k) else 0) =
          if (i : ℝ) * es2 (q2 k) ≤ c then es2 (q2 k) * ws (q1 k) else 0 := fun i _ => by split <;> ring
      rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul,
        Mesh.ticks, Int.card_Ioc]
      have hle : ⌊-bs2 (q2 k) / es2 (q2 k)⌋ ≤ ⌊c / es2 (q2 k)⌋ :=
        Int.floor_mono (div_le_div_of_nonneg_right (abs_le.mp hc).1 hpos.le)
      have hz : ((⌊c / es2 (q2 k)⌋ - ⌊-bs2 (q2 k) / es2 (q2 k)⌋).toNat : ℤ) =
          ⌊c / es2 (q2 k)⌋ - ⌊-bs2 (q2 k) / es2 (q2 k)⌋ := Int.toNat_of_nonneg (by omega)
      have hr_eq : ((⌊c / es2 (q2 k)⌋ - ⌊-bs2 (q2 k) / es2 (q2 k)⌋).toNat : ℝ) =
          (⌊c / es2 (q2 k)⌋ : ℝ) - (⌊-bs2 (q2 k) / es2 (q2 k)⌋ : ℝ) := by exact_mod_cast hz
      rw [hr_eq]; ring
    have h0_le : |(0 : ℝ)| ≤ bs2 (q2 k) := by rw [abs_zero]; linarith
    have hint : Mesh.integralAt (es2 (q2 k)) (bs2 (q2 k)) (us (q1 k)) =
        ((⌊as (q1 k) / es2 (q2 k)⌋ : ℝ) - (⌊(0 : ℝ) / es2 (q2 k)⌋ : ℝ)) * es2 (q2 k) * ws (q1 k) := by
      unfold Mesh.integralAt us
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [hstep (as (q1 k)) ha_k, hstep 0 h0_le]
      ring
    rw [hint, zero_div, Int.floor_zero, Int.cast_zero, sub_zero]
    have hfl := floor_mul_bounds hpos (as (q1 k))
    have hsub : |(⌊as (q1 k) / es2 (q2 k)⌋ : ℝ) * es2 (q2 k) - as (q1 k)| ≤ es2 (q2 k) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show (⌊as (q1 k) / es2 (q2 k)⌋ : ℝ) * es2 (q2 k) * ws (q1 k) - as (q1 k) * ws (q1 k) =
      ((⌊as (q1 k) / es2 (q2 k)⌋ : ℝ) * es2 (q2 k) - as (q1 k)) * ws (q1 k) by ring, abs_mul]
    calc
      |(⌊as (q1 k) / es2 (q2 k)⌋ : ℝ) * es2 (q2 k) - as (q1 k)| * |ws (q1 k)|
          ≤ es2 (q2 k) * |ws (q1 k)| := mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
      _ ≤ 2 * es2 (q2 k) * |ws (q1 k)| := by nlinarith [abs_nonneg (ws (q1 k))]
  have ht1 : G.Tiny (2 * Mesh.mesh * |w.val|) := by
    have hmw : G.Mod |w.val| := mod_iff.mpr (by
      obtain ⟨n, hn⟩ := mod_iff.mp (mod_mem w.property)
      exact ⟨n, by rwa [abs_abs]⟩)
    have hm : G.Mod (2 * |w.val|) := mod_mul (mod_two G) hmw
    rw [show 2 * Mesh.mesh * |w.val| = Mesh.mesh * (2 * |w.val|) by ring]
    exact tiny_mul_mod (mesh_tiny G) hm
  have ht2 : G.EqMod (a * w.val) (res G a * w).val := by
    change G.Tiny (a * w.val - (res G a).val * w.val)
    rw [← sub_mul]
    exact tiny_mul_mod (res_approx ma) (mod_mem w.property)
  exact eqMod_trans (tiny_of_abs_le ht1 (hbound.trans (le_abs_self _))) ht2

end MeshCalc

/-! ## 2. Grain utilities and Flag cone operations (`const`, `zero`, `inf`, `sup`, `combine`, `add`, `rescore`, `shift`, `scale`, `Sector.see`) -/

section FlagOps
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}

def grainSingle (a : Hy ℝ) (ma : G.Mod a) : W3.Grain G := by
  let s : HFinset (fixed ℝ) :=
    pack (finsetTok (fixedTok ℝ (hy_single_germ a).choose)) (fun k => {(hy_single_germ a).choose_spec.choose k})
  have hs : payload s = pay (hy_single_germ a).choose (fun k => {(hy_single_germ a).choose_spec.choose k}) :=
    payPack _ _
  have ha_eq : a = germ (hy_single_germ a).choose (hy_single_germ a).choose_spec.choose :=
    (hy_single_germ a).choose_spec.choose_spec.symm
  have hmem : ∀ x : Hy ℝ, HFinset.mem x s ↔ x = a := by
    intro x
    obtain ⟨r, xs, hx⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans (fixedTok ℝ (hy_single_germ a).choose))
    rw [memPay (x := (show fixed ℝ from x)) hx.symm (payAt hs r)]
    have hx_eq : x = germ r.stage xs := fixedPay (x := (x : fixed ℝ)) hx.symm
    have ha_r : a = germ r.stage (fun k => (hy_single_germ a).choose_spec.choose (r k)) := reindexGerm ha_eq r
    have heq_iff : x = a ↔ germ r.stage xs = germ r.stage (fun k => (hy_single_germ a).choose_spec.choose (r k)) :=
      ⟨fun h => hx_eq.symm.trans (h.trans ha_r), fun h => hx_eq.trans (h.trans ha_r.symm)⟩
    rw [heq_iff, germ_eq]
    exact ⟨fun h => h.mono fun k hk => Finset.mem_singleton.mp hk,
      fun h => h.mono fun k hk => Finset.mem_singleton.mpr hk⟩
  have hlight : Light G s := by
    refine ⟨?_⟩
    have hc : HFinset.card s = 1 := by
      have hcp := cardPay (fixedTok ℝ (hy_single_germ a).choose) hs
      rw [hcp, show (1 : Hy ℕ) = germ _ (fun _ => 1) from (germ_const _ _).symm]
      exact germ_eq.mpr (Eventually.of_forall fun _ => Finset.card_singleton _)
    rw [hc, real_one_nat]; exact mod_one G
  exact ⟨s, hlight, ⟨a, (hmem a).mpr rfl⟩, fun {x} hx => by rw [(hmem x).mp hx]; exact ma⟩

private theorem truth_le_real (a b : Hy ℝ) :
    Truth (hyMap₂ (fun x y : ℝ => x ≤ y) a b) ↔ a ≤ b := by
  obtain ⟨j, fa, fb, rfl, rfl⟩ := hy_pair_germ a b
  rw [hyMap₂_germ]
  have htr : Truth (germ j (fun k => fa k ≤ fb k)) ↔ ∀ᶠ k in base j, fa k ≤ fb k := by
    have h1 : Truth (germ j (fun k => fa k ≤ fb k)) ↔
        germ j (fun k => fa k ≤ fb k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1, germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]
  exact (hyPred₂_iff (· ≤ ·)).symm

/-- Constant flag on `V` at level `a`. -/
def flagConst (V : C.Obj) (a : Hy ℝ) (ma : G.Mod a) : Flag V where
  cut t := if t ≤ a then ⊤ else ⊥
  legal := by
    apply ErXtrClean.legal_iff.mpr
    have hle_p : ∃ q : Arr (fixed ℝ) (fixed Prop), ∀ t : Hy ℝ, Truth (ieval q t) ↔ t ≤ a := by
      obtain ⟨q, hq⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x ≤ y)
        ⟨iid (fixed ℝ), funext fun t => (idEval (fixed ℝ) t).symm⟩ (internalConst (fixed ℝ) (B := fixed ℝ) a)
      exact ⟨q, fun t => by rw [← congrFun hq t]; exact truth_le_real t a⟩
    exact legalFam_ite_sub hle_p (legalFam_const_sub (⊤ : V.Sub)) (legalFam_const_sub (⊥ : V.Sub))
  support := by
    refine ⟨grainSingle a ma, ?_⟩
    have hmem : HFinset.mem a (grainSingle a ma).points := by
      obtain ⟨x, hx⟩ := (grainSingle a ma).nonempty
      have heq : x = a := by
        unfold grainSingle at hx
        dsimp only at hx
        let s : HFinset (fixed ℝ) :=
          pack (finsetTok (fixedTok ℝ (hy_single_germ a).choose)) (fun k => {(hy_single_germ a).choose_spec.choose k})
        have hs_pay : payload s = pay (hy_single_germ a).choose (fun k => {(hy_single_germ a).choose_spec.choose k}) :=
          payPack _ _
        obtain ⟨r, xs, hxp⟩ := exists_pay ((tok_payload (I := fixed ℝ) x).trans
          (fixedTok ℝ (hy_single_germ a).choose))
        have hp := (memPay (x := (x : fixed ℝ)) hxp.symm (payAt hs_pay r)).mp hx
        have hxe : x = germ r.stage xs := fixedPay (x := (x : fixed ℝ)) hxp.symm
        have ha_r : a = germ r.stage (fun k => (hy_single_germ a).choose_spec.choose (r k)) :=
          reindexGerm (hy_single_germ a).choose_spec.choose_spec.symm r
        exact hxe.trans ((germ_eq.mpr (hp.mono fun _ hk => Finset.mem_singleton.mp hk)).trans ha_r.symm)
      rwa [heq] at hx
    exact {
      le := fun {t u} h => by
        by_cases ht : t ≤ a
        · rw [ite_eq_left ht, ite_eq_left (h a hmem ht)]
        · rw [ite_eq_right ht]; exact bot_le
      full := fun {t} h => ite_eq_left (h a hmem)
      empty := fun {t} h => ite_eq_right (not_le.mpr (h a hmem))
    }

def flagZero (V : C.Obj) : Flag V := flagConst V 0 (mod_zero G)

theorem flagZero_isZero (V : C.Obj) : (flagZero V).IsZero := fun _ => rfl

/-- Sector pullback of a flag (`Sector.see`). -/
def sectorSee (s : Sector V) (X : Flag V) : Flag s.obj where
  cut t := down s (X.cut t)
  legal := by
    apply ErXtrClean.legal_iff.mpr
    intro Q u
    have hX := ErXtrClean.legal_iff.mp X.legal Q u
    have hprod1 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire)
      (fun q => (X.cut (ieval u q)).zone) (fun _ => s.hi.zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hX ((C.zoneAll _).legal_all _ Q)
    have hcut1 := C.legal_cutZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.sub V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod1
      ((κ.allArr _ _).legal_all _ Q)
    have hinf := C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.fst V.wire V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hcut1
      ((κ.allArr _ _).legal_all _ Q)
    have hprod2 := C.legal_prodZone (fun _ => V.wire) (fun _ => V.wire) _ (fun _ => s.lo.zone)
      (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hinf ((C.zoneAll _).legal_all _ Q)
    exact C.legal_imageZone (fun _ => Knobs.prod V.wire V.wire) (fun _ => V.wire) _
      (fun _ => Knobs.add V.wire) (κ.allWire.legal_all _ Q) (κ.allWire.legal_all _ Q) hprod2
      ((κ.allArr _ _).legal_all _ Q)
  support := by
    obtain ⟨g, hg⟩ := X.support
    refine ⟨g, ?_, ?_, ?_⟩
    · intro t u h; exact down_mono s (hg.le h)
    · intro t h
      rw [hg.full h]
      apply up_injective s
      rw [up_down, top_inf_eq, sup_eq_left.mpr s.le]; rfl
    · intro t h
      rw [hg.empty h]
      apply up_injective s
      rw [up_down, bot_inf_eq, bot_sup_eq]; rfl

theorem sectorSee_cut (s : Sector V) (X : Flag V) (t : Hy ℝ) :
    (sectorSee s X).cut t = down s (X.cut t) := rfl

end FlagOps

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
