import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF00Parts
import Conjectures.Bsd.ShaAvTapeP457SolProfHn.OpRadix

section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pure `RankLat` / `Delay` / `Loss` / `Observe` / `Upper` layer for
`L-bsd-sha-av-tape-p457-sol-prof-hn` (`Prof` + `HN` half, PC #1).

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Tape/{Delay,Loss,LossCompare,Observe}.lean
- OAI/NumberTheory/ShaFiniteness/FoldedSq/Upper.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeFull

/-! ## Part 1: `Delay.Good` calculus (`Tape/Delay.lean`) -/

section DelayCalc

variable {L : Type*} [RankLat L] {D : Delay L} (h : D.Good) {X Y : L} {s t : ℝ}

theorem delay_le_leader (hX : D.Opt s X) : X ≤ D.leader s :=
  le_sSup (s := {Z | D.Opt s Z}) hX

include h in
theorem delay_gap_le (hX : D.Small X) (hY : D.Small Y) (s t : ℝ) :
    (t - s) * gap X Y ≤
      D.value s - (D.deg X + s * len X) + (D.value t - (D.deg Y + t * len Y)) := by
  rw [gap]
  linear_combination h.super hX hY + h.bound (h.inf hX hY) s + h.bound (h.sup hX hY) t
    - t * len_val X Y

include h in
theorem delay_opt_mono (hX : D.Opt s X) (hY : D.Opt t Y) (hlt : s < t) : X ≤ Y := by
  have q := delay_gap_le h hX.1 hY.1 s t
  rw [hX.2, hY.2, sub_self, sub_self, add_zero] at q
  exact le_of_gap (nonpos_of_mul_nonpos_right q (sub_pos.mpr hlt))

include h in
theorem delay_right_limit {f : ℝ → L} (hf : ∀ u, s < u → D.Opt u (f u)) :
    D.Opt s (D.leader s) ∧ Tendsto f (𝓝[>] s) (𝓝 (D.leader s)) := by
  let Z := ⨅ u : Set.Ioi s, f u
  have hm : Monotone fun u : Set.Ioi s => f u := by
    intro a b hab
    rcases hab.eq_or_lt with rfl | hl
    · exact le_refl _
    exact delay_opt_mono h (hf a a.property) (hf b b.property) hl
  have hlim : Tendsto f (𝓝[>] s) (𝓝 Z) := by
    rw [← map_coe_Ioi_atBot, tendsto_map'_iff]
    exact tendsto_atBot_iInf hm
  have hZ : D.Opt s Z := by
    obtain ⟨W, hW⟩ := h.attain s
    have hr : Tendsto (fun u : ℝ => u) (𝓝[>] s) (𝓝 s) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim_len : Tendsto (fun u => len (f u)) (𝓝[>] s) (𝓝 (len Z)) :=
      continuous_len.continuousAt.tendsto.comp hlim
    have hbound := h.closed.mem_of_tendsto
      (hlim.prodMk_nhds
        (((tendsto_const_nhds (x := D.deg W)).add (hr.mul_const (len W))).sub
          (hr.mul hlim_len))) (by
            filter_upwards [self_mem_nhdsWithin] with u hu
            exact ⟨(hf _ hu).1,
              sub_le_iff_le_add.mpr ((h.bound hW.1 u).trans_eq (hf _ hu).2.symm)⟩)
    exact ⟨hbound.1, le_antisymm (h.bound hbound.1 s)
      (hW.2 ▸ sub_le_iff_le_add.mp hbound.2)⟩
  have he : D.leader s = Z :=
    le_antisymm
      (sSup_le fun _ hW => le_iInf fun u => delay_opt_mono h hW (hf _ u.property) u.property)
      (delay_le_leader hZ)
  rw [he]
  exact ⟨hZ, hlim⟩

include h in
theorem delay_opt_leader (s : ℝ) : D.Opt s (D.leader s) := by
  choose f hf using h.attain
  exact (delay_right_limit h (s := s) fun u _ => hf u).1

include h in
theorem delay_mono : Monotone D.leader := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hl
  · exact le_refl _
  exact delay_opt_mono h (delay_opt_leader h _) (delay_opt_leader h _) hl

include h in
theorem delay_right (s : ℝ) : Tendsto D.leader (𝓝[>] s) (𝓝 (D.leader s)) :=
  (delay_right_limit h fun u _ => delay_opt_leader h u).2

end DelayCalc

/-! ## Part 2: Upper semicontinuity (`FoldedSq/Upper.lean` + `Tape/Upper.lean`) -/

section UpperSemicont

theorem gap_sup_le_add {L : Type*} [RankLat L] (A B X : L) :
    gap (A ⊔ B) X ≤ gap A X + gap B X := by
  have h1 : A ⊔ B ≤ (A ⊔ X) ⊔ (B ⊔ X) := sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right)
  have h2 := len_val (A ⊔ X) (B ⊔ X)
  have h3 : X ≤ (A ⊔ X) ⊓ (B ⊔ X) := le_inf le_sup_right le_sup_right
  have h4 : (A ⊔ X) ⊔ (B ⊔ X) = A ⊔ B ⊔ X := by ac_rfl
  rw [gap_eq_sup, gap_eq_sup, gap_eq_sup]
  linarith [len_mono (sup_le_sup_right (le_refl (A ⊔ B)) X), len_mono h3,
    show len (A ⊔ B ⊔ X) ≤ len ((A ⊔ X) ⊔ (B ⊔ X)) from len_mono (by rw [h4])]

theorem tendsto_gap_len {L : Type*} [RankLat L] {ι : Type*} {l : Filter ι}
    {A B : ι → L} {a b : L} (hA : Tendsto A l (𝓝 a)) (hB : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => gap (A i) (B i)) l (𝓝 (gap a b)) := by
  have hs : Tendsto (fun i => len (A i ⊔ B i) - len (B i)) l (𝓝 (len (a ⊔ b) - len b)) :=
    (continuous_len.continuousAt.tendsto.comp ((continuous_sup.tendsto (a, b)).comp (hA.prodMk_nhds hB))).sub
      (continuous_len.continuousAt.tendsto.comp hB)
  rw [gap_eq_sup]
  exact hs.congr fun i => (gap_eq_sup (A i) (B i)).symm

theorem gap_finset_sup_le {L : Type*} [RankLat L] {ι : Type*} (s : Finset ι)
    (f : ι → L) (X : L) : gap (s.sup f) X ≤ ∑ i ∈ s, gap (f i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gap_eq_sup]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi]
    exact (gap_sup_le_add _ _ _).trans (add_le_add le_rfl ih)

theorem gap_iSup_le_of_hasSum {L : Type*} [RankLat L] (f : ℕ → L) (X : L)
    {g : ℕ → ℝ} {r : ℝ} (hs : HasSum g r) (hle : ∀ j, gap (f j) X ≤ g j) :
    gap (⨆ j, f j) X ≤ r := by
  have hm : Monotone fun n : ℕ => (Finset.range n).sup f :=
    fun _ _ h => Finset.sup_mono (Finset.range_mono h)
  have hsup : ⨆ n : ℕ, (Finset.range n).sup f = ⨆ j : ℕ, f j :=
    le_antisymm (iSup_le fun n => Finset.sup_le fun j _ => le_iSup f j)
      (iSup_le fun j => (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
        (le_iSup (fun n => (Finset.range n).sup f) (j + 1)))
  have hlim : Tendsto (fun n : ℕ => gap ((Finset.range n).sup f) X) atTop (𝓝 (gap (⨆ j, f j) X)) := by
    rw [← hsup]
    exact tendsto_gap_len (tendsto_atTop_iSup hm) tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' hlim hs.tendsto_sum_nat fun n =>
    (gap_finset_sup_le _ f X).trans (Finset.sum_le_sum fun j _ => hle j)

theorem upper_gap {L R : Type*} [RankLat L] [RankLat R] {f : L → R} (hm : Monotone f)
    (h : ∀ Z : ℕ → L, Antitone Z → f (⨅ i, Z i) = ⨅ i, f (Z i))
    (X : L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ Y, gap Y X < δ → gap (f Y) (f X) < ε := by
  by_contra! k
  choose Y hy hk using fun i : ℕ => k ((1 : ℝ) / 2 / 2 ^ i) (by positivity)
  let Z i := ⨆ j, Y (i + j)
  have hz : Antitone Z := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact iSup_le fun r => le_iSup_of_le (m + r) (by rw [add_assoc])
  have le (i : ℕ) : gap (Z i) X ≤ 1 / 2 ^ i := by
    refine gap_iSup_le_of_hasSum _ _ (hasSum_geometric_two' _) fun j => (hy (i + j)).le.trans_eq ?_
    rw [pow_add]; ring
  have hx : (⨅ i, Z i) ≤ X :=
    le_of_gap (le_of_tendsto_of_tendsto' (tendsto_gap_len (tendsto_atTop_iInf hz) tendsto_const_nhds)
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) le)
  have he : ε ≤ gap (⨅ i, f (Z i)) (f X) :=
    ge_of_tendsto' (tendsto_gap_len (tendsto_atTop_iInf (hm.comp_antitone hz)) tendsto_const_nhds)
      (fun i => (hk i).trans (gap_mono_left (hm (le_iSup (fun j => Y (i + j)) 0)) _))
  rw [← h Z hz, gap_eq_zero.mpr (hm hx)] at he
  exact hε.not_ge he

theorem tendsto_gap_upper {L R : Type*} [RankLat L] [RankLat R] {f : L → R} (hm : Monotone f)
    (h : ∀ Z : ℕ → L, Antitone Z → f (⨅ i, Z i) = ⨅ i, f (Z i))
    {ι : Type*} {l : Filter ι} {Y : ι → L} {X : L} (hY : Tendsto Y l (𝓝 X)) :
    Tendsto (fun i => gap (f (Y i)) (f X)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, k⟩ := upper_gap hm h X hε
  filter_upwards [Metric.tendsto_nhds.mp hY δ hδ] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gap_nonneg ..)]
  exact k _ (by
    rw [dist_eq_d1] at hi
    exact (le_add_of_nonneg_right (gap_nonneg ..)).trans_lt hi)

theorem wc_ss_grade {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := WC.Sound.rebate hf X Y ∅ (fun _ => 0) (by simp)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero] at t
  rw [hx, hy, add_zero] at t
  have h1 : A.deg (X ⊓ f.comap Y) ≤ 0 := ha.le _
  have h2 : B.deg (f.map X ⊔ Y) ≤ 0 := hb.le _
  exact ⟨le_antisymm h1 (t.trans (by simpa using add_le_add_right h2 _)),
         le_antisymm h2 (t.trans (by simpa using add_le_add_left h1 _))⟩

theorem wc_ss_inf {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊓ Y) := by
  simpa [Stage.Obj.Hom.id_comap] using
    (wc_ss_grade ha ha (WC.Sound.integral_id A) hx hy).1

theorem wc_ss_sup {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {X Y : A.obj.Cut}
    (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊔ Y) := by
  simpa [Stage.Obj.Hom.id_map] using
    (wc_ss_grade ha ha (WC.Sound.integral_id A) hx hy).2

theorem wc_ss_map {D : Script} {W : WC (scriptWt D)} [W.Sound]
    {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {X : A.obj.Cut} (hx : A.Neutral X) : B.Neutral (f.map X) := by
  simpa using (wc_ss_grade ha hb hf hx (WC.Sound.deg_bot B)).2

theorem tape_tendsto_sec_gap {D : Script} {S : SquareFull D} (t : TapeFull S)
    (hreg : RegisterOk t) (hsat : SaturationOk t)
    (B : t.Hist) (w : ℝ)
    {ι : Type*} {l : Filter ι} {Z : ι → t.Cut} {X : t.Cut} (hZ : Tendsto Z l (𝓝 X)) :
    Tendsto (fun i => gap (t.sec B (Z i) w) (t.sec B X w)) l (𝓝 0) := by
  have hgen_mono : Monotone t.generic := fun _ _ hle => by
    have htake_mono : Monotone t.take :=
      fun _ _ h' => inf_eq_left.mp (by rw [← hreg.take_inf, inf_eq_left.mpr h'])
    exact htake_mono fun _ => Stage.Obj.Hom.map_mono _ (hle _)
  have hsat_mono : Monotone t.sat := fun _ _ hle u =>
    iSup_le fun T => iSup_le fun hT => iSup_le fun hn => iSup_le fun hk =>
      le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le hn (le_iSup_of_le (hk.trans hle) le_rfl)))
  have hneut_iInf : ∀ (A : ℕ → t.Cut) (u : ℝ),
      (S.V u).deg (⨅ i, t.sat (A i) u) = 0 := by
    intro A u
    let V := S.V u
    have hss := S.neutral u
    have hclosed : IsClosed {Y : V.obj.Cut | V.deg Y = 0} := by
      have heq : {Y : V.obj.Cut | V.deg Y = 0} = {Y | (0 : WithBot ℝ) ≤ V.deg Y} :=
        Set.ext fun Y => ⟨fun h => h.ge, fun h => le_antisymm (hss.le Y) h⟩
      rw [heq]; exact WC.Sound.usc V 0
    have hfin : ∀ (s : Finset ℕ), V.deg (s.inf fun i => t.sat (A i) u) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => rw [Finset.inf_empty]; exact hss.top
      | insert i s _ ih =>
        rw [Finset.inf_insert]
        exact wc_ss_inf hss (hsat.deg_sat (A i) u) ih
    have hinf_eq : (⨅ i : ℕ, t.sat (A i) u) = ⨅ s : Finset ℕ, s.inf fun i => t.sat (A i) u :=
      le_antisymm (le_iInf fun s => Finset.le_inf fun i _ => iInf_le _ i)
        (le_iInf fun i => (iInf_le _ {i}).trans (by simp))
    have hmono : Antitone fun s : Finset ℕ => s.inf fun i => t.sat (A i) u :=
      fun _ _ hle => Finset.inf_mono hle
    rw [hinf_eq]
    exact hclosed.mem_of_tendsto (tendsto_atTop_iInf hmono) (Eventually.of_forall hfin)
  have hsat_iInf : ∀ (Y : ℕ → t.Cut), t.sat (⨅ i, Y i) = ⨅ i, t.sat (Y i) := fun Y => by
    refine le_antisymm (le_iInf fun i => hsat_mono (iInf_le _ i)) ?_
    have hmod : S.Module (⨅ i, t.sat (Y i)) := fun f hf hsc v u hu => by
      rw [iInf_apply, iInf_apply]
      exact le_iInf fun i => ((S.send f v u).map_mono (iInf_le _ i)).trans
        (hsat.module_sat (Y i) hf hsc hu)
    exact hsat.le_sat hmod (fun u => by rw [iInf_apply]; exact hneut_iInf Y u)
      (le_iInf fun i => (hgen_mono (iInf_le _ i)).trans (hsat.generic_sat_le (Y i)))
  refine tendsto_gap_upper (f := fun Y => t.sec B Y w)
    (fun _ _ hle => inf_le_inf le_rfl (hsat_mono hle w))
    (fun Y _ => by simp only [TapeFull.sec, hsat_iInf Y, iInf_apply]; exact inf_iInf) hZ

end UpperSemicont

/-! ## Part 3: Local lattice & index loss identities (`Tape/Loss.lean`, `Tape/LossCompare.lean`) -/

section LossCalc

variable {D : Script} {S : SquareFull D} (t : TapeFull S)

theorem tape_step_eq_subPart (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    t.step v X d L = TapeFull.subPart (t.red v X) L (L.down d) := rfl

theorem tape_lat_cons (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) [Decidable (m.v = v)] :
    t.lat (m :: B) v =
      if m.v = v then TapeFull.subPart (t.red v m.X) (t.lat B v) ((t.lat B v).down m.d) else t.lat B v := by
  by_cases h : m.v = v <;> simp [TapeFull.lat, h, tape_step_eq_subPart]

theorem tape_lat_cons_self (m : Move D.K t.Cut) (B : t.Hist) :
    t.lat (m :: B) m.v = TapeFull.subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d) := by
  classical
  rw [tape_lat_cons, ite_eq_left rfl]

theorem tape_lat_cons_of_ne {m : Move D.K t.Cut} {v : AllVPlace D.K} (h : m.v ≠ v) (B : t.Hist) :
    t.lat (m :: B) v = t.lat B v := by
  classical
  rw [tape_lat_cons, ite_eq_right h]

theorem tape_lat_cons_le (m : Move D.K t.Cut) (B : t.Hist) (v : AllVPlace D.K) :
    t.lat (m :: B) v ≤ t.lat B v := by
  classical
  rw [tape_lat_cons]
  split
  · exact fun x hx => by
      obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      exact add_mem ha.1 ((t.lat B v).down_le m.nonneg hb)
  · exact le_rfl

theorem tape_lat_append_le (A B : t.Hist) (v : AllVPlace D.K) :
    t.lat (A ++ B) v ≤ t.lat B v := by
  induction A with
  | nil => exact le_rfl
  | cons m A ih => exact (tape_lat_cons_le t m _ _).trans ih

theorem tape_lat_nonpos (B : t.Hist) (v : AllVPlace D.K) : t.lat B v ≤ 0 := by
  rw [← List.append_nil B]
  exact tape_lat_append_le t B [] v

theorem tape_lat_eventually (B : t.Hist) : ∀ᶠ v in cofinite, t.lat B v = 0 := by
  induction B with
  | nil => exact .of_forall fun _ => rfl
  | cons m B ih =>
    filter_upwards [ih, eventually_cofinite_ne m.v] with v hv hne
    rw [tape_lat_cons_of_ne t hne.symm, hv]

theorem tape_wloss_support_finite (B : t.Hist) (X : t.Cut) :
    HasFiniteSupport (fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X) :=
  (eventually_cofinite (p := fun v : AllVPlace D.K => VPlaceWeight v.2 * t.loss B v X = 0)).mp (by
    filter_upwards [tape_lat_eventually t B] with v hv
    rw [TapeFull.loss, hv, Tower.Sub.idx_self, mul_zero])

theorem tape_idx_support_finite (A B : t.Hist) (X : t.Cut) :
    HasFiniteSupport (fun v : AllVPlace D.K =>
      VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v)) := by
  apply (eventually_cofinite (p := fun v : AllVPlace D.K =>
    VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) = 0)).mp
  filter_upwards [tape_lat_eventually t A, tape_lat_eventually t B] with v h k
  rw [h, k, Tower.Sub.idx_self, mul_zero]

theorem tape_deg_sub (A B : t.Hist) (X : t.Cut) :
    t.deg A X - t.deg B X =
      ∑ᶠ v : AllVPlace D.K, VPlaceWeight v.2 * (t.red v X).idx (t.lat A v) (t.lat B v) := by
  rw [TapeFull.deg, TapeFull.deg, sub_sub_sub_cancel_left,
    ← finsum_sub_distrib (tape_wloss_support_finite t ..) (tape_wloss_support_finite t ..)]
  refine finsum_congr fun v => ?_
  rw [← mul_sub, TapeFull.loss, TapeFull.loss, ← (t.red v X).idx_add _ (t.lat A v) (t.lat B v)]
  ring

theorem tape_deg_mono {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) (X : t.Cut) :
    t.deg A X ≤ t.deg B X := by
  rw [← sub_nonneg, tape_deg_sub]
  exact finsum_nonneg fun v => mul_nonneg (VPlaceWeight_pos v.2).le (Tower.Sub.idx_nonneg _ (h v))

theorem tape_deg_cons (m : Move D.K t.Cut) (B : t.Hist) (X : t.Cut) :
    t.deg (m :: B) X = t.deg B X -
      VPlaceWeight m.v.2 * (t.red m.v X).idx (t.lat B m.v)
        (TapeFull.subPart (t.red m.v m.X) (t.lat B m.v) ((t.lat B m.v).down m.d)) := by
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, tape_deg_sub, finsum_eq_single _ m.v,
    tape_lat_cons_self]
  intro v hv
  rw [tape_lat_cons_of_ne t hv.symm, Tower.Sub.idx_self, mul_zero]

theorem tape_deg_diff_mono {A B : t.Hist} {X Y : t.Cut}
    (h : ∀ v, t.lat A v ≤ t.lat B v) (k : ∀ v, t.red v X ≤ t.red v Y) :
    t.deg B X - t.deg A X ≤ t.deg B Y - t.deg A Y := by
  rw [tape_deg_sub, tape_deg_sub, ← sub_nonneg, ← finsum_sub_distrib
    (tape_idx_support_finite t ..) (tape_idx_support_finite t ..)]
  exact finsum_nonneg fun v => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Tower.Sub.idx_mono (k v) (h v)) (VPlaceWeight_pos v.2).le)

theorem tape_deg_nil (X : t.Cut) : t.deg [] X = -t.ht X := by
  simp [TapeFull.deg, TapeFull.loss, TapeFull.lat, Tower.Sub.idx_self]

theorem tape_deg_le_neg_ht (B : t.Hist) (X : t.Cut) : t.deg B X ≤ -t.ht X := by
  have h := tape_deg_mono t (A := B) (B := []) (tape_lat_nonpos t B) X
  simpa [tape_deg_nil] using h

end LossCalc

/-! ## Part 4: `SquareFull.Observe` exhaustion (`Tape/Observe.lean`) -/

section ObserveCalc

variable {D : Script} {S : SquareFull D}

structure SqObserve (S : SquareFull D) where
  obj : S.W.C.Obj
  e (w : ℝ) : Stage.Obj.Hom (S.V w).obj obj
  pre {v w : ℝ} (h : v ≤ w) : (e w).comp (S.send 1 v w) = e v
  mod : S.Module (fun w => (e w).ker)

namespace SqObserve

def image (A : SqObserve S) (T : S.Sections) : A.obj.Cut := ⨆ w, (A.e w).map (T w)
def test (A : SqObserve S) (X : A.obj.Cut) : S.Sections := fun w => (A.e w).comap X

theorem image_mono (A : SqObserve S) : Monotone A.image :=
  fun _ _ h => iSup_mono fun w => Stage.Obj.Hom.map_mono _ (h w)

theorem le_image (A : SqObserve S) (T : S.Sections) (w : ℝ) :
    (A.e w).map (T w) ≤ A.image T :=
  le_iSup (fun w => (A.e w).map (T w)) w

theorem test_mono (A : SqObserve S) : Monotone A.test :=
  fun _ _ h _ => Stage.Obj.Hom.comap_mono _ h

def Separates (A B : SqObserve S) : Prop :=
  ∀ T, S.Module T → A.image (T ⊓ B.test ⊥) = A.image T

theorem separates_scalar (A B : SqObserve S) {f : D.R}
    (hf : Op.Good D.n f) (hsc : OpScalar f)
    (ha : ∀ v w, v + Op.cost D.n f ≤ w → (A.e w).comp (S.send f v w) = A.e v)
    (hb : ∀ v w, v + Op.cost D.n f ≤ w → (B.e w).comp (S.send f v w) = 0) :
    A.Separates B := by
  intro T hT
  refine le_antisymm (A.image_mono inf_le_left) (iSup_le fun v => ?_)
  rw [← ha v _ le_rfl, Stage.Obj.Hom.comp_map]
  refine (Stage.Obj.Hom.map_mono _ ?_).trans (A.le_image _ _)
  refine le_inf (hT hf hsc le_rfl) ((Stage.Obj.Hom.gc ..).mp ?_)
  rw [← Stage.Obj.Hom.comp_map, hb _ _ le_rfl]
  simp [Stage.Obj.Hom.zero_map]

variable {ι : Type*} (P : ι → SqObserve S)

def tests (X : ∀ i, (P i).obj.Cut) (s : Finset ι) : S.Sections :=
  ⨅ i ∈ s, (P i).test (X i)

theorem module_tests_bot (s : Finset ι) : S.Module (tests P ⊥ s) := by
  intro f hf hsc v w hw
  simp only [tests, iInf_apply]
  refine le_iInf fun i => le_iInf fun hi => ?_
  exact ((S.send f v w).map_mono (iInf_le_of_le i (iInf_le _ hi))).trans ((P i).mod hf hsc hw)

theorem tests_mono (s : Finset ι) {X Y : ∀ i, (P i).obj.Cut} (h : X ≤ Y) :
    tests P X s ≤ tests P Y s :=
  iInf_mono fun i => iInf_mono fun _ => (P i).test_mono (h i)

theorem tests_empty (X : ∀ i, (P i).obj.Cut) : tests P X ∅ = ⊤ := by simp [tests]

theorem tests_insert [DecidableEq ι] (X : ∀ i, (P i).obj.Cut) (i : ι) (s : Finset ι) :
    tests P X (insert i s) = (P i).test (X i) ⊓ tests P X s := by
  apply eq_of_forall_le_iff
  intro Y
  simp [tests, or_imp, forall_and]

theorem tendsto_image (A : SqObserve S) {T : S.Sections} (_h : S.Module T)
    (h1 : ∀ {v w : ℝ}, v ≤ w → (S.send 1 v w).map (T v) ≤ T w) :
    Tendsto (fun w => (A.e w).map (T w)) atTop (𝓝 (A.image T)) := by
  refine tendsto_atTop_iSup ?_
  intro v w hw
  dsimp only
  rw [← A.pre hw, Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ (h1 hw)

theorem image_tests_bot {T : S.Sections} (h : S.Module T) (s : Finset ι)
    (A : SqObserve S) (ha : ∀ i ∈ s, A.Separates (P i)) :
    A.image (T ⊓ tests P ⊥ s) = A.image T := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [tests_empty, inf_top_eq]
  | insert i s _ ih =>
    have hinf : S.Module (T ⊓ tests P ⊥ s) := fun f hf hsc v w hw => by
      rw [Pi.inf_apply, Pi.inf_apply]
      exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
        ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (module_tests_bot P s hf hsc hw))
    rw [tests_insert, Pi.bot_apply, inf_comm ((P i).test _), ← inf_assoc,
      (ha i (by simp)) _ hinf]
    exact ih (fun j hj => ha _ (Finset.mem_insert_of_mem hj))

theorem tendsto_step (A : SqObserve S) {T : S.Sections} (h : S.Module T)
    (h1 : ∀ {U : S.Sections}, S.Module U → ∀ {v w : ℝ}, v ≤ w → (S.send 1 v w).map (U v) ≤ U w)
    (s : Finset ι) (ha : ∀ i ∈ s, A.Separates (P i))
    (X : ∀ i, (P i).obj.Cut) (Y : A.obj.Cut) :
    Tendsto (fun w => gap ((A.e w).map (T w ⊓ tests P X s w)) Y)
      atTop (𝓝 (gap (A.image T) Y)) := by
  have hm : S.Module (T ⊓ tests P ⊥ s) := fun f hf hsc v w hw => by
    rw [Pi.inf_apply, Pi.inf_apply]
    exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
      ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (module_tests_bot P s hf hsc hw))
  have l := A.tendsto_image hm (h1 hm)
  rw [image_tests_bot P h s A ha] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_gap_len l tendsto_const_nhds)
    (tendsto_gap_len (A.tendsto_image h (h1 h)) tendsto_const_nhds)
    (fun w => gap_mono_left (Stage.Obj.Hom.map_mono _
      (inf_le_inf le_rfl (tests_mono P s bot_le w))) Y)
    (fun w => gap_mono_left (Stage.Obj.Hom.map_mono _ inf_le_left) Y)

theorem tendsto_tests {T : S.Sections} (h : S.Module T)
    (h1 : ∀ {U : S.Sections}, S.Module U → ∀ {v w : ℝ}, v ≤ w → (S.send 1 v w).map (U v) ≤ U w)
    (s : Finset ι)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (P i).Separates (P j))
    (X : ∀ i, (P i).obj.Cut) :
    Tendsto (fun w => gap (T w) (tests P X s w)) atTop
      (𝓝 (∑ i ∈ s, gap ((P i).image T) (X i))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tests_empty, gap_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, tests_insert]
    have e := ih fun _ h₁ _ h₂ =>
      hp _ (Finset.mem_insert_of_mem h₁) _ (Finset.mem_insert_of_mem h₂)
    have l := (P i).tendsto_step P h h1 s (fun j hj =>
      hp _ (by simp) _ (Finset.mem_insert_of_mem hj) (by rintro rfl; exact hi hj)) X (X i)
    refine (l.add e).congr fun w => ?_
    rw [Stage.Obj.Hom.gap_map, Pi.inf_apply, test, gap_eq, gap_eq, gap_eq, inf_assoc,
      inf_comm (tests P X s w)]
    ring

end SqObserve

end ObserveCalc

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

end
end

section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Defect` + `Profile` + `HNProof` layer for
`L-bsd-sha-av-tape-p457-sol-prof-hn` (`Prof` + `HN` half, PC #1).

Directly produces:
- `profiles_of_trend : ProfilesOk t`
- `hn_of_trend : HNOk t`
- `defect_cheap_top`, `defect_cheap_bot`, `defect_small_map`, `defect_small_comap`,
  `defect_small_sup`, `defect_small_inf`, `defect_grade_bound`, `defect_small_eventually`

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Tape/{Defect,Profile,HNProof}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeFull

/-! ## Part 1: Minimal `Op` / `SquareFull` calculus bundle for `Prof` + `HN` -/

/-- Exact `Op` facts needed by `Defect`, `Perturb`, and `HNProof`. -/
structure OpFacts (D : Script) : Prop where
  good_one : Op.Good D.n (1 : D.R)
  cost_one : Op.cost D.n (1 : D.R) = 0
  scalar_one : OpScalar (1 : D.R)
  one_ne_zero : (1 : D.R) ≠ 0
  cost_nonneg {f : D.R} : Op.Good D.n f → 0 ≤ Op.cost D.n f
  good_rat {f : D.R} : Op.Good D.n f → Op.Rat D.n f
  rat_mul {f g : D.R} : Op.Rat D.n f → Op.Rat D.n g → Op.Rat D.n (f * g)
  good_qpow (q : Nat.Primes) {d : ℝ} : 0 ≤ d → Op.Good D.n (scriptPow D q d)
  cost_qpow (q : Nat.Primes) {d : ℝ} : 0 ≤ d → Op.cost D.n (scriptPow D q d) = d
  rat_qpow (q : Nat.Primes) (d : ℝ) : Op.Rat D.n (scriptPow D q d)
  radix {f : D.R} (hf : Op.Good D.n f) (p : Nat.Primes) {d e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : Op.cost D.n f ≤ d + e) :
    ∃ a b : D.R, f = a + scriptPow D p d * b ∧
      Op.Good D.n a ∧ Op.Good D.n b ∧
      Op.cost D.n a ≤ d ∧ Op.cost D.n b ≤ e ∧
      (Op.Pure f → Op.Pure a) ∧ (Op.Pure f → Op.Pure b)

/-- Minimal `SquareFull` facts needed by `Defect` & `HNProof`. -/
structure SqFacts {D : Script} (S : SquareFull D) : Prop where
  send_one_self (w : ℝ) : S.send 1 w w = 1
  len_sat_increment {t : TapeFull S} (hreg : RegisterOk t) (hsat : SaturationOk t)
    {a b : ℝ} (h : a ≤ b) (X : t.Cut) :
    len (t.sat X b) ≤ len (t.sat X a) + (b - a) * len X

/-! ## Part 2: Finite-height defects & lattice closure (`Tape/Defect.lean`) -/

section DefectLayer

variable {D : Script} {S : SquareFull D} (t : TapeFull S)

def deficit (T : t.Cut → S.Sections) (X : t.Cut) (w : ℝ) : ℝ :=
  w * len X - len (T X w)

theorem small_defect_le {X : t.Cut} (h : t.Small X) (w : ℝ) :
    w * len X - len (t.sat X w) ≤ t.ht X := by
  obtain ⟨r, hr⟩ := h
  refine le_ciSup (f := fun v => v * len X - len (t.sat X v)) ?_ w
  exact ⟨r, by rintro _ ⟨v, rfl⟩; linarith [hr v]⟩

theorem small_ht_nonneg {X : t.Cut} (h : t.Small X) (h0 : len (t.sat X 0) = 0) :
    0 ≤ t.ht X := by
  simpa [h0] using small_defect_le t h 0

theorem bound_iff (X : t.Cut) (r : ℝ) :
    t.Small X ∧ t.ht X ≤ r ↔ ∀ w, deficit t t.sat X w ≤ r :=
  ⟨fun h w => (small_defect_le t h.1 w).trans h.2,
   fun h => ⟨⟨r, fun w => by have := h w; unfold deficit at this; linarith⟩, ciSup_le h⟩⟩

theorem cheap_of_defect {X : t.Cut} (h0 : len (t.sat X 0) = 0)
    (h : ∀ w, deficit t t.sat X w ≤ 0) : t.Cheap X := by
  obtain ⟨m, k⟩ := (bound_iff t X 0).mpr h
  exact ⟨m, k.antisymm (small_ht_nonneg t m h0)⟩

theorem grade_deficit (T : t.Cut → S.Sections) (f : D.R) (X Y : t.Cut) (w c : ℝ)
    (hk : T (X ⊓ (t.act f).comap Y) w =
      T X w ⊓ (S.send f w (w + c)).comap (T Y (w + c)))
    (hi : (S.send f w (w + c)).map (T X w) ⊔ T Y (w + c) ≤ T ((t.act f).map X ⊔ Y) (w + c)) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    deficit t T K w + deficit t T I (w + c) +
      gap (T I (w + c)) ((S.send f w (w + c)).map (T X w) ⊔ T Y (w + c)) =
      deficit t T X w + deficit t T Y (w + c) + c * (len I - len Y) := by
  have e := (t.act f).gap_map X Y
  have k := (S.send f w (w + c)).gap_map (T X w) (T Y (w + c))
  rw [gap_eq_sup, gap_eq] at e k
  dsimp only [deficit]
  rw [hk, gap_eq, inf_eq_right.mpr hi]
  linear_combination w * e - k

theorem sat_mono_of_reg : Monotone t.sat :=
  fun _ _ h _ => iSup_le fun T => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => le_iSup_of_le T (le_iSup_of_le hT (le_iSup_of_le hn (le_iSup_of_le (k.trans h) le_rfl)))

theorem sat_top_of_reg : t.sat ⊤ = ⊤ := by
  funext _
  refine top_unique (le_iSup_of_le ⊤ (le_iSup_of_le (fun _ _ _ _ _ _ => le_top)
    (le_iSup_of_le (fun w => (S.neutral w).top) (le_iSup_of_le le_top le_rfl))))

theorem map_sat_le_of_sat (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {w w' : ℝ}
    (hw : w + Op.cost D.n f ≤ w') {X Y : t.Cut} (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sat X w) ≤ t.sat Y w' := by
  rw [(S.send f w w').gc, ← hsat.sat_act hf hw]
  exact sat_mono_of_reg t (((t.act f).gc ..).mp h) w

theorem defect_mono (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (X : t.Cut) : Monotone (deficit t t.sat X) := by
  intro a b h
  unfold deficit
  linarith [hsq.len_sat_increment hreg hsat h X]

theorem len_sat_le_of_sat (hsat : SaturationOk t) (X : t.Cut) {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) ≤ w * len X :=
  (hsat.len_le_generic (hsat.module_sat X) hw).trans
    (mul_le_mul_of_nonneg_left (len_mono (hsat.generic_sat_le X)) hw)

theorem defect_nonneg (hsat : SaturationOk t) (X : t.Cut) {w : ℝ} (h : 0 ≤ w) :
    0 ≤ deficit t t.sat X w :=
  sub_nonneg.mpr (len_sat_le_of_sat t hsat X h)

theorem bound_eventually (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {X : t.Cut} {r : ℝ} (h : ∀ᶠ w in atTop, deficit t t.sat X w ≤ r) :
    t.Small X ∧ t.ht X ≤ r := by
  refine (bound_iff t X r).mpr fun w => ?_
  obtain ⟨v, hv, hw⟩ := ((eventually_ge_atTop w).and h).exists
  exact (defect_mono t hsq hreg hsat X hv).trans hw

theorem small_eventually (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {X : t.Cut} {r : ℝ} (h : ∀ᶠ w in atTop, deficit t t.sat X w ≤ r) : t.Small X :=
  (bound_eventually t hsq hreg hsat h).1

theorem cheap_eventually (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {X : t.Cut} (h0 : len (t.sat X 0) = 0)
    (h : ∀ᶠ w in atTop, deficit t t.sat X w ≤ 0) : t.Cheap X :=
  cheap_of_defect t h0 ((bound_iff t X 0).mp (bound_eventually t hsq hreg hsat h))

theorem defect_cheap_top (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t) :
    t.Cheap ⊤ := by
  have h0 : len (t.sat ⊤ 0) = 0 :=
    le_antisymm (by simpa using len_sat_le_of_sat t hsat ⊤ le_rfl) (Stage.Obj.Cut.len_nonneg _)
  apply cheap_eventually t hsq hreg hsat h0
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [deficit, len_top, hreg.total_cut, sat_top_of_reg t, Pi.top_apply, mul_one, len_top,
    show total (S.V w).obj.Cut = (S.V w).obj.vol from rfl, S.V_vol w, max_eq_left hw, sub_self]

theorem defect_cheap_bot (_hsq : SqFacts S) (_hreg : RegisterOk t) (hsat : SaturationOk t) :
    t.Cheap ⊥ := by
  have h0 : len (t.sat ⊥ 0) = 0 :=
    le_antisymm (by simpa [Stage.Obj.Cut.len_bot] using len_sat_le_of_sat t hsat ⊥ le_rfl)
      (Stage.Obj.Cut.len_nonneg _)
  refine cheap_of_defect t h0 fun w => ?_
  simp only [deficit, Stage.Obj.Cut.len_bot, mul_zero, sub_nonpos]
  exact Stage.Obj.Cut.len_nonneg _

theorem defect_grade_bound (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) (w : ℝ) :
    let c := Op.cost D.n f
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    deficit t t.sat K w + deficit t t.sat I (w + c) +
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c))
      ≤ t.ht X + t.ht Y + c := by
  intro c K I
  rw [grade_deficit t t.sat f X Y w (Op.cost D.n f)
    (by rw [hsat.sat_inf, Pi.inf_apply, hsat.sat_act hf le_rfl])
    (sup_le (map_sat_le_of_sat t hsat hf le_rfl le_sup_left)
      (sat_mono_of_reg t le_sup_right _))]
  refine add_le_add (add_le_add (small_defect_le t h _) (small_defect_le t k _)) ?_
  exact mul_le_of_le_one_right (hop.cost_nonneg hf)
    ((sub_le_self _ (Stage.Obj.Cut.len_nonneg _)).trans
      ((len_mono le_top).trans_eq (by rw [len_top, hreg.total_cut])))

theorem defect_grade_parts (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (h : t.Small X) (k : t.Small Y) {w : ℝ} (hw : 0 ≤ w) :
    let c := Op.cost D.n f
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    let r := t.ht X + t.ht Y + c
    deficit t t.sat K w ≤ r ∧ deficit t t.sat I w ≤ r ∧
      gap (t.sat I (w + c)) ((S.send f w (w + c)).map (t.sat X w) ⊔ t.sat Y (w + c)) ≤ r := by
  intro c K I r
  have g := defect_grade_bound t hop hreg hsat hf h k w
  have hw' : w ≤ w + c := le_add_of_nonneg_right (hop.cost_nonneg hf)
  have hK := defect_nonneg t hsat K hw
  have hI := defect_nonneg t hsat I (hw.trans hw')
  exact ⟨((le_add_of_nonneg_right hI).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g,
    (defect_mono t hsq hreg hsat I hw').trans
      (((le_add_of_nonneg_left hK).trans (le_add_of_nonneg_right (gap_nonneg ..))).trans g),
    (le_add_of_nonneg_left (add_nonneg hK hI)).trans g⟩

theorem defect_small_grade (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X Y : t.Cut}
    (h : t.Small X) (k : t.Small Y) :
    t.Small (X ⊓ (t.act f).comap Y) ∧ t.Small ((t.act f).map X ⊔ Y) :=
  ⟨small_eventually t hsq hreg hsat
      ((eventually_ge_atTop 0).mono fun _ hw => (defect_grade_parts t hop hsq hreg hsat hf h k hw).1),
   small_eventually t hsq hreg hsat
      ((eventually_ge_atTop 0).mono fun _ hw => (defect_grade_parts t hop hsq hreg hsat hf h k hw).2.1)⟩

theorem defect_small_map (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X : t.Cut} (h : t.Small X) :
    t.Small ((t.act f).map X) := by
  simpa using (defect_small_grade t hop hsq hreg hsat hf h (defect_cheap_bot t hsq hreg hsat).1).2

theorem defect_small_comap (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {f : D.R} (hf : Op.Good D.n f) {X : t.Cut} (h : t.Small X) :
    t.Small ((t.act f).comap X) := by
  simpa using (defect_small_grade t hop hsq hreg hsat hf (defect_cheap_top t hsq hreg hsat).1 h).1

theorem defect_small_sup (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) : t.Small (X ⊔ Y) := by
  have := (defect_small_grade t hop hsq hreg hsat hop.good_one h k).2
  rwa [hreg.act_one, Stage.Obj.Hom.one_map] at this

theorem defect_small_inf (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) {X Y : t.Cut} (h : t.Small X) (k : t.Small Y) : t.Small (X ⊓ Y) := by
  have := (defect_small_grade t hop hsq hreg hsat hop.good_one h k).1
  rwa [hreg.act_one, Stage.Obj.Hom.one_comap] at this

end DefectLayer

/-! ## Part 3: `ProfilesOk` and `HNOk` (`Tape/HNProof.lean`) -/

section ProfilesAndHN

variable {D : Script} {S : SquareFull D} (t : TapeFull S)

theorem tape_module_sec (hsat : SaturationOk t) (hsol : SolutionsOk t)
    (B : t.Hist) (X : t.Cut) : S.Module (t.sec B X) :=
  fun f hf hsc v w hw => by
    rw [TapeFull.sec, TapeFull.sec]
    exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (hsol.module_sol B hf hsc hw))
      ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (hsat.module_sat X hf hsc hw))

theorem tape_prefixClosed_sat (hop : OpFacts D) (hsat : SaturationOk t) (X : t.Cut) :
    S.PrefixClosed (t.sat X) :=
  fun _ _ hw => hsat.comap_sat_scalar hop.good_one hop.scalar_one hop.one_ne_zero
    (by rwa [hop.cost_one, add_zero]) X

theorem tape_prefixClosed_sec (hop : OpFacts D) (hsat : SaturationOk t) (hsol : SolutionsOk t)
    (B : t.Hist) (X : t.Cut) : S.PrefixClosed (t.sec B X) :=
  fun _ _ hw => by
    rw [TapeFull.sec, TapeFull.sec, Stage.Obj.Hom.comap_inf, hsol.prefixClosed_sol B hw,
      tape_prefixClosed_sat t hop hsat X hw]

theorem tape_sec_kernel (hsat : SaturationOk t) (hsol : SolutionsOk t)
    {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (X Y : t.Cut) :
    t.sec B (X ⊓ (t.act f).comap Y) w =
      t.sec B X w ⊓ (S.send f w w').comap (t.sec B Y w') := by
  have h := ((S.send f w w').gc ..).mp (hsol.sol_act hf hB hw)
  rw [TapeFull.sec, TapeFull.sec, TapeFull.sec, hsat.sat_inf, Pi.inf_apply, hsat.sat_act hf hw,
    Stage.Obj.Hom.comap_inf, inf_inf_inf_comm, inf_eq_left.mpr h]

theorem tape_map_sec_le (hsat : SaturationOk t) (hsol : SolutionsOk t)
    {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') {X Y : t.Cut} (h : (t.act f).map X ≤ Y) :
    (S.send f w w').map (t.sec B X w) ≤ t.sec B Y w' :=
  le_inf (((S.send f w w').map_mono inf_le_left).trans (hsol.sol_act hf hB hw))
    (((S.send f w w').map_mono inf_le_right).trans (map_sat_le_of_sat t hsat hf hw h))

theorem tape_len_sec_le (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (B : t.Hist) (X : t.Cut) {a b : ℝ} (hab : a ≤ b) :
    len (t.sec B X b) ≤ len (t.sec B X a) + (b - a) * len X := by
  have hgen_mono : Monotone t.generic := fun _ _ hle => by
    have htake_mono : Monotone t.take :=
      fun _ _ h' => inf_eq_left.mp (by rw [← hreg.take_inf, inf_eq_left.mpr h'])
    exact htake_mono fun _ => Stage.Obj.Hom.map_mono _ (hle _)
  have h : t.span (t.sec B X) b ≤ X :=
    (hgen_mono ((hgen.gen_le (tape_module_sec t hsat hsol B X) b).trans
      (fun _ => inf_le_right))).trans (hsat.generic_sat_le X)
  have hsup := hgen.len_support (tape_module_sec t hsat hsol B X)
    (tape_prefixClosed_sec t hop hsat hsol B X) b a
  have hm := mul_le_mul_of_nonneg_left (len_mono h) (sub_nonneg.mpr hab)
  linarith

theorem tape_deg_grade (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {f : D.R} (hf : Op.Good D.n f) {B : t.Hist} (hB : B.On (t.Stable f))
    {X Y : t.Cut} (hX : t.Small X) (hY : t.Small Y) :
    let K := X ⊓ (t.act f).comap Y
    let I := (t.act f).map X ⊔ Y
    t.deg B X + t.deg B Y ≤ t.deg B K + t.deg B I + Op.cost D.n f * (len I - len Y) := by
  obtain ⟨hk, hi⟩ := defect_small_grade t hop hsq hreg hsat hf hX hY
  have ha : Tendsto (fun w => w + Op.cost D.n f) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  refine le_of_tendsto_of_tendsto'
    ((sec_growth' B hX).add ((sec_growth' B hY).comp ha))
    (((sec_growth' B hk).add ((sec_growth' B hi).comp ha)).add_const _) fun w => ?_
  have h := (le_add_of_nonneg_right (gap_nonneg ..)).trans_eq
    (grade_deficit t (t.sec B) f X Y w (Op.cost D.n f)
      (tape_sec_kernel t hsat hsol hf hB le_rfl X Y)
      (sup_le (tape_map_sec_le t hsat hsol hf hB le_rfl le_sup_left)
        (fun _ hu => ⟨hu.1, sat_mono_of_reg t le_sup_right _ hu.2⟩)))
  dsimp only [Function.comp_apply]
  unfold deficit at h
  linear_combination h

theorem profiles_of_trend (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X))) :
    ProfilesOk t where
  len_sec_le B _ _ := tape_len_sec_le t hop hreg hsat hgen hsol B _
  sec_growth := sec_growth'
  cheap_top := defect_cheap_top t hsq hreg hsat
  cheap_bot := defect_cheap_bot t hsq hreg hsat
  small_map hf _ := defect_small_map t hop hsq hreg hsat hf
  small_comap hf _ := defect_small_comap t hop hsq hreg hsat hf
  deg_grade hf _ hB _ _ := tape_deg_grade t hop hsq hreg hsat hsol sec_growth' hf hB

theorem tape_le_len_sec (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    t.deg B X + w * len X ≤ len (t.sec B X w) := by
  rw [← le_sub_iff_add_le]
  apply le_of_tendsto (sec_growth' B h)
  filter_upwards [eventually_ge_atTop w] with v hv
  linarith [tape_len_sec_le t hop hreg hsat hgen hsol B X hv]

theorem tape_le_len_sol (hop : OpFacts D) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) {X : t.Cut} (h : t.Small X) (w : ℝ) :
    t.deg B X + w * len X ≤ len (t.sol B w) :=
  (tape_le_len_sec t hop hreg hsat hgen hsol sec_growth' B h w).trans (len_mono inf_le_left)

theorem tape_le_deg_of_growth (hsq : SqFacts S) (hreg : RegisterOk t) (hsat : SaturationOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {B : t.Hist} {X : t.Cut} {r : ℝ}
    (h : ∀ᶠ w in atTop, r + w * len X ≤ len (t.sec B X w)) :
    t.Small X ∧ r ≤ t.deg B X := by
  have hx : t.Small X := small_eventually t hsq hreg hsat (r := -r) (h.mono fun w hw => by
    have hle : len (t.sec B X w) ≤ len (t.sat X w) := len_mono inf_le_right
    have h1 : r + w * len X ≤ len (t.sat X w) := hw.trans hle
    exact (sub_le_iff_le_add.mpr (by linarith : w * len X ≤ -r + len (t.sat X w))))
  exact ⟨hx, ge_of_tendsto (sec_growth' B hx) (h.mono fun _ hw => le_sub_iff_add_le.mpr hw)⟩

theorem tape_closed_delay (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) : IsClosed {z : t.Cut × ℝ | t.Small z.1 ∧ z.2 ≤ t.deg B z.1} := by
  apply isSeqClosed_iff_isClosed.mp
  intro u z h k
  refine tape_le_deg_of_growth t hsq hreg hsat sec_growth' (.of_forall fun w => ?_)
  rw [← zero_add (len (t.sec B z.1 w))]
  have hk_len : Tendsto (fun i => len (u i).1) atTop (𝓝 (len z.1)) :=
    continuous_len.continuousAt.tendsto.comp k.fst_nhds
  exact le_of_tendsto_of_tendsto' (k.snd_nhds.add (hk_len.const_mul w))
    ((tape_tendsto_sec_gap t hreg hsat B w k.fst_nhds).add_const _)
    (fun i => ((add_le_add_left (h i).2 _).trans
        (tape_le_len_sec t hop hreg hsat hgen hsol sec_growth' B (h i).1 w)).trans
      (sub_le_iff_le_add.mp (sub_le_gap ..)))

theorem tape_opt_span (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) (s : ℝ) : t.Opt B s (t.span (t.sol B) s) := by
  have hneut_gen : ∀ u, (S.V u).deg (S.gen (t.sol B) s u) = 0 := fun u => by
    have hss := S.neutral u
    have hclosed : IsClosed {Y : (S.V u).obj.Cut | (S.V u).deg Y = 0} := by
      have heq : {Y : (S.V u).obj.Cut | (S.V u).deg Y = 0} = {Y | (0 : WithBot ℝ) ≤ (S.V u).deg Y} :=
        Set.ext fun Y => ⟨fun h => h.ge, fun h => le_antisymm (hss.le Y) h⟩
      rw [heq]; exact WC.Sound.usc (S.V u) 0
    have h_atom : ∀ (f : D.R) (hf : Op.Good D.n f) (_ : OpScalar f) (hw : s + Op.cost D.n f ≤ u),
        (S.V u).deg ((S.send f s u).map (t.sol B s)) = 0 := fun f hf _ hw =>
      wc_ss_map (S.neutral s) (S.neutral u) (S.send_integral hf hw) (hsol.deg_sol B s)
    let ι := {f : D.R // Op.Good D.n f ∧ OpScalar f ∧ s + Op.cost D.n f ≤ u}
    have hfin : ∀ (A : Finset ι), (S.V u).deg (A.sup fun i => (S.send i.1 s u).map (t.sol B s)) = 0 := by
      classical
      intro A
      induction A using Finset.induction_on with
      | empty => simpa [Finset.sup_empty] using WC.Sound.deg_bot (S.V u)
      | insert i A _ ih =>
        rw [Finset.sup_insert]
        exact wc_ss_sup hss (h_atom i.1 i.2.1 i.2.2.1 i.2.2.2) ih
    have heq : S.gen (t.sol B) s u =
        ⨆ A : Finset ι, A.sup fun i => (S.send i.1 s u).map (t.sol B s) :=
      le_antisymm
        (iSup_le fun f => iSup_le fun hf => iSup_le fun hsc => iSup_le fun hw => by
          have hmem : (⟨f, hf, hsc, hw⟩ : ι) ∈ ({⟨f, hf, hsc, hw⟩} : Finset ι) :=
            Finset.mem_singleton_self _
          exact (Finset.le_sup (f := fun i : ι => (S.send i.1 s u).map (t.sol B s)) hmem).trans
            (le_iSup (fun A : Finset ι => A.sup fun i => (S.send i.1 s u).map (t.sol B s)) _))
        (iSup_le fun A => Finset.sup_le fun i _ =>
          le_iSup_of_le i.1 (le_iSup_of_le i.2.1 (le_iSup_of_le i.2.2.1 (le_iSup_of_le i.2.2.2 le_rfl))))
    rw [heq]
    exact hclosed.mem_of_tendsto (tendsto_atTop_iSup fun _ _ hle => Finset.sup_mono hle)
      (Eventually.of_forall hfin)
  have h : S.gen (t.sol B) s ≤ t.sec B (t.span (t.sol B) s) :=
    fun w => le_inf (hgen.gen_le (hsol.module_sol B) s w)
      (hsat.le_sat (hgen.module_gen _ _) hneut_gen le_rfl w)
  obtain ⟨hx, hx'⟩ := tape_le_deg_of_growth t hsq hreg hsat sec_growth'
    (r := len (t.sol B s) - s * len (t.span (t.sol B) s))
    ((eventually_ge_atTop s).mono fun w hw => le_trans (by
      rw [hgen.len_gen (hsol.module_sol B) (hsol.prefixClosed_sol B) hw]
      exact le_of_eq (by ring)) (len_mono (h w)))
  exact ⟨hx, (tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B hx s).antisymm
    (sub_le_iff_le_add.mp hx')⟩

theorem tape_delay_good (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (B : t.Hist) : (t.delay B).Good where
  sup := defect_small_sup t hop hsq hreg hsat
  inf := defect_small_inf t hop hsq hreg hsat
  super h k := by
    have hb : B.On (t.Stable 1) := fun _ _ => by
      simp [TapeFull.Stable, hreg.act_one, Stage.Obj.Hom.one_map]
    have hg := tape_deg_grade t hop hsq hreg hsat hsol sec_growth' hop.good_one hb h k
    simpa [TapeFull.delay, hreg.act_one, Stage.Obj.Hom.one_map, Stage.Obj.Hom.one_comap, hop.cost_one] using hg
  closed := tape_closed_delay t hop hsq hreg hsat hgen hsol sec_growth' B
  bound h := tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B h
  attain s := ⟨_, tape_opt_span t hop hsq hreg hsat hgen hsol sec_growth' B s⟩

theorem tape_propagate (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {f : D.R} {B : t.Hist} {s w : ℝ}
    (hf : Op.Good D.n f) (hB : B.On (t.Stable f)) (hw : Op.cost D.n f ≤ w - s) :
    (t.act f).map (t.hn B s) ≤ t.hn B w := by
  have hd := tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth' B
  have hs : t.Opt B s (t.hn B s) := delay_opt_leader hd s
  have hu : t.Opt B w (t.hn B w) := delay_opt_leader hd w
  obtain ⟨hk, hi⟩ := defect_small_grade t hop hsq hreg hsat hf hs.1 hu.1
  apply le_sup_left.trans
  apply delay_le_leader
  refine ⟨hi, (tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B hi w).antisymm ?_⟩
  have e := (t.act f).gap_map (t.hn B s) (t.hn B w)
  have g := mul_le_mul_of_nonneg_right hw (gap_nonneg ((t.act f).map (t.hn B s)) (t.hn B w))
  rw [gap_eq_sup] at e g
  rw [gap_eq] at e
  linear_combination tape_deg_grade t hop hsq hreg hsat hsol sec_growth' hf hB hs.1 hu.1 +
    g + tape_le_len_sol t hop hreg hsat hgen hsol sec_growth' B hk s - hs.2 - hu.2 - s * e

theorem tape_propagate_pure (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    {B : t.Hist} {s w : ℝ} {f : D.R}
    (hB : B.On t.Sp) (hw : s < w) (hf : Op.Good D.n f) (hp : Op.Pure f) :
    (t.act f).map (t.hn B s) ≤ t.hn B w := by
  have h := sub_pos.mpr hw
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Op.cost D.n f ≤ n * (w - s) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Op.cost D.n f / (w - s))
    exact ⟨n, (div_le_iff₀ h).mp hn.le⟩
  induction n generalizing f with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hn
    exact tape_propagate t hop hsq hreg hsat hgen hsol sec_growth' hf
      (fun _ hm => hB _ hm hf hp) (hn.trans h.le)
  | succ n ih =>
    let q : Nat.Primes := ⟨2, Nat.prime_two⟩
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] at hn
    obtain ⟨a, b, e, ha, hb, hca, hcb, hla, hlb⟩ :=
      hop.radix hf q h.le (mul_nonneg n.cast_nonneg h.le) hn
    have hr : Op.Rat D.n (scriptPow D q (w - s)) := hop.rat_qpow q (w - s)
    rw [e, hreg.act_add (hop.good_rat ha) (hop.rat_mul hr (hop.good_rat hb)),
      hreg.act_mul hr (hop.good_rat hb)]
    have hadd_le : ∀ {f1 f2 : Stage.Obj.Hom t.Reg t.Reg} {U V : t.Cut},
        f1.map U ≤ V → f2.map U ≤ V → (f1 + f2).map U ≤ V := by
      intro f1 f2 U V h1 h2 y hy
      obtain ⟨x, hx, rfl⟩ := Stage.Obj.Hom.mem_map.mp hy
      exact add_mem (h1 (f1.map_mem hx)) (h2 (f2.map_mem hx))
    refine hadd_le (tape_propagate t hop hsq hreg hsat hgen hsol sec_growth' ha
      (fun _ hm => hB _ hm ha (hla hp)) hca) ?_
    rw [Stage.Obj.Hom.mul_map]
    have hu : t.Opt B w (t.hn B w) :=
      delay_opt_leader (tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth' B) w
    exact (Stage.Obj.Hom.map_mono _ (ih hb (hlb hp) hcb)).trans
      (hsat.stable_scalar hr ⟨_, rfl⟩ (subset_closure hu.1))

theorem hn_of_trend (hop : OpFacts D) (hsq : SqFacts S) (hreg : RegisterOk t)
    (hsat : SaturationOk t) (hgen : GenerationOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (close_history' : ∀ {B : t.Hist}, B.On t.Adm → ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ f : t.Cut → t.Cut,
        B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
          (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
          (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε)) : HNOk t where
  delay_good := tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth'
  opt_span := tape_opt_span t hop hsq hreg hsat hgen hsol sec_growth'
  sp_hn {B} hB s _ hf hp :=
    ge_of_tendsto (delay_right (tape_delay_good t hop hsq hreg hsat hgen hsol sec_growth' B) s)
      (eventually_mem_nhdsWithin.mono fun _ hw =>
        tape_propagate_pure t hop hsq hreg hsat hgen hsol sec_growth' hB hw hf hp)
  stable_hn hf hz _ hB s :=
    tape_propagate t hop hsq hreg hsat hgen hsol sec_growth' hf hB (by linarith)
  close_history := close_history'

end ProfilesAndHN

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

end
end

section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Complete `Perturb.lean` port (`close_history`!) and `HNOk` assembly helper for
`L-bsd-sha-av-tape-p457-sol-prof-hn` (`Prof` + `HN` half, PC #1).

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Tape/Perturb.lean
- OAI/NumberTheory/ShaFiniteness/Tape/LossCompare.lean (`idx_move`)
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeFull

section PerturbLayer

variable {D : Script} {S : SquareFull D} (t : TapeFull S)

theorem tape_subPart_le {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L : T.Lat) {d : ℝ} (hd : 0 ≤ d) :
    TapeFull.subPart U L (L.down d) ≤ L := fun _ hx => by
  obtain ⟨_, ha, _, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact add_mem ha.1 (L.down_le hd hb)

theorem tape_down_le_subPart {H : Stage} {M : H.Motion} {T : Tower M}
    (U : T.Sub) (L : T.Lat) (d : ℝ) :
    L.down d ≤ TapeFull.subPart U L (L.down d) := fun _ hx =>
  AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, _, hx, zero_add _⟩

theorem tape_subPart_mono {H : Stage} {M : H.Motion} {T : Tower M}
    {U V : T.Sub} (hUV : U ≤ V) {L K : T.Lat} (hLK : L ≤ K) (d : ℝ) :
    TapeFull.subPart U L (L.down d) ≤ TapeFull.subPart V K (K.down d) := fun _ hx => by
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
  exact AddSubgroup.mem_sup.mpr ⟨a, ⟨hLK ha.1, hUV ha.2⟩, b, Tower.Lat.down_mono d hLK hb, rfl⟩

/-- `V.idx L (subPart U L (L.down d)) = d * (V.rank - U.rank)` when `U ≤ V` and `0 ≤ d`. -/
theorem tape_idx_subPart {H : Stage} {M : H.Motion} {T : Tower M}
    {U V : T.Sub} (hUV : U ≤ V) (L : T.Lat) {d : ℝ} (hd : 0 ≤ d) :
    V.idx L (TapeFull.subPart U L (L.down d)) = d * (V.rank - U.rank) := by
  let K : T.Lat := TapeFull.subPart U L (L.down d)
  have hKL : K ≤ L := tape_subPart_le U L hd
  have hDK : L.down d ≤ K := tape_down_le_subPart U L d
  have hadd : V.idx L K + V.idx K (L.down d) = V.idx L (L.down d) :=
    V.idx_add L K (L.down d)
  have hsubU : U.subLat K = U.subLat L :=
    le_antisymm (U.subLat_mono hKL) fun x hx =>
      AddSubgroup.mem_sup.mpr ⟨U.incl x, ⟨hx, x.property⟩, 0, zero_mem _, add_zero _⟩
  have hU_zero : U.idx L K = 0 := by
    rw [← U.idx_subLat, hsubU, Tower.Lat.idx_self]
  have htop : ∀ {W : T.Sub}, U ≤ W → W.cut K (L.down d) = ⊤ := fun {W} hUW =>
    top_unique fun z _ => by
      obtain ⟨⟨x, hx⟩, rfl⟩ := K.cls_surj (L.down d) z
      obtain ⟨y, hy, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hx
      refine Tower.Sub.mem_cut.mpr ⟨⟨y, AddSubgroup.mem_sup.mpr ⟨y, hy, 0, zero_mem _, add_zero _⟩⟩,
        hUW hy.2, ?_⟩
      rw [eq_comm, Tower.Lat.cls_eq_cls]
      simpa using (show b ∈ L.down d from hb)
  have hKD : V.idx K (L.down d) = U.idx L (L.down d) := by
    rw [← U.idx_add L K (L.down d), hU_zero, zero_add,
      V.idx_of_le hDK, U.idx_of_le hDK, htop hUV, htop le_rfl]
  rw [V.idx_down L d] at hadd
  rw [U.idx_down L d] at hKD
  linarith

def TapeNear (A B : t.Hist) (r : ℝ) : Prop :=
  ∃ C : t.Hist, (∀ v, t.lat C v ≤ t.lat A v) ∧ (∀ v, t.lat C v ≤ t.lat B v) ∧
    (t.deg A ⊤ - t.deg C ⊤) + (t.deg B ⊤ - t.deg C ⊤) ≤ r

theorem tape_near_self (A : t.Hist) : TapeNear t A A 0 :=
  ⟨A, fun _ => le_rfl, fun _ => le_rfl, by simp⟩

theorem tape_near_mono {A B : t.Hist} {r s : ℝ} (h : TapeNear t A B r) (hle : r ≤ s) :
    TapeNear t A B s := by
  obtain ⟨C, a, b, k⟩ := h
  exact ⟨C, a, b, k.trans hle⟩

theorem tape_red_top {v : AllVPlace D.K} (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t) [S.W.C.Strict] :
    t.red v ⊤ = ⊤ := by
  have hadm : t.Adm ⊤ := subset_closure (defect_cheap_top t hsq hreg hsat).1
  exact Tower.Sub.eq_of_rank le_top (by
    rw [hvert.rank_red v hadm, len_top, hreg.total_cut, Tower.Sub.rank_top, hvert.vert_rank])

theorem tape_red_le_top (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hvert : VerticalOk t) (X : t.Cut) (v : AllVPlace D.K) :
    t.red v X ≤ t.red v ⊤ := by
  have hadm : t.Adm ⊤ := subset_closure (defect_cheap_top t hsq hreg hsat).1
  by_cases h : t.Adm X
  · exact hvert.red_mono v h hadm le_top
  · simp [TapeFull.red, h]

theorem tape_deg_cons_top (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hvert : VerticalOk t) {m : Move D.K t.Cut} (h : t.Adm m.X) (B : t.Hist) :
    t.deg (m :: B) ⊤ = t.deg B ⊤ - (VPlaceWeight m.v.2 * m.d) * (1 - len m.X) := by
  have hle : t.red m.v m.X ≤ t.red m.v ⊤ :=
    tape_red_le_top t hreg hsq hsat hvert m.X m.v
  rw [tape_deg_cons, tape_idx_subPart hle _ m.nonneg,
    hvert.rank_red m.v (subset_closure (defect_cheap_top t hsq hreg hsat).1),
    hvert.rank_red m.v h, len_top, hreg.total_cut]
  ring

theorem tape_lat_cons_mono (hvert : VerticalOk t) {A B : t.Hist}
    (h : ∀ v, t.lat A v ≤ t.lat B v) (m : Move D.K t.Cut)
    {X Y : t.Cut} (hX : t.Adm X) (hY : t.Adm Y) (hle : X ≤ Y) (v : AllVPlace D.K) :
    t.lat ({m with X := X} :: A) v ≤ t.lat ({m with X := Y} :: B) v := by
  classical
  simp only [tape_lat_cons]
  split
  · exact tape_subPart_mono (hvert.red_mono v hX hY hle) (h v) m.d
  · exact h v

theorem tape_dist_sol_of_le (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B)
    {A B : t.Hist} (h : ∀ v, t.lat A v ≤ t.lat B v) (w : ℝ) :
    dist (t.sol A w) (t.sol B w) ≤ t.deg B ⊤ - t.deg A ⊤ := by
  have htop : t.Small ⊤ := (defect_cheap_top t hsq hreg hsat).1
  have hgr (H : t.Hist) : Tendsto (fun u => len (t.sol H u) - u) atTop (𝓝 (t.deg H ⊤)) := by
    have := sec_growth' H htop
    simpa only [TapeFull.sec, sat_top_of_reg t, Pi.top_apply, inf_top_eq, len_top,
      hreg.total_cut, mul_one] using this
  apply ge_of_tendsto ((hgr B).sub (hgr A))
  filter_upwards [eventually_ge_atTop w] with s hs
  rw [← hsol.prefixClosed_sol A hs, ← hsol.prefixClosed_sol B hs,
    sub_sub_sub_cancel_right, ← dist_rank_of_le (sol_le_of_lat_le h s)]
  exact Stage.Obj.Hom.dist_comap_le ..

theorem tape_near_sol (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B)
    {A B : t.Hist} {r : ℝ} (h : TapeNear t A B r) (w : ℝ) :
    dist (t.sol A w) (t.sol B w) ≤ r := by
  obtain ⟨C, a, b, k⟩ := h
  exact (dist_triangle_left _ _ (t.sol C w)).trans
    ((add_le_add (tape_dist_sol_of_le t hreg hsq hsat hsol sec_growth' sol_le_of_lat_le a w)
      (tape_dist_sol_of_le t hreg hsq hsat hsol sec_growth' sol_le_of_lat_le b w)).trans k)

theorem tape_near_deg (hreg : RegisterOk t) (hsq : SqFacts S) (hsat : SaturationOk t)
    (hvert : VerticalOk t)
    {A B : t.Hist} {r : ℝ} (h : TapeNear t A B r) (X : t.Cut) :
    |t.deg A X - t.deg B X| ≤ r := by
  obtain ⟨C, a, b, k⟩ := h
  have d := add_le_add
    (tape_deg_diff_mono t a (tape_red_le_top t hreg hsq hsat hvert X))
    (tape_deg_diff_mono t b (tape_red_le_top t hreg hsq hsat hvert X))
  exact abs_le.mpr (by constructor <;> linarith [tape_deg_mono t a X, tape_deg_mono t b X])

theorem tape_near_cons (hop : OpFacts D) (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t)
    {A B : t.Hist} {r : ℝ} (h : TapeNear t A B r)
    (m : Move D.K t.Cut) {X Y : t.Cut} (hX : t.Adm X) (hY : t.Adm Y) :
    TapeNear t ({m with X := X} :: A) ({m with X := Y} :: B)
      ((VPlaceWeight m.v.2 * m.d) * dist X Y + r) := by
  obtain ⟨C, a, b, k⟩ := h
  obtain ⟨x, hx, lx⟩ := mem_closure_iff_seq_limit.mp hX
  obtain ⟨y, hy, ly⟩ := mem_closure_iff_seq_limit.mp hY
  have had : t.Adm (X ⊓ Y) :=
    isClosed_closure.mem_of_tendsto ((continuous_inf.tendsto (X, Y)).comp (lx.prodMk_nhds ly))
      (Eventually.of_forall fun n => subset_closure (defect_small_inf t hop hsq hreg hsat (hx n) (hy n)))
  refine ⟨{m with X := X ⊓ Y} :: C,
    tape_lat_cons_mono t hvert a m had hX inf_le_left,
    tape_lat_cons_mono t hvert b m had hY inf_le_right, ?_⟩
  rw [tape_deg_cons_top t hreg hsq hsat hvert hX,
    tape_deg_cons_top t hreg hsq hsat hvert had,
    tape_deg_cons_top t hreg hsq hsat hvert hY,
    dist_eq_d1, d1, gap_eq, gap_eq, inf_comm Y X]
  dsimp only
  linarith

def histCost (B : t.Hist) : ℝ := (B.map fun m => VPlaceWeight m.v.2 * m.d).sum

theorem histCost_nonneg (B : t.Hist) : 0 ≤ histCost t B := by
  induction B with
  | nil => simp [histCost]
  | cons m B ih =>
    exact add_nonneg (mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg) ih

theorem tape_near_instCut (hop : OpFacts D) (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t)
    {B : t.Hist} (hB : B.On t.Adm) {δ : ℝ} {f : t.Cut → t.Cut}
    (h : B.On fun X => t.Adm (f X) ∧ dist (f X) X < δ) :
    TapeNear t (B.instCut f) B (histCost t B * δ) := by
  induction B with
  | nil => simpa [histCost, History.instCut] using tape_near_self t []
  | cons m B ih =>
    have hcost : histCost t (m :: B) = VPlaceWeight m.v.2 * m.d + histCost t B := rfl
    rw [hcost, add_mul]
    have hhead := h m (List.mem_cons_self ..)
    have htail : History.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) B :=
      fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hBhead := hB m (List.mem_cons_self ..)
    have hBtail : History.On t.Adm B := fun x hx => hB x (List.mem_cons_of_mem _ hx)
    exact tape_near_mono t
      (tape_near_cons t hop hreg hsq hsat hvert (ih hBtail htail) m hhead.1 hBhead)
      (add_le_add (mul_le_mul_of_nonneg_left hhead.2.le
        (mul_nonneg (VPlaceWeight_pos m.v.2).le m.nonneg)) le_rfl)

/-- Complete `Perturb.lean` proof of `HNOk.close_history`! -/
theorem tape_close_history (hop : OpFacts D) (hreg : RegisterOk t) (hsq : SqFacts S)
    (hsat : SaturationOk t) (hvert : VerticalOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B)
    {B : t.Hist} (hB : B.On t.Adm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : t.Cut → t.Cut,
      B.On (fun X => t.Adm (f X) ∧ dist (f X) X < δ) →
        (∀ w, dist (t.sol (B.instCut f) w) (t.sol B w) < ε) ∧
        (∀ X, |t.deg (B.instCut f) X - t.deg B X| < ε) := by
  have hpos : 0 < histCost t B + 1 := add_pos_of_nonneg_of_pos (histCost_nonneg t B) zero_lt_one
  refine ⟨ε / (histCost t B + 1), div_pos hε hpos, fun f hf => ?_⟩
  have hk : histCost t B * (ε / (histCost t B + 1)) < ε := by
    rw [← mul_div_assoc, div_lt_iff₀ hpos]; linarith
  have hn := tape_near_instCut t hop hreg hsq hsat hvert hB hf
  exact ⟨fun w => (tape_near_sol t hreg hsq hsat hsol sec_growth' sol_le_of_lat_le hn w).trans_lt hk,
         fun X => (tape_near_deg t hreg hsq hsat hvert hn X).trans_lt hk⟩

/-- Single combined entry point producing `ProfilesOk t ∧ HNOk t` directly! -/
theorem profiles_and_hn (hop : OpFacts D) (hsq : SqFacts S)
    (hreg : RegisterOk t) (hsat : SaturationOk t) (hgen : GenerationOk t)
    (hvert : VerticalOk t) (hsol : SolutionsOk t)
    (sec_growth' : ∀ (B : t.Hist) {X : t.Cut}, t.Small X →
      Tendsto (fun w => len (t.sec B X w) - w * len X) atTop (𝓝 (t.deg B X)))
    (sol_le_of_lat_le : ∀ {A B : t.Hist}, (∀ v, t.lat A v ≤ t.lat B v) → t.sol A ≤ t.sol B) :
    ProfilesOk t ∧ HNOk t :=
  ⟨profiles_of_trend t hop hsq hreg hsat hgen hsol sec_growth',
   hn_of_trend t hop hsq hreg hsat hgen hsol sec_growth'
     (fun {_} hB {_} hε => tape_close_history t hop hreg hsq hsat hvert hsol sec_growth' sol_le_of_lat_le hB hε)⟩

end PerturbLayer

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

end
end

section
/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Assembles complete `opFacts_of_script : ∀ D : Script, OpFacts D` combining
`OpBase.lean` (from `saturation`) with pure-Mathlib `Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_radix` and `Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_rat_mul`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvTapeP457SolProfHn (op_good_one op_cost_nonneg op_good_rat op_good_qpow op_cost_qpow script_scalar_one script_pow_ne_zero script_pow_zero script_rat_pow)

theorem opFacts_of_script (D : Script) : OpFacts D where
  good_one := (op_good_one (Fits.large D.S (n := D.n))).1
  cost_one := (op_good_one (Fits.large D.S (n := D.n))).2
  scalar_one := script_scalar_one D
  one_ne_zero := by
    have h0 := script_pow_ne_zero D ⟨2, Nat.prime_two⟩ 0
    have h1 := script_pow_zero D ⟨2, Nat.prime_two⟩
    exact fun he => h0 (by rw [h1]; exact he)
  cost_nonneg hf := op_cost_nonneg (Fits.large D.S (n := D.n)) hf
  good_rat hf := op_good_rat hf
  rat_mul hf hg := Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_rat_mul hf hg
  good_qpow q _ hd := (op_good_qpow q hd).1
  cost_qpow q _ hd := op_cost_qpow q hd
  rat_qpow q d := script_rat_pow D q d
  radix hf p _ _ hd he hc := Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod.op_radix hf p hd he hc

end Conjectures.Bsd.ShaAvTapeP457SolProfHn.ProfHnMod

end
end

