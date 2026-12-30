import Conjectures.Bsd.S1P751XtrLiveScores.M07cPlayMeltTap

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Permutation action (`Play/Act`), exchangeable variance (`Play/Watch`),
   threshold inspection (`Play/Find`), and variance band selection (`Play/Band`). -/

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
open W1.ScaleSeq (Q QN)
open W2.HX (Obs Knobs Sig)
open W3.XTR (Bit hpermApply accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials PlayDeck PlayBuild PlayBand
open scoped Classical

namespace PlayBand

/-! ## 4. `Play/Act`: Permutation Action and Symmetry -/

section PlayAct
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

omit [PlayerDials.Deep G] in
theorem slide (g : HPerm Ω) (X Y : (room Ω pos).Ray) :
    (X.pull g).pair Y = X.pair (Y.pull (hpermInv g)) := by
  rw [← Ray.pull_pair X (Y.pull (hpermInv g)) g, ← Ray.pull_mul, hperm_inv_mul, Ray.pull_one]

omit [PlayerDials.Deep G] in
theorem pull_mild {p : G.R} {X : (room Ω pos).Ray} (h : X.Mild p) (g : HPerm Ω) :
    (X.pull g).Mild p := by rwa [Ray.Mild, Ray.pull_energy]

private theorem grow_to_res_PB {G : Scale} {x : Hy ℝ} (mx : G.Mod x) :
    W1.Grow x (res G x).val 1 := by
  have hle1 : |x - (res G x).val| ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact res_approx mx ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hgt.le⟩
  have habs : |(res G x).val| ≤ |x| + 1 := by
    have htri := abs_sub_abs_le_abs_sub (res G x).val x
    rw [abs_sub_comm] at htri; linarith only [htri, hle1]
  refine ⟨2, ?_⟩
  rw [abs_one, mul_one]
  have h2 : (2 : Hy ℝ) ≤ max 2 |x| := le_max_left _ _
  have ha : |x| ≤ max 2 |x| := le_max_right _ _
  nlinarith only [habs, h2, ha]

theorem bank_perm (p : HPerm Bank) (f : Bank → G.R) (hf : ∃ u, Approx (I := Bank) f u) :
    hsum (I := Bank) (fun i => f (hpermApply p i)) = hsum (I := Bank) f := by
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  have hfeq : (fun i => f (hpermApply p i)) = fun i => f (ieval (hpermArr p) i) :=
    funext fun i => by rw [hpermArr_eval]
  have hbij : Function.Bijective (ieval (hpermArr p)) := by
    have heq : ieval (hpermArr p) = hpermApply p := funext (hpermArr_eval p)
    rw [heq]; exact hpermApply_bijective p
  have hf_p : ∃ u, Approx (I := Bank) (fun i => f (hpermApply p i)) u := by
    obtain ⟨u, hu⟩ := hf
    obtain ⟨up, hup⟩ := internalComp ⟨u, rfl⟩ (hpermArr_internal p)
    exact ⟨up, fun i => by rw [← congrFun hup i]; exact hu (hpermApply p i)⟩
  have havg := ravg_reindex (hpermArr p) hbij hf
  rw [← hfeq, Deck.bank_avg _ hf_p, Deck.bank_avg _ hf] at havg
  have hp_ne : pool.cash G ≠ 0 := by
    have hNpos : (0 : Hy ℝ) < hnatToReal N := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)
    have hinv : pool.cash G * res G (hnatToReal N) = 1 := by
      unfold Gain.cash
      rw [← res_mul_of_mod (pool.mod G) (Deck.bank_mod_deep G)]
      change res G ((hnatToReal N)⁻¹ * hnatToReal N) = 1
      rw [inv_mul_cancel₀ hNpos.ne', res_one G]
    intro h0; rw [h0, zero_mul] at hinv; exact zero_ne_one hinv
  exact mul_left_cancel₀ hp_ne havg

theorem spin_score {g : HPerm Ω} {F : Bay (room Ω pos) (peak G)}
    {X Y : (room Ω pos).Ray} {a b : Bank → (room Ω pos).Ray}
    (x : F.Score (small_bank G) a X) (y : F.Score (small_bank G) b Y) (p : HPerm Bank)
    (h : ∀ i, Ray.Near (peak G) ((a (hpermApply p i)).pull g) (b i)) :
    Ray.Near (peak G) (X.pull g) Y := by
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  have hc_gr : W1.Grow (peak G).val (res G (hnatToReal (hcard Bank))).val 1 := Deck.smallCard G
  have heq (Z : (room Ω pos).Ray) (z : Z.Mild (peak G)) :
      W1.AlmostEq (peak G).val
        (hsum (I := Bank) (fun i => (a i).pair (Z.pull (hpermInv g)))).val
        (hsum (I := Bank) (fun i => (b i).pair Z)).val := by
    rw [← bank_perm p (fun i => (a i).pair (Z.pull (hpermInv g))) (x.pair_approx (Z.pull (hpermInv g)))]
    have ha_p : ∃ u, Approx (I := Bank) (fun i => (a (hpermApply p i)).pair (Z.pull (hpermInv g))) u := by
      obtain ⟨u, hu⟩ := x.pair_approx (Z.pull (hpermInv g))
      obtain ⟨up, hup⟩ := internalComp ⟨u, rfl⟩ (hpermArr_internal p)
      exact ⟨up, fun i => by rw [← congrFun hup i]; exact hu (hpermApply p i)⟩
    refine almostEq_hsum (small_bank G) hc_gr ha_p (y.pair_approx Z) fun i => ?_
    rw [← slide g (a (hpermApply p i)) Z]
    exact (h i).pair_l z
  have hmX := pull_mild x.cal.mild g
  have hex := heq (X.pull g) hmX
  have hinv_eq : (X.pull g).pull (hpermInv g) = X := by
    rw [← Ray.pull_mul, hperm_mul_inv, Ray.pull_one]
  rw [hinv_eq] at hex
  have hey := heq Y y.cal.mild
  have hey' : W1.AlmostEq (peak G).val
      (hsum (I := Bank) (fun i => (b i).pair Y)).val
      (hsum (I := Bank) (fun i => (a i).pair (Y.pull (hpermInv g)))).val := by
    have hneg := much_neg hey; rwa [neg_sub] at hneg
  have h1 := x.eq x.cal
  have h2 := y.eq y.cal
  have h3 := x.le (pull_mild y.cal.mild (hpermInv g))
  have h4 := y.le hmX
  have hle1 : W1.AlmostLE (peak G).val (X.energy).val ((X.pull g).pair Y).val := by
    rw [Ray.pair_comm (X.pull g) Y]
    exact almostLe_of_almostEq_le (almostEq_trans h1 hex) h4
  have hle2 : W1.AlmostLE (peak G).val (Y.energy).val ((X.pull g).pair Y).val := by
    rw [slide g X Y]
    exact almostLe_of_almostEq_le (almostEq_trans h2 hey') h3
  have hform := (X.pull g).d2_formula Y
  rw [Ray.pull_energy] at hform
  unfold Ray.Near
  rw [hform]
  have hd2_le : W1.AlmostLE (peak G).val (X.energy + Y.energy - 2 * (X.pull g).pair Y).val 0 := by
    have h0 : X.energy + Y.energy - 2 * (X.pull g).pair Y =
        (X.energy - (X.pull g).pair Y) + (Y.energy - (X.pull g).pair Y) := by ring
    rw [h0]
    exact almostLe_add_zero hle1 hle2
  have hnn : (0 : Hy ℝ) ≤ (X.energy + Y.energy - 2 * (X.pull g).pair Y).val := by
    rw [← hform]; exact Ray.d2_nonneg _ _
  change W1.Much (peak G).val (max ((X.energy + Y.energy - 2 * (X.pull g).pair Y).val - 0) 0) 1 at hd2_le
  rwa [sub_zero, max_eq_left hnn] at hd2_le
where
  almostEq_trans {p a b c : Hy ℝ} (h1 : W1.AlmostEq p a b) (h2 : W1.AlmostEq p b c) : W1.AlmostEq p a c := by
    change W1.Much p (a - c) 1
    have hs := much_add h1 h2; simpa only [sub_add_sub_cancel] using hs
  almostLe_of_almostEq_le {p : G.R} {a b c : G.R} (h1 : W1.AlmostEq p.val a.val b.val)
      (h2 : W1.AlmostLE p.val b.val c.val) : W1.AlmostLE p.val a.val c.val := by
    have hle : max 0 (a.val - c.val) ≤ |a.val - b.val| + max 0 (b.val - c.val) := by
      rcases le_total 0 (a.val - c.val) with h | h
      · rw [max_eq_right h]; linarith only [le_abs_self (a.val - b.val), le_max_right (0 : Hy ℝ) (b.val - c.val)]
      · rw [max_eq_left h]; exact add_nonneg (abs_nonneg _) (le_max_left _ _)
    have hm : W1.Much p.val (|a.val - b.val| + max 0 (b.val - c.val)) 1 :=
      much_add (much_abs_of h1) (by rw [max_comm]; exact h2)
    change W1.Much p.val (max (a.val - c.val) 0) 1
    rw [max_comm]
    exact much_of_abs_le hm (by rw [abs_of_nonneg (le_max_left _ _)]; exact hle.trans (le_abs_self _))
  almostLe_add_zero {p : G.R} {a b c : G.R} (h1 : W1.AlmostLE p.val a.val c.val)
      (h2 : W1.AlmostLE p.val b.val c.val) : W1.AlmostLE p.val ((a - c) + (b - c)).val 0 := by
    have hle : max 0 (((a - c) + (b - c)).val - 0) ≤ max 0 (a.val - c.val) + max 0 (b.val - c.val) := by
      change max 0 (((a.val - c.val) + (b.val - c.val)) - 0) ≤ _
      rw [sub_zero]
      rcases le_total 0 ((a.val - c.val) + (b.val - c.val)) with h | h
      · rw [max_eq_right h]; linarith only [le_max_right (0 : Hy ℝ) (a.val - c.val), le_max_right (0 : Hy ℝ) (b.val - c.val)]
      · rw [max_eq_left h]; exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    have hm : W1.Much p.val (max 0 (a.val - c.val) + max 0 (b.val - c.val)) 1 :=
      much_add (by rw [max_comm]; exact h1) (by rw [max_comm]; exact h2)
    change W1.Much p.val (max (((a - c) + (b - c)).val - 0) 0) 1
    rw [max_comm]
    exact much_of_abs_le hm (by rw [abs_of_nonneg (le_max_left _ _)]; exact hle.trans (le_abs_self _))

end PlayAct
end PlayBand

namespace PlayDeck.Deck
open PlayBand

section ActDeck
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {d : Deck (room Ω pos)} {g : HPerm Ω} {u v : Pairing}

def Spot (d : Deck (room Ω pos)) (g : HPerm Ω) (u v : Pairing) : Prop :=
  ∀ s : Bit, Ray.Near (peak G) ((d.x u s).pull g) (d.x v s)

theorem Spot.a (e : d.Spot g u v) (c : Cell) (s : Bit) :
    Ray.Near (peak G) ((d.a u c s).pull g) (d.a v c s) := by
  unfold Deck.a
  rw [Ray.bend_pull]
  have h1 : ((d.x u (side c s)).pull g).Whole (peak G) := by
    obtain ⟨r, hr0, hr_gr, hbox⟩ := (d.x_wave u (side c s)).fst
    exact ⟨r, hr0, hr_gr, fun w => hbox (hpermApply g w)⟩
  obtain ⟨g1, d1, hgen, heq1, heq2, _⟩ := (dial_tame c s).gentle h1 (d.x_wave v (side c s)).fst
  rw [heq1, heq2]
  exact (e (side c s)).bend hgen

theorem Spot.X (e : d.Spot g u v) (s : Bit) :
    Ray.Near (peak G) ((d.X u s).pull g) (d.X v s) := by
  unfold Deck.X; rw [Gain.pull]; exact cool.near_peak (e s)

theorem Spot.Wind (e : d.Spot g u v) (s : Bit) :
    Ray.Near (peak G) ((d.Wind u s).pull g) (d.Wind v s) := by
  unfold Deck.Wind; rw [Gain.pull]; exact dry.near_peak (e.a variance s)

theorem Plays.spin (a : d.Plays) (b b' : Bit) (q q' : Page) (s : Bit) (p : HPerm Bank)
    (x : ∀ i : Bank, d.Spot g (ipair b (hpermApply p i)) (ipair b' i))
    (matchup : ∀ i : Bank, ieval q (hpermApply p i) = ieval q' i) :
    Ray.Near (peak G) ((d.path b q s N).pull g) (d.path b' q' s N) := by
  refine spin_score (a.score b q s) (a.score b' q' s) p fun i => ?_
  unfold atom; rw [matchup i]; exact (x i).a (ieval q' i) s

theorem Plays.hold (a : d.Plays) (b : Bit) (q : Page) (s : Bit) {j : Hy ℕ} (lt : j ≤ N)
    (x : ∀ i : Bank, hval i < j → d.Spot g (ipair b i) (ipair b i)) :
    Ray.Near (peak G) ((d.path b q s j).pull g) (d.path b q s j) := by
  refine spin_score (a.score_at b q s lt) (a.score_at b q s lt) (hpermOne Bank) fun i => ?_
  rw [hpermApply_one]; unfold Fold.mask; split_ifs with hi
  · exact (x i hi).a (ieval q i) s
  · rw [Ray.zero_pull]; exact Ray.Near.refl _

/-- Exchangeability of both sides jointly (`Play/Act`). -/
def Even (d : Deck (room Ω pos)) : Prop :=
  ∀ p : HPerm Pairing, ∃ g : HPerm Ω, ∀ u : Pairing, d.Spot g (hpermApply p u) u

/-- Exchangeability of live side only (`Play/Act`). -/
def Free (d : Deck (room Ω pos)) : Prop :=
  ∀ p : HPerm Bank, ∃ g : HPerm Ω, ∀ i : Bank, d.Spot g (ipair live (hpermApply p i)) (ipair live i)

end ActDeck
end PlayDeck.Deck

/-! ## 5. `Play/Watch`: Swap Permutations and Exchangeable Variance -/

namespace PlayBand
section PlayWatch
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

private theorem res_add_val_eq {G : Scale} (a b : G.R) :
    a + b = res G (a.val + b.val) := by
  calc a + b = res G a.val + res G b.val := by rw [res_val, res_val]
    _ = res G (a.val + b.val) := (res_add_of_mod (mod_mem a.property) (mod_mem b.property)).symm

private theorem res_sub_val_eq {G : Scale} (a b : G.R) :
    a - b = res G (a.val - b.val) := by
  calc a - b = res G a.val - res G b.val := by rw [res_val, res_val]
    _ = res G (a.val - b.val) := (res_sub_of_mod (mod_mem a.property) (mod_mem b.property)).symm

private theorem res_mul_val_eq {G : Scale} (a b : G.R) :
    a * b = res G (a.val * b.val) := by
  calc a * b = res G a.val * res G b.val := by rw [res_val, res_val]
    _ = res G (a.val * b.val) := (res_mul_of_mod (mod_mem a.property) (mod_mem b.property)).symm

private theorem grow_res_add {G : Scale} {p a b : G.R}
    (ha : W1.Grow p.val a.val 1) (hb : W1.Grow p.val b.val 1) :
    W1.Grow p.val (a + b).val 1 := by
  rw [res_add_val_eq]
  exact grow_of_mod_grow (mod_add (mod_mem a.property) (mod_mem b.property)) (grow_add ha hb)

private theorem grow_res_sub {G : Scale} {p a b : G.R}
    (ha : W1.Grow p.val a.val 1) (hb : W1.Grow p.val b.val 1) :
    W1.Grow p.val (a - b).val 1 := by
  rw [res_sub_val_eq]
  have hnb : W1.Grow p.val (-b.val) 1 := by obtain ⟨k, hk⟩ := hb; exact ⟨k, by rwa [abs_neg]⟩
  exact grow_of_mod_grow (mod_sub (mod_mem a.property) (mod_mem b.property))
    (by rw [sub_eq_add_neg]; exact grow_add ha hnb)

private theorem grow_res_mul {G : Scale} {p a b : G.R}
    (ha : W1.Grow p.val a.val 1) (hb : W1.Grow p.val b.val 1) :
    W1.Grow p.val (a * b).val 1 := by
  rw [res_mul_val_eq]
  exact grow_of_mod_grow (mod_mul (mod_mem a.property) (mod_mem b.property))
    (by simpa only [mul_one] using grow_mul ha hb)

private theorem grow_of_res_sq {G : Scale} {p a : G.R} (h : W1.Grow p.val (a ^ 2).val 1) :
    W1.Grow p.val (a.val ^ 2) 1 := by
  have heq : a ^ 2 = res G (a.val ^ 2) := by
    rw [sq, sq, res_mul_val_eq]
  rw [heq] at h
  have ht := res_approx (mod_mul (mod_mem a.property) (mod_mem a.property))
  rw [← sq] at ht
  have hm := much_of_tiny_mod (mod_mem p.property) ht
  have hgr_diff : W1.Grow p.val (a.val ^ 2 - (res G (a.val ^ 2)).val) 1 := by
    have hlt : |a.val ^ 2 - (res G (a.val ^ 2)).val| ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact hm ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hgt.le⟩
    exact grow_of_abs_le (grow_one _) (by rwa [abs_one])
  have hadd := grow_add hgr_diff h
  rwa [sub_add_cancel] at hadd

private theorem much_res_mul_grow {G : Scale} {p a b : G.R}
    (ha : W1.Much p.val a.val 1) (hb : W1.Grow p.val b.val 1) :
    W1.Much p.val (a * b).val 1 := by
  rw [res_mul_val_eq]
  have hm := much_mul_grow ha hb
  have ht : G.Tiny ((res G (a.val * b.val)).val - a.val * b.val) := by
    have := tiny_neg (res_approx (mod_mul (mod_mem a.property) (mod_mem b.property)))
    rwa [neg_sub] at this
  have h3 := much_add (much_of_tiny_mod (mod_mem p.property) ht) hm
  rwa [sub_add_cancel] at h3

private theorem much_res_sub_zero {G : Scale} {p a b : G.R}
    (h : W1.Much p.val (a.val - b.val) 1) :
    W1.Much p.val ((a - b).val - (0 : G.R).val) 1 := by
  rw [res_sub_val_eq, ← res_zero G]
  have ht : G.Tiny ((res G (a.val - b.val)).val - (a.val - b.val)) := by
    have := tiny_neg (res_approx (mod_sub (mod_mem a.property) (mod_mem b.property)))
    rwa [neg_sub] at this
  have h0 : G.Tiny (res G 0).val := by
    have := tiny_neg (res_approx (mod_zero G))
    rwa [zero_sub, neg_neg] at this
  have h1 := much_add (much_of_tiny_mod (mod_mem p.property) ht) h
  rw [sub_add_cancel] at h1
  have h2 := much_add h1 (much_of_tiny_mod (mod_mem p.property) (tiny_neg h0))
  have heq : (res G (a.val - b.val)).val + -(res G 0).val = (res G (a.val - b.val)).val - (res G 0).val :=
    (sub_eq_add_neg _ _).symm
  rwa [heq] at h2

theorem singleton_avg {f g : Bank → G.R}
    (hf : ∃ u, Approx (I := Bank) f u) (hg : ∃ v, Approx (I := Bank) g v)
    (i : Bank)
    (m : W1.Grow (jGoal G).val (f i).val 1) (n : W1.Grow (jGoal G).val (g i).val 1)
    (h : ∀ j : Bank, j ≠ i → W1.AlmostEq (jGoal G).val (f j).val (g j).val) :
    let _ : HFinite Bank := finite_fin bankSize
    W1.AlmostEq (jGoal G).val (ErXtrClean.ravg f).val (ErXtrClean.ravg g).val := by
  dsimp only
  have : HFinite Bank := finite_fin bankSize
  have : Nonempty Bank := nonempty_bank
  have hdiff : ErXtrClean.ravg f - ErXtrClean.ravg g = ErXtrClean.ravg (fun j => f j - g j) :=
    (ravg_sub hf hg).symm
  let sp (j : Bank) : G.R := if j = i then f i - g i else 0
  have hsp_app : ∃ u, Approx (I := Bank) sp u := by
    have hpred := internal_pred_eq (internalId Bank) (internalConst Bank i)
    obtain ⟨u, hu⟩ := internal_ite_real_pred hpred (internalConst Bank (B := fixed ℝ) (f i - g i).val)
      (internalConst Bank (B := fixed ℝ) 0)
    refine ⟨u, fun j => ?_⟩
    rw [← congrFun hu j]; unfold sp; by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji]; exact eqMod_refl _
    · rw [ite_eq_right hji, ite_eq_right hji]; exact eqMod_refl _
  have hsp_eq : ErXtrClean.ravg sp = pool.cash G * (f i - g i) := by
    rw [Deck.bank_avg sp hsp_app]
    congr 1
    exact hsum_ite_eq (small_bank G) i (f i - g i)
  have hclose : W1.AlmostEq (jGoal G).val (ErXtrClean.ravg (fun j => f j - g j)).val (ErXtrClean.ravg sp).val := by
    refine almostEq_ravg (approx_sub hf hg) hsp_app fun j => ?_
    unfold sp; by_cases hji : j = i
    · subst hji; rw [ite_eq_left rfl]
      change W1.Much (jGoal G).val ((f j - g j).val - (f j - g j).val) 1
      rw [sub_self]; exact much_zero _
    · rw [ite_eq_right hji]
      exact much_res_sub_zero (h j hji)
  have hpool_tiny : W1.Much (jGoal G).val (pool.cash G).val 1 := by
    have h1 : W1.Much (Q 505000000) (Q 506000000)⁻¹ 1 := q_inv_much_of_lt (by omega)
    have hgj : W1.Grow (Q 505000000) (jGoal G).val 1 :=
      grow_to_res_PB (q_mod_deep (G := G) (i := 505000000) (by omega))
    have h2 : W1.Much (jGoal G).val pool.val 1 := by rw [pool_val]; exact much_change hgj h1
    have ht : G.Tiny ((pool.cash G).val - pool.val) := by
      have := tiny_neg (res_approx (pool.mod G)); rwa [neg_sub] at this
    have h3 := much_add (much_of_tiny_mod (mod_mem (jGoal G).property) ht) h2
    rwa [sub_add_cancel] at h3
  have hfg_gr : W1.Grow (jGoal G).val (f i - g i).val 1 := grow_res_sub m n
  have hsp_tiny : W1.Much (jGoal G).val (ErXtrClean.ravg sp).val 1 := by
    rw [hsp_eq]
    exact much_res_mul_grow hpool_tiny hfg_gr
  have hsub_m : W1.Much (jGoal G).val (ErXtrClean.ravg f - ErXtrClean.ravg g).val 1 := by
    rw [hdiff]
    have hs := much_add hclose hsp_tiny
    rwa [sub_add_cancel] at hs
  have ht_diff : G.Tiny ((ErXtrClean.ravg f).val - (ErXtrClean.ravg g).val - (ErXtrClean.ravg f - ErXtrClean.ravg g).val) := by
    rw [res_sub_val_eq]
    exact res_approx (mod_sub (mod_mem (ErXtrClean.ravg f).property) (mod_mem (ErXtrClean.ravg g).property))
  have hfinal := much_add (much_of_tiny_mod (mod_mem (jGoal G).property) ht_diff) hsub_m
  rwa [sub_add_cancel] at hfinal

/-- Transposition permutation swapping `u` and `v` in `I` (`Play/Watch`). -/
def switch {I : Obj.{0}} (u v : I) : HPerm I := by
  let st := obj_single_tok I
  let j := st.choose
  let α := st.choose_spec.choose
  have hI : I.token = GermKit.g j α := st.choose_spec.choose_spec
  let tu := exists_pay ((tok_payload u).trans hI)
  let tv := exists_pay ((tok_payload v).trans (atStage hI tu.choose))
  let r := tu.choose.comp tv.choose
  have hG : (HPerm I).token = GermKit.g r.stage (fun k => Equiv (α (r k)) (α (r k))) := by
    change (obj₂ Equiv I I).token = _
    rw [obj₂, Obj.token_ofToken, atStage hI r]; rfl
  exact pack hG (fun k => Equiv.swap (tu.choose_spec.choose (tv.choose k)) (tv.choose_spec.choose k))

theorem switch_apply {I : Obj.{0}} (u v w : I) :
    hpermApply (switch u v) w = if w = u then v else if w = v then u else w := by
  unfold switch; dsimp only
  set st := obj_single_tok I
  set j := st.choose
  set α := st.choose_spec.choose
  have hI : I.token = GermKit.g j α := st.choose_spec.choose_spec
  set tu := exists_pay ((tok_payload u).trans hI)
  set tv := exists_pay ((tok_payload v).trans (atStage hI tu.choose))
  let r := tu.choose.comp tv.choose
  have hG : (HPerm I).token = GermKit.g r.stage (fun k => Equiv (α (r k)) (α (r k))) := by
    change (obj₂ Equiv I I).token = _
    rw [obj₂, Obj.token_ofToken, atStage hI r]; rfl
  have hsw_pay : payload (pack hG (fun k => Equiv.swap (tu.choose_spec.choose (tv.choose k)) (tv.choose_spec.choose k))) =
      pay r.stage (fun k => Equiv.swap (tu.choose_spec.choose (tv.choose k)) (tv.choose_spec.choose k)) := payPack _ _
  obtain ⟨q, ws, hws⟩ := exists_pay ((tok_payload w).trans (atStage hI r))
  have hpa := permPay (payAt hsw_pay q) hws.symm
  by_cases hwu : w = u
  · subst hwu; rw [ite_eq_left rfl]
    have hev : ∀ᶠ k in base q.stage, ws k = tu.choose_spec.choose (tv.choose (q k)) :=
      pay_eq.mp (hws.trans (payAt (payAt tu.choose_spec.choose_spec.symm tv.choose) q))
    apply payload_inj
    exact hpa.trans ((pay_eq.mpr (hev.mono fun k hk => by rw [hk, Equiv.swap_apply_left])).trans
      (payAt tv.choose_spec.choose_spec.symm q).symm)
  · rw [ite_eq_right hwu]
    by_cases hwv : w = v
    · subst hwv; rw [ite_eq_left rfl]
      have hev : ∀ᶠ k in base q.stage, ws k = tv.choose_spec.choose (q k) :=
        pay_eq.mp (hws.trans (payAt tv.choose_spec.choose_spec.symm q))
      apply payload_inj
      exact hpa.trans ((pay_eq.mpr (hev.mono fun k hk => by rw [hk, Equiv.swap_apply_right])).trans
        (payAt (payAt tu.choose_spec.choose_spec.symm tv.choose) q).symm)
    · rw [ite_eq_right hwv]
      have hne1 : ∀ᶠ k in base q.stage, ws k ≠ tu.choose_spec.choose (tv.choose (q k)) :=
        ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (ws k = tu.choose_spec.choose (tv.choose (q k))))).resolve_left
          (fun heq => hwu (payload_inj (hws.symm.trans ((pay_eq.mpr heq).trans
            (payAt (payAt tu.choose_spec.choose_spec.symm tv.choose) q).symm))))
      have hne2 : ∀ᶠ k in base q.stage, ws k ≠ tv.choose_spec.choose (q k) :=
        ((Ultrafilter.eventually_or (f := uf.map (trim q.stage))).mp
          (Eventually.of_forall fun k => Classical.em (ws k = tv.choose_spec.choose (q k)))).resolve_left
          (fun heq => hwv (payload_inj (hws.symm.trans ((pay_eq.mpr heq).trans
            (payAt tv.choose_spec.choose_spec.symm q).symm))))
      apply payload_inj
      exact hpa.trans ((pay_eq.mpr ((hne1.and hne2).mono fun k ⟨h1, h2⟩ => Equiv.swap_apply_of_ne_of_ne h1 h2)).trans hws)

@[simp] theorem switch_left {I : Obj.{0}} (u v : I) : hpermApply (switch u v) u = v := by
  rw [switch_apply, ite_eq_left rfl]

theorem switch_other {I : Obj.{0}} {w u v : I} (a : w ≠ u) (b : w ≠ v) :
    hpermApply (switch u v) w = w := by
  rw [switch_apply, ite_eq_right a, ite_eq_right b]

end PlayWatch
end PlayBand

namespace PlayDeck.Deck
open PlayBand

section WatchDeck
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {Ω : Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}
variable {d : Deck (room Ω pos)}

theorem Even.wind (e : d.Even) (u v w : Pairing) (s : Bit) (a : w ≠ u) (b : w ≠ v) :
    W1.AlmostEq (peak G).val ((d.Wind u s).pair (d.Wind w s)).val ((d.Wind v s).pair (d.Wind w s)).val := by
  obtain ⟨g, move⟩ := e (switch v u)
  have mu := (move v).Wind s
  rw [switch_left] at mu
  have mw := (move w).Wind s
  rw [switch_other b a] at mw
  rw [← Ray.pull_pair (d.Wind u s) (d.Wind w s) g]
  exact mu.pair mw (pull_mild (d.Wind_beam u s).fst.mild g) (pull_mild (d.Wind_beam w s).fst.mild g)

theorem First.wind_pair (h : d.First) (u v : Pairing) (s : Bit) :
    W1.Grow (jGoal G).val ((d.Wind u s).pair (d.Wind v s)).val 1 := by
  have hmild (z : Pairing) : (d.Wind z s).Mild (jGoal G) := by
    have hwe := d.wind_energy z s
    have hmj : (d.X z s).Mild (jGoal G) := by
      have hmod_pr : G.Mod locPrice.v :=
        mod_of_scale_le Deep.high (mod_of_scale_le
          (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 510000000) (hi := by omega) (hj := by omega) (by omega))
          (ErXtrClean.XTR.Lab.scale_moderate locPrice))
      have h1 : W1.Grow (Q 505000000) locPrice.v 1 :=
        (scaleOf_mod (W3.XTR.qBelow 505000000 (by omega))).mp
          (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 100) (j := 505000000) (hi := by omega) (hj := by omega) (by omega))
            (ErXtrClean.XTR.Lab.scale_moderate locPrice))
      have h2 : W1.Grow (jGoal G).val (price G).val 1 :=
        grow_of_mod_grow hmod_pr
          (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by omega))) h1)
      exact grow_changeBase h2 (h.mild z s)
    have hc4 : W1.Grow (jGoal G).val (res G (2 * clip ^ 4)).val 1 := by
      have h1 : W1.Grow (Q 505000000) (2 * clip ^ 4) 1 := by
        have hc : W1.Grow (Q 505000000) clip 1 :=
          q_grow_of_le_PB (i := 504000000) (j := 505000000) (by omega)
        have hc2 : W1.Grow (Q 505000000) (clip ^ 2) 1 := by rw [sq]; simpa only [mul_one] using grow_mul hc hc
        have hc4' : W1.Grow (Q 505000000) (clip ^ 4) 1 := by
          rw [show clip ^ 4 = clip ^ 2 * clip ^ 2 by ring]; simpa only [mul_one] using grow_mul hc2 hc2
        simpa only [mul_one] using grow_mul (by simpa using grow_nat (Q 505000000) 2) hc4'
      have mclip := q_mod_deep (G := G) (i := 504000000) (by omega)
      exact grow_of_mod_grow (mod_mul (mod_two G) (by rw [show clip ^ 4 = (clip ^ 2) ^ 2 by ring]; exact mod_pow2 (mod_pow2 mclip)))
        (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by omega))) h1)
    have hp2 : W1.Grow (jGoal G).val (2 * punch G ^ 2).val 1 := by
      have h1 : W1.Grow (Q 505000000) (2 * (2 * clip) ^ 2) 1 := by
        have hc : W1.Grow (Q 505000000) clip 1 :=
          q_grow_of_le_PB (i := 504000000) (j := 505000000) (by omega)
        have h2c : W1.Grow (Q 505000000) (2 * clip) 1 := by simpa only [mul_one] using grow_mul (by simpa using grow_nat (Q 505000000) 2) hc
        have h2c2 : W1.Grow (Q 505000000) ((2 * clip) ^ 2) 1 := by rw [sq]; simpa only [mul_one] using grow_mul h2c h2c
        simpa only [mul_one] using grow_mul (by simpa using grow_nat (Q 505000000) 2) h2c2
      have m2c := mod_mul (mod_two G) (q_mod_deep (G := G) (i := 504000000) (by omega))
      have heq : (2 * punch G ^ 2 : G.R) = res G (2 * (2 * clip) ^ 2) := by
        unfold punch; rw [res_mul_of_mod (mod_two G) (mod_pow2 m2c), res_two G, res_pow2_of_mod m2c]
      rw [heq]
      exact grow_of_mod_grow (mod_mul (mod_two G) (mod_pow2 m2c))
        (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 505000000) (by omega))) h1)
    have hmul : W1.Grow (jGoal G).val (2 * punch G ^ 2 * (d.X z s).energy).val 1 :=
      grow_res_mul hp2 hmj
    have hsum : W1.Grow (jGoal G).val (res G (2 * clip ^ 4) + 2 * punch G ^ 2 * (d.X z s).energy).val 1 :=
      grow_res_add hc4 hmul
    exact grow_of_le (Ray.energy_nonneg _) hwe hsum
  have hcs := (d.Wind u s).cs (d.Wind v s)
  have hprod : W1.Grow (jGoal G).val ((d.Wind u s).energy * (d.Wind v s).energy).val 1 :=
    grow_res_mul (hmild u) (hmild v)
  have hsq_r : W1.Grow (jGoal G).val (((d.Wind u s).pair (d.Wind v s)) ^ 2).val 1 :=
    grow_of_le (sq_nonneg _) hcs hprod
  have hsq : W1.Grow (jGoal G).val (((d.Wind u s).pair (d.Wind v s)).val ^ 2) 1 :=
    grow_of_res_sq hsq_r
  have hle : |((d.Wind u s).pair (d.Wind v s)).val| ≤ max 1 (((d.Wind u s).pair (d.Wind v s)).val ^ 2) := by
    rcases le_total |((d.Wind u s).pair (d.Wind v s)).val| 1 with h1 | h1
    · exact h1.trans (le_max_left _ _)
    · rw [← sq_abs ((d.Wind u s).pair (d.Wind v s)).val]
      exact (by nlinarith only [h1] : |((d.Wind u s).pair (d.Wind v s)).val| ≤ |((d.Wind u s).pair (d.Wind v s)).val| ^ 2).trans (le_max_right _ _)
  exact grow_of_abs_le (grow_max (grow_one (jGoal G).val) hsq) (hle.trans (le_abs_self _))
where
  grow_max {p a b : Hy ℝ} (ha : W1.Grow p a 1) (hb : W1.Grow p b 1) : W1.Grow p (max a b) 1 := by
    rcases le_total a b with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]

theorem First.vane (h : d.First) (p : d.Plays) (e : d.Even) (b c s : Bit) :
    Ray.Near (jGoal G) (d.Vane b s) (d.Vane c s) := by
  have : HFinite Bank := finite_fin bankSize
  have : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  have hgj : W1.Grow (peak G).val (jGoal G).val 1 :=
    grow_of_mod_grow (q_mod_deep (G := G) (i := 505000000) (by omega)) (q_grow_peak (G := G) (i := 505000000) (by omega))
  have test (w : Pairing) :
      W1.AlmostEq (jGoal G).val ((d.Vane b s).pair (d.Wind w s)).val ((d.Vane c s).pair (d.Wind w s)).val := by
    have z := (d.Wind_beam w s).fst
    have hWb : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair b i) s).pair (d.Wind w s)) u := by
      have heq : (fun i : Bank => (d.Wind (ipair b i) s).pair (d.Wind w s)) =
          fun i => (dry.on (d.atom b spread s i)).pair (d.Wind w s) :=
        funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
      rw [heq]; exact (dry.legal_on (d.legal_atom_bank b spread s)).pair_approx (d.Wind w s)
    have hWc : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair c i) s).pair (d.Wind w s)) u := by
      have heq : (fun i : Bank => (d.Wind (ipair c i) s).pair (d.Wind w s)) =
          fun i => (dry.on (d.atom c spread s i)).pair (d.Wind w s) :=
        funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
      rw [heq]; exact (dry.legal_on (d.legal_atom_bank c spread s)).pair_approx (d.Wind w s)
    have havg : W1.AlmostEq (jGoal G).val
        (ErXtrClean.ravg (fun i : Bank => (d.Wind (ipair b i) s).pair (d.Wind w s))).val
        (ErXtrClean.ravg (fun i : Bank => (d.Wind (ipair c i) s).pair (d.Wind w s))).val := by
      refine singleton_avg hWb hWc (isnd w) (h.wind_pair _ _ s) (h.wind_pair _ _ s) fun i hne => ?_
      have hx (u : Bit) : w ≠ ipair u i := fun heq => hne (by rw [heq, isnd_ipair])
      exact much_change hgj (e.wind (ipair b i) (ipair c i) w s (hx b) (hx c))
    have hbV := much_change hgj (p.V_pair b s z)
    have hcV := much_change hgj (p.V_pair c s z)
    have hcV' : W1.Much (jGoal G).val ((ErXtrClean.ravg fun i => (d.Wind (ipair c i) s).pair (d.Wind w s)).val - ((d.Vane c s).pair (d.Wind w s)).val) 1 := by
      have hneg := much_neg hcV; rwa [neg_sub] at hneg
    change W1.Much (jGoal G).val (((d.Vane b s).pair (d.Wind w s)).val - ((d.Vane c s).pair (d.Wind w s)).val) 1
    have hs := much_add (much_add hbV havg) hcV'
    simpa only [sub_add_sub_cancel] using hs
  have dual (a : Bit) :
      W1.AlmostEq (jGoal G).val ((d.Vane a s).pair (d.Vane b s)).val ((d.Vane a s).pair (d.Vane c s)).val := by
    have hAb : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair a i) s).pair (d.Vane b s)) u := by
      have heq : (fun i : Bank => (d.Wind (ipair a i) s).pair (d.Vane b s)) =
          fun i => (dry.on (d.atom a spread s i)).pair (d.Vane b s) :=
        funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
      rw [heq]; exact (dry.legal_on (d.legal_atom_bank a spread s)).pair_approx (d.Vane b s)
    have hAc : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair a i) s).pair (d.Vane c s)) u := by
      have heq : (fun i : Bank => (d.Wind (ipair a i) s).pair (d.Vane c s)) =
          fun i => (dry.on (d.atom a spread s i)).pair (d.Vane c s) :=
        funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
      rw [heq]; exact (dry.legal_on (d.legal_atom_bank a spread s)).pair_approx (d.Vane c s)
    have havg : W1.AlmostEq (jGoal G).val
        (ErXtrClean.ravg (fun i : Bank => (d.Wind (ipair a i) s).pair (d.Vane b s))).val
        (ErXtrClean.ravg (fun i : Bank => (d.Wind (ipair a i) s).pair (d.Vane c s))).val := by
      refine almostEq_ravg hAb hAc fun i => ?_
      rw [Ray.pair_comm (d.Wind (ipair a i) s) (d.Vane b s), Ray.pair_comm (d.Wind (ipair a i) s) (d.Vane c s)]
      exact test (ipair a i)
    have hab := much_change hgj (p.V_pair a s (d.Vane_beam b s).fst)
    have hac := much_change hgj (p.V_pair a s (d.Vane_beam c s).fst)
    have hac' : W1.Much (jGoal G).val ((ErXtrClean.ravg fun i => (d.Wind (ipair a i) s).pair (d.Vane c s)).val - ((d.Vane a s).pair (d.Vane c s)).val) 1 := by
      have hneg := much_neg hac; rwa [neg_sub] at hneg
    change W1.Much (jGoal G).val (((d.Vane a s).pair (d.Vane b s)).val - ((d.Vane a s).pair (d.Vane c s)).val) 1
    have hs := much_add (much_add hab havg) hac'
    simpa only [sub_add_sub_cancel] using hs
  unfold Ray.Near; rw [Ray.d2_formula]; unfold Ray.energy
  have h1 : W1.Much (jGoal G).val (((d.Vane b s).pair (d.Vane b s)).val - ((d.Vane b s).pair (d.Vane c s)).val) 1 := dual b
  have h2 : W1.Much (jGoal G).val (((d.Vane c s).pair (d.Vane c s)).val - ((d.Vane b s).pair (d.Vane c s)).val) 1 := by
    have hneg := much_neg (dual c)
    rw [Ray.pair_comm (d.Vane c s) (d.Vane b s), neg_sub] at hneg
    exact hneg
  have heq : (d.Vane b s).pair (d.Vane b s) + (d.Vane c s).pair (d.Vane c s) - 2 * (d.Vane b s).pair (d.Vane c s) =
      ((d.Vane b s).pair (d.Vane b s) - (d.Vane b s).pair (d.Vane c s)) +
      ((d.Vane c s).pair (d.Vane c s) - (d.Vane b s).pair (d.Vane c s)) := by ring
  rw [heq]
  exact much_add h1 h2

end WatchDeck
end PlayDeck.Deck

/-! ## 6. `Play/Find` & `Play/Band`: Variance Proxy Inspection and Band Selection -/

namespace PlayBand
section PlayFindAndBand
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

abbrev divisor : Gain := pool * dry

/-- Positive normalized variance proxy (`Play/Band`). -/
structure Fuel where
  val : Hy ℝ
  pos : 0 < val
  high : accuracy.Mod val
  low : ¬ accuracy.Tiny val

def Fuel.constant (f : Fuel) (E : Lab C) : E.Ray :=
  Ray.const E f.val (mod_of_scale_le Deep.high (mod_of_scale_le
    (ErXtrClean.XTR.Lab.qscale_order (i := 503000000) (j := 510000000) (hi := by omega) (hj := by omega) (by omega)) f.high))

theorem res_q_inv_mod {G : Scale} [PlayerDials.Deep G] (i : ℕ) : G.Mod (Q i)⁻¹ := by
  have h2 := q_ge_two i
  have hpos : (0 : Hy ℝ) < Q i := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) h2
  exact mod_of_abs_le (mod_one G) (by
    rw [abs_of_pos (inv_pos.mpr hpos), abs_one]
    exact inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) h2))

theorem much_lt_q_inv {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hi : i < 510000000) (hij : i < j)
    {c : Hy ℝ} (hmod : (W3.XTR.qScale i hi.le).Mod c) :
    W1.Much (res G (W3.XTR.qScale i hi.le).v).val (res G (c * (Q j)⁻¹)).val 1 := by
  have hqinv : W1.Much (Q i) (Q j)⁻¹ 1 := q_inv_much_of_lt hij
  have hgrc : W1.Grow (Q i) c 1 := (scaleOf_mod (W3.XTR.qBelow i hi.le)).mp hmod
  have hprod : W1.Much (Q i) (c * (Q j)⁻¹) 1 := by rw [mul_comm]; exact much_mul_grow hqinv hgrc
  have hord : W3.XTR.qScale i hi.le ≤ W3.XTR.ledgerD :=
    ErXtrClean.XTR.Lab.qscale_order (i := i) (j := 510000000) (hi := hi.le) (hj := by omega) hi
  have hmod_qi : G.Mod (W3.XTR.qScale i hi.le).v :=
    mod_of_scale_le Deep.high (mod_of_scale_le hord (ErXtrClean.XTR.Lab.scale_moderate (W3.XTR.qScale i hi.le)))
  have hprod_s : W1.Much (W3.XTR.qScale i hi.le).v (c * (Q j)⁻¹) 1 :=
    much_change ((scaleOf_mod (W3.XTR.qBelow i hi.le)).mp (ErXtrClean.XTR.Lab.scale_moderate (W3.XTR.qScale i hi.le))) hprod
  have hres_gr : W1.Grow (W3.XTR.qScale i hi.le).v (res G (W3.XTR.qScale i hi.le).v).val 1 :=
    grow_to_res_PB hmod_qi
  have h2 := much_change hres_gr hprod_s
  have hmc : G.Mod c := mod_of_scale_le Deep.high (mod_of_scale_le hord hmod)
  have ht : G.Tiny ((res G (c * (Q j)⁻¹)).val - c * (Q j)⁻¹) := by
    have := tiny_neg (res_approx (mod_mul hmc (res_q_inv_mod j))); rwa [neg_sub] at this
  have h3 := much_add (much_of_tiny_mod (mod_mem (res G (W3.XTR.qScale i hi.le).v).property) ht) h2
  rwa [sub_add_cancel] at h3

theorem le_of_much_q {G : Scale} [PlayerDials.Deep G] {i j : ℕ} (hi : i ≤ 510000000) (hij : j < i)
    {x : G.R} (hx : W1.Much (res G (Q i)).val x.val 1) {c : Hy ℝ} (hc : 0 < c)
    (hmc : G.Mod c) (hcinv : W1.Grow (Q i) c⁻¹ 1) :
    x ≤ res G (c * (Q j)⁻¹) := by
  by_contra hlt; push Not at hlt
  have hneg : (res G (c * (Q j)⁻¹)).val < x.val := hlt
  have hgr_c : W1.Grow (res G (Q i)).val (c⁻¹ * Q j) 1 := by
    have hqj : W1.Grow (Q i) (Q j) 1 := q_grow_of_le_PB hij.le
    have hprod : W1.Grow (Q i) (c⁻¹ * Q j) 1 := by simpa only [mul_one] using grow_mul hcinv hqj
    exact grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := i) hi)) hprod
  have hm_prod : W1.Much (res G (Q i)).val (x.val * (c⁻¹ * Q j)) 1 := much_mul_grow hx hgr_c
  have hm2 : W1.Much (res G (Q i)).val (2 * (x.val * (c⁻¹ * Q j))) 1 := by
    rw [mul_comm]; exact much_mul_grow hm_prod (by simpa using grow_nat _ 2)
  have hlt1 : |2 * (x.val * (c⁻¹ * Q j))| < 1 := by
    by_contra hge; push Not at hge
    exact hm2 ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hge⟩
  have hqpos : (0 : Hy ℝ) < Q j := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two j)
  have hx_lt : x.val < (c / 2) * (Q j)⁻¹ := by
    have h1 : 2 * (x.val * (c⁻¹ * Q j)) < 1 := (le_abs_self _).trans_lt hlt1
    have hpos_f : 0 < c * (Q j)⁻¹ := mul_pos hc (inv_pos.mpr hqpos)
    have h2 : x.val * (c⁻¹ * Q j) < 1 / 2 := by linarith only [h1]
    have h3 := mul_lt_mul_of_pos_right h2 hpos_f
    have hcancel : x.val * (c⁻¹ * Q j) * (c * (Q j)⁻¹) = x.val := by field_simp [hc.ne', hqpos.ne']
    rw [hcancel] at h3; linarith only [h3]
  have t1 := res_approx (mod_mul hmc (res_q_inv_mod (G := G) j))
  have hm_tot : W1.Much (res G (Q i)).val (2 * ((c * (Q j)⁻¹ - (res G (c * (Q j)⁻¹)).val) * (c⁻¹ * Q j))) 1 := by
    have m1 := much_of_tiny_mod (mod_mem (res G (Q i)).property) t1
    have m2 := much_mul_grow m1 hgr_c
    rw [mul_comm]; exact much_mul_grow m2 (by simpa using grow_nat _ 2)
  have hlt_tot : |2 * ((c * (Q j)⁻¹ - (res G (c * (Q j)⁻¹)).val) * (c⁻¹ * Q j))| < 1 := by
    by_contra hge; push Not at hge
    exact hm_tot ⟨0, by rw [pow_zero, abs_one, one_mul]; exact hge⟩
  have hdiff_lt : c * (Q j)⁻¹ - (res G (c * (Q j)⁻¹)).val < (c / 2) * (Q j)⁻¹ := by
    have h1 := (le_abs_self _).trans_lt hlt_tot
    have h2 : (c * (Q j)⁻¹ - (res G (c * (Q j)⁻¹)).val) * (c⁻¹ * Q j) < 1 / 2 := by linarith only [h1]
    have h3 := mul_lt_mul_of_pos_right h2 (mul_pos hc (inv_pos.mpr hqpos))
    have hcancel : (c * (Q j)⁻¹ - (res G (c * (Q j)⁻¹)).val) * (c⁻¹ * Q j) * (c * (Q j)⁻¹) =
        c * (Q j)⁻¹ - (res G (c * (Q j)⁻¹)).val := by field_simp [hc.ne', hqpos.ne']
    rw [hcancel] at h3; linarith only [h3]
  linarith only [hneg, hx_lt, hdiff_lt]

end PlayFindAndBand
end PlayBand

namespace PlayDeck.Deck
open PlayBand

section FindAndBandDeck
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

def raw (d : Deck E) (s : Bit := plus) : E.Ray := d.path spare spread s N

def probe (G : Scale) (t : Hy ℝ) : Curve G where
  run x := if t ≤ x then 1 else 0
  mono x y h := by
    dsimp only
    by_cases hx : t ≤ x
    · rw [ite_eq_left hx, ite_eq_left (hx.trans h)]
    · rw [ite_eq_right hx]; split_ifs
      · exact zero_le_one
      · exact le_rfl
  mod x _ := by split_ifs; exact mod_one G; exact mod_zero G
  internal P _ hu :=
    internal_ite_real_pred (internal_real_le (internalConst P.obj (B := fixed ℝ) t) hu)
      (internalConst P.obj (B := fixed ℝ) 1) (internalConst P.obj (B := fixed ℝ) 0)

variable {d : Deck E}

theorem First.trace (h : d.First) (p : d.Plays) :
    res G (Q 1000)⁻¹ ≤ (d.Vane spare plus).tr := by
  have : HFinite Bank := finite_fin bankSize
  have : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  let Z := Ray.const E 1 (mod_one G)
  have z : Pale Z := fun w => flagConst_within (V := E.V w) (a := 1) (mod_one G) zero_le_one le_rfl
  have x := p.tap_avg spare (h.mean p spare plus) d.cal_one z
  have eq : (d.Vane spare plus).tr = (d.Vane spare plus).pair Z := by
    unfold Ray.tr Ray.pair Z; congr 1; funext w
    obtain ⟨F, v, _, _⟩ := flagFrame (d.Vane spare plus w) (d.Vane spare plus w)
    unfold flagTr
    change R12EngineLift.Flag.liftCuts ((d.Vane spare plus).val w).cut (fun U => U.dim) =
      R12EngineLift.Flag.pairCuts ((d.Vane spare plus).val w).cut (flagConst (E.V w) 1 (mod_one G)).cut
    rw [v.tr, v.pair (Frame.Code.const F 1 (mod_one G))]
    congr 1; funext i; change v.res i * F.mass i = v.res i * res G 1 * F.mass i
    rw [res_one G, mul_one]
  have hlow (i : Bank) : 2 * res G (Q 1000)⁻¹ ≤ d.tap (ipair spare i) plus Z := by
    have h1 := d.tap_one (ipair spare i)
    have hlow_i := h.low (ipair spare i)
    have htail_i := h.tail (ipair spare i)
    have h3 : (3 : G.R) * res G (Q 1000)⁻¹ ≤ (d.X (ipair spare i) plus).energy := by
      by_contra hlt; push Not at hlt
      have hm3 : W1.Much (price G).val (3 * res G (Q 1000)⁻¹).val 1 := by
        have h3eq : (3 : G.R) * res G (Q 1000)⁻¹ = res G (3 * (Q 1000)⁻¹) := by
          have m3 : G.Mod (3 : Hy ℝ) := by rw [show (3 : Hy ℝ) = 2 + 1 by norm_num]; exact mod_add (mod_two G) (mod_one G)
          rw [res_mul_of_mod m3 (res_q_inv_mod 1000),
            show res G (3 : Hy ℝ) = 3 from by rw [show (3 : Hy ℝ) = 2 + 1 by norm_num, res_add_of_mod (mod_two G) (mod_one G), res_two G, res_one G]; norm_num]
        rw [h3eq]
        have m3_100 : (W3.XTR.qScale 100 (by omega)).Mod (3 : Hy ℝ) := by
          rw [show (3 : Hy ℝ) = 2 + 1 by norm_num]
          exact mod_add (mod_two _) (mod_one _)
        exact much_lt_q_inv (i := 100) (j := 1000) (by omega) (by omega) m3_100
      have hnn : (0 : Hy ℝ) ≤ (d.X (ipair spare i) plus).energy.val := Ray.energy_nonneg _
      have hlt' : (d.X (ipair spare i) plus).energy.val ≤ (3 * res G (Q 1000)⁻¹).val := hlt.le
      exact hlow_i (much_of_abs_le hm3 (by rw [abs_of_nonneg hnn]; exact hlt'.trans (le_abs_self _)))
    have hBurn : 4 * burn (d.X (ipair spare i) plus) clip ≤ res G (Q 1000)⁻¹ := by
      have hb4 : W1.Much (dGoal G).val (4 * burn (d.X (ipair spare i) plus) clip).val 1 := by
        change W1.Much (dGoal G).val (4 * (burn (d.X (ipair spare i) plus) clip).val) 1
        rw [mul_comm]; exact much_mul_grow htail_i (by simpa using grow_nat _ 4)
      have hle := le_of_much_q (i := 503500000) (j := 1000) (by omega) (by omega) hb4 zero_lt_one (mod_one G) (by rw [inv_one]; exact grow_one _)
      rwa [one_mul] at hle
    linarith only [h1, h3, hBurn]
  have havg_app : ∃ u, Approx (I := Bank) (fun i => d.tap (ipair spare i) plus Z) u := by
    have hW_app : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair spare i) plus).pair Z) u := by
      have heq : (fun i : Bank => (d.Wind (ipair spare i) plus).pair Z) =
          fun i => (dry.on (d.atom spare spread plus i)).pair Z :=
        funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
      rw [heq]; exact (dry.legal_on (d.legal_atom_bank spare spread plus)).pair_approx Z
    exact approx_sub hW_app
      (approx_mul (punch G) ((cool.legal_on ((d.legal_x_s plus).comp
        (StackOps.internal_ipair (internalConst Bank spare) (internalId Bank)))).pair_approx Z))
  have hk : 2 * res G (Q 1000)⁻¹ ≤ ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z) := by
    rw [← PlayBand.ravg_const (I := Bank) (2 * res G (Q 1000)⁻¹)]
    exact ravg_mono (approx_const_PB Bank _) havg_app hlow
  have hdiff : ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z) - (d.Vane spare plus).pair Z ≤ res G (Q 1000)⁻¹ := by
    have hx' : W1.Much (res G (Q 505000000)).val
        (ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z) - (d.Vane spare plus).pair Z).val 1 := x
    have hle := le_of_much_q (i := 505000000) (j := 1000) (by omega) (by omega)
      (x := ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z) - (d.Vane spare plus).pair Z)
      hx' zero_lt_one (mod_one G) (by rw [inv_one]; exact grow_one _)
    rwa [one_mul] at hle
  rw [eq]; linarith only [hk, hdiff]

theorem First.upper (h : d.First) (p : d.Plays)
    {Z : E.Ray} (cal : d.bay.Cal Z) (z : Pale Z) :
    W1.AlmostLE (wGoal G).val ((d.Vane spare plus).pair Z).val (res G (warm ^ 2) * Z.tr).val := by
  have : HFinite Bank := finite_fin bankSize
  have : Testable Bank := small_testable (small_bank G)
  have : Nonempty Bank := nonempty_bank
  have htap_app : ∃ u, Approx (I := Bank) (fun i => d.tap (ipair spare i) plus Z) u := by
    have hW_app : ∃ u, Approx (I := Bank) (fun i => (d.Wind (ipair spare i) plus).pair Z) u := by
      have heq : (fun i : Bank => (d.Wind (ipair spare i) plus).pair Z) =
          fun i => (dry.on (d.atom spare spread plus i)).pair Z :=
        funext fun i => by unfold Deck.Wind Deck.atom; rw [spread_apply]
      rw [heq]; exact (dry.legal_on (d.legal_atom_bank spare spread plus)).pair_approx Z
    exact approx_sub hW_app
      (approx_mul (punch G) ((cool.legal_on ((d.legal_x_s plus).comp
        (StackOps.internal_ipair (internalConst Bank spare) (internalId Bank)))).pair_approx Z))
  have hburn_app : ∃ u, Approx (I := Bank) (fun i => burn (d.X (ipair spare i) plus) warm) u := by
    have hleg2 : LegalRayFam (I := Bank) (fun i => (d.X (ipair spare i) plus).bend (peeling G warm)) :=
      (cool.legal_on ((d.legal_x_s plus).comp
        (StackOps.internal_ipair (internalConst Bank spare) (internalId Bank)))).bend_param
        (fun _ => peeling G warm) (fun P _ t _ ht =>
          internal_real_add
            (internal_real_max (internalConst P (B := fixed ℝ) 0)
              (internal_real_sub ht (internalConst P (B := fixed ℝ) (|warm| / 2))))
            (internal_real_min (internalConst P (B := fixed ℝ) 0)
              (internal_real_add ht (internalConst P (B := fixed ℝ) (|warm| / 2)))))
    obtain ⟨u, hu⟩ := hleg2.d2_approx (LegalRayFam.const (0 : E.Ray))
    exact ⟨u, fun i => by dsimp only; unfold burn; rw [← Ray.d2_zero]; exact hu i⟩
  have hle_avg : ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z) ≤
      res G (warm ^ 2) * Z.tr + 4 * ErXtrClean.ravg (fun i : Bank => burn (d.X (ipair spare i) plus) warm) := by
    rw [← ravg_mul 4 hburn_app, ← PlayBand.ravg_const (I := Bank) (res G (warm ^ 2) * Z.tr),
      ← ravg_add (approx_const_PB Bank _) (approx_mul 4 hburn_app)]
    exact ravg_mono htap_app (approx_add (approx_const_PB Bank _) (approx_mul 4 hburn_app))
      (fun i => d.tap_le (ipair spare i) z)
  obtain ⟨i0, hi0⟩ := exists_max_approx hburn_app nonempty_bank
  have hburn_le : ErXtrClean.ravg (fun i : Bank => burn (d.X (ipair spare i) plus) warm) ≤
      burn (d.X (ipair spare i0) plus) warm := by
    rw [← PlayBand.ravg_const (I := Bank) (burn (d.X (ipair spare i0) plus) warm)]
    exact ravg_mono hburn_app (approx_const_PB Bank _) hi0
  have havg_tap := p.tap_avg spare (h.mean p spare plus) cal z
  have hgw : W1.Grow (jGoal G).val (wGoal G).val 1 :=
    q_grow_res_PB (G := G) (i := 500000000) (j := 505000000) (by omega) (by omega) (by omega)
  have htap_w := much_change hgw havg_tap
  have hm1 : W1.Much (wGoal G).val ((d.Vane spare plus).pair Z - ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z)).val 1 := by
    have hneg := much_neg htap_w; rwa [neg_sub] at hneg
  have hm2 : W1.Much (wGoal G).val (4 * burn (d.X (ipair spare i0) plus) warm).val 1 := by
    change W1.Much (wGoal G).val (4 * (burn (d.X (ipair spare i0) plus) warm).val) 1
    rw [mul_comm]; exact much_mul_grow (h.warm_tail (ipair spare i0)) (by simpa using grow_nat _ 4)
  have hm_err := much_add hm1 hm2
  have hle : ((d.Vane spare plus).pair Z).val - (res G (warm ^ 2) * Z.tr).val ≤
      ((d.Vane spare plus).pair Z - ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z)).val +
      (4 * burn (d.X (ipair spare i0) plus) warm).val := by
    have h1 : (ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z)).val ≤
        (res G (warm ^ 2) * Z.tr).val + 4 * (burn (d.X (ipair spare i0) plus) warm).val := by
      have h' : ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z) ≤
          res G (warm ^ 2) * Z.tr + 4 * burn (d.X (ipair spare i0) plus) warm := by linarith only [hle_avg, hburn_le]
      exact h'
    change ((d.Vane spare plus).pair Z).val - (res G (warm ^ 2) * Z.tr).val ≤
      (((d.Vane spare plus).pair Z).val - (ErXtrClean.ravg (fun i : Bank => d.tap (ipair spare i) plus Z)).val) +
      4 * (burn (d.X (ipair spare i0) plus) warm).val
    linarith only [h1]
  change W1.Much (wGoal G).val (max (((d.Vane spare plus).pair Z).val - (res G (warm ^ 2) * Z.tr).val) 0) 1
  rcases le_total 0 (((d.Vane spare plus).pair Z).val - (res G (warm ^ 2) * Z.tr).val) with h0 | h0
  · rw [max_eq_left h0]
    exact much_of_abs_le hm_err (by rw [abs_of_nonneg h0]; exact hle.trans (le_abs_self _))
  · rw [max_eq_right h0]; exact much_zero _

theorem First.inspect (h : d.First) (p : d.Plays)
    (t : Hy ℝ) (n : 0 ≤ divisor.val * t) (m : G.Mod (divisor.val * t)) :
    W1.AlmostLE (wGoal G).val (res G (Q 1000)⁻¹).val
      (res G (divisor.val * t) + res G (warm ^ 2) * ((d.raw plus).cut t).dim).val ∧
    W1.AlmostLE (wGoal G).val (res G (divisor.val * t) * ((d.raw plus).cut t).dim).val
      (res G (warm ^ 2) * ((d.raw plus).cut t).dim).val := by
  let X := d.raw plus
  let Z := X.bend (probe G t)
  have w := d.path_wave spare spread plus N
  have cal : d.bay.Cal Z := w.beam.fst.bendZ (fun _ _ => by
    change W1.Grow (peak G).val (if t ≤ _ then 1 else 0) 1
    split_ifs; exact grow_one _; exact grow_zero _) w.fst
  have z : Pale Z := fun a => by
    constructor
    · intro u hu
      change (flagRescore (X a) (probe G t).run (probe G t).mono (fun hm => (probe G t).mod hm) (probe G t).internal).cut u = ⊤
      apply top_unique
      obtain ⟨gr, hgr⟩ := (X a).support
      have htop : (X a).cut (grainLo gr) = ⊤ := hgr.full fun z' hz' => grainLo_le hz'
      rw [← htop]
      exact le_cut_flagRescore (X := X a) (f := (probe G t).run) (hf_mono := (probe G t).mono)
        (hf_mod := fun hm => (probe G t).mod hm) (hf_int := (probe G t).internal)
        (hu.trans (by change (0 : Hy ℝ) ≤ if t ≤ grainLo gr then 1 else 0; split_ifs; exact zero_le_one; exact le_rfl))
    · intro u hu
      change (flagRescore (X a) (probe G t).run (probe G t).mono (fun hm => (probe G t).mod hm) (probe G t).internal).cut u = ⊥
      apply bot_unique
      rw [cut_flagRescore_le (X := X a) (f := (probe G t).run) (hf_mono := (probe G t).mono)
        (hf_mod := fun hm => (probe G t).mod hm) (hf_int := (probe G t).internal)]
      intro x hx
      have hle1 : (probe G t).run x ≤ 1 := by
        change (if t ≤ x then (1 : Hy ℝ) else 0) ≤ 1; split_ifs; exact le_rfl; exact zero_le_one
      exact (not_lt_of_ge (hx.trans hle1) hu).elim
  have htrace : Z.tr = (X.cut t).dim := by
    unfold Ray.tr Cut.dim
    congr 1; funext a
    obtain ⟨F, x, _, _⟩ := flagFrame (X a) (X a)
    let zx : F.Code (Z a) := x.combine x (fun u _ => (probe G t).run u)
      ⟨fun hk _ => (probe G t).mono hk, fun hk _ => (probe G t).mod hk, fun P u _ hu _ => (probe G t).internal P u hu⟩
    unfold flagTr
    change R12EngineLift.Flag.liftCuts (Z a).cut (fun U => U.dim) = ((X a).cut t).dim
    rw [zx.tr, (x.marks t).dim]
    congr 1; funext i
    change res G (if t ≤ x.val i then 1 else 0) * F.mass i = (if t ≤ x.val i then F.mass i else 0)
    by_cases ht : t ≤ x.val i
    · rw [ite_eq_left ht, ite_eq_left ht, res_one G, one_mul]
    · rw [ite_eq_right ht, ite_eq_right ht, res_zero G, zero_mul]
  have hlo : (d.Vane spare plus).tr ≤ res G (divisor.val * t) + (d.Vane spare plus).pair Z := by
    change (divisor.on X).tr ≤ res G (divisor.val * t) + (divisor.on X).pair Z
    unfold Ray.tr Ray.pair
    rw [← E.mean_const_dim (res G (divisor.val * t)),
      ← E.mean_add (approx_mul _ E.dim_approx) (E.ray_pair_approx (divisor.on X) Z)]
    refine E.mean_mono (E.ray_tr_approx (divisor.on X))
      (approx_add (approx_mul _ E.dim_approx) (E.ray_pair_approx (divisor.on X) Z)) fun a => ?_
    obtain ⟨F, x, _, _⟩ := flagFrame (X a) (X a)
    let dx : F.Code ((divisor.on X) a) := x.combine x (fun u _ => divisor.val * u)
      ⟨fun hk _ => mul_le_mul_of_nonneg_left hk divisor.nn, fun hk _ => mod_mul (divisor.mod G) hk,
       fun P u _ hu _ => internal_real_mul (internalConst P.obj (B := fixed ℝ) divisor.val) hu⟩
    let zx : F.Code (Z a) := x.combine x (fun u _ => (probe G t).run u)
      ⟨fun hk _ => (probe G t).mono hk, fun hk _ => (probe G t).mod hk, fun P u _ hu _ => (probe G t).internal P u hu⟩
    unfold flagTr
    rw [dx.tr, dx.pair zx, ← F.sum_mass,
      ← hsum_mul_left F.small (res G (divisor.val * t)) (frame_mass_approx F),
      ← hsum_add F.small (approx_mul _ (frame_mass_approx F)) (frame_code_pair_approx dx zx)]
    refine hsum_le F.small (frame_code_tr_approx dx)
      (approx_add (approx_mul _ (frame_mass_approx F)) (frame_code_pair_approx dx zx)) fun i => ?_
    have hpt : divisor.val * x.val i ≤ divisor.val * t + divisor.val * x.val i * (if t ≤ x.val i then 1 else 0) := by
      by_cases ht : t ≤ x.val i
      · rw [ite_eq_left ht, mul_one]; linarith only [n]
      · push Not at ht; rw [ite_eq_right (not_le.mpr ht), mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_left ht.le divisor.nn
    have hm1 := mod_mul (divisor.mod G) (x.mod i)
    have hm2 := (probe G t).mod (x.mod i)
    have hres := res_mono hm1 (mod_add m (mod_mul hm1 hm2)) hpt
    rw [res_add_of_mod m (mod_mul hm1 hm2), res_mul_of_mod hm1 hm2] at hres
    have hm := mul_le_mul_of_nonneg_right hres (F.mass_nonneg i)
    change dx.res i * F.mass i ≤ res G (divisor.val * t) * F.mass i + dx.res i * zx.res i * F.mass i
    have hdx : dx.res i = res G (divisor.val * x.val i) := rfl
    have hzx : zx.res i = res G ((probe G t).run (x.val i)) := rfl
    rw [hdx, hzx]; linarith only [hm]
  have hhi : res G (divisor.val * t) * Z.tr ≤ (d.Vane spare plus).pair Z := by
    change res G (divisor.val * t) * Z.tr ≤ (divisor.on X).pair Z
    unfold Ray.tr Ray.pair
    rw [← E.mean_mul (res G (divisor.val * t)) (E.ray_tr_approx Z)]
    refine E.mean_mono (approx_mul _ (E.ray_tr_approx Z)) (E.ray_pair_approx (divisor.on X) Z) fun a => ?_
    obtain ⟨F, x, _, _⟩ := flagFrame (X a) (X a)
    let dx : F.Code ((divisor.on X) a) := x.combine x (fun u _ => divisor.val * u)
      ⟨fun hk _ => mul_le_mul_of_nonneg_left hk divisor.nn, fun hk _ => mod_mul (divisor.mod G) hk,
       fun P u _ hu _ => internal_real_mul (internalConst P.obj (B := fixed ℝ) divisor.val) hu⟩
    let zx : F.Code (Z a) := x.combine x (fun u _ => (probe G t).run u)
      ⟨fun hk _ => (probe G t).mono hk, fun hk _ => (probe G t).mod hk, fun P u _ hu _ => (probe G t).internal P u hu⟩
    unfold flagTr
    rw [zx.tr, dx.pair zx, ← hsum_mul_left F.small (res G (divisor.val * t)) (frame_code_tr_approx zx)]
    refine hsum_le F.small (approx_mul _ (frame_code_tr_approx zx)) (frame_code_pair_approx dx zx) fun i => ?_
    have hpt : (divisor.val * t) * (if t ≤ x.val i then 1 else 0) ≤
        (divisor.val * x.val i) * (if t ≤ x.val i then 1 else 0) := by
      by_cases ht : t ≤ x.val i
      · rw [ite_eq_left ht, mul_one, mul_one]; exact mul_le_mul_of_nonneg_left ht divisor.nn
      · rw [ite_eq_right ht, mul_zero, mul_zero]
    have hm1 := mod_mul (divisor.mod G) (x.mod i)
    have hm2 := (probe G t).mod (x.mod i)
    have hres := res_mono (mod_mul m hm2) (mod_mul hm1 hm2) hpt
    rw [res_mul_of_mod m hm2, res_mul_of_mod hm1 hm2] at hres
    have hm := mul_le_mul_of_nonneg_right hres (F.mass_nonneg i)
    change res G (divisor.val * t) * (zx.res i * F.mass i) ≤ dx.res i * zx.res i * F.mass i
    have hdx : dx.res i = res G (divisor.val * x.val i) := rfl
    have hzx : zx.res i = res G ((probe G t).run (x.val i)) := rfl
    rw [hdx, hzx]; linarith only [hm]
  have hup := h.upper p cal z
  have htr := h.trace p
  rw [htrace] at hup hhi
  constructor
  · exact almostLe_trans_le (htr.trans hlo) (almostLe_add_left (res G (divisor.val * t)) hup)
  · exact almostLe_trans_le hhi hup
where
  almostLe_trans_le {p a b c : G.R} (hab : a ≤ b) (hbc : W1.AlmostLE p.val b.val c.val) :
      W1.AlmostLE p.val a.val c.val := by
    change W1.Much p.val (max (b.val - c.val) 0) 1 at hbc
    change W1.Much p.val (max (a.val - c.val) 0) 1
    rcases le_total 0 (a.val - c.val) with h | h
    · rw [max_eq_left h]
      have hle : a.val - c.val ≤ max (b.val - c.val) 0 := by
        have hab' : a.val ≤ b.val := hab
        linarith only [hab', le_max_left (b.val - c.val) (0 : Hy ℝ)]
      exact much_of_abs_le hbc (by rw [abs_of_nonneg h]; exact hle.trans (le_abs_self _))
    · rw [max_eq_right h]; exact much_zero p.val
  almostLe_add_left {p : G.R} (c : G.R) {a b : G.R} (hab : W1.AlmostLE p.val a.val b.val) :
      W1.AlmostLE p.val (c + a).val (c + b).val := by
    change W1.Much p.val (max (a.val - b.val) 0) 1 at hab
    change W1.Much p.val (max ((c.val + a.val) - (c.val + b.val)) 0) 1
    simpa only [add_sub_add_left_eq_sub] using hab

theorem First.drop (h : d.First) (p : d.Plays)
    (a b : Hy ℝ) (al : 0 ≤ divisor.val * a)
    (au : divisor.val * a ≤ 2 * (Q 2000)⁻¹)
    (bl : catchMax ≤ divisor.val * b)
    (bu : divisor.val * b ≤ 3 * catchMax) :
    res G catchMax⁻¹ < ((d.raw plus).cut a).dim - ((d.raw plus).cut b).dim := by
  have ma : G.Mod (divisor.val * a) := mod_of_abs_le (mod_mul (mod_two G) (res_q_inv_mod 2000)) (by
    rw [abs_of_nonneg al, abs_of_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 2000)).le))]
    exact au)
  have mb_nn : 0 ≤ divisor.val * b := (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)).le.trans bl
  have m3 : G.Mod (3 : Hy ℝ) := by rw [show (3 : Hy ℝ) = 2 + 1 by norm_num]; exact mod_add (mod_two G) (mod_one G)
  have mb : G.Mod (divisor.val * b) := mod_of_abs_le (mod_mul m3 (q_mod_deep (G := G) (i := 502000000) (by omega))) (by
    rw [abs_of_nonneg mb_nn, abs_of_nonneg (mul_nonneg (by norm_num : (0 : Hy ℝ) ≤ 3) (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)).le)]
    exact bu)
  have hl := (h.inspect p a al ma).1
  have hu := (h.inspect p b mb_nn mb).2
  have h1000_2000 : res G (divisor.val * a) ≤ res G (2 * (Q 2000)⁻¹) :=
    res_mono ma (mod_mul (mod_two G) (res_q_inv_mod 2000)) au
  have h2_2000 : res G (2 * (Q 2000)⁻¹) ≤ (1 / 4 : G.R) * res G (Q 1000)⁻¹ := by
    have hq1000 : (0 : Hy ℝ) < Q 1000 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 1000)
    have hq2000 : (0 : Hy ℝ) < Q 2000 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 2000)
    have hsep := q_separate (i := 1000) (j := 2000) (by omega) 4
    have h8 : 8 * Q 1000 ≤ Q 2000 := by
      have h2 := q_ge_two 1000
      have hpow : 8 * Q 1000 ≤ Q 1000 ^ 4 := by
        have h4 : (4 : Hy ℝ) ≤ Q 1000 ^ 2 := by nlinarith only [h2]
        have h8' : (8 : Hy ℝ) ≤ Q 1000 ^ 3 := by nlinarith only [h2, h4]
        nlinarith only [h8', hq1000]
      exact hpow.trans hsep
    have hpt : 2 * (Q 2000)⁻¹ ≤ (1 / 4) * (Q 1000)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right h8 (inv_nonneg.mpr (mul_pos (mul_pos (by norm_num : (0 : Hy ℝ) < 4) hq1000) hq2000).le)
      have hl1 : 8 * Q 1000 * (4 * Q 1000 * Q 2000)⁻¹ = 2 * (Q 2000)⁻¹ := by field_simp [hq1000.ne', hq2000.ne']; ring
      have hr1 : Q 2000 * (4 * Q 1000 * Q 2000)⁻¹ = (1 / 4) * (Q 1000)⁻¹ := by field_simp [hq1000.ne', hq2000.ne']
      rw [hl1, hr1] at hmul; exact hmul
    have m14 : G.Mod ((1 : Hy ℝ) / 4) := by
      rw [show (1 : Hy ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num]; exact mod_mul (PlayBand.mod_half G) (PlayBand.mod_half G)
    have hres := res_mono (mod_mul (mod_two G) (res_q_inv_mod 2000)) (mod_mul m14 (res_q_inv_mod 1000)) hpt
    rwa [res_mul_of_mod m14 (res_q_inv_mod 1000),
      show res G ((1 : Hy ℝ) / 4) = (1 / 4 : G.R) from by
        rw [show (1 : Hy ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num, res_mul_of_mod (PlayBand.mod_half G) (PlayBand.mod_half G), PlayBand.res_half G]; norm_num] at hres
  have herr_a : res G (Q 1000)⁻¹ - (res G (divisor.val * a) + res G (warm ^ 2) * ((d.raw plus).cut a).dim) ≤
      (1 / 4 : G.R) * res G (Q 1000)⁻¹ := by
    by_cases hpos_d : 0 ≤ (res G (Q 1000)⁻¹ - (res G (divisor.val * a) + res G (warm ^ 2) * ((d.raw plus).cut a).dim)).val
    · have hm : W1.Much (wGoal G).val (res G (Q 1000)⁻¹ - (res G (divisor.val * a) + res G (warm ^ 2) * ((d.raw plus).cut a).dim)).val 1 := by
        change W1.Much (wGoal G).val (max (res G (Q 1000)⁻¹ - (res G (divisor.val * a) + res G (warm ^ 2) * ((d.raw plus).cut a).dim)).val 0) 1 at hl
        rwa [max_eq_left hpos_d] at hl
      have m14 : G.Mod ((1 : Hy ℝ) / 4) := by rw [show (1 : Hy ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num]; exact mod_mul (PlayBand.mod_half G) (PlayBand.mod_half G)
      have hle := le_of_much_q (i := 500000000) (j := 1000) (by omega) (by omega) hm
        (by norm_num : (0 : Hy ℝ) < 1 / 4) m14 (by rw [show ((1 : Hy ℝ) / 4)⁻¹ = 4 by norm_num]; simpa using grow_nat _ 4)
      rwa [res_mul_of_mod m14 (res_q_inv_mod 1000),
        show res G ((1 : Hy ℝ) / 4) = (1 / 4 : G.R) from by
          rw [show (1 : Hy ℝ) / 4 = (1 / 2) * (1 / 2) by norm_num, res_mul_of_mod (PlayBand.mod_half G) (PlayBand.mod_half G), PlayBand.res_half G]; norm_num] at hle
    · push Not at hpos_d
      have hle0 : res G (Q 1000)⁻¹ - (res G (divisor.val * a) + res G (warm ^ 2) * ((d.raw plus).cut a).dim) ≤ 0 := hpos_d.le
      have hnn : (0 : G.R) ≤ (1 / 4 : G.R) * res G (Q 1000)⁻¹ :=
        mul_nonneg (by norm_num) (res_nonneg_of_mod (res_q_inv_mod 1000) (inv_nonneg.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 1000)).le))
      exact hle0.trans hnn
  have hda_lo : (1 / 2 : G.R) * res G (Q 1000)⁻¹ ≤ res G (warm ^ 2) * ((d.raw plus).cut a).dim := by
    linarith only [h1000_2000, h2_2000, herr_a]
  have hda : 2 * res G catchMax⁻¹ ≤ ((d.raw plus).cut a).dim := by
    have hmw : G.Mod (warm ^ 2) := mod_pow2 (q_mod_deep (G := G) (i := 501000000) (by omega))
    have h1000_pos : (0 : Hy ℝ) < Q 1000 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 1000)
    have hcm_pos : (0 : Hy ℝ) < catchMax := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)
    have hsep1 := q_separate (i := 1000) (j := 501000000) (by omega) 1
    have hsep2 := q_separate (i := 501000000) (j := 502000000) (by omega) 5
    have hpt : 2 * catchMax⁻¹ * warm ^ 2 ≤ (1 / 2) * (Q 1000)⁻¹ := by
      have h4 : 4 * warm ^ 2 * Q 1000 ≤ catchMax := by
        have h2w := q_ge_two 501000000
        have hq : Q 1000 ≤ warm := by simpa only [pow_one] using hsep1
        have hw2 : (4 : Hy ℝ) ≤ warm ^ 2 := by nlinarith only [h2w]
        have h4w : 4 * warm ^ 2 * Q 1000 ≤ warm ^ 5 := by
          have h1 : 4 * warm ^ 2 ≤ warm ^ 4 := by nlinarith only [hw2, sq_nonneg warm]
          have h2 : warm ^ 4 * Q 1000 ≤ warm ^ 5 := by
            have hnn4 : (0 : Hy ℝ) ≤ warm ^ 4 := by positivity
            have := mul_le_mul_of_nonneg_left hq hnn4
            simpa only [show warm ^ 4 * warm = warm ^ 5 by ring] using this
          exact (mul_le_mul_of_nonneg_right h1 h1000_pos.le).trans h2
        exact h4w.trans hsep2
      have hmul := mul_le_mul_of_nonneg_right h4 (inv_nonneg.mpr (mul_pos (mul_pos (by norm_num : (0 : Hy ℝ) < 2) hcm_pos) h1000_pos).le)
      have hl1 : 4 * warm ^ 2 * Q 1000 * (2 * catchMax * Q 1000)⁻¹ = 2 * catchMax⁻¹ * warm ^ 2 := by field_simp [hcm_pos.ne', h1000_pos.ne']; ring
      have hr1 : catchMax * (2 * catchMax * Q 1000)⁻¹ = (1 / 2) * (Q 1000)⁻¹ := by field_simp [hcm_pos.ne', h1000_pos.ne']
      rw [hl1, hr1] at hmul; exact hmul
    have hres := res_mono (mod_mul (mod_mul (mod_two G) (res_q_inv_mod 502000000)) hmw)
      (mod_mul (PlayBand.mod_half G) (res_q_inv_mod 1000)) hpt
    rw [res_mul_of_mod (mod_mul (mod_two G) (res_q_inv_mod 502000000)) hmw,
      res_mul_of_mod (mod_two G) (res_q_inv_mod 502000000), res_two G,
      res_mul_of_mod (PlayBand.mod_half G) (res_q_inv_mod 1000), PlayBand.res_half G] at hres
    have hle2 : res G (warm ^ 2) * (2 * res G catchMax⁻¹) ≤ res G (warm ^ 2) * ((d.raw plus).cut a).dim := by
      linarith only [hres, hda_lo]
    have hw_pos_res : (0 : G.R) < res G (warm ^ 2) := by
      have h1 : (1 : G.R) ≤ res G (warm ^ 2) := by
        rw [← res_one G]; exact res_mono (mod_one G) hmw (by have h2w := q_ge_two 501000000; nlinarith only [h2w])
      linarith only [h1]
    exact le_of_mul_le_mul_left hle2 hw_pos_res
  have hdb : ((d.raw plus).cut b).dim < res G catchMax⁻¹ := by
    have hdim_nn : (0 : G.R) ≤ ((d.raw plus).cut b).dim := Cut.dim_nonneg _
    have hbl_res : res G catchMax ≤ res G (divisor.val * b) :=
      res_mono (q_mod_deep (G := G) (i := 502000000) (by omega)) mb bl
    have hmw : G.Mod (warm ^ 2) := mod_pow2 (q_mod_deep (G := G) (i := 501000000) (by omega))
    have hdiff_c : (1 / 2 : G.R) * res G catchMax ≤ res G (divisor.val * b) - res G (warm ^ 2) := by
      have hsep := q_separate (i := 501000000) (j := 502000000) (by omega) 3
      have h2w : 2 * warm ^ 2 ≤ catchMax := by
        have h2 := q_ge_two 501000000
        have hle' : 2 * warm ^ 2 ≤ warm ^ 3 := by
          have := mul_le_mul_of_nonneg_right h2 (sq_nonneg warm)
          simpa only [show warm * warm ^ 2 = warm ^ 3 by ring] using this
        exact hle'.trans hsep
      have hres := res_mono (mod_mul (mod_two G) hmw) (q_mod_deep (G := G) (i := 502000000) (by omega)) h2w
      rw [res_mul_of_mod (mod_two G) hmw, res_two G] at hres
      linarith only [hbl_res, hres]
    have hprod_le : (1 / 2 : G.R) * res G catchMax * ((d.raw plus).cut b).dim ≤
        res G (divisor.val * b) * ((d.raw plus).cut b).dim - res G (warm ^ 2) * ((d.raw plus).cut b).dim := by
      nlinarith only [hdiff_c, hdim_nn]
    have hprod_lt : (1 / 2 : G.R) * res G catchMax * ((d.raw plus).cut b).dim < (1 / 2 : G.R) := by
      by_cases hpos_u : 0 ≤ (res G (divisor.val * b) * ((d.raw plus).cut b).dim - res G (warm ^ 2) * ((d.raw plus).cut b).dim).val
      · have hm : W1.Much (wGoal G).val (res G (divisor.val * b) * ((d.raw plus).cut b).dim - res G (warm ^ 2) * ((d.raw plus).cut b).dim).val 1 := by
          change W1.Much (wGoal G).val (max (res G (divisor.val * b) * ((d.raw plus).cut b).dim - res G (warm ^ 2) * ((d.raw plus).cut b).dim).val 0) 1 at hu
          rwa [max_eq_left hpos_u] at hu
        have hq0 : res G (Q 0)⁻¹ ≤ (1 / 2 : G.R) := by
          rw [← PlayBand.res_half G]; exact res_mono (res_q_inv_mod 0) (PlayBand.mod_half G) (by
            rw [one_div]; exact inv_anti₀ (by norm_num) (q_ge_two 0))
        have m12 : G.Mod ((1 : Hy ℝ) / 2) := PlayBand.mod_half G
        have hle_q2 := le_of_much_q (i := 500000000) (j := 0) (by omega) (by omega) hm
          (by norm_num : (0 : Hy ℝ) < 1 / 2) m12 (by rw [show ((1 : Hy ℝ) / 2)⁻¹ = 2 by norm_num]; simpa using grow_nat _ 2)
        rw [res_mul_of_mod m12 (res_q_inv_mod 0), PlayBand.res_half G] at hle_q2
        linarith only [hprod_le, hle_q2, hq0]
      · push Not at hpos_u
        have hle0 : res G (divisor.val * b) * ((d.raw plus).cut b).dim - res G (warm ^ 2) * ((d.raw plus).cut b).dim ≤ 0 := hpos_u.le
        linarith only [hprod_le, hle0]
    have hcm_inv : res G catchMax * res G catchMax⁻¹ = 1 := by
      have hpos : (0 : Hy ℝ) < catchMax := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)
      rw [← res_mul_of_mod (q_mod_deep (G := G) (i := 502000000) (by omega)) (res_q_inv_mod 502000000),
        mul_inv_cancel₀ hpos.ne', res_one G]
    have hcm_pos_res : (0 : G.R) < (1 / 2 : G.R) * res G catchMax := by
      have h1 : (1 : G.R) ≤ res G catchMax := by
        rw [← res_one G]; exact res_mono (mod_one G) (q_mod_deep (G := G) (i := 502000000) (by omega)) (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 502000000))
      linarith only [h1]
    have hlt2 : (1 / 2 : G.R) * res G catchMax * ((d.raw plus).cut b).dim < (1 / 2 : G.R) * res G catchMax * res G catchMax⁻¹ := by
      rw [mul_assoc ((1 / 2 : G.R)) (res G catchMax) (res G catchMax⁻¹), hcm_inv, mul_one]; exact hprod_lt
    exact lt_of_mul_lt_mul_left hlt2 hcm_pos_res.le
  linarith

/-- Good slice at spare variance (`Play/Band`). -/
structure Band (d : Deck E) where
  i : Hy ℤ
  j : Hy ℤ
  slice : Slice d.bay (d.raw plus) (d.raw (rev plus)) i j
  wide : W1.Grow (dGoal G).val (width (d.raw plus) i j)⁻¹.val 1
  fuel : Fuel
  center : fuel.val = divisor.val * hintToReal i
  narrow : W1.AlmostEq accuracy.v (divisor.val * hintToReal j) fuel.val

abbrev bins : Hy ℕ := QN 503500000

def grid (n : Hy ℕ) : Hy ℤ :=
  hyMap (fun r : ℝ => ⌊r⌋) (((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ)) / divisor.val)

private theorem divisor_pos : (0 : Hy ℝ) < divisor.val := by
  change (0 : Hy ℝ) < (hnatToReal N)⁻¹ * (K ^ 2)⁻¹
  exact mul_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)))
    (inv_pos.mpr (pow_pos (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 507000000)) 2))

private theorem floor_bounds_B (x : Hy ℝ) :
    hintToReal (hyMap (fun r : ℝ => ⌊r⌋) x) ≤ x ∧ x < hintToReal (hyMap (fun r : ℝ => ⌊r⌋) x) + 1 := by
  obtain ⟨j, fx, rfl⟩ := hy_single_germ x
  constructor
  · change hyMap (fun z : ℤ => (z : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) _) ≤ _
    rw [hyMap_germ, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Int.floor_le (fx k))
  · rw [show (1 : Hy ℝ) = germ j (fun _ => (1 : ℝ)) from (germ_const _ _).symm]
    change _ < hyMap₂ (· + ·) (hyMap (fun z : ℤ => (z : ℝ)) (hyMap (fun r : ℝ => ⌊r⌋) _)) (germ j (fun _ => (1 : ℝ)))
    rw [hyMap_germ, hyMap_germ, hyMap₂_germ (· + ·)]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun k => Int.lt_floor_add_one (fx k))

private theorem grid_floor (n : Hy ℕ) :
    divisor.val * hintToReal (grid n) ≤ (Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ) ∧
    (Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ) < divisor.val * hintToReal (grid n) + divisor.val := by
  have hd := divisor_pos
  have hf := floor_bounds_B (((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ)) / divisor.val)
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hf.1 hd.le
    rwa [mul_div_cancel₀ _ hd.ne'] at h1
  · have h2 := mul_lt_mul_of_pos_left hf.2 hd
    rwa [mul_div_cancel₀ _ hd.ne', mul_add, mul_one] at h2

private theorem grid_step (n : Hy ℕ) :
    grid n ≤ grid (n + 1) ∧
    W1.AlmostEq accuracy.v (divisor.val * hintToReal (grid (n + 1))) (divisor.val * hintToReal (grid n)) := by
  have hfn := grid_floor n
  have hfn1 := grid_floor (n + 1)
  rw [real_add_nat, real_one_nat, add_div, mul_add] at hfn1
  have hd_pos : 0 < divisor.val := divisor_pos
  have hcm_pos : 0 < catchMax := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 503500000)
  have hle : grid n ≤ grid (n + 1) := by
    unfold grid
    have harg : ((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ)) / divisor.val ≤
        ((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal (n + 1) / δ)) / divisor.val := by
      rw [real_add_nat, real_one_nat, add_div (hnatToReal n) 1 δ, mul_add]
      have hnn := mul_nonneg (mul_nonneg zero_le_two hcm_pos.le) (div_nonneg zero_le_one hδ_pos.le)
      exact div_le_div_of_nonneg_right (by linarith only [hnn]) hd_pos.le
    obtain ⟨j, f1, f2, hf1, hf2⟩ := hy_pair_germ
      (((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ)) / divisor.val)
      (((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal (n + 1) / δ)) / divisor.val)
    rw [← hf1, ← hf2] at harg ⊢
    rw [hyMap_germ, hyMap_germ]
    exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· ≤ ·)).mp harg).mono fun _ hk => Int.floor_mono hk)
  refine ⟨hle, ?_⟩
  have hdiff_nn : 0 ≤ divisor.val * hintToReal (grid (n + 1)) - divisor.val * hintToReal (grid n) :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hintToReal_mono hle) hd_pos.le)
  have hdiff_le : divisor.val * hintToReal (grid (n + 1)) - divisor.val * hintToReal (grid n) ≤
      2 * catchMax * (1 / δ) + divisor.val := by linarith only [hfn.2, hfn1.1]
  have hacc_gr : W1.Grow (Q 503000000) accuracy.v 1 :=
    (scaleOf_mod (W3.XTR.qBelow 503000000 (by omega))).mp (ErXtrClean.XTR.Lab.scale_moderate accuracy)
  have hm1 : W1.Much accuracy.v (2 * catchMax * (1 / δ)) 1 := by
    rw [one_div]
    have hinv : W1.Much (Q 503000000) (Q 503500000)⁻¹ 1 := q_inv_much_of_lt (by omega)
    have hgr : W1.Grow (Q 503000000) (2 * catchMax) 1 := by
      have hc : W1.Grow (Q 503000000) catchMax 1 :=
        q_grow_of_le_PB (i := 502000000) (j := 503000000) (by omega)
      simpa only [mul_one] using grow_mul (by simpa using grow_nat (Q 503000000) 2) hc
    have m_q : W1.Much (Q 503000000) (2 * catchMax * (Q 503500000)⁻¹) 1 := by
      rw [mul_comm]; exact much_mul_grow hinv hgr
    exact much_change hacc_gr m_q
  have hm2 : W1.Much accuracy.v divisor.val 1 := by
    have hinv : W1.Much (Q 503000000) (Q 506000000)⁻¹ 1 := q_inv_much_of_lt (by omega)
    have hle_div : divisor.val ≤ (Q 506000000)⁻¹ := by
      change (Q 506000000)⁻¹ * (K ^ 2)⁻¹ ≤ (Q 506000000)⁻¹
      have hK2 : (1 : Hy ℝ) ≤ K ^ 2 := by have h := q_ge_two 507000000; nlinarith only [h]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)).le) (inv_le_one_of_one_le₀ hK2)
    have m_q : W1.Much (Q 503000000) divisor.val 1 := much_of_abs_le hinv (by
      rw [abs_of_pos hd_pos, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)))]
      exact hle_div)
    exact much_change hacc_gr m_q
  have hsum_m := much_add hm1 hm2
  exact much_of_abs_le hsum_m (by rw [abs_of_nonneg hdiff_nn]; exact hdiff_le.trans (le_abs_self _))

private theorem grid_drop (h : d.First) (p : d.Plays) :
    res G catchMax⁻¹ < ((d.raw plus).cut (hintToReal (grid 0))).dim - ((d.raw plus).cut (hintToReal (grid bins))).dim := by
  have hδ_pos : (0 : Hy ℝ) < δ := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 503500000)
  have h2000_pos : (0 : Hy ℝ) < Q 2000 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 2000)
  have hf0 := grid_floor 0
  have hfb := grid_floor bins
  have h0_zero : hnatToReal (0 : Hy ℕ) = 0 := by
    change hyMap (fun n : ℕ => (n : ℝ)) (std 0) = std 0; rw [hyMap_std, Nat.cast_zero]
  rw [h0_zero, zero_div, mul_zero, add_zero] at hf0
  have hbins_eq : hnatToReal bins = δ := rfl
  rw [hbins_eq, div_self hδ_pos.ne', mul_one] at hfb
  have hdiv_small : divisor.val ≤ (Q 2000)⁻¹ := by
    change (Q 506000000)⁻¹ * (K ^ 2)⁻¹ ≤ (Q 2000)⁻¹
    have hsep := q_separate (i := 2000) (j := 506000000) (by omega) 1
    rw [pow_one] at hsep
    have hK2 : (1 : Hy ℝ) ≤ K ^ 2 := by nlinarith [q_ge_two 507000000]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)).le)
      (inv_le_one_of_one_le₀ hK2)).trans (inv_anti₀ h2000_pos hsep)
  have hcm_big : (Q 2000)⁻¹ ≤ catchMax := (inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 2000))).trans
    (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 502000000))
  exact h.drop p (hintToReal (grid 0)) (hintToReal (grid bins))
    (by linarith) (by linarith) (by linarith) (by linarith)

private theorem grid_band (n : Hy ℕ) (lt : n < bins)
    (gap : res G (δ ^ 2)⁻¹ < width (d.raw plus) (grid n) (grid (n + 1))) :
    Nonempty (Band d) := by
  obtain ⟨le, narrow⟩ := grid_step n
  have hδ_pos : (0 : Hy ℝ) < δ := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 503500000)
  have h2000_pos : (0 : Hy ℝ) < Q 2000 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 2000)
  have h2001_pos : (0 : Hy ℝ) < Q 2001 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 2001)
  have hcm_pos : (0 : Hy ℝ) < catchMax := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)
  have hfn := grid_floor n
  have hdiv_small : divisor.val ≤ (Q 2000)⁻¹ - (Q 2001)⁻¹ := by
    have hsep1 := q_separate (i := 2000) (j := 2001) (by omega) 2
    have h2 : 2 * Q 2000 ≤ Q 2001 := by have h := q_ge_two 2000; nlinarith only [h, hsep1]
    have hhalf : (Q 2001)⁻¹ ≤ (1 / 2) * (Q 2000)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr (mul_pos (mul_pos (by norm_num : (0 : Hy ℝ) < 2) h2000_pos) h2001_pos).le)
      have hl1 : 2 * Q 2000 * (2 * Q 2000 * Q 2001)⁻¹ = (Q 2001)⁻¹ := by field_simp [h2000_pos.ne', h2001_pos.ne']
      have hr1 : Q 2001 * (2 * Q 2000 * Q 2001)⁻¹ = (1 / 2) * (Q 2000)⁻¹ := by field_simp [h2000_pos.ne', h2001_pos.ne']
      rw [hl1, hr1] at hmul; exact hmul
    have hsep2 := q_separate (i := 2000) (j := 506000000) (by omega) 2
    have h2' : 2 * Q 2000 ≤ Q 506000000 := by have h := q_ge_two 2000; nlinarith only [h, hsep2]
    have hN_pos : (0 : Hy ℝ) < Q 506000000 := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 506000000)
    have hdiv_le : divisor.val ≤ (Q 506000000)⁻¹ := by
      change (Q 506000000)⁻¹ * (K ^ 2)⁻¹ ≤ (Q 506000000)⁻¹
      exact mul_le_of_le_one_right (inv_nonneg.mpr hN_pos.le) (inv_le_one_of_one_le₀ (by have h := q_ge_two 507000000; nlinarith only [h]))
    have hhalf2 : (Q 506000000)⁻¹ ≤ (1 / 2) * (Q 2000)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_right h2' (inv_nonneg.mpr (mul_pos (mul_pos (by norm_num : (0 : Hy ℝ) < 2) h2000_pos) hN_pos).le)
      have hl1 : 2 * Q 2000 * (2 * Q 2000 * Q 506000000)⁻¹ = (Q 506000000)⁻¹ := by field_simp [h2000_pos.ne', hN_pos.ne']
      have hr1 : Q 506000000 * (2 * Q 2000 * Q 506000000)⁻¹ = (1 / 2) * (Q 2000)⁻¹ := by field_simp [h2000_pos.ne', hN_pos.ne']
      rw [hl1, hr1] at hmul; exact hmul
    linarith only [hhalf, hdiv_le, hhalf2]
  have blo : (Q 2001)⁻¹ ≤ divisor.val * hintToReal (grid n) := by
    have hnn : 0 ≤ 2 * catchMax * (hnatToReal n / δ) :=
      mul_nonneg (mul_nonneg zero_le_two hcm_pos.le) (div_nonneg (real_nat_nn n) hδ_pos.le)
    linarith only [hfn.2, hdiv_small, hnn]
  have bhi : divisor.val * hintToReal (grid n) ≤ 3 * catchMax := by
    have hn_le : hnatToReal n ≤ δ := by
      change hnatToReal n ≤ hnatToReal bins
      obtain ⟨j, f1, f2, hf1, hf2⟩ := hy_pair_germ n bins
      rw [← hf1, ← hf2] at lt ⊢
      rw [hnatToReal, hnatToReal, hyMap_germ, hyMap_germ]
      exact (hyPred₂_iff (· ≤ ·)).mpr (((hyPred₂_iff (· < ·)).mp lt).mono fun _ hk => by exact_mod_cast hk.le)
    have hdiv1 : hnatToReal n / δ ≤ 1 := (div_le_one hδ_pos).mpr hn_le
    have hcm_big : (Q 2000)⁻¹ ≤ catchMax := (inv_le_one_of_one_le₀ (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 2000))).trans
      (le_trans (by norm_num : (1 : Hy ℝ) ≤ 2) (q_ge_two 502000000))
    have h2cm := mul_le_mul_of_nonneg_left hdiv1 (mul_nonneg zero_le_two hcm_pos.le)
    linarith only [hfn.1, hcm_big, h2cm]
  have hpos_w : 0 < width (d.raw plus) (grid n) (grid (n + 1)) := by
    have hnn : (0 : G.R) ≤ res G (δ ^ 2)⁻¹ :=
      res_nonneg_of_mod (by have m := mod_pow2 (res_q_inv_mod (G := G) 503500000); rwa [inv_pow] at m) (inv_nonneg.mpr (sq_nonneg δ))
    exact hnn.trans_lt gap
  have hinv_le : (width (d.raw plus) (grid n) (grid (n + 1)))⁻¹ ≤ res G (δ ^ 2) := by
    have h1 : res G (δ ^ 2)⁻¹ * res G (δ ^ 2) = 1 := by
      have m1 : G.Mod (δ ^ 2)⁻¹ := by have m := mod_pow2 (res_q_inv_mod (G := G) 503500000); rwa [inv_pow] at m
      rw [← res_mul_of_mod m1 (mod_pow2 (q_mod_deep (G := G) (i := 503500000) (by omega))),
        inv_mul_cancel₀ (pow_pos hδ_pos 2).ne', res_one G]
    have hinv_eq : (res G (δ ^ 2)⁻¹)⁻¹ = res G (δ ^ 2) := inv_eq_of_mul_eq_one_right h1
    have hpos_r : (0 : G.R) < res G (δ ^ 2)⁻¹ := by
      have hnn : (0 : G.R) ≤ res G (δ ^ 2)⁻¹ :=
        res_nonneg_of_mod (by have m := mod_pow2 (res_q_inv_mod (G := G) 503500000); rwa [inv_pow] at m) (inv_nonneg.mpr (sq_nonneg δ))
      rcases hnn.eq_or_lt with h0 | hp
      · exfalso; rw [← h0, zero_mul] at h1; exact zero_ne_one h1
      · exact hp
    rw [← hinv_eq]
    exact inv_anti₀ hpos_r gap.le
  have hwide_d : W1.Grow (dGoal G).val (width (d.raw plus) (grid n) (grid (n + 1)))⁻¹.val 1 := by
    have hδ2 : W1.Grow (dGoal G).val (res G (δ ^ 2)).val 1 := by
      have h1 : W1.Grow (Q 503500000) (δ ^ 2) 1 := by
        have hd1 : W1.Grow (Q 503500000) δ 1 := ⟨1, by rw [pow_one, abs_one, mul_one]; exact le_max_right _ _⟩
        rw [sq]; simpa only [mul_one] using grow_mul hd1 hd1
      exact grow_of_mod_grow (mod_pow2 (q_mod_deep (G := G) (i := 503500000) (by omega)))
        (grow_changeBase (grow_res_base_PB (q_mod_deep (G := G) (i := 503500000) (by omega))) h1)
    exact grow_of_le (inv_nonneg.mpr hpos_w.le) hinv_le hδ2
  have hwide_p : W1.Grow (peak G).val (width (d.raw plus) (grid n) (grid (n + 1)))⁻¹.val 1 :=
    grow_changeBase (grow_of_mod_grow (q_mod_deep (G := G) (i := 503500000) (by omega))
      (q_grow_peak (G := G) (i := 503500000) (by omega))) hwide_d
  have hfuel_high : accuracy.Mod (divisor.val * hintToReal (grid n)) :=
    have m3 : accuracy.Mod (3 : Hy ℝ) := by rw [show (3 : Hy ℝ) = 2 + 1 by norm_num]; exact mod_add (mod_two _) (mod_one _)
    mod_of_abs_le (mod_mul m3 (q_mod_of_le (i := 502000000) (j := 503000000) (hj := by omega) (by omega))) (by
      rw [abs_of_pos (lt_of_lt_of_le (inv_pos.mpr h2001_pos) blo),
        abs_of_nonneg (mul_nonneg (by norm_num : (0 : Hy ℝ) ≤ 3) hcm_pos.le)]
      exact bhi)
  have hfuel_low : ¬ accuracy.Tiny (divisor.val * hintToReal (grid n)) := by
    intro ht
    have hq2001 : W1.Grow accuracy.v (Q 2001) 1 :=
      q_mod_of_le (i := 2001) (j := 503000000) (hj := by omega) (by omega)
    have h1 : W1.Much accuracy.v (divisor.val * hintToReal (grid n) * Q 2001) 1 :=
      much_mul_grow ht hq2001
    have hge1 : 1 ≤ divisor.val * hintToReal (grid n) * Q 2001 := by
      have hm := mul_le_mul_of_nonneg_right blo h2001_pos.le
      rwa [inv_mul_cancel₀ h2001_pos.ne'] at hm
    exact h1 ⟨0, by rw [pow_zero, abs_one, one_mul, abs_of_nonneg (zero_le_one.trans hge1)]; exact hge1⟩
  exact ⟨⟨grid n, grid (n + 1), ⟨d.path_wave spare spread plus N, le, hpos_w, hwide_p⟩,
    hwide_d, ⟨divisor.val * hintToReal (grid n), lt_of_lt_of_le (inv_pos.mpr h2001_pos) blo, hfuel_high, hfuel_low⟩,
    rfl, narrow⟩⟩

private theorem cut_dim_fam_approx {I0 : Obj.{0}} [HFinite I0] [Testable I0] [Nonempty I0]
    (X : E.Ray) (t : I0 → Hy ℝ) (ht : IsInternal (A := I0) (B := fixed ℝ) t) :
    ∃ u : Arr I0 (fixed ℝ), Approx (I := I0) (fun i => (X.cut (t i)).dim) u := by
  have hT : Testable (ProdObj I0 E.Ω) := testable_prod inferInstance E.test
  have : HFinite E.Ω := E.fin
  let P : Probe := ⟨ProdObj I0 E.Ω, hT⟩
  have hW : Plot (I := P) (fun q => (E.V (right q)).wire) := by
    have h1 := E.legal_wire P (in_right (I := I0) (J := E.Ω)).choose
    have heq : (fun q : P.obj => (E.V (right q)).wire) =
        fun q => (E.V (ieval (in_right (I := I0) (J := E.Ω)).choose q)).wire :=
      funext fun q => congrArg HXSysGlobal.Obj.wire (congrArg E.V (congrFun (in_right (I := I0) (J := E.Ω)).choose_spec q))
    rw [heq]; exact h1
  have hD : C.zoneSpace.plot (I := P) (fun q => Law.code (E.V (right q)).den) := by
    have h1 := E.legal_den P (in_right (I := I0) (J := E.Ω)).choose
    have heq : (fun q : P.obj => Law.code (E.V (right q)).den) =
        fun q => Law.code (E.V (ieval (in_right (I := I0) (J := E.Ω)).choose q)).den :=
      funext fun q => congrArg (fun V : C.Obj => Law.code V.den) (congrArg E.V (congrFun (in_right (I := I0) (J := E.Ω)).choose_spec q))
    rw [heq]; exact h1
  have hCut : C.zoneSpace.plot (I := P) (fun q => Law.code ((X (right q)).cut (t (left q))).zone) := by
    obtain ⟨ut, hut⟩ := ht
    have htl : IsInternal (A := P.obj) (B := fixed ℝ) (fun q => t (left q)) :=
      ⟨icomp ut (in_left (I := I0) (J := E.Ω)).choose, funext fun q => by
        rw [compEval, ← congrFun (in_left (I := I0) (J := E.Ω)).choose_spec q, ← congrFun hut (left q)]⟩
    have hleg := (X.legal P (in_right (I := I0) (J := E.Ω)).choose).1 P (iid P.obj) (fun q => t (left q)) htl
    have heq : (fun q : P.obj => Law.code ((X (right q)).cut (t (left q))).zone) =
        fun q => Law.code ((X (ieval (in_right (I := I0) (J := E.Ω)).choose (ieval (iid P.obj) q))).cut (t (left q))).zone :=
      funext fun q => by rw [idEval P.obj q, ← congrFun (in_right (I := I0) (J := E.Ω)).choose_spec q]
    rw [heq]; exact hleg
  obtain ⟨u_len, hu_len⟩ := C.legal_length (P := P) _ _ hW hCut
  obtain ⟨u_den, hu_den⟩ := C.legal_length (P := P) _ _ hW hD
  obtain ⟨u_dim, hu_dim⟩ := approx_sub (I := ProdObj I0 E.Ω) ⟨u_len, hu_len⟩ ⟨u_den, hu_den⟩
  let g2 : I0 → E.Ω → G.R := fun i w => ((X w).cut (t i)).dim
  have hpair : ∃ v, Approx (I := ProdObj I0 E.Ω) (fun p => g2 (left p) (right p)) v :=
    ⟨u_dim, fun p => hu_dim p⟩
  obtain ⟨u, hu⟩ := approx_div E.mass (approx_ravg_of_pair (f := g2) hpair)
  exact ⟨u, fun i => hu i⟩

theorem First.band (h : d.First) (p : d.Plays) : Nonempty (Band d) := by
  by_contra no
  let f (n : Hy ℕ) : G.R := ((d.raw plus).cut (hintToReal (grid n))).dim
  have hgrid_int : IsInternal (A := fixed ℕ) (B := fixed ℝ) (fun n => hintToReal (grid n)) := by
    have harg : IsInternal (A := fixed ℕ) (B := fixed ℝ)
        (fun n => ((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ)) / divisor.val) := by
      have heq : (fun n : Hy ℕ => ((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n / δ)) / divisor.val) =
          fun n => ((Q 2000)⁻¹ + 2 * catchMax * (hnatToReal n * δ⁻¹)) * divisor.val⁻¹ :=
        funext fun n => by rw [div_eq_mul_inv, div_eq_mul_inv]
      rw [heq]
      exact internal_real_mul
        (internal_real_add (internalConst (fixed ℕ) (B := fixed ℝ) (Q 2000)⁻¹)
          (internal_real_mul (internalConst (fixed ℕ) (B := fixed ℝ) (2 * catchMax))
            (internal_real_mul (unaryInternal (fun k : ℕ => (k : ℝ)) (internalId (fixed ℕ)))
              (internalConst (fixed ℕ) (B := fixed ℝ) δ⁻¹))))
        (internalConst (fixed ℕ) (B := fixed ℝ) divisor.val⁻¹)
    exact internal_hintToReal (unaryInternal (fun r : ℝ => ⌊r⌋) harg)
  have hf_app : ∃ u : Arr (fixed ℕ) (fixed ℝ), ∀ k : Hy ℕ, k ≤ bins → G.EqMod (ieval u k) (f k).val := by
    have : HFinite (HFin (bins + 1)) := finite_fin (bins + 1)
    have sm0 : G.Small (HFin (bins + 1)) := small_hFin (by rw [real_add_nat, real_one_nat]; exact mod_add (qn_mod_deep (G := G) (i := 503500000) (by omega)) (mod_one G))
    have : Testable (HFin (bins + 1)) := small_testable sm0
    have : Nonempty (HFin (bins + 1)) := ⟨hFinZero bins⟩
    obtain ⟨ug1, hug1⟩ := hgrid_int
    obtain ⟨ug2, hug2⟩ := hval_internal (bins + 1)
    have hgi : IsInternal (A := HFin (bins + 1)) (B := fixed ℝ) (fun i => hintToReal (grid (hval i))) :=
      ⟨icomp ug1 ug2, funext fun i => by rw [compEval, ← congrFun hug2 i, ← congrFun hug1 (hval i)]⟩
    obtain ⟨u_avg, hu_avg⟩ := cut_dim_fam_approx (I0 := HFin (bins + 1)) (d.raw plus)
      (fun i => hintToReal (grid (hval i))) hgi
    obtain ⟨u_nat, hu_nat⟩ := internalComp ⟨u_avg, rfl⟩ (internal_hFinOfClamp bins)
    refine ⟨u_nat, fun k hk => ?_⟩
    rw [← congrFun hu_nat k]
    have h := hu_avg (hFinOfClamp bins k)
    dsimp only at h
    rwa [hFinOfClamp_val, min_eq_left hk] at h
  obtain ⟨uf, huf⟩ := hf_app
  have mbins : G.Mod (hnatToReal bins) := qn_mod_deep (G := G) (i := 503500000) (by omega)
  have smB : G.Small (HFin bins) := small_hFin mbins
  have htele : hsum (I := HFin bins) (fun i => f (hval i + 1) - f (hval i)) = f bins - f 0 :=
    hsum_hFin_step mbins huf
  have hdiff_app : ∃ v, Approx (I := HFin bins) (fun i => f (hval i + 1) - f (hval i)) v := by
    obtain ⟨u1, hu1⟩ := internalComp ⟨uf, rfl⟩
      (ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b) (hval_internal bins) (internalConst (HFin bins) (B := fixed ℕ) 1))
    obtain ⟨u0, hu0⟩ := internalComp ⟨uf, rfl⟩ (hval_internal bins)
    exact approx_sub ⟨u1, fun i => by rw [← congrFun hu1 i]; exact huf _ (nat_succ_le_of_lt (hFin_val_lt i))⟩
      ⟨u0, fun i => by rw [← congrFun hu0 i]; exact huf _ (hFin_val_lt i).le⟩
  have hle_sum : hsum (I := HFin bins) (fun _ => -res G (δ ^ 2)⁻¹) ≤ f bins - f 0 := by
    rw [← htele]
    refine hsum_le smB (approx_const_PB (HFin bins) _) hdiff_app fun i => ?_
    have hno : ¬ res G (δ ^ 2)⁻¹ < f (hval i) - f (hval i + 1) :=
      fun gap => no (grid_band (hval i) (hFin_val_lt i) gap)
    linarith only [not_lt.mp hno]
  rw [hsum_const smB, card_fin] at hle_sum
  have hdrop := grid_drop h p
  have hδ_pos : (0 : Hy ℝ) < δ := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 503500000)
  have hcm_pos : (0 : Hy ℝ) < catchMax := lt_of_lt_of_le (by norm_num : (0 : Hy ℝ) < 2) (q_ge_two 502000000)
  have hprod : res G (hnatToReal bins) * res G (δ ^ 2)⁻¹ = res G δ⁻¹ := by
    have m1 : G.Mod (δ ^ 2)⁻¹ := by have m := mod_pow2 (res_q_inv_mod (G := G) 503500000); rwa [inv_pow] at m
    change res G δ * res G (δ ^ 2)⁻¹ = res G δ⁻¹
    rw [← res_mul_of_mod (q_mod_deep (G := G) (i := 503500000) (by omega)) m1]
    congr 1; field_simp [hδ_pos.ne']
  have hlt_inv : res G δ⁻¹ ≤ res G catchMax⁻¹ := by
    have hsep := q_separate (i := 502000000) (j := 503500000) (by omega) 1
    rw [pow_one] at hsep
    exact res_mono (res_q_inv_mod 503500000) (res_q_inv_mod 502000000) (inv_anti₀ hcm_pos hsep)
  rw [mul_neg, hprod] at hle_sum
  linarith only [hle_sum, hdrop, hlt_inv]

theorem Band.thick (b : Band d) : W1.Grow (dGoal G).val b.slice.tray.share⁻¹.val 1 := by
  rw [b.slice.share]; exact b.wide

end FindAndBandDeck
end PlayDeck.Deck

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
