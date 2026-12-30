import Conjectures.Bsd.S1P751XtrLiveScores.M08aLaunchCore

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Launch/Rack, Launch/Bounce, Launch/Silent, and Launch/Anchor for S1P751XtrLiveScores. -/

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
open W3.XTR (Packet Tape Menu Preserves Pure hpermApply Bit accuracy)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels LabCablesAndDp DitherCore LabProject LabSliceAndProject
open PlayerDials GradeOps GradeBins PlayDeck PlayBand
open scoped Classical

namespace LaunchCore

/-! ## 4. `Launch/Rack`: `bins`, `Stock.part`, `Stock.tray`, `Stock.pay_tray` -/

section LaunchRack

abbrev tread : Hy ℝ := (Q 509200000)⁻¹
abbrev depth : Hy ℝ := hnatToReal courses * tread / 2
abbrev countR (G : Scale) : G.R := res G (hnatToReal height)

theorem cast_courses : hnatToReal courses = hnatToReal height - 1 := by
  have h := congrArg hnatToReal count
  rw [real_add_nat, real_one_nat] at h
  linarith

instance instNonemptyLevel : Nonempty Level := by
  have h : (0 : Hy ℕ) < courses + 1 := by rw [count]; exact qn_pos 509400000
  obtain ⟨i, _⟩ := hFin_of_lt h
  exact ⟨i⟩

instance instNonemptyJog : Nonempty Jog := by
  obtain ⟨i, _⟩ := hFin_of_lt (qn_pos 509050000)
  exact ⟨i⟩

instance instNonemptyThrow : Nonempty Throw := by
  obtain ⟨i, _⟩ := hFin_of_lt (qn_pos 509600000)
  exact ⟨i⟩

instance instNonemptyRain : Nonempty Rain :=
  ⟨ipair (Classical.choice instNonemptyThrow) (ipair (Classical.choice instNonemptyLevel) (Classical.choice instNonemptyJog))⟩

instance instHFiniteThrow : HFinite Throw := finite_fin _
instance instHFiniteLevel : HFinite Level := finite_fin _
instance instHFiniteJog : HFinite Jog := finite_fin _
instance instHFiniteRain : HFinite Rain := rain_finite

theorem small_level (G : Scale) [PlayerDials.Deep G] : G.Small Level :=
  small_hFin (by rw [count]; exact q_mod_deep (by omega))

theorem small_jog (G : Scale) [PlayerDials.Deep G] : G.Small Jog :=
  small_hFin (q_mod_deep (by omega))

theorem small_throw (G : Scale) [PlayerDials.Deep G] : G.Small Throw :=
  small_hFin (q_mod_deep (by omega))

private theorem small_prod_L {G : Scale} {A B : Obj.{0}} (sa : G.Small A) (sb : G.Small B) :
    G.Small (ProdObj A B) := by
  have _ : HFinite A := ⟨sa.1⟩
  have _ : HFinite B := ⟨sb.1⟩
  refine ⟨(instHFiniteProd A B).out, ?_⟩
  change G.Mod (hnatToReal (hcard (ProdObj A B)))
  rw [card_prod, real_mul_nat]
  exact mod_mul sa.2 sb.2

theorem small_rain (G : Scale) [PlayerDials.Deep G] : G.Small Rain :=
  small_prod_L (small_throw G) (small_prod_L (small_level G) (small_jog G))

instance instTestableLevel : Testable Level :=
  let _ : PlayerDials.Deep ledgerD := ⟨ErXtrClean.XTR.Lab.scale_moderate ledgerD⟩
  small_testable (small_level ledgerD)

instance instTestableJog : Testable Jog :=
  let _ : PlayerDials.Deep ledgerD := ⟨ErXtrClean.XTR.Lab.scale_moderate ledgerD⟩
  small_testable (small_jog ledgerD)

instance instTestableThrow : Testable Throw :=
  let _ : PlayerDials.Deep ledgerD := ⟨ErXtrClean.XTR.Lab.scale_moderate ledgerD⟩
  small_testable (small_throw ledgerD)

instance instTestableRain : Testable Rain :=
  testable_prod instTestableThrow (testable_prod instTestableLevel instTestableJog)

instance instTestableSamples (T : Obj.{0}) [Testable T] : Testable (Samples T) :=
  testable_prod ‹Testable T› instTestableRain

instance instNonemptySamples (T : Obj.{0}) [Nonempty T] : Nonempty (Samples T) :=
  ⟨ipair (Classical.choice ‹Nonempty T›) (Classical.choice instNonemptyRain)⟩

theorem locTier_mod_deep (G : Scale) [PlayerDials.Deep G] : G.Mod locTier.v :=
  mod_of_scale_le PlayerDials.Deep.high
    (mod_of_scale_le (ErXtrClean.XTR.Lab.qscale_order (i := 509999900) (j := 510000000) (by decide))
      (ErXtrClean.XTR.Lab.scale_moderate locTier))

theorem q_grow_rich {G : Scale} [PlayerDials.Deep G] {i : ℕ} (h : i ≤ 509999900) :
    W1.Grow (rich G).val (Q i) 1 := by
  have hp_mod : G.Mod locTier.v := locTier_mod_deep G
  have h1 : W1.Grow locTier.v (Q i) 1 := q_mod_of_le (hj := by decide) h
  have h2 : W1.Grow (rich G).val locTier.v 1 := by
    have ha : G.Tiny (locTier.v - (rich G).val) := res_approx hp_mod
    have hlt : |locTier.v - (rich G).val| < 1 := by
      have h0 := ScaleExt.tiny_iff.mp ha 0; simpa only [pow_zero, inv_one] using h0
    have hle : |locTier.v| ≤ |(rich G).val| + 1 := by
      have h := abs_sub_abs_le_abs_sub locTier.v (rich G).val; linarith
    refine ⟨2, ?_⟩
    rw [abs_one, mul_one]
    have hm2 : (2 : Hy ℝ) ≤ max 2 |(rich G).val| := le_max_left _ _
    have hma : |(rich G).val| ≤ max 2 |(rich G).val| := le_max_right _ _
    nlinarith
  exact grow_changeBase h2 h1

theorem res_grow_rich {G : Scale} [PlayerDials.Deep G] {i : ℕ} (h : i ≤ 509999900) :
    W1.Grow (rich G).val (res G (Q i)).val 1 :=
  grow_res_of_mod_L (q_mod_deep (h.trans (by omega))) (q_grow_rich h)

theorem much_of_rich_L {G : Scale} [PlayerDials.Deep G] {i : ℕ} (h : i ≤ 509999900)
    {x y : Hy ℝ} (hm : W1.Much (rich G).val x y) : W1.Much (res G (Q i)).val x y :=
  fun hk => hm (ErXtrClean.XTR.Lab.change_growth (res_grow_rich h) hk)

theorem much_add_res_L {G : Scale} {p x y : G.R}
    (hx : W1.Much p.val x.val 1) (hy : W1.Much p.val y.val 1) :
    W1.Much p.val (x + y).val 1 := by
  have hxy : res G (x.val + y.val) = x + y :=
    (res_add_of_mod (mod_mem x.property) (mod_mem y.property)).trans (congrArg₂ (· + ·) (res_val x) (res_val y))
  rw [← hxy]
  exact much_res_val_L (mod_add (mod_mem x.property) (mod_mem y.property)) (much_add hx hy)

theorem much_sub_res_L {G : Scale} {p x y : G.R}
    (hx : W1.Much p.val x.val 1) (hy : W1.Much p.val y.val 1) :
    W1.Much p.val (x - y).val 1 := by
  have hxy : res G (x.val - y.val) = x - y :=
    (res_sub_of_mod (mod_mem x.property) (mod_mem y.property)).trans (congrArg₂ (· - ·) (res_val x) (res_val y))
  rw [← hxy]
  exact much_res_val_L (mod_sub (mod_mem x.property) (mod_mem y.property))
    (by rw [sub_eq_add_neg]; exact much_add hx (much_neg hy))

theorem much_mul_res_grow_L {G : Scale} {p x y : G.R}
    (hx : W1.Much p.val x.val 1) (hy : W1.Grow p.val y.val 1) :
    W1.Much p.val (x * y).val 1 := by
  have hxy : res G (x.val * y.val) = x * y :=
    (res_mul_of_mod (mod_mem x.property) (mod_mem y.property)).trans (congrArg₂ (· * ·) (res_val x) (res_val y))
  rw [← hxy]
  exact much_res_val_L (mod_mul (mod_mem x.property) (mod_mem y.property)) (much_mul_grow hx hy)

theorem q_inv_mod_deep (G : Scale) [PlayerDials.Deep G] (i : ℕ) : G.Mod (Q i)⁻¹ := by
  refine mod_of_abs_le (mod_one G) ?_
  have h2 := q_ge_two i
  have hpos : (0 : Hy ℝ) < Q i := lt_of_lt_of_le (by norm_num) h2
  rw [abs_of_pos (inv_pos.mpr hpos), abs_one]
  exact inv_le_one_of_one_le₀ (by linarith)

def bins (G : Scale) [PlayerDials.Deep G] : Bins G where
  n := courses
  k := breadth
  a := -depth
  h := tread
  mn := by rw [cast_courses]; exact mod_sub (q_mod_deep (by omega)) (mod_one G)
  mk' := q_mod_deep (by omega)
  ma := by
    unfold depth
    rw [cast_courses, div_eq_mul_inv]
    exact mod_neg (mod_mul (mod_mul (mod_sub (q_mod_deep (by omega)) (mod_one G)) (q_inv_mod_deep G 509200000))
      (mod_of_abs_le (mod_one G) (by norm_num)))
  mh := q_inv_mod_deep G 509200000
  pos := qn_pos 509600000
  nn := inv_nonneg.mpr (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).le

theorem right_edge (G : Scale) [PlayerDials.Deep G] : (bins G).b = depth := by
  simp only [Bins.b, bins, depth]; ring

theorem bins_ht (G : Scale) [PlayerDials.Deep G] : (bins G).ht = res G tread := rfl
theorem bins_err (G : Scale) [PlayerDials.Deep G] : (bins G).err = res G (tread / hnatToReal breadth) := rfl

theorem countR_pos (G : Scale) [PlayerDials.Deep G] : (0 : G.R) < countR G := by
  have h2 : (2 : G.R) ≤ countR G := by
    rw [show (2 : G.R) = res G 2 from by rw [show (2 : Hy ℝ) = 1 + 1 by norm_num, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring]
    exact res_mono (mod_two G) (q_mod_deep (by omega)) (q_ge_two 509400000)
  linarith

theorem countR_ne_zero (G : Scale) [PlayerDials.Deep G] : countR G ≠ 0 := (countR_pos G).ne'

private theorem approx_ravg_ipair {G : Scale} {I J : Obj.{0}} [HFinite J] [Nonempty J]
    {f : ProdObj I J → G.R} (hf : ∃ u, Approx f u) :
    ∃ w, Approx (fun i : I => ErXtrClean.ravg (fun j : J => f (ipair i j))) w := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := internalComp ⟨u, rfl⟩ (StackOps.internal_ipair in_left in_right)
  exact approx_ravg_of_pair (f := fun i j => f (ipair i j))
    ⟨v, fun p => by rw [← congrFun hv p]; exact hu (ipair (left p) (right p))⟩

private theorem ravg_prod_ipair {G : Scale} {I J : Obj.{0}} [HFinite I] [Nonempty I]
    [HFinite J] [Nonempty J] {f : ProdObj I J → G.R} (hf : ∃ u, Approx f u) :
    ErXtrClean.ravg f = ErXtrClean.ravg (fun i : I => ErXtrClean.ravg (fun j : J => f (ipair i j))) := by
  have hfinP : HFinite (ProdObj I J) := finite_prod
  have hneP : Nonempty (ProdObj I J) := ⟨ipair (Classical.choice ‹_›) (Classical.choice ‹_›)⟩
  obtain ⟨φ, hφ⟩ := StackOps.internal_ipair (P := ProdObj I J) in_left in_right
  have hinj : Function.Injective (ieval φ) := by
    intro p q hpq
    have h1 : left p = left q := by
      have := congrArg ifst hpq
      rwa [← congrFun hφ p, ← congrFun hφ q, ifst_ipair, ifst_ipair] at this
    have h2 : right p = right q := by
      have := congrArg isnd hpq
      rwa [← congrFun hφ p, ← congrFun hφ q, isnd_ipair, isnd_ipair] at this
    rw [← prod_eta p, ← prod_eta q, h1, h2]
  have hbij : Function.Bijective (ieval φ) := ⟨hinj, internal_surjective_of_injective φ hinj⟩
  obtain ⟨u, hu⟩ := hf
  have hcomp : ∃ v, Approx (fun p : ProdObj I J => f (ieval φ p)) v :=
    ⟨icomp u φ, fun p => by rw [compEval]; exact hu (ieval φ p)⟩
  rw [← ravg_reindex φ hbij ⟨u, hu⟩, ravg_prod hcomp]
  refine congrArg ErXtrClean.ravg (funext fun i => congrArg ErXtrClean.ravg (funext fun j => ?_))
  rw [← congrFun hφ (zip i j), left_zip, right_zip]

private theorem pay_level_jog {G : Scale} [PlayerDials.Deep G]
    (g : ProdObj Level Jog → G.R) (hg : ∃ u, Approx g u) :
    countR G * ErXtrClean.ravg g =
      hsum (I := Level) (fun j : Level => ErXtrClean.ravg (fun k : Jog => g (ipair j k))) := by
  rw [ravg_prod_ipair (I := Level) (J := Jog) hg]
  obtain ⟨u, hu⟩ := approx_ravg_ipair (I := Level) (J := Jog) hg
  have hsum_eq := hsum_eq_card_mul_ravg (small_level G) hu
  have hcard_L : res G (hnatToReal (hcard Level)) = countR G := by rw [card_fin, count]
  rw [hcard_L] at hsum_eq
  exact hsum_eq.symm

private theorem pay_rain {G : Scale} [PlayerDials.Deep G]
    (g : Rain → G.R) (hg : ∃ u, Approx g u) :
    countR G * ErXtrClean.ravg g =
      ErXtrClean.ravg (fun i : Throw =>
        hsum (I := Level) (fun j : Level => ErXtrClean.ravg (fun k : Jog => g (ipair i (ipair j k))))) := by
  let _ : Nonempty (ProdObj Level Jog) := ⟨ipair (Classical.choice instNonemptyLevel) (Classical.choice instNonemptyJog)⟩
  let _ : HFinite (ProdObj Level Jog) := finite_prod
  have h2 := ravg_prod_ipair (I := Throw) (J := ProdObj Level Jog) hg
  have happrox_i := approx_ravg_ipair (I := Throw) (J := ProdObj Level Jog) hg
  have hstep (i : Throw) :
      countR G * ErXtrClean.ravg (I := ProdObj Level Jog) (fun p => g (ipair i p)) =
      hsum (I := Level) (fun j : Level => ErXtrClean.ravg (I := Jog) (fun k => g (ipair i (ipair j k)))) := by
    have hfi : ∃ u, Approx (I := ProdObj Level Jog) (fun p => g (ipair i p)) u := by
      obtain ⟨u, hu⟩ := hg
      obtain ⟨v, hv⟩ := internalComp ⟨u, rfl⟩ (StackOps.internal_ipair (internalConst (ProdObj Level Jog) i) (internalId _))
      exact ⟨v, fun p => by rw [← congrFun hv p]; exact hu (ipair i p)⟩
    exact pay_level_jog (fun p => g (ipair i p)) hfi
  rw [h2, ← ravg_mul (I := Throw) (countR G) happrox_i]
  exact congrArg (ErXtrClean.ravg (I := Throw)) (funext hstep)

theorem pay_layers {G : Scale} [PlayerDials.Deep G] {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    (f : Samples T → G.R) (hf : ∃ u, Approx f u) :
    countR G * ErXtrClean.ravg f =
      ErXtrClean.ravg (fun t : T => ErXtrClean.ravg (fun i : Throw =>
        hsum (I := Level) (fun j : Level => ErXtrClean.ravg (fun k : Jog => f (ipair t (ipair i (ipair j k))))))) := by
  have h1 := ravg_prod_ipair (I := T) (J := Rain) hf
  have happrox_t := approx_ravg_ipair (I := T) (J := Rain) hf
  have hinner (t : T) :
      countR G * ErXtrClean.ravg (I := Rain) (fun r => f (ipair t r)) =
      ErXtrClean.ravg (I := Throw) (fun i => hsum (I := Level) (fun j =>
        ErXtrClean.ravg (I := Jog) (fun k => f (ipair t (ipair i (ipair j k)))))) := by
    have hft : ∃ u, Approx (I := Rain) (fun r => f (ipair t r)) u := by
      obtain ⟨u, hu⟩ := hf
      obtain ⟨v, hv⟩ := internalComp ⟨u, rfl⟩ (StackOps.internal_ipair (internalConst Rain t) (internalId Rain))
      exact ⟨v, fun r => by rw [← congrFun hv r]; exact hu (ipair t r)⟩
    exact pay_rain (fun r => f (ipair t r)) hft
  rw [h1, ← ravg_mul (I := T) (countR G) happrox_t]
  exact congrArg (ErXtrClean.ravg (I := T)) (funext hinner)

abbrev At {G : Scale} {T : Obj.{0}} (f : T → Throw → Level → Jog → G.R) (w : Samples T) : G.R :=
  f (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w))) (isnd (isnd (isnd w)))

theorem pay_at {G : Scale} [PlayerDials.Deep G] {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    (f : T → Throw → Level → Jog → G.R) (hf : ∃ u, Approx (At f) u) :
    countR G * ErXtrClean.ravg (At f) =
      ErXtrClean.ravg (fun t => ErXtrClean.ravg (fun i => hsum (I := Level) (fun j => ErXtrClean.ravg (f t i j)))) := by
  rw [pay_layers (At f) hf]
  simp only [At, ifst_ipair, isnd_ipair]

namespace Stock
variable {G : Scale} [PlayerDials.Deep G] {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C]
variable {T : Obj.{0}} [HFinite T] [Testable T] [Nonempty T] {V : C.Obj} {pos : 0 < V.dim}
variable (z : Stock T pos)

abbrev part (t : T) (i : Throw) (j : Level) : Sector V :=
  (bins G).part i (z.X full t) j

abbrev piece (w : Samples T) : Sector V :=
  z.part (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w)))

private theorem internal_nat_eq_L {I : Obj.{0}} {a b : I → Hy ℕ}
    (ha : IsInternal (A := I) (B := fixed ℕ) a) (hb : IsInternal (A := I) (B := fixed ℕ) b) :
    ∃ u : Arr I (fixed Prop), ∀ i, Truth (ieval u i) ↔ a i = b i := by
  obtain ⟨u, hu⟩ := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℕ => x = y) ha hb
  refine ⟨u, fun i => ?_⟩
  rw [← congrFun hu i]
  obtain ⟨j, fa, fb, h1, h2⟩ := hy_pair_germ (a i) (b i)
  rw [← h1, ← h2]
  rw [hyMap₂_germ]
  have htr : Truth (germ j (fun k => fa k = fb k)) ↔ ∀ᶠ k in base j, fa k = fb k := by
    have h1' : Truth (germ j (fun k => fa k = fb k)) ↔
        germ j (fun k => fa k = fb k) = germ j (fun _ => True) := by
      unfold Truth; rw [germ_const j True]
      exact ⟨fun h => (germEquiv Prop).injective (Subtype.ext h),
        fun h => congrArg Subtype.val (congrArg (germEquiv Prop) h)⟩
    rw [h1', germ_eq]
    exact ⟨fun h => h.mono fun _ hs => of_eq_true hs, fun h => h.mono fun _ hs => eq_true hs⟩
  rw [htr]; exact germ_eq.symm

theorem legal_post_param {Q : Probe} {t : Q → T} {i : Q → Throw} {k : Q → Hy ℕ}
    (ht : IsInternal (A := Q.obj) t) (hi : IsInternal (A := Q.obj) i)
    (hk : IsInternal (A := Q.obj) (B := fixed ℕ) k) :
    C.zoneSpace.plot (I := Q) (fun q => Law.code ((bins G).post (i q) (z.X full (t q)) (k q)).zone) := by
  have hle := DpConstruct.internal_nat_le hk (internalConst Q.obj (B := fixed ℕ) courses)
  have h0 := internal_nat_eq_L hk (internalConst Q.obj (B := fixed ℕ) 0)
  have hkm1 : IsInternal (A := Q.obj) (B := fixed ℕ) (fun q => k q - 1) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a - b) hk (internalConst Q.obj (B := fixed ℕ) 1)
  have hline_int : IsInternal (A := Q.obj) (B := fixed ℝ) (fun q => (bins G).line (i q) (k q - 1)) :=
    (bins G).line_internal_param hi hkm1
  obtain ⟨ut, hut⟩ := ht
  let ut' : Arr Q.obj (room T pos).Ω := ut
  let t' : Q → (room T pos).Ω := t
  have hut' : ∀ q, t' q = ieval ut' q := fun q => congrFun hut q
  have hcut_fam : LegalFam (I := Q.obj) (fun q => ((z.X full (t' q)).cut ((bins G).line (i q) (k q - 1))).zone) := by
    intro P v
    have hline_v : IsInternal (A := P.obj) (B := fixed ℝ) (fun p => (bins G).line (i (ieval v p)) (k (ieval v p) - 1)) :=
      internalComp hline_int ⟨v, rfl⟩
    have hcut := ((z.X full).legal Q ut').1 P v (fun p => (bins G).line (i (ieval v p)) (k (ieval v p) - 1)) hline_v
    have heq : (fun p => Law.code (((z.X full).val (t' (ieval v p))).cut ((bins G).line (i (ieval v p)) (k (ieval v p) - 1))).zone) =
        fun p => Law.code (((z.X full).val (ieval ut' (ieval v p))).cut ((bins G).line (i (ieval v p)) (k (ieval v p) - 1))).zone :=
      funext fun p => by rw [hut' (ieval v p)]
    rw [heq]; exact hcut
  have hite := legalFam_ite_sub h0 (legalFam_const_sub (⊤ : V.Sub))
    (legalFam_ite_sub hle hcut_fam (legalFam_const_sub (⊥ : V.Sub)))
  have hres := hite Q (iid Q.obj)
  convert hres using 1; funext q; dsimp only
  rw [idEval Q.obj q]; unfold Bins.post
  by_cases h1 : k q = 0
  · simp only [h1, ↓reduceIte]
    rfl
  · by_cases h2 : k q ≤ courses
    · simp only [h1, h2, ↓reduceIte, bins, t']
      rfl
    · simp only [h1, h2, ↓reduceIte, bins]
      rfl

theorem legal_piece_lo : LegalFam (I := Samples T) (fun w => (z.piece w).lo.zone) := fun Q u => by
  have ht : IsInternal (A := Q.obj) (fun q => ifst (ieval u q)) :=
    internalComp (StackOps.internal_ifst _ _) ⟨u, rfl⟩
  have hi : IsInternal (A := Q.obj) (fun q => ifst (isnd (ieval u q))) :=
    internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) ⟨u, rfl⟩)
  have hk : IsInternal (A := Q.obj) (B := fixed ℕ) (fun q => hval (ifst (isnd (isnd (ieval u q)))) + 1) :=
    ErXtrClean.XTR.Scan.binaryInternal (fun a b : ℕ => a + b)
      (internalComp (hval_internal (courses + 1)) (internalComp (StackOps.internal_ifst _ _)
        (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) ⟨u, rfl⟩))))
      (internalConst Q.obj (B := fixed ℕ) 1)
  exact z.legal_post_param ht hi hk

theorem legal_piece_hi : LegalFam (I := Samples T) (fun w => (z.piece w).hi.zone) := fun Q u => by
  have ht : IsInternal (A := Q.obj) (fun q => ifst (ieval u q)) :=
    internalComp (StackOps.internal_ifst _ _) ⟨u, rfl⟩
  have hi : IsInternal (A := Q.obj) (fun q => ifst (isnd (ieval u q))) :=
    internalComp (StackOps.internal_ifst _ _) (internalComp (StackOps.internal_isnd _ _) ⟨u, rfl⟩)
  have hk : IsInternal (A := Q.obj) (B := fixed ℕ) (fun q => hval (ifst (isnd (isnd (ieval u q))))) :=
    internalComp (hval_internal (courses + 1)) (internalComp (StackOps.internal_ifst _ _)
      (internalComp (StackOps.internal_isnd _ _) (internalComp (StackOps.internal_isnd _ _) ⟨u, rfl⟩)))
  exact z.legal_post_param ht hi hk

theorem capacity : countR G * ErXtrClean.ravg (fun w : Samples T => (z.piece w).obj.dim) = V.dim := by
  have happ : ∃ u, Approx (At (fun t i j (_ : Jog) => (z.part t i j).obj.dim)) u := by
    have hlo := legalSubVal_dim (testable_prod ‹Testable T› instTestableRain) z.legal_piece_lo
    have hhi := legalSubVal_dim (testable_prod ‹Testable T› instTestableRain) z.legal_piece_hi
    obtain ⟨u, hu⟩ := approx_sub hhi hlo
    exact ⟨u, fun w => by
      have hw := hu w; dsimp only at hw ⊢
      have heq : (z.piece w).obj.dim = (z.piece w).hi.dim - (z.piece w).lo.dim := SectorOps.dim_obj _
      change G.EqMod (ieval u w) (z.piece w).obj.dim.val
      rwa [heq]⟩
  refine (pay_at (fun t i j _ => (z.part t i j).obj.dim) happ).trans ?_
  have hrow (t : T) (i : Throw) :
      hsum (I := Level) (fun j => ErXtrClean.ravg (fun _ : Jog => (z.part t i j).obj.dim)) = V.dim := by
    simp only [ErXtrClean.ravg_const]
    exact ((bins G).slices i (z.X full t)).dim (bins G).mn1
  simp_rw [hrow, ErXtrClean.ravg_const]

def tray : Tray (room (Samples T) pos) where
  box := z.piece
  legal_lo := z.legal_piece_lo
  legal_hi := z.legal_piece_hi
  pos := by
    have hcap := z.capacity
    have hcp := countR_pos G
    have hne : countR G ≠ 0 := hcp.ne'
    have hval : ErXtrClean.ravg (I := Samples T) (fun w : Samples T => (z.piece w).obj.dim) = V.dim / countR G := by
      rw [eq_div_iff hne, mul_comm]; exact hcap
    change 0 < ErXtrClean.ravg (I := Samples T) (fun w : Samples T => (z.piece w).obj.dim)
    rw [hval]
    exact div_pos pos hcp

theorem share : z.tray.share = (countR G)⁻¹ := by
  unfold Tray.share
  rw [room_mass pos]
  change ErXtrClean.ravg (fun w => (z.piece w).obj.dim) / V.dim = (countR G)⁻¹
  rw [div_eq_iff pos.ne', ← z.capacity, inv_mul_cancel_left₀ (countR_ne_zero G)]

theorem pay_room (f : T → Throw → Level → Jog → G.R) (hf : ∃ u, Approx (At f) u) :
    countR G * (room (Samples T) pos).mean (At f) =
      (room T pos).mean (fun t => ErXtrClean.ravg (fun i => hsum (I := Level) (fun j => ErXtrClean.ravg (f t i j)))) := by
  unfold Lab.mean
  rw [room_mass pos, room_mass pos, ← mul_div_assoc]
  exact congrArg (· / V.dim) (pay_at f hf)

theorem pay_tray (f : T → Throw → Level → Jog → G.R) (hf : ∃ u, Approx (At f) u) :
    z.tray.lab.mean (At f) =
      (room T pos).mean (fun t => ErXtrClean.ravg (fun i => hsum (I := Level) (fun j => ErXtrClean.ravg (f t i j)))) := by
  have h := z.tray.rebase (At f)
  rw [z.share] at h
  refine Eq.trans ?_ (pay_room (pos := pos) f hf)
  rw [← h, mul_inv_cancel_left₀ (countR_ne_zero G)]

theorem pay_tray_const (f : T → Throw → Level → G.R) (hf : ∃ u, Approx (At (fun t i j _ => f t i j)) u) :
    z.tray.lab.mean (At (fun t i j _ => f t i j)) =
      (room T pos).mean (fun t => ErXtrClean.ravg (fun i => hsum (I := Level) (f t i))) := by
  rw [z.pay_tray (fun t i j _ => f t i j) hf]
  simp only [ErXtrClean.ravg_const]

/-! ## 5. `Launch/Bounce`: `bounce`, `loss`, `cast`, `trim` -/

def bounce (U : (room T pos).Ray) : z.tray.lab.Ray :=
  z.tray.see ⟨fun w => U (ifst (A := (room T pos).Ω) (B := Rain) w), fun Q u => by
    let u' : Arr Q.obj (ProdObj (room T pos).Ω Rain) := u
    obtain ⟨uf, huf⟩ := internalComp (StackOps.internal_ifst (room T pos).Ω Rain) ⟨u', rfl⟩
    obtain ⟨hp, sg, hsg_int, hsg_gr⟩ := U.legal Q uf
    have heq (q : Q) : ifst (A := (room T pos).Ω) (B := Rain) (ieval u' q) = ieval uf q := congrFun huf q
    refine ⟨fun P v t ht => ?_, sg, hsg_int, fun q => by
      change R12EngineLift.Grained (U (ifst (A := (room T pos).Ω) (B := Rain) (ieval u' q))).cut (sg q)
      rw [heq q]; exact hsg_gr q⟩
    have h1 := hp P v t ht
    have hfe : (fun p => Law.code ((U (ifst (A := (room T pos).Ω) (B := Rain) (ieval u' (ieval v p)))).cut (t p)).zone) =
        fun p => Law.code ((U (ieval uf (ieval v p))).cut (t p)).zone :=
      funext fun p => by rw [heq (ieval v p)]
    change C.zoneSpace.plot (fun p => Law.code ((U (ifst (A := (room T pos).Ω) (B := Rain) (ieval u' (ieval v p)))).cut (t p)).zone)
    rw [hfe]; exact h1⟩

theorem legal_bounce {I : Obj.{0}} {F : I → (room T pos).Ray} (hF : LegalRayFam F) :
    LegalRayFam (E := z.tray.lab) (fun i => z.bounce (F i)) := by
  intro Q v w hv hw
  let w' : Q → Samples T := w
  have hw_ifst : IsInternal (A := Q.obj) (B := (room T pos).Ω) (fun q => ifst (A := (room T pos).Ω) (B := Rain) (w' q)) :=
    internalComp (StackOps.internal_ifst (room T pos).Ω Rain) hw
  obtain ⟨hplot, sg, hsg_int, hsg_gr⟩ := hF Q v (fun q => ifst (A := (room T pos).Ω) (B := Rain) (w' q)) hv hw_ifst
  obtain ⟨uw, huw⟩ := hw
  let uw' : Arr Q.obj (Samples T) := uw
  have huw' : ∀ q, w' q = ieval uw' q := fun q => congrFun huw q
  refine ⟨fun P u t ht => ?_, sg, hsg_int, fun q => ?_⟩
  · obtain ⟨wArr, hwArr⟩ := internalComp ⟨uw', rfl⟩ ⟨u, rfl⟩
    have hwire : Plot (I := P) (fun _ => V.wire) := (room (Samples T) pos).legal_wire P wArr
    have hX := hplot P u t ht
    have hhi : C.zoneSpace.plot (I := P) (fun p => Law.code (z.piece (w' (ieval u p))).hi.zone) := by
      have h1 := z.legal_piece_hi P wArr
      convert h1 using 1; funext p; dsimp only; rw [← congrFun hwArr p, ← huw' (ieval u p)]
    have hlo : C.zoneSpace.plot (I := P) (fun p => Law.code (z.piece (w' (ieval u p))).lo.zone) := by
      have h1 := z.legal_piece_lo P wArr
      convert h1 using 1; funext p; dsimp only; rw [← congrFun hwArr p, ← huw' (ieval u p)]
    have hprod := EnginePlot.Coherent.legal_prod hwire hwire
    have hfst := EnginePlot.Coherent.legal_fst hwire hwire
    have hsnd := EnginePlot.Coherent.legal_snd hwire hwire
    have hsub := EnginePlot.Coherent.legal_hsub hprod hwire hfst hsnd
    have hadd := EnginePlot.Coherent.legal_hadd hprod hwire hfst hsnd
    have hp1 := C.legal_prodZone _ _ _ _ hwire hwire hX hhi
    have hc1 := C.legal_cutZone _ _ _ _ hprod hwire hp1 hsub
    have hinf := C.legal_imageZone _ _ _ _ hprod hwire hc1 hfst
    have hp2 := C.legal_prodZone _ _ _ _ hwire hwire hinf hlo
    exact C.legal_imageZone _ _ _ _ hprod hwire hp2 hadd
  · let sq : Sector V := z.piece (w' q)
    let Fq : Flag V := F (v q) (ifst (A := (room T pos).Ω) (B := Rain) (w' q))
    have hgrq : R12EngineLift.Grained Fq.cut (sg q) := hsg_gr q
    exact ⟨fun h => SectorOps.down_mono sq (hgrq.le h),
      fun h => by
        change SectorOps.down sq (Fq.cut _) = ⊤
        rw [hgrq.full h]
        apply SectorOps.up_injective sq
        rw [SectorOps.up_down, top_inf_eq, sup_eq_left.mpr sq.le]; rfl,
      fun h => by
        change SectorOps.down sq (Fq.cut _) = ⊥
        rw [hgrq.empty h]
        apply SectorOps.up_injective sq
        rw [SectorOps.up_down, bot_inf_eq, bot_sup_eq]; rfl⟩

theorem bounce_zero : z.bounce 0 = 0 := by
  apply Ray.ext; intro w; exact sectorSee_zero (z.piece w)

theorem bounce_smoke (U : (room T pos).Ray) (b : Hy ℝ) :
    smoke (z.bounce U) b ≤ smoke U b := by
  let U' : T → Flag V := U.val
  have happ : ∃ u, Approx (I := Samples T) (At (fun t i j (_ : Jog) => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b))) u :=
    ray_excess_approx (z.bounce U) (res G b)
  have heq : smoke (z.bounce U) b =
      (room T pos).mean (fun t => ErXtrClean.ravg (fun i =>
        hsum (I := Level) (fun j => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b)))) :=
    z.pay_tray_const (fun t i j => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b)) happ
  rw [heq]
  unfold smoke Lab.mean
  rw [room_mass pos]
  change ErXtrClean.ravg (I := T) (fun t : T => ErXtrClean.ravg (fun i : Throw =>
      hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b)))) / V.dim ≤
    ErXtrClean.ravg (I := T) (fun t : T => (U' t).excess (flagZero V) (res G b)) / V.dim
  refine div_le_div_of_nonneg_right ?_ pos.le
  have hL_app : ∃ u, Approx (I := T) (fun t : T => ErXtrClean.ravg (fun i : Throw =>
      hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b)))) u := by
    have h3 : ∃ u, Approx (I := ProdObj (ProdObj T Throw) Level) (fun p =>
        (sectorSee (z.part (left (left p)) (right (left p)) (right p)) (U' (left (left p)))).excess
          (flagZero (z.part (left (left p)) (right (left p)) (right p)).obj) (res G b)) u := by
      obtain ⟨u0, hu0⟩ := happ
      let k0 : Jog := Classical.choice instNonemptyJog
      obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
        (StackOps.internal_ipair (internalComp in_left in_left)
          (StackOps.internal_ipair (internalComp in_right in_left) (StackOps.internal_ipair in_right (internalConst _ k0))))
      exact ⟨v, fun p => by
        rw [← congrFun hv p]
        have hw := hu0 (ipair (left (left p)) (ipair (right (left p)) (ipair (right p) k0)))
        unfold At at hw
        rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair] at hw
        exact hw⟩
    obtain ⟨u4, hu4⟩ := approx_hsum (small_level G) h3
    exact approx_ravg_of_pair (I := T) (Ω := Throw) (f := fun t i => hsum (I := Level) (fun j =>
      (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b))) ⟨u4, fun p => by
      have hp := hu4 p; dsimp only at hp ⊢
      have hq : (fun j : Level => (sectorSee (z.part (left (left (zip p j))) (right (left (zip p j))) (right (zip p j)))
          (U' (left (left (zip p j))))).excess (flagZero (z.part (left (left (zip p j))) (right (left (zip p j))) (right (zip p j))).obj) (res G b)) =
        fun j : Level => (sectorSee (z.part (left p) (right p) j) (U' (left p))).excess (flagZero (z.part (left p) (right p) j).obj) (res G b) :=
        funext fun j => by rw [left_zip, right_zip]
      rwa [hq] at hp⟩
  have hU_app : ∃ u, Approx (I := T) (fun t : T => (U' t).excess (flagZero V) (res G b)) u :=
    ray_excess_approx U (res G b)
  refine ravg_mono (I := T) hL_app hU_app fun t => ?_
  have ht_i : ∃ u, Approx (I := Throw) (fun i => hsum (I := Level) (fun j => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b))) u := by
    have ha_ij : ∃ u, Approx (I := ProdObj Throw Level) (fun p =>
        (sectorSee (z.part t (left p) (right p)) (U' t)).excess (flagZero (z.part t (left p) (right p)).obj) (res G b)) u := by
      obtain ⟨u0, hu0⟩ := happ
      let k0 : Jog := Classical.choice instNonemptyJog
      obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
        (StackOps.internal_ipair (internalConst _ t) (StackOps.internal_ipair in_left (StackOps.internal_ipair in_right (internalConst _ k0))))
      exact ⟨v, fun p => by
        rw [← congrFun hv p]
        have hw := hu0 (ipair t (ipair (left p) (ipair (right p) k0)))
        unfold At at hw
        rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair] at hw
        exact hw⟩
    obtain ⟨v, hv⟩ := approx_hsum (small_level G) ha_ij
    exact ⟨v, fun i => by
      have hi := hv i; dsimp only at hi ⊢
      have hq : (fun j : Level => (sectorSee (z.part t (left (zip i j)) (right (zip i j))) (U' t)).excess
          (flagZero (z.part t (left (zip i j)) (right (zip i j))).obj) (res G b)) =
        fun j : Level => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b) :=
        funext fun j => by rw [left_zip, right_zip]
      rwa [hq] at hi⟩
  refine (ravg_mono (I := Throw) ht_i (approx_const Throw ((U' t).excess (flagZero V) (res G b))) fun i => ?_).trans (by rw [ErXtrClean.ravg_const])
  let Xt : Flag V := z.X full t
  have hx := ((bins G).slices i Xt).excess (bins G).mn1 (U' t) (flagZero V) (res G b)
  have hfn : (fun j : Level => (sectorSee (((bins G).slices i Xt).slice j) (U' t)).excess
      (sectorSee (((bins G).slices i Xt).slice j) (flagZero V)) (res G b)) =
    fun j : Level => (sectorSee (z.part t i j) (U' t)).excess (flagZero (z.part t i j).obj) (res G b) :=
    funext fun j => by rw [sectorSee_zero]
  change hsum (I := Level) (fun j : Level => (sectorSee (((bins G).slices i Xt).slice j) (U' t)).excess
      (sectorSee (((bins G).slices i Xt).slice j) (flagZero V)) (res G b)) ≤ (U' t).excess (flagZero V) (res G b) at hx
  rwa [hfn] at hx

def loss (U W : (room T pos).Ray) : G.R := U.d2 W - (z.bounce U).d2 (z.bounce W)

private theorem approx_bounce_sum_d2 (U W : (room T pos).Ray) :
    ∃ u, Approx (I := T) (fun t => ErXtrClean.ravg (fun i : Throw =>
      hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) (U t)).d (sectorSee (z.part t i j) (W t)) ^ 2))) u := by
  let U' : T → Flag V := U.val
  let W' : T → Flag V := W.val
  have happ : ∃ u, Approx (I := Samples T) (At (fun t i j (_ : Jog) => (sectorSee (z.part t i j) (U' t)).d (sectorSee (z.part t i j) (W' t)) ^ 2)) u :=
    z.tray.lab.ray_d2_approx (z.bounce U) (z.bounce W)
  have h3 : ∃ u, Approx (I := ProdObj (ProdObj T Throw) Level) (fun p =>
      (sectorSee (z.part (left (left p)) (right (left p)) (right p)) (U' (left (left p)))).d
        (sectorSee (z.part (left (left p)) (right (left p)) (right p)) (W' (left (left p)))) ^ 2) u := by
    obtain ⟨u0, hu0⟩ := happ
    let k0 : Jog := Classical.choice instNonemptyJog
    obtain ⟨v, hv⟩ := internalComp ⟨u0, rfl⟩
      (StackOps.internal_ipair (internalComp in_left in_left)
        (StackOps.internal_ipair (internalComp in_right in_left) (StackOps.internal_ipair in_right (internalConst _ k0))))
    exact ⟨v, fun p => by
      rw [← congrFun hv p]
      have hw := hu0 (ipair (left (left p)) (ipair (right (left p)) (ipair (right p) k0)))
      unfold At at hw
      rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair] at hw
      exact hw⟩
  obtain ⟨u4, hu4⟩ := approx_hsum (small_level G) h3
  exact approx_ravg_of_pair (I := T) (Ω := Throw) (f := fun t i => hsum (I := Level) (fun j =>
    (sectorSee (z.part t i j) (U' t)).d (sectorSee (z.part t i j) (W' t)) ^ 2)) ⟨u4, fun p => by
    have hp := hu4 p; dsimp only at hp ⊢
    have hq : (fun j : Level => (sectorSee (z.part (left (left (zip p j))) (right (left (zip p j))) (right (zip p j))) (U' (left (left (zip p j))))).d
        (sectorSee (z.part (left (left (zip p j))) (right (left (zip p j))) (right (zip p j))) (W' (left (left (zip p j))))) ^ 2) =
      fun j : Level => (sectorSee (z.part (left p) (right p) j) (U' (left p))).d (sectorSee (z.part (left p) (right p) j) (W' (left p))) ^ 2 :=
      funext fun j => by rw [left_zip, right_zip]
    rwa [hq] at hp⟩

private theorem approx_bins_loss (U W : (room T pos).Ray) :
    ∃ u, Approx (I := T) (fun t => (bins G).loss (U t) (W t) (z.X full t)) u := by
  have hd2_app : ∃ u, Approx (I := T) (fun t : T => (U t).d (W t) ^ 2) u := (room T pos).ray_d2_approx U W
  obtain ⟨u, hu⟩ := approx_sub hd2_app (z.approx_bounce_sum_d2 U W)
  refine ⟨u, fun t => ?_⟩
  have ht := hu t; dsimp only at ht ⊢
  let Ut : Flag V := U t
  let Wt : Flag V := W t
  let Xt : Flag V := z.X full t
  have heq : (bins G).loss Ut Wt Xt =
      Ut.d Wt ^ 2 - ErXtrClean.ravg (I := Throw) (fun i : Throw =>
        hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2)) := by
    unfold Bins.loss Slices.loss
    have hsum_i : ∃ v, Approx (I := Throw) (fun i =>
        hsum (I := Level) (fun j => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2)) v := by
      have happ : ∃ u, Approx (I := Samples T) (At (fun t i j (_ : Jog) => (sectorSee (z.part t i j) (U t)).d (sectorSee (z.part t i j) (W t)) ^ 2)) u :=
        z.tray.lab.ray_d2_approx (z.bounce U) (z.bounce W)
      obtain ⟨u0, hu0⟩ := happ
      let k0 : Jog := Classical.choice instNonemptyJog
      obtain ⟨v0, hv0⟩ := internalComp ⟨u0, rfl⟩
        (StackOps.internal_ipair (internalConst _ t) (StackOps.internal_ipair in_left (StackOps.internal_ipair in_right (internalConst _ k0))))
      have hpair : ∃ v, Approx (I := ProdObj Throw Level) (fun p =>
          (sectorSee (z.part t (left p) (right p)) Ut).d (sectorSee (z.part t (left p) (right p)) Wt) ^ 2) v :=
        ⟨v0, fun p => by
          rw [← congrFun hv0 p]
          have hw := hu0 (ipair t (ipair (left p) (ipair (right p) k0)))
          unfold At at hw
          rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair] at hw
          exact hw⟩
      obtain ⟨v1, hv1⟩ := approx_hsum (small_level G) hpair
      exact ⟨v1, fun i => by
        have hi := hv1 i; dsimp only at hi ⊢
        have hq : (fun j : Level => (sectorSee (z.part t (left (zip i j)) (right (zip i j))) Ut).d
            (sectorSee (z.part t (left (zip i j)) (right (zip i j))) Wt) ^ 2) =
          fun j : Level => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2 :=
          funext fun j => by rw [left_zip, right_zip]
        rwa [hq] at hi⟩
    change ErXtrClean.ravg (I := Throw) (fun i : Throw => Ut.d Wt ^ 2 -
      hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2)) = _
    rw [ravg_sub (I := Throw) (approx_const Throw _) hsum_i, ErXtrClean.ravg_const]
  exact heq ▸ ht

theorem loss_formula (U W : (room T pos).Ray) :
    z.loss U W = (room T pos).mean (fun t => (bins G).loss (U t) (W t) (z.X full t)) := by
  have h := z.pay_tray_const (fun t i j => (sectorSee (z.part t i j) (U t)).d (sectorSee (z.part t i j) (W t)) ^ 2)
    (z.tray.lab.ray_d2_approx (z.bounce U) (z.bounce W))
  change (z.bounce U).d2 (z.bounce W) = _ at h
  rw [loss, h]
  unfold Ray.d2 Lab.mean
  rw [room_mass pos]
  have hd2_app : ∃ u, Approx (I := T) (fun t : T => (U t).d (W t) ^ 2) u := (room T pos).ray_d2_approx U W
  change ErXtrClean.ravg (I := T) (fun t : T => (U t).d (W t) ^ 2) / V.dim -
      ErXtrClean.ravg (I := T) (fun t : T => ErXtrClean.ravg (fun i : Throw =>
        hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) (U t)).d (sectorSee (z.part t i j) (W t)) ^ 2))) / V.dim =
    ErXtrClean.ravg (I := T) (fun t : T => (bins G).loss (U t) (W t) (z.X full t)) / V.dim
  rw [← sub_div, ← ravg_sub (I := T) hd2_app (z.approx_bounce_sum_d2 U W)]
  refine congrArg (· / V.dim) (congrArg (ErXtrClean.ravg (I := T)) (funext fun t => ?_))
  let Ut : Flag V := U t
  let Wt : Flag V := W t
  let Xt : Flag V := z.X full t
  unfold Bins.loss Slices.loss
  have hsum_i : ∃ v, Approx (I := Throw) (fun i =>
      hsum (I := Level) (fun j => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2)) v := by
    have happ : ∃ u, Approx (I := Samples T) (At (fun t i j (_ : Jog) => (sectorSee (z.part t i j) (U t)).d (sectorSee (z.part t i j) (W t)) ^ 2)) u :=
      z.tray.lab.ray_d2_approx (z.bounce U) (z.bounce W)
    obtain ⟨u0, hu0⟩ := happ
    let k0 : Jog := Classical.choice instNonemptyJog
    obtain ⟨v0, hv0⟩ := internalComp ⟨u0, rfl⟩
      (StackOps.internal_ipair (internalConst _ t) (StackOps.internal_ipair in_left (StackOps.internal_ipair in_right (internalConst _ k0))))
    obtain ⟨v1, hv1⟩ := approx_hsum (small_level G) (f := fun p : ProdObj Throw Level =>
        (sectorSee (z.part t (left p) (right p)) Ut).d (sectorSee (z.part t (left p) (right p)) Wt) ^ 2)
      ⟨v0, fun p => by
        rw [← congrFun hv0 p]
        have hw := hu0 (ipair t (ipair (left p) (ipair (right p) k0)))
        unfold At at hw
        rw [ifst_ipair, isnd_ipair, ifst_ipair, isnd_ipair, ifst_ipair] at hw
        exact hw⟩
    exact ⟨v1, fun i => by
      have hi := hv1 i; dsimp only at hi ⊢
      have hq : (fun j : Level => (sectorSee (z.part t (left (zip i j)) (right (zip i j))) Ut).d
          (sectorSee (z.part t (left (zip i j)) (right (zip i j))) Wt) ^ 2) =
        fun j : Level => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2 :=
        funext fun j => by rw [left_zip, right_zip]
      rwa [hq] at hi⟩
  change Ut.d Wt ^ 2 - ErXtrClean.ravg (I := Throw) (fun i : Throw =>
      hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2)) =
    ErXtrClean.ravg (I := Throw) (fun i : Throw => Ut.d Wt ^ 2 -
      hsum (I := Level) (fun j : Level => (sectorSee (z.part t i j) Ut).d (sectorSee (z.part t i j) Wt) ^ 2))
  rw [ravg_sub (I := Throw) (approx_const Throw _) hsum_i, ErXtrClean.ravg_const]

theorem loss_nn (U W : (room T pos).Ray) : 0 ≤ z.loss U W := by
  rw [z.loss_formula]
  unfold Lab.mean
  rw [room_mass pos]
  exact div_nonneg (ravg_nonneg (I := T) (z.approx_bins_loss U W) fun t => (bins G).loss_nonneg _ _ _) pos.le

theorem bounce_d2 (U W : (room T pos).Ray) : (z.bounce U).d2 (z.bounce W) ≤ U.d2 W :=
  sub_nonneg.mp (z.loss_nn U W)

theorem bounce_near {p : G.R} {U W : (room T pos).Ray} (e : Ray.Near p U W) :
    Ray.Near p (z.bounce U) (z.bounce W) :=
  much_of_res_le_L (Ray.d2_nonneg _ _) (z.bounce_d2 U W) e

theorem loss_edge (U W X Y : (room T pos).Ray) :
    z.loss U W ≤ gap U W X Y + z.loss U X + z.loss W Y := by
  rw [gap_eq, z.loss_formula, z.loss_formula, z.loss_formula]
  unfold Lab.mean
  rw [room_mass pos]
  have ha_gap : ∃ u, Approx (I := T) (fun t : T => (U t).quadGap (W t) (X t) (Y t)) u := by
    unfold R12EngineLift.Flag.quadGap
    exact approx_sub (approx_sub (approx_add (approx_add (approx_add ((room T pos).ray_d2_approx U W) ((room T pos).ray_d2_approx W X))
      ((room T pos).ray_d2_approx X Y)) ((room T pos).ray_d2_approx Y U)) ((room T pos).ray_d2_approx U X)) ((room T pos).ray_d2_approx W Y)
  change ErXtrClean.ravg (I := T) (fun t : T => (bins G).loss (U t) (W t) (z.X full t)) / V.dim ≤
    ErXtrClean.ravg (I := T) (fun t : T => (U t).quadGap (W t) (X t) (Y t)) / V.dim +
      ErXtrClean.ravg (I := T) (fun t : T => (bins G).loss (U t) (X t) (z.X full t)) / V.dim +
      ErXtrClean.ravg (I := T) (fun t : T => (bins G).loss (W t) (Y t) (z.X full t)) / V.dim
  rw [← add_div, ← add_div, ← ravg_add (I := T) ha_gap (z.approx_bins_loss U X),
    ← ravg_add (I := T) (approx_add ha_gap (z.approx_bins_loss U X)) (z.approx_bins_loss W Y)]
  exact div_le_div_of_nonneg_right (ravg_mono (I := T) (z.approx_bins_loss U W)
    (approx_add (approx_add ha_gap (z.approx_bins_loss U X)) (z.approx_bins_loss W Y))
    fun t => (bins G).loss_edge _ _ _ _ _) pos.le

omit [PlayerDials.Deep G] in
private theorem flagD1_zero_le (F : Flag V) : flagD1 F (flagZero V) ≤ R12EngineLift.Flag.pairCuts F.cut F.cut + V.dim := by
  obtain ⟨Fr, cF, _, _⟩ := FrameMetric.flagFrame F (flagZero V)
  let c0 : Fr.Code (flagZero V) := Frame.Code.zero Fr
  rw [flagD1_code cF c0, cF.pair cF, ← Fr.sum_mass]
  have h0_zero (i : Fr.index) : c0.res i = 0 := res_zero G
  have h_abs_app : ∃ u, Approx (I := Fr.index) (fun i => |cF.res i - c0.res i| * Fr.mass i) u := by
    have h1 := frame_res_mul_mass_approx Fr (cF.sup c0).val (cF.sup c0).internal (cF.sup c0).mod
    have h2 := frame_res_mul_mass_approx Fr c0.val c0.internal c0.mod
    have h3 := frame_res_mul_mass_approx Fr (c0.sup cF).val (c0.sup cF).internal (c0.sup cF).mod
    have h4 := frame_res_mul_mass_approx Fr cF.val cF.internal cF.mod
    obtain ⟨u, hu⟩ := approx_add (approx_sub h1 h2) (approx_sub h3 h4)
    refine ⟨u, fun i => ?_⟩
    have hi := hu i; dsimp only at hi ⊢
    have heq : |cF.res i - c0.res i| * Fr.mass i =
        ((cF.sup c0).res i * Fr.mass i - c0.res i * Fr.mass i) +
        ((c0.sup cF).res i * Fr.mass i - cF.res i * Fr.mass i) := by
      have hm1 : (cF.sup c0).res i = max (cF.res i) (c0.res i) := by
        change res G (max (cF.val i) (c0.val i)) = max (res G (cF.val i)) (res G (c0.val i))
        rcases le_total (cF.val i) (c0.val i) with h | h
        · rw [max_eq_right h, max_eq_right (res_mono (cF.mod i) (c0.mod i) h)]
        · rw [max_eq_left h, max_eq_left (res_mono (c0.mod i) (cF.mod i) h)]
      have hm2 : (c0.sup cF).res i = max (c0.res i) (cF.res i) := by
        change res G (max (c0.val i) (cF.val i)) = max (res G (c0.val i)) (res G (cF.val i))
        rcases le_total (c0.val i) (cF.val i) with h | h
        · rw [max_eq_right h, max_eq_right (res_mono (c0.mod i) (cF.mod i) h)]
        · rw [max_eq_left h, max_eq_left (res_mono (cF.mod i) (c0.mod i) h)]
      rw [hm1, hm2, ← sub_mul, ← sub_mul, ← add_mul]; congr 1
      rcases le_total (cF.res i) (c0.res i) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h, max_eq_left h]; ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h, max_eq_right h]; ring
    rwa [heq]
  have h_sq_app : ∃ u, Approx (I := Fr.index) (fun i => (cF.res i * cF.res i) * Fr.mass i) u :=
    frame_code_pair_approx cF cF
  rw [← hsum_add Fr.small h_sq_app (frame_mass_approx Fr)]
  refine hsum_le Fr.small h_abs_app (approx_add h_sq_app (frame_mass_approx Fr)) fun i => ?_
  rw [h0_zero i, sub_zero]
  have h1 : |cF.res i| ≤ cF.res i * cF.res i + 1 := by
    rcases le_total 0 (cF.res i) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (cF.res i - 1)]
    · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (cF.res i + 1)]
  calc |cF.res i| * Fr.mass i
      ≤ (cF.res i * cF.res i + 1) * Fr.mass i := mul_le_mul_of_nonneg_right h1 (Fr.mass_nonneg i)
    _ = cF.res i * cF.res i * Fr.mass i + Fr.mass i := by ring

theorem bins_ht_pos (G : Scale) [PlayerDials.Deep G] : (0 : G.R) < (bins G).ht := by
  change (0 : G.R) < res G (Q 509200000)⁻¹
  have hgt : (0 : Hy ℝ) < (Q 509200000)⁻¹ := inv_pos.mpr (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000))
  have hne : res G (Q 509200000)⁻¹ ≠ 0 := by
    intro h0
    have ht : G.Tiny (Q 509200000)⁻¹ := by
      have ha := res_approx (q_inv_mod_deep G 509200000)
      rw [h0] at ha
      change G.Tiny ((Q 509200000)⁻¹ - 0) at ha
      rwa [sub_zero] at ha
    have hmul := tiny_mul_mod ht (q_mod_deep (G := G) (i := 509200000) (by omega))
    rw [inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne'] at hmul
    have hlt := ScaleExt.tiny_iff.mp hmul 0
    rw [pow_zero, inv_one, abs_one] at hlt
    exact lt_irrefl _ hlt
  exact lt_of_le_of_ne (bins G).ht_nn hne.symm

theorem res_spark_nn (G : Scale) [PlayerDials.Deep G] : (0 : G.R) ≤ res G spark := by
  rw [← res_zero]
  exact res_mono (mod_zero G) (q_mod_deep (by omega)) (le_trans (by norm_num) (q_ge_two 509300002))

private theorem loss_price_ravg_eq {G : Scale} {T : Obj.{0}} [HFinite T] [Nonempty T]
    (c e d : G.R) (hd : d ≠ 0) (f1 f2 f3 f4 f5 : T → G.R)
    (h1 : ∃ u, Approx f1 u) (h2 : ∃ u, Approx f2 u) (h3 : ∃ u, Approx f3 u)
    (h4 : ∃ u, Approx f4 u) (h5 : ∃ u, Approx f5 u) :
    (∃ u, Approx (fun t => c * (1 / 4 * f1 t + e * ((f2 t + d) + (f3 t + d))) + 2 * f4 t + 2 * f5 t) u) ∧
    c * (1 / 4 * (ErXtrClean.ravg f1 / d) +
      e * ((ErXtrClean.ravg f2 / d + 1) + (ErXtrClean.ravg f3 / d + 1))) +
      2 * (ErXtrClean.ravg f4 / d) + 2 * (ErXtrClean.ravg f5 / d) =
    ErXtrClean.ravg (fun t =>
      c * (1 / 4 * f1 t + e * ((f2 t + d) + (f3 t + d))) + 2 * f4 t + 2 * f5 t) / d := by
  have hc := approx_const T d
  have h2d := approx_add h2 hc
  have h3d := approx_add h3 hc
  have h23 := approx_add h2d h3d
  have he23 := approx_mul e h23
  have hf1 := approx_mul (1 / 4) h1
  have hin := approx_add hf1 he23
  have hcin := approx_mul c hin
  have hf4 := approx_mul 2 h4
  have hf5 := approx_mul 2 h5
  have h14 := approx_add hcin hf4
  refine ⟨approx_add h14 hf5, ?_⟩
  rw [ravg_add h14 hf5, ravg_add hcin hf4, ravg_mul c hin, ravg_add hf1 he23,
    ravg_mul (1 / 4) h1, ravg_mul e h23, ravg_add h2d h3d, ravg_add h2 hc, ravg_add h3 hc,
    ErXtrClean.ravg_const, ravg_mul 2 h4, ravg_mul 2 h5]
  field_simp [hd]

private theorem loss_price_alg {K : Type*} [Field K] (a q b h : K) :
    a * ((q / 4 + b) / h) = (a / h) * (1 / 4 * q + b) := by
  rw [one_div_mul_eq_div, mul_div_assoc', div_mul_eq_mul_div]

private theorem loss_price_pt (Ut Wt Xt : Flag V) :
    (bins G).loss Ut Wt Xt ≤
      (16 * res G spark / (bins G).ht) *
        (1 / 4 * Ut.quadGap Xt Wt (flagZero V) +
          (bins G).err * ((R12EngineLift.Flag.pairCuts Ut.cut Ut.cut + V.dim) +
            (R12EngineLift.Flag.pairCuts Wt.cut Wt.cut + V.dim))) +
      2 * Ut.excess (flagZero V) (res G spark) + 2 * Wt.excess (flagZero V) (res G spark) := by
  have h16 : (0 : G.R) ≤ 16 := by
    have h : (0 : G.R) ≤ (16 : ℕ) := Nat.cast_nonneg 16
    simpa only [Nat.cast_ofNat] using h
  have hC_nn : 0 ≤ 16 * res G spark / (bins G).ht :=
    div_nonneg (mul_nonneg h16 (res_spark_nn G)) (bins_ht_pos G).le
  refine ((bins G).loss_zero_bound Ut Wt Xt (flagZero V) (bins_ht_pos G) (res_spark_nn G)).trans ?_
  unfold Bins.bill
  rw [loss_price_alg]
  have hle_inner : (bins G).err * (flagD1 Ut (flagZero V) + flagD1 Wt (flagZero V)) ≤
      (bins G).err * ((R12EngineLift.Flag.pairCuts Ut.cut Ut.cut + V.dim) +
        (R12EngineLift.Flag.pairCuts Wt.cut Wt.cut + V.dim)) :=
    mul_le_mul_of_nonneg_left (add_le_add (flagD1_zero_le Ut) (flagD1_zero_le Wt)) (bins G).err_nn
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle_inner) hC_nn) le_rfl) le_rfl

theorem loss_price (U W : (room T pos).Ray) :
    z.loss U W ≤
      (16 * res G spark / (bins G).ht) *
      (1 / 4 * gap U (z.X full) W 0 +
        (bins G).err * ((U.energy + 1) + (W.energy + 1))) +
      2 * smoke U spark + 2 * smoke W spark := by
  have hloss : z.loss U W =
      ErXtrClean.ravg (I := T) (fun t => (bins G).loss (U t) (W t) (z.X full t)) / V.dim := by
    rw [z.loss_formula]; unfold Lab.mean; rw [room_mass pos]; rfl
  have hgap : gap U (z.X full) W 0 =
      ErXtrClean.ravg (I := T) (fun t => (U t).quadGap (z.X full t) (W t) (flagZero V)) / V.dim := by
    rw [gap_eq]; unfold Lab.mean; rw [room_mass pos]; rfl
  have hUen : U.energy =
      ErXtrClean.ravg (I := T) (fun t => R12EngineLift.Flag.pairCuts (U t).cut (U t).cut) / V.dim := by
    unfold Ray.energy Ray.pair Lab.mean; rw [room_mass pos]; rfl
  have hWen : W.energy =
      ErXtrClean.ravg (I := T) (fun t => R12EngineLift.Flag.pairCuts (W t).cut (W t).cut) / V.dim := by
    unfold Ray.energy Ray.pair Lab.mean; rw [room_mass pos]; rfl
  have hsmU : smoke U spark =
      ErXtrClean.ravg (I := T) (fun t => (U t).excess (flagZero V) (res G spark)) / V.dim := by
    unfold smoke Lab.mean; rw [room_mass pos]; rfl
  have hsmW : smoke W spark =
      ErXtrClean.ravg (I := T) (fun t => (W t).excess (flagZero V) (res G spark)) / V.dim := by
    unfold smoke Lab.mean; rw [room_mass pos]; rfl
  have h1 : ∃ u, Approx (I := T) (fun t => (U t).quadGap (z.X full t) (W t) (flagZero V)) u := by
    unfold R12EngineLift.Flag.quadGap
    exact approx_sub (approx_sub (approx_add (approx_add (approx_add ((room T pos).ray_d2_approx U (z.X full))
      ((room T pos).ray_d2_approx (z.X full) W)) ((room T pos).ray_d2_approx W 0)) ((room T pos).ray_d2_approx 0 U))
      ((room T pos).ray_d2_approx U W)) ((room T pos).ray_d2_approx (z.X full) 0)
  have h2 : ∃ u, Approx (I := T) (fun t => R12EngineLift.Flag.pairCuts (U t).cut (U t).cut) u :=
    (room T pos).ray_pair_approx U U
  have h3 : ∃ u, Approx (I := T) (fun t => R12EngineLift.Flag.pairCuts (W t).cut (W t).cut) u :=
    (room T pos).ray_pair_approx W W
  have h4 : ∃ u, Approx (I := T) (fun t => (U t).excess (flagZero V) (res G spark)) u :=
    ray_excess_approx U (res G spark)
  have h5 : ∃ u, Approx (I := T) (fun t => (W t).excess (flagZero V) (res G spark)) u :=
    ray_excess_approx W (res G spark)
  obtain ⟨hR_app, hR_eq⟩ := loss_price_ravg_eq (16 * res G spark / (bins G).ht) (bins G).err V.dim pos.ne'
    _ _ _ _ _ h1 h2 h3 h4 h5
  rw [hloss, hgap, hUen, hWen, hsmU, hsmW, hR_eq]
  exact div_le_div_of_nonneg_right
    (ravg_mono (I := T) (z.approx_bins_loss U W) hR_app fun t => loss_price_pt (U t) (W t) (z.X full t))
    pos.le

theorem light_pair (a : Reads) :
    W1.Much (ruby G).val (z.loss (z.X a) (z.X (oppSet a))).val 1 := by
  let _ : HFinite Pairing := finite_prod
  have r : Rect a full (oppSet a) (emptySet Pairing) := by
    have h1 := rect_oppSet a full
    have h2 : oppSet full = emptySet Pairing := by
      apply hfinset_ext (ipair plus (hFin_of_lt (qn_pos 506000000)).choose); intro u
      rw [mem_oppSet_iff]
      exact ⟨fun h => (h (mem_full u)).elim, fun h => (mem_emptySet u h).elim⟩
    rwa [h2] at h1
  have hgap := (z.thin r).cheap
  rw [z.empty] at hgap
  have hsm_a := z.smoke_spark a
  have hsm_o := z.smoke_spark (oppSet a)
  have hprice := z.loss_price (z.X a) (z.X (oppSet a))
  have hre : (16 * res G spark / (bins G).ht) *
      (1 / 4 * gap (z.X a) (z.X full) (z.X (oppSet a)) 0 +
        (bins G).err * (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1))) =
      (4 * res G spark / (bins G).ht) * gap (z.X a) (z.X full) (z.X (oppSet a)) 0 +
      (16 * res G spark * ((bins G).err / (bins G).ht)) * (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1)) := by
    have hne := (bins_ht_pos G).ne'
    field_simp [hne]; ring
  rw [hre] at hprice
  have hht_inv_eq : (bins G).ht⁻¹ = res G (Q 509200000) := by
    have hm1 : G.Mod (Q 509200000) := q_mod_deep (by omega)
    have hm2 : G.Mod (Q 509200000)⁻¹ := q_inv_mod_deep G 509200000
    apply inv_eq_of_mul_eq_one_right
    change res G (Q 509200000)⁻¹ * res G (Q 509200000) = 1
    rw [← res_mul_of_mod hm2 hm1, inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne', res_one]
  have hterm1 : W1.Much (ruby G).val ((4 * res G spark / (bins G).ht) * gap (z.X a) (z.X full) (z.X (oppSet a)) 0).val 1 := by
    have hgr_c : W1.Grow (rich G).val (4 * res G spark / (bins G).ht).val 1 := by
      rw [div_eq_mul_inv, hht_inv_eq]
      have h1 : W1.Grow (rich G).val (res G (4 * spark * Q 509200000)).val 1 := by
        have hm := mod_mul (mod_mul (show G.Mod 4 by rw [show (4 : Hy ℝ) = 2 + 2 by norm_num]; exact mod_add (mod_two G) (mod_two G))
          (q_mod_deep (G := G) (i := 509300002) (by omega))) (q_mod_deep (G := G) (i := 509200000) (by omega))
        refine grow_res_of_mod_L hm (grow_mul_one_L (grow_mul_one_L ?_ (q_grow_rich (i := 509300002) (by omega))) (q_grow_rich (i := 509200000) (by omega)))
        rw [show (4 : Hy ℝ) = (1 + 1) + (1 + 1) by norm_num]
        exact grow_add (grow_add (grow_one _) (grow_one _)) (grow_add (grow_one _) (grow_one _))
      have heq : 4 * res G spark * res G (Q 509200000) = res G (4 * spark * Q 509200000) := by
        have m4 : G.Mod 4 := by rw [show (4 : Hy ℝ) = 2 + 2 by norm_num]; exact mod_add (mod_two G) (mod_two G)
        have h4 : (4 : G.R) = res G 4 := by
          rw [show (4 : Hy ℝ) = (1 + 1) + (1 + 1) by norm_num, res_add_of_mod (mod_add (mod_one G) (mod_one G)) (mod_add (mod_one G) (mod_one G)),
            res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
        rw [h4, ← res_mul_of_mod m4 (q_mod_deep (by omega)), ← res_mul_of_mod (mod_mul m4 (q_mod_deep (by omega))) (q_mod_deep (by omega))]
      rwa [heq]
    have hres_mul : W1.Much (rich G).val ((4 * res G spark / (bins G).ht) * gap (z.X a) (z.X full) (z.X (oppSet a)) 0).val 1 := by
      rw [mul_comm]
      exact much_mul_res_grow_L hgap hgr_c
    exact much_of_rich_L (i := 509300000) (by omega) hres_mul
  -- Term 2: `16 * spark * (err / ht) * (Ua + Uo + 2) ≺[ruby] 1`!
  have herr_div_ht : (bins G).err / (bins G).ht = res G (Q 509600000)⁻¹ := by
    rw [div_eq_mul_inv, hht_inv_eq, bins_err, div_eq_mul_inv]
    rw [← res_mul_of_mod (mod_mul (q_inv_mod_deep G 509200000) (q_inv_mod_deep G 509600000)) (q_mod_deep (by omega))]
    congr 1
    have hne : (Q 509200000 : Hy ℝ) ≠ 0 := (lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)).ne'
    field_simp [hne]
  have hterm2 : W1.Much (ruby G).val ((16 * res G spark * ((bins G).err / (bins G).ht)) * (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1))).val 1 := by
    rw [herr_div_ht]
    have hinv_m : W1.Much (res G (Q 509400000)).val (res G (Q 509600000)⁻¹).val 1 :=
      much_res_val_L (q_inv_mod_deep G 509600000) (q_inv_much_res_L (by omega) (by omega))
    have hU_gr : W1.Grow (res G (Q 509400000)).val (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1)).val 1 := by
      have ha1 := grow_changeBase (res_grow_of_le_L (G := G) (i := 506000000) (j := 509400000) (by omega) (by omega)) (z.mild a)
      have ho1 := grow_changeBase (res_grow_of_le_L (G := G) (i := 506000000) (j := 509400000) (by omega) (by omega)) (z.mild (oppSet a))
      let Ea : G.R := (z.X a).energy
      let Eo : G.R := (z.X (oppSet a)).energy
      have mEa : G.Mod Ea.val := mod_mem Ea.property
      have mEo : G.Mod Eo.val := mod_mem Eo.property
      have hm_sum : G.Mod ((Ea.val + 1) + (Eo.val + 1)) := mod_add (mod_add mEa (mod_one G)) (mod_add mEo (mod_one G))
      have hval_eq : (Ea + 1) + (Eo + 1) = res G ((Ea.val + 1) + (Eo.val + 1)) := by
        rw [res_add_of_mod (mod_add mEa (mod_one G)) (mod_add mEo (mod_one G)),
          res_add_of_mod mEa (mod_one G), res_add_of_mod mEo (mod_one G), res_val, res_val, res_one]
      change W1.Grow (res G (Q 509400000)).val ((Ea + 1) + (Eo + 1)).val 1
      rw [hval_eq]
      exact grow_res_of_mod_L hm_sum (grow_add (grow_add ha1 (grow_one _)) (grow_add ho1 (grow_one _)))
    have hsp_gr : W1.Grow (res G (Q 509400000)).val (16 * res G spark).val 1 := by
      have m16 : G.Mod 16 := by
        have m2 := mod_two G; have m4 := mod_mul m2 m2
        rw [show (16 : Hy ℝ) = (2 * 2) * (2 * 2) by ring]; exact mod_mul m4 m4
      have h16 : (16 : G.R) = res G 16 := by
        have h2 : (2 : G.R) = res G 2 := by rw [show (2 : Hy ℝ) = 1 + 1 by ring, res_add_of_mod (mod_one G) (mod_one G), res_one]; ring
        rw [show (16 : G.R) = (2 * 2) * (2 * 2) by ring, show (16 : Hy ℝ) = (2 * 2) * (2 * 2) by ring, h2,
          ← res_mul_of_mod (mod_two G) (mod_two G), ← res_mul_of_mod (mod_mul (mod_two G) (mod_two G)) (mod_mul (mod_two G) (mod_two G))]
      rw [h16, ← res_mul_of_mod m16 (q_mod_deep (by omega))]
      have hg2 : W1.Grow (res G (Q 509400000)).val 2 1 := by rw [show (2 : Hy ℝ) = 1 + 1 by ring]; exact grow_add (grow_one _) (grow_one _)
      have hg16 : W1.Grow (res G (Q 509400000)).val 16 1 := by
        rw [show (16 : Hy ℝ) = (2 * 2) * (2 * 2) by ring]
        exact grow_mul_one_L (grow_mul_one_L hg2 hg2) (grow_mul_one_L hg2 hg2)
      exact grow_res_of_mod_L (mod_mul m16 (q_mod_deep (by omega))) (grow_mul_one_L hg16 (q_grow_res_L (by omega) (by omega)))
    have hprod_gr : W1.Grow (res G (Q 509400000)).val ((16 * res G spark) * (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1))).val 1 := by
      let E1 : G.R := 16 * res G spark
      let E2 : G.R := ((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1)
      have heq : E1 * E2 = res G (E1.val * E2.val) :=
        ((res_mul_of_mod (mod_mem E1.property) (mod_mem E2.property)).trans (congrArg₂ (· * ·) (res_val E1) (res_val E2))).symm
      change W1.Grow (res G (Q 509400000)).val (E1 * E2).val 1
      rw [heq]
      exact grow_res_of_mod_L (mod_mul (mod_mem E1.property) (mod_mem E2.property)) (grow_mul_one_L hsp_gr hU_gr)
    have hre2 : (16 * res G spark * res G (Q 509600000)⁻¹) * (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1)) =
        res G (Q 509600000)⁻¹ * ((16 * res G spark) * (((z.X a).energy + 1) + ((z.X (oppSet a)).energy + 1))) := by ring
    rw [hre2]
    exact much_change_q_L (i := 509300000) (j := 509400000) (by omega) (by omega) (much_mul_res_grow_L hinv_m hprod_gr)
  have h2a : W1.Much (ruby G).val (2 * smoke (z.X a) spark).val 1 := by
    rw [two_mul]; exact much_add_res_L hsm_a hsm_a
  have h2o : W1.Much (ruby G).val (2 * smoke (z.X (oppSet a)) spark).val 1 := by
    rw [two_mul]; exact much_add_res_L hsm_o hsm_o
  exact much_of_res_le_L (z.loss_nn _ _) hprice (much_add_res_L (much_add_res_L (much_add_res_L hterm1 hterm2) h2a) h2o)

abbrev cast (r : Reads) : z.tray.lab.Ray := z.bounce (z.X r)

theorem legal_cast : LegalRayFam z.cast := z.legal_bounce z.legal_X

theorem cast_empty : z.cast (emptySet Pairing) = 0 := by rw [cast, z.empty, z.bounce_zero]

theorem cast_pair (a b : Reads) :
    W1.AlmostEq (ruby G).val ((z.cast a).d2 (z.cast b)).val ((z.X a).d2 (z.X b)).val := by
  let _ : HFinite Pairing := finite_prod
  have h := much_of_rich_L (G := G) (i := 509300000) (by omega) (z.thin (rect_oppSet a b)).cheap
  have hg : W1.Much (ruby G).val (z.loss (z.X a) (z.X b)).val 1 :=
    much_of_res_le_L (z.loss_nn _ _) (z.loss_edge (z.X a) (z.X b) (z.X (oppSet a)) (z.X (oppSet b)))
      (much_add_res_L (much_add_res_L h (z.light_pair a)) (z.light_pair b))
  exact almostEq_symm_L (almostEq_of_res_sub_L hg)

theorem cast_energy (a : Reads) :
    W1.AlmostEq (ruby G).val (z.cast a).energy.val (z.X a).energy.val := by
  have h := z.cast_pair a (emptySet Pairing)
  rwa [z.cast_empty, z.empty, Ray.d2_zero, Ray.d2_zero] at h

theorem cast_thin {a b c d : Reads} (r : Rect a b c d) :
    Thin (pearl G) (z.cast a) (z.cast b) (z.cast c) (z.cast d) := by
  have h := much_of_rich_L (G := G) (i := 509100000) (by omega) (z.thin r).cheap
  have hcp (x y : Reads) : W1.Much (pearl G).val ((z.cast x).d2 (z.cast y) - (z.X x).d2 (z.X y)).val 1 :=
    much_change_q_L (G := G) (i := 509100000) (j := 509300000) (by omega) (by omega) (res_sub_of_almostEq_L (z.cast_pair x y))
  have hdiff : gap (z.cast a) (z.cast b) (z.cast c) (z.cast d) =
      gap (z.X a) (z.X b) (z.X c) (z.X d) +
      (((z.cast a).d2 (z.cast b) - (z.X a).d2 (z.X b)) +
       ((z.cast b).d2 (z.cast c) - (z.X b).d2 (z.X c)) +
       ((z.cast c).d2 (z.cast d) - (z.X c).d2 (z.X d)) +
       ((z.cast d).d2 (z.cast a) - (z.X d).d2 (z.X a)) -
       ((z.cast a).d2 (z.cast c) - (z.X a).d2 (z.X c)) -
       ((z.cast b).d2 (z.cast d) - (z.X b).d2 (z.X d))) := by
    unfold gap; ring
  refine ⟨?_⟩
  rw [hdiff]
  exact much_add_res_L h (much_sub_res_L (much_sub_res_L (much_add_res_L (much_add_res_L (much_add_res_L (hcp a b) (hcp b c)) (hcp c d)) (hcp d a)) (hcp a c)) (hcp b d))

theorem cast_mild (a : Reads) : (z.cast a).Mild (nGoal G) := by
  have heq := much_change_q_L (G := G) (i := 506000000) (j := 509300000) (by omega) (by omega) (z.cast_energy a)
  have hm := z.mild a
  have hle : |(z.cast a).energy.val| ≤ |(z.cast a).energy.val - (z.X a).energy.val| + |(z.X a).energy.val| := by
    have := abs_sub_abs_le_abs_sub (z.cast a).energy.val (z.X a).energy.val
    linarith
  have hdiff_gr : W1.Grow (nGoal G).val ((z.cast a).energy.val - (z.X a).energy.val) 1 := by
    have hlt : |(z.cast a).energy.val - (z.X a).energy.val| ≤ 1 := by
      by_contra hgt; push Not at hgt
      exact heq ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hgt.le⟩
    exact grow_of_abs_le_L (grow_one _) (by rwa [abs_one])
  exact grow_of_abs_le_L (grow_add (grow_of_abs_le_L hdiff_gr (by rw [abs_abs])) (grow_of_abs_le_L hm (by rw [abs_abs])))
    (hle.trans (le_abs_self _))

private def trimCurve (G : Scale) [PlayerDials.Deep G] : Curve G where
  run x := min (bins G).b (max (bins G).a x)
  mono _ _ h := min_le_min_left _ (max_le_max_left _ h)
  mod x hx := by
    have hmax : G.Mod (max (bins G).a x) := by
      rcases le_total (bins G).a x with h | h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]; exact (bins G).ma
    rcases le_total (bins G).b (max (bins G).a x) with h | h
    · rw [min_eq_left h]; exact (bins G).mb
    · rwa [min_eq_right h]
  internal P u hu :=
    ErXtrClean.XTR.Scan.binaryInternal min (internalConst P.obj (bins G).b)
      (ErXtrClean.XTR.Scan.binaryInternal max (internalConst P.obj (bins G).a) hu)

private theorem flagRescore_trimCurve (X : Flag V) :
    flagRescore X (trimCurve G).run (trimCurve G).mono (fun hx => (trimCurve G).mod hx) (trimCurve G).internal =
      (bins G).trim X := by
  apply R12EngineLift.Flag.ext; intro t
  unfold Bins.trim flagClamp flagInf flagSup flagConst; dsimp only
  have hab : (bins G).a ≤ (bins G).b := (bins G).ab
  by_cases hta : t ≤ (bins G).a
  · rw [ite_eq_left hta, ite_eq_left (hta.trans hab), sup_top_eq, inf_top_eq]
    obtain ⟨s, hs⟩ := X.support
    have hfull : X.cut (grainLo s - 1) = ⊤ := hs.full (fun y hy => by linarith [grainLo_le hy])
    refine le_antisymm le_top (hfull ▸ le_cut_flagRescore (a := grainLo s - 1) ?_)
    exact le_min (hta.trans hab) (hta.trans (le_max_left _ _))
  · push Not at hta
    by_cases htb : t ≤ (bins G).b
    · rw [ite_eq_right (not_le.mpr hta), ite_eq_left htb, sup_bot_eq, inf_top_eq]
      refine le_antisymm ?_ (le_cut_flagRescore (a := t) (le_min htb (le_max_right _ _)))
      refine cut_flagRescore_le.mpr fun s hs => X.antitone ?_
      have hle : t ≤ max (bins G).a s := hs.trans (min_le_right _ _)
      rcases le_total (bins G).a s with h | h
      · rwa [max_eq_right h] at hle
      · rw [max_eq_left h] at hle; linarith
    · push Not at htb
      rw [ite_eq_right (not_le.mpr hta), ite_eq_right (not_le.mpr htb), inf_bot_eq]
      refine le_antisymm (cut_flagRescore_le.mpr fun s hs => ?_) bot_le
      exact (not_lt.mpr (hs.trans (min_le_left _ _)) htb).elim

/-- Trim raw total (`Launch/Bounce.lean`). -/
def trim : (room T pos).Ray :=
  ⟨fun t => (bins G).trim (z.X full t), fun Q u => by
    have h := ((z.X full).bend (trimCurve G)).legal Q u
    have h1 := h.1
    have h2 := h.2
    refine ⟨fun P v t ht => ?_, ?_⟩
    · have hcut := h1 P v t ht
      convert hcut using 1; funext p; dsimp only [Ray.bend]
      rw [← flagRescore_trimCurve (z.X full (ieval u (ieval v p)))]
    · obtain ⟨s, hs1, hs2⟩ := h2
      exact ⟨s, hs1, fun q => by
        have hq := hs2 q; dsimp only [Ray.bend] at hq
        rwa [flagRescore_trimCurve (z.X full (ieval u q))] at hq⟩⟩

omit [PlayerDials.Deep G] in
private theorem flagTail_sq_approx_L {F : Frame V} {X Y : Flag V} (x : F.Code X) (y : F.Code Y) (a : G.R) :
    ∃ u, Approx (I := F.index) (fun i => max (x.res i + a - y.res i) 0 ^ 2 * F.mass i) u := by
  let hsh := GradeOps.codeSup (x.shift a.val (mod_mem a.property)) y
  obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx hsh hsh) (frame_code_pair_approx y y))
    (approx_mul 2 (frame_code_pair_approx hsh y))
  refine ⟨u, fun i => ?_⟩
  have h1 : hsh.res i - y.res i = max (x.res i + a - y.res i) 0 := by
    change res G (max (x.val i + a.val) (y.val i)) - res G (y.val i) = max (res G (x.val i) + a - res G (y.val i)) 0
    have ha : res G (x.val i + a.val) = res G (x.val i) + a :=
      (res_add_of_mod (x.mod i) (mod_mem a.property)).trans (congrArg (res G (x.val i) + ·) (res_val a))
    rcases le_total (x.val i + a.val) (y.val i) with h | h
    · rw [max_eq_right h, sub_self, max_eq_right]
      have h2 : res G (x.val i + a.val) ≤ res G (y.val i) := res_mono (mod_add (x.mod i) (mod_mem a.property)) (y.mod i) h
      rw [ha] at h2; linarith
    · rw [max_eq_left h, ha, max_eq_left]
      have h2 : res G (y.val i) ≤ res G (x.val i + a.val) := res_mono (y.mod i) (mod_add (x.mod i) (mod_mem a.property)) h
      rw [ha] at h2; linarith
  have heq : max (x.res i + a - y.res i) 0 ^ 2 * F.mass i =
      hsh.res i * hsh.res i * F.mass i + y.res i * y.res i * F.mass i - 2 * (hsh.res i * y.res i * F.mass i) := by
    rw [← h1]; ring
  dsimp only; rw [heq]; exact hu i

theorem trim_near : Ray.Near (ruby G) (z.X full) z.trim := by
  have hsp_le_depth : spark ≤ depth := by
    unfold spark depth
    rw [cast_courses, tread, le_div_iff₀ (by norm_num : (0 : Hy ℝ) < 2)]
    have hpos : (0 : Hy ℝ) < Q 509200000 := lt_of_lt_of_le (by norm_num) (q_ge_two 509200000)
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hm : (W3.XTR.qScale 509300005 (by omega)).Mod (Q 509300002 * 2 * Q 509200000 + 1) :=
      mod_add (mod_mul (mod_mul (q_mod (by omega)) (mod_two _)) (q_mod (by omega))) (mod_one _)
    have hbd := q_bound (i := 509300005) (j := 509400000) (hi := by omega) (by omega) hm
    have hle := (le_abs_self _).trans hbd
    change Q 509300002 * 2 * Q 509200000 ≤ Q 509400000 - 1
    linarith
  have hle : (z.X full).d2 z.trim ≤ smoke (z.X full) spark := by
    unfold Ray.d2 smoke Lab.mean
    rw [room_mass pos]
    have hd2_a : ∃ u, Approx (I := T) (fun t : T => (z.X full t).d (z.trim t) ^ 2) u :=
      (room T pos).ray_d2_approx (z.X full) z.trim
    have hex_a : ∃ u, Approx (I := T) (fun t : T => (z.X full t).excess (flagZero V) (res G spark)) u :=
      ray_excess_approx (z.X full) (res G spark)
    change ErXtrClean.ravg (I := T) (fun t : T => (z.X full t).d (z.trim t) ^ 2) / V.dim ≤
      ErXtrClean.ravg (I := T) (fun t : T => (z.X full t).excess (flagZero V) (res G spark)) / V.dim
    refine div_le_div_of_nonneg_right (ravg_mono (I := T) hd2_a hex_a fun t => ?_) pos.le
    let Xt : Flag V := z.X full t
    let Tt : Flag V := z.trim t
    obtain ⟨Fr, cF, _, _⟩ := FrameMetric.flagFrame Xt (flagZero V)
    let c0 : Fr.Code (flagZero V) := Frame.Code.zero Fr
    let cT : Fr.Code Tt := GradeOps.codeClamp cF (bins G).a (bins G).b (bins G).ma (bins G).mb
    change Xt.d Tt ^ 2 ≤ Xt.excess (flagZero V) (res G spark)
    rw [flag_d_sq_pair, FrameMetric.flag_d_sq_code cF cT]
    unfold R12EngineLift.Flag.excess
    rw [GradeOps.flagTail_sq_code cF c0 (-res G spark), GradeOps.flagTail_sq_code c0 cF (-res G spark)]
    have h0z (i : Fr.index) : c0.res i = 0 := res_zero G
    have hL_app : ∃ u, Approx (I := Fr.index) (fun i => (cF.res i - cT.res i) ^ 2 * Fr.mass i) u := by
      obtain ⟨u, hu⟩ := approx_sub (approx_add (frame_code_pair_approx cF cF) (frame_code_pair_approx cT cT))
        (approx_mul 2 (frame_code_pair_approx cF cT))
      exact ⟨u, fun i => by
        have heq : (cF.res i - cT.res i) ^ 2 * Fr.mass i =
            cF.res i * cF.res i * Fr.mass i + cT.res i * cT.res i * Fr.mass i - 2 * (cF.res i * cT.res i * Fr.mass i) := by ring
        dsimp only; rw [heq]; exact hu i⟩
    have hR1_app : ∃ u, Approx (I := Fr.index) (fun i => max (cF.res i + -res G spark - c0.res i) 0 ^ 2 * Fr.mass i) u :=
      flagTail_sq_approx_L cF c0 (-res G spark)
    have hR2_app : ∃ u, Approx (I := Fr.index) (fun i => max (c0.res i + -res G spark - cF.res i) 0 ^ 2 * Fr.mass i) u :=
      flagTail_sq_approx_L c0 cF (-res G spark)
    rw [← hsum_add Fr.small hR1_app hR2_app]
    refine hsum_le Fr.small hL_app (approx_add hR1_app hR2_app) fun i => ?_
    rw [h0z i, sub_zero, zero_add, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Fr.mass_nonneg i)
    have hsp_r : res G spark ≤ res G depth :=
      res_mono (q_mod_deep (by omega)) (by rw [← right_edge G]; exact (bins G).mb) hsp_le_depth
    have hT_eq : cT.res i = min (res G depth) (max (cF.res i) (-(res G depth))) := by
      change res G (min (max (cF.val i) (bins G).a) (bins G).b) = _
      have ha_eq : (bins G).a = -depth := rfl
      have hb_eq : (bins G).b = depth := right_edge G
      have md : G.Mod depth := by rw [← hb_eq]; exact (bins G).mb
      rw [ha_eq, hb_eq]
      have hmax : res G (max (cF.val i) (-depth)) = max (res G (cF.val i)) (res G (-depth)) := by
        rcases le_total (cF.val i) (-depth) with h | h
        · rw [max_eq_right h, max_eq_right (res_mono (cF.mod i) (mod_neg md) h)]
        · rw [max_eq_left h, max_eq_left (res_mono (mod_neg md) (cF.mod i) h)]
      have mmax : G.Mod (max (cF.val i) (-depth)) := by
        rcases le_total (cF.val i) (-depth) with h | h
        · rw [max_eq_right h]; exact mod_neg md
        · rw [max_eq_left h]; exact cF.mod i
      have hmin : res G (min (max (cF.val i) (-depth)) depth) = min (res G (max (cF.val i) (-depth))) (res G depth) := by
        rcases le_total (max (cF.val i) (-depth)) depth with h | h
        · rw [min_eq_left h, min_eq_left (res_mono mmax md h)]
        · rw [min_eq_right h, min_eq_right (res_mono md mmax h)]
      rw [hmin, hmax, res_neg_of_mod md, min_comm]; rfl
    rw [hT_eq]
    have hsp_nn := res_spark_nn G
    have hd_nn : (0 : G.R) ≤ res G depth := hsp_nn.trans hsp_r
    set x := cF.res i
    set s := res G spark
    set d := res G depth
    rcases le_total x (-d) with hlo | hge
    · rw [max_eq_right hlo, min_eq_right (by linarith only [hd_nn])]
      have h1 : 0 ≤ -s - x := by linarith only [hlo, hsp_r]
      rw [max_eq_left h1]
      have hsq : (x - -d) ^ 2 ≤ (-s - x) ^ 2 := by nlinarith only [hlo, hsp_r]
      linarith only [hsq, sq_nonneg (max (x + -s) 0)]
    · rcases le_total x d with hmid | hhi
      · rw [max_eq_left hge, min_eq_right hmid, sub_self, zero_pow (by decide : 2 ≠ 0)]
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · rw [max_eq_left hge, min_eq_left hhi]
        have h1 : 0 ≤ x + -s := by linarith only [hhi, hsp_r]
        rw [max_eq_left h1]
        have hsq : (x - d) ^ 2 ≤ (x + -s) ^ 2 := by nlinarith only [hhi, hsp_r]
        linarith only [hsq, sq_nonneg (max (-s - x) 0)]
  exact much_of_res_le_L (Ray.d2_nonneg _ _) hle (z.smoke_spark full)

end Stock
end LaunchRack
end LaunchCore
end Conjectures.Bsd.S1P751XtrLiveScores_aux
end
