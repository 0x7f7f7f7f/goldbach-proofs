import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF00Parts
import Conjectures.Bsd.ShaAvTapeP457Saturation.OpBase
import Conjectures.Bsd.ShaAvTapeP457Generation.OpSplit

section
/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Saturation

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2

/-! ## Rank-lattice and Stage helpers -/

theorem rank_eq {L : Type*} [RankLat L] {X Y : L} (h : X ≤ Y) (k : len Y ≤ len X) : X = Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r : ℝ} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

section StageHelpers
open Stage Stage.Obj
variable {C : Stage} {X Y Z : C.Obj}

theorem hom_bijective_of_comp {f : Hom X Y} {g : Hom Y X}
    (hl : g.comp f = X.id) (hr : f.comp g = Y.id) : Bijective f :=
  ⟨fun a b h => by
      have := congrArg g h
      change (g.comp f) a = (g.comp f) b at this
      rw [hl] at this; exact this,
   fun y => ⟨g y, by change (f.comp g) y = y; rw [hr]; rfl⟩⟩

theorem hom_surjective_of_injective [C.Full] {f : Hom X Y} (hi : Injective f)
    (hv : X.vol = Y.vol) : Surjective f := by
  rw [← Hom.range_eq_top]
  apply eq_of_len_eq le_top
  rw [Stage.Obj.len_top, ← Hom.map_top, Hom.len_map_of_injective hi, Stage.Obj.len_top, hv]

theorem hom_map_iSup [C.Full] {ι : Sort*} (f : Hom X Y) (U : ι → X.Cut) :
    f.map (⨆ i, U i) = ⨆ i, f.map (U i) :=
  f.gc.l_iSup

theorem hom_comap_iInf [C.Full] {ι : Sort*} (f : Hom X Y) (V : ι → Y.Cut) :
    f.comap (⨅ i, V i) = ⨅ i, f.comap (V i) :=
  f.gc.u_iInf

theorem hom_map_inf_of_injective {f : Hom X Y} (hi : Injective f) (U V : X.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right))
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Hom.mem_map.mp hy.1
  obtain ⟨v, hv, e⟩ := Hom.mem_map.mp hy.2
  exact Hom.mem_map.mpr ⟨u, ⟨hu, (hi e) ▸ hv⟩, rfl⟩

theorem hom_isClosed_stable [C.Full] {X : C.Obj} (f : Hom X X) :
    IsClosed {U : X.Cut | f.map U ≤ U} := by
  have e : {U : X.Cut | f.map U ≤ U} = {U : X.Cut | len (f.map U) ≤ len (f.map U ⊓ U)} :=
    Set.ext fun U => ⟨fun h => len_mono (le_inf le_rfl h),
      fun h => by
        show f.map U ≤ U
        rw [← eq_of_len_eq inf_le_left ((len_mono inf_le_left).antisymm h)]
        exact inf_le_right⟩
  rw [e]
  exact isClosed_le (continuous_len.comp f.continuous_map)
    (continuous_len.comp (continuous_inf.comp (f.continuous_map.prodMk continuous_id)))

theorem hom_comp_add (f : Hom Y Z) (g h : Hom X Y) :
    f.comp (g + h) = f.comp g + f.comp h :=
  Hom.ext fun x => map_add f (g x) (h x)

theorem hom_comp_zero (f : Hom Y Z) : f.comp (0 : Hom X Y) = 0 :=
  Hom.ext fun _ => map_zero f

theorem hom_zero_comp (f : Hom X Y) : (0 : Hom Y Z).comp f = 0 :=
  Hom.ext fun _ => rfl

theorem hom_one_map (U : X.Cut) : (1 : Hom X X).map U = U := by
  apply Cut.ext; intro x; rw [Hom.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem hom_mul_map (f g : Hom X X) (U : X.Cut) : (f * g).map U = f.map (g.map U) :=
  Hom.comp_map f g U

theorem wc_neutral_iSup {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {ι : Sort*} {F : ι → A.obj.Cut}
    (h : ∀ i, A.Neutral (F i)) : A.Neutral (⨆ i, F i) := by
  have hcl := wc_isClosed_neutral ha
  have hfin : ∀ s : Finset (PLift ι), A.Neutral (s.sup (fun i => F i.down)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact WC.Bundle.deg_bot A
    | insert a s ha' ih =>
      rw [Finset.sup_insert]
      exact wc_neutral_sup ha (h a.down) ih
  have htend : Tendsto (fun s : Finset (PLift ι) => s.sup (fun i => F i.down))
      atTop (𝓝 (⨆ i : PLift ι, F i.down)) := by
    have : (⨆ s : Finset (PLift ι), s.sup (fun i => F i.down)) = ⨆ i : PLift ι, F i.down :=
      le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup (fun j : PLift ι => F j.down) i)
        (iSup_le fun i => le_iSup_of_le {i} (by simp))
    rw [← this]
    exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
  have hmem := hcl.mem_of_tendsto htend (.of_forall hfin)
  simpa [iSup_plift_down] using hmem

end StageHelpers

/-! ## Sending sections in a SquareFull (from FrameSend) -/

section SendHelpers
open Stage.Obj
variable {D : Script}

theorem cab_exists_long (C : CabinetFull D) (w : ℝ) : ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by
    have hpos : (0 : ℝ) < (Stamp.long n).toBand.ell := (Stamp.long n).toBand.ell_pos
    change w ≤ (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1)
    rw [div_one, Real.log_exp]
    linarith⟩

theorem cab_ev_ext (C : CabinetFull D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

theorem cab_ev_send_apply (C : CabinetFull D) (s : C.menu) {f : D.R}
    (hf : Op.Good D.n f) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem cab_send_add (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {v w : ℝ} (h : v + Op.cost D.n f ≤ w) (k : v + Op.cost D.n g ≤ w) :
    C.send (f + g) v w = C.send f v w + C.send g v w :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_add hf hg).1 (script_wc_add hf hg h k),
      Hom.add_apply, map_add, cab_ev_send_apply C s hf h, cab_ev_send_apply C s hg k,
      baction_vert_add (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_mul (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg).1 (script_wc_mul hf hg hv hu),
      Hom.comp_apply, cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_comm (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hc : Commute f g) {u v v' w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v)
    (hv' : v' + Op.cost D.n g ≤ w) (hu' : u + Op.cost D.n f ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← cab_send_mul C hf hg hv hu, ← cab_send_mul C hg hf hv' hu', hc.eq]

theorem cab_send_inj_of (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    (hi : ∀ s, Injective ((C.slot s).vert f)) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

theorem cab_send_pow_inj (C : CabinetFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd).1
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

theorem cab_ev_send_one (C : CabinetFull D) (s : C.menu) {v w : ℝ} (hw : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw),
    baction_vert_one (C.slot s).toBAction]
  rfl

theorem cab_send_one_inj (C : CabinetFull D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C (op_good_one (Fits.large D.S (n := D.n))).1
    (fun s => by rw [baction_vert_one (C.slot s).toBAction]; exact injective_id)
    (script_wc_one hw)

theorem cab_send_one_self (C : CabinetFull D) (w : ℝ) : C.send 1 w w = 1 :=
  Hom.ext fun x => cab_ev_ext C fun s => DFunLike.congr_fun (cab_ev_send_one C s le_rfl) x

theorem cab_send_comp_one (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf (op_good_one (Fits.large D.S (n := D.n))).1 hv (script_wc_one hu), mul_one]

theorem cab_one_comp_send (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C (op_good_one (Fits.large D.S (n := D.n))).1 hf (script_wc_one hv) hu, one_mul]

theorem cab_send_one_trans (C : CabinetFull D) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  cab_send_comp_one C (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hv) hu

theorem cab_subsingleton_V (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) : Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2, Nat.prime_two⟩ le_rfl le_rfl (add_zero (0 : ℝ)).symm
  rw [show scriptPow D ⟨2, Nat.prime_two⟩ 0 = 1 from script_pow_zero D _, cab_send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Cut.mem_bot.mp (by rw [← h]; exact Hom.mem_range.mpr ⟨x, rfl⟩)
  exact ⟨fun _ _ => cab_send_one_inj C hw ((z _).trans (z _).symm)⟩

theorem cab_bot_V (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) : U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Cut.mem_bot.mpr ((cab_subsingleton_V C hw).elim ..))

theorem sq_V_vol_eq (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) : (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem sq_V_len_le (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) (U : (S.V w).obj.Cut) : len U ≤ w :=
  U.len_le_vol.trans_eq (sq_V_vol_eq S hw)

theorem sq_ev_long (S : SquareFull D) (n : ℕ) : Bijective (S.ev (S.long n) ((n : ℝ) + 1)) := by
  have hw : (S.long n).val.width = (n : ℝ) + 1 := by
    change (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1) = (n : ℝ) + 1
    rw [div_one, Real.log_exp]; ring
  have hi : Injective (S.ev (S.long n) ((n : ℝ) + 1)) := S.inj (S.long n) hw.ge
  exact ⟨hi, hom_surjective_of_injective hi ((sq_V_vol_eq S (by positivity)).trans (hw.symm.trans (S.slot_vol _).symm))⟩

theorem sq_radix_sup (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (scriptPow D q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (scriptPow D q d) v w).range
  rw [S.radix q hd hv hw, Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [Stage.Obj.len_top, sq_V_vol_eq S (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hd]
  have b : len (S.send (scriptPow D q d) v w).range = v := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hv]
  linarith

end SendHelpers

/-! ## Prefix projection and low-digit action (from TapeFull.{Low, LowAct}) -/

section LowHelpers
open Stage.Obj
variable {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}

private theorem sq_split_two (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (scriptPow D q d) (w - d) w b = x := by
  have e := sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Cut.mem_top
  rw [← e] at hx
  obtain ⟨_, ha, _, hb, h⟩ := Cut.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Hom.mem_range.mp ha
  obtain ⟨b, rfl⟩ := Hom.mem_range.mp hb
  exact ⟨a, b, h⟩

theorem sq_split_radix (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ u ≤ d, u ≤ w ∧ ∃ a b, S.send 1 u w a + S.send (scriptPow D q d) (w - d) w b = x := by
  rcases le_total d w with h | h
  · exact ⟨_, le_rfl, h, sq_split_two S q hd h x⟩
  · exact ⟨w, h, le_rfl, x, 0, by rw [cab_send_one_self, map_zero, add_zero]; rfl⟩

theorem sq_eq_radix (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : Hom (S.V w).obj Z}
    (l : ∀ u, u ≤ d → u ≤ w → f.comp (S.send 1 u w) = g.comp (S.send 1 u w))
    (r : ∀ u, u + d ≤ w →
      f.comp (S.send (scriptPow D q d) u w) = g.comp (S.send (scriptPow D q d) u w)) :
    f = g := by
  apply Hom.ext; intro x
  obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
  rw [map_add, map_add, ← Hom.comp_apply, l u hu hw,
    ← Hom.comp_apply f, r _ (sub_add_cancel _ _).le]
  rfl

private theorem sq_low_long (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (scriptPow D q d) (w - d) w) = 0 := by
  let F : Hom (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj :=
    (S.send 1 d w).comp (Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj) +
    (S.send (scriptPow D q d) (w - d) w).comp (Stage.Obj.snd (S.V d).obj (S.V (w - d)).obj)
  have h1 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw))
    (WC.Bundle.integral_fst (S.V d) (S.V (w - d)))
  have h2 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_qpow q hd).1 (script_wc_pow q hd (sub_add_cancel _ _).le))
    (WC.Bundle.integral_snd (S.V d) (S.V (w - d)))
  have hi : ((S.V d).prod (S.V (w - d))).Integral (S.V w) F := by
    have h12 := WC.Bundle.Fee.add h1 h2
    simp only [WC.Bundle.Fee, add_zero] at h12
    simpa only [WC.Bundle.Integral, WC.Bundle.Fee, scriptPow] using (by convert h12; congr!)
  have hs : Surjective F := fun x => by
    obtain ⟨a, b, h⟩ := sq_split_two S q hd hw x
    exact ⟨(a, b), h⟩
  have hj : Injective F := by
    have h := F.len_map ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hs, gap_eq, top_inf_eq, Stage.Obj.len_top,
      Stage.Obj.len_top, Stage.Obj.vol_prod, sq_V_vol_eq S hd, sq_V_vol_eq S (sub_nonneg.mpr hw),
      sq_V_vol_eq S (hd.trans hw)] at h
    exact Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith)).symm
  let e : Stage.Obj.Iso (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj := ⟨F, hj, hs⟩
  have hss_prod := wc_semistable_prod (S.neutral d) (S.neutral (w - d))
  have hinv := wc_fee_integral_inverse hss_prod (S.neutral w) hi
    e.symm_apply_apply e.apply_symm_apply
  refine ⟨(Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj).comp e.symm.hom, ?_, ?_, ?_⟩
  · have hc := WC.Bundle.Fee.comp (WC.Bundle.integral_fst (S.V d) (S.V (w - d))) hinv
    simp only [WC.Bundle.Fee, add_zero] at hc
    simpa only [WC.Bundle.Integral, WC.Bundle.Fee] using (by convert hc; congr!)
  · exact Hom.ext fun a => by
      have h : e (a, 0) = S.send 1 d w a := by
        show (S.send 1 d w) a + (S.send (scriptPow D q d) (w - d) w) 0 = (S.send 1 d w) a
        rw [map_zero, add_zero]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (a, 0))
  · exact Hom.ext fun b => by
      have h : e (0, b) = S.send (scriptPow D q d) (w - d) w b := by
        show (S.send 1 d w) 0 + (S.send (scriptPow D q d) (w - d) w) b = (S.send (scriptPow D q d) (w - d) w) b
        rw [map_zero, zero_add]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (0, b))

theorem sq_exists_low (d w : ℝ) : ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
    (∀ u, u ≤ d → u ≤ w → p.comp (S.send 1 u w) = S.send 1 u d) ∧
    (∀ u, u + d ≤ w → p.comp (S.send (scriptPow D q d) u w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := cab_subsingleton_V S.toCabinetFull h
    exact ⟨0, WC.Bundle.integral_zero .., fun _ _ _ => Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h | h
  · refine ⟨S.send 1 w d, S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one h),
      fun _ _ hv => cab_send_one_trans S.toCabinetFull hv h, fun u hu => Hom.ext fun x => ?_⟩
    rw [(cab_subsingleton_V S.toCabinetFull (show u ≤ 0 by linarith)).elim x 0, map_zero, map_zero]
  obtain ⟨p, hp, l, r⟩ := sq_low_long S q hd h
  refine ⟨p, hp, fun u hu _ => ?_, fun u hu => ?_⟩
  · rw [← cab_send_one_trans S.toCabinetFull hu h, ← Hom.assoc, l]; rfl
  · have hc := cab_send_comp_one S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1
      (script_wc_pow q hd (sub_add_cancel w d).le) (show u ≤ w - d by linarith)
    rw [← hc, ← Hom.assoc, r, hom_zero_comp]

def sqLow (d w : ℝ) : Hom (S.V w).obj (S.V d).obj := (sq_exists_low S q d w).choose

theorem sqLow_integral (d w : ℝ) : (S.V w).Integral (S.V d) (sqLow S q d w) :=
  (sq_exists_low S q d w).choose_spec.1

theorem sqLow_left {u : ℝ} (hv : u ≤ d) (hw : u ≤ w) :
    (sqLow S q d w).comp (S.send 1 u w) = S.send 1 u d :=
  (sq_exists_low S q d w).choose_spec.2.1 u hv hw

theorem sqLow_right {u : ℝ} (hw : u + d ≤ w) :
    (sqLow S q d w).comp (S.send (scriptPow D q d) u w) = 0 :=
  (sq_exists_low S q d w).choose_spec.2.2 u hw

theorem sqLow_short (hw : w ≤ d) : sqLow S q d w = S.send 1 w d := by
  rw [← sqLow_left S q hw le_rfl, cab_send_one_self]; rfl

theorem sqLow_self (d : ℝ) : sqLow S q d d = 1 := by
  rw [sqLow_short S q le_rfl, cab_send_one_self]

theorem sqLow_prefix (d : ℝ) (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = sqLow S q d v := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Hom.assoc, cab_send_one_trans S.toCabinetFull hv hw, sqLow_left S q hu (hv.trans hw),
      sqLow_left S q hu hv]
  · have hc := cab_one_comp_send S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1 hw (script_wc_pow q hd hu)
    rw [Hom.assoc, hc, sqLow_right S q (by linarith), sqLow_right S q hu]

theorem sqLow_ker (hd : 0 ≤ d) (w : ℝ) :
    (sqLow S q d w).ker = (S.send (scriptPow D q d) (w - d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
    rw [Hom.mem_ker, map_add, ← Hom.comp_apply, sqLow_left S q hu hw,
      ← Hom.comp_apply (sqLow S q d w), sqLow_right S q (sub_add_cancel _ _).le,
      Hom.zero_apply, add_zero] at hx
    have : a = 0 := cab_send_one_inj S.toCabinetFull hu (hx.trans (map_zero _).symm)
    rw [this, map_zero, zero_add]
    exact Hom.mem_range.mpr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Hom.mem_range.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun (sqLow_right S q (sub_add_cancel _ _).le) b)

def sqEmit (d : ℝ) (f : D.R) (w : ℝ) : Hom (S.V w).obj (S.V d).obj :=
  (sqLow S q d (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))

theorem sqLow_emit (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = sqEmit S q d f v := by
  rw [sqEmit, ← sqLow_prefix S q d hw, Hom.assoc, cab_one_comp_send S.toCabinetFull hf hw le_rfl]

theorem sqEmit_prefix (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v ≤ w) :
    (sqEmit S q d f w).comp (S.send 1 v w) = sqEmit S q d f v := by
  rw [sqEmit, Hom.assoc, cab_send_comp_one S.toCabinetFull hf le_rfl hw,
    sqLow_emit S q d hf (by linarith)]

def sqLowAct (d : ℝ) (f : D.R) : Hom (S.V d).obj (S.V d).obj := sqEmit S q d f d

theorem sqLow_send (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = (sqLowAct S q d f).comp (sqLow S q d v) := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [sqLow_emit S q d hf hw, sqEmit_prefix S q d hf hv, Hom.assoc, sqLow_left S q hu hv,
      sqLowAct, sqEmit_prefix S q d hf hu]
  · have hs : u + Op.cost D.n f + d ≤ w := by linarith
    have hc := cab_send_comm S.toCabinetFull (f := f) (g := scriptPow D q d) hf (op_good_qpow q hd).1
      (script_scalar_commute (script_scalar_pow D q d) f).symm hw
      (script_wc_pow q hd hu) (script_wc_pow q hd hs) le_rfl
    rw [Hom.assoc (sqLowAct S q d f), sqLow_right S q hu, hom_comp_zero, Hom.assoc,
      hc, ← Hom.assoc, sqLow_right S q hs, hom_zero_comp]

end LowHelpers

end Conjectures.Bsd.ShaAvTapeP457Saturation

end
end

section
/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Saturation

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvTapeFull
open OAI.NumberTheory.ShaFiniteness.Tape (Slope)

section ModulesAndSections
open Stage.Obj
variable {D : Script} {S : SquareFull D}

private def sqNeutral (S : SquareFull D) (T : S.Sections) : Prop :=
  ∀ w, (S.V w).Neutral (T w)

private theorem sq_module_bot (S : SquareFull D) : S.Module ⊥ :=
  fun _ _ _ _ _ _ => (Hom.map_bot _).le

private theorem sq_neutral_bot (S : SquareFull D) : sqNeutral S ⊥ :=
  fun w => WC.Bundle.deg_bot (S.V w)

private theorem sq_module_inf {T U : S.Sections} (h : S.Module T) (k : S.Module U) :
    S.Module (T ⊓ U) := by
  intro f hf hsc v w hw
  rw [Pi.inf_apply, Pi.inf_apply]
  exact le_inf ((Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Hom.map_mono _ inf_le_right).trans (k hf hsc hw))

private theorem sq_module_sup {T U : S.Sections} (h : S.Module T) (k : S.Module U) :
    S.Module (T ⊔ U) := by
  intro f hf hsc v w hw
  rw [Pi.sup_apply, Pi.sup_apply, Hom.map_sup]
  exact sup_le_sup (h hf hsc hw) (k hf hsc hw)

private theorem sq_neutral_inf {T U : S.Sections} (h : sqNeutral S T) (k : sqNeutral S U) :
    sqNeutral S (T ⊓ U) :=
  fun w => wc_neutral_inf (S.neutral w) (h w) (k w)

private theorem sq_neutral_sup {T U : S.Sections} (h : sqNeutral S T) (k : sqNeutral S U) :
    sqNeutral S (T ⊔ U) :=
  fun w => wc_neutral_sup (S.neutral w) (h w) (k w)

private theorem sq_module_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply, iSup_apply, hom_map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

private theorem sq_neutral_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, sqNeutral S (F i)) :
    sqNeutral S (⨆ i, F i) := by
  intro w; rw [iSup_apply]
  exact wc_neutral_iSup (S.neutral w) fun i => h i w

private theorem sq_mod_one {T : S.Sections} (h : S.Module T) {v w : ℝ} (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D) (script_wc_one hw)

private theorem sq_mod_pow {T : S.Sections} (h : S.Module T) (q : Nat.Primes)
    {d v w : ℝ} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).map (T v) ≤ T w :=
  h (op_good_qpow q hd).1 (script_scalar_pow D q d) (script_wc_pow q hd hw)

private theorem sq_mod_len_mono {T : S.Sections} (h : S.Module T) :
    Monotone (fun w => len (T w)) :=
  fun _ _ hw =>
    (Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hw) _).symm.trans_le
      (len_mono (sq_mod_one h hw))

private theorem sq_len_radix (S : SquareFull D) (q : Nat.Primes) {v w u : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : u = v + w)
    (U : (S.V v).obj.Cut) (V : (S.V w).obj.Cut) :
    len ((S.send 1 v u).map U ⊔ (S.send (scriptPow D q v) w u).map V) = len U + len V := by
  have a : v ≤ u := by linarith
  have b : w + v ≤ u := by linarith
  have l := len_val ((S.send 1 v u).map U) ((S.send (scriptPow D q v) w u).map V)
  rw [Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull a),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hv b),
    bot_unique (le_trans (inf_le_inf (Hom.map_le_range ..) (Hom.map_le_range ..))
      (S.radix q hv hw hu).le),
    Cut.len_bot, zero_add] at l
  exact l

private theorem sq_mod_len_add {T : S.Sections} (h : S.Module T) {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    len (T v) + len (T w) ≤ len (T (v + w)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h1 : (S.send 1 v (v + w)).map (T v) ≤ T (v + w) := sq_mod_one h (by linarith)
  have h2 : (S.send (scriptPow D q v) w (v + w)).map (T w) ≤ T (v + w) :=
    sq_mod_pow h q hv (by linarith)
  have hl := sq_len_radix S q hv hw (rfl : v + w = v + w) (T v) (T w)
  exact hl.symm.le.trans (len_mono (sup_le h1 h2))

private def sqForward (S : SquareFull D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f (w - c) w).map (T (w - c))

private def sqBackward (S : SquareFull D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f w (w + c)).comap (T (w + c))

private theorem sq_forward_le_iff (S : SquareFull D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c) := by
  constructor
  · intro h w; have := h (w + c); rwa [sqForward, add_sub_cancel_right] at this
  · intro h w; have := h (w - c); rwa [sub_add_cancel] at this

private theorem sq_forward_gc (S : SquareFull D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ T ≤ sqBackward S f c U := by
  rw [sq_forward_le_iff]
  exact forall_congr' fun _ => (S.send f _ _).gc _ _

private theorem sq_neutral_forward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : sqNeutral S T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    sqNeutral S (sqForward S f c T) :=
  fun _ => wc_neutral_map (S.neutral _) (S.neutral _)
    (S.send_integral hf (by linarith)) (h _)

private theorem sq_neutral_backward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : sqNeutral S T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    sqNeutral S (sqBackward S f c T) :=
  fun _ => wc_neutral_comap (S.neutral _) (S.neutral _)
    (S.send_integral hf (by linarith)) (h _)

private theorem sq_module_forward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    S.Module (sqForward S f c T) := by
  intro g hg hsc v w hw
  have h' : v - c + Op.cost D.n g ≤ w - c := by linarith
  unfold sqForward
  rw [← Hom.comp_map, cab_send_comm S.toCabinetFull hg hf (script_scalar_commute hsc f)
    hw (by linarith) (by linarith) h', Hom.comp_map]
  exact Hom.map_mono _ (h hg hsc h')

private theorem sq_module_backward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    S.Module (sqBackward S f c T) := by
  intro g hg hsc v w hw
  have h' : v + c + Op.cost D.n g ≤ w + c := by linarith
  unfold sqBackward
  refine ((S.send f w (w + c)).gc _ _).mp ?_
  rw [← Hom.comp_map,
    cab_send_comm S.toCabinetFull hf hg (script_scalar_commute hsc f).symm
      (by linarith) hw h' (by linarith), Hom.comp_map]
  exact (Hom.map_mono _ (((S.send f v (v + c)).gc _ _).mpr le_rfl)).trans (h hg hsc h')

private def sqSample (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) :
    (S.V d).obj.Cut :=
  ⨆ w, (sqLow S q d w).map (T w)

private theorem sq_low_le_sample (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) (w : ℝ) :
    (sqLow S q d w).map (T w) ≤ sqSample S q d T :=
  le_iSup (fun v => (sqLow S q d v).map (T v)) w

private theorem sq_le_sample (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) :
    T d ≤ sqSample S q d T := by
  have := sq_low_le_sample S q d T d
  rwa [sqLow_self, hom_one_map] at this

private theorem sq_sample_mono (S : SquareFull D) (q : Nat.Primes) (d : ℝ) :
    Monotone (sqSample S q d) :=
  fun _ _ h => iSup_mono fun w => Hom.map_mono _ (h w)

private theorem sq_lowAct_sample (S : SquareFull D) (q : Nat.Primes) (d : ℝ)
    {T U : S.Sections} {f : D.R} {c : ℝ} (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c)
    (h : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (sqLowAct S q d f).map (sqSample S q d T) ≤ sqSample S q d U := by
  rw [sqSample, hom_map_iSup]
  refine iSup_le fun w => ?_
  rw [← Hom.comp_map, ← sqLow_send S q d hf (add_le_add_right hc w), Hom.comp_map]
  exact (Hom.map_mono _ (h w)).trans (sq_low_le_sample ..)

private theorem sq_mod_stable_sample {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    {f : D.R} (h : S.Module T) (hf : Op.Good D.n f) (hsc : OpScalar f) :
    (sqLowAct S q d f).map (sqSample S q d T) ≤ sqSample S q d T :=
  sq_lowAct_sample S q d hf le_rfl (fun _ => h hf hsc le_rfl)

private theorem sq_neutral_sample {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    (h : sqNeutral S T) : (S.V d).Neutral (sqSample S q d T) :=
  wc_neutral_iSup (S.neutral d) fun w =>
    wc_neutral_map (S.neutral w) (S.neutral d) (sqLow_integral S q d w) (h w)

private theorem sq_mod_mono_low {T : S.Sections} (q : Nat.Primes) (d : ℝ)
    (h : S.Module T) : Monotone (fun w => (sqLow S q d w).map (T w)) := by
  intro v w hw; dsimp only
  rw [← sqLow_prefix S q d hw, Hom.comp_map]
  exact Hom.map_mono _ (sq_mod_one h hw)

private theorem sq_len_low (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (T : S.Sections) (hw : v + d = w) :
    len ((sqLow S q d w).map (T w)) =
      len (T w) - len ((S.send (scriptPow D q d) v w).comap (T w)) := by
  rw [Hom.len_map, AR.gap_eq, sqLow_ker S q hd, show w - d = v by linarith, inf_comm,
    ← Hom.map_comap, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd hw.le)]

private def sqTestLow (S : SquareFull D) (q : Nat.Primes) (U : S.Sections) : S.Sections :=
  fun w => ⨅ d, (sqLow S q d w).comap (sqSample S q d U)

private theorem sq_le_testLow_iff (S : SquareFull D) (q : Nat.Primes) (T U : S.Sections) :
    T ≤ sqTestLow S q U ↔ ∀ d, sqSample S q d T ≤ sqSample S q d U := by
  change (∀ w, T w ≤ _) ↔ _
  simp only [sqTestLow, le_iInf_iff, sqSample, iSup_le_iff]
  rw [forall_comm]
  exact forall_congr' fun _ => forall_congr' fun _ => ((sqLow S q _ _).gc _ _).symm

private theorem sq_le_testLow (S : SquareFull D) (q : Nat.Primes) (U : S.Sections) :
    U ≤ sqTestLow S q U :=
  (sq_le_testLow_iff S q U U).mpr fun _ => le_rfl

private theorem sq_testLow_le (S : SquareFull D) (q : Nat.Primes) (U : S.Sections) (w : ℝ) :
    sqTestLow S q U w ≤ sqSample S q w U := by
  refine (iInf_le (fun d => (sqLow S q d w).comap (sqSample S q d U)) w).trans ?_
  rw [sqLow_self]
  exact le_rfl

private theorem sq_neutral_testLow {U : S.Sections} (q : Nat.Primes) (h : sqNeutral S U) :
    sqNeutral S (sqTestLow S q U) := fun w => by
  have hcl := wc_isClosed_neutral (S.neutral w)
  have hfin : ∀ s : Finset ℝ,
      (S.V w).Neutral (s.inf (fun d => (sqLow S q d w).comap (sqSample S q d U))) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact (S.neutral w).top
    | insert a s ha ih =>
      rw [Finset.inf_insert]
      exact wc_neutral_inf (S.neutral w)
        (wc_neutral_comap (S.neutral w) (S.neutral a) (sqLow_integral S q a w) (sq_neutral_sample q a h)) ih
  have htend : Tendsto (fun s : Finset ℝ => s.inf (fun d => (sqLow S q d w).comap (sqSample S q d U)))
      atTop (𝓝 (⨅ d, (sqLow S q d w).comap (sqSample S q d U))) := by
    have : (⨅ s : Finset ℝ, s.inf (fun d => (sqLow S q d w).comap (sqSample S q d U))) =
        ⨅ d, (sqLow S q d w).comap (sqSample S q d U) :=
      le_antisymm (le_iInf fun i => iInf_le_of_le {i} (by simp))
        (le_iInf fun _ => Finset.le_inf fun i _ => iInf_le _ i)
    rw [← this]
    exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)
  exact hcl.mem_of_tendsto htend (.of_forall hfin)

private theorem sq_module_testLow {U : S.Sections} (q : Nat.Primes) (h : S.Module U) :
    S.Module (sqTestLow S q U) := by
  intro f hf hsc v w hw
  refine le_iInf fun d => ?_
  rw [(S.send f v w).gc, ← Hom.comp_comap, sqLow_send S q d hf hw, Hom.comp_comap]
  refine (iInf_le _ d).trans ?_
  exact Hom.comap_mono _ (((sqLowAct S q d f).gc _ _).mp (sq_mod_stable_sample q d h hf hsc))

end ModulesAndSections

section TapeSatProof
open Stage.Obj
variable {D : Script} {S : SquareFull D} (t : TapeFull S)

private theorem sat_module' (X : t.Cut) : S.Module (t.sat X) := by
  have : t.sat X = ⨆ (T : S.Sections) (_ : S.Module T) (_ : sqNeutral S T) (_ : t.generic T ≤ X), T := by
    funext w; simp [TapeFull.sat, sqNeutral, WC.Bundle.Neutral, iSup_apply]
  rw [this]
  exact sq_module_iSup fun _ => sq_module_iSup fun h => sq_module_iSup fun _ => sq_module_iSup fun _ => h

private theorem neutral_sat' (X : t.Cut) : sqNeutral S (t.sat X) := by
  have : t.sat X = ⨆ (T : S.Sections) (_ : S.Module T) (_ : sqNeutral S T) (_ : t.generic T ≤ X), T := by
    funext w; simp [TapeFull.sat, sqNeutral, WC.Bundle.Neutral, iSup_apply]
  rw [this]
  exact sq_neutral_iSup fun _ => sq_neutral_iSup fun _ => sq_neutral_iSup fun h => sq_neutral_iSup fun _ => h

private theorem le_sat_of_neutral' {X : t.Cut} {T : S.Sections}
    (h : S.Module T) (hn : sqNeutral S T) (k : t.generic T ≤ X) : T ≤ t.sat X := fun w =>
  le_iSup_of_le T (le_iSup_of_le h (le_iSup_of_le hn (le_iSup_of_le k le_rfl)))

private theorem sat_mono' : Monotone t.sat := fun _ _ h w =>
  iSup_le fun _ => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => le_sat_of_neutral' t hT hn (k.trans h) w

variable (hr : RegisterOk t)
include hr

private theorem take_mono' : Monotone t.take :=
  fun _ _ h => inf_eq_left.mp (by rw [← hr.take_inf, inf_eq_left.mpr h])

private theorem generic_mono' : Monotone t.generic :=
  fun _ _ h => take_mono' t hr (fun _ => Hom.map_mono _ (h _))

private theorem generic_bot' : t.generic ⊥ = ⊥ := by
  rw [TapeFull.generic, show S.evalLong ⊥ = ⊥ from funext fun _ => Hom.map_bot _, hr.take_bot]

private theorem generic_inf' (U V : S.Sections) :
    t.generic (U ⊓ V) = t.generic U ⊓ t.generic V := by
  unfold TapeFull.generic
  rw [← hr.take_inf]
  exact congrArg t.take (funext fun n => hom_map_inf_of_injective (sq_ev_long S n).1 _ _)

private theorem generic_sup' (U V : S.Sections) :
    t.generic (U ⊔ V) = t.generic U ⊔ t.generic V := by
  unfold TapeFull.generic
  rw [← hr.take_sup]
  exact congrArg t.take (funext fun _ => Hom.map_sup ..)

private theorem len_generic_of_slope' {T : S.Sections} {r : ℝ}
    (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine hr.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    (fun n => ?_)
  rw [SquareFull.evalLong, Hom.len_map_of_injective (sq_ev_long S n).1]
  rfl

private theorem slope_generic' {T : S.Sections} (h : S.Module T) :
    Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r, hr'⟩ := Slope.exists_superadditive (Cut.len_nonneg _) (sq_mod_len_mono h)
    (fun _ _ => sq_mod_len_add h) (fun _ hw => sq_V_len_le S hw _)
  rwa [len_generic_of_slope' t hr hr']

private theorem len_le_generic' {T : S.Sections} (h : S.Module T) {w : ℝ} (hw : 0 ≤ w) :
    len (T w) ≤ w * len (t.generic T) :=
  (slope_generic' t hr h).lower hw (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact sq_mod_len_add h hx hw)

private theorem len_generic_le' {T : S.Sections} (h : S.Module T) {r : ℝ}
    (k : ∀ w, 0 ≤ w → len (T w) ≤ w * r) : len (t.generic T) ≤ r :=
  (slope_generic' t hr h).le (Slope.linear _) ((eventually_ge_atTop 0).mono k)

private theorem generic_iSup' {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {U : ι → S.Sections} (hm : Monotone U) (h : ∀ i, S.Module (U i)) :
    t.generic (⨆ i, U i) = ⨆ i, t.generic (U i) := by
  refine (rank_eq (iSup_le fun i => generic_mono' t hr (le_iSup U i))
    (len_generic_le' t hr (sq_module_iSup h) ?_)).symm
  intro w hw
  rw [iSup_apply]
  refine rank_iSup_le (fun _ _ e => hm e w) (fun i => (len_le_generic' t hr (h i) hw).trans ?_)
  exact mul_le_mul_of_nonneg_left (len_mono (le_iSup (fun j => t.generic (U j)) i)) hw

private theorem generic_sat_le' (X : t.Cut) : t.generic (t.sat X) ≤ X := by
  let ι := {U : S.Sections // S.Module U ∧ sqNeutral S U ∧ t.generic U ≤ X}
  have : Nonempty ι := ⟨⊥, sq_module_bot S, sq_neutral_bot S, (generic_bot' t hr).le.trans bot_le⟩
  have : IsDirectedOrder ι := by
    constructor; intro U V
    refine ⟨⟨U.val ⊔ V.val, sq_module_sup U.property.1 V.property.1,
      sq_neutral_sup U.property.2.1 V.property.2.1, ?_⟩,
      le_sup_left (a := U.val), le_sup_right (b := V.val)⟩
    rw [generic_sup' t hr]
    exact sup_le U.property.2.2 V.property.2.2
  have e : t.sat X ≤ ⨆ i : ι, i.val := fun w =>
    iSup_le fun U => iSup_le fun hm => iSup_le fun hn => iSup_le fun k => by
      rw [iSup_apply]; exact le_iSup (fun i : ι => i.val w) ⟨U, hm, hn, k⟩
  refine (generic_mono' t hr e).trans ?_
  rw [generic_iSup' t hr (U := fun i : ι => i.val) (fun _ _ k => k) (fun i => i.property.1)]
  exact iSup_le fun i => i.property.2.2

private theorem generic_sat' {X : t.Cut} (hX : t.Small X) : t.generic (t.sat X) = X := by
  obtain ⟨c, h⟩ := hX
  refine rank_eq (generic_sat_le' t hr _) ((Slope.affine _ c).le
    (slope_generic' t hr (sat_module' t X)) (.of_forall fun w => ?_))
  exact sub_le_iff_le_add.mpr (h w)

private theorem sat_inf' (X Y : t.Cut) : t.sat (X ⊓ Y) = t.sat X ⊓ t.sat Y := by
  refine le_antisymm (le_inf (sat_mono' t inf_le_left) (sat_mono' t inf_le_right))
    (le_sat_of_neutral' t (sq_module_inf (sat_module' t X) (sat_module' t Y))
      (sq_neutral_inf (neutral_sat' t X) (neutral_sat' t Y)) ?_)
  rw [generic_inf' t hr]
  exact inf_le_inf (generic_sat_le' t hr X) (generic_sat_le' t hr Y)

private theorem generic_prefix' {T : S.Sections} {c : ℝ} (h : S.Module T) (hc : 0 ≤ c) :
    t.generic (sqForward S 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact generic_mono' t hr fun _ => sq_mod_one h (sub_le_self _ hc)
  · apply len_generic_of_slope' t hr
    have e : (fun w => len (sqForward S 1 c T w)) = fun w => len (T (w - c)) :=
      funext fun _ => Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (sub_le_self _ hc)) _
    rw [e]
    exact (slope_generic' t hr h).shift c

private theorem generic_forward' {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    t.generic (sqForward S f c T) = (t.act f).map (t.generic T) := by
  have hn : 0 ≤ c := (op_cost_nonneg (Fits.large D.S (n := D.n)) hf).trans hc
  rw [← generic_prefix' t hr h hn]
  unfold TapeFull.generic
  rw [← hr.take_act (op_good_rat hf)]
  refine congrArg t.take (funext fun n => ?_)
  simp only [SquareFull.evalLong, sqForward]
  rw [← Hom.comp_map, S.ev_send _ hf (by linarith), Hom.comp_map]
  congr 1
  rw [← Hom.comp_map, cab_ev_send_one S.toCabinetFull _ (sub_le_self _ hn)]

private theorem generic_map_le' {f : D.R} {T U : S.Sections} {c : ℝ}
    (hf : Op.Good D.n f) (h : S.Module T) (hc : Op.cost D.n f ≤ c)
    (k : ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c)) :
    (t.act f).map (t.generic T) ≤ t.generic U := by
  rw [← generic_forward' t hr h hf hc]
  exact generic_mono' t hr ((sq_forward_le_iff S f c T U).mpr k)

private theorem sat_backward' {f : D.R} {c : ℝ} (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) (Y : t.Cut) :
    t.sat ((t.act f).comap Y) = sqBackward S f c (t.sat Y) := by
  apply le_antisymm
  · rw [← sq_forward_gc]
    refine le_sat_of_neutral' t (sq_module_forward (sat_module' t _) hf hc)
      (sq_neutral_forward (neutral_sat' t _) hf hc) ?_
    rw [generic_forward' t hr (sat_module' t _) hf hc, (t.act f).gc]
    exact generic_sat_le' t hr _
  · have hm := sq_module_backward (sat_module' t Y) hf hc
    refine le_sat_of_neutral' t hm (sq_neutral_backward (neutral_sat' t _) hf hc) ?_
    rw [← (t.act f).gc, ← generic_forward' t hr hm hf hc]
    exact (generic_mono' t hr ((sq_forward_gc ..).mpr le_rfl)).trans (generic_sat_le' t hr _)

private theorem sat_act' {f : D.R} (hf : Op.Good D.n f) {w w' : ℝ}
    (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w') := by
  rw [sat_backward' t hr hf (show Op.cost D.n f ≤ w' - w by linarith), sqBackward, add_sub_cancel w w']

private theorem act_scalar_bijective' {f : D.R} (hf : Op.Rat D.n f)
    (hsc : OpScalar f) (hne : f ≠ 0) : Bijective (t.act f) := by
  obtain ⟨g, hg, -, l, r⟩ := script_inverse_scalar D hf hsc hne
  refine hom_bijective_of_comp (g := t.act g) ?_ ?_
  · change t.act g * t.act f = 1
    rw [← hr.act_mul hg hf, l, hr.act_one]
  · change t.act f * t.act g = 1
    rw [← hr.act_mul hf hg, r, hr.act_one]

private theorem stable_generic_good' {T : S.Sections} {f : D.R}
    (h : S.Module T) (hf : Op.Good D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) :=
  generic_map_le' t hr hf h le_rfl (fun _ => h hf hsc le_rfl)

private theorem stable_generic' {T : S.Sections} {f : D.R}
    (h : S.Module T) (hf : Op.Rat D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) := by
  obtain ⟨x, hx, hg, hgf⟩ := id hf
  have ine : (Op.scalar x : D.R) ≠ 0 := op_scalar_ne_zero hx
  have hgsc : OpScalar (Op.scalar x : D.R) := ⟨_, rfl⟩
  have hinj := (act_scalar_bijective' t hr (op_good_rat hg) hgsc ine).1
  have s := stable_generic_good' t hr h hgf (script_scalar_mul hgsc hsc)
  rw [TapeFull.Stable, hr.act_mul (op_good_rat hg) hf, hom_mul_map] at s
  have hst : (t.act (Op.scalar x)).map (t.generic T) = t.generic T := by
    have hle := stable_generic_good' t hr h hg hgsc
    apply eq_of_len_eq hle
    rw [Hom.len_map_of_injective hinj]
  have u := (t.act (Op.scalar x)).comap_mono (s.trans hst.symm.le)
  rwa [Hom.comap_map_of_injective hinj, Hom.comap_map_of_injective hinj] at u

private theorem stable_scalar' {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f)
    {X : t.Cut} (hX : t.Adm X) : t.Stable f X := by
  refine closure_minimal ?_ (hom_isClosed_stable (t.act f)) hX
  intro Y hY
  rw [← generic_sat' t hr hY]
  exact stable_generic' t hr (sat_module' t _) hf hsc

private theorem comap_sat_scalar' {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f)
    (hne : f ≠ 0) {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w := by
  refine le_antisymm ?_ (((S.send f w w').gc _ _).mp (sat_module' t Y hf hsc hw))
  rw [← sat_act' t hr hf hw]
  refine le_sat_of_neutral' t (sat_module' t _) (neutral_sat' t _) ?_ w
  have hinj := (act_scalar_bijective' t hr (op_good_rat hf) hsc hne).1
  have hst : (t.act f).map (t.generic (t.sat ((t.act f).comap Y))) =
      t.generic (t.sat ((t.act f).comap Y)) := by
    have hle := stable_generic_good' t hr (sat_module' t ((t.act f).comap Y)) hf hsc
    apply eq_of_len_eq hle
    rw [Hom.len_map_of_injective hinj]
  rw [← hst, (t.act f).gc]
  exact generic_sat_le' t hr _

private theorem len_sample_le' (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) {T : S.Sections}
    (h : S.Module T) : len (sqSample S q d T) ≤ d * len (t.generic T) := by
  refine rank_iSup_le (sq_mod_mono_low q d h) (fun w => (slope_generic' t hr h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (sq_mod_mono_low q d h (show w ≤ v + d by linarith))).trans ?_
  rw [sq_len_low S q hd T rfl]
  exact sub_le_sub_left (len_mono (((S.send (scriptPow D q d) v (v + d)).gc _ _).mp
    (sq_mod_pow h q hd le_rfl))) _

private theorem len_low_sat' (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (X : t.Cut) (v : ℝ) :
    len ((sqLow S q d (v + d)).map (t.sat X (v + d))) =
      len (t.sat X (v + d)) - len (t.sat X v) := by
  rw [sq_len_low S q hd _ rfl]
  have hc := comap_sat_scalar' t hr (f := scriptPow D q d) (op_good_qpow q hd).1
    (script_scalar_pow D q d) (script_pow_ne_zero D q d) (script_wc_pow q hd (show v + d ≤ v + d from le_rfl)) X
  rw [hc]

private theorem len_sample_sat' (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (X : t.Cut) :
    len (sqSample S q d (t.sat X)) = d * len (t.generic (t.sat X)) := by
  refine (len_sample_le' t hr q hd (sat_module' t X)).antisymm
    ((slope_generic' t hr (sat_module' t X)).upper hd (.of_forall fun v => ?_))
  rw [add_comm (len _), ← sub_le_iff_le_add, ← len_low_sat' t hr q hd]
  exact len_mono (sq_low_le_sample ..)

private theorem generic_testLow' (q : Nat.Primes) {T : S.Sections} (h : S.Module T) :
    t.generic (sqTestLow S q T) = t.generic T :=
  (rank_eq (generic_mono' t hr (sq_le_testLow S q T))
    (len_generic_le' t hr (sq_module_testLow q h) fun _ hw =>
      (len_mono (sq_testLow_le S q T _)).trans (len_sample_le' t hr q hw h))).symm

private theorem testLow_sat' (q : Nat.Primes) (X : t.Cut) :
    sqTestLow S q (t.sat X) = t.sat X := by
  refine le_antisymm (le_sat_of_neutral' t (sq_module_testLow q (sat_module' t X))
    (sq_neutral_testLow q (neutral_sat' t X)) ?_) (sq_le_testLow S q _)
  rw [generic_testLow' t hr q (sat_module' t X)]
  exact generic_sat_le' t hr _

private theorem le_sat_iff_generic' {T : S.Sections} (h : S.Module T) (X : t.Cut) :
    T ≤ t.sat X ↔ t.generic T ≤ t.generic (t.sat X) := by
  refine ⟨fun H => generic_mono' t hr H, fun H => ?_⟩
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  rw [← testLow_sat' t hr q X, sq_le_testLow_iff]
  intro d
  rcases le_total d 0 with hd | hd
  · rw [cab_bot_V S.toCabinetFull hd (sqSample S q d T)]
    exact bot_le
  refine (sq_sample_mono S q d (show T ≤ T ⊔ t.sat X from le_sup_left)).trans
    (rank_eq (sq_sample_mono S q d le_sup_right)
      ((len_sample_le' t hr q hd (sq_module_sup h (sat_module' t X))).trans ?_)).ge
  rw [generic_sup' t hr, sup_eq_right.mpr H, len_sample_sat' t hr q hd]

end TapeSatProof

end Conjectures.Bsd.ShaAvTapeP457Saturation

/-- Main theorem for `L-bsd-sha-av-tape-p457-saturation` (`BlockTape2Saturation`). -/
theorem Conjectures.Bsd.ShaAvTapeP457SaturationFull : Conjectures.Bsd.ShaAvTapeFull.BlockTape2Saturation :=
  ⟨fun {_D} _S t hr =>
    { generic_inf := Conjectures.Bsd.ShaAvTapeP457Saturation.generic_inf' t hr
      generic_sup := Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sup' t hr
      len_le_generic := fun h _ hw => Conjectures.Bsd.ShaAvTapeP457Saturation.len_le_generic' t hr h hw
      tendsto_generic := fun h => (Conjectures.Bsd.ShaAvTapeP457Saturation.slope_generic' t hr h).tendsto
      module_sat := Conjectures.Bsd.ShaAvTapeP457Saturation.sat_module' t
      deg_sat := Conjectures.Bsd.ShaAvTapeP457Saturation.neutral_sat' t
      sat_inf := Conjectures.Bsd.ShaAvTapeP457Saturation.sat_inf' t hr
      generic_sat_le := Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sat_le' t hr
      generic_sat := fun hX => Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sat' t hr hX
      le_sat := fun h hn k => Conjectures.Bsd.ShaAvTapeP457Saturation.le_sat_of_neutral' t h hn k
      le_sat_of_small := fun h hX k =>
        (Conjectures.Bsd.ShaAvTapeP457Saturation.le_sat_iff_generic' t hr h _).mpr (k.trans_eq (Conjectures.Bsd.ShaAvTapeP457Saturation.generic_sat' t hr hX).symm)
      sat_act := fun hf _ _ hw Y => Conjectures.Bsd.ShaAvTapeP457Saturation.sat_act' t hr hf hw Y
      comap_sat_scalar := fun hf hsc hne _ _ hw Y => Conjectures.Bsd.ShaAvTapeP457Saturation.comap_sat_scalar' t hr hf hsc hne hw Y
      stable_scalar := fun hf hsc _ hX => Conjectures.Bsd.ShaAvTapeP457Saturation.stable_scalar' t hr hf hsc hX
      generic_map_le := fun hf _ _ h _ hc k => Conjectures.Bsd.ShaAvTapeP457Saturation.generic_map_le' t hr hf h hc k }⟩

end
end

section
/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Generation

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2

/-! ## Rank-lattice and Stage helpers -/

theorem rank_eq {L : Type*} [RankLat L] {X Y : L} (h : X ≤ Y) (k : len Y ≤ len X) : X = Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r : ℝ} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

section StageHelpers
open Stage Stage.Obj
variable {C : Stage} {X Y Z : C.Obj}

theorem hom_bijective_of_comp {f : Hom X Y} {g : Hom Y X}
    (hl : g.comp f = X.id) (hr : f.comp g = Y.id) : Bijective f :=
  ⟨fun a b h => by
      have := congrArg g h
      change (g.comp f) a = (g.comp f) b at this
      rw [hl] at this; exact this,
   fun y => ⟨g y, by change (f.comp g) y = y; rw [hr]; rfl⟩⟩

theorem hom_surjective_of_injective [C.Full] {f : Hom X Y} (hi : Injective f)
    (hv : X.vol = Y.vol) : Surjective f := by
  rw [← Hom.range_eq_top]
  apply eq_of_len_eq le_top
  rw [Stage.Obj.len_top, ← Hom.map_top, Hom.len_map_of_injective hi, Stage.Obj.len_top, hv]

theorem hom_map_iSup [C.Full] {ι : Sort*} (f : Hom X Y) (U : ι → X.Cut) :
    f.map (⨆ i, U i) = ⨆ i, f.map (U i) :=
  f.gc.l_iSup

theorem hom_comap_iInf [C.Full] {ι : Sort*} (f : Hom X Y) (V : ι → Y.Cut) :
    f.comap (⨅ i, V i) = ⨅ i, f.comap (V i) :=
  f.gc.u_iInf

theorem hom_map_inf_of_injective {f : Hom X Y} (hi : Injective f) (U V : X.Cut) :
    f.map (U ⊓ V) = f.map U ⊓ f.map V := by
  apply le_antisymm (le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right))
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Hom.mem_map.mp hy.1
  obtain ⟨v, hv, e⟩ := Hom.mem_map.mp hy.2
  exact Hom.mem_map.mpr ⟨u, ⟨hu, (hi e) ▸ hv⟩, rfl⟩

theorem hom_isClosed_stable [C.Full] {X : C.Obj} (f : Hom X X) :
    IsClosed {U : X.Cut | f.map U ≤ U} := by
  have e : {U : X.Cut | f.map U ≤ U} = {U : X.Cut | len (f.map U) ≤ len (f.map U ⊓ U)} :=
    Set.ext fun U => ⟨fun h => len_mono (le_inf le_rfl h),
      fun h => by
        show f.map U ≤ U
        rw [← eq_of_len_eq inf_le_left ((len_mono inf_le_left).antisymm h)]
        exact inf_le_right⟩
  rw [e]
  exact isClosed_le (continuous_len.comp f.continuous_map)
    (continuous_len.comp (continuous_inf.comp (f.continuous_map.prodMk continuous_id)))

theorem hom_comp_add (f : Hom Y Z) (g h : Hom X Y) :
    f.comp (g + h) = f.comp g + f.comp h :=
  Hom.ext fun x => map_add f (g x) (h x)

theorem hom_comp_zero (f : Hom Y Z) : f.comp (0 : Hom X Y) = 0 :=
  Hom.ext fun _ => map_zero f

theorem hom_zero_comp (f : Hom X Y) : (0 : Hom Y Z).comp f = 0 :=
  Hom.ext fun _ => rfl

theorem hom_one_map (U : X.Cut) : (1 : Hom X X).map U = U := by
  apply Cut.ext; intro x; rw [Hom.mem_map]
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem hom_mul_map (f g : Hom X X) (U : X.Cut) : (f * g).map U = f.map (g.map U) :=
  Hom.comp_map f g U

theorem wc_neutral_iSup {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A : W.Bundle} (ha : A.Semistable) {ι : Sort*} {F : ι → A.obj.Cut}
    (h : ∀ i, A.Neutral (F i)) : A.Neutral (⨆ i, F i) := by
  have hcl := wc_isClosed_neutral ha
  have hfin : ∀ s : Finset (PLift ι), A.Neutral (s.sup (fun i => F i.down)) := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => exact WC.Bundle.deg_bot A
    | insert a s ha' ih =>
      rw [Finset.sup_insert]
      exact wc_neutral_sup ha (h a.down) ih
  have htend : Tendsto (fun s : Finset (PLift ι) => s.sup (fun i => F i.down))
      atTop (𝓝 (⨆ i : PLift ι, F i.down)) := by
    have : (⨆ s : Finset (PLift ι), s.sup (fun i => F i.down)) = ⨆ i : PLift ι, F i.down :=
      le_antisymm (iSup_le fun _ => Finset.sup_le fun i _ => le_iSup (fun j : PLift ι => F j.down) i)
        (iSup_le fun i => le_iSup_of_le {i} (by simp))
    rw [← this]
    exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
  have hmem := hcl.mem_of_tendsto htend (.of_forall hfin)
  simpa [iSup_plift_down] using hmem

end StageHelpers

/-! ## Sending sections in a SquareFull (from FrameSend) -/

section SendHelpers
open Stage.Obj
variable {D : Script}

theorem cab_exists_long (C : CabinetFull D) (w : ℝ) : ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by
    have hpos : (0 : ℝ) < (Stamp.long n).toBand.ell := (Stamp.long n).toBand.ell_pos
    change w ≤ (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1)
    rw [div_one, Real.log_exp]
    linarith⟩

theorem cab_ev_ext (C : CabinetFull D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

theorem cab_ev_send_apply (C : CabinetFull D) (s : C.menu) {f : D.R}
    (hf : Op.Good D.n f) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem cab_send_add (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {v w : ℝ} (h : v + Op.cost D.n f ≤ w) (k : v + Op.cost D.n g ≤ w) :
    C.send (f + g) v w = C.send f v w + C.send g v w :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_add hf hg).1 (script_wc_add hf hg h k),
      Hom.add_apply, map_add, cab_ev_send_apply C s hf h, cab_ev_send_apply C s hg k,
      baction_vert_add (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_mul (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg).1 (script_wc_mul hf hg hv hu),
      Hom.comp_apply, cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_comm (C : CabinetFull D) {f g : D.R} (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hc : Commute f g) {u v v' w : ℝ}
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v)
    (hv' : v' + Op.cost D.n g ≤ w) (hu' : u + Op.cost D.n f ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← cab_send_mul C hf hg hv hu, ← cab_send_mul C hg hf hv' hu', hc.eq]

theorem cab_send_inj_of (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    (hi : ∀ s, Injective ((C.slot s).vert f)) {v w : ℝ} (hw : v + Op.cost D.n f ≤ w) :
    Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

theorem cab_send_pow_inj (C : CabinetFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd).1
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

theorem cab_ev_send_one (C : CabinetFull D) (s : C.menu) {v w : ℝ} (hw : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw),
    baction_vert_one (C.slot s).toBAction]
  rfl

theorem cab_send_one_inj (C : CabinetFull D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C (op_good_one (Fits.large D.S (n := D.n))).1
    (fun s => by rw [baction_vert_one (C.slot s).toBAction]; exact injective_id)
    (script_wc_one hw)

theorem cab_send_one_self (C : CabinetFull D) (w : ℝ) : C.send 1 w w = 1 :=
  Hom.ext fun x => cab_ev_ext C fun s => DFunLike.congr_fun (cab_ev_send_one C s le_rfl) x

theorem cab_send_comp_one (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf (op_good_one (Fits.large D.S (n := D.n))).1 hv (script_wc_one hu), mul_one]

theorem cab_one_comp_send (C : CabinetFull D) {f : D.R} (hf : Op.Good D.n f)
    {u v w : ℝ} (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C (op_good_one (Fits.large D.S (n := D.n))).1 hf (script_wc_one hv) hu, one_mul]

theorem cab_send_one_trans (C : CabinetFull D) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  cab_send_comp_one C (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hv) hu

theorem cab_subsingleton_V (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) : Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2, Nat.prime_two⟩ le_rfl le_rfl (add_zero (0 : ℝ)).symm
  rw [show scriptPow D ⟨2, Nat.prime_two⟩ 0 = 1 from script_pow_zero D _, cab_send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Cut.mem_bot.mp (by rw [← h]; exact Hom.mem_range.mpr ⟨x, rfl⟩)
  exact ⟨fun _ _ => cab_send_one_inj C hw ((z _).trans (z _).symm)⟩

theorem cab_bot_V (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) : U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Cut.mem_bot.mpr ((cab_subsingleton_V C hw).elim ..))

theorem sq_V_vol_eq (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) : (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem sq_V_len_le (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) (U : (S.V w).obj.Cut) : len U ≤ w :=
  U.len_le_vol.trans_eq (sq_V_vol_eq S hw)

theorem sq_ev_long (S : SquareFull D) (n : ℕ) : Bijective (S.ev (S.long n) ((n : ℝ) + 1)) := by
  have hw : (S.long n).val.width = (n : ℝ) + 1 := by
    change (4 * ((n : ℝ) + 1)) * Real.log (Real.exp (1 / 4) / 1) = (n : ℝ) + 1
    rw [div_one, Real.log_exp]; ring
  have hi : Injective (S.ev (S.long n) ((n : ℝ) + 1)) := S.inj (S.long n) hw.ge
  exact ⟨hi, hom_surjective_of_injective hi ((sq_V_vol_eq S (by positivity)).trans (hw.symm.trans (S.slot_vol _).symm))⟩

theorem sq_radix_sup (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (scriptPow D q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (scriptPow D q d) v w).range
  rw [S.radix q hd hv hw, Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [Stage.Obj.len_top, sq_V_vol_eq S (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hd]
  have b : len (S.send (scriptPow D q d) v w).range = v := by
    rw [← Hom.map_top, Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith)),
      Stage.Obj.len_top, sq_V_vol_eq S hv]
  linarith

end SendHelpers

/-! ## Prefix projection and low-digit action (from TapeFull.{Low, LowAct}) -/

section LowHelpers
open Stage.Obj
variable {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}

private theorem sq_split_two (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (scriptPow D q d) (w - d) w b = x := by
  have e := sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Cut.mem_top
  rw [← e] at hx
  obtain ⟨_, ha, _, hb, h⟩ := Cut.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Hom.mem_range.mp ha
  obtain ⟨b, rfl⟩ := Hom.mem_range.mp hb
  exact ⟨a, b, h⟩

theorem sq_split_radix (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ u ≤ d, u ≤ w ∧ ∃ a b, S.send 1 u w a + S.send (scriptPow D q d) (w - d) w b = x := by
  rcases le_total d w with h | h
  · exact ⟨_, le_rfl, h, sq_split_two S q hd h x⟩
  · exact ⟨w, h, le_rfl, x, 0, by rw [cab_send_one_self, map_zero, add_zero]; rfl⟩

theorem sq_eq_radix (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : Hom (S.V w).obj Z}
    (l : ∀ u, u ≤ d → u ≤ w → f.comp (S.send 1 u w) = g.comp (S.send 1 u w))
    (r : ∀ u, u + d ≤ w →
      f.comp (S.send (scriptPow D q d) u w) = g.comp (S.send (scriptPow D q d) u w)) :
    f = g := by
  apply Hom.ext; intro x
  obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
  rw [map_add, map_add, ← Hom.comp_apply, l u hu hw,
    ← Hom.comp_apply f, r _ (sub_add_cancel _ _).le]
  rfl

private theorem sq_low_long (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (scriptPow D q d) (w - d) w) = 0 := by
  let F : Hom (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj :=
    (S.send 1 d w).comp (Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj) +
    (S.send (scriptPow D q d) (w - d) w).comp (Stage.Obj.snd (S.V d).obj (S.V (w - d)).obj)
  have h1 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw))
    (WC.Bundle.integral_fst (S.V d) (S.V (w - d)))
  have h2 := WC.Bundle.Fee.comp
    (S.send_integral (op_good_qpow q hd).1 (script_wc_pow q hd (sub_add_cancel _ _).le))
    (WC.Bundle.integral_snd (S.V d) (S.V (w - d)))
  have hi : ((S.V d).prod (S.V (w - d))).Integral (S.V w) F := by
    have h12 := WC.Bundle.Fee.add h1 h2
    simp only [WC.Bundle.Fee, add_zero] at h12
    simpa only [WC.Bundle.Integral, WC.Bundle.Fee, scriptPow] using (by convert h12; congr!)
  have hs : Surjective F := fun x => by
    obtain ⟨a, b, h⟩ := sq_split_two S q hd hw x
    exact ⟨(a, b), h⟩
  have hj : Injective F := by
    have h := F.len_map ⊤
    rw [Hom.map_top, Hom.range_eq_top.mpr hs, gap_eq, top_inf_eq, Stage.Obj.len_top,
      Stage.Obj.len_top, Stage.Obj.vol_prod, sq_V_vol_eq S hd, sq_V_vol_eq S (sub_nonneg.mpr hw),
      sq_V_vol_eq S (hd.trans hw)] at h
    exact Hom.ker_eq_bot.mp (eq_of_len_eq bot_le (by rw [Cut.len_bot]; linarith)).symm
  let e : Stage.Obj.Iso (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj := ⟨F, hj, hs⟩
  have hss_prod := wc_semistable_prod (S.neutral d) (S.neutral (w - d))
  have hinv := wc_fee_integral_inverse hss_prod (S.neutral w) hi
    e.symm_apply_apply e.apply_symm_apply
  refine ⟨(Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj).comp e.symm.hom, ?_, ?_, ?_⟩
  · have hc := WC.Bundle.Fee.comp (WC.Bundle.integral_fst (S.V d) (S.V (w - d))) hinv
    simp only [WC.Bundle.Fee, add_zero] at hc
    simpa only [WC.Bundle.Integral, WC.Bundle.Fee] using (by convert hc; congr!)
  · exact Hom.ext fun a => by
      have h : e (a, 0) = S.send 1 d w a := by
        show (S.send 1 d w) a + (S.send (scriptPow D q d) (w - d) w) 0 = (S.send 1 d w) a
        rw [map_zero, add_zero]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (a, 0))
  · exact Hom.ext fun b => by
      have h : e (0, b) = S.send (scriptPow D q d) (w - d) w b := by
        show (S.send 1 d w) 0 + (S.send (scriptPow D q d) (w - d) w) b = (S.send (scriptPow D q d) (w - d) w) b
        rw [map_zero, zero_add]
      rw [Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply (0, b))

theorem sq_exists_low (d w : ℝ) : ∃ p : Hom (S.V w).obj (S.V d).obj, (S.V w).Integral (S.V d) p ∧
    (∀ u, u ≤ d → u ≤ w → p.comp (S.send 1 u w) = S.send 1 u d) ∧
    (∀ u, u + d ≤ w → p.comp (S.send (scriptPow D q d) u w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := cab_subsingleton_V S.toCabinetFull h
    exact ⟨0, WC.Bundle.integral_zero .., fun _ _ _ => Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h | h
  · refine ⟨S.send 1 w d, S.send_integral (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one h),
      fun _ _ hv => cab_send_one_trans S.toCabinetFull hv h, fun u hu => Hom.ext fun x => ?_⟩
    rw [(cab_subsingleton_V S.toCabinetFull (show u ≤ 0 by linarith)).elim x 0, map_zero, map_zero]
  obtain ⟨p, hp, l, r⟩ := sq_low_long S q hd h
  refine ⟨p, hp, fun u hu _ => ?_, fun u hu => ?_⟩
  · rw [← cab_send_one_trans S.toCabinetFull hu h, ← Hom.assoc, l]; rfl
  · have hc := cab_send_comp_one S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1
      (script_wc_pow q hd (sub_add_cancel w d).le) (show u ≤ w - d by linarith)
    rw [← hc, ← Hom.assoc, r, hom_zero_comp]

def sqLow (d w : ℝ) : Hom (S.V w).obj (S.V d).obj := (sq_exists_low S q d w).choose

theorem sqLow_integral (d w : ℝ) : (S.V w).Integral (S.V d) (sqLow S q d w) :=
  (sq_exists_low S q d w).choose_spec.1

theorem sqLow_left {u : ℝ} (hv : u ≤ d) (hw : u ≤ w) :
    (sqLow S q d w).comp (S.send 1 u w) = S.send 1 u d :=
  (sq_exists_low S q d w).choose_spec.2.1 u hv hw

theorem sqLow_right {u : ℝ} (hw : u + d ≤ w) :
    (sqLow S q d w).comp (S.send (scriptPow D q d) u w) = 0 :=
  (sq_exists_low S q d w).choose_spec.2.2 u hw

theorem sqLow_short (hw : w ≤ d) : sqLow S q d w = S.send 1 w d := by
  rw [← sqLow_left S q hw le_rfl, cab_send_one_self]; rfl

theorem sqLow_self (d : ℝ) : sqLow S q d d = 1 := by
  rw [sqLow_short S q le_rfl, cab_send_one_self]

theorem sqLow_prefix (d : ℝ) (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = sqLow S q d v := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Hom.assoc, cab_send_one_trans S.toCabinetFull hv hw, sqLow_left S q hu (hv.trans hw),
      sqLow_left S q hu hv]
  · have hc := cab_one_comp_send S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1 hw (script_wc_pow q hd hu)
    rw [Hom.assoc, hc, sqLow_right S q (by linarith), sqLow_right S q hu]

theorem sqLow_ker (hd : 0 ≤ d) (w : ℝ) :
    (sqLow S q d w).ker = (S.send (scriptPow D q d) (w - d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, hw, a, b, rfl⟩ := sq_split_radix S q hd x
    rw [Hom.mem_ker, map_add, ← Hom.comp_apply, sqLow_left S q hu hw,
      ← Hom.comp_apply (sqLow S q d w), sqLow_right S q (sub_add_cancel _ _).le,
      Hom.zero_apply, add_zero] at hx
    have : a = 0 := cab_send_one_inj S.toCabinetFull hu (hx.trans (map_zero _).symm)
    rw [this, map_zero, zero_add]
    exact Hom.mem_range.mpr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Hom.mem_range.mp hx
    exact Hom.mem_ker.mpr (DFunLike.congr_fun (sqLow_right S q (sub_add_cancel _ _).le) b)

def sqEmit (d : ℝ) (f : D.R) (w : ℝ) : Hom (S.V w).obj (S.V d).obj :=
  (sqLow S q d (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))

theorem sqLow_emit (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = sqEmit S q d f v := by
  rw [sqEmit, ← sqLow_prefix S q d hw, Hom.assoc, cab_one_comp_send S.toCabinetFull hf hw le_rfl]

theorem sqEmit_prefix (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v ≤ w) :
    (sqEmit S q d f w).comp (S.send 1 v w) = sqEmit S q d f v := by
  rw [sqEmit, Hom.assoc, cab_send_comp_one S.toCabinetFull hf le_rfl hw,
    sqLow_emit S q d hf (by linarith)]

def sqLowAct (d : ℝ) (f : D.R) : Hom (S.V d).obj (S.V d).obj := sqEmit S q d f d

theorem sqLow_send (d : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = (sqLowAct S q d f).comp (sqLow S q d v) := by
  rcases le_total d 0 with h | hd
  · exact Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [sqLow_emit S q d hf hw, sqEmit_prefix S q d hf hv, Hom.assoc, sqLow_left S q hu hv,
      sqLowAct, sqEmit_prefix S q d hf hu]
  · have hs : u + Op.cost D.n f + d ≤ w := by linarith
    have hc := cab_send_comm S.toCabinetFull (f := f) (g := scriptPow D q d) hf (op_good_qpow q hd).1
      (script_scalar_commute (script_scalar_pow D q d) f).symm hw
      (script_wc_pow q hd hu) (script_wc_pow q hd hs) le_rfl
    rw [Hom.assoc (sqLowAct S q d f), sqLow_right S q hu, hom_comp_zero, Hom.assoc,
      hc, ← Hom.assoc, sqLow_right S q hs, hom_zero_comp]

end LowHelpers

end Conjectures.Bsd.ShaAvTapeP457Generation

end
end

section
/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457Generation

open Filter Topology Function
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvTapeFull
open OAI.NumberTheory.ShaFiniteness.Tape (Slope)

section ModuleHelpers
open Stage.Obj
variable {D : Script} {S : SquareFull D}

private theorem sq_module_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply, iSup_apply, hom_map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

private theorem sq_mod_one {T : S.Sections} (h : S.Module T) {v w : ℝ} (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D) (script_wc_one hw)

private theorem sq_mod_pow {T : S.Sections} (h : S.Module T) (q : Nat.Primes)
    {d v w : ℝ} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).map (T v) ≤ T w :=
  h (op_good_qpow q hd).1 (script_scalar_pow D q d) (script_wc_pow q hd hw)

private theorem sq_mod_len_mono {T : S.Sections} (h : S.Module T) :
    Monotone (fun w => len (T w)) :=
  fun _ _ hw =>
    (Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hw) _).symm.trans_le
      (len_mono (sq_mod_one h hw))

private theorem sq_len_radix (S : SquareFull D) (q : Nat.Primes) {v w u : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hu : u = v + w)
    (U : (S.V v).obj.Cut) (V : (S.V w).obj.Cut) :
    len ((S.send 1 v u).map U ⊔ (S.send (scriptPow D q v) w u).map V) = len U + len V := by
  have a : v ≤ u := by linarith
  have b : w + v ≤ u := by linarith
  have l := len_val ((S.send 1 v u).map U) ((S.send (scriptPow D q v) w u).map V)
  rw [Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull a),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hv b),
    bot_unique (le_trans (inf_le_inf (Hom.map_le_range ..) (Hom.map_le_range ..))
      (S.radix q hv hw hu).le),
    Cut.len_bot, zero_add] at l
  exact l

private theorem sq_mod_len_add {T : S.Sections} (h : S.Module T) {v w : ℝ}
    (hv : 0 ≤ v) (hw : 0 ≤ w) :
    len (T v) + len (T w) ≤ len (T (v + w)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have h1 : (S.send 1 v (v + w)).map (T v) ≤ T (v + w) := sq_mod_one h (by linarith)
  have h2 : (S.send (scriptPow D q v) w (v + w)).map (T w) ≤ T (v + w) :=
    sq_mod_pow h q hv (by linarith)
  exact (sq_len_radix S q hv hw (rfl : v + w = v + w) (T v) (T w)).symm.le.trans
    (len_mono (sup_le h1 h2))

private theorem sq_map_le_gen (S : SquareFull D) (T : S.Sections) (s : ℝ) {f : D.R}
    (hf : Op.Good D.n f) (hsc : OpScalar f) {w : ℝ} (hw : s + Op.cost D.n f ≤ w) :
    (S.send f s w).map (T s) ≤ S.gen T s w :=
  le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le hsc (le_iSup_of_le hw le_rfl)))

private theorem sq_gen_le_iff (S : SquareFull D) (T : S.Sections) (s w : ℝ) (U : (S.V w).obj.Cut) :
    S.gen T s w ≤ U ↔ ∀ {f : D.R}, Op.Good D.n f → OpScalar f → s + Op.cost D.n f ≤ w →
      (S.send f s w).map (T s) ≤ U :=
  ⟨fun H _ hf hsc hw => (sq_map_le_gen S T s hf hsc hw).trans H,
   fun H => iSup_le fun _ => iSup_le fun hf => iSup_le fun hsc => iSup_le fun hw => H hf hsc hw⟩

private theorem sq_module_gen (S : SquareFull D) (T : S.Sections) (s : ℝ) : S.Module (S.gen T s) := by
  intro g hg hsc v w hw
  refine ((S.send g v w).gc _ _).mpr ?_
  rw [sq_gen_le_iff]
  intro f hf fsc hv
  refine ((S.send g v w).gc _ _).mp ?_
  rw [← Hom.comp_map, ← cab_send_mul S.toCabinetFull hg hf hw hv]
  exact sq_map_le_gen S T s (op_good_mul hg hf).1 (script_scalar_mul hsc fsc)
    (script_wc_mul hg hf hw hv)

private theorem sq_gen_le {T : S.Sections} (h : S.Module T) (s : ℝ) : S.gen T s ≤ T :=
  fun _ => (sq_gen_le_iff S T s _ _).mpr fun hf hsc hw => h hf hsc hw

private theorem sq_gen_self {T : S.Sections} (h : S.Module T) (s : ℝ) : S.gen T s s = T s := by
  apply le_antisymm (sq_gen_le h s s)
  have h1 := sq_map_le_gen S T s (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D)
    (script_wc_one (le_rfl : s ≤ s))
  rwa [cab_send_one_self, hom_one_map] at h1

private def sqForward (S : SquareFull D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f (w - c) w).map (T (w - c))

private def sqBackward (S : SquareFull D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f w (w + c)).comap (T (w + c))

private theorem sq_forward_le_iff (S : SquareFull D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c) := by
  constructor
  · intro h w; have := h (w + c); rwa [sqForward, add_sub_cancel_right] at this
  · intro h w; have := h (w - c); rwa [sub_add_cancel] at this

private theorem sq_forward_gc (S : SquareFull D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ T ≤ sqBackward S f c U := by
  rw [sq_forward_le_iff]
  exact forall_congr' fun _ => (S.send f _ _).gc _ _

private theorem sq_module_backward {T : S.Sections} {f : D.R} {c : ℝ}
    (h : S.Module T) (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    S.Module (sqBackward S f c T) := by
  intro g hg hsc v w hw
  have h' : v + c + Op.cost D.n g ≤ w + c := by linarith
  unfold sqBackward
  refine ((S.send f w (w + c)).gc _ _).mp ?_
  rw [← Hom.comp_map,
    cab_send_comm S.toCabinetFull hf hg (script_scalar_commute hsc f).symm
      (by linarith) hw h' (by linarith), Hom.comp_map]
  exact (Hom.map_mono _ (((S.send f v (v + c)).gc _ _).mpr le_rfl)).trans (h hg hsc h')

end ModuleHelpers

section GenSplit
open Stage.Obj
variable {D : Script} (S : SquareFull D) {s w d e : ℝ}

private theorem gen_pair (T : S.Sections) {p q : D.R}
    (hp : Op.Good D.n p) (hq : Op.Good D.n q) (sp : OpScalar p) (sq : OpScalar q)
    (wp : (s + d) + Op.cost D.n p ≤ w) (wq : (s + e) + Op.cost D.n q ≤ w)
    (hl : w ≤ s + d + e)
    (h : ∀ f : D.R, Op.Good D.n f → Op.cost D.n f ≤ d + e →
      ∃ g r : D.R, f = p * g + q * r ∧ Op.Good D.n g ∧ Op.Good D.n r ∧
        Op.cost D.n g ≤ d ∧ Op.cost D.n r ≤ e ∧
        (OpScalar f → OpScalar g) ∧ (OpScalar f → OpScalar r)) :
    S.gen T s w =
      (S.send p (s + d) w).map (S.gen T s (s + d)) ⊔
      (S.send q (s + e) w).map (S.gen T s (s + e)) := by
  refine le_antisymm ((sq_gen_le_iff S T s w _).mpr ?_)
    (sup_le (sq_module_gen S T s hp sp wp) (sq_module_gen S T s hq sq wq))
  intro f hf sc hw
  obtain ⟨g, r, hf', hg, hr, wg, wr, lg, lr⟩ := h f hf (by linarith)
  have sg : s + Op.cost D.n g ≤ s + d := by linarith
  have sr : s + Op.cost D.n r ≤ s + e := by linarith
  rw [hf',
    cab_send_add S.toCabinetFull (op_good_mul hp hg).1 (op_good_mul hq hr).1
      (script_wc_mul hp hg wp sg) (script_wc_mul hq hr wq sr),
    cab_send_mul S.toCabinetFull hp hg wp sg,
    cab_send_mul S.toCabinetFull hq hr wq sr]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Hom.mem_map.mp hy
  rw [Hom.add_apply]
  have h1 : ((S.send p (s + d) w).comp (S.send g s (s + d))) x ∈
      (S.send p (s + d) w).map (S.gen T s (s + d)) :=
    Hom.mem_map.mpr ⟨(S.send g s (s + d)) x,
      sq_map_le_gen S T s hg (lg sc) sg (Hom.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  have h2 : ((S.send q (s + e) w).comp (S.send r s (s + e))) x ∈
      (S.send q (s + e) w).map (S.gen T s (s + e)) :=
    Hom.mem_map.mpr ⟨(S.send r s (s + e)) x,
      sq_map_le_gen S T s hr (lr sc) sr (Hom.mem_map.mpr ⟨x, hx, rfl⟩), rfl⟩
  let L := (S.send p (s + d) w).map (S.gen T s (s + d))
  let R := (S.send q (s + e) w).map (S.gen T s (s + e))
  exact (L ⊔ R).add_mem ((le_sup_left : L ≤ L ⊔ R) h1) ((le_sup_right : R ≤ L ⊔ R) h2)

private theorem gen_radix (T : S.Sections) (q : Nat.Primes) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hw : w = s + d + e) :
    S.gen T s w =
      (S.send 1 (s + d) w).map (S.gen T s (s + d)) ⊔
      (S.send (scriptPow D q d) (s + e) w).map (S.gen T s (s + e)) :=
  gen_pair S T (op_good_one (Fits.large D.S (n := D.n))).1 (op_good_qpow q hd).1
    (script_scalar_one D) (script_scalar_pow D q d)
    (script_wc_one (by linarith)) (script_wc_pow q hd (by linarith)) hw.le
    fun _ hf hc => by
      simpa only [one_mul] using op_good_radix hf q hd he hc

private theorem gen_pair_pow (T : S.Sections) {p q : Nat.Primes} (hp : p ≠ q)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hw : w = s + d + e) :
    S.gen T s w =
      (S.send (scriptPow D q e) (s + d) w).map (S.gen T s (s + d)) ⊔
      (S.send (scriptPow D p d) (s + e) w).map (S.gen T s (s + e)) :=
  gen_pair S T (op_good_qpow q he).1 (op_good_qpow p hd).1
    (script_scalar_pow D q e) (script_scalar_pow D p d)
    (script_wc_pow q he hw.ge) (script_wc_pow p hd (by linarith)) hw.le
    fun _ hf hc => op_good_split hf hp hd he hc

private theorem gen_cover' {T : S.Sections} (hT : S.Module T) {p q : Nat.Primes} (hp : p ≠ q)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hw : w = s + (n + 1 : ℝ) * δ) :
    S.gen T s w ≤ ⨆ i : Fin (n + 1),
      (S.send (scriptPow D p (i.val * δ) * scriptPow D q ((n - (i.val : ℝ)) * δ)) (s + δ) w).map (T (s + δ)) := by
  induction n generalizing w with
  | zero =>
    have hw' : w = s + δ := by simpa using hw
    rw [hw']
    refine le_iSup_of_le 0 ?_
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, sub_zero, script_pow_zero, one_mul,
      cab_send_one_self, hom_one_map]
    exact sq_gen_le hT s (s + δ)
  | succ n ih =>
    have ww : w = s + δ + (n + 1 : ℝ) * δ := by rw [hw, Nat.cast_succ]; ring
    rw [gen_pair_pow S T hp hδ (by positivity) ww]
    apply sup_le
    · refine le_iSup_of_le 0 ?_
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, script_pow_zero, one_mul,
        Nat.cast_succ, sub_zero]
      exact Hom.map_mono _ (sq_gen_le hT s (s + δ))
    · refine (Hom.map_mono _ (ih rfl)).trans ?_
      rw [hom_map_iSup]
      refine iSup_le fun i => le_iSup_of_le i.succ ?_
      let a := (i.val : ℝ) * δ
      let b := ((n : ℝ) - (i.val : ℝ)) * δ
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb : 0 ≤ b := mul_nonneg (sub_nonneg.mpr
        (by exact_mod_cast Nat.lt_succ_iff.mp i.isLt)) hδ
      have hre : s + δ + Op.cost D.n (scriptPow D p a * scriptPow D q b) ≤ s + (n + 1 : ℝ) * δ := by
        have hh := (op_good_mul (S := D.S) (K := D.K) (G := Gate) (n := D.n) (op_good_qpow p ha).1 (op_good_qpow q hb).1).2
        rw [op_cost_qpow p ha, op_cost_qpow q hb] at hh
        rw [show s + (n + 1 : ℝ) * δ = s + δ + (a + b) by dsimp [a, b]; ring]
        exact (add_le_add_right hh _).trans_eq (by ring)
      have hc := cab_send_mul S.toCabinetFull (f := scriptPow D p δ) (g := scriptPow D p a * scriptPow D q b)
        (op_good_qpow p hδ).1 (op_good_mul (op_good_qpow p ha).1 (op_good_qpow q hb).1).1
        (script_wc_pow p hδ (show s + (n + 1 : ℝ) * δ + δ ≤ w by linarith)) hre
      rw [← Hom.comp_map, ← hc, ← mul_assoc, ← script_pow_add,
        show δ + a = (i.succ.val : ℝ) * δ by simp [a, add_mul, add_comm],
        show ((n + 1 : ℕ) - (i.succ.val : ℝ)) * δ = b by simp [b]]

end GenSplit

section OverlapHelpers
open Stage.Obj
variable {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w s x y z : ℝ}

private theorem sqLow_pow_ker (hd : 0 ≤ d) (h : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).range ≤ (sqLow S q d w).ker := by
  rw [sqLow_ker S q hd,
    ← cab_send_comp_one S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1
      (script_wc_pow q hd (show w - d + d ≤ w by linarith))
      (show v ≤ w - d by linarith)]
  rw [← Hom.map_top, Hom.comp_map]
  exact Hom.map_le_range ..

private theorem sq_overlap (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z)
    (U : (S.V x).obj.Cut) (V : (S.V y).obj.Cut) :
    (S.send 1 x z).map U ⊓ (S.send (scriptPow D q d) y z).map V =
      (S.send (scriptPow D q d) s z).map
        ((S.send (scriptPow D q d) s x).comap U ⊓ (S.send 1 s y).comap V) := by
  have hx : x ≤ z := by linarith
  have e := cab_one_comp_send S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1 hx
    (script_wc_pow q hd hs.le)
  have h : (S.send 1 x z).map U ⊓ (S.send (scriptPow D q d) y z).map V ≤
      (S.send (scriptPow D q d) s z).range := by
    have hh : (S.send 1 x z).comap (sqLow S q d z).ker =
        (S.send (scriptPow D q d) s x).range := by
      have hk : (sqLow S q d x).ker = (S.send (scriptPow D q d) s x).range := by
        rw [sqLow_ker S q hd, show x - d = s by linarith]
      rw [← hk, ← sqLow_prefix S q d hx]
      rfl
    refine (inf_le_inf (Hom.map_le_range ..)
      ((Hom.map_le_range ..).trans (sqLow_pow_ker S q hd hz))).trans ?_
    rw [← Hom.map_comap, hh, ← Hom.map_top, ← Hom.comp_map, e, Hom.map_top]
  rw [← inf_eq_right.mpr h, ← Hom.map_comap, Hom.comap_inf]
  congr 1
  congr 1
  · rw [← e, Hom.comp_comap, Hom.comap_map_of_injective (cab_send_one_inj S.toCabinetFull hx)]
  · rw [← cab_send_comp_one S.toCabinetFull (f := scriptPow D q d) (op_good_qpow q hd).1
        (script_wc_pow q hd hz) hy,
      Hom.comp_comap, Hom.comap_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd hz)]

private theorem sq_overlap_sections {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z) :
    (S.send 1 x z).map (T x) ⊓ (S.send (scriptPow D q d) y z).map (T y) =
      (S.send (scriptPow D q d) s z).map (T s) := by
  rw [sq_overlap S q hd hs hy hz, hp hy, inf_eq_right.mpr]
  exact ((S.send (scriptPow D q d) s x).gc _ _).mp (sq_mod_pow h q hd hs.le)

private theorem sq_len_overlap_sections {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (hd : 0 ≤ d) (hs : s + d = x) (hy : s ≤ y) (hz : y + d ≤ z) :
    len ((S.send 1 x z).map (T x) ⊓ (S.send (scriptPow D q d) y z).map (T y)) =
      len (T s) := by
  rw [sq_overlap_sections S q h hp hd hs hy hz,
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith))]

end OverlapHelpers

section GenerationProof
open Stage.Obj
variable {D : Script} {S : SquareFull D} (t : TapeFull S) (hr : RegisterOk t)
include hr

private theorem take_mono' : Monotone t.take :=
  fun _ _ h => inf_eq_left.mp (by rw [← hr.take_inf, inf_eq_left.mpr h])

private theorem generic_mono' : Monotone t.generic :=
  fun _ _ h => take_mono' t hr (fun _ => Hom.map_mono _ (h _))

private theorem len_generic_of_slope' {T : S.Sections} {r : ℝ}
    (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine hr.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    (fun n => ?_)
  rw [SquareFull.evalLong, Hom.len_map_of_injective (sq_ev_long S n).1]
  rfl

private theorem slope_generic' {T : S.Sections} (h : S.Module T) :
    Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r, hr'⟩ := Slope.exists_superadditive (Cut.len_nonneg _) (sq_mod_len_mono h)
    (fun _ _ => sq_mod_len_add h) (fun _ hw => sq_V_len_le S hw _)
  rwa [len_generic_of_slope' t hr hr']

private theorem generic_prefix' {T : S.Sections} {c : ℝ} (h : S.Module T) (hc : 0 ≤ c) :
    t.generic (sqForward S 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact generic_mono' t hr fun _ => sq_mod_one h (sub_le_self _ hc)
  · apply len_generic_of_slope' t hr
    have e : (fun w => len (sqForward S 1 c T w)) = fun w => len (T (w - c)) :=
      funext fun _ => Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (sub_le_self _ hc)) _
    rw [e]
    exact (slope_generic' t hr h).shift c

private theorem span_mono' {T : S.Sections} (h : S.Module T) : Monotone (t.span T) := by
  intro u v huv
  obtain ⟨c, hc, rfl⟩ := exists_nonneg_add_of_le huv
  unfold TapeFull.span
  rw [← generic_prefix' t hr (sq_module_gen S T u) hc]
  refine generic_mono' t hr ((sq_forward_gc S 1 c (S.gen T u) (S.gen T (u + c))).mpr ?_)
  intro w
  refine (sq_gen_le_iff S T u w _).mpr fun {f} hf hsc hw => ?_
  unfold sqBackward
  refine ((S.send 1 w (w + c)).gc _ _).mp ?_
  rw [← Hom.comp_map, cab_one_comp_send S.toCabinetFull hf (by linarith) hw]
  have h1 : (S.send 1 u (u + c)).map (T u) ≤ T (u + c) := sq_mod_one h (by linarith)
  calc (S.send f u (w + c)).map (T u)
      = ((S.send f (u + c) (w + c)).comp (S.send 1 u (u + c))).map (T u) := by
          rw [cab_send_comp_one S.toCabinetFull hf (by linarith) (by linarith)]
    _ = (S.send f (u + c) (w + c)).map ((S.send 1 u (u + c)).map (T u)) := Hom.comp_map ..
    _ ≤ (S.send f (u + c) (w + c)).map (T (u + c)) := Hom.map_mono _ h1
    _ ≤ S.gen T (u + c) (w + c) := sq_map_le_gen S T (u + c) hf hsc (by linarith)

omit hr in
private theorem gen_overlap {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (q : Nat.Primes) {s d w : ℝ} (hd : 0 ≤ d) (hw : s ≤ w) :
    (S.send 1 (s + d) (w + d)).map (S.gen T s (s + d)) ⊓
      (S.send (scriptPow D q d) w (w + d)).map (S.gen T s w) =
    (S.send (scriptPow D q d) s (w + d)).map (T s) := by
  rw [sq_overlap S q hd rfl hw le_rfl]
  congr 1
  apply le_antisymm
  · exact inf_le_right.trans ((Hom.comap_mono _ (sq_gen_le h s w)).trans_eq (hp hw))
  · rw [le_inf_iff, ← Hom.gc, ← Hom.gc]
    exact ⟨sq_map_le_gen S T s (op_good_qpow q hd).1 (script_scalar_pow D q d)
        (script_wc_pow q hd le_rfl),
      sq_map_le_gen S T s (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D)
        (script_wc_one hw)⟩

omit hr in
private theorem len_gen_add {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    {s d w : ℝ} (hd : 0 ≤ d) (hw : s ≤ w) :
    len (T s) + len (S.gen T s (w + d)) = len (S.gen T s (s + d)) + len (S.gen T s w) := by
  obtain ⟨e, he, rfl⟩ := exists_nonneg_add_of_le hw
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have l := len_val ((S.send 1 (s + d) (s + e + d)).map (S.gen T s (s + d)))
    ((S.send (scriptPow D q d) (s + e) (s + e + d)).map (S.gen T s (s + e)))
  have hw' : s + d ≤ s + e + d := add_le_add_left hw d
  rw [gen_overlap h hp q hd hw,
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd hw'),
    ← gen_radix S T q hd he (show s + e + d = s + d + e by ring),
    Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hw'),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd le_rfl)] at l
  exact l

private theorem len_gen' {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    {s w : ℝ} (hw : s ≤ w) :
    len (S.gen T s w) = len (T s) + (w - s) * len (t.span T s) := by
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hw
  rw [add_sub_cancel_left, ← sub_eq_iff_eq_add']
  have k := slope_generic' t hr (sq_module_gen S T s)
  apply le_antisymm
  · exact k.lower hd ((eventually_ge_atTop s).mono fun x hx => by
      linarith [len_gen_add h hp hd hx])
  · exact k.upper hd ((eventually_ge_atTop s).mono fun x hx => by
      linarith [len_gen_add h hp hd hx])

private theorem len_support' {T : S.Sections} (h : S.Module T) (hp : S.PrefixClosed T)
    (s w : ℝ) :
    len (T s) + (w - s) * len (t.span T s) ≤ len (T w) := by
  rcases le_total s w with hw | hw
  · rw [← len_gen' t hr h hp hw]
    exact len_mono (sq_gen_le h s w)
  let d := s - w
  have hd : 0 ≤ d := sub_nonneg.mpr hw
  have hs' : s ≤ s + d := by linarith
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have l := len_val ((S.send 1 s (s + d)).map (T s))
    ((S.send (scriptPow D q d) s (s + d)).map (T s))
  rw [sq_len_overlap_sections S q h hp hd (add_sub_cancel w s) hw le_rfl,
    Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hs'),
    Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd le_rfl)] at l
  have m := len_mono (sup_le
    (sq_map_le_gen S T s (op_good_one (Fits.large D.S (n := D.n))).1 (script_scalar_one D)
      (script_wc_one hs'))
    (sq_map_le_gen S T s (op_good_qpow q hd).1 (script_scalar_pow D q d)
      (script_wc_pow q hd le_rfl)))
  rw [len_gen' t hr h hp hs'] at m
  dsimp only [d] at l m
  change len (T w) + len ((S.send 1 s (s + (s - w))).map (T s) ⊔ (S.send (Op.qpow D.n q (s - w)) s (s + (s - w))).map (T s)) = _ at l
  linarith

end GenerationProof

theorem generationProof : Conjectures.Bsd.ShaAvTapeFull.BlockTape3Generation :=
  ⟨fun {_D} S t hr _ =>
    { module_gen := sq_module_gen S
      gen_le := fun h s => sq_gen_le h s
      gen_self := fun h s => sq_gen_self h s
      len_gen := fun h hp _ _ hw => len_gen' t hr h hp hw
      len_support := fun h hp s w => len_support' t hr h hp s w
      span_mono := fun h => span_mono' t hr h
      gen_cover := fun h _ _ hp _ _ _ hd n hw => gen_cover' S h hp hd n hw }⟩

end Conjectures.Bsd.ShaAvTapeP457Generation

/-- Main theorem for `L-bsd-sha-av-tape-p457-generation` (`BlockTape3Generation`). -/
theorem Conjectures.Bsd.ShaAvTapeP457GenerationFull :
    Conjectures.Bsd.ShaAvTapeFull.BlockTape3Generation :=
  Conjectures.Bsd.ShaAvTapeP457Generation.generationProof

end
end

