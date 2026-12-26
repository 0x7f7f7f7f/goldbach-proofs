import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.TapeFull.TF00Parts
import Conjectures.Bsd.ShaAvTapeP457RegisterColors.OpProps

section
/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# Sending sections between widths & low digit projections

Pure-germ port of:
  - `OAI.NumberTheory.ShaFiniteness.FoldedSq.Send`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Low`
  - `OAI.NumberTheory.ShaFiniteness.Tape.LowAct`
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457RegColors

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeFull

/-! ## `BAction` helpers -/

theorem baction_vert_one {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V) :
    P.vert 1 = Stage.Obj.id V := P.act_one

theorem baction_vert_add {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f + g) = P.vert f + P.vert g :=
  P.act_add (fun _ => hf) (fun _ => hg)

theorem baction_vert_mul {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) :
    P.vert (f * g) = (P.vert f).comp (P.vert g) :=
  P.act_mul (fun _ => hf) (fun _ => hg)

theorem hom_bijective_of_comp {C : Stage} {X Y : C.Obj}
    {f : Stage.Obj.Hom X Y} {g : Stage.Obj.Hom Y X}
    (h1 : g.comp f = Stage.Obj.id X) (h2 : f.comp g = Stage.Obj.id Y) :
    Bijective f :=
  ⟨fun x y h => by
      have := congrArg g h
      rw [← Stage.Obj.Hom.comp_apply, ← Stage.Obj.Hom.comp_apply, h1] at this
      exact this,
   fun y => ⟨g y, by rw [← Stage.Obj.Hom.comp_apply, h2]; rfl⟩⟩

theorem hom_surjective_of_injective {C : Stage} [C.Full] {X Y : C.Obj}
    {f : Stage.Obj.Hom X Y} (hi : Injective f) (hv : X.vol = Y.vol) :
    Surjective f :=
  Stage.Obj.Hom.range_eq_top.mp (eq_of_len_eq le_top (by
    rw [← Stage.Obj.Hom.map_top, Stage.Obj.Hom.len_map_of_injective hi]
    exact (len_top (L := X.Cut)).trans (hv.trans (len_top (L := Y.Cut)).symm)))

theorem wc_semistable_mass {D : Script} {W : WC (scriptWt D)} {A : W.Bundle}
    (h : A.Semistable) : A.mass = 0 :=
  WC.Bundle.price_eq A h.top

theorem baction_vert_scalar_bijective {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    Bijective (P.vert f) := by
  obtain ⟨g, hg, -, l, r⟩ := script_inverse_scalar hf hsc hne
  refine hom_bijective_of_comp (g := P.vert g) ?_ ?_
  · rw [← baction_vert_mul P hg hf, l, baction_vert_one]
  · rw [← baction_vert_mul P hf hg, r, baction_vert_one]

theorem baction_vert_pow_bijective {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    (q : Nat.Primes) (d : ℝ) : Bijective (P.vert (scriptPow D q d)) :=
  baction_vert_scalar_bijective P (op_rat_qpow q d) ⟨_, rfl⟩ (scriptPow_ne_zero_eq q d)

theorem baction_vert_pow_commute {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)
    {f : D.R} (hf : Op.Rat D.n f) (q : Nat.Primes) (d : ℝ) :
    Commute (P.vert (scriptPow D q d)) (P.vert f) := by
  change (P.vert (scriptPow D q d)).comp (P.vert f) = (P.vert f).comp (P.vert (scriptPow D q d))
  rw [← baction_vert_mul P (op_rat_qpow q d) hf, ← baction_vert_mul P hf (op_rat_qpow q d),
    (scriptPow_commute_eq q d f).eq]

/-! ## `Stamp.long` width & `CabinetFull` / `SquareFull` send lemmas -/

theorem stamp_long_width (n : ℕ) : (Stamp.long n).width = (n : ℝ) + 1 := by
  unfold Stamp.width Stamp.long Band.ell
  simp only [div_one, Real.log_exp]
  ring

theorem cab_long_width {D : Script} (C : CabinetFull D) (n : ℕ) :
    (C.long n).val.width = (n : ℝ) + 1 :=
  stamp_long_width n

theorem cab_exists_long {D : Script} (C : CabinetFull D) (w : ℝ) :
    ∃ s : C.menu, w ≤ s.val.width := by
  obtain ⟨n, hn⟩ := exists_nat_gt w
  exact ⟨C.long n, by rw [cab_long_width]; linarith⟩

theorem cab_ev_ext {D : Script} (C : CabinetFull D) {w : ℝ} {x y : (C.V w).obj}
    (h : ∀ s, C.ev s w x = C.ev s w y) : x = y :=
  let ⟨_, hs⟩ := cab_exists_long C w; C.inj _ hs (h _)

theorem cab_ev_send_apply {D : Script} (C : CabinetFull D) (s : C.menu) {f : D.R} {v w : ℝ}
    (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) (x : (C.V v).obj) :
    C.ev s w (C.send f v w x) = (C.slot s).vert f (C.ev s v x) :=
  DFunLike.congr_fun (C.ev_send s hf hw) x

theorem cab_send_zero {D : Script} (C : CabinetFull D) {v w : ℝ} (hw : v ≤ w) :
    C.send 0 v w = 0 :=
  Stage.Obj.Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s op_good_zero (by rwa [op_cost_zero, add_zero])]
    have hz : (C.slot s).vert 0 = 0 := by
      have h0 := baction_vert_add (C.slot s).toBAction op_rat_zero op_rat_zero
      rw [add_zero] at h0
      exact Stage.Obj.Hom.ext fun x => by
        have hx := DFunLike.congr_fun h0 x
        rw [Stage.Obj.Hom.add_apply] at hx
        exact (add_left_cancel ((add_zero _).trans hx)).symm
    rw [hz, Stage.Obj.Hom.zero_apply]
    exact (map_zero (C.ev s w)).symm

theorem cab_send_add {D : Script} (C : CabinetFull D) {f g : D.R} {v w : ℝ}
    (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (h : v + Op.cost D.n f ≤ w) (k : v + Op.cost D.n g ≤ w) :
    C.send (f + g) v w = C.send f v w + C.send g v w :=
  Stage.Obj.Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_add hf hg) (script_wc_add hf hg h k),
      Stage.Obj.Hom.add_apply, map_add,
      cab_ev_send_apply C s hf h, cab_ev_send_apply C s hg k,
      baction_vert_add (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_mul {D : Script} (C : CabinetFull D) {f g : D.R} {u v w : ℝ}
    (hf : Op.Good D.n f) (hg : Op.Good D.n g)
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v) :
    C.send (f * g) u w = (C.send f v w).comp (C.send g u v) :=
  Stage.Obj.Hom.ext fun _ => cab_ev_ext C fun s => by
    rw [cab_ev_send_apply C s (op_good_mul hf hg) (script_wc_mul hf hg hv hu),
      Stage.Obj.Hom.comp_apply,
      cab_ev_send_apply C s hf hv, cab_ev_send_apply C s hg hu,
      baction_vert_mul (C.slot s).toBAction (op_good_rat hf) (op_good_rat hg)]
    rfl

theorem cab_send_comm {D : Script} (C : CabinetFull D) {f g : D.R} {u v v' w : ℝ}
    (hf : Op.Good D.n f) (hg : Op.Good D.n g) (hc : Commute f g)
    (hv : v + Op.cost D.n f ≤ w) (hu : u + Op.cost D.n g ≤ v)
    (hv' : v' + Op.cost D.n g ≤ w) (hu' : u + Op.cost D.n f ≤ v') :
    (C.send f v w).comp (C.send g u v) = (C.send g v' w).comp (C.send f u v') := by
  rw [← cab_send_mul C hf hg hv hu, ← cab_send_mul C hg hf hv' hu', hc.eq]

theorem cab_send_inj_of {D : Script} (C : CabinetFull D) {f : D.R} {v w : ℝ}
    (hf : Op.Good D.n f) (hi : ∀ s, Injective ((C.slot s).vert f))
    (hw : v + Op.cost D.n f ≤ w) : Injective (C.send f v w) :=
  fun _ _ h => cab_ev_ext C fun s => hi s (by simp only [← cab_ev_send_apply C s hf hw, h])

theorem cab_send_pow_inj {D : Script} (C : CabinetFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hw : v + d ≤ w) : Injective (C.send (scriptPow D q d) v w) :=
  cab_send_inj_of C (op_good_qpow q hd)
    (fun s => (baction_vert_pow_bijective (C.slot s).toBAction q d).1)
    (script_wc_pow q hd hw)

theorem cab_ev_send_one {D : Script} (C : CabinetFull D) (s : C.menu) {v w : ℝ} (hw : v ≤ w) :
    (C.ev s w).comp (C.send 1 v w) = C.ev s v := by
  rw [C.ev_send s op_good_one (script_wc_one hw), baction_vert_one]
  rfl

theorem cab_send_one_inj {D : Script} (C : CabinetFull D) {v w : ℝ} (hw : v ≤ w) :
    Injective (C.send 1 v w) :=
  cab_send_inj_of C op_good_one
    (fun s => by rw [baction_vert_one]; exact injective_id) (script_wc_one hw)

theorem cab_send_one_self {D : Script} (C : CabinetFull D) (w : ℝ) : C.send 1 w w = 1 :=
  Stage.Obj.Hom.ext fun x => cab_ev_ext C fun s =>
    DFunLike.congr_fun (cab_ev_send_one C s le_rfl) x

theorem cab_send_comp_one {D : Script} (C : CabinetFull D) {f : D.R} {u v w : ℝ}
    (hf : Op.Good D.n f) (hv : v + Op.cost D.n f ≤ w) (hu : u ≤ v) :
    (C.send f v w).comp (C.send 1 u v) = C.send f u w := by
  rw [← cab_send_mul C hf op_good_one hv (script_wc_one hu), mul_one]

theorem cab_one_comp_send {D : Script} (C : CabinetFull D) {f : D.R} {u v w : ℝ}
    (hf : Op.Good D.n f) (hv : v ≤ w) (hu : u + Op.cost D.n f ≤ v) :
    (C.send 1 v w).comp (C.send f u v) = C.send f u w := by
  rw [← cab_send_mul C op_good_one hf (script_wc_one hv) hu, one_mul]

theorem cab_send_one_trans {D : Script} (C : CabinetFull D) {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) :
    (C.send 1 v w).comp (C.send 1 u v) = C.send 1 u w :=
  cab_send_comp_one C op_good_one (script_wc_one hv) hu

theorem cab_ev_surjective_mono {D : Script} (C : CabinetFull D) (s : C.menu) {v w : ℝ}
    (hw : v ≤ w) (h : Surjective (C.ev s v)) : Surjective (C.ev s w) := by
  intro y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨_, DFunLike.congr_fun (cab_ev_send_one C s hw) x⟩

theorem cab_subsingleton_V {D : Script} (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) :
    Subsingleton (C.V w).obj := by
  have h := C.radix ⟨2, Nat.prime_two⟩ le_rfl le_rfl (add_zero (0 : ℝ)).symm
  have hzpow : scriptPow D ⟨2, Nat.prime_two⟩ 0 = (1 : D.R) := scriptPow_zero_eq ⟨2, Nat.prime_two⟩
  rw [hzpow, cab_send_one_self, inf_idem] at h
  have z (x : (C.V 0).obj) : x = 0 :=
    Stage.Obj.Cut.mem_bot.mp (by rw [← h]; exact Stage.Obj.Hom.mem_range.mpr ⟨x, rfl⟩)
  exact ⟨fun _ _ => cab_send_one_inj C hw ((z _).trans (z _).symm)⟩

theorem cab_bot_V {D : Script} (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) :
    U = ⊥ :=
  le_bot_iff.mp (fun _ _ => Stage.Obj.Cut.mem_bot.mpr ((cab_subsingleton_V C hw).elim ..))

theorem cab_zero_len_V {D : Script} (C : CabinetFull D) {w : ℝ} (hw : w ≤ 0) (U : (C.V w).obj.Cut) :
    len U = 0 := by
  rw [cab_bot_V C hw U, Stage.Obj.Cut.len_bot]

theorem sq_V_vol_eq {D : Script} (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) :
    (S.V w).obj.vol = w :=
  (S.V_vol w).trans (max_eq_left hw)

theorem sq_V_len_le {D : Script} (S : SquareFull D) {w : ℝ} (hw : 0 ≤ w) (U : (S.V w).obj.Cut) :
    len U ≤ w :=
  U.len_le_vol.trans_eq (sq_V_vol_eq S hw)

theorem sq_ev_bijective {D : Script} (S : SquareFull D) (s : S.menu) :
    Bijective (S.ev s s.val.width) :=
  ⟨S.inj s le_rfl, hom_surjective_of_injective (S.inj s le_rfl)
    ((sq_V_vol_eq S (mul_pos s.val.t_pos s.val.toBand.ell_pos).le).trans (S.slot_vol s).symm)⟩

theorem sq_ev_surjective {D : Script} (S : SquareFull D) (s : S.menu) {w : ℝ}
    (hw : s.val.width ≤ w) : Surjective (S.ev s w) :=
  cab_ev_surjective_mono S.toCabinetFull s hw (sq_ev_bijective S s).2

theorem sq_ev_long {D : Script} (S : SquareFull D) (n : ℕ) :
    Bijective (S.ev (S.long n) ((n : ℝ) + 1)) := by
  have h := sq_ev_bijective S (S.long n)
  rwa [cab_long_width] at h

theorem sq_radix_sup {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hw : w = d + v) :
    (S.send 1 d w).range ⊔ (S.send (scriptPow D q d) v w).range = ⊤ := by
  have h := len_val (S.send 1 d w).range (S.send (scriptPow D q d) v w).range
  rw [S.radix q hd hv hw, Stage.Obj.Cut.len_bot] at h
  refine eq_of_len_eq le_top ?_
  rw [len_top, show total (S.V w).obj.Cut = (S.V w).obj.vol from rfl, sq_V_vol_eq S (by linarith)]
  have a : len (S.send 1 d w).range = d := by
    rw [← Stage.Obj.Hom.map_top, Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull (by linarith)),
      len_top, show total (S.V d).obj.Cut = (S.V d).obj.vol from rfl, sq_V_vol_eq S hd]
  have b : len (S.send (scriptPow D q d) v w).range = v := by
    rw [← Stage.Obj.Hom.map_top, Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd (by linarith)),
      len_top, show total (S.V v).obj.Cut = (S.V v).obj.vol from rfl, sq_V_vol_eq S hv]
  linarith

/-! ## `TapeFull.Low`: front projection for a radix -/

theorem sq_split_two {D : Script} (S : SquareFull D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) (hw : d ≤ w) (x : (S.V w).obj) :
    ∃ a b, S.send 1 d w a + S.send (scriptPow D q d) (w - d) w b = x := by
  have e := sq_radix_sup S q hd (sub_nonneg.mpr hw) (add_sub_cancel d w).symm
  have hx : x ∈ (⊤ : (S.V w).obj.Cut) := Stage.Obj.Cut.mem_top
  rw [← e] at hx
  obtain ⟨_, ha, _, hb, h⟩ := Stage.Obj.Cut.mem_sup.mp hx
  obtain ⟨a, rfl⟩ := Stage.Obj.Hom.mem_range.mp ha
  obtain ⟨b, rfl⟩ := Stage.Obj.Hom.mem_range.mp hb
  exact ⟨a, b, h⟩

theorem sq_split_radix {D : Script} (S : SquareFull D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) (x : (S.V w).obj) :
    ∃ v ≤ d, v ≤ w ∧ ∃ a b, S.send 1 v w a + S.send (scriptPow D q d) (w - d) w b = x := by
  rcases le_total d w with h | h
  · exact ⟨_, le_rfl, h, sq_split_two S q hd h x⟩
  · exact ⟨w, h, le_rfl, x, 0, by rw [cab_send_one_self, map_zero, add_zero]; rfl⟩

theorem sq_eq_radix {D : Script} (S : SquareFull D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) {Z : S.W.C.Obj} {f g : Stage.Obj.Hom (S.V w).obj Z}
    (l : ∀ v, v ≤ d → v ≤ w → f.comp (S.send 1 v w) = g.comp (S.send 1 v w))
    (r : ∀ v, v + d ≤ w →
      f.comp (S.send (scriptPow D q d) v w) = g.comp (S.send (scriptPow D q d) v w)) :
    f = g := by
  apply Stage.Obj.Hom.ext
  intro x
  obtain ⟨v, hv, hw, a, b, rfl⟩ := sq_split_radix S q hd x
  rw [map_add, map_add, ← Stage.Obj.Hom.comp_apply, l v hv hw,
    ← Stage.Obj.Hom.comp_apply f, r _ (sub_add_cancel _ _).le]
  rfl

theorem sq_low_long {D : Script} (S : SquareFull D) (q : Nat.Primes) {d w : ℝ}
    (hd : 0 ≤ d) (hw : d ≤ w) :
    ∃ p, (S.V w).Integral (S.V d) p ∧
      p.comp (S.send 1 d w) = 1 ∧ p.comp (S.send (scriptPow D q d) (w - d) w) = 0 := by
  let F := (S.send 1 d w).comp (Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj) +
    (S.send (scriptPow D q d) (w - d) w).comp (Stage.Obj.snd (S.V d).obj (S.V (w - d)).obj)
  have hi : ((S.V d).prod (S.V (w - d))).Integral (S.V w) F :=
    wc_integral_add
      (wc_integral_comp (S.send_integral op_good_one (script_wc_one hw)) (wc_integral_fst ..))
      (wc_integral_comp (S.send_integral (op_good_qpow q hd)
        (script_wc_pow q hd (sub_add_cancel _ _).le)) (wc_integral_snd ..))
  have hs : Surjective F := fun x => by
    obtain ⟨a, b, h⟩ := sq_split_two S q hd hw x
    exact ⟨(a, b), h⟩
  have hj : Injective F := by
    have h := F.rank ⊤
    rw [Stage.Obj.Hom.map_top, Stage.Obj.Hom.range_eq_top.mpr hs, top_inf_eq,
      len_top, len_top,
      show total (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj).Cut =
        (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj).vol from rfl,
      Stage.Obj.vol_prod,
      show total (S.V w).obj.Cut = (S.V w).obj.vol from rfl,
      sq_V_vol_eq S hd, sq_V_vol_eq S (sub_nonneg.mpr hw), sq_V_vol_eq S (hd.trans hw)] at h
    exact Stage.Obj.Hom.ker_eq_bot.mp (len_eq_zero.mp (by linarith))
  let e : Stage.Obj.Iso (Stage.Obj.prod (S.V d).obj (S.V (w - d)).obj) (S.V w).obj := ⟨F, hj, hs⟩
  refine ⟨(Stage.Obj.fst (S.V d).obj (S.V (w - d)).obj).comp e.symm.hom,
    wc_integral_comp (wc_integral_fst ..) (wc_integral_inverse hi e.symm_apply_apply
      e.apply_symm_apply ?_), ?_, ?_⟩
  · rw [wc_semistable_mass (wc_semistable_prod (S.neutral d) (S.neutral (w - d))),
      wc_semistable_mass (S.neutral w)]
  · exact Stage.Obj.Hom.ext fun a => by
      have h : e (a, 0) = S.send 1 d w a := by
        change F (a, 0) = _
        rw [Stage.Obj.Hom.add_apply, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply]
        change S.send 1 d w a + S.send (scriptPow D q d) (w - d) w 0 = _
        rw [map_zero, add_zero]
      rw [Stage.Obj.Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)
  · exact Stage.Obj.Hom.ext fun b => by
      have h : e (0, b) = S.send (scriptPow D q d) (w - d) w b := by
        change F (0, b) = _
        rw [Stage.Obj.Hom.add_apply, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply]
        change S.send 1 d w 0 + S.send (scriptPow D q d) (w - d) w b = _
        rw [map_zero, zero_add]
      rw [Stage.Obj.Hom.comp_apply, ← h]
      exact congrArg Prod.fst (e.symm_apply_apply _)

theorem sq_exists_low {D : Script} (S : SquareFull D) (q : Nat.Primes) (d w : ℝ) :
    ∃ p, (S.V w).Integral (S.V d) p ∧
      (∀ v, v ≤ d → v ≤ w → p.comp (S.send 1 v w) = S.send 1 v d) ∧
      (∀ v, v + d ≤ w → p.comp (S.send (scriptPow D q d) v w) = 0) := by
  rcases le_total d 0 with h | hd
  · have := cab_subsingleton_V S.toCabinetFull h
    exact ⟨0, wc_integral_zero ..,
      fun _ _ _ => Stage.Obj.Hom.ext fun _ => Subsingleton.elim ..,
      fun _ _ => Stage.Obj.Hom.ext fun _ => Subsingleton.elim ..⟩
  rcases le_total w d with h | h
  · refine ⟨_, S.send_integral op_good_one (script_wc_one h),
      fun _ _ hv => cab_send_one_trans S.toCabinetFull hv h,
      fun v hv => Stage.Obj.Hom.ext fun x => ?_⟩
    rw [(cab_subsingleton_V S.toCabinetFull (show v ≤ 0 by linarith)).elim x 0, map_zero, map_zero]
  obtain ⟨p, hp, l, r⟩ := sq_low_long S q hd h
  refine ⟨p, hp, fun v hv _ => ?_, fun v hv => ?_⟩
  · rw [← cab_send_one_trans S.toCabinetFull hv h, ← Stage.Obj.Hom.assoc, l]; rfl
  · rw [← cab_send_comp_one S.toCabinetFull (op_good_qpow q hd)
      (script_wc_pow q hd (sub_add_cancel w d).le) (show v ≤ w - d by linarith),
      ← Stage.Obj.Hom.assoc, r, Stage.Obj.Hom.zero_comp]

def sqLow {D : Script} (S : SquareFull D) (q : Nat.Primes) (d w : ℝ) :
    Stage.Obj.Hom (S.V w).obj (S.V d).obj :=
  (sq_exists_low S q d w).choose

theorem sq_low_integral {D : Script} (S : SquareFull D) (q : Nat.Primes) (d w : ℝ) :
    (S.V w).Integral (S.V d) (sqLow S q d w) :=
  (sq_exists_low S q d w).choose_spec.1

theorem sq_low_left {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hv : v ≤ d) (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = S.send 1 v d :=
  (sq_exists_low S q d w).choose_spec.2.1 _ hv hw

theorem sq_low_right {D : Script} (S : SquareFull D) (q : Nat.Primes) {d v w : ℝ}
    (hw : v + d ≤ w) :
    (sqLow S q d w).comp (S.send (scriptPow D q d) v w) = 0 :=
  (sq_exists_low S q d w).choose_spec.2.2 _ hw

theorem sq_low_short {D : Script} (S : SquareFull D) (q : Nat.Primes) {d w : ℝ} (hw : w ≤ d) :
    sqLow S q d w = S.send 1 w d := by
  have h := sq_low_left S q hw le_rfl
  rw [cab_send_one_self] at h
  exact (Stage.Obj.Hom.comp_id _).symm.trans h

theorem sq_low_self {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ) :
    sqLow S q d d = 1 := by
  rw [sq_low_short S q le_rfl, cab_send_one_self]

theorem sq_low_surjective {D : Script} (S : SquareFull D) (q : Nat.Primes) {d w : ℝ} (hw : d ≤ w) :
    Surjective (sqLow S q d w) := by
  have h := sq_low_left S q le_rfl hw
  rw [cab_send_one_self] at h
  exact fun x => ⟨_, DFunLike.congr_fun h x⟩

theorem sq_low_prefix {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ) {v w : ℝ} (hw : v ≤ w) :
    (sqLow S q d w).comp (S.send 1 v w) = sqLow S q d v := by
  rcases le_total d 0 with h | hd
  · exact Stage.Obj.Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [Stage.Obj.Hom.assoc, cab_send_one_trans S.toCabinetFull hv hw,
      sq_low_left S q hu (hv.trans hw), sq_low_left S q hu hv]
  · rw [Stage.Obj.Hom.assoc, cab_one_comp_send S.toCabinetFull (op_good_qpow q hd) hw (script_wc_pow q hd hu),
      sq_low_right S q (hu.trans hw), sq_low_right S q hu]

theorem sq_low_ker {D : Script} (S : SquareFull D) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (w : ℝ) :
    (sqLow S q d w).ker = (S.send (scriptPow D q d) (w - d) w).range := by
  apply le_antisymm
  · intro x hx
    obtain ⟨v, hv, hw, a, b, rfl⟩ := sq_split_radix S q hd x
    rw [Stage.Obj.Hom.mem_ker, map_add, ← Stage.Obj.Hom.comp_apply, sq_low_left S q hv hw,
      ← Stage.Obj.Hom.comp_apply (sqLow S q d w), sq_low_right S q (sub_add_cancel _ _).le,
      Stage.Obj.Hom.zero_apply, add_zero] at hx
    have : a = 0 := cab_send_one_inj S.toCabinetFull hv (hx.trans (map_zero _).symm)
    rw [this, map_zero, zero_add]
    exact Stage.Obj.Hom.mem_range.mpr ⟨_, rfl⟩
  · intro x hx
    obtain ⟨b, rfl⟩ := Stage.Obj.Hom.mem_range.mp hx
    exact Stage.Obj.Hom.mem_ker.mpr (DFunLike.congr_fun (sq_low_right S q (sub_add_cancel _ _).le) b)

/-! ## `TapeFull.LowAct`: vertical operators on low digits -/

def sqEmit {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (f : D.R) (w : ℝ) :
    Stage.Obj.Hom (S.V w).obj (S.V d).obj :=
  (sqLow S q d (w + Op.cost D.n f)).comp (S.send f w (w + Op.cost D.n f))

theorem sq_low_emit {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} {v w : ℝ} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = sqEmit S q d f v := by
  rw [sqEmit, ← sq_low_prefix S q d hw, Stage.Obj.Hom.assoc,
    cab_one_comp_send S.toCabinetFull hf hw le_rfl]

theorem sq_emit_prefix {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} {v w : ℝ} (hf : Op.Good D.n f) (hw : v ≤ w) :
    (sqEmit S q d f w).comp (S.send 1 v w) = sqEmit S q d f v := by
  rw [sqEmit, Stage.Obj.Hom.assoc, cab_send_comp_one S.toCabinetFull hf le_rfl hw,
    sq_low_emit S q d hf (by linarith)]

def sqLowAct {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (f : D.R) :
    Stage.Obj.Hom (S.V d).obj (S.V d).obj :=
  sqEmit S q d f d

theorem sq_low_send {D : Script} (S : SquareFull D) (q : Nat.Primes) (d : ℝ)
    {f : D.R} {v w : ℝ} (hf : Op.Good D.n f) (hw : v + Op.cost D.n f ≤ w) :
    (sqLow S q d w).comp (S.send f v w) = (sqLowAct S q d f).comp (sqLow S q d v) := by
  rcases le_total d 0 with h | hd
  · exact Stage.Obj.Hom.ext fun _ => (cab_subsingleton_V S.toCabinetFull h).elim ..
  refine sq_eq_radix S q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [sq_low_emit S q d hf hw, sq_emit_prefix S q d hf hv, Stage.Obj.Hom.assoc,
      sq_low_left S q hu hv, sqLowAct, sq_emit_prefix S q d hf hu]
  · have hs : u + Op.cost D.n f + d ≤ w := by linarith
    rw [Stage.Obj.Hom.assoc (sqLowAct ..), sq_low_right S q hu, Stage.Obj.Hom.comp_zero,
      Stage.Obj.Hom.assoc,
      cab_send_comm S.toCabinetFull hf (op_good_qpow q hd) (scriptPow_commute_eq q d f).symm
        hw (script_wc_pow q hd hu) (script_wc_pow q hd hs) le_rfl,
      ← Stage.Obj.Hom.assoc, sq_low_right S q hs, Stage.Obj.Hom.zero_comp]

end Conjectures.Bsd.ShaAvTapeP457RegColors

end
end

section
/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# Modules, generic cuts, saturation, sampling, recovery, and defects

Pure-germ port of:
  - `OAI.NumberTheory.ShaFiniteness.Tape.Module`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Section`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Generic`
  - `OAI.NumberTheory.ShaFiniteness.Tape.SatAction`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Sample`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Recovery`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Defect`
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457RegColors

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeFull
open OAI.NumberTheory.ShaFiniteness.Tape

/-! ## `SquareFull` module / neutral / initial-segment lemmas -/

section SquareMod

variable {D : Script} {S : SquareFull D} {T U : S.Sections} {v w : ℝ}

def SqNeutral (S : SquareFull D) (T : S.Sections) : Prop := ∀ w, (S.V w).Neutral (T w)

theorem sq_module_top (S : SquareFull D) : S.Module ⊤ := fun _ _ _ _ _ _ => le_top
theorem sq_module_bot (S : SquareFull D) : S.Module ⊥ :=
  fun _ _ _ _ _ _ => (Stage.Obj.Hom.map_bot _).le
theorem sq_neutral_top (S : SquareFull D) : SqNeutral S ⊤ := fun w => (S.neutral w).top
theorem sq_neutral_bot (S : SquareFull D) : SqNeutral S ⊥ := fun w => wc_neutral_bot (S.V w)

theorem sq_module_inf (h : S.Module T) (k : S.Module U) : S.Module (T ⊓ U) := by
  intro f hf hsc v w hw
  rw [Pi.inf_apply, Pi.inf_apply]
  exact le_inf ((Stage.Obj.Hom.map_mono _ inf_le_left).trans (h hf hsc hw))
    ((Stage.Obj.Hom.map_mono _ inf_le_right).trans (k hf hsc hw))

theorem sq_module_sup (h : S.Module T) (k : S.Module U) : S.Module (T ⊔ U) := by
  intro f hf hsc v w hw
  rw [Pi.sup_apply, Pi.sup_apply, Stage.Obj.Hom.map_sup]
  exact sup_le_sup (h hf hsc hw) (k hf hsc hw)

theorem sq_neutral_inf (h : SqNeutral S T) (k : SqNeutral S U) : SqNeutral S (T ⊓ U) :=
  fun w => wc_semistable_inf (S.neutral w) (h w) (k w)

theorem sq_neutral_sup (h : SqNeutral S T) (k : SqNeutral S U) : SqNeutral S (T ⊔ U) :=
  fun w => wc_semistable_sup (S.neutral w) (h w) (k w)

theorem sq_module_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, S.Module (F i)) :
    S.Module (⨆ i, F i) := by
  intro f hf hsc v w hw
  rw [iSup_apply, iSup_apply, Stage.Obj.Hom.map_iSup]
  exact iSup_mono fun i => h i hf hsc hw

theorem sq_neutral_iSup {ι : Sort*} {F : ι → S.Sections} (h : ∀ i, SqNeutral S (F i)) :
    SqNeutral S (⨆ i, F i) := by
  intro w
  rw [iSup_apply]
  exact wc_semistable_iSup (S.neutral w) fun i => h i w

theorem sq_module_one (h : S.Module T) (hw : v ≤ w) :
    (S.send 1 v w).map (T v) ≤ T w :=
  h op_good_one ⟨1, op_scalar_one.symm⟩ (script_wc_one hw)

theorem sq_module_pow (h : S.Module T) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (hw : v + d ≤ w) :
    (S.send (scriptPow D q d) v w).map (T v) ≤ T w :=
  h (op_good_qpow q hd) ⟨_, rfl⟩ (script_wc_pow q hd hw)

theorem sq_module_len_mono (h : S.Module T) : Monotone (fun w => len (T w)) :=
  fun _ _ hw =>
    (Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hw) _).symm.trans_le
      (len_mono (sq_module_one h hw))

theorem sq_len_radix (S : SquareFull D) (q : Nat.Primes) {v w u : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hu : u = v + w) (U : (S.V v).obj.Cut) (V : (S.V w).obj.Cut) :
    len ((S.send 1 v u).map U ⊔ (S.send (scriptPow D q v) w u).map V) = len U + len V := by
  have a : v ≤ u := by simpa [hu]
  have b : w + v ≤ u := ((add_comm ..).trans hu.symm).le
  have l := len_val ((S.send 1 v u).map U) ((S.send (scriptPow D q v) w u).map V)
  rw [Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull a),
    Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hv b),
    bot_unique (le_trans (inf_le_inf (Stage.Obj.Hom.map_le_range ..) (Stage.Obj.Hom.map_le_range ..))
      (S.radix q hv hw hu).le),
    Stage.Obj.Cut.len_bot, zero_add] at l
  exact l

theorem sq_module_len_add (h : S.Module T) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    len (T v) + len (T w) ≤ len (T (v + w)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have a : v ≤ v + w := by simpa
  have b : w + v ≤ v + w := (add_comm ..).le
  refine le_trans ?_ (len_mono (sup_le (sq_module_one h a) (sq_module_pow h q hv b)))
  exact (sq_len_radix S q hv hw rfl _ _).ge

/-! ## `TapeFull` basic cut & register helpers (`TapeFull/Section.lean`) -/

theorem tape_take_mono (t : TapeFull S) (hreg : RegisterOk t) : Monotone t.take :=
  fun _ _ h => sup_eq_right.mp ((hreg.take_sup ..).symm.trans (congrArg t.take (sup_eq_right.mpr h)))

theorem tape_generic_mono (t : TapeFull S) (hreg : RegisterOk t) : Monotone t.generic :=
  fun _ _ h => tape_take_mono t hreg fun _ => Stage.Obj.Hom.map_mono _ (h _)

theorem tape_generic_bot (t : TapeFull S) (hreg : RegisterOk t) : t.generic ⊥ = ⊥ := by
  unfold TapeFull.generic SquareFull.evalLong
  have h : (fun n => (S.ev (S.long n) ((n : ℝ) + 1)).map ((⊥ : S.Sections) ((n : ℝ) + 1))) = ⊥ :=
    funext fun _ => Stage.Obj.Hom.map_bot _
  rw [h, hreg.take_bot]

theorem tape_act_scalar_bijective (t : TapeFull S) (hreg : RegisterOk t)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) (hne : f ≠ 0) :
    Bijective (t.act f) := by
  obtain ⟨g, hg, -, l, r⟩ := script_inverse_scalar hf hsc hne
  refine hom_bijective_of_comp (g := t.act g) ?_ ?_
  · change t.act g * t.act f = 1
    rw [← hreg.act_mul hg hf, l, hreg.act_one]
  · change t.act f * t.act g = 1
    rw [← hreg.act_mul hf hg, r, hreg.act_one]

theorem tape_act_commute (t : TapeFull S) (hreg : RegisterOk t)
    {f g : D.R} (hf : Op.Rat D.n f) (hg : Op.Rat D.n g) (h : Commute f g) :
    Commute (t.act f) (t.act g) := by
  rw [Commute, SemiconjBy, ← hreg.act_mul hf hg, h.eq, hreg.act_mul hg hf]

theorem tape_len_top (t : TapeFull S) (hreg : RegisterOk t) : len (⊤ : t.Cut) = 1 := by
  rw [len_top, hreg.total_cut]

theorem tape_len_le_one (t : TapeFull S) (hreg : RegisterOk t) (X : t.Cut) : len X ≤ 1 :=
  (len_mono le_top).trans_eq (tape_len_top t hreg)

theorem tape_le_sat_of_neutral (t : TapeFull S) {X : t.Cut} {T : S.Sections}
    (h : S.Module T) (hn : SqNeutral S T) (k : t.generic T ≤ X) : T ≤ t.sat X :=
  fun w => le_iSup_of_le T (le_iSup_of_le h (le_iSup_of_le hn (le_iSup_of_le k le_rfl)))

theorem tape_sat_mono (t : TapeFull S) : Monotone t.sat :=
  fun _ _ h w => iSup_le fun _ => iSup_le fun hT => iSup_le fun hn =>
    iSup_le fun k => tape_le_sat_of_neutral t hT hn (k.trans h) w

theorem tape_sat_top (t : TapeFull S) : t.sat ⊤ = ⊤ :=
  top_unique (tape_le_sat_of_neutral t (sq_module_top S) (sq_neutral_top S) le_top)

theorem tape_neutral_sat (t : TapeFull S) (X : t.Cut) : SqNeutral S (t.sat X) :=
  fun w => wc_semistable_iSup (S.neutral w) fun _ =>
    wc_semistable_iSup (S.neutral w) fun _ =>
      wc_semistable_iSup (S.neutral w) fun hn =>
        wc_semistable_iSup (S.neutral w) fun _ => hn w

theorem tape_sat_module (t : TapeFull S) (X : t.Cut) : S.Module (t.sat X) := by
  intro f hf hsc v w hw
  change (S.send f v w).map (⨆ T, ⨆ (_ : S.Module T), ⨆ (_ : SqNeutral S T), ⨆ (_ : t.generic T ≤ X), T v) ≤
    ⨆ T, ⨆ (_ : S.Module T), ⨆ (_ : SqNeutral S T), ⨆ (_ : t.generic T ≤ X), T w
  rw [Stage.Obj.Hom.map_iSup]
  refine iSup_mono fun T => ?_
  rw [Stage.Obj.Hom.map_iSup]
  refine iSup_mono fun hT => ?_
  rw [Stage.Obj.Hom.map_iSup]
  refine iSup_mono fun hn => ?_
  rw [Stage.Obj.Hom.map_iSup]
  exact iSup_mono fun _ => hT hf hsc hw

theorem tape_isClosed_stable (t : TapeFull S) (f : D.R) : IsClosed {X : t.Cut | t.Stable f X} :=
  Stage.Obj.Hom.isClosed_stable (t.act f)

/-! ## Generic cuts & saturation (`TapeFull/Generic.lean`) -/

theorem rank_iSup_le {L : Type*} [RankLat L] {ι : Type*} [Preorder ι] [Nonempty ι]
    [IsDirectedOrder ι] {U : ι → L} (hm : Monotone U) {r : ℝ} (h : ∀ i, len (U i) ≤ r) :
    len (⨆ i, U i) ≤ r :=
  le_of_tendsto (continuous_len.continuousAt.tendsto.comp (tendsto_atTop_iSup hm)) (.of_forall h)

theorem hom_map_inf_of_injective {C : Stage} {X Y : C.Obj} {f : Stage.Obj.Hom X Y}
    (hi : Injective f) (A B : X.Cut) : f.map (A ⊓ B) = f.map A ⊓ f.map B :=
  le_antisymm (le_inf (Stage.Obj.Hom.map_mono _ inf_le_left) (Stage.Obj.Hom.map_mono _ inf_le_right))
    fun _ ⟨h1, h2⟩ => by
      obtain ⟨a, ha, rfl⟩ := Stage.Obj.Hom.mem_map.mp h1
      obtain ⟨b, hb, hab⟩ := Stage.Obj.Hom.mem_map.mp h2
      have : b = a := hi hab
      subst this
      exact Stage.Obj.Hom.mem_map.mpr ⟨b, ⟨ha, hb⟩, rfl⟩

theorem tape_generic_inf (t : TapeFull S) (hreg : RegisterOk t) (U V : S.Sections) :
    t.generic (U ⊓ V) = t.generic U ⊓ t.generic V := by
  unfold TapeFull.generic
  rw [← hreg.take_inf]
  exact congrArg t.take (funext fun n => hom_map_inf_of_injective (sq_ev_long S n).1 _ _)

theorem tape_generic_sup (t : TapeFull S) (hreg : RegisterOk t) (U V : S.Sections) :
    t.generic (U ⊔ V) = t.generic U ⊔ t.generic V := by
  unfold TapeFull.generic
  rw [← hreg.take_sup]
  exact congrArg t.take (funext fun _ => Stage.Obj.Hom.map_sup ..)

theorem tape_len_generic_of_slope (t : TapeFull S) (hreg : RegisterOk t) {T : S.Sections} {r : ℝ}
    (h : Slope (fun w => len (T w)) r) : len (t.generic T) = r := by
  refine hreg.len_take _ ?_
  refine (h.tendsto.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).congr
    fun n => ?_
  rw [SquareFull.evalLong, Stage.Obj.Hom.len_map_of_injective (sq_ev_long S n).1]
  rfl

theorem tape_slope_generic (t : TapeFull S) (hreg : RegisterOk t) {T : S.Sections} (h : S.Module T) :
    Slope (fun w => len (T w)) (len (t.generic T)) := by
  obtain ⟨r, hr⟩ := Slope.exists_superadditive (Stage.Obj.Cut.len_nonneg _) (sq_module_len_mono h)
    (fun _ _ => sq_module_len_add h) (fun _ hw => sq_V_len_le S hw _)
  rwa [tape_len_generic_of_slope t hreg hr]

theorem tape_len_le_generic (t : TapeFull S) (hreg : RegisterOk t) {T : S.Sections} (h : S.Module T)
    {w : ℝ} (hw : 0 ≤ w) : len (T w) ≤ w * len (t.generic T) :=
  (tape_slope_generic t hreg h).lower hw (by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact sq_module_len_add h hx hw)

theorem tape_len_generic_le (t : TapeFull S) (hreg : RegisterOk t) {T : S.Sections} (h : S.Module T)
    {r : ℝ} (k : ∀ w, 0 ≤ w → len (T w) ≤ w * r) : len (t.generic T) ≤ r :=
  (tape_slope_generic t hreg h).le (Slope.linear _) ((eventually_ge_atTop 0).mono k)

theorem tape_generic_iSup (t : TapeFull S) (hreg : RegisterOk t)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {U : ι → S.Sections} (hm : Monotone U) (h : ∀ i, S.Module (U i)) :
    t.generic (⨆ i, U i) = ⨆ i, t.generic (U i) := by
  refine (rank_eq (iSup_le fun i => tape_generic_mono t hreg (le_iSup U i))
    (tape_len_generic_le t hreg (sq_module_iSup h) ?_)).symm
  intro w hw
  rw [iSup_apply]
  refine rank_iSup_le (fun _ _ e => hm e w) (fun i => (tape_len_le_generic t hreg (h i) hw).trans ?_)
  exact mul_le_mul_of_nonneg_left (len_mono (le_iSup (fun j => t.generic (U j)) i)) hw

theorem tape_generic_sat_le (t : TapeFull S) (hreg : RegisterOk t) (X : t.Cut) :
    t.generic (t.sat X) ≤ X := by
  let ι := {U : S.Sections // S.Module U ∧ SqNeutral S U ∧ t.generic U ≤ X}
  haveI : Nonempty ι := ⟨⊥, sq_module_bot S, sq_neutral_bot S, (tape_generic_bot t hreg).le.trans bot_le⟩
  haveI : IsDirectedOrder ι := by
    constructor
    intro U V
    refine ⟨⟨U.val ⊔ V.val, sq_module_sup U.property.1 V.property.1,
      sq_neutral_sup U.property.2.1 V.property.2.1, ?_⟩,
      le_sup_left (a := U.val), le_sup_right (b := V.val)⟩
    rw [tape_generic_sup t hreg]
    exact sup_le U.property.2.2 V.property.2.2
  have e : t.sat X ≤ ⨆ i : ι, i.val := fun w => by
    rw [iSup_apply]
    exact iSup_le fun U => iSup_le fun hm => iSup_le fun hn => iSup_le fun k =>
      le_iSup (fun i : ι => i.val w) ⟨U, hm, hn, k⟩
  refine (tape_generic_mono t hreg e).trans ?_
  rw [tape_generic_iSup t hreg (U := fun i : ι => i.val) (fun _ _ k => k) (fun i => i.property.1)]
  exact iSup_le fun i => i.property.2.2

theorem tape_generic_sat (t : TapeFull S) (hreg : RegisterOk t) {X : t.Cut} (hX : t.Small X) :
    t.generic (t.sat X) = X := by
  obtain ⟨c, h⟩ := hX
  refine rank_eq (tape_generic_sat_le t hreg X) ((Slope.affine _ c).le
    (tape_slope_generic t hreg (tape_sat_module t X)) (.of_forall fun w => ?_))
  exact sub_le_iff_le_add.mpr (h w)

/-! ## Saturation action & scalar stability (`TapeFull/SatAction.lean`) -/

def sqForward (S : SquareFull D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f (w - c) w).map (T (w - c))

def sqBackward (S : SquareFull D) (f : D.R) (c : ℝ) (T : S.Sections) : S.Sections :=
  fun w => (S.send f w (w + c)).comap (T (w + c))

theorem sq_forward_le_iff (S : SquareFull D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ ∀ w, (S.send f w (w + c)).map (T w) ≤ U (w + c) := by
  constructor
  · intro h w; specialize h (w + c); rwa [sqForward, add_sub_cancel_right] at h
  · intro h w; specialize h (w - c); rwa [sub_add_cancel] at h

theorem sq_forward_gc (S : SquareFull D) (f : D.R) (c : ℝ) (T U : S.Sections) :
    sqForward S f c T ≤ U ↔ T ≤ sqBackward S f c U := by
  rw [sq_forward_le_iff]
  exact forall_congr' fun _ => Stage.Obj.Hom.gc ..

theorem sq_neutral_forward {f : D.R} {c : ℝ} (h : SqNeutral S T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : SqNeutral S (sqForward S f c T) :=
  fun _ => wc_semistable_map (S.neutral _) (S.neutral _) (S.send_integral hf (by linarith)) (h _)

theorem sq_neutral_backward {f : D.R} {c : ℝ} (h : SqNeutral S T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : SqNeutral S (sqBackward S f c T) :=
  fun _ => wc_semistable_comap (S.neutral _) (S.neutral _) (S.send_integral hf (by linarith)) (h _)

theorem sq_module_forward {f : D.R} {c : ℝ} (h : S.Module T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : S.Module (sqForward S f c T) := by
  intro g hg hsc v w hw
  have h' : v - c + Op.cost D.n g ≤ w - c := by linarith
  unfold sqForward
  rw [← Stage.Obj.Hom.comp_map,
    cab_send_comm S.toCabinetFull hg hf (by obtain ⟨x, rfl⟩ := hsc; exact op_scalar_commute x f)
      hw (by linarith) (by linarith) h',
    Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ (h hg hsc h')

theorem sq_module_backward {f : D.R} {c : ℝ} (h : S.Module T) (hf : Op.Good D.n f)
    (hc : Op.cost D.n f ≤ c) : S.Module (sqBackward S f c T) := by
  intro g hg hsc v w hw
  have h' : v + c + Op.cost D.n g ≤ w + c := by linarith
  unfold sqBackward
  rw [Stage.Obj.Hom.gc, ← Stage.Obj.Hom.comp_comap,
    cab_send_comm S.toCabinetFull hf hg (by obtain ⟨x, rfl⟩ := hsc; exact (op_scalar_commute x f).symm)
      (by linarith) hw h' (by linarith),
    Stage.Obj.Hom.comp_comap]
  exact Stage.Obj.Hom.comap_mono _ ((Stage.Obj.Hom.gc ..).mp (h hg hsc h'))

theorem tape_generic_prefix (t : TapeFull S) (hreg : RegisterOk t) (h : S.Module T)
    {c : ℝ} (hc : 0 ≤ c) : t.generic (sqForward S 1 c T) = t.generic T := by
  apply eq_of_len_eq
  · exact tape_generic_mono t hreg fun _ => sq_module_one h (sub_le_self _ hc)
  · apply tape_len_generic_of_slope t hreg
    have e : (fun w => len (sqForward S 1 c T w)) = fun w => len (T (w - c)) :=
      funext fun _ => Stage.Obj.Hom.len_map_of_injective
        (cab_send_one_inj S.toCabinetFull (sub_le_self _ hc)) _
    rw [e]
    exact (tape_slope_generic t hreg h).shift c

theorem tape_generic_forward (t : TapeFull S) (hreg : RegisterOk t) (h : S.Module T)
    {f : D.R} {c : ℝ} (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) :
    t.generic (sqForward S f c T) = (t.act f).map (t.generic T) := by
  have hn := (op_good_cost_nonneg hf).trans hc
  rw [← tape_generic_prefix t hreg h hn]
  unfold TapeFull.generic
  rw [← hreg.take_act (op_good_rat hf)]
  refine congrArg t.take (funext fun n => ?_)
  simp only [SquareFull.evalLong, sqForward]
  rw [← Stage.Obj.Hom.comp_map, S.ev_send _ hf (by linarith), Stage.Obj.Hom.comp_map]
  congr 1
  rw [← Stage.Obj.Hom.comp_map, cab_ev_send_one S.toCabinetFull _ (sub_le_self _ hn)]

theorem tape_sat_backward (t : TapeFull S) (hreg : RegisterOk t) {f : D.R} {c : ℝ}
    (hf : Op.Good D.n f) (hc : Op.cost D.n f ≤ c) (Y : t.Cut) :
    t.sat ((t.act f).comap Y) = sqBackward S f c (t.sat Y) := by
  apply le_antisymm
  · rw [← sq_forward_gc]
    refine tape_le_sat_of_neutral t (sq_module_forward (tape_sat_module t _) hf hc)
      (sq_neutral_forward (tape_neutral_sat t _) hf hc) ?_
    rw [tape_generic_forward t hreg (tape_sat_module t _) hf hc, Stage.Obj.Hom.gc]
    exact tape_generic_sat_le t hreg _
  · have hm := sq_module_backward (tape_sat_module t Y) hf hc
    refine tape_le_sat_of_neutral t hm (sq_neutral_backward (tape_neutral_sat t Y) hf hc) ?_
    rw [← Stage.Obj.Hom.gc, ← tape_generic_forward t hreg hm hf hc]
    exact (tape_generic_mono t hreg ((sq_forward_gc ..).mpr le_rfl)).trans (tape_generic_sat_le t hreg _)

theorem tape_sat_act (t : TapeFull S) (hreg : RegisterOk t) {f : D.R} (hf : Op.Good D.n f)
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    t.sat ((t.act f).comap Y) w = (S.send f w w').comap (t.sat Y w') := by
  rw [tape_sat_backward t hreg hf (show _ ≤ w' - w by linarith), sqBackward, add_sub_cancel w w']

theorem tape_stable_generic_good (t : TapeFull S) (hreg : RegisterOk t) (h : S.Module T)
    {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) := by
  unfold TapeFull.Stable
  rw [← tape_generic_forward t hreg h hf le_rfl]
  exact tape_generic_mono t hreg ((sq_forward_le_iff ..).mpr (fun _ => h hf hsc le_rfl))

theorem tape_stable_generic (t : TapeFull S) (hreg : RegisterOk t) (h : S.Module T)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) :
    t.Stable f (t.generic T) := by
  obtain ⟨x, hx, hg, hgf⟩ := id hf
  have ine : (Op.scalar (S := D.S) (G := Gate) x : D.R) ≠ 0 := op_scalar_ne_zero hx
  have hgsc : OpScalar (Op.scalar (S := D.S) (G := Gate) x : D.R) := ⟨x, rfl⟩
  have hinj := (tape_act_scalar_bijective t hreg (op_good_rat hg) hgsc ine).1
  have s := tape_stable_generic_good t hreg h hgf (by
    obtain ⟨y, rfl⟩ := hsc; exact ⟨x * y, (op_scalar_mul x y).symm⟩)
  rw [TapeFull.Stable, hreg.act_mul (op_good_rat hg) hf, Stage.Obj.Hom.mul_map] at s
  have heq_map : (t.act (Op.scalar x)).map (t.generic T) = t.generic T :=
    eq_of_len_eq (tape_stable_generic_good t hreg h hg hgsc)
      (Stage.Obj.Hom.len_map_of_injective hinj _)
  have u := (t.act (Op.scalar x)).comap_mono (s.trans heq_map.ge)
  rwa [Stage.Obj.Hom.comap_map_of_injective hinj, Stage.Obj.Hom.comap_map_of_injective hinj] at u

theorem tape_stable_scalar (t : TapeFull S) (hreg : RegisterOk t)
    {f : D.R} (hf : Op.Rat D.n f) (hsc : OpScalar f) {X : t.Cut} (hX : t.Adm X) :
    t.Stable f X := by
  refine closure_minimal ?_ (tape_isClosed_stable t f) hX
  intro Y hY
  rw [← tape_generic_sat t hreg hY]
  exact tape_stable_generic t hreg (tape_sat_module t Y) hf hsc

theorem tape_comap_sat_scalar (t : TapeFull S) (hreg : RegisterOk t)
    {f : D.R} (hf : Op.Good D.n f) (hsc : OpScalar f) (hne : f ≠ 0)
    {w w' : ℝ} (hw : w + Op.cost D.n f ≤ w') (Y : t.Cut) :
    (S.send f w w').comap (t.sat Y w') = t.sat Y w := by
  refine le_antisymm ?_ ((Stage.Obj.Hom.gc ..).mp (tape_sat_module t Y hf hsc hw))
  rw [← tape_sat_act t hreg hf hw]
  refine tape_le_sat_of_neutral t (tape_sat_module t ((t.act f).comap Y))
    (tape_neutral_sat t ((t.act f).comap Y)) ?_ w
  have hinj := (tape_act_scalar_bijective t hreg (op_good_rat hf) hsc hne).1
  have heq_map : (t.act f).map (t.generic (t.sat ((t.act f).comap Y))) =
      t.generic (t.sat ((t.act f).comap Y)) :=
    eq_of_len_eq (tape_stable_generic_good t hreg (tape_sat_module t _) hf hsc)
      (Stage.Obj.Hom.len_map_of_injective hinj _)
  rw [← heq_map, Stage.Obj.Hom.gc]
  exact tape_generic_sat_le t hreg _

/-! ## Sampling & `len_sat_cheap` (`TapeFull/Sample.lean`, `TapeFull/Defect.lean`) -/

def sqSample (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) : (S.V d).obj.Cut :=
  ⨆ w, (sqLow S q d w).map (T w)

theorem sq_low_le_sample (S : SquareFull D) (q : Nat.Primes) (d : ℝ) (T : S.Sections) (w : ℝ) :
    (sqLow S q d w).map (T w) ≤ sqSample S q d T :=
  le_iSup (fun v => (sqLow S q d v).map (T v)) w

theorem sq_module_mono_low (q : Nat.Primes) (d : ℝ) (h : S.Module T) :
    Monotone fun w => (sqLow S q d w).map (T w) := by
  intro v w hw
  dsimp only
  rw [← sq_low_prefix S q d hw, Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ (sq_module_one h hw)

theorem sq_len_low (S : SquareFull D) (q : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) (T : S.Sections)
    {v w : ℝ} (hw : v + d = w) :
    len ((sqLow S q d w).map (T w)) =
      len (T w) - len ((S.send (scriptPow D q d) v w).comap (T w)) := by
  rw [Stage.Obj.Hom.len_map, gap_eq, sq_low_ker S q hd, show w - d = v by linarith, inf_comm,
    ← Stage.Obj.Hom.map_comap,
    Stage.Obj.Hom.len_map_of_injective (cab_send_pow_inj S.toCabinetFull q hd hw.le)]

theorem tape_len_sample_le (t : TapeFull S) (hreg : RegisterOk t) (q : Nat.Primes) {d : ℝ}
    (hd : 0 ≤ d) (h : S.Module T) :
    len (sqSample S q d T) ≤ d * len (t.generic T) := by
  refine rank_iSup_le (sq_module_mono_low q d h) (fun w => (tape_slope_generic t hreg h).lower hd ?_)
  filter_upwards [eventually_ge_atTop w] with v hv
  rw [add_comm, ← le_sub_iff_add_le]
  refine (len_mono (sq_module_mono_low q d h (show w ≤ v + d by linarith))).trans ?_
  rw [sq_len_low S q hd T rfl]
  exact sub_le_sub_left (len_mono ((Stage.Obj.Hom.gc ..).mp (sq_module_pow h q hd le_rfl))) _

theorem tape_len_sat_le (t : TapeFull S) (hreg : RegisterOk t) (X : t.Cut) {w : ℝ} (hw : 0 ≤ w) :
    len (t.sat X w) ≤ w * len X :=
  (tape_len_le_generic t hreg (tape_sat_module t X) hw).trans
    (mul_le_mul_of_nonneg_left (len_mono (tape_generic_sat_le t hreg X)) hw)

theorem tape_len_sat_cheap (t : TapeFull S) (hreg : RegisterOk t) {X : t.Cut} (hX : t.Cheap X)
    {w : ℝ} (hw : 0 ≤ w) : len (t.sat X w) = w * len X := by
  obtain ⟨⟨c, hc⟩, hht⟩ := hX
  have hle : w * len X - len (t.sat X w) ≤ 0 := by
    rw [← hht]
    exact le_ciSup ⟨c, Set.forall_mem_range.mpr fun u => by have := hc u; linarith⟩ w
  exact (tape_len_sat_le t hreg X hw).antisymm (by linarith)

theorem tape_small_adm (t : TapeFull S) {X : t.Cut} (hX : t.Small X) : t.Adm X := subset_closure hX

end SquareMod

end Conjectures.Bsd.ShaAvTapeP457RegColors

end
end

section
/-
Copyright 2026 Contributors to Goldbach Proofs.
Licensed under the Apache License, Version 2.0.
-/

/-!
# `Conjectures.Bsd.ShaAvTapeP457RegisterColors`

Complete proof of `Conjectures.Bsd.ShaAvTapeFull.BlockTape1RegisterColors`
(`L-bsd-sha-av-tape-p457-register-colors`).

Ports:
  - `OAI.NumberTheory.ShaFiniteness.Direct.{Blocks,Ortho,Project}` (public wrapper)
  - `OAI.NumberTheory.ShaFiniteness.Tape.Register.{Construction,Pile,Train,Band,Palette,Color}`
  - `OAI.NumberTheory.ShaFiniteness.Tape.Chroma`
  - Uses `StagePortal.theory : StagePortalTheory` from `ClosureShaAvImpossibleV1`.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvTapeP457RegColors

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeFull

/-! ## Public `RBlocks` wrapper (mirrors `Core.lean`'s `Blocks`) -/

structure RBlocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace RBlocks

variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : RBlocks L ι)

def glue (A : ι → L) : L := ⨆ i, b.block i ⊓ A i
def Split (A : L) : Prop := b.glue (fun _ => A) = A

theorem len_iSup {A : ι → L} (h : ∀ i, A i ≤ b.block i) :
    len (⨆ i, A i) = ∑ i, len (A i) := by
  have hb : arRedundancy Finset.univ b.block = 0 := by
    unfold arRedundancy
    have hs : Finset.univ.sup b.block = ⊤ := by
      rw [Finset.sup_eq_iSup]
      simpa only [Finset.mem_univ, iSup_pos] using b.cover
    rw [hs, b.mass, len_top, sub_self]
  have ha : arRedundancy Finset.univ A = 0 :=
    le_antisymm ((arRedundancy_mono (fun i _ => h i)).trans_eq hb) (arRedundancy_nonneg ..)
  symm
  simpa [arRedundancy, sub_eq_zero, Finset.sup_eq_iSup] using ha

theorem len_glue (A : ι → L) : len (b.glue A) = ∑ i, len (b.block i ⊓ A i) :=
  b.len_iSup (fun _ => inf_le_left)

theorem iSup_inf {A B : ι → L} (ha : ∀ i, A i ≤ b.block i) (hb : ∀ i, B i ≤ b.block i) :
    (⨆ i, A i) ⊓ (⨆ i, B i) = ⨆ i, A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i))
  have hs : (⨆ i, A i) ⊔ (⨆ i, B i) = ⨆ i, A i ⊔ B i := by rw [iSup_sup_eq]
  have h := len_val (⨆ i, A i) (⨆ i, B i)
  rw [hs, b.len_iSup (fun i => sup_le (ha i) (hb i)), b.len_iSup ha, b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i, len (A i ⊔ B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

theorem glue_le {A : ι → L} {X : L} (h : ∀ i, b.block i ⊓ A i ≤ X) : b.glue A ≤ X :=
  iSup_le h

def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

theorem block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

theorem mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr; intro i
  by_cases h : i ∈ s <;> simp [h]

theorem mask_empty : b.mask ∅ = ⊥ := by simp [mask]
theorem mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]
theorem mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

theorem mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (iSup₂_le fun _ h => b.block_le_mask (Or.inl h))
      (iSup₂_le fun _ h => b.block_le_mask (Or.inr h)))

theorem mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue]
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [hi, hj]

theorem block_compl {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) : IsCompl (b.block i) (b.mask {i}ᶜ) := by
  rw [← b.mask_singleton i]
  exact IsCompl.of_eq
    (by rw [← b.mask_inter, Set.inter_compl_self, b.mask_empty])
    (by rw [← b.mask_union, Set.union_compl_self, b.mask_univ])

def proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) : Stage.Obj.Hom X X :=
  (b.block i).incl.comp
    ((cutAlong (b.block_compl i)).symm.hom.comp (b.mask {i}ᶜ).proj)

theorem proj_mem {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) (x : X) : b.proj i x ∈ b.block i :=
  (b.block i).incl_mem _

theorem proj_on {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) {x : X} {i : ι} (h : x ∈ b.block i) : b.proj i x = x :=
  congrArg (b.block i).incl ((cutAlong (b.block_compl i)).symm_apply_apply ⟨x, h⟩)

theorem proj_off {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) {x : X} {i j : ι} (h : x ∈ b.block i) (hne : i ≠ j) :
    b.proj j x = 0 := by
  have hm : x ∈ b.mask {j}ᶜ := b.block_le_mask (show i ∈ ({j} : Set ι)ᶜ from hne) h
  rw [proj, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply,
    (Stage.Obj.Cut.proj_eq_zero _ _).mpr hm, map_zero, map_zero]

theorem range_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (i : ι) : (b.proj i).range = b.block i :=
  le_antisymm
    (fun _ hx => let ⟨y, hy⟩ := Stage.Obj.Hom.mem_range.mp hx; hy ▸ b.proj_mem i y)
    (fun x hx => Stage.Obj.Hom.mem_range.mpr ⟨x, b.proj_on hx⟩)

theorem proj_mul_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : RBlocks X.Cut ι) (i j : ι) :
    b.proj i * b.proj j = if i = j then b.proj i else 0 := by
  split_ifs with h
  · subst h; exact Stage.Obj.Hom.ext fun _ => b.proj_on (b.proj_mem i _)
  · exact Stage.Obj.Hom.ext fun _ => b.proj_off (b.proj_mem j _) (Ne.symm h)

theorem hom_ext {C : Stage} [C.Full] {X Y : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) {f g : Stage.Obj.Hom X Y}
    (h : ∀ i, ∀ x ∈ b.block i, f x = g x) : f = g := by
  have k : ⊤ ≤ (f - g).ker := by
    rw [← b.cover]
    exact iSup_le fun i x hx => Stage.Obj.Hom.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))
  exact Stage.Obj.Hom.ext fun _ => sub_eq_zero.mp (Stage.Obj.Hom.mem_ker.mp (k Stage.Obj.Cut.mem_top))

theorem sum_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) : ∑ i, b.proj i = 1 :=
  b.hom_ext fun i x hx => by
    rw [Stage.Obj.Hom.sum_apply, Fintype.sum_eq_single i, b.proj_on hx]
    · rfl
    · exact fun j h => b.proj_off hx h.symm

theorem commute_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : RBlocks X.Cut ι) (τ : ι → ι) (hτ : Function.Injective τ) {f : Stage.Obj.Hom X X}
    (h : ∀ i, f.map (b.block i) ≤ b.block (τ i)) (i : ι) :
    f * b.proj i = b.proj (τ i) * f :=
  b.hom_ext fun j x hx => by
    have hy := h j (f.map_mem hx)
    change f (b.proj i x) = b.proj (τ i) (f x)
    rcases eq_or_ne j i with rfl | hne
    · rw [b.proj_on hx, b.proj_on hy]
    · rw [b.proj_off hx hne, b.proj_off hy (hτ.ne hne), map_zero]

end RBlocks

/-! ## Trivial `Tower` for `RegisterColors` (unconstrained by `RegisterOk` / `ColorsOk`) -/

def trivialTower {H : Stage} (u : ℝ) (hu : 0 < u) (Z : H.Obj) [Subsingleton Z] :
    Tower (H.trivialMotion u hu) where
  α := PUnit.{2}
  suf _ := ⊤
  run _ := AddMonoidHom.id _
  anti _ _ _ _ _ := trivial
  cover _ := ⟨0, trivial⟩
  sep _ _ := Subsingleton.elim ..
  complete _ _ := ⟨PUnit.unit, fun _ => trivial⟩
  run_zero _ := rfl
  run_add _ _ _ := rfl
  run_mem _ := fun _ => trivial
  bar _ _ := Z
  see _ _ := 0
  surj _ _ y := ⟨0, Subsingleton.elim ..⟩
  see_eq_zero _ := by simp
  trim_ex _ _ := ⟨0, fun _ => rfl⟩
  slide_ex _ _ _ := ⟨0, Stage.Obj.Hom.isHom 0, fun _ => rfl⟩

/-! ## Register Builder (`TapeFull/Register/Construction.lean`) -/

def tapeScale : ScoreScale ℕ :=
  { ScoreScale.seq (Ultrafilter.of atTop) with
    wt := fun n => (n + 1 : ℝ)⁻¹
    pos := fun _ => by positivity }

theorem tapeScale_free : tapeScale.Free := Ultrafilter.of_le _

theorem tapeScale_reads {x : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun n => x n / (n + 1 : ℝ)) atTop (𝓝 r)) : tapeScale.Reads x r :=
  (h.mono_left tapeScale_free).congr fun _ => by
    simp [tapeScale, ScoreScale.seq, ScoreScale.total, div_eq_inv_mul]

abbrev tapeRolls {D : Script} (S : SquareFull D) : ObFam (fun _ : ℕ => S.W.C) :=
  fun n => (S.slot (S.long n)).obj

theorem tapeUnit {D : Script} (S : SquareFull D) :
    tapeScale.Reads (fun n => (tapeRolls S n).vol) 1 :=
  tapeScale_reads (tendsto_const_nhds.congr fun n => by
    rw [S.slot_vol, cab_long_width, div_self (by positivity)])

theorem build_register {D : Script} (S : SquareFull D) :
    ∃ t : TapeFull S, RegisterOk t := by
  let _ : StagePortalTheory := StagePortal.theory
  obtain ⟨C, _, _, hC, ⟨P⟩⟩ := StagePortalTheory.create tapeScale (fun _ => S.W.C)
  obtain ⟨R, ⟨l⟩⟩ := P.has (X := tapeRolls S) (tapeUnit S).bound
  have _ : C.Full := hC tapeScale_free
  let op (f : D.R) (n : ℕ) := (S.slot (S.long n)).vert f
  have _ : Subsingleton (S.V 0).obj := cab_subsingleton_V S.toCabinetFull le_rfl
  let vert (v : AllVPlace D.K) : Tower (S.vertMotion v) :=
    trivialTower (VPlaceWeight v.2) (VPlaceWeight_pos v.2) (S.V 0).obj
  let put (v : AllVPlace D.K) (w : ℝ) : (S.V w).obj →+ vert v := 0
  let t : TapeFull S := ⟨C, R, l.cut, fun f => l.map l (op f), vert, put, sqLow S, sqLowAct S⟩
  refine ⟨t, ?_⟩
  refine {
    total_cut := l.reads_vol.unique (tapeUnit S)
    act_one := (congrArg (l.map l) (funext fun _ => baction_vert_one _)).trans l.map_id
    act_add := fun h k => (congrArg (l.map l)
      (funext fun _ => baction_vert_add _ h k)).trans (l.map_add l _ _)
    act_mul := fun h k => (congrArg (l.map l)
      (funext fun _ => baction_vert_mul _ h k)).trans (l.map_comp l l _ _)
    len_act_range := ?_
    take_bot := l.cut_bot
    take_top := l.cut_top
    take_inf := l.cut_inf
    take_sup := l.cut_sup
    len_take := fun X _ h => (l.reads_len X).unique (tapeScale_reads h)
    take_act := fun _ _ => l.cut_map l _ _ }
  intro f hf hp
  change len (l.map l (op f)).range = _
  rw [← l.cut_range]
  apply (l.reads_len _).unique
  simpa only [one_mul] using ((tapeUnit S).mul_const (Op.rank f)).congr fun n =>
    ((S.full (S.long n)).rank_vert hp hf).symm

/-! ## Finite trains (`TapeFull/Register/Pile.lean`) -/

section Trains

variable {D : Script} {S : SquareFull D} (q : Nat.Primes) (p : ℝ) (s : S.menu) {d d' : ℝ}

def pile (U : (S.V d).obj.Cut) : ℕ → (S.slot s).obj.Cut
  | 0 => ⊥
  | k + 1 => (S.ev s d).map U ⊔ ((S.slot s).vert (scriptPow D q p)).map (pile U k)

theorem pile_mono (U : (S.V d).obj.Cut) : Monotone (pile q p s U) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact bot_le
  | succ n ih => exact sup_le_sup_left (Stage.Obj.Hom.map_mono _ ih) _

theorem pile_bot (d : ℝ) (n : ℕ) : pile q p s (d := d) ⊥ n = ⊥ := by
  induction n with
  | zero => rfl
  | succ _ ih => simp [pile, ih, Stage.Obj.Hom.map_bot]

theorem pile_sup (U V : (S.V d).obj.Cut) (n : ℕ) :
    pile q p s (U ⊔ V) n = pile q p s U n ⊔ pile q p s V n := by
  induction n with
  | zero => simp [pile]
  | succ n ih => simp only [pile, ih, Stage.Obj.Hom.map_sup]; ac_rfl

theorem pile_send (U : (S.V d).obj.Cut) {f : D.R} (hf : Op.Good D.n f)
    (hw : d + Op.cost D.n f ≤ d') (n : ℕ) :
    pile q p s ((S.send f d d').map U) n =
      ((S.slot s).vert f).map (pile q p s U n) := by
  have c : Commute ((S.slot s).vert (scriptPow D q p)) ((S.slot s).vert f) :=
    baction_vert_pow_commute (C := S.W.C) (S.slot s).toBAction (op_good_rat hf) q p
  induction n with
  | zero => simp [pile, Stage.Obj.Hom.map_bot]
  | succ n ih =>
    rw [pile, pile, ih, ← Stage.Obj.Hom.comp_map, S.ev_send s hf hw, Stage.Obj.Hom.comp_map,
      ← Stage.Obj.Hom.mul_map, c.eq, Stage.Obj.Hom.mul_map, Stage.Obj.Hom.map_sup]

theorem pile_model {p : ℝ} (hp : 0 ≤ p) (hd : d ≤ p) {U : (S.V d).obj.Cut}
    {T : S.Sections} (hT : S.Module T) (hU : U ≤ T d) (n : ℕ) :
    ∃ V ≤ T (n * p), (S.ev s _).map V = pile q p s U n ∧ len V = n * len U := by
  induction n with
  | zero => exact ⟨⊥, bot_le, Stage.Obj.Hom.map_bot _, by simp [Stage.Obj.Cut.len_bot]⟩
  | succ n ih =>
    obtain ⟨V, hV, e, l⟩ := ih
    have hn : 0 ≤ (n : ℝ) * p := by positivity
    let w : ℝ := (n.succ : ℝ) * p
    have hw : w = p + n * p := by dsimp [w]; push_cast; ring
    have a : p ≤ w := by rw [hw]; simpa
    have b : (n : ℝ) * p + p ≤ w := by rw [hw, add_comm]
    refine ⟨(S.send 1 p w).map ((S.send 1 d p).map U) ⊔
      (S.send (scriptPow D q p) _ w).map V, ?_, ?_, ?_⟩
    · exact sup_le ((Stage.Obj.Hom.map_mono _ ((Stage.Obj.Hom.map_mono _ hU).trans
        (sq_module_one hT hd))).trans (sq_module_one hT a))
        ((Stage.Obj.Hom.map_mono _ hV).trans (sq_module_pow hT q hp b))
    · rw [Stage.Obj.Hom.map_sup, ← Stage.Obj.Hom.comp_map, cab_ev_send_one S.toCabinetFull s a,
        ← Stage.Obj.Hom.comp_map, cab_ev_send_one S.toCabinetFull s hd,
        ← Stage.Obj.Hom.comp_map, S.ev_send s (op_good_qpow q hp) (script_wc_pow q hp b),
        Stage.Obj.Hom.comp_map, e, pile]
    · rw [sq_len_radix S q hp hn hw,
        Stage.Obj.Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hd), l]
      push_cast; ring

end Trains

/-! ## Periodic trains, bands, palette, and coloring (`TapeFull/Register/{Train,Band,Palette,Color}.lean`) -/

section RegisterColor

variable {D : Script} {S : SquareFull D} (t : TapeFull S) (hreg : RegisterOk t)
variable (q : Nat.Primes) (p : ℝ) {d d' : ℝ}
include hreg

def train (U : (S.V d).obj.Cut) : t.Cut :=
  t.take fun n => pile q p (S.long n) U ⌊(n + 1 : ℝ) / p⌋₊

omit hreg in
theorem train_def (U : (S.V d).obj.Cut) :
    train t q p U = t.take fun n => pile q p (S.long n) U ⌊(n + 1 : ℝ) / p⌋₊ := rfl

theorem train_sup (U V : (S.V d).obj.Cut) :
    train t q p (U ⊔ V) = train t q p U ⊔ train t q p V := by
  simp_rw [train, pile_sup]
  exact hreg.take_sup ..

theorem train_bot (d : ℝ) : train t q p (d := d) ⊥ = ⊥ := by
  simp_rw [train, pile_bot]
  exact hreg.take_bot

theorem train_mono : Monotone (train t q p (d := d)) :=
  fun U V h => sup_eq_right.mp ((train_sup t hreg q p U V).symm.trans (congrArg _ (sup_eq_right.mpr h)))

theorem train_send (U : (S.V d).obj.Cut) {f : D.R} (hf : Op.Good D.n f)
    (hw : d + Op.cost D.n f ≤ d') :
    train t q p ((S.send f d d').map U) = (t.act f).map (train t q p U) := by
  simp_rw [train, pile_send q p _ U hf hw]
  exact hreg.take_act (op_good_rat hf) _

omit t hreg in
theorem long_tends : Tendsto (fun n : ℕ => (n + 1 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

theorem take_constant (U : (S.V d).obj.Cut) :
    t.take (fun n => (S.ev (S.long n) d).map U) = ⊥ := by
  symm
  apply eq_of_len_eq bot_le
  rw [Stage.Obj.Cut.len_bot]
  symm; apply hreg.len_take
  refine (tendsto_const_nhds.div_atTop long_tends (a := len U)).congr' ?_
  filter_upwards [long_tends.eventually (eventually_ge_atTop d)] with n hn
  rw [Stage.Obj.Hom.len_map_of_injective (S.inj _ (by rwa [cab_long_width]))]

theorem len_act_pow (X : t.Cut) :
    len ((t.act (scriptPow D q p)).map X) = len X :=
  Stage.Obj.Hom.len_map_of_injective (tape_act_scalar_bijective t hreg (op_rat_qpow q p)
    ⟨_, rfl⟩ (scriptPow_ne_zero_eq q p)).1 X

theorem train_shift (U : (S.V d).obj.Cut) :
    (t.act (scriptPow D q p)).map (train t q p U) = train t q p U := by
  symm
  refine eq_of_len_eq ?_ (len_act_pow t hreg q p _).symm
  rw [← bot_sup_eq ((t.act _).map _), ← take_constant t hreg U, train,
    ← hreg.take_act (op_rat_qpow q p), ← hreg.take_sup]
  exact tape_take_mono t hreg fun n => pile_mono q p (S.long n) U (Nat.le_succ _)

omit t hreg in
theorem train_fit {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ↑⌊(n + 1 : ℝ) / p⌋₊ * p ≤ n + 1 :=
  (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))

theorem train_le_generic {p : ℝ} (hp : 0 < p) (hd : d ≤ p) {U : (S.V d).obj.Cut}
    {T : S.Sections} (hT : S.Module T) (hU : U ≤ T d) :
    train t q p U ≤ t.generic T := by
  refine tape_take_mono t hreg fun n => ?_
  obtain ⟨V, hV, e, -⟩ := pile_model q (S.long n) hp.le hd hT hU ⌊(n + 1 : ℝ) / p⌋₊
  rw [← e, ← cab_ev_send_one S.toCabinetFull _ (train_fit hp n), Stage.Obj.Hom.comp_map]
  exact Stage.Obj.Hom.map_mono _ ((Stage.Obj.Hom.map_mono _ hV).trans (sq_module_one hT (train_fit hp n)))

theorem len_train {p : ℝ} (hp : 0 < p) (hd : d ≤ p) (U : (S.V d).obj.Cut) :
    len (train t q p U) = len U / p := by
  apply hreg.len_take
  have h := (tendsto_nat_floor_div_atTop.comp
    (long_tends.atTop_div_const hp)).mul_const (len U / p)
  rw [one_mul] at h
  refine h.congr fun n => ?_
  obtain ⟨V, -, e, l⟩ := pile_model q (S.long n) hp.le hd
    (U := U) (sq_module_top S) le_top ⌊(n + 1 : ℝ) / p⌋₊
  rw [← e, Stage.Obj.Hom.len_map_of_injective (S.inj _ (by rw [cab_long_width]; exact train_fit hp n)),
    l, Function.comp_apply]
  field_simp

def band (a d : ℝ) : t.Cut :=
  (t.act (scriptPow D q a)).map (train t q p (d := d) ⊤)

theorem band_period (a d : ℝ) : band t q p (a + p) d = band t q p a d := by
  rw [band, scriptPow_add_eq, hreg.act_mul (op_rat_qpow ..) (op_rat_qpow ..),
    Stage.Obj.Hom.mul_map, train_shift t hreg]
  rfl

theorem band_shift (a b d : ℝ) :
    (t.act (scriptPow D q b)).map (band t q p a d) = band t q p (a + b) d := by
  rw [band, ← Stage.Obj.Hom.mul_map, ← hreg.act_mul (op_rat_qpow ..) (op_rat_qpow ..),
    ← scriptPow_add_eq, add_comm b]
  rfl

theorem band_spread (a : ℝ) {f : D.R} (hf : Op.Good D.n f) (hw : d + Op.cost D.n f ≤ d') :
    (t.act f).map (band t q p a d) ≤ band t q p a d' := by
  rw [band, ← Stage.Obj.Hom.mul_map,
    (tape_act_commute t hreg (op_good_rat hf) (op_rat_qpow ..) (scriptPow_commute_eq q a f).symm).eq,
    Stage.Obj.Hom.mul_map, ← train_send t hreg q p _ hf hw]
  exact Stage.Obj.Hom.map_mono _ (train_mono t hreg q p le_top)

theorem band_zero (a : ℝ) : band t q p a 0 = ⊥ := by
  rw [band, cab_bot_V S.toCabinetFull le_rfl ⊤, train_bot t hreg, Stage.Obj.Hom.map_bot]

theorem band_split (a : ℝ) (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    band t q p a (d + d') = band t q p a d ⊔ band t q p (a + d) d' := by
  rw [band, ← sq_radix_sup S q hd hd' rfl, train_sup t hreg, Stage.Obj.Hom.map_sup,
    ← Stage.Obj.Hom.map_top, ← Stage.Obj.Hom.map_top,
    train_send t hreg q p _ op_good_one (script_wc_one (by simpa)), hreg.act_one,
    Stage.Obj.Hom.one_map,
    train_send t hreg q p _ (op_good_qpow q hd) (script_wc_pow q hd (add_comm ..).le),
    ← Stage.Obj.Hom.mul_map, ← hreg.act_mul (op_rat_qpow ..) (op_rat_qpow ..), ← scriptPow_add_eq]
  rfl

theorem band_bound {a : ℝ} (hd : 0 ≤ d) {k : ℕ} {X : t.Cut}
    (h : ∀ i : ℕ, i < k → band t q p (a + i * d) d ≤ X) :
    band t q p a (k * d) ≤ X := by
  induction k with
  | zero => simp [band_zero t hreg]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, band_split t hreg q p _ (by positivity) hd]
    exact sup_le (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

theorem len_band {p : ℝ} (a : ℝ) (hp : 0 < p) (h : d ≤ p) (hd : 0 ≤ d) :
    len (band t q p a d) = d / p := by
  rw [band, len_act_pow t hreg, len_train t hreg q hp h, len_top]
  exact congrArg (· / p) (sq_V_vol_eq S hd)

theorem band_full {p : ℝ} (a : ℝ) (hp : 0 < p) : band t q p a p = ⊤ :=
  eq_of_len_eq le_top (((len_band t hreg q a hp le_rfl hp.le).trans
    (div_self hp.ne')).trans hreg.total_cut.symm)

theorem band_inf_cheap {p : ℝ} (a : ℝ) (hp : 0 < p) (h : d ≤ p) (hd : 0 ≤ d)
    {X : t.Cut} (hX : t.Cheap X) :
    len (band t q p a d) * len X ≤ len (band t q p a d ⊓ X) := by
  have sub := (train_le_generic t hreg q hp h (tape_sat_module t X) le_rfl).trans
    (tape_generic_sat_le t hreg X)
  have e : (t.act (scriptPow D q a)).map (train t q p (t.sat X d)) ≤ band t q p a d ⊓ X :=
    le_inf (Stage.Obj.Hom.map_mono _ (train_mono t hreg q p le_top))
      ((Stage.Obj.Hom.map_mono _ sub).trans
        (tape_stable_scalar t hreg (op_rat_qpow ..) ⟨_, rfl⟩ (tape_small_adm t hX.1)))
  simpa only [len_act_pow t hreg, len_train t hreg q hp h, tape_len_sat_cheap t hreg hX hd,
    len_band t hreg q a hp h hd, div_mul_eq_mul_div] using len_mono e

omit t hreg in
theorem cell_fits {w : ℝ} (hw : 0 < w) (m : ℕ) [NeZero m] : w ≤ m * w :=
  le_mul_of_one_le_left hw.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne m))

theorem len_cell {w : ℝ} (hw : 0 < w) (m : ℕ) [NeZero m] (a : ℝ) :
    len (band t q (m * w) a w) = 1 / (m : ℝ) := by
  rw [len_band t hreg q a (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le]
  field_simp

def palette {w : ℝ} (hw : 0 < w) (m : ℕ) [NeZero m] : RBlocks t.Cut (Fin m) where
  block i := band t q (m * w) (i.val * w) w
  cover := by
    apply top_unique
    refine (band_full t hreg q 0 (p := m * w) (hw.trans_le (cell_fits hw m))).ge.trans ?_
    apply band_bound t hreg _ _ hw.le
    intro i hi
    rw [zero_add]
    exact le_iSup (fun i : Fin m => band t q (m * w) (i.val * w) w) ⟨i, hi⟩
  mass := by
    simp [len_cell t hreg q hw m, hreg.total_cut,
      (show (m : ℝ) ≠ 0 by exact_mod_cast NeZero.ne m)]

theorem palette_split {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] {X : t.Cut} (hX : t.Cheap X) :
    (palette t hreg q hw m).Split X := by
  let b := palette t hreg q hw m
  apply rank_eq (b.glue_le fun _ => inf_le_right)
  rw [b.len_glue]
  have h : len X = ∑ i, len (b.block i) * len X := by
    rw [← Finset.sum_mul, b.mass, hreg.total_cut, one_mul]
  exact h.le.trans (Finset.sum_le_sum fun _ _ =>
    band_inf_cheap t hreg q _ (hw.trans_le (cell_fits hw m)) (cell_fits hw m) hw.le hX)

theorem band_cell {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] (n : ℕ) :
    band t q (m * w) (n * w) w = (palette t hreg q hw m).block (Fin.ofNat m n) := by
  have e : Function.Periodic (fun n : ℕ => band t q (m * w) (n * w) w) m := fun n => by
    beta_reduce
    rw [Nat.cast_add, add_mul, band_period t hreg]
  exact (e.map_mod_nat n).symm

theorem palette_shift {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] (i : Fin m) :
    (t.act (scriptPow D q w)).map ((palette t hreg q hw m).block i) =
      (palette t hreg q hw m).block (i + Fin.ofNat m 1) := by
  have h : i + Fin.ofNat m 1 = Fin.ofNat m (i.val + 1) := Fin.ext (Nat.add_mod_mod ..)
  rw [h, ← band_cell t hreg q hw, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact band_shift t hreg q (m * w) (i.val * w) w w

theorem palette_speed {w : ℝ} (hw : 0 < w) {m : ℕ} [NeZero m] {f : D.R}
    (hf : Op.Good D.n f) {k : ℕ} (hc : Op.cost D.n f ≤ k * w) (i : Fin m) {X : t.Cut}
    (h : ∀ a : ℕ, a ≤ k → (palette t hreg q hw m).block (Fin.ofNat m (i.val + a)) ≤ X) :
    (t.act f).map ((palette t hreg q hw m).block i) ≤ X := by
  have h' : w + Op.cost D.n f ≤ k.succ * w := by rw [Nat.cast_succ]; linarith
  refine (band_spread t hreg q (m * w) _ hf h').trans (band_bound t hreg q (m * w) hw.le ?_)
  intro a ha
  rw [← add_mul, ← Nat.cast_add, band_cell t hreg q hw]
  exact h a (Nat.le_of_lt_succ ha)

theorem colors_of_reg : ColorsOk t where
  exists_color q {w m} hw hm := by
    let _ : NeZero m := ⟨hm.ne'⟩
    let b := palette t hreg q hw m
    refine ⟨{ proj := b.proj
              ortho := b.proj_mul_proj
              sum := b.sum_proj
              rank := fun i => ?_
              cheap := fun i X h => by
                have hsp : b.Split X := palette_split t hreg q hw h
                intro y hy
                obtain ⟨x, hx, rfl⟩ := Stage.Obj.Hom.mem_map.mp hy
                rw [← hsp] at hx
                have himg : (b.proj i).map (b.glue (fun _ => X)) ≤ b.block i ⊓ X := by
                  unfold RBlocks.glue
                  rw [Stage.Obj.Hom.map_iSup]
                  refine iSup_le fun j => ?_
                  by_cases hij : j = i
                  · subst hij
                    intro z hz
                    obtain ⟨u, hu, rfl⟩ := Stage.Obj.Hom.mem_map.mp hz
                    rw [b.proj_on hu.1]
                    exact hu
                  · intro z hz
                    obtain ⟨u, hu, rfl⟩ := Stage.Obj.Hom.mem_map.mp hz
                    rw [b.proj_off hu.1 hij]
                    exact zero_mem _
                exact (himg ((b.proj i).map_mem hx)).2
              commute := fun i f hf hc =>
                b.commute_proj id Function.injective_id
                  (fun _ => band_spread t hreg q _ _ hf (by simpa)) i
              shift := fun i j h => by
                have e : j = i + Fin.ofNat m 1 := Fin.ext (h.trans (Nat.add_mod_mod ..).symm)
                rw [e]
                exact b.commute_proj (· + Fin.ofNat m 1) (add_left_injective _)
                  (fun k => (palette_shift t hreg q hw k).le) i
              speed := fun {f k} hf hc i j h => by
                have sub : (t.act f).map (b.block i) ≤ (b.proj j).ker := by
                  refine palette_speed t hreg q hw hf hc i fun a ha x hx =>
                    Stage.Obj.Hom.mem_ker.mpr (b.proj_off hx ?_)
                  exact fun he => h a ha (congrArg Fin.val he.symm)
                exact Stage.Obj.Hom.ext fun x =>
                  Stage.Obj.Hom.mem_ker.mp (sub ((t.act f).map_mem (b.proj_mem i x))) }⟩
    rw [b.range_proj]
    exact len_cell t hreg q hw m _

end RegisterColor

end Conjectures.Bsd.ShaAvTapeP457RegColors

/-- Final target theorem for `L-bsd-sha-av-tape-p457-register-colors`. -/
theorem Conjectures.Bsd.ShaAvTapeP457RegisterColorsFull :
    Conjectures.Bsd.ShaAvTapeFull.BlockTape1RegisterColors :=
  ⟨fun S => by
    obtain ⟨t, hreg⟩ := Conjectures.Bsd.ShaAvTapeP457RegColors.build_register S
    exact ⟨t, hreg, Conjectures.Bsd.ShaAvTapeP457RegColors.colors_of_reg t hreg⟩⟩

end
end

