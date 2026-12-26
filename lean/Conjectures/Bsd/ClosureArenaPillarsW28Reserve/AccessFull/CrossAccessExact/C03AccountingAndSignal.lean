import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.CrossAccessExact.C02DoseAndReady

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
Section restriction, digit saturation, the crossing sweep and signal estimates.
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.ShaOpsExactSupportsFull


open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.FsFlow
open Conjectures.Bsd.FsRebuildFixed.TapeExtra
open Conjectures.Bsd.PriceFixed.Fsq
open Stage Stage.Obj Function

namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B C : W.Bundle}
    {f : Stage.Obj.Hom A.obj B.obj}

lemma cross_prod_top_top {H : Stage} {X Y : H.Obj} :
    (⊤ : X.Cut).prod (⊤ : Y.Cut) = ⊤ := by
  refine Cut.ext fun z => ?_
  exact iff_of_true (Cut.mem_prod.mpr ⟨trivial,trivial⟩) trivial

theorem Integral.crossProdMap {D : W.Bundle} {g : Hom C.obj D.obj}
    (h : A.Integral B f) (hg : C.Integral D g) :
    (A.prod C).Integral (B.prod D) (f.prodMap g) := by
  have u := ((B.integral_inl D).comp' (h.comp' (A.integral_fst C))).add'
    ((B.integral_inr D).comp' (hg.comp' (A.integral_snd C)))
  have e : f.prodMap g = (B.obj.inl D.obj).comp (f.comp (A.obj.fst C.obj)) +
      (B.obj.inr D.obj).comp (g.comp (A.obj.snd C.obj)) := by
    refine Hom.ext fun x => ?_
    exact (Prod.ext (add_zero _) (zero_add _)).symm
  exact (congrArg (fun t => (A.prod C).Integral (B.prod D) t) e).mpr u

lemma cross_fee_of_post {i : Hom B.obj C.obj} {k : ℝ}
    (h : B.Integral C i) (hi : Injective i)
    (he : C.deg i.range ≤ B.deg ⊤)
    (hf : A.Fee C (i.comp f) k) : A.Fee B f k := by
  let u := A.obj.id.prodMap i
  have hu : Function.Injective u :=
    fun _ _ e => Prod.ext (without_expected_type congrArg Prod.fst e) (hi (without_expected_type congrArg Prod.snd e))
  have ur : u.range = (⊤ : A.obj.Cut).prod i.range := by
    apply Cut.ext
    rintro ⟨x,y⟩
    rw [Hom.mem_range,Cut.mem_prod,Hom.mem_range]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩; cases h
      exact ⟨trivial,y,rfl⟩
    · rintro ⟨_,z,rfl⟩; exact ⟨(x,z),rfl⟩

  have um : u.map f.graph = (i.comp f).graph := by
    apply Cut.ext
    rintro ⟨x,y⟩
    rw [Hom.mem_map]
    change _ ↔ i (f x) = y
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩; cases e
      exact congrArg i h
    · rintro rfl; exact ⟨_,f.graph_mem x,rfl⟩
  have ue : (A.prod C).deg u.range ≤ (A.prod B).deg ⊤ := by
    rw [ur]
    refine le_trans (deg_prod' A C ⊤ i.range).le ?_
    have ht : (⊤ : (A.prod B).obj.Cut) = (⊤ : A.obj.Cut).prod (⊤ : B.obj.Cut) :=
      cross_prod_top_top.symm
    rw [ht]
    refine le_trans ?_ (deg_prod' A B ⊤ ⊤).ge
    exact add_le_add_right he _
  have heq := (A.integral_id.crossProdMap h).map_eq_of_mass hu ue f.graph
  change (A.prod C).deg (u.map f.graph) = (A.prod B).deg f.graph at heq
  rw [um] at heq
  rw [Fee, ← heq]
  exact hf


lemma Integral.crossSubMap (h : A.Integral B f)
    (U : A.obj.Cut) (V : B.obj.Cut) (a : A.Good U) (b : B.Good V) (e : f.map U ≤ V) :
    (A.sub U a).Integral (B.sub V b) (f.subMap U V e) := by
  refine cross_fee_of_post (A := A.sub U a) (B := B.sub V b) (C := B)
    (f := f.subMap U V e) (i := V.incl) (k := 0)
    (B.integral_incl V b) V.incl_injective ?_ ?_
  · exact (deg_sub B V b ⊤).ge
  · exact h.comp' (A.integral_incl U a)

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
variable {D : Script} [TapeTheoryFull] (S : FoldedSqFull D)
    {q : Nat.Primes} {d v w : ℝ} {B : S.tape.Hist}

lemma send_pow_inj (q : Nat.Primes) (hd : 0 ≤ d) (hw : v + d ≤ w) :
    Injective (S.send (scriptPow D q d) v w) := by
  let n := ⌈max v 0⌉₊
  let s : S.menu := S.long n
  have hv : v ≤ s.val.width := by
    have h1 : max v 0 ≤ (n : ℝ) := Nat.le_ceil _
    have h2 : s.val.width = (n : ℝ) + 1 := by
      simp [s, CabinetFull.long, Stamp.long, Stamp.width, Band.ell]; ring
    linarith [le_max_left v 0]
  intro x y e
  apply S.inj s hv
  apply (baction_vert_pow_bijective (S.slot s).toBAction q d).1
  have h := S.ev_send s (T := scriptPow D q d) (op_good_qpow q hd).1 (script_wc_pow q hd hw)
  change (((S.slot s).vert _).comp (S.ev s v)) x = (((S.slot s).vert _).comp (S.ev s v)) y
  rw [← h, Hom.comp_apply, Hom.comp_apply, e]

lemma ev_send_one (s : S.menu) (hw : v ≤ w) :
    (S.ev s w).comp (S.send 1 v w) = S.ev s v := by
  rw [S.ev_send s (op_good_one (Fits.large D.S (n := D.n))).1 (script_wc_one hw),
    baction_vert_one (S.slot s).toBAction]
  rfl

lemma neutral_sol (B : S.tape.Hist) (w : ℝ) :
    (S.V w).Neutral (S.tape.sol B w) := S.tape_valid.deg_sol B w

lemma comap_sec_block (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d)
    (hw : v + d ≤ w) (X : S.tape.Cut) :
    (S.send (scriptPow D q d) v w).comap (S.tape.sec B X w) = S.tape.sec B X v := by
  rw [TapeFull.sec, Hom.comap_inf, S.tape_valid.comap_sol_block hq hd hw,
    S.tape_valid.comap_sat_scalar (f := scriptPow D q d) (op_good_qpow q hd).1 (script_scalar_pow D q d)
      (script_pow_ne_zero D q d) (script_wc_pow q hd hw)]
  rfl

lemma digit_sat_le_read (q : Nat.Primes) (d w : ℝ) {X : S.tape.Cut} (h : S.tape.Small X) :
    (S.tape.digit q d w).map (S.tape.sat X w) ≤ S.tape.read q d X := by
  rw [S.tape_valid.read_sat q d h]
  exact le_iSup (f := fun w => (S.tape.digit q d w).map (S.tape.sat X w)) w

lemma ker_digit_sol (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d) (hw : v + d = w) :
    S.tape.sol B w ⊓ (S.tape.digit q d w).ker =
      (S.send (scriptPow D q d) v w).map (S.tape.sol B v) := by
  have hk : (S.tape.digit q d w).ker = (S.send (scriptPow D q d) v w).range := by
    rw [S.tape_valid.digit_ker q hd w, show w - d = v by linarith]
  rw [hk, inf_comm, ← Hom.map_comap, S.tape_valid.comap_sol_block hq hd hw.le]

lemma len_digit_sec (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d)
    (hw : v + d = w) (X : S.tape.Cut) :
    len ((S.tape.digit q d w).map (S.tape.sec B X w)) =
      len (S.tape.sec B X w) - len (S.tape.sec B X v) := by
  have hk : (S.tape.digit q d w).ker = (S.send (scriptPow D q d) v w).range := by
    rw [S.tape_valid.digit_ker q hd w, show w - d = v by linarith]
  rw [Hom.len_map, gap, hk, inf_comm, ← Hom.map_comap, comap_sec_block S hq hd hw.le,
    Hom.len_map_of_injective (send_pow_inj S q hd hw.le)]

lemma digit_sec {s : ℝ} {X : S.tape.Cut} (h : S.tape.Opt B s X)
    (hq : B.At (fun v => v.1 ≠ q)) (hd : 0 ≤ d) (hw : s + d ≤ w) :
    (S.tape.digit q d w).map (S.tape.sec B X w) = S.tape.read q d X := by
  refine eq_of_len_eq (((S.tape.digit q d w).map_mono (tape_sec_le_sat ..)).trans
    (digit_sat_le_read S q d w h.1)) ?_
  rw [len_digit_sec S hq hd (sub_add_cancel w d),
    tape_len_sec_opt S.tape S.tape_valid B h (by linarith : s ≤ w),
    tape_len_sec_opt S.tape S.tape_valid B h (by linarith : s ≤ w - d),
    S.tape_valid.len_read q hd (subset_closure h.1)]
  ring

lemma hn_top (h : scHistCost S.tape B ≤ w) : S.tape.hn B w = ⊤ :=
  top_unique ((tape_opt_le_hn S.tape S.tape_valid (tape_opt_top S.tape S.tape_valid B)).trans
    (tape_hn_mono S.tape S.tape_valid B h))

lemma hn_bot (B : S.tape.Hist) (h : w < 0) : S.tape.hn B w = ⊥ := by
  have a := tape_opt_hn S.tape S.tape_valid B w
  have b := tape_deg_nonpos S.tape S.tape_valid a.1 B
  apply Eq.symm
  apply eq_of_len_eq bot_le
  rw [len_bot]
  refine le_antisymm (len_nonneg _) ?_
  by_contra! c
  linarith only [mul_neg_of_neg_of_pos h c, a.2, b, len_nonneg (S.tape.sol B w)]

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p : Nat.Primes} (R : Dose S p) (s : S.menu)

namespace Dose

abbrev cutSec (w) := S.tape.sol R.hist w

abbrev sections (w) :=
  (S.V w).sub (R.cutSec w) ((neutral_sol S R.hist w).good)

/-- Input from folding. -/
structure Facts : Prop where
  ev_le {X} : S.Fine X → ∀ w, (S.ev s w).map (S.tape.sat X w) ≤ S.view s X
  reaches {r w} (h : r + s.val.width ≤ w) :
    let X := S.tape.hn R.hist r
    S.view s X ≤ (S.ev s w).map (S.tape.sec R.hist X w)
  eval (w) : (R.sections w).Integral (R.can s w) ((S.ev s w).comp (R.cutSec w).incl)
  gate (w) {k} (h : R.Fixed k) :
    (R.can s w).Integral (R.can s w) ((S.slot s).vert (Op.gate k))
  unit {q} (hne : q ≠ p) (d w w' : ℝ) (v : FinEmb D.K p) :
    ∃ g, (R.can s w).Spec (R.can s w') ((S.slot s).vert (scriptPow D q d)) ⟨p,VPlace.mk v⟩ g
  top (w) :
    (R.can s w).mass = ((S.slot s).can w).mass + s.val.nu * len R.price

end Dose


structure Run (q : Nat.Primes) (d : ℝ) extends Mesh d where
  ne : q ≠ p
  long : scHistCost S.tape R.hist + s.val.width ≤ toMesh.T
  facts : R.Facts s

namespace Run
variable {R s} {q : Nat.Primes} {d : ℝ} (r : Run R s q d)

lemma long' : scHistCost S.tape R.hist ≤ r.T :=
  (le_add_of_nonneg_right (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val).le).trans r.long

lemma step_eq (i : Fin r.grid.n) : r.time i.succ + d = r.time i.castSucc :=
  (r.step i).symm

include r in
lemma away : R.hist.At (fun v => v.1 ≠ q) :=
  fun m hm => (R.hist_at m hm).trans_ne r.ne.symm

abbrev Time := Fin (r.grid.n+1)

abbrev B (j : r.Time) := R.sections (r.time j)
abbrev X (j : r.Time) := R.cutSec (r.time j)

abbrev includeMap (j : r.Time) : Stage.Obj.Hom (r.B j).obj (S.V (r.time j)).obj :=
  (r.X j).incl

abbrev ev (j : r.Time) : Stage.Obj.Hom (r.B j).obj (S.slot s).obj :=
  (S.ev s (r.time j)).comp (r.includeMap j)

lemma vol (j) : (r.B j).obj.vol = len (r.X j) := (r.X j).vol_sub

lemma vol_last : (r.B (.last _)).obj.vol = 0 := by
  rw [r.vol]
  apply le_antisymm ((r.X _).len_le_vol.trans ?_) (r.X _).len_nonneg
  rw [S.V_vol, r.toMesh.time_last, max_self]

lemma vol_zero  : (r.B 0).obj.vol = len R.price + r.T := by
  rw [r.vol, X, Dose.cutSec, r.toMesh.time_zero, tape_len_sol S.tape S.tape_valid R.hist r.long', R.deg_top]

end Run
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable (i : Fin r.grid.n)

abbrev block : Stage.Obj.Hom (S.V (r.time i.succ)).obj (S.V (r.time i.castSucc)).obj :=
  S.send (scriptPow D q d) _ _

def insertMap : Stage.Obj.Hom (r.B i.succ).obj (r.B i.castSucc).obj :=
  (r.block i).subMap _ _ ((Hom.gc ..).mpr
    (S.tape_valid.comap_sol_block r.away r.pos.le (r.step_eq i).le).ge)

def digit : Stage.Obj.Hom (r.B i.castSucc).obj (S.V d).obj :=
  (S.tape.digit q d _).comp (r.includeMap i.castSucc)

theorem incl_insert :
    (r.includeMap i.castSucc).comp (r.insertMap i) =
      (r.block i).comp (r.includeMap i.succ) := rfl

theorem inj_insert : Injective (r.insertMap i) :=
  fun _ _ h => (r.X _).incl_injective
    (send_pow_inj S q r.pos.le (r.step_eq i).le (congrArg (r.includeMap i.castSucc) h))

theorem range (j) : (r.includeMap j).range = r.X j := (r.X j).range_incl

theorem ker_digit : (r.digit i).ker = (r.insertMap i).range := by
  have inj : Injective (r.includeMap i.castSucc) := (r.X _).incl_injective
  apply (show LeftInverse (r.includeMap i.castSucc).comap (r.includeMap i.castSucc).map from
    Hom.comap_map_of_injective inj).injective
  change (r.includeMap i.castSucc).map
    ((r.includeMap i.castSucc).comap (S.tape.digit q d (r.time i.castSucc)).ker) = _
  rw [Hom.map_comap, r.range, ← Hom.map_top (r.insertMap i), ← Hom.comp_map,
    r.incl_insert, Hom.comp_map, Hom.map_top, r.range]
  exact ker_digit_sol S r.away r.pos.le (r.step_eq i)

def path : Sweep (R.can s s.val.width).face (S.V d) r.B where
  ev := r.ev
  digit := r.digit
  insert := r.insertMap
  inj := r.inj_insert
  ker := r.ker_digit
  start := r.vol_last
  coat j := (R.can s (r.time j)).coat
  neutral j := (S.neutral _).sub (neutral_sol S R.hist _)
  neutral_target := S.neutral d
  integral_ev j := r.facts.eval _
  integral_insert i := by
    have h : (S.V _).Integral (S.V _) (r.block i) :=
      S.send_integral (op_good_qpow q r.pos.le).1 (script_wc_pow _ r.pos.le (r.step_eq i).le)
    exact h.crossSubMap _ _ _ _ _
  integral_digit i := by
    have h : (S.V _).Integral (S.V d) (S.tape.digit q d (r.time i.castSucc)) :=
      S.tape_valid.digit_integral ..
    exact h.comp' ((S.V _).integral_incl ..)

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

def piece (Z : S.tape.Cut) (j) :=
  (r.includeMap j).comap (S.tape.sec R.hist Z (r.time j))

theorem map_piece (Z j) :
    (r.includeMap j).map (r.piece Z j) = S.tape.sec R.hist Z (r.time j) := by
  rw [piece, Hom.map_comap, r.range, inf_eq_right.mpr]
  exact tape_sec_le_sol ..

theorem len_piece (Z j) : len (r.piece Z j) = len (S.tape.sec R.hist Z (r.time j)) := by
  rw [← r.map_piece, Hom.len_map_of_injective]
  exact (r.X _).incl_injective

theorem ev_piece (Z j) :
    (r.path.ev j).map (r.piece Z j) = (S.ev s _).map (S.tape.sec R.hist Z (r.time j)) := by
  rw [← r.map_piece, ← Hom.comp_map]
  rfl

theorem ev_piece_le {Z} (h : S.Fine Z) (j) :
    (r.path.ev j).map (r.piece Z j) ≤ S.view s Z := by
  rw [r.ev_piece]
  exact ((S.ev s _).map_mono (tape_sec_le_sat ..)).trans (r.facts.ev_le h _)

theorem digit_piece (Z) (i : Fin r.grid.n) :
    (r.path.digit i).map (r.piece Z i.castSucc) =
      (S.tape.digit q d _).map (S.tape.sec R.hist Z (r.time i.castSucc)) := by
  rw [← r.map_piece, ← Hom.comp_map]
  rfl

theorem digit_piece_le {Z} (h : S.tape.Small Z) (i : Fin r.grid.n) :
    (r.path.digit i).map (r.piece Z i.castSucc) ≤ S.tape.read q d Z := by
  rw [r.digit_piece]
  exact ((S.tape.digit _ _ _).map_mono (tape_sec_le_sat ..)).trans
    (digit_sat_le_read S q d _ h)

theorem comap_piece (Z) (i : Fin r.grid.n) :
    (r.path.insert i).comap (r.piece Z i.castSucc) = r.piece Z i.succ := by
  change (r.insertMap i).comap _ = _
  rw [piece, piece, ← Hom.comp_comap, r.incl_insert, Hom.comp_comap, block,
    comap_sec_block S r.away r.pos.le (r.step_eq i).le]

theorem piece_hn (j) :
    r.piece (S.tape.hn R.hist (r.time j)) j = ⊤ := by
  rw [piece, Conjectures.Bsd.FsRebuildFixed.TapeExtra.tape_opt_sec_eq S.tape S.tape_valid (tape_opt_hn S.tape S.tape_valid R.hist _) le_rfl]
  apply top_unique
  rw [← Hom.gc, Hom.map_top, r.range]

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

def slide (M : (S.slot s).obj.Cut) : r.Time → (S.slot s).obj.Cut :=
  r.mask s.val.width (R.quoteOn s) M

abbrev output (M : (S.slot s).obj.Cut) (i : Fin r.grid.n) : (S.V d).obj.Cut :=
  r.path.output (r.slide M) i

/-- Propagated flag. -/
def flag (M : (S.slot s).obj.Cut) : F (S.V d).obj.Cut :=
  r.grid.flag (r.output M)

variable (M : (S.slot s).obj.Cut)

theorem anti_slide : Antitone (r.slide M) :=
  r.mask_anti _ _ _

theorem le_slide (j) : M ≤ r.slide M j := le_sup_left

theorem out (i : Fin r.grid.n) :
    r.path.out i M =
      (S.tape.digit q d _).map (r.X i.castSucc ⊓ (S.ev s _).comap M) := by
  change ((S.tape.digit _ _ _).comp (r.includeMap i.castSucc)).map
    (((S.ev s _).comp (r.includeMap i.castSucc)).comap M) = _
  rw [Hom.comp_map, Hom.comp_comap, Hom.map_comap, r.range]

theorem anti_out : Antitone (fun i => r.path.out i M) := by
  intro i j hij
  have h : r.time j.castSucc ≤ r.time i.castSucc := r.anti hij
  dsimp only
  rw [r.out, r.out, ← S.tape_valid.digit_prefix q d h, Hom.comp_map]
  apply Hom.map_mono
  rw [Hom.gc, Hom.comap_inf, ← Hom.comp_comap, ev_send_one S _ h, X, X, Dose.cutSec,
    Dose.cutSec, S.tape_valid.prefixClosed_sol R.hist h]

theorem anti_output : Antitone (r.output M) :=
  fun _ j hij => (r.path.out_mono j
    (r.anti_slide M (Fin.succ_le_succ_iff.mpr hij))).trans (r.anti_out _ hij)

theorem data : r.Data (r.flag M) (r.output M) :=
  r.data_flag (r.anti_output M)

theorem simple : Simple (r.flag M) := (r.data M).supported.simple

abbrev Ok : Prop := r.path.Schedule M (r.slide M)

theorem good (h : r.Ok M) (t) : (S.V d).Good (cut (r.flag M) t) := by
  cases t using r.grid.cases with
  | lo k => rw [(r.data M).supported.lo k]; exact (S.V d).good_top
  | hi k => rw [(r.data M).supported.hi k]; exact (S.V d).good_bot'
  | gap i a b =>
    rw [(r.data M).supported.gap i a b, (r.data M).cut_eq]
    exact h.good_output i

include r in
theorem tape_rate : rate (F (S.V d).obj.Cut) = d :=
  (rate_F' _).trans ((S.V_vol _).trans (max_eq_left r.pos.le))

theorem mean  (h : r.Ok M) :
    len (r.flag M) = d * (len R.price - (s.val.width - len M)) := by
  rw [(r.data M).len_eq, r.tape_rate]
  have he : ∑ i, len (r.output M i) = (r.B 0).obj.vol - ((S.slot s).obj.vol - len M) :=
    h.sum_len_output
  rw [he, r.vol_zero, S.slot_vol]
  ring

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

include r in
theorem cap_price :
    InCap (s.val.width - r.T) 0 R.price := by
  rw [InCap, anchor_le_iff', le_anchor_iff']
  constructor
  · apply Subtype.ext
    rw [R.cut_price, hn_top S (by linarith only [r.long])]
    rfl
  · intro a ha
    apply Subtype.ext
    rw [R.cut_price, hn_bot S _ (by linarith)]
    rfl

theorem push_cap {X Y : Type 1} [Flags X] [Flags Y] {f : Obj X → Obj Y} {c : ℝ}
    (h : Push c f) {x : X} {a b} (hx : InCap a b x) : InCap a b (push f x : Y) := by
  rw [InCap, anchor_le_iff', le_anchor_iff'] at hx ⊢
  constructor
  · rw [push_cut h, hx.1, h.top]
  · intro t ht
    rw [push_cut h, hx.2 t ht, h.bot]

theorem cap_quote : InCap (s.val.width - r.T) 0 (R.quoteOn s) :=
  push_cap (embed_toPush (embed_realize S s)) r.cap_price

def refCut (j : r.Time) :=
  S.tape.hn R.hist (r.time j - s.val.width)

theorem fine_refCut (j) : S.Fine (r.refCut j) :=
  (R.stored.nice_hn _).toFine

variable (M : (S.slot s).obj.Cut)

theorem slide_eq (j) :
    r.slide M j = M ⊔ S.view s (r.refCut j) := by
  rw [slide, Mesh.mask, R.cut_quoteOn, neg_sub, refCut]

theorem slide_zero : r.slide M 0 = ⊤ :=
  r.mask_zero r.cap_quote M

theorem slide_last : r.slide M (.last _) = M :=
  r.mask_last (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val) r.cap_quote M

theorem piece_le (j k) :
    r.piece (r.refCut k) j ≤ (r.path.ev j).comap (r.slide M k) := by
  apply (Hom.gc ..).mp
  exact (r.ev_piece_le (r.fine_refCut k) j).trans (by rw [r.slide_eq]; exact le_sup_right)

theorem hit (i : Fin r.grid.n) :
    (r.path.ev i.castSucc).map ((r.path.ev i.castSucc).comap (r.slide M i.castSucc)) ⊔
      r.slide M i.succ = r.slide M i.castSucc := by
  apply le_antisymm
  · exact sup_le (((r.path.ev _).gc ..).mpr le_rfl)
      (r.anti_slide M Fin.castSucc_lt_succ.le)
  · let j := i.castSucc
    have h : S.view s (r.refCut j) ≤ (r.path.ev j).map (r.piece (r.refCut j) j) := by
      rw [r.ev_piece]
      exact r.facts.reaches (sub_add_cancel (r.time j) _).le
    conv_lhs => rw [r.slide_eq]
    exact sup_le ((r.le_slide M i.succ).trans le_sup_right)
      ((h.trans ((r.path.ev _).map_mono (r.piece_le M j j))).trans le_sup_left)

theorem lower_output (i : Fin r.grid.n) :
    S.tape.read q d (r.refCut i.succ) ≤ r.output M i := by
  have ho : S.tape.Opt R.hist (r.time i.succ - s.val.width) (r.refCut i.succ) :=
    tape_opt_hn S.tape S.tape_valid ..
  have hw : r.time i.succ - s.val.width + d ≤ r.time i.castSucc := by
    rw [← r.step_eq]
    linarith [(Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val)]
  rw [← digit_sec S ho r.away r.pos.le hw, ← r.digit_piece]
  exact (r.path.digit i).map_mono (r.piece_le M _ _)

theorem upper_output (i : Fin r.grid.n) :
    r.output M i ≤ S.tape.read q d (S.tape.hn R.hist (r.time i.castSucc)) := by
  refine le_trans ?_ (r.digit_piece_le ((tape_opt_hn S.tape S.tape_valid R.hist _).1) i)
  rw [r.piece_hn]
  exact (r.path.digit i).map_mono le_top

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run
open Stage Stage.Obj Function

variable {D : Script} [TapeTheoryFull] [FlagTheory.{1}] [BasicPriceTheoryExact]
    {S : FoldedSqFull D} {p q : Nat.Primes} {R : Dose S p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable  (M : (S.slot s).obj.Cut)

theorem near : dist (r.flag M) (pushF (readout S q d) R.price) ≤
    √d * (s.val.width + d) := by
  have hc : InCap (-r.T) 0 R.price := ⟨(anchor_mono (by linarith only [(Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val)])).trans
    r.cap_price.1, r.cap_price.2⟩
  have cut_eq (a) :
      cut (pushF (readout S q d) R.price) a = S.tape.read q d (S.tape.hn R.hist (-a)) := by
    rw [readout_cut S q r.pos.le, readout, R.cut_price]
  conv_rhs => enter [1,1]; rw [← r.tape_rate]
  refine (r.data M).dist_le (push_cap (grade_toPush (grade_readout S q r.pos.le)) hc)
    (Conjectures.Bsd.FsRebuildFixed.FsFlow.stamp_width_pos s.val).le (fun i => ?_) (fun i => ?_)
  · rw [cut_eq, neg_sub]
    exact r.lower_output M i
  · rw [cut_eq, neg_neg]
    exact r.upper_output M i

theorem signal (hm : r.Ok M) {A : FoldedSqFull.State S} (hA : Lives (cheapLattice' S) A) (ha : len A = 0) :
    d * ((∑ v, VPlaceWeight v * pair (R.Q v) A) + pair (ind M : F (S.slot s).obj.Cut) (pushF (realize S s) A)) ≤
      pair (r.flag M) (pushF (readout S q d) A) := by
  refine R.signal_of_indic s r.pos.le M _ (r.mean M hm) (fun Z hZ => ?_) hA ha
  have hM : r.path.Stable M := hm.last ▸ hm.stable (.last _)
  have h := r.path.test M hM (r.output M)
    (fun i => r.path.out_mono i (r.le_slide M i.succ))
    (r.piece Z.val) (fun i => (r.comap_piece Z.val i).le)
    (readout S q d Z) (r.digit_piece_le (cheap_nice' S hZ).small)
    (realize S s Z) (r.ev_piece_le (cheap_nice' S hZ).toFine 0)
  rw [r.len_piece, r.toMesh.time_zero] at h
  have k := (sub_le_sub (tape_le_len_sec S.tape S.tape_valid R.hist (cheap_nice' S hZ).small r.T) le_rfl).trans h
  rw [(r.data M).pair_eq, (grade_readout S q r.pos.le).len_eq]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left k r.pos.le))
  rw [show len Z = len (Z : S.tape.Cut) from rfl]
  exact le_of_eq (by ring_nf; try rfl)

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Run

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Filter

section Width

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp} (P : Plate D W s)

def localFlow (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) : (P.loc u).Flow :=
  (P.calibrated.eq u).choose

theorem localFlow_act (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) (x : ℝ) :
    (localFlow P u).act x = P.power u x :=
  (P.calibrated.eq u).choose_spec.1 x

def shiftBases (x : ℝ) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) := (localFlow P u).shift x

theorem vert_pow_left (q : Nat.Primes) (x : ℝ) :
    LeftInverse (P.vert (scriptPow D q (-x))) (P.vert (scriptPow D q x)) := by
  have e : (P.vert (scriptPow D q (-x))).comp (P.vert (scriptPow D q x)) = P.obj.id := by
    rw [← baction_vert_mul P.toBAction (script_rat_pow D q (-x)) (script_rat_pow D q x),
      ← script_pow_add, neg_add_cancel, script_pow_zero, baction_vert_one]
  exact fun y => DFunLike.congr_fun e y

lemma stable_power {X : P.obj.Cut} (h : P.Stable X) (q : Nat.Primes) (x : ℝ) :
    (P.vert (scriptPow D q x)).map X = X := by
  refine eq_of_len_eq (h q x) ?_
  exact Hom.len_map_of_injective (vert_pow_left P q x).injective _

theorem width_good {X : P.obj.Cut} (h : (P.can 0).Good X) (w : ℝ) :
    (P.can w).Good X := by
  have g := (P.fee_id 0 w).rational'.map' h
  erw [Hom.id_map] at g
  exact g

lemma local_idx {X : P.obj.Cut} (h : P.Cal X) (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) (x : ℝ) :
    (P.red u X).idx (shiftBases P x u (P.base u)) (P.base u) = -x * (s.rate * len X) := by
  obtain ⟨F, hF, hX⟩ := h.eq u
  have extF : ∀ F G : (P.loc u).Flow, F.act = G.act → F = G := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    cases e
    rfl
  have eq : F = localFlow P u := extF _ _ (funext fun d => (hF d).trans (localFlow_act P u d).symm)
  subst F
  have hs : FlowStable (localFlow P u) (P.red u X) := by
    intro d
    rw [localFlow_act]
    exact (P.sync (scriptBopRat_lift (script_rat_pow D u.1 d)) 0 0 u).carries (h.stable u.1 d)
  rw [shiftBases, Tower.Sub.idx_comm, flow_idx_shift _ hs, hX]
  ring

abbrev twisted (w : ℝ) (q : Nat.Primes) (x : ℝ) :=
  tilt P.toBoard w (scriptFiber D q) x (shiftBases P)

lemma deg_twisted {X : P.obj.Cut} (h : P.Cal X) (w : ℝ) (q : Nat.Primes) (x : ℝ) :
    (twisted P w q x).deg X = (P.can w).deg X + ↑(-x * (s.rate * len X)) := by
  refine (deg_tilt P.toBoard w (scriptFiber D q) x (shiftBases P) X).trans ?_
  have eq : ∑ u ∈ scriptFiber D q, scriptWt D u *
      (P.red u X).idx (shiftBases P x u (P.base u)) (P.base u) = -x * (s.rate * len X) := by
    simp_rw [local_idx P h, ← Finset.sum_mul, sum_scriptFiber_wt, one_mul]
  rw [eq]

theorem width_integral (w : ℝ) (q : Nat.Primes) {x : ℝ} (hx : 0 ≤ x) :
    (P.can w).Integral (twisted P (w+x) q x) (P.vert (scriptPow D q x)) := by
  refine WC.Bundle.Integral.modify_right _ _ (P.fee_pow q w (w+x) x hx le_rfl) fun u => ?_
  have hs := P.sync (scriptBopRat_lift (script_rat_pow D q x)) w (w+x) u
  change ((P.can w).hot (P.can (w+x)) (P.act (scriptLift D (scriptPow D q x))) u).Sends
    (P.base u) (Conjectures.Bsd.FsRebuildFixed.FsFlow.tiltBases P.toBoard (scriptFiber D q) x (shiftBases P) u)
  rw [hs.hot]
  by_cases hu : u ∈ scriptFiber D q
  · rw [Conjectures.Bsd.FsRebuildFixed.FsFlow.tiltBases, ite_eq_left hu]
    have e : u.1 = q := (mem_scriptFiber D q u).mp hu
    subst q
    have h := flow_sends_shift (localFlow P u) x (P.base u)
    rw [localFlow_act] at h
    exact h
  · rw [Conjectures.Bsd.FsRebuildFixed.FsFlow.tiltBases, ite_eq_right hu]
    exact P.pow_other u (Ne.symm ((mem_scriptFiber D q u).not.mp hu)) x

lemma width_upper (w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (P.can (w+x)).mass ≤ (P.can w).mass + x * (s.rate * P.obj.vol) := by
  have h := (P.fee_id (w+x) w).map' ⊤
  have hk : P.obj.id.ker = ⊥ := Hom.ker_eq_bot.mpr (fun _ _ e => e)
  erw [hk, inf_bot_eq, WC.Bundle.deg_bot', zero_add, Hom.id_map,
    WC.Bundle.deg_top', WC.Bundle.deg_top', add_sub_cancel_left, max_eq_left hx,
    ← WithBot.coe_add, WithBot.coe_le_coe] at h
  exact h

lemma width_forward {X : P.obj.Cut} (h : P.Cal X) (w : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (P.can (w+x)).deg X = (P.can w).deg X + ↑(x * (s.rate * len X)) := by
  let q : Nat.Primes := ⟨2, Nat.prime_two⟩
  have i := width_integral P w q hx
  have hb := baction_vert_pow_bijective P.toBAction q x
  have he : (twisted P (w+x) q x).deg (P.vert (scriptPow D q x)).range ≤ (P.can w).deg ⊤ := by
    have t := deg_twisted P P.calibrated (w+x) q x
    erw [Hom.range_eq_top.mpr hb.2, t, WC.Bundle.deg_top', WC.Bundle.deg_top',
      ← WithBot.coe_add, WithBot.coe_le_coe, Stage.Obj.len_top]
    linarith only [width_upper P w hx]
  have e := i.map_eq_of_mass hb.1 he X
  erw [stable_power P h.stable, deg_twisted P h] at e
  rw [← e, add_assoc, ← WithBot.coe_add, neg_mul, neg_add_cancel, WithBot.coe_zero, add_zero]

lemma width_degree {X : P.obj.Cut} (h : P.Cal X) (w w' : ℝ) :
    (P.can w').deg X = (P.can w).deg X + ↑((w'-w) * (s.rate * len X)) := by
  rcases le_total w w' with hw|hw
  · have e := width_forward P h w (sub_nonneg.mpr hw)
    rw [show w + (w' - w) = w' by ring] at e
    exact e
  · have e := width_forward P h w' (sub_nonneg.mpr hw)
    rw [show w' + (w - w') = w by ring] at e
    rw [e, add_assoc, ← WithBot.coe_add, ← add_mul, sub_add_sub_cancel,
      sub_self, zero_mul, WithBot.coe_zero, add_zero]

theorem price_width_modify {X : P.obj.Cut} (h : P.Cal X) (hg : (P.can 0).Good X)
    (w w' : ℝ) (L : P.Bases) (hl : ∀ᶠ u in cofinite, L u = P.base u) :
    ((P.can w').modify L hl).price X =
      ((P.can w).modify L hl).price X + (w'-w) * (s.rate * len X) := by
  have g : ((P.can w).modify L hl).Good X :=
    (WC.Bundle.good_modify _).mpr (width_good P hg w)
  apply WC.Bundle.price_eq
  erw [WithBot.coe_add, ← g.price, WC.Bundle.deg_modify (P.can w') L hl X,
    WC.Bundle.deg_modify (P.can w) L hl X,
    width_degree P h w w', add_right_comm]
  rfl

end Width
end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross


namespace Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound] {A B : W.Bundle}

lemma Spec.bar_leftInverse {f f' v g g'} (h : A.Spec B f v g) (h' : B.Spec A f' v g')
    (l : LeftInverse f' f) (d : ℝ) : LeftInverse (h'.bar d) (h.bar d) := by
  have hl : f'.comp f = A.obj.id := Hom.ext l
  have k : g'.comp g = (A.loc v).id := (h'.comp h).unique (by rw [hl]; exact A.spec_id v)
  intro z
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ z
  rw [wc_bar_cls h d x, wc_bar_cls h' d ⟨g x, h.sends x.2⟩]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun k x.val))

end Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle

namespace Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom
lemma Stable.comap_eq {H : Stage} [H.Strict] {X : H.Obj} {f : Hom X X} {M : X.Cut}
    (h : f.Stable M) (hi : Injective f) : f.comap M = M := by
  have e := eq_of_len_eq h (Hom.len_map_of_injective hi M)
  exact (congrArg f.comap e).symm.trans (Hom.comap_map_of_injective hi M)
end Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj.Hom

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Sweep
open WC Stage Stage.Obj Function

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}
    {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

variable {f : Hom S.obj S.obj}
    (he : ∀ i : Fin n, (A.ev i.castSucc).comp (A.insert i) = f.comp (A.ev i.succ))
include he

theorem stable_of {M} (h : f.Stable M) (hi : Injective f) : A.Stable M := by
  intro i
  rw [← Hom.comp_comap, he, Hom.comp_comap, h.comap_eq hi]

/-- Stability on a bar by a local action specializing between adjacent instants,
with specializing left inverse. -/
theorem stable_trace [W.Sound] {M} (h : f.Stable M) (v)
    (hs : ∀ i : Fin n, ∃ k t u, (A.slot i.succ).Spec (A.slot i.castSucc) f v t ∧
      (A.slot i.castSucc).Spec (A.slot i.succ) k v u ∧ LeftInverse k f)
    {d} (hd : 0 ≤ d) :
    (A.bar v hd).Stable (S.trace v d M) := by
  intro i
  obtain ⟨k,t,u,hf,hk,hl⟩ := hs i
  let g : Hom (S.bar v d) (S.bar v d) := hf.bar d
  have hs : g.Stable (S.trace v d M) := hf.bar_map_le d h
  have hi : Injective g := (hf.bar_leftInverse hk hl d).injective
  have he' : ((A.bar v hd).ev i.castSucc).comp ((A.bar v hd).insert i) =
      g.comp ((A.bar v hd).ev i.succ) :=
    ((A.integral_insert i).specialize v).bar_square
      ((A.integral_ev i.castSucc).specialize v) ((A.integral_ev i.succ).specialize v)
      hf (he i) d
  rw [← Hom.comp_comap, he', Hom.comp_comap, hs.comap_eq hi]

end Conjectures.Bsd.ShaOpsExactSupportsFull.Cross.Sweep

namespace Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

variable {X : Type 1} [Flags X] [FlagTheory.{1}]

lemma layered_ext {f g : X → ℝ} (hf : Layered f) (hg : Layered g)
    {D : CompleteSublattice (Conjectures.Bsd.ShaAvImpossibleV1.AR.Obj X)} {x : X} (hx : Lives D x)
    (h : ∀ U ∈ D, f (ind U) = g (ind U)) : f x = g x :=
  le_antisymm (hf.le hg (h ⊤ D.top_mem) x fun t => (h _ (hx t)).le)
    (hg.le hf (h ⊤ D.top_mem).symm x fun t => (h _ (hx t)).ge)

lemma block_pair {L : Type 1} [RankLat L] (B : BlockSystem L) {A C : Set ℕ}
    (h : Disjoint A C) {x y : F L} (hx : B.On A x) (hy : B.On C y) :
    pair x y = len x * len y := by
  rw [mul_comm]
  refine layered_ext (Layered.pair_left y) (Layered.len.const_mul (len y)) hx ?_
  intro U hu
  rw [mul_comm]
  refine layered_ext (Layered.pair_right _) (Layered.len.const_mul _) hy ?_
  intro V hv
  rw [pair_ind', len_ind', len_ind', B.indep h hu hv]

end Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
