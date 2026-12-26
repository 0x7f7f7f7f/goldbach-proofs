import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR04DescentCharge

/- Adapted from openai/math, revision 25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaAV/SF Arch/DescentData, Descent, Charge and Proof.
   Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0 -/

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.PriceFixed Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShaAvJetsComplete.ArchExt
open Conjectures.Bsd.ShaAvActivationPrimer


open Conjectures.Bsd.ShaAccessExact.SceneVExact (warp)
open Conjectures.Bsd.ShaAvActivationPrimer.Mesh (r0 tilt)
local instance arNF6 {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance arGal6 {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
open NSA Pas Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaAvJetsComplete hiding pair
open Conjectures.Bsd.ShaAvJetsComplete.JetsW3
open Conjectures.Bsd.FsRebuildFixed.OpExt Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
local instance arIdx6 {u : ParamV} (a : ActDataV u) : HIdx a.S := a.idx
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Paint
open NSA NSA.GermKit ShelfModel Growth Pas Classical NumberField Filter
variable {u : ParamV} {d : ℕ} [NeZero d] {j k : Hy ℕ}
    {st : ShelfModel.Stage} {jv kv : Sample → ℕ}
    {K : Amb} [NumberField K] [IsGalois ℚ K] {B : ArenaV u K}

local instance formCoordSix : HIdx (HCoordV u d j) := coordIdx u d j
local instance formBothSix : HIdx (ProdObj (HCoordV u d j) (HFin k)) :=
  hidxProd (coordIdx u d j) (hidxHFin k)
local instance nfO {u : ParamV} (D : ActDataV u) : NumberField D.K := D.nf
local instance galO {u : ParamV} (D : ActDataV u) : IsGalois ℚ D.K := D.gal
local instance idxO {u : ParamV} (D : ActDataV u) : NSA.HIdx D.S := D.idx

variable {D : ActDataV u} {a b : ℝ} {S : SquareFull D.script} {t : TapeFull S} [t.Register]

lemma formal_entry {x y : ℕ} {M : Matrix (CoordV u u.D x × Fin y) (CoordV u u.D x × Fin y) D.K}
    (hg : FormalGoodV D.arena u.D x y M) {n : ℕ}
    (hj : (x : ℝ) ≤ 2 * (n * a)) (hk : (y : ℝ) ≤ 2 * (n * b)) :
    Entry (Real.exp (n * (2 * (a+b) * u.L^2))) M := by
  intro i l
  refine ⟨hg.integral i l,fun v => (hg.bound i l v.embedding).trans (Real.exp_le_exp.mpr ?_)⟩
  refine (mul_le_mul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans
    (add_le_add hj (le_trans (by exact_mod_cast l.2.isLt.le) hk))) (sq_nonneg _)).trans ?_
  exact le_of_eq (by ring)

set_option maxHeartbeats 1600000 in
lemma formal_ticket (J : ArchKitV D.arena) (ha : 0 < a) (hb : 0 < b)
    (p : HP D.S (ProdObj (HCoordV u u.D (dyLen D.n a)) (HFin (dyLen D.n b)))) (axis : Fin u.dim) :
    let f := Op.inflate p (J.formalOp u.D (dyLen D.n a) (dyLen D.n b) axis)
    Ticket D.script (2 * (a + b) * u.L^2) f ∧ f.Pure ∧ IsUnit f := by
  obtain ⟨l,nv,hn,C⟩ := formal_chart u u.D D.n a b
  let xs (i : Sample) := upDy ((nv i:ℝ)*a)
  let ys (i : Sample) := upDy ((nv i:ℝ)*b)
  have hj : dyLen D.n a = germ l xs := by rw [hn,dyLen,hyMap_germ]
  have hk : dyLen D.n b = germ l ys := by rw [hn,dyLen,hyMap_germ]
  let M : Chart.Family (fun i => CoordV u u.D (xs i) × Fin (ys i)) D.K :=
    fun i => J.formal u.D (xs i) (ys i) axis
  have hg : ∀ᶠ i in base l, FormalGoodV D.arena u.D (xs i) (ys i) (M i) :=
    (formal_eventually (D:=D.script) hn J ha axis).mono fun i h => h (ys i)
  have hi : 0 ≤ 2 * (a+b) * u.L^2 := by positivity
  have h : (C.lift (D:=D.script) p M).Good D.n ∧ (C.lift (D:=D.script) p M).cost D.n ≤
      2 * (a+b) * u.L^2 := by
    refine C.lift_entry (D:=D.script) (x:=M) (z:=fun i => nv i * (2 * (a+b) * u.L^2)) p hi
      (.of_forall fun i => mul_nonneg (Nat.cast_nonneg _) hi) (has_ratio (D:=D.script) hn _) ?_
    filter_upwards [hg,dyadic_large (D:=D.script) hn ha,dyadic_large (D:=D.script) hn hb] with i g x y
    exact formal_entry g x.2.2 y.2.2
  dsimp only
  rw [formal_raw J axis hj hk C]
  exact ⟨⟨h.1,h.2⟩,C.lift_pure (D:=D.script) p M,
    C.lift_unit (D:=D.script) (x:=M) p (hg.mono fun i h => full_unit h.rank)⟩

lemma coord_chart (u : ParamV) (d : ℕ) [NeZero d] (n : Hy ℕ) :
    ∃ (l : ShelfModel.Stage) (nv : Sample → ℕ),
      n = germ l nv ∧ Chart (HCoordV u d n) l (fun k => CoordV u d (nv k)) := by
  obtain ⟨j,f,hf⟩ := hy_single_germ n
  have ht := coord_tok u d hf.symm
  obtain ⟨r,F,E,hF,hE⟩ := indexData ht
  refine ⟨r.stage,fun k => f (r k),hf.symm.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx r f).symm,?_⟩
  let α := fun k => CoordV u d (f (r k))
  have ch : @Chart (HCoordV u d n) _ r.stage α F E :=
    ⟨ht.trans (GermKit.g_reidx r _).symm,hF,hE⟩
  have all (f' : ∀ k, Fintype (α k)) (d' : ∀ k, DecidableEq (α k)) :
      @Chart (HCoordV u d n) _ r.stage α f' d' := by
    rw [Subsingleton.elim f' F,Subsingleton.elim d' E]
    exact ch
  exact all _ _

lemma twist_autoV (t : TapeFull S) [t.Register] (p : HP D.S (HCoordV u d j))
    (g : pGrid u d → Gate) {I : Set ℕ} (hg : ∀ i, Based (g i) I) :
    t.Auto I (Op.inflate p (twistV (K:=D.K) u d j g)) := by
  obtain ⟨l,f,hf,C⟩ := coord_chart u d j
  rw [Chart.twist_bend (D:=D) hf C p g]
  exact Slices.bend_auto _ g t hg


lemma jScale_posV {s : ℝ} (hs : 0 < s) (i : pIndex u) :
    0 < pJScale u s i := by
  cases i
  · exact mul_pos hs (pow_pos (L_pos u) 5)
  rename_i i
  have hP := one_le_P u
  have hD : (0 : ℝ) < (u.D : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  change 0 < s * u.P ^ Param.C / (u.D : ℝ) ^ 2
  generalize u.P = x at hP ⊢
  generalize (u.D : ℝ) = y at hD ⊢
  generalize Param.C = c
  positivity

lemma formal_test_formula (J : ArchKitV D.arena)
    (p : HP D.S (ProdObj (HCoordV u d j) (HFin k))) (axis : Fin u.dim) (g : pGrid u d → Gate) :
    Op.inflate p (J.formalTest d j k axis g) =
    Op.inflate (hpSub p hpFst) (twistV (K:=D.K) u d j g⁻¹) *
    Op.inflate p (J.formalOp d j k axis) *
    Op.inflate (hpSub p hpFst) (twistV (K:=D.K) u d j g) := by
  unfold ArchKitV.formalTest
  rw [OpAlg.inflate_mul,OpAlg.inflate_mul,OpAlg.inflate_subport,OpAlg.inflate_subport]

lemma formal_test_auto (t : TapeFull S) [t.Register] (J : ArchKitV D.arena) (ha : 0 < a) (hb : 0 < b)
    (p : HP D.S (ProdObj (HCoordV u u.D (dyLen D.n a)) (HFin (dyLen D.n b))))
    (axis : Fin u.dim) (g : pGrid u u.D → Gate) {I : Set ℕ} (hg : ∀ i, Based (g i) I) :
    t.Auto I (Op.inflate p (J.formalTest u.D (dyLen D.n a) (dyLen D.n b) axis g)) := by
  rw [formal_test_formula J p axis g]
  obtain ⟨ht,hp,hu⟩ := formal_ticket J ha hb p axis
  exact ((twist_autoV t _ g⁻¹ (I:=I) (fun i => Based.symm (hg i))).mul
    (TapeFull.Auto.of_pure ht.good hp hu)).mul (twist_autoV t _ g hg)

lemma gates_basedV {M : Type} (l : LayoutV u M) (B : ArenaV u K) (hd : d ∣ u.D)
    (β : M → ℤ) (x : pGrid u d) : Based (gatesV B l hd β x) l.bits := by
  unfold gatesV LayoutV.shift
  exact (l.y.prod l.mark l.disj).gate_on _

lemma formal_auto_index (t : TapeFull S) [t.Register] (J : ArchKitV D.arena) {s : ℝ} (hs : 0 < s)
    (i : pIndex u) (p : HP D.S (ProdObj (HCoordV u u.D (pJ u D.n s i)) (ProbeV u D.n s)))
    (axis : Fin u.dim) (g : pGrid u u.D → Gate) {I : Set ℕ} (hg : ∀ i, Based (g i) I) :
    t.Auto I (Op.inflate p (J.formalTest u.D (pJ u D.n s i) (pK u D.n s) axis g)) := by
  have hb : 0 < s * u.L^2 := mul_pos hs (pow_pos (L_pos u) _)
  exact formal_test_auto t J (jScale_posV hs i) hb p axis g hg

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1200000 in
theorem testO_autoV {M : Type} {s : ℝ} (t : TapeFull S) [t.Register] (J : ArchKitV D.arena)
    (W : WorkshopV D s) (l : LayoutV u M) (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) :
    t.Auto l.bits (W.testO J l i β axis) := by
  exact formal_auto_index (I:=l.bits) (D:=D) t J W.pos (some i) (W.both (some i)) axis
    (gatesV D.arena l (pLvl_dvd u (some i)) β) (gates_basedV (d:=pLvl u (some i)) l D.arena (pLvl_dvd u (some i)) β)

lemma twist_ticketV (p : HP D.S (HCoordV u d j)) (g : pGrid u d → Gate) :
    Ticket D.script 0 (Op.inflate p (twistV (K:=D.K) u d j g)) := by
  obtain ⟨l,f,hf,C⟩ := coord_chart u d j
  rw [Chart.twist_bend (D:=D) hf C p g]
  exact Slices.bend_ticket _ g

lemma twist_cell_eq {R : Type} [Monoid R] {p q x y : R}
    (hx : Commute p x) (hy : Commute q y) (z : R) :
    p * (x * z * y) * q = x * (p * z * q) * y := by
  rw [← mul_assoc,← mul_assoc,hx.eq,mul_assoc x,mul_assoc x,mul_assoc x,
    mul_assoc (p*z),← hy.eq,← mul_assoc (p*z),← mul_assoc x]

local instance probeTicket (m : Hy ℕ) : HIdx (HFin m) := hidxHFin m

lemma formal_cell_eq (J : ArchKitV D.arena)
    (p : HP D.S (ProdObj (HCoordV u d j) (HFin k))) (axis : Fin u.dim) (g : pGrid u d → Gate)
    {L R : Op (HFin k) D.K Gate} (hL : L.Pure) (hR : R.Pure) :
    Op.inflate (hpSub p hpSnd) L * Op.inflate p (J.formalTest d j k axis g) *
      Op.inflate (hpSub p hpSnd) R =
    Op.inflate (hpSub p hpFst) (twistV (K:=D.K) u d j g⁻¹) *
      (Op.inflate (hpSub p hpSnd) L * Op.inflate p (J.formalOp d j k axis) *
        Op.inflate (hpSub p hpSnd) R) *
      Op.inflate (hpSub p hpFst) (twistV (K:=D.K) u d j g) := by
  letI := D.ne
  rw [formal_test_formula J p axis g]
  have ho := hpOrth_symm (hpOrth_inside p hpFst_orth_snd)
  exact twist_cell_eq (OpAlg.pure_commute_inflate ho hL _) (OpAlg.pure_commute_inflate ho hR _) _

lemma formal_cell_ticket (J : ArchKitV D.arena)
    (p : HP D.S (ProdObj (HCoordV u d j) (HFin k))) (axis : Fin u.dim) (g : pGrid u d → Gate)
    {L R : Op (HFin k) D.K Gate} (hL : L.Pure) (hR : R.Pure) {w : ℝ}
    (ht : Ticket D.script w (Op.inflate (hpSub p hpSnd) L * Op.inflate p (J.formalOp d j k axis) *
        Op.inflate (hpSub p hpSnd) R)) :
    Ticket D.script w (Op.inflate (hpSub p hpSnd) L * Op.inflate p (J.formalTest d j k axis g) *
        Op.inflate (hpSub p hpSnd) R) := by
  rw [formal_cell_eq J p axis g hL hR]
  exact (ht.mul_left (twist_ticketV (D:=D) _ g⁻¹)).mul_right (twist_ticketV (D:=D) _ g)

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Paint

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
open NSA.GermKit ShelfModel Paint Filter Classical Conjectures.Bsd.ShaAvJetsComplete

lemma bucket_pay {k : Hy ℕ} {l : ShelfModel.Stage} {kv : Sample → ℕ}
    (N : ℕ) [NeZero N] (hk : k = germ l kv) :
    payload (Buckets.bucket N k) = pay l (fun i => Buckets.bucketStd N (kv i)) := by
  let s := support (germEquiv ℕ k)
  let p := support_le (d := germEquiv ℕ k) (j := s) le_rfl
  have h : k = germ s p.choose := (germEquiv ℕ).injective
    (p.choose_spec.symm.trans (by simp [germ]))
  unfold Buckets.bucket
  rw [Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload]
  exact pay_nat (h.symm.trans hk) (β:=fun n => Fin n → Fin N) (Buckets.bucketStd N)

def window {A K : Type} [Field K] {k N : ℕ} [NeZero N] [DecidableEq (A × Fin k)]
    (i : Fin N) : Matrix (A × Fin k) (A × Fin k) K :=
  Matrix.diagonal (fun x => if Buckets.bucketStd N k x.2 = i then 1 else 0)

lemma window_zero {A K : Type} [Field K] {k N : ℕ} [NeZero N] [DecidableEq (A × Fin k)]
    [Fintype (A × Fin k)] {M : Matrix (A × Fin k) (A × Fin k) K}
    (ht : ∀ x y : A × Fin k, y.2 < x.2 → M x y = 0) {i j : Fin N} (h : i < j) :
    window j * M * window i = 0 := by
  ext x y
  rw [window,window,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.zero_apply]
  split_ifs with hx hy
  · have e : y.2 < x.2 := by
      by_contra! h'
      exact h.not_ge (hy ▸ hx ▸ Mesh.bucketStd_mono (N:=N) h')
    rw [ht x y e,mul_zero,zero_mul]
  all_goals simp

variable {A : NSA.Obj.{0}} {k : Hy ℕ} {l : ShelfModel.Stage} {α : Sample → Type}
    {kv : Sample → ℕ} [HIdx A] [HIdx (HFin k)] [HIdx (ProdObj A (HFin k))]
    [∀ r, Fintype (α r × Fin (kv r))] [∀ r, DecidableEq (α r × Fin (kv r))]
    {N : ℕ} [NeZero N]

lemma window_raw {K : Type} [Field K] (hA : A.token = g l α) (hk : k = germ l kv)
    (C : Chart (ProdObj A (HFin k)) l (fun r => α r × Fin (kv r))) (i : Fin N) :
    Op.inflate (hpSnd (A:=A)) (opBlockExact (K:=K) (G:=Gate) (Buckets.bucket N k) i) =
      C.ringMap K (fun _ => window i) := by
  have hB : (HFin k).token = g l (fun r => Fin (kv r)) := by
    have e : GermKit.g l kv = germEquiv ℕ k := by
      rw [hk]; exact ((germEquiv ℕ).apply_symm_apply _).symm
    rw [HFin,NSA.Obj.token_ofToken,← e]; rfl
  have hfn := comp_pay C.tok hB (hFin_token N l) (bucket_pay N hk)
    (get_pay C.tok hB (hpSnd_pay_at hA hB))
  rw [block_inflate]
  refine OpAlg.op_eq_of_pay (block_pay (K:=K) (G:=Gate) i C.tok C.dec hfn)
    (C.raw_pay _) (Eventually.of_forall fun r => ?_)
  refine Matrix.ext fun x y => ?_
  change Matrix.diagonal (fun z : α r × Fin (kv r) => if Buckets.bucketStd N (kv r) z.2 = i
    then (1 : MonoidAlgebra K Gate) else 0) x y =
    MonoidAlgebra.single 1 (window (A:=α r) (k:=kv r) i x y)
  simp only [window,Matrix.diagonal_apply]
  split_ifs <;> simp [MonoidAlgebra.one_def]

lemma raw_zero {K : Type} [Field K] (hA : A.token = g l α) (hk : k = germ l kv)
    (C : Chart (ProdObj A (HFin k)) l (fun r => α r × Fin (kv r)))
    (M : Chart.Family (fun r => α r × Fin (kv r)) K)
    (ht : ∀ᶠ r in base l, ∀ x y : α r × Fin (kv r), y.2 < x.2 → M r x y = 0)
    {i j : Fin N} (h : i < j) :
    Op.inflate (hpSnd (A:=A)) (opBlockExact (K:=K) (G:=Gate) (Buckets.bucket N k) j) *
      C.ringMap K M * Op.inflate hpSnd (opBlockExact (Buckets.bucket N k) i) = 0 := by
  rw [window_raw hA hk C,window_raw hA hk C,← map_mul,← map_mul]
  nth_rw 1 [← map_zero (C.ringMap K)]
  refine C.raw_ext (ht.mono fun r hr => ?_)
  exact window_zero hr h

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Stage.Obj Conjectures.Bsd.ShaAvJetsComplete
open Conjectures.Bsd.ShaAccessExact.SceneVExact (warp_eq)
variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {S : SquareFull D.script} [FlagTheory.{1}] (t : TapeFull S) [t.Register]

lemma offset_stableV {f : D.script.R} (hf : f.Rat D.n) (n : ℕ) [NeZero n]
    (hz : ∀ i j : Fin n, i < j →
      opBlockExact (W.label n) j * f * opBlockExact (W.label n) i = 0) :
    warp (t.act f) (W.offset t n) = W.offset t n := by
  letI : Fits D.script.S D.script.n := D.fits
  apply warp_eq
  intro r
  rw [W.cut_offset]
  change (t.act f).map _ ≤ _
  rw [Hom.map_iSup]
  refine iSup_le fun i => ?_
  rw [Hom.map_iSup]
  refine iSup_le fun hi => ?_
  let U := (t.act f).map (t.act (opBlockExact (W.label n) i)).range
  have e : (∑ j : Fin n, t.act (opBlockExact (W.label n) j)) = 1 :=
    (t.blockTiles (W.label n)).sum_one
  change U ≤ _
  nth_rw 1 [← Hom.one_map U,← e]
  refine Hom.sum_map_le fun j _ => ?_
  by_cases h : j ≤ i
  · refine le_iSup₂_of_le j (hi.trans (Mesh.tilt_strictAnti.antitone h)) ?_
    exact ((t.act _).map_mono le_top).trans_eq (Hom.map_top _)
  · unfold U
    rw [← Hom.map_top,← Hom.mul_map,← Hom.mul_map,
      ← t.act_mul (rat_opBlockExact ..) hf,← t.act_mul (OpAlg.Rat.mul (rat_opBlockExact ..) hf)
        (rat_opBlockExact ..),hz i j (lt_of_not_ge h),t.act_zero,Hom.zero_map]
    exact bot_le

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
open NSA.GermKit ShelfModel Paint Filter Classical Conjectures.Bsd.ShaAvJetsComplete
variable {u : ParamV} {D : ActDataV u} {a b : ℝ} {n : ℕ} [NeZero n]

local instance finIdxO (k : Hy ℕ) : HIdx (HFin k) := hidxHFin k
local instance coordIdxO (u : ParamV) (d : ℕ) [NeZero d] (k : Hy ℕ) :
    HIdx (HCoordV u d k) := coordIdx u d k
local instance bothIdxO (u : ParamV) (d : ℕ) [NeZero d] (j k : Hy ℕ) :
    HIdx (ProdObj (HCoordV u d j) (HFin k)) := hidxProd (coordIdx u d j) (hidxHFin k)

set_option maxHeartbeats 1400000 in
lemma formal_zero (J : ArchKitV D.arena) (ha : 0 < a) (b : ℝ)
    (axis : Fin u.dim) {i j : Fin n} (h : i < j) :
    Op.inflate (hpSnd (A:=HCoordV u u.D (dyLen D.n a))) (opBlockExact (K:=D.K) (G:=Gate)
        (Buckets.bucket n (dyLen D.n b)) j) * J.formalOp u.D (dyLen D.n a) (dyLen D.n b) axis *
        Op.inflate hpSnd (opBlockExact (Buckets.bucket n (dyLen D.n b)) i) = 0 := by
  obtain ⟨l,nv,hn,C⟩ := formal_chart u u.D D.n a b
  let xs (i : Sample) := upDy ((nv i:ℝ)*a)
  let ys (i : Sample) := upDy ((nv i:ℝ)*b)
  have hj : dyLen D.n a = germ l xs := by rw [hn,dyLen,hyMap_germ]
  have hk : dyLen D.n b = germ l ys := by rw [hn,dyLen,hyMap_germ]
  rw [formal_raw J axis hj hk C]
  exact raw_zero (coord_tok u u.D hj) hk C _ ((formal_eventually (D:=D.script) hn J ha axis).mono
    fun r g => (g (ys r)).tri) h

lemma orthogonal_window {A B : NSA.Obj.{0}} [HIdx A] [HIdx B] [HIdx (ProdObj A B)]
    {K : Type} [Field K] (x : Op A K Gate) (e : Op B K Gate) (he : e.Pure) :
    Commute (Op.inflate (hpSnd (A:=A)) e) (Op.inflate hpFst x) := by
  exact OpAlg.pure_commute_inflate (hpOrth_symm hpFst_orth_snd) he x

lemma zero_twisted {R : Type} [MonoidWithZero R] {p q x y z : R}
    (hx : Commute p x) (hy : Commute q y) (hz : p * z * q = 0) :
    p * (x * z * y) * q = 0 := by
  rw [← mul_assoc,← mul_assoc,hx.eq,mul_assoc x,mul_assoc x,mul_assoc x,
    mul_assoc (p*z),← hy.eq,← mul_assoc (p*z),hz,zero_mul,mul_zero]

set_option maxHeartbeats 1600000 in
lemma formal_test_zero (J : ArchKitV D.arena) (ha : 0 < a) (b : ℝ) (axis : Fin u.dim)
    (g : pGrid u u.D → Gate) {i j : Fin n} (h : i < j) :
    Op.inflate (hpSnd (A:=HCoordV u u.D (dyLen D.n a))) (opBlockExact (K:=D.K) (G:=Gate)
        (Buckets.bucket n (dyLen D.n b)) j) * J.formalTest u.D (dyLen D.n a) (dyLen D.n b) axis g *
        Op.inflate hpSnd (opBlockExact (Buckets.bucket n (dyLen D.n b)) i) = 0 := by
  unfold ArchKitV.formalTest
  exact zero_twisted (orthogonal_window _ _ (pure_opBlockExact ..))
    (orthogonal_window _ _ (pure_opBlockExact ..)) (formal_zero J ha b axis h)


set_option maxHeartbeats 1200000 in
lemma formal_inflate_zero (J : ArchKitV D.arena) {s : ℝ} (hs : 0 < s) (b : pIndex u)
    (p : HP D.S (ProdObj (HCoordV u u.D (pJ u D.n s b)) (ProbeV u D.n s)))
    (axis : Fin u.dim) (g : pGrid u u.D → Gate) {i j : Fin n} (h : i < j) :
    Op.inflate (hpSub p hpSnd) (opBlockExact (K:=D.K) (G:=Gate) (Buckets.bucket n (pK u D.n s)) j) *
        Op.inflate p (J.formalTest u.D (pJ u D.n s b) (pK u D.n s) axis g) *
        Op.inflate (hpSub p hpSnd) (opBlockExact (Buckets.bucket n (pK u D.n s)) i) = 0 := by
  rw [OpAlg.inflate_subport,OpAlg.inflate_subport,← OpAlg.inflate_mul,← OpAlg.inflate_mul]
  exact (congrArg (Op.inflate p) (formal_test_zero J (jScale_posV hs b) (s*u.L^2) axis g h)).trans
    (OpAlg.inflate_zero _)

variable {s : ℝ} {M : Type} (J : ArchKitV D.arena) (W : WorkshopV D s)
    (l : LayoutV u M) (a : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim)

set_option maxHeartbeats 450000 in
lemma testO_zeroV (i j : Fin n) (h : i < j) :
    opBlockExact (W.label n) j * W.testO J l a β axis * opBlockExact (W.label n) i = 0 := by
  have e := formal_inflate_zero J W.pos (some a) (W.both (some a)) axis
    (gatesV D.arena l (pLvl_dvd u (some a)) β) h
  have hp : hpSub (W.both (some a)) hpSnd = W.probe := hpPair_snd_eq _ _ _
  unfold WorkshopV.label
  rw [← block_inflate,← block_inflate,← hp]
  exact e

lemma T_flagV [FlagTheory.{1}] {S : SquareFull D.script} (t : TapeFull S) [t.Register] :
    TV t J W l a β axis ((blocksV t W).flag (fullV u)) = (blocksV t W).flag (fullV u) := by
  have e := offset_stableV W t (testO_autoV t J W l a β axis).rat (rowsV u)
    (testO_zeroV J W l a β axis)
  rw [W.offset_eq_flag] at e
  exact e

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
open Conjectures.Bsd.ShaAvJetsComplete hiding pair
variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script} {t : TapeFull S}
    [Fact t.Valid] {m : Meter (F t.Cut)} {s : ℝ} (c : Canvas t (cellsV u) (widthV u s))
    (hm : t.Calibrated m) {M : Type} (l : LayoutV u M)

include hm in
theorem prepare_of_charge_movementV (J : ArchKitV D.arena) (W : WorkshopV D s)
    {N : ℕ} [NeZero N] (hN : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    (orth : ∀ {I J : Finset ℕ} {x y}, Disjoint I J → m.Ch I x → m.Ch J y →
      pair x (clip y (-C0) C0) = 0)
    (ch : StepChargeV t J W l)
    (move : ∀ (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim), (∀ x, |β x| ≤ u.r) →
      movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u) :
    ∃ Y Z, PreparedV t m J W l N Y Z := by
  obtain ⟨q,ho,hB⟩ := Spectator.seed_portV D W
  letI := seed_indexV u D.n s
  obtain ⟨Y,hs,hy,seed⟩ := c.make_seedV hm J l W q ho orth
  have a := start_roundV hm W ho hs hB
  have b := c.comparator_foilV hm l J W hy move
  refine ⟨Y,descent_of_cleanV ch hm seed a b hN ?_ (fun _ h => h.fitsV) ?_
    (dist_offsetV W t N (rowsV u))⟩
  · intro y h
    letI := Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas.seedPortIdx u D.n s
    obtain ⟨x,hx,fr,d,hc⟩ := h.freshenV hm (Spectator.workshop_smallV D W.pos) D.room b.symm
    obtain ⟨z,hz,d',hc'⟩ := hx.clean_of_freshV hm fr b.symm l.disj
    exact ⟨z,hz,d'.trans d,hc'.trans hc⟩
  · intro z hz i β axis
    exact hz.after_stepV (Paint.testO_autoV t J W l i β axis) (Projection.T_flagV J W l i β axis t)

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

def depthV (u : ParamV) (s : ℝ) (i : Fin (rowsV u)) := fundV u s * tilt _ i

lemma blur_posV (u : ParamV) : 0 < blurV u := by
  unfold blurV
  generalize 44 * Param.A = n
  exact inv_P_posV u n

lemma grid_eq_powV (u : ParamV) : (u.D : ℝ) = u.P ^ Param.B := by
  change ((2 ^ ((100 * Param.B) * u.big.t) : ℕ) : ℝ) =
    (((2 ^ u.big.t : ℕ) : ℝ) ^ (100 : ℕ)) ^ Param.B
  rw [Nat.mul_comm, pow_mul, Nat.cast_pow, pow_mul]

lemma grid_budgetV (u : ParamV) : 4 * u.P ^ Param.C * u.P ^ (44 * Param.A) ≤ (u.D : ℝ)^2 := by
  rw [grid_eq_powV,← pow_mul]
  have a := large_powerV u (n:=1) (by decide) (a:=4) (by norm_num)
  have b : 1 + Param.C + 44 * Param.A ≤ Param.B * 2 := by decide
  generalize Param.C = c at *
  generalize 44 * Param.A = i at *
  generalize Param.B * 2 = j at *
  have h := ShaAvActivationPrimer.one_le_P u
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a (pow_nonneg (zero_le_one.trans h) _))
    (pow_nonneg (zero_le_one.trans h) _)).trans ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ h b

lemma row_blurV (u : ParamV) : r0 / rowsV u ≤ blurV u / 2 := by
  have h : 2 * r0 ≤ u.P ^ Param.A := large_powerV u (by decide) (by norm_num [r0,Mesh.C0])
  have hx := (rows_boundsV u).1
  rw [show 45 * Param.A = Param.A + 44 * Param.A by decide,pow_add] at hx
  unfold blurV
  generalize 44 * Param.A = n at *
  have hp := pow_P_posV u n
  have hr : (0:ℝ) < rowsV u := Nat.cast_pos.mpr (NeZero.pos _)
  have hm := (mul_le_mul_of_nonneg_right h hp.le).trans hx
  field_simp
  linarith only [hm]

private lemma stationary_price {n s L C P D j : ℝ} (hs : 0 < s) (hn : 0 < n) (hL : 1 ≤ L)
    (hD : 0 < D) (hP : 0 < P) (hj : j ≤ 2 * (n * (s*C/D^2))) (hd : 4*C*P ≤ D^2) :
    j * L^2 ≤ n * (s*L^4) * (1/P) / 2 := by
  refine (mul_le_mul_of_nonneg_right hj (sq_nonneg L)).trans ?_
  have hL' : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have e := hd.trans (le_mul_of_one_le_right (sq_nonneg D) (one_le_pow₀ hL (n:=2)))
  field_simp
  linarith only [e]

lemma stationary_priceV {u : ParamV} {s : ℝ} (hs : 0 < s) (i : Fin (pCap u))
    {n j : ℕ} (hn : 0 < (n : ℝ)) (hj : (j : ℝ) ≤ 2 * (n * pJScale u s (some i))) :
    (j : ℝ) * u.L^2 ≤ n * fundV u s * blurV u / 2 := by
  change (j : ℝ) ≤ 2 * (n * (s * u.P ^ Param.C / (u.D:ℝ)^2)) at hj
  have he := grid_budgetV u
  have hD : 0 < (u.D : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold fundV blurV
  generalize u.P ^ Param.C = c at *
  generalize 44 * Param.A = i' at *
  generalize (u.D:ℝ) = d at *
  exact stationary_price hs hn (one_le_L u) hD (pow_P_posV u i') hj he

lemma flow_priceV {u : ParamV} {s : ℝ} (hs : 0 < s) (i : Fin (pCap u))
    {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * pJScale u s (some i)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2))) {x y : Fin k} (h : x ≤ y) :
    (j + (y.val : ℝ) - x.val) * u.L^2 ≤
      n * (depthV u s (Buckets.bucketStd (rowsV u) k x) - depthV u s (Buckets.bucketStd (rowsV u) k y) +
        fundV u s * blurV u) := by
  let R (z : Fin k) := tilt _ (Buckets.bucketStd (rowsV u) k z)
  have hk' : (0:ℝ) < k := by exact_mod_cast Fin.pos x
  have hdiff : r0 * ((y.val : ℝ) - x.val) / k ≤ R x - R y + r0 / rowsV u := by
    rw [mul_sub,sub_div]
    unfold R
    linear_combination (Mesh.bucketStd_tilt_bounds (rowsV u) x).1 + (Mesh.bucketStd_tilt_bounds (rowsV u) y).2
  have hr : 0 ≤ R x - R y :=
    sub_nonneg.mpr (Mesh.tilt_strictAnti.antitone (Mesh.bucketStd_mono h))
  rw [depthV,depthV,← mul_sub]
  change _ ≤ (n:ℝ) * (fundV u s * (R x - R y) + _)
  rw [add_sub_assoc]
  generalize (y.val : ℝ) - x.val = Y at *
  generalize R x - R y = Δ at *
  have hj' := stationary_priceV hs i hn hj
  have hsmall := row_blurV u
  have hr0 : 0 < r0 := by norm_num [r0,Mesh.C0]
  have hb' : Y ≤ (Δ + blurV u / 2) * (n * (s * u.L^2)) := by
    calc
      _ ≤ ((Δ + r0 / rowsV u) * k) / r0 := by
        rw [le_div_iff₀ hr0,mul_comm Y]
        exact (div_le_iff₀ hk').mp hdiff
      _ ≤ _ := by
        rw [mul_div_assoc]
        apply mul_le_mul (add_le_add le_rfl hsmall) _ (by positivity) (add_nonneg hr ((div_nonneg hr0.le (Nat.cast_nonneg _)).trans hsmall))
        rw [div_le_iff₀ hr0,mul_comm _ r0]
        exact hk.trans (mul_le_mul_of_nonneg_right (by norm_num [r0,Mesh.C0]) (by positivity))
  rw [add_mul]
  refine (add_le_add hj' (mul_le_mul_of_nonneg_right hb' (sq_nonneg _))).trans ?_
  unfold fundV
  exact le_of_eq (by ring)

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
open NSA.GermKit ShelfModel Paint Filter Classical Conjectures.Bsd.ShaAvJetsComplete

local instance finFlow (k : Hy ℕ) : HIdx (HFin k) := hidxHFin k
local instance coordFlow (u : ParamV) (d : ℕ) [NeZero d] (k : Hy ℕ) :
    HIdx (HCoordV u d k) := coordIdx u d k
local instance bothFlow (u : ParamV) (d : ℕ) [NeZero d] (j k : Hy ℕ) :
    HIdx (ProdObj (HCoordV u d j) (HFin k)) := hidxProd (coordIdx u d j) (hidxHFin k)
variable {u : ParamV} {D : ActDataV u} {s : ℝ}

def flowLimitV (u : ParamV) (s : ℝ) (i j : Fin (rowsV u)) :=
  depthV u s i - depthV u s j + fundV u s * blurV u

lemma flowLimit_nonnegV (hs : 0 < s) {i j : Fin (rowsV u)} (h : i ≤ j) :
    0 ≤ flowLimitV u s i j := by
  have a := (fund_posV u hs).le
  refine add_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left
    (Mesh.tilt_strictAnti.antitone h) a)) (mul_nonneg a ?_)
  unfold blurV
  generalize 44 * Param.A = n
  exact (inv_P_posV u n).le

lemma window_entryV (hs : 0 < s) (q : Fin (pCap u))
    {n j k : ℕ} (hn : 0 < (n : ℝ))
    (hj : (j : ℝ) ≤ 2 * (n * pJScale u s (some q)))
    (hk : (k : ℝ) ≤ 2 * (n * (s * u.L ^ 2)))
    {M : Matrix (CoordV u u.D j × Fin k) (CoordV u u.D j × Fin k) D.K}
    (hg : FormalGoodV D.arena u.D j k M) (r t : Fin (rowsV u)) :
    Entry (Real.exp (n * flowLimitV u s r t)) (window r * M * window t) := by
  intro x y
  rw [window,window,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases h : y.2 < x.2
  · rw [hg.tri x y h,mul_zero,zero_mul]
    exact ⟨isIntegral_zero,fun v => by simp [Real.exp_nonneg]⟩
  split_ifs with hx hy
  · rw [one_mul,mul_one]
    refine ⟨hg.integral x y,fun v => (hg.bound x y v.embedding).trans (Real.exp_le_exp.mpr ?_)⟩
    rw [← hx,← hy]
    exact flow_priceV hs q hn hj hk (le_of_not_gt h)
  all_goals simp [isIntegral_zero,Real.exp_nonneg]

lemma window_product {K : Type} [Field K] {A : NSA.Obj.{0}} {k : Hy ℕ}
    {l : ShelfModel.Stage} {α : Sample → Type} {kv : Sample → ℕ} [HIdx A] [HIdx (ProdObj A (HFin k))]
    [∀ r, Fintype (α r × Fin (kv r))] [∀ r, DecidableEq (α r × Fin (kv r))]
    {N : ℕ} [NeZero N] (hA : A.token = g l α) (hk : k = germ l kv)
    (C : Chart (ProdObj A (HFin k)) l (fun r => α r × Fin (kv r)))
    (M : Chart.Family (fun r => α r × Fin (kv r)) K) (i j : Fin N) :
    Op.inflate (hpSnd (A:=A)) (opBlockExact (K:=K) (G:=Gate) (Buckets.bucket N k) i) *
      C.ringMap K M * Op.inflate hpSnd (opBlockExact (Buckets.bucket N k) j) =
    C.ringMap K (fun r => window i * M r * window j) := by
  rw [window_raw hA hk C,window_raw hA hk C,← map_mul,← map_mul]
  rfl

set_option maxHeartbeats 1500000 in
lemma window_ticketV (J : ArchKitV D.arena) (hs : 0 < s) (q : Fin (pCap u))
    {a : ℝ} (ha : 0 < a) (ea : a = pJScale u s (some q))
    (p : HP D.S (ProdObj (HCoordV u u.D (dyLen D.n a)) (ProbeV u D.n s)))
    (axis : Fin u.dim) {i j : Fin (rowsV u)} (h : i ≤ j) :
    Ticket D.script (flowLimitV u s i j)
      (Op.inflate (hpSub p hpSnd) (opBlockExact (K:=D.K) (G:=Gate) (Buckets.bucket (rowsV u) (pK u D.n s)) i) *
        Op.inflate p (J.formalOp u.D (dyLen D.n a) (pK u D.n s) axis) *
        Op.inflate (hpSub p hpSnd) (opBlockExact (Buckets.bucket (rowsV u) (pK u D.n s)) j)) := by
  have hb : 0 < s * u.L^2 := mul_pos hs (pow_pos (L_pos u) _)
  obtain ⟨l,nv,hn,C⟩ := formal_chart u u.D D.n a (s*u.L^2)
  let xs (i : Sample) := upDy ((nv i:ℝ)*a)
  let ys (i : Sample) := upDy ((nv i:ℝ)*(s*u.L^2))
  have hj : dyLen D.n a = germ l xs := by rw [hn,dyLen,hyMap_germ]
  have hk : pK u D.n s = germ l ys := by rw [hn,pK,dyLen,hyMap_germ]
  have ht := coord_tok u u.D hj
  rw [OpAlg.inflate_subport,OpAlg.inflate_subport,← OpAlg.inflate_mul,← OpAlg.inflate_mul,
    formal_raw J axis hj hk C]
  have eq := window_product ht hk C (K:=D.K) (fun r => J.formal u.D (xs r) (ys r) axis) i j
  refine (congrArg (fun z => Ticket D.script (flowLimitV u s i j) (Op.inflate p z)) eq).mpr ?_
  have hg := formal_eventually (D:=D.script) hn J ha axis
  have h0 := flowLimit_nonnegV (u:=u) hs h
  let M : Chart.Family (fun r => CoordV u u.D (xs r) × Fin (ys r)) D.K :=
    fun r => window i * J.formal u.D (xs r) (ys r) axis * window j
  have e : ∀ᶠ r in base l, Entry (Real.exp (nv r * flowLimitV u s i j)) (M r) := by
    filter_upwards [hg,dyadic_large (D:=D.script) hn ha,dyadic_large (D:=D.script) hn hb] with r g x y
    have hx : 0 < (nv r:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le x.1) ha.le
    have ex : (xs r:ℝ) ≤ 2 * (nv r * pJScale u s (some q)) := by rw [← ea]; exact x.2.2
    exact window_entryV hs q hx ex y.2.2 (g (ys r)) i j
  have z := C.lift_entry (D:=D.script) (x:=M) (z:=fun r => nv r * flowLimitV u s i j) p h0
    (.of_forall fun r => mul_nonneg (Nat.cast_nonneg _) h0) (has_ratio (D:=D.script) hn _) e
  exact ⟨z.1,z.2⟩

set_option maxHeartbeats 900000 in
lemma indexed_ticketV (J : ArchKitV D.arena) (hs : 0 < s) (q : Fin (pCap u))
    (b : pIndex u) (he : b = some q)
    (p : HP D.S (ProdObj (HCoordV u u.D (pJ u D.n s b)) (ProbeV u D.n s)))
    (axis : Fin u.dim) (g : pGrid u u.D → Gate) {i j : Fin (rowsV u)} (h : i ≤ j) :
    Ticket D.script (flowLimitV u s i j)
      (Op.inflate (hpSub p hpSnd) (opBlockExact (K:=D.K) (G:=Gate) (Buckets.bucket (rowsV u) (pK u D.n s)) i) *
        Op.inflate p (J.formalTest u.D (pJ u D.n s b) (pK u D.n s) axis g) *
        Op.inflate (hpSub p hpSnd) (opBlockExact (Buckets.bucket (rowsV u) (pK u D.n s)) j)) := by
  exact formal_cell_ticket J p axis g (pure_opBlockExact ..) (pure_opBlockExact ..)
    (window_ticketV J hs q (jScale_posV hs b) (congrArg (pJScale u s) he) p axis h)

set_option maxHeartbeats 900000 in
lemma testO_flowV {M : Type} (J : ArchKitV D.arena) (W : WorkshopV D s)
    (l : LayoutV u M) (q : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim)
    {i j : Fin (rowsV u)} (h : i ≤ j) :
    Ticket D.script (flowLimitV u s i j)
      (opBlockExact (W.label (rowsV u)) i * W.testO J l q β axis * opBlockExact (W.label (rowsV u)) j) := by
  have e := indexed_ticketV J W.pos q (some q) rfl (W.both (some q)) axis
    (gatesV D.arena l (pLvl_dvd u (some q)) β) h
  have hp : hpSub (W.both (some q)) hpSnd = W.probe := hpPair_snd_eq _ _ _
  erw [hp] at e
  unfold WorkshopV.label
  rw [← block_inflate,← block_inflate]
  exact e

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection

/- Formal foil movement over the full tape.
   Adapted from openai/math, ShaAV/SF/Arch/FoilMove, same revision as above. -/
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Paint
open NSA.GermKit ShelfModel Growth Classical NumberField Filter
local instance cellFin (k : Hy ℕ) : HIdx (HFin k) := hidxHFin k
local instance cellCoord (u : ParamV) (d : ℕ) [NeZero d] (k : Hy ℕ) :
    HIdx (HCoordV u d k) := coordIdx u d k
local instance cellBoth (u : ParamV) (d : ℕ) [NeZero d] (j k : Hy ℕ) :
    HIdx (ProdObj (HCoordV u d j) (HFin k)) := hidxProd (coordIdx u d j) (hidxHFin k)

lemma chart_of_token {A : NSA.Obj.{0}} [HIdx A] {l : ShelfModel.Stage} {α : Sample → Type}
    [F : ∀ k, Fintype (α k)] [E : ∀ k, DecidableEq (α k)]
    (h : A.token = GermKit.g l α) : Chart A l α := by
  obtain ⟨r,f,e,hf,he⟩ := indexData h
  refine ⟨h,hf.trans ?_,he.trans ?_⟩
  · rw [Subsingleton.elim f (fun k => F (r k))]
    exact pay_reidx r F
  · rw [Subsingleton.elim e (fun k => E (r k))]
    exact pay_reidx r E

variable {u : ParamV} {D : ActDataV u} {j k : Hy ℕ} {l : ShelfModel.Stage}
    {x y : Sample → ℕ}
    (hj : j = germ l x) (hk : k = germ l y)
    (C : Chart (ProdObj (HCoordV u u.D j) (HFin k)) l (fun r => CoordV u u.D (x r) × Fin (y r)))

include hj hk in
set_option maxHeartbeats 700000 in
lemma first_twist_pay (K : Amb) (g : pGrid u u.D → Gate) :
    payload (Op.inflate (hpFst (B:=HFin k)) (twistV (K:=K) u u.D j g)) =
      pay l (fun r => Matrix.diagonal (fun i : CoordV u u.D (x r) × Fin (y r) =>
        MonoidAlgebra.single (g i.1.1) (1:K))) := by
  have ht := coord_tok u u.D hj
  have hB : (HFin k).token = GermKit.g l (fun r => Fin (y r)) := by
    have e : GermKit.g l y = germEquiv ℕ k := by
      rw [hk]; exact ((germEquiv ℕ).apply_symm_apply _).symm
    rw [HFin,NSA.Obj.token_ofToken,← e]; rfl
  have h := OpExt.inflate_pay (formal_tok u u.D hj hk) ht
    (hpFst_pay_at ht hB) (twist_pay K g hj (chart_of_token ht))
  refine h.trans ?_
  apply congrArg
  funext r
  let p : Port (CoordV u u.D (x r) × Fin (y r)) (CoordV u u.D (x r)) := Port.fst
  refine Matrix.ext fun a b => ?_
  change p.infM (Matrix.diagonal fun i => MonoidAlgebra.single (g i.1) (1:K)) a b =
    Matrix.diagonal (fun i => MonoidAlgebra.single (g (p.get i).1) (1:K)) a b
  rw [Port.infM, Port.vary, Matrix.of_apply]
  by_cases hst : a = b
  · subst b
    have hf : p.Fiber a a := p.put_get a
    rw [if_pos hf, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ hst]
    by_cases hf : p.Fiber a b
    · have hne : p.get a ≠ p.get b := fun he =>
        hst (by rw [← hf, ← he, p.put_get])
      rw [if_pos hf, Matrix.diagonal_apply_ne _ hne]
    · rw [if_neg hf]

namespace Chart
include hj hk in
set_option maxHeartbeats 900000 in
lemma first_block (D : ActDataV u) (g : pGrid u u.D → Gate) (i : pGrid u u.D) :
    Op.inflate (hpFst (B:=HFin k)) (twistV (K:=D.K) u u.D j g) *
      C.ringMap D.K (mask (D:=D.script) (fibre (fun _ z => z.1.1) i)) =
      Op.gate (g i) * C.ringMap D.K (mask (D:=D.script) (fibre (fun _ z => z.1.1) i)) := by
  let G : Family (fun r => CoordV u u.D (x r) × Fin (y r)) D.K := fun r =>
    project (fibre (fun r (z : CoordV u u.D (x r) × Fin (y r)) => z.1.1) i r)
  refine OpAlg.op_eq_of_pay (OpExt.mul_pay C.tok C.fin C.dec (first_twist_pay hj hk D.K g) (C.raw_pay G))
    (OpExt.mul_pay C.tok C.fin C.dec (OpExt.gate_pay C.tok C.dec (g i)) (C.raw_pay G)) ?_
  refine Eventually.of_forall fun r => ?_
  ext a b
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul]
  by_cases e : a.1.1 = i
  · rw [e]
  · by_cases e' : a = b
    · subst b; simp [G,project,Matrix.diagonal_apply,fibre_iff,e]
    · simp [G,project,Matrix.diagonal_apply,e']

include hj hk in
set_option maxHeartbeats 900000 in
lemma first_bend (p : HP D.S (ProdObj (HCoordV u u.D j) (HFin k))) (g : pGrid u u.D → Gate) :
    Op.inflate (hpSub p hpFst) (twistV (K:=D.K) u u.D j g) =
      (C.slices (D:=D.script) p (fun _ z => z.1.1)).bend g := by
  rw [OpAlg.inflate_subport]
  refine (C.slices (D:=D.script) p (fun _ z => z.1.1)).bend_eq g
    (a:=Op.inflate p (Op.inflate hpFst (twistV (K:=D.K) u u.D j g))) ?_
  intro i
  change Op.inflate p (Op.inflate hpFst (twistV (K:=D.K) u u.D j g)) *
    Op.inflate p (C.ringMap D.K (mask (D:=D.script) (fibre (fun _ z => z.1.1) i))) =
    Op.gate (g i)*Op.inflate p (C.ringMap D.K (mask (D:=D.script) (fibre (fun _ z => z.1.1) i)))
  erw [← OpAlg.inflate_mul,first_block hj hk C D g i,OpAlg.inflate_mul,OpAlg.inflate_gate]
end Chart
end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Paint

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
open NSA.GermKit ShelfModel Growth Classical NumberField Filter Paint
variable {u : ParamV} {D : ActDataV u}

lemma window_loc {x y : ℕ} {M : Matrix (CoordV u u.D x × Fin y) (CoordV u u.D x × Fin y) D.K}
    (hg : FormalGoodV D.arena u.D x y M)
    (hy : (y:ℝ) ≤ formalTauV u x) (i j : Fin (rowsV u)) :
    LocalizesV D.arena (fun z => z.1.1) 0 (fluxV u) (formalTauV u x)
      (radiusV u) (window i * M * window j) := by
  intro v
  obtain ⟨a,b,r,h,g,A,k,e⟩ := hg.loc hy v
  refine ⟨a,b,r,h,g,window i * A * window j,
    (Nat.cast_le.mpr ((Matrix.rank_mul_le_left ..).trans (Matrix.rank_mul_le_right ..))).trans k,?_⟩
  intro p q
  have h := e p q
  simp only [window,Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hp : Buckets.bucketStd (rowsV u) y p.2 = i
  · by_cases hq : Buckets.bucketStd (rowsV u) y q.2 = j
    · simp only [if_pos hp,if_pos hq,one_mul,mul_one]; exact h
    · simp only [if_neg hq,mul_zero,map_zero,ite_self,sub_zero,norm_zero,Real.exp_nonneg]
  · simp only [if_neg hp,zero_mul,map_zero,ite_self,sub_zero,norm_zero,Real.exp_nonneg]

set_option maxRecDepth 64000 in
lemma tau_boundV {s : ℝ} (hs : 0 < s) (i : Fin (pCap u)) {n x : ℕ}
    (hx : (n:ℝ) * pJScale u s (some i) ≤ x) :
    (n:ℝ) * (s * u.L ^ 3000) ≤ formalTauV u x := by
  change (n:ℝ) * (s * u.P ^ Param.C / (u.D:ℝ)^2) ≤ x at hx
  unfold formalTauV
  generalize Param.C = c at *
  have hp := pow_P_posV u c
  have hd : 0 < (u.D:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl := L_pos u
  have ha := (pow_pos hl 3000).le
  generalize u.P ^ c = p at *
  generalize (u.D:ℝ) = d at *
  generalize u.L ^ 3000 = a at *
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hx
  rw [le_div_iff₀ hp]
  convert mul_le_mul_of_nonneg_right hx ha using 1 <;> ring

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Projection
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
open NSA.GermKit ShelfModel Growth Classical NumberField Filter Paint Projection
variable {u : ParamV} {D : ActDataV u}

private abbrev Pixels (D : ActDataV u) := D.View → pGrid u u.D → pGrid u u.D
private abbrev Pt (u : ParamV) (x y : ℕ) := CoordV u u.D x × Fin y

private def CellOff {x y : ℕ} (A : Matrix (Pt u x y) (Pt u x y) D.K)
    (Q : D.K) (a b : Pixels D) : Prop :=
  ∀ v : D.View, ∃ M : Matrix (Pt u x y) (Pt u x y) ℂ,
    (M.rank:ℝ) ≤ fluxV u * Fintype.card (Pt u x y) ∧
    ∀ i r, ‖(@ite ℂ (b v i.1.1=a v r.1.1) (propDecidable _) 0 (v.embedding (A i r))) -
      v.embedding Q*M i r‖ ≤ 1

private lemma cell_finite {x y : ℕ} {M : Matrix (Pt u x y) (Pt u x y) D.K}
    {τ : ℝ} (hg : LocalizesV D.arena (fun z => z.1.1) 0 (fluxV u) τ (radiusV u) M)
    (Q V : D.K) (hq : ∀ v : D.View, v.embedding Q ≠ 0)
    (hv : ∀ v : D.View, ‖v.embedding V‖ ≤ Real.exp τ) :
    ∃ a b : Pixels D, NearbyV D a 0 (radiusV u) ∧ NearbyV D b 0 (radiusV u) ∧
      CellOff (D:=D) (diag V*M) Q a b := by
  choose a b _ ha hb N hN he using fun v : D.View => hg v.embedding
  refine ⟨a,b,fun v i => ?_,fun v i => ?_,fun v => ?_⟩
  · rw [AddSubgroup.coe_zero,add_zero]
    exact ha v i
  · rw [AddSubgroup.coe_zero]
    exact hb v i
  · refine scale_off (I:=Pt u x y) (ε:=fluxV u) (M:=N v) (hq v) (hv v) (fun i r => v.embedding (M i r))
      (fun i r => b v i.1.1=a v r.1.1) (fun i r => v.embedding ((diag V*M: Matrix (Pt u x y) (Pt u x y) D.K) i r))
      (fun i r => by
        letI : DecidableEq (Pt u x y) := fun i r => propDecidable (i=r)
        rw [diag,Matrix.diagonal_mul,map_mul]) (hN v) ?_
    intro i r
    have hi := he v i r
    by_cases h: b v i.1.1=a v r.1.1
    · rw [ite_eq_left h] at hi ⊢; exact hi
    · rw [ite_eq_right h] at hi ⊢; exact hi

local instance locCoord (u : ParamV) (k : Hy ℕ) : HIdx (HCoordV u u.D k) := coordIdx u u.D k
local instance locBoth (u : ParamV) (j k : Hy ℕ) :
    HIdx (ProdObj (HCoordV u u.D j) (HFin k)) := hidxProd (coordIdx u u.D j) (hidxHFin k)

variable {S : SquareFull D.script} {t : TapeFull S} [t.Register]
    {n : ℕ} {w : ℝ} (c : Canvas t n w) {l : ShelfModel.Stage}
    {j k : Hy ℕ} {x y : Sample → ℕ} (p : HP D.S (ProdObj (HCoordV u u.D j) (HFin k)))
    (C : Chart (ProdObj (HCoordV u u.D j) (HFin k)) l (fun r => CoordV u u.D (x r) × Fin (y r)))

set_option maxHeartbeats 1000000 in
lemma localized_cellV {δ : ℝ} (Q : Chart.Denominator c l) (V : ScaleData D.script c.q (w-δ) l)
    (M : Chart.Family (fun r => CoordV u u.D (x r) × Fin (y r)) D.K)
    {z : Sample → ℝ}
    (hg : ∀ᶠ r in base l, 0 < x r ∧ 0 < y r ∧ Entry (Real.exp (z r)) (M r) ∧
      LocalizesV D.arena (fun a => a.1.1) 0 (fluxV u) (formalTauV u (x r)) (radiusV u) (M r) ∧
      V.z r+z r ≤ Q.y r ∧ V.z r ≤ formalTauV u (x r)) :
    c.LocalizedV (C.slices (D:=D.script) p (fun _ a => a.1.1))
      (scriptPow D.script c.q (w-δ)*C.lift (D:=D.script) p M) 0 (fluxV u) (radiusV u) := by
  let X : Chart.Family (fun r => CoordV u u.D (x r) × Fin (y r)) D.K :=
    fun r => diag (V.V r)*M r
  let h (r:Sample) (z:Pixels D × Pixels D) : Prop :=
    NearbyV D z.1 0 (radiusV u) ∧ NearbyV D z.2 0 (radiusV u) ∧ CellOff (D:=D) (X r) (Q.Q r) z.1 z.2
  have hgood : ∀ᶠ r in base l, ∃ z, h r z := by
    filter_upwards [hg] with r hr
    have hq (v:D.View) : v.embedding (Q.Q r) ≠ 0 :=
      norm_pos_iff.mp ((Real.exp_pos _).trans_eq (Q.norm r v).symm)
    obtain ⟨a,b,ha,hb,ho⟩ := cell_finite hr.2.2.2.1 (Q.Q r) (V.V r) hq
      (fun v => (V.norm r v).trans_le (Real.exp_le_exp.mpr hr.2.2.2.2.2))
    exact ⟨(a,b),ha,hb,ho⟩
  obtain ⟨⟨a,b⟩,hab⟩ := standard_choice hgood
  obtain ⟨r,hr⟩ := hab.exists
  refine ⟨a,b,hr.1,hr.2.1,?_⟩
  have e : scriptPow D.script c.q (w-δ)*C.lift (D:=D.script) p M =
      C.lift (D:=D.script) p X := by
    have hs : scriptPow D.script c.q (w-δ) =
        C.lift (D:=D.script) p (fun r => diag (V.V r)) := by
      change Op.scalar (Op.qScalar D.n c.q (w-δ))=_
      rw [V.eq]
      exact (C.lift_diag (D:=D.script) p V.V).symm
    rw [hs,← map_mul]; rfl
  rw [e]
  refine C.sharp (D:=D.script) p (fun _ a => a.1.1) c Q _ ?_
  filter_upwards [hg,hab,V.int] with r hr hb hi
  haveI : NeZero (x r) := ⟨hr.1.ne'⟩
  haveI : NeZero (y r) := ⟨hr.2.1.ne'⟩
  exact ⟨inferInstance,scale_entry hi (V.norm r) hr.2.2.2.2.1 hr.2.2.1,hb.2.2⟩

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
open NSA.GermKit ShelfModel Growth Classical NumberField Filter Paint Projection
local instance locFin (k : Hy ℕ) : HIdx (HFin k) := hidxHFin k
local instance locCoordA (u : ParamV) (k : Hy ℕ) : HIdx (HCoordV u u.D k) := coordIdx u u.D k
local instance locBothA (u : ParamV) (j k : Hy ℕ) :
    HIdx (ProdObj (HCoordV u u.D j) (HFin k)) := hidxProd (coordIdx u u.D j) (hidxHFin k)

variable {u : ParamV} {D : ActDataV u} {S : SquareFull D.script} {t : TapeFull S} [t.Register]
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s))

private lemma width_ineq {a : ℝ} (hs : 0 < s) (ha : 2 ≤ a) (b e f : ℕ)
    (hb : 2 + b = e) (h : e ≤ f) (hpos : b ≠ 0) :
    2 * (s*a^2) ≤ s*a^e ∧ s*a^e ≤ s * a ^ f := by
  have h1 : 1 ≤ a := le_trans one_le_two ha
  have hx : 2 ≤ a ^ b := ha.trans (le_self_pow₀ h1 hpos)
  refine ⟨?_,mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 h) hs.le⟩
  rw [← hb,pow_add,← mul_assoc s,mul_comm 2]
  exact mul_le_mul_of_nonneg_left hx (mul_nonneg hs.le (sq_nonneg _))

lemma width_tauV (u : ParamV) (hs : 0 < s) :
    2 * (s*u.L^2) ≤ widthV u s ∧ widthV u s ≤ s * u.L ^ 3000 :=
  width_ineq hs (by linarith only [large_LV u] : 2 ≤ u.L) 1998 2000 3000 rfl (by decide) (by decide)

private lemma charge_under {m a d w : ℝ} (h : m ≤ a) (k : a < d ∧ d < w) :
    m ≤ d := h.trans k.1.le

lemma cell_window {E : Script} {l : ShelfModel.Stage} {nv : Sample → ℕ} (hn : E.n = germ l nv)
    {z y : Sample → ℝ} {w δ a : ℝ} (hz : HasSt (germ l z/hnatToReal E.n) (w-δ))
    (hy : HasSt (germ l y/hnatToReal E.n) w) (ha : 0 ≤ a) (hd : a < δ) :
    (∀ᶠ r in base l, z r + nv r * a < y r) ∧ (∀ᶠ r in base l, z r < nv r * w) := by
  refine ⟨?_,ratio_lt (D:=E) hz (has_ratio (D:=E) hn w) (sub_lt_self _ (ha.trans_lt hd))⟩
  refine ratio_lt (D:=E) (a:=w-δ+a) ?_ hy (by linarith only [hd])
  rw [← germ_add,add_div]
  exact HasSt.add hz (has_ratio (D:=E) hn _)

private lemma sub_open_aux {a d w : ℝ} (h : a < d ∧ d < w) :
    0 < w - d := sub_pos.mpr h.2

private lemma tau_bounds_aux {n b w v y τ z : ℝ}
    (hw : 2 * b ≤ w ∧ w ≤ v) (hn : 0 ≤ n)
    (hy : y ≤ 2 * (n * b)) (hz : z < n * w) (ht : n * v ≤ τ) :
    y ≤ τ ∧ z ≤ τ := by
  have hu := (mul_le_mul_of_nonneg_left hw.2 hn).trans ht
  refine ⟨hy.trans ?_,hz.le.trans hu⟩
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hw.1 hn).trans hu

set_option maxRecDepth 64000 in
set_option maxHeartbeats 2200000 in
lemma data_cellV (J : ArchKitV D.arena) (hs : 0 < s) (q : Fin (pCap u))
    {a : ℝ} (ha : 0 < a) (ea : a = pJScale u s (some q))
    (p : HP D.S (ProdObj (HCoordV u u.D (dyLen D.n a)) (ProbeV u D.n s)))
    (axis : Fin u.dim) (g : pGrid u u.D → Gate) {i j : Fin (rowsV u)} (h : i ≤ j)
    {δ : ℝ} (hδ : flowLimitV u s i j < δ ∧ δ < widthV u s) :
    ∃ (L : Slices D.script (pGrid u u.D)) (f : D.script.R),
      Op.inflate (hpSub p hpSnd) (opBlockExact (K:=D.K) (G:=Gate) (Buckets.bucket (rowsV u) (pK u D.n s)) i) *
        Op.inflate p (J.formalTest u.D (dyLen D.n a) (pK u D.n s) axis g) *
        Op.inflate (hpSub p hpSnd) (opBlockExact (Buckets.bucket (rowsV u) (pK u D.n s)) j) = L.twist g f ∧
      f.Good D.n ∧ f.Pure ∧ f.cost D.n ≤ δ ∧
      c.LocalizedV L (scriptPow D.script c.q (widthV u s - δ)*f) 0 (fluxV u) (radiusV u) := by
  have hb : 0 < s * u.L^2 := mul_pos hs (pow_pos (L_pos u) _)
  obtain ⟨l,nv,hn,_,⟨Q⟩,⟨V⟩⟩ := common_chart c u u.D a (widthV u s - δ) (sub_open_aux hδ)
  have hnD : D.n = germ l nv := hn
  let xs (i : Sample) := upDy ((nv i:ℝ)*a)
  let ys (i : Sample) := upDy ((nv i:ℝ)*(s*u.L^2))
  have hj : dyLen D.n a = germ l xs := by rw [hnD,dyLen,hyMap_germ]
  have hk : pK u D.n s = germ l ys := by rw [hnD,pK,dyLen,hyMap_germ]
  have C := chart_of_token (formal_tok u u.D hj hk)
  have ht := coord_tok u u.D hj
  have eq := window_product ht hk C (K:=D.K) (fun r => J.formal u.D (xs r) (ys r) axis) i j
  have hg := formal_eventually (D:=D.script) hn J ha axis
  have h0 := flowLimit_nonnegV (u:=u) hs h
  let M : Chart.Family (fun r => CoordV u u.D (xs r) × Fin (ys r)) D.K :=
    fun r => window i * J.formal u.D (xs r) (ys r) axis * window j
  let z := fun r => (nv r:ℝ) * flowLimitV u s i j
  have he : ∀ᶠ r in base l, Entry (Real.exp (z r)) (M r) := by
    filter_upwards [hg,dyadic_large (D:=D.script) hn ha,dyadic_large (D:=D.script) hn hb] with r g x y
    have hx : 0 < (nv r:ℝ) := pos_of_mul_pos_left (zero_lt_one.trans_le x.1) ha.le
    have ex : (xs r:ℝ) ≤ 2 * (nv r * pJScale u s (some q)) := by rw [← ea]; exact x.2.2
    exact window_entryV hs q hx ex y.2.2 (g (ys r)) i j
  have tt := C.lift_entry (D:=D.script) (x:=M) (z:=z) p h0
    (.of_forall fun r => mul_nonneg (Nat.cast_nonneg _) h0) (has_ratio (D:=D.script) hn _) he
  let L := C.slices (D:=D.script) p (fun _ z => z.1.1)
  let f := C.lift (D:=D.script) p M
  refine ⟨L,f,?_,tt.1,C.lift_pure (D:=D.script) p M,charge_under tt.2 hδ,?_⟩
  · rw [formal_cell_eq J p axis g (pure_opBlockExact ..) (pure_opBlockExact ..),
      Chart.first_bend (D:=D) hj hk C p g⁻¹,Chart.first_bend (D:=D) hj hk C p g]
    have raw :
        Op.inflate (hpSub p hpSnd) (opBlockExact (K:=D.K) (G:=Gate) (Buckets.bucket (rowsV u) (pK u D.n s)) i) *
        Op.inflate p (J.formalOp u.D (dyLen D.n a) (pK u D.n s) axis) *
        Op.inflate (hpSub p hpSnd) (opBlockExact (Buckets.bucket (rowsV u) (pK u D.n s)) j) = f := by
      rw [OpAlg.inflate_subport,OpAlg.inflate_subport,← OpAlg.inflate_mul,← OpAlg.inflate_mul,
        formal_raw J axis hj hk C,eq]
      rfl
    rw [raw]; rfl
  · have limits : (∀ᶠ r in base l, V.z r + nv r * flowLimitV u s i j < Q.y r) ∧
        (∀ᶠ r in base l, V.z r < nv r * widthV u s) := by
      generalize flowLimitV u s i j = a' at hδ h0 ⊢
      exact cell_window (E:=D.script) (δ:=δ) (w:=widthV u s) hn V.st Q.st h0 hδ.1
    refine c.localized_cellV (δ:=δ) p C Q V M (z:=z) ?_
    filter_upwards [hg,he,limits.1.and limits.2,dyadic_large (D:=D.script) hn ha,
      dyadic_large (D:=D.script) hn hb] with r g e hz x y
    have bounds : (ys r:ℝ) ≤ formalTauV u (xs r) ∧ V.z r ≤ formalTauV u (xs r) := by
      refine tau_bounds_aux (width_tauV u hs) (Nat.cast_nonneg (nv r)) y.2.2 hz.2
        (tau_boundV hs q ?_)
      rw [← ea]; exact x.2.1
    refine ⟨Nat.cast_pos.mp (zero_lt_one.trans_le (x.1.trans x.2.1)),
      Nat.cast_pos.mp (zero_lt_one.trans_le (y.1.trans y.2.1)),e,window_loc (g (ys r)) bounds.1 i j,
      And.imp le_of_lt (fun _ => bounds.2) hz⟩

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Conjectures.Bsd.ShaAvSfRestV1.ArchAct

set_option maxRecDepth 16000 in
set_option maxHeartbeats 900000 in
private lemma foil_prob_aux (k l : ℕ) (hk : 397 + 3 + l = k) {a m r x d : ℝ} (ha : 1e100 ≤ a)
    (hm : m ≤ a) (hr : r ≤ a) (hx : x ≤ a) (hd : a^k ≤ d)
    (h₁ : 0 ≤ m) (h₂ : 0 ≤ r) (h₃ : 0 ≤ x) :
    18 * m * r * (x * (1/a^k) + 3/d) ≤ 1/a^l := by
  have h : 1 ≤ a := le_trans (by norm_num) ha
  have hp : 0 < a := zero_lt_one.trans_le h
  have hd' := lt_of_lt_of_le (pow_pos hp _) hd
  have he : 72 ≤ a^397 := le_trans (le_trans (by norm_num) ha) (le_self_pow₀ h (by decide))
  have h20 : 0 < a^k := by positivity
  have h18 : 18 * m * r ≤ 18 * a * a :=
    mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hr h₂ (by positivity)
  calc
    _ ≤ 18 * a * a * (a * (1/a^k) + 3/a^k) := by
      refine mul_le_mul h18 (add_le_add (mul_le_mul_of_nonneg_right hx
        (one_div_nonneg.mpr h20.le)) (div_le_div_of_nonneg_left (by norm_num) h20 hd)) ?_ (by positivity)
      exact add_nonneg (mul_nonneg h₃ (one_div_nonneg.mpr h20.le)) (div_nonneg (by norm_num) hd'.le)
    _ ≤ 18 * a * a * (a * (1/a^k) + (3*a)/a^k) := by
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num) h) h20.le)) (by positivity)
    _ = 72 * a^3 / a^k := by ring
    _ ≤ a^397 * a^3 / a^k := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) h20.le
    _ = _ := by rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add,hk,one_mul]

set_option maxRecDepth 10000 in
private lemma foil_grain_aux {a x y r : ℝ} (ha : 1e100 ≤ a) (hr : 0 ≤ r)
    (h : r ≤ 1/a^1600) (hx : x ≤ 1) (hy : y ≤ a^2) (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    √(8*(x*(y*√√r))) ≤ 1/a^160 := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have ht : √√r ≤ 1/a^400 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    simpa only [div_pow, one_pow, ← pow_mul] using h
  have he : 8 ≤ a^78 :=
    le_trans (le_trans (by norm_num) ha) (le_self_pow₀ (le_trans (by norm_num) ha) (by decide))
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ a^78 * (1 * (a^2 * (1/a^400))) := by gcongr
    _ = _ := by field_simp

lemma foil_scale (u : ParamV) (n : ℕ) : u.P ^ (n * Param.A) = (u.P ^ Param.A) ^ n := by
  rw [Nat.mul_comm,pow_mul]

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1000000 in
lemma foil_fractureV (u : ParamV) :
    fractureV u u.D u.X (radiusV u) ≤ fluxV u := by
  have hp := L_pos u
  have he : u.L = u.h * 100 := rfl
  have hh : 1 ≤ u.h := by linarith only [large_LV u,he]
  have ha : (√u.h)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hh)
  have hb : 100*(2*u.h) ≤ u.L ^ 2 := by
    have h : 2 ≤ u.L := by linarith only [large_LV u]
    nlinarith
  have hl : u.L ≤ u.P ^ Param.A := L_le_power_P u (by decide)
  have hx : u.X ≤ u.P := by simpa using param_X_pow_le_P u (m:=1) (by decide)
  have hx' := hx.trans (le_self_pow₀ (ShaAvActivationPrimer.one_le_P u) (by decide : Param.A ≠ 0))
  have hD : (u.P ^ Param.A) ^ 2000 ≤ (u.D:ℝ) := by
    rw [← foil_scale,grid_eq_powV]
    exact pow_le_pow_right₀ (ShaAvActivationPrimer.one_le_P u) (by decide)
  have hK := (large_LV u).trans hl
  have hb' := hb.trans (pow_le_pow_left₀ hp.le hl 2)
  have hr : 0 < (u.D:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hx0 := param_X_pos_V u
  have ht := param_h_pos u.base
  unfold fractureV radiusV fluxV grainV
  rw [foil_scale,foil_scale]
  refine foil_grain_aux hK (by positivity) ?_ ha hb' (by positivity) (by positivity)
  exact foil_prob_aux 2000 1600 rfl hK ((dim_le_LV u).trans hl) ((R_le_XV u).trans hx') hx' hD
    (by positivity) (by positivity) hx0.le

private lemma foil_sum_aux {a r b : ℝ} (ha : 1e100 ≤ a)
    (hr : 0 ≤ r) (hr' : r ≤ 2*a^45) (hb : 0 ≤ b) (hc : b * (2*(b+1)) ≤ 1e100) :
    √(b*(2*(b*(r*(r*(1/a^160+1/a^160+1/a^160)))+1/a^44))) ≤ 1/a^20 := by
  have h : 1 ≤ a := le_trans (by norm_num) ha
  have hp : 0 < a := zero_lt_one.trans_le h
  have he : 12 ≤ a^26 := le_trans (le_trans (by norm_num) ha) (le_self_pow₀ h (by decide))
  have he' : b * (2*(b+1)) ≤ a^4 := (hc.trans ha).trans (le_self_pow₀ h (by decide))
  have hm : r*(r*(1/a^160+1/a^160+1/a^160)) ≤ 1/a^44 := by
    calc
      _ ≤ (2*a^45)*((2*a^45)*(1/a^160+1/a^160+1/a^160)) := by gcongr
      _ = 12*a^90/a^160 := by ring
      _ ≤ a^26*a^90/a^160 := by gcongr
      _ = _ := by field_simp
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ b*(2*(b*(1/a^44)+1/a^44)) := by gcongr
    _ = b*(2*(b+1)) / a^44 := by ring
    _ ≤ a^4 / a^44 := by gcongr
    _ = _ := by field_simp

lemma foil_sumV (u : ParamV) :
    √((r0 - -r0)*(2*((r0 - -r0)*((rowsV u:ℝ)*((rowsV u:ℝ)*(fluxV u+fluxV u+fluxV u)))+
      blurV u))) ≤ tolV u := by
  have hr := (rows_boundsV u).2
  rw [foil_scale] at hr
  unfold fluxV blurV tolV
  simp only [foil_scale]
  exact foil_sum_aux ((large_LV u).trans (L_le_power_P u (by decide))) (by positivity) hr
    (by norm_num [r0,Mesh.C0]) (by norm_num [r0,Mesh.C0])

set_option maxRecDepth 10000 in
set_option maxHeartbeats 500000 in
lemma span_paymentV {u : ParamV} {s : ℝ} (hs : 0 < s) :
    fundV u s * (4 * bevelV u) ≤ widthV u s / cellsV u := by
  have hL := L_pos u
  have hc := (cells_boundsV u).2
  have hr : 0 < (rowsV u:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hk : 0 < (cellsV u:ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (rows_ltV u))
  have h : 16*C0 ≤ u.L ^ 1926 :=
    (show 16*C0 ≤ u.L by unfold C0; linarith only [large_LV u]).trans
      (le_self_pow₀ (one_le_L u) (by decide))
  rw [le_div_iff₀ hk]
  apply le_trans (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (fund_posV u hs).le (mul_nonneg (by norm_num) (bevel_posV u).le)))
  unfold fundV bevelV widthV
  generalize u.L = a at *
  generalize (rowsV u:ℝ) = r at *
  calc
    _ = (s*a^74)*(16*C0) := by field_simp; ring
    _ ≤ (s*a^74)*a^1926 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end Conjectures.Bsd.ShaAvActivationPrimer.Arch
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
open NSA.GermKit ShelfModel Growth Classical NumberField Filter Paint Projection
open Stage.Obj
open Conjectures.Bsd.ShaAccessExact.SceneVExact (warpIso cut_warp_of_bijective)
open Conjectures.Bsd.ShaAvActivationPrimer.Mesh (tilt_large tilt_nonpos tilt_strictAnti)
local instance helpFin (k : Hy ℕ) : HIdx (HFin k) := hidxHFin k
local instance helpCoord (u : ParamV) (k : Hy ℕ) : HIdx (HCoordV u u.D k) := coordIdx u u.D k
local instance helpBoth (u : ParamV) (j k : Hy ℕ) :
    HIdx (ProdObj (HCoordV u u.D j) (HFin k)) := hidxProd (coordIdx u u.D j) (hidxHFin k)

variable {u : ParamV} {D : ActDataV u} {S : SquareFull D.script} {t : TapeFull S}
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s))

lemma taper_paymentV (hs : 0 < s) {a b x y : ℝ} {p q : ℕ}
    (ha : a = C0 - p * bevelV u) (hb : b = C0 - q * bevelV u)
    (hx : x ≤ a) (hy : b ≤ y + bevelV u) (h : blurV u ≤ x-y) :
    b ≤ a ∧ p ≤ q ∧ fundV u s * (2*(x-y)) ≤ c.span (q-p) := by
  have h₁ : 2 * bevelV u ≤ blurV u := by
    have e : bevelV u ≤ r0 / rowsV u :=
      div_le_div_of_nonneg_right (by norm_num [C0,r0,Mesh.C0]) (by positivity)
    linarith only [e,row_blurV u]
  have h₂ : b ≤ a := by linarith only [hx,hy,h,h₁,bevel_posV u]
  have hpq : p ≤ q := by
    rw [ha,hb,sub_le_sub_iff_left,mul_le_mul_iff_of_pos_right (bevel_posV u)] at h₂
    exact_mod_cast h₂
  have hpx : 2*(x-y) ≤ (↑(q-p) : ℝ) * (4 * bevelV u) := by
    rw [Nat.cast_sub hpq]
    linarith only [ha,hb,hx,hy,h,h₁]
  refine ⟨h₂,hpq,(mul_le_mul_of_nonneg_left hpx (fund_posV _ hs).le).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (span_paymentV hs) (by positivity)

variable [Fact t.Valid] [FlagTheory.{1}] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    (J : ArchKitV D.arena) {M : Type} (l : LayoutV u M) (W : WorkshopV D s)
    (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim)

include W in
set_option maxHeartbeats 1200000 in
lemma indexed_cellV {j k : Fin (rowsV u)} (h : j ≤ k)
    {δ : ℝ} (hδ : flowLimitV u s j k < δ ∧ δ < widthV u s)
    (b : pIndex u) (he : b = some i)
    (p : HP D.S (ProdObj (HCoordV u u.D (pJ u D.n s b)) (ProbeV u D.n s)))
    (g : pGrid u u.D → Gate) :
    ∃ (L : Slices D.script (pGrid u u.D)) (f : D.script.R),
      Op.inflate (hpSub p hpSnd) (opBlockExact (K:=D.K) (G:=Gate) (Buckets.bucket (rowsV u) (pK u D.n s)) j) *
        Op.inflate p (J.formalTest u.D (pJ u D.n s b) (pK u D.n s) axis g) *
        Op.inflate (hpSub p hpSnd) (opBlockExact (Buckets.bucket (rowsV u) (pK u D.n s)) k) = L.twist g f ∧
      f.Good D.n ∧ f.Pure ∧ f.cost D.n ≤ δ ∧
      c.LocalizedV L (scriptPow D.script c.q (widthV u s - δ)*f) 0 (fluxV u) (radiusV u) := by
  exact c.data_cellV J W.pos i (jScale_posV W.pos b) (congrArg (pJScale u s) he) p axis g h hδ

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1400000 in
lemma cell_descriptionV {j k : Fin (rowsV u)} (h : j ≤ k)
    {δ : ℝ} (hδ : flowLimitV u s j k < δ ∧ δ < widthV u s) :
    ∃ (L : Slices D.script (pGrid u u.D)) (f : D.script.R),
      opBlockExact (W.label (rowsV u)) j * W.testO J l i β axis * opBlockExact (W.label (rowsV u)) k =
        L.twist (gatesV D.arena l (pLvl_dvd u (some i)) β) f ∧
      f.Good D.n ∧ f.Pure ∧ f.cost D.n ≤ δ ∧
      c.LocalizedV L (scriptPow D.script c.q (widthV u s - δ)*f) 0 (fluxV u) (radiusV u) := by
  obtain ⟨L,f,e,r⟩ := c.indexed_cellV J W i axis h hδ (some i) rfl
    (W.both (some i)) (gatesV D.arena l (pLvl_dvd u (some i)) β)
  have hp : hpSub (W.both (some i)) hpSnd = W.probe := hpPair_snd_eq _ _ _
  erw [hp] at e
  refine ⟨L,f,?_,r⟩
  unfold WorkshopV.label
  rw [← block_inflate,← block_inflate]
  exact e

lemma flux_nonnegV (u : ParamV) : 0 ≤ fluxV u := by
  unfold fluxV
  generalize 160 * Param.A = n
  exact (inv_P_posV u n).le

lemma blur_strictV (u : ParamV) : 0 < blurV u := by
  unfold blurV
  generalize 44 * Param.A = n
  exact inv_P_posV u n

private lemma flow_pay_aux {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    c * (a - b + d) < c * (a - b + 2*d) :=
  mul_lt_mul_of_pos_left (by linarith only [hd]) hc

lemma flow_paymentV (hs : 0 < s) {j k : Fin (rowsV u)} (h : j ≤ k) (r : ℝ) :
    let x := r - halfV u k
    let y := r - blurV u - halfV u j
    blurV u ≤ x-y ∧ flowLimitV u s j k < fundV u s * (2*(x-y)) := by
  intro x y
  have e : 2*(x-y) = tilt _ j - tilt _ k + 2*blurV u := by
    simp only [x,y,halfV,fullV,Pi.smul_apply,smul_eq_mul]; ring
  constructor
  · linarith only [e,tilt_strictAnti.antitone h]
  · rw [flowLimitV,depthV,depthV,← mul_sub,← mul_add,e]
    unfold blurV
    generalize 44 * Param.A = n
    exact flow_pay_aux (fund_posV u hs) (inv_P_posV u n)

variable (hβ : ∀ x, |β x| ≤ u.r)
private lemma raise_fee {x y a z w : ℝ} (h : x ≤ y ∧ a < z) {q : ℝ} (e : z ≤ q) (f : q < w) :
    a < q ∧ q < w := ⟨lt_of_lt_of_le h.2 e,f⟩

include hm hβ

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1600000 in
lemma gap_pairV {j k : Fin (rowsV u)} (h : j ≤ k) (x y : ℝ)
    (payment : blurV u ≤ x-y ∧ flowLimitV u s j k < fundV u s * (2*(x-y))) :
    gap ((t.act (opBlockExact (W.label (rowsV u)) j * W.testO J l i β axis *
      opBlockExact (W.label (rowsV u)) k)).map (cut (c.foilV m l) x)) (cut (c.foilV m l) y) ≤
        fluxV u + fluxV u + fluxV u := by
  have hn := flux_nonnegV u
  have h0 := add_nonneg (add_nonneg hn hn) hn
  have hxy : y ≤ x := by
    apply sub_nonneg.mp
    refine le_trans ?_ payment.1
    unfold blurV
    generalize 44 * Param.A = n
    exact (inv_P_posV u n).le
  rcases le_or_gt y (-C0) with hy|hy
  · rw [InCap.cut_top' (c.cap_foilV l) hy,gap_of_le le_top]; exact h0
  rcases lt_or_ge C0 x with hx|hx
  · rw [InCap.cut_bot' (c.cap_foilV l) hx,Hom.map_bot,gap_of_le bot_le]; exact h0
  obtain ⟨a,p,ex,-,ha,hx',-⟩ := c.taper_cutV hm l (hy.trans_le hxy) hx
  obtain ⟨b,q,ey,hq,hb',-,hy'⟩ := c.taper_cutV hm l hy (hxy.trans hx)
  obtain ⟨hab,hpq,hc⟩ := c.taper_paymentV W.pos ha hb' hx' hy' payment.1
  have hd : c.span (q-p) < widthV u s := by
    refine lt_of_le_of_lt ?_ c.rows_span_ltV
    unfold span
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.sub_le _ _).trans hq))
      (div_nonneg c.wide.le (by positivity))
  obtain ⟨L,f,hf',hg,hp,hcost,loc⟩ := c.cell_descriptionV J l W i β axis h (δ:=c.span (q-p)) (raise_fee payment hc hd)
  let ptn := Photon.layoutPatternV D.arena l (pLvl_dvd u (some i)) β
  have bound : ∀ w, |(ptn.b w : ℝ)| ≤ u.X := by
    intro w
    change |(β (l.mark w):ℝ)| ≤ (u.r:ℝ)
    exact_mod_cast hβ _
  obtain ⟨rel,hsharp,hmatch⟩ := c.image_matchV hm L (bins_dvdV u) ptn bound loc
  erw [ptn.pos_zero] at hmatch
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := hmatch a b hab
  have hmt : c.MatchV L ptn.gate rel (cut (c.photoV m l) a) (cut (c.photoV m l) b) (fluxV u) :=
    ⟨U,V,hU,hU',hUV,hX.trans (foil_fractureV u),hY.trans (foil_fractureV u)⟩
  rw [hf',ex,ey]
  exact hmt.gap_taper (rows_leV u) hpq hq hg hp hcost hsharp

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1500000 in
lemma gap_cellV (j k : Fin (rowsV u)) (r : ℝ) :
    gap (((t.blockTiles (W.label (rowsV u))).cell (t.act (W.testO J l i β axis)) j k).map
      (cut (c.foilV m l) (r - halfV u k))) (cut (c.foilV m l) (r - blurV u - halfV u j)) ≤
      fluxV u + fluxV u + fluxV u := by
  letI : Fits D.script.S D.script.n := D.fits
  have ha := Paint.testO_autoV t J W l i β axis
  have heq : (t.blockTiles (W.label (rowsV u))).cell (t.act (W.testO J l i β axis)) j k =
      t.act (opBlockExact (W.label (rowsV u)) j * W.testO J l i β axis * opBlockExact (W.label (rowsV u)) k) := by
    rw [t.act_mul (OpAlg.Rat.mul (rat_opBlockExact ..) (OpAlg.Good.rat ha.good)) (rat_opBlockExact ..),
      t.act_mul (rat_opBlockExact ..) (OpAlg.Good.rat ha.good)]
    rfl
  rw [heq]
  have hn := flux_nonnegV u
  have h0 := add_nonneg (add_nonneg hn hn) hn
  rcases lt_or_ge k j with h|h
  · rw [testO_zeroV J W l i β axis k j h,t.act_zero,Hom.zero_map,gap_of_le bot_le]
    exact h0
  exact c.gap_pairV hm J l W i β axis hβ h _ _ (flow_paymentV W.pos h r)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1300000 in
lemma movement_foilV :
    movementV t J W l i β axis (c.foilV m l) (halfV u) ≤ tolV u := by
  let z := (blocksV t W).add (c.foilV m l) (halfV u)
  let f := t.act (W.testO J l i β axis)
  have cap : InCap (-r0) r0 z := by
    apply Blocks.mix_cap
    have hr : 2*C0 ≤ r0 := by norm_num [C0,r0,Mesh.C0]
    intro j
    refine ((c.cap_foilV l).shift _).mono ?_ ?_ <;>
      simp only [halfV,fullV,Pi.smul_apply,smul_eq_mul] <;>
      linarith only [hr,tilt_large j,tilt_nonpos j]
  have hg (r) : gap (cut (warp f z) r) (cut z (r-blurV u)) ≤
      rowsV u * ((rowsV u : ℝ) * (fluxV u + fluxV u + fluxV u)) := by
    dsimp only [f,z]
    rw [cut_warp_of_bijective _ _ (Paint.testO_autoV t J W l i β axis).bij,Blocks.cut_add,Blocks.cut_add]
    refine ((t.blockTiles (W.label (rowsV u))).gap_glue _ _ _).trans
      ((Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        c.gap_cellV hm J l W i β axis hβ j k r).trans ?_)
    simp [mul_add]
  have eql : len (warp f z) = len z :=
    (grade_len_push (X := F t.Cut) (Y := F t.Cut) (riso_embed (warpIso f)).toGrade z).trans
      (one_mul _)
  refine (dist_of_leakage (neg_le_self (by norm_num [r0,Mesh.C0])) (cap_warpV f cap) cap
    ((rate_F' _).trans t.total_cut) eql ?_ hg).trans (foil_sumV u)
  unfold blurV
  generalize 44 * Param.A = n
  exact (inv_P_posV u n).le

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Canvas
