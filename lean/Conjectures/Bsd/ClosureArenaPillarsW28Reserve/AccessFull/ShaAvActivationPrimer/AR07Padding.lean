import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR05Endpoints
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR06FormalTests
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV10bSpliceMotion
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU02PathToTransfer
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV09PrimerFromPrepared

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
   ShaAV/SF/Activation/Ledge and Pad. SPDX-License-Identifier: Apache-2.0 -/
noncomputable section
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.PriceFixed Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShaAvJetsComplete.ArchExt
open Conjectures.Bsd.ShaAvActivationPrimer Conjectures.Bsd.ShaWearFixed
open Conjectures.Bsd.ShaAvJetsComplete hiding pair
open Conjectures.Bsd.ShaAvJetsComplete.JetsW3
open Conjectures.Bsd.FsRebuildFixed.OpExt Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
open Conjectures.Bsd.ShowCurtain (tape_ht_nonneg)
open NSA Pas Stage.Obj MeasureTheory
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

local instance padNF {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance padGal {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance padIdx {u : ParamV} (a : ActDataV u) : HIdx a.S := a.idx
local instance padProbe (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (ProbeV u n s) := hidxProbe u n s
local instance padPort (u : ParamV) (n : Hy ℕ) (s : ℝ) :
    HIdx (ProdObj (PoolV u n s) (ProbeV u n s)) := hidxProd (hidxPool u n s) (hidxProbe u n s)
local instance padFin (m : Hy ℕ) : HIdx (HFin m) := hidxHFin m

namespace Landing
open NSA.GermKit ShelfModel

def binStd (N : ℕ) [NeZero N] (j k : ℕ) (i : Fin j) : Fin (N+1) :=
  (finSuccEquiv N).symm (Mesh.ledgeBin N k i)

def heights (N : ℕ) (i : Fin (N+1)) : ℝ := Mesh.ledge N (finSuccEquiv N i)

lemma heights_bin (N : ℕ) [NeZero N] (j k : ℕ) (i : Fin j) :
    heights N (binStd N j k i) = Mesh.ledge N (Mesh.ledgeBin N k i) := by
  rw [heights,binStd,Equiv.apply_symm_apply]

def arrow (N : ℕ) [NeZero N] (j k : Hy ℕ) : Arr (HFin j) (HFin (std (N+1))) := by
  classical
  let st := (support (germEquiv ℕ j)).joint (support (germEquiv ℕ k))
  let r := support_le (d := germEquiv ℕ j) (j := st) (ShelfModel.Stage.le_joint_left ..)
  let q := support_le (d := germEquiv ℕ k) (j := st) (ShelfModel.Stage.le_joint_right ..)
  have ha : (HFin j).token = g st (fun i => Fin (r.choose i)) := by
    rw [HFin,NSA.Obj.token_ofToken]
    exact congrArg (G.map Fin) r.choose_spec.symm
  have hb : (Arr (HFin j) (HFin (std (N+1)))).token =
      g st (fun i => Fin (r.choose i) → Fin (N+1)) := by
    rw [Arr,obj₂,NSA.Obj.token_ofToken,ha,Projection.hFin_token (N+1) st]; rfl
  exact fromPayload _ (pay st (fun i => binStd N (r.choose i) (q.choose i))) ((tok_pay ..).trans hb.symm)

lemma arrow_pay {N : ℕ} [NeZero N] {j k : Hy ℕ} {st : ShelfModel.Stage} {jv kv : Sample → ℕ}
    (hj : j = germ st jv) (hk : k = germ st kv) :
    payload (arrow N j k) = pay st (fun i => binStd N (jv i) (kv i)) := by
  let a := (support (germEquiv ℕ j)).joint (support (germEquiv ℕ k))
  let r := support_le (d := germEquiv ℕ j) (j := a) (ShelfModel.Stage.le_joint_left ..)
  let q := support_le (d := germEquiv ℕ k) (j := a) (ShelfModel.Stage.le_joint_right ..)
  have hr : germ a r.choose = j := (germEquiv ℕ).injective
    (by rw [germ, Equiv.apply_symm_apply]; exact r.choose_spec)
  have hq : germ a q.choose = k := (germEquiv ℕ).injective
    (by rw [germ, Equiv.apply_symm_apply]; exact q.choose_spec)
  unfold arrow
  dsimp only
  rw [Conjectures.Bsd.ShaAvJetsComplete.payload_fromPayload]
  exact Paint.pay_two (β := fun l _ => Fin l → Fin (N+1)) (hr.trans hj) (hq.trans hk) (binStd N)

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {S : SquareFull D.script} [FlagTheory.{1}] (t : TapeFull S) [v : Fact t.Valid]
    (N : ℕ) [NeZero N]

def bins : Arr D.S (HFin (std (N+1))) :=
  Buckets.arrComp (arrow N _ (pK u D.n s)) (hpGet W.fl)

def shelf : F t.Cut := (t.blocks (bins W N)).flag (heights N)

lemma shelf_cap : InCap (-C0) C0 (shelf W t N) :=
  (t.blocks (bins W N)).mix_cap fun i =>
    ⟨anchor_mono (Mesh.ledge_bounds N _).1,anchor_mono (Mesh.ledge_bounds N _).2⟩

lemma shelf_simple : Simple (shelf W t N) := (t.blocks (bins W N)).simple_flag _

lemma shelf_recipe (m : Meter (F t.Cut)) (I : Set ℕ) (r : ℝ) :
    t.Recipe m I (cut (shelf W t N) r) := by
  rw [shelf,Blocks.cut_flag]
  exact (t.blocks (bins W N)).mask_mem (basis_recipeV I)
    (fun _ => TapeFull.Recipe.proj (good_opBlockExact ..) (pure_opBlockExact ..)
      (opBlockExact_idem ..)) _

lemma shelf_fresh (r : ℝ) : t.Fresh W.probe (cut (shelf W t N) r) := by
  have h : hpOrth W.fl W.probe := hpOrth_sub_left
    (hpOrth_sub_left (WorkshopV_orth W) (PoolV.port u D.n s none)) (hpSub hpSnd hpSnd)
  rw [shelf,Blocks.cut_flag]
  refine (t.blocks (bins W N)).mask_mem (t.basis_fresh W.probe) ?_ _
  intro i
  change t.Fresh W.probe ((t.act (opBlockExact (bins W N) i)).range)
  rw [← Hom.map_top]
  exact TapeFull.Fresh.top.map (rat_opBlockExact ..)
    ⟨_,Projection.block_inflate W.fl (arrow N _ (pK u D.n s)) i⟩ (hpOrth_symm h)

lemma shelf_cheap (r : ℝ) : t.Cheap (cut (shelf W t N) r) := by
  have hc : IsBasisLattice {x | t.Cheap x} :=
    { top_mem := v.out.cheap_top
      bot_mem := v.out.cheap_bot
      infClosed := fun _ _ h k => Tp.cheap_inf' t v.out h k
      supClosed := fun _ _ h k => Tp.cheap_sup' t v.out h k }
  rw [shelf,Blocks.cut_flag]
  refine (t.blocks (bins W N)).mask_mem hc ?_ _
  intro i
  change t.Cheap ((t.act (opBlockExact (bins W N) i)).range)
  rw [← Hom.map_top]
  have h := v.out.small_map (good_opBlockExact (bins W N) i) v.out.cheap_top.1
  refine ⟨h,le_antisymm ?_ (tape_ht_nonneg t v.out h)⟩
  have k := TapeFull.ht_map_le (good_opBlockExact (bins W N) i) v.out.cheap_top.1
  rwa [cost_opBlockExact,v.out.cheap_top.2,zero_mul,add_zero] at k

end Landing
open Landing

namespace PreparedV
variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : SquareFull D.script} {t : TapeFull S} [v : Fact t.Valid]
    {m : Meter (F t.Cut)} {J : ArchKitV D.arena} {W : WorkshopV D s}
    {M : Type} {l : LayoutV u M} {N : ℕ} [NeZero N] {y z : F t.Cut}
    (p : PreparedV t m J W l N y z)
include p

def padded (_p : PreparedV t m J W l N y z) : F t.Cut := z ⊔ shelf W t N

lemma simple_padded : Simple p.padded := p.simple.sup (shelf_simple W t N)

lemma cap_padded : InCap (-C0) C0 p.padded :=
  ⟨p.cap.1.trans le_sup_left,sup_le p.cap.2 (shelf_cap W t N).2⟩

lemma recipe_padded : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧
    ∀ r, t.Recipe m I (cut p.padded r) := by
  obtain ⟨I,d,h⟩ := p.recipe_Z
  refine ⟨I,d,fun r => ?_⟩
  rw [padded,cut_sup']
  exact (h r).sup (shelf_recipe W t N m _ r)

lemma fresh_padded (r : ℝ) : t.Fresh W.probe (cut p.padded r) := by
  rw [padded,cut_sup']
  exact ((p.fresh_Z r).sub hpSnd).sup (shelf_fresh W t N r)

lemma close_padded (h : dist (shelf W t N) (anchor (-C0)) ≤ 1/u.L) :
    dist p.padded (clip y (-C0) C0) ≤ 1/u.L + fogV u := by
  have a := dist_sup_left_le z (shelf W t N) (anchor (-C0))
  rw [sup_eq_left.mpr p.cap.1] at a
  exact (dist_triangle ..).trans (add_le_add (a.trans h) p.close)

lemma height_padded (hm : t.Calibrated m) : spread t.ht p.padded ≤ s * u.L ^ 4 := by
  refine le_trans ?_ p.height
  refine integral_mono (p.simple_padded.integrable_layer v.out.cheap_bot.2)
    (p.simple.integrable_layer v.out.cheap_bot.2) ?_
  intro r
  change AR.layer t.ht p.padded r ≤ AR.layer t.ht z r
  unfold AR.layer
  rw [padded,cut_sup']
  have hz := (p.recipe_Z.choose_spec.2 r).small_ar hm
  have hs := shelf_cheap W t N r
  exact sub_le_sub ((le_add_of_nonneg_left
    (tape_ht_nonneg t v.out (Tp.small_inf' t v.out hz hs.1))).trans
    ((Tp.ht_submodular' t v.out hz hs.1).trans_eq (by rw [hs.2,add_zero]))) le_rfl

def padOffset (_p : PreparedV t m J W l N y z) := cadd _p.padded (W.offset t N)

lemma padOffset_eq :
    p.padOffset = cadd z (W.offset t N) ⊔ cadd (shelf W t N) (W.offset t N) := by
  let b := t.blocks (W.label N)
  have hz : b.Fits z := fun r => (t.blocks_split ..).mpr fun i =>
    ((p.fresh_Z r).sub hpSnd) (rat_opBlockExact ..) (pure_opBlockExact ..) (block_portV W i)
  have hs : b.Fits (shelf W t N) := fun r => (t.blocks_split ..).mpr fun i =>
    (shelf_fresh W t N r) (rat_opBlockExact ..) (pure_opBlockExact ..) (block_portV W i)
  rw [padOffset,padded,W.offset_eq_flag,← (hz.sup hs).add_eq_cadd,hz.add_sup hs,
    hz.add_eq_cadd,hs.add_eq_cadd]

lemma padOffset_le : p.padOffset ≤ shift (W.offset t N) C0 :=
  (cadd_mono p.cap_padded.2 le_rfl).trans_eq (anchor_cadd ..)

lemma padOffset_cap : InCap (-C0 + -Mesh.r0) C0 p.padOffset := by
  have h : InCap (-Mesh.r0) 0 (W.offset t N) := by
    rw [W.offset_eq_flag]
    exact (t.blocks (W.label N)).mix_cap fun i =>
      ⟨anchor_mono (Mesh.tilt_large i).le,anchor_mono (Mesh.tilt_nonpos i)⟩
  constructor
  · simpa only [padOffset,cadd_anchor,shift_anchor] using cadd_mono p.cap_padded.1 h.1
  · simpa only [padOffset,cadd_anchor,shift_anchor,add_zero] using cadd_mono p.cap_padded.2 h.2

end PreparedV
namespace PreparedV
open Conjectures.Bsd.ShaAccessExact.SceneVExact
  (warp unwarp warp_eq warp_unwarp unwarp_warp warp_shift warp_cadd cut_warp_of_bijective dist_warp)
open Conjectures.Bsd.ShaAvActivationPrimer.Arch.Landing

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : SquareFull D.script} {t : TapeFull S} [v : Fact t.Valid]
    {m : Meter (F t.Cut)} {J : ArchKitV D.arena} {W : WorkshopV D s}
    {M : Type} {l : LayoutV u M} {N : ℕ} [NeZero N] {y z : F t.Cut}
    (p : PreparedV t m J W l N y z) {Q X X' : D.script.R}

lemma warp_supV (Q : D.script.R) (x y : F t.Cut) :
    warp (t.act Q) (x ⊔ y) = warp (t.act Q) x ⊔ warp (t.act Q) y :=
  Conjectures.Bsd.ShaActivationUpper.warp_sup _ _ _

lemma gap_warpV (Q : D.script.R) (x y : F t.Cut) :
    gap (warp (t.act Q) x) (warp (t.act Q) y) = gap x y :=
  Conjectures.Bsd.ShaActivationUpper.gap_warp _ _ _

include p

lemma stable_cadd (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n)
    (off : ∀ r, t.Stable Q (cut (W.offset t N) r)) (a : ℝ) :
    t.Stable Q (cut (cadd z (W.offset t N)) a) := by
  have b : IsSublattice {U | t.Stable Q U} :=
    { supClosed := fun _ h _ k => Hom.Stable.sup h k
      infClosed := fun _ h _ k => Hom.Stable.inf h k }
  have ss : Simple (W.offset t N) := by rw [W.offset_eq_flag]; exact Blocks.simple_flag _ _
  exact (SimpleOn'.cadd ⟨p.simple,fun r => p.fresh_Z r hr hp hq⟩ ⟨ss,off⟩ b).mem a

lemma warp_side (h : SideV W Q)
    (off : ∀ r, t.Stable Q (cut (W.offset t N) r))
    (sh : ∀ r, t.Stable Q (cut (shelf W t N) r)) :
    warp (t.act Q) p.padOffset = p.padOffset := by
  rw [p.padOffset_eq, warp_supV, warp_cadd _ (shelf ..),
    warp_eq _ _ (p.stable_cadd h.plain.onPort h.plain.pure h.plain.rat off),
    warp_eq _ _ sh, warp_eq _ _ off]

lemma test_pad (i : Fin (pCap u)) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r)
    (axis : Fin u.dim)
    (off : warp (t.act (W.testO J l i β axis)) (W.offset t N) = W.offset t N)
    (sh : warp (t.act (W.testO J l i β axis)) (shelf W t N) = shelf W t N) :
    dist (warp (t.act (W.testO J l i β axis)) p.padOffset) p.padOffset ≤
      1 / u.P ^ (8 * Param.A) := by
  rw [p.padOffset_eq, warp_supV, warp_cadd _ (shelf ..), sh, off]
  exact (dist_sup_right_le ..).trans (p.testO i β hβ axis)

lemma send_total (hq : OnPort W.port Q) (hp : Q.Pure) (hr : Q.Rat D.n)
    (off : ∀ r, t.Stable Q (cut (W.offset t N) r))
    (rail : ∀ a, (t.act Q).map (cut (cadd (shelf W t N) (W.offset t N)) a) ≤
      cut (cadd (shelf W t N) (W.offset t N)) (a - Mesh.skid N)) (a : ℝ) :
    (t.act Q).map (cut p.padOffset a) ≤ cut p.padOffset (a - Mesh.skid N) := by
  rw [p.padOffset_eq,cut_sup',cut_sup',Hom.map_sup]
  refine sup_le_sup ?_ (rail a)
  exact le_trans (p.stable_cadd hq hp hr off a)
    ((isFil_cut _).anti (sub_le_self _ (Mesh.skid_nonneg N)))

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1000000 in
lemma step_overflow (h : Eligible D.n l.safe X) (h' : Eligible D.n l.safe X')
    (hr : Q.Rat D.n) (ox : warp (t.act X) (W.offset t N) = W.offset t N)
    (total : ∀ a, (t.act Q).map (cut p.padOffset a) ≤ cut p.padOffset (a - Mesh.skid N))
    (spill : ∀ a, (t.act (X' - Q*X)).map (cut (shift (W.offset t N) C0) a) ≤
      cut (cadd (shelf W t N) (W.offset t N)) (a - Mesh.skid N)) :
    gap (unwarp (t.act X) p.padOffset) (unwarp (t.act X') p.padOffset) ≤ Mesh.skid N := by
  let x := unwarp (t.act X) p.padOffset
  have le : x ≤ shift (W.offset t N) C0 := by
    have h0 : x ≤ unwarp (t.act X) (shift (W.offset t N) C0) :=
      Conjectures.Bsd.ShaActivationUpper.unwarp_mono (t.act X) p.padOffset_le
    rw [← ox, ← warp_shift, unwarp_warp] at h0
    exact h0
  suffices g : warp (t.act X') x ≤ shift p.padOffset (Mesh.skid N) by
    rw [← gap_warpV X', warp_unwarp, gap_eq_sup, sub_le_iff_le_add]
    exact (len_mono (sup_le g (le_shift _ (Mesh.skid_nonneg _)))).trans
      (by rw [len_shift, rate_F', t.total_cut]; simp [add_comm])
  refine le_iff_cut.mpr (fun a => ?_)
  letI : Fits D.script.S D.n := D.fits
  have f := OpAlg.Rat.mul hr h.rat
  have e := OpAlg.Rat.sub h'.rat f
  rw [cut_warp_of_bijective _ _ (t.act_eligible h'), cut_shift, ← sub_add_cancel X' (Q*X),
    t.act_add e f]
  apply Hom.add_map_le
  · refine ((Hom.map_mono _ (le_iff_cut.mp le a)).trans (spill a)).trans (le_iff_cut.mp ?_ _)
    rw [p.padOffset_eq]
    exact le_sup_right
  · rw [t.act_mul hr h.rat, Hom.mul_map, ← cut_warp_of_bijective _ _ (t.act_eligible h)]
    rw [show warp (t.act X) x = p.padOffset from warp_unwarp ..]
    exact total a

end PreparedV

namespace Landing

open Conjectures.Bsd.ShaAccessExact.SceneVExact (warp warp_eq)
open Conjectures.Bsd.ShaAvArenaV2.Growth

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)
    {S : SquareFull D.script} [FlagTheory.{1}] (t : TapeFull S) [v : Fact t.Valid]

lemma offset_cutsV {f : D.script.R} (hf : f.Rat D.n) (n : ℕ) [NeZero n]
    (hz : ∀ i j : Fin n, i < j →
      opBlockExact (W.label n) j * f * opBlockExact (W.label n) i = 0) :
    ∀ r, t.Stable f (cut (W.offset t n) r) := by
  letI : Fits D.script.S D.script.n := D.fits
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


lemma tri_cutsV {f : D.script.R} (hf : f.Rat D.n) (ht : TriV W f) (N : ℕ) [NeZero N] :
    ∀ r, t.Stable f (cut (W.offset t N) r) := by
  letI : Nonempty D.S := D.script.ne
  apply offset_cutsV W t hf
  intro i j hij
  have h0 : hnatToReal (0 : Hy ℕ) ≤ std (0 : ℝ) * hnatToReal (pK u D.n s) := by
    have he : hnatToReal (0 : Hy ℕ) = 0 := by
      rw [show (0 : Hy ℕ) = germ ShelfModel.Stage.first (fun _ => 0) from (germ_const _ 0).symm,
        hnatToReal,hyMap_germ]
      simp only [Nat.cast_zero,germ_const]
      rfl
    rw [he,show std (0:ℝ) = 0 from rfl,zero_mul]
  rw [mul_assoc]
  refine ProbeBlocks.off_band W.probe f j i h0 (fun x y g h => ?_) ?_
  · rw [add_zero]
    exact ht x y g h
  · intro n x y h hx hy
    rw [zero_mul,add_zero] at h
    have hxy : x ≤ y := by exact_mod_cast h
    have e := Mesh.bucketStd_mono (N := N) hxy
    rw [hx,hy] at e
    exact hij.not_ge e

lemma stable_shelf_port {B : NSA.Obj.{0}} [HIdx B] {q : HP D.S B} {f : D.script.R}
    (hf : f.Rat D.n) (hp : OnPort q f) (ho : hpOrth W.fl q)
    (N : ℕ) [NeZero N] : warp (t.act f) (shelf W t N) = shelf W t N := by
  letI : Nonempty D.S := D.script.ne
  apply warp_eq
  intro r
  rw [shelf,Blocks.cut_flag]
  have b : IsBasisLattice {U | t.Stable f U} :=
    { top_mem := Hom.Stable.top
      bot_mem := Hom.Stable.bot
      supClosed := fun _ _ h k => Hom.Stable.sup h k
      infClosed := fun _ _ h k => Hom.Stable.inf h k }
  refine (t.blocks (bins W N)).mask_mem b ?_ _
  intro i
  let E : D.script.R := opBlockExact (bins W N) i
  have ep : OnPort W.fl E := ⟨_,Projection.block_inflate W.fl (arrow N _ (pK u D.n s)) i⟩
  have e : Commute E f := JetsExt.onPort_commute ep (pure_opBlockExact ..) hp ho
  have rE : E.Rat D.n := rat_opBlockExact ..
  change (t.act f).map (t.act E).range ≤ (t.act E).range
  rw [← Hom.map_top,← Hom.mul_map,← t.act_mul hf rE,← e.eq,t.act_mul rE hf,Hom.mul_map]
  exact (t.act E).map_mono le_top

lemma test_shelfV {M : Type} (J : ArchKitV D.arena) (l : LayoutV u M)
    (i : Fin (pCap u)) (β : M → ℤ) (axis : Fin u.dim) (N : ℕ) [NeZero N] :
    warp (t.act (W.testO J l i β axis)) (shelf W t N) = shelf W t N := by
  letI : HIdx (ProdObj (StationV u D.n s (some i)) (ProbeV u D.n s)) := hidxBoth .. 
  exact stable_shelf_port W t (Paint.testO_autoV t J W l i β axis).rat
    ⟨_,rfl⟩ (WorkshopV_orth_fl_both W i) N

end Landing

private lemma path_absorb_aux (u : ParamV) (a b : ℕ) (ha : 1 ≤ b) :
    1 / u.P ^ (a+b) + 1 / u.P ^ (a+b) ≤ 1 / u.P ^ a := by
  have h := large_powerV u ha (a := 2) (by norm_num)
  rw [← add_div,pow_add,← div_div]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_one (pow_P_posV u b)).mpr (by linarith))
    (pow_P_posV u a).le

private lemma path_absorb (u : ParamV) :
    1 / u.P ^ (8 * Param.A) + 1 / u.P ^ (8 * Param.A) ≤ 1 / u.P ^ (7 * Param.A) := by
  rw [show 8 * Param.A = 7 * Param.A + Param.A by decide]
  exact path_absorb_aux u _ _ (by decide)

private lemma skid_absorb_aux (u : ParamV) (a b : ℕ) (ha : 1 ≤ b)
    {N : ℕ} (hn : u.P ^ (a+b) ≤ (N : ℝ)) : Mesh.skid N ≤ 1 / u.P ^ a := by
  have h := large_powerV u ha (a := 2 * Mesh.r0) (by norm_num [Mesh.r0,Mesh.C0])
  rw [Mesh.skid,← mul_div_assoc]
  refine (div_le_div_of_nonneg_left (by norm_num [Mesh.r0,Mesh.C0]) (pow_P_posV u _) hn).trans ?_
  rw [pow_add,← div_div,div_right_comm]
  exact div_le_div_of_nonneg_right ((div_le_one (pow_P_posV u b)).mpr h) (pow_P_posV u _).le

lemma skid_absorb (u : ParamV) {N : ℕ} (hn : u.P ^ (100 * Param.A) ≤ (N : ℝ)) :
    Mesh.skid N ≤ 1 / u.P ^ (7 * Param.A) := by
  rw [show 100 * Param.A = 7 * Param.A + 93 * Param.A by decide] at hn
  exact skid_absorb_aux u _ _ (by decide) hn

namespace PreparedV
open Conjectures.Bsd.ShaAccessExact.SceneVExact
  (warp unwarp warp_eq warp_unwarp unwarp_warp warp_shift warp_cadd cut_warp_of_bijective dist_warp)

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : SquareFull D.script} {t : TapeFull S} [v : Fact t.Valid]
    {m : Meter (F t.Cut)} {J : ArchKitV D.arena} {W : WorkshopV D s}
    {M : Type} {l : LayoutV u M} {N : ℕ} [NeZero N] {y z : F t.Cut}
    (p : PreparedV t m J W l N y z) {Q X X' : D.script.R}

include p

lemma padded_test (i : Fin (pCap u)) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (axis : Fin u.dim) :
    dist (warp (t.act (W.testO J l i β axis)) p.padOffset) p.padOffset ≤
      1 / u.P ^ (8 * Param.A) :=
  p.test_pad i β hβ axis (offset_stableV W t (Paint.testO_autoV t J W l i β axis).rat N
    (Projection.testO_zeroV J W l i β axis)) (test_shelfV W t J l i β axis N)

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1200000 in
lemma step_test {P : D.script.R} (h : Eligible D.n l.safe X) (h' : Eligible D.n l.safe X')
    (a : SideV W P) (b : SideV W Q)
    (ap : ∀ r, t.Stable P (cut (shelf W t N) r))
    (bp : ∀ r, t.Stable Q (cut (shelf W t N) r))
    (i : Fin (pCap u)) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (axis : Fin u.dim)
    (e : Low D.n (tinyV u) (X' - (P * W.testO J l i β axis * Q) * X)) :
    gap (unwarp (t.act X) p.padOffset) (unwarp (t.act X') p.padOffset) ≤
      1 / u.P ^ (7 * Param.A) := by
  rw [← gap_warpV X', warp_unwarp]
  refine (gap_le_d1 ..).trans ((d1_le ..).trans ?_)
  rw [rate_F',t.total_cut,Real.sqrt_one,one_mul]
  have tp : t.Turn P := ⟨a.plain.rat,t.act_pure_bijective a.plain.rat a.plain.pure a.plain.unit⟩
  have tq : t.Turn Q := ⟨b.plain.rat,t.act_pure_bijective b.plain.rat b.plain.pure b.plain.unit⟩
  have ha := Paint.testO_autoV t J W l i β axis
  have tj : t.Turn (W.testO J l i β axis) := ⟨ha.rat,ha.bij⟩
  have tx : t.Turn X := ⟨h.rat,t.act_eligible h⟩
  have tx' : t.Turn X' := ⟨h'.rat,t.act_eligible h'⟩
  have ca : InCap (-C0 + -Mesh.r0) C0 (unwarp (t.act X) p.padOffset) :=
    Conjectures.Bsd.ShaActivationUpper.cap_unwarp (t.act X) p.padOffset_cap
  have near := near_turn tx' (turn_mul (turn_mul (turn_mul tp tj) tq) tx) e ca
  have pa := p.warp_side a (tri_cutsV W t a.plain.rat a.tri N) ap
  have pb := p.warp_side b (tri_cutsV W t b.plain.rat b.tri N) bp
  rw [turn_warp_mul (turn_mul (turn_mul tp tj) tq) tx,warp_unwarp,
    turn_warp_mul (turn_mul tp tj) tq,pb,turn_warp_mul tp tj] at near
  have le := (dist_warp (t.act P) _ _).trans_le (p.padded_test i β hβ axis)
  rw [pa] at le
  exact (dist_triangle ..).trans ((add_le_add near le).trans (path_absorb u))

end PreparedV

namespace Landing
open NSA.GermKit ShelfModel Growth Filter Classical
open Conjectures.Bsd.ShaWearFixed.Buckets

section
variable {S : NSA.Obj.{0}} {K : Type} [Field K]
private lemma align_op2 {G : Type} [HIdx S] [Group G] (M N : Op S K G) (i i' : S) (g₀ : Hy G) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type)
      (fS : ∀ k, Fintype (α k)) (dS : ∀ k, DecidableEq (α k))
      (mv nv : ∀ k, Matrix (α k) (α k) (MonoidAlgebra K G))
      (iv jv : ∀ k, α k) (gv : Sample → G),
      S.token = GermKit.g j α ∧
      payload (inferInstance : HIdx S).idxFin = pay j fS ∧
      payload (inferInstance : HIdx S).idxDec = pay j dS ∧
      payload M = pay j mv ∧
      payload N = pay j nv ∧
      payload i = pay j iv ∧
      payload i' = pay j jv ∧
      germEquiv G g₀ = GermKit.g j gv := by
  obtain ⟨j0, α0, f0, d0, mv0, nv0, hS0, hf0, hd0, hM0, hN0⟩ := op_repr2 M N
  obtain ⟨ri, iv0, hiv0⟩ := exists_pay ((tok_payload i).trans hS0)
  obtain ⟨rj, jv0, hjv0⟩ := exists_pay ((tok_payload i').trans (hS0.trans (g_reidx ri α0).symm))
  obtain ⟨sg, gv0, hgv0⟩ := g_surj G (germEquiv G g₀)
  let j := rj.stage.joint sg
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rj.stage sg)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rj.stage sg)
  let rt := (ri.comp rj).comp r1
  refine ⟨j, fun k => α0 (rt k), fun k => f0 (rt k), fun k => d0 (rt k),
    fun k => mv0 (rt k), fun k => nv0 (rt k),
    fun k => iv0 (rj (r1 k)), fun k => jv0 (r1 k), fun k => gv0 (r2 k),
    hS0.trans (g_reidx rt α0).symm,
    hf0.trans (pay_reidx rt f0).symm,
    hd0.trans (pay_reidx rt d0).symm,
    hM0.trans (pay_reidx rt mv0).symm,
    hN0.trans (pay_reidx rt nv0).symm,
    hiv0.symm.trans ((pay_reidx rj iv0).symm.trans (pay_reidx r1 _).symm),
    hjv0.symm.trans (pay_reidx r1 jv0).symm,
    hgv0.symm.trans (g_reidx r2 gv0).symm⟩


private lemma cross_entries {α : Type} [Fintype α] [DecidableEq α] {N : ℕ}
    (p : α → Fin N) (l : α → Fin (N+1))
    (a c : Fin (N+1)) (b d : Fin N) (M : Matrix α α (MonoidAlgebra K Gate))
    (x y : α) (g : Gate)
    (hk : (M x y).coeff g ≠ 0 → l x = a → p x = b → l y = c → p y = d → False) :
    ((Matrix.diagonal (fun x => if p x = b then (1 : MonoidAlgebra K Gate) else 0) *
      (Matrix.diagonal (fun x => if l x = a then (1 : MonoidAlgebra K Gate) else 0) *
      (M * (Matrix.diagonal (fun y => if l y = c then (1 : MonoidAlgebra K Gate) else 0) *
        Matrix.diagonal (fun y => if p y = d then (1 : MonoidAlgebra K Gate) else 0))))) x y).coeff g = 0 := by
  rw [Matrix.diagonal_mul,Matrix.diagonal_mul,← Matrix.mul_assoc M,
    Matrix.mul_diagonal,Matrix.mul_diagonal]
  split_ifs with h₁ h₂ h₃ h₄
  · rw [one_mul,one_mul,mul_one,mul_one]
    exact by_contra fun h => hk h h₂ h₁ h₃ h₄
  all_goals simp
end

variable {u : ParamV} {D : ActDataV u} {s : ℝ} {W : WorkshopV D s} {N : ℕ} [NeZero N]
    {Q : D.script.R}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1800000 in
lemma cross_zero (a c : Fin (N+1)) (b d : Fin N)
    (denied :
      ((∀ x y g, Q.coeff x y g ≠ 0 → W.fl x = W.fl y) ∧ a ≠ c) ∨
      (TriV W Q ∧ TotalV W Q ∧
        heights N a + Mesh.tilt N b + Mesh.skid N < heights N c + Mesh.tilt N d) ∨
      (OverflowV W Q ∧ heights N a + Mesh.tilt N b + Mesh.skid N < Mesh.tilt N d + C0)) :
    opBlockExact (W.label N) b * (opBlockExact (bins W N) a *
      (Q * (opBlockExact (bins W N) c * opBlockExact (W.label N) d))) = 0 := by
  letI : Nonempty D.S := D.script.ne
  apply OpAlg.op_ext
  intro x y g₀
  obtain ⟨j0,α0,f0,d0,mv0,_,iv0,jv0,gv0,hS0,hf0,hd0,hM0,_,hi0,hj0,hg0⟩ :=
    align_op2 Q 0 x y g₀
  obtain ⟨j1,A,B,hA,hB⟩ := hy_pair_germ (pJ u D.n s none) (pK u D.n s)
  let q := Reidx.grow (ShelfModel.Stage.le_joint_left j0 j1)
  let w := Reidx.grow (ShelfModel.Stage.le_joint_right j0 j1)
  have ha : (HFin (pJ u D.n s none)).token = GermKit.g j1 (fun l => Fin (A l)) := by
    rw [HFin,NSA.Obj.token_ofToken,← hA,Conjectures.Bsd.FsRebuildFixed.OpExt.germEquiv_germ]; rfl
  have hb : (HFin (pK u D.n s)).token = GermKit.g j1 (fun l => Fin (B l)) := by
    rw [HFin,NSA.Obj.token_ofToken,← hB,Conjectures.Bsd.FsRebuildFixed.OpExt.germEquiv_germ]; rfl
  have ha0 : (HP D.S (HFin (pJ u D.n s none))).token =
      GermKit.g q.stage (fun l => Port (α0 (q l)) (Fin (A (w l)))) := by
    rw [HP,obj₂,NSA.Obj.token_ofToken,hS0.trans (g_reidx q _).symm,ha.trans (g_reidx w _).symm]; rfl
  obtain ⟨r,pv,hp⟩ := exists_pay ((tok_payload W.fl).trans ha0)
  have hb0 : (HP D.S (HFin (pK u D.n s))).token =
      GermKit.g r.stage (fun l => Port (α0 (q (r l))) (Fin (B (w (r l))))) := by
    rw [HP,obj₂,NSA.Obj.token_ofToken,hS0.trans (g_reidx (q.comp r) _).symm,
      hb.trans (g_reidx (w.comp r) _).symm]; rfl
  obtain ⟨v,qv,hq⟩ := exists_pay ((tok_payload W.probe).trans hb0)
  let R := (q.comp r).comp v
  let V := (w.comp r).comp v
  let j := fun k => A (V k)
  let k := fun k => B (V k)
  have hj : pJ u D.n s none = germ v.stage j :=
    hA.symm.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx V A).symm
  have hk : pK u D.n s = germ v.stage k :=
    hB.symm.trans (Conjectures.Bsd.ShaAvJetsComplete.germ_reidx V B).symm
  have hs := hS0.trans (g_reidx R _).symm
  have he := ha.trans (g_reidx V _).symm
  have he' := hb.trans (g_reidx V _).symm
  have hF := hp.symm.trans (pay_reidx v _).symm
  have hE := Projection.comp_pay hs he (Projection.hFin_token (N+1) v.stage)
    (arrow_pay (N := N) hj hk) (Projection.get_pay hs he hF)
  have hP := Projection.comp_pay hs he' (Projection.hFin_token N v.stage)
    (Projection.bucket_pay N hk) (Projection.get_pay hs he' hq.symm)
  have hf := hf0.trans (pay_reidx R _).symm
  have hd := hd0.trans (pay_reidx R _).symm
  have hM := hM0.trans (pay_reidx R _).symm
  have hi := hi0.trans (pay_reidx R _).symm
  have hy := hj0.trans (pay_reidx R _).symm
  have hg := hg0.trans (g_reidx R _).symm
  have hX := JetsW3.hval_pay hj (OpAlg.hp_apply_pay hs he hF hi)
  have hY := JetsW3.hval_pay hj (OpAlg.hp_apply_pay hs he hF hy)
  have hU := JetsW3.hval_pay hk (OpAlg.hp_apply_pay hs he' hq.symm hi)
  have hV := JetsW3.hval_pay hk (OpAlg.hp_apply_pay hs he' hq.symm hy)
  have hQ := OpAlg.coeff_eq_pay hs hM hi hy hg
  have hprod := Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hs hf hd
    (Projection.block_pay (G := Gate) (K := D.K) b hs hd hP)
    (Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hs hf hd (Projection.block_pay a hs hd hE)
      (Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hs hf hd hM
        (Conjectures.Bsd.ShaAvJetsComplete.OpExt.mul_pay hs hf hd
          (Projection.block_pay c hs hd hE) (Projection.block_pay d hs hd hP))))
  unfold WorkshopV.label bins
  rw [OpAlg.coeff_eq_pay hs hprod hi hy hg,OpAlg.coeff_zero]
  change _ = std (0 : D.K)
  rw [← germ_const v.stage]
  let fx : ∀ l, Fin (j l) := fun l => (pv (v l)).get (iv0 (R l))
  let fy : ∀ l, Fin (j l) := fun l => (pv (v l)).get (jv0 (R l))
  let px : ∀ l, Fin (k l) := fun l => (qv l).get (iv0 (R l))
  let py : ∀ l, Fin (k l) := fun l => (qv l).get (jv0 (R l))
  have sep : ∀ᶠ l in base v.stage, (mv0 (R l) (iv0 (R l)) (jv0 (R l))).coeff (gv0 (R l)) ≠ 0 →
      binStd N (j l) (k l) (fx l) = a → bucketStd N (k l) (px l) = b →
      binStd N (j l) (k l) (fy l) = c → bucketStd N (k l) (py l) = d → False := by
    by_cases ne : Q.coeff x y g₀ = 0
    · have eq := hQ.symm.trans ne
      change _ = std (0 : D.K) at eq
      rw [← germ_const v.stage] at eq
      exact (germ_eq_iff.mp eq).mono fun l hl h => (h hl).elim
    rcases denied with ⟨eq,heq⟩ | ⟨tri,total,lt⟩ | ⟨overflow,lt⟩
    · have e := congrArg hval (eq x y g₀ ne)
      rw [hX,hY] at e
      filter_upwards [germ_eq_iff.mp e] with l hl
      intro _ e₁ _ e₂ _
      apply heq
      exact e₁.symm.trans ((congrArg (binStd N (j l) (k l)) (Fin.ext hl)).trans e₂)
    · have e := tri x y g₀ ne
      have g := total x y g₀ ne
      unfold hvalOfPort at e g
      rw [hU,hV] at e
      rw [hX,hY,hU,hV,germ_add,germ_add] at g
      filter_upwards [(hyPred₂_iff (· ≤ ·) |>.mp e),(hyPred₂_iff (· ≤ ·) |>.mp g)] with l h1 h2
      intro _ e₁ e₂ e₃ e₄
      apply lt.not_ge
      rw [← e₁,← e₂,← e₃,← e₄,heights_bin,heights_bin]
      exact Mesh.total_boundV N (fy l) (fx l) (py l) (px l) h1 h2
    · have e := overflow x y g₀ ne
      unfold hvalOfPort at e
      rw [hX,hU,hV,hj,germ_add,germ_add] at e
      filter_upwards [(hyPred₂_iff (· ≤ ·) |>.mp e)] with l h1
      intro _ e₁ e₂ _ e₄
      apply lt.not_ge
      rw [← e₁,← e₂,← e₄,heights_bin]
      exact Mesh.overflow_boundV N (fx l) (py l) (px l) h1
  apply germ_eq_iff.mpr
  filter_upwards [sep] with l hl
  letI := f0 (R l)
  letI := d0 (R l)
  exact cross_entries (fun x => bucketStd N (k l) ((qv l).get x))
    (fun x => binStd N (j l) (k l) ((pv (v l)).get x)) a c b d
    (mv0 (R l)) (iv0 (R l)) (jv0 (R l)) (gv0 (R l)) hl

end Landing

namespace Landing
open Conjectures.Bsd.ShaAccessExact.SceneVExact (warp warp_eq)
variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ} {S : SquareFull D.script}
    (W : WorkshopV D s) (t : TapeFull S) [v : Fact t.Valid] (N : ℕ) [NeZero N]

def window (h : Fin N → Fin (N+1) → Prop) : t.Cut :=
  ⨆ i, ⨆ j, ⨆ _ : h i j, (t.blocks (bins W N)).block j ⊓ (t.blocks (W.label N)).block i

lemma axes_commute (i : Fin N) (j : Fin (N+1)) :
    Commute (opBlockExact (K := D.K) (G := Gate) (bins W N) j)
      (opBlockExact (W.label N) i) := by
  letI : Nonempty D.S := D.script.ne
  have ef : OnPort W.fl (opBlockExact (K := D.K) (G := Gate) (bins W N) j) :=
    ⟨_,Projection.block_inflate W.fl (arrow N _ (pK u D.n s)) j⟩
  exact JetsExt.onPort_commute ef (pure_opBlockExact ..) (block_portV W i) (WorkshopV_orth_fl W)

lemma block_splitV (i : Fin N) :
    (t.blocks (bins W N)).Split ((t.blocks (W.label N)).block i) := by
  apply (t.blocks_split ..).mpr
  intro j
  rw [TapeFull.Stable,TapeFull.blocks_block,← Hom.map_top,← Hom.mul_map,
    ← t.act_mul (rat_opBlockExact ..) (rat_opBlockExact ..),(axes_commute W N i j).eq,
    t.act_mul (rat_opBlockExact ..) (rat_opBlockExact ..),Hom.mul_map]
  exact (t.act _).map_mono le_top

lemma window_glue (h : Fin N → Fin (N+1) → Prop) :
    window W t N h = (t.blocks (W.label N)).glue (fun i =>
      (t.blocks (bins W N)).mask {j | h i j}) := by
  unfold window Blocks.glue
  refine iSup_congr fun i => ?_
  rw [inf_comm,Blocks.mask_inf_split _ (block_splitV W t N i)]
  rfl

lemma shelf_window (r : ℝ) :
    cut (shelf W t N) r = window W t N (fun _ j => r ≤ heights N j) := by
  have hs : (t.blocks (W.label N)).Split (cut (shelf W t N) r) :=
    (t.blocks_split ..).mpr fun i => (shelf_fresh W t N r)
      (rat_opBlockExact ..) (pure_opBlockExact ..) (block_portV W i)
  rw [window_glue,shelf,Blocks.cut_flag]
  rw [shelf,Blocks.cut_flag] at hs
  exact hs.symm

lemma rail_window (r : ℝ) :
    cut (cadd (shelf W t N) (W.offset t N)) r =
      window W t N (fun i j => r - Mesh.tilt N i ≤ heights N j) := by
  have hs : (t.blocks (W.label N)).Fits (shelf W t N) :=
    fun a => (t.blocks_split ..).mpr fun i => (shelf_fresh W t N a)
      (rat_opBlockExact ..) (pure_opBlockExact ..) (block_portV W i)
  rw [W.offset_eq_flag,← hs.add_eq_cadd,Blocks.cut_add,window_glue,shelf]
  simp_rw [Blocks.cut_flag]

lemma shift_window (r : ℝ) :
    cut (shift (W.offset t N) C0) r =
      window W t N (fun i _ => r - C0 ≤ Mesh.tilt N i) := by
  rw [cut_shift,W.cut_offset,window_glue,Blocks.glue]
  refine iSup_congr fun i => ?_
  by_cases h : r - C0 ≤ Mesh.tilt N i
  · simp [h,TapeFull.blocks_block]
  · simp [h]

variable {W t N} {Q : D.script.R}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
lemma map_window (hr : Q.Rat D.n) (A B : Fin N → Fin (N+1) → Prop)
    (kill : ∀ a b c d, A d c → ¬ B b a →
      opBlockExact (W.label N) b * (opBlockExact (bins W N) a *
        (Q * (opBlockExact (bins W N) c * opBlockExact (W.label N) d))) = 0) :
    (t.act Q).map (window W t N A) ≤ window W t N B := by
  letI : Fits D.script.S D.n := D.fits
  let E : Fin (N+1) → D.script.R := opBlockExact (bins W N)
  let P : Fin N → D.script.R := opBlockExact (W.label N)
  have er (j) : (E j).Rat D.n := rat_opBlockExact ..
  have pr (i) : (P i).Rat D.n := rat_opBlockExact ..
  have self (c d) : (t.act (E c)).map (t.act (P d)).range =
      (t.blocks (bins W N)).block c ⊓ (t.blocks (W.label N)).block d := by
    have hs : (t.act (E c)).Stable (t.act (P d)).range :=
      ((t.blocks_split ..).mp (block_splitV W t N d)) c
    have hi : t.act (E c) * t.act (E c) = t.act (E c) := (t.blockTiles (bins W N)).ortho.sq c
    rw [Hom.map_eq_inf hi hs,inf_comm]
    rfl
  unfold window
  simp only [Hom.map_iSup,iSup_le_iff]
  intro d c h
  rw [← self c d,← Hom.map_top]
  let U := (t.act Q).map ((t.act (E c)).map ((t.act (P d)).map ⊤))
  have e : (∑ i, t.act (P i)) = 1 := (t.blockTiles (W.label N)).sum_one
  have f : (∑ i, t.act (E i)) = 1 := (t.blockTiles (bins W N)).sum_one
  change U ≤ _
  nth_rw 1 [← Hom.one_map U,← e]
  refine Hom.sum_map_le fun b _ => ?_
  nth_rw 1 [← Hom.one_map U,← f]
  rw [← Hom.mul_map,Finset.mul_sum]
  refine Hom.sum_map_le fun a _ => ?_
  by_cases hb : B b a
  · refine le_iSup_of_le b (le_iSup_of_le a (le_iSup_of_le hb ?_))
    rw [← self a b,← t.act_mul (pr b) (er a),← (axes_commute W N b a).eq,
      t.act_mul (er a) (pr b),Hom.mul_map]
    exact (t.act _).map_mono (Hom.map_le_range ..)
  · unfold U
    rw [← Hom.mul_map,← Hom.mul_map,← Hom.mul_map,← t.act_mul (pr b) (er a)]
    simp only [mul_assoc]
    rw [← t.act_mul (er c) (pr d),← t.act_mul hr (OpAlg.Rat.mul (er c) (pr d)),
        ← t.act_mul (OpAlg.Rat.mul (pr b) (er a))
          (OpAlg.Rat.mul hr (OpAlg.Rat.mul (er c) (pr d))),mul_assoc,
        kill a b c d h hb,t.act_zero,Hom.zero_map]
    exact bot_le

lemma stable_shelf (hr : Q.Rat D.n)
    (diag : ∀ x y g, Q.coeff x y g ≠ 0 → W.fl x = W.fl y) (r : ℝ) :
    t.Stable Q (cut (shelf W t N) r) := by
  rw [shelf_window]
  refine map_window hr _ _ (fun a b c d hc ha => cross_zero a c b d (.inl ⟨diag,?_⟩))
  exact fun e => ha (e.symm ▸ hc)

lemma transfer_total (hr : Q.Rat D.n) (tri : TriV W Q) (total : TotalV W Q) (r : ℝ) :
    (t.act Q).map (cut (cadd (shelf W t N) (W.offset t N)) r) ≤
      cut (cadd (shelf W t N) (W.offset t N)) (r - Mesh.skid N) := by
  rw [rail_window,rail_window]
  refine map_window hr _ _ (fun a b c d hc ha => cross_zero a c b d (.inr (.inl ⟨tri,total,?_⟩)))
  linarith only [hc,lt_of_not_ge ha]

lemma transfer_overflow (hr : Q.Rat D.n) (ho : OverflowV W Q) (r : ℝ) :
    (t.act Q).map (cut (shift (W.offset t N) C0) r) ≤
      cut (cadd (shelf W t N) (W.offset t N)) (r - Mesh.skid N) := by
  rw [shift_window,rail_window]
  refine map_window hr _ _ (fun a b c d hc ha => cross_zero a c b d (.inr (.inr ⟨ho,?_⟩)))
  linarith only [hc,lt_of_not_ge ha]

end Landing

namespace PreparedV
open Conjectures.Bsd.ShaAccessExact.SceneVExact (unwarp warp_eq)

variable [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {s : ℝ}
    {S : SquareFull D.script} {t : TapeFull S} [v : Fact t.Valid]
    {m : Meter (F t.Cut)} {J : ArchKitV D.arena} {W : WorkshopV D s}
    {M : Type} {l : LayoutV u M} {N : ℕ} [NeZero N] {y z : F t.Cut}
    (p : PreparedV t m J W l N y z)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
lemma step (fine : u.P ^ (100 * Param.A) ≤ (N : ℝ)) (sw : SwitchV D.arena M)
    (X X' : D.script.R) (h : Eligible D.n l.safe X) (h' : Eligible D.n l.safe X')
    (tx : TriV W X) (k : StepV W J l sw X X') :
    gap (unwarp (t.act X) p.padOffset) (unwarp (t.act X') p.padOffset) ≤
      1 / u.P ^ (7 * Param.A) := by
  letI : Fits D.script.S D.n := D.fits
  rcases k with ⟨i,axis,P,Q,a,b,e⟩ | ⟨Q,hq,hp,hr,ht,hh,he⟩
  · exact p.step_test h h' a b (stable_shelf a.plain.rat a.diag)
      (stable_shelf b.plain.rat b.diag) i _ (sw.β_bound (some i)) axis e
  · have r := OpAlg.Rat.sub h'.rat (OpAlg.Rat.mul hr h.rat)
    have o := tri_cutsV W t hr ht N
    have d := p.send_total hq hp hr o (transfer_total hr ht hh)
    exact (p.step_overflow h h' hr (warp_eq _ _ (tri_cutsV W t h.rat tx N))
      d (transfer_overflow r he)).trans (skid_absorb u fine)

end PreparedV


namespace Landing
open NSA.GermKit ShelfModel Growth Filter Classical

private def fiber_card_aux {α : Type} {N : ℕ} (hf : Fintype α) (f : α → Fin N) (i : Fin N) : ℕ :=
  letI : Fintype α := hf
  (Finset.univ.filter (fun x : α => f x = i)).card

private theorem rank_diag_indicator_aux {α K G : Type} [Field K] [Group G]
    (hf : Fintype α) (hd : DecidableEq α) {N : ℕ} (f : α → Fin N) (i : Fin N) :
    (letI : Fintype α := hf;
      Matrix.rank ((@Matrix.diagonal α (MonoidAlgebra K G) hd _
        (fun x : α => if f x = i then (1 : MonoidAlgebra K G) else 0)).map
        (fun c => c.coeff 1))) =
      fiber_card_aux hf f i := by
  letI : Fintype α := hf
  letI : DecidableEq α := hd
  have hmap : (Matrix.diagonal (fun x : α =>
      if f x = i then (1 : MonoidAlgebra K G) else 0)).map (fun c => c.coeff 1) =
      Matrix.diagonal (fun x : α => if f x = i then (1 : K) else 0) := by
    apply Matrix.ext; intro x y
    rw [Matrix.map_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h1 h2
    · change (Finsupp.single (1 : G) (1 : K)) 1 = 1; simp
    · rfl
    · rfl
  rw [hmap, Matrix.rank_diagonal, fiber_card_aux]
  simp only [Fintype.card_subtype]
  congr 1; ext x; simp

def bottomBin (N : ℕ) : Fin (N+1) := (finSuccEquiv N).symm none

lemma heights_bottom (N : ℕ) : heights N (bottomBin N) = -C0 := by
  rw [heights,bottomBin,Equiv.apply_symm_apply,Mesh.ledge]
  rfl

private lemma bottom_count (N j k : ℕ) [NeZero N] (hf : Fintype (Fin j)) :
    j - k ≤ fiber_card_aux hf (binStd N j k) (bottomBin N) := by
  cases Subsingleton.elim hf (inferInstance : Fintype (Fin j))
  rw [fiber_card_aux,← Fintype.card_coe]
  let f : Fin (j-k) → {x // x ∈ Finset.univ.filter (fun i => binStd N j k i = bottomBin N)} :=
    fun i => ⟨⟨i.val,by omega⟩, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _,?_⟩
      rw [binStd,Mesh.ledgeBin,dif_neg (by dsimp only; omega)]
      rfl⟩
  have inj : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i => i.val.val) h)
  simpa using Fintype.card_le_of_injective f inj

variable {u : ParamV} {D : ActDataV u} {s : ℝ} (W : WorkshopV D s)

lemma bound_ratio {j k r : ℕ} (hj : 0 < j) (hk : (k : ℝ) / j ≤ 2 / u.L ^ 3)
    (hr : j - k ≤ r) : 1 - 2 / u.L ^ 3 ≤ (r : ℝ) / j := by
  have he : (1:ℝ) ≤ (r : ℝ) / j + (k : ℝ) / j := by
    rw [← add_div, one_le_div (by positivity)]
    exact_mod_cast (show j ≤ r + k by omega)
  linarith only [he,hk]

lemma sample_ratio {x : ℝ} (hs : 0 < x) {n : ℕ} (hn : 1 / (x * u.L ^ 2) ≤ (n : ℝ)) :
    (upDy (n * (x*u.L^2)) : ℝ) / upDy (n * (x*u.L^5)) ≤ 2 / u.L^3 := by
  have hL := param_L_pos_V u
  have h1 := (div_le_iff₀ (by positivity : 0 < x * u.L ^ 2)).mp hn
  have h2 : (upDy (n * (x*u.L^2)) : ℝ) ≤ 2 * (n * (x*u.L^2)) := by
    exact (upDySpec (n * (x*u.L^2))).property.2.2.trans
      (mul_le_mul_of_nonneg_left (max_le h1 le_rfl) zero_le_two)
  have h3 := (upDySpec (n * (x*u.L^5))).property.2.1
  have ha : 0 < upDy (n * (x*u.L^5)) := by
    obtain ⟨k,hk⟩ := (upDySpec (n * (x*u.L^5))).property.1
    rw [upDy,hk]; exact Nat.two_pow_pos _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right h2 (pow_pos hL 3).le).trans
    (le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left h3 zero_le_two))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 850000 in
lemma lower_rank (N : ℕ) [NeZero N] :
    1 - 2 / u.L^3 ≤ (opBlockExact (K := D.K) (G := Gate) (bins W N) (bottomBin N)).rank := by
  letI : Nonempty D.S := D.script.ne
  letI : Nonempty (HFin (pJ u D.n s none)).El := ⟨W.fl (Classical.arbitrary D.S)⟩
  unfold bins
  rw [← Projection.block_inflate,OpAlg.rank_inflate]
  let P : Op (HFin (pJ u D.n s none)) D.K Gate :=
    opBlockExact (arrow N _ (pK u D.n s)) (bottomBin N)
  have liftLe {a b : Hy ℝ} (h : a ≤ b) : AlmostLE 2 a b := by
    intro ⟨m, hm⟩
    rw [max_eq_right (sub_nonpos.mpr h), abs_zero, mul_zero, abs_one] at hm
    norm_num at hm
  refine (HasSt.le (HasSt.of_std _) (OpAlg.rank_hasSt P)).mpr (liftLe ?_)
  obtain ⟨st,nv,hn⟩ := hy_single_germ D.n
  let j := fun l => upDy ((nv l : ℝ) * (s * u.L^5))
  let k := fun l => upDy ((nv l : ℝ) * (s * u.L^2))
  have hj : pJ u D.n s none = germ st j := by rw [← hn,pJ,dyLen,hyMap_germ]; rfl
  have hk : pK u D.n s = germ st k := by rw [← hn,pK,dyLen,hyMap_germ]
  have ht : (HFin (pJ u D.n s none)).token = GermKit.g st (fun l => Fin (j l)) := by
    rw [HFin,NSA.Obj.token_ofToken,hj,Conjectures.Bsd.FsRebuildFixed.OpExt.germEquiv_germ]; rfl
  have ft : (FintObj (HFin (pJ u D.n s none))).token =
      GermKit.g st (fun l => Fintype (Fin (j l))) := by
    rw [FintObj,obj₁,NSA.Obj.token_ofToken,ht]; rfl
  obtain ⟨q,fq,hfq⟩ := exists_pay ((tok_payload (hidxHFin (pJ u D.n s none)).idxFin).trans ft)
  have hP := ProbeBlocks.block_pay (K := D.K) (arrow N _ (pK u D.n s)) (bottomBin N)
    ht (arrow_pay hj hk)
  have hr := Conjectures.Bsd.ShaAvJetsComplete.OpExt.rawRank_eq_pay (M := P)
    (ht.trans (g_reidx q _).symm) hfq.symm (hP.trans (pay_reidx q _).symm)
  have hc : hcard (HFin (pJ u D.n s none)) = germ q.stage (fun l => j (q l)) := by
    rw [Spectator.hcard_tok (ht.trans (g_reidx q _).symm)]
    exact germ_eq_iff.mpr (Eventually.of_forall fun _ => Nat.card_fin _)
  have hbig := std_le_of_much_one D.fits.large (1 / (s*u.L^2))
  rw [← hn,hnatToReal,hyMap_germ,← germ_const st (1 / (s*u.L^2))] at hbig
  rw [hr,hc,hnatToReal,hnatToReal,hyMap_germ,hyMap_germ,germ_div,← germ_const q.stage]
  refine germ_le_iff.mpr ((eventually_reidx_iff q _ |>.mpr (germ_le_iff.mp hbig)).mono fun l hl => ?_)
  have hpos : 0 < j (q l) := by
    obtain ⟨m,hm⟩ := (upDySpec ((nv (q l) : ℝ) * (s * u.L^5))).property.1
    unfold j upDy
    rw [hm]; exact Nat.two_pow_pos _
  refine bound_ratio hpos (sample_ratio W.pos hl) ?_
  rw [rank_diag_indicator_aux]
  exact bottom_count N _ _ (fq l)


variable {S : SquareFull D.script} [FlagTheory.{1}] (t : TapeFull S) [v : Fact t.Valid]

lemma shelf_cut_small (N : ℕ) [NeZero N] {r : ℝ} (hr : -C0 < r) :
    dist (cut (shelf W t N) r) (cut (anchor (-C0) : F t.Cut) r) ≤ 2 / u.L ^ 3 := by
  let b := t.blocks (bins W N)
  let I := {i | r ≤ heights N i}
  have hs : bottomBin N ∉ I := by
    change ¬ r ≤ heights N (bottomBin N)
    rw [heights_bottom]; exact hr.not_ge
  have h : 1 - 2 / u.L ^ 3 ≤ len (b.block (bottomBin N)) := by
    rw [TapeFull.blocks_block,t.len_act_range (rat_opBlockExact ..) (pure_opBlockExact ..)]
    exact lower_rank W N
  have hsum := len_val (b.block (bottomBin N)) (b.mask I)
  rw [b.block_inf_mask,if_neg hs,len_bot] at hsum
  have ht := len_mono (le_top (a := b.block (bottomBin N) ⊔ b.mask I))
  rw [t.len_top] at ht
  rw [cut_anchor',if_neg hr.not_ge,dist_bot,shelf,Blocks.cut_flag]
  change len (b.mask I) ≤ _
  linarith only [h,hsum,ht]

lemma shelf_distance (N : ℕ) [NeZero N] :
    dist (shelf W t N) (anchor (-C0)) ≤ 1 / u.L := by
  have hl : -C0 ≤ C0 := by norm_num [C0]
  have hc : InCap (-C0) C0 (anchor (-C0) : F t.Cut) := ⟨le_rfl,anchor_mono hl⟩
  have h := dist_of_cuts hl (shelf_cap W t N) hc
    (ε := 2 / u.L ^ 3) (fun _ hr => shelf_cut_small W t N hr.1)
  refine Mesh.dist_shelf u dist_nonneg (le_refl (2 / u.L ^ 3)) ?_
  refine (pow_le_pow_left₀ dist_nonneg h 2).trans ?_
  rw [Real.sq_sqrt (by have := param_L_pos_V u; unfold C0; positivity)]
  unfold Mesh.C0 C0
  exact le_of_eq (by ring)
end Landing
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

open Conjectures.Bsd.ShaAvActivationPrimer.Arch
local instance slotNF {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance slotGal {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal
local instance slotIdx {u : ParamV} (d : ActDataV u) : HIdx d.S := d.idx

variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]
    {u : ParamV} {d : ActDataV u} {c : SceneVExact d}
    {w : WorkshopV d (scale c.q)} {K : ArchKitV d.arena} {N : ℕ} [NeZero N]
    {y z : F c.S.tape.Cut}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
theorem primer_of_prepared (p : PreparedV c.S.tape c.S.raw K w c.l N y z)
    (fine : u.P ^ (100 * Param.A) ≤ (N : ℝ)) (T : c.Tensor)
    (low : c.critical.mass ≤ scale c.q * u.L ^ 4) :
    ∃ Y Z, c.Primer w K N Y Z := by
  have hm := c.S.calibrated T.tensor
  letI : Fact c.S.tape.Valid := ⟨c.S.tape_valid⟩
  refine mount p.toSeedV T low (p.close_padded (Landing.shelf_distance w c.S.tape N)) p.simple_padded p.cap_padded
    p.recipe_padded p.fresh_padded (p.height_padded hm) ?_ ?_ ?_
  · intro r
    exact balance_view (ModelFull.recipe_fine (S := c.S) (p.recipe_padded.choose_spec.2 r))
  · intro sw σ X G k
    rcases k with ⟨_,a,e⟩ | ⟨eb,f,e⟩
    · exact p.toSeedV.endpoint hm a e
    · rw [eb,e,p.toSeedV.endpoint_dummy hm,dist_self]
      exact add_nonneg (fog_posV u).le (inv_P_posV u _).le
  · intro sw X X' k
    exact tape_path sw (p.step fine sw) k

private lemma canvas_for_primer {D : Script} {S : SquareFull D} (t : TapeFull S)
    [Fact t.Valid] (v : ParamV) {s : ℝ} (hs : 0 < s) :
    Nonempty (Canvas t (cellsV v) (widthV v s)) := by
  apply Canvas.nonempty
  · have h := param_L_pos_V v
    unfold widthV
    positivity
  · exact Nat.lt_of_le_of_lt (Nat.zero_le (rowsV v)) (rows_ltV v)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1200000 in
theorem primer_of_charge_movement (c : SceneVExact d) (w : WorkshopV d (scale c.q))
    (K : ArchKitV d.arena) (N : ℕ) [NeZero N] (fine : u.P ^ (100 * Param.A) ≤ (N : ℝ))
    (T : c.Tensor) (low : c.critical.mass ≤ scale c.q * u.L ^ 4)
    (ch : StepChargeV c.S.tape K w c.l)
    (move : ∀ (a : Canvas c.S.tape (cellsV u) (widthV u (scale c.q))) (i : Fin (pCap u))
      (β : c.M → ℤ) (axis : Fin u.dim), (∀ x, |β x| ≤ u.r) →
        movementV c.S.tape K w c.l i β axis (a.foilV c.S.raw c.l) (halfV u) ≤ tolV u) :
    ∃ Y Z, c.Primer w K N Y Z := by
  letI : Fact c.S.tape.Valid := ⟨c.S.tape_valid⟩
  have hm := c.S.calibrated T.tensor
  let a := Classical.choice (canvas_for_primer c.S.tape u w.pos)
  obtain ⟨y,z,p⟩ := a.prepare_of_charge_movementV hm c.l K w fine
    (c.orthogonal_raw_clip T) ch (move a)
  exact primer_of_prepared p fine T low

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch
open Conjectures.Bsd.ShaAvActivationPrimer.Mesh (r0 tilt_large tilt_nonpos)
local instance chNF {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance chGal {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance chIdx {u : ParamV} (a : ActDataV u) : HIdx a.S := a.idx

lemma charge_remainder (u : ParamV) :
    (C0 - -(C0+r0)) / 2 * blurV u ≤ tolV u := by
  unfold blurV tolV
  have ha : (C0 - -(C0+r0)) / 2 ≤ u.P ^ (24 * Param.A) :=
    large_powerV u (by decide) (by norm_num [C0,r0,Conjectures.Bsd.ShaAvActivationPrimer.Mesh.C0])
  rw [show 44 * Param.A = 24 * Param.A + 20 * Param.A by decide,pow_add]
  generalize 20 * Param.A = m
  generalize 24 * Param.A = n at *
  have hn := pow_P_posV u n
  have hm := pow_P_posV u m
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hm,one_mul]
  exact mul_le_mul_of_nonneg_right ha hm.le

set_option maxRecDepth 64000 in
set_option maxHeartbeats 900000 in
lemma chargeV [FlagTheory.{1}] {u : ParamV} {D : ActDataV u} {S : SquareFull D.script}
    (t : TapeFull S) [Fact t.Valid] (J : ArchKitV D.arena) {s : ℝ} (W : WorkshopV D s)
    {M : Type} (l : LayoutV u M) :
    StepChargeV t J W l := by
  intro i β axis z hz cz fz z' R
  have hc : InCap (-(C0+r0)) C0 ((blocksV t W).add z (fullV u)) := by
    refine Blocks.mix_cap _ fun k => ?_
    have e := cz.shift (fullV u k)
    refine e.mono ?_ ?_ <;> unfold fullV
    · linarith only [tilt_large k]
    · linarith only [tilt_nonpos k]
  have ha := Paint.testO_autoV t J W l i β axis
  have h := fund_posV u W.pos
  have hδ : 0 ≤ fundV u s * blurV u := by
    apply mul_nonneg h.le
    unfold blurV
    generalize 44 * Param.A = n
    exact (inv_P_posV u n).le
  have hu : -(C0+r0) ≤ C0 := by norm_num [C0,r0,Conjectures.Bsd.ShaAvActivationPrimer.Mesh.C0]
  rw [mul_add, ← add_assoc]
  refine (Offset.spread_ht_step t (W.label (rowsV u)) ha.good ha.bij
    (s:=fullV u) (σ:=fundV u s) (x:=z) (a:=-(C0+r0)) (c:=C0) (δ:=fundV u s * blurV u) (fun k => mul_nonpos_of_nonneg_of_nonpos h.le (tilt_nonpos k))
    hδ ?_ hz fz hu hc).trans
      (add_le_add le_rfl ?_)
  · intro p q y hy
    have hpq : p ≤ q := not_lt.mp (fun hk => hy (Projection.testO_zeroV J W l i β axis q p hk))
    rw [mul_sub]
    exact (Projection.testO_flowV J W l i β axis hpq).cost
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (charge_remainder u) h.le)

end Conjectures.Bsd.ShaAvActivationPrimer.Arch

namespace Conjectures.Bsd.ShaAvActivationPrimer
open Arch

set_option maxHeartbeats 800000 in
instance primerTheoryV [TapeTheoryFull] [FlagTheory.{1}]
    [ShaOpsExactSupportsFull.PriceTheoryExact] : PrimerTheoryV where
  primer {u} {d} c w J N _ fine T low := by
    letI : NumberField d.K := d.nf
    letI : IsGalois ℚ d.K := d.gal
    letI : HIdx d.S := d.idx
    letI : Fact c.S.tape.Valid := ⟨c.S.tape_valid⟩
    refine c.primer_of_charge_movement w J N fine T low (chargeV c.S.tape J w c.l) ?_
    intro a i β axis hβ
    exact a.movement_foilV (c.S.calibrated T.tensor) J c.l w i β axis hβ

end Conjectures.Bsd.ShaAvActivationPrimer
