import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AR04DescentCharge
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.ARLayout
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaActivationUpper.AU02PathToTransfer

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   ShaAV/SF/Activation/Endgame, Path. SPDX-License-Identifier: Apache-2.0 -/
noncomputable section
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1 Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1 Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed Conjectures.Bsd.PriceFixed Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShaAvJetsComplete.ArchExt
open Conjectures.Bsd.ShaAccessExact.SceneVExact (warp unwarp warp_unwarp unwarp_warp dist_warp warp_eq warp_clip)
open Conjectures.Bsd.ShaAvActivationPrimer.Mesh (r0)
open Conjectures.Bsd.ShaAvActivationPrimer
open NSA Pas
open Conjectures.Bsd.ShaAvJetsComplete hiding pair
open Conjectures.Bsd.ShaAvJetsComplete.JetsW3

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch

local instance endNF {u : ParamV} (a : ActDataV u) : NumberField a.K := a.nf
local instance endGal {u : ParamV} (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance endIdx {u : ParamV} (a : ActDataV u) : HIdx a.S := a.idx

variable {u : ParamV}

private lemma end_powers (u : ParamV) (n k : ℕ) {a : ℝ} (ha : a ≤ u.P ^ k) :
    a * (1 / u.P ^ (n * 2 + k)) ≤ (1 / u.P ^ n) ^ 2 := by
  refine (mul_le_mul_of_nonneg_right ha (inv_P_posV u _).le).trans_eq ?_
  rw [mul_comm, pow_add, pow_mul, div_pow, one_pow, ← div_div,
    div_mul_cancel₀ _ (pow_P_posV u k).ne']

private lemma end_budget (u : ParamV) :
    2 * (C0 - (-C0 + -r0)) ^ 2 * tinyV u ≤ (1 / u.P ^ (8 * Param.A)) ^ 2 := by
  unfold tinyV
  rw [show 20 * Param.A = 8 * Param.A * 2 + 4 * Param.A by decide]
  exact end_powers u (8 * Param.A) (4 * Param.A)
    (large_powerV u (by decide) (by norm_num [C0, r0, Mesh.C0]))

section
variable [FlagTheory.{1}] {D : Script} {S : SquareFull D} {t : TapeFull S}
    [v : Fact t.Valid] {f g : D.R}

lemma turn_mul (h : t.Turn f) (k : t.Turn g) : t.Turn (f*g) :=
  TapeFull.Turn.mul v.out h k

lemma turn_warp_mul (h : t.Turn f) (k : t.Turn g) (x : F t.Cut) :
    warp (t.act (f*g)) x = warp (t.act f) (warp (t.act g) x) :=
  TapeFull.Turn.warp_mul v.out h k x

lemma near_turn (h : t.Turn f) (k : t.Turn g) (e : Low D.n (tinyV u) (f-g))
    {x : F t.Cut} (c : InCap (-C0 + -r0) C0 x) :
    dist (warp (t.act f) x) (warp (t.act g) x) ≤ 1 / u.P ^ (8 * Param.A) := by
  have hb : -C0 + -r0 ≤ C0 := by norm_num [C0,r0,Mesh.C0]
  have H : dist (warp (t.act f) x) (warp (t.act g) x) ^ 2 ≤ (1 / u.P ^ (8 * Param.A)) ^ 2 :=
    (TapeFull.Turn.dist_sq v.out h k e hb c).trans (end_budget u)
  exact le_of_sq_le_sq H (inv_P_posV u _).le

end

variable [FlagTheory.{1}] {D : ActDataV u} {s : ℝ} {S : SquareFull D.script}
    {t : TapeFull S} [v : Fact t.Valid] {m : Meter (F t.Cut)} {J : ArchKitV D.arena}
    {W : WorkshopV D s} {M : Type} {l : LayoutV u M} {y : F t.Cut}

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1000000 in
lemma turn_testF (W : WorkshopV D s) (J : ArchKitV D.arena) (l : LayoutV u M)
    (β : M → ℤ) (x : pΓ u) : t.Turn (W.testF J l β x) := by
  have hs := W.pos
  have hl := param_L_pos_V u
  have hw : 0 < widthV u s := by unfold widthV; positivity
  have hn : 0 < cellsV u := Nat.lt_of_le_of_lt (Nat.zero_le (rowsV u)) (rows_ltV u)
  obtain ⟨c⟩ := Canvas.nonempty (n := cellsV u) (w := widthV u s) t hw hn
  have ha : 0 < s * u.L^5 := mul_pos hs (pow_pos hl _)
  obtain ⟨L,f,he,hf,hp,hu,-,-⟩ :=
    c.tor_dataV J (pLvl_dvd u none) ha (fek_fitsV u hs) (span_budgetV hs c) (W.station none) x
  let g := gatesV D.arena l (pLvl_dvd u none) β
  have hg : ∀ i, Based (g i) l.bits := fun i => Dummy.shift_based l _
  have a : t.Auto l.bits (W.testF J l β x) := by
    have heq : W.testF J l β x = L.twist g f := he g
    rw [heq]
    exact L.twist_auto _ t hg (.of_pure hf hp hu)
  exact ⟨OpAlg.Good.rat a.good,a.bij⟩

namespace SeedV
local instance idxEndPool (u : ParamV) (n : Hy ℕ) (s : ℝ) : HIdx (PoolV u n s) := hidxPool u n s
local instance idxEndPort (u : ParamV) (n : Hy ℕ) (s : ℝ) :
    HIdx (ProdObj (PoolV u n s) (ProbeV u n s)) := hidxProd (hidxPool u n s) (hidxProbe u n s)
variable (p : SeedV t m J W l y)
include p

lemma warp_pool {P : D.script.R} (h : Plain D.n W.pool P) : warp (t.act P) y = y :=
  warp_eq _ _ fun r => ((p.fresh_Y r).sub hpFst) h.rat h.pure h.onPort

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1500000 in
lemma endpoint (hm : t.Calibrated m) {swt : SwitchV D.arena M}
    {σ w} {X : D.script.R} (h : EndpointV W J l swt σ w X)
    {G} (hG : G = permV D l σ * l.shift (fun m => -(∑ i, swt.β i m • w i))) :
    dist (unwarp (t.act X) (clip y (-C0) C0)) (warp (t.act (Op.gate G)) (clip y (-C0) C0))
      ≤ fogV u + 1 / u.P ^ (8*Param.A) := by
  let T := W.testF J l (swt.β none) (w none)
  let g := l.shift (fun m => swt.β none m • w none)
  have tg := TapeFull.turn_gate v.out g⁻¹
  have tt : t.Turn T := turn_testF W J l _ _
  obtain ⟨P,Q,a,b,e⟩ := h.approx
  have gi : l.shift (fun m => -(swt.β none m • w none)) = g⁻¹ :=
    Dummy.shift_neg l (fun m => swt.β none m • w none)
  rw [gi, mul_assoc X, ← OpAlg.gate_mul, ← hG] at e
  have tp : t.Turn P := ⟨a.rat, t.act_pure_bijective a.rat a.pure a.unit⟩
  have tq : t.Turn Q := ⟨b.rat, t.act_pure_bijective b.rat b.pure b.unit⟩
  have tx : t.Turn X := ⟨h.eligible.rat, t.act_eligible h.eligible⟩
  have tk := turn_mul tp (turn_mul tg tt)
  have tG := TapeFull.turn_gate v.out G
  rw [← dist_warp (t.act X), warp_unwarp, ← turn_warp_mul tx tG]
  have c : InCap (-C0 + -r0) C0 (clip y (-C0) C0) :=
    (inCap_clip y (by norm_num [C0] : -C0 ≤ C0)).mono (by norm_num [r0,Mesh.C0,C0]) le_rfl
  refine (dist_triangle ..).trans (add_le_add ?_ ((dist_comm ..).trans_le
    (near_turn (turn_mul tx tG) (turn_mul tk tq) e c)))
  rw [warp_clip, dist_comm]
  refine (dist_clip_le ..).trans ?_
  rw [turn_warp_mul tk tq, p.warp_pool b, turn_warp_mul tp (turn_mul tg tt)]
  have le : dist (warp (t.act T) y) (warp (t.act (Op.gate g)) y) ≤ fogV u := by
    rw [← hm.act]
    exact p.testF _ (swt.β_bound none) _
  rw [← dist_warp (t.act (Op.gate g⁻¹)), ← turn_warp_mul tg (TapeFull.turn_gate v.out g),
    ← turn_warp_mul tg tt, ← OpAlg.gate_mul, inv_mul_cancel, t.act_gate_one,
    warp_eq _ _ (fun _ => Stage.Obj.Hom.Stable.one), ← dist_warp (t.act P), p.warp_pool a] at le
  exact le

set_option maxRecDepth 64000 in
set_option maxHeartbeats 800000 in
lemma endpoint_dummy (hm : t.Calibrated m) (f) :
    unwarp (t.act (Op.gate l.dummyGate)) (clip y (-C0) C0) =
    warp (t.act (Op.gate (l.shift f * l.dummyGate))) (clip y (-C0) C0) := by
  have inj : Function.Injective (warp (t.act (Op.gate l.dummyGate))) :=
    Function.LeftInverse.injective (g := unwarp _) (fun _ => unwarp_warp _ _)
  apply inj
  have e : l.dummyGate * (l.shift f * l.dummyGate) = (Dummy.spare l).shift f := by
    rw [Dummy.conjugate]
    nth_rw 1 [← Dummy.inverse l]
    exact inv_mul_cancel_left ..
  rw [warp_unwarp, ← turn_warp_mul (TapeFull.turn_gate v.out _) (TapeFull.turn_gate v.out _),
    ← OpAlg.gate_mul, e, warp_clip]
  have h : warp (t.act (Op.gate ((Dummy.spare l).shift f))) y = y :=
    warp_eq _ _ fun r => (p.recipe_Y r).stable_gate hm (Dummy.shift_based (Dummy.spare l) f)
      (Finset.disjoint_coe.mpr (Dummy.spare_disjoint l))
  rw [h]

end SeedV
end Conjectures.Bsd.ShaAvActivationPrimer.Arch

/- Adapted from openai/math, ShaFiniteness/Arch/Mold, Surcharge,
   ChargeStep and Direct/Cost, same revision as above. -/
open Conjectures.Bsd.ShowCurtain
open Conjectures.Bsd.FsRebuildFixed.OpExt Conjectures.Bsd.FsRebuildFixed.OpExtras
open Conjectures.Bsd.ShaOpsSweetspotV2 (opBlockExact)
open Stage.Obj Filter MeasureTheory Topology

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset

variable {D : Script} {S : SquareFull D} {N : ℕ}

lemma send_zero (C : CabinetFull D) {v w : ℝ} (h : v ≤ w) : C.send 0 v w = 0 := by
  obtain ⟨g,k⟩ := op_good_zero (S:=D.S) (K:=D.K) (G:=Gate) (Fits.large D.S (n := D.n))
  have l : v + Op.cost D.n (0:D.R) ≤ w := by rwa [k, add_zero]
  have a := cab_send_add C g g l l
  rw [zero_add] at a
  exact (add_eq_left.mp a.symm)

lemma send_sum (C : CabinetFull D) {ι : Type*} {v w : ℝ} (h : v ≤ w)
    (s : Finset ι) {F : ι → D.R} (hg : ∀ i ∈ s, (F i).Good D.n)
    (hw : ∀ i ∈ s, v + (F i).cost D.n ≤ w) :
    C.send (∑ i ∈ s, F i) v w = ∑ i ∈ s, C.send (F i) v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using send_zero C h
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hg hw
    rw [Finset.sum_insert hi, cab_send_add C hg.1 (op_good_sum hg.2) hw.1,
      ih hg.2 hw.2, Finset.sum_insert hi]
    rw [add_comm, ← le_sub_iff_add_le]
    exact op_cost_sum_le hg.2 (sub_nonneg.mpr h)
      (fun j hj => by linarith only [hw.2 _ hj])

lemma send_prefix (C : CabinetFull D) {v v' w w' : ℝ} {f : D.R}
    (hv : v' ≤ v) (hw : w' ≤ w)
    (hg : f.Good D.n) (h : v + f.cost D.n ≤ w)
    (hf : f = 0 ∨ v' + f.cost D.n ≤ w') :
    (C.send f v w).map (C.send 1 v' v).range ≤ (C.send 1 w' w).range := by
  rcases hf with rfl|hf
  · rw [send_zero C (by simpa only [(op_good_zero (S:=D.S) (K:=D.K) (G:=Gate) (Fits.large D.S (n:=D.n))).2,add_zero] using h)]
    rw [Hom.zero_map]; exact bot_le
  rw [← Hom.map_top, ← Hom.comp_map, cab_send_comp_one C hg h hv, ← cab_one_comp_send C hg hw hf,
    Hom.comp_map]
  exact Hom.map_le_range ..

variable (b : Arr D.S (HFin (std N)))

lemma wc_block {v w : ℝ} (h : v ≤ w) (i : Fin N) :
    v + (opBlockExact b i : D.R).cost D.n ≤ w := by rwa [cost_opBlockExact,add_zero]

variable (S : SquareFull D)

def grid (w : ℝ) : Tiles (S.V w).obj (Fin N) where
  e i := S.send (opBlockExact b i) w w
  ortho := by
    have mul (i j : Fin N) :
        S.send (opBlockExact b i) w w * S.send (opBlockExact b j) w w =
        S.send (opBlockExact b i * opBlockExact b j) w w :=
      (cab_send_mul S.toCabinetFull (good_opBlockExact ..) (good_opBlockExact ..)
        (wc_block b le_rfl i) (wc_block b le_rfl j)).symm
    classical
    exact ⟨fun i => by rw [mul, opBlockExact_idem],
      fun hij => by rw [mul, opBlockExact_mul, if_neg hij, send_zero _ le_rfl]⟩
  sum_one := by
    rw [← send_sum S.toCabinetFull le_rfl _ (fun _ _ => good_opBlockExact ..)
      (fun i _ => wc_block b le_rfl i),sum_opBlockExact,cab_send_one_self]

def mold (w : ℝ) (a : Fin N → ℝ) :=
  (grid b S w).blocks.glue fun i => (S.send 1 (a i) w).range

set_option maxHeartbeats 1000000 in
lemma send_mold {f : D.R} (hg : f.Good D.n) {v w}
    {a c : Fin N → ℝ} (ha : ∀ i, a i ≤ v) (hc : ∀ i, c i ≤ w)
    (hw : v + f.cost D.n ≤ w)
    (hf : ∀ i j, let y := opBlockExact b i * f * opBlockExact b j
                 y ≠ 0 → a j + y.cost D.n ≤ c i) :
    (S.send f v w).map (mold b S v a) ≤ mold b S w c := by
  classical
  rw [mold, Blocks.glue, Hom.map_iSup]
  refine iSup_le fun j => Ortho.le_of_map_le (grid b S w).sum_one fun i => ?_
  rw [mold, Blocks.glue]
  refine le_iSup_of_le i (le_inf (Hom.map_le_range ..) ?_)
  have gi := OpAlg.Good.mul (good_opBlockExact b i) hg
  have wi := script_wc_mul (good_opBlockExact ..) hg (wc_block b le_rfl i) hw
  change (S.send (opBlockExact b i) w w).map _ ≤ _
  rw [← Hom.comp_map, ← cab_send_mul S.toCabinetFull (good_opBlockExact ..) hg (wc_block b le_rfl i) hw]
  refine Hom.map_le.mpr fun x hx => ?_
  have hj := Projectors.apply_of_mem_block (grid b S v).ortho (grid b S v).sum_one (i:=j) hx.1 j
  rw [ite_eq_left rfl] at hj
  change S.send (opBlockExact b j) v v x = x at hj
  rw [← hj, ← Hom.comp_apply, ← cab_send_mul S.toCabinetFull gi (good_opBlockExact ..) wi (wc_block b le_rfl j)]
  exact Hom.map_le.mp (send_prefix S.toCabinetFull (ha j) (hc i) (OpAlg.Good.mul gi (good_opBlockExact ..))
    (script_wc_mul gi (good_opBlockExact ..) wi (wc_block b le_rfl j))
    (or_iff_not_imp_left.mpr (hf i j))) hx.2

variable {S} (t : TapeFull S) [v : Fact t.Valid]

lemma send_inj {f : D.R} (hg : f.Good D.n) (hi : Function.Injective (t.act f)) {r w}
    (hw : r + f.cost D.n ≤ w) :
    Function.Injective (S.send f r w) := by
  rw [← Hom.ker_eq_bot, Hom.ker]
  have e := v.out.sat_act hg hw ⊥
  rw [← Hom.ker, Hom.ker_eq_bot.mpr hi, tape_sat_bot t v.out] at e
  exact e.symm

lemma cheap_block (i : Fin N) : t.Cheap ((t.blocks b).block i) := by
  rw [TapeFull.blocks_block, ← Hom.map_top]
  have h := v.out.small_map (good_opBlockExact b i) v.out.cheap_top.1
  refine ⟨h,le_antisymm ?_ (tape_ht_nonneg t v.out h)⟩
  have k := TapeFull.ht_map_le (good_opBlockExact b i) v.out.cheap_top.1
  rwa [cost_opBlockExact,v.out.cheap_top.2,zero_mul,add_zero] at k

lemma sat_block (i : Fin N) (w : ℝ) :
    t.sat ((t.blocks b).block i) w = (grid b S w).blocks.block i := by
  apply le_antisymm
  · refine Ortho.le_of_map_le (grid b S w).sum_one fun j => ?_
    by_cases h : j = i
    · subst j
      exact Hom.map_le_range ..
    have he : (t.act (opBlockExact b j)).map ((t.blocks b).block i) ≤ ⊥ := by
      rw [TapeFull.blocks_block,← Hom.map_top,← Hom.comp_map]
      change (t.act (opBlockExact b j) * t.act (opBlockExact b i)).map ⊤ ≤ ⊥
      rw [← t.act_mul (rat_opBlockExact ..) (rat_opBlockExact ..),opBlockExact_mul,if_neg h,t.act_zero,Hom.zero_map]
    have k := tape_map_sat_le t v.out (good_opBlockExact ..) (wc_block b (le_refl w) j) he
    rw [tape_sat_bot t v.out,Pi.bot_apply] at k
    exact k.trans bot_le
  · have h := tape_map_sat_le t v.out (good_opBlockExact ..) (wc_block b (le_refl w) i)
      ((Hom.map_top _).le)
    rw [tape_sat_top t, Pi.top_apply, Hom.map_top] at h
    exact h

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset
namespace Conjectures.Bsd.ShaAvActivationPrimer.Blocks
open Set CutTheory
variable {L : Type 1} [RankLat L] {ι : Type} [Fintype ι]
structure Separates (b : Blocks L ι) (D : Set L) (f : L → ℝ) : Prop where
  base : IsBasisLattice D
  block_mem : ∀ i, b.block i ∈ D
  bot : f ⊥ = 0
  submod : ∀ X ∈ D, ∀ Y ∈ D, f (X ⊓ Y) + f (X ⊔ Y) ≤ f X + f Y
  sum_le_top : ∑ i, f (b.block i) ≤ f ⊤

namespace Separates
variable {b : Blocks L ι} {D : Set L} {f : L → ℝ} (h : b.Separates D f)
include h

lemma iSup_le_cost {A : ι → L} (hA : ∀ i, A i ∈ D) (hle : ∀ i, A i ≤ b.block i) :
    f (⨆ i, A i) ≤ ∑ i, f (A i) := by
  classical
  suffices ∀ s : Finset ι, f (s.sup A) ≤ ∑ i ∈ s, f (A i) by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h.bot.le
  | @insert i s hi ih =>
    have hs : s.sup A ∈ D := by
      clear hi ih
      induction s using Finset.induction_on with
      | empty => simpa using h.base.bot_mem
      | insert j s hj ih => rw [Finset.sup_insert]; exact h.base.sup_mem (hA j) ih
    have hs' : s.sup A ≤ b.mask s :=
      Finset.sup_le fun j hj => (hle _).trans (b.block_le_mask hj)
    have hd : A i ⊓ s.sup A = ⊥ := by
      refine bot_unique ((inf_le_inf (hle i) hs').trans ?_)
      simp [block_inf_mask, hi]
    rw [Finset.sup_insert, Finset.sum_insert hi]
    have hm := h.submod _ (hA i) _ hs
    rw [hd, h.bot, zero_add] at hm
    exact hm.trans (by gcongr)

variable [FlagTheory.{1}]
lemma sum_grade_le [LinearOrder ι] {X} (hx : X ∈ D) :
    ∑ i, f (b.block i ⊓ b.grade X) ≤ f X := by
  have step (i) : f (b.block i ⊓ b.grade X) ≤ f (b.block i) -
      (f (b.mask (Set.Iic i) ⊔ X) - f (b.mask (Set.Iio i) ⊔ X)) := by
    rw [block_inf_grade, mask_Iic, sup_assoc]
    linarith only [h.submod _ (h.block_mem i) _
      (h.base.supClosed (b.mask_mem h.base h.block_mem (Set.Iio i)) hx)]
  refine (Finset.sum_le_sum fun i _ => step i).trans ?_
  rw [Finset.sum_sub_distrib, sum_prefix_diff (fun s => f (b.mask s ⊔ X)),
    mask_univ, mask_empty, top_sup_eq, bot_sup_eq]
  linarith only [h.sum_le_top]

lemma eq_sum {X} (hx : X ∈ D) (hs : b.Split X) :
    f X = ∑ i, f (b.block i ⊓ X) := by
  apply le_antisymm
  · conv_lhs => rw [← hs]
    exact h.iSup_le_cost (fun i => h.base.infClosed (h.block_mem i) hx) (fun _ => inf_le_left)
  · let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
    simpa only [hs.grade] using h.sum_grade_le hx

lemma top_eq : f ⊤ = ∑ i, f (b.block i) := by
  simpa using h.eq_sum h.base.top_mem b.split_top

lemma glue_eq {A} (ha : ∀ i, A i ∈ D) :
    f (b.glue A) = ∑ i, f (b.block i ⊓ A i) := by
  rw [h.eq_sum (b.glue_mem h.base h.block_mem ha) (b.split_glue _)]
  simp

lemma grade_le [LinearOrder ι] {X} (hx : X ∈ D) : f (b.grade X) ≤ f X := by
  rw [h.eq_sum (b.grade_mem h.base h.block_mem hx) (b.split_grade _)]
  exact h.sum_grade_le hx

variable {x y : F L}

lemma spread_inf_sup (hx : SimpleOn' D x) (hy : SimpleOn' D y) :
    PriceFixed.spread f (x ⊓ y) + PriceFixed.spread f (x ⊔ y) ≤ PriceFixed.spread f x + PriceFixed.spread f y := by
  have hi := (hx.inf hy h.base.isSublattice)
  have hu := (hx.sup hy h.base.isSublattice)
  have h1 := hi.simple.integrable_layer h.bot
  have h2 := hu.simple.integrable_layer h.bot
  have h3 := hx.simple.integrable_layer h.bot
  have h4 := hy.simple.integrable_layer h.bot
  unfold PriceFixed.spread
  rw [← integral_add h1 h2, ← integral_add h3 h4]
  refine integral_mono (h1.add h2) (h3.add h4) fun t => ?_
  simp only [PriceFixed.layer, cut_inf, cut_sup]
  linarith only [h.submod _ (hx.mem t) _ (hy.mem t)]

lemma run_cost (hx : SimpleOn' D x) (hy : SimpleOn' D y) (l : List ℝ) :
    SimpleOn' D (PriceFixed.Fold'.run l (x,y)).1 ∧
    SimpleOn' D (PriceFixed.Fold'.run l (x,y)).2 ∧
    PriceFixed.spread f (PriceFixed.Fold'.run l (x,y)).1 + PriceFixed.spread f (PriceFixed.Fold'.run l (x,y)).2 ≤
      PriceFixed.spread f x + PriceFixed.spread f y := by
  induction l with
  | nil => exact ⟨hx,hy,le_rfl⟩
  | cons r l ih =>
    have hi := ih.1.shift r
    have hj := ih.2.1.shift (-r)
    refine ⟨hi.inf hj h.base.isSublattice, hi.sup hj h.base.isSublattice,
      (h.spread_inf_sup hi hj).trans ?_⟩
    rw [ih.1.simple.spread_shift h.bot, ih.2.1.simple.spread_shift h.bot]
    linarith only [ih.2.2]

lemma spread_cadd_le (hx : SimpleOn' D x) (hy : SimpleOn' D y) :
    PriceFixed.spread f (cadd x y) ≤ PriceFixed.spread f x + PriceFixed.spread f y := by
  obtain ⟨l,e⟩ := exists_run_one' hx.simple hy.simple
  have hcost := (h.run_cost hx hy l).2.2
  rw [e] at hcost
  rw [cadd, spread_dil h.bot (by norm_num), two_mul]
  exact hcost

lemma spread_grF_le [LinearOrder ι] {x} (hx : SimpleOn' D x) :
    spread f (b.grF x) ≤ spread f x := by
  refine integral_mono ((b.simpleOn_grF h.base h.block_mem hx).simple.integrable_layer h.bot)
    (hx.simple.integrable_layer h.bot) fun t => ?_
  unfold PriceFixed.layer
  rw [cut_grF]
  gcongr
  exact h.grade_le (hx.mem t)

lemma spread_mix {x : ι → F L} (hx : ∀ i, SimpleOn' D (x i)) :
    spread f (b.mix x) = ∑ i, spread (fun U => f (b.block i ⊓ U)) (x i) := by
  unfold spread
  rw [← integral_finsetSum _ fun i _ => (hx i).simple.integrable_layer
    (show f (b.block i ⊓ ⊥) = 0 by simp [h.bot])]
  congr 1
  ext t
  simp [PriceFixed.layer, cut_mix, h.glue_eq (fun i => (hx i).mem t), h.top_eq, Finset.sum_sub_distrib]

set_option maxHeartbeats 600000 in
lemma spread_eq_sum {x} (hx : SimpleOn' D x) (hs : b.Fits x) :
    spread f x = ∑ i, spread (fun U => f (b.block i ⊓ U)) x :=
  by
    conv_lhs => rw [← hs.mix_const]
    exact h.spread_mix (x:=fun _ => x) fun _ => hx

lemma spread_add {x} (hx : SimpleOn' D x) (hs : b.Fits x) (s : ι → ℝ) :
    spread f (b.add x s) = spread f x + ∑ i, s i * f (b.block i) := by
  rw [add, h.spread_mix fun i => hx.shift (s i), h.spread_eq_sum hx hs,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx.simple.spread_shift (by simp [h.bot]), inf_top_eq]

lemma spread_step_le [LinearOrder ι] {x} (hx : SimpleOn' D x) (hs : b.Fits x)
    {s} {T : F L → F L} (hy : SimpleOn' D (T (b.add x s))) :
    spread f (b.step s T x) ≤ spread f x +
        (spread f (T (b.add x s)) - spread f (b.add x s)) / 2 := by
  have hx' := b.simpleOn_add h.base h.block_mem hx s
  have hm : SimpleOn' D (halfChord (b.add x s) (T (b.add x s))) := by
    have k := (hx'.cadd hy h.base.isSublattice).dil (1/2)
    rw [cadd, dil_dil (by norm_num) (by norm_num), show (1:ℝ) / 2 * 2 = 1 by norm_num,
      dil_one_eq] at k
    exact k
  rw [step, h.spread_add (b.simpleOn_grF h.base h.block_mem hm) (b.fits_grF _)]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have hle := h.spread_grF_le hm
  have hc := h.spread_cadd_le hx' hy
  rw [cadd,spread_dil h.bot (by norm_num)] at hc
  linarith only [hle, hc, h.spread_add hx hs s]

end Separates
end Conjectures.Bsd.ShaAvActivationPrimer.Blocks

namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset

variable {D : Script} {S : SquareFull D} (t : TapeFull S) [v : Fact t.Valid]
    {N : ℕ} (b : Arr D.S (HFin (std N))) (r : ℝ)

lemma basis_small : IsBasisLattice {X | t.Small X} where
  top_mem := v.out.cheap_top.1
  bot_mem := v.out.cheap_bot.1
  infClosed _ _ h k := Tp.small_inf' t v.out h k
  supClosed _ _ h k := Tp.small_sup' t v.out h k

lemma sec_nil (X : t.Cut) : t.sec [] X = t.sat X := by
  funext w; simp only [TapeFull.sec,v.out.sol_nil,Pi.top_apply,top_inf_eq]

def surcharge (w : ℝ) (a : Fin N → ℝ) (X : t.Cut) :=
  r * len X - len (t.sat X w ⊓ mold b S w a)

lemma surcharge_bot (w a) : surcharge t b r w a ⊥ = 0 := by
  simp [surcharge,tape_sat_bot t v.out,len_bot]

lemma surcharge_separates (w a) :
    (t.blocks b).Separates {X | t.Small X} (surcharge t b r w a) where
  base := basis_small t
  block_mem i := (cheap_block b t i).1
  bot := surcharge_bot ..
  submod X _ Y _ := by
    let A := mold b S w a
    have e := len_val (t.sat X w ⊓ A) (t.sat Y w ⊓ A)
    rw [inf_inf_inf_comm, inf_idem, ← Pi.inf_apply, ← v.out.sat_inf] at e
    have h : t.sat X w ⊓ A ⊔ t.sat Y w ⊓ A ≤ t.sat (X ⊔ Y) w ⊓ A :=
      sup_le (inf_le_inf_right _ (tape_sat_mono t le_sup_left _))
        (inf_le_inf_right _ (tape_sat_mono t le_sup_right _))
    unfold surcharge
    linarith only [e, len_mono h, congrArg (r * ·) (len_val X Y)]
  sum_le_top := by
    have sp : (grid b S w).blocks.Split (mold b S w a) := Blocks.split_glue ..
    simp_rw [surcharge, sat_block b t]
    rw [Finset.sum_sub_distrib, ← sp.len_eq, ← Finset.mul_sum, (t.blocks b).mass,
      tape_sat_top t, Pi.top_apply, top_inf_eq]
    exact le_rfl

lemma ht_separates : (t.blocks b).Separates {X | t.Small X} t.ht where
  base := basis_small t
  block_mem i := (cheap_block b t i).1
  bot := v.out.cheap_bot.2
  submod _ h _ k := Tp.ht_submodular' t v.out h k
  sum_le_top := by simp only [(cheap_block b t _).2,Finset.sum_const_zero,v.out.cheap_top.2,le_refl]

variable {u w : ℝ} {a c : Fin N → ℝ} {X : t.Cut}

lemma surcharge_block {i} (h : X ≤ (t.blocks b).block i) (hw : a i ≤ w) :
    surcharge t b r w a X = r * len X - len (t.sat X (a i)) := by
  have e := tape_sat_mono t h w
  rw [sat_block b t] at e
  have he : (1:D.R) ≠ 0 := by
    intro he
    exact scalar_ne_zero (S := D.S) (G := Gate) (one_ne_zero (α := NSA.Hy D.K))
      (by rw [scalar_one, he])
  have p := v.out.comap_sat_scalar good_one (script_scalar_one D) he (script_wc_one hw) X
  rw [surcharge]
  nth_rw 1 [← inf_eq_left.mpr e]
  rw [inf_assoc, mold, Blocks.block_inf_glue, ← inf_assoc, inf_eq_left.mpr e,
    inf_comm, ← Hom.map_comap, p, Hom.len_map_of_injective (cab_send_one_inj S.toCabinetFull hw)]

lemma surcharge_map {f : D.R} (hg : f.Good D.n) (hi : Function.Injective (t.act f))
    (ha : ∀ i, a i ≤ u) (hc : ∀ i, c i ≤ w) (hw : u + f.cost D.n ≤ w)
    (hf : ∀ i j, let y := opBlockExact b i * f * opBlockExact b j
                 y ≠ 0 → a j + y.cost D.n ≤ c i) (X : t.Cut) :
    surcharge t b r w c ((t.act f).map X) ≤ surcharge t b r u a X := by
  rw [surcharge,surcharge,Hom.len_map_of_injective hi,sub_le_sub_iff_left,
    ← Hom.len_map_of_injective (send_inj t hg hi hw)]
  exact len_mono (le_inf ((Hom.map_mono _ inf_le_left).trans (tape_map_sat_le t v.out hg hw le_rfl))
    ((Hom.map_mono _ inf_le_right).trans (send_mold b S hg ha hc hw hf)))

variable [FlagTheory.{1}]
lemma surcharge_diff (hc : ∀ i, c i ≤ u) (hw : u ≤ w) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : t.Small X) (sx : (t.blocks b).Split X) :
    surcharge t b r u (fun i => c i - δ) X ≤ surcharge t b r w c X + δ := by
  suffices surcharge t b r u (fun i => c i - δ) X ≤ surcharge t b r w c X + δ * len X from
    this.trans (add_le_add le_rfl (mul_le_of_le_one_right hδ ((len_mono (le_top (a:=X))).trans_eq t.len_top)))
  rw [(surcharge_separates t b r u _).eq_sum hx sx,
    (surcharge_separates t b r w c).eq_sum hx sx,sx.len_eq,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [surcharge_block t b r inf_le_left ((sub_le_self _ hδ).trans (hc i)),
    surcharge_block t b r inf_le_left ((hc i).trans hw)]
  have h := v.out.len_sec_le [] (Tp.small_inf' t v.out (cheap_block b t i).1 hx) (sub_le_self (c i) hδ)
  rw [sec_nil t,sub_sub_cancel] at h
  linarith only [h]

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset
open Conjectures.Bsd.ShaAccessExact.SceneVExact (cut_warp_of_bijective)
open Set
variable [FlagTheory.{1}]

lemma piece_len {L : Type 1} [RankLat L] {ι : Type} [Fintype ι] (b : Blocks L ι)
    (i : ι) (x : F L) :
    PriceFixed.spread (fun U => len (b.block i ⊓ U)) x = len (b.piece i x) := by
  classical
  rw [← spread_len']
  unfold PriceFixed.spread
  congr 1
  funext r
  refine (PriceFixed.layer_eq (X:=F L) (f:=fun U : L => len (b.block i ⊓ U))
    (by simp [len_bot]) x r).trans (Eq.trans ?_ (PriceFixed.layer_eq len_bot (b.piece i x) r).symm)
  have e : len (cut (0 : F L) r) = ∑ j, len (b.block j ⊓ cut (0 : F L) r) :=
    (b.fits_zero r).len_eq
  rw [e,Blocks.piece,Blocks.cut_mix,b.len_glue,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

lemma cut_integrable {X : Type 1} [Flags X] {x : X}
    (hx : Simple x) (f : AR.Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure

lemma spread_compare {X : Type 1} [Flags X] {x y : X} {f : AR.Obj X → ℝ}
    (hx : Simple x) (hy : Simple y) (hf : f ⊥ = 0) {a b c : ℝ}
    (hab : a ≤ b) (cx : InCap a b x) (cy : InCap a b y)
    (hle : ∀ r, f (cut x r) ≤ f (cut y r) + c) :
    PriceFixed.spread f x - PriceFixed.spread f y ≤ (b - a) * c := by
  rw [hx.spread_eq hf cx,hy.spread_eq hf cy,add_sub_add_left_eq_sub,
    ← integral_sub (cut_integrable hx _) (cut_integrable hy _)]
  refine (integral_mono ((cut_integrable hx _).sub (cut_integrable hy _))
    (integrable_const c) (fun r => sub_le_iff_le_add'.mpr (hle r))).trans ?_
  simp [Real.volume_real_Ioc,hab]

lemma spread_limit {X : Type 1} [Flags X] {x : X} (hx : Simple x)
    {F : ℝ → AR.Obj X → ℝ} {f g : AR.Obj X → ℝ} (a : ℝ)
    (hF : ∀ i, F i ⊥ = 0) (hf : f ⊥ = 0) (hg : g ⊥ = 0)
    (ht : Tendsto (fun i => F i ⊤) atTop (𝓝 (f ⊤ + -a * g ⊤)))
    (h : ∀ r, Tendsto (fun i => F i (cut x r)) atTop (𝓝 (f (cut x r) + -a * g (cut x r)))) :
    Tendsto (fun i => PriceFixed.spread (F i) x) atTop (𝓝 (PriceFixed.spread f x - a * PriceFixed.spread g x)) := by
  obtain ⟨k,hk⟩ := simple_levels hx
  simp_rw [hk.spread_eq (hF _),hk.spread_eq hf,hk.spread_eq hg]
  convert (ht.const_mul k.lo).add (tendsto_finsetSum Finset.univ
    fun i _ => (h (k.val i.succ)).const_mul (k.jump i)) using 2
  rw [mul_add a,Finset.mul_sum,add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => ?_; ring

variable {D : Script} {S : SquareFull D} (t : TapeFull S) [v : Fact t.Valid]
    {N : ℕ} (b : Arr D.S (HFin (std N))) {s : Fin N → ℝ} {σ e : ℝ}

lemma tendsto_block {i} (hi : σ * s i ≤ e)
    {X} (hx : t.Small X) (hb : X ≤ (t.blocks b).block i) :
    Tendsto (fun r => surcharge t b r (r+e) (fun j => r + σ * s j) X)
      atTop (𝓝 (t.ht X + -(σ * s i) * len X)) := by
  have h := ((v.out.sec_growth [] hx).comp
    (tendsto_atTop_add_const_right _ (σ * s i) tendsto_id)).neg
  simp only [sec_nil t,Function.comp_def,tape_deg_nil,neg_neg,id_eq] at h
  refine (h.add_const _).congr (fun r => ?_)
  rw [surcharge_block t b r hb (by simpa)]
  ring

lemma tendsto_spread_surcharge {x : F t.Cut} (he : ∀ i, σ * s i ≤ e)
    (hx : SimpleOn' {X | t.Small X} x) (fx : (t.blocks b).Fits x) :
    Tendsto (fun r => PriceFixed.spread (surcharge t b r (r+e) (fun j => r + σ * s j)) x)
      atTop (𝓝 (PriceFixed.spread t.ht x - σ * pair x ((t.blocks b).flag s))) := by
  simp_rw [(surcharge_separates t b _ _ _).spread_eq_sum hx fx,
    (ht_separates t b).spread_eq_sum hx fx]
  rw [fx.pair_flag, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun i _ => ?_
  rw [← mul_assoc,← piece_len]
  have h {X} (hX : t.Small X) :=
    tendsto_block t b (he i) (Tp.small_inf' t v.out (cheap_block b t i).1 hX) inf_le_left
  exact spread_limit hx.simple _ (fun r => by rw [inf_bot_eq]; exact surcharge_bot ..)
    (by rw [inf_bot_eq];exact v.out.cheap_bot.2) (by simp [len_bot])
    (h v.out.cheap_top.1) (fun r => h (hx.mem r))

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset
namespace Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset
open Conjectures.Bsd.ShaAccessExact.SceneVExact (cut_warp_of_bijective)
variable {D : Script} {S : SquareFull D} (t : TapeFull S) [v : Fact t.Valid]
    {N : ℕ} (b : Arr D.S (HFin (std N))) {s : Fin N → ℝ} {σ : ℝ}
    [FlagTheory.{1}] {x : F t.Cut}

set_option maxHeartbeats 750000 in
lemma spread_ht_step {f : D.R} {a c δ : ℝ}
    (hg : f.Good D.n) (hi : Function.Bijective (t.act f))
    (hs : ∀ i, σ * s i ≤ 0) (hδ : 0 ≤ δ)
    (hf : ∀ i j, let y := opBlockExact b i * f * opBlockExact b j
                 y ≠ 0 → y.cost D.n ≤ σ * (s i - s j) + δ)
    (hx : SimpleOn' {X | t.Small X} x) (fx : (t.blocks b).Fits x)
    (ha : a ≤ c) (hcap : InCap a c ((t.blocks b).add x s)) :
    let z := (t.blocks b).step s (warp (t.act f)) x
    let R := (t.blocks b).flag s
    PriceFixed.spread t.ht z ≤ PriceFixed.spread t.ht x + σ * (pair z R - pair x R) + (c-a) * δ / 2 := by
  have hb := (ht_separates t b).block_mem
  have hT (x : F t.Cut) (hx : SimpleOn' {U : t.Cut | t.Small U} x) :
      SimpleOn' {U : t.Cut | t.Small U} (warp (t.act f) x) :=
    by
      refine ⟨simple_warpV _ hx.simple,fun r => ?_⟩
      rw [cut_warp_of_bijective _ _ hi]
      exact v.out.small_map hg (hx.mem r)
  have hz := (t.blocks b).simpleOn_step (basis_small t) hb s hT hx
  have hy := (t.blocks b).simpleOn_add (basis_small t) hb hx s
  have he i := (hs i).trans (OpAlg.Good.cost_nonneg hg)

  intro z R
  suffices PriceFixed.spread t.ht z - σ * pair z R ≤
    PriceFixed.spread t.ht x - σ * pair x R + (c-a) * δ / 2 by linarith only [this]
  refine le_of_tendsto_of_tendsto'
    (tendsto_spread_surcharge t b he hz (Blocks.fits_step _ _ _ _))
    ((tendsto_spread_surcharge t b he hx fx).add_const _) fun r => ?_
  refine ((surcharge_separates t b _ _ _).spread_step_le hx fx (hT _ hy)).trans ?_
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine spread_compare (hT _ hy).simple hy.simple (surcharge_bot ..) ha
    (cap_warpV _ hcap) hcap fun u => ?_
  rw [cut_warp_of_bijective _ _ hi]
  have hw i : r + σ * s i ≤ r := by simpa using hs i
  have hv : r ≤ r + f.cost D.n := by simpa using (OpAlg.Good.cost_nonneg hg)
  refine le_trans ?_ (surcharge_diff t b r hw hv hδ (hy.mem u) (Blocks.fits_add ..))
  refine surcharge_map t b r hg hi.1 (fun i => (sub_le_self _ hδ).trans (hw i))
    (fun i => (hw i).trans hv) le_rfl ?_ _
  intro i j y hy
  linarith only [hf i j hy]

end Conjectures.Bsd.ShaAvActivationPrimer.Arch.Offset

