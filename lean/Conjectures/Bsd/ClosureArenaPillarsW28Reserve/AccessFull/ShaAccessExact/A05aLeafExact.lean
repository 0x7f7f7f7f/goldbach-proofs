import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A04SceneAndInterfaces

/-!
`ShaAccessExact.A05aLeafExact`:
Leaf-scene support lemmas for `A05AccessWinFullFixed` (standard axioms only):
- reading/meter facts: `variance_read_lx`, `read_clip_lx`, `act_preserves_read_lx`,
  `reading_supported_lx`, `mark_shift_lx`, `lives_round_lx`;
- block pairing: `pair_eq_prod_lx`, `pair_eq_prod₂_lx`, `block_pair_eq_lx`;
- `ChiExact.nearV_of_tail_lx` (clip-tail variant of `ChiExact.nearV_of_law`);
- scene lemmas `near_lx`, `fixed_lx` (the `SceneVExact.near` / `.fixed` facts that
  `A04` documents but does not define).
Proofs adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
(`ShaAV/SF/Chi/{Dose,Score}.lean`, `ShaFiniteness/Flags/LayeredEq.lean`,
`ShaFiniteness/Tensor/BlockAlgebra.lean`) via the upstreamport `ShaV2AccessVFixed` port.
-/

noncomputable section

namespace Conjectures.Bsd.ShaAccessExact

open scoped BigOperators Topology NNReal
open Filter MeasureTheory ProbabilityTheory Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
  (cut_ext' push_cut gateAct_cut' exists_maxFlat_pair' Simple
   grade_toPush embed_toPush riso_embed embed_dist_push_sq embed_pair_push
   antitone_cut' tail_displ')
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

section LeafAux

lemma varianceBits_nonneg_lx (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma varianceBits_zero_lx : varianceBits 0 = 0 := by simp [varianceBits]

lemma varianceBits_ones_lx (S : Finset ℕ) :
    varianceBits (ones S) = S.card * Real.log 2 := by
  have hsupp : (ones S).support = S := by
    ext i
    simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hval : ∀ i ∈ S, (ones S) i = 1 := by
    intro i hi
    simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply, hi]
  rw [varianceBits, hsupp, Finset.sum_congr rfl (fun i hi => by rw [hval i hi]), one_pow,
    Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm]

lemma presents_card_lx {α : Type*} [Finite α] {r : TapeBits → α} {g : Gate} {S : Finset ℕ}
    (p : Presents r g S) : (2 : ℕ) ^ S.card ≤ Nat.card α := by
  classical
  let pad (x : S → Bool) : TapeBits := fun i => if hi : i ∈ S then x ⟨i,hi⟩ else false
  have inj : Function.Injective (fun x => r (g (pad x))) := by
    intro x y e
    have k := (p (pad x) (pad y)).mpr e
    funext i
    simpa only [pad, dif_pos i.prop] using k i i.prop
  simpa only [Fintype.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_coe] using
    (Nat.card_le_card_of_injective _ inj)

lemma variance_read_lx {α : Type*} [Finite α] (r : TapeBits → α) :
    varianceBits (reading r).vec ≤ Real.log (Nat.card α) := by
  unfold reading
  split
  · rename_i spec
    let I := spec.choose_spec.choose
    have hs := presents_card_lx spec.choose_spec.choose_spec.1
    have h₀ : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
    have h₁ : (2 : ℝ) ^ I.card ≤ Nat.card α := by exact_mod_cast hs
    have h := Real.log_le_log h₀ h₁
    rw [Real.log_pow] at h
    change varianceBits (ones I) ≤ _
    rw [varianceBits_ones_lx]
    exact h
  · change varianceBits 0 ≤ _
    rw [varianceBits_zero_lx]
    haveI : Nonempty α := ⟨r (fun _ => false)⟩
    exact Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α := α)))

variable [FlagTheory.{1}] {X : Type 1} [Flags X]

lemma dist_gateAct_lx (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    dist (gateAct ρ g x) (gateAct ρ g y) = dist x y := by
  have h := embed_dist_push_sq (riso_embed (ρ g)) x y
  rw [one_mul] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

lemma gateAct_clip_lx (ρ : GateAction (Obj X)) (g : Gate) (x : X) (a b : ℝ) :
    gateAct ρ g (clip x a b) = clip (gateAct ρ g x) a b := by
  refine cut_ext' fun t => ?_
  rw [gateAct_cut']
  unfold clip
  rw [Conjectures.Bsd.PriceFixed.cut_sup', Conjectures.Bsd.PriceFixed.cut_inf',
    Conjectures.Bsd.PriceFixed.cut_sup', Conjectures.Bsd.PriceFixed.cut_inf', gateAct_cut',
    Conjectures.Bsd.PriceFixed.cut_anchor', Conjectures.Bsd.PriceFixed.cut_anchor']
  rw [OrderIso.map_sup, OrderIso.map_inf]
  split_ifs <;> simp [OrderIso.map_top, OrderIso.map_bot]

lemma read_clip_lx {α : Type*} [Finite α] (m : Meter X) (r : TapeBits → α)
    (one : rate X = 1) {a : ℝ} (ha : 0 < a) :
    dist (m.read r) (clip (m.read r) (-a) a) ^ 2 ≤
      1e6 * Real.log (Nat.card α) ^ 4 / a ^ 6 := by
  have h := gaussian_clip_weighted_exact (m.dial_law (reading r).vec) rate_nonneg ha
  rw [one, one_mul, Real.coe_toNNReal _ (varianceBits_nonneg_lx _)] at h
  unfold Meter.read Meter.eval Meter.act
  rw [← gateAct_clip_lx, dist_gateAct_lx]
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (varianceBits_nonneg_lx _) (variance_read_lx r) _)
      (by norm_num)) (by positivity))

lemma act_preserves_read_lx (m : Meter X) {α : Type*}
    (r : TapeBits → α) (g : Gate) (h : ∀ w, r (g w) = r w) :
    m.act g (m.read r) = m.read r := by
  unfold Meter.read reading
  split
  · rename_i spec
    let k := spec.choose
    let S := spec.choose_spec.choose
    have pr : Presents r k S := spec.choose_spec.choose_spec.1
    have e (w : TapeBits) : r (k ((k⁻¹ * g * k) w)) = r (k w) := by
      rw [← Gate.mul_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, Gate.mul_apply, h]
    have f := m.pos S S (k⁻¹ * g * k) (by
      intro x y
      rw [pr x y, pr ((k⁻¹ * g * k) x) ((k⁻¹ * g * k) y), e, e])
    change gateAct m.action g (gateAct m.action k (m.dial (ones S))) = gateAct m.action k _
    rw [← Conjectures.Bsd.PriceFixed.gateAct_mul' , show g * k = k * (k⁻¹ * g * k) by group, Conjectures.Bsd.PriceFixed.gateAct_mul', f]
  · change gateAct m.action g (gateAct m.action _ (m.dial 0)) = gateAct m.action _ (m.dial 0)
    rw [m.dial_zero, Conjectures.Bsd.PriceFixed.gateAct_zero', Conjectures.Bsd.PriceFixed.gateAct_zero']

omit [FlagTheory.{1}] in
lemma scaled_clip_lx [FlagTheory.{1}] (x : X) {H P L E : ℝ} (hh : 0 < H) (hp : 0 < P) (he : 0 ≤ E)
    (hv : E ≤ L * H)
    (hg : dist x (clip x (-(Real.sqrt H * P)) (Real.sqrt H * P)) ^ 2 ≤
      1e6 * E ^ 4 / (Real.sqrt H * P) ^ 6) :
    dist (clip (dil (Real.sqrt H)⁻¹ x) (-P) P) (dil (Real.sqrt H)⁻¹ x) ^ 2 ≤
      1e6 * (E / H) ^ 4 / P ^ 6 := by
  have hr := Real.sqrt_pos.mpr hh
  have h₁ : (Real.sqrt H)⁻¹ * (Real.sqrt H * P) = P := inv_mul_cancel_left₀ hr.ne' _
  have heq := dil_clip (inv_pos.mpr hr).le x (-(Real.sqrt H * P)) (Real.sqrt H * P)
  rw [mul_neg, h₁] at heq
  rw [dist_comm, ← heq, dist_dil (inv_pos.mpr hr).le, mul_pow]
  refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans (le_of_eq ?_)
  have hs2 : Real.sqrt H ^ 2 = H := Real.sq_sqrt hh.le
  field_simp
  have h8 : Real.sqrt H ^ 8 = H ^ 4 := by rw [show 8 = 2 * 4 by decide, pow_mul, hs2]
  have h6 : Real.sqrt H ^ 6 = H ^ 3 := by rw [show 6 = 2 * 3 by decide, pow_mul, hs2]
  try rw [h8]
  try rw [h6]
  try rw [hs2]
  ring

end LeafAux

section LeafAux2

variable [FlagTheory.{1}]

lemma lives_round_lx {X : Type 1} [Flags X] {D : CompleteSublattice (Obj X)} {x : X}
    (h : Lives D x) (g : Levels) : Lives D (g.round x) := by
  intro t
  have hs := Levels.supports_round g x
  cases t using g.cases with
  | lo hk => rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.lo hs hk]; exact D.top_mem
  | hi hk => rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.hi hs hk]; exact D.bot_mem
  | gap i hl hr =>
    rw [Conjectures.Bsd.ShaAvImpossibleV1.Levels.Supports'.gap hs i hl hr, Levels.cut_round]
    exact h _

lemma pair_eq_prod_lx [TapeTheoryFull] [ShaOpsExactSupportsFull.BasicPriceTheoryExact]
    {X : Type 1} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y := by
  have hf := Conjectures.Bsd.PriceFixed.Layered.pair_left y
  have hg : Conjectures.Bsd.PriceFixed.Layered (fun x : X => len y * len x) :=
    Conjectures.Bsd.PriceFixed.Layered.len.const_mul (len y)
  have htop : pair (ind (⊤ : Obj X)) y = len y * len (ind (⊤ : Obj X)) := by
    rw [Cross.Dose.ind_top_anchor, Conjectures.Bsd.ShaAvImpossibleV1.AR.pair_comm, pair_anchor,
      len_anchor, hr]
    ring
  have hle := hf.le hg htop x (fun t => by rw [h t, Conjectures.Bsd.PriceFixed.len_ind', mul_comm])
  have hge := hg.le hf htop.symm x (fun t => by
    rw [h t, Conjectures.Bsd.PriceFixed.len_ind', mul_comm])
  rw [mul_comm]
  exact le_antisymm hle hge

lemma pair_eq_prod₂_lx [TapeTheoryFull] [ShaOpsExactSupportsFull.BasicPriceTheoryExact]
    {X : Type 1} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod_lx hr x y (fun s => ?_)
  rw [Conjectures.Bsd.ShaAvImpossibleV1.AR.pair_comm, mul_comm,
    ← Conjectures.Bsd.PriceFixed.len_ind' (cut x s)]
  exact pair_eq_prod_lx hr _ _ fun t => by
    rw [Conjectures.Bsd.PriceFixed.pair_ind', Conjectures.Bsd.PriceFixed.len_ind', inf_comm, h,
      mul_comm]

lemma block_pair_eq_lx [TapeTheoryFull] [ShaOpsExactSupportsFull.BasicPriceTheoryExact]
    {L : Type 1} [RankLat L] (S : BlockSystem L) {A B : Set ℕ}
    (h : Disjoint A B) {x y : F L} (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂_lx ((Conjectures.Bsd.PriceFixed.rate_F' L).trans S.total_eq) x y
    fun _ _ => S.indep h (hx _) (hy _)

end LeafAux2

lemma reading_supported_lx {α : Type*} {r : TapeBits → α} {A : Set ℕ} (h : DependsOn r A) :
    (reading r).On A := by
  unfold reading
  split
  · rename_i spec
    exact spec.choose_spec.choose_spec.2 A h
  · exact ⟨⟨fun w i _ => rfl, fun x y hxy => hxy⟩, by simp⟩

theorem mark_shift_lx {u : ParamV} {M : Type} (l : LayoutV u M) (f : M → pΓ u) (w : TapeBits) :
    l.mark (l.shift f w) = l.mark w := by
  let r := l.y.prod l.mark l.disj
  let p := r w
  exact congrArg Prod.snd (r.put_apply w (p.1 - f p.2, p.2))

namespace ChiExact

lemma nearV_alg_lx {s P L v : ℝ} (hs : 0 < s) (hP : 0 < P) (hL : 0 < L)
    (hv_nn : 0 ≤ v) (hv_le : v ≤ L ^ (0.001 : ℝ)) (hP2 : 2 ≤ P)
    (hL1 : 1 ≤ L) (hbig : 4e6 * L ^ 3 ≤ P ^ 2) :
    s / P ^ 2 + s * P * L * Real.sqrt (1e6 * v ^ 4 / P ^ 6) ≤ s / P := by
  have hLr4 : (L ^ (0.001 : ℝ)) ^ 4 ≤ L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    calc L ^ ((0.001 : ℝ) * 4) ≤ L ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      _ = L := Real.rpow_one L
  have h2 : s * P * L * Real.sqrt (1e6 * v ^ 4 / P ^ 6) ≤ s / (2 * P) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc (s * P * L) ^ 2 * (1e6 * v ^ 4 / P ^ 6)
        ≤ (s * P * L) ^ 2 * (1e6 * (L ^ (0.001 : ℝ)) ^ 4 / P ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv_nn hv_le 4) (by norm_num))
            (by positivity)) (sq_nonneg _)
      _ ≤ (s * P * L) ^ 2 * (1e6 * L / P ^ 6) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLr4 (by norm_num)) (by positivity)) (sq_nonneg _)
      _ = (s / (2 * P)) ^ 2 * (4e6 * L ^ 3 / P ^ 2) := by field_simp [hP.ne']; ring
      _ ≤ (s / (2 * P)) ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hbig) (sq_nonneg _)
      _ = (s / (2 * P)) ^ 2 := by ring
  have h1 : s / P ^ 2 ≤ s / (2 * P) :=
    div_le_div_of_nonneg_left hs.le (by positivity) (by nlinarith)
  calc s / P ^ 2 + s * P * L * Real.sqrt (1e6 * v ^ 4 / P ^ 6)
      ≤ s / (2 * P) + s / (2 * P) := by linarith
    _ = s / P := by ring

lemma nearV_of_tail_lx [FlagTheory.{1}] {L : Type 1} [RankLat L] {u : ParamV} {q : ℚ}
    {y : F L} {vv : ℝ} (hvv_nn : 0 ≤ vv) (hvv_le : vv ≤ u.L ^ (0.001 : ℝ))
    (htail_sq : dist (clip y (-bigP u) (bigP u)) y ^ 2 ≤ 1e6 * vv ^ 4 / (bigP u) ^ 6)
    (hone : rate (F L) = 1) :
    dist (shift (chargeV u q y) (cashV u q)) (dil (multV u q) y) ≤ scale q / u.P := by
  let g := gridV u q
  have hm : 0 < multV u q := mult_posV u q
  have hP : 0 < bigP u := bigP_pos u
  have hL : 0 < u.L := pL_pos_V u
  have hs : 0 < scale q := scale_pos q
  have hclip_eq :
      shift (clip (shift (dil (multV u q) y) (-cashV u q)) (-(2 * cashV u q)) 0) (cashV u q) =
      dil (multV u q) (clip y (-bigP u) (bigP u)) := by
    have ha : -(2 * cashV u q) = multV u q * (-bigP u) + (-cashV u q) := by unfold cashV; ring
    have hb : (0 : ℝ) = multV u q * bigP u + (-cashV u q) := by unfold cashV; ring
    rw [ha, hb, ← shift_clip, ← dil_clip hm.le, shift_shift, neg_add_cancel, shift_zero]
  have hstep1 : dist (shift (chargeV u q y) (cashV u q))
      (dil (multV u q) (clip y (-bigP u) (bigP u))) ≤ g.mesh := by
    rw [← hclip_eq, dist_shift]
    have hrc : dist (g.round (shift (dil (multV u q) y) (-cashV u q)))
        (clip (shift (dil (multV u q) y) (-cashV u q)) g.lo g.hi) ≤
        Real.sqrt (rate (F L)) * g.mesh :=
      Levels.dist_round_clip g _
    rw [show g.lo = -(2 * cashV u q) from loV u q, hiV, hone, Real.sqrt_one, one_mul] at hrc
    exact hrc
  have htail_lin : dist (dil (multV u q) (clip y (-bigP u) (bigP u))) (dil (multV u q) y) ≤
      scale q * bigP u * u.L * Real.sqrt (1e6 * vv ^ 4 / (bigP u) ^ 6) := by
    rw [dist_dil hm.le]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le htail_sq) hm.le
  have hX1e9 : (1e9 : ℝ) ≤ u.X := pConst_le_X_V u (by norm_num : (1e9 : ℝ) ≤ 1e90)
  have hX100 : u.X ^ 100 ≤ bigP u := by
    unfold bigP
    calc u.X ^ 100 = u.X ^ (100 : ℝ) := by norm_cast
      _ ≤ u.X ^ (100 * (1 + (u.dim : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (pOne_lt_X u.base).le
          (by nlinarith [Nat.cast_nonneg (α := ℝ) u.dim])
  have hbig : 4e6 * u.L ^ 3 ≤ (bigP u) ^ 2 := by
    have hL3 : u.L ^ 3 ≤ (100 * u.X) ^ 3 := pow_le_pow_left₀ hL.le (pL_le_X u.base) 3
    have hX4 : 4e6 * (100 * u.X) ^ 3 ≤ u.X ^ 200 := by
      have hX197 : (4e12 : ℝ) ≤ u.X ^ 197 := by
        calc (4e12 : ℝ) ≤ u.X ^ 2 := by nlinarith
          _ ≤ u.X ^ 197 := pow_le_pow_right₀ (pOne_lt_X u.base).le (by norm_num)
      calc 4e6 * (100 * u.X) ^ 3 = 4e12 * u.X ^ 3 := by ring
        _ ≤ u.X ^ 197 * u.X ^ 3 := mul_le_mul_of_nonneg_right hX197 (by positivity)
        _ = u.X ^ 200 := by ring
    calc 4e6 * u.L ^ 3 ≤ 4e6 * (100 * u.X) ^ 3 := mul_le_mul_of_nonneg_left hL3 (by norm_num)
      _ ≤ u.X ^ 200 := hX4
      _ = (u.X ^ 100) ^ 2 := by ring
      _ ≤ (bigP u) ^ 2 := pow_le_pow_left₀ (by positivity) hX100 2
  have hP2 : 2 ≤ bigP u := by
    have : (2 : ℝ) ≤ u.X ^ 100 := by
      calc (2 : ℝ) ≤ u.X := by linarith
        _ = u.X ^ 1 := by ring
        _ ≤ u.X ^ 100 := pow_le_pow_right₀ (pOne_lt_X u.base).le (by norm_num)
    linarith
  have hL1 : 1 ≤ u.L := pConst_le_L u.base (by norm_num : (1 : ℝ) ≤ 1e90)
  have htri := dist_triangle (shift (chargeV u q y) (cashV u q))
    (dil (multV u q) (clip y (-bigP u) (bigP u))) (dil (multV u q) y)
  have halg := nearV_alg_lx hs hP hL hvv_nn hvv_le hP2 hL1 hbig
  rw [pP_eq_bigP]
  have hmesh : g.mesh ≤ scale q / (bigP u) ^ 2 := uniformGrid_mesh_le ..
  linarith


end ChiExact

section SceneAux

local instance actDataNF_lx {u : ParamV} (d : ActDataV u) : NumberField d.K := d.nf
local instance actDataGal_lx {u : ParamV} (d : ActDataV u) : IsGalois ℚ d.K := d.gal

variable [TapeTheoryFull] [FlagTheory.{1}] {u : ParamV} {d : ActDataV u} (c : SceneVExact d)

lemma state_rate_lx : rate c.S.toFoldedSqFull.State = 1 :=
  (Conjectures.Bsd.PriceFixed.rate_F' _).trans c.S.toFoldedSqFull.total_cut

lemma marker_tail_lx (v : VPlace d.K d.arena.p) :
    dist (clip (c.marker v) (-bigP u) (bigP u)) (c.marker v) ^ 2 ≤
      1e6 * (Real.log (Nat.card c.α) / u.h) ^ 4 / bigP u ^ 6 := by
  haveI : Finite c.α := (c.balanced v).finite
  have hh : 0 < u.base.h := ph_pos u.base
  have hP := bigP_pos u
  exact scaled_clip_lx _ hh hP (Real.log_natCast_nonneg _) c.entropy_hi
    (read_clip_lx c.S.meter (c.tag v ∘ c.l.mark) (state_rate_lx c)
      (mul_pos (Real.sqrt_pos.mpr hh) hP))

lemma near_lx (v : VPlace d.K d.arena.p) :
    dist (shift (c.dose.Q v) c.cash) (c.target v) ≤ scale c.q / u.P := by
  rw [c.cash_eq]
  have hvv_nn : 0 ≤ Real.log (Nat.card c.α) / u.h :=
    div_nonneg (Real.log_natCast_nonneg _) (ph_pos u.base).le
  have hvv_le : Real.log (Nat.card c.α) / u.h ≤ u.L ^ (0.001 : ℝ) :=
    (div_le_iff₀ (ph_pos u.base)).mpr c.entropy_hi
  exact ChiExact.nearV_of_tail_lx (q := c.q) (y := c.marker v) hvv_nn hvv_le
    (marker_tail_lx c v) (state_rate_lx c)

lemma fixed_lx {g : Gate} (h : ∀ w, c.l.mark (g w) = c.l.mark w) : c.dose.Fixed g := by
  intro v
  rw [← c.S.action]
  change gateAct c.S.meter.action g (ChiExact.chargeV u c.q (c.marker v)) =
    ChiExact.chargeV u c.q (c.marker v)
  unfold ChiExact.chargeV SceneVExact.marker
  rw [gateAct_round_exact, gateAct_shift_exact,
    gateAct_dil_exact _ _ (ChiExact.mult_posV u c.q).le,
    gateAct_dil_exact _ _ (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  rw [show gateAct c.S.meter.action g (c.S.meter.read (c.tag v ∘ c.l.mark)) =
      c.S.meter.read (c.tag v ∘ c.l.mark) from
    act_preserves_read_lx c.S.meter _ g (fun w => congrArg (c.tag v) (h w))]

end SceneAux

end Conjectures.Bsd.ShaAccessExact
