import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV01AccountToPulse

/-!
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
ShaAV/SF/Activation on the exact-price model.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators Topology
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.PriceFixed
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAvActivationPrimer
open Conjectures.Bsd.ShaAccessExact

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

variable {u : ParamV} {d : ActDataV u}
local instance DNF2 (a : ActDataV u) : NumberField a.K := a.nf
local instance DGal2 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance DHidx2 (a : ActDataV u) : NSA.HIdx a.S := a.idx


/-! ## SceneSite and Show -/
variable [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)
abbrev State := FoldedSqFull.State c.S.toFoldedSqFull

lemma embed : Embed (actSlot c.q).width (realize c.S.toFoldedSqFull c.slot) :=
  embed_realize c.S.toFoldedSqFull c.slot

variable (x y : c.State)

lemma cut_show (t : ℝ) :
    cut (c.showFlag x) t = realize c.S.toFoldedSqFull c.slot (cut x t) :=
  push_cut (embed_toPush c.embed) x t

lemma dist_sq_show :
    dist (c.showFlag x) (c.showFlag y) ^ 2 = (actSlot c.q).width * dist x y ^ 2 :=
  embed_dist_push_sq (X := c.State) (Y := c.Flag) c.embed x y

lemma size_show : size (c.showFlag x) = √((actSlot c.q).width) * size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt c.embed.nonneg]
  exact embed_size_push_sq (X := c.State) (Y := c.Flag) c.embed x

lemma len_show : len (c.showFlag x) = (actSlot c.q).width * len x :=
  grade_len_push (X := c.State) (Y := c.Flag) c.embed.toGrade x

lemma pair_show :
    pair (c.showFlag x) (c.showFlag y) = (actSlot c.q).width * pair x y :=
  embed_pair_push (X := c.State) (Y := c.Flag) c.embed x y

lemma show_zero : c.showFlag 0 = 0 :=
  push_zero' (X := c.State) (Y := c.Flag) (embed_toPush c.embed)

lemma show_shift (r : ℝ) : c.showFlag (shift x r) = shift (c.showFlag x) r :=
  push_shift' (X := c.State) (Y := c.Flag) (embed_toPush c.embed) x r

lemma show_dil (r : ℝ) : c.showFlag (dil r x) = dil r (c.showFlag x) :=
  push_dil' (X := c.State) (Y := c.Flag) (embed_toPush c.embed) r x

theorem show_chord (t : unitInterval) :
    c.showFlag (chord x y t) = chord (c.showFlag x) (c.showFlag y) t := by
  apply eq_chord
  · refine le_of_sq_le_sq ?_ (mul_nonneg t.property.1 dist_nonneg)
    rw [c.dist_sq_show, dist_chord_left, mul_pow, mul_pow, c.dist_sq_show]
    exact le_of_eq (by ring)
  · refine le_of_sq_le_sq ?_ (mul_nonneg (sub_nonneg.mpr t.property.2) dist_nonneg)
    rw [c.dist_sq_show, dist_chord_right, mul_pow, mul_pow, c.dist_sq_show]
    exact le_of_eq (by ring)

lemma show_cadd : c.showFlag (cadd x y) = cadd (c.showFlag x) (c.showFlag y) := by
  rw [cadd_eq, cadd_eq, show_dil, show_chord]

/-! ## Freshness and motion of the operator -/

def Fresh (w : WorkshopV d (scale c.q)) (X : c.Cut) : Prop :=
  ∀ ⦃T : d.script.Bop⦄, scriptBopRat d.script T → (∀ σ, Op.Pure (T σ)) →
    (∀ σ, OnPort w.probe (T σ)) → (c.P.act T).Stable X

variable {c} {X Y : c.Cut} {w : WorkshopV d (scale c.q)}

lemma Fresh.top : c.Fresh w ⊤ := fun _ _ _ _ => Stage.Obj.Hom.Stable.top
lemma Fresh.bot : c.Fresh w ⊥ := fun _ _ _ _ => Stage.Obj.Hom.Stable.bot
lemma Fresh.inf (h : c.Fresh w X) (k : c.Fresh w Y) : c.Fresh w (X ⊓ Y) :=
  fun _ a b e => (h a b e).inf (k a b e)
lemma Fresh.sup (h : c.Fresh w X) (k : c.Fresh w Y) : c.Fresh w (X ⊔ Y) :=
  fun _ a b e => (h a b e).sup (k a b e)

variable (c) in
structure Operator (w : WorkshopV d (scale c.q)) (T : d.script.Bop) : Prop where
  eligible (σ) : Eligible d.n c.l.safe (T σ)
  onPool (σ) : OnPort w.pool (T σ)

lemma Operator.rat {T : d.script.Bop} (h : c.Operator w T) : scriptBopRat d.script T :=
  fun σ => (h.eligible σ).rat

lemma operator {T : d.script.Bop} {J : ArchKitV d.arena} {s : SwitchV d.arena c.M}
    (spec : SpecsV w J c.l s T) : c.Operator w T := ⟨spec.eligible, spec.onPool⟩

/-! ## Precision and the charged screen -/

omit [TapeTheoryFull] [FlagTheory] in
theorem lo_large (d : ActDataV u) (q : ℚ) {a : ℝ} (ha : 8 * scale q * u.P ≤ a) :
    u.P ≤ (actSlot q).lo d.arena.p a := by
  have hs := scale_pos q
  have hp := bigP_pos u
  rw [pP_eq_bigP] at ha ⊢
  have he : (actSlot q).err d.arena.p = Real.log d.arena.p.val := by
    change scale q * _ / scale q = _
    rw [mul_div_cancel_left₀ _ hs.ne']
  rw [Stamp.lo, he, le_sub_iff_add_le, le_min_iff]
  have hb : (actSlot q).b ≤ 2 * scale q := (actSlot q).b_le
  have hpp := d.arena.p_small
  rw [pP_eq_bigP] at hpp
  constructor
  · rw [le_div_iff₀ (actSlot q).pos]
    change _ * scale q ≤ _
    nlinarith only [ha, mul_le_mul_of_nonneg_right hpp hs.le, mul_pos hs hp]
  · rw [le_div_iff₀ (actSlot q).toBand.pos']
    refine (mul_le_mul (add_le_add le_rfl hpp) hb (actSlot q).toBand.pos'.le
        (by positivity)).trans ?_
    nlinarith only [ha, mul_pos hs hp]

variable (c)

lemma day_rate (w : FinEmb d.K d.arena.p) :
    total ((c.dose.can c.slot c.slot.val.width).bar ⟨d.arena.p, VPlace.mk w⟩ (bigP u)).Cut =
      u.P * (actSlot c.q).width := by
  have h := (c.screen_grade w).len_eq ⊤
  rw [(c.screen_grade w).top] at h
  exact h.trans (congrArg (u.P * ·) c.vol)

lemma screen_size (w : FinEmb d.K d.arena.p) (Z : c.Flag) :
    dist (c.screen w Z) (c.screen w 0) ^ 2 ≤ u.P * dist Z 0 ^ 2 :=
  push_dist_sq_le (X := c.Flag) (Y := c.ScreenFlag w)
    (grade_toPush (c.screen_grade w)) Z 0

/-! ## Uncolored cuts -/

def Still (I : Finset ℕ) (X : c.Cut) : Prop :=
  ∀ g : Gate, Based g (I : Set ℕ)ᶜ → (c.P.vert (Op.gate g)).Stable X

variable {c} {I J : Finset ℕ}

lemma Still.inf (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊓ Y) :=
  fun g hg => (h g hg).inf (k g hg)

lemma Still.sup (h : c.Still I X) (k : c.Still I Y) : c.Still I (X ⊔ Y) :=
  fun g hg => (h g hg).sup (k g hg)

lemma Still.route (h : c.Still I X) {g : Gate} (hg : Based g (I : Set ℕ)ᶜ) :
    (c.P.act (gatesFixed d.script (fun _ => g))).map X = X := by
  have hle : (c.P.act (gatesFixed d.script (fun _ => g))).map X ≤ X := h g hg
  exact eq_of_len_eq hle (Stage.Obj.Hom.len_map_of_injective
    (act_gatesFixed_bijective c.P.toBAction (fun _ => g)).1 _)

variable [ShaOpsExactSupportsFull.PriceTheoryExact]

def Marker (c : SceneVExact d) (J : Finset ℕ) (x : c.State) : Prop :=
  ∃ y : VPlace d.K d.arena.p → c.State, (∀ v, c.S.meter.Ch J (y v)) ∧ c.site.price y = x

structure Uncolored (c : SceneVExact d) (I J : Finset ℕ) (X : c.Cut) : Prop where
  still : c.Still I X
  zero {x : c.State} (h : c.Marker J x) : pair (c.showFlag x) (ind X : c.Flag) = 0

lemma Marker.ch {x : c.State} (h : c.S.meter.Ch J x) : c.Marker J x := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨_, fun _ => ⟨z, hz, rfl⟩, c.site.law.diag z⟩

end Conjectures.Bsd.ShaAccessExact.SceneVExact



namespace Conjectures.Bsd.ShaAccessExact.SceneVExact

/-! ## Restriction kernels and the depth flag -/

open Stage.Obj
open Conjectures.Bsd.ShaAvActivationPrimer.Budget

section Restriction
variable {D : Script} (S : SquareFull D)

theorem res_self (s : S.menu) (x : (S.slot s).obj) : S.res s s x = x := by
  obtain ⟨w, he⟩ := S.surj s
  obtain ⟨y, rfl⟩ := he x
  have e := S.res_ev (s := s) (t := s) ⟨rfl, le_rfl⟩ w
  exact DFunLike.congr_fun e y

theorem res_trans {s t v : S.menu} (ht : t.val.Thin s.val) (hv : v.val.Thin t.val)
    (x : (S.slot s).obj) : S.res t v (S.res s t x) = S.res s v x := by
  obtain ⟨w, he⟩ := S.surj s
  obtain ⟨y, rfl⟩ := he x
  have e1 : S.res s t (S.ev s w y) = S.ev t w y := DFunLike.congr_fun (S.res_ev ht w) y
  have e2 : S.res t v (S.ev t w y) = S.ev v w y := DFunLike.congr_fun (S.res_ev hv w) y
  have e3 : S.res s v (S.ev s w y) = S.ev v w y :=
    DFunLike.congr_fun (S.res_ev (s := s) (t := v) ⟨hv.1.trans ht.1, hv.2.trans ht.2⟩ w) y
  rw [e1, e2, e3]

theorem suffix_some (s t : S.menu) (h : t.val.Thin s.val) :
    S.suffix s (some t.val) = (S.res s t).ker := by
  rw [CabinetFull.suffix, Fee.request, dif_pos (show t.val ∈ S.menu ∧ t.val.Thin s.val from ⟨t.property, h⟩)]
  rfl

theorem suffix_self (s : S.menu) : S.suffix s (some s.val) = ⊥ := by
  rw [suffix_some S s s ⟨rfl, le_rfl⟩]
  apply bot_unique
  intro x hx
  exact Cut.mem_bot.mpr ((res_self S s x).symm.trans (Hom.mem_ker.mp hx))

theorem suffix_anti {s t v : S.menu} (hv : v.val.Thin t.val) (ht : t.val.Thin s.val) :
    S.suffix s (some t.val) ≤ S.suffix s (some v.val) := by
  rw [suffix_some S s t ht, suffix_some S s v ⟨hv.1.trans ht.1, hv.2.trans ht.2⟩]
  intro x hx
  apply Hom.mem_ker.mpr
  rw [← res_trans S ht hv x, Hom.mem_ker.mp hx, map_zero]

theorem stable_suffix (s : S.menu) (t : Option Stamp) {T : D.Bop}
    (hr : scriptBopRat D T) : ((S.slot s).act T).Stable (S.suffix s t) := by
  cases t with
  | none => exact Hom.Stable.top
  | some t =>
    rw [CabinetFull.suffix, Fee.request]
    split
    · rename_i h
      let v : S.menu := ⟨t,h.1⟩
      change ((S.slot s).act T).Stable (S.res s v).ker
      refine Hom.map_le.mpr fun x hx => Hom.mem_ker.mpr ?_
      have e := DFunLike.congr_fun (S.res_act (s := s) (t := v) h.2 hr) x
      rw [Hom.comp_apply, Hom.comp_apply, Hom.mem_ker.mp hx, map_zero] at e
      exact e
    · exact Hom.Stable.top

theorem mask_suffix [TapeTheoryFull] (T : FoldedSqFull D) (s : T.menu) (t : Option Stamp) :
    Mask T s (T.suffix s t) := by
  cases t with
  | none => exact .top
  | some t =>
    rw [CabinetFull.suffix, Fee.request]
    split
    · rename_i h
      exact .ker ⟨t,h.1⟩ h.2
    · exact .top

end Restriction

variable {u : ParamV} {d : ActDataV u} [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)
variable (N : ℕ) [NeZero N]

def ledge (i : Fin (N+1)) : c.Cut := c.S.suffix c.slot (thinner c.q N i)

lemma ledge_zero : c.ledge N 0 = ⊤ := by
  simp [ledge,thinner]
  rfl

private lemma last (q : ℚ) : thinner q N (Fin.last N) = some (actSlot q) := by
  rw [thinner, dif_pos (by simpa using NeZero.pos N)]
  congr 1
  refine Stamp.ext rfl rfl ?_
  simp [thinSlot]
  rfl

lemma ledge_last : c.ledge N (Fin.last N) = ⊥ := by
  rw [ledge, last]
  exact suffix_self c.S.toSquareFull c.slot

lemma ledge_anti : Antitone (c.ledge N) := by
  intro i j h
  unfold ledge
  cases hi : thinner c.q N i with
  | none => exact le_top
  | some t =>
    let ti : c.S.menu := ⟨t, c.menu (thinner_spec _ _ _ _ hi).1⟩
    cases hj : thinner c.q N j with
    | none =>
      rw [thinner] at hi hj
      split at hi
      · rw [dif_pos ((by assumption : 0 < i.val).trans_le h)] at hj; cases hj
      · cases hi
    | some v =>
      let tj : c.S.menu := ⟨v, c.menu (thinner_spec _ _ _ _ hj).1⟩
      refine suffix_anti c.S.toSquareFull (show ti.val.Thin tj.val from ?_)
        (show tj.val.Thin c.slot.val from (thinner_spec _ _ _ _ hj).2)
      change t.Thin v
      unfold thinner at hi hj
      split at hi <;> cases hi
      split at hj <;> cases hj
      refine ⟨rfl, ?_⟩
      simp only [thinSlot]
      gcongr
      · exact (scale_pos _).le
      · exact h

def depth : c.Flag :=
  assemble c.Flag (c.ledge N ∘ mark u N)

omit [TapeTheoryFull] [FlagTheory] [NeZero N] in
private lemma mark_left (u : ParamV) (t : ℝ) :
    ∀ᶠ r in 𝓝[≤] t, mark u N r = mark u N t := by
  have h : Tendsto (fun r => N * u.L * r) (𝓝[≤] t) (𝓝[≤] (N * u.L * t)) :=
    (continuousWithinAt_id.const_mul _).tendsto_nhdsWithin
      (fun _ h => mul_le_mul_of_nonneg_left (show _ ≤ t from h)
        (show 0 ≤ N * u.L by have := (param_L_pos_V u); positivity))
  filter_upwards [tendsto_pure.mp ((tendsto_ceil_left_pure_ceil _).comp h)] with r hr
  exact Fin.ext (congrArg (fun i : ℤ => min N i.toNat) hr)

private lemma edge_left (t : ℝ) (ht : t ≤ 0) :
    c.ledge N (mark u N t) = ⊤ := by
  rw [show mark u N t = 0 by
    apply Fin.ext
    change min N ⌈_⌉₊ = 0
    rw [Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos
      (by have := (param_L_pos_V u); positivity) ht), Nat.min_zero], ledge_zero]

private lemma edge_right (t : ℝ) (ht : 1 / u.L < t) :
    c.ledge N (mark u N t) = ⊥ := by
  rw [show mark u N t = Fin.last N by
    apply Fin.ext
    exact min_eq_left (Nat.le_ceil _ |>.trans' (by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity)
        ((div_lt_iff₀' (param_L_pos_V u)).mp ht).le) |> Nat.cast_le.mp), ledge_last]

lemma cut_depth (t : ℝ) : cut (c.depth N) t = c.ledge N (mark u N t) := by
  refine congrFun (cut_assemble' (CutTheory.isFil_bounded (X := c.Flag) _ (fun _ _ h =>
    c.ledge_anti N (monotone_mark u N h)) ?_ _ _ (c.edge_left N) (c.edge_right N))) t
  intro t
  exact (tendsto_pure.mpr ((mark_left N u t).mono fun _ => congrArg (c.ledge N))).mono_right
    (pure_le_nhds _)

lemma simple_depth : Simple (c.depth N) :=
  (Set.finite_range (c.ledge N)).subset (by
    rintro _ ⟨_,rfl⟩; rw [cut_depth]; apply Set.mem_range_self)

lemma cap_depth : InCap 0 (1/u.L) (c.depth N) :=
  ⟨anchor_le_iff'.mpr ((c.cut_depth N _).trans (c.edge_left _ _ le_rfl)),
    le_anchor_iff'.mpr fun _ h => (c.cut_depth N _).trans (c.edge_right _ _ h)⟩


lemma stable_depth {T : d.script.Bop} (h : scriptBopRat d.script T) (t : ℝ) :
    (c.P.act T).Stable (cut (c.depth N) t) := by
  rw [cut_depth]
  exact stable_suffix c.S.toSquareFull c.slot _ h

lemma fresh_depth (w : WorkshopV d (scale c.q)) (t : ℝ) :
    c.Fresh w (cut (c.depth N) t) :=
  fun _ h _ _ => c.stable_depth N h t

lemma masked_depth (t : ℝ) :
    Mask c.S.toFoldedSqFull c.slot (cut (c.depth N) t) := by
  rw [cut_depth]
  exact mask_suffix c.S.toFoldedSqFull c.slot _

end Conjectures.Bsd.ShaAccessExact.SceneVExact
