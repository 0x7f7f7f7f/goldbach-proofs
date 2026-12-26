import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAccessExact.A04SceneAndInterfaces

/-!
# A charge path through a grid of tower lattices

Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaFiniteness/Chi/{Shield,Update,Track} (Apache-2.0).
This development is independent of either formulation of Pulse.fixed.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAccessExact
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.FsRebuildFixed.FsFlow

namespace Chi

open Stage Stage.Obj Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {N L R S K : T.Lat} {A B : T.Sub}

/-- N is the new lattice, R a shift of the old lattice. -/
structure Weighted (N : T.Lat) (A : T.Sub) (R : T.Lat) : Prop where
  lower ⦃x⦄ : x ∈ A → x ∈ R → x ∈ N
  upper ⦃x⦄ : x ∈ N → ∃ a ∈ A, a ∈ N ∧ x - a ∈ R

lemma Weighted.down (h : Weighted N A R) (d) : Weighted (N.down d) A (R.down d) where
  lower {x} hx hx' := by
    obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp hx'
    exact Lat.roll_mem_down.mpr (h.lower ((A.roll_mem ..).mp hx) hy)
  upper {x} hx := by
    obtain ⟨y,hy,rfl⟩ := Lat.mem_down.mp hx
    obtain ⟨a,ha,hb,hc⟩ := h.upper hy
    exact ⟨_, (A.roll_mem ..).mpr ha, Lat.roll_mem_down.mpr hb,
      by rw [← map_sub]; exact Lat.roll_mem_down.mpr hc⟩

lemma Weighted.shield (h : Weighted N A R) (d) (sep : S ≤ R.down d) :
    A.cut N (N.down d) ⊓ S.cut N (N.down d) = ⊥ := by
  refine bot_unique ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hz.1
  obtain ⟨y,hy,e⟩ := Lat.mem_cut.mp hz.2
  obtain ⟨a,ha,hb,hc⟩ := (h.down d).upper ((N.cls_eq_cls ..).mp e.symm)
  rw [Cut.mem_bot, Lat.cls_eq_zero]
  have hx' : x.val - a ∈ R.down d := by
    simpa [sub_right_comm x.val y.val a] using (R.down d).add_mem hc (sep hy)
  have ha' := (h.down d).lower (A.sg.sub_mem hx ha) hx'
  simpa using (N.down d).add_mem ha' hb

lemma leak (h : Weighted N A R) (hle : N ≤ L) (K : T.Lat) (B : T.Sub) :
    gap (B.cut N K) (R.cut N K) ≤ len (A.cut L R ⊓ B.cut L R) := by
  let K' := K ⊓ R
  have h₁ : K' ≤ K := inf_le_left
  have h₂ : K' ≤ R := inf_le_right
  let f := Lat.trim (le_refl N) h₁
  have hfB : f.map (B.cut N K') = B.cut N K := B.rigid.cut_right h₁
  have hfR : f.map (R.cut N K') = R.cut N K := R.rigid.cut_right h₁
  rw [← hfB, ← hfR]
  refine (f.gap_map_le_map ..).trans ?_

  let g := Lat.trim hle h₂
  have hg : g.ker = R.cut N K' := Lat.ker_trim hle h₂
  rw [← hg, ← Hom.len_map]
  refine len_mono ?_
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Hom.mem_map.mp hz
  obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hw
  obtain ⟨a,ha,hb,hc⟩ := h.upper x.prop
  rw [show g = _ from rfl, Lat.trim_cls]
  refine ⟨Sub.mem_cut.mpr ⟨⟨a,hle hb⟩,ha,?_⟩, Sub.mem_cut.mpr ⟨_,hx,rfl⟩⟩
  exact ((L.cls_eq_cls ..).mpr hc).symm

lemma leak_long (h : Weighted N A R) (hle : N ≤ L) (hS : S ≤ R) (K : T.Lat)
    (split : len (A.cut L R) + len (B.cut L R) = len (⊤ : (L.window R).Cut)) :
    gap (B.cut N K) (R.cut N K) ≤ gap ⊤ (A.cut L S ⊔ B.cut L S) := by
  let f := Lat.trim (le_refl L) hS
  refine (leak h hle K B).trans ?_
  have e : len (A.cut L R ⊓ B.cut L R) = gap ⊤ (A.cut L R ⊔ B.cut L R) := by
    rw [gap, top_inf_eq]
    exact eq_sub_of_add_eq ((len_val ..).trans split)

  have ha : f.map (A.cut L S) = A.cut L R := A.rigid.cut_right hS
  have hb : f.map (B.cut L S) = B.cut L R := B.rigid.cut_right hS
  have ht : f.map ⊤ = ⊤ := f.map_top.trans (Hom.range_eq_top.mpr (Lat.trim_surj _ _ le_sup_left))
  rw [e]
  simpa only [ht, Hom.map_sup, ha, hb] using f.gap_map_le_map ⊤ (A.cut L S ⊔ B.cut L S)

end Chi

namespace Chi
open Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable (F : T.Flow)

/-- Act on a lattice, protecting U, paying d elsewhere. -/
def update (N : T.Lat) (U : T.Sub) (d : ℝ) := subPart U N (F.shift d N)

def Steady (N : T.Lat) : Prop := ∀ ⦃d : ℝ⦄, 0 ≤ d → F.shift d N ≤ N

variable {N K R : T.Lat} {A U V : T.Sub} {d : ℝ}

lemma sends_update {g : Tower.Hom T T} (c : ∀ d, Commute g (F.act d))
    (h : g.Sends N K) (h' : g.Carries U V) :
    g.Sends (update F N U d) (update F K V d) := by
  have send : (g.Sends (F.shift d N) (F.shift d K)) →
      g.Sends (update F N U d) (update F K V d) := by
    intro hs x hx
    obtain ⟨y,hy,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [map_add]
    exact AddSubgroup.mem_sup.mpr ⟨_, ⟨h hy.1, h' hy.2⟩, _, hs hz, rfl⟩
  apply send
  intro x hx
  rw [flow_mem_shift, ← Hom.mul_apply, ← (c _).eq, Hom.mul_apply]
  exact h hx

variable {F}

lemma update_le (h : Steady F N) (hd : 0 ≤ d) : update F N U d ≤ N :=
  fun _ hx => by
    obtain ⟨_,hy,_,hz,rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact N.sg.add_mem hy.1 (h hd hz)

private lemma protected_mem {x : T} (hn : x ∈ N) (hu : x ∈ U) :
    x ∈ update F N U d :=
  AddSubgroup.mem_sup.mpr ⟨x, ⟨hn,hu⟩, 0, zero_mem _, add_zero _⟩

lemma Steady.update (h : Steady F N) (hu : FlowStable F U) (d : ℝ) :
    Steady F (update F N U d) :=
  fun e he => (flow_shift_le F).mpr (sends_update F
    (fun f => by
      change (F.act e).comp (F.act f) = (F.act f).comp (F.act e)
      rw [← F.add, ← F.add, add_comm])
    ((flow_shift_le F).mp (h he)) (hu e))

lemma weighted_self (N : T.Lat) (A : T.Sub) : Weighted N A N where
  lower _ _ := id
  upper _ hx := ⟨0,A.sg.zero_mem,N.zero_mem,by rwa [sub_zero]⟩

lemma Weighted.stay (h : Weighted N A R) (hu : A ≤ U)
    (hs : Steady F N) (hd : 0 ≤ d) : Weighted (update F N U d) A R where
  lower _ hx hx' := protected_mem (h.lower hx hx') (hu hx)
  upper _ hx := by
    obtain ⟨a,ha,hb,hc⟩ := h.upper (update_le hs hd hx)
    exact ⟨a,ha,protected_mem hb (hu ha),hc⟩

lemma Weighted.shift (h : Weighted N A R) (ha : FlowStable F A) (d : ℝ) :
    Weighted (F.shift d N) A (F.shift d R) where
  lower _ hx hx' := h.lower (ha _ hx) hx'
  upper {x} hx := by
    obtain ⟨x,rfl⟩ := flow_act_surjective F d x
    obtain ⟨a,h₁,h₂,h₃⟩ := h.upper ((flow_act_mem_shift F ..).mp hx)
    exact ⟨_,ha d h₁,flow_sends_shift F d _ h₂,by rw [← map_sub]; exact flow_sends_shift F d _ h₃⟩

lemma Weighted.pay (h : Weighted N A R) (ha : FlowStable F A) (hu : U ≤ A) (d : ℝ) :
    Weighted (update F N U d) A (F.shift d R) where
  lower _ hx hx' := by
    exact AddSubgroup.mem_sup.mpr ⟨0, zero_mem _, _, (h.shift ha d).lower hx hx', zero_add _⟩
  upper _ hstart := by
    obtain ⟨x,⟨hn,hx⟩,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hstart
    obtain ⟨a,h₁,h₂,h₃⟩ := (h.shift ha d).upper hy
    exact ⟨x+a, A.sg.add_mem (hu hx) h₁,
      AddSubgroup.mem_sup.mpr ⟨x, ⟨hn,hx⟩, a,h₂,rfl⟩, by simpa⟩


/-- Agreement across one branch. No stability requirements on the first lattice. -/
structure Matches (F : T.Flow) (g : Tower.Hom T T) (N K : T.Lat) : Prop where
  comm d : Commute g (F.act d)
  sends : g.Sends N K
  back : g.Sends K N
  steady : Steady F K

namespace Matches
variable {g : Tower.Hom T T} (m : Matches F g N K)
include m

lemma both (h : g.Carries U V) (h' : g.Carries V U) (s : FlowStable F V) (d) :
    Matches F g (update F N U d) (update F K V d) where
  comm := m.comm
  sends := sends_update F m.comm m.sends h
  back := sends_update F m.comm m.back h'
  steady := m.steady.update s d

lemma skip (h : ∀ x, g x ∈ U) (hd : 0 ≤ d) :
    Matches F g (update F N U d) K where
  comm := m.comm
  sends := by
    intro x hx
    apply update_le (U := U) m.steady hd
    exact sends_update F m.comm m.sends (fun _ _ => h _) hx
  back := fun _ hx => protected_mem (m.back hx) (h _)
  steady := m.steady

end Matches
end Chi

namespace Chi
open Tower

variable {H : Stage} {M : H.Motion} {T : Tower M}

structure Track (F : T.Flow) (g : Levels) (N : Fin (g.n + 1) → T.Lat)
    (U : Fin g.n → T.Sub) : Prop where
  steady i : Steady F (N i)
  step (i : Fin g.n) : N i.succ = update F (N i.castSucc) (U i) (g.jump i)

namespace Track
variable {F : T.Flow} {g : Levels} {N : Fin (g.n + 1) → T.Lat}
    {U : Fin g.n → T.Sub} (h : Track F g N U)
include h

lemma shrink (j) : N j ≤ N 0 := by
  induction j using Fin.induction with
  | zero => exact le_rfl
  | succ i ih =>
    rw [h.step i]
    exact (update_le (h.steady _) (g.jump_pos i).le).trans ih

lemma weighted {A : T.Sub} (ha : FlowStable F A) {t} (lo : g.lo ≤ t) (hi : t ≤ g.hi)
    (stay : ∀ i : Fin g.n, g.val i.succ ≤ t → A ≤ U i)
    (pay : ∀ i : Fin g.n, t < g.val i.succ → U i ≤ A) :
    ∃ d, g.hi - t ≤ d ∧ d ≤ g.hi - t + g.mesh ∧
      Weighted (N (Fin.last _)) A (F.shift d (N 0)) := by
  have aux (j) : ∃ d, g.val j - t ≤ d ∧ (g.val j ≤ t → d = 0) ∧
      (t ≤ g.val j → d ≤ g.val j - t + g.mesh) ∧ Weighted (N j) A (F.shift d (N 0)) := by
    induction j using Fin.induction with
    | zero =>
      refine ⟨0, sub_nonpos.mpr lo, fun _ => rfl, ?_, ?_⟩
      · intro; linarith [g.mesh_nonneg]
      · simpa using weighted_self (N 0) A
    | succ i ih =>
      obtain ⟨d,a,b,c,w⟩ := ih
      rw [h.step i]
      rcases le_or_gt (g.val i.succ) t with k|k
      · obtain rfl := b ((g.lt_succ i).le.trans k)
        refine ⟨0, sub_nonpos.mpr k, fun _ => rfl, ?_, ?_⟩
        · intro; linarith [g.mesh_nonneg]
        · exact w.stay (stay i k) (h.steady _) (g.jump_pos i).le
      refine ⟨g.jump i + d, by unfold Levels.jump; linarith,
        fun e => (k.not_ge e).elim, fun _ => ?_, ?_⟩
      · rcases le_total (g.val i.castSucc) t with l|l
        · rw [b l]; linarith [g.jump_le i]
        · unfold Levels.jump; linarith [c l]
      · rw [flow_shift_add]; exact w.pay ha (pay i k) _
  obtain ⟨d,a,_,c,w⟩ := aux (Fin.last _)
  exact ⟨_,a,c hi,w⟩

end Track

theorem track {F : T.Flow} {g : Levels} {N : Fin (g.n + 1) → T.Lat}
    {U : Fin g.n → T.Sub} {ι : Type*} [Fintype ι] [Nonempty ι]
    (bp : ι → (Tower.Hom T T)) (sum : ∀ x, ∑ s, bp s x = x)
    (start : ∀ s, Matches F (bp s) (N 0) (N 0))
    (next : ∀ s (i : Fin g.n), Matches F (bp s) (N i.castSucc) (N i.castSucc) →
      Matches F (bp s) (N i.succ) (update F (N i.castSucc) (U i) (g.jump i))) :
    Track F g N U := by
  have collapse {L K} (h : ∀ s, Matches F (bp s) L K) : L = K := by
    apply le_antisymm
    · intro x hx; rw [← sum x]; exact K.sg.sum_mem fun _ _ => (h _).sends hx
    · intro x hx; rw [← sum x]; exact L.sg.sum_mem fun _ _ => (h _).back hx
  have self (j) : ∀ s, Matches F (bp s) (N j) (N j) := by
    induction j using Fin.induction with
    | zero => exact start
    | succ i ih =>
      have p := fun s => next s i (ih s)
      rwa [← collapse p] at p
  exact ⟨fun j => (self j Classical.ofNonempty).steady,
    fun i => collapse fun s => next s i (self _ s)⟩

end Chi

end Conjectures.Bsd.ShaAccessExact

end

/-!
# Old-window rebates and calibrated complementary cuts

Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaFiniteness/Chi/{Rebate,Cover} (Apache-2.0). The embedding average is
computed by grouping the full finite sum into vertical places.
-/

noncomputable section
namespace Conjectures.Bsd.ShaAccessExact.Chi
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly
open Conjectures.Bsd.FsRebuildFixed.FSBase
open Conjectures.Bsd.FsRebuildFixed.FsFlow
open Conjectures.Bsd.ShowCurtain (wc_bar_id)
open Stage Stage.Obj

section Rank
variable {L M : Type 1} [RankLat L] [RankLat M] {c : ℝ} {r : L → M}
  {A B : L}

lemma len_sum (h : IsCompl A B) : len A + len B = len (⊤ : L) := by
  rw [← len_val, h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add]

lemma len_sum_through (hr : Grade c r) (h : IsCompl A B) :
    len (r A) + len (r B) = len (⊤ : M) := by
  rw [hr.len_eq, hr.len_eq, ← mul_add, len_sum h, ← hr.len_eq, hr.top]

lemma gap_eq_overlap (hr : Grade c r) (h : IsCompl A B) :
    gap ⊤ (r A ⊔ r B) = len (r A ⊓ r B) := by
  rw [gap, top_inf_eq, ← len_sum_through hr h, ← len_val, add_sub_cancel_right]

end Rank

variable {D : Script} {W : WC (scriptWt D)} [W.Sound]

lemma rebate_patch (A : W.Bundle) {X Y : A.obj.Cut} (h : IsCompl X Y)
    (hx : 0 ≤ A.deg X) (hy : 0 ≤ A.deg Y) (p : Nat.Primes) (t : ℝ) :
    (∑ w : FinEmb D.K p, gap ⊤ (A.trace ⟨p,VPlace.mk w⟩ t X ⊔
      A.trace ⟨p,VPlace.mk w⟩ t Y)) / (Fintype.card (FinEmb D.K p) : ℝ) ≤ A.mass := by
  let f := fun v : VPlace D.K p => gap ⊤ (A.trace ⟨p,v⟩ t X ⊔ A.trace ⟨p,v⟩ t Y)
  have H := WC.Sound.rebate A.integral_id X Y (scriptFiber D p)
    (fun v => gap ⊤ (A.trace v t X ⊔ A.trace v t Y)) (fun v _ => by
      refine ⟨_,t,A.spec_id v, ?_⟩
      rw [WC.Bundle.Spec.defect, wc_bar_id, Hom.id_map, Hom.id_map, h.sup_eq_top,
        A.trace_top, gap, top_inf_eq])
  rw [sum_scriptFiber, Hom.id_comap, Hom.id_map, h.inf_eq_bot, h.sup_eq_top,
    A.deg_bot, A.deg_top', zero_add, WithBot.coe_zero, add_zero] at H
  rw [← Nat.card_eq_fintype_card, nat_card_finEmb]
  change (∑ w : FinEmb D.K p, f (VPlace.mk w)) / scriptGFixed D ≤ _
  rw [sum_legs]
  exact WithBot.coe_le_coe.mp ((le_add_of_nonneg_left (add_nonneg hx hy)).trans H)

variable {s : Stamp} (P : Plate D W s)

lemma paid_pair {A B : P.obj.Cut} (h : IsCompl A B) (ha : P.Cal A) (hb : P.Cal B)
    (u : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K) {x : ℝ} (hx : 0 ≤ x) :
    let L := P.base u
    let R := shiftBases P x u L
    len ((P.red u A).cut L R) + len ((P.red u B).cut L R) = len (⊤ : (L.window R).Cut) := by
  have le : shiftBases P x u (P.base u) ≤ P.base u := by
    apply (flow_shift_le (localFlow P u)).mpr
    rw [localFlow_act]
    exact P.pow_pos u hx
  have r (C : P.obj.Cut) (hc : P.Cal C) :
      len ((P.red u C).cut (P.base u) (shiftBases P x u (P.base u))) =
        x * (s.rate * len C) := by
    have e := local_idx P hc u x
    rw [Tower.Sub.idx_comm, Tower.Sub.idx_of_le _ le, W.unit, div_one, neg_mul] at e
    exact neg_injective e
  have rt : P.red u ⊤ = ⊤ := WC.Bundle.red_top (P.can 0) u
  dsimp only
  rw [r A ha, r B hb, ← mul_add, ← mul_add, len_sum h, ← r ⊤ P.calibrated, rt,
    Tower.Sub.cut_top]

end Conjectures.Bsd.ShaAccessExact.Chi

end

/-!
# Sampling the marked walk and separating two successive samples

Adapted from OpenAI/math at 25d68c071b4859f800ddbe07a3d51f37830104d2,
ShaAV/SF/Chi/{Walk,Cover} (Apache-2.0). Work with an arbitrary decreasing
family of reduced cuts. The charged grid, pullback, and cash are those of A04.
-/
noncomputable section
namespace Conjectures.Bsd.ShaAccessExact.Chi
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.FsRebuildFixed.FsFlow
open ChiExact

private lemma big_one (u : ParamV) : 1 ≤ bigP u :=
  Real.one_le_rpow (pOne_lt_X u.base).le (by positivity)

private lemma scale_cash (u : ParamV) (q : ℚ) : scale q ≤ cashV u q := by
  have a := big_one u
  have b : 1 ≤ u.L := pConst_le_L u.base (by norm_num)
  have k := scale_pos q
  unfold cashV multV
  exact le_trans (le_mul_of_one_le_right k.le a)
    (le_trans (le_mul_of_one_le_right (by positivity) b)
      (le_mul_of_one_le_right (by positivity) a))

private lemma mesh_scale (u : ParamV) (q : ℚ) : (gridV u q).mesh ≤ scale q := by
  have h := meshV u q
  rw [pP_eq_bigP] at h
  exact h.trans (div_le_self (scale_pos q).le (one_le_pow₀ (big_one u)))

variable {H : Stage} {M : H.Motion} {T : Tower M} {u : ParamV} {q : ℚ}
  {F : T.Flow} {N : Fin ((gridV u q).n + 1) → T.Lat} {A : ℝ → T.Sub}

structure Sampler (u : ParamV) (q : ℚ) (F : T.Flow)
    (N : Fin ((gridV u q).n + 1) → T.Lat) (A : ℝ → T.Sub) (t x : ℝ) : Prop where
  weighted : Weighted (N (Fin.last _)) (A t) (F.shift x (N 0))
  lo : cashV u q - t * multV u q ≤ x
  hi : x ≤ cashV u q - t * multV u q + scale q
  nonneg : 0 ≤ x
  bound : x ≤ 3 * cashV u q

lemma sample (path : Track F (gridV u q) N
    (fun i => A (pullV u q ((gridV u q).val i.succ))))
    (anti : Antitone A) {t : ℝ} (ha : FlowStable F (A t))
    (ht : t ∈ Set.Icc (-u.P) u.P) : ∃ x, Sampler u q F N A t x := by
  rw [pP_eq_bigP] at ht
  have hp := mult_posV u q
  let z := t * multV u q - cashV u q
  have hleft : -(2 * cashV u q) ≤ z := by
    dsimp only [z, cashV]
    linarith only [mul_le_mul_of_nonneg_right ht.1 hp.le]
  have hright : z ≤ 0 := by
    dsimp only [z, cashV]
    linarith only [mul_le_mul_of_nonneg_right ht.2 hp.le]
  have lo : (gridV u q).lo ≤ z := by rw [Levels.lo, loV]; exact hleft
  have hi : z ≤ (gridV u q).hi := by rw [hiV]; exact hright
  obtain ⟨x,hx,kx,wt⟩ := path.weighted ha lo hi
    (fun i h => anti (by rw [pullV, div_le_iff₀ hp, ← le_sub_iff_add_le]; exact h))
    (fun i h => anti (by rw [pullV, le_div_iff₀ hp, ← sub_le_iff_le_add]; exact h.le))
  rw [hiV] at hx kx
  refine ⟨x,wt,?_,?_,?_,?_⟩ <;>
    dsimp only [z] at * <;>
    linarith only [hx,kx,hleft,hright,mesh_scale u q,scale_cash u q]

lemma Sampler.separation {t x y : ℝ} (h : Sampler u q F N A t x)
    (k : Sampler u q F N A (t + 10 / u.L) y) :
    8 * scale q * bigP u ≤ x - y := by
  have hp := pL_pos_V u
  have e : 10 / u.L * multV u q = 10 * scale q * bigP u := by
    unfold multV
    field_simp
  have hs := scale_pos q
  have g := le_mul_of_one_le_right hs.le (big_one u)
  linarith only [h.lo,k.hi,e,g,hs]

/-! The old lattice is the base of the plate. A sample controls the negative
cut in every window. The next sample misses the corresponding positive cut. -/

open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross

lemma idx_gap (U : T.Sub) {L K R : T.Lat} (h : K ≤ R) (h' : R ≤ L) :
    U.idx L R = gap (U.cut L K) (R.cut L K) / M.unit := by
  let f := Tower.Lat.trim (le_refl L) h
  have he : f.ker = R.cut L K := Tower.Lat.ker_trim le_rfl h
  have hg : f.map (U.cut L K) = U.cut L R := U.rigid.cut_right h
  rw [U.idx_of_le h', ← hg, Stage.Obj.Hom.len_map, he]

lemma depth_bound {p : Nat.Primes} (hp : Real.log p.val ≤ 2 * bigP u)
    {a : ℝ} (ha : 8 * scale q * bigP u ≤ a) :
    bigP u ≤ (actSlot q).lo p a := by
  have hs := scale_pos q
  have hb := bigP_pos u
  have he : (actSlot q).err p = Real.log p.val :=
    mul_div_cancel_left₀ _ hs.ne'
  rw [stamp_lo_pos _ _ (le_trans (by positivity) ha), he,
    le_sub_iff_add_le, le_div_iff₀ (actSlot q).pos']
  refine (mul_le_mul (add_le_add le_rfl hp) (actSlot q).b_le
    (actSlot q).pos'.le (by positivity)).trans ?_
  change (bigP u + 2 * bigP u) * (2 * scale q) ≤ a
  linarith only [ha, mul_pos hs hb]

variable {D : Script} {W : WC (scriptWt D)} [W.Sound]
  (P : Plate D W (actSlot q)) (v : Conjectures.Bsd.ShaAvImpossibleV1.FinPlace D.K)

lemma local_shift_lo (x : ℝ) :
    (localFlow P v).shift x (P.base v) ≤ (P.base v).down ((actSlot q).lo v.1 x) := by
  apply (flow_shift_le _).mpr
  rw [localFlow_act]
  exact P.pow_lo v x

lemma local_shift_hi (x : ℝ) :
    (P.base v).down (- (actSlot q).lo v.1 (-x)) ≤ (localFlow P v).shift x (P.base v) := by
  have h : (localFlow P v).shift x ((localFlow P v).shift (-x) (P.base v)) ≤
      (localFlow P v).shift x ((P.base v).down ((actSlot q).lo v.1 (-x))) :=
    fun _ hz => local_shift_lo P v (-x) hz
  rw [← flow_shift_add, add_neg_cancel, flow_shift_zero, flow_shift_down] at h
  simpa [Tower.Lat.down_down, Tower.Lat.down_zero] using Tower.Lat.down_mono (- (actSlot q).lo v.1 (-x)) h

variable {N' : Fin ((gridV u q).n + 1) → (P.loc v).Lat}
  {A' : ℝ → (P.loc v).Sub} {t x y : ℝ}

lemma sampler_miss (start : N' 0 = P.base v) (hp : Real.log v.1.val ≤ 2 * bigP u)
    (h : Sampler u q (localFlow P v) N' A' t x)
    (k : Sampler u q (localFlow P v) N' A' (t + 10 / u.L) y) :
    (A' (t + 10 / u.L)).cut (N' (Fin.last _)) ((N' (Fin.last _)).down (bigP u)) ⊓
      ((localFlow P v).shift x (N' 0)).cut (N' (Fin.last _))
        ((N' (Fin.last _)).down (bigP u)) = ⊥ := by
  apply k.weighted.shield
  rw [start, ← flow_shift_down, show x = y + (x - y) by ring, flow_shift_add]
  exact fun _ hz => ((local_shift_lo P v (x-y)).trans
    ((P.base v).down_anti (depth_bound hp (h.separation k)))) hz

lemma sampler_gap (start : N' 0 = P.base v)
    (path : Track (localFlow P v) (gridV u q) N'
      (fun i => A' (pullV u q ((gridV u q).val i.succ))))
    (h : Sampler u q (localFlow P v) N' A' t x)
    {X Y : P.obj.Cut} (hx : A' t = P.red v X) (hc : IsCompl X Y)
    (ha : P.Cal X) (hb : P.Cal Y) (K : (P.loc v).Lat) :
    let S := (P.base v).down (max 0 (- (actSlot q).lo v.1 (- (3 * cashV u q))))
    gap ((P.red v Y).cut (N' (Fin.last _)) K)
      (((localFlow P v).shift x (N' 0)).cut (N' (Fin.last _)) K) ≤
      gap ⊤ ((P.red v X).cut (P.base v) S ⊔ (P.red v Y).cut (P.base v) S) := by
  have wt := h.weighted
  rw [hx, start] at wt
  have le := (path.shrink (Fin.last _)).trans start.le
  rw [start]
  apply leak_long wt le _ K (paid_pair P hc ha hb v h.nonneg)
  exact ((P.base v).down_anti ((neg_le_neg
    (stamp_lo_mono (actSlot q) v.1 (neg_le_neg h.bound))).trans
    (le_max_right _ _))).trans (local_shift_hi P v x)

end Conjectures.Bsd.ShaAccessExact.Chi

end
