import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaAvActivationPrimer.AV10bSpliceMotion
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.AccessFull.ShaWearFixed.Gain

/-!
Adapted from OpenAI/math, ShaAV/SF/Activation and ShaFiniteness/Activation,
revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Copyright (c) OpenAI. SPDX-License-Identifier: Apache-2.0
The finite place summation and the budget estimates follow upstreamport.
-/

noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.Jets
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1

open Conjectures.Bsd.ShaAvImpossibleV1.AR Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaAccessExact Conjectures.Bsd.ShowCurtain
open Filter MeasureTheory Set

/-! ## Pointwise cost and the voucher ticket -/

namespace Conjectures.Bsd.ShaActivationLower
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
open Conjectures.Bsd.PriceFixed.Fsq
open Conjectures.Bsd.ShaOpsExactSupportsFull
open Conjectures.Bsd.ShaOpsExactSupportsFull.Cross
open Conjectures.Bsd.ShaOpsExactSupportsFull.Assembly

open ShaAvArenaV2.NSA
/- Gate renaming and the marker replica argument, adapted to the fixed flag carrier
from ClosureShaMarkerReplicaTally and PriceFixed.P03MeterChamber (Apache-2.0). -/
namespace AVReplica
open Function PriceFixed
open scoped ENNReal
private lemma gate_ext {g h : Gate} (e : ∀ w, g w = h w) : g = h := by
  cases g
  cases h
  congr
  exact Equiv.ext e

private lemma gate_mul_apply (g h : Gate) (w : TapeBits) : (g * h) w = g (h w) := rfl

private lemma gate_on_mono {g : Gate} {I J : Set ℕ} (h : GateOn g I) (hij : I ⊆ J) : GateOn g J where
  out w _ hi := h.out w (fun hi' => hi (hij hi'))
  agree _ _ e i hi := by
    by_cases hm : i ∈ I
    · exact h.agree (fun _ hj => e _ (hij hj)) _ hm
    · rw [h.out _ hm, h.out _ hm]
      exact e i hi

private def renameFn (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) : TapeBits :=
  extend e (g (w ∘ e)) w

private lemma renameFn_eval (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) (i : ℕ) :
    renameFn e g w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

private lemma renameFn_out (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) {i : ℕ} (h : i ∉ range e) :
    renameFn e g w i = w i :=
  extend_apply' _ _ _ h

private lemma renameFn_one (e : ℕ ↪ ℕ) (w : TapeBits) : renameFn e 1 w = w := by
  funext i
  by_cases h : i ∈ range e
  · obtain ⟨j, rfl⟩ := h
    rw [renameFn_eval]
    rfl
  · exact renameFn_out e 1 w h

private lemma renameFn_mul (e : ℕ ↪ ℕ) (g h : Gate) (w : TapeBits) :
    renameFn e (g * h) w = renameFn e g (renameFn e h w) := by
  funext i
  by_cases hi : i ∈ range e
  · obtain ⟨j, rfl⟩ := hi
    rw [renameFn_eval, renameFn_eval, gate_mul_apply,
      show renameFn e h w ∘ e = h (w ∘ e) from funext (renameFn_eval e h w)]
  · rw [renameFn_out e _ _ hi, renameFn_out e _ _ hi, renameFn_out e _ _ hi]

private lemma based_renameFn (e : ℕ ↪ ℕ) {g : Gate} {I : Set ℕ} (h : GateOn g I) :
    Based (renameFn e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j, rfl⟩ := him
      rw [renameFn_eval]
      exact h.out _ fun hj => hi ⟨j, hj, rfl⟩
    · exact renameFn_out e g w him
  agree x y a := by
    rintro _ ⟨i, hi, rfl⟩
    rw [renameFn_eval, renameFn_eval]
    exact h.agree (fun j hj => a _ ⟨j, hj, rfl⟩) _ hi

private def gateRename (e : ℕ ↪ ℕ) : Gate →* Gate where
  toFun g := {
    perm := {
      toFun := renameFn e g
      invFun := renameFn e g⁻¹
      left_inv w := by rw [← renameFn_mul, inv_mul_cancel, renameFn_one]
      right_inv w := by rw [← renameFn_mul, mul_inv_cancel, renameFn_one] }
    finite := by
      obtain ⟨I, h⟩ := g.finite
      refine ⟨I.map e, ?_⟩
      rw [Finset.coe_map]
      exact based_renameFn e h }
  map_one' := gate_ext (renameFn_one e)
  map_mul' g h := gate_ext (renameFn_mul e g h)

private lemma gateRename_eval (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) (i : ℕ) :
    gateRename e g w (e i) = g (w ∘ e) i :=
  renameFn_eval e g w i

private lemma gateRename_out (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) {i : ℕ} (h : i ∉ range e) :
    gateRename e g w i = w i :=
  renameFn_out e g w h

private lemma gateOn_rename (e : ℕ ↪ ℕ) {g : Gate} {I : Set ℕ} (h : GateOn g I) :
    GateOn (gateRename e g) (e '' I) :=
  based_renameFn e h

private lemma gateRename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    gateRename (e.trans f) g = gateRename f (gateRename e g) := by
  refine gate_ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j, rfl⟩ := hf
    rw [gateRename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i, rfl⟩ := he
      rw [gateRename_eval e]
      exact gateRename_eval (e.trans f) g x i
    · rw [gateRename_out e _ _ he]
      exact gateRename_out (e.trans f) g x fun ⟨i, hi⟩ => he ⟨i, f.injective hi⟩
  · rw [gateRename_out f _ _ hf]
    exact gateRename_out (e.trans f) g x fun ⟨i, hi⟩ => hf ⟨e i, hi⟩

private lemma gateRename_refl (g : Gate) : gateRename (.refl ℕ) g = g :=
  gate_ext fun x => funext fun i => gateRename_eval (.refl ℕ) g x i

private lemma gateOn_rename_congr {g : Gate} {I : Set ℕ} {e f : ℕ ↪ ℕ}
    (h : GateOn g I) (ef : EqOn e f I) :
    gateRename e g = gateRename f g := by
  refine gate_ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i, hi, rfl⟩ := hj
    rw [gateRename_eval, ef hi, gateRename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(gateOn_rename e h).out _ hj, (gateOn_rename f h).out]
    rwa [← ef.image_eq]

private def GateAddr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

private lemma gateAddr_agree {g : Gate} {p : Equiv.Perm ℕ} (h : GateAddr g p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i, rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)

private lemma gateAddr_mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : GateAddr g p) (h : Gate) :
    g * h = gateRename p.toEmbedding h * g := by
  refine gate_ext fun x => funext fun j => ?_
  obtain ⟨i, rfl⟩ := p.surjective j
  have h1 : gateRename p.toEmbedding h (g x) (p i) = h (g x ∘ p.toEmbedding) i :=
    gateRename_eval p.toEmbedding h (g x) i
  change g (h x) (p i) = gateRename p.toEmbedding h (g x) (p i)
  rw [h1, show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a (h x) i

private lemma exists_addr {I : Set ℕ} (p : Equiv.Perm ℕ)
    (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, GateOn g I ∧ GateAddr g p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi)) }
  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

private lemma exists_addr_between (e f : ℕ ↪ ℕ) {I : Set ℕ} (fin : I.Finite) :
    ∃ g : Gate, GateOn g (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, GateAddr g p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i, .inl ⟨i, i.property, rfl⟩⟩
  let F : I → S := fun i => ⟨f i, .inr ⟨i, i.property, rfl⟩⟩
  have := fin.fintype
  obtain ⟨p, h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g, hon, addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g, hon, _, addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i, hi⟩) = _
  simp [h, F]

private lemma chamber_ext {x y : Chamber} (hg : x.gate = y.gate) (hv : x.vec = y.vec) :
    x = y := by
  cases x
  cases y
  congr

private def chamberRename (e : ℕ ↪ ℕ) (z : Chamber) : Chamber :=
  ⟨gateRename e z.gate, z.vec.embDomain e⟩

private lemma chamberOn_rename (e : ℕ ↪ ℕ) {z : Chamber} {I : Set ℕ} (h : z.On I) :
    (chamberRename e z).On (e '' I) where
  gate := gateOn_rename e h.gate
  support := by simpa [chamberRename] using image_mono (f := e) h.support

private lemma chamberRename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    chamberRename (e.trans f) z = chamberRename f (chamberRename e z) :=
  chamber_ext (gateRename_trans e f z.gate) (Finsupp.embDomain_trans_apply ..)

private lemma chamberRename_refl (z : Chamber) : chamberRename (.refl ℕ) z = z :=
  chamber_ext (gateRename_refl z.gate) (by simp [chamberRename, Finsupp.embDomain_refl])

private lemma chamberOn_rename_congr {z : Chamber} {I : Set ℕ} {e f : ℕ ↪ ℕ}
    (h : z.On I) (ef : EqOn e f I) :
    chamberRename e z = chamberRename f z := by
  refine chamber_ext (gateOn_rename_congr h.gate ef) ?_
  change z.vec.embDomain e = z.vec.embDomain f
  simp only [Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

private lemma chamberOn_rename_eq {z : Chamber} {I : Set ℕ} {e : ℕ ↪ ℕ}
    (h : z.On I) (he : EqOn e id I) :
    chamberRename e z = z :=
  (chamberOn_rename_congr h (f := .refl _) he).trans (chamberRename_refl z)

/-! ## Gate actions and meter apartment -/

private lemma varianceBits_eq' {S : Finset ℕ} {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

private lemma varianceBits_smul' (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq' Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

/-! ## Meter dial & disjoint chamber pairing -/

section MeterSec
variable {X : Type 1} [Flags X] [FlagTheory.{1}] (m : Meter X)

private lemma size_dial_sq' (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

private lemma pair_dial' {S : Finset ℕ} {a b : Vec} (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, size_dial_sq' m, size_dial_sq' m, m.dial_dist_sq,
    varianceBits_eq' ha, varianceBits_eq' hb,
    varianceBits_eq' (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma pair_dial_add' (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [pair_dial' m (Finsupp.support_add.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    pair_dial' m (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

private lemma pair_dial_smul' (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [pair_dial' m (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    pair_dial' m Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

private lemma dial_add' (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [AR.pair_comm, pair_dial_add' m, pair_self, AR.pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [AR.pair_comm, pair_dial_add' m, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a + b)), pair_dial_add' m, left, right]
  exact le_of_eq (by ring)

private lemma dial_smul' {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, pair_dial_smul' m, pair_self, size_dil hs,
    mul_pow, size_dial_sq' m, size_dial_sq' m, varianceBits_smul']
  ring

private lemma act_dial_single' {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht | ht
  · have e (k : ℕ) : Finsupp.single k t = t • ones {k} := by simp [ones, Finsupp.smul_single]
    rw [e, e, dial_smul' m ht, dial_smul' m ht, Meter.act, gateAct_dil',
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k : ℕ) : Finsupp.single k t = (-t) • -ones {k} := by simp [ones, Finsupp.smul_single]
    rw [e, e, dial_smul' m (neg_nonneg.mpr ht), dial_smul' m (neg_nonneg.mpr ht),
      Meter.act, gateAct_dil', m.neg {i} {j} g (by simpa using neg)]

end MeterSec
variable [FlagTheory.{1}]
private lemma act_dial_emb' {X : Type 1} [Flags X] (m : Meter X) {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finsupp.embDomain_zero, m.dial_zero]
      exact gateAct_zero' m.action g
    | @insert i S hi ih =>
      obtain ⟨hi', hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        dial_add', dial_add', ← h i hi', ← ih hs]
      exact gateAct_cadd' ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

private lemma act_addr' {X : Type 1} [Flags X] (m : Meter X) {g : Gate} {p : Equiv.Perm ℕ}
    (hg : GateAddr g p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply act_dial_emb'
  intro i _ t
  apply act_dial_single' <;> exact gateAddr_agree hg (fun _ => by simp)

private lemma act_eval_addr' {X : Type 1} [Flags X] (m : Meter X) {g : Gate} {p : Equiv.Perm ℕ}
    (hg : GateAddr g p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (chamberRename p.toEmbedding z) := by
  simp only [Meter.eval, chamberRename, ← act_addr' m hg]
  rw [Meter.act, ← gateAct_mul', gateAddr_mul_eq hg z.gate, gateAct_mul']

private lemma realize_rename' {X : Type 1} [Flags X] (m : Meter X) (e f : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, GateOn g (e '' (S : Set ℕ) ∪ f '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S →
        m.act g (m.eval (chamberRename e z)) = m.eval (chamberRename f z) := by
  obtain ⟨g, ho, p, ha, hp⟩ := exists_addr_between e f S.finite_toSet
  exact ⟨g, ho, fun z hz => by
    rw [act_eval_addr' m ha, ← chamberRename_trans,
      chamberOn_rename_congr hz (show EqOn (e.trans p.toEmbedding) f S from fun _ hi => hp _ hi)]⟩

private lemma realize_rename_id' {X : Type 1} [Flags X] (m : Meter X) (e : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, GateOn g ((S : Set ℕ) ∪ e '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval z) = m.eval (chamberRename e z) := by
  obtain ⟨g, ho, h⟩ := realize_rename' m (.refl ℕ) e S
  refine ⟨g, by simpa using ho, fun z hz => ?_⟩
  have hz' := h z hz
  rwa [chamberRename_refl] at hz'

/-! ## Layered equality and marker replica proof -/

private lemma size_gateAct' {X : Type 1} [Flags X] (ρ : GateAction (Obj X))
    (g : Gate) (x : X) : size (gateAct ρ g x) = size x := by
  rw [size, ← gateAct_zero' ρ g, (gateAct_isometry' ρ g).dist_eq, size]

private lemma ind_top' {X : Type 1} [Flags X] : (ind ⊤ : X) = anchor 1 := by
  refine cut_ext' fun t => ?_
  rw [cut_ind, cut_anchor']
  split_ifs <;> first | rfl | linarith

private lemma pair_eq_prod' {X : Type 1} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ t, pair (ind (cut x t)) y = len (cut x t) * len y) :
    pair x y = len x * len y := by
  have ht : pair (ind ⊤ : X) y = pair (ind ⊤ : X) (anchor (len y)) := by
    rw [ind_top', AR.pair_comm _ y, pair_anchor, pair_anchor, len_anchor, hr]
    ring
  calc
    _ = pair x (anchor (len y)) := by
      rw [← spread_pair', ← spread_pair' x]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      rw [PriceFixed.layer, PriceFixed.layer, ht, h]
      simp only [pair_anchor, CutTheory.len_ind, mul_comm (len y)]
    _ = _ := by rw [pair_anchor, mul_comm]

lemma lives_cadd {X : Type 1} [Flags X] {D : CompleteSublattice (Obj X)}
    {x y : X} (hx : Lives D x) (hy : Lives D y) : Lives D (cadd x y) := by
  intro t
  have he : cut (cadd x y) t = ⨅ s < t, ⨆ a : ℝ, cut x a ⊓ cut y (s - a) := by
    refine le_antisymm (le_iInf fun s => le_iInf fun h => cut_cadd_le' x y h) ?_
    apply ge_of_tendsto (((isFil_cut (cadd x y)).left t).mono Iio_subset_Iic_self).tendsto
    filter_upwards [self_mem_nhdsWithin] with s hs
    refine (iInf₂_le s (show s < t from hs)).trans (iSup_le fun a => ?_)
    simpa using inf_le_cut_cadd' x y a (s - a)
  rw [he]
  exact D.iInf_mem fun _ => D.iInf_mem fun _ => D.iSup_mem fun _ => D.inf_mem (hx _) (hy _)
private lemma pair_eq_prod₂' {X : Type 1} [Flags X] (hr : rate X = 1) (x y : X)
    (h : ∀ s t, len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t)) :
    pair x y = len x * len y := by
  refine pair_eq_prod' hr x y fun s => ?_
  rw [AR.pair_comm, mul_comm, ← CutTheory.len_ind]
  exact pair_eq_prod' hr y (ind (cut x s)) fun t => by
    rw [CutTheory.pair_ind, CutTheory.len_ind, inf_comm, h, mul_comm]

private lemma block_pair_eq {L : Type 1} [RankLat L] (S : BlockSystem L)
    {A B : Set ℕ} {x y : F L} (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y) :
    pair x y = len x * len y :=
  pair_eq_prod₂' ((rate_F' L).trans S.total_eq) x y fun _ _ => S.indep h (hx _) (hy _)

lemma marker_on {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A : Finset ℕ} {x : F s.L}
    (h : Marker s A x) (T : TensorModel s) :
    T.block.On A x := by
  obtain ⟨y, hy, rfl⟩ := h
  exact T.price_on hy

lemma marker_copy' {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A : Finset ℕ} {x : F s.L}
    (h : Marker s A x) (e : ℕ ↪ ℕ) :
    ∃ g : Gate, GateOn g ((A : Set ℕ) ∪ e '' (A : Set ℕ)) ∧
      Marker s (A.map e) (s.meter.act g x) := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨g, hg, hact⟩ := realize_rename_id' s.meter e A
  refine ⟨g, hg, fun v => s.meter.act g (y v), fun v => ?_, s.law.act y g⟩
  obtain ⟨z, hz, he⟩ := hy v
  dsimp only
  rw [← he, hact z hz]
  refine ⟨chamberRename e z, ?_, rfl⟩
  rw [Finset.coe_map]
  exact chamberOn_rename e hz

lemma marker_fresh {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A I : Finset ℕ} {x : F s.L}
    (h : Marker s A x) (d : Disjoint I A) (J : Finset ℕ) :
    ∃ g : Gate, GateOn g (I : Set ℕ)ᶜ ∧
      ∃ K : Finset ℕ, Disjoint J K ∧
        Marker s K (s.meter.act g x) := by
  let k := (I ∪ J).sup id
  let e : ℕ ↪ ℕ := ⟨fun i => i + k + 1, fun _ _ hab => by dsimp at hab; omega⟩
  obtain ⟨g, hg, hg'⟩ := marker_copy' h e
  have hmini : ∀ i, e i ∉ I ∪ J := by
    intro i hi
    have hle : i + k + 1 ≤ k := Finset.le_sup (f := id) hi
    omega
  refine ⟨g, gate_on_mono hg ?_, A.map e, ?_, hg'⟩
  · rintro _ (hi | ⟨i, _, rfl⟩)
    · exact Finset.disjoint_left.mp d.symm hi
    · exact fun hmem => hmini i (Finset.mem_union_left _ hmem)
  · apply Finset.disjoint_left.mpr
    intro _ hi hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact hmini i (Finset.mem_union_right _ hi)

theorem replica {V B : Type} [Fintype V] {w : V → ℝ}
    {s : Ops.Site w B} {A I : Finset ℕ} {x : F s.L}
    (h : Marker s A x) (T : TensorModel s) (d : Disjoint I A)
    (f : F s.L → ℝ) (h0 : f 0 = 0)
    (hs : ∀ y z : F s.L, f y + f z ≤ f (cadd y z))
    (hi : ∀ g : Gate, GateOn g (I : Set ℕ)ᶜ → f (s.meter.act g x) = f x)
    (C : ℝ) (hb : ∀ y : F s.L, f y ≤ C * size y) :
    f x ≤ 0 := by
  have aux (n : ℕ) : ∃ y : F s.L,
      n * f x ≤ f y ∧ size y ^ 2 = n * size x ^ 2 ∧
        ∃ J : Finset ℕ, T.block.On J y := by
    induction n with
    | zero => exact ⟨0, by simp [h0], by simp [size], ∅, lives_zero' _⟩
    | succ n ih =>
      obtain ⟨y, hyf, hys, J, hy⟩ := ih
      obtain ⟨g, hg, K, hk, hx⟩ := marker_fresh h d J
      have hu := marker_on hx T
      refine ⟨cadd y (s.meter.act g x), ?_, ?_, J ∪ K, ?_⟩
      · push_cast
        rw [add_mul, one_mul]
        exact (add_le_add hyf (hi g hg).ge).trans (hs _ _)
      · rw [size_sq_cadd, block_pair_eq T.block (Finset.disjoint_coe.mpr hk) hy hu,
          Marker.len_zero hx, hys, Meter.act, size_gateAct']
        push_cast
        ring
      · rw [Finset.coe_union]
        exact lives_cadd
          (fun t => T.block.mono Set.subset_union_left (hy t))
          (fun t => T.block.mono Set.subset_union_right (hu t))
  by_contra! hp
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (C * size x / f x))
  obtain ⟨hn, hc⟩ := max_lt_iff.mp hn
  obtain ⟨y, hy, hys, _⟩ := aux (n ^ 2)
  push_cast at hys hy
  rw [← mul_pow] at hys
  have he := (sq_eq_sq₀ (size_nonneg _) (mul_nonneg hn.le (size_nonneg _))).mp hys
  refine (div_lt_iff₀ hp).mp hc |>.not_ge ?_
  apply le_of_mul_le_mul_left _ hn
  rw [← mul_assoc, ← sq, mul_left_comm _ C, ← he]
  exact hy.trans (hb y)

end AVReplica

end Conjectures.Bsd.ShaActivationLower

namespace Conjectures.Bsd.ShaActivationUpper
lemma weighted_paid_bound {ι : Type*} [Fintype ι] {w x : ι → ℝ} {b e r : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hr : 0 ≤ r)
    (one : ∀ i, |x i + b| ≤ e) :
    r * ∑ i, w i * (-x i) ≤ r * (b + e) := by
  apply mul_le_mul_of_nonneg_left _ hr
  refine (Finset.sum_le_sum (s := Finset.univ) (f := fun i => w i * (-x i))
    (g := fun i => w i * (b + e)) fun i _ => ?_).trans_eq ?_
  · exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (one i)).1]) (hw i)
  · rw [← Finset.sum_mul, hw1, one_mul]

end Conjectures.Bsd.ShaActivationUpper

namespace Conjectures.Bsd.ShaAvActivationPrimer.Payment
open Stage Stage.Obj Tower WC
open ShaAvImpossibleV1 (FinPlace)
open PriceFixed PriceFixed.Fsq
open ShaOpsSweetspotV2 (chargedWithFull)
variable {D : Script} [TapeTheoryFull]

/- The weighted sum on the fiber is the sum over the orthogonal branches.
Adapted from the proof of core_sum_gap_guard in SC06AreaDense. -/
private theorem core_sum_gap_guard {S : SquareFull D} {Good : S.tape.Cut → Prop} {view}
    (H : CoreFixed S Good view) (s : S.menu) {m : Move D.K S.tape.Cut}
    (hm : Good m.X) {X : (S.slot s).obj.Cut} (hx : (S.slot s).Split X) (c : ℝ) :
    ∑ u ∈ sc_fiber D m.v.1, scriptWt D u * (c * gap X (scGuard S view s m u)) =
      VPlaceWeight m.v.2 * (c * gap X (view s m.X)) := by
  classical
  obtain ⟨hortho, hsum_pr⟩ := Mask.feeOrtho S s
  have hbr_guard : ∀ u σ, (S.slot s).branch σ (scGuard S view s m u) =
      if scHere D u σ = m.v then (S.slot s).branch σ (view s m.X)
      else (S.slot s).branch σ ⊤ := fun u σ => by
    rw [scGuard, BAction.branch, Hom.map_sup, Hom.range,
      ← Hom.comp_map ((S.slot s).pr {σ}) ((S.slot s).pr {τ | scHere D u τ ≠ m.v})]
    have hm' := (S.slot s).act_mul (sc_rat_proj D {σ}) (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
    have hcomm_p : scriptProj D {σ} * scriptProj D {τ | scHere D u τ ≠ m.v} =
        scriptProj D {τ | scHere D u τ ≠ m.v} * scriptProj D {σ} := by
      funext τ; simp only [Pi.mul_apply, sc_proj_apply]; split_ifs <;> simp
    rw [← hm', hcomm_p, sc_proj_mul_singleton]
    by_cases h : scHere D u σ = m.v
    · rw [ite_eq_right (show σ ∉ {τ | scHere D u τ ≠ m.v} from not_not.mpr h)]
      have h0 : scriptBopRat D (0 : D.Bop) := fun _ => op_rat_zero
      have hz : (S.slot s).act 0 = 0 :=
        left_eq_add.mp (by rw [← (S.slot s).act_add h0 h0, add_zero])
      rw [hz, Hom.zero_map, sup_bot_eq, ite_eq_left h]; rfl
    · rw [ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h), ite_eq_right h]
      exact sup_eq_right.mpr (((S.slot s).pr {σ}).map_mono le_top)
  have hgap_v : gap X (view s m.X) =
      ∑ σ : D.Br, gap ((S.slot s).branch σ X) ((S.slot s).branch σ (view s m.X)) :=
    hortho.gap_eq_sum hsum_pr hx (H.split s hm)
  have hgap_g : ∀ u, gap X (scGuard S view s m u) =
      ∑ σ : D.Br, gap ((S.slot s).branch σ X) ((S.slot s).branch σ (scGuard S view s m u)) :=
    fun u => hortho.gap_eq_sum hsum_pr hx fun σ => by
      change (S.slot s).branch σ (scGuard S view s m u) ≤ scGuard S view s m u
      rw [hbr_guard]; split_ifs with h
      · exact (H.split s hm σ).trans le_sup_left
      · have hle : ((S.slot s).pr {σ}).range ≤
            ((S.slot s).pr {τ | scHere D u τ ≠ m.v}).range := by
          rw [Hom.range, Hom.range,
            show ((S.slot s).pr {σ}).map ⊤ =
              (((S.slot s).pr {τ | scHere D u τ ≠ m.v}).comp ((S.slot s).pr {σ})).map ⊤ by
              have hm' := (S.slot s).act_mul (sc_rat_proj D {τ | scHere D u τ ≠ m.v})
                (sc_rat_proj D {σ})
              rw [← hm', sc_proj_mul_singleton,
                ite_eq_left (show σ ∈ {τ | scHere D u τ ≠ m.v} from h)]]
          exact (Hom.comp_map _ _ _).le.trans (((S.slot s).pr _).map_mono le_top)
        exact (((S.slot s).pr {σ}).map_mono le_top).trans (hle.trans le_sup_right)
  rw [hgap_v]
  simp only [hgap_g, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← sum_sc_here D σ m.v (c * gap ((S.slot s).branch σ X) ((S.slot s).branch σ (view s m.X)))]
  refine Finset.sum_congr rfl fun u _ => congrArg (scriptWt D u * ·) ?_
  rw [hbr_guard]
  split_ifs
  · rfl
  · rw [BAction.branch, BAction.branch,
      gap_eq_zero.mpr (((S.slot s).pr {σ}).map_mono le_top), mul_zero]

private theorem idx_part_le {H : Stage} {M : H.Motion} {T : Tower M}
    {U V W : T.Sub} {L K : T.Lat} (hu : W ≤ U) (hv : W ≤ V) (h : K ≤ L) :
    V.idx L (TapeFull.subPart U L K) ≤ V.idx L K - W.idx L K := by
  let P := TapeFull.subPart U L K
  have hp : P ≤ L := by
    intro x hx
    obtain ⟨_, hy, _, hz, rfl⟩ := AddSubgroup.mem_sup.mp hx
    exact add_mem hy.1 (h hz)
  have hk : K ≤ P := fun x hx => AddSubgroup.mem_sup.mpr
    ⟨0,zero_mem _,x,hx,zero_add x⟩
  have cut : W.cut L P = ⊥ := by
    refine bot_unique fun z hz => ?_
    obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hz
    exact (Lat.cls_eq_zero L P x).mpr (AddSubgroup.mem_sup.mpr
      ⟨x.val,⟨x.property,hu hx⟩,0,zero_mem _,add_zero _⟩)
  have e : W.idx L P = 0 := by rw [W.idx_of_le hp,cut,Cut.len_bot,zero_div]
  rw [← V.idx_add L P K, ← W.idx_add L P K, e, zero_add]
  exact le_sub_iff_add_le.mpr (add_le_add le_rfl (Sub.idx_mono hv hk))

variable {S : FoldedSqFull D} {s : S.menu} {X : (S.slot s).obj.Cut}

private theorem mask_preserved (h : Mask S s X) {A : D.Bop} (ha : scriptBopRat D A)
    (hc : ∀ B : D.Bop, A * B = B * A)
    (hv : ∀ {Y}, S.Fine Y → ((S.slot s).act A).Stable (S.view s Y)) :
    ((S.slot s).act A).Stable X := by
  have commute {T : D.Bop} (hr : scriptBopRat D T) :
      ((S.slot s).act A).comp ((S.slot s).act T) =
      ((S.slot s).act T).comp ((S.slot s).act A) := by
    rw [← (S.slot s).act_mul ha hr, hc, (S.slot s).act_mul hr ha]
  unfold Hom.Stable at *
  induction h with
  | bot => exact (Hom.map_bot _).le
  | top => exact le_top
  | view hy => exact hv hy
  | ker t ht =>
    refine Hom.map_le.mpr fun x hx => Hom.mem_ker.mpr ?_
    have e := DFunLike.congr_fun (S.res_act ht ha) x
    change (S.res s t) _ = _
    exact e.trans (by rw [Stage.Obj.Hom.comp_apply, Hom.mem_ker.mp hx, map_zero])
  | inf _ _ ih ik =>
    exact le_inf ((Hom.map_mono _ inf_le_left).trans ih) ((Hom.map_mono _ inf_le_right).trans ik)
  | sup _ _ ih ik => rw [Hom.map_sup]; exact sup_le_sup ih ik
  | map _ r ih =>
    rw [← Hom.comp_map, commute r, Hom.comp_map]
    exact Hom.map_mono _ ih
  | @comap Y T _ r ih =>
    refine (((S.slot s).act T).gc _ _).mp ?_
    rw [← Hom.comp_map, ← commute r, Hom.comp_map]
    exact (Hom.map_mono _ (((S.slot s).act T).gc.l_u_le Y)).trans ih

private theorem mask_split (h : Mask S s X) : (S.slot s).Split X := by
  intro σ
  refine mask_preserved h (sc_rat_proj D {σ}) ?_ (fun hy => S.tie.split s hy.good σ)
  intro T
  ext1 τ
  simp only [Pi.mul_apply, sc_proj_apply]
  split <;> simp

private theorem bite_le {B : S.tape.Hist} (H : ScCurrent S.toSquareFull S.Good S.view B)
    (reg : MaskRegular S s) (hx : Mask S s X)
    {m : Move D.K S.tape.Cut} (hm : S.Fine m.X) :
    ∑ u ∈ sc_fiber D m.v.1, scriptWt D u *
      ((S.slot s).red u X).idx (scBases S.toSquareFull S.view B s u)
        (scBases S.toSquareFull S.view (m :: B) s u) ≤
      (VPlaceWeight m.v.2 * m.d) * s.val.rate * gap X (S.view s m.X) := by
  rw [mul_assoc _ m.d, mul_assoc (VPlaceWeight m.v.2),
    ← core_sum_gap_guard H.core s (m := m) hm.good (mask_split hx) (m.d * s.val.rate)]
  refine Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (S.W.pos u).le
  have hi : Mask S s (X ⊓ scGuard S.toSquareFull S.view s m u) :=
    hx.inf ((Mask.view hm).sup (Mask.map Mask.top (sc_rat_proj D _)))
  have hsh : boardShift (S.slot s).toBoard u m.d (scBases S.toSquareFull S.view B s u) ≤
      scBases S.toSquareFull S.view B s u :=
    (board_shift_le (S.slot s).toBoard u).mpr
      ((scCurrent_plate H s).pow_pos u m.nonneg)
  rw [scBases_cons, ite_eq_left ((mem_sc_fiber D m.v.1 u).mp hu)]
  refine (idx_part_le (((S.slot s).can 0).red_mono u (inf_le_right (a := X)))
    (((S.slot s).can 0).red_mono u inf_le_left) hsh).trans_eq ?_
  change ((S.slot s).red u X).idx _ _ - ((S.slot s).red u (X ⊓ scGuard S.toSquareFull S.view s m u)).idx _ _ = _
  rw [Mask.FeeWidth.board_cal_idx_shift (S.slot s).toBoard (reg.cal hx),
    Mask.FeeWidth.board_cal_idx_shift (S.slot s).toBoard (reg.cal hi), gap_eq]
  ring

private theorem charge_le (reg : MaskRegular S s) (hx : Mask S s X)
    {B : S.tape.Hist} (H : ScCurrent S.toSquareFull S.Good S.view B) (hf : B.On S.Fine) (w : ℝ) :
    ((S.slot s).can w).price X - (scCharged S.toSquareFull S.view B s w).price X ≤
      (B.map fun m => (VPlaceWeight m.v.2 * m.d) * s.val.rate * gap X (S.view s m.X)).sum := by
  induction B with
  | nil =>
    have h := ((S.slot s).can w).price_modify_sum (scBases S.toSquareFull S.view [] s)
      (scBases_fin S.toSquareFull S.view [] s) ∅ (fun _ _ => rfl)
      ((plate_good_can _ w).mpr (reg.good hx))
    unfold scCharged
    rw [h,Finset.sum_empty,add_zero,sub_self]
    exact le_rfl
  | cons m B ih =>
    have hB : ScCurrent S.toSquareFull S.Good S.view B :=
      ⟨H.core, fun a ha => H.active a (List.mem_cons_of_mem _ ha),
        fun a ha => H.good a (List.mem_cons_of_mem _ ha)⟩
    have hi := ih hB (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    have hd := ((S.slot s).can w).price_modify_diff (scBases S.toSquareFull S.view B s)
      (scBases_fin S.toSquareFull S.view B s) (scBases S.toSquareFull S.view (m :: B) s)
      (scBases_fin S.toSquareFull S.view (m :: B) s) (sc_fiber D m.v.1)
      (fun u hu => by rw [scBases_cons S.toSquareFull S.view B s m u,
        ite_eq_right ((mem_sc_fiber D m.v.1 u).not.mp hu)])
      ((plate_good_can _ w).mpr (reg.good hx))
    have hb := bite_le hB reg hx (m := m) (hf m (List.mem_cons_self ..))
    rw [List.map_cons,List.sum_cons, add_comm]
    refine le_trans ?_ (add_le_add hi hb)
    unfold scCharged
    rw [hd, ← sub_sub]
    exact (sub_add_cancel _ _).symm.le

private lemma rounds_sum {p : Nat.Primes} {L : Type 1} (g : Levels)
    (f : VPlace D.K p → Fin g.n → L) (a : Move D.K L → ℝ) :
    ((g.rounds f).map a).sum = ∑ v, ∑ i, a (g.step f v i) := by
  rw [g.rounds_eq, List.map_flatten, List.sum_flatten, List.map_reverse, List.map_reverse,
    List.sum_reverse, List.map_ofFn, List.map_ofFn, Fin.sum_ofFn, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, Levels.burst, List.map_map, Finset.sum_map_toList]

lemma dose_bound {p : Nat.Primes} [FlagTheory.{1}] (R : Dose S p) (reg : MaskRegular S s)
    (hx : Mask S s X) (w : ℝ) :
    ((S.slot s).can w).price X - (R.can s w).price X ≤ s.val.rate *
      ∑ v, VPlaceWeight v * -pair (pushF (realize S s) (R.Q v)) (indic X) := by
  have e : (R.can s w).price X = (scCharged S.toSquareFull S.view R.hist s w).price X := by
    have aux {V : Type} {wt : V → ℝ} {W : WC wt}
        {A B : W.Bundle} (he : A = B) {Y : A.obj.Cut} {Z : B.obj.Cut} (h : HEq Y Z) :
        A.price Y = B.price Z := by
      subst B
      cases eq_of_heq h
      rfl
    exact aux (charged_eq S R.hist s w) HEq.rfl
  rw [e]
  refine (charge_le reg hx R.current R.hist_fine w).trans_eq ?_
  rw [R.hist_eq, charges_eq', rounds_sum (D := D), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ShaActivationLower.Duty.dose_gap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Levels.step_v,Levels.step_d,Levels.step_X,realize]
  ring

end Conjectures.Bsd.ShaAvActivationPrimer.Payment

/-! ## Bucket exchange and triangularity -/

namespace Conjectures.Bsd.ShaAvActivationPrimer.ProbeBlocks
open ShaAvArenaV2.NSA ShaAvArenaV2.NSA.GermKit ShaAvArenaV2.Pas
open ShaAvArenaV2.ShelfModel ShaAvJetsComplete ShaWearFixed.Buckets
open ShaOpsSweetspotV2 (opBlockExact)
open FsRebuildFixed.OpExt (Binary hy_zero_eq hy_one_eq germEquiv_germ)
open Classical
variable {S : NSA.Obj.{0}} {K : Type} [Field K]

private lemma idxData [hS : HIdx S] {j : ShelfModel.Stage} {α : Sample → Type}
    (ht : S.token = g j α) (f : ∀ i, Fintype (α i)) (d : ∀ i, DecidableEq (α i)) :
    payload hS.idxFin = pay j f ∧ payload hS.idxDec = pay j d := by
  have hF : (FintObj S).token = g j (fun i => Fintype (α i)) := by
    rw [FintObj, obj₁, NSA.Obj.token_ofToken, ht]; rfl
  have hD : (DecEqObj S).token = g j (fun i => DecidableEq (α i)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, ht]; rfl
  obtain ⟨r,fv,hf⟩ := exists_pay ((tok_payload hS.idxFin).trans hF)
  obtain ⟨q,dv,hd⟩ := exists_pay ((tok_payload hS.idxDec).trans hD)
  exact ⟨hf.symm.trans ((congrArg (pay r.stage) (show fv = fun i => f (r i) from
      Subsingleton.elim ..)).trans (pay_reidx r f)),
    hd.symm.trans ((congrArg (pay q.stage) (show dv = fun i => d (q i) from
      Subsingleton.elim ..)).trans (pay_reidx q d))⟩

private lemma binary_of_pay [HIdx S] {j : ShelfModel.Stage} {α : Sample → Type}
    {A : Op S K Gate} {m : ∀ i, Matrix (α i) (α i) (MonoidAlgebra K Gate)}
    (ht : S.token = g j α) (hm : payload A = pay j m)
    (hb : ∀ i x y k, (m i x y).coeff k = 0 ∨ (m i x y).coeff k = 1) : Binary A := by
  intro x y k
  obtain ⟨r,xv,hx⟩ := exists_pay ((tok_payload x).trans ht)
  obtain ⟨q,yv,hy⟩ := exists_pay ((tok_payload y).trans (ht.trans (g_reidx r _).symm))
  let rq := r.comp q
  obtain ⟨l,kv,hk⟩ := g_surj Gate (germEquiv Gate k)
  let z := Reidx.grow (ShelfModel.Stage.le_joint_left rq.stage l)
  let u := Reidx.grow (ShelfModel.Stage.le_joint_right rq.stage l)
  let a := rq.comp z
  let c := fun i => (m (a i) (xv (q (z i))) (yv (z i))).coeff (kv (u i))
  have e : A.coeff x y k = germ a.stage c := OpAlg.coeff_eq_pay
    (ht.trans (g_reidx a _).symm) (hm.trans (pay_reidx a _).symm)
    (hx.symm.trans (pay_reidx (q.comp z) _).symm) (hy.symm.trans (pay_reidx z _).symm)
    (hk.symm.trans (g_reidx u _).symm)
  have h : {i | c i = 0} ∪ {i | c i = 1} ∈
      (ShelfModel.uf.map (ShelfModel.trim a.stage) : Filter _) :=
    Eventually.of_forall fun i => hb _ _ _ _
  rcases Ultrafilter.union_mem_iff.mp h with h0|h1
  · left; rw [e, hy_zero_eq, ← germ_const a.stage (0 : K)]; exact germ_eq.mpr h0
  · right; rw [e, hy_one_eq, ← germ_const a.stage (1 : K)]; exact germ_eq.mpr h1

private lemma gmat_pay {K : Type} [Field K] (J : Hy ℕ) (x : K) (r : ℕ) :
    ∃ (j : ShelfModel.Stage) (jv : Sample → ℕ),
      germEquiv ℕ J = g j jv ∧ (HFin J).token = g j (fun k => Fin (jv k)) ∧
      payload (Gauge.Gmat J (std x) (std r)) =
        pay j (fun k => (Gauge.rows x (jv k) r).map (MonoidAlgebra.single (1 : Gate))) := by
  obtain ⟨j, jv, hj⟩ := g_surj ℕ (germEquiv ℕ J)
  have hJ : (HFin J).token = g j (fun k => Fin (jv k)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← hj]; rfl
  let s := (support (germEquiv ℕ J)).joint ((support (germEquiv K (std x))).joint (support (germEquiv ℕ (std r))))
  let jv' := (support_le (d := germEquiv ℕ J) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose
  have hj' : g s jv' = germEquiv ℕ J :=
    (support_le (d := germEquiv ℕ J) (j := s) (ShelfModel.Stage.le_joint_left ..)).choose_spec
  have hJ' : (HFin J).token = g s (fun k => Fin (jv' k)) := by
    rw [HFin, NSA.Obj.token_ofToken, ← hj']; rfl
  let xv' := (support_le (d := germEquiv K (std x)) (j := s)
    ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose
  have hx' : g s xv' = germEquiv K (std x) :=
    (support_le (d := germEquiv K (std x)) (j := s)
      ((ShelfModel.Stage.le_joint_left ..).trans (ShelfModel.Stage.le_joint_right ..))).choose_spec
  let rv' := (support_le (d := germEquiv ℕ (std r)) (j := s)
    ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))).choose
  have hr' : g s rv' = germEquiv ℕ (std r) :=
    (support_le (d := germEquiv ℕ (std r)) (j := s)
      ((ShelfModel.Stage.le_joint_right ..).trans (ShelfModel.Stage.le_joint_right ..))).choose_spec
  refine ⟨s, jv', hj'.symm, hJ', ?_⟩
  have hx_ev : ∀ᶠ k in base s, xv' k = x :=
    geq.mp (hx'.trans (show germEquiv K (std x) = g s (fun _ => x) from rfl))
  have hr_ev : ∀ᶠ k in base s, rv' k = r :=
    geq.mp (hr'.trans (show germEquiv ℕ (std r) = g s (fun _ => r) from rfl))
  change payload (fromPayload _ _ _) = _
  rw [payload_fromPayload]
  exact geq.mpr ((hx_ev.and hr_ev).mono fun k ⟨hxk, hrk⟩ => by
    change (⟨Matrix (Fin (jv' k)) (Fin (jv' k)) (MonoidAlgebra K Gate),
      (Gauge.rows (xv' k) (jv' k) (rv' k)).map (MonoidAlgebra.single (1 : Gate))⟩ : D.{0}) = _
    rw [hxk, hrk])

private lemma finite_tri {N n : ℕ} [NeZero N] (x : K) (i j : Fin N) (h : i < j) :
    @Matrix.diagonal (Fin n) (MonoidAlgebra K Gate) (Classical.typeDecidableEq _) _
      (fun z => if bucketStd N n z = i then 1 else 0) *
    ((Gauge.rows x n 0).map (MonoidAlgebra.single (1 : Gate)) *
      @Matrix.diagonal (Fin n) (MonoidAlgebra K Gate) (Classical.typeDecidableEq _) _
        (fun z => if bucketStd N n z = j then 1 else 0)) = 0 := by
  have hd : Classical.typeDecidableEq (Fin n) = (inferInstance : DecidableEq (Fin n)) :=
    Subsingleton.elim _ _
  apply Matrix.ext
  intro a b
  rw [hd, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.zero_apply]
  by_cases ha : bucketStd N n a = i
  · by_cases hb : bucketStd N n b = j
    · have lt : a.val < b.val := lt_of_not_ge fun p =>
        (not_le.mpr h) (hb ▸ ha ▸ (Mesh.bucketStd_mono (N := N) (k := n) (show b ≤ a from p)))
      simp [ha,hb,Gauge.rows,Nat.choose_eq_zero_of_lt lt]
    · simp [hb]
  · simp [ha]

lemma tri {N : ℕ} [NeZero N] (J : Hy ℕ) [HIdx (HFin J)] (x : K) (i j : Fin N)
    (h : i < j) :
    opBlockExact (bucket N J) i * (Gauge.Gmat J (std x) (std 0) *
      opBlockExact (bucket N J) j) = 0 := by
  obtain ⟨s,v,hv,ht,hg⟩ := gmat_pay J x 0
  have e : J = germ s v := (germEquiv ℕ).injective (hv.trans (germEquiv_germ ..).symm)
  obtain ⟨hf,hd⟩ := idxData ht (fun k => inferInstance) (fun k => inferInstance)
  have b (l : Fin N) := block_pay (K := K) (bucket N J) l ht (bucket_pay e)
  refine OpAlg.op_eq_of_pay (OpExt.mul_pay ht hf hd (b i) (OpExt.mul_pay ht hf hd hg (b j)))
    (OpExt.zero_pay ht) ?_
  exact Eventually.of_forall fun k => finite_tri x i j h

private def shuffleMat {n : ℕ} (e : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) (MonoidAlgebra K Gate) :=
  Matrix.of fun x y => if x = e y then 1 else 0

private lemma shuffleMat_left {n : ℕ} (e : Equiv.Perm (Fin n)) :
    shuffleMat (K := K) e.symm * shuffleMat e = 1 := by
  ext x y : 1
  rw [Matrix.mul_apply, Finset.sum_eq_single (e y)]
  · simp [shuffleMat,Matrix.one_apply]
  · intro z _ hz
    simp [shuffleMat,hz]
  · simp

private lemma shuffleMat_move {n N : ℕ} [NeZero N] {i j : Fin N} {e : Equiv.Perm (Fin n)}
    (he : ∀ z, bucketStd N n (e z) = Equiv.swap i j (bucketStd N n z)) :
    shuffleMat (K := K) e *
        @Matrix.diagonal (Fin n) (MonoidAlgebra K Gate) (Classical.typeDecidableEq _) _
          (fun z => if bucketStd N n z = i then 1 else 0) =
      @Matrix.diagonal (Fin n) (MonoidAlgebra K Gate) (Classical.typeDecidableEq _) _
        (fun z => if bucketStd N n z = j then 1 else 0) * shuffleMat e := by
  have hd : Classical.typeDecidableEq (Fin n) = (inferInstance : DecidableEq (Fin n)) :=
    Subsingleton.elim _ _
  apply Matrix.ext
  intro x y
  rw [hd, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : x = e y
  · subst x
    have t : bucketStd N n (e y) = j ↔ bucketStd N n y = i := by
      rw [he]
      exact (Equiv.swap i j).apply_eq_iff_eq_symm_apply.trans (by simp)
    simp [shuffleMat,t]
  · simp [shuffleMat,h]

private lemma exists_shuffle {j : ShelfModel.Stage} {n : Sample → ℕ}
    (ht : S.token = g j (fun i => Fin (n i))) (e : ∀ i, Equiv.Perm (Fin (n i))) :
    ∃ A : Op S K Gate, payload A = pay j (fun i => shuffleMat (K := K) (e i)) := by
  have ht' : (opObj S K Gate).token =
      g j (fun i => Matrix (Fin (n i)) (Fin (n i)) (MonoidAlgebra K Gate)) := by
    rw [opObj,HMatrix,obj₂,NSA.Obj.token_ofToken,ht]; rfl
  exact ⟨fromPayload _ _ ((tok_pay ..).trans ht'.symm),payload_fromPayload ..⟩

lemma exchange {N : ℕ} [NeZero N] {J : Hy ℕ} [HIdx (HFin J)] (dvd : std N ∣ J) (i j : Fin N) :
    ∃ A B : Op (HFin J) K Gate, Binary A ∧ A.Pure ∧ Binary B ∧ B.Pure ∧ B * A = 1 ∧
      A * opBlockExact (bucket N J) i = opBlockExact (bucket N J) j * A := by
  obtain ⟨l,hl⟩ := dvd
  obtain ⟨t,a,ha⟩ := g_surj ℕ (germEquiv ℕ l)
  have e : l = germ t a := (germEquiv ℕ).injective (ha.symm.trans (germEquiv_germ ..).symm)
  let n := fun k => N * a k
  have hj : J = germ t n := by rw [hl,e,← germ_const t N,germ_mul]
  have ht : (HFin J).token = g t (fun k => Fin (n k)) := by
    rw [HFin, NSA.Obj.token_ofToken,hj,germEquiv_germ]; rfl
  choose p hp using fun k => Mesh.bucketStd_perm (N := N) (k := n k)
    (dvd_mul_right N (a k)) (Equiv.swap i j)
  obtain ⟨A,hA⟩ := exists_shuffle (K := K) ht p
  obtain ⟨B,hB⟩ := exists_shuffle (K := K) ht (fun k => (p k).symm)
  have nice {M : Op (HFin J) K Gate} {u : ∀ k, Equiv.Perm (Fin (n k))}
      (hm : payload M = pay t (fun k => shuffleMat (K := K) (u k))) :
      Binary M ∧ M.Pure := by
    constructor
    · refine binary_of_pay ht hm fun k x y a => ?_
      rw [shuffleMat,Matrix.of_apply]
      split
      · change (Finsupp.single (1 : Gate) (1 : K)) a = 0 ∨
          (Finsupp.single (1 : Gate) (1 : K)) a = 1
        rw [Finsupp.single_apply]; split <;> simp
      · exact .inl rfl
    · refine (OpExt.supported_iff_pay {1} ht hm).mpr (Eventually.of_forall fun k x y a h => ?_)
      rw [shuffleMat,Matrix.of_apply] at h
      split at h
      · change (Finsupp.single (1 : Gate) (1 : K)) a ≠ 0 at h
        rw [Finsupp.single_apply] at h
        exact by_contra fun ne => h (if_neg (Ne.symm ne))
      · exact (h rfl).elim
  obtain ⟨hf,hd⟩ := idxData ht (fun k => inferInstance) (fun k => inferInstance)
  have b (z : Fin N) := block_pay (K := K) (bucket N J) z ht (bucket_pay hj)
  refine ⟨A,B,(nice hA).1,(nice hA).2,(nice hB).1,(nice hB).2,?_,?_⟩
  · refine OpAlg.op_eq_of_pay (OpExt.mul_pay ht hf hd hB hA) (OpExt.one_pay ht hd) ?_
    exact Eventually.of_forall fun k => shuffleMat_left (p k)
  · refine OpAlg.op_eq_of_pay (OpExt.mul_pay ht hf hd hA (b i))
      (OpExt.mul_pay ht hf hd (b j) hA) ?_
    exact Eventually.of_forall fun k => shuffleMat_move (hp k)

lemma onProbeExchange [HIdx S] [Nonempty S] [NumberField K]
    {N : ℕ} [NeZero N] {J : Hy ℕ} (p : HP S (HFin J)) (dvd : std N ∣ J)
    (n : Hy ℕ) (i j : Fin N) :
    let b := arrComp (bucket N J) (hpGet p)
    ∃ A B : Op S K Gate, Op.Good n A ∧ Op.Pure A ∧ Op.cost n A = 0 ∧
      OnPort p A ∧ Op.Good n B ∧ B * A = 1 ∧
      A * opBlockExact b i = opBlockExact b j * A := by
  intro b
  letI : HIdx (HFin J) := hidxHFin J
  obtain ⟨A,B,a,hA,z,hB,left,move⟩ := exchange (K := K) dvd i j
  refine ⟨Op.inflate p A, Op.inflate p B,
    (OpAlg.inflate_good p n A).mpr (a.good (FsRebuildFixed.OpExt.Pure.supp hA)),
    (OpAlg.inflate_pure p A).mpr hA, (OpAlg.cost_inflate p n A).trans (a.cost_zero n),
    ⟨A,rfl⟩,(OpAlg.inflate_good p n B).mpr (z.good (FsRebuildFixed.OpExt.Pure.supp hB)),?_,?_⟩
  · rw [← OpAlg.inflate_mul,left,OpAlg.inflate_one]
  · unfold b
    rw [← inflate_block, ← inflate_block, ← OpAlg.inflate_mul, move, OpAlg.inflate_mul]

lemma onProbeTri [HIdx S] {N : ℕ} [NeZero N] {J : Hy ℕ} (p : HP S (HFin J))
    (x : K) (i j : Fin N) (h : i < j) :
    let b := arrComp (bucket N J) (hpGet p)
    opBlockExact b i * (Op.inflate p (Gauge.Gmat J (std x) (std 0)) * opBlockExact b j) = 0 := by
  intro b
  letI : HIdx (HFin J) := hidxHFin J
  unfold b
  rw [← inflate_block, ← inflate_block, ← OpAlg.inflate_mul, ← OpAlg.inflate_mul, tri J x i j h,
    OpAlg.inflate_zero]

end Conjectures.Bsd.ShaAvActivationPrimer.ProbeBlocks

/-! ## Charging a switch on the separated bundle -/

namespace Conjectures.Bsd.ShaAvActivationPrimer.Operators

open Stage Stage.Obj FsRebuildFixed.OpExt ShaAvArenaV2.NSA

variable {D : Script} {W : WC (scriptWt D)} [W.Sound] {s : Stamp}
variable {P : Plate D W s}

lemma sepVert (full : PlateFullFixed D P) {T : D.R} (g : Op.Good D.n T)
    {w w' : ℝ} (hw : w + Op.cost D.n T ≤ w') :
    (P.sep w).Integral (P.sep w') (P.vert T) := by
  have r : scriptBopRat D (scriptLift D T) := fun _ => op_good_rat g
  refine WC.Bundle.Integral.modify (A := P.can w) (B := P.can w')
    P.enf P.enf P.enf_fin P.enf_fin (full.integral g w w' hw) fun m => ?_
  rw [(P.sync r w w' m).hot]
  exact full.enf_maps r m (sc_bop_integralAtFixed_of_good D (fun _ => g) _)

lemma reverseFee {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
    {A : W.Bundle} {f g : Stage.Obj.Hom A.obj A.obj} {k : ℝ}
    (hf : A.Fee A f k) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    A.Fee A g k := by
  let sw : Stage.Obj.Hom (A.prod A).obj (A.prod A).obj :=
    ((A.obj.inl A.obj).comp (A.obj.snd A.obj)) + ((A.obj.inr A.obj).comp (A.obj.fst A.obj))
  have hsw : (A.prod A).Integral (A.prod A) sw := by
    have h1 := WC.Bundle.Fee.comp' (A.integral_inl A) (A.integral_snd A)
    have h2 := WC.Bundle.Fee.comp' (A.integral_inr A) (A.integral_fst A)
    have ha := h1.add' h2
    simp only [add_zero] at ha
    exact ha
  have hsw_apply : ∀ (p : A.obj.α × A.obj.α), sw p = (p.2, p.1) := fun ⟨a, b⟩ => by
    change (b, (0 : A.obj.α)) + ((0 : A.obj.α), a) = (b, a)
    exact Prod.ext (add_zero b) (zero_add a)
  have hmap : sw.map f.graph = g.graph := by
    apply Stage.Obj.Cut.ext
    rintro ⟨y,x⟩
    constructor
    · rintro ⟨⟨a, b⟩, hab, hEq⟩
      have hb : f a = b := Stage.Obj.Hom.mem_graph.mp hab
      have hba : (b, a) = (y, x) := (hsw_apply (a, b)).symm.trans hEq
      have hy : b = y := congrArg Prod.fst hba
      have hx : a = x := congrArg Prod.snd hba
      subst hy; subst hx
      exact Stage.Obj.Hom.mem_graph.mpr (show g b = a from by rw [← hb, hgf a])
    · intro hgx
      have ha : g y = x := Stage.Obj.Hom.mem_graph.mp hgx
      exact ⟨(x, y), Stage.Obj.Hom.mem_graph.mpr (show f x = y from by rw [← ha, hfg y]),
        hsw_apply (x, y)⟩
  have inj : Function.Injective sw := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have q : (b,a) = (d,c) := (hsw_apply _).symm.trans (h.trans (hsw_apply _))
    exact Prod.ext (congrArg Prod.snd q) (congrArg Prod.fst q)
  have le := hsw.map_inj' inj f.graph
  rw [hmap] at le
  exact le_trans hf (add_le_add_left le _)

set_option maxHeartbeats 1100000 in
lemma sepGood (full : PlateFullFixed D P) {T : D.Bop} (g : ∀ σ, Op.Good D.n (T σ))
    {r : ℝ} (hr : 0 ≤ r) (cheap : ∀ σ, Op.cost D.n (T σ) ≤ r) (w : ℝ) :
    (P.sep w).Fee (P.sep w) (P.act T) (r * (s.rate * P.obj.vol)) := by
  have rat : scriptBopRat D T := fun σ => op_good_rat (g σ)
  have hv : (P.sep w).Integral (P.sep (w+r)) (P.act T) := by
    have he : P.act T = ∑ σ : D.Br, P.vert (T σ) * P.pr {σ} := by
      conv_lhs => rw [← one_mul (P.act T), ← P.toBAction.sum_pr, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => P.toBAction.pr_mul_act σ rat
    rw [he]
    refine WC.Bundle.Integral.sum' fun σ _ => ?_
    have hp := full.integral_pr σ w
    have k := WC.Bundle.Fee.comp (sepVert full (g σ)
      (show w + Op.cost D.n (T σ) ≤ w + r from add_le_add le_rfl (cheap σ))) hp
    rw [add_zero] at k
    exact k
  have hi : (P.sep (w+r)).Fee (P.sep w) P.obj.id (r * (s.rate * P.obj.vol)) := by
    have hi := P.fee_id (w+r) w
    rw [add_sub_cancel_left, max_eq_left hr] at hi
    exact WC.Bundle.Fee.modify (A := P.can (w+r)) (B := P.can w) P.enf P.enf P.enf_fin P.enf_fin hi fun m =>
      ⟨_, ⟨board_sync_id P.toBoard m (w+r) w, fun _ h => h⟩, fun _ h => h⟩
  have ho := WC.Bundle.Fee.comp hi hv
  rw [add_zero] at ho
  exact ho

set_option maxRecDepth 4096 in
lemma sepClears (full : PlateFullFixed D P) {T : D.Bop} (rat : scriptBopRat D T)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ σ, Clears D.n r (T σ)) (w : ℝ) :
    (P.sep w).Fee (P.sep w) (P.act T) (2*r*(s.rate * P.obj.vol)) := by
  choose x hx good cheap good' cheap' using h
  let M : D.Bop := fun σ => Op.scalar (x σ)
  have gm : ∀ σ, Op.Good D.n (M σ) := good
  have mr : scriptBopRat D M := fun σ => op_good_rat (gm σ)
  have mb : Function.Bijective (P.act M) := by
    refine P.toBAction.act_bijective mr fun σ => Operators.pureBijective full (mr σ)
      (pure_scalar _) ?_
    exact ⟨⟨Op.scalar (x σ), Op.scalar ((x σ)⁻¹),
      by rw [← op_scalar_mul, mul_inv_cancel₀ (hx σ), op_scalar_one],
      by rw [← op_scalar_mul, inv_mul_cancel₀ (hx σ), op_scalar_one]⟩, rfl⟩
  have mt : ∀ σ, Op.Good D.n ((M*T) σ) := good'
  have hm := sepGood full gm hr cheap w
  have hmt := sepGood full mt hr cheap' w
  let i : Stage.Obj.Iso P.obj P.obj := ⟨P.act M, mb⟩
  have he : i.symm.hom.comp (P.act (M*T)) = P.act T := by
    rw [P.act_mul mr rat]
    exact DFunLike.ext _ _ fun y => i.symm_apply_apply (P.act T y)
  have hh := WC.Bundle.Fee.comp (reverseFee (A := P.sep w) (f := P.act M) (g := i.symm.hom)
    hm (fun x => i.symm_apply_apply x) (fun x => i.apply_symm_apply x)) hmt
  erw [he, ← add_mul, ← two_mul] at hh
  exact hh

end Conjectures.Bsd.ShaAvActivationPrimer.Operators

namespace Conjectures.Bsd.ShaAccessExact.SceneVExact
open ShaAvActivationPrimer
open ShaActivationUpper (Blocks)
open ShaOpsSweetspotV2 (opBlockExact)
open FsRebuildFixed.OpExtras
open PriceFixed Stage Stage.Obj

variable {u : ParamV} {d : ActDataV u}
local instance rNF10 (a : ActDataV u) : NumberField a.K := a.nf
local instance rGal10 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance rIdx10 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] (c : SceneVExact d)

section Realization
open PriceFixed.Fsq ShaAvImpossibleV1.Terminal ShaOpsExactSupportsFull.Assembly
open ShaActivationLower (warp_indic)
local instance rSI10 (a : ActDataV u) : NSA.HIdx a.script.S := a.idx

variable (x : c.State)
lemma realize_motion (g : Gate) (X : c.S.states) :
    realize c.S.toFoldedSqFull c.slot (c.S.motion g X) =
      (c.P.vert (Op.gate g)).map (realize c.S.toFoldedSqFull c.slot X) := by
  have hbot := PriceFixed.grade_bot c.embed.toGrade
  change c.S.view c.slot ⊥ = ⊥ at hbot
  have h := (c.S.tie.show_grade c.slot (state_good' c.S.toFoldedSqFull X)
    c.S.tie.bot (FsRebuildFixed.OpExt.good_gate g)).2
  rw [sup_bot_eq, hbot, sup_bot_eq] at h
  unfold realize
  rw [coe_motion']
  exact h

lemma show_act (g : Gate) : c.showFlag (c.S.meter.act g x) =
    routeFixed c.P.toBAction (fun _ => g) (c.showFlag x) := by
  refine cut_ext' fun t => ?_
  rw [cut_routeFixed, c.cut_show, c.cut_show, Meter.act, gateAct_cut', c.S.action]
  exact c.realize_motion g _

variable {c} {I : Finset ℕ} {X Y : c.Cut}
lemma Still.fixed_indic (h : c.Still I X) {g : Gate} (hg : GateOn g (I : Set ℕ)ᶜ) :
    routeFixed c.P.toBAction (fun _ => g) (indic X) = indic X := by
  unfold routeFixed
  have hh := act_gatesFixed_bijective c.P.toBAction (fun _ => g)
  refine (PriceFixed.push_ind' (X := c.Flag) (Y := c.Flag)
    (embed_toPush (riso_embed (homRIso hh))) X).trans ?_
  exact congrArg indic (h.route hg)

variable [ShaOpsExactSupportsFull.PriceTheoryExact] {x : FoldedSqFull.State c.S.toFoldedSqFull}

lemma Still.nonpos (h : c.Still I X) (T : c.Tensor) (hd : Disjoint I c.l.mark.bits)
    (hx : c.Marker c.l.mark.bits x) :
    pair (c.showFlag x) (indic X) ≤ 0 := by
  refine ShaActivationLower.AVReplica.replica (s := c.site) (A := c.l.mark.bits) (x := x) hx T hd (fun y => pair (c.showFlag y) (indic X))
      ?_ ?_ ?_ (√((actSlot c.q).width) * size (indic X)) ?_
  · erw [c.show_zero]
    simp [pair, size, dist_comm]
  · intro y z
    erw [c.show_cadd y z]
    exact pair_cadd ..
  · intro g hg
    change pair (c.showFlag (c.S.meter.act g x)) _ = _
    rw [c.show_act, ← h.fixed_indic hg, pair_routeFixed, h.fixed_indic hg]
  · intro y
    exact (pair_le ..).trans_eq (by erw [c.size_show]; exact mul_right_comm ..)

namespace Uncolored
lemma factor (h : c.Still I X) (k : ℝ)
    (e : ∀ Z, len (realize c.S.toFoldedSqFull c.slot Z ⊓ X) =
      len (realize c.S.toFoldedSqFull c.slot Z) * k) : c.Uncolored I c.l.mark.bits X where
  still := h
  zero {x} hx := by
    have hx0 : len x = 0 := ShaActivationLower.Marker.len_zero (s := c.site) hx
    have ha : pair (c.showFlag x) (anchor k) = 0 := by
      rw [pair_anchor, c.len_show, hx0, mul_zero, mul_zero]
    change pair (c.showFlag x) (indic X) = 0
    rw [← ha, ← PriceFixed.spread_pair', ← PriceFixed.spread_pair' (c.showFlag x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have et := e ⊤
    rw [c.embed.top] at et
    simp only [PriceFixed.layer, indic, CutTheory.pair_ind, pair_anchor, CutTheory.len_ind, c.cut_show,
      e, et, mul_comm k]

lemma bot : c.Uncolored I c.l.mark.bits ⊥ :=
  factor (fun _ _ => Hom.Stable.bot) 0 (fun _ => by rw [inf_bot_eq, Cut.len_bot, mul_zero])

lemma top : c.Uncolored I c.l.mark.bits ⊤ :=
  factor (fun _ _ => Hom.Stable.top) 1 (fun _ => by rw [inf_top_eq, mul_one])

lemma inf_sup (T : c.Tensor) (hd : Disjoint I c.l.mark.bits)
    (h : c.Uncolored I c.l.mark.bits X) (k : c.Uncolored I c.l.mark.bits Y) :
    c.Uncolored I c.l.mark.bits (X ⊓ Y) ∧ c.Uncolored I c.l.mark.bits (X ⊔ Y) := by
  have hi := h.still.inf k.still
  have hs := h.still.sup k.still
  suffices z : ∀ {x : FoldedSqFull.State c.S.toFoldedSqFull}, c.Marker c.l.mark.bits x →
      pair (c.showFlag x) (indic (X ⊓ Y)) = 0 ∧ pair (c.showFlag x) (indic (X ⊔ Y)) = 0 from
    ⟨⟨hi,fun hx => (z hx).1⟩,⟨hs,fun hx => (z hx).2⟩⟩
  intro x hx
  have a := pair_supermod (indic X) (indic Y) (c.showFlag x)
  unfold indic at a
  rw [← CutTheory.ind_inf, ← CutTheory.ind_sup] at a
  simp_rw [← AR.pair_comm (c.showFlag x)] at a
  change pair (c.showFlag x) (indic X) + pair (c.showFlag x) (indic Y) ≤
    pair (c.showFlag x) (indic (X ⊓ Y)) + pair (c.showFlag x) (indic (X ⊔ Y)) at a
  have zx : pair (c.showFlag x) (indic X) = 0 := h.zero hx
  have zy : pair (c.showFlag x) (indic Y) = 0 := k.zero hx
  constructor <;> linarith only [hi.nonpos T hd hx, hs.nonpos T hd hx, a, zx, zy]

lemma basis (T : c.Tensor) (hd : Disjoint I c.l.mark.bits) :
    PriceFixed.IsBasisLattice {X | c.Uncolored I c.l.mark.bits X} where
  top_mem := top
  bot_mem := bot
  supClosed := fun _ _ h k => (inf_sup T hd h k).2
  infClosed := fun _ _ h k => (inf_sup T hd h k).1

end Uncolored

end Realization

section WhiteCost
open ShaAvImpossibleV1.Terminal ShaOpsExactSupportsFull.Assembly PriceFixed.Fsq
open ShaActivationUpper (white_cost_arithmetic weighted_paid_bound)
private lemma read_tag_invariant {X : Type 1} [Flags X] [FlagTheory.{1}] {α : Type*} (m : Meter X) (f : TapeBits → α) (g : Gate)
    (h : ∀ w, f (g w) = f w) : m.act g (m.read f) = m.read f := by
  unfold Meter.read Meter.eval reading
  split
  · next he =>
      let k := he.choose
      let I := he.choose_spec.choose
      have p : Presents f k I := he.choose_spec.choose_spec.1
      have a : m.act (k⁻¹ * (g * k)) (m.dial (ones I)) = m.dial (ones I) := by
        apply m.pos
        intro x y
        rw [p, p]
        have aux (w : TapeBits) : k ((k⁻¹ * (g * k)) w) = g (k w) := by
          rw [← Gate.mul_apply, mul_inv_cancel_left, Gate.mul_apply]
        rw [aux, aux, h, h]
      change gateAct m.action g (gateAct m.action k (m.dial (ones I))) = _
      rw [← gateAct_mul', ← mul_inv_cancel_left k (g * k), gateAct_mul']
      exact congrArg (m.act k) a
  · change m.act g (m.act 1 (m.dial 0)) = m.act 1 (m.dial 0)
    rw [m.dial_zero, Meter.act, gateAct_zero', gateAct_zero']

lemma fixed_target {g : Gate} (hg : g ∈ c.l.safe) (v : VPlace d.K d.arena.p) :
    c.S.meter.act g (c.target v) = c.target v := by
  rw [target, Meter.act, c.S.action, gateAct_dil', marker, gateAct_dil', ← c.S.action]
  exact congrArg (dil _) (congrArg (dil _) (read_tag_invariant c.S.meter (c.tag v ∘ c.l.mark) g
    (fun z => congrArg (c.tag v) (hg z))))

lemma ch_target (v : VPlace d.K d.arena.p) : c.S.meter.Ch c.l.mark.bits (c.target v) := by
  obtain ⟨⟨z,hz,h⟩,_⟩ := Chi.paired_read c.S.meter (c.balanced v) (c.mark_dep v)
    (u := u.base) c.entropy_lo c.entropy_hi
  let a := scale c.q * bigP u * u.L
  have ha : 0 ≤ a := (mul_pos (mul_pos (scale_pos _) (bigP_pos u)) (pL_pos_V u)).le
  refine ⟨⟨z.gate,a • z.vec⟩,⟨hz.gate,(Finset.coe_subset.mpr Finsupp.support_smul).trans
    hz.support⟩,?_⟩
  change c.S.meter.act z.gate (c.S.meter.dial (a • z.vec)) = dil a (c.marker v)
  rw [ShaActivationLower.AVReplica.dial_smul' _ ha, Meter.act, gateAct_dil']
  exact congrArg (dil a) h

section
variable {D : Script} (S : FoldedSqFull D)
open scoped Topology
lemma state_res {s t : S.menu} (ht : t.val.Thin s.val) (X : S.states) :
    (S.res s t).map (S.view s X.val) = S.view t X.val := by
  obtain ⟨F,hF,kF⟩ := mem_closure_iff_seq_limit.mp ((mem_states_iff' S).mp X.property)
  have k (i : S.menu) : Tendsto (fun n => S.view i (F n)) atTop (𝓝 (S.view i X.val)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have he (n : ℕ) : dist (S.view i (F n)) (S.view i X.val) = i.val.width * dist (F n) X.val := by
      rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
      dsimp only [d1]
      have f : S.Nice (F n) := hF n
      rw [Mask.feeGapView S i f.good (state_good' S X), Mask.feeGapView S i (state_good' S X) f.good, mul_add]
    simp_rw [he]
    simpa using (tendsto_iff_dist_tendsto_zero.mp kF).const_mul i.val.width
  refine tendsto_nhds_unique_of_eventuallyEq (((S.res s t).continuous_map.tendsto _).comp (k s))
    (k t) (Eventually.of_forall fun i => ?_)
  have f : S.Nice (F i) := hF i
  exact Mask.feeResView S f.toFine ht

lemma state_slice {s t : S.menu} (ht : t.val.Thin s.val) (X : S.states) :
    len (realize S s X ⊓ (S.res s t).ker) =
      len (realize S s X) * (1 - t.val.width / s.val.width) := by
  have h := (S.res s t).len_map (S.view s X.val)
  rw [state_res S ht, gap_eq, Mask.feeLenView S t (state_good' S X),
    Mask.feeLenView S s (state_good' S X)] at h
  unfold realize
  rw [Mask.feeLenView S s (state_good' S X), mul_sub, mul_one,
    mul_right_comm _ (len X.val), mul_div_cancel₀ _ (stamp_width_pos s.val).ne']
  linarith only [h]
end

variable [ShaOpsExactSupportsFull.PriceTheoryExact]

lemma uncolored_depth (N : ℕ) [NeZero N] (I : Finset ℕ) (t : ℝ) :
    c.Uncolored I c.l.mark.bits (cut (c.depth N) t) := by
  have still : c.Still I (cut (c.depth N) t) :=
    fun g _ => c.stable_depth N (gatesFixed_rat d.script (fun _ => g)) t
  rw [cut_depth, ledge] at still ⊢
  cases h : Budget.thinner c.q N (Budget.mark u N t) with
  | none => exact Uncolored.top
  | some v =>
    rw [h] at still
    rw [CabinetFull.suffix, Fee.request] at still ⊢
    split
    · rename_i k
      rw [dif_pos k] at still
      let j : c.S.menu := ⟨v,k.1⟩
      exact Uncolored.factor still (1 - v.width / c.slot.val.width)
        (state_slice c.S.toFoldedSqFull (s := c.slot) (t := j) k.2)
    · exact Uncolored.top

lemma Primer.clean_work {c : SceneVExact d} {w : WorkshopV d (scale c.q)}
    {J : ArchKitV d.arena} {N : ℕ} [NeZero N] {Y Z : c.Flag}
    (h : c.Primer w J N Y Z) (T : c.Tensor) :
    ∃ I : Finset ℕ, Disjoint I c.l.mark.bits ∧
      ∀ t, c.Uncolored I c.l.mark.bits (cut (c.work N Z) t) := by
  obtain ⟨I,hd,z⟩ := h.clean
  refine ⟨I,hd,?_⟩
  exact (ShaActivationUpper.SimpleOn.cadd (L := c.Cut) ⟨h.simple,z⟩
    ⟨c.simple_depth N,c.uncolored_depth N I⟩ (Uncolored.basis T hd).isSublattice).mem

lemma near_price :
    dist (shift c.dose.price c.cash) (c.site.price c.target) ≤ scale c.q / u.P := by
  have h := c.site.law.lip (fun v => shift (c.dose.Q v) c.cash) c.target
  rw [c.site.law.cash c.dose.Q (fun _ => c.cash), ← Finset.sum_mul, c.site.w_sum, one_mul] at h
  have e : c.dose.price = c.site.price c.dose.Q := by
    exact c.dose.price_eq.trans (congrFun (site_price c.S d.arena.unram targetMenu).symm c.dose.Q)
  rw [e]
  refine h.trans ((Finset.sum_le_sum (fun v _ =>
    mul_le_mul_of_nonneg_left (c.near v) (c.site.w_pos v).le)).trans_eq ?_)
  rw [← Finset.sum_mul, c.site.w_sum, one_mul]

lemma fixed_price {g : Gate} (h : g ∈ c.l.safe) :
    c.S.meter.act g (c.site.price c.target) = c.site.price c.target :=
  (c.site.law.act c.target g).symm.trans (congrArg c.site.price (funext (c.fixed_target h)))

def White (X : c.Cut) : Prop :=
  ∀ {x : c.State}, c.Marker c.l.mark.bits x →
    (∀ g ∈ c.l.safe, c.S.meter.act g x = x) → pair (c.showFlag x) (indic X) = 0

variable {c} {X : c.Cut}

set_option maxRecDepth 4000 in
omit [ShaOpsExactSupportsFull.PriceTheoryExact] in
lemma white_error {x y : FoldedSqFull.State c.S.toFoldedSqFull}
    (h : pair (c.showFlag x) (indic X) = 0)
    (dxy : dist (shift y c.cash) x ≤ scale c.q / u.P) :
    |pair (c.showFlag y) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) := by
  have pos : 0 < (actSlot c.q).width := by rw [actSlot_width_eq]; exact mul_pos (scale_pos _) (by norm_num)
  have hp := abs_pair_sub_left (c.showFlag (shift y c.cash)) (c.showFlag x) (indic X)
  rw [h, sub_zero] at hp
  have hlen : len (indic X) = len X := PriceFixed.len_ind' (X := c.Flag) X
  have hsize : size (indic X) ^ 2 = len X := by
    rw [← pair_self]
    exact (PriceFixed.pair_ind' (X := c.Flag) X X).trans (congrArg len (inf_idem X))
  rw [← hlen, ← pair_shift_left, ← c.show_shift]
  apply hp.trans
  refine le_of_sq_le_sq ?_ (mul_nonneg pos.le
    (div_nonneg (scale_pos _).le (pP_pos_V u).le))
  rw [mul_pow, c.dist_sq_show, hsize]
  have hw : len X ≤ (actSlot c.q).width := (Cut.len_le_vol X).trans_eq c.vol
  calc
    _ ≤ (actSlot c.q).width * (scale c.q / u.P) ^ 2 * (actSlot c.q).width := by
      have := len_nonneg X
      have := pos
      gcongr
    _ = _ := by ring

lemma White.error_charge (h : c.White X) (v : VPlace d.K d.arena.p) :
    |pair (c.showFlag (c.dose.Q v)) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) :=
  white_error (h (.ch (c.ch_target v)) (fun _ hg => c.fixed_target hg v)) (c.near v)

lemma White.error_quote (h : c.White X) :
    |pair (c.dose.quoteOn c.slot) (indic X) + c.cash * len X| ≤
      (actSlot c.q).width * (scale c.q / u.P) :=
  white_error (h ⟨c.target,c.ch_target,rfl⟩ (fun _ hg => c.fixed_price hg)) c.near_price

set_option maxRecDepth 5000 in
lemma White.cost_of_payment (h : c.White X)
    (pay : c.critical.price X - (c.dose.can c.slot (actSlot c.q).width).price X ≤
      (actSlot c.q).rate * ∑ v, VPlaceWeight v * (-pair (c.showFlag (c.dose.Q v)) (indic X))) :
    c.dose.cost c.slot X ≤ c.balance X + scale c.q / u.P := by
  have r := (stampRatePos (actSlot c.q)).le
  have w : 2 * ((actSlot c.q).rate * (actSlot c.q).width) ≤ 1 := by
    rw [stampRateMul]
    linarith only [actSlot_nu_le c.q]
  have b := pay.trans (weighted_paid_bound (fun v => (VPlaceWeight_pos v).le)
    sum_VPlaceWeight r h.error_charge)
  exact white_cost_arithmetic r (div_nonneg (scale_pos _).le (pP_pos_V u).le) w
    (price := c.critical.price X) (base := (c.dose.can c.slot (actSlot c.q).width).price X)
    (by ring) b h.error_quote

end WhiteCost

section Printing
open ShaAvImpossibleV1.Terminal ShaOpsExactSupportsFull.Assembly PriceFixed.Fsq
variable [ShaOpsExactSupportsFull.PriceTheoryExact] {c} {w : WorkshopV d (scale c.q)} {T : d.script.Bop}

lemma Operator.warp_show (op : c.Operator w T) {x : c.State}
    (hx : ∀ g ∈ c.l.safe, c.S.meter.act g x = x) :
    warp (c.P.act T) (c.showFlag x) = c.showFlag x := by
  apply warp_eq
  intro t
  rw [cut_show]
  let S := c.S.toFoldedSqFull
  have hg := state_good' S (cut x t)
  refine ShaActivationLower.Channels.act_map_le c.P.toBAction (S.tie.split c.slot hg) op.rat ?_
  intro σ
  refine Day.stable_on (S := S) c.slot hg (state_inv' S (cut x t)) ?_
    (op.rat σ) (op.eligible σ).supp
  intro g kg
  have e : S.motion g (cut x t) = cut x t := by
    have he : gateAct S.motion g x = x := by
      rw [show S.motion = c.S.meter.action from c.S.action.symm]
      exact hx g kg
    rw [← gateAct_cut' S.motion g x, he]
  exact ((coe_motion' S g _).symm.trans (congrArg (Subtype.val : S.states → _) e)).le

lemma Operator.white_unwarp (op : c.Operator w T) {z : c.Flag} (hz : ∀ t, c.White (cut z t))
    (t : ℝ) : c.White (cut (unwarp (c.P.act T) z) t) := by
  intro x hx hi
  let f := c.P.act T
  have pair_iso (a b : c.Flag) : pair (warp f a) (warp f b) = pair a b := by
    have h := embed_pair_push (X := c.Flag) (Y := c.Flag) (riso_embed (warpIso f)) a b
    rwa [one_mul] at h
  have wi (X : c.Cut) : warp f (indic X) = indic (warpIso f X) :=
    push_ind' (X := c.Flag) (Y := c.Flag) (riso_toPush (warpIso f)) X
  rw [← pair_iso, op.warp_show hi, wi, ← cut_warp, warp_unwarp]
  exact hz t hx hi

lemma Primer.white_print {J : ArchKitV d.arena} {N : ℕ} [NeZero N] {Y Z : c.Flag}
    (h : c.Primer w J N Y Z) (tensor : c.Tensor) (op : c.Operator w T) (t : ℝ) :
    c.White (cut (c.printFlag N T Z) t) := by
  obtain ⟨I,_,clean⟩ := h.clean_work tensor
  exact op.white_unwarp (z := c.work N Z) (fun r _ hx _ => (clean r).zero hx) t

end Printing

section PrintCost
variable [ShaOpsExactSupportsFull.PriceTheoryExact] {c} {w : WorkshopV d (scale c.q)}
    {T : d.script.Bop} {J : ArchKitV d.arena} {N : ℕ} [NeZero N] {Y Z : c.Flag}

/-- The cost of every printed cut, with the true charged bases. -/
lemma Primer.print_cost (h : c.Primer w J N Y Z) (full : FullScene c)
    (tensor : c.Tensor) (op : c.Operator w T) (t : ℝ) :
    c.dose.cost c.slot (cut (c.printFlag N T Z) t) ≤
      c.balance (cut (c.printFlag N T Z) t) + scale c.q / u.P := by
  refine White.cost_of_payment (c := c) (X := cut (c.printFlag N T Z) t)
    (h.white_print tensor op t) ?_
  exact Payment.dose_bound c.dose (maskRegular_of_full c.S.toFoldedSqFull full c.slot)
    ((h.masked_print op.rat).mem t) (actSlot c.q).width

end PrintCost

open ShaActivationUpper (tally SimpleOn tally_sub_le)
open ShaWearFixed ShaAvImpossibleV1.Terminal
open FsRebuildFixed.OpExt
local instance zSound10 (a : SceneVExact d) : a.S.W.Sound := a.S.sound
local instance zFits10 (a : ActDataV u) : Fits a.script.S a.script.n := a.fits
local instance zNe10 (a : ActDataV u) : Nonempty a.script.S := a.ne

section VoucherInput
lemma funded : c.critical.Funded := ShaActivationUpper.funded c.S.toSquareFull c.slot

lemma gaugeRat (w : WorkshopV d (scale c.q)) :
    scriptBopRat d.script (w.gauge.G 0) :=
  fun σ => op_good_rat ((gauge_inverse w.gauge).Ggood 0 σ)

lemma gaugeBijective (w : WorkshopV d (scale c.q)) :
    Function.Bijective (c.P.act (w.gauge.G 0)) := by
  have ok := gauge_inverse w.gauge
  have rb : scriptBopRat d.script (ShaAvJetsComplete.GaugeExt.B w.gauge) :=
    fun σ => op_good_rat (ok.Bgood σ)
  refine hom_bijective_of_comp (g := c.P.act (ShaAvJetsComplete.GaugeExt.B w.gauge)) ?_ ?_
  · rw [← c.P.act_mul rb (c.gaugeRat w), ok.BG, c.P.act_one]
  · rw [← c.P.act_mul (c.gaugeRat w) rb, ok.GB, c.P.act_one]

lemma gaugeStable (w : WorkshopV d (scale c.q)) {X : c.Cut} (f : c.Fresh w X) :
    (c.P.act (w.gauge.G 0)).Stable X :=
  f (c.gaugeRat w) ((gauge_inverse w.gauge).Gpure 0) (fun _ => ⟨_,rfl⟩)

lemma gaugeFix (w : WorkshopV d (scale c.q)) {x : c.Flag} (f : ∀ t, c.Fresh w (cut x t)) :
    warp (c.P.act (w.gauge.G 0)) x = x :=
  warp_eq _ _ (fun t => c.gaugeStable w (f t))

variable {c} in
lemma Masked.stock {x : c.Flag} (h : c.Masked x) (full : FullScene c) :
    ShaActivationUpper.SimpleOn c.critical.stock x :=
  ⟨h.simple, fun t => (plate_good_can _ _).mpr ((h.mem t).regular full).good⟩

variable {c} in
lemma Masked.push_act {x : c.Flag} (h : c.Masked x) {A : d.script.Bop}
    (r : scriptBopRat d.script A) (b : Function.Bijective (c.P.act A)) :
    c.Masked (warp (c.P.act A) x) := by
  constructor
  · refine (h.simple.image (warpIso (c.P.act A))).subset ?_
    rintro _ ⟨t,rfl⟩
    rw [cut_warp]
    exact Set.mem_image_of_mem _ (Set.mem_range_self _)
  · intro t
    rw [cut_warp_of_bijective _ _ b]
    exact Mask.map (h.mem t) r

variable (v : VoucherV d c.q)
abbrev ask (t : ℝ) : FeeProbe d.script := Ramp.probe (v.fixedPlan.ramp t) v.fixedPlan.ok
abbrev shrunk : c.P.toBoard.Bases := c.S.shrink c.slot (c.ask v 0)
abbrev billCut : c.Cut → ℝ := c.critical.receipt (c.shrunk v) (c.S.shrink_fin c.slot (c.ask v 0))

set_option maxRecDepth 4096 in
lemma uses_ticket :
    tally (c.billCut v) (warp (c.P.act (v.w.gauge.G 0)) (c.ramp v.w v.N))
      (-(4*C0)) (2*C0) = v.fixedPlan.ticket c.S.fee := by
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [cut_warp_of_bijective _ _ (c.gaugeBijective v.w), c.ramp_web]
  exact (CabinetFactsFull.fee_extra c.S.toCabinetFull (s := c.slot) (p := c.ask v t)
    (ShaInitialV2.W5.FeeExt.valid_mono (v.fixedPlan.valid t) c.menu)).symm

variable [ShaOpsExactSupportsFull.PriceTheoryExact] {c} {J : ArchKitV d.arena} {Y Z : c.Flag}

set_option maxRecDepth 4096 in
lemma Primer.input (h : c.Primer v.w J v.N Y Z) (full : FullScene c) :
    tally (c.billCut v) (warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)) (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.fixedPlan.ticket c.S.fee := by
  have rg := c.gaugeRat v.w
  have bg := c.gaugeBijective v.w
  have stock := (h.masked_load.push_act rg bg).stock full
  have le : c.shrunk v ≤ c.critical.base := c.S.shrink_le c.slot (c.ask v 0)
  have cap : warp (c.P.act (v.w.gauge.G 0)) (c.ramp v.w v.N) ≤ anchor (2*C0) := by
    apply le_anchor_iff'.mpr
    intro t ht
    rw [cut_warp, le_anchor_iff'.mp (c.cap_ramp v.w v.N).2 t
      (lt_of_le_of_lt ((div_le_one (pL_pos_V u)).mpr (pConst_le_L _ (by norm_num)) |>.trans
        (by norm_num [C0])) ht)]
    exact (warpIso _).toOrderIso.map_bot
  refine (tally_sub_le (f := c.billCut v) stock.simple
    (fun t => c.funded.receipt_nonneg le (stock.mem t))
    (by norm_num [C0] : C0 + -(4*C0) ≤ -3*C0)
    (by norm_num [C0] : 2*C0 ≤ C0 + 2*C0)).trans ?_
  rw [h.load_ramp, warp_cadd, c.gaugeFix v.w h.fresh]
  refine (c.funded.tally_receipt le (h.masked.stock full)
    (((c.masked_ramp v.w v.N).push_act rg bg).stock full) h.cap cap
    (by norm_num [C0]) (by norm_num [C0] : -(4*C0) ≤ 2*C0)).trans ?_
  exact add_le_add h.cost (c.uses_ticket v).le

end VoucherInput

/-! ## Reconstructing the printed flag -/

section Exhibit
open NSA

variable (w : WorkshopV d (scale c.q)) (N : ℕ) [NeZero N]

lemma rackMask (i : Fin N) :
    Mask c.S.toFoldedSqFull c.slot ((c.racks w N).block i) :=
  Mask.map (T := scriptLift d.script (opBlockExact (c.label w N) i))
    Mask.top (fun _ => rat_opBlockExact ..)

lemma goodMask (full : FullScene c) {X : c.Cut} (h : Mask c.S.toFoldedSqFull c.slot X) :
    c.critical.Good X := (plate_good_can _ _).mpr (h.regular full).good

lemma rackDebt (full : FullScene c) :
    ∑ i, c.critical.debt ((c.racks w N).block i) ≤ c.critical.debt ⊤ := by
  have int (i) : c.critical.Integral c.critical (c.P.toBAction.block (c.label w N) i) :=
    (full c.slot).integral (good_opBlockExact _ _) _ _ (by rw [cost_opBlockExact, add_zero])
  have o := c.P.toBAction.block_ortho (c.label w N)
  have p : StageOrtho (c.P.toBAction.block (c.label w N)) := ⟨o.sq,o.mul⟩
  have e := WC.Bundle.ortho_price_iSup p int (X := (c.racks w N).block)
    (fun _ => le_rfl) (fun i => c.goodMask full (c.rackMask w N i))
  erw [(c.racks w N).cover] at e
  unfold WC.Bundle.debt
  rw [Finset.sum_neg_distrib]
  exact (congrArg Neg.neg e).symm.le

set_option maxRecDepth 4096 in
lemma exchangeDebt (full : FullScene c) (dvd : std N ∣ w.gauge.J)
    {X : c.Cut} (hx : Mask c.S.toFoldedSqFull c.slot X) (fresh : c.Fresh w X) (i j : Fin N) :
    c.critical.debt ((c.racks w N).block i ⊓ X) ≤
      c.critical.debt ((c.racks w N).block j ⊓ X) := by
  obtain ⟨A,B,a,p,z,onP,b,left,mv⟩ :=
    ProbeBlocks.onProbeExchange (K := d.K) w.gauge.port dvd d.n j i
  have ra := op_good_rat a
  have rb := op_good_rat b
  have inj : Function.Injective (c.P.vert A) := by
    refine Function.LeftInverse.injective (g := c.P.vert B) fun t => ?_
    rw [← Hom.mul_apply, ← c.P.toBAction.vert_mul rb ra, left, c.P.toBAction.vert_one]
    rfl
  have eq : (c.P.vert A).map X = X :=
    eq_of_len_eq (fresh (T := scriptLift d.script A) (fun _ => ra) (fun _ => p)
      (fun _ => onP)) (Hom.len_map_of_injective inj X)
  have blk (k) := c.P.toBAction.block_range_eq (c.label w N) k
    (fresh (T := scriptLift d.script (opBlockExact (c.label w N) k))
      (fun _ => rat_opBlockExact ..) (fun _ => pure_opBlockExact ..) (fun _ => c.block_probe w N k))
  have e : (c.P.vert A).map ((c.racks w N).block j ⊓ X) = (c.racks w N).block i ⊓ X := by
    change A * opBlockExact (c.label w N) j = opBlockExact (c.label w N) i * A at mv
    unfold racks
    rw [blk j, blk i]
    unfold BAction.block
    rw [← Hom.mul_map, ← c.P.toBAction.vert_mul ra (rat_opBlockExact ..), mv,
      c.P.toBAction.vert_mul (rat_opBlockExact ..) ra, Hom.mul_map, eq]
  have integ : c.critical.Integral c.critical (c.P.vert A) :=
    (full c.slot).integral a _ _ (by rw [z,add_zero])
  have deg := integ.map_inj' inj ((c.racks w N).block j ⊓ X)
  erw [e, (c.goodMask full ((c.rackMask w N j).inf hx)).price,
    (c.goodMask full ((c.rackMask w N i).inf hx)).price] at deg
  exact neg_le_neg (WithBot.coe_le_coe.mp deg)

set_option maxRecDepth 4096 in
lemma gaugePres (j : Fin N) :
    (c.P.act (w.gauge.G 0)).map ((c.racks w N).block j) ≤ (c.racks w N).mask (Set.Ici j) := by
  refine StageOrtho.le_of_map_le (c.P.toBAction.sum_block (c.label w N)) fun i => ?_
  by_cases h : j ≤ i
  · exact (Hom.map_le_range _ _).trans ((c.racks w N).block_le_mask h)
  let pr (k : Fin N) := scriptLift d.script (opBlockExact (c.label w N) k)
  have rat (k) : scriptBopRat d.script (pr k) := fun _ => rat_opBlockExact ..
  have e : pr i * (w.gauge.G 0 * pr j) = 0 := by
    funext σ
    exact ProbeBlocks.onProbeTri w.gauge.port (w.gauge.h σ) i j (lt_of_not_ge h)
  change (c.P.act (pr i)).map ((c.P.act (w.gauge.G 0)).map ((c.P.act (pr j)).map ⊤)) ≤ _
  rw [← Hom.comp_map, ← Hom.comp_map, ← c.P.act_mul (rat i) (c.gaugeRat w),
    ← c.P.act_mul _ (rat j), mul_assoc, e, FsRebuildFixed.FSBase.BAct.act_zero, Hom.zero_map]
  · exact bot_le
  · exact fun σ => op_rat_mul (rat i σ) (c.gaugeRat w σ)

set_option maxRecDepth 4096 in
lemma exhibit (full : FullScene c) (dvd : std N ∣ w.gauge.J) (many : 64 ∣ N)
    {x : c.Flag} (hx : c.Masked x) (fresh : ∀ t, c.Fresh w (cut x t)) :
    tally c.critical.balance x (-(2*C0)) (2*C0) ≤
      64 * tally c.critical.balance
        (warp (c.P.act (w.gauge.G 0)) (cadd x (c.offset w N))) (-3*C0) (2*C0) := by
  let D : Set c.Cut := {X | Mask c.S.toFoldedSqFull c.slot X}
  have hf : ShaActivationUpper.GoodCost D c.critical.debt :=
    ⟨⟨⟨fun _ h _ k => Mask.sup h k, fun _ h _ k => Mask.inf h k⟩, Mask.bot, Mask.top⟩,
      c.critical.debt_bot, fun _ h _ k => c.funded.goodCost.submod _ (c.goodMask full h) _
        (c.goodMask full k), fun _ h => c.funded.goodCost.nonneg _ (c.goodMask full h)⟩
  have sep := hf.separates (c.racks w N) (c.rackMask w N) (c.rackDebt w N full)
  have k := c.fits_racks w N fresh
  have bg := c.gaugeBijective w
  rw [c.offset_eq, ← k.add_eq_cadd, c.critical.balance_eq, warp, warpIso_of_bijective _ bg]
  obtain ⟨I,hi,ht⟩ := ShaActivationUpper.many_small N many
  let : LinearOrder (Fin N) := inferInstanceAs (LinearOrder (Fin N)ᵒᵈ)
  refine ShaActivationUpper.tally_extract hf sep ⟨hx.simple,hx.mem⟩ k
    (fun t => c.exchangeDebt w N full dvd (hx.mem t) (fresh t))
    (PriceFixed.riso_embed (homRIso bg)) (fun _ h => Mask.map h (c.gaugeRat w)) (c.gaugePres w N)
    (fun t => eq_of_len_eq (c.gaugeStable w (fresh t)) (Hom.len_map_of_injective bg.1 _))
    (Mesh.tilt N) _ _ _ _ I hi ht

end Exhibit

section Rental
open ShaActivationLower (actSlot_width_eq actSlot_nu_le)

lemma sepFee (full : FullScene c) {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s : SwitchV d.arena c.M} {T : d.script.Bop} (spec : SpecsV w J c.l s T) (r : ℝ) :
    (c.P.sep r).Fee (c.P.sep r) (c.P.act T) (scale c.q * u.X ^ 39) := by
  have hs := scale_pos c.q
  have hx := pX_pos_V u
  have h0 : 0 ≤ scale c.q * u.X ^ 39 := by positivity
  refine (Operators.sepClears (full c.slot) (operator spec).rat h0 spec.clears r).mono' ?_
  have h : (actSlot c.q).rate * c.P.obj.vol = (actSlot c.q).nu := by
    rw [Stamp.rate, c.vol, div_mul_cancel₀ _ (by rw [actSlot_width_eq]; positivity)]
  change 2 * (scale c.q * u.X ^ 39) * ((actSlot c.q).rate * c.P.obj.vol) ≤ _
  rw [h, mul_right_comm]
  exact mul_le_of_le_one_left h0 (by linarith [actSlot_nu_le c.q])

end Rental

/-! ## Local gain from the extra gauge rows -/

section Rows
open ShaActivationLower.Branch
open ShaAvJetsComplete.GaugeExt (B)
open scoped BigOperators

variable (v : VoucherV d c.q)
variable (m : ShaAvImpossibleV1.FinPlace d.K)

lemma ramShrink (full : FullScene c) :
    (c.P.enf m).down ((actSlot c.q).ram d.script m.1) ≤ c.shrunk v m := by
  intro x hx
  unfold shrunk CabinetFull.shrink
  split
  · exact c.P.ram m hx
  refine Tower.Lat.mem_imposeSet.mpr ⟨c.P.ram m hx, fun T hT => ?_⟩
  have g : ∀ σ, Op.Good d.script.n (T σ) := fun σ => ((c.ask v 0).okExtra T hT σ).1
  have r : scriptBopRat d.script T := fun σ => op_good_rat (g σ)
  exact c.P.ram m (((full c.slot).enf_maps r m
    (sc_bop_integralAtFixed_of_good d.script g _)).down _ hx)

open Classical in
lemma rowSend (full : FullScene c) (i : ℕ) (hi : i ∈ Finset.range (Module.finrank ℚ d.K + 1)) :
    (c.P.hot m (v.w.gauge.G i * B v.w.gauge)).Sends (c.shrunk v m) (c.P.base m) :=
  by
    intro x hx
    unfold shrunk CabinetFull.shrink at hx
    split at hx
    · rename_i h
      have good := (gauge_inverse v.w.gauge).extraGood i
      have hf := (full c.slot).enf_maps (T := v.w.gauge.G i * B v.w.gauge)
        (fun σ => op_good_rat (good σ)) m (sc_bop_integralAtFixed_of_good d.script good _)
      rw [h] at hf
      exact hf hx
    · exact (Tower.Lat.mem_imposeSet.mp hx).2 _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
lemma rowGain (full : FullScene c) (nn : 0 ≤ (actSlot c.q).ram d.script m.1)
    {X : d.script.Bop} (rx : scriptBopRat d.script X)
    (ix : scriptBopIntegralAtFixed d.script X (VPlaceRep m.2))
    {C : ℕ → d.script.Bop}
    (cc : ∀ i, Script.Bop.Local (C i) (VPlaceRep m.2) ∧ Script.Bop.BlockConst (C i) (VPlaceRep m.2))
    (id : (∑ i ∈ Finset.range (Module.finrank ℚ d.K + 1), C i * v.w.gauge.G i) * X = v.w.gauge.G 0)
    {U Z : c.Cut} (le : (c.P.act X).map Z ≤ U) (Y : c.Cut) :
    c.P.gainAt m (c.P.base m) Y -
        c.P.gainAt m (c.shrunk v m) ((c.P.act (v.w.gauge.G 0)).map U) ≤
      (actSlot c.q).ram d.script m.1 * gap Y ((c.P.act (v.w.gauge.G 0)).map Z) := by
  let e := c.P.night m (full c.slot) nn
  let R (i : ℕ) := v.w.gauge.G i * B v.w.gauge
  let A := v.w.gauge.G 0 * X * B v.w.gauge
  let I := Finset.range (Module.finrank ℚ d.K + 1)
  have ok := gauge_inverse v.w.gauge
  have g : e.Valid (v.w.gauge.G 0) := good_valid (ok.Ggood 0) (safe_top _) _
  have b : e.Valid (B v.w.gauge) := good_valid ok.Bgood (safe_top _) _
  have x : e.Valid X := ⟨rx, ix, safe_top X⟩
  have a : e.Valid A := (g.mul x).mul b
  have rs (i) : e.Valid (R i) := good_valid (ok.extraGood i) (safe_top _) _
  have elim : (∑ i ∈ I, C i * R i) * A = 1 := by
    have mu : (∑ i ∈ I, C i * R i) = (∑ i ∈ I, C i * v.w.gauge.G i) * B v.w.gauge := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc ..).symm
    unfold A
    rw [mu, mul_assoc, ← mul_assoc (B v.w.gauge), ← mul_assoc (B v.w.gauge), ok.BG,
      one_mul, ← mul_assoc, id, ok.GB]
  have mapped : (c.P.act A).map ((c.P.act (v.w.gauge.G 0)).map Z) ≤
      (c.P.act (v.w.gauge.G 0)).map U := by
    have ae : A * v.w.gauge.G 0 = v.w.gauge.G 0 * X := by
      unfold A
      rw [mul_assoc, ok.BG, mul_one]
    rw [← Hom.comp_map, ← c.P.act_mul a.rat g.rat, ae, c.P.act_mul g.rat rx, Hom.comp_map]
    exact Hom.map_mono _ le
  refine e.gain_transfer_rows I a rs (c.rowSend v m full) (c.ramShrink v m full)
    (c.S.shrink_le c.slot (c.ask v 0) m) (c.P.le_enf m) (C := C) ?_ elim mapped Y
  intro i
  obtain ⟨Q,hQ,dQ,bQ⟩ := ShaActivationLower.Branch.Local.approx
    (cc i).1 (safe_top _) e.precision_nn
  exact ⟨Q,hQ,dQ,(full c.slot).base_maps hQ.rat m hQ.integral (bQ (cc i).2)⟩

end Rows

/-! ## Summing charges over finite places -/

section Launch
open Classical
open ShaActivationLower (pConst_le_X_V pL_pos_V pX_pos_V)
open Interest
open scoped BigOperators

set_option maxRecDepth 4000 in
lemma launch_fee_bound (u : ParamV) {r : ℝ} (hr : 0 ≤ r) :
    (2*C0 - -3*C0) * (r * u.X ^ 39) + r * u.L ^ 3 ≤ r * u.X ^ 40 := by
  have hx : 100 ≤ u.X := pConst_le_X_V u (by norm_num)
  have h1 : 1 ≤ u.X := le_trans (by norm_num) hx
  have hl : u.L ≤ u.X ^ 2 := (L_le_X u).trans (le_self_pow₀ h1 (by decide))
  have h3 : u.L ^ 3 ≤ u.X ^ 39 := by
    refine (pow_le_pow_left₀ (pL_pos_V u).le hl 3).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  calc
    _ ≤ (2*C0 - -3*C0) * (r * u.X ^ 39) + r * u.X ^ 39 :=
      by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hr)
    _ = (2*C0 - -3*C0 + 1) * (r * u.X ^ 39) := by ring
    _ ≤ u.X * (r * u.X ^ 39) := mul_le_mul_of_nonneg_right
      (pConst_le_X_V u (by norm_num [C0])) (mul_nonneg hr (by positivity))
    _ = _ := by ring

lemma canonical_budget (u : ParamV) {r t : ℝ} (hr : 0 ≤ r) (ht : t ≤ r * u.L ^ 4) :
    64 * (r * u.X + t + r * u.X ^ 40) ≤ r * u.X ^ 41 := by
  have hx : 192 ≤ u.X := pConst_le_X_V u (by norm_num)
  have hl := (pL_pos_V u).le
  have h1 : 1 ≤ u.X := le_trans (by norm_num) hx
  have a : u.X ≤ u.X ^ 40 := le_self_pow₀ h1 (by decide)
  have b : u.L ^ 4 ≤ u.X ^ 40 := by
    refine (pow_le_pow_left₀ hl ((L_le_X u).trans (le_self_pow₀ h1 (by decide : 2 ≠ 0))) 4).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  have ht' := ht.trans (mul_le_mul_of_nonneg_left b hr)
  calc
    _ ≤ 64 * (r * u.X ^ 40 + r * u.X ^ 40 + r * u.X ^ 40) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left a hr) ht') le_rfl) (by norm_num)
    _ = r * u.X ^ 40 * 192 := by ring
    _ ≤ r * u.X ^ 40 * u.X := mul_le_mul_of_nonneg_left hx
      (mul_nonneg hr (by positivity))
    _ = _ := by rw [mul_assoc, ← pow_succ]

variable (v : VoucherV d c.q)

def localCharge (x y : c.Flag) (m : ShaAvImpossibleV1.FinPlace d.K) : ℝ :=
  ∫ t in Set.Ioc (-3*C0) (2*C0),
    c.P.gainAt m (c.P.base m) (cut x t) - c.P.gainAt m (c.shrunk v m) (cut y t)

variable [ShaOpsExactSupportsFull.PriceTheoryExact]

lemma commuteGauge {T : d.script.Bop} (op : c.Operator v.w T) (full : FullScene c) (x : c.Flag) :
    unwarp (c.P.act T) (warp (c.P.act (v.w.gauge.G 0)) x) =
      warp (c.P.act (v.w.gauge.G 0)) (unwarp (c.P.act T) x) := by
  have bg := c.gaugeBijective v.w
  have bt := op.bijective full
  have com := c.P.toBAction.act_commute op.rat (c.gaugeRat v.w)
    (op.commute ((gauge_inverse v.w.gauge).Gpure 0) (fun _ => ⟨_,rfl⟩))
  refine cut_ext' fun t => ?_
  rw [cut_unwarp_of_bijective _ _ bt, cut_warp_of_bijective _ _ bg,
    cut_warp_of_bijective _ _ bg, cut_unwarp_of_bijective _ _ bt]
  apply (show Function.Injective (c.P.act T).map from
    Function.LeftInverse.injective (g := (c.P.act T).comap)
      (Hom.comap_map_of_injective bt.1))
  rw [Hom.map_comap_of_surjective bt.2, ← Hom.mul_map, com.eq, Hom.mul_map,
    Hom.map_comap_of_surjective bt.2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
lemma launch_of_local (full : FullScene c) {J : ArchKitV d.arena}
    {s : SwitchV d.arena c.M} {T : d.script.Bop} (spec : SpecsV v.w J c.l s T)
    {y : c.Flag} (tin : ShaActivationUpper.SimpleOn c.critical.stock y)
    (localBound : ∀ p, ∀ m : FinEmb d.K p,
      c.localCharge v (unwarp (c.P.act T) y) y ⟨p, VPlace.mk m⟩ ≤ interestV c.q s ⟨p,m⟩) :
    tally c.critical.balance (unwarp (c.P.act T) y) (-3*C0) (2*C0) ≤
      tally (c.billCut v) y (-3*C0) (2*C0) + scale c.q * u.X ^ 40 := by
  have hb := (operator spec).bijective full
  have fin := c.S.shrink_fin c.slot (c.ask v 0)
  obtain ⟨I,hI⟩ := placePatch_adequate d.script (c.P.enf_fin.and fin)
  let e := c.localCharge v (unwarp (c.P.act T) y) y
  have hx : Simple (unwarp (c.P.act T) y) := by
    refine (tin.simple.image (warpIso (c.P.act T)).symm).subset ?_
    rintro _ ⟨t,rfl⟩
    rw [cut_unwarp]
    exact Set.mem_image_of_mem _ (Set.mem_range_self _)
  refine (WC.Bundle.tally_transfer (A := c.critical) (S := c.P.enf) (s := c.P.enf_fin)
    (L := c.shrunk v) (l := fin) (c.sepFee full spec _) hb.2 (placePatch d.script I) hI hx tin
    (fun t => (cut_unwarp_of_bijective _ _ hb t).symm)
    (by norm_num [C0] : -3*C0 ≤ 2*C0) e (fun _ _ => le_rfl)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl (placePatch_le c.q s I e localBound)).trans
    (launch_fee_bound u (scale_pos c.q).le))

end Launch

/-! ## The canonical comparison -/

open Interest
open ShaActivationLower (actSlot_width_eq)
open Classical

lemma involved_rep {M : Type} (s : SwitchV d.arena M) {p : Nat.Primes} (z : FinEmb d.K p)
    (h : s.Involved (VPlaceRep (VPlace.mk z))) : s.Involved z := by
  letI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨i,σ,τ,k,hne⟩ := h
  refine ⟨i,σ,τ,?_,hne⟩
  have he := vplace_mk_eq_mk.mp (vplace_mk_rep (VPlace.mk z))
  intro x hx
  rw [← map_sub, ← he, map_sub]
  exact k x ((he x).le.trans hx)

lemma ramLog (p : Nat.Primes) :
    (actSlot c.q).ram d.script p = 6 * diffLog d.K p := by
  change 6 * scale c.q * diffLog d.K p / scale c.q = _
  rw [mul_right_comm, mul_div_cancel_right₀ _ (scale_pos c.q).ne']

variable (v : VoucherV d c.q) [ShaOpsExactSupportsFull.PriceTheoryExact] {c}
variable {J : ArchKitV d.arena} {Y Z : c.Flag} {s : SwitchV d.arena c.M} {T : d.script.Bop}

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
lemma Primer.charge (h : c.Primer v.w J v.N Y Z) (full : FullScene c)
    (spec : SpecsV v.w J c.l s T) {x y : c.Flag}
    (hx : Simple x) (hy : Simple y)
    (ox : x = warp (c.P.act (v.w.gauge.G 0)) (unwarp (c.P.act T) (c.load v.w v.N Z)))
    (oy : y = warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z))
    (p : Nat.Primes) (z : FinEmb d.K p) :
    c.localCharge v x y ⟨p, VPlace.mk z⟩ ≤ interestV c.q s ⟨p,z⟩ := by
  let m : ShaAvImpossibleV1.FinPlace d.K := ⟨p,VPlace.mk z⟩
  let δ := (actSlot c.q).ram d.script p
  have hr : δ = 6 * diffLog d.K p := c.ramLog p
  have nn : 0 ≤ δ := by rw [hr]; exact mul_nonneg (by norm_num) (diffLog_nonneg ..)
  let I := Set.Ioc (-3*C0) (2*C0)
  have hint : Integrable (fun t =>
      c.P.gainAt m (c.P.base m) (cut x t) - c.P.gainAt m (c.shrunk v m) (cut y t))
      (volume.restrict I) :=
    (ShaActivationUpper.Simple.integrableOn hx (c.P.gainAt m _) (a := -3*C0) (b := 2*C0)).sub
      (ShaActivationUpper.Simple.integrableOn hy (c.P.gainAt m _))
  unfold localCharge
  by_cases hot : d.arena.Hot p
  · obtain ⟨X,path,here,off,C,cc,id⟩ := spec.ram p hot (VPlaceRep m.2)
    have eligible := fun σ => (path σ).finalEligible
    have bx := Operators.eligibleBijective (full c.slot) eligible
    have rx : scriptBopRat d.script X := fun σ => (eligible σ).rat
    have ix : scriptBopIntegralAtFixed d.script X (VPlaceRep m.2) := fun σ => (here σ).1.integral
    let Ω := c.load v.w v.N Z
    let back := unwarp (c.P.act X) Ω
    let r := warp (c.P.act (v.w.gauge.G 0)) back
    have k (t : ℝ) : (c.P.act X).map (cut back t) ≤ cut Ω t := by
      unfold back
      rw [cut_unwarp_of_bijective _ _ bx, Hom.map_comap_of_surjective bx.2]
    calc
      _ ≤ ∫ t in I, δ * gap (cut x t) (cut r t) := by
        refine integral_mono hint
          (((integrable_gap_cut' x r).const_mul δ).restrict) (fun t => ?_)
        unfold r
        rw [oy, cut_warp_of_bijective _ _ (c.gaugeBijective v.w),
          cut_warp_of_bijective _ _ (c.gaugeBijective v.w)]
        exact c.rowGain v m full nn rx ix cc id (k t) _
      _ ≤ δ * gap x r := by
        rw [integral_const_mul, ← integral_gap_cut']
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gap_cut' ..)
          (Eventually.of_forall fun _ => gap_nonneg ..)) nn
      _ ≤ interestV c.q s ⟨p,z⟩ := by
        have eg : gap x r = gap (unwarp (c.P.act T) Ω) (unwarp (c.P.act X) Ω) := by
          rw [ox]
          exact (PriceFixed.embed_gap_push (Y := c.Flag)
            (riso_embed (warpIso (c.P.act (v.w.gauge.G 0)))) _ _).trans (one_mul _)
        rw [eg, interest_hotV _ _ (v := ⟨p,z⟩) hot, ← hr]
        refine mul_le_mul_of_nonneg_left ?_ nn
        split
        · exact h.path_load (operator spec).rat path
        · rename_i no
          rw [off (fun e => no (involved_rep s z e)), gap_self]
  · have vol : c.P.obj.vol ≤ scale c.q := c.vol.le.trans (by
      rw [actSlot_width_eq]; exact mul_le_of_le_one_right (scale_pos _).le (by norm_num))
    calc
      _ ≤ ∫ _ : ℝ in I, δ * scale c.q := by
        refine integral_mono hint (integrable_const _) (fun t => ?_)
        refine (sub_le_self _ ?_).trans ((c.P.gainAt_can_le m (full c.slot) nn _).trans ?_)
        · exact Tower.Sub.idx_nonneg _ ((c.S.shrink_le c.slot (c.ask v 0) m).trans (c.P.le_enf m))
        · exact mul_le_mul_of_nonneg_left ((Cut.len_le_vol _).trans vol) nn
      _ = interestV c.q s ⟨p,z⟩ := by
        have vI : volume.real I = 5*C0 := by
          rw [Real.volume_real_Ioc]
          norm_num [C0]
        rw [setIntegral_const, vI, smul_eq_mul, hr]
        by_cases e : p ∈ d.arena.exc
        · rw [interest_excV _ _ (v := ⟨p,z⟩) e, show Mesh.C0 = C0 from rfl]
          ring
        · have unram : Unram d.K p := by_contra fun f => hot ⟨e,f⟩
          rw [interest_unramV _ _ (v := ⟨p,z⟩) unram, Interest.diffLog_eq_zero unram]
          ring

set_option maxRecDepth 4096 in
lemma Primer.output (h : c.Primer v.w J v.N Y Z) (full : FullScene c) (spec : SpecsV v.w J c.l s T) :
    tally c.critical.balance
        (warp (c.P.act (v.w.gauge.G 0)) (cadd (c.printFlag v.N T Z) (c.offset v.w v.N)))
        (-3*C0) (2*C0) ≤
      scale c.q * u.X + v.fixedPlan.ticket c.S.fee + scale c.q * u.X ^ 40 := by
  have op := operator spec
  let y := warp (c.P.act (v.w.gauge.G 0)) (c.load v.w v.N Z)
  have tin := (h.masked_load.push_act (c.gaugeRat v.w) (c.gaugeBijective v.w)).stock full
  have hx : Simple (unwarp (c.P.act T) y) := by
    refine (tin.simple.image (warpIso (c.P.act T)).symm).subset ?_
    rintro _ ⟨t,rfl⟩
    rw [cut_unwarp]
    exact Set.mem_image_of_mem _ (Set.mem_range_self _)
  rw [← op.unwarp_load v.N, ← c.commuteGauge v op full]
  refine (c.launch_of_local v full spec tin ?_).trans (add_le_add (h.input v full) le_rfl)
  exact h.charge v full spec hx tin.simple (c.commuteGauge v op full _) rfl

set_option maxRecDepth 4096 in
lemma Primer.canonical (h : c.Primer v.w J v.N Y Z) (full : FullScene c)
    (ticket : v.fixedPlan.ticket c.S.fee ≤ scale c.q * u.L ^ 4)
    (spec : SpecsV v.w J c.l s T) :
    tally c.critical.balance (c.printFlag v.N T Z) (-(2*C0)) (2*C0) ≤
      scale c.q * u.X ^ 41 := by
  have op := operator spec
  refine (c.exhibit v.w v.N full v.dvd v.many
    (h.masked_print op.rat) (op.fresh full h.fresh_work)).trans ?_
  exact (mul_le_mul_of_nonneg_left (h.output v full spec) (by norm_num)).trans
    (canonical_budget u (scale_pos c.q).le ticket)

end Conjectures.Bsd.ShaAccessExact.SceneVExact

namespace Conjectures.Bsd.ShaAvActivationPrimer

open ShaAvImpossibleV1.AR ShaInitialV2.Fixed PriceFixed PriceFixed.Fsq
open ShaOpsExactSupportsFull ShaOpsExactSupportsFull.Cross ShaAccessExact
open ShaOpsExactSupportsFull.Assembly ShaAvImpossibleV1.Terminal ShowCurtain

variable {u : ParamV} {d : ActDataV u}
local instance costf10 (a : ActDataV u) : NumberField a.K := a.nf
local instance costg10 (a : ActDataV u) : IsGalois ℚ a.K := a.gal
local instance costi10 (a : ActDataV u) : NSA.HIdx a.S := a.idx
variable [TapeTheoryFull] [FlagTheory.{1}] [ShaOpsExactSupportsFull.PriceTheoryExact]

/-- The voucher ticket bounds the integral and the white cuts control each price. -/
theorem costEstimate_uncond (kit : Jets.MatrixKitV d) : CostEstimate kit := by
  intro c full tensor ticket Y Z p s T spec
  exact ⟨p.canonical (vouchers d c.q) full ticket spec,
    p.print_cost full tensor (SceneVExact.operator spec)⟩

end Conjectures.Bsd.ShaAvActivationPrimer
