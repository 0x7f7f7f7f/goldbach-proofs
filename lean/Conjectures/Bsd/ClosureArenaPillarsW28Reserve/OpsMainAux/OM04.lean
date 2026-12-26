import Mathlib
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM01
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM02
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.OpsMainAux.OM03

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM04: concatenation of OpsFlagsAndSilent. -/

/-! ### Begin original module OpsFlagsAndSilent -/
section

/-!
`OpsFlagsAndSilent.lean`: minimal Flags/Gate/Address/Dial/Chamber/DialIndep/Mirror/
ChamberLevel/Empirical/Basis/SimpleDensity lemmas over `ShaAvImpossibleV1` + `ShaOpsV2MainAux`.
Zero `OpsFlags.lean`/`M20Edge` imports. Zero `p647`.
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology MeasureTheory ProbabilityTheory
open Set hiding pair_comm
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsExactSupportsFull
open scoped ENNReal

/-! ## 0. Minimal `MaxFlat` / `ScoreLaw` Helpers -/

section MaxFlatHelpers

variable {X : Type*} [Cone X] {S : Set X} {x y z : X}

private def coneJoinE (S : Set X) (z : X) : Set X :=
  {p | ∃ x ∈ S, ∃ t : ℝ, 0 ≤ t ∧ p = cadd x (dil t z)}

private lemma rotates_swap (h : Rotates x y z) : Rotates y x z := by
  rw [Rotates, cadd_comm, h, add_comm]

private lemma rotates_assoc (h : Rotates x y z) :
    cadd (cadd x y) z = cadd x (cadd y z) := by
  symm; apply eq_cadd
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, h]
  have p := pair_cadd x (cadd y z) y
  have q := pair_cadd x (cadd y z) z
  rw [pair_cadd_left, pair_comm (cadd x (cadd y z)) y] at p
  rw [pair_cadd_right, pair_comm (cadd x (cadd y z)) z] at q
  have e := pair_cadd x y (cadd x (cadd y z))
  rw [pair_comm x, pair_cadd_left] at e
  linarith

private lemma rotates_cycle (h : Rotates x y z) : Rotates y z x := by
  have e := congrArg (fun p => size p ^ 2) (rotates_assoc h)
  rw [size_sq_cadd, size_sq_cadd, size_sq_cadd, size_sq_cadd, h] at e
  rw [Rotates, pair_comm (cadd y z) x, pair_comm y x, pair_comm z x]; linarith

private lemma rotates_dil_r (h : Rotates x y z) (t : ℝ) : Rotates x y (dil t z) := by
  rcases le_total t 0 with ht | ht
  · rw [Rotates, dil_nonpos ht, pair_zero_right, pair_zero_right, pair_zero_right, add_zero]
  rw [Rotates, pair_dil_right ht, pair_dil_right ht, pair_dil_right ht, h, mul_add]

private lemma rotates_self_E (x z : X) : Rotates x x z := by
  rw [Rotates, cadd_self, pair_dil_left (by norm_num)]; ring

private lemma rotates_dil_E (x z : X) (s t : ℝ) : Rotates (dil s x) (dil t x) z :=
  rotates_cycle (rotates_dil_r (rotates_cycle (rotates_dil_r (rotates_cycle (rotates_self_E x z)) s)) t)

private lemma move_cadd_E (h : Rotates x y z) : cadd (cadd x z) y = cadd (cadd x y) z := by
  rw [rotates_assoc h, rotates_assoc (rotates_cycle (rotates_swap h)), cadd_comm z y]

private lemma add_shear_E (h : Rotates x y z) (t : ℝ) : Rotates (cadd x (dil t z)) y z := by
  have r (w : X) : Rotates w (dil t z) z :=
    rotates_cycle (rotates_dil_r (rotates_cycle (rotates_self_E z w)) t)
  rw [Rotates, move_cadd_E (rotates_dil_r h t), r, r, h]; ring

private lemma pair_shear_E (h : Rotates x y z) (s t : ℝ) :
    pair (cadd x (dil s z)) (cadd y (dil t z)) =
    pair x y + pair (dil s z) y + pair x (dil t z) + pair (dil s z) (dil t z) := by
  rw [pair_comm, rotates_cycle (rotates_dil_r (add_shear_E h s) t), pair_comm y,
    pair_comm (dil t z), rotates_cycle (rotates_swap (rotates_dil_r h s)),
    rotates_cycle (rotates_cycle (rotates_dil_E z x s t))]
  ring

private lemma sum_shear_E (h : Rotates x y z) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    cadd (cadd x (dil s z)) (cadd y (dil t z)) = cadd (cadd x y) (dil (s + t) z) := by
  rw [← rotates_assoc (rotates_dil_r (add_shear_E h s) t), move_cadd_E (rotates_dil_r h s),
    dil_add hs ht, rotates_assoc (rotates_cycle (rotates_cycle (rotates_dil_E z (cadd x y) s t)))]

private lemma subset_coneJoinE (S : Set X) (z : X) : S ⊆ coneJoinE S z :=
  fun x hx => ⟨x, hx, 0, le_rfl, by rw [dil_zero_left, cadd_zero]⟩

private lemma mem_coneJoinE (h : (0 : X) ∈ S) (z : X) : z ∈ coneJoinE S z :=
  ⟨0, h, 1, zero_le_one, by rw [dil_one, zero_cadd]⟩

private lemma coneFlat_extend_E (h : ConeFlat S)
    (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) : ConeFlat (coneJoinE S z) where
  zero_mem := subset_coneJoinE _ _ h.zero_mem
  dil_mem := by
    rintro _ ⟨x, hx, s, hs, rfl⟩ t
    rcases le_total t 0 with ht | ht
    · rw [dil_nonpos ht]; exact subset_coneJoinE _ _ h.zero_mem
    exact ⟨_, h.dil_mem hx t, t * s, mul_nonneg ht hs, by rw [dil_cadd, dil_dil ht hs]⟩
  cadd_mem := by
    rintro _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩
    exact ⟨_, h.cadd_mem hx hy, s + t, add_nonneg hs ht, sum_shear_E (hz x hx y hy) hs ht⟩
  linear := by
    rintro _ _ _ ⟨x, hx, s, hs, rfl⟩ ⟨y, hy, t, ht, rfl⟩ ⟨w, hw, u, hu, rfl⟩
    rw [sum_shear_E (hz x hx y hy) hs ht,
      pair_shear_E (hz _ (h.cadd_mem hx hy) w hw),
      pair_shear_E (hz _ hx w hw), pair_shear_E (hz _ hy w hw),
      h.linear hx hy hw, rotates_dil_r (hz x hx y hy) u]
    simp only [pair_dil_left hs, pair_dil_left ht, pair_dil_left (add_nonneg hs ht),
      pair_dil_right hu]
    ring

lemma exists_maxFlat_of_coneFlat (h : ConeFlat S) : ∃ T, S ⊆ T ∧ MaxFlat T := by
  refine zorn_subset_nonempty {T : Set X | ConeFlat T} (fun c hc hchain hne => ?_) S h
  refine ⟨⋃₀ c, ?_, fun _ hT => subset_sUnion_of_mem hT⟩
  have hdir := hchain.directedOn
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := hne; exact ⟨T, hT, (hc hT).zero_mem⟩
  · rintro x ⟨T, hT, hx⟩ t; exact ⟨T, hT, (hc hT).dil_mem hx t⟩
  · rintro x y ⟨T, hT, hx⟩ ⟨U, hU, hy⟩
    obtain ⟨V, hV, i, j⟩ := hdir T hT U hU
    exact ⟨V, hV, (hc hV).cadd_mem (i hx) (j hy)⟩
  · rintro x y w ⟨T, hT, hx⟩ ⟨U, hU, hy⟩ ⟨W, hW, hw⟩
    obtain ⟨V, hV, i, j⟩ := hdir T hT U hU
    obtain ⟨_, h', k, l⟩ := hdir V hV W hW
    exact (hc h').linear (k (i hx)) (k (j hy)) (l hw)

lemma exists_maxFlat_pair (x y : X) : ∃ S, MaxFlat S ∧ x ∈ S ∧ y ∈ S := by
  have hz : ConeFlat ({0} : Set X) :=
    ⟨rfl, by rintro _ rfl t; exact dil_zero t,
     by rintro _ _ rfl rfl; exact cadd_zero 0,
     by rintro _ _ _ rfl rfl rfl; rw [cadd_zero, pair_zero_left, add_zero]⟩
  have hr : ConeFlat (coneJoinE {0} x) :=
    coneFlat_extend_E hz (by rintro _ rfl _ rfl; exact rotates_self_E ..)
  have hp : ConeFlat (coneJoinE (coneJoinE {0} x) y) :=
    coneFlat_extend_E hr (by
      rintro _ ⟨_, rfl, s, _, rfl⟩ _ ⟨_, rfl, t, _, rfl⟩
      rw [zero_cadd, zero_cadd]; exact rotates_dil_E ..)
  obtain ⟨S, hsub, hS⟩ := exists_maxFlat_of_coneFlat hp
  exact ⟨S, hS, hsub (subset_coneJoinE _ _ (mem_coneJoinE (S := {0}) rfl x)),
    hsub (mem_coneJoinE hr.zero_mem y)⟩

lemma maxFlat_mem_of_rotates (h : MaxFlat S) (hz : ∀ x ∈ S, ∀ y ∈ S, Rotates x y z) :
    z ∈ S :=
  h.2 (coneFlat_extend_E h.1 hz) (subset_coneJoinE ..) (mem_coneJoinE h.1.zero_mem z)

lemma maxFlat_closed (h : MaxFlat S) : IsClosed S := by
  refine isClosed_of_closure_subset fun z hz => maxFlat_mem_of_rotates h fun x hx y hy => ?_
  have hc : IsClosed {w : X | pair (cadd x y) w = pair x w + pair y w} :=
    isClosed_eq (continuous_const.pair continuous_id)
      ((continuous_const.pair continuous_id).add (continuous_const.pair continuous_id))
  exact hc.closure_subset_iff.mpr (fun w hw => h.1.linear hx hy hw) hz

end MaxFlatHelpers

section MaxFlatFlagsHelpers

variable [FlagTheory.{1}] {X : Type 1} [Flags X] {S : Set X}

private lemma coneFlat_pair_sort (h : ConeFlat S) {x y z : X}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  refine le_antisymm ?_ (pair_supermod ..)
  rw [← h.linear hx hy hz, ← cadd_sort]
  exact pair_cadd ..

private lemma coneFlat_roll_sort (h : ConeFlat S) {x y a b : X}
    (hx : x ∈ S) (hy : y ∈ S) (ha : a ∈ S) (hb : b ∈ S) :
    Rotates a b (x ⊓ y) ∧ Rotates a b (x ⊔ y) := by
  have e {w} (hw : w ∈ S) : pair w (x ⊓ y) + pair w (x ⊔ y) = pair w x + pair w y := by
    rw [pair_comm w, pair_comm w, pair_comm w x, pair_comm w y]
    exact coneFlat_pair_sort h hx hy hw
  have k := e (h.cadd_mem ha hb)
  rw [h.linear ha hb hx, h.linear ha hb hy] at k
  unfold Rotates
  constructor <;> linarith [e ha, e hb, pair_cadd a b (x ⊓ y), pair_cadd a b (x ⊔ y)]

lemma maxFlat_anchor_mem (h : MaxFlat S) (t : ℝ) : (anchor t : X) ∈ S :=
  maxFlat_mem_of_rotates h fun _ _ _ _ => by
    rw [Rotates, pair_anchor, pair_anchor, pair_anchor, len_cadd, mul_add]

lemma maxFlat_shift_mem (h : MaxFlat S) {w : X} (hw : w ∈ S) (t : ℝ) : shift w t ∈ S := by
  rw [← cadd_anchor]
  exact h.1.cadd_mem hw (maxFlat_anchor_mem h t)

lemma maxFlat_inf_mem (h : MaxFlat S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ⊓ y ∈ S :=
  maxFlat_mem_of_rotates h fun _ ha _ hb => (coneFlat_roll_sort h.1 hx hy ha hb).1

lemma maxFlat_sup_mem (h : MaxFlat S) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : x ⊔ y ∈ S :=
  maxFlat_mem_of_rotates h fun _ ha _ hb => (coneFlat_roll_sort h.1 hx hy ha hb).2

lemma maxFlat_ind_bot_mem (hs : MaxFlat S) : ind (⊥ : Obj X) ∈ S := by
  rw [ind_bot_aux]; exact hs.1.zero_mem

lemma maxFlat_ind_top_mem (hs : MaxFlat S) : ind (⊤ : Obj X) ∈ S := by
  rw [ind_top_aux]; exact maxFlat_anchor_mem hs 1

lemma ind_inf_E (u v : Obj X) : ind (u ⊓ v) = (ind u : X) ⊓ ind v :=
  CutTheory.ind_inf u v

lemma ind_sup_E (u v : Obj X) : ind (u ⊔ v) = (ind u : X) ⊔ ind v :=
  CutTheory.ind_sup u v

lemma maxFlat_ind_inf_mem (hs : MaxFlat S) {u v : Obj X}
    (hu : ind u ∈ S) (hv : ind v ∈ S) : ind (u ⊓ v) ∈ S := by
  rw [ind_inf_E]; exact maxFlat_inf_mem hs hu hv

lemma maxFlat_ind_sup_mem (hs : MaxFlat S) {u v : Obj X}
    (hu : ind u ∈ S) (hv : ind v ∈ S) : ind (u ⊔ v) ∈ S := by
  rw [ind_sup_E]; exact maxFlat_sup_mem hs hu hv

lemma maxFlat_cut_mem (hs : MaxFlat S) {x : X} (hx : x ∈ S) (t : ℝ) :
    ind (cut x t) ∈ S :=
  (maxFlat_closed hs).mem_of_tendsto (CutTheory.tendsto_clip_cut x t) (.of_forall fun _ =>
    maxFlat_sup_mem hs
      (maxFlat_inf_mem hs (maxFlat_shift_mem hs (hs.1.dil_mem hx _) _) (maxFlat_anchor_mem hs _))
      (maxFlat_anchor_mem hs _))

lemma scoreLaw_seen_le_iff {μ : Measure (X → ℝ)} {c : ℝ}
    (m : ScoreLaw S μ c) (hs : MaxFlat S) {u v : Obj X}
    (hu : ind u ∈ S) (hv : ind v ∈ S) (hc : c ≠ 0 := by exact one_ne_zero) :
    (seen u ≤ᵐ[μ] seen v) ↔ u ≤ v := by
  have hi : ind (u ⊓ v) ∈ S := maxFlat_ind_inf_mem hs hu hv
  constructor
  · intro h
    have hle : μ.real (seen (u ⊓ v)) = μ.real (seen u) := by
      refine measureReal_congr ((m.seen_inf hu hv).trans ?_)
      have hsub : (seen u ∩ seen v : Set (X → ℝ)) =ᵐ[μ] seen u := by
        filter_upwards [h] with ω hω
        exact ⟨fun p : ω ∈ seen u ∩ seen v => p.1, fun p : ω ∈ seen u => ⟨p, hω p⟩⟩
      exact hsub
    rw [m.measure_seen hi, m.measure_seen hu] at hle
    have hl : len (u ⊓ v) = len u := mul_left_cancel₀ hc hle
    exact (AR.eq_of_len_eq inf_le_left hl).symm.le.trans inf_le_right
  · intro h
    have hinf : u ⊓ v = u := inf_eq_left.mpr h
    filter_upwards [m.seen_inf hu hv] with ω hω hw
    have hw' : ω ∈ seen u ∩ seen v := (hω.mp (hinf.symm ▸ hw))
    exact hw'.2

end MaxFlatFlagsHelpers

/-! ## 1. `Based`, `Gate.Addr`, `gateRename`, and `Chamber` Helpers -/

section GateChamberSec

variable {I J : Set ℕ} {e f : ℕ ↪ ℕ}

lemma based_agree_iff {g : Equiv.Perm TapeBits} (h : Based g I) (x y : TapeBits) :
    Agree I x y ↔ Agree I (g x) (g y) :=
  ⟨fun a => h.agree a, fun k => by simpa using h.symm.agree k⟩

lemma based_inter {g : Equiv.Perm TapeBits} (hA : Based g I) (hB : Based g J) :
    Based g (I ∩ J) where
  out w i hi := by
    by_cases h1 : i ∈ I
    · exact hB.out w fun h2 => hi ⟨h1, h2⟩
    · exact hA.out w h1
  agree x y a i hi := by
    classical
    let z : TapeBits := fun j => if j ∈ I then x j else y j
    have zx : Agree I z x := fun _ hj => if_pos hj
    have zy : Agree J z y := fun j hj => by
      by_cases h1 : j ∈ I
      · rw [show z j = x j from if_pos h1]; exact a j ⟨h1, hj⟩
      · exact if_neg h1
    rw [← hA.agree zx i hi.1, hB.agree zy i hi.2]

lemma based_commute {g h : Gate} (hg : GateOn g I) (hh : GateOn h J) (d : Disjoint I J) :
    g * h = h * g := by
  apply Gate.ext
  intro w; funext i
  rw [Gate.mul_apply, Gate.mul_apply]
  by_cases hi : i ∈ I
  · have hni : i ∉ J := fun hj => disjoint_left.mp d hi hj
    rw [hh.out _ hni]
    exact hg.agree (fun j hj => hh.out w (fun hjj => disjoint_left.mp d hj hjj)) i hi
  · by_cases hj : i ∈ J
    · rw [hg.out _ hi]
      exact (hh.agree (fun k hk => hg.out w (fun hkk => disjoint_left.mp d hkk hk)) i hj).symm
    · rw [hg.out _ hi, hh.out _ hj]
      have h1 : h.perm (g.perm w) i = g.perm w i := hh.out (g.perm w) hj
      rw [h1, hg.out _ hi]

lemma gateRename_eval (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) (i : ℕ) :
    (Ops.gateRename e g) w (e i) = g (w ∘ e) i :=
  e.injective.extend_apply ..

lemma gateRename_out (e : ℕ ↪ ℕ) (g : Gate) (w : TapeBits) {i : ℕ}
    (h : i ∉ range e) : (Ops.gateRename e g) w i = w i :=
  Function.extend_apply' _ _ _ h

lemma gateRename_on (e : ℕ ↪ ℕ) {g : Gate} (h : GateOn g I) :
    GateOn (Ops.gateRename e g) (e '' I) where
  out w i hi := by
    by_cases him : i ∈ range e
    · obtain ⟨j, rfl⟩ := him
      rw [gateRename_eval]; exact h.out _ fun hj => hi ⟨j, hj, rfl⟩
    · exact gateRename_out e g w him
  agree x y a := by
    rintro _ ⟨i, hi, rfl⟩
    rw [gateRename_eval, gateRename_eval]
    exact h.agree (fun j hj => a _ ⟨j, hj, rfl⟩) _ hi

lemma gateRename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    Ops.gateRename (e.trans f) g = Ops.gateRename f (Ops.gateRename e g) := by
  refine Gate.ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j, rfl⟩ := hf
    rw [gateRename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i, rfl⟩ := he
      rw [gateRename_eval e]; exact gateRename_eval (e.trans f) _ _ _
    · rw [gateRename_out e _ _ he]
      exact gateRename_out _ _ _ fun ⟨i, hi⟩ => he ⟨i, f.injective hi⟩
  · rw [gateRename_out f _ _ hf]
    exact gateRename_out _ _ _ fun ⟨i, hi⟩ => hf ⟨_, hi⟩

@[simp] lemma gateRename_refl (g : Gate) : Ops.gateRename (.refl ℕ) g = g :=
  Gate.ext fun x => funext fun i => gateRename_eval (.refl ℕ) g x i

lemma gateOn_rename_congr {g : Gate} (h : GateOn g I) (ef : EqOn e f I) :
    Ops.gateRename e g = Ops.gateRename f g := by
  refine Gate.ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i, hi, rfl⟩ := hj
    rw [gateRename_eval, ef hi, gateRename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(gateRename_on e h).out _ hj, (gateRename_on f h).out]
    rwa [← ef.image_eq]

def GateAddr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

lemma GateAddr.agree {g : Gate} {p : Equiv.Perm ℕ} (h : GateAddr g p)
    (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro a j hj
    obtain ⟨i, rfl⟩ := p.surjective j
    rw [h, h]; exact a i ((hIJ i).mpr hj)
  · intro a i hi
    rw [← h x i, ← h y i]; exact a _ ((hIJ i).mp hi)

lemma GateAddr.mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : GateAddr g p) (h : Gate) :
    g * h = Ops.gateRename p.toEmbedding h * g := by
  refine Gate.ext fun x => funext fun j => ?_
  obtain ⟨i, rfl⟩ := p.surjective j
  rw [Gate.mul_apply, Gate.mul_apply]
  have hev : (Ops.gateRename p.toEmbedding h) (g x) (p i) = h (g x ∘ p.toEmbedding) i :=
    gateRename_eval p.toEmbedding h (g x) i
  rw [hev, show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a _ _

lemma exists_gateAddr (p : Equiv.Perm ℕ) (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, GateOn g I ∧ GateAddr g p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} a i hi => a (p.symm i) (by
      by_contra hn
      have eq := h _ hn; rw [p.apply_symm_apply] at eq; exact hn (eq ▸ hi))
  }
  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

lemma exists_gateAddr_between (e f : ℕ ↪ ℕ) (fin : I.Finite) :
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
  obtain ⟨g, on, addr⟩ := exists_gateAddr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g, on, _, addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i, hi⟩) = _
  simp [h, F]

lemma chamber_ext {x y : Chamber} (hg : x.gate = y.gate) (hv : x.vec = y.vec) : x = y := by
  cases x; cases y; congr

lemma chamber_on_mono {z : Chamber} (hz : z.On I) (hIJ : I ⊆ J) : z.On J :=
  ⟨hz.gate.mono hIJ, hz.support.trans hIJ⟩

lemma chamber_rename_eq_emb (z : Chamber) (e : ℕ ↪ ℕ) :
    Ops.Chamber.rename z e = ⟨Ops.gateRename e z.gate, z.vec.embDomain e⟩ := by
  simp [Ops.Chamber.rename, Finsupp.embDomain_eq_mapDomain]

lemma chamber_rename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    Ops.Chamber.rename z (e.trans f) = Ops.Chamber.rename (Ops.Chamber.rename z e) f := by
  rw [chamber_rename_eq_emb, chamber_rename_eq_emb, chamber_rename_eq_emb]
  exact chamber_ext (gateRename_trans ..) (Finsupp.embDomain_trans_apply ..)

lemma chamber_rename_refl (z : Chamber) : Ops.Chamber.rename z (.refl ℕ) = z := by
  rw [chamber_rename_eq_emb]
  exact chamber_ext (gateRename_refl _) (by simp [Finsupp.embDomain_refl])

lemma chamber_on_rename_congr {z : Chamber} (h : z.On I) (ef : EqOn e f I) :
    Ops.Chamber.rename z e = Ops.Chamber.rename z f := by
  refine chamber_ext (gateOn_rename_congr h.gate ef) ?_
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

lemma chamber_exists_finset_on {z : Chamber} (hz : z.On I) :
    ∃ U : Finset ℕ, (U : Set ℕ) ⊆ I ∧ z.On (U : Set ℕ) := by
  classical
  obtain ⟨A, hA⟩ := z.gate.finite
  let U := (A.filter (· ∈ I)) ∪ z.vec.support
  refine ⟨U, ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hi) with h1 | h2
    · exact (Finset.mem_filter.mp h1).2
    · exact hz.support h2
  · refine (based_inter hA hz.gate).mono ?_
    intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hi.1, hi.2⟩))
  · intro i hi
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hi))

def chamberBits (z : Chamber) : Finset ℕ :=
  z.gate.finite.choose ∪ z.vec.support

lemma chamber_on_bits (z : Chamber) : z.On (chamberBits z : Set ℕ) where
  gate := (z.gate.finite.choose_spec).mono (by
    rw [chamberBits, Finset.coe_union]; exact subset_union_left)
  support := by
    rw [chamberBits, Finset.coe_union]; exact subset_union_right

lemma chamber_rename_range (z : Chamber) (e : ℕ ↪ ℕ) :
    (Ops.Chamber.rename z e).On (range e) where
  gate := (gateRename_on e (chamber_on_bits z).gate).mono (image_subset_range _ _)
  support := by
    rw [chamber_rename_eq_emb]
    intro i hi
    rw [Finsupp.support_embDomain, Finset.coe_map] at hi
    exact image_subset_range _ _ hi

def chamberCombine (x y : Chamber) : Chamber := ⟨x.gate * y.gate, x.vec + y.vec⟩

lemma chamber_on_combine {x y : Chamber} (hx : x.On I) (hy : y.On J) :
    (chamberCombine x y).On (I ∪ J) where
  gate := (hx.gate.mono subset_union_left).comp (hy.gate.mono subset_union_right)
  support := (Finset.coe_subset.mpr Finsupp.support_add).trans
    (by rw [Finset.coe_union]; exact union_subset_union hx.support hy.support)

def chamberBack (c : Chamber) : Chamber := ⟨c.gate, -c.vec⟩

lemma chamber_on_back {c : Chamber} (hc : c.On I) : (chamberBack c).On I :=
  ⟨hc.gate, by simpa [chamberBack] using hc.support⟩

lemma gateOn_one (I : Set ℕ) : GateOn (1 : Gate) I := Based.id I

end GateChamberSec

/-! ## 2. Variance, Ones, Gate Action, and Meter Geometry -/

section MeterGeomSec

variable {S T : Finset ℕ}

lemma varianceBits_nonneg' (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] lemma varianceBits_zero' : varianceBits 0 = 0 := by simp [varianceBits]

lemma varianceBits_eq' {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

lemma varianceBits_smul' (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq' Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

lemma varianceBits_rename' (a : Vec) (e : ℕ ↪ ℕ) :
    varianceBits (a.embDomain e) = varianceBits a := by
  simp [varianceBits]

lemma ones_apply' (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by
  simp [ones, Finsupp.single_apply]

@[simp] lemma ones_singleton' (i : ℕ) : ones {i} = Finsupp.single i 1 := by simp [ones]

lemma embDomain_ones' (S : Finset ℕ) (e : ℕ ↪ ℕ) :
    (ones S).embDomain e = ones (S.map e) := by
  induction S using Finset.induction_on with
  | empty => simp [ones]
  | @insert i S hi ih =>
    unfold ones at ih ⊢
    rw [Finset.map_insert, Finset.sum_insert hi, Finsupp.embDomain_add, ih,
      Finsupp.embDomain_single, Finset.sum_insert (by simpa)]

section GateActSec

variable [FlagTheory.{1}] {X : Type 1} [Flags X] {I J : Set ℕ}

lemma gateAct_one' (ρ : GateAction (Obj X)) (x : X) : gateAct ρ 1 x = x := by
  apply cut_ext_aux; intro t
  rw [gateAct, cut_push_riso]
  have h1 : ρ 1 = RIso.refl (Obj X) := map_one ρ
  rw [h1]; rfl

lemma gateAct_mul' (ρ : GateAction (Obj X)) (g h : Gate) (x : X) :
    gateAct ρ (g * h) x = gateAct ρ g (gateAct ρ h x) := by
  apply cut_ext_aux; intro t
  rw [gateAct, gateAct, gateAct, cut_push_riso, cut_push_riso, cut_push_riso]
  have hm : ρ (g * h) = ρ g * ρ h := map_mul ρ g h
  rw [hm]; rfl

lemma riso_toPush {L M : Type*} [RankLat L] [RankLat M] (e : RIso L M) :
    Push 1 (e : L → M) where
  nonneg := zero_le_one
  top := e.toOrderIso.map_top
  bot := e.toOrderIso.map_bot
  gap_le U V := by
    rw [one_mul, gap_eq, gap_eq, ← map_inf e.toOrderIso, e.len_eq, e.len_eq]

lemma gateAct_zero' (ρ : GateAction (Obj X)) (g : Gate) : gateAct ρ g 0 = 0 := by
  apply cut_ext_aux; intro t
  rw [gateAct, cut_push_riso, cut_zero]
  split_ifs
  · exact (riso_toPush (ρ g)).top
  · exact (riso_toPush (ρ g)).bot

lemma gateAct_ind' (ρ : GateAction (Obj X)) (g : Gate) (u : Obj X) :
    gateAct ρ g (ind u) = ind (ρ g u) := by
  apply cut_ext_aux; intro t
  rw [gateAct, cut_push_riso, cut_ind, cut_ind]
  split_ifs
  · exact (riso_toPush (ρ g)).top
  · rfl
  · exact (riso_toPush (ρ g)).bot

lemma gateAct_shift' (ρ : GateAction (Obj X)) (g : Gate) (x : X) (s : ℝ) :
    gateAct ρ g (shift x s) = shift (gateAct ρ g x) s := by
  apply cut_ext_aux; intro t
  rw [gateAct, cut_push_riso, cut_shift, cut_shift, cut_push_riso]

lemma gateAct_dil' (ρ : GateAction (Obj X)) (g : Gate) (s : ℝ) (x : X) :
    gateAct ρ g (dil s x) = dil s (gateAct ρ g x) := by
  rcases le_or_gt s 0 with hs | hs
  · rw [dil_nonpos hs, dil_nonpos hs, gateAct_zero']
  · apply cut_ext_aux; intro t
    rw [gateAct, cut_push_riso, cut_dil hs, cut_dil hs, cut_push_riso]

lemma gateAct_inf' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    gateAct ρ g (x ⊓ y) = gateAct ρ g x ⊓ gateAct ρ g y := by
  apply cut_ext_aux; intro t
  rw [gateAct, cut_push_riso, CutTheory.cut_inf, map_inf (ρ g).toOrderIso, CutTheory.cut_inf,
    ← cut_push_riso, ← cut_push_riso]

lemma gateAct_sup' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    gateAct ρ g (x ⊔ y) = gateAct ρ g x ⊔ gateAct ρ g y := by
  apply cut_ext_aux; intro t
  rw [gateAct, cut_push_riso, CutTheory.cut_sup, map_sup (ρ g).toOrderIso, CutTheory.cut_sup,
    ← cut_push_riso, ← cut_push_riso]

lemma gateAct_len' (ρ : GateAction (Obj X)) (g : Gate) (x : X) :
    len (gateAct ρ g x) = len x := by
  have h1 : LayeredE (fun y : X => len (gateAct ρ g y)) := by
    change LayeredE (fun y : X => len (push (ρ g) y : X))
    exact LayeredE.comp_push LayeredE.len (riso_toPush (ρ g))
  exact h1.eq LayeredE.len (by
    rw [ind_top_aux, show (anchor 1 : X) = shift 0 1 from rfl, gateAct_shift', gateAct_zero',
      len_shift, len_zero]) x fun t => by
    rw [gateAct_ind', CutTheory.len_ind, CutTheory.len_ind, (ρ g).len_eq]

lemma gateAct_pair' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := by
  let σ : Obj X → Obj X := (ρ g).toOrderIso
  have hp_push : Push 1 σ := riso_toPush (ρ g)
  have hlen : ∀ U : Obj X, len (σ U) = len U := (ρ g).len_eq
  have hinf : ∀ U V : Obj X, σ (U ⊓ V) = σ U ⊓ σ V := map_inf (ρ g).toOrderIso
  have htop : push σ (ind ⊤ : X) = (anchor 1 : X) := by
    rw [ind_top_aux, show (anchor 1 : X) = shift 0 1 from rfl]
    change gateAct ρ g (shift 0 1) = shift 0 1
    rw [gateAct_shift', gateAct_zero']
  have hind : ∀ U : Obj X, push σ (ind U : X) = ind (σ U) := gateAct_ind' ρ g
  have h1 : ∀ U V : Obj X, pair (ind (σ U) : X) (ind (σ V)) = pair (ind U : X) (ind V) :=
    fun U V => by rw [CutTheory.pair_ind, CutTheory.pair_ind, ← hinf, hlen]
  have h2 : ∀ (U : Obj X) (v : X), pair (ind (σ U) : X) (push σ v) = pair (ind U : X) v := by
    intro U v
    exact (LayeredE.comp_push (LayeredE.pair_right (ind (σ U))) hp_push).eq
      (LayeredE.pair_right (ind U))
      (by rw [htop, ind_top_aux, pair_anchor, pair_anchor, CutTheory.len_ind, CutTheory.len_ind, hlen])
      v (fun t => by rw [hind, h1])
  exact (LayeredE.comp_push (LayeredE.pair_left (push σ y)) hp_push).eq
    (LayeredE.pair_left y)
    (by
      rw [htop, ind_top_aux, pair_anchor_left, pair_anchor_left, one_mul, one_mul]
      exact gateAct_len' ρ g y)
    x (fun s => by rw [hind]; exact h2 (cut x s) y)

lemma gateAct_size' (ρ : GateAction (Obj X)) (g : Gate) (x : X) :
    size (gateAct ρ g x) = size x := by
  apply (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
  rw [← pair_self, ← pair_self, gateAct_pair']

lemma gateAct_dist' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    dist (gateAct ρ g x) (gateAct ρ g y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_eq, dist_sq_eq, gateAct_size', gateAct_size', gateAct_pair']

lemma gateAct_cadd' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    gateAct ρ g (cadd x y) = cadd (gateAct ρ g x) (gateAct ρ g y) := by
  have h1 : gateAct ρ g (gateAct ρ g⁻¹ (cadd (gateAct ρ g x) (gateAct ρ g y))) =
      cadd (gateAct ρ g x) (gateAct ρ g y) := by
    rw [← gateAct_mul', mul_inv_cancel, gateAct_one']
  have hinv := pair_cadd x y (gateAct ρ g⁻¹ (cadd (gateAct ρ g x) (gateAct ρ g y)))
  rw [← gateAct_pair' ρ g x, ← gateAct_pair' ρ g y, ← gateAct_pair' ρ g (cadd x y), h1] at hinv
  have hL := pair_cadd_left (gateAct ρ g x) (gateAct ρ g y)
  have hR := pair_cadd_right (gateAct ρ g x) (gateAct ρ g y)
  have hS := size_sq_cadd (gateAct ρ g x) (gateAct ρ g y)
  have hS2 := size_sq_cadd x y
  have hd : dist (gateAct ρ g (cadd x y)) (cadd (gateAct ρ g x) (gateAct ρ g y)) ^ 2 = 0 := by
    refine le_antisymm ?_ (sq_nonneg _)
    rw [dist_sq_eq, gateAct_size']
    have hpc1 : pair (gateAct ρ g x) (cadd (gateAct ρ g x) (gateAct ρ g y)) =
        size (gateAct ρ g x) ^ 2 + pair (gateAct ρ g x) (gateAct ρ g y) := by
      rw [pair_comm]; exact hL
    have hpc2 : pair (gateAct ρ g y) (cadd (gateAct ρ g x) (gateAct ρ g y)) =
        pair (gateAct ρ g x) (gateAct ρ g y) + size (gateAct ρ g y) ^ 2 := by
      rw [pair_comm]; exact hR
    have hgs1 : size (gateAct ρ g x) = size x := gateAct_size' ρ g x
    have hgs2 : size (gateAct ρ g y) = size y := gateAct_size' ρ g y
    have hgp : pair (gateAct ρ g x) (gateAct ρ g y) = pair x y := gateAct_pair' ρ g x y
    rw [hgs1, hgs2, hgp] at hS
    rw [hgs1, hgp] at hpc1
    rw [hgs2, hgp] at hpc2
    linarith
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp hd)

lemma gateAct_gap' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    gap (gateAct ρ g x) (gateAct ρ g y) = gap x y := by
  rw [gap_eq, gap_eq, ← gateAct_inf', gateAct_len', gateAct_len']

lemma gateAct_call' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) (s : ℝ) :
    call (gateAct ρ g x) (gateAct ρ g y) s = call x y s := by
  unfold call; rw [← gateAct_shift', gateAct_gap']

lemma gateAct_displ' (ρ : GateAction (Obj X)) (g : Gate) (x y : X) :
    displ (gateAct ρ g x) (gateAct ρ g y) = displ x y := by
  have heq : (fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call (gateAct ρ g x) (gateAct ρ g y) s = strike μ s) =
      (fun μ => IsFiniteMeasure μ ∧ Integrable (fun t => t) μ ∧
      ∀ s, call x y s = strike μ s) := by
    funext μ; simp only [gateAct_call']
  unfold displ; rw [heq]

lemma gateAct_marginal' (ρ : GateAction (Obj X)) (g : Gate) (x : X) :
    displ 0 (gateAct ρ g x) = displ 0 x := by
  simpa only [gateAct_zero'] using gateAct_displ' ρ g 0 x

lemma meter_len_dial (m : Meter X) (a : Vec) : len (m.dial a) = 0 := by
  rw [← sub_zero (len _), ← len_zero (X := X), ← LawTheory.displ_mean, m.dial_law,
    integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero]

lemma meter_size_dial_sq (m : Meter X) (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

lemma meter_pair_dial (m : Meter X) {a b : Vec} (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, meter_size_dial_sq, meter_size_dial_sq, m.dial_dist_sq,
    varianceBits_eq' ha, varianceBits_eq' hb,
    varianceBits_eq' (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma meter_pair_dial_add (m : Meter X) (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let U := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ U := Finset.subset_union_right
  rw [meter_pair_dial m (Finsupp.support_add.trans Finset.subset_union_left) hc,
    meter_pair_dial m (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    meter_pair_dial m (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

lemma meter_pair_dial_smul (m : Meter X) (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [meter_pair_dial m (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    meter_pair_dial m Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

lemma meter_dial_add (m : Meter X) (a b : Vec) :
    m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [pair_comm, meter_pair_dial_add, pair_self, pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [pair_comm, meter_pair_dial_add, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a + b)), meter_pair_dial_add, left, right]
  exact le_of_eq (by ring)

lemma meter_dial_smul (m : Meter X) {s : ℝ} (hs : 0 ≤ s) (a : Vec) :
    m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, meter_pair_dial_smul, pair_self, size_dil hs,
    mul_pow, meter_size_dial_sq, meter_size_dial_sq, varianceBits_smul']
  ring

lemma meter_pair_dial_of_disjoint (m : Meter X) {a b : Vec} (h : Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b) = 0 := by
  rw [meter_pair_dial m Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases hi : i ∈ a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _

lemma meter_flat_dial (m : Meter X) : ConeFlat (range m.dial) where
  zero_mem := ⟨0, m.dial_zero⟩
  dil_mem := by
    rintro _ ⟨a, rfl⟩ t
    rcases le_total t 0 with h | h
    · rw [dil_nonpos h]; exact ⟨0, m.dial_zero⟩
    · exact ⟨_, meter_dial_smul m h a⟩
  cadd_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, meter_dial_add m a b⟩
  linear := by
    rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
    rw [← meter_dial_add, meter_pair_dial_add]

@[simp] lemma meter_len_eval (m : Meter X) (z : Chamber) : len (m.eval z) = 0 := by
  simp [Meter.eval, Meter.act, gateAct_len', meter_len_dial]

lemma meter_size_eval_sq (m : Meter X) (z : Chamber) :
    size (m.eval z) ^ 2 = rate X * varianceBits z.vec := by
  rw [Meter.eval, Meter.act, gateAct_size', meter_size_dial_sq]

lemma meter_law_eval (m : Meter X) (z : Chamber) :
    displ 0 (m.eval z) =
      ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits z.vec).toNNReal := by
  rw [Meter.eval, Meter.act, gateAct_marginal', m.dial_law]

@[simp] lemma meter_eval_one (m : Meter X) (a : Vec) : m.eval ⟨1, a⟩ = m.dial a :=
  gateAct_one' ..

lemma meter_act_eval (m : Meter X) (g : Gate) (z : Chamber) :
    m.act g (m.eval z) = m.eval ⟨g * z.gate, z.vec⟩ :=
  (gateAct_mul' ..).symm

lemma meter_cadd_back (m : Meter X) (c : Chamber) :
    cadd (m.eval c) (m.eval (chamberBack c)) = 0 := by
  simp only [Meter.eval, chamberBack, Meter.act, ← gateAct_cadd', ← meter_dial_add, add_neg_cancel,
    m.dial_zero, gateAct_zero']

/-! ## 3. Chamber Renaming, Disjoint Sums, and Independence -/

lemma meter_act_dial_single (m : Meter X) {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht | ht
  · have e (k : ℕ) : Finsupp.single k t = t • ones {k} := by simp [Finsupp.smul_single]
    rw [e, e, meter_dial_smul m ht, meter_dial_smul m ht, Meter.act, gateAct_dil',
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k : ℕ) : Finsupp.single k t = (-t) • -ones {k} := by simp [Finsupp.smul_single]
    rw [e, e, meter_dial_smul m (neg_nonneg.mpr ht), meter_dial_smul m (neg_nonneg.mpr ht),
      Meter.act, gateAct_dil', m.neg {i} {j} g (by simpa using neg)]

lemma meter_act_dial_emb (m : Meter X) {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (U : Finset ℕ) (hs : U ⊆ a.support) :
      let b := ∑ i ∈ U, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction U using Finset.induction_on with
    | empty => simp [m.dial_zero, Meter.act, gateAct_zero']
    | @insert i U hi ih =>
      obtain ⟨hi', hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        meter_dial_add, meter_dial_add, ← h i hi', ← ih hs, Meter.act, gateAct_cadd']
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

lemma meter_act_addr (m : Meter X) {g : Gate} {p : Equiv.Perm ℕ} (hg : GateAddr g p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply meter_act_dial_emb
  intro i _ t
  apply meter_act_dial_single <;> exact hg.agree (fun _ => by simp)

lemma meter_act_eval_addr (m : Meter X) {g : Gate} {p : Equiv.Perm ℕ}
    (hg : GateAddr g p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (Ops.Chamber.rename z p.toEmbedding) := by
  rw [chamber_rename_eq_emb]
  simp only [Meter.eval, ← meter_act_addr m hg]
  rw [Meter.act, ← gateAct_mul', hg.mul_eq, gateAct_mul']

lemma meter_realize_rename (m : Meter X) (e f : ℕ ↪ ℕ) (U : Finset ℕ) :
    ∃ g : Gate, GateOn g (e '' (U : Set ℕ) ∪ f '' (U : Set ℕ)) ∧
      ∀ z : Chamber, z.On (U : Set ℕ) →
        m.act g (m.eval (Ops.Chamber.rename z e)) = m.eval (Ops.Chamber.rename z f) := by
  obtain ⟨g, o, p, a, h⟩ := exists_gateAddr_between e f U.finite_toSet
  exact ⟨g, o, fun z hz => by
    rw [meter_act_eval_addr m a, ← chamber_rename_trans,
      chamber_on_rename_congr hz (show EqOn (e.trans p.toEmbedding) f U from fun _ hi => h _ hi)]⟩

lemma meter_realize_rename_id (m : Meter X) (e : ℕ ↪ ℕ) (U : Finset ℕ) :
    ∃ g : Gate, GateOn g ((U : Set ℕ) ∪ e '' (U : Set ℕ)) ∧
      ∀ z : Chamber, z.On (U : Set ℕ) →
        m.act g (m.eval z) = m.eval (Ops.Chamber.rename z e) := by
  simpa [chamber_rename_refl] using meter_realize_rename m (.refl ℕ) e U

lemma meter_act_dial_disjoint (m : Meter X) {g : Gate} (hg : GateOn g I) (a : Vec)
    (d : Disjoint I (a.support : Set ℕ)) : m.act g (m.dial a) = m.dial a := by
  have emb := meter_act_dial_emb m (g := g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at emb
  apply emb
  intro i hi t
  change _ = m.dial (Finsupp.single i t)
  have sub : I ⊆ {i}ᶜ := fun j hj h => disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi)
  have out := hg.mono sub
  apply meter_act_dial_single
  · intro x y
    exact forall₂_congr fun k hk => by
      rw [out.out _ (not_not.mpr hk), out.out _ (not_not.mpr hk)]
  · exact based_agree_iff out

lemma meter_act_eval_disjoint (m : Meter X) {g : Gate} {z : Chamber}
    (hg : GateOn g I) (hz : z.On J) (d : Disjoint I J) :
    m.act g (m.eval z) = m.eval z := by
  have h := meter_act_dial_disjoint m hg z.vec (d.mono_right hz.support)
  rw [Meter.eval, Meter.act, ← gateAct_mul', based_commute hg hz.gate d, gateAct_mul']
  exact congrArg _ h

lemma meter_ch_fixed (m : Meter X) {x : X} {g : Gate} (h : m.Ch J x)
    (hg : GateOn g I) (d : Disjoint I J) : m.act g x = x := by
  obtain ⟨_, hz, rfl⟩ := h
  exact meter_act_eval_disjoint m hg hz d

lemma meter_eval_combine_left (m : Meter X) {x y : Chamber}
    (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (chamberCombine x y).gate (m.dial x.vec) = m.eval x := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul', Meter.eval]
  exact congrArg _ (meter_act_dial_disjoint m hy.gate x.vec (d.symm.mono_right hx.support))

lemma meter_eval_combine_right (m : Meter X) {x y : Chamber}
    (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (chamberCombine x y).gate (m.dial y.vec) = m.eval y := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul']
  exact meter_act_eval_disjoint m hx.gate hy d

lemma meter_eval_combine (m : Meter X) {x y : Chamber}
    (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.eval (chamberCombine x y) = cadd (m.eval x) (m.eval y) := by
  rw [← meter_eval_combine_left m hx hy d, ← meter_eval_combine_right m hx hy d,
    Meter.act, ← gateAct_cadd', ← meter_dial_add]
  rfl

lemma meter_pair_eval_disjoint (m : Meter X) {x y : Chamber}
    (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    pair (m.eval x) (m.eval y) = 0 := by
  rw [← meter_eval_combine_left m hx hy d, ← meter_eval_combine_right m hx hy d,
    Meter.act, gateAct_pair']
  exact meter_pair_dial_of_disjoint m (Finset.disjoint_coe.mp (d.mono hx.support hy.support))

lemma meter_ch_eval (m : Meter X) {x : Chamber} (hx : x.On I) : m.Ch I (m.eval x) :=
  ⟨_, hx, rfl⟩

lemma meter_ch_zero (m : Meter X) (I : Set ℕ) : m.Ch I 0 :=
  ⟨⟨1, 0⟩, ⟨gateOn_one I, by intro i hi; simp at hi⟩, by rw [meter_eval_one, m.dial_zero]⟩

lemma meter_ch_mono (m : Meter X) {x : X} (hx : m.Ch I x) (le : I ⊆ J) : m.Ch J x := by
  obtain ⟨c, hc, hce⟩ := hx
  exact ⟨c, chamber_on_mono hc le, hce⟩

lemma meter_ch_exists_opp (m : Meter X) {x : X} (hx : m.Ch I x) :
    ∃ y, m.Ch I y ∧ cadd x y = 0 := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨_, meter_ch_eval m (chamber_on_back hc), meter_cadd_back m c⟩

private lemma ae_dial_smul (m : Meter X) {U : Set X} {μ : Measure (X → ℝ)}
    (law : ScoreLaw U μ) (hs : ∀ a, m.dial a ∈ U) (r : ℝ) (a : Vec) :
    ∀ᵐ w ∂μ, w (m.dial (r • a)) = r * w (m.dial a) := by
  rcases le_total 0 r with h | h
  · rw [meter_dial_smul m h]; exact law.ae_dil (hs _) h
  · have e := law.ae_cadd (hs (r • a)) (hs ((-r) • a))
    have hn : 0 ≤ -r := by simpa using h
    rw [← meter_dial_add, ← add_smul, add_neg_cancel, zero_smul, m.dial_zero,
      meter_dial_smul m hn] at e
    filter_upwards [e, law.ae_dil (hs a) hn, law.ae_zero] with w h k z
    linarith

private lemma dial_gauss (m : Meter X) {U : Set X} {μ : Measure (X → ℝ)}
    (law : ScoreLaw U μ) (hs : ∀ a, m.dial a ∈ U) (hr : rate X = 1) (a b : Vec) :
    HasGaussianLaw (fun w => (w (m.dial a), w (m.dial b))) μ := by
  refine ⟨by fun_prop, ?_⟩
  refine isGaussian_of_map_eq_gaussianReal fun L => ?_
  rw [Measure.map_map L.continuous.measurable (by fun_prop)]
  let r := L (1, 0)
  let s := L (0, 1)
  have e (x y : ℝ) : L (x, y) = r * x + s * y := by
    rw [show (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) from by ext <;> simp,
      map_add, map_smul, map_smul, mul_comm r, mul_comm s]
    rfl
  have eq : (L ∘ (fun w => (w (m.dial a), w (m.dial b)))) =ᵐ[μ]
      (fun w => w (m.dial (r • a + s • b))) := by
    filter_upwards [law.ae_cadd (hs (r • a)) (hs (s • b)), ae_dial_smul m law hs r a,
      ae_dial_smul m law hs s b] with w h ha hb
    rw [Function.comp_apply, meter_dial_add, h, ha, hb, e]
  rw [Measure.map_congr eq, law.map_eval (hs _), m.dial_law, hr, ENNReal.ofReal_one,
    one_smul, one_smul]
  exact ⟨_, _, rfl⟩

private lemma dial_indep (m : Meter X) {U : Set X} {μ : Measure (X → ℝ)}
    (law : ScoreLaw U μ) (hs : ∀ a, m.dial a ∈ U) (hr : rate X = 1)
    {a b : Vec} (h : Disjoint a.support b.support) :
    IndepFun (fun w => w (m.dial a)) (fun w => w (m.dial b)) μ := by
  apply (dial_gauss m law hs hr a b).indepFun_of_covariance_eq_zero
  simp only [covariance, law.integral (hs _), meter_len_dial, mul_zero, sub_zero,
    law.integral_mul (hs a) (hs b), meter_pair_dial_of_disjoint m h]

lemma meter_len_inf_dial (m : Meter X) (hr : rate X = 1)
    {a b : Vec} (h : Disjoint a.support b.support) (s t : ℝ) :
    len (cut (m.dial a) s ⊓ cut (m.dial b) t) =
      len (cut (m.dial a) s) * len (cut (m.dial b) t) := by
  obtain ⟨U, inc, hs⟩ := exists_maxFlat_of_coneFlat (meter_flat_dial m)
  obtain ⟨μ, law⟩ := ScoreTheory.scores_scale hs zero_le_one
  have mem (c) := inc (mem_range_self c)
  have ha := maxFlat_cut_mem hs (mem a) s
  have hb := maxFlat_cut_mem hs (mem b) t
  have rank {u} (hu : ind u ∈ U) : len u = μ.real (seen u) := by
    rw [law.measure_seen hu, one_mul]
  rw [rank (maxFlat_ind_inf_mem hs ha hb), rank ha, rank hb,
    measureReal_congr (law.seen_inf ha hb)]
  let ea := law.seen_cut (mem a) s
  let eb := law.seen_cut (mem b) t
  rw [measureReal_congr (ea.inter eb), measureReal_congr ea, measureReal_congr eb]
  have hi := (dial_indep m law mem hr h).measure_inter_preimage_eq_mul
    (Ici s) (Ici t) measurableSet_Ici measurableSet_Ici
  exact (congrArg ENNReal.toReal hi).trans ENNReal.toReal_mul

lemma meter_len_inf_eval (m : Meter X) (hr : rate X = 1) {a b : Chamber}
    (ha : a.On I) (hb : b.On J) (d : Disjoint I J) (s t : ℝ) :
    len (cut (m.eval a) s ⊓ cut (m.eval b) t) =
      len (cut (m.eval a) s) * len (cut (m.eval b) t) := by
  have hl := meter_eval_combine_left m ha hb d
  have hrt := meter_eval_combine_right m ha hb d
  rw [← hl, ← hrt]
  change len (cut (push ((m.action (chamberCombine a b).gate).toOrderIso : Obj X → Obj X) (m.dial a.vec)) s ⊓
      cut (push ((m.action (chamberCombine a b).gate).toOrderIso : Obj X → Obj X) (m.dial b.vec)) t) =
    len (cut (push ((m.action (chamberCombine a b).gate).toOrderIso : Obj X → Obj X) (m.dial a.vec)) s) *
      len (cut (push ((m.action (chamberCombine a b).gate).toOrderIso : Obj X → Obj X) (m.dial b.vec)) t)
  rw [cut_push_riso, cut_push_riso, ← map_inf (m.action _).toOrderIso,
    (m.action _).len_eq, (m.action _).len_eq, (m.action _).len_eq]
  exact meter_len_inf_dial m hr (Finset.disjoint_coe.mp (d.mono ha.support hb.support)) s t

lemma meter_ch_len_inf (m : Meter X) {x y : X} (hx : m.Ch I x) (hy : m.Ch J y)
    (hr : rate X = 1) (d : Disjoint I J) (s t : ℝ) :
    len (cut x s ⊓ cut y t) = len (cut x s) * len (cut y t) := by
  obtain ⟨_, ha, rfl⟩ := hx
  obtain ⟨_, hb, rfl⟩ := hy
  exact meter_len_inf_eval m hr ha hb d s t

end GateActSec

end MeterGeomSec

/-! ## 4. `LevelsC.approx`, `LayeredE.tight`, Mirror, Chamber Levels, and Empirical Bound -/

section LevelsAndChamberSec

variable [FlagTheory.{1}] {X : Type 1} [Flags X]

lemma closure_induction_E {α : Type*} [TopologicalSpace α] {A : Set α}
    {P : α → Prop} (x : α) (hx : x ∈ closure A) (hc : IsClosed {x | P x})
    (h : ∀ x ∈ A, P x) : P x :=
  closure_minimal (fun _ => h _) hc hx

lemma closure_forall_mem_E {ι : Type*} {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
    (A : ∀ i, Set (α i)) :
    closure {f : ∀ i, α i | ∀ i, f i ∈ A i} = {f : ∀ i, α i | ∀ i, f i ∈ closure (A i)} := by
  have h1 : {f : ∀ i, α i | ∀ i, f i ∈ A i} = Set.univ.pi A := by ext f; simp
  have h2 : {f : ∀ i, α i | ∀ i, f i ∈ closure (A i)} = Set.univ.pi fun i => closure (A i) := by
    ext f; simp
  rw [h1, h2, closure_pi_set]

lemma lives_closed_E (S : CompleteSublattice (Obj X)) :
    IsClosed {x : X | Lives S x} := by
  have hmem_of_lim : ∀ {a : ℕ → Obj X} {b : Obj X},
      (∀ n, a n ∈ S) → Tendsto a atTop (𝓝 b) → b ∈ S := by
    intro a b ha hlim
    have hsub : ∀ k : ℕ, ∃ n : ℕ, dist (a n) b < (1 / 2 : ℝ) ^ k := fun k => by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ((1 / 2 : ℝ) ^ k) (by positivity)
      exact ⟨N, hN N le_rfl⟩
    choose idx hidx using hsub
    let e (n : ℕ) : Obj X := a (idx n)
    have he_mem (n : ℕ) : e n ∈ S := ha (idx n)
    have hgap_inf (u v w : Obj X) : gap w (u ⊓ v) ≤ gap w u + gap w v := by
      have h1 : w ⊓ (u ⊓ v) = (w ⊓ u) ⊓ (w ⊓ v) := by ac_rfl
      have h2 := len_val (w ⊓ u) (w ⊓ v)
      have h3 : (w ⊓ u) ⊔ (w ⊓ v) ≤ w := sup_le inf_le_left inf_le_left
      have h4 := len_mono h3
      rw [gap_eq, gap_eq, gap_eq, h1]
      linarith
    have hgap_fin (k m : ℕ) :
        gap b ((Finset.range m).inf fun j => e (k + j)) ≤
          ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) := by
      induction m with
      | zero => simp [gap_eq]
      | succ m ih =>
        rw [Finset.range_add_one, Finset.inf_insert, Finset.sum_insert Finset.notMem_range_self]
        refine (hgap_inf (e (k + m)) _ b).trans (add_le_add ?_ ih)
        have hd : dist (e (k + m)) b = gap (e (k + m)) b + gap b (e (k + m)) :=
          RankLat.dist_eq_d1 (e (k + m)) b
        linarith [gap_nonneg (e (k + m)) b, hidx (k + m)]
    let c (k : ℕ) : Obj X := ⨅ j : ℕ, e (k + j)
    have hc_mem (k : ℕ) : c k ∈ S :=
      S.sInfClosed' (by
        rintro u ⟨j, rfl⟩
        exact he_mem (k + j))
    have hc_lim (k : ℕ) :
        Tendsto (fun m => (Finset.range m).inf fun j => e (k + j)) atTop (𝓝 (c k)) := by
      have hanti : Antitone fun m => (Finset.range m).inf fun j => e (k + j) :=
        fun _ _ h => Finset.inf_mono (Finset.range_mono h)
      have heq : c k = ⨅ m : ℕ, (Finset.range m).inf fun j => e (k + j) :=
        le_antisymm
          (le_iInf fun m => Finset.le_inf fun j _ => iInf_le _ j)
          (le_iInf fun j => iInf_le_of_le (j + 1) (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self j))))
      rw [heq]; exact tendsto_atTop_iInf hanti
    have hgeom (k m : ℕ) :
        ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have h1 : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (k + j) =
          (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
      rw [h1]
      have hsum : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ j ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hp : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
        have heq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ m) := by ring
        linarith
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_comm _ _)
    have hcb (k : ℕ) : gap b (c k) ≤ 2 * (1 / 2 : ℝ) ^ k := by
      have hlen_lip : ∀ u v : Obj X, |len u - len v| ≤ dist u v := fun u v => by
        rw [RankLat.dist_eq_d1]
        have h1 : len u - len (u ⊓ v) = gap u v := (gap_eq u v).symm
        have h2 : len v - len (u ⊓ v) = gap v u := by rw [inf_comm]; exact (gap_eq v u).symm
        dsimp only [d1]
        rw [abs_le]
        constructor <;> linarith [gap_nonneg u v, gap_nonneg v u]
      have hgl : Tendsto (fun m => gap b ((Finset.range m).inf fun j => e (k + j)))
          atTop (𝓝 (gap b (c k))) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (hc_lim k) ε hε
        refine ⟨M, fun m hm => ?_⟩
        rw [Real.dist_eq, gap_eq, gap_eq]
        have hd_inf : dist (b ⊓ (Finset.range m).inf fun j => e (k + j)) (b ⊓ c k) ≤
            dist ((Finset.range m).inf fun j => e (k + j)) (c k) := by
          have hle_m : ∀ u v : Obj X, dist (b ⊓ u) (b ⊓ v) ≤ dist u v := fun u v => by
            rw [RankLat.dist_eq_d1, RankLat.dist_eq_d1]
            dsimp only [d1]
            have hgap_l : ∀ p q : Obj X, gap (b ⊓ p) (b ⊓ q) ≤ gap p q := fun p q => by
              have hlv := len_val ((b ⊓ p) ⊔ (p ⊓ q)) p
              have h1 : (b ⊓ p) ⊓ (b ⊓ q) = b ⊓ (p ⊓ q) := by ac_rfl
              have h2 : (b ⊓ p) ⊓ (p ⊓ q) = b ⊓ (p ⊓ q) := by ac_rfl
              have h3 : (b ⊓ p) ⊔ (p ⊓ q) ≤ p := sup_le inf_le_right inf_le_left
              have h4 := len_mono h3
              rw [gap_eq, gap_eq, h1]
              have h5 := len_val (b ⊓ p) (p ⊓ q)
              rw [h2] at h5
              linarith
            exact add_le_add (hgap_l u v) (hgap_l v u)
          exact hle_m _ _
        calc |(len b - len (b ⊓ (Finset.range m).inf fun j => e (k + j))) -
              (len b - len (b ⊓ c k))|
            = |len (b ⊓ c k) - len (b ⊓ (Finset.range m).inf fun j => e (k + j))| := by
              congr 1; ring
          _ ≤ dist (b ⊓ c k) (b ⊓ (Finset.range m).inf fun j => e (k + j)) := hlen_lip _ _
          _ = dist (b ⊓ (Finset.range m).inf fun j => e (k + j)) (b ⊓ c k) := dist_comm ..
          _ ≤ dist ((Finset.range m).inf fun j => e (k + j)) (c k) := hd_inf
          _ < ε := hM m hm
      exact le_of_tendsto hgl (.of_forall fun m => (hgap_fin k m).trans (hgeom k m))
    have hbc (k : ℕ) : gap (c k) b ≤ (1 / 2 : ℝ) ^ k := by
      have hle : c k ≤ e k := by
        simpa only [add_zero] using iInf_le (fun j : ℕ => e (k + j)) 0
      have hgm : gap (c k) b ≤ gap (e k) b := by
        have h2 : c k ⊓ b = c k ⊓ (b ⊓ e k) := by
          rw [inf_comm b (e k), ← inf_assoc, inf_eq_left.mpr hle]
        have h3 : c k ⊔ (b ⊓ e k) ≤ e k := sup_le hle inf_le_right
        have h4 := len_mono h3
        have h5 := len_val (c k) (b ⊓ e k)
        rw [gap_eq, gap_eq, h2, inf_comm (e k) b]
        linarith
      have hd : dist (e k) b = gap (e k) b + gap b (e k) :=
        RankLat.dist_eq_d1 (e k) b
      linarith [gap_nonneg b (e k), hidx k]
    have hcdist : Tendsto c atTop (𝓝 b) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hpow : Tendsto (fun k : ℕ => 3 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 3
      refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) hpow
      rw [RankLat.dist_eq_d1]
      dsimp only [d1]
      linarith [hbc k, hcb k]
    have hmono : Monotone c := fun k₁ k₂ h =>
      le_iInf fun j => by
        have := iInf_le (fun j' : ℕ => e (k₁ + j')) ((k₂ - k₁) + j)
        rwa [← add_assoc, Nat.add_sub_of_le h] at this
    have hc_sup : Tendsto c atTop (𝓝 (⨆ k, c k)) := tendsto_atTop_iSup hmono
    rw [tendsto_nhds_unique hcdist hc_sup]
    exact S.sSupClosed' (by
      rintro u ⟨k, rfl⟩
      exact hc_mem k)
  refine isClosed_of_closure_subset fun x hx t => ?_
  have hcont_dense : {s : ℝ | ContinuousAt (cut x) s}ᶜ.Countable := CutTheory.countable_cut x
  have hmem_cont : ∀ s : ℝ, ContinuousAt (cut x) s → cut x s ∈ S := by
    intro s hs
    have hx' : x ∈ closure {y : X | cut y s ∈ S} :=
      closure_mono (show {y : X | Lives S y} ⊆ {y : X | cut y s ∈ S} from fun y hy => hy s) hx
    obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp hx'
    have hct : Tendsto (fun n => cut (u n) s) atTop (𝓝 (cut x s)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ, hcutd⟩ := Metric.continuousAt_iff.mp (CutTheory.continuousAt_cut hs) ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hulim δ hδ
      refine ⟨N, fun n hn => ?_⟩
      have hd' : dist (u n, s) (x, s) < δ := by
        change max (dist (u n) x) (dist s s) < δ
        rw [dist_self, max_eq_left dist_nonneg]
        exact hN n hn
      exact hcutd hd'
    exact hmem_of_lim hu hct
  have hseq : ∃ s : ℕ → ℝ, (∀ n, s n < t) ∧ Tendsto s atTop (𝓝 t) ∧
      ∀ n, ContinuousAt (cut x) (s n) := by
    have hne : ∀ n : ℕ, (Set.Ioo (t - 1 / ((n : ℝ) + 1)) t ∩ {s : ℝ | ContinuousAt (cut x) s}).Nonempty := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hlt : t - 1 / ((n : ℝ) + 1) < t := by linarith
      have hmpos : 0 < volume (Set.Ioo (t - 1 / ((n : ℝ) + 1)) t) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub : Set.Ioo (t - 1 / ((n : ℝ) + 1)) t ⊆ {s : ℝ | ContinuousAt (cut x) s}ᶜ := by
        intro r hr hrc
        exact Set.eq_empty_iff_forall_notMem.mp hempty r ⟨hr, hrc⟩
      have hm0 : volume (Set.Ioo (t - 1 / ((n : ℝ) + 1)) t) = 0 :=
        measure_mono_null hsub (hcont_dense.measure_zero volume)
      exact hmpos.ne' hm0
    choose s hs using hne
    refine ⟨s, fun n => (hs n).1.2, ?_, fun n => (hs n).2⟩
    have hl : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => (hs n).1.1.le) (fun n => (hs n).1.2.le)
  obtain ⟨s, hslt, hslim, hsc⟩ := hseq
  have hwithin : Tendsto s atTop (𝓝[≤] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hslim, .of_forall fun n => Set.mem_Iic.mpr (hslt n).le⟩
  have hlim : Tendsto (fun n => cut x (s n)) atTop (𝓝 (cut x t)) :=
    ((isFil_cut x).left t).tendsto.comp hwithin
  exact hmem_of_lim (fun n => hmem_cont (s n) (hsc n)) hlim

lemma LayeredE.tight {f g : X → ℝ} (hf : LayeredE f) (hg : LayeredE g)
    (cf : Continuous f) (cg : Continuous g)
    (ht : f (ind ⊤) = g (ind ⊤)) (x : X)
    (h : ∀ t, f (ind (cut x t)) ≤ g (ind (cut x t)))
    (k : g x ≤ f x) (a : ℝ) :
    f (ind (cut x a)) = g (ind (cut x a)) := by
  let u (t : ℝ) := ind (cut x t)
  have e : (fun t => g (u t) - f (u t)) =
      layer (fun U => g (ind U) - f (ind U)) x := by
    ext t; simp only [u, layer, ht, sub_self, ite_self, sub_zero]
  have p := hg.sub hf x
  simp only [← e, le_antisymm (hf.le hg ht x h) k, sub_self] at p
  have q := (integral_eq_zero_iff_of_nonneg (fun t => sub_nonneg.mpr (h t)) p.1).mp p.2
  have c : Tendsto u (𝓝[≤] a) (𝓝 (u a)) :=
    (CutTheory.continuous_ind.tendsto' _ _ rfl).comp ((isFil_cut x).left a)
  exact tendsto_nhds_unique_of_frequently_eq ((cf.tendsto _).comp c) ((cg.tendsto _).comp c)
    (frequently_nhdsLE_of_ae (q.mono fun _ eq => (sub_eq_zero.mp eq).symm) a)

def levelsMirror (g : Levels) : Levels where
  n := g.n
  val i := -g.val i.rev
  strictMono := fun _ _ h => neg_lt_neg (g.strictMono (Fin.rev_lt_rev.mpr h))

lemma levelsMirror_lo (g : Levels) : LevelsC.lo (levelsMirror g) = -LevelsC.hi g := by
  change -g.val (Fin.rev 0) = -g.val (.last _)
  rw [Fin.rev_zero]

lemma levelsMirror_hi (g : Levels) : LevelsC.hi (levelsMirror g) = -LevelsC.lo g := by
  change -g.val (Fin.rev (.last _)) = -g.val 0
  rw [Fin.rev_last]

lemma levelsMirror_jump (g : Levels) (i : Fin (levelsMirror g).n) :
    LevelsC.jump (levelsMirror g) i = LevelsC.jump g i.rev := by
  change -g.val i.succ.rev - -g.val i.castSucc.rev = g.val i.rev.succ - g.val i.rev.castSucc
  rw [Fin.rev_succ, Fin.rev_castSucc, neg_sub_neg]

lemma sum_levelsMirror (g : Levels) (f : Fin (levelsMirror g).n → ℝ) :
    ∑ i, LevelsC.jump (levelsMirror g) i * f i = ∑ i : Fin g.n, LevelsC.jump g i * f i.rev := by
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change LevelsC.jump (levelsMirror g) i.rev * f i.rev = LevelsC.jump g i * f i.rev
  rw [levelsMirror_jump, Fin.rev_rev]

lemma len_add_of_isCompl_E {L : Type*} [RankLat L] {u v : L} (h : IsCompl u v) :
    len u + len v = total L := by
  rw [← len_val, h.inf_eq_bot, h.sup_eq_top, len_bot, zero_add, len_top]

lemma cadd_ind_of_isCompl_E {u v : Obj X} (h : IsCompl u v) :
    cadd (ind u) (ind v) = anchor 1 := by
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, size_sq_cadd, CutTheory.size_sq_ind, CutTheory.size_sq_ind,
    CutTheory.pair_ind, h.inf_eq_bot, len_bot, pair_anchor, len_cadd,
    CutTheory.len_ind, CutTheory.len_ind, ← ind_top_aux, CutTheory.size_sq_ind, len_top,
    len_add_of_isCompl_E h]
  ring

lemma pair_add_ind_le_E {u v : Obj X} (h : IsCompl u v) (z : X) :
    pair (ind u) z + pair (ind v) z ≤ len z :=
  (pair_cadd ..).trans (by rw [cadd_ind_of_isCompl_E h, pair_comm, pair_anchor, one_mul])

lemma inf_le_cut_cadd_E (x y : X) (a b : ℝ) :
    cut x a ⊓ cut y b ≤ cut (cadd x y) (a + b) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, m⟩ := ScoreTheory.scores_scale hs zero_le_one
  have hz : cadd x y ∈ S := hs.1.cadd_mem hx hy
  have hu := maxFlat_cut_mem hs hx a
  have hv := maxFlat_cut_mem hs hy b
  apply (scoreLaw_seen_le_iff m hs (maxFlat_ind_inf_mem hs hu hv) (maxFlat_cut_mem hs hz _)).mp
  filter_upwards [m.seen_inf hu hv, m.seen_cut hx a, m.seen_cut hy b,
    m.seen_cut hz (a + b), m.ae_cadd hx hy] with ω hi ha hb hc hadd hω
  exact hc.mpr (by rw [hadd]; exact add_le_add (ha.mp (hi.mp hω).1) (hb.mp (hi.mp hω).2))

lemma cut_cadd_le_E (x y : X) {s t : ℝ} (hst : s < t) :
    cut (cadd x y) t ≤ ⨆ a : ℝ, cut x a ⊓ cut y (s - a) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, m⟩ := ScoreTheory.scores_scale hs zero_le_one
  have hz : cadd x y ∈ S := hs.1.cadd_mem hx hy
  let U : ℚ → Obj X := fun q => cut x (q : ℝ) ⊓ cut y (s - (q : ℝ))
  have hU (q : ℚ) : ind (U q) ∈ S :=
    maxFlat_ind_inf_mem hs (maxFlat_cut_mem hs hx (q : ℝ)) (maxFlat_cut_mem hs hy (s - (q : ℝ)))
  have hsup : ⨆ q : ℚ, U q ≤ ⨆ a : ℝ, cut x a ⊓ cut y (s - a) :=
    iSup_le fun q => le_iSup_of_le (q : ℝ) le_rfl
  refine le_trans ?_ hsup
  have hV : ind (⨆ q : ℚ, U q) ∈ S := by
    have hcl := maxFlat_closed hs
    have hfin (F : Finset ℚ) : ind (F.sup U) ∈ S := by
      classical
      induction F using Finset.induction_on with
      | empty => simpa using maxFlat_ind_bot_mem hs
      | @insert q F _ ih =>
        rw [Finset.sup_insert, ind_sup_E]; exact maxFlat_sup_mem hs (hU q) ih
    have hsup_eq : ⨆ q : ℚ, U q = ⨆ F : Finset ℚ, F.sup U :=
      le_antisymm
        (iSup_le fun q => le_iSup_of_le ({q} : Finset ℚ) (by simp))
        (iSup_le fun F => Finset.sup_le fun q _ => le_iSup U q)
    have hlim : Tendsto (fun F : Finset ℚ => ind (F.sup U) : Finset ℚ → X)
        atTop (𝓝 (ind (⨆ q : ℚ, U q))) := by
      rw [hsup_eq]
      exact (CutTheory.continuous_ind.tendsto _).comp
        (tendsto_atTop_iSup fun _ _ h => Finset.sup_mono h)
    exact hcl.mem_of_tendsto hlim (.of_forall hfin)
  apply (scoreLaw_seen_le_iff m hs (maxFlat_cut_mem hs hz t) hV).mp
  have hae_q : ∀ᵐ ω ∂μ, ω ∈ seen (cut (cadd x y) t) → ∃ q : ℚ, ω ∈ seen (U q) := by
    filter_upwards [m.seen_cut hz t, m.ae_cadd hx hy,
      ae_all_iff.mpr fun q : ℚ => m.seen_inf (maxFlat_cut_mem hs hx q) (maxFlat_cut_mem hs hy (s - q)),
      ae_all_iff.mpr fun q : ℚ => m.seen_cut hx q,
      ae_all_iff.mpr fun q : ℚ => m.seen_cut hy (s - q)] with ω hc hadd hinf ha hb htω
    have hsum : t ≤ ω x + ω y := by rw [← hadd]; exact hc.mp htω
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s - ω y < ω x by linarith)
    exact ⟨q, (hinf q).mpr ⟨(ha q).mpr hq2.le, (hb q).mpr (by linarith)⟩⟩
  filter_upwards [hae_q,
    ae_all_iff.mpr fun q : ℚ => (scoreLaw_seen_le_iff m hs (hU q) hV).mpr (le_iSup U q)] with ω h1 h2 htω
  obtain ⟨q, hq⟩ := h1 htω
  exact h2 q hq

lemma supportsExact_cut_cadd_eq {g : Levels} {x : X} (hx : SupportsExact g x) (y : X) (u : ℝ) :
    cut (cadd x y) u = ⨆ i, cut x (g.val i) ⊓ cut y (u - g.val i) := by
  refine le_antisymm ?_ (iSup_le fun i => by
    simpa using inf_le_cut_cadd_E x y (g.val i) (u - g.val i))
  let ff r i := cut x (g.val i) ⊓ cut y (r - g.val i)
  have htend : Tendsto (fun r => ⨆ i, ff r i) (𝓝[<] u) (𝓝 (⨆ i, ff u i)) := by
    have hsup_t (F : Finset (Fin (g.n + 1))) :
        Tendsto (fun r => F.sup (ff r)) (𝓝[<] u) (𝓝 (F.sup (ff u))) := by
      classical
      induction F using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert i F _ ih =>
        simp_rw [Finset.sup_insert]
        have hi : Tendsto (fun r => ff r i) (𝓝[<] u) (𝓝 (ff u i)) := by
          refine tendsto_const_nhds.inf_nhds ?_
          have e : Tendsto (fun r => r - g.val i) (𝓝[<] u) (𝓝[≤] (u - g.val i)) :=
            tendsto_nhdsWithin_iff.mpr
              ⟨tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub_const _),
               eventually_mem_nhdsWithin.mono fun r hr =>
                 sub_le_sub_right (show r < u from hr).le (g.val i)⟩
          exact Tendsto.comp ((isFil_cut y).left _) e
        exact hi.sup_nhds ih
    simpa only [Finset.sup_univ_eq_iSup] using hsup_t Finset.univ
  refine ge_of_tendsto htend ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  refine (cut_cadd_le_E x y hr).trans (iSup_le fun a => ?_)
  rcases supportsExact_exists_eq hx a with hb | ⟨i, hle_i, e⟩
  · simp [hb]
  · exact le_iSup_of_le i (inf_le_inf e.le ((isFil_cut y).anti (sub_le_sub_left hle_i _)))

lemma levelsMirror_cadd_eq {g : Levels} {x y : X}
    (hx : SupportsExact g x) (hy : SupportsExact (levelsMirror g) y)
    (hc : ∀ i : Fin g.n, IsCompl (cut x (g.val i.succ)) (cut y ((levelsMirror g).val i.rev.succ))) :
    cadd x y = 0 := by
  have htr : len x + len y = 0 := by
    rw [supportsExact_len_eq hx, supportsExact_len_eq hy, sum_levelsMirror, levelsMirror_lo,
      show ∀ a b c d : ℝ, a + b + (c + d) = a + c + (b + d) by intro _ _ _ _; ring,
      ← Finset.sum_add_distrib]
    have e (i : Fin g.n) :
        len (cut x (g.val i.succ)) + len (cut y ((levelsMirror g).val i.rev.succ)) = rate X := by
      rw [← len_val, (hc i).sup_eq_top, (hc i).inf_eq_bot, len_bot, len_top,
        CutTheory.total_obj, zero_add]
    have hsum : (∑ i : Fin g.n, (LevelsC.jump g i * len (cut x (g.val i.succ)) +
        LevelsC.jump g i * len (cut y ((levelsMirror g).val i.rev.succ)))) =
        ∑ i : Fin g.n, LevelsC.jump g i * rate X :=
      Finset.sum_congr rfl fun i _ => by rw [← mul_add, e i]
    change LevelsC.lo g * rate X + -LevelsC.hi g * rate X +
        ∑ i : Fin g.n, (LevelsC.jump g i * len (cut x (g.val i.succ)) +
          LevelsC.jump g i * len (cut y ((levelsMirror g).val i.rev.succ))) = 0
    rw [hsum, ← Finset.sum_mul]
    have hjsum : ∑ i : Fin g.n, LevelsC.jump g i = LevelsC.hi g - LevelsC.lo g := by
      have hs := sum_steps_E (n := g.n) g.val
      have hneg : ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) =
          -(∑ i : Fin g.n, (g.val i.castSucc - g.val i.succ)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      change ∑ i : Fin g.n, (g.val i.succ - g.val i.castSucc) = g.val (.last g.n) - g.val 0
      linarith
    rw [hjsum]; ring
  have hle : cadd x y ≤ 0 := by
    rw [← anchor_zero, le_anchor_iff_aux]
    intro t ht
    rw [supportsExact_cut_cadd_eq hx y t]
    refine le_antisymm (iSup_le fun i => ?_) bot_le
    cases i using Fin.cases with
    | zero =>
      rw [show cut y (t - g.val 0) = ⊥ from
        (supportsExact_iff_strong.mp hy).hi_eq (by
          rw [levelsMirror_hi]; change -(g.val 0) < t - g.val 0; linarith)]
      exact inf_le_right
    | succ i =>
      let s := min (t - g.val i.succ) ((levelsMirror g).val i.rev.succ)
      have l : (levelsMirror g).val i.rev.castSucc < s :=
        lt_min (by
          change -(g.val (i.rev.castSucc.rev)) < t - g.val i.succ
          rw [Fin.rev_castSucc, Fin.rev_rev]; linarith)
          (LevelsC.lt_succ (levelsMirror g) i.rev)
      have hcut_le : cut y (t - g.val i.succ) ≤ cut y s :=
        (isFil_cut y).anti (min_le_left (t - g.val i.succ) ((levelsMirror g).val i.rev.succ))
      refine (inf_le_inf_left (cut x (g.val i.succ)) hcut_le).trans ?_
      rw [(supportsExact_iff_strong.mp hy).gap i.rev l (min_le_right ..)]
      exact (hc i).inf_eq_bot.le
  exact AR.eq_of_len_eq hle (by rw [len_cadd, htr, len_zero])

lemma isCompl_cut_E {x y : X} (h : cadd x y = 0) {t : ℝ} (ht : displ 0 x {t} = 0) :
    IsCompl (cut x t) (cut y (-t)) := by
  obtain ⟨S, hs, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, m⟩ := ScoreTheory.scores_scale hs zero_le_one
  have ne : ∀ᵐ w ∂μ, w x ≠ t := by
    rw [ae_iff]; simp_rw [not_ne_iff]
    change μ ((fun w => w x) ⁻¹' {t}) = 0
    rw [← Measure.map_apply (measurable_pi_apply x) (measurableSet_singleton t), m.map_eval hx]
    simpa
  have a := maxFlat_cut_mem hs hx t
  have b := maxFlat_cut_mem hs hy (-t)
  have e : ∀ᵐ w ∂μ, w x + w y = 0 := by
    filter_upwards [m.ae_cadd hx hy, m.ae_zero] with w e z
    rwa [h, z, eq_comm] at e
  have r : ∀ᵐ w ∂μ, (w ∈ seen (cut x t) ↔ w ∉ seen (cut y (-t))) := by
    filter_upwards [m.seen_cut hx t, m.seen_cut hy (-t), e, ne] with w s u e ne
    rw [s, u, not_le]
    constructor <;> intro <;> rcases ne.lt_or_gt with h | h <;> linarith
  refine IsCompl.of_eq (bot_unique ?_) (top_unique ?_)
  · apply (scoreLaw_seen_le_iff m hs (maxFlat_ind_inf_mem hs a b) (maxFlat_ind_bot_mem hs)).mp
    filter_upwards [m.seen_inf a b, r] with w hi rw hw
    exact (rw.mp (hi.mp hw).1 (hi.mp hw).2).elim
  · apply (scoreLaw_seen_le_iff m hs (maxFlat_ind_top_mem hs) (maxFlat_ind_sup_mem hs a b)).mp
    filter_upwards [m.seen_sup a b, r] with w hsup rw _
    exact hsup.mpr (or_iff_not_imp_right.mpr rw.mpr)

def MeterLevel (m : Meter X) (I : Set ℕ) (u : Obj X) : Prop :=
  ∃ x, m.Ch I x ∧ ∃ t, cut x t = u

lemma meterLevel_bot (m : Meter X) (I : Set ℕ) : MeterLevel m I ⊥ :=
  ⟨_, meter_ch_zero m I, 1, by simp [cut_zero]⟩

lemma meterLevel_top (m : Meter X) (I : Set ℕ) : MeterLevel m I ⊤ :=
  ⟨_, meter_ch_zero m I, 0, by simp [cut_zero]⟩

lemma meterCh_level {m : Meter X} {I : Set ℕ} {x : X} (hx : m.Ch I x) (t : ℝ) :
    MeterLevel m I (cut x t) := ⟨_, hx, t, rfl⟩

lemma meterLevel_mono {m : Meter X} {I J : Set ℕ} {u : Obj X}
    (hu : MeterLevel m I u) (h : I ⊆ J) : MeterLevel m J u :=
  let ⟨_, hx, t, e⟩ := hu; ⟨_, meter_ch_mono m hx h, t, e⟩

lemma meterLevel_len_inf {m : Meter X} {I J : Set ℕ} {u v : Obj X}
    (hu : MeterLevel m I u) (hv : MeterLevel m J v)
    (hr : rate X = 1) (d : Disjoint I J) : len (u ⊓ v) = len u * len v := by
  obtain ⟨_, hx, s, rfl⟩ := hu
  obtain ⟨_, hy, t, rfl⟩ := hv
  exact meter_ch_len_inf m hx hy hr d s t

lemma meterCh_displ_singleton {m : Meter X} {I : Set ℕ} {x : X}
    (hx : m.Ch I x) (hne : x ≠ 0) (t : ℝ) : displ 0 x {t} = 0 := by
  obtain ⟨c, _, rfl⟩ := hx
  have h : (varianceBits c.vec).toNNReal ≠ 0 := by
    intro h
    have e : varianceBits c.vec = 0 := by
      rw [← Real.coe_toNNReal _ (varianceBits_nonneg' _), h]; norm_cast
    exact hne (size_eq_zero.mp (sq_eq_zero_iff.mp (by rw [meter_size_eval_sq, e, mul_zero])))
  have := nullSingletonClass_gaussianReal (μ := 0) h
  rw [meter_law_eval]; simp

lemma meterCh_complements {m : Meter X} {I : Set ℕ} {x : X} (hx : m.Ch I x) :
    ∃ f : ℝ → Obj X, Monotone f ∧ (∀ t, MeterLevel m I (f t)) ∧
      ∀ t, IsCompl (cut x t) (f t) := by
  by_cases hn : x = 0
  · subst x
    refine ⟨fun t => if t ≤ 0 then ⊥ else ⊤, ?_, fun t => ?_, fun t => ?_⟩
    · intro s t h; dsimp only; split_ifs <;> simp; linarith
    · dsimp only; split
      · exact meterLevel_bot m I
      · exact meterLevel_top m I
    · rw [cut_zero]; dsimp only; split <;> exact IsCompl.of_eq (by simp) (by simp)
  obtain ⟨y, hy, e⟩ := meter_ch_exists_opp m hx
  exact ⟨_, fun _ _ h => (isFil_cut y).anti (neg_le_neg h), fun _ => meterCh_level hy _,
    fun _ => isCompl_cut_E e (meterCh_displ_singleton hx hn _)⟩

lemma meterLevel_exists_compl {m : Meter X} {I : Set ℕ} {u : Obj X} (hu : MeterLevel m I u) :
    ∃ v, MeterLevel m I v ∧ IsCompl u v := by
  obtain ⟨_, hx, t, rfl⟩ := hu
  obtain ⟨_, _, l, c⟩ := meterCh_complements hx
  exact ⟨_, l t, c t⟩

lemma simpleOnE_cases_cut {g : Levels} {x : X} {D : Set (Obj X)}
    (hs : SupportsExact g x) (ht : ⊤ ∈ D) (hb : ⊥ ∈ D)
    (hi : ∀ i : Fin g.n, cut x (g.val i.succ) ∈ D) (t : ℝ) : cut x t ∈ D := by
  exact LevelsC.cases_grid (P := fun r => cut x r ∈ D) g t
    (fun h => by rw [(supportsExact_iff_strong.mp hs).lo_eq h]; exact ht)
    (fun h => by rw [(supportsExact_iff_strong.mp hs).hi_eq h]; exact hb)
    (fun i l r => by rw [(supportsExact_iff_strong.mp hs).gap i l r]; exact hi i)

lemma meterCh_level_round {m : Meter X} {I : Set ℕ} {x : X} (hx : m.Ch I x) (g : Levels) :
    SimpleOnE {u | MeterLevel m I u} (LevelsC.round g x) := by
  have p := supportsExact_iff_strong.mpr (LevelsC.strongSupports_round g x)
  exact ⟨⟨g, p⟩, simpleOnE_cases_cut p (meterLevel_top m I) (meterLevel_bot m I)
    fun i => by rw [LevelsC.cut_round_eq]; exact meterCh_level hx _⟩

lemma meterCh_opp_round {m : Meter X} {I : Set ℕ} {x : X} (hx : m.Ch I x) (g : Levels) :
    ∃ y, SimpleOnE {u | MeterLevel m I u} y ∧ cadd (LevelsC.round g x) y = 0 := by
  obtain ⟨f, hf, l, c⟩ := meterCh_complements hx
  let d (i : Fin (levelsMirror g).n) := f (g.val i.rev.succ)
  have a : Antitone d := fun _ _ h =>
    hf (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr h)))
  have p := supportsExact_iff_strong.mpr (LevelsC.strongSupports_flag (levelsMirror g) d)
  refine ⟨_, ⟨⟨levelsMirror g, p⟩, simpleOnE_cases_cut p (meterLevel_top m I) (meterLevel_bot m I)
    fun i => by
      rw [LevelsC.cut_flag_eq, LevelsC.extend_gap (levelsMirror g) d a i (LevelsC.lt_succ (levelsMirror g) i) le_rfl]
      exact l _⟩, ?_⟩
  apply levelsMirror_cadd_eq (supportsExact_iff_strong.mpr (LevelsC.strongSupports_round g x)) p
  intro i
  have hm : cut (LevelsC.flag (levelsMirror g) d) ((levelsMirror g).val i.rev.succ) = d i.rev := by
    rw [LevelsC.cut_flag_eq]
    exact LevelsC.extend_gap (levelsMirror g) d a i.rev (LevelsC.lt_succ (levelsMirror g) i.rev) le_rfl
  rw [LevelsC.cut_round_eq, hm]
  have hdd : d i.rev = f (g.val i.succ) := by
    change f (g.val i.rev.rev.succ) = f (g.val i.succ); rw [Fin.rev_rev]
  rw [hdd]; exact c (g.val i.succ)

lemma empirical_E (x y : ℕ → X) (h : ∀ n, cadd (x n) (y n) = 0)
    (hy : ∀ i j, i < j → 0 ≤ pair (x i) (y j))
    (z : X) (R c : ℝ) (hR : ∀ n, size (x n) = R) (hc : ∀ n, c ≤ pair (x n) z) :
    c ≤ 0 := by
  have aux (n : ℕ) : ∃ u, n * c ≤ pair u z ∧ size u ^ 2 ≤ n * R ^ 2 ∧
      ∀ j ≥ n, 0 ≤ pair u (y j) := by
    induction n with
    | zero => exact ⟨0, by simp [pair_zero_left, size_zero]⟩
    | succ n ih =>
      obtain ⟨u, h₁, h₂, h₃⟩ := ih
      refine ⟨cadd (x n) u, ?_, ?_, fun j hj =>
        (add_nonneg (hy n j hj) (h₃ j (le_of_lt hj))).trans (pair_cadd ..)⟩
      · push_cast; exact le_trans (by linarith [hc n]) (pair_cadd ..)
      · rw [size_sq_cadd, hR, Nat.cast_succ]
        have p := pair_cadd (x n) (y n) u
        rw [h, pair_zero_left, pair_comm (y n) u] at p
        linarith [h₃ n le_rfl]
  by_contra! ch
  obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2 * size z ^ 2 / c ^ 2)
  have hp : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  obtain ⟨u, h₁, h₂, -⟩ := aux n
  rw [div_lt_iff₀ (by positivity)] at hn
  exact (lt_irrefl (((n : ℝ) * c) ^ 2)) (calc
    ((n : ℝ) * c) ^ 2 ≤ (size u * size z) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (h₁.trans (pair_le ..)) 2
    _ ≤ n * (R ^ 2 * size z ^ 2) := by rw [mul_pow, ← mul_assoc]; gcongr
    _ < n * (n * c ^ 2) := mul_lt_mul_of_pos_left hn hp
    _ = _ := by ring)

private def centerIndE (u : Obj X) : X := shift (ind u) (-len u)

private lemma pair_centerIndE (hr : rate X = 1) (u v : Obj X) :
    pair (centerIndE u) (centerIndE v) = len (u ⊓ v) - len u * len v := by
  simp only [centerIndE, pair_shift_left, pair_shift_right, len_shift, hr,
    CutTheory.len_ind, CutTheory.pair_ind]; ring

private lemma center_oppE (hr : rate X = 1) {u v : Obj X} (h : IsCompl u v) :
    cadd (centerIndE u) (centerIndE v) = 0 := by
  rw [centerIndE, centerIndE, cadd_shift, ← neg_add, len_add_of_isCompl_E h,
    CutTheory.total_obj, hr, cadd_ind_of_isCompl_E h, shift_anchor, add_neg_cancel, anchor_zero]

lemma exists_disjoint_embeddings_E {I : Set ℕ} (hI : I.Infinite) :
    ∃ f : ℕ → ℕ ↪ ℕ, (∀ n, range (f n) ⊆ I) ∧
      ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)) := by
  let F := (Encodable.encode' (ℕ × ℕ)).trans (hI.natEmbedding I)
  let g := F.trans (Function.Embedding.subtype _)
  refine ⟨fun n => ⟨fun k => g (n, k), fun _ _ e => congrArg Prod.snd (g.injective e)⟩, ?_, ?_⟩
  · rintro n _ ⟨k, rfl⟩; exact (F (n, k)).property
  · refine fun i j h => disjoint_left.mpr ?_
    rintro _ ⟨k, rfl⟩ ⟨l, e⟩; exact h (congrArg Prod.fst (g.injective e.symm))

lemma meterLevel_exists_action {m : Meter X} {I : Set ℕ} {u : Obj X}
    (hu : MeterLevel m I u) (e : ℕ ↪ ℕ) (he : range e ⊆ I) :
    ∃ g : Gate, GateOn g I ∧ MeterLevel m (range e) (m.action g u) := by
  obtain ⟨_, ⟨c, hc, rfl⟩, t, rfl⟩ := hu
  obtain ⟨U, hUI, hcU⟩ := chamber_exists_finset_on hc
  obtain ⟨g, o, h⟩ := meter_realize_rename_id m e U
  refine ⟨g, o.mono (union_subset hUI ((image_subset_range ..).trans he)), ?_⟩
  refine ⟨_, meter_ch_eval m (chamber_rename_range c e), t, ?_⟩
  rw [← h c hcU]
  change cut (push (m.action g) (m.eval c)) t = m.action g (cut (m.eval c) t)
  exact cut_push_riso (m.action g) (m.eval c) t

lemma meterLevel_pair_le_prod {m : Meter X} {I : Set ℕ} {u : Obj X}
    (hu : MeterLevel m I u) (hr : rate X = 1) (hI : I.Infinite)
    {z : X} (hz : ∀ g : Gate, GateOn g I → m.act g z = z) :
    pair (ind u) z ≤ len u * len z := by
  obtain ⟨e, he, d⟩ := exists_disjoint_embeddings_E hI
  choose g hg hp using fun n => meterLevel_exists_action hu _ (he n)
  let p (n) := m.action (g n) u
  choose q hq h using fun n => meterLevel_exists_compl (hp n)
  have a (n) : centerIndE (p n) = m.act (g n) (centerIndE u) := by
    unfold p centerIndE Meter.act
    rw [gateAct_shift', gateAct_ind', (m.action _).len_eq]
  suffices pair (centerIndE u) z ≤ 0 by rw [centerIndE, pair_shift_left] at this; linarith
  refine empirical_E (fun n => centerIndE (p n)) (fun n => centerIndE (q n))
    (fun n => center_oppE hr (h n)) ?_ z (size (centerIndE u)) _ ?_ ?_
  · intro i j lt
    rw [pair_centerIndE hr, meterLevel_len_inf (hp i) (hq j) hr (d i j lt.ne), sub_self]
  · intro n; rw [a]; exact gateAct_size' ..
  · intro n
    rw [← gateAct_pair' m.action (g n) (centerIndE u), a]
    rw [show gateAct m.action (g n) z = z from hz _ (hg n)]

lemma meterLevel_len_inf_le {m : Meter X} {I : Set ℕ} {u : Obj X}
    (hu : MeterLevel m I u) (hr : rate X = 1) (hI : I.Infinite)
    {a : Obj X} (ha : ∀ g : Gate, GateOn g I → m.action g a = a) :
    len (u ⊓ a) ≤ len u * len a := by
  simpa only [CutTheory.pair_ind, CutTheory.len_ind] using
    meterLevel_pair_le_prod hu hr hI (z := ind a)
      (fun g h => by rw [Meter.act, gateAct_ind', ha g h])

/-! ## 5. `IsBasisLatE` Closure & `SimpleOnE` Density -/

def subLatOfClosedE (L : Type*) [RankLat L]
    (s : Set L) (hb : ⊥ ∈ s) (ht : ⊤ ∈ s)
    (hsup : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s)
    (hinf : ∀ ⦃a b⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s)
    (hcl : IsClosed s) : CompleteSublattice L where
  carrier := s
  supClosed' := fun _ ha _ hb => hsup ha hb
  infClosed' := fun _ ha _ hb => hinf ha hb
  sSupClosed' := by
    classical
    intro A hA
    by_cases hne : A.Nonempty
    · have hfin : ∀ F : Finset L, (↑F : Set L) ⊆ A → F.sup id ∈ s := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => simpa using hb
        | insert a F _ ih =>
          rw [Finset.sup_insert]
          exact hsup (hA (hF (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
            (ih fun x hx => hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
      letI : SemilatticeSup {F : Finset L // (↑F : Set L) ⊆ A} := {
        le := fun F₁ F₂ => F₁.1 ⊆ F₂.1
        le_refl := fun _ => Finset.Subset.rfl
        le_trans := fun _ _ _ h1 h2 => h1.trans h2
        le_antisymm := fun _ _ h1 h2 => Subtype.ext (Finset.Subset.antisymm h1 h2)
        sup := fun F₁ F₂ => ⟨F₁.1 ∪ F₂.1, by rw [Finset.coe_union]; exact Set.union_subset F₁.2 F₂.2⟩
        le_sup_left := fun _ _ => Finset.subset_union_left
        le_sup_right := fun _ _ => Finset.subset_union_right
        sup_le := fun _ _ _ h1 h2 => Finset.union_subset h1 h2
      }
      haveI : Nonempty {F : Finset L // (↑F : Set L) ⊆ A} := ⟨⟨∅, by simp⟩⟩
      have hsup_eq : sSup A = ⨆ F : {F : Finset L // (↑F : Set L) ⊆ A}, F.1.sup id :=
        le_antisymm
          (sSup_le fun a ha => le_iSup_of_le ⟨{a}, by simpa⟩ (by simp))
          (iSup_le fun F => Finset.sup_le fun a ha => le_sSup (F.2 ha))
      have hlim : Tendsto (fun F : {F : Finset L // (↑F : Set L) ⊆ A} => F.1.sup id)
          atTop (𝓝 (sSup A)) := by
        rw [hsup_eq]; exact tendsto_atTop_iSup (fun _ _ h => Finset.sup_mono h)
      exact hcl.mem_of_tendsto hlim (.of_forall fun F => hfin F.1 F.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]; exact hb
  sInfClosed' := by
    classical
    intro A hA
    by_cases hne : A.Nonempty
    · have hfin : ∀ F : Finset L, (↑F : Set L) ⊆ A → F.inf id ∈ s := by
        intro F hF
        induction F using Finset.induction_on with
        | empty => simpa using ht
        | insert a F _ ih =>
          rw [Finset.inf_insert]
          exact hinf (hA (hF (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))))
            (ih fun x hx => hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)))
      letI : SemilatticeSup {F : Finset L // (↑F : Set L) ⊆ A} := {
        le := fun F₁ F₂ => F₁.1 ⊆ F₂.1
        le_refl := fun _ => Finset.Subset.rfl
        le_trans := fun _ _ _ h1 h2 => h1.trans h2
        le_antisymm := fun _ _ h1 h2 => Subtype.ext (Finset.Subset.antisymm h1 h2)
        sup := fun F₁ F₂ => ⟨F₁.1 ∪ F₂.1, by rw [Finset.coe_union]; exact Set.union_subset F₁.2 F₂.2⟩
        le_sup_left := fun _ _ => Finset.subset_union_left
        le_sup_right := fun _ _ => Finset.subset_union_right
        sup_le := fun _ _ _ h1 h2 => Finset.union_subset h1 h2
      }
      haveI : Nonempty {F : Finset L // (↑F : Set L) ⊆ A} := ⟨⟨∅, by simp⟩⟩
      have hinf_eq : sInf A = ⨅ F : {F : Finset L // (↑F : Set L) ⊆ A}, F.1.inf id :=
        le_antisymm
          (le_iInf fun F => Finset.le_inf fun a ha => sInf_le (F.2 ha))
          (le_sInf fun a ha => iInf_le_of_le ⟨{a}, by simpa⟩ (by simp))
      have hlim : Tendsto (fun F : {F : Finset L // (↑F : Set L) ⊆ A} => F.1.inf id)
          atTop (𝓝 (sInf A)) := by
        rw [hinf_eq]; exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)
      exact hcl.mem_of_tendsto hlim (.of_forall fun F => hfin F.1 F.2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty]; exact ht

def IsBasisLatE.complete {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLatE D) :
    CompleteSublattice L :=
  subLatOfClosedE L (closure D) (subset_closure h.bot_mem) (subset_closure h.top_mem)
    (fun _ _ ha hb => by
      obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp ha
      obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hb
      exact isClosed_closure.mem_of_tendsto (hulim.sup_nhds hvlim)
        (.of_forall fun n => subset_closure (h.supClosed (hu n) (hv n))))
    (fun _ _ ha hb => by
      obtain ⟨u, hu, hulim⟩ := mem_closure_iff_seq_limit.mp ha
      obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hb
      exact isClosed_closure.mem_of_tendsto (hulim.inf_nhds hvlim)
        (.of_forall fun n => subset_closure (h.infClosed (hu n) (hv n))))
    isClosed_closure

lemma IsBasisLatE.subset_complete {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLatE D) :
    D ⊆ (h.complete : Set L) := fun _ hx => subset_closure hx

lemma LevelsC.continuous_flag (g : Levels) :
    Continuous (LevelsC.flag g : (Fin g.n → Obj X) → X) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have hsup_cont (s : Finset (Fin (g.n + 1)))
      {f : Fin (g.n + 1) → (Fin g.n → Obj X) → Obj X}
      (hf : ∀ i ∈ s, Continuous (f i)) :
      Continuous fun b => s.sup fun i => f i b := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert i s hi ih =>
      simp_rw [Finset.sup_insert]
      exact continuous_sup.comp ((hf i (Finset.mem_insert_self i s)).prodMk
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))
  have hc (t : ℝ) : Continuous fun b : Fin g.n → Obj X => cut (LevelsC.flag g b : X) t := by
    simp_rw [LevelsC.cut_flag_eq, LevelsC.extend, ← Finset.sup_univ_eq_iSup]
    refine hsup_cont (Finset.univ : Finset (Fin (g.n + 1))) fun i _ => ?_
    by_cases h : t ≤ g.val i
    · simp only [h, iSup_pos]
      cases i using Fin.cases <;> simp [continuous_apply, continuous_const]
    · simp [h, continuous_const]
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h1 : ∀ j : Fin g.n, ContinuousAt (fun b => cut (LevelsC.flag g b : X) (g.val j.succ)) a :=
    fun j => (hc _).continuousAt
  have hlim : Tendsto (fun b => d1 (LevelsC.flag g b : X) (LevelsC.flag g a : X)) (𝓝 a) (𝓝 0) := by
    have hsum : Tendsto (fun b => ∑ j : Fin g.n,
        LevelsC.jump g j * dist (cut (LevelsC.flag g b : X) (g.val j.succ))
          (cut (LevelsC.flag g a : X) (g.val j.succ))) (𝓝 a) (𝓝 0) := by
      have k := tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_iff_dist_tendsto_zero.mp (h1 j)).const_mul (LevelsC.jump g j)
      simpa only [mul_zero, Finset.sum_const_zero] using k
    refine hsum.congr fun b => ?_
    have hb := LevelsC.strongSupports_flag g b
    have ha := LevelsC.strongSupports_flag g a
    have hd1 : d1 (LevelsC.flag g b : X) (LevelsC.flag g a : X) =
        ∑ j : Fin g.n, LevelsC.jump g j *
          dist (cut (LevelsC.flag g b : X) (g.val j.succ))
            (cut (LevelsC.flag g a : X) (g.val j.succ)) := by
      rw [← CutTheory.integral_dist_cut]
      have hz : ∀ t, t ∉ Set.Ioc (LevelsC.lo g) (LevelsC.hi g) →
          dist (cut (LevelsC.flag g b : X) t) (cut (LevelsC.flag g a : X) t) = 0 := by
        intro t ht
        rcases not_and_or.mp ht with l | r
        · rw [hb.lo_eq (not_lt.mp l), ha.lo_eq (not_lt.mp l), dist_self]
        · rw [hb.hi_eq (not_le.mp r), ha.hi_eq (not_le.mp r), dist_self]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have hi : Set.Ioc (LevelsC.lo g) (LevelsC.hi g) =
          ⋃ j : Fin g.n, Set.Ioc (g.val j.castSucc) (g.val j.succ) := by
        ext t; constructor
        · intro ⟨hl, hr⟩
          obtain ⟨j, hjl, hjr⟩ := LevelsC.exists_gap g hl hr
          exact Set.mem_iUnion.mpr ⟨j, hjl, hjr⟩
        · intro ht
          obtain ⟨j, hjl, hjr⟩ := Set.mem_iUnion.mp ht
          exact ⟨(LevelsC.lo_le g _).trans_lt hjl, hjr.trans (LevelsC.le_hi g _)⟩
      have hdisj : Pairwise fun i j : Fin g.n =>
          Disjoint (Set.Ioc (g.val i.castSucc) (g.val i.succ))
            (Set.Ioc (g.val j.castSucc) (g.val j.succ)) := by
        intro i j hij
        refine Set.disjoint_left.mpr fun t ⟨hil, hir⟩ ⟨hjl, hjr⟩ => ?_
        rcases lt_or_gt_of_ne hij with h | h
        · have hle : i.succ ≤ j.castSucc := Nat.succ_le_of_lt h
          exact not_le.mpr (hjl.trans_le hir) (g.strictMono.monotone hle)
        · have hle : j.succ ≤ i.castSucc := Nat.succ_le_of_lt h
          exact not_le.mpr (hil.trans_le hjr) (g.strictMono.monotone hle)
      have hint (j : Fin g.n) : IntegrableOn
          (fun t => dist (cut (LevelsC.flag g b : X) t) (cut (LevelsC.flag g a : X) t))
          (Set.Ioc (g.val j.castSucc) (g.val j.succ)) volume := by
        have hc' : Set.EqOn
            (fun t => dist (cut (LevelsC.flag g b : X) t) (cut (LevelsC.flag g a : X) t))
            (fun _ => dist (cut (LevelsC.flag g b : X) (g.val j.succ))
              (cut (LevelsC.flag g a : X) (g.val j.succ)))
            (Set.Ioc (g.val j.castSucc) (g.val j.succ)) := fun t ⟨l, r⟩ => by
          dsimp only; rw [hb.gap j l r, ha.gap j l r]
        exact (integrableOn_const (by simp [Real.volume_Ioc])).congr_fun hc'.symm measurableSet_Ioc
      rw [hi, integral_iUnion_fintype (fun _ => measurableSet_Ioc) hdisj hint]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hc' : Set.EqOn
          (fun t => dist (cut (LevelsC.flag g b : X) t) (cut (LevelsC.flag g a : X) t))
          (fun _ => dist (cut (LevelsC.flag g b : X) (g.val j.succ))
            (cut (LevelsC.flag g a : X) (g.val j.succ)))
          (Set.Ioc (g.val j.castSucc) (g.val j.succ)) := fun t ⟨l, r⟩ => by
        dsimp only; rw [hb.gap j l r, ha.gap j l r]
      rw [setIntegral_congr_fun measurableSet_Ioc hc', setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (g.strictMono j.castSucc_lt_succ).le)]
      rfl
    exact hd1.symm
  have hdlim : Tendsto (fun b => dist (LevelsC.flag g b : X) (LevelsC.flag g a : X)) (𝓝 a) (𝓝 0) := by
    have k := (hlim.const_mul (LevelsC.hi g - LevelsC.lo g)).sqrt
    rw [mul_zero, Real.sqrt_zero] at k
    refine squeeze_zero (fun _ => dist_nonneg) (fun b => Real.le_sqrt_of_sq_le ?_) k
    exact dist_sq_cap (LevelsC.strongSupports_flag g b).cap (LevelsC.strongSupports_flag g a).cap
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hdlim ε hε)
  exact ⟨δ, hδ, fun {b} hb => by
    have hh := hd hb
    rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] at hh⟩

lemma IsBasisLatE.simpleOnE_flag {D : Set (Obj X)} (b : IsBasisLatE D)
    (g : Levels) {a : Fin g.n → Obj X} (ha : Antitone a) (hmem : ∀ i, a i ∈ D) :
    SimpleOnE D (LevelsC.flag g a : X) := by
  have hs := supportsExact_iff_strong.mpr (LevelsC.strongSupports_flag g a)
  exact ⟨⟨g, hs⟩, simpleOnE_cases_cut hs b.top_mem b.bot_mem fun i => by
    rw [LevelsC.cut_flag_eq, LevelsC.extend_gap g a ha i (LevelsC.lt_succ g i) le_rfl]
    exact hmem i⟩

lemma IsBasisLatE.mem_closure_simpleOnE_iff {D : Set (Obj X)} (b : IsBasisLatE D) {x : X} :
    x ∈ closure {y | SimpleOnE D y} ↔ Lives b.complete x := by
  constructor
  · exact fun hx => closure_minimal
      (fun (y : X) (hy : y ∈ {y | SimpleOnE D y}) =>
        show y ∈ {z | Lives b.complete z} from fun t => b.subset_complete (hy.mem t))
      (lives_closed_E _) hx
  · intro hx
    apply isClosed_closure.mem_of_tendsto (LevelsC.tendsto_round_approx x)
    apply Eventually.of_forall
    intro n
    let g := LevelsC.approx n
    have hmem : ∀ i : Fin g.n, cut x (g.val i.succ) ∈ closure D := fun i =>
      show cut x (g.val i.succ) ∈ closure D from hx (g.val i.succ)
    have hanti : Antitone (LevelsC.sample g x) := LevelsC.sample_anti g x
    have hflag : LevelsC.round g x = LevelsC.flag g (LevelsC.sample g x) := rfl
    rw [hflag]
    have hcl_flag : LevelsC.flag g (LevelsC.sample g x) ∈
        closure (LevelsC.flag g '' {a : Fin g.n → Obj X | ∀ i, a i ∈ D}) := by
      have hp : LevelsC.sample g x ∈ closure {a : Fin g.n → Obj X | ∀ i, a i ∈ D} := by
        rw [closure_forall_mem_E]; exact hmem
      exact (image_closure_subset_closure_image (LevelsC.continuous_flag g)) ⟨_, hp, rfl⟩
    refine closure_mono ?_ hcl_flag
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨⟨g, supportsExact_iff_strong.mpr (LevelsC.strongSupports_flag g a)⟩, ?_⟩
    intro t
    rw [LevelsC.cut_flag_eq, LevelsC.extend, ← Finset.sup_univ_eq_iSup]
    have hsup : ∀ F : Finset (Fin (g.n + 1)),
        (F.sup fun i => ⨆ (_ : t ≤ g.val i), i.cases ⊤ a) ∈ D := by
      intro F
      induction F using Finset.induction_on with
      | empty => simpa using b.bot_mem
      | @insert i F _ ih =>
        rw [Finset.sup_insert]
        refine b.supClosed ?_ ih
        by_cases ht : t ≤ g.val i
        · simp only [ht, iSup_pos]
          cases i using Fin.cases with
          | zero => exact b.top_mem
          | succ j => exact ha j
        · simp [ht, b.bot_mem]
    exact hsup Finset.univ

lemma dense_simpleE : Dense {x : X | SimpleE x} := by
  have hb : IsBasisLatE (univ : Set (Obj X)) := ⟨⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩, trivial, trivial⟩
  intro x
  have hmem := (hb.mem_closure_simpleOnE_iff (x := x)).mpr fun _ =>
    show cut x _ ∈ closure (univ : Set (Obj X)) by simp
  exact closure_mono (s := {y : X | SimpleOnE (univ : Set (Obj X)) y})
    (t := {y : X | SimpleE y}) (fun _ hy => hy.simple) hmem

lemma isBasisLatE_complete_isSublattice {L : Type*} [RankLat L] {D : Set L} (h : IsBasisLatE D) :
    IsSublatE (h.complete : Set L) :=
  ⟨fun {_ _} ha hb => h.complete.sup_mem ha hb, fun {_ _} ha hb => h.complete.inf_mem ha hb⟩

lemma SimpleOnE.mono {D E : Set (Obj X)} {x : X} (hx : SimpleOnE D x) (h : D ⊆ E) :
    SimpleOnE E x := ⟨hx.simple, fun t => h (hx.mem t)⟩

lemma SimpleOnE.cadd {D : Set (Obj X)} {x y : X}
    (hx : SimpleOnE D x) (hy : SimpleOnE D y) (hD : IsSublatE D) :
    SimpleOnE D (cadd x y) := by
  obtain ⟨g₁, hg₁⟩ := hx.simple
  obtain ⟨g₂, hg₂⟩ := hy.simple
  obtain ⟨g, hsub₁, hsub₂⟩ := LevelsC.exists_common_refinement g₁ g₂
  have h1 : SupportsExact g x := supportsExact_iff_strong.mpr ((supportsExact_iff_strong.mp hg₁).mono hsub₁)
  have h2 : SupportsExact g y := supportsExact_iff_strong.mpr ((supportsExact_iff_strong.mp hg₂).mono hsub₂)
  let S : Set ℝ := Set.image2 (· + ·) (Set.range g.val) (Set.range g.val)
  have hSfin : S.Finite := (Set.finite_range g.val).image2 (· + ·) (Set.finite_range g.val)
  have hSne : S.Nonempty := ⟨g.val 0 + g.val 0, ⟨g.val 0, ⟨0, rfl⟩, g.val 0, ⟨0, rfl⟩, rfl⟩⟩
  obtain ⟨h, hh⟩ := LevelsC.exists_range hSfin hSne
  have hsupp : SupportsExact h (AR.cadd x y) := by
    intro s t hst
    rw [supportsExact_cut_cadd_eq h1 y s, supportsExact_cut_cadd_eq h1 y t]
    refine iSup_congr fun i => ?_
    have hyi : cut y (s - g.val i) = cut y (t - g.val i) := h2 fun j => by
      have hmem : g.val i + g.val j ∈ Set.range h.val := by
        rw [hh]; exact ⟨g.val i, ⟨i, rfl⟩, g.val j, ⟨j, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := hmem
      have hk' := hst k
      rw [hk] at hk'
      constructor
      · intro hj; have h1 := hk'.mp (by linarith); linarith
      · intro hj; have h1 := hk'.mpr (by linarith); linarith
    rw [hyi]
  refine ⟨⟨h, hsupp⟩, fun t => ?_⟩
  rw [supportsExact_cut_cadd_eq h1 y t, ← Finset.sup_univ_eq_iSup]
  have hsup : ∀ F : Finset (Fin (g.n + 1)), F.Nonempty →
      (F.sup fun i => cut x (g.val i) ⊓ cut y (t - g.val i)) ∈ D := by
    intro F hF
    induction F using Finset.induction_on with
    | empty => exact absurd hF Finset.not_nonempty_empty
    | @insert i F _ ih =>
      by_cases hFe : F.Nonempty
      · rw [Finset.sup_insert]
        exact hD.supClosed (hD.infClosed (hx.mem _) (hy.mem _)) (ih hFe)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFe]
        simp only [Finset.sup_insert, Finset.sup_empty, sup_bot_eq]
        exact hD.infClosed (hx.mem _) (hy.mem _)
  exact hsup Finset.univ Finset.univ_nonempty

end LevelsAndChamberSec

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsFlagsAndSilent -/
