import Conjectures.Bsd.ClosureShaOpsSweetspotV2.FR01OpCore
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.OpsFlags
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ViaComplete.VC01WcPortal
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull
import Mathlib
import Conjectures.Bsd.ShaAvTapeP457RegisterColors.OpProps

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Coarse bin OM01: concatenation of CutMatchConcrete, CompactWhole, OpsHeaterAndGains. -/

/-! ### Begin original module CutMatchConcrete -/
section

/-!
`ShaOpsV2MainAux.CutMatchConcrete`:
Self-contained port of `OAI/NumberTheory/ShaFiniteness/Ops/{CutMatch,CutMatchApprox,MeterLimit}.lean`
directly on `Conjectures.Bsd.ShaAvImpossibleV1.{Levels,AR}` and `FlagTheory.{1}`.
Zero namespace bridging, zero blacklisted imports, zero incomplete proofs.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology Set MeasureTheory
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR

/-! ## 1. Minimal `Flags` Cut Helpers -/

section FlagsAux
variable {X : Type 1} [Flags X]

theorem cut_ext_aux {x y : X} (h : ∀ t : ℝ, cut x t = cut y t) : x = y :=
  le_antisymm (le_iff_cut.mpr fun t => (h t).le) (le_iff_cut.mpr fun t => (h t).ge)

theorem cut_assemble_aux {f : ℝ → Obj X} (h : IsFil f) : cut (assemble X f) = f := by
  unfold assemble
  rw [dite_eq_left h]
  exact (exists_cut f h).choose_spec

theorem cut_anchor_aux (a t : ℝ) : cut (anchor a : X) t = if t ≤ a then ⊤ else ⊥ := by
  change cut (shift (0 : X) a) t = _
  rw [cut_shift, cut_zero]; simp only [sub_nonpos]

theorem anchor_le_iff_aux (a : ℝ) (x : X) : (anchor a : X) ≤ x ↔ cut x a = ⊤ := by
  rw [le_iff_cut]
  constructor
  · intro h
    have ha := h a
    rw [cut_anchor_aux, ite_eq_left le_rfl] at ha
    exact top_le_iff.mp ha
  · intro h t
    rw [cut_anchor_aux]
    split_ifs with ht
    · exact h ▸ (isFil_cut x).anti ht
    · exact bot_le

theorem le_anchor_iff_aux (x : X) (b : ℝ) : x ≤ (anchor b : X) ↔ ∀ t, b < t → cut x t = ⊥ := by
  rw [le_iff_cut]
  constructor
  · intro h t ht
    have hb := h t
    rw [cut_anchor_aux, ite_eq_right ht.not_ge] at hb
    exact le_bot_iff.mp hb
  · intro h t
    rw [cut_anchor_aux]
    split_ifs with ht
    · exact le_top
    · exact (h t (lt_of_not_ge ht)).le

theorem ind_top_aux [FlagTheory.{1}] : (ind (⊤ : Obj X) : X) = anchor 1 :=
  cut_ext_aux fun t => by
    rw [cut_ind, cut_anchor_aux]
    by_cases h0 : t ≤ 0
    · simp [h0, h0.trans zero_le_one]
    · by_cases h1 : t ≤ 1 <;> simp [h0, h1]

theorem ind_bot_aux [FlagTheory.{1}] : (ind (⊥ : Obj X) : X) = 0 :=
  cut_ext_aux fun t => by
    rw [cut_ind, cut_zero]
    by_cases h0 : t ≤ 0
    · simp [h0]
    · by_cases h1 : t ≤ 1 <;> simp [h0, h1]

end FlagsAux

/-! ## 2. `Levels` Grid Helpers on `ShaAvImpossibleV1.Levels` -/

namespace LevelsC

def lo (g : Levels) : ℝ := g.val 0
def hi (g : Levels) : ℝ := g.val (.last _)
def jump (g : Levels) (i : Fin g.n) : ℝ := g.val i.succ - g.val i.castSucc

theorem lo_le (g : Levels) (i : Fin (g.n + 1)) : lo g ≤ g.val i :=
  g.strictMono.monotone (Fin.zero_le i)

theorem le_hi (g : Levels) (i : Fin (g.n + 1)) : g.val i ≤ hi g :=
  g.strictMono.monotone (Fin.le_last i)

theorem lo_le_hi (g : Levels) : lo g ≤ hi g := lo_le g (.last _)

theorem lt_succ (g : Levels) (i : Fin g.n) : g.val i.castSucc < g.val i.succ :=
  g.strictMono Fin.castSucc_lt_succ

theorem jump_pos (g : Levels) (i : Fin g.n) : 0 < jump g i :=
  sub_pos.mpr (lt_succ g i)

def mesh (g : Levels) : ℝ := sSup (insert 0 (range (jump g)))

theorem mesh_nonneg (g : Levels) : 0 ≤ mesh g :=
  le_csSup ((finite_range (jump g)).insert 0).bddAbove (mem_insert _ _)

theorem jump_le_mesh (g : Levels) (i : Fin g.n) : jump g i ≤ mesh g :=
  le_csSup ((finite_range (jump g)).insert 0).bddAbove (Or.inr (mem_range_self i))

theorem mesh_le (g : Levels) {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, jump g i ≤ r) : mesh g ≤ r := by
  apply csSup_le (insert_nonempty _ _)
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact hr
  · exact h i

def uniform (n : ℕ) (x ε : ℝ) (hε : 0 < ε) : Levels where
  n := n
  val i := x + (i.val : ℝ) * ε
  strictMono _ _ h := by
    have hlt : (↑_ : ℝ) < ↑_ := Nat.cast_lt.mpr h
    linarith [mul_lt_mul_of_pos_right hlt hε]

theorem uniform_lo (n : ℕ) (x ε : ℝ) (hε : 0 < ε) : lo (uniform n x ε hε) = x := by
  simp [lo, uniform]

theorem uniform_hi (n : ℕ) (x ε : ℝ) (hε : 0 < ε) :
    hi (uniform n x ε hε) = x + (n : ℝ) * ε := rfl

theorem uniform_jump (n : ℕ) (x ε : ℝ) (hε : 0 < ε) (i : Fin n) :
    jump (uniform n x ε hε) i = ε := by
  simp only [jump, uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

def translated (g : Levels) (a : ℝ) : Levels where
  n := g.n
  val i := g.val i + a
  strictMono _ _ h := by linarith [g.strictMono h]

def dilated (g : Levels) {a : ℝ} (ha : 0 < a) : Levels where
  n := g.n
  val i := g.val i * a
  strictMono _ _ h := mul_lt_mul_of_pos_right (g.strictMono h) ha

def StrongSupports [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) : Prop :=
  ∀ ⦃s t : ℝ⦄, (∀ i, s ≤ g.val i ↔ t ≤ g.val i) → cut x s = cut x t

theorem exists_gap (g : Levels) {t : ℝ} (h0 : lo g < t) (h1 : t ≤ hi g) :
    ∃ i : Fin g.n, g.val i.castSucc < t ∧ t ≤ g.val i.succ := by
  let S : Finset (Fin (g.n + 1)) := Finset.univ.filter (fun j => t ≤ g.val j)
  have hne : S.Nonempty := ⟨.last _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
  let j := S.min' hne
  have hj : t ≤ g.val j := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  have hmin_le : ∀ k : Fin (g.n + 1), t ≤ g.val k → j ≤ k :=
    fun k hk => Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  cases hj_eq : j using Fin.cases with
  | zero =>
    rw [hj_eq] at hj
    exact absurd hj (not_le.mpr h0)
  | succ i =>
    rw [hj_eq] at hj hmin_le
    refine ⟨i, ?_, hj⟩
    by_contra hle
    have hmin : i.succ ≤ i.castSucc := hmin_le i.castSucc (not_lt.mp hle)
    exact (not_le_of_gt Fin.castSucc_lt_succ) hmin

theorem cases_grid (g : Levels) {P : ℝ → Prop} (t : ℝ)
    (hlo : ∀ {s}, s ≤ lo g → P s)
    (hhi : ∀ {s}, hi g < s → P s)
    (hgap : ∀ {s} (i : Fin g.n), g.val i.castSucc < s → s ≤ g.val i.succ → P s) : P t := by
  rcases le_or_gt t (lo g) with h | h
  · exact hlo h
  rcases lt_or_ge (hi g) t with k | k
  · exact hhi k
  obtain ⟨i, u, v⟩ := exists_gap g h k
  exact hgap i u v

theorem succ_le (g : Levels) {i : Fin g.n} {j : Fin (g.n + 1)}
    (h : g.val i.castSucc < g.val j) : g.val i.succ ≤ g.val j :=
  g.strictMono.monotone (g.strictMono.lt_iff_lt.mp h)

theorem StrongSupports.gap [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x : X}
    (h : StrongSupports g x) (i : Fin g.n) {t : ℝ}
    (hl : g.val i.castSucc < t) (hr : t ≤ g.val i.succ) :
    cut x t = cut x (g.val i.succ) :=
  h fun _ => ⟨fun k => succ_le g (hl.trans_le k), hr.trans⟩

theorem StrongSupports.lo_eq [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x : X}
    (h : StrongSupports g x) {t : ℝ} (ht : t ≤ lo g) : cut x t = ⊤ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_le_atBot (lo g)).mono fun _ hs =>
        h fun i => iff_of_true (ht.trans (lo_le g i)) (hs.trans (lo_le g i))))
    (CutTheory.tendsto_cut_bot x)

theorem StrongSupports.hi_eq [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x : X}
    (h : StrongSupports g x) {t : ℝ} (ht : hi g < t) : cut x t = ⊥ :=
  tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      ((eventually_gt_atTop (hi g)).mono fun _ hs =>
        h fun i => iff_of_false (not_le.mpr ((le_hi g i).trans_lt ht))
          (not_le.mpr ((le_hi g i).trans_lt hs))))
    (CutTheory.tendsto_cut_top x)

theorem StrongSupports.cap [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x : X}
    (h : StrongSupports g x) : InCap (lo g) (hi g) x :=
  ⟨(anchor_le_iff_aux _ _).mpr (h.lo_eq le_rfl), (le_anchor_iff_aux _ _).mpr (fun _ => h.hi_eq)⟩

theorem StrongSupports.mono [FlagTheory.{1}] {X : Type 1} [Flags X] {g h : Levels} {x : X}
    (hx : StrongSupports g x) (hsub : range g.val ⊆ range h.val) : StrongSupports h x :=
  fun _ _ he => hx fun i => by obtain ⟨j, hj⟩ := hsub (mem_range_self i); rw [← hj]; exact he j

theorem StrongSupports.translated [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x : X}
    (hx : StrongSupports g x) (a : ℝ) : StrongSupports (translated g a) (shift x a) := by
  intro _ _ h
  rw [cut_shift, cut_shift]
  exact hx fun i => by
    have := h i
    change _ ≤ g.val i + a ↔ _ ≤ g.val i + a at this
    exact (sub_le_iff_le_add.trans (this.trans sub_le_iff_le_add.symm))

theorem StrongSupports.dilated [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x : X}
    (hx : StrongSupports g x) {a : ℝ} (ha : 0 < a) : StrongSupports (dilated g ha) (dil a x) := by
  intro _ _ h
  rw [cut_dil ha, cut_dil ha]
  exact hx fun i => by
    have := h i
    change _ ≤ g.val i * a ↔ _ ≤ g.val i * a at this
    exact ((div_le_iff₀ ha).trans (this.trans (div_le_iff₀ ha).symm))

theorem StrongSupports.sup [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x y : X}
    (hx : StrongSupports g x) (hy : StrongSupports g y) : StrongSupports g (x ⊔ y) := by
  intro _ _ h
  rw [CutTheory.cut_sup, CutTheory.cut_sup, hx h, hy h]

theorem StrongSupports.inf [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels} {x y : X}
    (hx : StrongSupports g x) (hy : StrongSupports g y) : StrongSupports g (x ⊓ y) := by
  intro _ _ h
  rw [CutTheory.cut_inf, CutTheory.cut_inf, hx h, hy h]

theorem strongSupports_zero [FlagTheory.{1}] {X : Type 1} [Flags X] {g : Levels}
    (hg : (0 : ℝ) ∈ range g.val) : StrongSupports g (0 : X) := by
  intro _ _ h
  obtain ⟨i, hi⟩ := hg
  simp only [cut_zero, ← hi, h i]

def extend {L : Type*} [CompleteLattice L] (g : Levels) (a : Fin g.n → L) (t : ℝ) : L :=
  ⨆ (i : Fin (g.n + 1)) (_ : t ≤ g.val i), i.cases ⊤ a

theorem extend_anti {L : Type*} [CompleteLattice L] (g : Levels) (a : Fin g.n → L) :
    Antitone (extend g a) :=
  fun _ _ hst => iSup₂_le fun i hi => le_iSup₂_of_le i (hst.trans hi) le_rfl

theorem extend_eq_congr {L : Type*} [CompleteLattice L] (g : Levels) (a : Fin g.n → L)
    {s t : ℝ} (h : ∀ i, s ≤ g.val i ↔ t ≤ g.val i) : extend g a s = extend g a t := by
  unfold extend
  exact iSup_congr fun i => iSup_congr_Prop (h i) (fun _ => rfl)

theorem extend_lo {L : Type*} [CompleteLattice L] (g : Levels) (a : Fin g.n → L)
    {t : ℝ} (ht : t ≤ lo g) : extend g a t = ⊤ :=
  eq_top_iff.mpr (le_iSup₂_of_le 0 ht le_rfl)

theorem extend_hi {L : Type*} [CompleteLattice L] (g : Levels) (a : Fin g.n → L)
    {t : ℝ} (ht : hi g < t) : extend g a t = ⊥ :=
  eq_bot_iff.mpr (iSup₂_le fun i hi =>
    absurd ((le_hi g i).trans_lt ht) (not_lt.mpr hi))

theorem extend_gap {L : Type*} [CompleteLattice L] (g : Levels) (a : Fin g.n → L)
    (ha : Antitone a) (i : Fin g.n) {t : ℝ}
    (hl : g.val i.castSucc < t) (hr : t ≤ g.val i.succ) :
    extend g a t = a i := by
  refine le_antisymm ?_ (le_iSup₂_of_le i.succ hr le_rfl)
  refine iSup₂_le fun j hj => ?_
  have hlt : i.castSucc < j := g.strictMono.lt_iff_lt.mp (hl.trans_le hj)
  cases j using Fin.cases with
  | zero => exact absurd hlt (not_lt.mpr (Fin.zero_le _))
  | succ k => exact ha (Nat.lt_succ_iff.mp hlt)

theorem eventually_left (g : Levels) (t : ℝ) :
    ∀ᶠ s in 𝓝[≤] t, (∀ i, s ≤ g.val i ↔ t ≤ g.val i) := by
  refine eventually_all.mpr fun i => ?_
  rcases le_or_gt t (g.val i) with h | h
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact iff_of_true (hs.trans h) h
  · filter_upwards [Ioc_mem_nhdsLE h] with s hs
    exact iff_of_false hs.1.not_ge h.not_ge

def flag [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (a : Fin g.n → Obj X) : X :=
  assemble X (extend g a)

def sample [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) : Fin g.n → Obj X :=
  fun i => cut x (g.val i.succ)

theorem sample_anti [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) :
    Antitone (sample g x) :=
  fun _ _ h => (isFil_cut x).anti (g.strictMono.monotone (Fin.succ_le_succ_iff.mpr h))

def round [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) : X :=
  flag g (sample g x)

theorem cut_flag_eq [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (a : Fin g.n → Obj X) :
    cut (flag g a) = extend g a :=
  cut_assemble_aux (CutTheory.isFil_bounded _ (extend_anti g a)
    (fun t => tendsto_const_nhds.congr'
      ((eventually_left g t).mono fun _ h => (extend_eq_congr g a h).symm))
    (lo g) (hi g) (fun _ => extend_lo g a) (fun _ => extend_hi g a))

theorem strongSupports_flag [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels)
    (a : Fin g.n → Obj X) : StrongSupports g (flag g a) :=
  fun _ _ h => by rw [cut_flag_eq, extend_eq_congr g a h]

theorem strongSupports_round [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) :
    StrongSupports g (round g x) :=
  strongSupports_flag g _

theorem cut_round_eq [FlagTheory.{1}] {X : Type 1} [Flags X] (g : Levels) (x : X) (i : Fin g.n) :
    cut (round g x) (g.val i.succ) = cut x (g.val i.succ) := by
  rw [round, cut_flag_eq, extend_gap g _ (sample_anti g x) i (lt_succ g i) le_rfl]
  rfl

theorem exists_range {S : Set ℝ} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ g : Levels, range g.val = S := by
  let F := hS.toFinset
  have hcard : 0 < F.card := (hS.toFinset_nonempty.mpr hne).card_pos
  let n := F.card - 1
  have hn : n + 1 = F.card := Nat.sub_add_cancel hcard
  let e : Fin (n + 1) ≃o F := F.orderIsoOfFin hn.symm
  refine ⟨⟨n, fun i => (e i).val, fun _ _ h => e.strictMono h⟩, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact hS.mem_toFinset.mp (e i).property
  · intro hx; exact ⟨e.symm ⟨x, hS.mem_toFinset.mpr hx⟩, by simp⟩

theorem exists_common_refinement (g g' : Levels) :
    ∃ h : Levels, range g.val ⊆ range h.val ∧ range g'.val ⊆ range h.val := by
  obtain ⟨h, hh⟩ := exists_range ((finite_range g.val).union (finite_range g'.val))
    ((range_nonempty g.val).inl)
  exact ⟨h, hh ▸ subset_union_left, hh ▸ subset_union_right⟩

/-! ### Exact Layer Integral & Pairing Formula on a Grid -/

private theorem integrableOn_Ioc_const (a b c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Ioc a b) volume :=
  integrableOn_const (hs := measure_Ioc_lt_top.ne)

private theorem integrableOn_grid_Ioc (k : ℕ) (v : Fin (k + 1) → ℝ) (hv : StrictMono v)
    (h : ℝ → ℝ) (c : Fin k → ℝ)
    (hgap : ∀ i : Fin k, ∀ t ∈ Ioc (v i.castSucc) (v i.succ), h t = c i) :
    IntegrableOn h (Ioc (v 0) (v (.last k))) volume := by
  induction k with
  | zero =>
    change IntegrableOn h (Ioc (v 0) (v 0)) volume
    simp
  | succ m ih =>
    have hsplit : Ioc (v 0) (v (.last (m + 1))) =
        Ioc (v 0) (v (Fin.castSucc (.last m))) ∪
          Ioc (v (Fin.castSucc (.last m))) (v (.last (m + 1))) :=
      (Ioc_union_Ioc_eq_Ioc (hv.monotone (Fin.zero_le _))
        (hv.monotone (Fin.le_last _))).symm
    have h1 := ih (fun j => v j.castSucc) (fun _ _ hab => hv hab) (fun i => c i.castSucc)
      (fun i t ht => hgap i.castSucc t ht)
    have h2 : IntegrableOn h (Ioc (v (Fin.castSucc (.last m))) (v (.last (m + 1)))) volume :=
      (integrableOn_Ioc_const _ _ (c (.last m))).congr_fun
        (fun t ht => (hgap (.last m) t ht).symm) measurableSet_Ioc
    rw [hsplit]
    exact h1.union h2

private theorem setIntegral_Ioc_grid_step (k : ℕ) (v : Fin (k + 1) → ℝ) (hv : StrictMono v)
    (h : ℝ → ℝ) (c : Fin k → ℝ)
    (hgap : ∀ i : Fin k, ∀ t ∈ Ioc (v i.castSucc) (v i.succ), h t = c i) :
    (∫ t in Ioc (v 0) (v (.last k)), h t) = ∑ i : Fin k, (v i.succ - v i.castSucc) * c i := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Ioc (v 0) (v (.last (m + 1))) =
        Ioc (v 0) (v (Fin.castSucc (.last m))) ∪
          Ioc (v (Fin.castSucc (.last m))) (v (.last (m + 1))) :=
      (Ioc_union_Ioc_eq_Ioc (hv.monotone (Fin.zero_le _))
        (hv.monotone (Fin.le_last _))).symm
    have hdisj : Disjoint (Ioc (v 0) (v (Fin.castSucc (.last m))))
        (Ioc (v (Fin.castSucc (.last m))) (v (.last (m + 1)))) :=
      Ioc_disjoint_Ioc_of_le le_rfl
    have hint1 := integrableOn_grid_Ioc m (fun j => v j.castSucc) (fun _ _ hab => hv hab)
      h (fun i => c i.castSucc) (fun i t ht => hgap i.castSucc t ht)
    have hint2 : IntegrableOn h (Ioc (v (Fin.castSucc (.last m))) (v (.last (m + 1)))) volume :=
      (integrableOn_Ioc_const _ _ (c (.last m))).congr_fun
        (fun t ht => (hgap (.last m) t ht).symm) measurableSet_Ioc
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hrec := ih (fun j => v j.castSucc) (fun _ _ hab => hv hab) (fun i => c i.castSucc)
      (fun i t ht => hgap i.castSucc t ht)
    rw [Fin.sum_univ_castSucc]
    have hrec' : (∫ t in Ioc (v 0) (v (Fin.last m).castSucc), h t) =
        ∑ i : Fin m, (v i.castSucc.succ - v i.castSucc.castSucc) * c i.castSucc := by
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using hrec
    rw [← hrec']
    congr 1
    rw [show Fin.last (m + 1) = (Fin.last m).succ from rfl]
    rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => hgap (.last m) t ht)]
    simp [Real.volume_Ioc, (hv.monotone (Fin.le_last _))]

theorem spread_eq [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {x : X} (hx : StrongSupports g x) (f : Obj X → ℝ) (hf : f ⊥ = 0) :
    (∫ t, layer f x t) = lo g * f ⊤ + ∑ i : Fin g.n, jump g i * f (cut x (g.val i.succ)) := by
  let a := min (lo g) 0
  let b := max (hi g) 0
  have ha_le_lo : a ≤ lo g := min_le_left _ _
  have hi_le_b : hi g ≤ b := le_max_left _ _
  have ha0 : a ≤ 0 := min_le_right _ _
  have h0b : (0 : ℝ) ≤ b := le_max_right _ _
  have hzero : ∀ t, t ∉ Ioc a b → layer f x t = 0 := by
    intro t ht
    by_cases h0 : t ≤ a
    · simp [layer, h0.trans ha0, hx.lo_eq (h0.trans ha_le_lo)]
    · push_neg at h0
      have h1 : b < t := lt_of_not_ge fun hle => ht ⟨h0, hle⟩
      simp [layer, (h0b.trans_lt h1).not_ge, hx.hi_eq (hi_le_b.trans_lt h1), hf]
  have h1 : IntegrableOn (fun t => f (cut x t)) (Ioc a (lo g)) volume :=
    (integrableOn_Ioc_const _ _ (f ⊤)).congr_fun
      (fun t ht => by simp [hx.lo_eq ht.2]) measurableSet_Ioc
  have h2 : IntegrableOn (fun t => f (cut x t)) (Ioc (lo g) (hi g)) volume :=
    integrableOn_grid_Ioc g.n g.val g.strictMono (fun t => f (cut x t))
      (fun i => f (cut x (g.val i.succ))) (fun i t ht => congrArg f (hx.gap i ht.1 ht.2))
  have h3 : IntegrableOn (fun t => f (cut x t)) (Ioc (hi g) b) volume :=
    (integrableOn_Ioc_const _ _ 0).congr_fun
      (fun t ht => by simp [hx.hi_eq ht.1, hf]) measurableSet_Ioc
  have hint_cut : IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume := by
    have u1 := h1.union h2
    rw [Ioc_union_Ioc_eq_Ioc ha_le_lo (lo_le_hi g)] at u1
    have u2 := u1.union h3
    rwa [Ioc_union_Ioc_eq_Ioc (ha_le_lo.trans (lo_le_hi g)) hi_le_b] at u2
  have hint_i1 : IntegrableOn (fun t : ℝ => if t ≤ 0 then f ⊤ else 0) (Ioc a 0) volume :=
    (integrableOn_Ioc_const _ _ (f ⊤)).congr_fun (fun t ht => (ite_eq_left ht.2).symm) measurableSet_Ioc
  have hint_i2 : IntegrableOn (fun t : ℝ => if t ≤ 0 then f ⊤ else 0) (Ioc 0 b) volume :=
    (integrableOn_Ioc_const _ _ 0).congr_fun (fun t ht => (ite_eq_right ht.1.not_ge).symm) measurableSet_Ioc
  have hint_ind : IntegrableOn (fun t : ℝ => if t ≤ 0 then f ⊤ else 0) (Ioc a b) volume := by
    have u := hint_i1.union hint_i2
    rwa [Ioc_union_Ioc_eq_Ioc ha0 h0b] at u
  rw [(setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm]
  have hsub : (∫ t in Ioc a b, layer f x t) =
      (∫ t in Ioc a b, f (cut x t)) - ∫ t in Ioc a b, (if t ≤ 0 then f ⊤ else 0) :=
    integral_sub hint_cut hint_ind
  have hind_val : (∫ t in Ioc a b, (if t ≤ 0 then f ⊤ else 0)) = -a * f ⊤ := by
    rw [(Ioc_union_Ioc_eq_Ioc ha0 h0b).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint_i1 hint_i2,
      setIntegral_congr_fun measurableSet_Ioc (fun t ht => ite_eq_left ht.2),
      setIntegral_congr_fun measurableSet_Ioc (fun t ht => ite_eq_right ht.1.not_ge)]
    simp [Real.volume_Ioc, ha0]
  have hcut_val : (∫ t in Ioc a b, f (cut x t)) =
      (lo g - a) * f ⊤ + ∑ i : Fin g.n, jump g i * f (cut x (g.val i.succ)) := by
    have h_lo : (∫ t in Ioc a (lo g), f (cut x t)) = (lo g - a) * f ⊤ := by
      rw [setIntegral_congr_fun measurableSet_Ioc (fun t ht => congrArg f (hx.lo_eq ht.2))]
      simp [Real.volume_Ioc, ha_le_lo]
    have h_hi : (∫ t in Ioc (hi g) b, f (cut x t)) = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0 : ℝ)) (fun t ht => by simp [hx.hi_eq ht.1, hf])]
      simp
    have h_mid : (∫ t in Ioc (lo g) (hi g), f (cut x t)) =
        ∑ i : Fin g.n, jump g i * f (cut x (g.val i.succ)) :=
      setIntegral_Ioc_grid_step g.n g.val g.strictMono (fun t => f (cut x t))
        (fun i => f (cut x (g.val i.succ))) (fun i t ht => congrArg f (hx.gap i ht.1 ht.2))
    rw [(Ioc_union_Ioc_eq_Ioc ha_le_lo ((lo_le_hi g).trans hi_le_b)).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h1
        (by rw [(Ioc_union_Ioc_eq_Ioc (lo_le_hi g) hi_le_b).symm]; exact h2.union h3),
      (Ioc_union_Ioc_eq_Ioc (lo_le_hi g) hi_le_b).symm,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc h2 h3,
      h_lo, h_mid, h_hi, add_zero]
  rw [hsub, hcut_val, hind_val]
  ring

theorem StrongSupports.pair_eq [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {x : X} (hx : StrongSupports g x) (y : X) :
    pair x y = lo g * len y + ∑ i : Fin g.n, jump g i * pair (ind (cut x (g.val i.succ))) y := by
  have hpair_zero : pair (0 : X) y = 0 := by
    have h0 := pair_anchor_left (0 : ℝ) y
    change pair (shift (0 : X) 0) y = 0 * len y at h0
    simpa [shift_zero] using h0
  rw [← ScoreTheory.integral_layer_pair x y, spread_eq hx _ (by simp [ind_bot_aux, hpair_zero])]
  simp [ind_top_aux, pair_anchor_left]

theorem StrongSupports.pair_ind_eq [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {x : X} (hx : StrongSupports g x) (a : Obj X) :
    pair x (ind a) = lo g * len a + ∑ i : Fin g.n, jump g i * len (cut x (g.val i.succ) ⊓ a) := by
  simp only [hx.pair_eq, CutTheory.len_ind, CutTheory.pair_ind]

theorem StrongSupports.len_eq [FlagTheory.{1}] {X : Type 1} [Flags X]
    {g : Levels} {x : X} (hx : StrongSupports g x) :
    len x = lo g * rate X + ∑ i : Fin g.n, jump g i * len (cut x (g.val i.succ)) := by
  have h := hx.pair_ind_eq ⊤
  rw [ind_top_aux, pair_anchor, one_mul, len_top, CutTheory.total_obj] at h
  simpa only [inf_top_eq] using h

end LevelsC

/-! ## 3. `CutMatch`, `Step`, and `Lim` -/

structure CutMatch {ι : Type*} (l : Filter ι) (X : ι → Type 1) (Y : Type 1)
    [∀ i, Flags (X i)] [Flags Y] where
  Rel : ((i : ι) → Obj (X i)) → Obj Y → Prop
  bot : Rel (fun _ => ⊥) ⊥
  top : Rel (fun _ => ⊤) ⊤
  sup {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊔ B i) (a ⊔ b)
  inf {A a B b} : Rel A a → Rel B b → Rel (fun i => A i ⊓ B i) (a ⊓ b)
  trace {A a} : Rel A a → Tendsto (fun i => len (A i)) l (𝓝 (len a))

namespace CutMatch

variable {ι : Type*} {l : Filter ι} {X : ι → Type 1} {Y : Type 1}
  [FlagTheory.{1}] [∀ i, Flags (X i)] [Flags Y] (M : CutMatch l X Y)

include M in
theorem tendsto_rate : Tendsto (fun i => rate (X i)) l (𝓝 (rate Y)) := by
  simp_rw [← CutTheory.total_obj]
  exact M.trace M.top

theorem le [l.NeBot] {A a B b} (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i ≤ B i) : a ≤ b :=
  inf_eq_left.mp (eq_of_len_eq inf_le_left <|
    tendsto_nhds_unique ((M.trace (M.inf h k)).congr
      (fun i => congrArg len (inf_eq_left.mpr (u i)))) (M.trace h))

theorem eq [l.NeBot] {A a B b} (h : M.Rel A a) (k : M.Rel B b) (u : ∀ i, A i = B i) : a = b :=
  le_antisymm (M.le h k (fun i => (u i).le)) (M.le k h (fun i => (u i).ge))

structure Step (x : ∀ i, X i) (a : Y) : Prop where
  match_cut (t : ℝ) : M.Rel (fun i => cut (x i) t) (cut a t)
  grid : ∃ g : Levels, (∀ i, LevelsC.StrongSupports g (x i)) ∧ LevelsC.StrongSupports g a

def Lim (x : ∀ i, X i) (a : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y b, M.Step y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε

theorem step_zero : M.Step (fun _ => 0) 0 where
  match_cut t := by
    rcases le_or_gt t 0 with h | h
    · simp only [cut_zero, ite_eq_left h]; exact M.top
    · simp only [cut_zero, ite_eq_right h.not_ge]; exact M.bot
  grid := by
    obtain ⟨g, hg⟩ := LevelsC.exists_range (finite_singleton (0 : ℝ)) (singleton_nonempty _)
    have hz : (0 : ℝ) ∈ range g.val := hg ▸ mem_singleton _
    exact ⟨g, fun _ => LevelsC.strongSupports_zero hz, LevelsC.strongSupports_zero hz⟩

theorem step_round {x : ∀ i, X i} {a : Y} (g : Levels)
    (h : ∀ j : Fin g.n, M.Rel (fun i => cut (x i) (g.val j.succ)) (cut a (g.val j.succ))) :
    M.Step (fun i => LevelsC.round g (x i)) (LevelsC.round g a) where
  match_cut t := by
    cases t using LevelsC.cases_grid g with
    | hlo ht =>
      simp only [(LevelsC.strongSupports_round g _).lo_eq ht]
      exact M.top
    | hhi ht =>
      simp only [(LevelsC.strongSupports_round g _).hi_eq ht]
      exact M.bot
    | hgap i hl hr =>
      simp only [(LevelsC.strongSupports_round g _).gap i hl hr, LevelsC.cut_round_eq]
      exact h i
  grid := ⟨g, fun i => LevelsC.strongSupports_round g _, LevelsC.strongSupports_round g _⟩

variable {M} {x y : ∀ i, X i} {a b : Y}

namespace Step

theorem shift (h : M.Step x a) (t : ℝ) :
    M.Step (fun i => AR.shift (x i) t) (AR.shift a t) where
  match_cut _ := by simp only [cut_shift]; exact h.match_cut _
  grid := let ⟨_, hx, ha⟩ := h.grid; ⟨_, fun i => (hx i).translated t, ha.translated t⟩

theorem dil (h : M.Step x a) {t : ℝ} (ht : 0 < t) :
    M.Step (fun i => AR.dil t (x i)) (AR.dil t a) where
  match_cut _ := by simp only [cut_dil ht]; exact h.match_cut _
  grid := let ⟨_, hx, ha⟩ := h.grid; ⟨_, fun i => (hx i).dilated ht, ha.dilated ht⟩

theorem sup (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊔ y i) (a ⊔ b) where
  match_cut _ := by simp only [CutTheory.cut_sup]; exact M.sup (h.match_cut _) (k.match_cut _)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨_, u, v⟩ := LevelsC.exists_common_refinement gx gy
    exact ⟨_, fun i => ((hx i).mono u).sup ((hy i).mono v), (ha.mono u).sup (hb.mono v)⟩

theorem inf (h : M.Step x a) (k : M.Step y b) :
    M.Step (fun i => x i ⊓ y i) (a ⊓ b) where
  match_cut _ := by simp only [CutTheory.cut_inf]; exact M.inf (h.match_cut _) (k.match_cut _)
  grid := by
    obtain ⟨gx, hx, ha⟩ := h.grid
    obtain ⟨gy, hy, hb⟩ := k.grid
    obtain ⟨_, u, v⟩ := LevelsC.exists_common_refinement gx gy
    exact ⟨_, fun i => ((hx i).mono u).inf ((hy i).mono v), (ha.mono u).inf (hb.mono v)⟩

theorem trace (h : M.Step x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.len_eq, (hx _).len_eq]
  exact (M.tendsto_rate.const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (h.match_cut _)).const_mul _

theorem tendsto_pair_ind (h : M.Step x a) {B : ∀ i, Obj (X i)} {b' : Obj Y} (k : M.Rel B b') :
    Tendsto (fun i => pair (x i) (ind (B i))) l (𝓝 (pair a (ind b'))) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  simp only [ha.pair_ind_eq, (hx _).pair_ind_eq]
  exact ((M.trace k).const_mul _).add <| tendsto_finsetSum _ fun _ _ =>
    (M.trace (M.inf (h.match_cut _) k)).const_mul _

theorem tendsto_pair (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  obtain ⟨g, hx, ha⟩ := h.grid
  have h1 : ∀ i, pair (x i) (y i) = LevelsC.lo g * len (y i) +
      ∑ j : Fin g.n, LevelsC.jump g j * pair (y i) (ind (cut (x i) (g.val j.succ))) := fun i => by
    rw [(hx i).pair_eq (y i)]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [AR.pair_comm]
  have h2 : pair a b = LevelsC.lo g * len b +
      ∑ j : Fin g.n, LevelsC.jump g j * pair b (ind (cut a (g.val j.succ))) := by
    rw [ha.pair_eq b]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [AR.pair_comm]
  simp_rw [h1, h2]
  exact (k.trace.const_mul _).add <| tendsto_finsetSum _ fun j _ =>
    (k.tendsto_pair_ind (h.match_cut (g.val j.succ))).const_mul _

theorem tendsto_dist (h : M.Step x a) (k : M.Step y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  have t := (((h.tendsto_pair h).add (k.tendsto_pair k)).sub
    ((h.tendsto_pair k).const_mul 2)).sqrt
  have heq : ∀ {Z : Type 1} [Flags Z] (u v : Z),
      √(pair u u + pair v v - 2 * pair u v) = dist u v := fun u v => by
    rw [pair_self, pair_self]
    have hd : dist u v ^ 2 = size u ^ 2 + size v ^ 2 - 2 * pair u v := by
      unfold pair; ring
    rw [← hd, Real.sqrt_sq dist_nonneg]
  simpa only [heq] using t

theorem lim (h : M.Step x a) : M.Lim x a :=
  fun _ he => ⟨_, _, h, fun _ => (dist_self _).trans_lt he, (dist_self _).trans_lt he⟩

end Step

theorem lim_zero : M.Lim (fun _ => 0) 0 := M.step_zero.lim

theorem lim_of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ y b, M.Lim y b ∧ (∀ i, dist (y i) (x i) < ε) ∧ dist b a < ε) :
    M.Lim x a := by
  intro ε hε
  obtain ⟨y, b, r, dy, db⟩ := h _ (half_pos hε)
  obtain ⟨z, c, k, dz, dc⟩ := r _ (half_pos hε)
  refine ⟨_, _, k, fun i => ?_, ?_⟩
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add (dz i) (dy i)).trans_eq (add_halves ε))
  · exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add dc db).trans_eq (add_halves ε))

namespace Lim

theorem shift (h : M.Lim x a) (t : ℝ) : M.Lim (fun i => AR.shift (x i) t) (AR.shift a t) := by
  intro ε he
  obtain ⟨_, _, k, u, v⟩ := h ε he
  exact ⟨_, _, k.shift t, fun i => (dist_shift ..).trans_lt (u i), (dist_shift ..).trans_lt v⟩

theorem dil (h : M.Lim x a) (t : ℝ) : M.Lim (fun i => AR.dil t (x i)) (AR.dil t a) := by
  rcases le_or_gt t 0 with ht | ht
  · simp only [dil_nonpos ht]
    exact M.lim_zero
  intro ε he
  obtain ⟨_, _, k, u, v⟩ := h _ (div_pos he ht)
  exact ⟨_, _, k.dil ht,
    fun i => (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp (u i)),
    (dist_dil ht.le ..).trans_lt ((lt_div_iff₀' ht).mp v)⟩

theorem sup (h : M.Lim x a) (k : M.Lim y b) : M.Lim (fun i => x i ⊔ y i) (a ⊔ b) := by
  intro ε he
  obtain ⟨_, _, u, p, q⟩ := h _ (half_pos he)
  obtain ⟨_, _, v, r, s⟩ := k _ (half_pos he)
  exact ⟨_, _, u.sup v,
    fun i => (dist_sup_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_sup_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

theorem inf (h : M.Lim x a) (k : M.Lim y b) : M.Lim (fun i => x i ⊓ y i) (a ⊓ b) := by
  intro ε he
  obtain ⟨_, _, u, p, q⟩ := h _ (half_pos he)
  obtain ⟨_, _, v, r, s⟩ := k _ (half_pos he)
  exact ⟨_, _, u.inf v,
    fun i => (dist_inf_le ..).trans_lt ((add_lt_add (p i) (r i)).trans_eq (add_halves ε)),
    (dist_inf_le ..).trans_lt ((add_lt_add q s).trans_eq (add_halves ε))⟩

theorem tendsto_dist (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => dist (x i) (y i)) l (𝓝 (dist a b)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have e : 0 < ε / 5 := by positivity
  obtain ⟨x', a', u, p, q⟩ := h _ e
  obtain ⟨y', b', v, r, s⟩ := k _ e
  filter_upwards [Metric.tendsto_nhds.mp (u.tendsto_dist v) _ e] with i hi
  apply (dist_triangle4 _ _ _ _).trans_lt
  exact (add_lt_add (add_lt_add
    ((dist_comm ..).trans_lt ((dist_dist_dist_le ..).trans_lt (add_lt_add (p i) (r i)))) hi)
    ((dist_dist_dist_le ..).trans_lt (add_lt_add q s))).trans_eq (by ring)

theorem tendsto_size (h : M.Lim x a) : Tendsto (fun i => size (x i)) l (𝓝 (size a)) :=
  h.tendsto_dist M.lim_zero

theorem tendsto_pair (h : M.Lim x a) (k : M.Lim y b) :
    Tendsto (fun i => pair (x i) (y i)) l (𝓝 (pair a b)) := by
  simp_rw [pair_eq]
  exact (((h.tendsto_size.pow 2).add (k.tendsto_size.pow 2)).sub ((h.tendsto_dist k).pow 2)).div_const _

theorem trace (h : M.Lim x a) : Tendsto (fun i => len (x i)) l (𝓝 (len a)) := by
  have k : M.Lim (fun _ => anchor 1) (anchor 1) := M.lim_zero.shift 1
  simpa only [pair_anchor, one_mul] using h.tendsto_pair k

end Lim

end CutMatch

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module CutMatchConcrete -/

/-! ### Begin original module CompactWhole -/
section

/-!
`ShaOpsV2MainAux.CompactWhole`:
Clean port of `upstreamport/{Fee,Boundary,Whole,PackLift,Limits,Budget,Compact}.lean`
directly onto `Conjectures.Bsd.ClosureShaOpsSweetspotV2` (`p643`).
Proves `compact_of_rebuild : LiftSizes hp M → CompactInput (requestedSites hp M)`.
Zero duplication of `RebuildTheoryFull` / `FeeNonneg`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section
namespace Conjectures.Bsd.ShaOpsV2MainAux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaAvTapeP457RegColors
open Filter Topology Stage Stage.Obj

variable {D : Script}

/-! ## 1. Fee & Bundle Modify Helpers -/

theorem fee_valid_ordinary {M : Menu} {s : Stamp} (hs : s ∈ M) :
    (Fee.ordinary s : Fee D).Valid M where
  mem := hs
  thinner h := by cases h

theorem fee_valid_mono {M M' : Menu} {f : Fee D} (h : f.Valid M) (hm : M ≤ M') :
    f.Valid M' where
  mem := hm h.mem
  thinner e i t he := ⟨hm (h.thinner e i t he).1, (h.thinner e i t he).2⟩

section BundleAux
variable {V : Type} {wt : V → ℝ} {W : WC wt} (A : W.Bundle)

theorem bundle_deg_modify (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v) (X : A.obj.Cut) :
    (A.modify L h).deg X =
      A.deg X + ↑(∑ᶠ v, wt v * (A.red v X).idx (L v) (A.base v)) := by
  have hf (M N : A.Bases) (e : ∀ᶠ v in cofinite, M v = N v) :
      Function.HasFiniteSupport (fun v => wt v * (A.red v X).idx (M v) (N v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      e.mono (fun v t => by rw [t, Tower.Sub.idx_self, mul_zero])
  unfold WC.Bundle.deg
  rw [add_assoc, ← WithBot.coe_add,
    ← finsum_add_distrib (hf _ _ A.coat.near) (hf _ _ h)]
  refine congrArg (_ + ·) (congrArg _ (finsum_congr fun v => ?_))
  rw [← mul_add, add_comm, Tower.Sub.idx_add]
  rfl

theorem bundle_deg_modify_le (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (hle : ∀ v, L v ≤ A.base v) (X : A.obj.Cut) : (A.modify L h).deg X ≤ A.deg X := by
  rw [bundle_deg_modify]
  apply add_le_of_nonpos_right
  rw [← WithBot.coe_zero, WithBot.coe_le_coe]
  have hf : Function.HasFiniteSupport (fun v => wt v * (A.red v X).idx (L v) (A.base v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      h.mono (fun v e => by rw [e, Tower.Sub.idx_self, mul_zero])
  rw [finsum_eq_sum_of_support_subset_of_finite _ (Set.Subset.refl _) hf]
  refine Finset.sum_nonpos fun v _ => ?_
  apply mul_nonpos_of_nonneg_of_nonpos (W.pos v).le
  exact ((A.red v X).idx_mono_left (hle v) _).trans_eq (Tower.Sub.idx_self ..)

theorem bundle_price_bot [W.Sound] : A.price ⊥ = 0 :=
  A.price_eq (by rw [WC.Sound.deg_bot, WithBot.coe_zero])

theorem bundle_price_modify_le (L : A.Bases) (h : ∀ᶠ v in cofinite, L v = A.base v)
    (hle : ∀ v, L v ≤ A.base v) (X : A.obj.Cut) : (A.modify L h).price X ≤ A.price X := by
  by_cases ha : A.Good X
  · have hb : (A.modify L h).Good X := A.good_modify.mpr ha
    have he := bundle_deg_modify_le A L h hle X
    rw [ha.price, hb.price] at he
    exact WithBot.coe_le_coe.mp he
  · have he := bundle_deg_modify_le A L h hle X
    have hz := not_ne_iff.mp (show ¬ A.deg X ≠ ⊥ from ha)
    unfold WC.Bundle.price
    rw [le_bot_iff.mp (he.trans_eq hz), hz]

end BundleAux

/-! ## 2. Boundary Lemmas on `FoldedSqFull` -/

private theorem rat_proj (A : Set D.Br) : scriptBopRat D (scriptProj D A) := by
  intro br
  unfold scriptProj
  split
  · exact op_rat_one
  · exact op_rat_zero

private theorem act_zero_bop {C : Stage} {V : C.Obj} (P : BAction D V) : P.act 0 = 0 := by
  have h : scriptBopRat D 0 := fun _ => op_rat_zero
  have e := P.act_add h h
  rw [add_zero] at e
  exact add_left_cancel (show P.act 0 + P.act 0 = P.act 0 + 0 from
    e.symm.trans (add_zero _).symm)

theorem branch_ext {C : Stage} {V : C.Obj} (P : BAction D V) (x : V)
    (h : ∀ br, P.pr {br} x = 0) : x = 0 := by
  classical
  letI : Fintype D.Br := Fintype.ofFinite _
  have killed (A : Finset D.Br) : P.pr (A : Set D.Br) x = 0 := by
    induction A using Finset.induction_on with
    | empty =>
      have e : scriptProj D (↑(∅ : Finset D.Br)) = 0 := by funext br; simp [scriptProj]
      unfold BAction.pr
      rw [e, act_zero_bop]
      rfl
    | @insert br A ha ih =>
      have e : scriptProj D (↑(insert br A)) =
          scriptProj D {br} + scriptProj D (A : Set D.Br) := by
        funext j
        by_cases he : j = br
        · subst j; simp [scriptProj, ha]
        · simp [scriptProj, he]
      unfold BAction.pr
      rw [e, P.act_add (rat_proj _) (rat_proj _), Hom.add_apply]
      exact (congrArg₂ (· + ·) (h br) ih).trans (zero_add _)
  have eq : scriptProj D (↑(Finset.univ : Finset D.Br)) = 1 := by funext j; simp [scriptProj]
  have k := killed Finset.univ
  unfold BAction.pr at k
  rw [eq, P.act_one] at k
  exact k

variable [TapeTheoryFull] (S : FoldedSqFull D)

theorem view_bot (s : S.menu) : S.view s ⊥ = ⊥ := by
  apply le_bot_iff.mp
  intro x hx
  apply Cut.mem_bot.mpr
  refine branch_ext (S.slot s).toBAction x fun br => ?_
  have bz : (S.slot s).branch br (S.view s ⊥) = ⊥ := by
    refine (eq_of_len_eq bot_le ?_).symm
    rw [S.tie.len_branch s br S.tie.bot, len_bot, len_bot, mul_zero]
  have mem : (S.slot s).pr {br} x ∈ (S.slot s).branch br (S.view s ⊥) :=
    Hom.mem_map.mpr ⟨x, hx, rfl⟩
  rw [bz] at mem
  exact Cut.mem_bot.mp mem

theorem deg_nil_fixed (X : S.tape.Cut) : S.tape.deg [] X = - S.tape.ht X := by
  simp only [TapeFull.deg, TapeFull.loss, show ∀ v, S.tape.lat [] v = 0 from fun _ => rfl,
    Tower.Sub.idx_self, mul_zero, finsum_zero, sub_zero]

theorem len_sol_nil (w : ℝ) : len (S.tape.sol [] w) = max w 0 := by
  rw [S.tape_valid.sol_nil]
  exact S.V_vol w

theorem opt_top_nil {w : ℝ} (hw : 0 ≤ w) : S.tape.Opt [] w ⊤ := by
  refine ⟨S.tape_valid.cheap_top.1, ?_⟩
  rw [deg_nil_fixed, S.tape_valid.cheap_top.2, neg_zero, zero_add,
    show len (⊤ : S.tape.Cut) = 1 from S.tape_valid.total_cut, mul_one, len_sol_nil, max_eq_left hw]

theorem opt_bot_nil : S.tape.Opt [] 0 ⊥ := by
  refine ⟨S.tape_valid.cheap_bot.1, ?_⟩
  rw [deg_nil_fixed, S.tape_valid.cheap_bot.2, neg_zero, zero_mul, zero_add, len_sol_nil, max_self]

theorem view_top (s : S.menu) : S.view s ⊤ = ⊤ := by
  have hp : 0 < s.val.width := mul_pos s.val.t_pos s.val.toBand.ell_pos
  have hh : S.tape.hn [] s.val.width = ⊤ := by
    apply top_le_iff.mp
    exact le_sSup (s := {X | (S.tape.delay []).Opt s.val.width X}) (opt_top_nil S hp.le)
  have ha : History.Active ([] : S.tape.Hist) := by intro m hm; cases hm
  have hg : History.On S.Good ([] : S.tape.Hist) := by intro m hm; cases hm
  have k := S.tie.ev_le (B := []) ha hg s s.val.width
  rw [hh, S.tape_valid.sol_nil] at k
  have he : (S.ev s s.val.width).map ⊤ = ⊤ := by
    apply eq_of_len_eq le_top
    rw [Hom.len_map_of_injective (S.inj s (w := s.val.width) le_rfl), len_top, len_top]
    show (S.V s.val.width).obj.vol = (S.slot s).obj.vol
    rw [S.V_vol, max_eq_left hp.le, S.slot_vol s]
  exact top_le_iff.mp (he.ge.trans k)

theorem ht_nonneg_fixed {X : S.tape.Cut} (h : S.tape.Small X) : 0 ≤ S.tape.ht X := by
  obtain ⟨c, hc⟩ := h
  have b : BddAbove (Set.range fun w : ℝ => w * len X - len (S.tape.sat X w)) :=
    ⟨c, by rintro _ ⟨w, rfl⟩; exact sub_le_iff_le_add'.mpr (hc w)⟩
  have v : len (S.tape.sat X 0) ≤ 0 :=
    (S.tape.sat X 0).len_le_vol.trans_eq ((S.V_vol _).trans (max_self _))
  exact (show 0 ≤ (0 : ℝ) * len X - len (S.tape.sat X 0) by
    rw [zero_mul, zero_sub]; exact neg_nonneg.mpr v).trans (le_ciSup b (0 : ℝ))

/-! ## 3. Whole Bin & Whole Pack over `p643.PackFull` -/

def wholeBinFixed : BinFull S where
  H := []
  lo := ⊥
  hi := ⊤
  a := 0
  δ := 0
  valid := ⟨(by intro m hm; cases hm), (by intro m hm; cases hm)⟩
  fine_lo := ⟨S.tie.bot, S.tape_valid.cheap_bot.1⟩
  fine_hi := ⟨S.tie.top, S.tape_valid.cheap_top.1⟩
  le := bot_le
  a_nonneg := le_rfl
  δ_nonneg := le_rfl
  opt_lo := opt_bot_nil S
  opt_hi := by simpa using opt_top_nil S (le_refl (0 : ℝ))
  sp := by intro m hm; cases hm
  sp_lo := fun _ _ _ => (Hom.map_bot _).le
  sp_hi := fun _ _ _ => le_top

theorem respects_wholeFixed {e : Gate →* Gate} (h : Function.Injective e) :
    (wholeBinFixed S).Respects e where
  inj := h
  stable _ := by intro m hm; cases hm
  stable_lo _ := (Hom.map_bot _).le
  stable_hi _ := le_top

theorem wt_wholeFixed (X : S.tape.Cut) : (wholeBinFixed S).wt X = len X := by
  simp only [BinFull.wt, wholeBinFixed, len_bot, sub_zero]

theorem mass_wholeFixed : (wholeBinFixed S).mass = 1 := by
  rw [BinFull.mass, wt_wholeFixed]
  exact S.tape_valid.total_cut

theorem shrunk_le_clippedFixed (s : S.menu) (p : FeeProbe D) (w : ℝ) (X : (S.slot s).obj.Cut) :
    (S.shrunk s p w).price X ≤ (clippedFull S [] s p w).price X := by
  have h := ((S.shrink_fin s p).and (clipsFull_fin S [] s p)).mono
    fun _ e => e.1.trans e.2.symm
  have k (v) : S.shrink s p v ≤ clipsFull S [] s p v := by
    unfold clipsFull
    split
    · exact S.shrink_le s p v
    · exact le_rfl
  exact bundle_price_modify_le (clippedFull S [] s p w) (S.shrink s p) h k X

theorem clip_bottomFixed (s : S.menu) (p : FeeProbe D) (w : ℝ) :
    (clippedFull S [] s p w).price (S.probe s p ⊓ (⊥ : (S.slot s).obj.Cut)) = 0 :=
  (congrArg (fun X : (S.slot s).obj.Cut => (clippedFull S [] s p w).price X)
    (show S.probe s p ⊓ ⊥ = ⊥ from inf_eq_right.mpr bot_le)).trans (bundle_price_bot _)

theorem clip_topFixed (s : S.menu) (p : FeeProbe D) (w : ℝ) :
    (S.shrunk s p w).price (S.probe s p) ≤
      (clippedFull S [] s p w).price (S.probe s p ⊓ (⊤ : (S.slot s).obj.Cut)) :=
  (shrunk_le_clippedFixed S s p w (S.probe s p)).trans_eq
    (congrArg (fun X : (S.slot s).obj.Cut => (clippedFull S [] s p w).price X)
      (show S.probe s p = S.probe s p ⊓ ⊤ from (inf_eq_left.mpr le_top).symm))

theorem phi_bot_nilFixed (f : Fee D) : phiFull S [] f ⊥ = 0 := by
  unfold phiFull
  split
  · rename_i h
    cases f.probe with
    | none =>
      rw [potFull, view_bot, deg_nil_fixed, S.tape_valid.cheap_bot.2, neg_zero,
        mul_zero, sub_zero]
      exact bundle_price_bot _
    | some p =>
      rw [potFull, prongFull, view_bot, deg_nil_fixed, S.tape_valid.cheap_bot.2,
        neg_zero, mul_zero, sub_zero, sub_eq_zero]
      exact (bundle_price_bot _).trans (clip_bottomFixed S ⟨f.slot, h.mem⟩ p f.slot.width).symm
  · rfl

theorem phi_top_nilFixed (f : Fee D) : phiFull S [] f ⊤ ≤ S.fee f := by
  unfold phiFull CabinetFull.fee
  split
  · rename_i h
    cases f.probe with
    | none =>
      simp only [potFull, view_top, deg_nil_fixed, S.tape_valid.cheap_top.2, neg_zero,
        mul_zero, sub_zero]
      exact le_rfl
    | some p =>
      rw [potFull, prongFull, view_top, deg_nil_fixed,
        S.tape_valid.cheap_top.2, neg_zero, mul_zero, sub_zero]
      exact sub_le_sub_left (clip_topFixed S ⟨f.slot, h.mem⟩ p f.slot.width) (S.ordinary ⟨f.slot, h.mem⟩)
  · exact le_rfl

theorem whole_creditFixed (f : Fee D) : (wholeBinFixed S).credit f ≤ S.fee f := by
  change phiFull S [] f ⊤ - phiFull S [] f ⊥ ≤ _
  rw [phi_bot_nilFixed, sub_zero]
  exact phi_top_nilFixed S f

def wholePackFixed (T : ℕ → FoldedSqFull D) : PackFull D where
  S := T
  J := fun _ => Unit
  finite := fun _ => inferInstance
  bin := fun n _ => wholeBinFixed (T n)
  e := MonoidHom.id Gate
  respects := fun n _ => respects_wholeFixed (T n) Function.injective_id
  m := 1
  pos := one_pos
  mass := by
    have : (fun n => ∑ _ : Unit, (wholeBinFixed (T n)).mass) = fun _ => (1 : ℝ) := by
      funext n
      simp [mass_wholeFixed]
    rw [this]
    exact tendsto_const_nhds
  mesh := fun ε hε => .of_forall fun _ _ => hε.le

theorem credits_le_whole (T : ℕ → FoldedSqFull D) (f : Fee D) (n : ℕ) :
    (wholePackFixed T).credits f n ≤ (T n).fee f := by
  change (∑ _ : Unit, (wholeBinFixed (T n)).credit f) ≤ (T n).fee f
  simpa using whole_creditFixed (T n) f

/-! ## 4. PackLift Helpers -/

theorem valid_nil_pack (P : PackFull D) : P.Valid [] where
  active := by intro _ h; cases h
  bounded := by intro _ h; cases h

theorem bounded_good {P : PackFull D} {X : P.Cuts} (h : P.Bounded X) : P.Good X :=
  fun i => ⟨(h.fine i).lo, (h.fine i).hi, (h.fine i).cut.good⟩

theorem lift_mono {P : PackFull D} {S : FoldedSqFull D} (r : P.Transfer S)
    {X Y : P.Cuts} (hx : P.Good X) (hy : P.Good Y) (h : X ≤ Y) :
    r.lift X ≤ r.lift Y := by
  have k := r.lift_inf hx hy
  rw [inf_eq_left.mpr h] at k
  exact inf_eq_left.mp k.symm

theorem cheap_lift_fixed {P : PackFull D} {S : FoldedSqFull D} (r : P.Transfer S)
    {X : P.Cuts} (h : P.Bounded X) (zero : Tendsto (P.score [] X) PackFull.ultra (𝓝 0)) :
    S.tape.Cheap (r.lift X) := by
  obtain ⟨c, lim, le⟩ := r.deg h (valid_nil_pack P)
  have small := (r.fine h).small
  refine ⟨small, le_antisymm ?_ (ht_nonneg_fixed S small)⟩
  change c ≤ P.m * S.tape.deg [] (r.lift X) at le
  rw [deg_nil_fixed, tendsto_nhds_unique lim zero] at le
  exact neg_nonneg.mp (nonneg_of_mul_nonneg_right le P.pos)

theorem optimizer_of_limit {P : PackFull D} {S : FoldedSqFull D} (r : P.Transfer S)
    {B : P.Hist} (k : P.Valid B) {X : P.Cuts} (h : P.Bounded X) (w : ℝ)
    (e : Tendsto (fun n => P.value B w n - (P.score B X n + w * P.wt X n))
      PackFull.ultra (𝓝 0)) : S.tape.Opt (B.instCut r.lift) w (r.lift X) := by
  obtain ⟨c, t, le⟩ := r.deg h k
  have ev := tendsto_nhds_unique
    ((r.value k w).sub (t.add ((r.len_lift (bounded_good h)).const_mul w))) e
  have small := (r.fine h).small
  refine ⟨small, le_antisymm ((S.tape_valid.delay_good _).bound small w)
    ((mul_le_mul_iff_right₀ P.pos).mp ?_)⟩
  linarith only [le, ev]

/-! ## 5. Limits, Budget & `compact_of_rebuild` -/

section Limits
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

inductive Expression (V : Type) where
  | atom (c : V → Chamber)
  | zero
  | shift (x : Expression V) (a : ℝ)
  | dil (x : Expression V) (a : ℝ)
  | sup (x y : Expression V)
  | inf (x y : Expression V)

def Expr.eval (s : Site w B) : Expression V → s.X
  | .atom c => s.atom c
  | .zero => 0
  | .shift x a => AR.shift (Expr.eval s x) a
  | .dil x a => AR.dil a (Expr.eval s x)
  | .sup x y => Expr.eval s x ⊔ Expr.eval s y
  | .inf x y => Expr.eval s x ⊓ Expr.eval s y

def SizeLimit (u : Filter ℕ) (s : ℕ → Site w B) (t : Site w B) : Prop :=
  ∀ x : Expression V, Tendsto (fun n => size (Expr.eval (s n) x)) u (𝓝 (size (Expr.eval t x)))

theorem trace_from_sizes {X : Type 1} [Flags X] (x : X) :
    (size (shift x 1) ^ 2 - size (shift x (-1)) ^ 2) / 4 = len x := by
  rw [size_sq_shift, size_sq_shift]
  ring

theorem SizeLimit.trace {u : Filter ℕ} {s : ℕ → Site w B} {t : Site w B}
    (h : SizeLimit u s t) (x : Expression V) :
    Tendsto (fun n => len (Expr.eval (s n) x)) u (𝓝 (len (Expr.eval t x))) := by
  have k := (((h (.shift x 1)).pow 2).sub ((h (.shift x (-1))).pow 2)).div_const 4
  simpa only [Expr.eval, trace_from_sizes] using k

def transferOfSizes {u : Filter ℕ} {s : ℕ → Site w B} {t : Site w B}
    (h : SizeLimit u s t)
    (budget : ∀ b : B, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in u, t.budget b ≤ (s n).budget b + ε) :
    Ops.Transfer u s t where
  budget := budget
  Rel X x := ∃ p : Expression V, X = (fun n => Expr.eval (s n) p) ∧ x = Expr.eval t p
  atom c := ⟨.atom c, rfl, rfl⟩
  zero := ⟨.zero, rfl, rfl⟩
  shift := by rintro _ _ ⟨p, rfl, rfl⟩ a; exact ⟨.shift p a, rfl, rfl⟩
  dil := by rintro _ _ ⟨p, rfl, rfl⟩ a; exact ⟨.dil p a, rfl, rfl⟩
  sup := by rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩; exact ⟨.sup p q, rfl, rfl⟩
  inf := by rintro _ _ _ _ ⟨p, rfl, rfl⟩ ⟨q, rfl, rfl⟩; exact ⟨.inf p q, rfl, rfl⟩
  trace := by rintro _ _ ⟨p, rfl, rfl⟩; exact h.trace p
  size_limit := by rintro _ _ ⟨p, rfl, rfl⟩; exact h p

end Limits

section Compact
variable [FlagTheory.{1}] [PriceTheoryFull] {p : Nat.Primes} (hp : Unram D.K p) {M : Menu}

def requestedSquares (m : ℕ → RequestedModelFull D M) (n : ℕ) : FoldedSqFull D :=
  (m n).val.toFoldedSqFull

def requestedSites (m : RequestedModelFull D M) :
    Site (V := VPlace D.K p) VPlaceWeight (Fee D) :=
  m.val.site hp M

def LiftSizes : Prop :=
  ∀ (m : ℕ → RequestedModelFull D M) (S : FoldedSqFull D), S.menu = M →
    (wholePackFixed (requestedSquares m)).Transfer S →
    ∃ t : RequestedModelFull D M, t.val.toFoldedSqFull = S ∧
      SizeLimit PackFull.ultra (requestedSites hp ∘ m) (requestedSites hp t)

theorem compact_of_rebuild (hc : Countable M) (rb : RebuildTheoryFull) (realize : LiftSizes hp (M := M)) :
    ∃ need : Set (Fee D), need.Countable ∧
      ∀ m : ℕ → RequestedModelFull D M,
        (∀ b ∈ need, ∃ C : ℝ, ∀ᶠ n in PackFull.ultra,
          (requestedSites hp (m n)).budget b ≤ C) →
        ∃ m' : RequestedModelFull D M,
          Nonempty (Ops.Transfer PackFull.ultra (requestedSites hp ∘ m) (requestedSites hp m')) := by
  let req : M → Fee D := fun a => .ordinary a.val
  refine ⟨Set.range req, Set.countable_range _, ?_⟩
  intro m hbound
  have hfits : (wholePackFixed (requestedSquares m)).Fits M := by
    refine ⟨fun n => (m n).property, fun a => ?_⟩
    obtain ⟨C, hC⟩ := hbound _ (Set.mem_range_self a)
    refine ⟨C, hC.mono fun n hn => (credits_le_whole _ _ n).trans ?_⟩
    have hv : (Fee.ordinary a.val : Fee D).Valid M := fee_valid_ordinary a.property
    change (m n).val.fee _ ≤ C
    simpa only [requestedSites, ModelFull.site, ModelFull.budget, req, hv, ite_true] using hn
  obtain ⟨S, e, ⟨r⟩⟩ := rb.rebuild _ hfits
  obtain ⟨t, et, sizes⟩ := realize m S e r
  refine ⟨t, ⟨transferOfSizes sizes fun f ε hε => ?_⟩⟩
  by_cases hf : f.Valid M
  · filter_upwards [r.fee (fee_valid_mono hf e.ge) ε hε] with n hn
    change 1 * S.fee f ≤ _ at hn
    rw [one_mul] at hn
    have hfee : t.val.fee f = S.fee f := by
      exact congrArg (fun q : FoldedSqFull D => q.fee f) et
    change t.val.budget M f ≤ (m n).val.budget M f + ε
    rw [ModelFull.budget, ite_eq_left hf, ModelFull.budget, ite_eq_left hf, hfee]
    exact hn.trans (add_le_add (credits_le_whole _ f n) le_rfl)
  · refine .of_forall fun n => ?_
    change t.val.budget M f ≤ (m n).val.budget M f + ε
    rw [ModelFull.budget, ite_eq_right hf, ModelFull.budget, ite_eq_right hf, zero_add]
    exact hε.le

end Compact

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module CompactWhole -/

/-! ### Begin original module OpsHeaterAndGains -/
section

/-!
`ShaOpsV2MainAux.OpsHeaterAndGains`:
Clean port of `Ops/{Heat,Gains,Compose,Clamp}.lean` + `Bundle/Tower/Part.lean`
directly onto `Conjectures.Bsd.ClosureShaOpsExactSupportsV2` (`p653`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaOpsV2MainAux

open Filter Topology Set
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Ops
open Conjectures.Bsd.ShaInitialV2.Fixed
open Conjectures.Bsd.ShaOpsSweetspotV2
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. `subPart` & `subMove` API (`Bundle/Tower/Part.lean`) -/

section SubMove

variable {H : Stage} {M : H.Motion} {T : Tower M}
variable {U V W : T.Sub} {L K L' K' : T.Lat} {d : ℝ}

def subMove (U : T.Sub) (d : ℝ) (L : T.Lat) : T.Lat :=
  TapeFull.subPart U L (L.down d)

theorem sg_subPart (U : T.Sub) (L K : T.Lat) :
    (TapeFull.subPart U L K).sg = L.sg ⊓ U.sg ⊔ K.sg := rfl

theorem mem_subPart {x : T} :
    x ∈ TapeFull.subPart U L K ↔ ∃ y, (y ∈ L ∧ y ∈ U) ∧ ∃ z ∈ K, y + z = x :=
  AddSubgroup.mem_sup

theorem mem_subPart_of_mem {x : T} (hl : x ∈ L) (hu : x ∈ U) : x ∈ TapeFull.subPart U L K :=
  mem_subPart.mpr ⟨x, ⟨hl, hu⟩, 0, K.zero_mem, add_zero x⟩

theorem le_subPart (U : T.Sub) (L K : T.Lat) : K ≤ TapeFull.subPart U L K :=
  Tower.Lat.sg_le_sg.mp le_sup_right

theorem subPart_le (U : T.Sub) (h : K ≤ L) : TapeFull.subPart U L K ≤ L :=
  Tower.Lat.sg_le_sg.mp (sup_le inf_le_left h)

theorem subPart_mono (h : U ≤ V) (hl : L ≤ L') (hk : K ≤ K') :
    TapeFull.subPart U L K ≤ TapeFull.subPart V L' K' :=
  Tower.Lat.sg_le_sg.mp (sup_le_sup (inf_le_inf hl h) hk)

theorem subPart_down (U : T.Sub) (L K : T.Lat) (s : ℝ) :
    TapeFull.subPart U (L.down s) (K.down s) = (TapeFull.subPart U L K).down s := by
  have hiff : ∀ x, x ∈ TapeFull.subPart U (L.down s) (K.down s) ↔ x ∈ (TapeFull.subPart U L K).down s := by
    intro x
    obtain ⟨x, rfl⟩ := (T.roll s).surjective x
    rw [Tower.Lat.roll_mem_down, mem_subPart, mem_subPart, (T.roll s).surjective.exists]
    simp_rw [(T.roll s).surjective.exists (p := fun z => z ∈ K.down s ∧ _)]
    simp [← map_add, Tower.Lat.roll_mem_down, U.roll_mem]
  exact le_antisymm (fun x hx => (hiff x).mp hx) (fun x hx => (hiff x).mpr hx)

theorem subLat_subPart (hu : W ≤ U) (h : K ≤ L) :
    W.subLat (TapeFull.subPart U L K) = W.subLat L :=
  le_antisymm (W.subLat_mono (subPart_le U h))
    (fun x hl => mem_subPart_of_mem hl (hu x.property))

theorem idx_subPart_zero (hu : W ≤ U) (h : K ≤ L) :
    W.idx L (TapeFull.subPart U L K) = 0 := by
  rw [← Tower.Sub.idx_subLat, subLat_subPart hu h, Tower.Lat.idx_self]

theorem cut_subPart_top (hu : U ≤ V) (L K : T.Lat) :
    V.cut (TapeFull.subPart U L K) K = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨⟨x, hx⟩, rfl⟩ := (TapeFull.subPart U L K).cls_surj K x
  obtain ⟨y, ⟨hl, hy⟩, z, hz, rfl⟩ := mem_subPart.mp hx
  refine Tower.Sub.mem_cut.mpr ⟨⟨y, mem_subPart_of_mem hl hy⟩, hu hy, ?_⟩
  rw [eq_comm, Tower.Lat.cls_eq_cls]
  simpa

theorem idx_subPart_gain (hu : U ≤ V) (h : K ≤ L) :
    V.idx (TapeFull.subPart U L K) K = U.idx L K := by
  rw [← U.idx_add L (TapeFull.subPart U L K), idx_subPart_zero le_rfl h, zero_add,
    Tower.Sub.idx_of_le _ (le_subPart ..), Tower.Sub.idx_of_le _ (le_subPart ..),
    cut_subPart_top hu, cut_subPart_top le_rfl]

theorem idx_subPart (hu : U ≤ V) (h : K ≤ L) :
    V.idx L (TapeFull.subPart U L K) = V.idx L K - U.idx L K := by
  rw [← idx_subPart_gain hu h, eq_sub_iff_add_eq, Tower.Sub.idx_add]

theorem idx_subPart_le (hu : W ≤ U) (hv : W ≤ V) (h : K ≤ L) :
    V.idx L (TapeFull.subPart U L K) ≤ V.idx L K - W.idx L K := by
  rw [← idx_subPart hv h]
  exact V.idx_anti_right _ (subPart_mono hu le_rfl le_rfl)

theorem mem_subMove_of_mem {x : T} (hl : x ∈ L) (hu : x ∈ U) : x ∈ subMove U d L :=
  mem_subPart_of_mem hl hu

theorem down_le_subMove (U : T.Sub) (d : ℝ) (L : T.Lat) : L.down d ≤ subMove U d L :=
  le_subPart ..

theorem subMove_le (U : T.Sub) (hd : 0 ≤ d) (L : T.Lat) : subMove U d L ≤ L :=
  subPart_le U (L.down_le hd)

theorem subMove_mono (hu : U ≤ V) (d : ℝ) (hl : L ≤ K) : subMove U d L ≤ subMove V d K :=
  subPart_mono hu hl (Tower.Lat.down_mono d hl)

theorem subMove_down (U : T.Sub) (d : ℝ) (L : T.Lat) (s : ℝ) :
    subMove U d (L.down s) = (subMove U d L).down s := by
  rw [subMove, subMove, ← subPart_down, Tower.Lat.down_down, Tower.Lat.down_down, add_comm]

theorem idx_subMove (hu : U ≤ V) (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (subMove U d L) = (V.rank - U.rank) * d := by
  rw [subMove, idx_subPart hu (L.down_le hd), Tower.Sub.idx_down, Tower.Sub.idx_down, sub_mul]

theorem idx_subMove_le (hu : W ≤ U) (hv : W ≤ V) (hd : 0 ≤ d) (L : T.Lat) :
    V.idx L (subMove U d L) ≤ (V.rank - W.rank) * d := by
  rw [← idx_subMove hv hd L]
  exact V.idx_anti_right _ (subMove_mono hu d le_rfl)

theorem tape_step_eq {D : Script} {S0 : SquareFull D} (t : TapeFull S0)
    (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    t.step v X d L = subMove (t.red v X) d L := rfl

end SubMove

/-! ## 2. `levelsBurst` / `levelsRounds` Helpers & `AllVPlace.sum_above` -/

section GridHelpers

theorem AllVPlace.sum_above {K : Type} [Field K] [NumberField K]
    (p : Nat.Primes) {f : AllVPlace K → ℝ} (h : ∀ v, v.1 ≠ p → f v = 0) :
    ∑ᶠ v, f v = ∑ v : VPlace K p, f ⟨p, v⟩ := by
  let e : VPlace K p ↪ AllVPlace K := ⟨fun v => ⟨p, v⟩, fun _ _ h' => by simpa using h'⟩
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map e), Finset.sum_map]
  · rfl
  · rintro ⟨q, v⟩ hv
    have : q = p := by_contra fun ne => hv (h _ ne)
    subst q
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ _, rfl⟩

theorem levelsStep_v {K : Type} [Field K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (v : VPlace K p) (i : Fin g.n) :
    (levelsStep g f v i).v = ⟨p, v⟩ := rfl

theorem levelsStep_X {K : Type} [Field K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (v : VPlace K p) (i : Fin g.n) :
    (levelsStep g f v i).X = f v i := rfl

theorem levelsStep_d {K : Type} [Field K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (v : VPlace K p) (i : Fin g.n) :
    (levelsStep g f v i).d = LevelsC.jump g i := rfl

theorem instCut_levelsRounds_eq {K : Type} [Field K] [NumberField K]
    {L L' : Type*} {p : Nat.Primes} (g : Levels) (f : VPlace K p → Fin g.n → L) (φ : L → L') :
    (levelsRounds g f).instCut φ = levelsRounds g (fun v i => φ (f v i)) := by
  unfold levelsRounds levelsBurst levelsStep History.instCut
  simp only [List.map_flatten, List.map_map, Function.comp_def, List.map_reverse]

theorem levelsBurst_split {K : Type} [Field K] [NumberField K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (i : Fin g.n) (v : VPlace K p) :
    ∃ A B : History K L,
      levelsBurst g f i = A ++ levelsStep g f v i :: B ∧
      A.At (fun w => w ≠ ⟨p, v⟩) ∧ B.At (fun w => w ≠ ⟨p, v⟩) := by
  classical
  have hmem : v ∈ (Finset.univ : Finset (VPlace K p)).toList := Finset.mem_toList.mpr (Finset.mem_univ v)
  have hnodup : (Finset.univ : Finset (VPlace K p)).toList.Nodup := Finset.nodup_toList _
  obtain ⟨l1, l2, heq⟩ := List.append_of_mem hmem
  refine ⟨l1.map (fun w => levelsStep g f w i), l2.map (fun w => levelsStep g f w i), ?_, ?_, ?_⟩
  · unfold levelsBurst; rw [heq, List.map_append, List.map_cons]
  · intro m hm
    rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
    rw [heq, List.nodup_append] at hnodup
    intro he
    have : w = v := by simpa [levelsStep] using he
    subst this
    exact hnodup.2.2 w hw w List.mem_cons_self rfl
  · intro m hm
    rcases List.mem_map.mp hm with ⟨w, hw, rfl⟩
    rw [heq, List.nodup_append] at hnodup
    intro he
    have : w = v := by simpa [levelsStep] using he
    subst this
    have hnd := hnodup.2.1
    rw [List.nodup_cons] at hnd
    exact hnd.1 hw

def levelsRush {K : Type} [Field K] [NumberField K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (k : Fin (g.n + 1)) : History K L :=
  (((List.finRange g.n).take k.val).reverse.map (levelsBurst g f)).flatten

theorem levelsRush_zero {K : Type} [Field K] [NumberField K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) :
    levelsRush g f 0 = [] := by
  simp [levelsRush]

theorem levelsRush_last {K : Type} [Field K] [NumberField K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) :
    levelsRush g f (.last g.n) = levelsRounds g f := by
  have htake : (List.finRange g.n).take g.n = List.finRange g.n :=
    List.take_of_length_le (by simp [List.length_finRange])
  change (((List.finRange g.n).take g.n).reverse.map (levelsBurst g f)).flatten = _
  rw [htake]; rfl

theorem levelsRush_succ {K : Type} [Field K] [NumberField K] {L : Type*} {p : Nat.Primes}
    (g : Levels) (f : VPlace K p → Fin g.n → L) (i : Fin g.n) :
    levelsRush g f i.succ = levelsBurst g f i ++ levelsRush g f i.castSucc := by
  unfold levelsRush
  have htake : (List.finRange g.n).take (i.val + 1) = (List.finRange g.n).take i.val ++ [i] := by
    rw [List.take_succ_eq_append_getElem (by rw [List.length_finRange]; exact i.isLt)]
    simp [List.getElem_finRange]
  simp only [levelsRush, Fin.val_succ, Fin.val_castSucc, htake, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.map_cons, List.flatten_cons]

theorem tape_lat_append {D : Script} {S0 : SquareFull D} (t : TapeFull S0)
    (A B : t.Hist) (v : AllVPlace D.K) (h : ∀ m ∈ A, m.v ≠ v) :
    t.lat (A ++ B) v = t.lat B v := by
  induction A with
  | nil => rfl
  | cons m A ih =>
    have hm : m.v ≠ v := h m List.mem_cons_self
    have hA : ∀ m' ∈ A, m'.v ≠ v := fun m' hm' => h m' (List.mem_cons_of_mem m hm')
    simp only [List.cons_append, TapeFull.lat, List.foldr_cons, if_neg hm]
    exact ih hA

theorem tape_lat_burst {D : Script} {S0 : SquareFull D} (t : TapeFull S0)
    (g : Levels) {p : Nat.Primes} (f : VPlace D.K p → Fin g.n → t.Cut)
    (i : Fin g.n) (B : t.Hist) (v : VPlace D.K p) :
    t.lat (levelsBurst g f i ++ B) ⟨p, v⟩ =
      subMove (t.red ⟨p, v⟩ (f v i)) (LevelsC.jump g i) (t.lat B ⟨p, v⟩) := by
  obtain ⟨A, C, he, hA, hC⟩ := levelsBurst_split g f i v
  rw [he, List.append_assoc, tape_lat_append t A _ _ hA, List.cons_append]
  simp only [TapeFull.lat, List.foldr_cons, levelsStep_v, ite_true, levelsStep_X, levelsStep_d]
  exact congrArg (fun L => subMove (t.red ⟨p, v⟩ (f v i)) (LevelsC.jump g i) L)
    (tape_lat_append t C B _ hC)

end GridHelpers

/-! ## 3. Local `Heater` (`Ops/Heat.lean`) -/

section HeaterSec

variable {H : Stage} {M : H.Motion}

structure Heater [FlagTheory.{1}] (X : Type 1) [Flags X] (T : Tower M) where
  red : Obj X → T.Sub
  mono : Monotone red
  rank (a) : (red a).rank = len a
  bot : red ⊥ = ⊥
  top : red ⊤ = ⊤

namespace Heater

variable [FlagTheory.{1}] {X : Type 1} [Flags X] {T : Tower M} (r : Heater X T)

def heat (x : X) (L : T.Lat) : T.Lat :=
  Classical.epsilon fun N => ∀ K, N ≤ K ↔
    ∀ t : ℝ, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg

def run (g : Levels) (x : X) (L : T.Lat) : Fin (g.n + 1) → T.Lat :=
  Fin.induction L (fun i => subMove (r.red (cut x (g.val i.succ))) (LevelsC.jump g i))

theorem run_zero (g : Levels) (x : X) (L : T.Lat) : r.run g x L 0 = L := rfl

theorem run_succ (g : Levels) (x : X) (L : T.Lat) (i : Fin g.n) :
    r.run g x L i.succ =
      subMove (r.red (cut x (g.val i.succ))) (LevelsC.jump g i) (r.run g x L i.castSucc) := by
  rw [run, Fin.induction_succ, run]

theorem run_le (g : Levels) (x : X) (L : T.Lat) (i : Fin (g.n + 1)) :
    r.run g x L i ≤ L := by
  induction i using Fin.induction with
  | zero => rw [run_zero]
  | succ i ih =>
    rw [run_succ]
    exact (subMove_le _ (LevelsC.jump_pos g i).le _).trans ih

theorem kept (g : Levels) (x : X) (L : T.Lat) (i : Fin (g.n + 1)) :
    L.sg ⊓ (r.red (cut x (g.val i))).sg ≤ (r.run g x L i).sg := by
  induction i using Fin.induction with
  | zero => rw [run_zero]; exact inf_le_left
  | succ i ih =>
    rw [run_succ]
    intro z hz
    refine mem_subMove_of_mem (ih ⟨hz.1, ?_⟩) hz.2
    exact r.mono ((isFil_cut x).anti (LevelsC.lt_succ g i).le) hz.2

private theorem down_le_down_iff {P Q : T.Lat} {s t : ℝ} :
    P.down s ≤ Q.down t ↔ P ≤ Q.down (t - s) := by
  constructor
  · intro h; simpa [Tower.Lat.down_down, Tower.Lat.down_zero, sub_eq_add_neg] using Tower.Lat.down_mono (-s) h
  · intro h; simpa [Tower.Lat.down_down] using Tower.Lat.down_mono s h

theorem anti (g : Levels) (x : X) (L K : T.Lat) :
    Antitone fun i : Fin (g.n + 1) => r.run g x L i ≤ K.down (g.val i) := by
  apply Fin.antitone_iff_succ_le.mpr
  intro i h
  rw [run_succ] at h
  simpa [down_le_down_iff, LevelsC.jump] using (down_le_subMove ..).trans h

theorem run_last {g : Levels} {x : X} (L : T.Lat) (p : LevelsC.StrongSupports g x) (K : T.Lat) :
    (r.run g x L (.last g.n)).down (-LevelsC.hi g) ≤ K ↔
      ∀ t : ℝ, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg := by
  rw [← K.down_zero, down_le_down_iff, Tower.Lat.down_zero, zero_sub, neg_neg]
  constructor
  · intro h t
    cases t using LevelsC.cases_grid g with
    | hlo ht =>
      have : r.run g x L 0 ≤ K.down (g.val 0) :=
        (r.anti g x L K (Fin.zero_le (.last g.n)) h)
      rw [run_zero] at this
      rw [p.lo_eq ht, r.top]
      intro z hz
      exact (Tower.Lat.sg_le_sg.mpr (this.trans (K.down_anti ht))) hz.1
    | hhi ht =>
      rw [p.hi_eq ht, r.bot]
      exact le_trans inf_le_right bot_le
    | hgap i hl hr =>
      rw [p.gap i hl hr]
      exact (r.kept g x L i.succ).trans (Tower.Lat.sg_le_sg.mpr <|
        (r.anti g x L K (Fin.le_last i.succ) h).trans (K.down_anti hr))
  · intro h
    suffices ∀ i : Fin (g.n + 1), r.run g x L i ≤ K.down (g.val i) from this (.last g.n)
    intro i
    induction i using Fin.induction with
    | zero =>
      rw [run_zero]
      specialize h (LevelsC.lo g)
      rw [p.lo_eq le_rfl, r.top] at h
      exact fun _ hz => h ⟨hz, trivial⟩
    | succ i ih =>
      rw [run_succ]
      apply Tower.Lat.sg_le_sg.mp
      refine sup_le (le_trans (inf_le_inf (Tower.Lat.sg_le_sg.mpr (r.run_le g x L i.castSucc)) le_rfl) (h _)) ?_
      rw [Tower.Lat.sg_le_sg, down_le_down_iff]
      simpa [LevelsC.jump] using ih

theorem heat_le {g : Levels} {x : X} (hx : LevelsC.StrongSupports g x) (L K : T.Lat) :
    r.heat x L ≤ K ↔ ∀ t : ℝ, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg :=
  Classical.epsilon_spec
    (p := fun N => ∀ K, N ≤ K ↔ ∀ t : ℝ, L.sg ⊓ (r.red (cut x t)).sg ≤ (K.down t).sg)
    ⟨(r.run g x L (.last g.n)).down (-LevelsC.hi g), r.run_last L hx⟩ K

theorem run_eq {g : Levels} {x : X} (p : LevelsC.StrongSupports g x) (L : T.Lat) :
    r.run g x L (.last g.n) = (r.heat x L).down (LevelsC.hi g) := by
  have h := eq_of_forall_ge_iff fun K => (r.run_last L p K).trans (r.heat_le p L K).symm
  rw [← h, Tower.Lat.down_down, neg_add_cancel, Tower.Lat.down_zero]

theorem idx_eq {g : Levels} {x : X} (p : LevelsC.StrongSupports g x) (L : T.Lat) (a : Obj X) :
    (r.red a).idx (r.heat x L) L =
      LevelsC.lo g * len a + ∑ i : Fin g.n, (LevelsC.jump g i * len a -
        (r.red a).idx (r.run g x L i.castSucc) (r.run g x L i.succ)) := by
  let f : Fin (g.n + 1) → ℝ := fun i => (r.red a).idx (r.run g x L i) L
  have diff : ∀ i j, (r.red a).idx (r.run g x L i) (r.run g x L j) = f i - f j :=
    fun i j => eq_sub_iff_add_eq.mpr ((r.red a).idx_add ..)
  have hsum_j : ∑ i : Fin g.n, LevelsC.jump g i = LevelsC.hi g - LevelsC.lo g := by
    unfold LevelsC.jump LevelsC.hi LevelsC.lo
    rw [Finset.sum_sub_distrib]
    linarith [Fin.sum_univ_succ g.val, Fin.sum_univ_castSucc g.val]
  simp only [diff, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_j]
  have hf : f 0 = 0 := by simp [f, run_zero, Tower.Sub.idx_self]
  have he : len a * LevelsC.hi g + f (.last g.n) = (r.red a).idx (r.heat x L) L := by
    simp only [f, r.run_eq p, ← r.rank a]
    rw [← Tower.Sub.idx_down _ (r.heat x L), Tower.Sub.idx_add]
  have hsum_f : (∑ i : Fin g.n, f i.castSucc) - ∑ i : Fin g.n, f i.succ = f 0 - f (.last g.n) := by
    linarith [Fin.sum_univ_castSucc f, Fin.sum_univ_succ f]
  linarith

theorem le_idx {g : Levels} {x : X} (hx : LevelsC.StrongSupports g x) (L : T.Lat) (a : Obj X) :
    pair x (ind a) ≤ (r.red a).idx (r.heat x L) L := by
  rw [r.idx_eq hx, hx.pair_ind_eq]
  gcongr with i
  rw [run_succ, le_sub_comm, ← mul_sub, mul_comm, ← r.rank a, ← r.rank (_ ⊓ a)]
  exact idx_subMove_le (r.mono inf_le_left) (r.mono inf_le_right) (LevelsC.jump_pos g i).le _

theorem idx_heat {g : Levels} {x : X} (hx : LevelsC.StrongSupports g x) (L : T.Lat) :
    (r.heat x L).idx L = len x := by
  rw [← Tower.Sub.idx_top, ← r.top, r.idx_eq hx, hx.len_eq, ← CutTheory.total_obj]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [run_succ, idx_subMove (r.mono le_top) (LevelsC.jump_pos g i).le, r.rank, r.rank]
  ring

theorem heat_down {g : Levels} {x : X} (hx : LevelsC.StrongSupports g x) (L : T.Lat) (s : ℝ) :
    r.heat x (L.down s) = (r.heat x L).down s := by
  have he : ∀ i, r.run g x (L.down s) i = (r.run g x L i).down s := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [run_succ, run_succ, ih, subMove_down]
  have e' := congrArg (fun K : T.Lat => K.down (-LevelsC.hi g)) (he (.last g.n))
  simpa [r.run_eq hx, Tower.Lat.down_down, Tower.Lat.down_zero] using e'

end Heater

end HeaterSec

end Conjectures.Bsd.ShaOpsV2MainAux

end

end
/-! ### End original module OpsHeaterAndGains -/
