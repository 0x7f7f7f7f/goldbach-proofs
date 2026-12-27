import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Group.Finset.Gaps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Ported selections from Left to Solve, Open Math Agents, Erdos787.erdos_787.variants.beker.
https://github.com/lefttosolve2/open-math-agents/blob/787a61cc524e6714023d95383d05c17d558f7c81/proofs/Erdos787.erdos_787.variants.beker.lean
Git blob 535f8227dbccbcd6f847cbb52f98db05e46fe88d.
Based on the earlier Beker formalization by @aliuyar1234, PR 67851,
including the Kelley-Meka work, plby/lean-proofs, LeanAPAP and AddCombi.
Copyright 2026 Guillaume Baud and the Left to Solve contributors, Apache License 2.0.
Changes by @NianSi-AI with Codex: selected lemmas, removed problem dependency,
adjusted imports and visibility, adapted for toolchain 4.36.0.
-/
namespace Erdos787Beker
open Finset
open scoped BigOperators Pointwise NNReal
abbrev AddCharacter (G : Type*) [AddCommGroup G] := G →+ AddCircle (1 : ℝ)
structure BohrSet (G : Type*) [AddCommGroup G] where
  frequencies : Finset (AddCharacter G)
  width : AddCharacter G → NNReal
noncomputable def uniformMass {G : Type*} [DecidableEq G] (A : Finset G) (x : G) : ℝ :=
  if x ∈ A then (#A : ℝ)⁻¹ else 0
noncomputable def massConv {G : Type*} [AddCommGroup G] [Fintype G] (f g : G → ℝ) (x : G) : ℝ :=
  ∑ y, f (x - y) * g y
theorem exists_translate_of_mass_le_conv {G : Type*} [AddCommGroup G] [Fintype G]
    (μ ν η w : G → ℝ) {C : ℝ} (hw : ∀ x, 0 ≤ w x) (hη : ∀ x, 0 ≤ η x) (hsum : ∑ x, η x = 1)
    (hdom : ∀ x, μ x ≤ C * massConv ν η x) :
    ∃ y, ∑ x, w x * μ x ≤ C * ∑ x, w x * ν (x - y) := by
  classical
  let ev (y : G) := C * ∑ x, w x * ν (x - y)
  obtain ⟨y, _, hy⟩ := exists_max_image univ ev univ_nonempty
  refine ⟨y, (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hdom x) (hw x)).trans ?_⟩
  calc ∑ x, w x * (C * massConv ν η x) = ∑ z, η z * ev z := by
        simp only [massConv, ev, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ z, η z * ev y := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hy z hz) (hη z)
    _ = ev y := by rw [← sum_mul, hsum, one_mul]
namespace BohrSet
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
def rank (B : BohrSet G) : ℕ := B.frequencies.card
def dilate (B : BohrSet G) (t : NNReal) : BohrSet G := ⟨B.frequencies, fun γ => t * B.width γ⟩
@[simp] lemma dilate_frequencies (B : BohrSet G) (t : NNReal) : (B.dilate t).frequencies = B.frequencies := rfl
@[simp] lemma dilate_width (B : BohrSet G) (t : NNReal) (γ : AddCharacter G) : (B.dilate t).width γ = t * B.width γ := rfl
@[simp] lemma dilate_rank (B : BohrSet G) (t : NNReal) : (B.dilate t).rank = B.rank := rfl
@[simp] lemma dilate_one (B : BohrSet G) : B.dilate 1 = B := by cases B; simp [dilate]
@[simp] lemma dilate_dilate (B : BohrSet G) (s t : NNReal) : (B.dilate s).dilate t = B.dilate (t * s) := by cases B; simp [dilate, mul_assoc]
noncomputable def carrier [Fintype G] (B : BohrSet G) : Finset G := by
  classical exact univ.filter fun x => ∀ γ ∈ B.frequencies, ‖γ x‖ ≤ (B.width γ : ℝ)
@[simp] lemma mem_carrier [Fintype G] (B : BohrSet G) (x : G) :
    x ∈ B.carrier ↔ ∀ γ ∈ B.frequencies, ‖γ x‖ ≤ (B.width γ : ℝ) := by classical simp [carrier]
lemma zero_mem [Fintype G] (B : BohrSet G) : 0 ∈ B.carrier := (mem_carrier B 0).mpr fun _ _ => by simp
lemma carrier_nonempty [Fintype G] (B : BohrSet G) : B.carrier.Nonempty := ⟨0, B.zero_mem⟩
lemma neg_mem_iff [Fintype G] {B : BohrSet G} {x : G} : -x ∈ B.carrier ↔ x ∈ B.carrier := by
  simp only [mem_carrier, map_neg, norm_neg]
lemma carrier_mono [Fintype G] {B : BohrSet G} {s t : NNReal} (h : s ≤ t) :
    (B.dilate s).carrier ⊆ (B.dilate t).carrier := fun x hx =>
  (mem_carrier _ _).mpr fun γ hγ => ((mem_carrier _ _).mp hx γ hγ).trans (by dsimp [dilate]; gcongr)
lemma add_mem_dilate [Fintype G] {B : BohrSet G} {s t : NNReal} {x y : G}
    (hx : x ∈ (B.dilate s).carrier) (hy : y ∈ (B.dilate t).carrier) : x + y ∈ (B.dilate (s + t)).carrier :=
  (mem_carrier _ _).mpr fun γ hγ => by
    rw [map_add]
    exact (norm_add_le _ _).trans ((add_le_add ((mem_carrier _ _).mp hx γ hγ) ((mem_carrier _ _).mp hy γ hγ)).trans_eq
      (by simp [dilate]; ring))
lemma sub_mem_dilate [Fintype G] {B : BohrSet G} {s t : NNReal} {x y : G}
    (hx : x ∈ (B.dilate s).carrier) (hy : y ∈ (B.dilate t).carrier) : x - y ∈ (B.dilate (s + t)).carrier := by
  rw [sub_eq_add_neg]; exact add_mem_dilate hx (neg_mem_iff.mpr hy)
noncomputable def map (B : BohrSet G) (e : G ≃+ H) : BohrSet H := by
  classical exact ⟨B.frequencies.image fun γ => γ.comp e.symm.toAddMonoidHom, fun δ => B.width (δ.comp e.toAddMonoidHom)⟩
@[simp] lemma map_width (B : BohrSet G) (e : G ≃+ H) (δ : AddCharacter H) :
    (B.map e).width δ = B.width (δ.comp e.toAddMonoidHom) := by classical simp [map]
@[simp] lemma mem_map_frequencies (B : BohrSet G) (e : G ≃+ H) (δ : AddCharacter H) :
    δ ∈ (B.map e).frequencies ↔ ∃ γ ∈ B.frequencies, γ.comp e.symm.toAddMonoidHom = δ := by classical simp [map]
@[simp] lemma rank_map (B : BohrSet G) (e : G ≃+ H) : (B.map e).rank = B.rank := by
  classical
  exact card_image_iff.mpr (fun γ _ δ _ h => by ext x; simpa using DFunLike.congr_fun h (e x))
@[simp] lemma map_mem_carrier [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) (x : G) :
    e x ∈ (B.map e).carrier ↔ x ∈ B.carrier := by
  classical
  have hw (γ : AddCharacter G) : (B.map e).width (γ.comp e.symm.toAddMonoidHom) = B.width γ :=
    (map_width B e _).trans (congrArg B.width (by ext y; simp))
  rw [mem_carrier, mem_carrier]
  constructor
  · intro hx γ hγ
    have h := hx _ ((mem_map_frequencies B e _).mpr ⟨γ, hγ, rfl⟩)
    rw [hw] at h; simpa using h
  · intro hx δ hδ
    obtain ⟨γ, hγ, rfl⟩ := (mem_map_frequencies B e δ).mp hδ
    rw [hw]; simpa using hx γ hγ
@[simp] lemma card_map [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) :
    (B.map e).carrier.card = B.carrier.card := by
  classical exact (card_bijective e e.bijective fun x => (map_mem_carrier B e x).symm).symm
noncomputable def doublingEquiv (N : ℕ) (hN : Odd N) : ZMod N ≃+ ZMod N :=
  AddEquiv.ofBijective ({ toFun := fun x => x + x, map_zero' := by simp, map_add' := fun _ _ => by abel } : ZMod N →+ ZMod N) (by
    simpa [two_mul] using IsUnit.isUnit_iff_mulLeft_bijective.mp
      ((ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.mpr hN)))
@[simp] lemma doublingEquiv_apply (N : ℕ) (hN : Odd N) (x : ZMod N) : doublingEquiv N hN x = x + x := by simp [doublingEquiv]
def Regular [Fintype G] (B : BohrSet G) : Prop :=
  let d : ℕ := max B.rank 1
  ∀ τ : ℝ≥0, τ ≤ 1 / (100 * (d : ℝ≥0)) →
    (1 - 100 * (d : ℝ) * τ) * B.carrier.card ≤ (B.dilate (1 - τ)).carrier.card ∧
    ((B.dilate (1 + τ)).carrier.card : ℝ) ≤ (1 + 100 * (d : ℝ) * τ) * B.carrier.card
lemma regular_map [Fintype G] [Fintype H] (B : BohrSet G) (e : G ≃+ H) (hB : B.Regular) : (B.map e).Regular := by
  classical
  unfold Regular at hB ⊢; simp only [rank_map]
  intro τ hτ; have h := hB τ hτ
  have dm (t : NNReal) : (B.map e).dilate t = (B.dilate t).map e := rfl
  simpa only [dm, card_map] using h
lemma regular_translate_variation [Fintype G] [DecidableEq G] {B : BohrSet G} (hB : B.Regular) {τ : ℝ≥0}
    (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {t : G} (ht : t ∈ (B.dilate τ).carrier) :
    ∑ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤ 200 * ((max B.rank 1 : ℕ) : ℝ) * τ := by
  let d := max B.rank 1
  have hτ1 : τ ≤ 1 := hτ.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 100 * d by omega)))
  let W := (B.dilate (1 + τ)).carrier \ (B.dilate (1 - τ)).carrier
  have hsub : ∀ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤
      if x ∈ W then (B.carrier.card : ℝ)⁻¹ else 0 := fun x => by
    by_cases h1 : x - t ∈ B.carrier <;> by_cases h2 : x ∈ B.carrier
    · simp [uniformMass, h1, h2]; split_ifs <;> positivity
    · have hW : x ∈ W := mem_sdiff.mpr ⟨by simpa using add_mem_dilate (by simpa using h1 : x - t ∈ (B.dilate 1).carrier) ht,
        fun hx => h2 (by simpa using carrier_mono (B := B) tsub_le_self hx)⟩
      simp [uniformMass, h1, h2, hW, abs_of_nonneg]
    · have hW : x ∈ W := mem_sdiff.mpr ⟨carrier_mono (B := B) (le_add_of_nonneg_right zero_le) (by simpa using h2),
        fun hx => h1 (by have := add_mem_dilate hx (neg_mem_iff.mpr ht); rw [tsub_add_cancel_of_le hτ1, dilate_one] at this; simpa [sub_eq_add_neg] using this)⟩
      simp [uniformMass, h1, h2, hW, abs_of_nonneg]
    · simp [uniformMass, h1, h2]; split_ifs <;> positivity
  have hsum : ∑ x : G, |uniformMass B.carrier (x - t) - uniformMass B.carrier x| ≤ (W.card : ℝ) / B.carrier.card :=
    (sum_le_sum fun x _ => hsub x).trans_eq (by simp [sum_ite_mem, div_eq_mul_inv])
  have hle : (B.dilate (1 - τ)).carrier ⊆ (B.dilate (1 + τ)).carrier :=
    carrier_mono (tsub_le_self.trans (le_add_of_nonneg_right zero_le))
  have hWcard : (W.card : ℝ) = ((B.dilate (1 + τ)).carrier.card : ℝ) - (B.dilate (1 - τ)).carrier.card := by
    rw [card_sdiff_of_subset hle, Nat.cast_sub (card_le_card hle)]
  have hBc : (0 : ℝ) < B.carrier.card := Nat.cast_pos.mpr B.carrier_nonempty.card_pos
  have jt := hB τ hτ
  refine hsum.trans ((div_le_iff₀ hBc).mpr ?_); rw [hWcard]; nlinarith [jt.1, jt.2]
noncomputable def phase (z : AddCircle (1 : ℝ)) : ℝ :=
  (QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2) z).1
@[simp] lemma coe_phase (z : AddCircle (1 : ℝ)) : ((phase z : ℝ) : AddCircle (1 : ℝ)) = z := by
  let e := QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2)
  have h := e.symm_apply_apply z
  change ((phase z : ℝ) : AddCircle (1 : ℝ)) = z
  simpa only [e, phase, QuotientAddGroup.equivIcoMod_symm_apply] using h
lemma abs_phase_le_half (z : AddCircle (1 : ℝ)) : |phase z| ≤ 1 / 2 := by
  have hz := (QuotientAddGroup.equivIcoMod (p := (1 : ℝ)) (by norm_num) (-1 / 2) z).2
  change -1 / 2 ≤ phase z ∧ phase z < -1 / 2 + 1 at hz
  rw [abs_le]; constructor <;> linarith
lemma norm_eq_abs_phase (z : AddCircle (1 : ℝ)) : ‖z‖ = |phase z| := by
  conv_lhs => rw [← coe_phase z]
  exact (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2 (by simpa using abs_phase_le_half z)
lemma card_le_narrow [Fintype G] (B : BohrSet G) (scale : NNReal) {m : ℕ} (hm : 0 < m) :
    (B.dilate scale).carrier.card ≤ (2 * m + 1) ^ B.rank * (B.dilate (scale / (m : NNReal))).carrier.card := by
  classical
  let bin (w r : ℝ) : Fin (2 * m + 1) := ⟨min ⌊(r + w) * (m : ℝ) / w⌋₊ (2 * m), Nat.lt_succ_iff.mpr (Nat.min_le_right _ _)⟩
  let q : ↥(B.dilate scale).carrier → (B.frequencies → Fin (2 * m + 1)) :=
    fun x γ => bin ((scale : ℝ) * B.width γ.1) (phase (γ.1 x.1))
  have hsub {x y : ↥(B.dilate scale).carrier} (hxy : q x = q y) : x.1 - y.1 ∈ (B.dilate (scale / (m : NNReal))).carrier := by
    rw [mem_carrier]; intro γ hγ
    have hx := (mem_carrier _ _).mp x.2 γ hγ; have hy := (mem_carrier _ _).mp y.2 γ hγ
    simp only [dilate_width, NNReal.coe_mul] at hx hy ⊢
    rw [norm_eq_abs_phase] at hx hy
    have hdist : ‖γ (x.1 - y.1)‖ ≤ |phase (γ x.1) - phase (γ y.1)| := by
      have h1 : (((phase (γ x.1) - phase (γ y.1) : ℝ) : ℝ) : AddCircle (1 : ℝ)) = γ (x.1 - y.1) := by simp [map_sub]
      rw [← h1]
      simpa only [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ)) :
        ‖((phase (γ x.1) - phase (γ y.1) : ℝ) : AddCircle (1 : ℝ))‖ ≤ ‖phase (γ x.1) - phase (γ y.1)‖)
    refine hdist.trans ?_
    set w := (scale : ℝ) * B.width γ; set r := phase (γ x.1); set s := phase (γ y.1)
    have hbin : bin w r = bin w s := congrFun hxy ⟨γ, hγ⟩
    have hbd : |r - s| ≤ w / (m : ℝ) := by
      by_cases hw0 : w = 0
      · rw [hw0] at hx hy ⊢; simp [abs_eq_zero.mp (le_antisymm hx (abs_nonneg _)), abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))]
      have hw : 0 < w := lt_of_le_of_ne (by positivity) (Ne.symm hw0)
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      let ur := (r + w) * (m : ℝ) / w; let us := (s + w) * (m : ℝ) / w
      have hr' := abs_le.mp hx; have hs' := abs_le.mp hy
      have hur0 : 0 ≤ ur := div_nonneg (mul_nonneg (by linarith) hmR.le) hw.le
      have hus0 : 0 ≤ us := div_nonneg (mul_nonneg (by linarith) hmR.le) hw.le
      have hur_le : ⌊ur⌋₊ ≤ 2 * m := Nat.lt_succ_iff.mp ((Nat.floor_lt hur0).mpr
        (((div_le_iff₀ hw).mpr (by push_cast; nlinarith : (r + w) * (m : ℝ) ≤ (2 * m : ℕ) * w)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self (2 * m))))
      have hus_le : ⌊us⌋₊ ≤ 2 * m := Nat.lt_succ_iff.mp ((Nat.floor_lt hus0).mpr
        (((div_le_iff₀ hw).mpr (by push_cast; nlinarith : (s + w) * (m : ℝ) ≤ (2 * m : ℕ) * w)).trans_lt
          (by exact_mod_cast Nat.lt_succ_self (2 * m))))
      have hfl : ⌊ur⌋₊ = ⌊us⌋₊ := by
        simpa only [bin, ur, us, Nat.min_eq_left hur_le, Nat.min_eq_left hus_le] using congrArg Fin.val hbin
      have hdiff : ur - us = (r - s) * (m : ℝ) / w := by dsimp [ur, us]; field_simp; ring
      have h1 : ur - us < 1 := by linarith [Nat.lt_floor_add_one ur, Nat.floor_le hus0, show (⌊ur⌋₊ : ℝ) = ⌊us⌋₊ by exact_mod_cast hfl]
      have h2 : -1 < ur - us := by linarith [Nat.lt_floor_add_one us, Nat.floor_le hur0, show (⌊ur⌋₊ : ℝ) = ⌊us⌋₊ by exact_mod_cast hfl]
      rw [hdiff] at h1 h2
      have d1 : (r - s) * (m : ℝ) < w := by simpa using (div_lt_iff₀ hw).mp h1
      have d2 : -w < (r - s) * (m : ℝ) := by simpa using (lt_div_iff₀ hw).mp h2
      exact (abs_lt.mpr ⟨by simpa [neg_div] using (div_lt_iff₀ hmR).mpr d2, (lt_div_iff₀ hmR).mpr d1⟩).le
    exact hbd.trans_eq (by dsimp [w]; push_cast; field_simp)
  have hfib (a : B.frequencies → Fin (2 * m + 1)) : Fintype.card {x // q x = a} ≤ (B.dilate (scale / (m : NNReal))).carrier.card := by
    by_cases hne : Nonempty {x // q x = a}
    · let x₀ := Classical.choice hne
      let f : {x // q x = a} → ↥(B.dilate (scale / (m : NNReal))).carrier := fun x => ⟨x.1.1 - x₀.1.1, hsub (x.2.trans x₀.2.symm)⟩
      exact (Fintype.card_le_of_injective f fun x y h => Subtype.ext (Subtype.ext (sub_left_injective (congrArg Subtype.val h)))).trans_eq (Fintype.card_coe _)
    · simp [not_nonempty_iff.mp hne]
  have hS : Fintype.card (B.frequencies → Fin (2 * m + 1)) = (2 * m + 1) ^ B.rank := by rw [Fintype.card_pi]; simp [rank]
  rw [← Fintype.card_coe (B.dilate scale).carrier, ← hS]
  by_contra h
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := q) (n := (B.dilate (scale / (m : NNReal))).carrier.card) (by omega)
  exact not_lt_of_ge ((Fintype.card_subtype _).symm.trans_le (hfib a)) ha
lemma exists_regular_dilate [Fintype G] (B : BohrSet G) :
    ∃ scale : NNReal, 1 / 2 ≤ scale ∧ scale ≤ 1 ∧ (B.dilate scale).Regular := by
  classical
  let d : ℕ := max B.rank 1
  have hd : (0 : ℝ) < d := by positivity
  let f (s : ℝ) : ℝ := Real.log ((B.dilate s.toNNReal).carrier.card : ℝ) / d
  have hf_mono : Monotone f := fun s t hst => div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos)
      (by exact_mod_cast card_le_card (carrier_mono (Real.toNNReal_mono hst)))) hd.le
  have hf_grow : f (5 / 4) - f (1 / 4) < 5 := by
    have hpack : (B.dilate (5 / 4)).carrier.card ≤ 11 ^ B.rank * (B.dilate (1 / 4)).carrier.card := by
      simpa [show (5 / 4 : NNReal) / (5 : NNReal) = 1 / 4 by norm_num] using B.card_le_narrow (5 / 4) (m := 5) (by norm_num)
    have c1 : (0 : ℝ) < (B.dilate (1 / 4)).carrier.card := by exact_mod_cast (B.dilate (1 / 4)).carrier_nonempty.card_pos
    have c5 : (0 : ℝ) < (B.dilate (5 / 4)).carrier.card := by exact_mod_cast (B.dilate (5 / 4)).carrier_nonempty.card_pos
    have hlog := Real.log_le_log c5 (show ((B.dilate (5 / 4)).carrier.card : ℝ) ≤ (11 : ℝ) ^ B.rank * (B.dilate (1 / 4)).carrier.card by exact_mod_cast hpack)
    rw [Real.log_mul (by positivity) c1.ne', Real.log_pow] at hlog
    have h11 : Real.log 11 < 5 := by
      have h : Real.log 11 ≤ Real.log ((2 : ℝ) ^ 4) := Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at h; norm_num at h; linarith [Real.log_two_lt_d9]
    have hrank : (B.rank : ℝ) ≤ d := by exact_mod_cast le_max_left B.rank 1
    have hbd : (B.rank : ℝ) * Real.log 11 < 5 * d := by nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 11)]
    dsimp [f]; rw [div_sub_div_same, div_lt_iff₀ hd]
    have e5 : (5 / 4 : ℝ).toNNReal = 5 / 4 := NNReal.eq (by norm_num)
    have e1 : (1 / 4 : ℝ).toNNReal = 1 / 4 := NNReal.eq (by norm_num)
    rw [e5, e1]; linarith
  have hctrl : ∃ x ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ y ∈ Set.Icc (1 / 4 : ℝ) (5 / 4), |f y - f x| ≤ 60 * |y - x| := by
    by_contra! hbad
    let bad : Set (ℝ × ℝ) := {p | 1 / 4 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 5 / 4 ∧ 60 * (p.2 - p.1) < f p.2 - f p.1}
    let ctr (p : ℝ × ℝ) := (p.1 + p.2) / 2; let rad (p : ℝ × ℝ) := (p.2 - p.1) / 2
    obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      bad ctr rad (1 / 2) (fun p hp => by dsimp [bad, rad] at hp ⊢; linarith) 5 (by norm_num)
    have hcov : Set.Icc (1 / 2 : ℝ) 1 ⊆ ⋃ b : ↥u, Metric.ball (ctr b.1) (6 * rad b.1) := fun x hx => by
      obtain ⟨y, hy, hxy⟩ := hbad x hx
      let p := (min x y, max x y)
      have hp : p ∈ bad := by
        dsimp [bad, p]
        rcases le_total x y with hle | hle
        · rw [min_eq_left hle, max_eq_right hle]
          rw [abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)), abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
          exact ⟨by linarith [hx.1], lt_of_le_of_ne hle fun h => by subst h; norm_num at hxy, hy.2, hxy⟩
        · rw [min_eq_right hle, max_eq_left hle]
          rw [abs_sub_comm (f y) (f x), abs_of_nonneg (sub_nonneg.mpr (hf_mono hle)),
            abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy
          exact ⟨hy.1, lt_of_le_of_ne hle fun h => by subst h; norm_num at hxy, by linarith [hx.2], hxy⟩
      obtain ⟨b, hbu, hbx⟩ := hu_cov p hp
      have hxp : x ∈ Metric.closedBall (ctr p) (rad p) := by
        rw [Real.closedBall_eq_Icc]; dsimp [ctr, rad, p]; constructor <;> rcases le_total x y with hle | hle <;> simp [hle] <;> linarith
      have hb : dist x (ctr b) ≤ 5 * rad b := Metric.mem_closedBall.mp (hbx hxp)
      exact Set.mem_iUnion.mpr ⟨⟨b, hbu⟩, Metric.mem_ball.mpr (by have := (hu_sub hbu).2.1; dsimp [rad] at hb ⊢; linarith)⟩
    obtain ⟨v, hv⟩ := isCompact_Icc.elim_finite_subcover (fun b : ↥u => Metric.ball (ctr b.1) (6 * rad b.1)) (fun _ => Metric.isOpen_ball) hcov
    have hv_ne : v.Nonempty := by
      by_contra h0; rw [not_nonempty_iff_eq_empty] at h0
      simpa [h0] using hv (show (1 / 2 : ℝ) ∈ Set.Icc (1 / 2) 1 by norm_num)
    have hlen : (1 / 2 : ℝ) ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := by
      have hnn : 0 ≤ 6 * ∑ b ∈ v, (b.1.2 - b.1.1) := mul_nonneg (by norm_num) (sum_nonneg fun b _ => by linarith [(hu_sub b.2).2.1])
      rw [← ENNReal.ofReal_le_ofReal_iff hnn, show ENNReal.ofReal (1 / 2 : ℝ) = MeasureTheory.volume (Set.Icc (1 / 2 : ℝ) 1) by rw [Real.volume_Icc]; norm_num]
      refine (MeasureTheory.measure_mono hv).trans ((MeasureTheory.measure_biUnion_finset_le v _).trans_eq ?_)
      simp only [Real.volume_ball]; rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by dsimp [rad]; linarith [(hu_sub b.2).2.1]]
      congr 1; rw [mul_sum]; exact sum_congr rfl fun b _ => by dsimp [rad]; ring
    let F : Finset (ℝ × ℝ) := v.map ⟨Subtype.val, Subtype.val_injective⟩
    have hF_in : ∀ ⦃z⦄, z ∈ F → (1 / 4 : ℝ) ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 5 / 4 := fun z hz => by
      obtain ⟨b, _, rfl⟩ := mem_map.mp hz; have hb := hu_sub b.2; exact ⟨hb.1, hb.2.1.le, hb.2.2.1⟩
    have hF_disj : (F : Set (ℝ × ℝ)).PairwiseDisjoint fun z => Set.Icc z.1 z.2 := fun z hz w hw hzw => by
      obtain ⟨bz, _, rfl⟩ := mem_map.mp hz; obtain ⟨bw, _, rfl⟩ := mem_map.mp hw
      have hcb (p : ℝ × ℝ) : Metric.closedBall (ctr p) (rad p) = Set.Icc p.1 p.2 := by rw [Real.closedBall_eq_Icc]; dsimp [ctr, rad]; congr <;> ring
      have hd' := hu_disj bz.2 bw.2 (by simpa using hzw)
      change Disjoint (Metric.closedBall (ctr bz) (rad bz)) (Metric.closedBall (ctr bw) (rad bw)) at hd'
      rwa [hcb, hcb] at hd'
    have htel : ∑ z ∈ F, (f z.2 - f z.1) ≤ f (5 / 4) - f (1 / 4) := by
      rw [← F.sum_intervalGapsWithin_add_sum_eq_sub rfl (a := (1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) f, le_add_iff_nonneg_left]
      exact sum_nonneg fun i _ => sub_nonneg.mpr (hf_mono (F.intervalGapsWithin_fst_le_snd rfl _ (by norm_num) hF_in hF_disj))
    have hgt : 60 * ∑ b ∈ v, (b.1.2 - b.1.1) < ∑ z ∈ F, (f z.2 - f z.1) := by
      rw [sum_map, mul_sum]; exact sum_lt_sum_of_nonempty hv_ne fun b _ => (hu_sub b.2).2.2.2
    linarith
  obtain ⟨r, hr, hJ⟩ := hctrl
  let scale : NNReal := r.toNNReal
  have hsr : (scale : ℝ) = r := Real.coe_toNNReal r (by linarith [hr.1])
  have hlo : (1 / 2 : NNReal) ≤ scale := NNReal.coe_le_coe.mp (by rw [hsr]; norm_num; exact hr.1)
  have hhi : scale ≤ 1 := NNReal.coe_le_coe.mp (by rw [hsr]; norm_num; exact hr.2)
  refine ⟨scale, hlo, hhi, ?_⟩
  simp only [Regular, dilate_rank, dilate_dilate]
  intro τ hτ
  have hτR : (τ : ℝ) ≤ 1 / (100 * (d : ℝ)) := by exact_mod_cast hτ
  have hτ1 : τ ≤ 1 := hτ.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ 100 * d by omega)))
  have hτ100 : (τ : ℝ) ≤ 1 / 100 := hτR.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast le_max_right B.rank 1
    linarith))
  let s1 : NNReal := (1 - τ) * scale; let s2 : NNReal := (1 + τ) * scale
  have hs1 : (s1 : ℝ) = (1 - (τ : ℝ)) * r := by dsimp [s1]; rw [NNReal.coe_sub hτ1, hsr]; simp
  have hs2 : (s2 : ℝ) = (1 + (τ : ℝ)) * r := by dsimp [s2]; rw [hsr]
  have bnd {s : NNReal} (hs : (s : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (5 / 4)) (hd' : |(s : ℝ) - r| ≤ τ) :
      |Real.log ((B.dilate s).carrier.card : ℝ) - Real.log ((B.dilate scale).carrier.card : ℝ)| ≤ 60 * d * τ := by
    have h := hJ (s : ℝ) hs
    simp only [f, Real.toNNReal_coe, show r.toNNReal = scale from rfl, div_sub_div_same, abs_div, abs_of_pos hd] at h
    exact ((div_le_iff₀ hd).mp h).trans (by nlinarith)
  have e1 := bnd ⟨by rw [hs1]; nlinarith [hr.1, hr.2], by rw [hs1]; nlinarith [hr.1, hr.2, NNReal.coe_nonneg τ]⟩
    (by rw [hs1, show (1 - (τ : ℝ)) * r - r = -(τ * r) by ring, abs_neg, abs_of_nonneg (by nlinarith [hr.1, NNReal.coe_nonneg τ])]; nlinarith [hr.2, NNReal.coe_nonneg τ])
  have e2 := bnd ⟨by rw [hs2]; nlinarith [hr.1, NNReal.coe_nonneg τ], by rw [hs2]; nlinarith [hr.2, NNReal.coe_nonneg τ]⟩
    (by rw [hs2, show (1 + (τ : ℝ)) * r - r = τ * r by ring, abs_of_nonneg (by nlinarith [hr.1, NNReal.coe_nonneg τ])]; nlinarith [hr.2, NNReal.coe_nonneg τ])
  let u : ℝ := 100 * d * τ
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by dsimp [u]; exact (mul_le_mul_of_nonneg_left hτR (by positivity)).trans_eq (by field_simp)
  have hsc : (0 : ℝ) < (B.dilate scale).carrier.card := by exact_mod_cast (B.dilate scale).carrier_nonempty.card_pos
  constructor
  · change (1 - u) * ((B.dilate scale).carrier.card : ℝ) ≤ (B.dilate s1).carrier.card
    by_cases hu : u = 1
    · rw [hu]; norm_num
    · have h1u : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu1 hu)
      have hcs1 : (0 : ℝ) < (B.dilate s1).carrier.card := by exact_mod_cast (B.dilate s1).carrier_nonempty.card_pos
      rw [← Real.log_le_log_iff (mul_pos h1u hsc) hcs1, Real.log_mul h1u.ne' hsc.ne']
      linarith [Real.log_le_sub_one_of_pos h1u, (abs_le.mp e1).1, show 60 * (d : ℝ) * τ = 3 / 5 * u by dsimp [u]; ring]
  · change ((B.dilate s2).carrier.card : ℝ) ≤ (1 + u) * (B.dilate scale).carrier.card
    have hcs2 : (0 : ℝ) < (B.dilate s2).carrier.card := by exact_mod_cast (B.dilate s2).carrier_nonempty.card_pos
    rw [← Real.log_le_log_iff hcs2 (mul_pos (by linarith) hsc), Real.log_mul (by linarith) hsc.ne']
    have hpv : 3 / 5 * u ≤ 2 * u / (u + 2) := (le_div_iff₀ (by linarith)).mpr (by nlinarith)
    linarith [Real.le_log_one_add_of_nonneg hu0, (abs_le.mp e2).2, show 60 * (d : ℝ) * τ = 3 / 5 * u by dsimp [u]; ring]
theorem card_widen_le_two [Fintype G] (B : BohrSet G) (hreg : B.Regular) {τ : ℝ≥0}
    (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) : ((B.dilate (1 + τ)).carrier.card : ℝ) ≤ 2 * B.carrier.card := by
  have ht : (τ : ℝ) ≤ 1 / (100 * ((max B.rank 1 : ℕ) : ℝ)) := by exact_mod_cast hτ
  exact (hreg τ hτ).2.trans (mul_le_mul_of_nonneg_right
    (by linarith [(le_div_iff₀ (by positivity : 0 < 100 * ((max B.rank 1 : ℕ) : ℝ))).mp ht]) (by positivity))
theorem uniformMass_le_two_conv [Fintype G] [DecidableEq G] (B : BohrSet G) (hreg : B.Regular)
    (δ : ℝ≥0) (k : ℕ) (hscale : (k : ℝ≥0) * δ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0))
    (ν : G → ℝ) (hν : ∀ y, 0 ≤ ν y) (hsum : ∑ y, ν y = 1)
    (hsupp : ∀ y, ν y ≠ 0 → y ∈ k • (B.dilate δ).carrier) (x : G) :
    uniformMass B.carrier x ≤ 2 * massConv (uniformMass (B.dilate (1 + k * δ)).carrier) ν x := by
  classical
  have hnsm (n : ℕ) : n • (B.dilate δ).carrier ⊆ (B.dilate (n * δ)).carrier := by
    induction n with
    | zero => simp [(B.dilate 0).zero_mem]
    | succ n ih => intro z hz; rw [succ_nsmul] at hz; obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
                   simpa [add_mul] using add_mem_dilate (ih ha) hb
  let W := (B.dilate (1 + k * δ)).carrier
  by_cases hx : x ∈ B.carrier
  · have he (y : G) : uniformMass W (x - y) * ν y = (W.card : ℝ)⁻¹ * ν y := by
      by_cases hy : ν y = 0
      · simp [hy]
      · simp [uniformMass, W, sub_mem_dilate (by simpa using hx : x ∈ (B.dilate 1).carrier) (hnsm k (hsupp y hy))]
    change uniformMass B.carrier x ≤ 2 * massConv (uniformMass W) ν x
    simp only [uniformMass, ite_eq_left hx, massConv] at he ⊢
    simp_rw [he]; rw [← mul_sum, hsum, mul_one]
    have hp : (0 : ℝ) < B.carrier.card := by exact_mod_cast B.carrier_nonempty.card_pos
    have hw : (0 : ℝ) < W.card := by exact_mod_cast (B.dilate _).carrier_nonempty.card_pos
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp hw, one_mul]
    exact B.card_widen_le_two hreg hscale
  · simp only [uniformMass, ite_eq_right hx, massConv]
    exact mul_nonneg (by norm_num) (sum_nonneg fun y _ => mul_nonneg (by positivity) (hν y))
theorem size_lower_bound [Fintype G] (B : BohrSet G) (ρ : ℝ≥0) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hw : ∀ γ ∈ B.frequencies, ρ ≤ B.width γ) : ((ρ : ℝ) / 6) ^ B.rank * Fintype.card G ≤ B.carrier.card := by
  classical
  let U : BohrSet G := ⟨B.frequencies, fun _ => 1⟩
  have hU : U.carrier = univ := eq_univ_of_forall fun x => (mem_carrier _ _).mpr fun γ _ => by
    change ‖γ x‖ ≤ (1 : ℝ); rw [norm_eq_abs_phase]; linarith [abs_phase_le_half (γ x)]
  let m : ℕ := ⌈1 / (ρ : ℝ)⌉₊
  have hρR : 0 < (ρ : ℝ) := by exact_mod_cast hρ
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hw' : 1 / (m : ℝ) ≤ ρ := (div_le_iff₀ hmR).mpr (by linarith [(div_le_iff₀ hρR).mp (Nat.le_ceil (1 / (ρ : ℝ)))])
  have hincl : (U.dilate (1 / (m : ℝ≥0))).carrier ⊆ B.carrier := fun x hx => (mem_carrier _ _).mpr fun γ hγ => by
    have h : ‖γ x‖ ≤ ((1 / (m : ℝ≥0) : ℝ≥0) : ℝ) * 1 := (mem_carrier _ _).mp hx γ hγ
    push_cast at h; exact (by simpa using h : ‖γ x‖ ≤ 1 / (m : ℝ)).trans (hw'.trans (by exact_mod_cast hw γ hγ))
  have hpack := (U.card_le_narrow 1 hm).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 3 * m) _))
  rw [dilate_one, hU, card_univ] at hpack
  have hg : (Fintype.card G : ℝ) ≤ (3 * (m : ℝ)) ^ B.rank * B.carrier.card := by
    exact_mod_cast hpack.trans (Nat.mul_le_mul_left _ (card_le_card hincl))
  have hmprod : (ρ : ℝ) * m ≤ 2 := by
    have ht := (lt_div_iff₀ hρR).mp (show (m : ℝ) - 1 < 1 / (ρ : ℝ) by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / (ρ : ℝ))])
    have hh : (ρ : ℝ) ≤ 1 := by exact_mod_cast hρ₁
    nlinarith
  calc ((ρ : ℝ) / 6) ^ B.rank * Fintype.card G ≤ ((ρ : ℝ) / 6) ^ B.rank * ((3 * (m : ℝ)) ^ B.rank * B.carrier.card) := by gcongr
    _ = (((ρ : ℝ) / 6) * (3 * m)) ^ B.rank * B.carrier.card := by rw [mul_pow ((ρ : ℝ) / 6) (3 * (m : ℝ)), mul_assoc]
    _ ≤ 1 * (B.carrier.card : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by nlinarith)) (by positivity)
    _ = _ := one_mul _
end BohrSet

lemma survivor_sum {V Z : Type*} [Fintype Z] [DecidableEq Z] (F : Finset V) (n : V → Finset Z) (p : ℕ) :
    ∑ t : Fin p → Z, (((F.filter fun x => ∀ i, t i ∈ n x).card) : ℝ) = ∑ x ∈ F, ((n x).card : ℝ) ^ p := by
  classical
  have hnat : ∑ t : Fin p → Z, (F.filter fun x => ∀ i, t i ∈ n x).card = ∑ x ∈ F, (n x).card ^ p := by
    simp_rw [card_filter]; rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, show univ.filter (fun t : Fin p → Z => ∀ i, t i ∈ n x) = Fintype.piFinset (fun _ => n x) by ext; simp,
      Fintype.card_piFinset_const]; rfl
  exact_mod_cast hnat

theorem asymmetric_sifting {X Y Z : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq X] [DecidableEq Y]
    (B : Finset X) (D : Finset Y) (hB : B.Nonempty) (hD : D.Nonempty) (L : X → Finset Z) (R : Y → Finset Z)
    (p : ℕ) {l r M δ : ℝ} (hl : 0 < l) (hr : 0 < r) (hM : 0 < M) (hδ : 0 < δ)
    (hL : ∀ x ∈ B, ((L x).card : ℝ) ≤ l) (hR : ∀ y ∈ D, ((R y).card : ℝ) ≤ r)
    (hmom : B.card * (D.card : ℝ) * M ≤ ∑ e ∈ B ×ˢ D, ((L e.1 ∩ R e.2).card : ℝ) ^ p) :
    ∃ S ⊆ B, ∃ T ⊆ D, B.card * M / (4 * r ^ p) < S.card ∧ D.card * M / (4 * l ^ p) < T.card ∧
      (((S ×ˢ T).filter (fun e => ((L e.1 ∩ R e.2).card : ℝ) ^ p < δ * M / 2)).card : ℝ) < δ * S.card * T.card := by
  classical
  let N (e : X × Y) := L e.1 ∩ R e.2
  let E := (B ×ˢ D).filter fun e => ((N e).card : ℝ) ^ p < δ * M / 2
  have hu : ∑ e ∈ E, ((N e).card : ℝ) ^ p < B.card * (D.card : ℝ) * (δ * M / 2) := by
    rw [sum_filter]
    exact (sum_lt_sum_of_nonempty (hB.product hD) fun e _ => by split_ifs with h; exact h; positivity).trans_eq
      (by simp [card_product])
  let a := B.card * M / (4 * r ^ p); let b := D.card * M / (4 * l ^ p)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hgain : δ * (a * (∑ y ∈ D, ((R y).card : ℝ) ^ p) + b * (∑ x ∈ B, ((L x).card : ℝ) ^ p)) +
      (∑ e ∈ E, ((N e).card : ℝ) ^ p) < δ * ∑ e ∈ B ×ˢ D, ((N e).card : ℝ) ^ p := by
    have hR' : ∑ y ∈ D, ((R y).card : ℝ) ^ p ≤ D.card * r ^ p := (sum_le_sum fun y hy => pow_le_pow_left₀ (by positivity) (hR y hy) _).trans_eq (by simp)
    have hL' : ∑ x ∈ B, ((L x).card : ℝ) ^ p ≤ B.card * l ^ p := (sum_le_sum fun x hx => pow_le_pow_left₀ (by positivity) (hL x hx) _).trans_eq (by simp)
    have h1 := add_le_add (mul_le_mul_of_nonneg_left hR' ha) (mul_le_mul_of_nonneg_left hL' hb)
    have h2 : a * (D.card * r ^ p) + b * (B.card * l ^ p) = B.card * (D.card : ℝ) * M / 2 := by dsimp [a, b]; field_simp; ring
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2.le) hδ.le, hu, mul_le_mul_of_nonneg_left hmom hδ.le]
  have hrect (t : Fin p → Z) : ((B ×ˢ D).filter fun e => ∀ i, t i ∈ N e) = (B.filter fun x => ∀ i, t i ∈ L x) ×ˢ (D.filter fun y => ∀ i, t i ∈ R y) := by
    ext e; simp only [N, mem_filter, mem_product, mem_inter]; grind
  rw [← survivor_sum D R p, ← survivor_sum B L p, ← survivor_sum E N p, ← survivor_sum (B ×ˢ D) N p] at hgain
  simp only [mul_sum, ← sum_add_distrib, hrect, card_product, Nat.cast_mul] at hgain
  obtain ⟨t, _, ht⟩ := exists_lt_of_sum_lt hgain
  let S := B.filter fun x => ∀ i, t i ∈ L x; let T := D.filter fun y => ∀ i, t i ∈ R y
  have hlt : a * T.card + b * S.card < (S.card : ℝ) * T.card := by
    by_contra! h; linarith only [ht, Nat.cast_nonneg (α := ℝ) (E.filter fun e => ∀ i, t i ∈ N e).card, mul_le_mul_of_nonneg_left h hδ.le]
  have hsub : (S ×ˢ T).filter (fun e => ((N e).card : ℝ) ^ p < δ * M / 2) ⊆ E.filter fun e => ∀ i, t i ∈ N e := fun e he => by
    obtain ⟨hp, hlt'⟩ := mem_filter.mp he; obtain ⟨hs, ht'⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp ht').1⟩, hlt'⟩,
      fun i => mem_inter.mpr ⟨(mem_filter.mp hs).2 i, (mem_filter.mp ht').2 i⟩⟩
  refine ⟨S, filter_subset _ _, T, filter_subset _ _,
    by by_contra! hx; dsimp [a] at hlt; linarith only [hlt, mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) T.card), mul_nonneg hb (Nat.cast_nonneg (α := ℝ) S.card)],
    by by_contra! hy; dsimp [b] at hlt; linarith only [hlt, mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) S.card), mul_nonneg ha (Nat.cast_nonneg (α := ℝ) T.card)], ?_⟩
  have hh : (((S ×ˢ T).filter (fun e => ((N e).card : ℝ) ^ p < δ * M / 2)).card : ℝ) ≤ (E.filter fun e => ∀ i, t i ∈ N e).card := by
    exact_mod_cast card_le_card hsub
  have hAB : 0 ≤ a * T.card + b * S.card := add_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (mul_nonneg hb (Nat.cast_nonneg _))
  linarith only [ht, hh, mul_nonneg hδ.le hAB, mul_assoc δ (S.card : ℝ) (T.card : ℝ)]

lemma uniformMass_nonneg {G : Type*} [DecidableEq G] (A : Finset G) (y : G) : 0 ≤ uniformMass A y := by
  unfold uniformMass; split_ifs <;> positivity

lemma sum_uniformMass {G : Type*} [Fintype G] [DecidableEq G] {A : Finset G} (hA : A.Nonempty) :
    ∑ y, uniformMass A y = 1 := by simp [uniformMass, hA.card_ne_zero]

lemma massConv_comm {G : Type*} [Fintype G] [AddCommGroup G] (f g : G → ℝ) (x : G) :
    massConv f g x = massConv g f x :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => by simp [mul_comm]

theorem BohrSet.uniformMass_conv_error {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (B : BohrSet G) (hB : B.Regular) (A : Finset G) (hA : A.Nonempty) (hAB : A ⊆ B.carrier)
    {τ : ℝ≥0} (hτ : τ ≤ 1 / (100 * (max B.rank 1 : ℕ) : ℝ≥0)) {x : G} (hx : x ∈ (B.dilate τ).carrier) :
    |massConv (uniformMass B.carrier) (uniformMass A) x - (B.carrier.card : ℝ)⁻¹| ≤
      (200 * ((max B.rank 1 : ℕ) : ℝ) * τ) * (A.card : ℝ)⁻¹ := by
  have he (y : G) : uniformMass B.carrier (x - y) = uniformMass B.carrier (y - x) := by
    rw [show x - y = -(y - x) by abel]; simp only [uniformMass, BohrSet.neg_mem_iff]
  have hid : ∑ y, uniformMass B.carrier y * uniformMass A y = (B.carrier.card : ℝ)⁻¹ := by
    convert (congrArg ((B.carrier.card : ℝ)⁻¹ * ·) (sum_uniformMass hA)).trans (mul_one _) using 1
    rw [mul_sum]; refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ A
    · simp [uniformMass, h, hAB h]
    · simp [uniformMass, h]
  rw [← hid, massConv, ← sum_sub_distrib]; simp_rw [he, ← sub_mul]
  calc _ ≤ ∑ y, |(uniformMass B.carrier (y - x) - uniformMass B.carrier y) * uniformMass A y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, |uniformMass B.carrier (y - x) - uniformMass B.carrier y| * (A.card : ℝ)⁻¹ :=
      sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (uniformMass_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (by unfold uniformMass; split_ifs <;> first | rfl | positivity) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (BohrSet.regular_translate_variation hB hτ hx) (by positivity)

end Erdos787Beker
