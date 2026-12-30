import Conjectures.Bsd.PortErStripZeroFree.L010
import Conjectures.Bsd.PortErStripZeroFree.L023
import Conjectures.Bsd.PortErStripZeroFree.L030

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- MovingDivisors/RegularDivisors/RankOneReduction.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {Φ : L.Sub (ι ⊕ Unit)} {F : L.Sheaf ι}

theorem sheaf_packBase (n : Neutral Φ) : sheaf (packBase Φ) = packBase (sheaf Φ) := by
  rw [packBase, sheaf_comap _ (Bdl.map n.1), sheaf_map _ n]; rfl

namespace IsPacking
variable (h : IsPacking Φ) (n : Neutral Φ)
include h n

protected theorem sheaf : IsPacking (sheaf Φ) where
  source := ⟨_, by rw [← sheaf_map _ n, h.packs.map_fst, sheaf_pow (Bdl.packBase n.1)]⟩
  target := by rw [← sheaf_map _ n, h.target, sheaf_top]
  functional := by rw [← sheaf_ker, ← sheaf_inf n.1 (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), h.functional, sheaf_bot]
  injective := by rw [← sheaf_ker, ← sheaf_inf n.1 (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), h.injective, sheaf_bot]

variable (s : Sheaf.Apart F (sheaf Φ))
include s

omit h in
private theorem apart_base : Sheaf.Apart (sheaf (packBase Φ)) F := by
  rw [sheaf_packBase n]; exact (ApartFrom F).packBase s.symm

private theorem graph : (sheaf Φ ⊓ F.comap .fst).map .fst = sheaf (packBase Φ) • F := by
  rw [map_inf_comap, sheaf_smul (apart_base n s), (h.sheaf n).packs.map_fst, sheaf_packBase n, inf_comm]

theorem rk_sat_pack : rk (sat (pack (sheaf Φ) F)) = rk (sat F) / Nat.card ι := by
  rw [Hom.map_pack, sat_sheaf n.1, h.rk_pack (by simpa [n.1] using s.indep)]

theorem corank_pack_sheaf : sheafCorank (pack (sheaf Φ) F) = sheafCorank F / Nat.card ι := by
  have := h.nonempty
  have : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  rw [sheafCorank_unit, h.rk_sat_pack n s, sheafCorank]; field_simp

theorem height_pack : height (pack (sheaf Φ) F) = height F / Nat.card ι := by
  have e := congrArg height (graph h n s)
  rw [height_map_eq fun x m e => (h.sheaf n).functional.le ⟨(mem_inf.1 m).1, e⟩, height_smul (apart_base n s), height_neutral (Neutral.packBase n),
    sat_sheaf (Bdl.packBase n.1), h.rk_base] at e
  rw [pack, height_map_eq fun x m e => (h.sheaf n).injective.le ⟨(mem_inf.1 m).1, e⟩, e]; ring

variable [Places L]

theorem tail_pack (v a) : tail (pack (sheaf Φ) F) v a = tail F v a / Nat.card ι := by
  have e := tail_map_of_neutral (F := sheaf Φ ⊓ F.comap .fst) .snd n inf_le_left ((h.sheaf n).injective.trans_le bot_le) v a
  rw [← tail_map_of_neutral .fst n inf_le_left ((h.sheaf n).functional.trans_le bot_le), graph h n s, ← pack, h.corank_pack_sheaf n s] at e
  have t := tail_sheaf_smul (Bdl.packBase n.1) (apart_base n s) v a
  simp only [sheafCorank, rk_smul (apart_base n s), sat_sheaf (Bdl.packBase n.1), h.rk_base] at e t
  linear_combination e - t

theorem quantile_pack (t : ℝ) : quantile (pack (sheaf Φ) F) (t / Nat.card ι) = quantile F t := by
  have := h.nonempty
  have p : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  ext v; simp only [quantile, h.tail_pack n s, div_le_div_iff_of_pos_right p]

theorem lenMod_pack (J) : lenMod J (pack (sheaf Φ) F) = lenMod J F / Nat.card ι := by
  have := h.nonempty
  have p : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  simp only [lenMod, lenTo, h.tail_pack n s, ← integral_div, sub_div, div_self p.ne', Nat.card_unique, Nat.cast_one]

theorem hiddenPart_pack_sheaf : hid (pack (sheaf Φ) F) = hid F / Nat.card ι := by
  simp only [hid, locLen, h.tail_pack n s, h.corank_pack_sheaf n s, h.height_pack n s, ← sub_div, integral_div]

end IsPacking
end GaussianFoundations
end
end

-- PlanarCrossing/ApproximateSpans.lean
section
namespace GaussianFoundations.Seed

open Finset

variable {ι κ : Type*} {ε ε' : ℝ} {𝓕 𝓕' : Finset (ι → ℤ)} {v w : ι → ℝ}
variable {K L : Type*} [Field K] [Field L]

lemma Near.of_small (h : ∀ i, |v i| ≤ ε) : Near ε 𝓕 v := ⟨0, zero_mem _, by simpa using h⟩

lemma Near.of_mem (hε : 0 ≤ ε) {F : ι → ℤ} (h : F ∈ 𝓕) : Near ε 𝓕 (ofInt ℝ F) :=
  ⟨_, Submodule.subset_span ⟨F, h, rfl⟩, fun _ => by simpa using hε⟩

lemma Near.mono (h : Near ε 𝓕 v) (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : Near ε' 𝓕' v := by
  obtain ⟨u, hu, h⟩ := h
  exact ⟨u, Submodule.span_mono (Set.image_mono h𝓕) hu, fun i => (h i).trans hε⟩

lemma Near.add (h : Near ε 𝓕 v) (h' : Near ε' 𝓕 w) : Near (ε + ε') 𝓕 (v + w) := by
  obtain ⟨u, hu, h⟩ := h
  obtain ⟨u', hu', h'⟩ := h'
  refine ⟨u + u', add_mem hu hu', fun i => ?_⟩
  simp only [Pi.add_apply, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h i) (h' i))

lemma Near.smul (h : Near ε 𝓕 v) (c : ℝ) : Near (|c| * ε) 𝓕 (c • v) := by
  obtain ⟨u, hu, h⟩ := h
  refine ⟨c • u, Submodule.smul_mem _ _ hu, fun i => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
  gcongr; exact h i

lemma near_iff : Near ε 𝓕 v ↔ ∃ c : (ι → ℤ) → ℝ, ∀ i, |v i - ∑ F ∈ 𝓕, c F * F i| ≤ ε := by
  simp only [Near, Submodule.mem_span_image_finset_iff_exists_fun']
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, h⟩; exact ⟨c, by simpa using h⟩
  · rintro ⟨c, h⟩; exact ⟨_, ⟨c, rfl⟩, by simpa using h⟩

lemma Near.mem {Z : ι → ℤ} (h : Near ε 𝓕 (ofInt ℝ Z)) : ofInt K Z ∈ nearSpan K ε 𝓕 :=
  Submodule.subset_span ⟨Z, h, rfl⟩

lemma mem_nearSpan (hε : 0 ≤ ε) {F : ι → ℤ} (h : F ∈ 𝓕) : ofInt K F ∈ nearSpan K ε 𝓕 := (Near.of_mem hε h).mem

lemma span_le_nearSpan (hε : 0 ≤ ε) : Submodule.span K (ofInt K '' (𝓕 : Set (ι → ℤ))) ≤ nearSpan K ε 𝓕 :=
  Submodule.span_mono (Set.image_mono fun _ => Near.of_mem hε)

lemma nearSpan_mono (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : nearSpan K ε 𝓕 ≤ nearSpan K ε' 𝓕' :=
  Submodule.span_mono (Set.image_mono fun _ h => Near.mono h hε h𝓕)

lemma nearSpan_comp (φ : K →+ L) {T : ι → K} (h : T ∈ nearSpan K ε 𝓕) : (fun i => φ (T i)) ∈ nearSpan L ε 𝓕 := by
  induction h using Submodule.span_induction generalizing φ with
  | mem _ h =>
    obtain ⟨Z, hZ, rfl⟩ := h
    convert Submodule.smul_mem _ (φ 1) (Near.mem (K := L) hZ) using 2 with i
    simpa [mul_comm] using φ.map_zsmul (Z i) 1
  | zero => simp only [Pi.zero_apply, map_zero]; exact zero_mem _
  | add x y _ _ hx hy => simp only [Pi.add_apply, map_add]; exact add_mem (hx φ) (hy φ)
  | smul a x _ hx => exact hx (φ.comp (AddMonoidHom.mulLeft a))

lemma ratCast_mem_nearSpan [CharZero K] {T : ι → ℚ} :
    (fun i => (T i : K)) ∈ nearSpan K ε 𝓕 ↔ T ∈ nearSpan ℚ ε 𝓕 := by
  refine ⟨fun h => ?_, nearSpan_comp (Rat.castHom K).toAddMonoidHom⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  convert nearSpan_comp φ.toAddMonoidHom h with i
  have := φ.map_smul (T i) 1
  simpa [hφ, Rat.smul_def] using this.symm

lemma ofInt_mem_nearSpan [CharZero K] {T : ι → ℤ} : ofInt K T ∈ nearSpan K ε 𝓕 ↔ ofInt ℚ T ∈ nearSpan ℚ ε 𝓕 := by
  rw [← ratCast_mem_nearSpan (K := K)]; simp only [ofInt_apply, Rat.cast_intCast]; rfl

lemma Rounds.mono (h : Rounds ε 𝓕 v) (hε : ε ≤ ε') (h𝓕 : 𝓕 ⊆ 𝓕') : Rounds ε' 𝓕' v :=
  fun μ => (h μ).imp fun _ h => h.mono hε h𝓕

lemma Rounds.smul (h : Rounds ε 𝓕 v) (c : ℝ) : Rounds ε 𝓕 (c • v) := fun μ => by rw [smul_smul]; exact h _

lemma Rounds.add (h : Rounds ε 𝓕 v) (h' : Rounds ε' 𝓕 w) : Rounds (ε + ε') 𝓕 (v + w) := fun μ => by
  obtain ⟨Z, h⟩ := h μ
  obtain ⟨Z', h'⟩ := h' μ
  refine ⟨Z + Z', ?_⟩
  convert h.add h' using 1
  ext i; simp; ring

lemma Rounds.sum {s : Finset κ} {f : κ → ι → ℝ} (h : ∀ k ∈ s, Rounds ε 𝓕 (f k)) :
    Rounds (s.card * ε) 𝓕 (∑ k ∈ s, f k) := by
  induction s using Finset.cons_induction with
  | empty => exact fun μ => ⟨0, .of_small (by simp)⟩
  | cons a s ha ih =>
    rw [forall_mem_cons] at h
    rw [sum_cons, card_cons]
    exact (h.1.add (ih h.2)).mono (by push_cast; linarith) subset_rfl

lemma Near.rounds {Z : ι → ℤ} (hε : 0 ≤ ε) (h : Near ε 𝓕 (ofInt ℝ Z)) : Rounds ε 𝓕 (ofInt ℝ Z) := fun μ => by
  refine ⟨⌊μ⌋ • Z, ?_⟩
  convert (h.smul (Int.fract μ)).mono (mul_le_of_le_one_left hε ?_) subset_rfl using 1
  · ext i; simp [-Int.self_sub_floor, Int.fract]; ring
  · rw [Int.abs_fract]; exact (Int.fract_lt_one μ).le

theorem rounds_of_mem [Fintype ι] (hε : 0 ≤ ε) (h : v ∈ nearSpan ℝ ε 𝓕) : Rounds (Fintype.card ι * ε) 𝓕 v := by
  obtain ⟨b, hb, hs, hl⟩ := exists_linearIndependent ℝ (ofInt ℝ '' {Z | Near ε 𝓕 (ofInt ℝ Z)})
  lift b to Finset (ι → ℝ) using hl.setFinite
  rw [nearSpan, ← hs, Submodule.mem_span_finset] at h
  obtain ⟨c, -, rfl⟩ := h
  refine (Rounds.sum (ε := ε) fun u hu => ?_).mono ?_ subset_rfl
  · obtain ⟨Z, hZ, rfl⟩ := hb hu; exact (Near.rounds hε hZ).smul _
  · gcongr; simpa using LinearIndependent.finset_card_le_finrank hl

theorem ofInt_mem_of_rounds [Finite ι] (hε : 0 < ε) {T : ι → ℤ} (h : Rounds ε 𝓕 (ofInt ℝ T)) :
    ofInt K T ∈ nearSpan K (3 * ε) 𝓕 := by
  have key (j : ℕ) : ∀ Z : ι → ℤ, Near ε 𝓕 ((2⁻¹ : ℝ) ^ j • ofInt ℝ T - ofInt ℝ Z) →
      ofInt K T - (2 : K) ^ j • ofInt K Z ∈ nearSpan K (3 * ε) 𝓕 := by
    induction j with
    | zero =>
      intro Z hZ
      have : Near ε 𝓕 (ofInt ℝ (T - Z)) := by convert hZ using 1; ext; simp
      convert (this.mono (ε' := 3 * ε) (by linarith) subset_rfl).mem (K := K) using 1; ext; simp
    | succ j ih =>
      intro Z' hZ'
      obtain ⟨Z, hZ⟩ := h (2⁻¹ ^ j)
      have : Near (3 * ε) 𝓕 (ofInt ℝ (Z - 2 • Z')) := by
        convert (hZ'.smul 2).add (hZ.smul (-1)) using 1
        · norm_num; ring
        · ext; simp [-inv_pow]; ring
      convert add_mem (ih Z hZ) (Submodule.smul_mem _ (2 ^ j : K) this.mem) using 1
      ext; simp; ring
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |(T i : ℝ)|
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (M / ε) one_lt_two
  convert key j 0 (.of_small fun i => ?_) using 1
  · ext; simp
  · rw [div_lt_iff₀ hε] at hj
    simpa [inv_mul_le_iff₀] using (hM i).trans hj.le

theorem mem_of_rounds [Finite ι] (hε : 0 < ε) {T : ι → ℚ} (h : Rounds ε 𝓕 fun i => T i) :
    T ∈ nearSpan ℚ (3 * ε) 𝓕 := by
  obtain ⟨⟨d, hd⟩, hZ⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) T
  choose Z hZ using hZ
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hZ (i) : (Z i : ℚ) = d * T i := by simpa using hZ i
  have : Rounds ε 𝓕 (ofInt ℝ Z) := by
    convert h.smul d using 1; ext i; simp; exact_mod_cast hZ i
  convert Submodule.smul_mem _ (d⁻¹ : ℚ) (ofInt_mem_of_rounds hε this) using 1
  ext i; simp [hZ, hd]

theorem nearSpan_le_of_rounds [Finite ι] (hε : 0 < ε) (hε' : 0 ≤ ε') (h : ∀ F ∈ 𝓕, Rounds ε' 𝓕' (ofInt ℝ F)) :
    nearSpan K ε 𝓕 ≤ nearSpan K (3 * (ε + 𝓕.card * ε')) 𝓕' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  refine ofInt_mem_of_rounds (by positivity) fun μ => ?_
  obtain ⟨Y, hY⟩ := Rounds.sum (fun F hF => (h F hF).smul (c F)) (Int.fract μ)
  refine ⟨⌊μ⌋ • Z + Y, ?_⟩
  convert (((Near.of_small hc).smul (Int.fract μ)).mono (mul_le_of_le_one_left hε.le ?_) subset_rfl).add hY using 1
  · ext i; simp [-Int.self_sub_floor, Int.fract]; ring
  · rw [Int.abs_fract]; exact (Int.fract_lt_one μ).le

theorem nearSpan_trans [Fintype ι] [CharZero K] (hε : 0 < ε) (hε' : 0 ≤ ε')
    (h : ∀ F ∈ 𝓕, ofInt K F ∈ nearSpan K ε' 𝓕') :
    nearSpan K ε 𝓕 ≤ nearSpan K (3 * (ε + 𝓕.card * (Fintype.card ι * ε'))) 𝓕' :=
  nearSpan_le_of_rounds hε (by positivity) fun F hF =>
    rounds_of_mem hε' (ofInt_mem_nearSpan.2 (ofInt_mem_nearSpan.1 (h F hF)))

theorem nearSpan_eq_small (hε : 0 ≤ ε) {m : ℝ} (hm : ∀ F ∈ 𝓕, ∀ i, |(F i : ℝ)| ≤ m) : nearSpan K ε 𝓕 =
    Submodule.span K (ofInt K '' {Z | Near ε 𝓕 (ofInt ℝ Z) ∧ ∀ i, |(Z i : ℝ)| ≤ ε + 𝓕.card * m}) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.image_mono fun _ h => h.1))
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  let Y : ι → ℤ := fun i => Z i - ∑ F ∈ 𝓕, ⌊c F⌋ * F i
  have hY (i) : |Y i - ∑ F ∈ 𝓕, Int.fract (c F) * F i| ≤ ε := by
    convert hc i using 2; simp [-Int.self_sub_floor, Y, Int.fract, sub_mul]
  rw [show ofInt K Z = ofInt K Y + ∑ F ∈ 𝓕, (⌊c F⌋ : K) • ofInt K F by ext; simp [Y]]
  refine add_mem (Submodule.subset_span ⟨Y, ⟨near_iff.2 ⟨_, hY⟩, fun i => ?_⟩, rfl⟩)
    (sum_mem fun F hF => Submodule.smul_mem _ _ (Submodule.subset_span ⟨F, ⟨.of_mem hε hF, fun i => ?_⟩, rfl⟩))
  · have : |∑ F ∈ 𝓕, Int.fract (c F) * F i| ≤ 𝓕.card * m := by
      rw [← nsmul_eq_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun F hF => ?_)
      rw [abs_mul, Int.abs_fract]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (hm F hF i)
    linarith [(abs_sub_abs_le_abs_sub _ _).trans (hY i)]
  · have : (1 : ℝ) ≤ 𝓕.card := by exact_mod_cast card_pos.2 ⟨F, hF⟩
    nlinarith [hm F hF i, abs_nonneg (F i : ℝ)]

theorem nearSpan_map [Fintype ι] (hε : 0 ≤ ε) (A : κ → ι → ℤ) {m : ℝ} (hA : ∀ k, ∑ i, |(A k i : ℝ)| ≤ m)
    {𝓖 : Finset (κ → ℤ)}
    (h𝓖 : ∀ F ∈ 𝓕, ofInt ℝ (fun k => ∑ i, A k i * F i) ∈ Submodule.span ℝ (ofInt ℝ '' (𝓖 : Set (κ → ℤ))))
    {T : ι → K} (hT : T ∈ nearSpan K ε 𝓕) : (fun k => ∑ i, A k i * T i) ∈ nearSpan K (m * ε) 𝓖 := by
  refine (Submodule.span_le (p := (nearSpan K (m * ε) 𝓖).comap
    (Matrix.mulVecLin (Matrix.of fun k i => (A k i : K))))).2 ?_ hT
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  have : Near (m * ε) 𝓖 (ofInt ℝ fun k => ∑ i, A k i * Z i) := by
    refine ⟨_, sum_mem fun F hF => Submodule.smul_mem _ (c F) (h𝓖 F hF), fun k => ?_⟩
    calc _ = |∑ i, A k i * (Z i - ∑ F ∈ 𝓕, c F * F i)| := by
          congr 1; simp [mul_sub, mul_sum, sum_comm (s := 𝓕), mul_left_comm]
      _ ≤ ∑ i, |(A k i : ℝ)| * ε := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun i _ => by rw [abs_mul]; gcongr; exact hc i)
      _ ≤ _ := by rw [← sum_mul]; gcongr; exact hA k
  rw [SetLike.mem_coe, Submodule.mem_comap]
  convert this.mem (K := K) using 1
  ext; simp [Matrix.mulVec, dotProduct]

theorem nearSpan_reindex (f : κ → ι) {𝓖 : Finset (κ → ℤ)} (h𝓖 : ∀ F ∈ 𝓕, F ∘ f ∈ 𝓖) {T : ι → K}
    (hT : T ∈ nearSpan K ε 𝓕) : T ∘ f ∈ nearSpan K ε 𝓖 := by
  refine (Submodule.span_le (p := (nearSpan K ε 𝓖).comap (LinearMap.funLeft K K f))).2 ?_ hT
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hZ
  exact Near.mem (Z := Z ∘ f) ⟨_, sum_mem fun F hF => Submodule.smul_mem _ (c F)
    (Submodule.subset_span ⟨_, h𝓖 F hF, rfl⟩), fun k => by simpa using hc (f k)⟩

theorem nearSpan_tensor {𝓖 : Finset (κ → ℤ)} {𝓗 : Finset (ι × κ → ℤ)} {m m' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε')
    (hm : ∀ F ∈ 𝓕, ∀ i, |(F i : ℝ)| ≤ m) (hm' : ∀ G ∈ 𝓖, ∀ k, |(G k : ℝ)| ≤ m')
    (h𝓗 : ∀ F ∈ 𝓕, ∀ G ∈ 𝓖, (fun p : ι × κ => F p.1 * G p.2) ∈ 𝓗) {S : ι → K} {T : κ → K}
    (hS : S ∈ nearSpan K ε 𝓕) (hT : T ∈ nearSpan K ε' 𝓖) :
    (fun p : ι × κ => S p.1 * T p.2) ∈ nearSpan K (ε * (𝓖.card * m') + ε' * (𝓕.card * m) + 3 * ε * ε') 𝓗 := by
  rw [nearSpan_eq_small hε hm] at hS
  rw [nearSpan_eq_small hε' hm'] at hT
  let B : (ι → K) →ₗ[K] (κ → K) →ₗ[K] ι × κ → K :=
    (LinearMap.mul K (ι × κ → K)).compl₁₂ (LinearMap.funLeft K K Prod.fst) (LinearMap.funLeft K K Prod.snd)
  have := Submodule.apply_mem_map₂ B hS hT
  rw [Submodule.map₂_span_span] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨_, ⟨Y, ⟨hY, bY⟩, rfl⟩, _, ⟨Z, ⟨hZ, bZ⟩, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := near_iff.1 hY
  obtain ⟨d, hd⟩ := near_iff.1 hZ
  refine Submodule.subset_span ⟨fun p => Y p.1 * Z p.2, ⟨_, sum_mem fun F hF => sum_mem fun G hG =>
    Submodule.smul_mem _ (c F * d G) (Submodule.subset_span ⟨_, h𝓗 F hF G hG, rfl⟩), fun ⟨i, k⟩ => ?_⟩,
    by ext; simp [B, LinearMap.funLeft]⟩
  have e : ∑ F ∈ 𝓕, ∑ G ∈ 𝓖, c F * d G * (F i * G k) = (∑ F ∈ 𝓕, c F * F i) * ∑ G ∈ 𝓖, d G * G k := by
    simp only [sum_mul_sum, mul_mul_mul_comm]
  simp only [ofInt_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, e] at hc hd ⊢
  specialize hc i; specialize hd k
  generalize ∑ F ∈ 𝓕, c F * F i = u at *
  generalize ∑ G ∈ 𝓖, d G * G k = u' at *
  rw [show Y i * Z k - u * u' = (Y i - u) * Z k + (Z k - u') * Y i + -((Y i - u) * (Z k - u')) by ring]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_neg, abs_mul]
  linarith [mul_le_mul hc (bZ k) (abs_nonneg _) hε, mul_le_mul hd (bY i) (abs_nonneg _) hε',
    mul_le_mul hc hd (abs_nonneg _) hε]

end GaussianFoundations.Seed
end

-- CostComplexityMeasures/ApproximateSpans/BohrTransference.lean
section
noncomputable section
namespace GaussianFoundations.Cost.Dual
open Finset Seed Real

variable {ι α R K : Type*} [Fintype ι] [CommRing R] [Field K] {F : Finset (ι → ℤ)} {H H' m ε : ℝ}

def Hull (H : ℝ) (F : Finset (ι → ℤ)) (T : ι → R) : Prop :=
  ∀ ℓ : ι → ℤ, (∀ i, |(ℓ i : ℝ)| ≤ H) → (∀ f ∈ F, ∑ i, ℓ i * f i = 0) → ∑ i, (ℓ i : R) * T i = 0

lemma Hull.mono {T : ι → R} (h : Hull H F T) (hH : H' ≤ H) : Hull H' F T :=
  fun ℓ hℓ => h ℓ fun i => (hℓ i).trans hH

lemma Hull.comp {S : Type*} [CommRing S] {T : ι → R} (h : Hull H F T) (φ : R →+ S) :
    Hull H F fun i => φ (T i) := fun ℓ hℓ hF => by
  simpa only [← zsmul_eq_mul, map_sum, map_zsmul, map_zero] using congrArg φ (h ℓ hℓ hF)

def expTwoPiI₂ (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

lemma expTwoPiI_add₁₁ (x y : ℝ) : expTwoPiI₂ (x + y) = expTwoPiI₂ x * expTwoPiI₂ y := by
  simp only [expTwoPiI₂, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] lemma expTwoPiI_zero₅ : expTwoPiI₂ 0 = 1 := by simp [expTwoPiI₂]

@[simp] lemma norm_expTwoPiI₉ (x : ℝ) : ‖expTwoPiI₂ x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma expTwoPiI_sum₄ (s : Finset α) (x : α → ℝ) : expTwoPiI₂ (∑ i ∈ s, x i) = ∏ i ∈ s, expTwoPiI₂ (x i) := by
  induction s using Finset.cons_induction <;> simp [expTwoPiI_add₁₁, *]

lemma expTwoPiI_pow₂ (x : ℝ) (n : ℕ) : expTwoPiI₂ x ^ n = expTwoPiI₂ (n * x) := by
  simpa using (expTwoPiI_sum₄ (range n) fun _ => x).symm

lemma exponential_int (n : ℤ) : expTwoPiI₂ n = 1 := by
  rw [← Complex.exp_int_mul_two_pi_mul_I n, expTwoPiI₂]; congr 1; push_cast; ring

lemma integral_expTwoPiI₂ (n : ℤ) : ∫ t in (0 : ℝ)..1, expTwoPiI₂ (n * t) = if n = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  have e (t : ℝ) : expTwoPiI₂ (n * t) = Complex.exp (n * (2 * π * Complex.I) * t) := by
    rw [expTwoPiI₂]; congr 1; push_cast; ring
  simp only [e]
  rw [integral_exp_mul_complex (by simp [h])]
  simp [Complex.exp_int_mul_two_pi_mul_I]

lemma norm_constant_le (s : Finset α) (c : α → ℂ) (n : α → ℤ) {B : ℝ}
    (h : ∀ t : ℝ, ‖∑ a ∈ s, c a * expTwoPiI₂ (n a * t)‖ ≤ B) : ‖∑ a ∈ s with n a = 0, c a‖ ≤ B := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) fun t _ => h t
  rw [intervalIntegral.integral_finsetSum fun a _ =>
    Continuous.intervalIntegrable (by unfold expTwoPiI₂; fun_prop) _ _] at this
  simpa [intervalIntegral.integral_const_mul, integral_expTwoPiI₂, sum_filter] using this

lemma norm_mean_le (s : Finset α) (c : α → ℂ) (ℓ : α → ι → ℤ) {B : ℝ}
    (h : ∀ u ∈ Submodule.span ℝ (ofInt ℝ '' (F : Set (ι → ℤ))),
      ‖∑ a ∈ s, c a * expTwoPiI₂ (∑ i, ℓ a i * u i)‖ ≤ B) :
    ‖∑ a ∈ s with ∀ f ∈ F, ∑ i, ℓ a i * f i = 0, c a‖ ≤ B := by
  induction F using Finset.cons_induction generalizing s with
  | empty => simpa using h
  | cons f F hf ih =>
    convert ih {a ∈ s | ∑ i, ℓ a i * f i = 0} (fun u hu => norm_constant_le _ _ _ fun t => ?_)
      using 3
    · ext; simp [and_assoc]
    convert h (u + t • ofInt ℝ f) (add_mem (Submodule.span_mono (Set.image_mono (by simp)) hu)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, by simp, rfl⟩))) using 3 with a
    rw [mul_assoc, ← expTwoPiI_add₁₁]; congr 2
    push_cast
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp; ring

lemma norm_wave_add_one_sq_le (x : ℝ) : ‖expTwoPiI₂ x + 1‖ ^ 2 ≤ 4 * exp (-(4 * (x - round x) ^ 2)) := by
  have e : expTwoPiI₂ x = expTwoPiI₂ (x - round x) := by
    conv_lhs => rw [← sub_add_cancel x (round x), expTwoPiI_add₁₁, exponential_int, mul_one]
  have h := abs_sub_round x
  rw [e]; generalize x - round x = y at h
  have h1 := cos_le_one_sub_mul_cos_sq (x := 2 * π * y) (by
    rw [abs_mul, abs_of_pos (by positivity)]; nlinarith [pi_pos])
  have h2 : 2 / π ^ 2 * (2 * π * y) ^ 2 = 8 * y ^ 2 := by field_simp; ring
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [expTwoPiI₂, Complex.add_re, Complex.add_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
  nlinarith [sin_sq_add_cos_sq (2 * π * y), add_one_le_exp (-(4 * y ^ 2))]

lemma Hull.near {x : ι → ℝ} {n : ℕ} (h : Hull n F x) (hε : 0 ≤ ε)
    (hn : (2 * n + 1 : ℝ) ^ Fintype.card ι < exp (4 * ε ^ 2) ^ n) :
    ∃ Z : ι → ℤ, Seed.Near ε F (x - ofInt ℝ Z) := by
  classical
  by_contra! hZ
  let s := Fintype.piFinset fun _ : ι => range (2 * n + 1)
  let w (a : ι → ℕ) : ℕ := ∏ i, (2 * n).choose (a i)
  let ℓ (a : ι → ℕ) (i : ι) : ℤ := n - a i
  have key := norm_mean_le (F := F) s (fun a => w a * expTwoPiI₂ (-∑ i, ℓ a i * x i)) ℓ
    (B := (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n) fun u hu => by
      obtain ⟨i, hi⟩ : ∃ i, ε < |x i - u i - round (x i - u i)| := by
        by_contra! h
        exact hZ (fun i => round (x i - u i)) ⟨u, hu, fun i => by simpa [sub_right_comm] using h i⟩
      have e : ∑ a ∈ s, w a * expTwoPiI₂ (-∑ i, ℓ a i * x i) * expTwoPiI₂ (∑ i, ℓ a i * u i) =
          ∏ i, (expTwoPiI₂ (x i - u i) + 1) ^ (2 * n) * expTwoPiI₂ (-(n * (x i - u i))) := by
        simp only [add_pow, sum_mul, prod_univ_sum]
        refine sum_congr rfl fun a _ => ?_
        simp only [w, Nat.cast_prod, ← sum_neg_distrib, expTwoPiI_sum₄, ← prod_mul_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [one_pow, mul_one, mul_comm (_ ^ _), expTwoPiI_pow₂, mul_assoc, mul_assoc, ← expTwoPiI_add₁₁,
          ← expTwoPiI_add₁₁]
        congr 2; simp [ℓ]; ring
      simp only [e, norm_prod, norm_mul, norm_expTwoPiI₉, mul_one, norm_pow, pow_mul]
      rw [prod_pow]
      gcongr
      refine le_trans (b := ∏ i, 4 * exp (-(4 * (x i - u i - round (x i - u i)) ^ 2)))
        (by gcongr; exact norm_wave_add_one_sq_le _) ?_
      rw [prod_mul_distrib, prod_const, card_univ, ← exp_sum, sum_neg_distrib, ← mul_sum]
      gcongr
      refine le_trans ?_ (single_le_sum (fun i _ => sq_nonneg _) (mem_univ i))
      rw [← sq_abs (_ - _)]; gcongr
  rw [sum_congr rfl (g := fun a => (w a : ℂ)) fun a ha => by
    simp only [mem_filter, s, Fintype.mem_piFinset, mem_range] at ha
    rw [h (ℓ a) (fun i => ?_) ha.2]; simp
    have : |ℓ a i| ≤ n := by have := ha.1 i; simp only [ℓ, abs_le]; omega
    exact_mod_cast this, ← Nat.cast_sum, Complex.norm_natCast] at key
  have h1 : ((2 * n).choose n : ℝ) ^ Fintype.card ι ≤
      (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n := by
    refine le_trans ?_ key
    rw [← Nat.cast_pow, Nat.cast_le]
    refine le_trans (by simp [w]) (single_le_sum (f := w) (fun _ _ => Nat.zero_le _)
      (a := fun _ => n) ?_)
    simp [s, ℓ]; omega
  have h2 : (4 : ℝ) ^ n ≤ (2 * n + 1) * (2 * n).choose n := by
    exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n
  refine lt_irrefl (((4 : ℝ) ^ n) ^ Fintype.card ι) ?_
  calc _ ≤ (2 * n + 1 : ℝ) ^ Fintype.card ι * ((2 * n).choose n : ℝ) ^ Fintype.card ι := by
        rw [← mul_pow]; gcongr
    _ ≤ (2 * n + 1 : ℝ) ^ Fintype.card ι * (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n := by gcongr
    _ < exp (4 * ε ^ 2) ^ n * (4 ^ Fintype.card ι * exp (-(4 * ε ^ 2))) ^ n := by gcongr
    _ = _ := by rw [← mul_pow, mul_left_comm, ← exp_add]; simp [← pow_mul, mul_comm]

theorem Hull.rounds {x : ι → ℝ} (h : Hull (m ^ 7) F x) (hm : 2 ≤ m) (hι : Fintype.card ι ≤ m) :
    Rounds m⁻¹ F x := fun μ => by
  have h6 : 1 ≤ m ^ 6 := one_le_pow₀ (by linarith)
  have h3 : 0 < m ^ 3 := by positivity
  have hn := Nat.ceil_lt_add_one (a := m ^ 6) (by positivity)
  refine Hull.near (n := ⌈m ^ 6⌉₊) ((h.comp (.mulLeft μ)).mono (by nlinarith)) (by positivity) ?_
  calc _ ≤ (exp (3 / 2 * m ^ 3) ^ 2) ^ Fintype.card ι := by
        gcongr
        have : 1 ≤ m ^ 3 := one_le_pow₀ (by linarith)
        nlinarith [add_one_le_exp (3 / 2 * m ^ 3)]
    _ < _ := by
        simp only [← exp_nat_mul, exp_lt_exp]
        calc _ < m * (4 * m ^ 3) := by push_cast; nlinarith
          _ = m ^ 6 * (4 * m⁻¹ ^ 2) := by field_simp
          _ ≤ _ := by gcongr; exact Nat.le_ceil _

theorem Hull.mem_nearSpan [CharZero K] {T : ι → K} (h : Hull ((3 * m) ^ 7) F T) (hm : 1 ≤ m)
    (hι : Fintype.card ι ≤ m) : T ∈ nearSpan K m⁻¹ F := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have key (j) : (fun i => b.repr (T i) j) ∈ nearSpan ℚ m⁻¹ F := by
    have := mem_of_rounds (by positivity) (((h.comp (b.coord j).toAddMonoidHom).comp
      (Rat.castHom ℝ).toAddMonoidHom).rounds (by linarith) (by linarith))
    rwa [show 3 * (3 * m)⁻¹ = m⁻¹ by field_simp] at this
  convert sum_mem (t := univ.biUnion fun i => (b.repr (T i)).support) fun j _ =>
    nearSpan_comp (LinearMap.toSpanSingleton ℚ K (b j)).toAddMonoidHom (key j)
  ext i
  conv_lhs => rw [← b.linearCombination_repr (T i), Finsupp.linearCombination_apply]
  rw [Finset.sum_apply]
  exact Finsupp.sum_of_support_subset _
    (subset_biUnion_of_mem (fun i => (b.repr (T i)).support) (mem_univ i)) _ (by simp)

theorem hull_of_mem_nearSpan {T : ι → K} (h : T ∈ nearSpan K ε F)
    (hε : Fintype.card ι * (H * ε) < 1) : Hull H F T := fun ℓ hℓ hF => by
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp [mul_add, sum_add_distrib, hx, hy]
  | smul a x _ hx => simp [mul_left_comm _ a, ← mul_sum, hx]
  | mem _ h =>
    obtain ⟨Z, hZ, rfl⟩ := h
    obtain ⟨c, hc⟩ := near_iff.1 hZ
    have e : ∑ i, ℓ i * ∑ f ∈ F, c f * f i = 0 := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_eq_zero fun f hf => ?_
      have : ∑ i, (ℓ i * f i : ℝ) = 0 := by exact_mod_cast hF f hf
      simp [mul_left_comm _ (c f), ← mul_sum, this]
    have : |∑ i, ℓ i * (Z i - ∑ f ∈ F, c f * f i)| < 1 := by
      refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (H * ε) fun i _ => ?_)).trans_lt
        (by simpa using hε)
      rw [abs_mul]
      exact mul_le_mul (hℓ i) (hc i) (abs_nonneg _) ((abs_nonneg _).trans (hℓ i))
    simp only [mul_sub, sum_sub_distrib, e, sub_zero] at this
    have : ∑ i, ℓ i * Z i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    simpa using congrArg (Int.cast (R := K)) this

end GaussianFoundations.Cost.Dual
end
end

-- CostComplexityMeasures/ApproximateSpans/TensorProduct.lean
section
namespace GaussianFoundations.Cost
open Matrix Kronecker

theorem Dual.near_iff_hull {α β ι R : Type} [Fintype α] [Fintype β] [Fintype ι] [CommRing R]
    (e : ι ≃ α × β) {H : ℝ} {F : Finset (Matrix α β ℤ)} {T : Matrix α β R} :
    Near H F T ↔ Dual.Hull H (F.image fun f i => f (e i).1 (e i).2) fun i => T (e i).1 (e i).2 := by
  have h {R : Type} [CommRing R] (ℓ : Matrix α β ℤ) (T : Matrix α β R) :
      pair ℓ T = ∑ i, (ℓ (e i).1 (e i).2 : R) * T (e i).1 (e i).2 := by
    rw [pair, ← Fintype.sum_prod_type', ← e.sum_comp]
  simp only [Near, Dual.Hull, Finset.forall_mem_image, h]
  exact ⟨fun h ℓ hℓ => by simpa using h (.of fun a b => ℓ (e.symm (a, b))) fun _ _ => hℓ _,
    fun h ℓ hℓ => h _ fun _ => hℓ _ _⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem near_kronecker : ∃ C : ℕ, ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [Field K] [CharZero K] {m : ℝ} {F : Finset (Matrix α β ℤ)}
    {F' : Finset (Matrix α' β' ℤ)} {G : Finset (Matrix (α × α') (β × β') ℤ)} {T : Matrix α β K}
    {T' : Matrix α' β' K}, 2 ≤ m → Fintype.card (α × β) ≤ m → Fintype.card (α' × β') ≤ m →
    F.card ≤ m → F'.card ≤ m → (∀ f ∈ F, Bdd m f) → (∀ f ∈ F', Bdd m f) →
    (∀ f ∈ F, ∀ f' ∈ F', f ⊗ₖ f' ∈ G) → Near (m ^ C) F T → Near (m ^ C) F' T' →
    Near m G (T ⊗ₖ T') := by
  refine ⟨70, ?_⟩
  intro α β α' β' K _ _ _ _ _ _ m F F' G T T' hm h1 h2 hF hF' bF bF' hG hT hT'
  have m1 : 1 ≤ m := by linarith
  have hC : (3 * m ^ 8) ^ 7 ≤ m ^ 70 :=
    calc _ ≤ (m ^ 2 * m ^ 8) ^ 7 := by gcongr; nlinarith
      _ = _ := by ring
  have m8 : m ≤ m ^ 8 := le_self_pow₀ m1 (by simp)
  have a := (((Dual.near_iff_hull (.refl _)).1 hT).mono hC).mem_nearSpan (m1.trans m8) (h1.trans m8)
  have b := (((Dual.near_iff_hull (.refl _)).1 hT').mono hC).mem_nearSpan (m1.trans m8) (h2.trans m8)
  refine (Dual.near_iff_hull (Equiv.prodProdProdComm α β α' β')).2 (Dual.hull_of_mem_nearSpan
    (Seed.nearSpan_tensor (m := m) (m' := m) (by positivity) (by positivity) ?_ ?_ ?_ a b) ?_)
  · exact Finset.forall_mem_image.2 fun f hf _ => bF f hf _ _
  · exact Finset.forall_mem_image.2 fun f hf _ => bF' f hf _ _
  · exact Finset.forall_mem_image.2 fun f hf => Finset.forall_mem_image.2 fun f' hf' =>
      Finset.mem_image.2 ⟨_, hG f hf f' hf', rfl⟩
  have h3 : (m ^ 8)⁻¹ ≤ m * m := (inv_le_one_of_one_le₀ (m1.trans m8)).trans (by nlinarith)
  rw [Fintype.card_prod, Nat.cast_mul]
  calc _ ≤ m * m * (m * ((m ^ 8)⁻¹ * (m * m) + (m ^ 8)⁻¹ * (m * m) + 3 * (m ^ 8)⁻¹ * (m * m))) := by
        gcongr <;> exact (Nat.cast_le.2 Finset.card_image_le).trans ‹_›
    _ = 5 / m ^ 3 := by field_simp; ring
    _ ≤ 5 / 2 ^ 3 := by gcongr
    _ < 1 := by norm_num

end GaussianFoundations.Cost
end

-- CostComplexityMeasures/ComplexityCalculus/Expansion.lean
section
noncomputable section
namespace GaussianFoundations.Cost
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Kronecker

abbrev Pol (K : Type) [Field K] := AddMonoidAlgebra K ℝ

variable {K α β α' β' J R : Type} [Field K] [CommRing R] {v : AbsoluteValue K ℝ}
  {κ r r' H H' d d' c : ℝ}

def HasLogSizeLe (v : AbsoluteValue K ℝ) (κ r : ℝ) (x : K) : Prop := x ≠ 0 → κ * log (v x) ≤ r

namespace HasLogSizeLe
variable {x y : K}

@[simp] lemma zero : HasLogSizeLe v κ r 0 := fun h => (h rfl).elim

lemma mono (h : HasLogSizeLe v κ r x) (hr : r ≤ r') : HasLogSizeLe v κ r' x := fun h0 => (h h0).trans hr

lemma mul (h : HasLogSizeLe v κ r x) (h' : HasLogSizeLe v κ r' y) : HasLogSizeLe v κ (r + r') (x * y) := fun h0 => by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h0
  rw [map_mul, Real.log_mul (v.ne_zero a) (v.ne_zero b)]; linarith [h a, h' b]

lemma sum {s : Finset J} {f : J → K} (h : ∀ u ∈ s, HasLogSizeLe v κ r (f u)) (hκ : 0 ≤ κ) (hc : s.card ≤ exp c) :
    HasLogSizeLe v κ (r + κ * c) (∑ u ∈ s, f u) := fun h0 => by
  obtain ⟨w, hw, w0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨u, hu, hm⟩ := s.exists_max_image (fun u => v (f u)) ⟨w, hw⟩
  have u0 : 0 < v (f u) := (v.pos w0).trans_le (hm w hw)
  have h1 : v (∑ u ∈ s, f u) ≤ exp c * v (f u) :=
    (v.sum_le _ _).trans ((Finset.sum_le_sum hm).trans (by simp; gcongr))
  have h2 := Real.log_le_log (v.pos h0) h1
  rw [Real.log_mul (by positivity) u0.ne', Real.log_exp] at h2
  nlinarith [h u hu (v.pos_iff.1 u0)]

lemma int {z : ℤ} (hκ : 0 ≤ κ) (h : |(z : ℝ)| ≤ exp c) : HasLogSizeLe v κ (κ * c) (z : K) := by
  have := sum (v := v) (r := 0) (c := c) (s := .range z.natAbs) (f := fun _ => 1)
    (by simp [HasLogSizeLe]) hκ (by simpa)
  rcases Int.natAbs_eq z with e | e <;> rw [e] <;> generalize z.natAbs = n at this <;>
    simpa [HasLogSizeLe] using this

end HasLogSizeLe

open Classical in
def sel (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β) [Fintype J]
    (T : Matrix α β R) : Matrix α' β' R :=
  .of fun a b => ∑ u, if P u a b then T (f u a b) (g u a b) else 0

variable [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

lemma Near.mono {F : Finset (Matrix α β ℤ)} {T : Matrix α β R} (h : Near H F T) (hH : H' ≤ H) :
    Near H' F T := fun ℓ hℓ => h ℓ (hℓ.mono hH)

open Classical in
private def selRow [Fintype J]
    (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β)
    (ℓ : Matrix α' β' ℤ) : Matrix α β ℤ :=
  Matrix.of fun x y => ∑ w : α' × β' × J,
    if (f w.2.2 w.1 w.2.1, g w.2.2 w.1 w.2.1) = (x, y) then
      if P w.2.2 w.1 w.2.1 then ℓ w.1 w.2.1 else 0 else 0

private lemma selRow_pair [Fintype J]
    (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β)
    (ℓ : Matrix α' β' ℤ) (S : Matrix α β R) :
    pair (selRow P f g ℓ) S = pair ℓ (sel P f g S) := by
  classical
  rw [pair, ← Fintype.sum_prod_type']
  simp only [selRow, Matrix.of_apply, Int.cast_sum, Finset.sum_mul, Prod.mk.eta]
  rw [Finset.sum_comm]
  simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [pair, sel, Fintype.sum_prod_type, Finset.mul_sum]

private lemma selRow_bdd [Fintype J]
    (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β)
    (ℓ : Matrix α' β' ℤ) (hℓ : Bdd H ℓ) (hH : 0 ≤ H) (hc : card (α' × β' × J) ≤ c) :
    Bdd (H * c) (selRow P f g ℓ) := by
  classical
  intro x y
  simp only [selRow, Matrix.of_apply]
  refine abs_sum_le_card (fun w => ?_) hH hc
  by_cases he : (f w.2.2 w.1 w.2.1, g w.2.2 w.1 w.2.1) = (x, y)
  · rw [if_pos he]
    by_cases hp : P w.2.2 w.1 w.2.1
    · rw [if_pos hp]; exact hℓ w.1 w.2.1
    · rw [if_neg hp, Int.cast_zero, abs_zero]; exact hH
  · rw [if_neg he, Int.cast_zero, abs_zero]; exact hH

protected lemma Near.sel [Fintype J] {F : Finset (Matrix α β ℤ)} {G : Finset (Matrix α' β' ℤ)}
    {T : Matrix α β R} (h : Near (H * c) F T) (hH : 0 ≤ H) (hc : card (α' × β' × J) ≤ c)
    (P : J → α' → β' → Prop) (f : J → α' → β' → α) (g : J → α' → β' → β)
    (hG : ∀ S ∈ F, sel P f g S ∈ G) : Near H G (sel P f g T) := by
  intro ℓ hℓ hF
  rw [← selRow_pair]
  apply h _ (selRow_bdd P f g ℓ hℓ hH hc)
  intro S hS
  rw [selRow_pair, hF _ (hG S hS)]

def HasBoundedExpansion (v : AbsoluteValue K ℝ) (κ H d : ℝ) (𝒩 : ℝ → Matrix α β ℤ → Prop) (T : Matrix α β (Pol K)) :
    Prop :=
  ∃ (I : Type) (_ : Fintype I) (e : I → ℝ) (S : I → Matrix α β K), card I ≤ exp d ∧
    (∀ a b, T a b = ∑ i, single (e i) (S i a b)) ∧ ∀ i, ∃ r F, (∀ a b, HasLogSizeLe v κ r (S i a b)) ∧
      Near (exp H) F (S i) ∧ F.card ≤ exp d ∧ ∀ f ∈ F, 𝒩 (e i - r) f

namespace HasBoundedExpansion
variable {𝒩 𝒩₁ : ℝ → Matrix α β ℤ → Prop} {𝒩' : ℝ → Matrix α' β' ℤ → Prop} {T : Matrix α β (Pol K)}

lemma mono (h : HasBoundedExpansion v κ H d 𝒩 T) (hH : H' ≤ H) (hd : d ≤ d') (hN : ∀ y f, 𝒩 y f → 𝒩₁ y f) :
    HasBoundedExpansion v κ H' d' 𝒩₁ T := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, S, hI.trans (by gcongr), hT, fun i => ?_⟩
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i
  exact ⟨r, F, h1, h2.mono (by gcongr), h3.trans (by gcongr), fun f hf => hN _ _ (h4 f hf)⟩

lemma of_near {Z : Matrix α β ℤ} {F : Finset (Matrix α β ℤ)} (h : Near (exp H) F Z)
    (hZ : Bdd (exp c) Z) (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hF : F.card ≤ exp d)
    (hN : ∀ f ∈ F, 𝒩 (-(κ * c)) f) : HasBoundedExpansion v κ H d 𝒩 (Z.map (Int.cast : ℤ → Pol K)) := by
  refine ⟨Unit, inferInstance, 0, fun _ => Z.map Int.cast, by simpa, fun a b => ?_, fun _ =>
    ⟨κ * c, F, fun a b => .int hκ (hZ a b), fun ℓ h1 h2 => ?_, hF, by simpa⟩⟩
  · simp [AddMonoidAlgebra.intCast_def]
  · simpa [pair] using congrArg (Int.cast : ℤ → K) (h ℓ h1 h2)

lemma smul (h : HasBoundedExpansion v κ H d 𝒩 T) {x : K} (hx : HasLogSizeLe v κ r x) (a : ℝ)
    (hN : ∀ y f, 𝒩 y f → 𝒩₁ (y + (a - r)) f) : HasBoundedExpansion v κ H d 𝒩₁ ((single a x : Pol K) • T) := by
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, fun i => a + e i, fun i => x • S i, hI, fun _ _ => ?_, fun i => ?_⟩
  · simp [hT, Finset.mul_sum]
  obtain ⟨r', F, h1, h2, h3, h4⟩ := h i
  refine ⟨r + r', F, fun _ _ => hx.mul (h1 _ _), fun ℓ a b => ?_, h3, fun f hf => ?_⟩
  · simpa only [pair, Finset.mul_sum, mul_zero, mul_left_comm, Matrix.smul_apply, smul_eq_mul]
      using congrArg (x * ·) (h2 ℓ a b)
  · convert hN _ _ (h4 f hf) using 1; ring

lemma sum {s : Finset J} {T : J → Matrix α β (Pol K)} (h : ∀ u ∈ s, HasBoundedExpansion v κ H d 𝒩 (T u))
    (hs : s.card ≤ exp d) (hd : 0 ≤ d) : HasBoundedExpansion v κ H (d + d) 𝒩 (∑ u ∈ s, T u) := by
  choose I _ e S hI hT h using fun u : s => h u u.2
  refine ⟨Σ u, I u, inferInstance, fun i => e i.1 i.2, fun i => S i.1 i.2, ?_, fun a b => ?_,
    fun i => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, Real.exp_add]
    exact (Finset.sum_le_sum fun u _ => hI u).trans (by simp; gcongr)
  · rw [Matrix.sum_apply, ← s.sum_coe_sort, Fintype.sum_sigma]; simp only [hT]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1 i.2
  exact ⟨r, F, h1, h2, h3.trans (by simpa), h4⟩

protected lemma sel [Fintype J] (h : HasBoundedExpansion v κ (H + c) d 𝒩 T) (hκ : 0 ≤ κ)
    (hc : card (α' × β' × J) ≤ exp c) (hJ : card J ≤ exp r) (P : J → α' → β' → Prop)
    (f : J → α' → β' → α) (g : J → α' → β' → β) (hN : ∀ y S, 𝒩 y S → 𝒩' (y - κ * r) (sel P f g S)) :
    HasBoundedExpansion v κ H d 𝒩' (sel P f g T) := by
  classical
  obtain ⟨I, _, e, S, hI, hT, h⟩ := h
  refine ⟨I, _, e, fun i => sel P f g (S i), hI, fun a b => ?_, fun i => ?_⟩
  · simp only [sel, Matrix.of_apply, ← AddMonoidAlgebra.singleAddHom_apply, map_sum]
    rw [Finset.sum_comm]; congr! 1; split_ifs <;> simp [hT]
  obtain ⟨r', F, h1, h2, h3, h4⟩ := h i
  rw [Real.exp_add] at h2
  refine ⟨r' + κ * r, F.image (sel P f g), fun a b => HasLogSizeLe.sum (fun u _ => ?_) hκ hJ,
    h2.sel (by positivity) hc _ _ _ fun _ => Finset.mem_image_of_mem _,
    le_trans (by exact_mod_cast Finset.card_image_le) h3, Finset.forall_mem_image.2 fun f hf => ?_⟩
  · split_ifs; exacts [h1 _ _, .zero]
  · rw [← sub_sub]; exact hN _ _ (h4 f hf)

lemma kronecker : ∃ C : ℝ, ∀ {α β α' β' K : Type} [Fintype α] [Fintype β] [Fintype α']
    [Fintype β'] [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {κ H d : ℝ} {𝒩 𝒩'}
    {T : Matrix α β (Pol K)} {T' : Matrix α' β' (Pol K)}, HasBoundedExpansion v κ (C * H) d 𝒩 T →
    HasBoundedExpansion v κ (C * H) d 𝒩' T' → 1 ≤ H → d ≤ H → card (α × β) ≤ exp H → card (α' × β') ≤ exp H →
    (∀ y f, 𝒩 y f → Bdd (exp H) f) → (∀ y f, 𝒩' y f → Bdd (exp H) f) →
    HasBoundedExpansion v κ H (d + d) (fun z g => ∃ y y' f f', 𝒩 y f ∧ 𝒩' y' f' ∧ z = y + y' ∧ g = f ⊗ₖ f')
      (T ⊗ₖ T') := by
  classical
  obtain ⟨C, hC⟩ := near_kronecker
  refine ⟨C, ?_⟩
  rintro α β α' β' K _ _ _ _ _ _ v κ H d 𝒩 𝒩' T T' ⟨I, _, e, S, hI, hT, h⟩
    ⟨I', _, e', S', hI', hT', h'⟩ hH hd c c' b b'
  refine ⟨I × I', inferInstance, fun i => e i.1 + e' i.2, fun i => S i.1 ⊗ₖ S' i.2, ?_,
    fun a b => ?_, fun i => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, Real.exp_add]; gcongr
  · simp [hT, hT', Finset.sum_mul_sum, Fintype.sum_prod_type]
  obtain ⟨r, F, h1, h2, h3, h4⟩ := h i.1
  obtain ⟨r', F', g1, g2, g3, g4⟩ := h' i.2
  rw [Real.exp_nat_mul] at h2 g2
  refine ⟨r + r', .image₂ (· ⊗ₖ ·) F F', fun _ _ => (h1 _ _).mul (g1 _ _),
    hC (by linarith [Real.add_one_le_exp H]) c c' (h3.trans (by gcongr)) (g3.trans (by gcongr))
      (fun f hf => b _ _ (h4 f hf)) (fun f hf => b' _ _ (g4 f hf))
      (fun _ h _ h' => Finset.mem_image₂_of_mem h h') h2 g2, ?_,
    Finset.forall_mem_image₂.2 fun f hf f' hf' => ⟨_, _, _, _, h4 f hf, g4 f' hf', by ring, rfl⟩⟩
  refine (Nat.cast_le.2 (Finset.card_image₂_le ..)).trans ?_
  rw [Nat.cast_mul, Real.exp_add]; gcongr

end HasBoundedExpansion

lemma exists_cover (E : Type) [Fintype E] [Nonempty E] {n : ℕ} (h : card E ≤ n) (τ : ℝ) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ 2 * n ∧ Nonempty (Fin n ↪ E × Fin q) ∧
      τ * (log (card E) + log q) ≤ τ * log n + |τ| * log 2 := by
  have hE : 0 < card E := Fintype.card_pos
  have hn : 0 < n := by omega
  have h1 : n ≤ card E * (n / card E + 1) := (Nat.lt_mul_div_succ n hE).le
  have h2 : card E * (n / card E + 1) ≤ 2 * n := by nlinarith [Nat.mul_div_le n (card E)]
  generalize n / card E + 1 = q at h1 h2
  have hq : 0 < q := Nat.pos_of_mul_pos_left (hn.trans_le h1)
  refine ⟨q, hq, by norm_cast; nlinarith, Function.Embedding.nonempty_of_card_le (by simpa), ?_⟩
  have l1 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h1)
  have l2 := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 h2)
  simp (disch := positivity) only [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul] at l1 l2
  nlinarith [le_abs_self τ, abs_nonneg τ]

lemma HasBoundedExpansion.enlarge {A B A' B' E E' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [Fintype E] [Fintype E'] [Nonempty E] [Nonempty E'] [DecidableEq E] [DecidableEq E']
    {τ ρ ρ' b x : ℝ} {n : ℕ} {T : Arr A B A' B' (Pol K)}
    (h : HasBoundedExpansion v κ (H + c) d (fun y => Net τ ρ ρ' b (x + y)) (tens T (1 : Arr E E' E E' (Pol K))))
    (hκ : 0 ≤ κ) (hE : card E ≤ n) (hE' : card E' ≤ n)
    (hc : card (((A' × Fin n) × B' × Fin n) × ((A × Fin n) × B × Fin n) × Unit) ≤ exp c) :
    HasBoundedExpansion v κ H d (fun y => Net τ ρ ρ' (b * (2 * n * (2 * n)))
      (x + τ * (2 * log n - log (card E) - log (card E')) + 2 * |τ| * log 2 + y)) (spare n T) := by
  obtain ⟨q, hq, q2, ⟨e⟩, l⟩ := exists_cover E hE τ
  obtain ⟨q', hq', q2', ⟨e'⟩, l'⟩ := exists_cover E' hE' τ
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero q' := ⟨hq'.ne'⟩
  convert h.sel (J := Unit) (r := 0) hκ hc (by simp)
    (fun _ i j => (e i.1.2).2 = (e j.1.2).2 ∧ (e' i.2.2).2 = (e' j.2.2).2)
    (fun _ i _ => ((i.1.1, (e i.1.2).1), i.2.1, (e' i.2.2).1))
    (fun _ _ i => ((i.1.1, (e i.1.2).1), i.2.1, (e' i.2.2).1)) fun y S hS => ?_ using 1
  · refine Matrix.ext fun i j => ?_
    simp only [spare, tens, sel, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      ← e.injective.eq_iff (a := i.1.2), ← e'.injective.eq_iff (a := i.2.2), Prod.ext_iff,
      Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> first | rfl | exact mul_zero _ | tauto
  · have b1 := hS.one_le
    have := (hS.tens (Net.one (A := Fin q) (B := Fin q'))).sum_pull (J := Unit) ⊤ ⊤
      (fun _ (a : A × Fin n) => ((a.1, (e a.2).1), (e a.2).2))
      (fun _ (a : B × Fin n) => ((a.1, (e' a.2).1), (e' a.2).2))
      (fun _ (a : A' × Fin n) => ((a.1, (e a.2).1), (e a.2).2))
      (fun _ (a : B' × Fin n) => ((a.1, (e' a.2).1), (e' a.2).2))
    convert this.mono ?_ ?_ using 1
    · ext i j; simp [sel, pull, tens, Matrix.one_apply]
    · simp; gcongr
    · simp; linarith

end GaussianFoundations.Cost
end
end

-- PlanarCrossing/Trees/NetworksOnWirings.lean
section
open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

section Few

variable {M M' ι : Type} [AddCommMonoid M] [AddCommMonoid M'] {S S₁ : Set M} {S' : Set M'} {s s' : ℕ} {T T' : M}

def IsSumOfAtMost (S : Set M) (s : ℕ) (T : M) : Prop := ∃ l : Multiset M, l.card ≤ s ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = T

lemma IsSumOfAtMost.zero : IsSumOfAtMost S s 0 := ⟨0, by simp⟩

lemma IsSumOfAtMost.of_mem (h : T ∈ S) : IsSumOfAtMost S 1 T := ⟨{T}, by simpa⟩

lemma IsSumOfAtMost.le (h : IsSumOfAtMost S s T) (hs : s ≤ s') : IsSumOfAtMost S s' T := h.imp fun _ h => ⟨h.1.trans hs, h.2⟩

lemma IsSumOfAtMost.subset (h : IsSumOfAtMost S s T) (hS : S ⊆ S₁) : IsSumOfAtMost S₁ s T := h.imp fun _ h => ⟨h.1, fun a ha => hS (h.2.1 a ha), h.2.2⟩

lemma IsSumOfAtMost.add (h : IsSumOfAtMost S s T) (h' : IsSumOfAtMost S s' T') : IsSumOfAtMost S (s + s') (T + T') := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  obtain ⟨l', h1', h2', rfl⟩ := h'
  exact ⟨l + l', by simp; omega, fun a ha => (Multiset.mem_add.1 ha).elim (h2 a) (h2' a), by simp⟩

lemma IsSumOfAtMost.sum {u : Finset ι} {f : ι → M} (h : ∀ i ∈ u, IsSumOfAtMost S s (f i)) : IsSumOfAtMost S (u.card * s) (∑ i ∈ u, f i) := by
  induction u using Finset.cons_induction with
  | empty => exact .zero
  | cons a u ha ih =>
    rw [forall_mem_cons] at h
    rw [sum_cons, card_cons]
    exact (h.1.add (ih h.2)).le (by linarith)

lemma IsSumOfAtMost.of_sum [Fintype ι] {f : ι → M} (h : ∀ i, f i ∈ S) (hs : Fintype.card ι ≤ s) (hT : T = ∑ i, f i) : IsSumOfAtMost S s T :=
  hT ▸ (IsSumOfAtMost.sum fun i _ => .of_mem (h i)).le (by simpa)

lemma IsSumOfAtMost.bind (h : IsSumOfAtMost S s T) (f : M →+ M') (hf : ∀ a ∈ S, IsSumOfAtMost S' s' (f a)) : IsSumOfAtMost S' (s * s') (f T) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine IsSumOfAtMost.le ?_ (Nat.mul_le_mul_right _ h1)
  clear h1
  induction l using Multiset.induction with
  | empty => simpa using IsSumOfAtMost.zero
  | cons a l ih =>
    rw [Multiset.forall_mem_cons] at h2
    rw [Multiset.sum_cons, map_add, Multiset.card_cons]
    exact ((hf a h2.1).add (ih h2.2)).le (by linarith)

lemma IsSumOfAtMost.trans (h : IsSumOfAtMost S s T) (hf : ∀ a ∈ S, IsSumOfAtMost S₁ s' a) : IsSumOfAtMost S₁ (s * s') T := h.bind (.id M) hf

lemma IsSumOfAtMost.map (h : IsSumOfAtMost S s T) (f : M →+ M') (hf : ∀ a ∈ S, f a ∈ S') : IsSumOfAtMost S' s (f T) := by
  simpa using h.bind f fun a ha => .of_mem (hf a ha)

lemma IsSumOfAtMost.abs_le {S : Set (ι → ℤ)} {T : ι → ℤ} {E : ℕ} (h : IsSumOfAtMost S s T) (i : ι) (hS : ∀ a ∈ S, |a i| ≤ E) :
    |T i| ≤ s * E := by
  obtain ⟨l, h1, h2, e⟩ := h.map (S' := {a : ℤ | |a| ≤ E}) (Pi.evalAddMonoidHom _ i) hS
  rw [show T i = l.sum from e.symm]
  refine Multiset.abs_sum_le_sum_abs.trans ((Multiset.sum_le_card_nsmul _ (E : ℤ) (by simpa using h2)).trans ?_)
  simp only [Multiset.card_map, nsmul_eq_mul]; gcongr

lemma IsSumOfAtMost.strip {G : AddSubmonoid M} (h : IsSumOfAtMost (S ∪ G) s T) : ∃ R, IsSumOfAtMost S s R ∧ ∃ Z ∈ G, T = R + Z := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨_, ⟨l.filter (· ∈ S), (Multiset.card_le_card (Multiset.filter_le _ _)).trans h1, by simp, rfl⟩, _, ?_,
    (Multiset.sum_filter_add_sum_filter_not _).symm⟩
  refine G.multiset_sum_mem _ fun a ha => ?_
  rw [Multiset.mem_filter] at ha
  exact (h2 a ha.1).resolve_left ha.2

end Few

variable {P X I J : Type} [Fintype P] [Fintype I] [Fintype J] {b b' : ℕ} {W W' : Multiset (Sym2 P)} {T : (P → X) → ℤ}

def wiringEdgeMultiset (ends : I → Sym2 P) : Multiset (Sym2 P) := univ.val.map ends

@[simp] lemma wires_sumElim (e : I → Sym2 P) (e' : J → Sym2 P) : wiringEdgeMultiset (Sum.elim e e') = wiringEdgeMultiset e + wiringEdgeMultiset e' := by
  simp [wiringEdgeMultiset, ← univ_disjSum_univ, Multiset.disjSum]

@[simp] lemma wires_const_eq_replicate (k : ℕ) (e : Sym2 P) : wiringEdgeMultiset (fun _ : Fin k => e) = Multiset.replicate k e := by
  rw [wiringEdgeMultiset, Multiset.map_const']; simp

lemma card_wires_eq_card (e : I → Sym2 P) : (wiringEdgeMultiset e).card = Fintype.card I := by simp [wiringEdgeMultiset]

lemma exists_wiringEdgeMultiset_eq (W : Multiset (Sym2 P)) : ∃ (I : Type) (_ : Fintype I) (e : I → Sym2 P), wiringEdgeMultiset e = W :=
  ⟨W, inferInstance, fun i => i, Multiset.map_univ_coe W⟩

def Tabled [DecidableEq I] (b : ℕ) (ends : I → Sym2 P) (T : (P → X) → ℤ) : Prop :=
  ∃ t : P → X → (I → Bool) → ℕ, (∀ p x z, t p x z ≤ 2 ^ b) ∧
    (∀ p x z z', (∀ i, p ∈ ends i → z i = z' i) → t p x z = t p x z') ∧ ∀ x, T x = ∑ z, ∏ p, (t p (x p) z : ℤ)

def IsNetworkOnWiring (b : ℕ) (W : Multiset (Sym2 P)) (T : (P → X) → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (ends : I → Sym2 P), wiringEdgeMultiset ends = W ∧ Tabled b ends T

lemma Tabled.wired [DecidableEq I] {ends : I → Sym2 P} (e : wiringEdgeMultiset ends = W) (h : Tabled b ends T) : IsNetworkOnWiring b W T :=
  ⟨I, _, _, ends, e, h⟩

lemma IsNetworkOnWiring.tabled [DecidableEq I] (h : IsNetworkOnWiring b W T) (ends : I → Sym2 P) (e : wiringEdgeMultiset ends = W) : Tabled b ends T := by
  obtain ⟨J, _, _, ends', rfl, t, hb, hd, hT⟩ := h
  have (c : Sym2 P) : {j // ends' j = c} ≃ {i // ends i = c} := Fintype.equivOfCardEq <| by
    have := congrArg (Multiset.count c) e
    simp only [wiringEdgeMultiset, Multiset.count_map, eq_comm (a := c)] at this
    simp only [Fintype.card_subtype]; exact this.symm
  let σ := Equiv.ofFiberEquiv this
  refine ⟨fun p x z => t p x (z ∘ σ), fun _ _ _ => hb .., fun p x z z' h => hd _ _ _ _ fun j hj => h _ ?_, fun x => ?_⟩
  · rwa [Equiv.ofFiberEquiv_map this]
  · rw [hT]; exact (Fintype.sum_equiv (σ.symm.arrowCongr (.refl _)) _ _ fun z => rfl).symm

lemma IsNetworkOnWiring.le (h : IsNetworkOnWiring b W T) (hb : b ≤ b') : IsNetworkOnWiring b' W T := by
  obtain ⟨J, _, _, ends, e, t, h, h'⟩ := h
  exact Tabled.wired e ⟨t, fun p x z => (h p x z).trans (Nat.pow_le_pow_right two_pos hb), h'⟩

lemma tabled_card [DecidableEq I] {κ : Type} {ends : I → Sym2 P} (e : κ → P) (test : κ → X → (I → Bool) → Prop)
    (h : ∀ c x z z', (∀ i, e c ∈ ends i → z i = z' i) → test c x z → test c x z') :
    Tabled b ends fun x => Nat.card {z // ∀ c, test c (x (e c)) z} := by
  refine ⟨fun p x z => if ∀ c, e c = p → test c x z then 1 else 0, fun p x z => ?_, fun p x z z' hz => ?_, fun x => ?_⟩
  · dsimp only; split_ifs <;> simp [Nat.one_le_two_pow]
  · refine if_congr (forall₂_congr ?_) rfl rfl
    rintro c rfl
    exact ⟨h c x z z' hz, h c x z' z fun i hi => (hz i hi).symm⟩
  · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    push_cast
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.prod_boole]
    exact if_congr ⟨by rintro h _ c rfl; exact h c, fun h c => h _ c rfl⟩ rfl rfl

lemma IsNetworkOnWiring.abs_le (h : IsNetworkOnWiring 0 W T) (x) : |T x| ≤ 2 ^ W.card := by
  obtain ⟨J, _, _, ends, rfl, t, hb, -, hT⟩ := h
  rw [hT, card_wires_eq_card]
  norm_cast
  refine (sum_le_card_nsmul _ _ 1 fun z _ => prod_le_one fun p _ => hb ..).trans (by simp)

lemma IsNetworkOnWiring.remove (h : IsNetworkOnWiring b (W + W') T) : IsSumOfAtMost {N | IsNetworkOnWiring b W N} (2 ^ W'.card) T := by
  obtain ⟨I, _, e, rfl⟩ := exists_wiringEdgeMultiset_eq W
  obtain ⟨J, _, e', rfl⟩ := exists_wiringEdgeMultiset_eq W'
  obtain ⟨t, hb, hd, hT⟩ := h.tabled (Sum.elim e e') (by simp)
  refine .of_sum (f := fun (ρ : J → Bool) x => ∑ z : I → Bool, ∏ p, (t p (x p) (Sum.elim z ρ) : ℤ)) (fun ρ => ?_)
    (by simp [card_wires_eq_card]) ?_
  · refine Tabled.wired rfl ⟨fun p x z => t p x (Sum.elim z ρ), fun _ _ _ => hb .., fun p x z z' h => hd _ _ _ _ ?_,
      fun _ => rfl⟩
    simpa using h
  · ext x
    rw [hT, Finset.sum_apply, ← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp, Fintype.sum_prod_type_right]
    rfl

end GaussianFoundations.Seed.Trees
end
end

-- PlanarCrossing/Trees/CrossingHypothesis.lean
section
open Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Trees

def cycle (u v : ℕ) : Multiset (Sym2 (Fin 4)) :=
  .replicate u s(0, 1) + .replicate u s(2, 3) + (.replicate v s(1, 2) + .replicate v s(0, 3))

def thin (k : ℕ) : Set ((Fin 4 → Fin (2 ^ k)) → ℤ) := {F | ∃ u v, u + v = k ∧ IsNetworkOnWiring 0 (cycle u v) F}

lemma few_wired_cycle_of_isSquare {N ab bc cd da ac bd u v R : ℕ} {F : (Fin 4 → Fin N) → ℤ} (h : IsSquare ab bc cd da ac bd F)
    (h0 : ab ≤ R * 2 ^ u) (h1 : bc ≤ R * 2 ^ v) (h2 : cd ≤ R * 2 ^ u) (h3 : da ≤ R * 2 ^ v) (h4 : ac ≤ R)
    (h5 : bd ≤ R) : IsSumOfAtMost {G | IsNetworkOnWiring 0 (cycle u v) G} (R ^ 6) F := by
  classical
  obtain ⟨A, B, C, D, hF⟩ := h
  have emb {a u : ℕ} (h : a ≤ R * 2 ^ u) : Nonempty (Fin a ↪ Fin R × (Fin u → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨e0⟩ := emb h0
  obtain ⟨e1⟩ := emb h1
  obtain ⟨e2⟩ := emb h2
  obtain ⟨e3⟩ := emb h3
  have e4 := Fin.castLEEmb h4
  have e5 := Fin.castLEEmb h5
  let I := (Fin u ⊕ Fin u) ⊕ (Fin v ⊕ Fin v)
  let test (ρ : Fin 6 → Fin R) (c : Fin 4) (x : Fin N) (z : I → Bool) : Prop :=
    let w0 := (ρ 0, fun i => z (.inl (.inl i)))
    let w1 := (ρ 1, fun i => z (.inr (.inl i)))
    let w2 := (ρ 2, fun i => z (.inl (.inr i)))
    let w3 := (ρ 3, fun i => z (.inr (.inr i)))
    ![∃ l i p, e3 l = w3 ∧ e0 i = w0 ∧ e4 p = ρ 4 ∧ A x l i p, ∃ i j q, e0 i = w0 ∧ e1 j = w1 ∧ e5 q = ρ 5 ∧ B x i j q,
      ∃ j k p, e1 j = w1 ∧ e2 k = w2 ∧ e4 p = ρ 4 ∧ C x j k p,
      ∃ k l q, e2 k = w2 ∧ e3 l = w3 ∧ e5 q = ρ 5 ∧ D x k l q] c
  refine .of_sum (f := fun ρ x => Nat.card {z // ∀ c, test ρ c (x c) z}) (fun ρ => ?_) (by simp) ?_
  · refine Tabled.wired (ends := (Sum.elim (Sum.elim (fun _ => s(0, 1)) fun _ => s(2, 3))
      (Sum.elim (fun _ => s(1, 2)) fun _ => s(0, 3)) : I → Sym2 (Fin 4))) (by simp [cycle])
      (tabled_card id (test ρ) fun c x z z' h => ?_)
    fin_cases c <;> simp [I] at h <;> simp [test, h]
  · ext x
    have : F x = Nat.card {w : Fin ab × Fin bc × Fin cd × Fin da × Fin ac × Fin bd //
        A (x 0) w.2.2.2.1 w.1 w.2.2.2.2.1 ∧ B (x 1) w.1 w.2.1 w.2.2.2.2.2 ∧ C (x 2) w.2.1 w.2.2.1 w.2.2.2.2.1 ∧
          D (x 3) w.2.2.1 w.2.2.2.1 w.2.2.2.2.2} := by
      simp only [hF, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      push_cast; rfl
    rw [this, Finset.sum_apply, ← Nat.cast_sum, ← Nat.card_sigma,
      ← Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun ρ z => ∀ c, test ρ c (x c) z)]
    congr 1
    refine Nat.card_eq_of_bijective (fun ⟨(i, j, k, l, p, q), h⟩ =>
      ⟨(![(e0 i).1, (e1 j).1, (e2 k).1, (e3 l).1, e4 p, e5 q],
        Sum.elim (Sum.elim (e0 i).2 (e2 k).2) (Sum.elim (e1 j).2 (e3 l).2)), fun c => by
          fin_cases c
          exacts [⟨l, i, p, rfl, rfl, rfl, h.1⟩, ⟨i, j, q, rfl, rfl, rfl, h.2.1⟩, ⟨j, k, p, rfl, rfl, rfl, h.2.2.1⟩,
            ⟨k, l, q, rfl, rfl, rfl, h.2.2.2⟩]⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨i, j, k, l, p, q⟩, h⟩ ⟨⟨i', j', k', l', p', q'⟩, h'⟩ e
      obtain ⟨e, e'⟩ := Prod.mk.inj (congrArg Subtype.val e)
      replace e' := (Sum.elim_eq_iff.1 e').imp Sum.elim_eq_iff.1 Sum.elim_eq_iff.1
      refine Subtype.ext (Prod.ext (e0.injective (Prod.ext (congrFun e 0) e'.1.1))
        (Prod.ext (e1.injective (Prod.ext (congrFun e 1) e'.2.1)) (Prod.ext (e2.injective (Prod.ext (congrFun e 2) e'.1.2))
        (Prod.ext (e3.injective (Prod.ext (congrFun e 3) e'.2.2))
        (Prod.ext (e4.injective (congrFun e 4)) (e5.injective (congrFun e 5)))))))
    · rintro ⟨⟨ρ, z⟩, h⟩
      obtain ⟨l, i, p, hl, hi, hp, hA⟩ := h 0
      obtain ⟨i', j, q, hi', hj, hq, hB⟩ := h 1
      obtain ⟨j', k, p', hj', hk, hp', hC⟩ := h 2
      obtain ⟨k', l', q', hk', hl', hq', hD⟩ := h 3
      obtain rfl := e0.injective (hi.trans hi'.symm)
      obtain rfl := e1.injective (hj.trans hj'.symm)
      obtain rfl := e2.injective (hk.trans hk'.symm)
      obtain rfl := e3.injective (hl.trans hl'.symm)
      obtain rfl := e4.injective (hp.trans hp'.symm)
      obtain rfl := e5.injective (hq.trans hq'.symm)
      refine ⟨⟨(i, j, k, l, p, q), hA, hB, hC, hD⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · funext c; fin_cases c <;> simp [hi, hj, hk, hl, hp, hq]
      · funext c; rcases c with (c | c) | c | c <;> simp [hi, hj, hk, hl]

lemma few_thin_of_isThin {δ : ℝ} {k r : ℕ} {F} (h : IsThin δ k F) (hr : δ * k ≤ r) : IsSumOfAtMost (thin k) ((2 ^ (r + 1)) ^ 6) F := by
  obtain ⟨θ, ab, bc, cd, da, ac, bd, h0, h1, h, hab, hcd, hbc, hda, hac, hbd⟩ := h
  have hu := Nat.floor_le (show 0 ≤ θ * k by positivity)
  have hu' := Nat.lt_floor_add_one (θ * k)
  generalize ⌊θ * k⌋₊ = u at hu hu'
  obtain ⟨v, hv⟩ : ∃ v, u + v = k := Nat.le.dest (by exact_mod_cast hu.trans (mul_le_of_le_one_left k.cast_nonneg h1))
  have hv' : (u + v : ℝ) = k := by exact_mod_cast hv
  have key {a w : ℕ} {y : ℝ} (h : (a : ℝ) ≤ 2 ^ y) (hy : y ≤ r + 1 + w) : a ≤ 2 ^ (r + 1) * 2 ^ w := by
    rw [← pow_add]
    exact_mod_cast h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hy)
  exact (few_wired_cycle_of_isSquare (u := u) (v := v) h (key hab (by linarith)) (key hbc (by linarith)) (key hcd (by linarith))
    (key hda (by linarith)) (by simpa using key (w := 0) hac (by push_cast; linarith))
    (by simpa using key (w := 0) hbd (by push_cast; linarith))).subset fun G hG => ⟨u, v, hv, hG⟩

def CrossingIsThinCycleCombination (k q s : ℕ) : Prop :=
  ∀ μ : ℤ, ∃ R Δ Z, IsSumOfAtMost {G | ∃ c : ℤ, ∃ F ∈ thin k, G = c • F} s R ∧ (∀ ξ, |Δ ξ| ≤ 2 ^ (3 * k)) ∧
    μ • crossing (2 ^ k) = R + Δ + q • Z

theorem uncross (H : CrossingBuilt) (t D : ℕ) :
    ∀ᶠ k in atTop, ∃ s, (s + 2) ^ (t + 1) ≤ 2 ^ k ∧ ∀ q, 0 < q → q ≤ 2 ^ (D * k) → CrossingIsThinCycleCombination k q s := by
  filter_upwards [H (14 * (t + 1) : ℕ)⁻¹ (by positivity) (D + 4), eventually_ge_atTop (28 * (t + 1))]
    with k ⟨𝓕, hc, hthin, hX⟩ hk
  obtain ⟨r, hr, hr'⟩ : ∃ r, k ≤ 14 * (t + 1) * r ∧ (7 * r + 7) * (t + 1) ≤ k :=
    ⟨k / (14 * (t + 1)) + 1, (Nat.lt_mul_div_succ _ (by omega)).le, by nlinarith [Nat.mul_div_le k (14 * (t + 1))]⟩
  replace hr : ((14 * (t + 1) : ℕ) : ℝ)⁻¹ * k ≤ r := by rw [inv_mul_le_iff₀ (by positivity)]; exact_mod_cast hr
  replace hc : 𝓕.card ≤ 2 ^ r := by exact_mod_cast hc.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hr)
  have hs : (𝓕.card * (2 ^ (r + 1)) ^ 6 + 2) ^ (t + 1) ≤ 2 ^ k :=
    calc _ ≤ (2 ^ r * (2 ^ (r + 1)) ^ 6 + 2 ^ (7 * r + 6)) ^ (t + 1) := by
          gcongr; exact Nat.le_self_pow (by omega) 2
      _ = 2 ^ ((7 * r + 7) * (t + 1)) := by rw [pow_mul 2 (7 * r + 7)]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos hr'
  have hF (F) (h : F ∈ 𝓕) := few_thin_of_isThin (hthin F h) hr
  generalize (2 ^ (r + 1)) ^ 6 = s at hs hF
  refine ⟨_, hs, fun q hq hqD μ => ?_⟩
  obtain ⟨Z, hZ⟩ := rounds_of_mem (by positivity) (ofInt_mem_nearSpan.2 hX) (μ / q)
  obtain ⟨c, hZ⟩ := near_iff.1 hZ
  refine ⟨∑ F ∈ 𝓕, ⌊q * c F⌋ • F, μ • crossing (2 ^ k) - ∑ F ∈ 𝓕, ⌊q * c F⌋ • F - q • Z, Z,
    .sum fun F h => (hF F h).map (zsmulAddGroupHom _) fun G hG => ⟨_, G, hG, rfl⟩, fun ξ => ?_, by abel⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : |q * (μ / q * crossing (2 ^ k) ξ - Z ξ - ∑ F ∈ 𝓕, c F * F ξ)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hq']
    refine (mul_le_mul (show (q : ℝ) ≤ 2 ^ (D * k) by exact_mod_cast hqD) (hZ ξ) (abs_nonneg _) (by positivity)).trans ?_
    rw [Real.rpow_neg zero_le_two, ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    norm_cast; simp; exact le_of_eq (by ring)
  have h2 : |∑ F ∈ 𝓕, Int.fract (q * c F) * F ξ| ≤ 𝓕.card * (s * 2 ^ (2 * k)) := by
    rw [← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun F h => ?_)
    rw [abs_mul, Int.abs_fract]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans ?_
    have := (hF F h).abs_le (E := 2 ^ (2 * k)) ξ fun G ⟨u, v, e, hG⟩ => (hG.abs_le ξ).trans (by
      simp [cycle]; exact pow_le_pow_right₀ one_le_two (by omega))
    exact_mod_cast this
  have h3 : 1 + 𝓕.card * (s * 2 ^ (2 * k)) ≤ 2 ^ (3 * k) := by
    have := Nat.mul_le_mul_right (2 ^ (2 * k)) ((Nat.le_self_pow (by omega) _).trans hs)
    rw [← pow_add, show k + 2 * k = 3 * k by ring] at this
    nlinarith [Nat.one_le_two_pow (n := 2 * k)]
  have h4 := ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (show _ ≤ (2 : ℝ) ^ (3 * k) by exact_mod_cast h3)
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  convert h4 using 2
  simp only [Int.fract, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp; field_simp; ring

end GaussianFoundations.Seed.Trees
end
end

-- PlanarCrossing/Trees/Moves.lean
section
open Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {X : Type} {p b k : ℕ} {W : Multiset (Sym2 (Fin p))} {T : (Fin p → X) → ℤ}

lemma sum_crossing {N : ℕ} (f : (Fin 4 → Fin N) → ℤ) : ∑ ξ, crossing N ξ * f ξ = ∑ u, ∑ v, f ![u, v, u, v] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (fun w : Fin N × Fin N => ![w.1, w.2, w.1, w.2])
    (fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)) _ _ (fun ξ h => ?_) (by simp [crossing])).symm
  rw [crossing, ite_eq_right fun e => h ⟨(ξ 0, ξ 1), by ext i; fin_cases i <;> simp [e]⟩, zero_mul]

lemma IsNetworkOnWiring.substitute (e : Fin 4 ↪ Fin p) (h : IsNetworkOnWiring b (W + (.replicate k s(e 0, e 2) + .replicate k s(e 1, e 3))) T) :
    ∃ Λ : ((Fin 4 → Fin (2 ^ k)) → ℤ) →+ (Fin p → X) → ℤ, Λ (crossing _) = T ∧
      ∀ W' F, IsNetworkOnWiring 0 W' F → IsNetworkOnWiring (b + k) (W + W'.map (Sym2.map e)) (Λ F) := by
  classical
  obtain ⟨I, _, ends, rfl⟩ := exists_wiringEdgeMultiset_eq W
  obtain ⟨t, hb, hd, hT⟩ := h.tabled
    (Sum.elim ends (Sum.elim (fun _ : Fin k => s(e 0, e 2)) fun _ : Fin k => s(e 1, e 3))) (by simp)
  have g : Fin (2 ^ k) ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp)
  let τ (a x) (z : I → Bool) (c) := t a x (Sum.elim z (Sum.elim (g c) (g c)))
  have split (f : Fin p → ℤ) : ∏ a, f a = (∏ i, f (e i)) * ∏ a ∈ (univ.map e)ᶜ, f a := by
    rw [← prod_mul_prod_compl (univ.map e), prod_map]
  let rest (x : Fin p → X) (z) : ℤ := ∏ a ∈ (univ.map e)ᶜ, (τ a (x a) z 0 : ℤ)
  refine ⟨.mk' (fun F x => ∑ z, ∑ ξ, F ξ * ((∏ i, (τ (e i) (x (e i)) z (ξ i) : ℤ)) * rest x z))
    fun F G => by ext; simp [add_mul, sum_add_distrib], ?_, ?_⟩
  · ext x
    rw [hT, ← (Equiv.sumArrowEquivProdArrow I _ Bool).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_crossing, ← ((g.prodCongr g).trans (Equiv.sumArrowEquivProdArrow _ _ Bool).symm).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    change _ = ∏ a, (t a (x a) (Sum.elim z (Sum.elim (g u) (g v))) : ℤ)
    rw [split]
    congr 1
    · refine prod_congr rfl fun i _ => congrArg _ (hd _ _ _ _ ?_)
      fin_cases i <;> simp
    · refine prod_congr rfl fun a ha => congrArg _ (hd _ _ _ _ ?_)
      have ne (i) : a ≠ e i := by rintro rfl; simp at ha
      simp [ne]
  · rintro _ F ⟨J, _, _, ends', rfl, A, hA, hAd, hF⟩
    let t' : Fin p → X → (I ⊕ J → Bool) → ℕ := Function.extend e
      (fun i x z => ∑ c, A i c (z ∘ .inr) * τ (e i) x (z ∘ .inl) c) fun a x z => τ a x (z ∘ .inl) 0
    have t1 (i x z) : t' (e i) x z = ∑ c, A i c (z ∘ .inr) * τ (e i) x (z ∘ .inl) c := by
      simp only [t', e.injective.extend_apply]
    have t2 {a} (h : ¬∃ i, e i = a) (x z) : t' a x z = τ a x (z ∘ .inl) 0 := by
      simp only [t', Function.extend_apply' _ _ _ h]
    refine Tabled.wired (ends := Sum.elim ends fun j => (ends' j).map e) (by rw [wires_sumElim]; simp [wiringEdgeMultiset])
      ⟨t', fun a x z => ?_, fun a x z z' hz => ?_, fun x => ?_⟩
    · by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        rw [t1]
        exact (sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul (hA ..) (hb ..)).trans (by simp [pow_add, mul_comm])
      · rw [t2 ha]; exact (hb ..).trans (Nat.pow_le_pow_right two_pos (by omega))
    · have hτ (c) : τ a x (z ∘ .inl) c = τ a x (z' ∘ .inl) c :=
        hd _ _ _ _ (Sum.forall.2 ⟨fun i => hz (.inl i), fun _ _ => rfl⟩)
      by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        simp only [t1, hτ, fun c => hAd i c (z ∘ .inr) (z' ∘ .inr) fun j hj => hz (.inr j) (Sym2.mem_map.2 ⟨i, hj, rfl⟩)]
      · simp only [t2 ha, hτ]
    · rw [← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      simp only [hF, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [← mul_assoc, ← sum_mul, ← prod_mul_distrib]
      rw [split]
      congr 1
      · simp only [t1]; push_cast; rw [Fintype.prod_sum]; rfl
      · exact prod_congr rfl fun a ha => by rw [t2 (by simpa using ha)]; rfl

lemma isNetworkOnWiring_single {N : ℕ} (ξ : Fin 4 → Fin N) : IsNetworkOnWiring 0 0 fun ξ' => if ξ = ξ' then 1 else 0 := by
  refine Tabled.wired (ends := fun _ : Fin 0 => s(0, 0)) (by simp)
    ⟨fun i x _ => if ξ i = x then 1 else 0, fun _ _ _ => by dsimp; split <;> simp, fun _ _ _ _ _ => rfl, fun x => ?_⟩
  simp [Fintype.prod_boole, funext_iff]

def Deg (W : Multiset (Sym2 (Fin p))) (d : ℕ) : Prop := ∀ a, (W.map fun e => if a ∈ e then 1 else 0).sum ≤ d

def Flat (W : Multiset (Sym2 (Fin p))) : Prop := ∀ a b c d, a < b → b < c → c < d → s(a, c) ∈ W → s(b, d) ∉ W

def len : Sym2 (Fin p) → ℕ := Sym2.lift ⟨fun a b => a * b + p * Nat.dist a b, fun a b => by
  simp only [Nat.dist_comm a, Nat.mul_comm a]⟩

lemma len_le (e : Sym2 (Fin p)) : len e ≤ 2 * p ^ 2 := by
  induction e with | h a b =>
  have : Nat.dist a b ≤ p := by unfold Nat.dist; omega
  simp only [len, Sym2.lift_mk]
  nlinarith [Nat.mul_le_mul a.2.le b.2.le]

lemma len_lt {a b c d : Fin p} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    len s(a, b) + len s(c, d) < len s(a, c) + len s(b, d) ∧ len s(b, c) + len s(a, d) < len s(a, c) + len s(b, d) := by
  have key {a b : Fin p} (h : a < b) : (len s(a, b) : ℤ) = a.1 * b.1 + p * (b.1 - a.1) := by
    simp [len, Nat.dist_eq_sub_of_le h.le, h.le]
  have := d.2
  rw [← Nat.cast_lt (α := ℤ), ← Nat.cast_lt (α := ℤ)]
  push_cast
  rw [key h1, key h2, key h3, key (h1.trans h2), key (h2.trans h3), key (h1.trans (h2.trans h3))]
  constructor
  · linarith [mul_pos (show (0 : ℤ) < c.1 - b.1 by omega) (show (0 : ℤ) < 2 * p + a.1 - d.1 by omega)]
  · linarith [mul_pos (show (0 : ℤ) < b.1 - a.1 by omega) (show (0 : ℤ) < d.1 - c.1 by omega)]

def pieces (p : ℕ) (X : Type) (b d q E : ℕ) : Set ((Fin p → X) → ℤ) :=
  {T | ∃ (c : ℤ) (W : _) (N : _), IsNetworkOnWiring b W N ∧ Deg W d ∧ T = c • N ∧ (Flat W ∧ |c| ≤ q ∨ |c| ≤ E)}

theorem all_moves {q s d B : ℕ} (H : CrossingIsThinCycleCombination k q s) (hq : 0 < q) (t : ℕ) (hT : IsNetworkOnWiring b W T) (hW : Deg W d)
    (ht : (W.map len).sum < t * k) (hb : b + t * k ≤ B) (μ : ℤ) :
    IsSumOfAtMost (pieces p X B d q (2 ^ (3 * k)) ∪ AddMonoidHom.mrange (nsmulAddMonoidHom (α := (Fin p → X) → ℤ) q))
      ((s + 2) ^ t * 2 ^ ((p ^ 2 + 4) * k)) (μ • T) := by
  induction t generalizing b W T μ with
  | zero => simp at ht
  | succ t ih =>
  have hY : 2 ^ ((p ^ 2 + 4) * k) ≤ (s + 2) ^ t * 2 ^ ((p ^ 2 + 4) * k) := Nat.le_mul_of_pos_left _ (by positivity)
  have hY1 := Nat.one_le_two_pow.trans hY
  rw [pow_succ' (s + 2), mul_assoc]
  generalize (s + 2) ^ t * 2 ^ ((p ^ 2 + 4) * k) = Y at *
  by_cases hflat : Flat (W.filter fun e => k ≤ W.count e)
  · have hc : (W.filter fun e => ¬k ≤ W.count e).card ≤ (p ^ 2 + 4) * k := by
      rw [← Multiset.sum_count_eq_card (s := univ) (by simp)]
      refine (sum_le_card_nsmul _ _ k fun e _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [Multiset.count_filter]; split <;> omega
      · exact (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (by simp [sq])
    rw [← Multiset.filter_add_not (fun e => k ≤ W.count e) W] at hT hW
    rw [show μ • T = (μ % q) • T + q • (μ / q) • T by
      rw [← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_mul_ediv]]
    refine (IsSumOfAtMost.add (hT.remove.map (zsmulAddGroupHom _) fun N hN => Or.inl ⟨_, _, N, IsNetworkOnWiring.le hN (by omega),
      fun a => le_trans ?_ (hW a), rfl, .inl ⟨hflat, ?_⟩⟩) (.of_mem (Or.inr ⟨_, rfl⟩))).le ?_
    · nlinarith [Nat.pow_le_pow_right two_pos hc]
    · rw [Multiset.map_add, Multiset.sum_add]; omega
    · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]; exact (Int.emod_lt_of_pos _ (by omega)).le
  obtain ⟨e, he, h1, h2⟩ : ∃ e : Fin 4 ↪ Fin p, StrictMono e ∧ k ≤ W.count s(e 0, e 2) ∧ k ≤ W.count s(e 1, e 3) := by
    simp only [Flat, not_forall, not_not, Multiset.mem_filter] at hflat
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := hflat
    have : StrictMono ![a, b, c, d] := by simp [h1, h2, h3]
    exact ⟨⟨_, this.injective⟩, this, h4.2, h5.2⟩
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + (.replicate k s(e 0, e 2) + .replicate k s(e 1, e 3)) := by
    refine le_iff_exists_add'.1 (Multiset.le_iff_count.2 fun c => ?_)
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs with h h' h'
    · simp [← h] at h'
    · exact h ▸ h1
    · simpa [← h']
    · simp
  obtain ⟨Λ, rfl, hΛ⟩ := hT.substitute e
  obtain ⟨R, Δ, Z, hR, hΔ, eq⟩ := H μ
  rw [← map_zsmul, eq, map_add, map_add, map_nsmul, show (s + 2) * Y = s * Y + Y + Y by ring]
  refine .add (.add (hR.bind Λ ?_) ?_) ((IsSumOfAtMost.of_mem (Or.inr ⟨_, rfl⟩)).le hY1)
  · rintro _ ⟨c, F, ⟨u, v, huv, hF⟩, rfl⟩
    rw [map_zsmul]
    refine ih (hΛ _ F hF) (fun a => le_trans ?_ (hW a)) ?_ (by linarith) c
    · by_cases ha : ∃ i, a = e i
      · obtain ⟨i, rfl⟩ := ha
        fin_cases i <;> simp [cycle, huv]
      · simp [cycle, not_exists.1 ha]
    · obtain ⟨l1, l2⟩ := len_lt (@he 0 1 (by decide)) (@he 1 2 (by decide)) (@he 2 3 (by decide))
      simp only [cycle, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
        Sym2.map_mk, smul_eq_mul, ← huv] at ht ⊢
      linarith [Nat.mul_le_mul_left u (Nat.add_one_le_iff.2 l1), Nat.mul_le_mul_left v (Nat.add_one_le_iff.2 l2)]
  · refine .of_sum (f := fun ξ => Δ ξ • Λ fun ξ' => if ξ = ξ' then 1 else 0) (fun ξ => .inl ⟨_, _, _,
      (hΛ _ _ (isNetworkOnWiring_single ξ)).le (by nlinarith), fun a => le_trans (by simp) (hW a), rfl, .inr (by simpa using hΔ ξ)⟩)
      (le_trans ?_ hY) ?_
    · simp [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
    · simp only [← map_zsmul, ← map_sum]
      exact congrArg Λ (pi_eq_sum_univ Δ)

end GaussianFoundations.Seed.Trees
end
end

-- Theta/Marks/FlagLevel.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag MeasureTheory
variable {L : Lin} [Ranked L] (y z : Flag (L.Sub Unit)) (V : L.Sub Unit) (t : ℝ)

theorem meanOn_le_step : y.meanOn V ≤ y.meanOn (y t) + t * (rk V - rk (y t)) := by
  have h V := (y.integrates_meanOn V).sub ((const t).integrates_meanOn V)
  have := (h V).le (h (y t)) fun s => by
    by_cases l : s ≤ t
    · simpa [const_apply, l, y.step_le l] using rk_mono (inf_le_right : y s ⊓ V ≤ _)
    · simpa [const_apply, l, y.step_le (le_of_not_ge l)] using rk_mono (inf_le_left : y s ⊓ V ≤ _)
  simp only [meanOn_const] at this; linarith

theorem meanOn_le_add {B δ : ℝ} (h : ‖y‖ ^ 2 ≤ B) (p : 0 < δ) (V W) : y.meanOn V ≤ y.meanOn W + δ + B / δ * dist V W := by
  have a := (abs_le.1 (y.abs_meanOn_sub_le V W)).2
  have b : (√(dist V W) * ‖y‖) ^ 2 ≤ δ * (B / δ * dist V W) := by
    rw [mul_pow, Real.sq_sqrt dist_nonneg, ← mul_assoc, mul_div_cancel₀ _ p.ne', mul_comm]; gcongr
  have : √(dist V W) * ‖y‖ ≤ δ + B / δ * dist V W :=
    le_of_mul_le_mul_left (by nlinarith [sq_nonneg (√(dist V W) * ‖y‖ - δ / 2)]) p
  linarith

variable {y z V}

theorem meanOn_eq_zero (m : y.mean = 0) (h : ∀ t, rk (y t ⊓ V) = rk (y t) * rk V) : y.meanOn V = 0 := by
  simpa [m] using (y.integrates_covOn V).unique .zero (by simp [h])

theorem inv_le_dist {R : ℝ} (p : 0 < R) (iy : Integrable (· ^ 4) y.law) (iz : Integrable (· ^ 4) z.law)
    (hy : ∫ x, x ^ 4 ∂y.law ≤ R ^ 2 / 16) (hz : ∫ x, x ^ 4 ∂z.law ≤ R ^ 2 / 16) (d : d2 y z ^ 2 = 2) : R⁻¹ ≤ dist y z := by
  rw [← joint_fst y z] at iy; rw [← joint_snd y z] at iz
  have a : Integrable (fun p => p.1 ^ 4) (joint y z) := iy.comp_measurable measurable_fst
  have b : Integrable (fun p => p.2 ^ 4) (joint y z) := iz.comp_measurable measurable_snd
  have c := ((memLp_sub y z).integrable one_le_two).abs.const_mul (R ^ 3)
  have e := (a.fun_add b).const_mul 8
  have := integral_mono ((memLp_sub y z).integrable_sq.const_mul (R ^ 2)) (c.fun_add e) fun (u, v) => by
    have h : (|u - v| ^ 2) ^ 2 ≤ 8 * (u ^ 4 + v ^ 4) := by
      have := pow_le_pow_left₀ (sq_nonneg _) (show (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) by nlinarith [sq_nonneg (u + v)]) 2
      rw [sq_abs]; nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    dsimp only; rw [← sq_abs (u - v)]
    have n := abs_nonneg (u - v)
    generalize |u - v| = w at *
    have : 0 ≤ w * (w - R) ^ 2 * (w + R) + w ^ 3 * R := by positivity
    linarith
  rw [integral_add c e] at this
  simp only [integral_const_mul] at this
  rw [integral_add a b, ← d2_sq_eq_integral, ← dist_def, d, integral_fst y z (· ^ 4), integral_snd y z (· ^ 4)] at this
  rw [inv_le_iff_one_le_mul₀ p]; exact le_of_mul_le_mul_left (by linarith) (pow_pos p 2)

theorem integrates_tails {R : ℝ} (p : 0 < R) (n : ‖y‖ ^ 2 = 1) :
    ∃ v ≤ 2 / R, Integrates (fun t => exc (y t) (const R t) + exc (const (-R) t) (y t)) v := by
  have h (c) {f : ℝ × ℝ → ℝ} (l : ∀ x, R * f (x, c) ≤ x ^ 2) (m : Measurable f) : ∫ p, max (f p) 0 ∂joint y (const c) ≤ 1 / R := by
    rw [y.integral_joint_const c fun p => max (f p) 0, ← n, norm_sq, ← integral_div]
    exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (y.integrable_sq.div_const R)
      (.of_forall fun x => max_le ((le_div_iff₀' p).2 (l x)) (by positivity))
  refine ⟨_, (add_le_add (h R (fun x => ?_) ?_) (h (-R) (fun x => ?_) ?_)).trans (by ring_nf; rfl), (integrates_excess₂ ..).add (integrates_excess_swap ..)⟩
  exacts [by dsimp; nlinarith [sq_nonneg (x - R)], by fun_prop, by dsimp; nlinarith [sq_nonneg (x + R)], by fun_prop]

variable (L) in
theorem exists_level {a : ℝ} (p : 0 < a) : ∃ c > 0, ∀ y z : Flag (L.Sub Unit), ‖y‖ ^ 2 = 1 → ‖z‖ ^ 2 = 1 → a ≤ dist y z →
    ∀ g v, Integrates g v → (∀ t, 0 ≤ g t) → v ≤ c → ∃ t, c ≤ dist (y t) (z t) ∧ g t ≤ 1 := by
  obtain ⟨R, q, rfl⟩ : ∃ R > (0 : ℝ), a = 4 * (2 / R) := ⟨8 / a, by positivity, by field_simp; norm_num⟩
  obtain ⟨c, pos, e⟩ : ∃ c > 0, c * (2 * R + 1) = 2 / R := ⟨2 / R / (2 * R + 1), by positivity, by field_simp⟩
  refine ⟨c, pos, fun y z ny nz d g v i n l => ?_⟩
  by_contra! h
  obtain ⟨⟨u, hu, iu⟩, w, hw, iw⟩ := And.intro (integrates_tails q ny) (integrates_tails q nz)
  have := (integrates_dist y z).le (((iu.add iw).add i).add ((integrates_rk_sub (const R : Flag (L.Sub Unit)) (const (-R))).mul c)) fun t => by
    have := n t; have := dist_eq_rk (y t) (z t); have := rk_sup_add_inf (y t) (z t)
    have := rk_le_one (y t ⊔ z t); have := rk_nonneg (y t ⊓ z t)
    have : dist (y t) (z t) ≤ g t + c := (le_total c _).elim (fun l => by linarith [h t l]) fun l => by linarith
    simp only [const_apply]; split_ifs <;> simp [exc] <;> linarith
  simp at this; linarith

end GaussianFoundations.Theta.Marks
end
end

-- Theta/Marks/Gates.lean
section
noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag Equiv Function Finset
open scoped Classical
variable {L : Lin} [World L] {C : ℝ}

section
variable {β : Type} [Fintype β] {site : β → Site} (𝒞 : Charges L site C) (γ δ : Perm (β → Bool)) (y z : Flag (L.Sub Unit)) (ξ η : β → ℝ)

def gateSubspaceMap : Map (L.Sub Unit) (L.Sub Unit) := .ofRk (𝒞.gate γ ·) (fun _ _ => (𝒞.gate γ).mono) (by simp) (by simp)

theorem isEmb : (gateSubspaceMap 𝒞 γ).IsEmb := ⟨⟨(𝒞.gate γ).rk_eq⟩, (𝒞.gate γ).map_inf⟩

def move : Flag (L.Sub Unit) := y.map (gateSubspaceMap 𝒞 γ)

@[simp] theorem move_apply (t) : move 𝒞 γ y t = 𝒞.gate γ (y t) := rfl
theorem move_mul : move 𝒞 (γ * δ) y = move 𝒞 γ (move 𝒞 δ y) := Flag.ext fun _ => 𝒞.gate_mul ..
theorem move_add : move 𝒞 γ (y + z) = move 𝒞 γ y + move 𝒞 γ z := (isEmb 𝒞 γ).map_add y z
@[simp] theorem dist_move : dist (move 𝒞 γ y) (move 𝒞 γ z) = dist y z := (isEmb 𝒞 γ).dist y z
@[simp] theorem norm_move : ‖move 𝒞 γ y‖ = ‖y‖ := (isEmb 𝒞 γ).norm y
@[simp] theorem mean_move : (move 𝒞 γ y).mean = y.mean := (isEmb 𝒞 γ).mean y
@[simp] theorem meanOn_move (V) : (move 𝒞 γ y).meanOn (𝒞.gate γ V) = y.meanOn V := (isEmb 𝒞 γ).meanOn y V

theorem dist_move_mul : dist (move 𝒞 (γ * δ) y) y ≤ dist (move 𝒞 δ y) y + dist (move 𝒞 γ y) y :=
  (dist_triangle _ (move 𝒞 γ y) _).trans (by simp [move_mul])

theorem q_add : 𝒞.q (ξ + η) = 𝒞.q ξ + 𝒞.q η := additive_of_pair (by simp [𝒞.pair_q, mul_add, sum_add_distrib]) ξ η
theorem norm_q : ‖𝒞.q ξ‖ ^ 2 = ∑ b, ξ b ^ 2 := by rw [← pair_self, 𝒞.pair_q]; simp [sq]

end

variable {R P G : Type} (e : (R → Bool) ≃ G) (π π' : (P → Bool) → Perm G) (σ : Perm (P → Bool)) {J : Set P}

def act : ((P → Bool) → Perm G) →* Perm (R ⊕ P → Bool) := .mk' (fun π =>
  { toFun x := Sum.elim (e.symm (π (x ∘ .inr) (e (x ∘ .inl)))) (x ∘ .inr)
    invFun x := Sum.elim (e.symm ((π (x ∘ .inr)).symm (e (x ∘ .inl)))) (x ∘ .inr)
    left_inv x := by simp
    right_inv x := by simp }) fun _ _ => Equiv.ext fun x => by simp

theorem act_apply (x) : act e π x = Sum.elim (e.symm (π (x ∘ .inr) (e (x ∘ .inl)))) (x ∘ .inr) := rfl

def side : Perm (R ⊕ P → Bool) :=
  ⟨fun x => Sum.elim (x ∘ .inl) (σ (x ∘ .inr)), fun x => Sum.elim (x ∘ .inl) (σ.symm (x ∘ .inr)), fun x => by simp, fun x => by simp⟩

theorem act_mul_side : act e π * side σ = side σ * act e fun p => π (σ p) := Equiv.ext fun x => by simp [act_apply, side]

variable {π} in
theorem isGate_act_of_dependsOn (h : DependsOn π J) : IsGate (Sum.inr '' Jᶜ)ᶜ (act e π) := by
  refine ⟨by simp [act_apply], fun x y k => ?_⟩
  rw [act_apply, act_apply, show x ∘ .inl = y ∘ .inl from funext fun _ => k _ (by simp), @h (x ∘ .inr) (y ∘ .inr) fun _ _ => k _ (by simpa)]
  rintro (_ | _) m
  exacts [rfl, k _ m]

abbrev vec (a : ℝ) (η : P → ℝ) : R ⊕ P → ℝ := Sum.elim (fun _ => a) η

variable [Fintype R] [Fintype P]

section
variable {site : R ⊕ P → Site} (𝒞 : Charges L site C) (a t : ℝ) {η : P → ℝ}

theorem gate_side_q_eq_self : 𝒞.gate (side σ) (𝒞.q (vec a 0) t) = 𝒞.q (vec a 0) t :=
  𝒞.gate_q (I := Set.range .inr) t ⟨by simp [side], by simp +contextual [side, comp_def]⟩ (by simp)

variable {π a} in
theorem gate_act_eq_self_of_dependsOn (h : DependsOn π J) (k : ∀ p ∈ J, η p = a) : 𝒞.gate (act e π) (𝒞.q (vec a η) t) = 𝒞.q (vec a η) t :=
  𝒞.gate_q t (isGate_act_of_dependsOn e h) (by rintro (_ | _) m (_ | _) n <;> simp_all [-Set.mem_image, Sum.inr_injective.mem_set_image])

def cost : ℝ := dist (𝒞.gate (act e π) (𝒞.q (vec a 0) t)) (𝒞.q (vec a 0) t)

theorem cost_subadditive_mul : cost e (π * π') 𝒞 a t ≤ cost e π' 𝒞 a t + cost e π 𝒞 a t :=
  (dist_triangle _ (𝒞.gate (act e π) (𝒞.q (vec a 0) t)) _).trans (by simp [cost, 𝒞.gate_mul])

theorem gate_side_gate_act_comp : 𝒞.gate (side σ) (𝒞.gate (act e fun p => π (σ p)) (𝒞.q (vec a 0) t)) = 𝒞.gate (act e π) (𝒞.q (vec a 0) t) := by
  rw [← 𝒞.gate_mul, ← act_mul_side, 𝒞.gate_mul, gate_side_q_eq_self]

theorem cost_functional_comp_eq : cost e (fun p => π (σ p)) 𝒞 a t = cost e π 𝒞 a t := by
  rw [cost, ← (𝒞.gate (side σ)).dist_eq, gate_side_gate_act_comp, gate_side_q_eq_self, cost]

variable [AddCommGroup G]

theorem cost_carry_le_card_mul_eight_mul_dist (p : P) {f : (P → Bool) → G} (h : ∀ x b, f (update x p b) = f x) (A : Finset G) :
    cost e (fun x => .addLeft (if f x ∈ A then f x else 0)) 𝒞 a t ≤ #A * (8 * dist (𝒞.q (vec a 0) t) (𝒞.q (vec a (Pi.single p a)) t)) := by
  set d := dist (𝒞.q (vec a 0) t) (𝒞.q (vec a (Pi.single p a)) t)
  have bit (ι : Perm G) : cost e (fun x => if x p then ι else 1) 𝒞 a t ≤ d + d := by
    refine (dist_triangle_right ..).trans (add_le_add (le_of_eq ?_) le_rfl)
    rw [← gate_act_eq_self_of_dependsOn e 𝒞 t (π := fun x => if x p then ι else 1) (η := Pi.single p a) (J := {p}) (by simp +contextual [DependsOn]) (by simp), Emb.dist_eq]
  have inv (b g : G) : cost e (fun x => if f x = g then .subLeft b else 1) 𝒞 a t ≤ (d + d) + (d + d) := by
    have i : Involutive fun x => update x p (x p ^^ f x = g) := fun x => by simp [h]
    convert (cost_subadditive_mul ..).trans (add_le_add (bit (.subLeft b)) ((cost_functional_comp_eq e _ i.toPerm ..).trans_le (bit (.subLeft b)))) using 2
    ext x; by_cases f x = g <;> cases k : x p <;> simp_all
  induction A using Finset.induction with
  | empty => simp [cost, ← Pi.one_def, 𝒞.gate_one]
  | insert g A n ih =>
    convert (cost_subadditive_mul ..).trans (add_le_add ih ((cost_subadditive_mul ..).trans (add_le_add (inv 0 g) (inv g g)))) using 1
    · congr; ext x; by_cases k : f x = g <;> simp [k, n]
    · rw [card_insert_of_notMem n]; push_cast; ring

end

theorem exists_sign [AddCommGroup G] {site : R ⊕ R ⊕ P → Site} (𝒞 : Charges L site C) {a B : ℝ} (n : Fintype.card R * a ^ 2 = 1)
    (p : 0 < B) (l : C ≤ B ^ 2 / 16) : ∃ b, b ^ 2 = a ^ 2 ∧
      B⁻¹ / 3 ≤ dist (move 𝒞 (act e fun x => .addLeft (-e (x ∘ .inl))) (𝒞.q (vec b 0))) (𝒞.q (vec b 0)) := by
  let J := act e fun x : R ⊕ P → Bool => .subLeft (-e (x ∘ .inl))
  have i : Involutive (Sum.elim (.inr ∘ .inl) (Sum.map id .inr) : R ⊕ R ⊕ P → R ⊕ R ⊕ P) := by rintro (_ | _ | _) <;> rfl
  obtain ⟨S, hS⟩ : ∃ S : Perm (R ⊕ R ⊕ P → Bool), ∀ x, S x = x ∘ i.toPerm := ⟨i.toPerm.arrowCongr (.refl _), fun _ => rfl⟩
  have neg b : move 𝒞 (act e fun x => .addLeft (-e (x ∘ .inl))) (𝒞.q (vec b 0)) = move 𝒞 J (𝒞.q (vec b 0)) := Flag.ext fun t => by
    rw [move_apply, move_apply, show J = act e (fun x => .addLeft (-e (x ∘ .inl))) * act e fun _ => .neg G by
      rw [← map_mul]; refine congrArg (act e) ?_; ext; simp [sub_eq_add_neg], 𝒞.gate_mul, gate_act_eq_self_of_dependsOn e 𝒞 t (dependsOn_const _) (by simp)]
  have three : J * (S * J * S * J) = S := by ext x (b | b | b) <;> simp [J, hS, act_apply, comp_def, sub_eq_add_neg]
  let r := 𝒞.q (vec a 0); let c := 𝒞.q (vec 0 (vec a 0))
  have rc : move 𝒞 S r = c ∧ move 𝒞 S c = r := by
    constructor <;> refine Flag.ext fun t => (𝒞.move_q _ _ t hS).trans ?_ <;> congr 2 <;> ext (_ | _ | _) <;> rfl
  have far : B⁻¹ ≤ dist c r := inv_le_dist p (𝒞.integrable_q _) (𝒞.integrable_q _) ((𝒞.fourth_q _).trans (by simpa [n]))
    ((𝒞.fourth_q _).trans (by simpa [n])) (by simp [c, r, d2_sq, norm_q, 𝒞.pair_q, n]; norm_num)
  have source : dist (move 𝒞 (S * J * S) r) r ≤ dist (move 𝒞 J (𝒞.q (vec (-a) 0))) (𝒞.q (vec (-a) 0)) := by
    have total : move 𝒞 J (𝒞.q (vec a (vec a 0))) = 𝒞.q (vec a (vec a 0)) :=
      Flag.ext fun t => gate_act_eq_self_of_dependsOn e 𝒞 t (J := Set.range .inl) (by simp +contextual [DependsOn, comp_def]) (by simp)
    have : c = 𝒞.q (vec (-a) 0 + vec a (vec a 0)) := congrArg _ (by ext (_ | _) <;> simp)
    rw [move_mul, move_mul, rc.1, ← rc.2, dist_move, this, q_add, move_add, total]; apply dist_add_le
  have u := dist_move_mul 𝒞 J (S * J * S * J) r
  rw [three, rc.1] at u
  simp only [neg]; by_contra! h
  linarith [h a rfl, h (-a) (by simp), dist_move_mul 𝒞 (S * J * S) J r]

end GaussianFoundations.Theta.Marks
end
end

-- ChargedBits/Charge.lean
section
noncomputable section
namespace GaussianFoundations.TestsBoundedBy
open GaussianFoundations.Flag MeasureTheory Filter Topology Finsupp

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : Flag α} {C : ℝ}

theorem law_congr (h : ∀ t, rk (y t) = rk (z t)) : y.law = z.law := ext_tail _ _ (by simpa)
theorem norm_sq_eq (y : Flag α) : ‖y‖ ^ 2 = ∫ x, x ^ 2 ∂y.law := Real.sq_sqrt (by positivity)

def HasKurtosisBound (C : ℝ) (y : Flag α) : Prop := Integrable (fun x => x ^ 4) y.law ∧ ∫ x, x ^ 4 ∂y.law ≤ C * (‖y‖ ^ 2) ^ 2

theorem HasKurtosisBound.map (h : HasKurtosisBound C y) (c : ℝ) (e : z.law = y.law.map (c * ·)) : HasKurtosisBound C z := by
  rw [HasKurtosisBound, norm_sq_eq] at *
  rw [e, integrable_map_measure, integral_map, integral_map]; any_goals fun_prop
  simp only [Function.comp_def, mul_pow, integral_const_mul]
  exact ⟨h.1.const_mul _, by linear_combination (c ^ 2) ^ 2 * h.2⟩

theorem HasKurtosisBound.smul (h : HasKurtosisBound C y) (c : ℝ) : HasKurtosisBound C (c • y) := h.map _ (y.law_comp _)

theorem HasKurtosisBound.add [CompleteSpace α] (h : HasKurtosisBound C y) (h' : HasKurtosisBound C z) (l : 3 ≤ C) (one : rk (⊤ : α) = 1) (m : y.mean = 0) (m' : z.mean = 0)
    (i : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) : HasKurtosisBound C (y + z) := by
  have p {y : Flag α} (h : HasKurtosisBound C y) {k} (l : k ≤ 4) : Integrable (fun x => x ^ k) y.law := (integrable_norm_iff (by fun_prop)).1 <| by
    simpa using integrable_norm_pow_of_le (f := fun x : ℝ => x) (by fun_prop) l (by simpa using h.1.norm)
  have t k (m : k ∈ Finset.range (4 + 1)) := ((p h (Finset.mem_range_succ_iff.1 m)).mul_prod (p h' (Nat.sub_le 4 k))).mul_const (Nat.choose 4 k : ℝ)
  rw [HasKurtosisBound, integral_law_add y z _, law_add, integrable_map_measure (by fun_prop) (by fun_prop), joint_eq_prod i, Flag.norm_add_sq, pair_eq_mul i, m]
  simp only [Function.comp_def, add_pow _ _ 4]
  refine ⟨integrable_finsetSum _ t, ?_⟩
  rw [integral_finsetSum _ t]
  simp only [integral_mul_const, fun k => integral_prod_mul (μ := y.law) (ν := z.law) (fun x => x ^ k) fun x => x ^ (4 - k)]
  rw [mean] at m m'
  simp [Finset.sum_range_succ, one, m, m', ← norm_sq_eq, Nat.choose]
  linear_combination h.2 + h'.2 + 2 * ‖y‖ ^ 2 * ‖z‖ ^ 2 * l

theorem integrable_iff [CompleteSpace α] (h : y + z = 0) :
    Integrable (fun x => x ^ 4) y.law ↔ Summable fun k : ℕ => rk (⊤ : α) - rk (y (-√√k) ⊓ z (-√√k)) := by
  have ms (k : ℕ) : MeasurableSet {x : ℝ | k < x ^ 4} := by measurability
  have e (k : ℕ) : rk (⊤ : α) - rk (y (-√√k) ⊓ z (-√√k)) = y.law.real {x | k < x ^ 4} := by
    rw [sub_eq_iff_comm, ← y.law_univ, ← measureReal_compl (ms k), ← (isJoint y z).quadrant, ← (isJoint y z).fst,
      map_measureReal_apply measurable_fst (ms k).compl]
    refine measureReal_congr (eventuallyEqSet_iff.2 ((add_eq_zero_iff_ae.1 h).mono fun p e => ?_))
    have : |p.1| ≤ √√k ↔ p.1 ^ 4 ≤ k := by rw [Real.le_sqrt, Real.le_sqrt, sq_abs, ← pow_mul] <;> positivity
    simp [← this, abs_le, eq_neg_of_add_eq_zero_right e, Prod.le_def]
  have s : ∑' k : ℕ, y.law {x | k < x ^ 4} = ∫⁻ x, ‖(⌈x ^ 4⌉₊ : ℝ)‖ₑ ∂y.law := by
    simp only [← lintegral_indicator_one (ms _)]
    rw [← lintegral_tsum fun k => (measurable_one.indicator (ms k)).aemeasurable]; congr 1; ext x
    rw [tsum_eq_sum (s := .range ⌈x ^ 4⌉₊) (by simp [Nat.lt_ceil]), Finset.sum_congr rfl (g := fun _ => 1) (by simp +contextual [Nat.lt_ceil])]; simp
  have c : Measurable fun x : ℝ => (⌈x ^ 4⌉₊ : ℝ) := measurable_from_nat.comp (Measurable.nat_ceil (by fun_prop))
  trans Integrable (fun x : ℝ => (⌈x ^ 4⌉₊ : ℝ)) y.law
  · exact ⟨fun i => (i.add (integrable_const 1)).mono' c.aestronglyMeasurable (.of_forall fun x => by simpa using (Nat.ceil_lt_add_one (by positivity)).le),
      fun i => i.mono' (by fun_prop) (.of_forall fun x => (Real.norm_of_nonneg (by positivity)).trans_le (Nat.le_ceil _))⟩
  simp only [e, Integrable, c.aestronglyMeasurable, true_and, HasFiniteIntegral, ← s]
  exact ⟨fun h => ENNReal.summable_toReal h.ne, fun h => by simpa using h.tsum_ofReal_lt_top⟩

end

structure Steps (L : Lin) [World L] where
  Y : (Site →₀ ℝ) → ℝ → L.Sub Unit
  neutral (ξ t) : Neutral (Y ξ t)
  on (ξ t) : On ξ.support (Y ξ t)
  anti (ξ) : Antitone (Y ξ)
  inf (ξ η s t) : Y ξ s ⊓ Y η t ≤ Y (ξ + η) (s + t)
  zero {t} : 0 < t → Y 0 t = ⊥
  sup (ξ t) : Y ξ t ⊔ Y (-ξ) (-t) = ⊤
  smul (ξ t) {c : ℝ} : 0 < c → Y (c • ξ) t = Y ξ (t / c)
  same (a b c t) : rk (Y (single a c) t) = rk (Y (single b c) t)
  fourth : ∃ a, Summable fun k : ℕ => 1 - rk (Y (single a 1) (-√√k) ⊓ Y (-single a 1) (-√√k))
  ne : ∃ a b, ∃ t > 0, Y (single a 1 + -single b 1) t ≠ ⊥

namespace Steps
variable {L : Lin} [World L] (S : Steps L) (ξ η : Site →₀ ℝ)

theorem inf_eq {s t} (h : 0 < s + t) : S.Y ξ s ⊓ S.Y (-ξ) t = ⊥ := by simpa [S.zero h] using S.inf ξ (-ξ) s t
theorem zero_top {t} (h : t ≤ 0) : S.Y 0 t = ⊤ := top_le_iff.1 (le_trans (by simpa using S.sup 0 0) (S.anti 0 h))

theorem decay : ∃ C, ∀ t > 0, (1 - rk (S.Y ξ (-t))) * t ^ 4 ≤ C := by
  have zero : ∃ C, ∀ t > 0, (1 - rk (S.Y 0 (-t))) * t ^ 4 ≤ C := ⟨0, fun t p => by simp [S.zero_top, p.le]⟩
  induction ξ using Finsupp.induction_linear with
  | zero => exact zero
  | add ξ η a b =>
    obtain ⟨⟨C, a⟩, D, b⟩ := And.intro a b
    refine ⟨16 * (C + D), fun t p => ?_⟩
    have i := rk_mono (S.inf ξ η (-(t / 2)) (-(t / 2))); rw [← neg_add, add_halves] at i
    linear_combination 16 * (a _ (half_pos p) + b _ (half_pos p)) +
      t ^ 4 * (i - rk_sup_add_inf (S.Y ξ (-(t / 2))) (S.Y η (-(t / 2))) + rk_le_one (S.Y ξ (-(t / 2)) ⊔ S.Y η (-(t / 2))))
  | single b c =>
    obtain rfl | ne := eq_or_ne c 0; simpa using zero
    obtain ⟨a, C, h⟩ := S.fourth
    have q := abs_pos.2 ne
    refine ⟨C * |c| ^ 4, fun t p => ?_⟩
    have := sub_nonneg.2 (rk_le_one (S.Y (single b c) (-t)))
    grw [← div_le_iff₀ (by positivity), mul_div_assoc, ← div_pow, Nat.le_ceil ((t / |c|) ^ 4), ← nsmul_eq_mul', ← Finset.card_range ⌈_⌉₊]
    refine (Finset.card_nsmul_le_sum _ _ _ fun k m => ?_).trans (sum_le_hasSum _ (fun _ _ => sub_nonneg.2 (rk_le_one _)) h)
    have l : √√k ≤ t / |c| := by
      rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity), ← pow_mul]; exact (Nat.lt_ceil.1 (Finset.mem_range.1 m)).le
    rw [S.same b a]; gcongr
    obtain e | e := abs_choice c
    · rw [show single a c = |c| • single a 1 by simp [e], S.smul _ _ q, neg_div]; apply rk_mono; exact inf_le_of_left_le (S.anti _ (neg_le_neg l))
    · rw [show single a c = |c| • -single a 1 by simp [e], S.smul _ _ q, neg_div]; apply rk_mono; exact inf_le_of_right_le (S.anti _ (neg_le_neg l))

theorem tame : Flag.Tame (S.Y ξ) := by
  obtain ⟨⟨C, a⟩, D, b⟩ := And.intro (S.decay ξ) (S.decay (-ξ))
  refine .of_le (S.anti ξ) (g := fun k => (C + 16 * D) / k ^ 4) (((Real.summable_nat_pow_inv (p := 3)).2 (by simp) |>.mul_left (C + 16 * D)).congr
    fun k => by obtain _ | k := k; simp; field_simp) ((eventually_gt_atTop 0).mono fun k p => ?_)
  replace p : (0 : ℝ) < k := by simpa
  have r := rk_sup_add_inf (S.Y ξ k) (S.Y (-ξ) (-(k / 2)))
  rw [S.inf_eq ξ (by linarith), rk_bot] at r
  rw [le_div_iff₀ (by positivity), tails, show rk (⊤ : L.Sub Unit) = 1 by simp]
  linear_combination a k p + 16 * b _ (half_pos p) + (k : ℝ) ^ 4 * (rk_le_one (S.Y ξ k ⊔ S.Y (-ξ) (-(k / 2))) - r)

def raw : Flag (L.Sub Unit) := reg _ (S.tame ξ)

theorem le_unadjusted (t) : S.Y ξ t ≤ S.raw ξ t := le_reg _ t
theorem tendsto (t) : Tendsto (S.Y ξ) (𝓝[<] t) (𝓝 (S.raw ξ t)) := tendsto_reg _ t
theorem near : Near (S.raw ξ) (S.Y ξ) := near_reg _

theorem auxiliaryMap_zero : S.raw 0 = 0 := (S.near 0).eq fun s t l => by
  have e t : S.Y 0 t = (0 : Flag _) t := by rw [Flag.zero_apply]; split_ifs with h; exacts [S.zero_top h, S.zero (not_le.1 h)]
  simpa only [e, and_self] using Flag.antitone _ l.le

theorem flag_additive_raw : Flag.Additive S.raw := by
  have le ξ η a b : S.raw ξ a ⊓ S.raw η b ≤ S.raw (ξ + η) (a + b) := ge_of_tendsto (S.tendsto ..) <| eventually_mem_nhdsWithin.mono fun t (l : t < a + b) =>
    (inf_le_inf (S.near ξ (s := (t + a - b) / 2) (by linarith)).1 (S.near η (s := (t + b - a) / 2) (by linarith)).1).trans
      ((S.inf ..).trans (S.anti _ (by linarith)))
  have m ξ η : (S.raw ξ).mean + (S.raw η).mean ≤ (S.raw (ξ + η)).mean := by simpa using mean_mono (add_le_iff.2 (le ξ η))
  have o ξ : (S.raw (-ξ)).mean = -(S.raw ξ).mean := mean_opposite <| le_antisymm (by simpa [S.auxiliaryMap_zero] using add_le_iff.2 (le ξ (-ξ)))
    (Flag.add_nonneg_iff.2 fun a b l => top_le_iff.1 ((S.sup ξ a).ge.trans (sup_le_sup (S.le_unadjusted ..) ((S.anti _ (by linarith)).trans (S.le_unadjusted ..)))))
  exact fun ξ η => (add_eq (le ξ η) (by have := m (ξ + η) (-η); rw [o, add_neg_cancel_right] at this; linarith)).symm

theorem unadjusted_smul {c : ℝ} (p : 0 ≤ c) : S.raw (c • ξ) = c • S.raw ξ := by
  obtain rfl | p := p.eq_or_lt; simp [S.auxiliaryMap_zero]
  exact (S.near _).eq fun s t l => by simpa only [Flag.smul_apply _ p, S.smul _ _ p] using S.near ξ (div_lt_div_of_pos_right l p)

theorem rk_raw_single_eq (a b c t) : rk (S.raw (single a c) t) = rk (S.raw (single b c) t) :=
  tendsto_nhds_unique (((continuous_rk.tendsto _).comp (S.tendsto ..)).congr (S.same a b c)) ((continuous_rk.tendsto _).comp (S.tendsto ..))

def flag : Flag (L.Sub Unit) := (S.raw ξ).shift (-(S.raw ξ).mean)

@[simp] theorem mean_flag : (S.flag ξ).mean = 0 := by simp [flag]
theorem on_flag (t) : On ξ.support (S.flag ξ t) := ((S.near ξ).isIn (On.closed _ _) (S.on ξ)).shift _ t
theorem neutral_flag (t) : Neutral (S.flag ξ t) := ((S.near ξ).isIn (closed_neutral _) (S.neutral ξ)).shift _ t

theorem additive : Flag.Additive S.flag := fun ξ η => by
  simp only [flag, S.flag_additive_raw ξ η, shift_add, add_shift, shift_shift, mean_add]; congr 1; ring
theorem flag_smul {c : ℝ} (p : 0 ≤ c) : S.flag (c • ξ) = c • S.flag ξ := by simp [flag, S.unadjusted_smul _ p, smul_shift _ p, mean_smul _ p]

variable {ξ η} in
theorem emb_flag (π : Emb L L) (h : ∀ t, π (S.Y ξ t) = S.Y η t) (t) : π (S.flag ξ t) = S.flag η t := by
  have e t : π (S.raw ξ t) = S.raw η t := tendsto_nhds_unique (((π.continuous.tendsto _).comp (S.tendsto ..)).congr h) (S.tendsto ..)
  simp [flag, e, mean, law_congr (y := S.raw ξ) (z := S.raw η) (by simp [← e])]

theorem law_single (a b) (c : ℝ) : (S.flag (single b c)).law = (S.flag (single a 1)).law.map (c * ·) := by
  rw [law_congr (z := S.flag (single a c)) (by simp [flag, S.rk_raw_single_eq b a, mean, law_congr (S.rk_raw_single_eq b a c)])]
  have k {c : ℝ} (p : 0 ≤ c) : (S.flag (single a c)).law = (S.flag (single a 1)).law.map (c * ·) := by
    rw [← smul_single_one, S.flag_smul _ p, Flag.smul_eq _ p, law_comp]
  obtain p | p := le_total 0 c; exact k p
  rw [law_opposite (y := S.flag (single a (-c))) (by simpa using S.additive.add_neg (single a (-c))), k (neg_nonneg.2 p),
    Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

variable {ξ η} in
theorem indep (d : Disjoint ξ.support η.support) (s t) : rk (S.flag ξ s ⊓ S.flag η t) = rk (S.flag ξ s) * rk (S.flag η t) := by
  rw [← Tensor.rk_tens (S.on_flag ξ s) (On.compl (S.on_flag η t) (Finset.disjoint_coe.2 d)), ← rk_reindex (.prodPUnit Unit), Lin.Sub.tens_unit,
    Lin.Sub.pow_unit]

theorem exists_pair : ∃ v > 0, ∀ ξ η, pair (S.flag ξ) (S.flag η) = v * ξ.sum fun s x => x * η s := by
  obtain ⟨a, b, t, p, ne⟩ := S.ne
  have smul ξ s (c : ℝ) : pair (S.flag ξ) (S.flag (single s c)) = c * pair (S.flag (single s 1)) (S.flag ξ) := by
    wlog p : 0 ≤ c generalizing c
    · simpa [S.additive.pair_neg] using this (-c) (by linarith)
    rw [← smul_single_one, S.flag_smul _ p, pair_smul_right _ _ p, Flag.pair_comm]
  have key ξ η : pair (S.flag ξ) (S.flag η) = ‖S.flag (single a 1)‖ ^ 2 * ξ.sum fun s x => x * η s := by
    induction ξ using Finsupp.induction_linear with
    | zero => simp [S.additive.zero]
    | add ξ ζ x y => rw [Flag.pair_comm] at x y ⊢; rw [S.additive.pair_add, x, y, sum_add_index' (by simp) (by simp [add_mul]), mul_add]
    | single s c =>
      rw [sum_single_index (zero_mul _)]
      induction η using Finsupp.induction_linear with
      | zero => simp [S.additive.zero]
      | add _ _ x y => simp [S.additive.pair_add, x, y, mul_add]
      | single u d =>
        rw [smul, smul]
        obtain rfl | e := eq_or_ne s u
        · simp [Flag.pair_self, norm_sq_eq, S.law_single a s]; ring
        · simp [pair_eq_mul (S.indep (ξ := single s 1) (η := single u 1) (by simp [support_single, e, e.symm])), e]
  refine ⟨_, (sq_nonneg _).lt_of_ne' fun z => ne (le_bot_iff.1 ((S.le_unadjusted ..).trans_eq ?_)), key⟩
  have e : S.flag (single a 1 + -single b 1) = 0 := by
    rw [← Flag.norm_eq_zero, ← sq_eq_zero_iff, ← Flag.pair_self, key, z, zero_mul]
  have m : (S.raw (single a 1 + -single b 1)).mean = 0 := by
    rw [S.flag_additive_raw, mean_add, mean_opposite (S.flag_additive_raw.add_neg _), mean, mean, law_congr (S.rk_raw_single_eq a b 1), add_neg_cancel]
  simpa [flag, m, Flag.zero_apply, p.not_ge] using congr($e t)

theorem exists_hasKurtosisBound : ∃ C, ∀ ξ, HasKurtosisBound C (S.flag ξ) := by
  obtain ⟨a, h⟩ := S.fourth
  obtain ⟨v, p, e⟩ := S.exists_pair
  have i := (integrable_iff (S.flag_additive_raw.add_neg (single a 1))).2 <| h.of_nonneg_of_le (fun _ => sub_nonneg.2 (rk_mono le_top))
    fun k => sub_le_sub (by simp) (rk_mono (inf_le_inf (S.le_unadjusted ..) (S.le_unadjusted ..)))
  have n : ‖S.flag (single a 1)‖ ^ 2 = v := by simpa [Flag.pair_self] using e (single a 1) (single a 1)
  obtain ⟨C, l, l'⟩ := exists_ge_ge 3 ((∫ x, x ^ 4 ∂(S.flag (single a 1)).law) / v ^ 2)
  have k : HasKurtosisBound C (S.flag (single a 1)) := by
    refine ⟨?_, n ▸ (div_le_iff₀ (by positivity)).1 l'⟩
    rw [flag, shift, law_comp, integrable_map_measure (by fun_prop) (by fun_prop)]; generalize -(S.raw _).mean = m
    refine ((i.add (integrable_const (m ^ 4))).const_mul (2 ^ 3)).mono' (by fun_prop) (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (Even.pow_nonneg (by decide) _)).trans_le (Even.add_pow_le (by decide))
  refine ⟨C, fun ξ => ?_⟩
  induction ξ using Finsupp.induction with
  | zero => simpa using k.map 0 (S.law_single a a 0)
  | single_add b c ξ m z h =>
    rw [S.additive]; exact (k.map c (S.law_single ..)).add h l (by simp) (by simp) (by simp) (S.indep (by simpa [support_single _ z] using m))

end Steps
end GaussianFoundations.TestsBoundedBy
end
end

-- RiemannRoch/Stage/LargeNumbers.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset MeasureTheory Real
variable {τ β m : ℝ}

theorem exp_neg_mul_le_max {x : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (hβ : 0 < β) :
    exp (-(β / τ) * x) ≤ 1 - β * (1 - β) + β / τ * (1 - β) * max (τ - x) 0 := by
  obtain ⟨θ, rfl⟩ : ∃ θ, β = θ * τ := ⟨β / τ, by field_simp⟩
  have hθ : 0 < θ := pos_of_mul_pos_left hβ hτ.le
  rw [mul_div_cancel_right₀ _ hτ.ne', ← sub_self τ, max_sub_sub_left]
  have y : 0 ≤ θ * min x τ := by positivity
  calc _ ≤ exp (-(θ * min x τ)) := exp_le_exp.2 (by nlinarith [min_le_left x τ])
    _ ≤ (θ * min x τ + 1)⁻¹ := by rw [exp_neg]; gcongr; exact add_one_le_exp _
    _ ≤ 1 - θ * min x τ + (θ * min x τ) ^ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [pow_nonneg y 3]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (min_le_right x τ) (mul_nonneg hθ.le y)]

theorem lower_tail {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} {k : ℕ} (hf : Continuous f) (hτ : 0 < τ) (hβ : 0 < β)
    (β1 : β ≤ 1) (pμ : ∀ᵐ x ∂μ, 0 ≤ f x) (pν : ∀ᵐ x ∂ν, 0 ≤ f x) (e : ∀ θ, ∫ x, exp (θ * f x) ∂ν = (∫ x, exp (θ * f x) ∂μ) ^ k)
    (h : ∫ x, max (τ - f x) 0 ∂μ ≤ (τ - m) * μ.real .univ) :
    ∫ x, max (k * (1 - β) * m - f x) 0 ∂ν ≤ τ / β * μ.real .univ ^ k := by
  have θ : 0 < β / τ := by positivity
  have iμ : Integrable (fun x => max (τ - f x) 0) μ := .of_bound (by fun_prop) τ <| pμ.mono fun x p => by
    rw [norm_of_nonneg (by simp)]; simp [p, hτ.le]
  have iν : Integrable (fun x => exp (-(β / τ) * f x)) ν := .of_bound (by fun_prop) 1 <| pν.mono fun x p => by simp; positivity
  have one : ∫ x, exp (-(β / τ) * f x) ∂μ ≤ μ.real .univ * exp (-(β / τ * (1 - β) * m)) := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) ((integrable_const _).add (iμ.const_mul _))
      (pμ.mono fun x p => exp_neg_mul_le_max p hτ hβ)).trans ?_
    rw [integral_add' (integrable_const _) (iμ.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have := sub_nonneg.2 β1
    grw [h, ← add_one_le_exp]
    apply le_of_eq; field_simp; ring
  calc _ ≤ ∫ x, τ / β * exp (k * (β / τ * (1 - β) * m)) * exp (-(β / τ) * f x) ∂ν := by
        refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (iν.const_mul _) (.of_forall fun x => max_le ?_ (by positivity))
        beta_reduce
        grw [mul_assoc (τ / β), ← exp_add, ← add_one_le_exp]
        field_simp; linarith
    _ ≤ τ / β * exp (k * (β / τ * (1 - β) * m)) * (μ.real .univ * exp (-(β / τ * (1 - β) * m))) ^ k := by rw [integral_const_mul, e]; gcongr
    _ = _ := by rw [exp_nat_mul, mul_assoc, ← mul_pow, mul_left_comm, ← exp_add]; simp

variable {L : Lin} [World L] {Y : L.Sub Unit} {g : ℕ → Equiv.Perm Site}

theorem laplace_adds {X' X Y' Y Z' Z : L.Sub Unit} (p : Adds X' X Y' Y Z' Z) (θ : ℝ) :
    ∫ x, exp (θ * x) ∂slopes Z' Z = (∫ x, exp (θ * x) ∂slopes X' X) * ∫ x, exp (θ * x) ∂slopes Y' Y := by
  rw [p.slopes_eq, Measure.conv, integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  simp only [mul_add, exp_add]

theorem slopes_bot_top : slopes (⊥ : L.Sub Unit) ⊤ = .dirac 0 :=
  slopes_eq (isSubbundlePair_bot Bdl.top) (integrable_dirac (by simp)) fun w => by simp [h0_neutral Neutral.bot Neutral.top bot_le]

variable (b : Bdl Y) (i : Pairwise fun j k => Indep (perm (g j) Y) (perm (g k) Y)) (d : Finset ℕ) (hτ : 0 < τ) (hβ : 0 < β) (β1 : β ≤ 1)
include b i hτ hβ β1

theorem h1_power_le (h : ∀ X, Bdl X → Y ≤ X → m * (1 - rk Y) ≤ ht X + τ * (rk X - rk Y)) :
    h1 (d.sup fun j => perm (g j) Y) ⊤ (-(#d * (1 - β) * m)) ≤ τ / β * (1 - rk Y) ^ #d := by
  have bg j := (subbundle_perm_iff (g j)).2 b
  have q (d : Finset ℕ) : IsSubbundlePair (d.sup fun j => perm (g j) Y) ⊤ := isSubbundlePair_top (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have y := isSubbundlePair_top b
  have := lower_tail (m := m) (k := #d) continuous_id' hτ hβ β1 ((slopesGe_iff_ae y).1 (slopesGe_top _))
    ((slopesGe_iff_ae (q d)).1 (slopesGe_top _)) (fun θ => ?_) ?_
  · simpa [h1_eq_integral (q d), slopes_univ y, neg_add_eq_sub] using this
  · induction d using Finset.cons_induction with
    | empty => simp [slopes_bot_top]
    | cons k d n ih =>
      rw [sup_cons, laplace_adds (adds_quot_quot (bg k) (q d).1 (Indep.finsetSup fun j m => i (ne_of_mem_of_not_mem m n)).symm), ih,
        card_cons, pow_succ', ← slopes_perm (g k) y, Lax.map_top]
  · have := h1_le y (w := -τ) (C := (τ - m) * (1 - rk Y)) fun X x l _ => by simp; linarith [h X x l]
    simpa [h1_eq_integral y, slopes_univ y, neg_add_eq_sub] using this

theorem h0_power_le (h : ∀ X, Bdl X → X ≤ Y → m * rk Y ≤ ht X + τ * (rk Y - rk X)) :
    h0 ⊥ (d.inf fun j => perm (g j) Y) (#d * (1 - β) * m) ≤ τ / β * rk Y ^ #d := by
  have bg j := (subbundle_perm_iff (g j)).2 b
  have q (d : Finset ℕ) : IsSubbundlePair ⊥ (d.inf fun j => perm (g j) Y) := isSubbundlePair_bot (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
  have y := isSubbundlePair_bot b
  have := lower_tail (μ := slopes ⊥ Y) (ν := slopes ⊥ (d.inf fun j => perm (g j) Y)) (m := m) (k := #d) continuous_neg hτ hβ β1
    (by simpa using (slopesLe_iff_ae y).1 (slopesLe_bot _)) (by simpa using (slopesLe_iff_ae (q d)).1 (slopesLe_bot _)) (fun θ => ?_) ?_
  · simpa [h0_eq_integral (q d), slopes_univ y, add_comm] using this
  · simp only [← neg_mul_comm]
    induction d using Finset.cons_induction with
    | empty => simp [slopes_bot_top]
    | cons k d n ih =>
      rw [inf_cons, laplace_adds (adds_sub_sub (bg k) (q d).2 (Indep.finsetInf fun j m => i (ne_of_mem_of_not_mem m n)).symm), ih,
        card_cons, pow_succ', ← slopes_perm (g k) y, Lax.map_bot]
  · have := h0_le y (w := τ) (C := (τ - m) * rk Y) fun X x _ l => by simp; linarith [h X x l]
    simpa [h0_eq_integral y, slopes_univ y, add_comm] using this

end GaussianFoundations.RiemannRochFamily
end
end

-- RiemannRoch/Stage/Block.lean
section
noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset Real Filter
variable {L : Lin} [World L] {A I J : L.Sub Unit} {g : ℕ → Equiv.Perm Site} {γ σ η s D Q : ℝ}

theorem ht_lower_bound_of_robust (b : Bdl A) (i : Pairwise fun j k => Indep (perm (g j) A) (perm (g k) A)) {d : Finset ℕ} (γ0 : 0 < γ) (γ4 : 4 * γ ≤ 1)
    (σ0 : 0 < σ) (large : 1 ≤ γ * #d) (mean : #d * ht A = σ * (1 - rk A))
    (robust : ∀ X, Bdl X → (1 - γ) * ht A ≤ ht X + γ ^ 2 * σ * dist X A) (hJ : J = d.sup fun j => perm (g j) A) (X) (x : Bdl X) :
    σ * (1 - rk (X ⊔ J)) - 7 * γ * σ * (1 - rk J) ≤ ht X + 2 * γ * σ * exc J X := by
  have γ1 : γ ≤ 1 := by linarith
  have k0 : (0 : ℝ) < #d := pos_of_mul_pos_right (one_pos.trans_le large) γ0.le
  obtain ⟨e, he⟩ : ∃ e, 1 - rk A = #d * e := ⟨(1 - rk A) / #d, by field_simp⟩
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_right (by linarith [rk_le_one A]) k0
  have ha : ht A = σ * e := mul_left_cancel₀ k0.ne' (by rw [mean, he]; ring)
  have q := isSubbundlePair_bot b
  have on {S g t} (o : On S (perm g A)) := on_perm.2 (on_step q (On _).bot (on_perm.1 o) t)
  obtain ⟨Y, y, l, low, hY, iY⟩ : ∃ Y, Bdl Y ∧ Y ≤ A ∧ SlopesGe 0 ⊥ Y (-(2 * γ * σ)) ∧ ht Y ≤ ht A + -(2 * γ * σ) * (rk A - rk Y) ∧
      Pairwise fun j k => Indep (perm (g j) Y) (perm (g k) Y) :=
    ⟨_, bundle_step q _, step_le q _, slopesGe_step q _, ht_step_le_right q _, fun j k n => (i n).imp fun S => .imp on on⟩
  have r := sub_nonneg.2 (rk_mono l)
  have near : rk A - rk Y ≤ e := by
    have := robust Y y
    rw [dist_of_le l, ha] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos γ0 σ0)
    linarith [mul_le_mul_of_nonneg_left γ1 (by positivity : 0 ≤ γ * σ * (rk A - rk Y))]
  have power : (1 - rk Y) ^ #d ≤ 3 * (1 - rk J) := calc
    _ ≤ ((1 + (#d : ℝ)⁻¹) * (1 - rk A)) ^ #d := pow_le_pow_left₀ (sub_nonneg.2 (rk_le_one _)) (by rw [he]; field_simp; linarith) _
    _ ≤ 3 * (1 - rk A) ^ #d := by rw [mul_pow, he]; gcongr; exact one_add_inv_pow_le_exp.trans exp_one_lt_three.le
    _ = _ := by simp [hJ, rk_finsetSup_indep (i.set_pairwise _)]
  have tail := h1_power_le (m := (1 - 3 * γ) * σ / #d) (τ := γ ^ 2 * σ) y iY d (by positivity) γ0 γ1 fun X x lX => by
    have := robust X x
    grw [dist_triangle_left X A Y, dist_of_le l, dist_of_le lX, near, ha] at this
    have lo : e ≤ (1 - rk Y) / #d := by rw [le_div_iff₀ k0]; linarith
    have hi : (1 - rk Y) / #d ≤ (1 + γ) * e := by rw [div_le_iff₀ k0]; linarith [mul_le_mul_of_nonneg_left large e0]
    linear_combination this + σ * hi + (3 * γ * σ) * lo + (γ * σ * e) * γ1
  rw [show #d * (1 - γ) * ((1 - 3 * γ) * σ / #d) = (1 - 4 * γ + 3 * γ ^ 2) * σ by field_simp; ring,
    show γ ^ 2 * σ / γ = γ * σ by field_simp] at tail
  have slopes := SlopesGe.finsetSup (s := d) (fun j _ => low.perm (isSubbundlePair_bot y) (g j)) fun j _ => (isSubbundlePair_bot y).perm (g j)
  set J' := d.sup fun j => perm (g j) Y
  have j' : Bdl J' := Bdl.finsetSup fun j _ => (subbundle_perm_iff _).2 y
  have lJ : J' ≤ J := hJ ▸ sup_mono_fun fun j _ => by simpa
  have upper := (le_h1 (isSubbundlePair_top j') (Bdl.sup x j') le_sup_right le_top _).trans tail
  have lower := slopesGe_zero.1 slopes (J' ⊓ X) (Bdl.inf j' x) (by simp) inf_le_left
  rw [ht_top, rk_top, Nat.card_unique, Nat.cast_one] at upper
  rw [← excess_eq_rank_sub_rank_inf₂] at lower
  have := sub_nonneg.2 γ4
  linear_combination upper + lower + ht_sup_add_inf x j' - congrArg ht (inf_comm X J') + γ * σ * power + 2 * γ * σ * excess_mono₃ lJ (le_refl X) +
    3 * γ ^ 2 * σ * rk_le_one (X ⊔ J') + (1 - 4 * γ) * σ * rk_mono (sup_le_sup_left lJ X) + 4 * γ * σ * rk_mono (le_sup_right : J ≤ X ⊔ J)

structure Block (η Q s D : ℝ) (I : L.Sub Unit) : Prop where
  bdl : Bdl I
  pos : 0 < D
  le : D ≤ η * s
  slopes : SlopesLe 0 I ⊤ (Q * s)
  ht_le : ht I ≤ 2 * D
  moderate (X) : Bdl X → X ≤ I → D ≤ ht X + η ^ 3 * s / 8 * (rk I - rk X)

theorem Block.mono {η'} (h : Block η Q s D I) (η0 : 0 < η) (s0 : 0 < s) (l : η ≤ η') : Block η' Q s D I :=
  { h with le := by grw [h.le, l], moderate X x k := by have := sub_nonneg.2 (rk_mono k); grw [h.moderate X x k, l] }

theorem Block.rk_step_le (h : Block η Q s D I) (η0 : 0 < η) (η1 : η ≤ 1) (s0 : 0 < s)
    (i : Pairwise fun j k => Indep (perm (g j) I) (perm (g k) I)) {d : Finset ℕ} (l : #d * D ≤ 2 * s) :
    rk (step ⊥ (d.inf fun j => perm (g j) I) (η * s - #d * D)) ≤ η := by
  have q := isSubbundlePair_bot (Bdl.finsetInf (s := d) fun j _ => (subbundle_perm_iff (g j)).2 h.bdl)
  have := (mul_step_le q (η * s - #d * D) _).trans <| h0_power_le (β := η / 4) h.bdl i d (τ := η ^ 3 * s / 8) (by positivity) (by positivity)
    (by linarith) fun X x l => (mul_le_of_le_one_right h.pos.le (rk_le_one _)).trans (h.moderate X x l)
  grw [pow_le_one₀ (rk_nonneg I) (rk_le_one I), rk_bot, sub_zero, show η ^ 3 * s / 8 / (η / 4) * 1 = η * s / 2 * η by field_simp; ring] at this
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right (by linear_combination η / 4 * l) (rk_nonneg _)).trans this) (by positivity)

theorem block_step (b : Bdl J) (η0 : 0 < η) (η2 : η ≤ 1 / 2) (s0 : 0 < s) (σ0 : 0 < σ) (γ0 : 0 < γ) (γη : 112 * γ ≤ η ^ 2)
    (γQ : 16 * γ * Q ≤ η ^ 3) (lo : (1 + η / 4) * σ ≤ Q * s) (hi : Q * s ≤ (1 + η / 2) * σ) (e0 : 0 < 1 - rk J) (small : Q * (1 - rk J) ≤ η)
    (mean : ht J = σ * (1 - rk J)) (h : ∀ X, Bdl X → σ * (1 - rk (X ⊔ J)) - 7 * γ * σ * (1 - rk J) ≤ ht X + 2 * γ * σ * exc J X) :
    Block η Q s ((1 - η) * (Q * s) * (1 - rk J)) (step J ⊤ (Q * s)) := by
  have q := isSubbundlePair_top b
  obtain ⟨i, l, hI, slopes⟩ : _ ∧ _ ∧ _ ∧ _ := ⟨bundle_step q (Q * s), le_step q (Q * s), ht_step_le_left q (Q * s), slopesLe_step q (Q * s)⟩
  generalize step J ⊤ (Q * s) = I at *
  have σQ : σ ≤ Q * s := by linarith [mul_pos η0 σ0]
  have Q0 := σ0.trans_le σQ
  have η1 : 0 < 1 - η := by linarith
  have r := sub_nonneg.2 (rk_mono l)
  have near : rk I - rk J ≤ η / 4 * (1 - rk J) := by
    have := h I i
    rw [sup_eq_left.2 l, excess_eq_zero₂.2 l] at this
    refine le_of_mul_le_mul_left ?_ (mul_pos η0 σ0)
    linear_combination 4 * (this + hI + mean + (rk I - rk J) * lo) + σ * (1 - rk J) / 4 * γη
  refine ⟨i, by positivity, ?_, slopes, ?_, fun X x k => ?_⟩
  · linear_combination s * small + (1 - rk J) * (mul_pos Q0 η0).le
  · linear_combination hI + mean + (1 - rk J) * σQ + mul_nonneg Q0.le r + 2 * (1 - rk J) * mul_le_mul_of_nonneg_left η2 Q0.le
  · have := h X x
    have r' := sub_nonneg.2 (rk_mono k)
    grw [rk_mono (sup_le k l), excess_mono₃ l (le_refl X), excess_of_ge₂ k] at this
    linear_combination this + σ * near + (1 - η) * (1 - rk J) * hi + (rk I - rk X) * (2 * γ * σQ + s / 8 * γQ) +
      σ * (1 - rk J) * (by linarith [mul_le_mul_of_nonneg_left η2 η0.le] : 7 * γ ≤ η / 4 + η ^ 2 / 2)

theorem exists_blocks {Z : Flow} {F : Family Z} {B : Bounds} (h : F.Obeys B) (robust : F.HasRobustPositions) (η0 : 0 < η) (η2 : η ≤ 1 / 2) (Q0 : 0 < Q) :
    ∃ k₁ : ℕ, ∀ ξ : ℝ, ∃ x k, |x - ξ| ≤ k₁ ∧ 0 < k ∧ k ≤ k₁ ∧ ∀ (g : ℕ → Equiv.Perm Site) (d : Finset ℕ), #d = k →
      Pairwise (fun j k => Disjoint (g j '' B.S) (g k '' B.S)) →
      Block η Q ξ.exp ((1 - η) * (Q * ξ.exp) * (1 - B.r) ^ k) (step (d.sup fun j => perm (g j) (F.A (Z.real x))) ⊤ (Q * ξ.exp)) := by
  obtain ⟨E0, C0, a0⟩ : _ ∧ _ ∧ _ := ⟨h.corank_pos, h.C_pos, B.a_pos⟩
  obtain ⟨γ, γ0, γη, γQ⟩ : ∃ γ > 0, 112 * γ ≤ η ^ 2 ∧ 16 * γ * Q ≤ η ^ 3 :=
    ⟨min (η ^ 2 / 112) (η ^ 3 / (16 * Q)), by positivity, by grw [min_le_left]; linarith, by grw [min_le_right]; apply le_of_eq; field_simp⟩
  obtain ⟨n, robust⟩ := robust γ γ0
  have big {c : ℝ} (p : 0 < c) (b) : ∀ᶠ k : ℕ in atTop, b ≤ c * k := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop b
  obtain ⟨k₀, large⟩ := eventually_atTop.1 <| (eventually_gt_atTop 0).and <| (big γ0 1).and <| (big (pow_pos γ0 2) (n + 1)).and <| (big η0 5).and <|
    ((tendsto_pow_atTop_nhds_zero_of_lt_one E0.le (sub_lt_self 1 h.r_pos)).const_mul Q).eventually_le_const (u := η) (by simpa)
  have k₀0 := (large k₀ le_rfl).1
  obtain ⟨c, c0, hc⟩ : ∃ c > 0, Q = (1 + η / 4) * c / (1 - B.r) := ⟨Q * (1 - B.r) / (1 + η / 4), by positivity, by field_simp⟩
  obtain ⟨w, hw⟩ : ∃ w, exp w = c / (B.C * k₀) := ⟨_, exp_log (by positivity)⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (max (n + |w - n|) (c / (B.a * exp (w - 2 * n))))
  rw [max_le_iff] at hk₁
  refine ⟨k₁, fun ξ => ?_⟩
  obtain ⟨x, hx, robust⟩ := robust (ξ + (w - n))
  have a := h.ht_pos (Z.real x)
  obtain ⟨k, lo, hi⟩ : ∃ k : ℕ, k ≤ c * ξ.exp / ht (F.A (Z.real x)) ∧ c * ξ.exp / ht (F.A (Z.real x)) < k + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  obtain ⟨k0, kγ, kn, kη, small⟩ := large k <| Nat.le_of_lt_succ <| (Nat.cast_lt (α := ℝ)).1 <| lt_of_le_of_lt (by
    grw [le_div_iff₀ a, h.ht_le, Z.exp_real, show x ≤ ξ + w by linarith [le_of_abs_le hx], exp_add, hw]
    apply le_of_eq; field_simp) (Nat.cast_succ (R := ℝ) k ▸ hi)
  refine ⟨x, k, ?_, k0, Nat.cast_le.1 (lo.trans (le_trans ?_ hk₁.2)), fun g d e p => ?_⟩
  · grw [abs_sub_le x (ξ + (w - n)) ξ, hx, add_sub_cancel_left, hk₁.1]
  · grw [div_le_iff₀ a, ← h.le_ht_self, Z.exp_real, ← show ξ + (w - 2 * n) ≤ x by linarith [neg_le_of_abs_le hx], exp_add]
    apply le_of_eq; field_simp
  have i : Pairwise fun j k => Indep (perm (g j) (F.A (Z.real x))) (perm (g k) (F.A (Z.real x))) :=
    p.mono fun _ _ => On.indep (On.image (h.on_A _) _) (On.image (h.on_A _) _)
  have b := h.bdl (Z.real x)
  have r := h.rk_eq (Z.real x)
  generalize F.A (Z.real x) = A at *
  have rJ : 1 - rk (d.sup fun j => perm (g j) A) = (1 - B.r) ^ k := by simp [rk_finsetSup_indep (i.set_pairwise _), r, e]
  have bg j (_ : j ∈ d) := (subbundle_perm_iff (g j)).2 b
  have σ0 : 0 < k * ht A / (1 - B.r) := by positivity
  rw [le_div_iff₀ a] at lo
  rw [div_lt_iff₀ a] at hi
  rw [← rJ] at small ⊢
  refine block_step (Bdl.finsetSup bg) η0 η2 (exp_pos _) σ0 γ0 γη γQ ?_ ?_ (rJ ▸ pow_pos E0 _) small ?_
    (ht_lower_bound_of_robust b i γ0 (by nlinarith only [γη, η0, η2]) σ0 (e ▸ kγ) (by rw [e, r]; field_simp) (fun X bX => ?_) rfl)
  · rw [hc]; linear_combination (1 + η / 4) / (1 - B.r) * lo
  · rw [hc]; linear_combination (1 + η / 4) / (1 - B.r) * hi.le + ht A / (1 - B.r) * (by linarith : 1 + η / 4 ≤ η * k / 4)
  · rw [ht_finsetSup_copies bg (i.set_pairwise _) (r := B.r) (by simp [r]) fun j _ => ht_perm _ b, rJ, e, ← pow_sub_one_mul k0.ne']
    field_simp
  · obtain l | l := le_total (dist X A) (1 / (n + 1))
    · exact le_add_of_le_of_nonneg (robust X bX l) (by positivity)
    · calc _ ≤ ht A := mul_le_of_le_one_left a.le (by linarith)
        _ ≤ ht A / (1 - B.r) := le_div_self a.le E0 (by linarith [h.r_pos])
        _ = 0 + (n + 1) * (ht A / (1 - B.r)) * (1 / (n + 1)) := by rw [zero_add]; field_simp
        _ ≤ ht X + γ ^ 2 * k * (ht A / (1 - B.r)) * dist X A := by gcongr; exact ht_nonneg bX
        _ = _ := by ring

end GaussianFoundations.RiemannRochFamily
end
end

-- PlanarCrossing/PlanarityCertificate/Basic.lean
section
open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d d' : Port (ℕ ⊕ E)} {v v' : List (Port (ℕ ⊕ E))} {ls : List ℕ}

def Edged (d : Port (ℕ ⊕ E)) : Prop := d.1.isRight

abbrev leg (l : ℕ) : Port (ℕ ⊕ E) := (.inl l, true)

@[simp] lemma edged_mate : Edged (mate d) ↔ Edged d := Iff.rfl
@[simp] lemma edged_inl (l s) : ¬ Edged ((.inl l, s) : Port (ℕ ⊕ E)) := by simp [Edged]
@[simp] lemma edged_inr (e s) : Edged ((.inr e, s) : Port (ℕ ⊕ E)) := rfl

lemma mem_ports (hv : v ∈ G) (hd : d ∈ v) : d ∈ allPorts G := mem_allPorts.2 ⟨v, hv, hd⟩

lemma eq_or_mate (h : d'.1 = d.1) : d' = d ∨ d' = mate d := by
  obtain ⟨e, _ | _⟩ := d <;> obtain ⟨e', _ | _⟩ := d' <;> simp_all

lemma mem_outerVertex : d ∈ outerVertex ls ↔ ∃ l ∈ ls, d = (.inl l, false) := by simp [outerVertex, eq_comm]

lemma count_mate_of_paired (h : Paired G) (d : Port (ℕ ⊕ E)) : (allPorts G).count (mate d) = (allPorts G).count d := by
  conv_lhs => rw [← h]
  exact Multiset.count_map_eq_count' _ _ mate_injective _

lemma count_mate (h : Paired (outerVertex ls ::ₘ G)) (hd : Edged d) : (allPorts G).count (mate d) = (allPorts G).count d := by
  have z (d : Port (ℕ ⊕ E)) (hd : Edged d) : Multiset.count d (outerVertex ls : List (Port (ℕ ⊕ E))) = 0 :=
    Multiset.count_eq_zero.2 fun h => by obtain ⟨l, -, rfl⟩ := mem_outerVertex.1 h; simp at hd
  have := count_mate_of_paired h d
  rwa [allPorts_cons, Multiset.count_add, Multiset.count_add, z d hd, z (mate d) hd, zero_add, zero_add] at this

lemma count_leg (h : Paired (outerVertex ls ::ₘ G)) (hl : ∀ l, (.inl l, false) ∉ allPorts G) (l : ℕ) :
    (allPorts G).count (leg l) = ls.count l := by
  have z : (Multiset.ofList (outerVertex (E := E) ls)).count (leg l) = 0 := Multiset.count_eq_zero.2 (by simp [mem_outerVertex])
  have := count_mate_of_paired h (leg l)
  rw [allPorts_cons, Multiset.count_add, Multiset.count_add, z, mate_mk, Bool.not_true,
    Multiset.count_eq_zero.2 (hl l), zero_add, add_zero] at this
  rw [← this, outerVertex, ← Multiset.map_coe,
    Multiset.count_map_eq_count' (fun l => ((.inl l, false) : Port (ℕ ⊕ E))) _ (fun _ _ => by simp)]
  simp

lemma vertex_unique (h : (allPorts G).count d ≤ 1) (hv : v ∈ G) (hv' : v' ∈ G) (hd : d ∈ v) (hd' : d ∈ v') :
    v' = v := by
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hv
  refine (Multiset.mem_cons.1 hv').resolve_right fun hv' => ?_
  have h1 := Multiset.count_pos.2 (mem_ports hv' hd')
  have h2 := Multiset.count_pos.2 (Multiset.mem_coe.2 hd)
  rw [allPorts_cons, Multiset.count_add] at h
  omega

structure Simple (b : ℕ) (G : Net (ℕ ⊕ E)) : Prop where
  pos : 0 < b
  nodup : (allPorts G).Nodup
  mate_mem : ∀ {d}, d ∈ allPorts G → Edged d → mate d ∈ allPorts G
  leg_mem : ∀ {l s}, (.inl l, s) ∈ allPorts G ↔ s = true ∧ l < b

lemma Simple.of_paired (hb : 0 < b) (h : Paired (outerVertex (List.range b) ::ₘ G)) (hn : (allPorts G).Nodup)
    (hl : ∀ l, (.inl l, false) ∉ allPorts G) : Simple b G := by
  refine ⟨hb, hn, fun hd he => ?_, @fun l s => ?_⟩
  · rwa [← Multiset.count_pos, count_mate h he, Multiset.count_pos]
  · cases s
    · simp [hl]
    · rw [← Multiset.count_pos, count_leg h hl, List.count_pos_iff]; simp

def vx (G : Net (ℕ ⊕ E)) (d : Port (ℕ ⊕ E)) : List (Port (ℕ ⊕ E)) := epsilon fun v => v ∈ G ∧ d ∈ v

def nx (G : Net (ℕ ⊕ E)) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := (vx G d).formPerm d

lemma vx_mem_and_mem_vx (h : d ∈ allPorts G) : vx G d ∈ G ∧ d ∈ vx G d := epsilon_spec (mem_allPorts.1 h)

def corners {α : Type} (v : List α) : List (α × α) := v.zip (v.rotate 1)

lemma mem_of_corner {α : Type} {v : List α} {p : α × α} (h : p ∈ corners v) : p.1 ∈ v ∧ p.2 ∈ v := by
  simpa using List.of_mem_zip h

lemma turns_iff_list {φ : Port (ℕ ⊕ E) → ZMod 2} {a c : ZMod 2} :
    Turns φ a v c ↔ v.map φ ++ [c] = a :: v.map fun d => φ (mate d) := by
  induction v generalizing a with
  | nil => simp [Turns, eq_comm]
  | cons d v ih => simp [Turns, ih]

namespace Simple

variable (S : Simple b G)
include S

lemma root_mem : leg 0 ∈ allPorts G := S.leg_mem.2 ⟨rfl, S.pos⟩

lemma eq_leg (hd : d ∈ allPorts G) (he : ¬ Edged d) : ∃ l < b, d = leg l := by
  obtain ⟨l | e, s⟩ := d
  · obtain ⟨rfl, h⟩ := S.leg_mem.1 hd; exact ⟨l, h, rfl⟩
  · simp at he

lemma edged_of_mate (hd : d ∈ allPorts G) (hm : mate d ∈ allPorts G) : Edged d := by
  by_contra he
  obtain ⟨l, -, rfl⟩ := S.eq_leg hd he
  simp [S.leg_mem] at hm

lemma vertexOf_eq₂ (hv : v ∈ G) (hd : d ∈ v) : vx G d = v :=
  have h := vx_mem_and_mem_vx (mem_ports hv hd)
  vertex_unique (Multiset.nodup_iff_count_le_one.1 S.nodup d) hv h.1 hd h.2

lemma vertex_nodup (hv : v ∈ G) : v.Nodup := (Multiset.nodup_bind.1 S.nodup).1 v hv

lemma rotate_eq (hv : v ∈ G) : v.rotate 1 = v.map (nx G) := by
  refine List.ext_getElem (by simp) fun i h h' => ?_
  rw [List.getElem_map, nx, S.vertexOf_eq₂ hv (List.getElem_mem _), List.formPerm_apply_getElem _ (S.vertex_nodup hv),
    List.getElem_rotate]

lemma map_nx : (allPorts G).map (nx G) = allPorts G := by
  rw [allPorts, Multiset.map_bind]
  exact Multiset.bind_congr fun v hv => by simpa [← S.rotate_eq hv] using v.rotate_perm 1

lemma sum_nx (hv : v ∈ G) (φ : Port (ℕ ⊕ E) → ZMod 2) : (v.map fun d => φ d + φ (nx G d)).sum = 0 := by
  have := ((v.rotate_perm 1).map φ).sum_eq
  rw [S.rotate_eq hv, List.map_map] at this
  rw [List.sum_map_add, CharTwo.add_eq_zero]; exact this.symm

lemma forall_corners (hv : v ∈ G) {R : Port (ℕ ⊕ E) × Port (ℕ ⊕ E) → Prop} :
    (∀ p ∈ corners v, R p) ↔ ∀ d ∈ v, R (d, nx G d) := by
  rw [corners, S.rotate_eq hv, ← List.map_prod_left_eq_zip, List.forall_mem_map]

lemma turns_iff (hv : v ∈ G) {φ : Port (ℕ ⊕ E) → ZMod 2} :
    (∃ a, Turns φ a v a) ↔ ∀ d ∈ v, φ (nx G d) = φ (mate d) := by
  rw [← List.map_inj_left, ← Function.comp_def φ (nx G), ← List.map_map, ← S.rotate_eq hv]
  cases v with
  | nil => simp [Turns]
  | cons d v => simp [Turns, turns_iff_list (v := v)]

lemma around {p : Port (ℕ ⊕ E) → Prop} (hv : v ∈ G) (h : ∀ d ∈ v, p d → p (nx G d)) (hd : d ∈ v) (hd' : d' ∈ v)
    (hp : p d) : p d' := by
  obtain ⟨n, rfl⟩ := (S.vertex_nodup hv).isCycleOn_formPerm.exists_pow_eq' v.finite_toSet hd hd'
  clear hd'
  suffices (v.formPerm ^ n) d ∈ v ∧ p ((v.formPerm ^ n) d) from this.2
  induction n with
  | zero => exact ⟨hd, hp⟩
  | succ n ih =>
    have := h _ ih.1 ih.2
    rw [nx, S.vertexOf_eq₂ hv ih.1] at this
    rw [pow_succ']
    exact ⟨List.formPerm_apply_mem_of_mem ih.1, this⟩

end Simple

end GaussianFoundations.Seed.PlanarityCertificateLabels
end
end

