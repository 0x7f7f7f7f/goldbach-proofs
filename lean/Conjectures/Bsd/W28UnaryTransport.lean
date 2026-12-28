import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28UnaryTransport : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] (f : W.Strong V) [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap], (∀ w : ℝ, Conjectures.Bsd.RadcomMegaC07C08.Mold.Good ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w)) ∧ ∀ t w : ℝ, Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary V t w = f.c.ob (Conjectures.Bsd.RadcomMegaC07C08.CohExt.unary W t w)) := by
  intro W V _ _ f _
  have hgood : ∀ w : ℝ, Mold.Good ⊤ (Mold.unary w) := by
    intro w
    show Mold.Fits 1 (usize w) ∧
      Budget.Based ⊤ (Budget.entries fun D =>
        (1 : Matrix (Fin (usize w D)) (Fin (usize w D)) SeedC03.KB)) ∧
      Budget.Pays 0 (Budget.entries fun D =>
        (1 : Matrix (Fin (usize w D)) (Fin (usize w D)) SeedC03.KB)) ∧
      ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        (1 : Matrix (Fin (usize w D)) (Fin (usize w D)) SeedC03.KB) * 1 = 1
    have hentries : ∀ (D : ℕ) (x : SeedC03.KB),
        x ∈ Budget.entries (fun D =>
          (1 : Matrix (Fin (usize w D)) (Fin (usize w D)) SeedC03.KB)) D →
        x = 0 ∨ x = 1 := by
      intro D x hx
      obtain ⟨i, j, hij⟩ := hx
      by_cases h : i = j
      · right
        subst h
        rw [← hij]
        show (1 : Matrix (Fin (usize w D)) (Fin (usize w D)) SeedC03.KB) i i = 1
        exact Matrix.one_apply_eq i
      · left
        rw [← hij]
        show (1 : Matrix (Fin (usize w D)) (Fin (usize w D)) SeedC03.KB) i j = 0
        exact Matrix.one_apply_ne h
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⌈|w|⌉₊ + 1, Filter.Eventually.of_forall fun D => ?_⟩
      have hfloor : (⌊w * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) ≤ |w| * (D : ℝ) ^ 2 / 8 := by
        by_cases h : 0 ≤ w * (D : ℝ) ^ 2 / 8
        · refine le_trans (Nat.floor_le h) ?_
          apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 8)
          exact mul_le_mul_of_nonneg_right (le_abs_self w) (sq_nonneg (D : ℝ))
        · rw [Nat.floor_eq_zero.mpr (lt_trans (lt_of_not_ge h) zero_lt_one)]
          simp only [Nat.cast_zero]
          positivity
      have hreal : (usize w D : ℝ) ≤ ((⌈|w|⌉₊ + 1) * (D ^ 2) ^ 1 : ℕ) := by
        show ((8 * ⌊w * (D : ℝ) ^ 2 / 8⌋₊ : ℕ) : ℝ) ≤ _
        push_cast
        have hw : |w| ≤ (⌈|w|⌉₊ : ℝ) + 1 :=
          le_trans (Nat.le_ceil |w|) (by simp)
        have hD : (0 : ℝ) ≤ (D : ℝ) ^ 2 := sq_nonneg _
        calc (8 : ℝ) * ⌊w * (D : ℝ) ^ 2 / 8⌋₊
            ≤ 8 * (|w| * (D : ℝ) ^ 2 / 8) :=
              mul_le_mul_of_nonneg_left hfloor (by norm_num)
          _ = |w| * (D : ℝ) ^ 2 := by ring
          _ ≤ ((⌈|w|⌉₊ : ℝ) + 1) * (D : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hw hD
          _ = ((⌈|w|⌉₊ : ℝ) + 1) * ((D : ℝ) ^ 2) ^ 1 := by ring
      exact_mod_cast hreal
    · refine ⟨⟨⊥, inferInstance⟩, le_top,
        Filter.Eventually.of_forall fun D x hx => ?_⟩
      rcases hentries D x hx with rfl | rfl
      · simpa using (zero_mem (⊥ : IntermediateField ℚ SeedC03.KB))
      · simpa using (one_mem (⊥ : IntermediateField ℚ SeedC03.KB))
    · intro ε hε
      refine Filter.Eventually.of_forall fun D => ⟨0, le_refl 0, ?_, ?_⟩
      · have hdeg : Bill.deg 0 = 0 := by
          simp [Bill.deg, Bill.localDeg]
        rw [hdeg]
        exact le_of_lt hε
      · intro x hx
        intro r v
        rcases hentries D x hx with rfl | rfl
        · simp [Budget.Covers]
        · simp [Budget.Covers]
    · exact Filter.Eventually.of_forall fun D => Matrix.one_mul 1
  refine ⟨hgood, fun t w => ?_⟩
  have htag : ∀ (X : W.C.Ob) (r : ℝ), f.c.ob (X.tag r) = (f.c.ob X).tag r := by
    intro X r
    have h1 := congrArg Arr.tgt (Map.StrictTag.enter (F := f.c) X r (Map.Total.all X))
    have ht1 : (X.enter r).tgt = X.tag r := (Tag.enter_on X r).tgt
    have ht2 : ((f.c.ob X).enter r).tgt = (f.c.ob X).tag r :=
      (Tag.enter_on (f.c.ob X) r).tgt
    rw [f.c.tgt_arr, ht1, ht2] at h1
    exact h1
  show ((lit V).obj (Mold.unary w)).tag t =
    f.c.ob (((lit W).obj (Mold.unary w)).tag t)
  rw [htag, show f.c.ob ((lit W).obj (Mold.unary w)) =
    (lit V).obj (Mold.unary w) from MapCoords.lit.obj (hgood w)]
