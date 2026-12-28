import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetTransport : (∀ {W V : Conjectures.Bsd.SeedC03.Coh} [Conjectures.Bsd.RadcomMegaC07C08.Coords W] [Conjectures.Bsd.RadcomMegaC07C08.Coords V] {E : Conjectures.Bsd.SeedEcTower.Curve} (f : W.Strong V) [Conjectures.Bsd.RadcomMegaC07C08.MapCoords f.toMap], (∀ t w : ℝ, ∀ (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (z : ℝ), z ≤ 0 ∨ w ≤ z → Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V E t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W E t w g z)) ∧ ((∀ (w : ℝ) (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (b : ℝ), ∃ J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec E w g b J) → ∀ t w : ℝ, ∀ (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E) (z : ℝ), Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet V E t w g z = f.g.cut (Conjectures.Bsd.RadcomMegaC07C08.CohExt.jet W E t w g z))) := by
  intro W V _ _ E f _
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
  have htransport : ∀ (t w : ℝ) (g : curvePoint E) (z : ℝ),
      (∃ J : (Mold.unary w).Mat (Mold.unary (min w z)),
        CurveJet.JetSpec E w g (min w z) J) →
      CohExt.jet V E t w g z = f.g.cut (CohExt.jet W E t w g z) := by
    intro t w g z hex
    have hglob : Mold.Mat.Global ⊤
        (Classical.epsilon (CurveJet.JetSpec E w g (min w z))) :=
      (Classical.epsilon_spec hex).1
    have hmap : f.g.arr ((lit W).map
        (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))) =
        (lit V).map (Classical.epsilon (CurveJet.JetSpec E w g (min w z))) :=
      MapCoords.lit.map hglob
    have henter : f.c.arr (((lit W).obj (Mold.unary w)).enter t) =
        ((lit V).obj (Mold.unary w)).enter t := by
      rw [Map.StrictTag.enter _ _ (Map.Total.all _),
        MapCoords.lit.obj (hgood w)]
    have harr : f.g.arr (W.η.arr (((lit W).obj (Mold.unary w)).enter t)) =
        V.η.arr (((lit V).obj (Mold.unary w)).enter t) := by
      rw [← f.toMap.eta_arr, henter]
    have hsrc : (W.η.arr (((lit W).obj (Mold.unary w)).enter t)).src =
        ((lit W).map
          (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).src := by
      rw [W.η.src_arr,
        show (((lit W).obj (Mold.unary w)).enter t).src =
          (lit W).obj (Mold.unary w) from (Tag.enter_on _ _).src,
        ((lit W).map_on _).src]
    have hle : ((lit W).map
        (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).ker ≤
        (W.η.arr (((lit W).obj (Mold.unary w)).enter t)).src.full := by
      rw [hsrc]
      exact Arr.ker_le_full _
    show (V.η.arr (((lit V).obj (Mold.unary w)).enter t)).map
          ((lit V).map
            (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).ker =
        f.g.cut ((W.η.arr (((lit W).obj (Mold.unary w)).enter t)).map
          ((lit W).map
            (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).ker)
    have hcutmap : f.g.cut ((W.η.arr (((lit W).obj (Mold.unary w)).enter t)).map
          ((lit W).map
            (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).ker) =
        (f.g.arr (W.η.arr (((lit W).obj (Mold.unary w)).enter t))).map
          (f.g.cut ((lit W).map
            (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).ker) :=
      pp_cut_map f.g _ hle
    have hcutker : f.g.cut ((lit W).map
          (Classical.epsilon (CurveJet.JetSpec E w g (min w z)))).ker =
        (f.g.arr ((lit W).map
          (Classical.epsilon (CurveJet.JetSpec E w g (min w z))))).ker :=
      pp_cut_ker f.g _
    rw [hcutmap, hcutker, hmap, harr]
  have hglobal01 : ∀ {w b : ℝ} (A : (Mold.unary w).Mat (Mold.unary b)),
      (∀ (D : ℕ) (x : SeedC03.KB), x ∈ Budget.entries A D → x = 0 ∨ x = 1) →
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, (Mold.unary b).id D * A D = A D) →
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, A D * (Mold.unary w).id D = A D) →
      Mold.Mat.Global ⊤ A := by
    intro w b A hentries hleft hright
    refine ⟨⟨hgood w, hgood b, rfl, ?_, hleft, hright⟩, 0, ?_⟩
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
        rcases hentries D x hx with rfl | rfl
        · simp [Budget.Covers]
        · simp [Budget.Covers]
  have hexists : ∀ (w : ℝ) (g : curvePoint E) (b : ℝ), b ≤ 0 ∨ b = w →
      ∃ J : (Mold.unary w).Mat (Mold.unary b), CurveJet.JetSpec E w g b J := by
    intro w g b hb
    rcases hb with hb | hb
    · refine ⟨fun D => 0, hglobal01 _ ?_ ?_ ?_, fun D x => ?_⟩
      · intro D x hx
        obtain ⟨i, j, hij⟩ := hx
        left
        rw [← hij]
        simp
      · exact Filter.Eventually.of_forall fun D => Matrix.mul_zero _
      · exact Filter.Eventually.of_forall fun D => Matrix.zero_mul _
      · have hb0 : usize b D = 0 := by
          show 8 * ⌊b * (D : ℝ) ^ 2 / 8⌋₊ = 0
          have h1 : b * (D : ℝ) ^ 2 / 8 ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
            exact mul_nonpos_of_nonpos_of_nonneg hb (sq_nonneg _)
          rw [Nat.floor_eq_zero.mpr (by linarith)]
        constructor
        · intro _
          by_cases hlt : usize b D < usize w D
          · rw [if_pos hlt]
            show CurveJet.Van E (toTowerPoint E g).toProj (usize b D) _
            rw [hb0]
            exact one_dvd _
          · rw [if_neg hlt]
            have hw0 : usize w D = 0 := by omega
            funext j
            rw [hw0] at j
            exact j.elim0
        · intro _
          show ((0 : Matrix ((Mold.unary b).ix D) ((Mold.unary w).ix D)
            SeedC03.KB).mulVec x = 0)
          exact Matrix.zero_mulVec x
    · subst hb
      refine ⟨fun D => 1, hglobal01 _ ?_ ?_ ?_, fun D x => ?_⟩
      · intro D x hx
        obtain ⟨i, j, hij⟩ := hx
        by_cases h : i = j
        · right
          subst h
          rw [← hij]
          show (1 : Matrix (Fin (usize b D)) (Fin (usize b D)) SeedC03.KB) i i = 1
          exact Matrix.one_apply_eq i
        · left
          rw [← hij]
          show (1 : Matrix (Fin (usize b D)) (Fin (usize b D)) SeedC03.KB) i j = 0
          exact Matrix.one_apply_ne h
      · exact Filter.Eventually.of_forall fun D => Matrix.mul_one _
      · exact Filter.Eventually.of_forall fun D => Matrix.one_mul _
      · rw [if_neg (lt_irrefl _)]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · funext i
          have hi := congrFun h i
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
          have hsum : ∑ j, (1 : Matrix (Fin (usize b D))
              (Fin (usize b D)) SeedC03.KB) i j * x j = x i := by
            rw [Finset.sum_eq_single i]
            · rw [Matrix.one_apply_eq]
              simp
            · intro j _ hji
              rw [Matrix.one_apply_ne (Ne.symm hji)]
              simp
            · simp
          exact hsum.symm.trans hi
        · rw [h]
          exact Matrix.mulVec_zero _
  refine ⟨fun t w g z hz => htransport t w g z ?_,
    fun hex t w g z => htransport t w g z (hex w g (min w z))⟩
  apply hexists
  rcases hz with hz | hz
  · left
    exact le_trans (min_le_right w z) hz
  · right
    exact min_eq_left hz
