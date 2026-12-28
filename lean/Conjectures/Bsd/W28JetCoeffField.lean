import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetCoeffField : (∀ {E : Conjectures.Bsd.SeedEcTower.Curve} (g : Conjectures.Bsd.RadcomC06Faithful.curvePoint E), ((∃ F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB, FiniteDimensional ℚ F ∧ ∀ (n : ℕ) (j : Fin n) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j)) ∈ F) → ∀ (w b : ℝ) (J' : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b)), (∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), J' D i j = Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J')) ∧ ((∃ F : IntermediateField ℚ Conjectures.Bsd.SeedEcTower.KB, FiniteDimensional ℚ F ∧ ∀ (n : ℕ) (j : Fin n) (i : ℕ), PowerSeries.coeff i (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB n j)) ∈ F) → ∀ (w b : ℝ) (J' : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b)), (∀ (D : ℕ) (i : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize b D)) (j : Fin (Conjectures.Bsd.RadcomMegaC07C08.usize w D)), J' D i j = Conjectures.Bsd.RadcomMegaC07C08.CohExt.kbEquiv.symm (PowerSeries.coeff i.val (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.taylor E (Conjectures.Bsd.RadcomMegaC07C08.CohExt.toTowerPoint E g).toProj (Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.band E Conjectures.Bsd.SeedEcTower.KB (Conjectures.Bsd.RadcomMegaC07C08.usize w D) j)))) → 0 ≤ b → b < w → (∃ d, Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries J')) → ∃ J : (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary w).Mat (Conjectures.Bsd.RadcomMegaC07C08.Mold.unary b), Conjectures.Bsd.RadcomMegaC07C08.CohExt.CurveJet.JetSpec E w g b J) ∧ (∀ (s : ℕ → Set Conjectures.Bsd.SeedC03.KB) (t : ℕ → Set Conjectures.Bsd.SeedC03.KB), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ t → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun D => s D ∪ t D) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun D => {x | ∃ y ∈ s D, ∃ z ∈ t D, y * z = x})) ∧ (∀ (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s : ℕ → Set Conjectures.Bsd.SeedC03.KB) (t : ℕ → Set Conjectures.Bsd.SeedC03.KB), 0 ≤ d → 0 ≤ d' → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' t → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + d') (fun D => s D ∪ t D) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + d') (fun D => {x | ∃ y ∈ s D, ∃ z ∈ t D, y * z = x}))) := by
  have hnum : ∀ (b w : ℝ) (D : ℕ), 0 ≤ b → b < w →
      8 ≤ (w - b) * (D : ℝ) ^ 2 → usize b D < usize w D := by
    intro b w D hb hbw h8
    have h1 : (⌊b * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) ≤ b * (D : ℝ) ^ 2 / 8 :=
      Nat.floor_le (by positivity)
    have hexp : (w - b) * (D : ℝ) ^ 2 = w * (D : ℝ) ^ 2 - b * (D : ℝ) ^ 2 := by ring
    have h2 : (⌊b * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) + 1 ≤ w * (D : ℝ) ^ 2 / 8 := by
      linarith
    have hupper : w * (D : ℝ) ^ 2 / 8 < (⌊w * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) + 1 := by
      by_contra hc
      push_neg at hc
      have hm := Nat.floor_mono hc
      rw [show ((⌊w * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) + 1) =
          (((⌊w * (D : ℝ) ^ 2 / 8⌋₊ + 1 : ℕ)) : ℝ) by push_cast; ring,
        Nat.floor_natCast] at hm
      omega
    have h3 : ⌊b * (D : ℝ) ^ 2 / 8⌋₊ < ⌊w * (D : ℝ) ^ 2 / 8⌋₊ := by
      by_contra hcon
      push_neg at hcon
      have hcast : (⌊w * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) ≤ (⌊b * (D : ℝ) ^ 2 / 8⌋₊ : ℝ) := by
        exact_mod_cast hcon
      linarith
    show 8 * ⌊b * (D : ℝ) ^ 2 / 8⌋₊ < 8 * ⌊w * (D : ℝ) ^ 2 / 8⌋₊
    omega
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
  intro E g
  have hplus : ∀ (d e : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (d + e) v = d v + e v := fun d e {r} v => rfl
  have hsmul : ∀ (c : ℝ) (d : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (c • d) v = c * d v := fun c d {r} v => rfl
  have hmono : ∀ (b c : Bill) (x : SeedC03.KB), b ≤ c →
      Budget.Covers b x → Budget.Covers c x := by
    intro b c x hbc hx r v
    exact le_trans (hx v) (Real.exp_le_exp.mpr (hbc v))
  have hmul : ∀ (b c : Bill) (x y : SeedC03.KB),
      Budget.Covers b x → Budget.Covers c y → Budget.Covers (b + c) (x * y) := by
    intro b c x y hx hy r v
    rw [map_mul, hplus, Real.exp_add]
    exact mul_le_mul (hx v) (hy v) (by positivity) (Real.exp_pos _).le
  have hunif : (∃ F : IntermediateField ℚ SeedEcTower.KB, FiniteDimensional ℚ F ∧
        ∀ (n : ℕ) (j : Fin n) (i : ℕ),
          PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.band E SeedEcTower.KB n j)) ∈ F) →
      ∀ (w b : ℝ) (J' : (Mold.unary w).Mat (Mold.unary b)),
        (∀ (D : ℕ) (i : Fin (usize b D)) (j : Fin (usize w D)), J' D i j =
          kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.band E SeedEcTower.KB (usize w D) j)))) →
        Budget.Based ⊤ (Budget.entries J') := by
    rintro ⟨F, hF, hcoeff⟩ w b J' hJ'
    let φ : SeedEcTower.KB →ₐ[ℚ] SeedC03.KB :=
      { kbEquiv.symm.toRingHom with commutes' := fun r => by simp }
    refine ⟨⟨F.map φ, inferInstance⟩, le_top,
      Filter.Eventually.of_forall fun D x hx => ?_⟩
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij, hJ' D i j]
    exact ⟨_, hcoeff _ j i.val, rfl⟩
  have hbased : ∀ (s t : ℕ → Set SeedC03.KB), Budget.Based ⊤ s →
      Budget.Based ⊤ t → Budget.Based ⊤ (fun D => s D ∪ t D) ∧
      Budget.Based ⊤ (fun D => {x | ∃ y ∈ s D, ∃ z ∈ t D, y * z = x}) := by
    intro s t hs ht
    obtain ⟨F, -, hevF⟩ := hs
    obtain ⟨G, -, hevG⟩ := ht
    have hmemF : ∀ (D : ℕ), s D ⊆ ↑F → ∀ x ∈ s D, x ∈ (F ⊔ G).field := by
      intro D hD x hx
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_left (hD hx)
    have hmemG : ∀ (D : ℕ), t D ⊆ ↑G → ∀ x ∈ t D, x ∈ (F ⊔ G).field := by
      intro D hD x hx
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_right (hD hx)
    constructor
    · refine ⟨F ⊔ G, le_top, ?_⟩
      filter_upwards [hevF, hevG] with D hD hG x hx
      rcases hx with hx | hx
      · exact hmemF D hD x hx
      · exact hmemG D hG x hx
    · refine ⟨F ⊔ G, le_top, ?_⟩
      filter_upwards [hevF, hevG] with D hD hG x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      exact mul_mem (hmemF D hD y hy) (hmemG D hG z hz)
  have hpays : ∀ (d d' : Bill) (s t : ℕ → Set SeedC03.KB), 0 ≤ d → 0 ≤ d' →
      Budget.Pays d s → Budget.Pays d' t →
      Budget.Pays (d + d') (fun D => s D ∪ t D) ∧
      Budget.Pays (d + d') (fun D => {x | ∃ y ∈ s D, ∃ z ∈ t D, y * z = x}) := by
    intro d d' s t hd hd' hs ht
    have hcommon : ∀ (ε : ℝ), 0 < ε → ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        ∃ e e' : Bill, 0 ≤ e ∧ 0 ≤ e' ∧ e.deg + e'.deg ≤ ε ∧
          (∀ x ∈ s D, Budget.Covers (Budget.dsq D • (d + e)) x) ∧
          ∀ x ∈ t D, Budget.Covers (Budget.dsq D • (d' + e')) x := by
      intro ε hε
      filter_upwards [hs (ε / 2) (by linarith), ht (ε / 2) (by linarith)] with D hD hG
      obtain ⟨e, he1, he2, he3⟩ := hD
      obtain ⟨e', he1', he2', he3'⟩ := hG
      exact ⟨e, e', he1, he1', by linarith, he3, he3'⟩
    have hle1 : ∀ (D : ℕ) (e e' : Bill), 0 ≤ e' →
        Budget.dsq D • (d + e) ≤ Budget.dsq D • (d + d' + (e + e')) := by
      intro D e e' he' r v
      rw [hsmul, hsmul, hplus, hplus, hplus, hplus]
      have hdsq : 0 ≤ Budget.dsq D := by
        show 0 ≤ (D : ℝ) ^ 2
        positivity
      have h1 : 0 ≤ d' v := hd' v
      have h2 : 0 ≤ e' v := he' v
      exact mul_le_mul_of_nonneg_left (by linarith) hdsq
    have hle2 : ∀ (D : ℕ) (e e' : Bill), 0 ≤ e →
        Budget.dsq D • (d' + e') ≤ Budget.dsq D • (d + d' + (e + e')) := by
      intro D e e' he r v
      rw [hsmul, hsmul, hplus, hplus, hplus, hplus]
      have hdsq : 0 ≤ Budget.dsq D := by
        show 0 ≤ (D : ℝ) ^ 2
        positivity
      have h1 : 0 ≤ d v := hd v
      have h2 : 0 ≤ e v := he v
      exact mul_le_mul_of_nonneg_left (by linarith) hdsq
    have hdeg : ∀ (e e' : Bill) (ε : ℝ), e.deg + e'.deg ≤ ε →
        (e + e').deg ≤ ε := by
      intro e e' ε h
      rw [Bill.deg_add]
      exact h
    have hnn : ∀ (e e' : Bill), 0 ≤ e → 0 ≤ e' → 0 ≤ e + e' := by
      intro e e' he he' r v
      rw [hplus]
      have h1 : 0 ≤ e v := he v
      have h2 : 0 ≤ e' v := he' v
      show (0 : ℝ) ≤ e v + e' v
      linarith
    constructor
    · intro ε hε
      filter_upwards [hcommon ε hε] with D hD
      obtain ⟨e, e', he1, he1', hdeg2, hsD, htD⟩ := hD
      refine ⟨e + e', hnn e e' he1 he1', hdeg e e' ε hdeg2, fun x hx => ?_⟩
      rcases hx with hx | hx
      · exact hmono _ _ x (hle1 D e e' he1') (hsD x hx)
      · exact hmono _ _ x (hle2 D e e' he1) (htD x hx)
    · intro ε hε
      filter_upwards [hcommon ε hε] with D hD
      obtain ⟨e, e', he1, he1', hdeg2, hsD, htD⟩ := hD
      refine ⟨e + e', hnn e e' he1 he1', hdeg e e' ε hdeg2, fun x hx => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      have hbill : Budget.dsq D • (d + d' + (e + e')) =
          Budget.dsq D • (d + e) + Budget.dsq D • (d' + e') := by
        rw [← smul_add]
        congr 1
        abel
      rw [hbill]
      exact hmul _ _ y z (hsD y hy) (htD z hz)
  refine ⟨hunif, fun hunif' w b J' hJ' hb hbw hp => ?_, hbased, hpays⟩
  set Jhyb : (Mold.unary w).Mat (Mold.unary b) :=
    fun (D : ℕ) (i : Fin (usize b D)) (j : Fin (usize w D)) =>
      if usize b D < usize w D then
        kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
          (CurveJet.band E SeedEcTower.KB (usize w D) j)))
      else if i.val = j.val then 1 else 0 with hJhyb
  have hhyb_entry : ∀ (D : ℕ) (i : Fin (usize b D)) (j : Fin (usize w D)),
      Jhyb D i j = if usize b D < usize w D then
        kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
          (CurveJet.band E SeedEcTower.KB (usize w D) j)))
      else if i.val = j.val then 1 else 0 := fun D i j => rfl
  have hkernel : ∀ (D : ℕ) (x : Fin (usize w D) → SeedC03.KB),
      Matrix.mulVec (fun (i : Fin (usize b D)) (j : Fin (usize w D)) =>
        kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
          (CurveJet.band E SeedEcTower.KB (usize w D) j)))) x = 0 ↔
        CurveJet.Van E (toTowerPoint E g).toProj (usize b D)
          (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x)) := by
    intro D x
    have hksum : ∀ s : Finset (Fin (usize w D)),
        CurveJet.taylor E (toTowerPoint E g).toProj
            (∑ j ∈ s, kbEquiv (x j) • CurveJet.band E SeedEcTower.KB (usize w D) j) =
          ∑ j ∈ s, kbEquiv (x j) •
            CurveJet.taylor E (toTowerPoint E g).toProj
              (CurveJet.band E SeedEcTower.KB (usize w D) j) := by
      intro s
      induction s using Finset.induction with
      | empty => rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          rfl
    have hcoeff : ∀ i : ℕ,
        PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))) =
          ∑ j, PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.band E SeedEcTower.KB (usize w D) j)) * kbEquiv (x j) := by
      intro i
      show PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
          (∑ j, kbEquiv (x j) • CurveJet.band E SeedEcTower.KB (usize w D) j)) = _
      rw [hksum Finset.univ]
      simp [map_sum, mul_comm]
    constructor
    · intro h
      show PowerSeries.X ^ usize b D ∣ CurveJet.taylor E (toTowerPoint E g).toProj
        (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      rw [hcoeff i]
      have hi' := congrFun h ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi'
      have h2 := congrArg kbEquiv hi'
      simpa [map_sum] using h2
    · intro h
      have h0 : ∀ i < usize b D,
          PowerSeries.coeff i (CurveJet.taylor E (toTowerPoint E g).toProj
            (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))) = 0 :=
        PowerSeries.X_pow_dvd_iff.mp h
      funext i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hi := h0 i.val i.isLt
      rw [hcoeff i.val] at hi
      have h2 := congrArg kbEquiv.symm hi
      simpa [map_sum] using h2
  have hhyb_kernel : ∀ (D : ℕ) (x : Fin (usize w D) → SeedC03.KB),
      (Jhyb D).mulVec x = 0 ↔
        if usize b D < usize w D then
          CurveJet.Van E (toTowerPoint E g).toProj (usize b D)
            (CurveJet.bandSec E SeedEcTower.KB (usize w D) (kbEquiv ∘ x))
        else x = 0 := by
    intro D x
    by_cases h : usize b D < usize w D
    · rw [if_pos h]
      have hmat : (Jhyb D).mulVec x =
          Matrix.mulVec (fun (i : Fin (usize b D)) (j : Fin (usize w D)) =>
            kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
              (CurveJet.band E SeedEcTower.KB (usize w D) j)))) x := by
        congr 1
        funext i j
        rw [hhyb_entry D i j, if_pos h]
      rw [hmat]
      exact hkernel D x
    · rw [if_neg h]
      constructor
      · intro hx
        funext j
        have hle : usize w D ≤ usize b D := le_of_not_gt h
        have hi := congrFun hx ⟨j.val, lt_of_lt_of_le j.isLt hle⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
        have hsum : ∑ k : Fin (usize w D),
            Jhyb D ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ k * x k = x j := by
          rw [Finset.sum_eq_single j]
          · rw [hhyb_entry D ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ j, if_neg h,
              if_pos rfl, one_mul]
          · intro k _ hk
            rw [hhyb_entry D ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ k, if_neg h,
              if_neg (fun hval => hk (Fin.ext hval.symm)), zero_mul]
          · intro hj
            exact absurd (Finset.mem_univ j) hj
        have hxj : x j = 0 := by
          rw [← hsum]
          exact hi
        exact hxj
      · intro hx
        rw [hx]
        exact Matrix.mulVec_zero _
  have hspec_iff : CurveJet.JetSpec E w g b Jhyb ↔ Mold.Mat.Global ⊤ Jhyb := by
    constructor
    · intro hspec
      exact hspec.1
    · intro hglob
      exact ⟨hglob, hhyb_kernel⟩
  have hcong : ∀ A A' : (Mold.unary w).Mat (Mold.unary b),
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, A D = A' D) →
      (Mold.Mat.Global ⊤ A ↔ Mold.Mat.Global ⊤ A') := by
    intro A A' heq
    have htransfer : ∀ B B' : (Mold.unary w).Mat (Mold.unary b),
        (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, B D = B' D) →
        Mold.Mat.Global ⊤ B → Mold.Mat.Global ⊤ B' := by
      intro B B' heqBB hglob
      refine ⟨⟨hglob.src, hglob.tgt, hglob.grade, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨F, hF, hev⟩ := hglob.based
        refine ⟨F, hF, ?_⟩
        filter_upwards [hev, heqBB] with D hD hDD
        intro x hx
        apply hD
        obtain ⟨i, j, hij⟩ := hx
        exact ⟨i, j, by rw [hDD]; exact hij⟩
      · filter_upwards [hglob.left, heqBB] with D hD hDD
        rw [← hDD]
        exact hD
      · filter_upwards [hglob.right, heqBB] with D hD hDD
        rw [← hDD]
        exact hD
      · obtain ⟨d, hd⟩ := hglob.paid
        refine ⟨d, fun ε hε => ?_⟩
        filter_upwards [hd ε hε, heqBB] with D hD hDD
        obtain ⟨e, he1, he2, he3⟩ := hD
        refine ⟨e, he1, he2, fun x hx => he3 x ?_⟩
        obtain ⟨i, j, hij⟩ := hx
        exact ⟨i, j, by rw [hDD]; exact hij⟩
    constructor
    · exact htransfer A A' heq
    · exact htransfer A' A (heq.mono fun D hD => hD.symm)
  have hdecomp : ∀ A : (Mold.unary w).Mat (Mold.unary b),
      Mold.Mat.Global ⊤ A ↔ Budget.Based ⊤ (Budget.entries A) ∧
        ∃ d, Budget.Pays d (Budget.entries A) := by
    intro A
    constructor
    · intro h
      exact ⟨h.based, h.paid⟩
    · rintro ⟨hb, hp⟩
      exact ⟨⟨hgood w, hgood b, rfl, hb,
        Filter.Eventually.of_forall fun D => Matrix.one_mul (A D),
        Filter.Eventually.of_forall fun D => Matrix.mul_one (A D)⟩, hp⟩
  have hglob_tay : ∀ J' : (Mold.unary w).Mat (Mold.unary b),
      (∀ (D : ℕ) (i : Fin (usize b D)) (j : Fin (usize w D)), J' D i j =
        kbEquiv.symm (PowerSeries.coeff i.val (CurveJet.taylor E (toTowerPoint E g).toProj
          (CurveJet.band E SeedEcTower.KB (usize w D) j)))) →
      0 ≤ b → b < w → (Mold.Mat.Global ⊤ Jhyb ↔ Mold.Mat.Global ⊤ J') := by
    intro J' hJ' hb hbw
    have hpos : 0 < w - b := sub_pos.mpr hbw
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (w - b))
    rw [div_lt_iff₀ hpos] at hN
    have hsq : (N : ℝ) ≤ (((N + 1 : ℕ)) : ℝ) ^ 2 := by
      calc (N : ℝ) ≤ (((N + 1 : ℕ)) : ℝ) := by exact_mod_cast Nat.le_succ N
        _ ≤ (((N + 1 : ℕ)) : ℝ) ^ 2 :=
          le_self_pow₀ (by exact_mod_cast Nat.succ_pos N) (by norm_num)
    have h8N : 8 ≤ (w - b) * (((N + 1 : ℕ)) : ℝ) ^ 2 :=
      le_trans (le_of_lt (by linarith [hN] : 8 < (w - b) * (N : ℝ)))
        (mul_le_mul_of_nonneg_left hsq (le_of_lt hpos))
    have hmem : {D : ℕ | N + 1 ≤ D} ∈ SeedEcTower.divFilter :=
      ⟨N + 1, Nat.succ_pos N, fun D hD hdvd => Nat.le_of_dvd hD hdvd⟩
    apply hcong
    filter_upwards [hmem] with D hD
    have h8D : 8 ≤ (w - b) * (D : ℝ) ^ 2 := by
      have hpow : (((N + 1 : ℕ)) : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD) 2
      exact le_trans h8N (mul_le_mul_of_nonneg_left hpow (le_of_lt hpos))
    funext i j
    rw [hhyb_entry D i j, if_pos (hnum b w D hb hbw h8D), ← hJ' D i j]
  exact ⟨Jhyb, hspec_iff.mpr ((hglob_tay J' hJ' hb hbw).mpr
    ((hdecomp J').mpr ⟨hunif hunif' w b J' hJ', hp⟩))⟩
