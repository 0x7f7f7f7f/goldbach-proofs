import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetBlockTensor : ((∀ (X₁ X₂ Y₁ Y₂ : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X₁.Mat Y₁) (B : X₂.Mat Y₂), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun D => Matrix.fromBlocks (A D) 0 0 (B D))) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun D => Matrix.kroneckerMap (fun a b => a * b) (A D) (B D)))) ∧ (∀ (X₁ X₂ Y₁ Y₂ : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X₁.Mat Y₁) (B : X₂.Mat Y₂) (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d ⊔ d') (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun D => Matrix.fromBlocks (A D) 0 0 (B D))) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + d') (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (fun D => Matrix.kroneckerMap (fun a b => a * b) (A D) (B D)))) ∧ (∀ (X₁ X₂ Y₁ Y₂ : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X₁.Mat Y₁) (B : X₂.Mat Y₂), Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ A → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ B → X₁.grade = X₂.grade → @Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Mold.add X₁ X₂) (Conjectures.Bsd.RadcomMegaC07C08.Mold.add Y₁ Y₂) (fun D => Matrix.fromBlocks (A D) 0 0 (B D)) ∧ @Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Mold.mul X₁ X₂) (Conjectures.Bsd.RadcomMegaC07C08.Mold.mul Y₁ Y₂) (fun D => Matrix.kroneckerMap (fun a b => a * b) (A D) (B D)))) := by
  have hplus : ∀ (d e : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (d + e) v = d v + e v := fun d e {r} v => rfl
  have hsmul : ∀ (c : ℝ) (d : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (c • d) v = c * d v := fun c d {r} v => rfl
  have hmul : ∀ (b c : Bill) (x y : SeedC03.KB),
      Budget.Covers b x → Budget.Covers c y → Budget.Covers (b + c) (x * y) := by
    intro b c x y hx hy r v
    rw [map_mul, hplus, Real.exp_add]
    exact mul_le_mul (hx v) (hy v) (by positivity) (Real.exp_pos _).le
  have hzero : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r), v.abs 0 = 0 := by
    intro r v
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, map_zero, norm_zero]
  have hmono : ∀ (b c : Bill) (x : SeedC03.KB),
      (∀ (r : SeedC03.RP) (v : SeedC03.Abs r), b v ≤ c v) →
      Budget.Covers b x → Budget.Covers c x := by
    intro b c x h hx r v
    exact le_trans (hx v) (Real.exp_le_exp.mpr (h r v))
  have hbased : ∀ (X₁ X₂ Y₁ Y₂ : Mold) (A : X₁.Mat Y₁) (B : X₂.Mat Y₂),
      Budget.Based ⊤ (Budget.entries A) → Budget.Based ⊤ (Budget.entries B) →
      Budget.Based ⊤ (Budget.entries fun D => Matrix.fromBlocks (A D) 0 0 (B D)) ∧
      Budget.Based ⊤ (Budget.entries
        fun D => Matrix.kroneckerMap (fun a b => a * b) (A D) (B D)) := by
    intro X₁ X₂ Y₁ Y₂ A B hA hB
    obtain ⟨F, -, hevF⟩ := hA
    obtain ⟨G, -, hevG⟩ := hB
    have hmemA : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        ∀ (i : Y₁.ix D) (j : X₁.ix D), A D i j ∈ ↑(F ⊔ G) := by
      filter_upwards [hevF] with D hD i j
      show A D i j ∈ (F ⊔ G).field
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_left (hD ⟨i, j, rfl⟩)
    have hmemB : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        ∀ (i : Y₂.ix D) (j : X₂.ix D), B D i j ∈ ↑(F ⊔ G) := by
      filter_upwards [hevG] with D hD i j
      show B D i j ∈ (F ⊔ G).field
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_right (hD ⟨i, j, rfl⟩)
    constructor
    · refine ⟨F ⊔ G, le_top, ?_⟩
      filter_upwards [hmemA, hmemB] with D hDA hDB x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      cases i with
      | inl i =>
          cases j with
          | inl j =>
              show Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inl i) (Sum.inl j) ∈ ↑(F ⊔ G)
              rw [Matrix.fromBlocks_apply₁₁]
              exact hDA i j
          | inr j =>
              show Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inl i) (Sum.inr j) ∈ ↑(F ⊔ G)
              rw [Matrix.fromBlocks_apply₁₂]
              exact zero_mem _
      | inr i =>
          cases j with
          | inl j =>
              show Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inr i) (Sum.inl j) ∈ ↑(F ⊔ G)
              rw [Matrix.fromBlocks_apply₂₁]
              exact zero_mem _
          | inr j =>
              show Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inr i) (Sum.inr j) ∈ ↑(F ⊔ G)
              rw [Matrix.fromBlocks_apply₂₂]
              exact hDB i j
    · refine ⟨F ⊔ G, le_top, ?_⟩
      filter_upwards [hmemA, hmemB] with D hDA hDB x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      obtain ⟨i₁, i₂⟩ := i
      obtain ⟨j₁, j₂⟩ := j
      show Matrix.kroneckerMap (fun a b => a * b) (A D) (B D) (i₁, i₂) (j₁, j₂) ∈ ↑(F ⊔ G)
      rw [Matrix.kroneckerMap_apply]
      exact mul_mem (hDA i₁ j₁) (hDB i₂ j₂)
  have hpays : ∀ (X₁ X₂ Y₁ Y₂ : Mold) (A : X₁.Mat Y₁) (B : X₂.Mat Y₂) (d d' : Bill),
      Budget.Pays d (Budget.entries A) → Budget.Pays d' (Budget.entries B) →
      Budget.Pays (d ⊔ d') (Budget.entries fun D => Matrix.fromBlocks (A D) 0 0 (B D)) ∧
      Budget.Pays (d + d') (Budget.entries
        fun D => Matrix.kroneckerMap (fun a b => a * b) (A D) (B D)) := by
    intro X₁ X₂ Y₁ Y₂ A B d d' hA hB
    constructor
    · intro ε hε
      filter_upwards [hA (ε / 2) (by linarith), hB (ε / 2) (by linarith)]
        with D hAD hBD
      obtain ⟨e, he0, hedeg, heCov⟩ := hAD
      obtain ⟨e', he0', he'deg, heCov'⟩ := hBD
      refine ⟨e + e', by intro r v; rw [hplus]; have h1 : (0:ℝ) ≤ e v := he0 v; have h2 : (0:ℝ) ≤ e' v := he0' v; show (0:ℝ) ≤ e v + e' v; linarith, ?_, ?_⟩
      · rw [Bill.deg_add]
        linarith
      · intro x hx
        obtain ⟨i, j, hij⟩ := hx
        rw [← hij]
        have hdsq : (0:ℝ) ≤ Budget.dsq D := by
          rw [Budget.dsq]
          positivity
        have hleA : ∀ (r : SeedC03.RP) (v : SeedC03.Abs r),
            (Budget.dsq D • (d + e)) v ≤ (Budget.dsq D • (d ⊔ d' + (e + e'))) v := by
          intro r v
          rw [hsmul, hsmul, hplus, hplus, hplus, Bill.sup_apply]
          exact mul_le_mul_of_nonneg_left
            (by have h1 : (0:ℝ) ≤ e' v := he0' v
                have h2 : d v ≤ max (d v) (d' v) := le_max_left _ _
                linarith) hdsq
        have hleB : ∀ (r : SeedC03.RP) (v : SeedC03.Abs r),
            (Budget.dsq D • (d' + e')) v ≤ (Budget.dsq D • (d ⊔ d' + (e + e'))) v := by
          intro r v
          rw [hsmul, hsmul, hplus, hplus, hplus, Bill.sup_apply]
          exact mul_le_mul_of_nonneg_left
            (by have h1 : (0:ℝ) ≤ e v := he0 v
                have h2 : d' v ≤ max (d v) (d' v) := le_max_right _ _
                linarith) hdsq
        cases i with
        | inl i =>
            cases j with
            | inl j =>
                show Budget.Covers (Budget.dsq D • (d ⊔ d' + (e + e')))
                  (Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inl i) (Sum.inl j))
                rw [Matrix.fromBlocks_apply₁₁]
                exact hmono _ _ _ hleA (heCov _ ⟨i, j, rfl⟩)
            | inr j =>
                show Budget.Covers (Budget.dsq D • (d ⊔ d' + (e + e')))
                  (Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inl i) (Sum.inr j))
                rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
                intro r v
                rw [hzero v]
                exact (Real.exp_pos _).le
        | inr i =>
            cases j with
            | inl j =>
                show Budget.Covers (Budget.dsq D • (d ⊔ d' + (e + e')))
                  (Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inr i) (Sum.inl j))
                rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
                intro r v
                rw [hzero v]
                exact (Real.exp_pos _).le
            | inr j =>
                show Budget.Covers (Budget.dsq D • (d ⊔ d' + (e + e')))
                  (Matrix.fromBlocks (A D) 0 0 (B D) (Sum.inr i) (Sum.inr j))
                rw [Matrix.fromBlocks_apply₂₂]
                exact hmono _ _ _ hleB (heCov' _ ⟨i, j, rfl⟩)
    · intro ε hε
      filter_upwards [hA (ε / 2) (by linarith), hB (ε / 2) (by linarith)]
        with D hAD hBD
      obtain ⟨e, he0, hedeg, heCov⟩ := hAD
      obtain ⟨e', he0', he'deg, heCov'⟩ := hBD
      refine ⟨e + e', by intro r v; rw [hplus]; have h1 : (0:ℝ) ≤ e v := he0 v; have h2 : (0:ℝ) ≤ e' v := he0' v; show (0:ℝ) ≤ e v + e' v; linarith, ?_, ?_⟩
      · rw [Bill.deg_add]
        linarith
      · intro x hx
        obtain ⟨i, j, hij⟩ := hx
        rw [← hij]
        obtain ⟨i₁, i₂⟩ := i
        obtain ⟨j₁, j₂⟩ := j
        show Budget.Covers (Budget.dsq D • (d + d' + (e + e')))
          (Matrix.kroneckerMap (fun a b => a * b) (A D) (B D) (i₁, i₂) (j₁, j₂))
        rw [Matrix.kroneckerMap_apply]
        have hcov := hmul (Budget.dsq D • (d + e)) (Budget.dsq D • (d' + e'))
          (A D i₁ j₁) (B D i₂ j₂) (heCov _ ⟨i₁, j₁, rfl⟩) (heCov' _ ⟨i₂, j₂, rfl⟩)
        have hbill : Budget.dsq D • (d + e) + Budget.dsq D • (d' + e') =
            Budget.dsq D • (d + d' + (e + e')) := by
          rw [← smul_add]
          congr 1
          abel
        rw [hbill] at hcov
        exact hcov
  refine ⟨hbased, hpays, fun X₁ X₂ Y₁ Y₂ A B hA hB hgrade => ⟨?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := hA.paid
    obtain ⟨d', hd'⟩ := hB.paid
    refine ⟨⟨⟨hA.src, hB.src, hgrade⟩,
      ⟨hA.tgt, hB.tgt, by rw [← hA.grade, ← hB.grade]; exact hgrade⟩,
      hA.grade, (hbased X₁ X₂ Y₁ Y₂ A B hA.based hB.based).1, ?_, ?_⟩,
      ⟨d ⊔ d', (hpays X₁ X₂ Y₁ Y₂ A B d d' hd hd').1⟩⟩
    · filter_upwards [hA.left, hB.left] with D hD1 hD2
      have e1 : ∀ (i : Y₁.ix D) (j : X₁.ix D),
          (∑ k, Y₁.id D i k * A D k j) = A D i j := fun i j => by
        have h := congrArg (fun M => M i j) hD1
        rwa [Matrix.mul_apply] at h
      have e2 : ∀ (i : Y₂.ix D) (j : X₂.ix D),
          (∑ k, Y₂.id D i k * B D k j) = B D i j := fun i j => by
        have h := congrArg (fun M => M i j) hD2
        rwa [Matrix.mul_apply] at h
      show Matrix.fromBlocks (Y₁.id D) 0 0 (Y₂.id D) *
          Matrix.fromBlocks (A D) 0 0 (B D) = Matrix.fromBlocks (A D) 0 0 (B D)
      ext i j
      cases i with
      | inl i =>
          cases j with
          | inl j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [e1]
          | inr j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
      | inr i =>
          cases j with
          | inl j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
          | inr j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [e2]
    · filter_upwards [hA.right, hB.right] with D hD1 hD2
      have e1 : ∀ (i : Y₁.ix D) (j : X₁.ix D),
          (∑ k, A D i k * X₁.id D k j) = A D i j := fun i j => by
        have h := congrArg (fun M => M i j) hD1
        rwa [Matrix.mul_apply] at h
      have e2 : ∀ (i : Y₂.ix D) (j : X₂.ix D),
          (∑ k, B D i k * X₂.id D k j) = B D i j := fun i j => by
        have h := congrArg (fun M => M i j) hD2
        rwa [Matrix.mul_apply] at h
      show Matrix.fromBlocks (A D) 0 0 (B D) *
          Matrix.fromBlocks (X₁.id D) 0 0 (X₂.id D) = Matrix.fromBlocks (A D) 0 0 (B D)
      ext i j
      cases i with
      | inl i =>
          cases j with
          | inl j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [e1]
          | inr j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
      | inr i =>
          cases j with
          | inl j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
          | inr j => rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [e2]
  · obtain ⟨d, hd⟩ := hA.paid
    obtain ⟨d', hd'⟩ := hB.paid
    refine ⟨⟨⟨hA.src, hB.src⟩, ⟨hA.tgt, hB.tgt⟩,
      congrArg₂ (· + ·) hA.grade hB.grade,
      (hbased X₁ X₂ Y₁ Y₂ A B hA.based hB.based).2, ?_, ?_⟩,
      ⟨d + d', (hpays X₁ X₂ Y₁ Y₂ A B d d' hd hd').2⟩⟩
    · filter_upwards [hA.left, hB.left] with D hD1 hD2
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      show (Matrix.kroneckerMap (fun a b => a * b) (Y₁.id D) (Y₂.id D) *
          Matrix.kroneckerMap (fun a b => a * b) (A D) (B D)) (i₁, i₂) (j₁, j₂) =
        Matrix.kroneckerMap (fun a b => a * b) (A D) (B D) (i₁, i₂) (j₁, j₂)
      rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      have h1 : (∑ k₁, Y₁.id D i₁ k₁ * A D k₁ j₁) = A D i₁ j₁ := by
        exact congrArg (fun M => M i₁ j₁) hD1
      have h2 : (∑ k₂, Y₂.id D i₂ k₂ * B D k₂ j₂) = B D i₂ j₂ := by
        exact congrArg (fun M => M i₂ j₂) hD2
      rw [← h1, ← h2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
      ring
    · filter_upwards [hA.right, hB.right] with D hD1 hD2
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      show (Matrix.kroneckerMap (fun a b => a * b) (A D) (B D) *
          Matrix.kroneckerMap (fun a b => a * b) (X₁.id D) (X₂.id D)) (i₁, i₂) (j₁, j₂) =
        Matrix.kroneckerMap (fun a b => a * b) (A D) (B D) (i₁, i₂) (j₁, j₂)
      rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
      have h1 : (∑ k₁, A D i₁ k₁ * X₁.id D k₁ j₁) = A D i₁ j₁ := by
        exact congrArg (fun M => M i₁ j₁) hD1
      have h2 : (∑ k₂, B D i₂ k₂ * X₂.id D k₂ j₂) = B D i₂ j₂ := by
        exact congrArg (fun M => M i₂ j₂) hD2
      rw [← h1, ← h2, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
      ring
