import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetCopairPair : ((∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Z) (B : Y.Mat Z), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.copair A B))) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (B : X.Mat Z), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.pair A B))) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Z) (B : Y.Mat Z) (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d ⊔ d') (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.copair A B))) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (B : X.Mat Z) (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d ⊔ d') (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.pair A B))) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Z) (B : Y.Mat Z), Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ A → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ B → X.grade = Y.grade → @Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Mold.add X Y) Z (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.copair A B)) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (B : X.Mat Z), Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ A → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ B → Y.grade = Z.grade → @Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ X (Conjectures.Bsd.RadcomMegaC07C08.Mold.add Y Z) (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.pair A B)) ∧ (∀ (X : Conjectures.Bsd.RadcomMegaC07C08.Mold), Conjectures.Bsd.RadcomMegaC07C08.Mold.Good ⊤ X → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries X.id) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays 0 (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries X.id) ∧ ∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, X.id D * X.id D = X.id D) ∧ (∀ (X Y : Conjectures.Bsd.RadcomMegaC07C08.Mold) (e : (D : ℕ) → X.ix D ≃ Y.ix D), Conjectures.Bsd.RadcomMegaC07C08.Mold.Good ⊤ X → Conjectures.Bsd.RadcomMegaC07C08.Mold.Good ⊤ Y → X.grade = Y.grade → (∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, ∀ (i k : Y.ix D), Y.id D i k = X.id D ((e D).symm i) ((e D).symm k)) → @Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ X Y (Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.perm e)) ∧ (∀ (X Y : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (D r : ℕ), (A D).rank ≤ r → 0 ≤ Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.rate A D ∧ Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.rate A D ≤ (r : ℝ) / Conjectures.Bsd.RadcomMegaC07C08.Budget.dsq D ^ X.grade)) := by
  have hplus : ∀ (d e : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (d + e) v = d v + e v := fun d e {r} v => rfl
  have hsmul : ∀ (c : ℝ) (d : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (c • d) v = c * d v := fun c d {r} v => rfl
  have hzero : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r), v.abs 0 = 0 := by
    intro r v
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, map_zero, norm_zero]
  have hone : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r), v.abs 1 = 1 := by
    intro r v
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, map_one, norm_one]
  have hmono : ∀ (b c : Bill) (x : SeedC03.KB),
      (∀ (r : SeedC03.RP) (v : SeedC03.Abs r), b v ≤ c v) →
      Budget.Covers b x → Budget.Covers c x := by
    intro b c x h hx r v
    exact le_trans (hx v) (Real.exp_le_exp.mpr (h r v))
  have hmul : ∀ (b c : Bill) (x y : SeedC03.KB),
      Budget.Covers b x → Budget.Covers c y → Budget.Covers (b + c) (x * y) := by
    intro b c x y hx hy r v
    rw [map_mul, hplus, Real.exp_add]
    exact mul_le_mul (hx v) (hy v) (by positivity) (Real.exp_pos _).le
  have hbased_subset : ∀ {s t : ℕ → Set SeedC03.KB},
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, s D ⊆ t D) →
      Budget.Based ⊤ t → Budget.Based ⊤ s := by
    intro s t hsub ht
    obtain ⟨F, hF, hev⟩ := ht
    exact ⟨F, hF, Filter.Eventually.mono (hev.and hsub)
      fun D hD => Set.Subset.trans hD.2 hD.1⟩
  have hpays_subset : ∀ {s t : ℕ → Set SeedC03.KB} {d : Bill},
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, s D ⊆ t D) →
      Budget.Pays d t → Budget.Pays d s := by
    intro s t d hsub ht ε hε
    filter_upwards [ht ε hε, hsub] with D hD hsubD
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    exact ⟨e, he0, hedeg, fun x hx => heCov x (hsubD hx)⟩
  have hbased_union : ∀ {s t : ℕ → Set SeedC03.KB},
      Budget.Based ⊤ s → Budget.Based ⊤ t →
      Budget.Based ⊤ (fun D => s D ∪ t D) := by
    intro s t hs ht
    obtain ⟨F, -, hevF⟩ := hs
    obtain ⟨G, -, hevG⟩ := ht
    refine ⟨F ⊔ G, le_top, ?_⟩
    filter_upwards [hevF, hevG] with D hDF hDG x hx
    show x ∈ (F ⊔ G).field
    rw [NF.field_sup]
    cases hx with
    | inl hx => exact SetLike.le_def.mp le_sup_left (hDF hx)
    | inr hx => exact SetLike.le_def.mp le_sup_right (hDG hx)
  have hpays_union : ∀ {s t : ℕ → Set SeedC03.KB} {d d' : Bill},
      Budget.Pays d s → Budget.Pays d' t →
      Budget.Pays (d ⊔ d') (fun D => s D ∪ t D) := by
    intro s t d d' hs ht ε hε
    filter_upwards [hs (ε / 2) (by linarith), ht (ε / 2) (by linarith)]
      with D hD hD'
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    obtain ⟨e', he0', he'deg, heCov'⟩ := hD'
    refine ⟨e + e', by
      intro r v
      rw [hplus]
      have h1 : (0 : ℝ) ≤ e v := he0 v
      have h2 : (0 : ℝ) ≤ e' v := he0' v
      show (0 : ℝ) ≤ e v + e' v
      linarith, by rw [Bill.deg_add]; linarith, ?_⟩
    intro x hx
    have hdsq : (0 : ℝ) ≤ Budget.dsq D := by
      rw [Budget.dsq]
      positivity
    have hleA : ∀ (r : SeedC03.RP) (v : SeedC03.Abs r),
        (Budget.dsq D • (d + e)) v ≤ (Budget.dsq D • (d ⊔ d' + (e + e'))) v := by
      intro r v
      rw [hsmul, hsmul, hplus, hplus, hplus, Bill.sup_apply]
      exact mul_le_mul_of_nonneg_left
        (by have h1 : (0 : ℝ) ≤ e' v := he0' v
            have h2 : d v ≤ max (d v) (d' v) := le_max_left _ _
            linarith) hdsq
    have hleB : ∀ (r : SeedC03.RP) (v : SeedC03.Abs r),
        (Budget.dsq D • (d' + e')) v ≤ (Budget.dsq D • (d ⊔ d' + (e + e'))) v := by
      intro r v
      rw [hsmul, hsmul, hplus, hplus, hplus, Bill.sup_apply]
      exact mul_le_mul_of_nonneg_left
        (by have h1 : (0 : ℝ) ≤ e v := he0 v
            have h2 : d' v ≤ max (d v) (d' v) := le_max_right _ _
            linarith) hdsq
    cases hx with
    | inl hx => exact hmono _ _ _ hleA (heCov x hx)
    | inr hx => exact hmono _ _ _ hleB (heCov' x hx)
  have hbased_union_zero : ∀ {s : ℕ → Set SeedC03.KB},
      Budget.Based ⊤ s → Budget.Based ⊤ (fun D => s D ∪ {0}) := by
    intro s hs
    obtain ⟨F, hF, hev⟩ := hs
    refine ⟨F, hF, ?_⟩
    filter_upwards [hev] with D hD x hx
    cases hx with
    | inl hx => exact hD hx
    | inr hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        show (0 : SeedC03.KB) ∈ F.field
        exact zero_mem _
  have hpays_union_zero : ∀ {s : ℕ → Set SeedC03.KB} {d : Bill},
      Budget.Pays d s → Budget.Pays d (fun D => s D ∪ {0}) := by
    intro s d hs ε hε
    filter_upwards [hs ε hε] with D hD
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    refine ⟨e, he0, hedeg, fun x hx => ?_⟩
    cases hx with
    | inl hx => exact heCov x hx
    | inr hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        intro r v
        rw [hzero v]
        exact (Real.exp_pos _).le
  have hbased_prod : ∀ {s t : ℕ → Set SeedC03.KB},
      Budget.Based ⊤ s → Budget.Based ⊤ t →
      Budget.Based ⊤ (fun D => {x | ∃ a ∈ s D, ∃ b ∈ t D, a * b = x}) := by
    intro s t hs ht
    obtain ⟨F, -, hevF⟩ := hs
    obtain ⟨G, -, hevG⟩ := ht
    refine ⟨F ⊔ G, le_top, ?_⟩
    filter_upwards [hevF, hevG] with D hDF hDG x hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    rw [← hab]
    show a * b ∈ (F ⊔ G).field
    rw [NF.field_sup]
    exact mul_mem (SetLike.le_def.mp le_sup_left (hDF ha))
      (SetLike.le_def.mp le_sup_right (hDG hb))
  have hpays_prod : ∀ {s t : ℕ → Set SeedC03.KB} {d d' : Bill},
      Budget.Pays d s → Budget.Pays d' t →
      Budget.Pays (d + d') (fun D => {x | ∃ a ∈ s D, ∃ b ∈ t D, a * b = x}) := by
    intro s t d d' hs ht ε hε
    filter_upwards [hs (ε / 2) (by linarith), ht (ε / 2) (by linarith)]
      with D hD hD'
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    obtain ⟨e', he0', he'deg, heCov'⟩ := hD'
    refine ⟨e + e', by
      intro r v
      rw [hplus]
      have h1 : (0 : ℝ) ≤ e v := he0 v
      have h2 : (0 : ℝ) ≤ e' v := he0' v
      show (0 : ℝ) ≤ e v + e' v
      linarith, by rw [Bill.deg_add]; linarith, ?_⟩
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := hx
    rw [← hab]
    have hcov := hmul (Budget.dsq D • (d + e)) (Budget.dsq D • (d' + e'))
      a b (heCov a ha) (heCov' b hb)
    have hbill : Budget.dsq D • (d + e) + Budget.dsq D • (d' + e') =
        Budget.dsq D • (d + d' + (e + e')) := by
      rw [← smul_add]
      congr 1
      abel
    rwa [hbill] at hcov
  have hbased_one : ∀ {m : ℕ → Type} [∀ D, DecidableEq (m D)] (F : NF),
      Budget.Based ⊤ (Budget.entries fun D => (1 : Matrix (m D) (m D) SeedC03.KB)) := by
    intro m _ F
    refine ⟨F, le_top, Filter.Eventually.of_forall fun D x hx => ?_⟩
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij]
    show (1 : Matrix (m D) (m D) SeedC03.KB) i j ∈ F.field
    rw [Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  have hpays_one : ∀ {m : ℕ → Type} [∀ D, DecidableEq (m D)],
      Budget.Pays 0 (Budget.entries fun D => (1 : Matrix (m D) (m D) SeedC03.KB)) := by
    intro m _ ε hε
    refine Filter.Eventually.of_forall fun D => ⟨0, ?_, ?_, ?_⟩
    · intro r v
      show (0 : ℝ) ≤ (0 : Bill) v
      rw [Bill.zero_apply]
    · rw [Bill.deg_zero]
      exact hε.le
    · intro x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      intro r v
      have hbill : (Budget.dsq D • ((0 : Bill) + 0)) v = 0 := by
        rw [hsmul, hplus, Bill.zero_apply]
        ring
      rw [hbill, Real.exp_zero]
      show v.abs ((1 : Matrix (m D) (m D) SeedC03.KB) i j) ≤ 1
      rw [Matrix.one_apply]
      split_ifs
      · rw [hone v]
      · rw [hzero v]
        norm_num
  have hid : ∀ (X : Mold), Mold.Good ⊤ X →
      Budget.Based ⊤ (Budget.entries X.id) ∧
      Budget.Pays 0 (Budget.entries X.id) ∧
      ∀ᶠ (D : ℕ) in SeedEcTower.divFilter, X.id D * X.id D = X.id D := by
    intro X
    induction X with
    | one =>
        intro _
        refine ⟨hbased_one ⊥, hpays_one, Filter.Eventually.of_forall fun D => ?_⟩
        show (1 : Matrix (Mold.one.ix D) (Mold.one.ix D) SeedC03.KB) * 1 = 1
        exact Matrix.one_mul 1
    | block =>
        intro _
        refine ⟨hbased_one ⊥, hpays_one, Filter.Eventually.of_forall fun D => ?_⟩
        show (1 : Matrix (Mold.block.ix D) (Mold.block.ix D) SeedC03.KB) * 1 = 1
        exact Matrix.one_mul 1
    | atom k n e =>
        intro h
        exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
    | add X Y ihX ihY =>
        intro h
        obtain ⟨hX, hY, -⟩ := h
        obtain ⟨hbX, hpX, hiX⟩ := ihX hX
        obtain ⟨hbY, hpY, hiY⟩ := ihY hY
        have hsub : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
            Budget.entries (Mold.add X Y).id D ⊆
              (Budget.entries X.id D ∪ Budget.entries Y.id D) ∪ {0} := by
          refine Filter.Eventually.of_forall fun D x hx => ?_
          obtain ⟨i, j, hij⟩ := hx
          rw [← hij]
          cases i with
          | inl i =>
              cases j with
              | inl j => exact Or.inl (Or.inl ⟨i, j, rfl⟩)
              | inr j => exact Or.inr (Set.mem_singleton_iff.mpr rfl)
          | inr i =>
              cases j with
              | inl j => exact Or.inr (Set.mem_singleton_iff.mpr rfl)
              | inr j => exact Or.inl (Or.inr ⟨i, j, rfl⟩)
        refine ⟨hbased_subset hsub (hbased_union_zero (hbased_union hbX hbY)), ?_, ?_⟩
        · have hp := hpays_subset hsub (hpays_union_zero (hpays_union hpX hpY))
          rwa [sup_idem] at hp
        · filter_upwards [hiX, hiY] with D hDX hDY
          have e1 : ∀ (i : X.ix D) (j : X.ix D),
              (∑ k, X.id D i k * X.id D k j) = X.id D i j := fun i j => by
            have h := congrArg (fun M => M i j) hDX
            rwa [Matrix.mul_apply] at h
          have e2 : ∀ (i : Y.ix D) (j : Y.ix D),
              (∑ k, Y.id D i k * Y.id D k j) = Y.id D i j := fun i j => by
            have h := congrArg (fun M => M i j) hDY
            rwa [Matrix.mul_apply] at h
          show Matrix.fromBlocks (X.id D) 0 0 (Y.id D) *
              Matrix.fromBlocks (X.id D) 0 0 (Y.id D) =
            Matrix.fromBlocks (X.id D) 0 0 (Y.id D)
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
    | mul X Y ihX ihY =>
        intro h
        obtain ⟨hX, hY⟩ := h
        obtain ⟨hbX, hpX, hiX⟩ := ihX hX
        obtain ⟨hbY, hpY, hiY⟩ := ihY hY
        have hsub : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
            Budget.entries (Mold.mul X Y).id D ⊆
              {x | ∃ a ∈ Budget.entries X.id D, ∃ b ∈ Budget.entries Y.id D, a * b = x} := by
          refine Filter.Eventually.of_forall fun D x hx => ?_
          obtain ⟨i, j, hij⟩ := hx
          rw [← hij]
          obtain ⟨i₁, i₂⟩ := i
          obtain ⟨j₁, j₂⟩ := j
          exact ⟨X.id D i₁ j₁, ⟨i₁, j₁, rfl⟩, Y.id D i₂ j₂, ⟨i₂, j₂, rfl⟩, rfl⟩
        refine ⟨hbased_subset hsub (hbased_prod hbX hbY), ?_, ?_⟩
        · have hp := hpays_subset hsub (hpays_prod hpX hpY)
          rwa [add_zero] at hp
        · filter_upwards [hiX, hiY] with D hDX hDY
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          show (Matrix.kroneckerMap (fun a b => a * b) (X.id D) (Y.id D) *
              Matrix.kroneckerMap (fun a b => a * b) (X.id D) (Y.id D)) (i₁, i₂) (j₁, j₂) =
            Matrix.kroneckerMap (fun a b => a * b) (X.id D) (Y.id D) (i₁, i₂) (j₁, j₂)
          rw [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
          have h1 : (∑ k₁, X.id D i₁ k₁ * X.id D k₁ j₁) = X.id D i₁ j₁ :=
            congrArg (fun M => M i₁ j₁) hDX
          have h2 : (∑ k₂, Y.id D i₂ k₂ * Y.id D k₂ j₂) = Y.id D i₂ j₂ :=
            congrArg (fun M => M i₂ j₂) hDY
          rw [← h1, ← h2, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
          rw [Matrix.kroneckerMap_apply, Matrix.kroneckerMap_apply]
          ring
  have hbased_copair : ∀ (X Y Z : Mold) (A : X.Mat Z) (B : Y.Mat Z),
      Budget.Based ⊤ (Budget.entries A) → Budget.Based ⊤ (Budget.entries B) →
      Budget.Based ⊤ (Budget.entries (Mold.Mat.copair A B)) := by
    intro X Y Z A B hA hB
    refine hbased_subset (Filter.Eventually.of_forall fun D x hx => ?_)
      (hbased_union hA hB)
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij]
    cases j with
    | inl j => exact Or.inl ⟨i, j, rfl⟩
    | inr j => exact Or.inr ⟨i, j, rfl⟩
  have hbased_pair : ∀ (X Y Z : Mold) (A : X.Mat Y) (B : X.Mat Z),
      Budget.Based ⊤ (Budget.entries A) → Budget.Based ⊤ (Budget.entries B) →
      Budget.Based ⊤ (Budget.entries (Mold.Mat.pair A B)) := by
    intro X Y Z A B hA hB
    refine hbased_subset (Filter.Eventually.of_forall fun D x hx => ?_)
      (hbased_union hA hB)
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij]
    cases i with
    | inl i => exact Or.inl ⟨i, j, rfl⟩
    | inr i => exact Or.inr ⟨i, j, rfl⟩
  have hpays_copair : ∀ (X Y Z : Mold) (A : X.Mat Z) (B : Y.Mat Z) (d d' : Bill),
      Budget.Pays d (Budget.entries A) → Budget.Pays d' (Budget.entries B) →
      Budget.Pays (d ⊔ d') (Budget.entries (Mold.Mat.copair A B)) := by
    intro X Y Z A B d d' hA hB
    refine hpays_subset (Filter.Eventually.of_forall fun D x hx => ?_)
      (hpays_union hA hB)
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij]
    cases j with
    | inl j => exact Or.inl ⟨i, j, rfl⟩
    | inr j => exact Or.inr ⟨i, j, rfl⟩
  have hpays_pair : ∀ (X Y Z : Mold) (A : X.Mat Y) (B : X.Mat Z) (d d' : Bill),
      Budget.Pays d (Budget.entries A) → Budget.Pays d' (Budget.entries B) →
      Budget.Pays (d ⊔ d') (Budget.entries (Mold.Mat.pair A B)) := by
    intro X Y Z A B d d' hA hB
    refine hpays_subset (Filter.Eventually.of_forall fun D x hx => ?_)
      (hpays_union hA hB)
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij]
    cases i with
    | inl i => exact Or.inl ⟨i, j, rfl⟩
    | inr i => exact Or.inr ⟨i, j, rfl⟩
  refine ⟨hbased_copair, hbased_pair, hpays_copair, hpays_pair, ?_, ?_, hid, ?_, ?_⟩
  · intro X Y Z A B hA hB hgrade
    obtain ⟨d, hd⟩ := hA.paid
    obtain ⟨d', hd'⟩ := hB.paid
    refine ⟨⟨⟨hA.src, hB.src, hgrade⟩, hA.tgt, hA.grade,
      hbased_copair X Y Z A B hA.based hB.based, ?_, ?_⟩,
      ⟨d ⊔ d', hpays_copair X Y Z A B d d' hd hd'⟩⟩
    · filter_upwards [hA.left, hB.left] with D hD1 hD2
      show Z.id D * (A D).fromCols (B D) = (A D).fromCols (B D)
      rw [Matrix.mul_fromCols, hD1, hD2]
    · filter_upwards [hA.right, hB.right] with D hD1 hD2
      show (A D).fromCols (B D) * Matrix.fromBlocks (X.id D) 0 0 (Y.id D) =
        (A D).fromCols (B D)
      rw [Matrix.fromCols_mul_fromBlocks, hD1, hD2]
      simp
  · intro X Y Z A B hA hB hgrade
    obtain ⟨d, hd⟩ := hA.paid
    obtain ⟨d', hd'⟩ := hB.paid
    refine ⟨⟨hA.src, ⟨hA.tgt, hB.tgt, hgrade⟩, hA.grade,
      hbased_pair X Y Z A B hA.based hB.based, ?_, ?_⟩,
      ⟨d ⊔ d', hpays_pair X Y Z A B d d' hd hd'⟩⟩
    · filter_upwards [hA.left, hB.left] with D hD1 hD2
      show Matrix.fromBlocks (Y.id D) 0 0 (Z.id D) * (A D).fromRows (B D) =
        (A D).fromRows (B D)
      rw [Matrix.fromBlocks_mul_fromRows, hD1, hD2]
      simp
    · filter_upwards [hA.right, hB.right] with D hD1 hD2
      show (A D).fromRows (B D) * X.id D = (A D).fromRows (B D)
      rw [Matrix.fromRows_mul, hD1, hD2]
  · intro X Y e hX hY hgrade hinter
    obtain ⟨hb, hp, hidem⟩ := hid X hX
    have hsub : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        Budget.entries (Mold.Mat.perm e) D ⊆ Budget.entries X.id D := by
      refine Filter.Eventually.of_forall fun D x hx => ?_
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      exact ⟨(e D).symm i, j, rfl⟩
    refine ⟨⟨hX, hY, hgrade, hbased_subset hsub hb, ?_, ?_⟩,
      ⟨0, hpays_subset hsub hp⟩⟩
    · filter_upwards [hidem, hinter] with D hDidem hDinter
      ext i j
      show (Y.id D * Mold.Mat.perm e D) i j = Mold.Mat.perm e D i j
      rw [Matrix.mul_apply]
      calc (∑ k, Y.id D i k * Mold.Mat.perm e D k j)
          = ∑ k, X.id D ((e D).symm i) ((e D).symm k) *
              X.id D ((e D).symm k) j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hDinter i k]
            congr 1
        _ = ∑ k', X.id D ((e D).symm i) k' * X.id D k' j :=
            Equiv.sum_comp (e D).symm
              (fun k' => X.id D ((e D).symm i) k' * X.id D k' j)
        _ = X.id D ((e D).symm i) j := by
            have h := congrArg (fun M => M ((e D).symm i) j) hDidem
            rwa [Matrix.mul_apply] at h
        _ = Mold.Mat.perm e D i j := rfl
    · filter_upwards [hidem] with D hDidem
      ext i j
      show (Mold.Mat.perm e D * X.id D) i j = Mold.Mat.perm e D i j
      rw [Matrix.mul_apply]
      have h := congrArg (fun M => M ((e D).symm i) j) hDidem
      rw [Matrix.mul_apply] at h
      exact h
  · intro X Y A D r hr
    have hden : (0 : ℝ) ≤ Budget.dsq D ^ X.grade :=
      pow_nonneg (by rw [Budget.dsq]; positivity) _
    constructor
    · show (0 : ℝ) ≤ (A D).rank / Budget.dsq D ^ X.grade
      exact div_nonneg (Nat.cast_nonneg _) hden
    · by_cases h0 : Budget.dsq D ^ X.grade = 0
      · show (A D).rank / Budget.dsq D ^ X.grade ≤ (r : ℝ) / Budget.dsq D ^ X.grade
        rw [h0, div_zero, div_zero]
      · have hpos : (0 : ℝ) < Budget.dsq D ^ X.grade := lt_of_le_of_ne hden (Ne.symm h0)
        show (A D).rank / Budget.dsq D ^ X.grade ≤ (r : ℝ) / Budget.dsq D ^ X.grade
        have hr' : ((A D).rank : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hmul' := mul_le_mul_of_nonneg_right hr' (inv_nonneg.mpr hpos.le)
        simpa only [div_eq_mul_inv] using hmul'
