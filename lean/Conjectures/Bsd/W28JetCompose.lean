import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetCompose : ((∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (B : Y.Mat Z), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => B D * A D)) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (B : Y.Mat Z) (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill), Conjectures.Bsd.RadcomMegaC07C08.Mold.Good ⊤ Y → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + d') (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => B D * A D)) ∧ (∀ (X Y Z : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A : X.Mat Y) (B : Y.Mat Z), Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ A → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ B → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ (fun D => B D * A D))) := by
  have hplus : ∀ (d e : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (d + e) v = d v + e v := fun d e {r} v => rfl
  have hsmul : ∀ (c : ℝ) (d : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (c • d) v = c * d v := fun c d {r} v => rfl
  have hmul : ∀ (b c : Bill) (x y : SeedC03.KB),
      Budget.Covers b x → Budget.Covers c y → Budget.Covers (b + c) (x * y) := by
    intro b c x y hx hy r v
    rw [map_mul, hplus, Real.exp_add]
    exact mul_le_mul (hx v) (hy v) (by positivity) (Real.exp_pos _).le
  have htri : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r) (x y : SeedC03.KB),
      v.abs (x + y) ≤ v.abs x + v.abs y := by
    intro r v x y
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, hσ, hσ, map_add]
    exact norm_add_le _ _
  have hultra : ∀ {p : Nat.Primes} (v : SeedC03.Abs (some p)) (x y : SeedC03.KB),
      v.abs (x + y) ≤ max (v.abs x) (v.abs y) := by
    intro p v x y
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, hσ, hσ, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  have hzero : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r), v.abs 0 = 0 := by
    intro r v
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, map_zero, norm_zero]
  have hdeg_atRP : (Bill.atRP none).deg = 1 := by
    rw [Bill.deg, tsum_eq_single none]
    · exact Bill.localDeg_const (fun v => by rw [Bill.atRP_apply]; simp)
    · intro r hr
      exact Bill.localDeg_const (fun v => by rw [Bill.atRP_apply]; simp [hr])
  have hge : ∀ N : ℕ, 0 < N → {D : ℕ | N ≤ D} ∈ SeedEcTower.divFilter :=
    fun N hN => ⟨N, hN, fun D hD hdvd => Nat.le_of_dvd hD hdvd⟩
  have hcard : ∀ Y : Mold, Mold.Good ⊤ Y →
      ∃ C k : ℕ, ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        Nat.card (Y.ix D) ≤ C * (D ^ 2) ^ k := by
    intro Y
    induction Y with
    | one =>
        intro _
        exact ⟨1, 0, Filter.Eventually.of_forall fun D => by show Nat.card Unit ≤ 1 * (D ^ 2) ^ 0; simp⟩
    | block =>
        intro _
        exact ⟨1, 1, Filter.Eventually.of_forall fun D => by show Nat.card (Fin (D ^ 2)) ≤ 1 * (D ^ 2) ^ 1; simp⟩
    | atom k n e =>
        intro h
        obtain ⟨⟨C, hC⟩, -, -, -⟩ := h
        exact ⟨C, k, hC.mono fun D hD => by show Nat.card (Fin (n D)) ≤ C * (D ^ 2) ^ k; simpa using hD⟩
    | add X Y ihX ihY =>
        intro h
        obtain ⟨hX, hY, -⟩ := h
        obtain ⟨C1, k1, h1⟩ := ihX hX
        obtain ⟨C2, k2, h2⟩ := ihY hY
        refine ⟨C1 + C2, max k1 k2, ?_⟩
        filter_upwards [h1, h2, hge 1 one_pos] with D hD1 hD2 hD
        have hpow : ∀ k : ℕ, k ≤ max k1 k2 → (D ^ 2) ^ k ≤ (D ^ 2) ^ max k1 k2 :=
          fun k hk => pow_le_pow_right₀ (by nlinarith) hk
        have hb1 : C1 * (D ^ 2) ^ k1 ≤ C1 * (D ^ 2) ^ max k1 k2 :=
          Nat.mul_le_mul_left C1 (hpow k1 (le_max_left k1 k2))
        have hb2 : C2 * (D ^ 2) ^ k2 ≤ C2 * (D ^ 2) ^ max k1 k2 :=
          Nat.mul_le_mul_left C2 (hpow k2 (le_max_right k1 k2))
        show Nat.card (X.ix D ⊕ Y.ix D) ≤ (C1 + C2) * (D ^ 2) ^ max k1 k2
        rw [Nat.card_sum]
        calc Nat.card (X.ix D) + Nat.card (Y.ix D)
            ≤ C1 * (D ^ 2) ^ max k1 k2 + C2 * (D ^ 2) ^ max k1 k2 := by omega
          _ = (C1 + C2) * (D ^ 2) ^ max k1 k2 := by ring
    | mul X Y ihX ihY =>
        intro h
        obtain ⟨hX, hY⟩ := h
        obtain ⟨C1, k1, h1⟩ := ihX hX
        obtain ⟨C2, k2, h2⟩ := ihY hY
        refine ⟨C1 * C2, k1 + k2, ?_⟩
        filter_upwards [h1, h2] with D hD1 hD2
        show Nat.card (X.ix D × Y.ix D) ≤ (C1 * C2) * (D ^ 2) ^ (k1 + k2)
        rw [Nat.card_prod]
        calc Nat.card (X.ix D) * Nat.card (Y.ix D)
            ≤ (C1 * (D ^ 2) ^ k1) * (C2 * (D ^ 2) ^ k2) :=
              Nat.mul_le_mul hD1 hD2
          _ = (C1 * C2) * (D ^ 2) ^ (k1 + k2) := by rw [pow_add]; ring
  have hexpbound : ∀ (C k : ℕ) (c : ℝ), 0 < c →
      ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        (C : ℝ) * ((D : ℝ) ^ 2) ^ k ≤ Real.exp (c * (D : ℝ) ^ 2) := by
    intro C k c hc
    have ht : Filter.Tendsto (fun t : ℝ => t ^ k * Real.exp (-(c * t)))
        Filter.atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id)
      have h2 : Filter.Tendsto (fun t : ℝ => (c ^ k)⁻¹ * ((c * t) ^ k *
          Real.exp (-(c * t)))) Filter.atTop (nhds ((c ^ k)⁻¹ * 0)) :=
        Filter.Tendsto.const_mul _ h1
      simp only [mul_zero] at h2
      refine h2.congr fun t => ?_
      have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
      rw [mul_pow, ← mul_assoc ((c ^ k)⁻¹) (c ^ k * t ^ k)
        (Real.exp (-(c * t))), ← mul_assoc ((c ^ k)⁻¹) (c ^ k) (t ^ k),
        inv_mul_cancel₀ hck, one_mul]
    have htD : Filter.Tendsto (fun D : ℕ => ((D : ℝ) ^ 2) ^ k *
        Real.exp (-(c * (D : ℝ) ^ 2))) Filter.atTop (nhds 0) := by
      refine ht.comp ?_
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_
        tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop 1] with D hD
      have hD1 : (1:ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    have hev : ∀ᶠ (D : ℕ) in Filter.atTop,
        (C : ℝ) * (((D : ℝ) ^ 2) ^ k * Real.exp (-(c * (D : ℝ) ^ 2))) ≤ 1 := by
      have h3 : Filter.Tendsto (fun D : ℕ => (C : ℝ) * (((D : ℝ) ^ 2) ^ k *
          Real.exp (-(c * (D : ℝ) ^ 2)))) Filter.atTop (nhds ((C : ℝ) * 0)) :=
        Filter.Tendsto.const_mul _ htD
      simp only [mul_zero] at h3
      exact h3.eventually_le_const (by norm_num : (0:ℝ) < 1)
    have hmem : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        (C : ℝ) * (((D : ℝ) ^ 2) ^ k * Real.exp (-(c * (D : ℝ) ^ 2))) ≤ 1 := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      exact Filter.Eventually.mono (hge (N + 1) (Nat.succ_pos N)) fun D hD => hN D (by omega)
    refine hmem.mono fun D hD => ?_
    have hpos : (0:ℝ) < Real.exp (c * (D : ℝ) ^ 2) := Real.exp_pos _
    have h4 : (C : ℝ) * ((D : ℝ) ^ 2) ^ k ≤
        1 * Real.exp (c * (D : ℝ) ^ 2) := by
      have h5 := mul_le_mul_of_nonneg_right hD hpos.le
      rw [show (C : ℝ) * (((D : ℝ) ^ 2) ^ k * Real.exp (-(c * (D : ℝ) ^ 2))) *
          Real.exp (c * (D : ℝ) ^ 2) = (C : ℝ) * ((D : ℝ) ^ 2) ^ k by
        rw [show (C : ℝ) * (((D : ℝ) ^ 2) ^ k * Real.exp (-(c * (D : ℝ) ^ 2))) *
            Real.exp (c * (D : ℝ) ^ 2) = (C : ℝ) * ((D : ℝ) ^ 2) ^ k *
            (Real.exp (-(c * (D : ℝ) ^ 2)) * Real.exp (c * (D : ℝ) ^ 2)) by ring,
          ← Real.exp_add]
        simp] at h5
      exact h5
    simpa using h4
  have hbased : ∀ (X Y Z : Mold) (A : X.Mat Y) (B : Y.Mat Z),
      Budget.Based ⊤ (Budget.entries A) → Budget.Based ⊤ (Budget.entries B) →
      Budget.Based ⊤ (Budget.entries fun D => B D * A D) := by
    intro X Y Z A B hA hB
    obtain ⟨F, -, hevF⟩ := hA
    obtain ⟨G, -, hevG⟩ := hB
    refine ⟨F ⊔ G, le_top, ?_⟩
    filter_upwards [hevF, hevG] with D hD hG x hx
    obtain ⟨i, j, hij⟩ := hx
    rw [← hij]
    show (B D * A D) i j ∈ ↑(F ⊔ G)
    rw [Matrix.mul_apply]
    refine sum_mem fun k _ => mul_mem ?_ ?_
    · show B D i k ∈ (F ⊔ G).field
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_right (hG ⟨i, k, rfl⟩)
    · show A D k j ∈ (F ⊔ G).field
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_left (hD ⟨k, j, rfl⟩)
  have hpays : ∀ (X Y Z : Mold) (A : X.Mat Y) (B : Y.Mat Z) (d d' : Bill),
      Mold.Good ⊤ Y → Budget.Pays d (Budget.entries A) →
      Budget.Pays d' (Budget.entries B) →
      Budget.Pays (d + d') (Budget.entries fun D => B D * A D) := by
    intro X Y Z A B d d' hY hA hB ε hε
    obtain ⟨C, k, hcardY⟩ := hcard Y hY
    filter_upwards [hA (ε / 3) (by linarith), hB (ε / 3) (by linarith),
      hcardY, hexpbound C k (ε / 3) (by linarith), hge 1 one_pos]
      with D hAD hBD hcardD hexpD hD1
    obtain ⟨e, he0, hedeg, heCov⟩ := hAD
    obtain ⟨e', he0', he'deg, heCov'⟩ := hBD
    refine ⟨e + e' + (ε / 3) • Bill.atRP none, ?_, ?_, ?_⟩
    · intro r v
      rw [hplus, hplus, hsmul, Bill.atRP_apply]
      have h1 : (0:ℝ) ≤ e v := he0 v
      have h2 : (0:ℝ) ≤ e' v := he0' v
      show (0:ℝ) ≤ e v + e' v + ε / 3 * (if r = none then 1 else 0)
      split_ifs <;> linarith
    · rw [Bill.deg_add, Bill.deg_add, Bill.deg_smul, hdeg_atRP]
      linarith
    · intro x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      intro r v
      have hterm : ∀ k : Y.ix D, v.abs (B D i k * A D k j) ≤
          Real.exp ((Budget.dsq D • (d + d' + e + e')) v) := by
        intro k
        have hcov := hmul (Budget.dsq D • (d' + e')) (Budget.dsq D • (d + e))
          (B D i k) (A D k j) (heCov' _ ⟨i, k, rfl⟩) (heCov _ ⟨k, j, rfl⟩)
        have hbill : Budget.dsq D • (d' + e') + Budget.dsq D • (d + e) =
            Budget.dsq D • (d + d' + e + e') := by
          rw [← smul_add]
          congr 1
          abel
        rw [hbill] at hcov
        exact hcov v
      have hgoal : (Budget.dsq D • (d + d' + (e + e' + (ε / 3) • Bill.atRP none))) v =
          (Budget.dsq D • (d + d' + e + e')) v +
            (D : ℝ) ^ 2 * ((ε / 3) * (if r = none then 1 else 0)) := by
        rw [hsmul, hplus, hplus, hplus, hsmul, Bill.atRP_apply, hsmul, hplus,
          hplus, hplus]
        show (D : ℝ) ^ 2 * (d v + d' v + (e v + e' v + ε / 3 *
            (if r = none then 1 else 0))) =
          (D : ℝ) ^ 2 * (d v + d' v + e v + e' v) +
            (D : ℝ) ^ 2 * (ε / 3 * (if r = none then 1 else 0))
        ring
      rw [hgoal]
      show v.abs ((B D * A D) i j) ≤ _
      rw [Matrix.mul_apply]
      cases r with
      | none =>
          rw [if_pos rfl]
          have hsum : v.abs (∑ k : Y.ix D, B D i k * A D k j) ≤
              ∑ k : Y.ix D, v.abs (B D i k * A D k j) := by
            have hgen : ∀ s : Finset (Y.ix D),
                v.abs (∑ k ∈ s, B D i k * A D k j) ≤
                  ∑ k ∈ s, v.abs (B D i k * A D k j) := by
              intro s
              induction s using Finset.induction with
              | empty => simp [hzero v]
              | insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha]
                  exact le_trans (htri v _ _) (by linarith [ih])
            exact hgen Finset.univ
          refine le_trans hsum ?_
          have hcardR : (Fintype.card (Y.ix D) : ℝ) ≤
              Real.exp (ε / 3 * (D : ℝ) ^ 2) := by
            have h6 : (Nat.card (Y.ix D) : ℝ) ≤ (C : ℝ) * ((D : ℝ) ^ 2) ^ k := by
              have h7 := hcardD
              have h8 : ((Nat.card (Y.ix D) : ℕ) : ℝ) ≤
                  ((C * (D ^ 2) ^ k : ℕ) : ℝ) := by exact_mod_cast h7
              push_cast at h8
              exact h8
            rw [Nat.card_eq_fintype_card] at h6
            exact le_trans h6 hexpD
          calc ∑ k : Y.ix D, v.abs (B D i k * A D k j)
              ≤ ∑ _k : Y.ix D, Real.exp ((Budget.dsq D • (d + d' + e + e')) v) :=
                Finset.sum_le_sum fun k _ => hterm k
            _ = (Fintype.card (Y.ix D) : ℝ) *
                  Real.exp ((Budget.dsq D • (d + d' + e + e')) v) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ ≤ Real.exp (ε / 3 * (D : ℝ) ^ 2) *
                  Real.exp ((Budget.dsq D • (d + d' + e + e')) v) :=
                mul_le_mul_of_nonneg_right hcardR (Real.exp_pos _).le
            _ = Real.exp ((Budget.dsq D • (d + d' + e + e')) v +
                  (D : ℝ) ^ 2 * (ε / 3 * 1)) := by
                rw [← Real.exp_add]
                congr 1
                ring
      | some p =>
          rw [if_neg (by simp)]
          have hsum : v.abs (∑ k : Y.ix D, B D i k * A D k j) ≤
              Real.exp ((Budget.dsq D • (d + d' + e + e')) v) := by
            have hgen : ∀ s : Finset (Y.ix D),
                v.abs (∑ k ∈ s, B D i k * A D k j) ≤
                  Real.exp ((Budget.dsq D • (d + d' + e + e')) v) := by
              intro s
              induction s using Finset.induction with
              | empty =>
                  simp only [Finset.sum_empty]
                  rw [hzero v]
                  exact (Real.exp_pos _).le
              | insert a s ha ih =>
                  rw [Finset.sum_insert ha]
                  exact le_trans (hultra v _ _) (max_le (hterm a) ih)
            exact hgen Finset.univ
          refine le_trans hsum ?_
          simp
  refine ⟨hbased, hpays, fun X Y Z A B hA hB => ?_⟩
  obtain ⟨d, hd⟩ := hA.paid
  obtain ⟨d', hd'⟩ := hB.paid
  refine ⟨⟨hA.src, hB.tgt, hA.grade.trans hB.grade,
    hbased X Y Z A B hA.based hB.based, ?_, ?_⟩,
    ⟨d + d', hpays X Y Z A B d d' hA.tgt hd hd'⟩⟩
  · filter_upwards [hB.left] with D hD
    show Z.id D * (B D * A D) = B D * A D
    rw [← Matrix.mul_assoc, hD]
  · filter_upwards [hA.right] with D hD
    show (B D * A D) * X.id D = B D * A D
    rw [Matrix.mul_assoc, hD]
