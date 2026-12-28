import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetAddTranspose : ((∀ (X Y : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A B : X.Mat Y), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => A D + B D) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => Matrix.transpose (A D)) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => -A D)) ∧ (∀ (X Y : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A B : X.Mat Y) (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries A) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries B) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d ⊔ d') (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => A D + B D) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => Matrix.transpose (A D)) ∧ Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d (Conjectures.Bsd.RadcomMegaC07C08.Budget.entries fun D => -A D)) ∧ (∀ (X Y : Conjectures.Bsd.RadcomMegaC07C08.Mold) (A B : X.Mat Y), Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ A → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ B → Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ (fun D => A D + B D) ∧ Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ (fun D => -A D) ∧ ((∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, Matrix.transpose (X.id D) = X.id D ∧ Matrix.transpose (Y.id D) = Y.id D) → @Conjectures.Bsd.RadcomMegaC07C08.Mold.Mat.Global ⊤ Y X (fun D => Matrix.transpose (A D))))) := by
  have hplus : ∀ (d e : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (d + e) v = d v + e v := fun d e {r} v => rfl
  have hsmul : ∀ (c : ℝ) (d : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (c • d) v = c * d v := fun c d {r} v => rfl
  have hzero : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r), v.abs 0 = 0 := by
    intro r v
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, map_zero, norm_zero]
  have hnegabs : ∀ {r : SeedC03.RP} (v : SeedC03.Abs r) (x : SeedC03.KB),
      v.abs (-x) = v.abs x := by
    intro r v x
    obtain ⟨σ, hσ⟩ := v.isEmb
    rw [hσ, hσ, map_neg, norm_neg]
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
  have hmono : ∀ (b c : Bill) (x : SeedC03.KB),
      (∀ (r : SeedC03.RP) (v : SeedC03.Abs r), b v ≤ c v) →
      Budget.Covers b x → Budget.Covers c x := by
    intro b c x h hx r v
    exact le_trans (hx v) (Real.exp_le_exp.mpr (h r v))
  have hdeg_atRP : (Bill.atRP none).deg = 1 := by
    rw [Bill.deg, tsum_eq_single none]
    · exact Bill.localDeg_const (fun v => by rw [Bill.atRP_apply]; simp)
    · intro r hr
      exact Bill.localDeg_const (fun v => by rw [Bill.atRP_apply]; simp [hr])
  have hge : ∀ N : ℕ, 0 < N → {D : ℕ | N ≤ D} ∈ SeedEcTower.divFilter :=
    fun N hN => ⟨N, hN, fun D hD hdvd => Nat.le_of_dvd hD hdvd⟩
  have hexp2 : ∀ c : ℝ, 0 < c →
      ∀ᶠ (D : ℕ) in SeedEcTower.divFilter, (2 : ℝ) ≤ Real.exp (c * (D : ℝ) ^ 2) := by
    intro c hc
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / c)
    refine Filter.Eventually.mono (hge (N + 1) (Nat.succ_pos N)) fun D hD => ?_
    have hD1 : (N : ℝ) + 1 ≤ D := by exact_mod_cast hD
    have hsq : (D : ℝ) ≤ (D : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ D := by
        have hN1 : 1 ≤ N + 1 := Nat.succ_pos N
        exact_mod_cast le_trans hN1 hD
      nlinarith
    have hlt : Real.log 2 / c < (D : ℝ) ^ 2 := by linarith
    have hmul : Real.log 2 < c * (D : ℝ) ^ 2 := by
      rw [div_lt_iff₀ hc] at hlt
      linarith [hlt]
    calc (2 : ℝ) = Real.exp (Real.log 2) := by
          rw [Real.exp_log (by norm_num)]
      _ ≤ Real.exp (c * (D : ℝ) ^ 2) := Real.exp_le_exp.mpr hmul.le
  have hbased : ∀ (X Y : Mold) (A B : X.Mat Y),
      Budget.Based ⊤ (Budget.entries A) → Budget.Based ⊤ (Budget.entries B) →
      Budget.Based ⊤ (Budget.entries fun D => A D + B D) ∧
      Budget.Based ⊤ (Budget.entries fun D => Matrix.transpose (A D)) ∧
      Budget.Based ⊤ (Budget.entries fun D => -A D) := by
    intro X Y A B hA hB
    obtain ⟨F, -, hevF⟩ := hA
    obtain ⟨G, -, hevG⟩ := hB
    have hmemA : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        ∀ (i : Y.ix D) (j : X.ix D), A D i j ∈ ↑(F ⊔ G) := by
      filter_upwards [hevF] with D hD i j
      show A D i j ∈ (F ⊔ G).field
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_left (hD ⟨i, j, rfl⟩)
    have hmemB : ∀ᶠ (D : ℕ) in SeedEcTower.divFilter,
        ∀ (i : Y.ix D) (j : X.ix D), B D i j ∈ ↑(F ⊔ G) := by
      filter_upwards [hevG] with D hD i j
      show B D i j ∈ (F ⊔ G).field
      rw [NF.field_sup]
      exact SetLike.le_def.mp le_sup_right (hD ⟨i, j, rfl⟩)
    refine ⟨⟨F ⊔ G, le_top, ?_⟩, ⟨F, le_top, ?_⟩, ⟨F, le_top, ?_⟩⟩
    · filter_upwards [hmemA, hmemB] with D hDA hDB x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      show A D i j + B D i j ∈ ↑(F ⊔ G)
      rw [← sub_neg_eq_add]
      exact sub_mem (hDA i j) (neg_mem (hDB i j))
    · filter_upwards [hevF] with D hD x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      show Matrix.transpose (A D) i j ∈ ↑F
      rw [Matrix.transpose_apply]
      exact hD ⟨j, i, rfl⟩
    · filter_upwards [hevF] with D hD x hx
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      show (-A D) i j ∈ ↑F
      show -(A D i j) ∈ ↑F
      exact neg_mem (hD ⟨i, j, rfl⟩)
  have hpays : ∀ (X Y : Mold) (A B : X.Mat Y) (d d' : Bill),
      Budget.Pays d (Budget.entries A) → Budget.Pays d' (Budget.entries B) →
      Budget.Pays (d ⊔ d') (Budget.entries fun D => A D + B D) ∧
      Budget.Pays d (Budget.entries fun D => Matrix.transpose (A D)) ∧
      Budget.Pays d (Budget.entries fun D => -A D) := by
    intro X Y A B d d' hA hB
    refine ⟨?_, ?_, ?_⟩
    · intro ε hε
      filter_upwards [hA (ε / 3) (by linarith), hB (ε / 3) (by linarith),
        hexp2 (ε / 3) (by linarith)] with D hAD hBD hexpD
      obtain ⟨e, he0, hedeg, heCov⟩ := hAD
      obtain ⟨e', he0', he'deg, heCov'⟩ := hBD
      refine ⟨e + e' + (ε / 3) • Bill.atRP none, ?_, ?_, ?_⟩
      · intro r v
        rw [hplus, hplus, hsmul, Bill.atRP_apply]
        have h1 : (0 : ℝ) ≤ e v := he0 v
        have h2 : (0 : ℝ) ≤ e' v := he0' v
        show (0 : ℝ) ≤ e v + e' v + ε / 3 * (if r = none then 1 else 0)
        split_ifs <;> linarith
      · rw [Bill.deg_add, Bill.deg_add, Bill.deg_smul, hdeg_atRP]
        linarith
      · intro x hx
        obtain ⟨i, j, hij⟩ := hx
        rw [← hij]
        intro r v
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
        have htermA : v.abs (A D i j) ≤
            Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
          (hmono _ _ _ hleA (heCov _ ⟨i, j, rfl⟩)) v
        have htermB : v.abs (B D i j) ≤
            Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
          (hmono _ _ _ hleB (heCov' _ ⟨i, j, rfl⟩)) v
        have hgoal : (Budget.dsq D • (d ⊔ d' + (e + e' + (ε / 3) • Bill.atRP none))) v =
            (Budget.dsq D • (d ⊔ d' + (e + e'))) v +
              (D : ℝ) ^ 2 * ((ε / 3) * (if r = none then 1 else 0)) := by
          rw [hsmul, hplus, hplus, hsmul, Bill.atRP_apply, hsmul, hplus,
            hplus, hplus, Bill.sup_apply]
          show (D : ℝ) ^ 2 * (max (d v) (d' v) + (e v + e' v + ε / 3 *
              (if r = none then 1 else 0))) =
            (D : ℝ) ^ 2 * (max (d v) (d' v) + (e v + e' v)) +
              (D : ℝ) ^ 2 * (ε / 3 * (if r = none then 1 else 0))
          ring
        rw [hgoal]
        show v.abs (A D i j + B D i j) ≤ _
        cases r with
        | none =>
            rw [if_pos rfl]
            calc v.abs (A D i j + B D i j)
                ≤ v.abs (A D i j) + v.abs (B D i j) := htri v _ _
              _ ≤ Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) +
                    Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) := by
                  linarith [htermA, htermB]
              _ = 2 * Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) := by ring
              _ ≤ Real.exp (ε / 3 * (D : ℝ) ^ 2) *
                    Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
                  mul_le_mul_of_nonneg_right hexpD (Real.exp_pos _).le
              _ = Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v +
                    (D : ℝ) ^ 2 * (ε / 3 * 1)) := by
                  rw [← Real.exp_add]
                  congr 1
                  ring
        | some p =>
            rw [if_neg (by simp)]
            refine le_trans (hultra v _ _) ?_
            have hmax : max (v.abs (A D i j)) (v.abs (B D i j)) ≤
                Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
              max_le htermA htermB
            refine le_trans hmax ?_
            simp
    · intro ε hε
      filter_upwards [hA ε hε] with D hAD
      obtain ⟨e, he0, hedeg, heCov⟩ := hAD
      refine ⟨e, he0, hedeg, fun x hx => ?_⟩
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      show Budget.Covers (Budget.dsq D • (d + e)) (Matrix.transpose (A D) i j)
      rw [Matrix.transpose_apply]
      exact heCov _ ⟨j, i, rfl⟩
    · intro ε hε
      filter_upwards [hA ε hε] with D hAD
      obtain ⟨e, he0, hedeg, heCov⟩ := hAD
      refine ⟨e, he0, hedeg, fun x hx => ?_⟩
      obtain ⟨i, j, hij⟩ := hx
      rw [← hij]
      show Budget.Covers (Budget.dsq D • (d + e)) (-A D i j)
      show Budget.Covers (Budget.dsq D • (d + e)) (-(A D i j))
      intro r v
      rw [hnegabs v]
      exact (heCov _ ⟨i, j, rfl⟩) v
  have hsplit : ∀ {ι : Type} (s : Finset ι) (a b : ι → SeedC03.KB),
      (∑ k ∈ s, (a k + b k)) = (∑ k ∈ s, a k) + ∑ k ∈ s, b k :=
    fun s a b => Finset.sum_add_distrib
  refine ⟨hbased, hpays, fun X Y A B hA hB => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨d, hd⟩ := hA.paid
    obtain ⟨d', hd'⟩ := hB.paid
    refine ⟨⟨hA.src, hA.tgt, hA.grade, (hbased X Y A B hA.based hB.based).1, ?_, ?_⟩,
      ⟨d ⊔ d', (hpays X Y A B d d' hd hd').1⟩⟩
    · filter_upwards [hA.left, hB.left] with D hD1 hD2
      ext i j
      show (Y.id D * (A D + B D)) i j = (A D + B D) i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Y.ix D, Y.id D i k * (A D + B D) k j =
          Y.id D i k * A D k j + Y.id D i k * B D k j := fun k => by
        show Y.id D i k * (A D k j + B D k j) = _
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), hsplit]
      have e1 : (∑ k, Y.id D i k * A D k j) = A D i j :=
        congrArg (fun M => M i j) hD1
      have e2 : (∑ k, Y.id D i k * B D k j) = B D i j :=
        congrArg (fun M => M i j) hD2
      rw [e1, e2]
      show A D i j + B D i j = (A D + B D) i j
      rfl
    · filter_upwards [hA.right, hB.right] with D hD1 hD2
      ext i j
      show ((A D + B D) * X.id D) i j = (A D + B D) i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : X.ix D, (A D + B D) i k * X.id D k j =
          A D i k * X.id D k j + B D i k * X.id D k j := fun k => by
        show (A D i k + B D i k) * X.id D k j = _
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), hsplit]
      have e1 : (∑ k, A D i k * X.id D k j) = A D i j :=
        congrArg (fun M => M i j) hD1
      have e2 : (∑ k, B D i k * X.id D k j) = B D i j :=
        congrArg (fun M => M i j) hD2
      rw [e1, e2]
      show A D i j + B D i j = (A D + B D) i j
      rfl
  · obtain ⟨d, hd⟩ := hA.paid
    refine ⟨⟨hA.src, hA.tgt, hA.grade, (hbased X Y A B hA.based hB.based).2.2, ?_, ?_⟩,
      ⟨d, (hpays X Y A A d d hd hd).2.2⟩⟩
    · filter_upwards [hA.left] with D hD
      show Y.id D * (-A D) = -A D
      rw [Matrix.mul_neg, hD]
    · filter_upwards [hA.right] with D hD
      show (-A D) * X.id D = -A D
      rw [Matrix.neg_mul, hD]
  · intro hsym
    obtain ⟨d, hd⟩ := hA.paid
    refine ⟨⟨hA.tgt, hA.src, hA.grade.symm, (hbased X Y A B hA.based hB.based).2.1, ?_, ?_⟩,
      ⟨d, (hpays X Y A A d d hd hd).2.1⟩⟩
    · filter_upwards [hA.right, hsym] with D hD hsymD
      show X.id D * Matrix.transpose (A D) = Matrix.transpose (A D)
      have h : Matrix.transpose (A D * X.id D) = Matrix.transpose (A D) :=
        congrArg Matrix.transpose hD
      rw [Matrix.transpose_mul, hsymD.1] at h
      exact h
    · filter_upwards [hA.left, hsym] with D hD hsymD
      show Matrix.transpose (A D) * Y.id D = Matrix.transpose (A D)
      have h : Matrix.transpose (Y.id D * A D) = Matrix.transpose (A D) :=
        congrArg Matrix.transpose hD
      rw [Matrix.transpose_mul, hsymD.2] at h
      exact h
