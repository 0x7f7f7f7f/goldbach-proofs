import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

open scoped Quaternion
open Conjectures.Bsd Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open scoped Quaternion
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.RadcomC06Faithful
open scoped Quaternion
open Conjectures.Bsd.RadcomMegaC07C08 Conjectures.Bsd.RadcomMegaC07C08.CohExt
open scoped Quaternion
open Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem Conjectures.Bsd.W28JetPaysSupply : ((∀ (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)), (∀ (r : Conjectures.Bsd.SeedC03.RP) (v : Conjectures.Bsd.SeedC03.Abs r), d v ≤ d' v) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' s) ∧ (∀ (d : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s t : (ℕ → Set Conjectures.Bsd.SeedC03.KB)), (∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, s D ⊆ t D) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d t → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s) ∧ (∀ (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)), (∀ᶠ (D : ℕ) in Conjectures.Bsd.SeedEcTower.divFilter, ∀ x ∈ s D, ∀ (r : Conjectures.Bsd.SeedC03.RP) (v : Conjectures.Bsd.SeedC03.Abs r), v.abs x ≤ 1) → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays 0 s) ∧ (∀ (d e : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)), 0 ≤ e → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + e) s) ∧ (∀ (d : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)) (c : ℝ), 1 ≤ c → 0 ≤ d → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (c • d) s) ∧ (∀ (d : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)) (n : ℕ), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays ((n : ℝ) • d) (fun D => {y | ∃ x ∈ s D, x ^ n = y})) ∧ (∀ (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)) (n : ℕ), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun D => {y | ∃ x ∈ s D, x ^ n = y})) ∧ (∀ (d b : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s : (ℕ → Set Conjectures.Bsd.SeedC03.KB)) (x : Conjectures.Bsd.SeedC03.KB), 0 ≤ b → Conjectures.Bsd.RadcomMegaC07C08.Budget.Covers b x → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d + b) (fun D => {y | ∃ a ∈ s D, x * a = y})) ∧ (∀ (d d' : Conjectures.Bsd.RadcomMegaC07C08.Bill) (s t : (ℕ → Set Conjectures.Bsd.SeedC03.KB)), Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays d' t → Conjectures.Bsd.RadcomMegaC07C08.Budget.Pays (d ⊔ d') (fun D => {y | ∃ a ∈ s D, ∃ b ∈ t D, a + b = y})) ∧ (∀ (s t : (ℕ → Set Conjectures.Bsd.SeedC03.KB)), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ s → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ t → Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun D => {y | ∃ a ∈ s D, ∃ b ∈ t D, a + b = y})) ∧ (∀ (S : Finset Conjectures.Bsd.SeedC03.KB), Conjectures.Bsd.RadcomMegaC07C08.Budget.Based ⊤ (fun _ => ↑S))) := by
  have hplus : ∀ (d e : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (d + e) v = d v + e v := fun d e {r} v => rfl
  have hsmul : ∀ (c : ℝ) (d : Bill) {r : SeedC03.RP} (v : SeedC03.Abs r),
      (c • d) v = c * d v := fun c d {r} v => rfl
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
  have hdsq : ∀ D : ℕ, (0 : ℝ) ≤ Budget.dsq D := by
    intro D
    rw [Budget.dsq]
    positivity
  have hpays_mono : ∀ (d d' : Bill) (s : ℕ → Set SeedC03.KB),
      (∀ (r : SeedC03.RP) (v : SeedC03.Abs r), d v ≤ d' v) →
      Budget.Pays d s → Budget.Pays d' s := by
    intro d d' s hle hs ε hε
    filter_upwards [hs ε hε] with D hD
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    refine ⟨e, he0, hedeg, fun x hx => hmono _ _ _ (fun r v => ?_) (heCov x hx)⟩
    rw [hsmul, hsmul, hplus, hplus]
    exact mul_le_mul_of_nonneg_left (by linarith [hle r v]) (hdsq D)
  have hpays_subset : ∀ (d : Bill) (s t : ℕ → Set SeedC03.KB),
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, s D ⊆ t D) →
      Budget.Pays d t → Budget.Pays d s := by
    intro d s t hsub ht ε hε
    filter_upwards [ht ε hε, hsub] with D hD hsubD
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    exact ⟨e, he0, hedeg, fun x hx => heCov x (hsubD hx)⟩
  have hpays_unit : ∀ (s : ℕ → Set SeedC03.KB),
      (∀ᶠ (D : ℕ) in SeedEcTower.divFilter, ∀ x ∈ s D,
        ∀ (r : SeedC03.RP) (v : SeedC03.Abs r), v.abs x ≤ 1) →
      Budget.Pays 0 s := by
    intro s hs ε hε
    filter_upwards [hs] with D hD
    refine ⟨0, le_refl 0, by rw [Bill.deg_zero]; linarith, fun x hx r v => ?_⟩
    have h1 : v.abs x ≤ 1 := hD x hx r v
    have h2 : (Budget.dsq D • ((0 : Bill) + 0)) v = 0 := by
      rw [hsmul, hplus]
      simp
    rw [h2, Real.exp_zero]
    exact h1
  refine ⟨hpays_mono, hpays_subset, hpays_unit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d e s he hs
    exact hpays_mono d (d + e) s (fun r v => by
      rw [hplus]
      have h1 : (0 : ℝ) ≤ e v := he v
      linarith) hs
  · intro d s c hc hd hs
    exact hpays_mono d (c • d) s (fun r v => by
      rw [hsmul]
      have h1 : (0 : ℝ) ≤ d v := hd v
      nlinarith) hs
  · intro d s n hs
    cases n with
    | zero =>
        have h0 : ((0 : ℕ) : ℝ) • d = 0 := by simp
        rw [h0]
        refine hpays_unit _ (Filter.Eventually.of_forall fun D y hy r v => ?_)
        obtain ⟨x, -, hxy⟩ := hy
        rw [← hxy]
        simp only [pow_zero]
        obtain ⟨σ, hσ⟩ := v.isEmb
        rw [hσ, map_one, norm_one]
    | succ n =>
        intro ε hε
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        filter_upwards [hs (ε / ((n + 1 : ℕ) : ℝ)) (by positivity)] with D hD
        obtain ⟨e, he0, hedeg, heCov⟩ := hD
        refine ⟨((n + 1 : ℕ) : ℝ) • e, ?_, ?_, ?_⟩
        · intro r v
          rw [hsmul]
          have h1 : (0 : ℝ) ≤ e v := he0 v
          positivity
        · rw [Bill.deg_smul]
          have h2 : ((n + 1 : ℕ) : ℝ) * e.deg ≤
              ((n + 1 : ℕ) : ℝ) * (ε / ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hedeg (by positivity)
          rwa [mul_div_cancel₀ ε (ne_of_gt hn)] at h2
        · intro y hy
          obtain ⟨x, hx, hxy⟩ := hy
          rw [← hxy]
          intro r v
          have hcov := heCov x hx v
          have habs : v.abs (x ^ (n + 1)) = (v.abs x) ^ (n + 1) := by
            obtain ⟨σ, hσ⟩ := v.isEmb
            rw [hσ, hσ, map_pow, norm_pow]
          rw [habs]
          have hgoal : (Budget.dsq D • (((n + 1 : ℕ) : ℝ) • d +
              ((n + 1 : ℕ) : ℝ) • e)) v =
              ((n + 1 : ℕ) : ℝ) * (Budget.dsq D • (d + e)) v := by
            rw [hsmul, hplus, hsmul, hsmul, hsmul, hplus]
            push_cast
            ring
          rw [hgoal, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by
            obtain ⟨σ, hσ⟩ := v.isEmb
            rw [hσ]
            exact norm_nonneg _) hcov _
  · intro s n hs
    obtain ⟨F, -, hev⟩ := hs
    refine ⟨F, le_top, ?_⟩
    filter_upwards [hev] with D hD y hy
    obtain ⟨x, hx, hxy⟩ := hy
    rw [← hxy]
    show x ^ n ∈ F.field
    exact pow_mem (hD hx) n
  · intro d b s x hb hcov hs ε hε
    filter_upwards [hs ε hε, hge 1 one_pos] with D hD hD1
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    refine ⟨e, he0, hedeg, fun y hy => ?_⟩
    obtain ⟨a, ha, hay⟩ := hy
    rw [← hay]
    intro r v
    have hdsq1 : (1 : ℝ) ≤ Budget.dsq D := by
      rw [Budget.dsq]
      have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      nlinarith
    have hbv : (0 : ℝ) ≤ b v := hb v
    have hle : b v + (Budget.dsq D • (d + e)) v ≤
        (Budget.dsq D • (d + b + e)) v := by
      rw [hsmul, hplus, hsmul, hplus, hplus]
      nlinarith [mul_le_mul_of_nonneg_right hdsq1 hbv]
    calc v.abs (x * a) = v.abs x * v.abs a := by
          obtain ⟨σ, hσ⟩ := v.isEmb
          rw [hσ, hσ, hσ, map_mul, norm_mul]
      _ ≤ Real.exp (b v) * Real.exp ((Budget.dsq D • (d + e)) v) :=
          mul_le_mul (hcov v) (heCov a ha v) (by
            obtain ⟨σ, hσ⟩ := v.isEmb
            rw [hσ]
            exact norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (b v + (Budget.dsq D • (d + e)) v) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp ((Budget.dsq D • (d + b + e)) v) :=
          Real.exp_le_exp.mpr hle
  · intro d d' s t hs ht ε hε
    filter_upwards [hs (ε / 3) (by linarith), ht (ε / 3) (by linarith),
      hexp2 (ε / 3) (by linarith)] with D hD hD' hexpD
    obtain ⟨e, he0, hedeg, heCov⟩ := hD
    obtain ⟨e', he0', he'deg, heCov'⟩ := hD'
    refine ⟨e + e' + (ε / 3) • Bill.atRP none, ?_, ?_, ?_⟩
    · intro r v
      rw [hplus, hplus, hsmul, Bill.atRP_apply]
      have h1 : (0 : ℝ) ≤ e v := he0 v
      have h2 : (0 : ℝ) ≤ e' v := he0' v
      show (0 : ℝ) ≤ e v + e' v + ε / 3 * (if r = none then 1 else 0)
      split_ifs <;> linarith
    · rw [Bill.deg_add, Bill.deg_add, Bill.deg_smul, hdeg_atRP]
      linarith
    · intro y hy
      obtain ⟨a, ha, b, hb, hab⟩ := hy
      rw [← hab]
      intro r v
      have hleA : ∀ (r : SeedC03.RP) (v : SeedC03.Abs r),
          (Budget.dsq D • (d + e)) v ≤ (Budget.dsq D • (d ⊔ d' + (e + e'))) v := by
        intro r v
        rw [hsmul, hsmul, hplus, hplus, hplus, Bill.sup_apply]
        exact mul_le_mul_of_nonneg_left
          (by have h1 : (0 : ℝ) ≤ e' v := he0' v
              have h2 : d v ≤ max (d v) (d' v) := le_max_left _ _
              linarith) (hdsq D)
      have hleB : ∀ (r : SeedC03.RP) (v : SeedC03.Abs r),
          (Budget.dsq D • (d' + e')) v ≤ (Budget.dsq D • (d ⊔ d' + (e + e'))) v := by
        intro r v
        rw [hsmul, hsmul, hplus, hplus, hplus, Bill.sup_apply]
        exact mul_le_mul_of_nonneg_left
          (by have h1 : (0 : ℝ) ≤ e v := he0 v
              have h2 : d' v ≤ max (d v) (d' v) := le_max_right _ _
              linarith) (hdsq D)
      have htermA : v.abs a ≤
          Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
        (hmono _ _ _ hleA (heCov a ha)) v
      have htermB : v.abs b ≤
          Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
        (hmono _ _ _ hleB (heCov' b hb)) v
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
      cases r with
      | none =>
          rw [if_pos rfl]
          calc v.abs (a + b) ≤ v.abs a + v.abs b := htri v a b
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
          refine le_trans (hultra v a b) ?_
          have hmax : max (v.abs a) (v.abs b) ≤
              Real.exp ((Budget.dsq D • (d ⊔ d' + (e + e'))) v) :=
            max_le htermA htermB
          refine le_trans hmax ?_
          simp
  · intro s t hs ht
    obtain ⟨F, -, hevF⟩ := hs
    obtain ⟨G, -, hevG⟩ := ht
    refine ⟨F ⊔ G, le_top, ?_⟩
    filter_upwards [hevF, hevG] with D hDF hDG y hy
    obtain ⟨a, ha, b, hb, hab⟩ := hy
    rw [← hab]
    show a + b ∈ (F ⊔ G).field
    rw [NF.field_sup]
    exact add_mem (SetLike.le_def.mp le_sup_left (hDF ha))
      (SetLike.le_def.mp le_sup_right (hDG hb))
  · intro S
    refine ⟨NF.adjoin S.finite_toSet, le_top,
      Filter.Eventually.of_forall fun D x hx => ?_⟩
    show x ∈ (NF.adjoin S.finite_toSet).field
    exact IntermediateField.subset_adjoin ℚ (↑S : Set SeedC03.KB) hx
