import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MatrixCollision2
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling
import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling2

namespace TothPTL

open Classical
open MeasureTheory

noncomputable section

/-! ## Section 3: π-λ Path-Law Equality (`good_event_law_eq`) on `Fin r → ℚ → Lat d` -/

/-- General π-system of finite-coordinate cylinders generating `MeasurableSpace.pi` on `ι → κ → α`
for countable discrete `α`. -/
def pathCyl {ι κ α : Type*} (S : Finset (ι × κ)) (f : ι × κ → α) : Set (ι → κ → α) :=
  {g | ∀ p ∈ S, g p.1 p.2 = f p}

def pathCylFamily (ι κ α : Type*) : Set (Set (ι → κ → α)) :=
  {∅} ∪ Set.range (fun p : Finset (ι × κ) × (ι × κ → α) => pathCyl p.1 p.2)

lemma isPiSystem_pathCylFamily (ι κ α : Type*) : IsPiSystem (pathCylFamily ι κ α) := by
  rintro A hA B hB hne
  rcases hA with rfl | ⟨⟨S₁, f₁⟩, rfl⟩
  · simp at hne
  rcases hB with rfl | ⟨⟨S₂, f₂⟩, rfl⟩
  · simp at hne
  obtain ⟨g₀, hg₁, hg₂⟩ := hne
  right
  refine ⟨⟨S₁ ∪ S₂, fun p => if p ∈ S₁ then f₁ p else f₂ p⟩, ?_⟩
  ext g; simp only [pathCyl, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · intro h
    refine ⟨fun p hp => by simpa [hp] using h p (Or.inl hp), fun p hp => ?_⟩
    by_cases hp1 : p ∈ S₁
    · have hf : f₁ p = f₂ p := (hg₁ p hp1).symm.trans (hg₂ p hp)
      rw [← hf]; simpa [hp1] using h p (Or.inl hp1)
    · simpa [hp1] using h p (Or.inr hp)
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · simp only [hp, ↓reduceIte]; exact h1 p hp
    · by_cases hp1 : p ∈ S₁
      · simp only [hp1, ↓reduceIte]; exact h1 p hp1
      · simp only [hp1, ↓reduceIte]; exact h2 p hp

lemma generateFrom_pathCylFamily (ι κ α : Type*) [Countable α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] :
    (inferInstance : MeasurableSpace (ι → κ → α)) = MeasurableSpace.generateFrom (pathCylFamily ι κ α) := by
  apply le_antisymm
  · -- `MeasurableSpace.pi ≤ generateFrom (pathCylFamily)`
    refine iSup_le fun u => MeasurableSpace.comap_le_iff_le_map.mpr ?_
    refine iSup_le fun q => MeasurableSpace.comap_le_iff_le_map.mpr ?_
    intro A _
    change MeasurableSet[MeasurableSpace.generateFrom (pathCylFamily ι κ α)] {g : ι → κ → α | g u q ∈ A}
    have hUnion : {g : ι → κ → α | g u q ∈ A} = ⋃ a ∈ A, pathCyl {(u, q)} (fun _ => a) := by
      ext g; simp [pathCyl]
    rw [hUnion]
    refine MeasurableSet.biUnion (Set.to_countable A) fun a _ => ?_
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨({(u, q)}, fun _ => a), rfl⟩)
  · refine MeasurableSpace.generateFrom_le fun s hs => ?_
    rcases hs with rfl | ⟨⟨S, f⟩, rfl⟩
    · exact MeasurableSet.empty
    · dsimp only
      have heq : pathCyl S f = ⋂ p ∈ S, (fun g : ι → κ → α => g p.1 p.2) ⁻¹' {f p} := by
        ext g; simp [pathCyl]
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet S) fun p _ =>
        ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) MeasurableSet.of_discrete

lemma measurableSet_pathCyl {ι κ α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (S : Finset (ι × κ)) (f : ι × κ → α) : MeasurableSet (pathCyl S f) := by
  have heq : pathCyl S f = ⋂ p ∈ S, (fun g : ι → κ → α => g p.1 p.2) ⁻¹' {f p} := by
    ext g; simp [pathCyl]
  rw [heq]
  exact MeasurableSet.biInter (Finset.countable_toSet S) fun p _ =>
    ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) MeasurableSet.of_discrete

/-- **Exact path-law equality on the separation event `Good` (`good_event_law_eq`)**:
for every `d, r, β > 0`, `x : Xr d r` with pairwise `l1Dist ≥ 2`, and EVERY measurable
`E : Set (Fin r → ℚ → Lat d)`,
`(I.μ (Good_int I x.1 ∩ (pathX I x.1)⁻¹' E)).toReal = (νr (Good_rw R β x.1 ∩ (pathY R β x.1)⁻¹' E)).toReal`. -/
theorem good_event_law_eq {d r : ℕ} {β : ℝ} (hβ : 0 < β) (I : InterchangeData d β) (R : RWData d)
    (x : Xr d r) (hx_sep : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (x.1 u) (x.1 v))
    {E : Set (Fin r → ℚ → Lat d)} (hE : MeasurableSet E) :
    (I.μ (Good_int I x.1 ∩ (pathX I x.1) ⁻¹' E)).toReal =
      ((Measure.pi (fun _ : Fin r => R.ν)) (Good_rw R β x.1 ∩ (pathY R β x.1) ⁻¹' E)).toReal := by
  let νr := Measure.pi (fun _ : Fin r => R.ν)
  -- First prove exact equality restricted to `StayAll M` for every `M ≥ maxCoord x.1`!
  have hM_eq : ∀ M : ℕ, maxCoord x.1 ≤ M →
      (I.μ (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ (pathX I x.1) ⁻¹' E)).toReal =
      (νr (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ (pathY R β x.1) ⁻¹' E)).toReal := by
    intro M hM
    have hx_is : isSepBox M x := ⟨fun u => mem_boxLat_of_maxCoord_le hM u, hx_sep⟩
    let xS : Ssep d r M := ofXrSep M x hx_is
    have hxS_eq : (toXrSep xS).1 = x.1 := by dsimp only [xS]; rw [toXrSep_ofXrSep]
    let μM : Measure (Fin r → ℚ → Lat d) :=
      (I.μ.restrict (Good_int I x.1 ∩ StayAll_int I x.1 M)).map (pathX I x.1)
    let νM : Measure (Fin r → ℚ → Lat d) :=
      (νr.restrict (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M)).map (pathY R β x.1)
    have : IsFiniteMeasure μM := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure νM := Measure.isFiniteMeasure_map _ _
    -- Show `μM s = νM s` on every cylinder `s ∈ pathCylFamily`!
    have hcyl_eq : ∀ (S : Finset (Fin r × ℚ)) (f : Fin r × ℚ → Lat d),
        μM (pathCyl S f) = νM (pathCyl S f) := by
      intro S f
      have hcyl_meas : MeasurableSet (pathCyl S f) := measurableSet_pathCyl S f
      rw [Measure.map_apply (measurable_pathX I x.1) hcyl_meas,
        Measure.map_apply (measurable_pathY R β x.1) hcyl_meas,
        Measure.restrict_apply ((measurable_pathX I x.1) hcyl_meas),
        Measure.restrict_apply ((measurable_pathY R β x.1) hcyl_meas),
        Set.inter_comm _ (Good_int I x.1 ∩ StayAll_int I x.1 M),
        Set.inter_comm _ (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M)]
      -- Put all clamped times `{0, 1} ∪ clamp01 '' S.2` onto a common denominator `D₀`!
      let T : Finset ℚ := insert 0 (insert 1 (S.image (fun p => clamp01 p.2)))
      let D₀ : ℕ := ∏ q ∈ T, q.den
      have hD₀_pos : 0 < D₀ := Finset.prod_pos fun q _ => q.pos
      have hT_bounds : ∀ q ∈ T, 0 ≤ q ∧ q ≤ 1 := fun q hq => by
        simp only [T, Finset.mem_insert, Finset.mem_image] at hq
        rcases hq with rfl | rfl | ⟨p, _, rfl⟩
        · exact ⟨le_rfl, by norm_num⟩
        · exact ⟨by norm_num, le_rfl⟩
        · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
      let toNum : ℚ → ℕ := fun q => q.num.toNat * (D₀ / q.den)
      have htoNum_eq : ∀ q ∈ T, ((toNum q : ℚ) / (D₀ : ℚ)) = q := fun q hq => by
        have hq0 : 0 ≤ q := (hT_bounds q hq).1
        have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
        have hdvd : q.den ∣ D₀ := Finset.dvd_prod_of_mem (fun r => r.den) hq
        have hmul : (D₀ / q.den) * q.den = D₀ := Nat.div_mul_cancel hdvd
        have hD₀_ne : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀_pos.ne'
        have hqden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
        dsimp only [toNum]
        have hnum_q : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnum_nn
        rw [Nat.cast_mul, hnum_q, div_eq_iff hD₀_ne]
        have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
        conv_rhs => rw [hq_eq]
        have hmul_q : ((D₀ / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D₀ : ℚ) := by exact_mod_cast hmul
        rw [← hmul_q]; field_simp [hqden_ne]
      let Nset : Finset ℕ := T.image toNum
      have h0_mem : 0 ∈ Nset := Finset.mem_image.mpr ⟨0, Finset.mem_insert_self _ _, by simp [toNum]⟩
      have hD₀_mem : D₀ ∈ Nset := Finset.mem_image.mpr ⟨1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by simp [toNum]⟩
      have hN_le : ∀ n ∈ Nset, n ≤ D₀ := fun n hn => by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
        have h1 : ((toNum q : ℚ) / (D₀ : ℚ)) ≤ 1 := by rw [htoNum_eq q hq]; exact (hT_bounds q hq).2
        have h2 : (toNum q : ℚ) ≤ (D₀ : ℚ) := (div_le_one (Nat.cast_pos.mpr hD₀_pos)).mp h1
        exact_mod_cast h2
      have hN_pos : 0 < Nset.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
      let m : ℕ := Nset.card - 1
      have hcard_eq : Nset.card = m + 1 := by omega
      let emb := Nset.orderEmbOfFin hcard_eq
      let a : Fin (m + 1) → ℕ := fun j => emb j
      have ha_mono : Monotone a := emb.monotone
      have ha_mem : ∀ j, a j ∈ Nset := fun j => Finset.orderEmbOfFin_mem Nset hcard_eq j
      have ha0 : a 0 = 0 := by
        have hle1 : a 0 ≤ 0 := by
          obtain ⟨j, hj⟩ : ∃ j, emb j = 0 := by
            have := Finset.range_orderEmbOfFin Nset hcard_eq
            have h0' : (0 : ℕ) ∈ Set.range emb := by rw [this]; exact h0_mem
            exact h0'
          calc a 0 ≤ a j := ha_mono (Fin.zero_le j)
            _ = 0 := hj
        omega
      have halast : a (Fin.last m) = D₀ := by
        have hle1 : a (Fin.last m) ≤ D₀ := hN_le _ (ha_mem _)
        have hle2 : D₀ ≤ a (Fin.last m) := by
          have hD' : D₀ ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin Nset hcard_eq]; exact hD₀_mem
          obtain ⟨j, hj⟩ := hD'
          rw [← hj]; exact ha_mono (Fin.le_last j)
        omega
      -- Every `p ∈ S` corresponds to an index `idxOf p : Fin (m + 1)` with `a (idxOf p) / D₀ = clamp01 p.2`!
      have hidx_ex : ∀ p ∈ S, ∃ j : Fin (m + 1), ((a j : ℚ) / (D₀ : ℚ)) = clamp01 p.2 := fun p hp => by
        have hqT : clamp01 p.2 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
        have hnN : toNum (clamp01 p.2) ∈ Nset := Finset.mem_image.mpr ⟨clamp01 p.2, hqT, rfl⟩
        have hr : toNum (clamp01 p.2) ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin Nset hcard_eq]; exact hnN
        obtain ⟨j, hj⟩ := hr
        exact ⟨j, by change ((emb j : ℚ) / (D₀ : ℚ)) = clamp01 p.2; rw [hj]; exact htoNum_eq _ hqT⟩
      -- Partition over valid trajectories `w : Fin (m + 1) → Ssep d r M`!
      let Wgood : Finset (Fin (m + 1) → Ssep d r M) :=
        Finset.univ.filter fun w => w 0 = xS ∧
          ∀ p ∈ S, ∀ j : Fin (m + 1), ((a j : ℚ) / (D₀ : ℚ)) = clamp01 p.2 → (toXrSep (w j)).1 p.1 = f p
      -- Show BOTH sides equal `∑ w ∈ Wgood, ∏ j, Psep ...` (after `.toReal`, then lift back via `ENNReal.toReal_eq_toReal`)!
      have htoReal_eq :
          (I.μ (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ (pathX I x.1) ⁻¹' pathCyl S f)).toReal =
          (νr (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ (pathY R β x.1) ⁻¹' pathCyl S f)).toReal := by
        let cellX : (Fin (m + 1) → Ssep d r M) → Set I.Ω := fun w =>
          Good_int I x.1 ∩ StayAll_int I x.1 M ∩
            {ω | ∀ j : Fin (m + 1), ∀ u : Fin r, I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u) = (toXrSep (w j)).1 u}
        let cellY : (Fin (m + 1) → Ssep d r M) → Set (Fin r → R.Ξ) := fun w =>
          Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩
            {ξ | ∀ j : Fin (m + 1), ∀ u : Fin r, rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) = (toXrSep (w j)).1 u}
        have hpartX : I.μ (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ (pathX I x.1) ⁻¹' pathCyl S f) =
            I.μ (⋃ w ∈ Wgood, cellX w) := by
          refine measure_eq_of_ae_iff (PathOK_compl_null hβ.le I) fun ω hOK => ?_
          have hOK' : ω ∈ PathOK I := by simpa using hOK
          constructor
          · rintro ⟨⟨hg, hs⟩, hc⟩
            have hw_def : ∀ j : Fin (m + 1), ∃ s : Ssep d r M, ∀ u : Fin r,
                I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u) = (toXrSep s).1 u := fun j => by
              have hq0 : 0 ≤ (a j : ℚ) / (D₀ : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have hq1 : (a j : ℚ) / (D₀ : ℚ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hD₀_pos)).mpr (by exact_mod_cast hN_le _ (ha_mem j))
              have hq_cast : ((((a j : ℚ) / (D₀ : ℚ) : ℚ) : ℝ)) = ((a j : ℚ) : ℝ) / ((D₀ : ℚ) : ℝ) := Rat.cast_div _ _
              have hinj : Function.Injective (fun u : Fin r => I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u)) :=
                (I.π _ ω).injective.comp x.2
              let sXr : Xr d r := ⟨fun u => I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u), hinj⟩
              have hs_is : isSepBox M sXr :=
                ⟨fun u => by dsimp only [sXr]; rw [← hq_cast]; exact hs _ hq0 hq1 u,
                 fun u1 u2 hne => by dsimp only [sXr]; rw [← hq_cast]; exact hg _ hq0 hq1 u1 u2 hne⟩
              refine ⟨ofXrSep M sXr hs_is, fun u => by rw [toXrSep_ofXrSep]⟩
            let w : Fin (m + 1) → Ssep d r M := fun j => Classical.choose (hw_def j)
            have hw_spec : ∀ j u, I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u) = (toXrSep (w j)).1 u :=
              fun j => Classical.choose_spec (hw_def j)
            have hw0 : w 0 = xS := toXrSep_injective (by
              ext u i; rw [hxS_eq, ← hw_spec 0 u, ha0]; simp [π_zero_eq_self_of_PathOK I hOK'])
            have hw_mem : w ∈ Wgood := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, fun p hp j hj => by
              rw [← hw_spec j p.1, ← Rat.cast_div, hj]; exact hc p hp⟩
            exact Set.mem_iUnion₂.mpr ⟨w, hw_mem, ⟨hg, hs⟩, hw_spec⟩
          · intro hU
            obtain ⟨w, hw_mem, ⟨hg, hs⟩, hw_spec⟩ := Set.mem_iUnion₂.mp hU
            refine ⟨⟨hg, hs⟩, fun p hp => ?_⟩
            obtain ⟨j, hj⟩ := hidx_ex p hp
            change I.π ((clamp01 p.2 : ℝ) * β) ω (x.1 p.1) = f p
            have h1 := hw_spec j p.1
            rw [← Rat.cast_div, hj] at h1
            rw [h1]
            exact (Finset.mem_filter.mp hw_mem).2.2 p hp j hj
        have hpartY : Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ (pathY R β x.1) ⁻¹' pathCyl S f =
            ⋃ w ∈ Wgood, cellY w := by
          ext ξ; constructor
          · rintro ⟨⟨hg, hs⟩, hc⟩
            have hw_def : ∀ j : Fin (m + 1), ∃ s : Ssep d r M, ∀ u : Fin r,
                rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) = (toXrSep s).1 u := fun j => by
              have hq0 : 0 ≤ (a j : ℚ) / (D₀ : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              have hq1 : (a j : ℚ) / (D₀ : ℚ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hD₀_pos)).mpr (by exact_mod_cast hN_le _ (ha_mem j))
              have hq_cast : ((((a j : ℚ) / (D₀ : ℚ) : ℚ) : ℝ)) = ((a j : ℚ) : ℝ) / ((D₀ : ℚ) : ℝ) := Rat.cast_div _ _
              have hsep : ∀ u1 u2 : Fin r, u1 ≠ u2 →
                  2 ≤ l1Dist (rwPos R (x.1 u1) (ξ u1) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β)) (rwPos R (x.1 u2) (ξ u2) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β)) :=
                fun u1 u2 hne => by rw [← hq_cast]; exact hg _ hq0 hq1 u1 u2 hne
              have hinj : Function.Injective (fun u : Fin r => rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β)) := fun u1 u2 heq => by
                dsimp only at heq; by_contra hne; have h2 := hsep u1 u2 hne; rw [heq, l1Dist_self] at h2; omega
              let sXr : Xr d r := ⟨fun u => rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β), hinj⟩
              have hs_is : isSepBox M sXr :=
                ⟨fun u => by dsimp only [sXr]; rw [← hq_cast]; exact hs _ hq0 hq1 u, hsep⟩
              refine ⟨ofXrSep M sXr hs_is, fun u => by rw [toXrSep_ofXrSep]⟩
            let w : Fin (m + 1) → Ssep d r M := fun j => Classical.choose (hw_def j)
            have hw_spec : ∀ j u, rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) = (toXrSep (w j)).1 u :=
              fun j => Classical.choose_spec (hw_def j)
            have hw0 : w 0 = xS := toXrSep_injective (by
              ext u i; rw [hxS_eq, ← hw_spec 0 u, ha0]; simp [rwPos_zero])
            have hw_mem : w ∈ Wgood := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, fun p hp j hj => by
              rw [← hw_spec j p.1, ← Rat.cast_div, hj]; exact hc p hp⟩
            exact Set.mem_iUnion₂.mpr ⟨w, hw_mem, ⟨hg, hs⟩, hw_spec⟩
          · intro hU
            obtain ⟨w, hw_mem, ⟨hg, hs⟩, hw_spec⟩ := Set.mem_iUnion₂.mp hU
            refine ⟨⟨hg, hs⟩, fun p hp => ?_⟩
            obtain ⟨j, hj⟩ := hidx_ex p hp
            change rwPos R (x.1 p.1) (ξ p.1) ((clamp01 p.2 : ℝ) * β) = f p
            have h1 := hw_spec j p.1; rw [← Rat.cast_div, hj] at h1; rw [h1]
            exact (Finset.mem_filter.mp hw_mem).2.2 p hp j hj
        have hdisjX : (Wgood : Set (Fin (m + 1) → Ssep d r M)).PairwiseDisjoint cellX := by
          intro w1 _ w2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
          apply hne; funext j; apply toXrSep_injective; ext u i
          exact congrFun ((h1.2 j u).symm.trans (h2.2 j u)) i
        have hdisjY : (Wgood : Set (Fin (m + 1) → Ssep d r M)).PairwiseDisjoint cellY := by
          intro w1 _ w2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
          apply hne; funext j; apply toXrSep_injective; ext u i
          exact congrFun ((h1.2 j u).symm.trans (h2.2 j u)) i
        have hmeasX : ∀ w ∈ Wgood, MeasurableSet (cellX w) := fun w _ =>
          ((measurableSet_Good_int I x.1).inter (measurableSet_StayAll_int I x.1 M)).inter
            (by
              have heq : {ω | ∀ j : Fin (m + 1), ∀ u : Fin r,
                  I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u) = (toXrSep (w j)).1 u} =
                  ⋂ j : Fin (m + 1), ⋂ u : Fin r, (fun ω => I.π (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) ω (x.1 u)) ⁻¹' {(toXrSep (w j)).1 u} := by
                ext ω; simp
              rw [heq]
              exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun u =>
                I.hπ_meas _ _ MeasurableSet.of_discrete)
        have hmeasY : ∀ w ∈ Wgood, MeasurableSet (cellY w) := fun w _ =>
          ((measurableSet_Good_rw R β x.1).inter (measurableSet_StayAll_rw R β x.1 M)).inter
            (by
              have heq : {ξ : Fin r → R.Ξ | ∀ j : Fin (m + 1), ∀ u : Fin r,
                  rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β) = (toXrSep (w j)).1 u} =
                  ⋂ j : Fin (m + 1), ⋂ u : Fin r, (fun ξ : Fin r → R.Ξ => rwPos R (x.1 u) (ξ u) (((a j : ℚ) / (D₀ : ℚ) : ℝ) * β)) ⁻¹' {(toXrSep (w j)).1 u} := by
                ext ξ; simp
              rw [heq]
              exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun u =>
                ((measurable_rwPos R (x.1 u) _).comp (measurable_pi_apply u)) MeasurableSet.of_discrete)
        rw [hpartX, hpartY, measure_toReal_biUnion_finset hdisjX hmeasX, measure_toReal_biUnion_finset hdisjY hmeasY]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw0 : (toXrSep (w 0)).1 = x.1 := by rw [(Finset.mem_filter.mp hw).2.1, hxS_eq]
        dsimp only [cellX, cellY]
        rw [← hw0, interchange_good_stay_cyl_eq_Psep hβ I M hD₀_pos a ha_mono ha0 halast w,
          rw_good_stay_cyl_eq_Psep R hβ M hD₀_pos a ha_mono ha0 halast w]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp htoReal_eq
    have hmeas_eq : μM = νM := by
      refine MeasureTheory.ext_of_generate_finite (pathCylFamily (Fin r) ℚ (Lat d))
        (generateFrom_pathCylFamily (Fin r) ℚ (Lat d)) (isPiSystem_pathCylFamily (Fin r) ℚ (Lat d)) ?_ ?_
      · intro s hs
        rcases hs with rfl | ⟨⟨S, f⟩, rfl⟩
        · simp
        · exact hcyl_eq S f
      · have huniv : (Set.univ : Set (Fin r → ℚ → Lat d)) = pathCyl ∅ (fun _ => 0) := by ext g; simp [pathCyl]
        rw [huniv]; exact hcyl_eq ∅ (fun _ => 0)
    have hE_eq := congrArg (fun μ' : Measure (Fin r → ℚ → Lat d) => (μ' E).toReal) hmeas_eq
    dsimp only [μM, νM] at hE_eq
    rw [Measure.map_apply (measurable_pathX I x.1) hE, Measure.map_apply (measurable_pathY R β x.1) hE,
      Measure.restrict_apply ((measurable_pathX I x.1) hE), Measure.restrict_apply ((measurable_pathY R β x.1) hE),
      Set.inter_comm _ (Good_int I x.1 ∩ StayAll_int I x.1 M),
      Set.inter_comm _ (Good_rw R β x.1 ∩ StayAll_rw R β x.1 M)] at hE_eq
    exact hE_eq
  -- Let `M → ∞` using exponential box-exit bounds on BOTH sides!
  let M₀ : ℕ := maxCoord x.1
  let C_tot : ℝ := (4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) +
    (r : ℝ) * (4 * (d : ℝ) ^ 2 * β * Real.exp (2 * β))) * Real.exp (M₀ : ℝ)
  have hle0 : |(I.μ (Good_int I x.1 ∩ (pathX I x.1) ⁻¹' E)).toReal -
      (νr (Good_rw R β x.1 ∩ (pathY R β x.1) ⁻¹' E)).toReal| ≤ 0 := by
    refine le_of_le_add_exp_neg_eventually (Mmin := M₀) (B := 0) (C := C_tot) fun M hM => ?_
    have h1 := (abs_measure_toReal_sub_inter_le (Good_int I x.1 ∩ (pathX I x.1) ⁻¹' E) (StayAll_int I x.1 M)).trans
      (interchange_stay_compl_le hβ I x le_rfl hM)
    have h2 := (abs_measure_toReal_sub_inter_le (Good_rw R β x.1 ∩ (pathY R β x.1) ⁻¹' E) (StayAll_rw R β x.1 M)).trans
      (rw_stay_compl_le R hβ x.1 le_rfl hM)
    have hsetX : (Good_int I x.1 ∩ (pathX I x.1) ⁻¹' E) ∩ StayAll_int I x.1 M =
        Good_int I x.1 ∩ StayAll_int I x.1 M ∩ (pathX I x.1) ⁻¹' E := by ext ω; simp only [Set.mem_inter_iff]; tauto
    have hsetY : (Good_rw R β x.1 ∩ (pathY R β x.1) ⁻¹' E) ∩ StayAll_rw R β x.1 M =
        Good_rw R β x.1 ∩ StayAll_rw R β x.1 M ∩ (pathY R β x.1) ⁻¹' E := by ext ξ; simp only [Set.mem_inter_iff]; tauto
    rw [hsetX] at h1; rw [hsetY] at h2
    have heqM := hM_eq M hM
    have hexp : Real.exp (-((M : ℝ) - (M₀ : ℝ))) = Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp] at h1 h2
    have htri := abs_sub_le (I.μ (Good_int I x.1 ∩ (pathX I x.1) ⁻¹' E)).toReal
      (I.μ (Good_int I x.1 ∩ StayAll_int I x.1 M ∩ (pathX I x.1) ⁻¹' E)).toReal
      (νr (Good_rw R β x.1 ∩ (pathY R β x.1) ⁻¹' E)).toReal
    rw [heqM] at h1 htri
    dsimp only [νr] at h1 htri ⊢
    rw [abs_sub_comm] at h2
    have hC_eq : 4 * ((r * d : ℕ) : ℝ) ^ 2 * β * Real.exp (2 * β) * (Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ))) +
        (r : ℝ) * (4 * (d : ℝ) ^ 2 * β * Real.exp (2 * β) * (Real.exp (M₀ : ℝ) * Real.exp (-(M : ℝ)))) =
        0 + C_tot * Real.exp (-(M : ℝ)) := by dsimp only [C_tot]; ring
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-! ## Section 4: Multi-segment independent-increment stitching `rw_multi_segment_law` -/

/-- Exact `ℕ`-valued increment process on `[j β, (j + 1) β]` for `j : Fin L`. -/
def segN {d : ℕ} (R : RWData d) (β : ℝ) (L : ℕ) (ξ : R.Ξ) : Fin L × (Fin d × Bool) → ℚ → ℕ :=
  fun p q => R.N p.2 (((p.1.1 : ℝ) + (clamp01 q : ℝ)) * β) ξ - R.N p.2 ((p.1.1 : ℝ) * β) ξ

def indepN {d : ℕ} (R : RWData d) (β : ℝ) (L : ℕ) (ξ' : Fin L → R.Ξ) : Fin L × (Fin d × Bool) → ℚ → ℕ :=
  fun p q => R.N p.2 ((clamp01 q : ℝ) * β) (ξ' p.1)

lemma measurable_segN {d : ℕ} (R : RWData d) (β : ℝ) (L : ℕ) : Measurable (segN R β L) :=
  measurable_pi_iff.mpr fun p => measurable_pi_iff.mpr fun _q =>
    (R.hN_meas p.2 _).sub (R.hN_meas p.2 _)

lemma measurable_indepN {d : ℕ} (R : RWData d) (β : ℝ) (L : ℕ) : Measurable (indepN R β L) :=
  measurable_pi_iff.mpr fun p => measurable_pi_iff.mpr fun _q =>
    (R.hN_meas p.2 _).comp (measurable_pi_apply p.1)

/-- Law equality `(R.ν).map (segN R β L) = (Measure.pi (fun _ : Fin L => R.ν)).map (indepN R β L)`! -/
lemma segN_law_eq_indepN {d : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) (L : ℕ) :
    R.ν.map (segN R β L) = (Measure.pi (fun _ : Fin L => R.ν)).map (indepN R β L) := by
  let νL := Measure.pi (fun _ : Fin L => R.ν)
  let μ₁ := R.ν.map (segN R β L)
  let μ₂ := νL.map (indepN R β L)
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
  have hcyl : ∀ (S : Finset ((Fin L × (Fin d × Bool)) × ℚ)) (f : (Fin L × (Fin d × Bool)) × ℚ → ℕ),
      μ₁ (pathCyl S f) = μ₂ (pathCyl S f) := by
    intro S f
    have hcyl_meas : MeasurableSet (pathCyl S f) := measurableSet_pathCyl S f
    rw [Measure.map_apply (measurable_segN R β L) hcyl_meas,
      Measure.map_apply (measurable_indepN R β L) hcyl_meas]
    -- Collect clamped rational times in `[0, 1]` into sorted sequence `0 = q 0 < q 1 < ... < q m = 1`!
    let T : Finset ℚ := insert 0 (insert 1 (S.image (fun p => clamp01 p.2)))
    have h0T : (0 : ℚ) ∈ T := Finset.mem_insert_self _ _
    have h1T : (1 : ℚ) ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hT_bounds : ∀ q ∈ T, 0 ≤ q ∧ q ≤ 1 := fun q hq => by
      simp only [T, Finset.mem_insert, Finset.mem_image] at hq
      rcases hq with rfl | rfl | ⟨p, _, rfl⟩
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
      · exact ⟨clamp01_nonneg _, clamp01_le_one _⟩
    have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨0, h0T⟩
    let m : ℕ := T.card - 1
    have hcard_eq : T.card = m + 1 := by omega
    let emb := T.orderEmbOfFin hcard_eq
    let q : Fin (m + 1) → ℚ := fun i => emb i
    have hq_strict : StrictMono q := emb.strictMono
    have hq_mem : ∀ i, q i ∈ T := fun i => Finset.orderEmbOfFin_mem T hcard_eq i
    have hq0 : q 0 = 0 := by
      have hge := (hT_bounds _ (hq_mem 0)).1
      have hle : q 0 ≤ 0 := by
        have h0' : (0 : ℚ) ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin T hcard_eq]; exact h0T
        obtain ⟨j, hj⟩ := h0'; rw [← hj]; exact emb.monotone (Fin.zero_le j)
      exact le_antisymm hle hge
    have hqlast : q (Fin.last m) = 1 := by
      have hle := (hT_bounds _ (hq_mem (Fin.last m))).2
      have hge : 1 ≤ q (Fin.last m) := by
        have h1' : (1 : ℚ) ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin T hcard_eq]; exact h1T
        obtain ⟨j, hj⟩ := h1'; rw [← hj]; exact emb.monotone (Fin.le_last j)
      exact le_antisymm hle hge
    -- Notice: for EVERY fixed increment table `c : Fin L × (Fin d × Bool) × Fin m → ℕ`,
    -- `segN` and `indepN` assign the EXACT SAME probability to the increment cell!
    let Δseg (ξ : R.Ξ) (j : Fin L) (dir : Fin d × Bool) (a : Fin m) : ℕ :=
      R.N dir (((j.1 : ℝ) + (q a.succ : ℝ)) * β) ξ - R.N dir (((j.1 : ℝ) + (q a.castSucc : ℝ)) * β) ξ
    let Δind (ξ' : Fin L → R.Ξ) (j : Fin L) (dir : Fin d × Bool) (a : Fin m) : ℕ :=
      R.N dir ((q a.succ : ℝ) * β) (ξ' j) - R.N dir ((q a.castSucc : ℝ) * β) (ξ' j)
    let cumOf (c : Fin L × (Fin d × Bool) × Fin m → ℕ) (p : Fin L × (Fin d × Bool)) (i : Fin (m + 1)) : ℕ :=
      ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.1 < i.1), c (p.1, p.2, a)
    have hcum_seg : ∀ (ξ : R.Ξ) (p : Fin L × (Fin d × Bool)) (i : Fin (m + 1)),
        segN R β L ξ p (q i) = cumOf (fun t => Δseg ξ t.1 t.2.1 t.2.2) p i := by
      intro ξ p i
      rcases i with ⟨iv, hiv⟩
      induction iv with
      | zero =>
        change segN R β L ξ p (q 0) = _
        rw [hq0]; unfold segN; rw [clamp01_eq_self le_rfl (by norm_num)]
        simp [cumOf]
      | succ iv ih =>
        have hiv' : iv < m + 1 := by omega
        have hih := ih hiv'
        let a : Fin m := ⟨iv, by omega⟩
        have hflt : Finset.univ.filter (fun b : Fin m => b.1 < iv + 1) =
            insert a (Finset.univ.filter (fun b : Fin m => b.1 < iv)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
        have ha_not : a ∉ Finset.univ.filter (fun b : Fin m => b.1 < iv) := by simp [a]
        have hsum_eq : cumOf (fun t => Δseg ξ t.1 t.2.1 t.2.2) p ⟨iv + 1, hiv⟩ =
            Δseg ξ p.1 p.2 a + cumOf (fun t => Δseg ξ t.1 t.2.1 t.2.2) p ⟨iv, hiv'⟩ := by
          unfold cumOf; rw [hflt, Finset.sum_insert ha_not]
        rw [hsum_eq, ← hih]
        have hcl1 : clamp01 (q ⟨iv + 1, hiv⟩) = q ⟨iv + 1, hiv⟩ :=
          clamp01_eq_self (hT_bounds _ (hq_mem _)).1 (hT_bounds _ (hq_mem _)).2
        have hcl0 : clamp01 (q ⟨iv, hiv'⟩) = q ⟨iv, hiv'⟩ :=
          clamp01_eq_self (hT_bounds _ (hq_mem _)).1 (hT_bounds _ (hq_mem _)).2
        dsimp only [segN, Δseg]
        rw [hcl1, hcl0]
        have hle1 : (p.1.1 : ℝ) * β ≤ ((p.1.1 : ℝ) + (q a.castSucc : ℝ)) * β := by
          have hqnn : (0 : ℝ) ≤ (q a.castSucc : ℝ) := by exact_mod_cast (hT_bounds _ (hq_mem _)).1
          nlinarith
        have hle2 : ((p.1.1 : ℝ) + (q a.castSucc : ℝ)) * β ≤ ((p.1.1 : ℝ) + (q a.succ : ℝ)) * β := by
          have hql : (q a.castSucc : ℝ) ≤ (q a.succ : ℝ) := by exact_mod_cast (hq_strict (Fin.castSucc_lt_succ (i := a))).le
          nlinarith
        have hm1 : R.N p.2 ((p.1.1 : ℝ) * β) ξ ≤ R.N p.2 (((p.1.1 : ℝ) + (q a.castSucc : ℝ)) * β) ξ := R.hN_mono p.2 ξ hle1
        have hm2 : R.N p.2 (((p.1.1 : ℝ) + (q a.castSucc : ℝ)) * β) ξ ≤ R.N p.2 (((p.1.1 : ℝ) + (q a.succ : ℝ)) * β) ξ := R.hN_mono p.2 ξ hle2
        have hsucc : a.succ = ⟨iv + 1, hiv⟩ := rfl
        have hcast : a.castSucc = ⟨iv, hiv'⟩ := rfl
        rw [hcast] at hm1 hm2 ⊢
        rw [hsucc] at hm2 ⊢
        omega
    have hcum_ind : ∀ (ξ' : Fin L → R.Ξ) (p : Fin L × (Fin d × Bool)) (i : Fin (m + 1)),
        indepN R β L ξ' p (q i) = cumOf (fun t => Δind ξ' t.1 t.2.1 t.2.2) p i := by
      intro ξ' p i
      rcases i with ⟨iv, hiv⟩
      induction iv with
      | zero =>
        change indepN R β L ξ' p (q 0) = _
        rw [hq0]; unfold indepN; rw [clamp01_eq_self le_rfl (by norm_num)]
        simp [cumOf, R.hN0]
      | succ iv ih =>
        have hiv' : iv < m + 1 := by omega
        have hih := ih hiv'
        let a : Fin m := ⟨iv, by omega⟩
        have hflt : Finset.univ.filter (fun b : Fin m => b.1 < iv + 1) =
            insert a (Finset.univ.filter (fun b : Fin m => b.1 < iv)) := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, a]; omega
        have ha_not : a ∉ Finset.univ.filter (fun b : Fin m => b.1 < iv) := by simp [a]
        have hsum_eq : cumOf (fun t => Δind ξ' t.1 t.2.1 t.2.2) p ⟨iv + 1, hiv⟩ =
            Δind ξ' p.1 p.2 a + cumOf (fun t => Δind ξ' t.1 t.2.1 t.2.2) p ⟨iv, hiv'⟩ := by
          unfold cumOf; rw [hflt, Finset.sum_insert ha_not]
        rw [hsum_eq, ← hih]
        have hcl1 : clamp01 (q ⟨iv + 1, hiv⟩) = q ⟨iv + 1, hiv⟩ :=
          clamp01_eq_self (hT_bounds _ (hq_mem _)).1 (hT_bounds _ (hq_mem _)).2
        have hcl0 : clamp01 (q ⟨iv, hiv'⟩) = q ⟨iv, hiv'⟩ :=
          clamp01_eq_self (hT_bounds _ (hq_mem _)).1 (hT_bounds _ (hq_mem _)).2
        dsimp only [indepN, Δind]
        rw [hcl1, hcl0]
        have hle2 : (q a.castSucc : ℝ) * β ≤ (q a.succ : ℝ) * β :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (hq_strict (Fin.castSucc_lt_succ (i := a))).le) hβ.le
        have hm2 : R.N p.2 ((q a.castSucc : ℝ) * β) (ξ' p.1) ≤ R.N p.2 ((q a.succ : ℝ) * β) (ξ' p.1) :=
          R.hN_mono p.2 (ξ' p.1) hle2
        have hsucc : a.succ = ⟨iv + 1, hiv⟩ := rfl
        have hcast : a.castSucc = ⟨iv, hiv'⟩ := rfl
        rw [hsucc, hcast] at hm2 ⊢
        omega
    -- Exact cell probability equality for every `c : Fin L × (Fin d × Bool) × Fin m → ℕ`!
    have hcell_eq : ∀ c : Fin L × (Fin d × Bool) × Fin m → ℕ,
        R.ν {ξ | ∀ t, Δseg ξ t.1 t.2.1 t.2.2 = c t} =
        νL {ξ' | ∀ t, Δind ξ' t.1 t.2.1 t.2.2 = c t} := by
      intro c
      refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
      -- LHS via `R.hN_law` on `Fin L × (Fin d × Bool) × Fin m`!
      let Idx := Fin L × (Fin d × Bool) × Fin m
      let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
      let dirFn : Fin (Fintype.card Idx) → Fin d × Bool := fun i => (eIdx.symm i).2.1
      let aFn : Fin (Fintype.card Idx) → ℝ := fun i => (((eIdx.symm i).1.1 : ℝ) + (q (eIdx.symm i).2.2.castSucc : ℝ)) * β
      let bFn : Fin (Fintype.card Idx) → ℝ := fun i => (((eIdx.symm i).1.1 : ℝ) + (q (eIdx.symm i).2.2.succ : ℝ)) * β
      let kFn : Fin (Fintype.card Idx) → ℕ := fun i => c (eIdx.symm i)
      have hLset : {ξ | ∀ t : Idx, Δseg ξ t.1 t.2.1 t.2.2 = c t} =
          {ξ | ∀ i, R.N (dirFn i) (bFn i) ξ - R.N (dirFn i) (aFn i) ξ = kFn i} := by
        ext ξ; constructor
        · intro h i; exact h (eIdx.symm i)
        · intro h t; simpa [dirFn, aFn, bFn, kFn, Δseg] using h (eIdx t)
      have hLHS : (R.ν {ξ | ∀ t : Idx, Δseg ξ t.1 t.2.1 t.2.2 = c t}).toReal =
          ∏ t : Idx, Real.exp (-(((q t.2.2.succ : ℝ) - (q t.2.2.castSucc : ℝ)) * β)) *
            (((q t.2.2.succ : ℝ) - (q t.2.2.castSucc : ℝ)) * β) ^ (c t) / ((c t).factorial : ℝ) := by
        rw [hLset, R.hN_law _ dirFn aFn bFn kFn]
        · rw [← Equiv.prod_comp eIdx]
          refine Finset.prod_congr rfl fun t _ => ?_
          have hsub : bFn (eIdx t) - aFn (eIdx t) = ((q t.2.2.succ : ℝ) - (q t.2.2.castSucc : ℝ)) * β := by
            simp only [aFn, bFn, Equiv.symm_apply_apply]; ring
          rw [hsub]; simp [kFn]
        · intro i; dsimp only [aFn, bFn]
          have hq0' : (0 : ℝ) ≤ (q (eIdx.symm i).2.2.castSucc : ℝ) := by exact_mod_cast (hT_bounds _ (hq_mem _)).1
          have hqlt : (q (eIdx.symm i).2.2.castSucc : ℝ) < (q (eIdx.symm i).2.2.succ : ℝ) := by
            exact_mod_cast hq_strict Fin.castSucc_lt_succ
          exact ⟨by positivity, mul_lt_mul_of_pos_right (by linarith) hβ⟩
        · intro i j hij hdir
          have hne_pair : ((eIdx.symm i).1, (eIdx.symm i).2.2) ≠ ((eIdx.symm j).1, (eIdx.symm j).2.2) := fun h => by
            apply hij; apply eIdx.symm.injective
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            exact Prod.ext h1 (Prod.ext hdir h2)
          dsimp only [aFn, bFn]
          by_cases h1 : (eIdx.symm i).1 = (eIdx.symm j).1
          · have ha_ne : (eIdx.symm i).2.2 ≠ (eIdx.symm j).2.2 := fun h => hne_pair (Prod.ext h1 h)
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha_ne) with hlt | hgt
            · left; refine mul_le_mul_of_nonneg_right ?_ hβ.le
              rw [h1]; have : (eIdx.symm i).2.2.succ ≤ (eIdx.symm j).2.2.castSucc := by
                change (eIdx.symm i).2.2.1 + 1 ≤ (eIdx.symm j).2.2.1; omega
              have hqle : (q (eIdx.symm i).2.2.succ : ℝ) ≤ (q (eIdx.symm j).2.2.castSucc : ℝ) := by exact_mod_cast hq_strict.monotone this
              linarith
            · right; refine mul_le_mul_of_nonneg_right ?_ hβ.le
              rw [h1]; have : (eIdx.symm j).2.2.succ ≤ (eIdx.symm i).2.2.castSucc := by
                change (eIdx.symm j).2.2.1 + 1 ≤ (eIdx.symm i).2.2.1; omega
              have hqle : (q (eIdx.symm j).2.2.succ : ℝ) ≤ (q (eIdx.symm i).2.2.castSucc : ℝ) := by exact_mod_cast hq_strict.monotone this
              linarith
          · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h1) with hlt | hgt
            · left; refine mul_le_mul_of_nonneg_right ?_ hβ.le
              have h1' : (((eIdx.symm i).1.1 : ℝ) + 1) ≤ ((eIdx.symm j).1.1 : ℝ) := by
                exact_mod_cast (show (eIdx.symm i).1.1 + 1 ≤ (eIdx.symm j).1.1 by omega)
              have hq1 : (q (eIdx.symm i).2.2.succ : ℝ) ≤ 1 := by exact_mod_cast (hT_bounds _ (hq_mem _)).2
              have hq2 : (0 : ℝ) ≤ (q (eIdx.symm j).2.2.castSucc : ℝ) := by exact_mod_cast (hT_bounds _ (hq_mem _)).1
              linarith
            · right; refine mul_le_mul_of_nonneg_right ?_ hβ.le
              have h1' : (((eIdx.symm j).1.1 : ℝ) + 1) ≤ ((eIdx.symm i).1.1 : ℝ) := by
                exact_mod_cast (show (eIdx.symm j).1.1 + 1 ≤ (eIdx.symm i).1.1 by omega)
              have hq1 : (q (eIdx.symm j).2.2.succ : ℝ) ≤ 1 := by exact_mod_cast (hT_bounds _ (hq_mem _)).2
              have hq2 : (0 : ℝ) ≤ (q (eIdx.symm i).2.2.castSucc : ℝ) := by exact_mod_cast (hT_bounds _ (hq_mem _)).1
              linarith
      -- RHS via `Measure.pi_pi` + `R.hN_law` per coordinate `j : Fin L`!
      have hRset : {ξ' : Fin L → R.Ξ | ∀ t : Idx, Δind ξ' t.1 t.2.1 t.2.2 = c t} =
          Set.univ.pi fun j : Fin L => {ξ_j : R.Ξ | ∀ (dir : Fin d × Bool) (a : Fin m),
            R.N dir ((q a.succ : ℝ) * β) ξ_j - R.N dir ((q a.castSucc : ℝ) * β) ξ_j = c (j, dir, a)} := by
        ext ξ'; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, Δind]
        exact ⟨fun h j dir a => h (j, dir, a), fun h ⟨j, dir, a⟩ => h j dir a⟩
      have hRHS : (νL {ξ' | ∀ t : Idx, Δind ξ' t.1 t.2.1 t.2.2 = c t}).toReal =
          ∏ t : Idx, Real.exp (-(((q t.2.2.succ : ℝ) - (q t.2.2.castSucc : ℝ)) * β)) *
            (((q t.2.2.succ : ℝ) - (q t.2.2.castSucc : ℝ)) * β) ^ (c t) / ((c t).factorial : ℝ) := by
        rw [hRset, Measure.pi_pi, ENNReal.toReal_prod, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun j _ => ?_
        let Idx1 := (Fin d × Bool) × Fin m
        let e1 : Idx1 ≃ Fin (Fintype.card Idx1) := Fintype.equivFin Idx1
        let d1 : Fin (Fintype.card Idx1) → Fin d × Bool := fun i => (e1.symm i).1
        let a1 : Fin (Fintype.card Idx1) → ℝ := fun i => (q (e1.symm i).2.castSucc : ℝ) * β
        let b1 : Fin (Fintype.card Idx1) → ℝ := fun i => (q (e1.symm i).2.succ : ℝ) * β
        let k1 : Fin (Fintype.card Idx1) → ℕ := fun i => c (j, (e1.symm i).1, (e1.symm i).2)
        have hs1 : {ξ_j : R.Ξ | ∀ (dir : Fin d × Bool) (a : Fin m),
            R.N dir ((q a.succ : ℝ) * β) ξ_j - R.N dir ((q a.castSucc : ℝ) * β) ξ_j = c (j, dir, a)} =
            {ξ_j | ∀ i, R.N (d1 i) (b1 i) ξ_j - R.N (d1 i) (a1 i) ξ_j = k1 i} := by
          ext ξ_j; constructor
          · intro h i; exact h (e1.symm i).1 (e1.symm i).2
          · intro h dir a; simpa [d1, a1, b1, k1] using h (e1 (dir, a))
        rw [hs1, R.hN_law _ d1 a1 b1 k1]
        · rw [← Equiv.prod_comp e1]
          refine Finset.prod_congr rfl fun u _ => ?_
          have hsub : b1 (e1 u) - a1 (e1 u) = ((q u.2.succ : ℝ) - (q u.2.castSucc : ℝ)) * β := by
            simp only [a1, b1, Equiv.symm_apply_apply]; ring
          rw [hsub]; simp [k1]
        · intro i; dsimp only [a1, b1]
          have hq0' : (0 : ℝ) ≤ (q (e1.symm i).2.castSucc : ℝ) := by exact_mod_cast (hT_bounds _ (hq_mem _)).1
          have hqlt : (q (e1.symm i).2.castSucc : ℝ) < (q (e1.symm i).2.succ : ℝ) := by
            exact_mod_cast hq_strict Fin.castSucc_lt_succ
          exact ⟨by positivity, mul_lt_mul_of_pos_right hqlt hβ⟩
        · intro i1 i2 hne hdir
          have ha_ne : (e1.symm i1).2 ≠ (e1.symm i2).2 := fun h =>
            hne (e1.symm.injective (Prod.ext hdir h))
          dsimp only [a1, b1]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha_ne) with hlt | hgt
          · left; refine mul_le_mul_of_nonneg_right ?_ hβ.le
            have : (e1.symm i1).2.succ ≤ (e1.symm i2).2.castSucc := by
              change (e1.symm i1).2.1 + 1 ≤ (e1.symm i2).2.1; omega
            exact_mod_cast hq_strict.monotone this
          · right; refine mul_le_mul_of_nonneg_right ?_ hβ.le
            have : (e1.symm i2).2.succ ≤ (e1.symm i1).2.castSucc := by
              change (e1.symm i2).2.1 + 1 ≤ (e1.symm i1).2.1; omega
            exact_mod_cast hq_strict.monotone this
      rw [hLHS, hRHS]
    -- Partition BOTH preimages over countable `Cgood := {c | ∀ p ∈ S, ...}`!
    let Cgood : Set (Fin L × (Fin d × Bool) × Fin m → ℕ) :=
      {c | ∀ p ∈ S, ∀ i : Fin (m + 1), q i = clamp01 p.2 → cumOf c p.1 i = f p}
    have hidx_q : ∀ p ∈ S, ∃ i : Fin (m + 1), q i = clamp01 p.2 := fun p hp => by
      have hm : clamp01 p.2 ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hp, rfl⟩))
      have hr : clamp01 p.2 ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin T hcard_eq]; exact hm
      exact hr
    have hpart1 : (segN R β L) ⁻¹' pathCyl S f = ⋃ c ∈ Cgood, {ξ | ∀ t, Δseg ξ t.1 t.2.1 t.2.2 = c t} := by
      ext ξ; constructor
      · intro hξ
        let c : Fin L × (Fin d × Bool) × Fin m → ℕ := fun t => Δseg ξ t.1 t.2.1 t.2.2
        refine Set.mem_iUnion₂.mpr ⟨c, fun p hp i hi => ?_, fun _ => rfl⟩
        rw [← hcum_seg ξ p.1 i, hi]
        have := hξ p hp
        change segN R β L ξ p.1 p.2 = f p at this
        have hcl : segN R β L ξ p.1 (clamp01 p.2) = segN R β L ξ p.1 p.2 := by
          unfold segN; rw [clamp01_eq_self (clamp01_nonneg p.2) (clamp01_le_one p.2)]
        rw [hcl, this]
      · intro hU
        obtain ⟨c, hc_mem, hc⟩ := Set.mem_iUnion₂.mp hU
        intro p hp
        obtain ⟨i, hi⟩ := hidx_q p hp
        have hcl : segN R β L ξ p.1 p.2 = segN R β L ξ p.1 (clamp01 p.2) := by
          unfold segN; rw [clamp01_eq_self (clamp01_nonneg p.2) (clamp01_le_one p.2)]
        change segN R β L ξ p.1 p.2 = f p
        rw [hcl, ← hi, hcum_seg ξ p.1 i]
        have hceq : (fun t : Fin L × (Fin d × Bool) × Fin m => Δseg ξ t.1 t.2.1 t.2.2) = c := funext hc
        rw [hceq]; exact hc_mem p hp i hi
    have hpart2 : (indepN R β L) ⁻¹' pathCyl S f = ⋃ c ∈ Cgood, {ξ' | ∀ t, Δind ξ' t.1 t.2.1 t.2.2 = c t} := by
      ext ξ'; constructor
      · intro hξ
        let c : Fin L × (Fin d × Bool) × Fin m → ℕ := fun t => Δind ξ' t.1 t.2.1 t.2.2
        refine Set.mem_iUnion₂.mpr ⟨c, fun p hp i hi => ?_, fun _ => rfl⟩
        rw [← hcum_ind ξ' p.1 i, hi]
        have := hξ p hp
        change indepN R β L ξ' p.1 p.2 = f p at this
        have hcl : indepN R β L ξ' p.1 (clamp01 p.2) = indepN R β L ξ' p.1 p.2 := by
          unfold indepN; rw [clamp01_eq_self (clamp01_nonneg p.2) (clamp01_le_one p.2)]
        rw [hcl, this]
      · intro hU
        obtain ⟨c, hc_mem, hc⟩ := Set.mem_iUnion₂.mp hU
        intro p hp
        obtain ⟨i, hi⟩ := hidx_q p hp
        have hcl : indepN R β L ξ' p.1 p.2 = indepN R β L ξ' p.1 (clamp01 p.2) := by
          unfold indepN; rw [clamp01_eq_self (clamp01_nonneg p.2) (clamp01_le_one p.2)]
        change indepN R β L ξ' p.1 p.2 = f p
        rw [hcl, ← hi, hcum_ind ξ' p.1 i]
        have hceq : (fun t : Fin L × (Fin d × Bool) × Fin m => Δind ξ' t.1 t.2.1 t.2.2) = c := funext hc
        rw [hceq]; exact hc_mem p hp i hi
    have hdisj1 : Cgood.PairwiseDisjoint (fun c => {ξ | ∀ t, Δseg ξ t.1 t.2.1 t.2.2 = c t}) := by
      intro c1 _ c2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h1 h2
      apply hne; funext t; exact (h1 t).symm.trans (h2 t)
    have hdisj2 : Cgood.PairwiseDisjoint (fun c => {ξ' | ∀ t, Δind ξ' t.1 t.2.1 t.2.2 = c t}) := by
      intro c1 _ c2 _ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ' h1 h2
      apply hne; funext t; exact (h1 t).symm.trans (h2 t)
    have hmeas1 : ∀ c ∈ Cgood, MeasurableSet {ξ | ∀ t, Δseg ξ t.1 t.2.1 t.2.2 = c t} := fun c _ => by
      have heq : {ξ | ∀ t : Fin L × (Fin d × Bool) × Fin m, Δseg ξ t.1 t.2.1 t.2.2 = c t} =
          ⋂ t, (fun ξ => Δseg ξ t.1 t.2.1 t.2.2) ⁻¹' {c t} := by ext ξ; simp
      rw [heq]; exact MeasurableSet.iInter fun t => ((R.hN_meas t.2.1 _).sub (R.hN_meas t.2.1 _)) MeasurableSet.of_discrete
    have hmeas2 : ∀ c ∈ Cgood, MeasurableSet {ξ' | ∀ t, Δind ξ' t.1 t.2.1 t.2.2 = c t} := fun c _ => by
      have heq : {ξ' | ∀ t : Fin L × (Fin d × Bool) × Fin m, Δind ξ' t.1 t.2.1 t.2.2 = c t} =
          ⋂ t, (fun ξ' => Δind ξ' t.1 t.2.1 t.2.2) ⁻¹' {c t} := by ext ξ'; simp
      rw [heq]
      exact MeasurableSet.iInter fun t =>
        (((R.hN_meas t.2.1 _).comp (measurable_pi_apply t.1)).sub ((R.hN_meas t.2.1 _).comp (measurable_pi_apply t.1)))
          MeasurableSet.of_discrete
    rw [hpart1, hpart2, measure_biUnion (Set.to_countable Cgood) hdisj1 hmeas1,
      measure_biUnion (Set.to_countable Cgood) hdisj2 hmeas2]
    exact tsum_congr fun c => by simp_rw [hcell_eq c]
  refine MeasureTheory.ext_of_generate_finite (pathCylFamily (Fin L × (Fin d × Bool)) ℚ ℕ)
    (generateFrom_pathCylFamily _ _ _) (isPiSystem_pathCylFamily _ _ _) ?_ ?_
  · intro s hs; rcases hs with rfl | ⟨⟨S, f⟩, rfl⟩
    · simp
    · exact hcyl S f
  · have huniv : (Set.univ : Set (Fin L × (Fin d × Bool) → ℚ → ℕ)) = pathCyl ∅ (fun _ => 0) := by ext g; simp [pathCyl]
    rw [huniv]; exact hcyl ∅ (fun _ => 0)

/-- Cyclic successor `j ↦ (j + 1) mod L` on `Fin L`. -/
def cycNext {L : ℕ} (hL : 0 < L) (j : Fin L) : Fin L :=
  ⟨(j.1 + 1) % L, Nat.mod_lt _ hL⟩

/-- **Multi-segment independent-increment stitching law (`rw_multi_segment_law`)** for `recY`! -/
theorem rw_multi_segment_law {d : ℕ} (R : RWData d) {β : ℝ} (hβ : 0 < β) (k : ℕ) (x₀ : Lat d)
    {f : (ℕ × (ℚ → Lat d)) → ℝ} (hf_meas : Measurable f)
    (hf0 : ∀ a, 0 ≤ f a) (hf1 : ∀ a, f a ≤ 1) :
    (∫ ξ, (if rwPos R x₀ ξ (((k : ℝ) + 1) * β) = x₀
        then f (k + 1, fun u : ℚ => rwPos R x₀ ξ (min ((k + 1 : ℕ) : ℝ) (max 0 (u : ℝ)) * β))
        else 0) ∂R.ν) =
    ∑' z : {z : Fin (k + 1) → Lat d // z 0 = x₀},
      ∫ ξ' : Fin (k + 1) → R.Ξ,
        (if ∀ j : Fin (k + 1), rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext (Nat.succ_pos k) j)
         then f (stitch (k + 1) (Nat.succ_pos k) (pathY R β z.1 ξ'))
         else 0) ∂(Measure.pi (fun _ : Fin (k + 1) => R.ν)) := by
  let L : ℕ := k + 1
  have hL : 0 < L := Nat.succ_pos k
  let νL := Measure.pi (fun _ : Fin L => R.ν)
  -- Deterministic reconstruction of `recY` from `h : Fin L × (Fin d × Bool) → ℚ → ℕ`:
  let dispOf (h : Fin L × (Fin d × Bool) → ℚ → ℕ) (j : Fin L) (q : ℚ) : Lat d :=
    fun i => (h (j, (i, true)) q : ℤ) - (h (j, (i, false)) q : ℤ)
  let siteOf (h : Fin L × (Fin d × Bool) → ℚ → ℕ) (j : Fin L) : Lat d :=
    fun i => x₀ i + ∑ a ∈ Finset.univ.filter (fun a : Fin L => a.1 < j.1), dispOf h a 1 i
  let endOf (h : Fin L × (Fin d × Bool) → ℚ → ℕ) : Lat d :=
    fun i => x₀ i + ∑ a : Fin L, dispOf h a 1 i
  let pathOf (h : Fin L × (Fin d × Bool) → ℚ → ℕ) : Fin L → ℚ → Lat d :=
    fun j q i => siteOf h j i + dispOf h j q i
  let G (h : Fin L × (Fin d × Bool) → ℚ → ℕ) : ℝ :=
    if endOf h = x₀ then f (stitch L hL (pathOf h)) else 0
  have hdisp_meas : ∀ j q, Measurable (fun h => dispOf h j q) := fun j q =>
    measurable_pi_iff.mpr fun i =>
      (measurable_from_top.comp ((measurable_pi_apply q).comp (measurable_pi_apply (j, (i, true))))).sub
      (measurable_from_top.comp ((measurable_pi_apply q).comp (measurable_pi_apply (j, (i, false)))))
  have hsite_meas : ∀ j, Measurable (fun h => siteOf h j) := fun j =>
    measurable_pi_iff.mpr fun i => measurable_const.add
      (Finset.measurable_sum _ fun a _ => (measurable_pi_apply i).comp (hdisp_meas a 1))
  have hend_meas : Measurable endOf :=
    measurable_pi_iff.mpr fun i => measurable_const.add
      (Finset.measurable_sum _ fun a _ => (measurable_pi_apply i).comp (hdisp_meas a 1))
  have hpath_meas : Measurable pathOf :=
    measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun q => measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply i).comp (hsite_meas j)).add ((measurable_pi_apply i).comp (hdisp_meas j q))
  have hG_meas : Measurable G :=
    Measurable.ite (hend_meas (MeasurableSet.singleton x₀)) (hf_meas.comp ((measurable_stitch L hL).comp hpath_meas)) measurable_const
  -- Show `G (segN R β L ξ)` equals the LHS integrand!
  have hseg_eq : ∀ ξ : R.Ξ,
      G (segN R β L ξ) =
        if rwPos R x₀ ξ (((k : ℝ) + 1) * β) = x₀
        then f (k + 1, fun u : ℚ => rwPos R x₀ ξ (min ((k + 1 : ℕ) : ℝ) (max 0 (u : ℝ)) * β))
        else 0 := by
    intro ξ
    have htel_N : ∀ (dir : Fin d × Bool) (n : ℕ),
        (∑ a ∈ Finset.range n, ((R.N dir (((a + 1 : ℕ) : ℝ) * β) ξ - R.N dir ((a : ℝ) * β) ξ : ℕ) : ℤ)) =
        (R.N dir ((n : ℝ) * β) ξ : ℤ) := fun dir n => by
      induction n with
      | zero => simp [R.hN0]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hm : R.N dir ((n : ℝ) * β) ξ ≤ R.N dir (((n + 1 : ℕ) : ℝ) * β) ξ :=
          R.hN_mono dir ξ (mul_le_mul_of_nonneg_right (by push_cast; linarith) hβ.le)
        rw [Nat.cast_sub hm]; ring
    have hsite_seg : ∀ j : Fin L, siteOf (segN R β L ξ) j = rwPos R x₀ ξ ((j.1 : ℝ) * β) := fun j => by
      funext i; dsimp only [siteOf, dispOf, segN, rwPos]
      have hbij : (∑ a ∈ Finset.univ.filter (fun a : Fin L => a.1 < j.1),
          (((R.N (i, true) (((a.1 : ℝ) + (clamp01 1 : ℝ)) * β) ξ - R.N (i, true) ((a.1 : ℝ) * β) ξ : ℕ) : ℤ) -
          ((R.N (i, false) (((a.1 : ℝ) + (clamp01 1 : ℝ)) * β) ξ - R.N (i, false) ((a.1 : ℝ) * β) ξ : ℕ) : ℤ))) =
          (∑ a ∈ Finset.range j.1, ((R.N (i, true) (((a + 1 : ℕ) : ℝ) * β) ξ - R.N (i, true) ((a : ℝ) * β) ξ : ℕ) : ℤ)) -
          (∑ a ∈ Finset.range j.1, ((R.N (i, false) (((a + 1 : ℕ) : ℝ) * β) ξ - R.N (i, false) ((a : ℝ) * β) ξ : ℕ) : ℤ)) := by
        rw [Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_bij (fun a _ => a.1)
          (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun _ _ _ _ h' => Fin.ext h')
          (fun n hn => ⟨⟨n, lt_trans (Finset.mem_range.mp hn) j.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
          (fun a _ => by rw [clamp01_eq_self (by norm_num) le_rfl]; push_cast; rfl)
      rw [hbij, htel_N (i, true) j.1, htel_N (i, false) j.1]; ring
    have hend_seg : endOf (segN R β L ξ) = rwPos R x₀ ξ (((k : ℝ) + 1) * β) := by
      funext i; dsimp only [endOf, dispOf, segN, rwPos]
      have hbij : (∑ a : Fin L,
          (((R.N (i, true) (((a.1 : ℝ) + (clamp01 1 : ℝ)) * β) ξ - R.N (i, true) ((a.1 : ℝ) * β) ξ : ℕ) : ℤ) -
          ((R.N (i, false) (((a.1 : ℝ) + (clamp01 1 : ℝ)) * β) ξ - R.N (i, false) ((a.1 : ℝ) * β) ξ : ℕ) : ℤ))) =
          (∑ a ∈ Finset.range L, ((R.N (i, true) (((a + 1 : ℕ) : ℝ) * β) ξ - R.N (i, true) ((a : ℝ) * β) ξ : ℕ) : ℤ)) -
          (∑ a ∈ Finset.range L, ((R.N (i, false) (((a + 1 : ℕ) : ℝ) * β) ξ - R.N (i, false) ((a : ℝ) * β) ξ : ℕ) : ℤ)) := by
        rw [Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_bij (fun a _ => a.1)
          (fun a _ => Finset.mem_range.mpr a.2)
          (fun _ _ _ _ h' => Fin.ext h')
          (fun n hn => ⟨⟨n, Finset.mem_range.mp hn⟩, Finset.mem_univ _, rfl⟩)
          (fun a _ => by rw [clamp01_eq_self (by norm_num) le_rfl]; push_cast; rfl)
      rw [hbij, htel_N (i, true) L, htel_N (i, false) L]
      have hL_r : (L : ℝ) = (k : ℝ) + 1 := by dsimp only [L]; push_cast; rfl
      rw [hL_r]; ring
    have hpath_seg : ∀ (j : Fin L) (q : ℚ), pathOf (segN R β L ξ) j q =
        rwPos R x₀ ξ (((j.1 : ℝ) + (clamp01 q : ℝ)) * β) := fun j q => by
      funext i; dsimp only [pathOf]; rw [hsite_seg j]
      dsimp only [dispOf, segN, rwPos]
      have hqnn : (0 : ℝ) ≤ (clamp01 q : ℝ) := by exact_mod_cast clamp01_nonneg q
      have hle : (j.1 : ℝ) * β ≤ ((j.1 : ℝ) + (clamp01 q : ℝ)) * β := by nlinarith
      rw [Nat.cast_sub (R.hN_mono (i, true) ξ hle), Nat.cast_sub (R.hN_mono (i, false) ξ hle)]; ring
    have hstitch_seg : stitch L hL (pathOf (segN R β L ξ)) =
        (k + 1, fun u : ℚ => rwPos R x₀ ξ (min ((k + 1 : ℕ) : ℝ) (max 0 (u : ℝ)) * β)) := by
      refine Prod.ext rfl (funext fun u => ?_)
      dsimp only [stitch]
      split_ifs with hu0 huL hj
      · rw [hpath_seg, clamp01_eq_self le_rfl (by norm_num)]
        have hu0' : (u : ℝ) ≤ 0 := by exact_mod_cast hu0
        rw [max_eq_left hu0', min_eq_right (Nat.cast_nonneg _)]; simp
      · rw [hpath_seg, clamp01_eq_self (by norm_num) le_rfl]
        have huL' : ((k + 1 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast huL
        have hu0' : (0 : ℝ) ≤ (u : ℝ) := le_trans (Nat.cast_nonneg _) huL'
        rw [max_eq_right hu0', min_eq_left huL']
        congr 2; dsimp only [L]; push_cast; ring
      · rw [hpath_seg]
        have hu_pos : (0 : ℚ) < u := lt_of_not_ge hu0
        have hfl_le : (⌊u⌋₊ : ℚ) ≤ u := Nat.floor_le hu_pos.le
        have hfl_lt : u < (⌊u⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one u
        have hq0 : 0 ≤ u - (⌊u⌋₊ : ℚ) := sub_nonneg.mpr hfl_le
        have hq1 : u - (⌊u⌋₊ : ℚ) ≤ 1 := by linarith
        rw [clamp01_eq_self hq0 hq1]
        have hu0' : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos.le
        have huL' : (u : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast le_of_not_ge huL
        rw [max_eq_right hu0', min_eq_right huL']
        congr 2; push_cast; ring
      · exfalso
        have hu_pos : (0 : ℚ) < u := lt_of_not_ge hu0
        have hu_lt : u < (L : ℚ) := lt_of_not_ge huL
        exact hj ((Nat.floor_lt hu_pos.le).mpr hu_lt)
    dsimp only [G]; rw [hend_seg, hstitch_seg]
  -- Transfer integral from `R.ν` to `νL` via `segN_law_eq_indepN` + `integral_map`!
  have hG_int_map : Integrable G (R.ν.map (segN R β L)) := by
    have : IsFiniteMeasure (R.ν.map (segN R β L)) := Measure.isFiniteMeasure_map _ _
    refine Integrable.of_bound hG_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun h => ?_)
    dsimp only [G]; rw [Real.norm_eq_abs]; split_ifs
    · rw [abs_of_nonneg (hf0 _)]; exact hf1 _
    · simp
  have htransfer : (∫ ξ, G (segN R β L ξ) ∂R.ν) = ∫ ξ', G (indepN R β L ξ') ∂νL := by
    rw [← integral_map (measurable_segN R β L).aemeasurable hG_meas.aestronglyMeasurable,
      segN_law_eq_indepN R hβ L,
      integral_map (measurable_indepN R β L).aemeasurable hG_meas.aestronglyMeasurable]
  rw [← integral_congr_ae (Filter.Eventually.of_forall hseg_eq), htransfer]
  -- Now partition `νL` over the countable discrete trajectory `z : {z : Fin L → Lat d // z 0 = x₀}`!
  let Z := {z : Fin L → Lat d // z 0 = x₀}
  let cell (z : Z) : Set (Fin L → R.Ξ) :=
    {ξ' | ∀ j : Fin L, siteOf (indepN R β L ξ') j = z.1 j}
  have hcell_meas : ∀ z : Z, MeasurableSet (cell z) := fun z => by
    have heq : cell z = ⋂ j : Fin L, (fun ξ' => siteOf (indepN R β L ξ') j) ⁻¹' {z.1 j} := by ext ξ'; simp [cell]
    rw [heq]
    exact MeasurableSet.iInter fun j => ((hsite_meas j).comp (measurable_indepN R β L)) MeasurableSet.of_discrete
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := fun z1 z2 hne => by
    rw [Function.onFun, Set.disjoint_left]; intro ξ' h1 h2
    apply hne; apply Subtype.ext; funext j; exact (h1 j).symm.trans (h2 j)
  have hcell_union : (⋃ z : Z, cell z) = Set.univ := by
    ext ξ'; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have h0 : siteOf (indepN R β L ξ') 0 = x₀ := by
      funext i; simp [siteOf]
    exact ⟨⟨fun j => siteOf (indepN R β L ξ') j, h0⟩, fun _ => rfl⟩
  -- On `cell z`, `G (indepN R β L ξ')` equals the exact integrand for `z`!
  have hcell_eq_fn : ∀ (z : Z) (ξ' : Fin L → R.Ξ),
      (if ξ' ∈ cell z then G (indepN R β L ξ') else 0) =
      if ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)
      then f (stitch L hL (pathY R β z.1 ξ')) else 0 := by
    intro z ξ'
    have hdisp_rw : ∀ (j : Fin L) (q : ℚ) (y : Lat d),
        (fun i => y i + dispOf (indepN R β L ξ') j q i) = rwPos R y (ξ' j) ((clamp01 q : ℝ) * β) := fun j q y => by
      funext i; simp [dispOf, indepN, rwPos]; ring
    have hdisp1 : ∀ (j : Fin L) (y : Lat d),
        (fun i => y i + dispOf (indepN R β L ξ') j 1 i) = rwPos R y (ξ' j) β := fun j y => by
      have h := hdisp_rw j 1 y; rw [clamp01_eq_self (by norm_num) le_rfl] at h; simpa using h
    have hsite_step : ∀ (j : Fin L) (hlt : j.1 + 1 < L),
        siteOf (indepN R β L ξ') ⟨j.1 + 1, hlt⟩ = rwPos R (siteOf (indepN R β L ξ') j) (ξ' j) β := fun j hlt => by
      rw [← hdisp1 j]; funext i; dsimp only [siteOf]
      have hflt : Finset.univ.filter (fun a : Fin L => a.1 < j.1 + 1) =
          insert j (Finset.univ.filter (fun a : Fin L => a.1 < j.1)) := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
      have hj_not : j ∉ Finset.univ.filter (fun a : Fin L => a.1 < j.1) := by simp
      rw [hflt, Finset.sum_insert hj_not]; ring
    have hend_last : endOf (indepN R β L ξ') = rwPos R (siteOf (indepN R β L ξ') ⟨k, by omega⟩) (ξ' ⟨k, by omega⟩) β := by
      rw [← hdisp1 ⟨k, by omega⟩]; funext i; dsimp only [endOf, siteOf]
      have hflt : (Finset.univ : Finset (Fin L)) =
          insert ⟨k, by omega⟩ (Finset.univ.filter (fun a : Fin L => a.1 < k)) := by
        ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
        have ha : a.1 < k + 1 := a.2; omega
      have hk_not : (⟨k, by omega⟩ : Fin L) ∉ Finset.univ.filter (fun a : Fin L => a.1 < k) := by simp
      conv_lhs => rw [hflt, Finset.sum_insert hk_not]
      ring
    -- Equivalence `(ξ' ∈ cell z ∧ endOf (indepN ξ') = x₀) ↔ (∀ j, rwPos (z j) (ξ' j) β = z (cycNext j))`!
    have hiff_loop : (ξ' ∈ cell z ∧ endOf (indepN R β L ξ') = x₀) ↔
        (∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)) := by
      constructor
      · rintro ⟨hcell, hend⟩ j
        by_cases hj : j.1 + 1 < L
        · have hcyc : cycNext hL j = ⟨j.1 + 1, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
          rw [hcyc, ← hcell j, ← hcell ⟨j.1 + 1, hj⟩, hsite_step j hj]
        · have hjk : j = ⟨k, by omega⟩ := Fin.ext (by dsimp only; have hj2 : j.1 < k + 1 := j.2; dsimp only [L] at hj; omega)
          have hcyc : cycNext hL j = 0 := Fin.ext (by rw [hjk]; dsimp only [cycNext, L]; exact Nat.mod_self (k + 1))
          rw [hcyc, z.2, hjk, ← hcell ⟨k, by omega⟩, ← hend_last, hend]
      · intro hloop
        have hcell : ∀ j : Fin L, siteOf (indepN R β L ξ') j = z.1 j := fun j => by
          rcases j with ⟨jv, hjv⟩
          induction jv with
          | zero => change siteOf (indepN R β L ξ') 0 = z.1 0; rw [z.2]; funext i; simp [siteOf]
          | succ jv ih =>
            have hjv' : jv < L := by omega
            have hstep := hsite_step ⟨jv, hjv'⟩ hjv
            rw [hstep, ih hjv', hloop ⟨jv, hjv'⟩]
            exact congrArg z.1 (Fin.ext (Nat.mod_eq_of_lt hjv))
        refine ⟨hcell, ?_⟩
        rw [hend_last, hcell ⟨k, by omega⟩, hloop ⟨k, by omega⟩]
        have hcyc : cycNext hL ⟨k, by omega⟩ = 0 := Fin.ext (by dsimp only [cycNext, L]; exact Nat.mod_self (k + 1))
        rw [hcyc, z.2]
    by_cases hloop : ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)
    · have ⟨hc, he⟩ := hiff_loop.mpr hloop
      simp only [hc, G, he, hloop, forall_const, ↓reduceIte]
      have hpeq : pathOf (indepN R β L ξ') = pathY R β z.1 ξ' := by
        funext j q; dsimp only [pathOf, pathY]; rw [hc j]; exact hdisp_rw j q (z.1 j)
      rw [hpeq]
    · simp only [hloop, ↓reduceIte]
      by_cases hc : ξ' ∈ cell z
      · have hne : endOf (indepN R β L ξ') ≠ x₀ := fun he => hloop (hiff_loop.mp ⟨hc, he⟩)
        simp only [hc, G, hne, ↓reduceIte]
      · simp only [hc, ↓reduceIte]
  -- Integrate via countable disjoint `Set.indicator` decomposition (`integral_iUnion` / `lintegral_iUnion`)!
  have hG_nn : ∀ ξ', 0 ≤ G (indepN R β L ξ') := fun ξ' => by
    dsimp only [G]; split_ifs
    · exact hf0 _
    · exact le_rfl
  have hG_le1 : ∀ ξ', G (indepN R β L ξ') ≤ 1 := fun ξ' => by
    dsimp only [G]; split_ifs
    · exact hf1 _
    · norm_num
  have hG_int : Integrable (fun ξ' => G (indepN R β L ξ')) νL :=
    Integrable.of_bound (hG_meas.comp (measurable_indepN R β L)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ξ' => by rw [Real.norm_eq_abs, abs_of_nonneg (hG_nn ξ')]; exact hG_le1 ξ')
  -- Use `lintegral_iUnion` on `ENNReal.ofReal (G (indepN ξ'))` (zero summability headaches!)
  have hlhs_l : (∫ ξ', G (indepN R β L ξ') ∂νL) =
      (∫⁻ ξ', ENNReal.ofReal (G (indepN R β L ξ')) ∂νL).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG_nn)
      (hG_meas.comp (measurable_indepN R β L)).aestronglyMeasurable
  have hrhs_l : ∀ z : Z,
      (∫ ξ', (if ∀ j : Fin L, rwPos R (z.1 j) (ξ' j) β = z.1 (cycNext hL j)
        then f (stitch L hL (pathY R β z.1 ξ')) else 0) ∂νL) =
      (∫⁻ ξ' in cell z, ENNReal.ofReal (G (indepN R β L ξ')) ∂νL).toReal := fun z => by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ' => (hcell_eq_fn z ξ').symm)]
    have hind : (fun ξ' => if ξ' ∈ cell z then G (indepN R β L ξ') else 0) =
        (cell z).indicator (fun ξ' => G (indepN R β L ξ')) := by
      funext ξ'; simp [Set.indicator]
    rw [hind, integral_indicator (hcell_meas z)]
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG_nn)
      (hG_meas.comp (measurable_indepN R β L)).aestronglyMeasurable.restrict
  have hsum_l : (∫⁻ ξ', ENNReal.ofReal (G (indepN R β L ξ')) ∂νL) =
      ∑' z : Z, ∫⁻ ξ' in cell z, ENNReal.ofReal (G (indepN R β L ξ')) ∂νL := by
    rw [← setLIntegral_univ, ← hcell_union, lintegral_iUnion hcell_meas hcell_disj]
  have hfin_tot : (∫⁻ ξ', ENNReal.ofReal (G (indepN R β L ξ')) ∂νL) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (measure_ne_top νL Set.univ) ?_
    calc ∫⁻ ξ', ENNReal.ofReal (G (indepN R β L ξ')) ∂νL
        ≤ ∫⁻ _ξ', (1 : ENNReal) ∂νL := lintegral_mono fun ξ' => ENNReal.ofReal_le_one.mpr (hG_le1 ξ')
      _ = νL Set.univ := by simp
  have hfin_z : ∀ z : Z, (∫⁻ ξ' in cell z, ENNReal.ofReal (G (indepN R β L ξ')) ∂νL) ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top hfin_tot (setLIntegral_le_lintegral _ _)
  rw [hlhs_l, hsum_l, ENNReal.tsum_toReal_eq hfin_z]
  exact tsum_congr fun z => (hrhs_l z).symm

end
end TothPTL
