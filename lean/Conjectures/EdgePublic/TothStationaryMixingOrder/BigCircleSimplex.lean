import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothStationaryMixingOrder.KernelL1
import Conjectures.EdgePublic.TothStationaryMixingOrder.PermCycles
import Conjectures.EdgePublic.TothStationaryMixingOrder.StickCoupling
import Conjectures.EdgePublic.TothStationaryMixingOrder.SemigroupAndLower
import Conjectures.EdgePublic.TothStationaryMixingOrder.RewiringMartingale
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleGeom
import Conjectures.EdgePublic.TothStationaryMixingOrder.BigCircleMoments

open scoped BigOperators Topology ENNReal
open MeasureTheory Filter RefreshPath

noncomputable section

namespace TothMixing

/-! ### Section 7b: Big-circle exponential-simplex gap bound and final mixing upper bound -/

def GapGood (k : ℕ) (hk : 1 ≤ k) (R δ : ℝ) (u : Fin k → ℝ) : Prop :=
  u (Tuple.sort u ⟨0, hk⟩) ≤ δ ∧
  (∀ i : Fin k, ∀ hi : i.val + 1 < k, u (Tuple.sort u ⟨i.val + 1, hi⟩) - u (Tuple.sort u i) ≤ δ) ∧
  R - u (Tuple.sort u ⟨k - 1, by omega⟩) ≤ δ

instance (k : ℕ) (hk : 1 ≤ k) (R δ : ℝ) (u : Fin k → ℝ) : Decidable (GapGood k hk R δ u) := by
  unfold GapGood; infer_instance

lemma sort_linf_lip {k : ℕ} {u w : Fin k → ℝ} {ε : ℝ} (_hε : 0 ≤ ε)
    (h : ∀ i : Fin k, |u i - w i| ≤ ε) (i : Fin k) :
    |u (Tuple.sort u i) - w (Tuple.sort w i)| ≤ ε := by
  have hle : ∀ a b : Fin k → ℝ, (∀ j, a j ≤ b j + ε) → a (Tuple.sort a i) ≤ b (Tuple.sort b i) + ε := by
    intro a b hab
    by_contra hgt; push Not at hgt
    let S1 : Finset (Fin k) := (Finset.univ.filter fun r : Fin k => i.val ≤ r.val).image (Tuple.sort a)
    let S2 : Finset (Fin k) := (Finset.univ.filter fun r : Fin k => r.val ≤ i.val).image (Tuple.sort b)
    have hc1 : S1.card = k - i.val := by
      rw [Finset.card_image_of_injective _ (Tuple.sort a).injective]
      have : (Finset.univ.filter fun r : Fin k => i.val ≤ r.val).card = (Finset.Ico i.val k).card :=
        Finset.card_bij (fun r _ => r.val) (fun r hr => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩)
          (fun _ _ _ _ h' => Fin.ext h') (fun n hn => ⟨⟨n, (Finset.mem_Ico.mp hn).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hn).1⟩, rfl⟩)
      rw [this, Nat.card_Ico]
    have hc2 : S2.card = i.val + 1 := by
      rw [Finset.card_image_of_injective _ (Tuple.sort b).injective]
      have : (Finset.univ.filter fun r : Fin k => r.val ≤ i.val).card = (Finset.range (i.val + 1)).card :=
        Finset.card_bij (fun r _ => r.val) (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun _ _ _ _ h' => Fin.ext h') (fun n hn => ⟨⟨n, by have := Finset.mem_range.mp hn; have := i.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := Finset.mem_range.mp hn; omega⟩, rfl⟩)
      rw [this, Finset.card_range]
    have hne : (S1 ∩ S2).Nonempty := by
      rw [← Finset.card_pos]
      have hu := Finset.card_union_add_card_inter S1 S2
      have hule : (S1 ∪ S2).card ≤ k := (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have := i.isLt; omega
    obtain ⟨j, hj⟩ := hne
    obtain ⟨hj1, hj2⟩ := Finset.mem_inter.mp hj
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hj1
    obtain ⟨r2, hr2, heq⟩ := Finset.mem_image.mp hj2
    have h1 : a (Tuple.sort a i) ≤ a (Tuple.sort a r1) := Tuple.monotone_sort a (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr1).2)
    have h2 : b (Tuple.sort b r2) ≤ b (Tuple.sort b i) := Tuple.monotone_sort b (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hr2).2)
    rw [heq] at h2; linarith [hab (Tuple.sort a r1)]
  rw [abs_le]; constructor
  · linarith [hle w u fun j => by linarith [(abs_le.mp (h j)).1]]
  · linarith [hle u w fun j => by linarith [(abs_le.mp (h j)).2]]

lemma sort_perm_eq {k : ℕ} (u : Fin k → ℝ) (σ : G k) (i : Fin k) :
    (u ∘ σ) (Tuple.sort (u ∘ σ) i) = u (Tuple.sort u i) := by
  let l1 : List ℝ := List.ofFn (fun j => (u ∘ σ) (Tuple.sort (u ∘ σ) j))
  let l2 : List ℝ := List.ofFn (fun j => u (Tuple.sort u j))
  have hperm : l1.Perm l2 := by
    have hp1 : l1.Perm (List.ofFn (u ∘ σ)) := Equiv.Perm.ofFn_comp_perm (Tuple.sort (u ∘ σ)) (u ∘ σ)
    have hp2 : (List.ofFn (u ∘ σ)).Perm (List.ofFn u) := Equiv.Perm.ofFn_comp_perm σ u
    have hp3 : l2.Perm (List.ofFn u) := Equiv.Perm.ofFn_comp_perm (Tuple.sort u) u
    exact (hp1.trans hp2).trans hp3.symm
  have hpw1 : l1.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b _ _ hab => by
    simp only [l1, List.getElem_ofFn]; exact Tuple.monotone_sort (u ∘ σ) (Fin.mk_le_mk.mpr hab.le)
  have hpw2 : l2.Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b _ _ hab => by
    simp only [l2, List.getElem_ofFn]; exact Tuple.monotone_sort u (Fin.mk_le_mk.mpr hab.le)
  have heq := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
  have hi := congrArg (fun l : List ℝ => l[i.val]?) heq
  simpa [l1, l2, i.isLt] using hi

lemma GapGood_perm {k : ℕ} (hk : 1 ≤ k) (R δ : ℝ) (u : Fin k → ℝ) (σ : G k) :
    GapGood k hk R δ (u ∘ σ) ↔ GapGood k hk R δ u := by
  unfold GapGood; simp_rw [sort_perm_eq]

lemma continuous_sort_coord {k : ℕ} (i : Fin k) :
    Continuous (fun u : Fin k → ℝ => u (Tuple.sort u i)) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε, hε, fun w hw => ?_⟩
  rw [Real.dist_eq]
  have hbd : ∀ j : Fin k, |w j - u j| ≤ dist w u := fun j => by
    rw [← Real.dist_eq]; exact dist_le_pi_dist w u j
  exact (sort_linf_lip dist_nonneg hbd i).trans_lt hw

lemma measurableSet_GapGood {k : ℕ} (hk : 1 ≤ k) (R δ : ℝ) :
    MeasurableSet {u : Fin k → ℝ | GapGood k hk R δ u} := by
  have h1 : MeasurableSet {u : Fin k → ℝ | u (Tuple.sort u ⟨0, hk⟩) ≤ δ} :=
    (isClosed_le (continuous_sort_coord ⟨0, hk⟩) continuous_const).measurableSet
  have h2 : MeasurableSet {u : Fin k → ℝ | ∀ i : Fin k, ∀ hi : i.val + 1 < k,
      u (Tuple.sort u ⟨i.val + 1, hi⟩) - u (Tuple.sort u i) ≤ δ} := by
    have heq : {u : Fin k → ℝ | ∀ i : Fin k, ∀ hi : i.val + 1 < k,
          u (Tuple.sort u ⟨i.val + 1, hi⟩) - u (Tuple.sort u i) ≤ δ} =
        ⋂ i : Fin k, ⋂ hi : i.val + 1 < k,
          {u : Fin k → ℝ | u (Tuple.sort u ⟨i.val + 1, hi⟩) - u (Tuple.sort u i) ≤ δ} := by
      ext u; simp
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      (isClosed_le ((continuous_sort_coord ⟨i.val + 1, hi⟩).sub (continuous_sort_coord i))
        continuous_const).measurableSet
  have h3 : MeasurableSet {u : Fin k → ℝ | R - u (Tuple.sort u ⟨k - 1, by omega⟩) ≤ δ} :=
    (isClosed_le (continuous_const.sub (continuous_sort_coord ⟨k - 1, by omega⟩))
      continuous_const).measurableSet
  have htot : {u : Fin k → ℝ | GapGood k hk R δ u} =
      {u | u (Tuple.sort u ⟨0, hk⟩) ≤ δ} ∩
      ({u | ∀ i : Fin k, ∀ hi : i.val + 1 < k,
        u (Tuple.sort u ⟨i.val + 1, hi⟩) - u (Tuple.sort u i) ≤ δ} ∩
       {u | R - u (Tuple.sort u ⟨k - 1, by omega⟩) ≤ δ}) := by
    ext u; simp [GapGood]
  rw [htot]; exact h1.inter (h2.inter h3)

/-! ### Continuous circular gaps and discrete-to-continuous reduction -/

def circGaps {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then
    v (Tuple.sort v ⟨i.val + 1, h⟩) - v (Tuple.sort v i)
  else
    1 - v (Tuple.sort v ⟨k - 1, by omega⟩) + v (Tuple.sort v ⟨0, hk⟩)

lemma continuous_circGaps {k : ℕ} (hk : 1 ≤ k) : Continuous (circGaps hk) := by
  refine continuous_pi fun i => ?_
  unfold circGaps
  split_ifs with h
  · exact (continuous_sort_coord ⟨i.val + 1, h⟩).sub (continuous_sort_coord i)
  · exact (continuous_const.sub (continuous_sort_coord ⟨k - 1, by omega⟩)).add (continuous_sort_coord ⟨0, hk⟩)

lemma discrete_to_continuous_gap {k : ℕ} (hk2 : 2 ≤ k) {R δ : ℝ} (_hR : 0 < R) (hδ : 0 < δ) :
    let hk : 1 ≤ k := by omega
    ∀ᶠ N : ℕ in atTop, ∀ (hN : 0 < N),
      ((Fintype.card (Fin k ↪ Fin N) : ℝ)⁻¹) *
        ∑ y : Fin k ↪ Fin N,
          (if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
           then (1 : ℝ) else 0) ≤
      2 * ((unifN k) {v : Fin k → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧
        ¬GapGood k hk R (δ / 2) (fun i => min ((k : ℝ) * circGaps hk v i) R)}).toReal := by
  intro hk
  have hratio_tend : Tendsto (fun N : ℕ => ((N.descFactorial k : ℕ) : ℝ) / (N : ℝ) ^ k) atTop (𝓝 1) := by
    have hprod : ∀ N : ℕ, k ≤ N → ((N.descFactorial k : ℕ) : ℝ) / (N : ℝ) ^ k =
        ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) := fun N hNk => by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdesc' : ∀ m ≤ N, (N.descFactorial m : ℝ) = ∏ r ∈ Finset.range m, ((N : ℝ) - (r : ℝ)) := fun m => by
        induction m with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          rw [Nat.descFactorial_succ, Nat.cast_mul, Finset.prod_range_succ, mul_comm, ih (by omega),
            Nat.cast_sub (by omega)]
      rw [hdesc' k hNk, show (N : ℝ) ^ k = ∏ _r ∈ Finset.range k, (N : ℝ) by simp, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [sub_div, div_self hNpos.ne']
    have hlim : Tendsto (fun N : ℕ => ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ))) atTop (𝓝 1) := by
      have hprod_tend : ∀ s : Finset ℕ,
          Tendsto (fun N : ℕ => ∏ r ∈ s, (1 - (r : ℝ) / (N : ℝ))) atTop (𝓝 1) := fun s => by
        refine Finset.induction_on s (by simp) fun a s ha ih => ?_
        have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (a : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (a : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
        simpa [Finset.prod_insert ha] using h1.mul ih
      exact hprod_tend (Finset.range k)
    exact hlim.congr' ((Filter.eventually_ge_atTop k).mono fun N hN => (hprod N hN).symm)
  have hev_ratio : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ≤ ((N.descFactorial k : ℕ) : ℝ) / (N : ℝ) ^ k :=
    hratio_tend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (8 * (k : ℝ) / δ)
  filter_upwards [hev_ratio, Filter.eventually_ge_atTop (max N₀ k)] with N hrat hNge hN
  have hNk : k ≤ N := le_trans (le_max_right _ _) hNge
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h2kN : 2 * (k : ℝ) / (N : ℝ) ≤ δ / 4 := by
    have hgt : 8 * (k : ℝ) / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hNge))
    rw [div_le_div_iff₀ hNR (by norm_num)]
    have := (div_lt_iff₀ hδ).mp hgt; linarith
  -- Bucket set for each `y : Fin k ↪ Fin N`
  let B : (Fin k ↪ Fin N) → Set (Fin k → ℝ) := fun y =>
    Set.univ.pi fun i => Set.Ioo (((y i).val : ℝ) / (N : ℝ)) ((((y i).val + 1 : ℕ) : ℝ) / (N : ℝ))
  have hB_meas : ∀ y : Fin k ↪ Fin N, MeasurableSet (B y) := fun y =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB_vol : ∀ y : Fin k ↪ Fin N, unifN k (B y) = ENNReal.ofReal ((N : ℝ)⁻¹ ^ k) := fun y => by
    rw [unifN, Measure.pi_pi]
    have h1 : ∀ i : Fin k, unif1 (Set.Ioo (((y i).val : ℝ) / (N : ℝ)) ((((y i).val + 1 : ℕ) : ℝ) / (N : ℝ))) =
        ENNReal.ofReal ((N : ℝ)⁻¹) := fun i => by
      rw [unif1, Measure.restrict_apply measurableSet_Ioo]
      have hsub : Set.Ioo (((y i).val : ℝ) / (N : ℝ)) ((((y i).val + 1 : ℕ) : ℝ) / (N : ℝ)) ⊆ Set.Icc (0 : ℝ) 1 :=
        fun x ⟨h1, h2⟩ => ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hNR.le) h1.le,
          h2.le.trans ((div_le_one hNR).mpr (Nat.cast_le.mpr (y i).isLt))⟩
      rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
      congr 1; rw [← sub_div, Nat.cast_succ, add_sub_cancel_left, one_div]
    simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hNR.le)]
  have hB_disj : Pairwise fun y₁ y₂ : Fin k ↪ Fin N => Disjoint (B y₁) (B y₂) := by
    intro y₁ y₂ hne
    rw [Set.disjoint_left]
    intro v hv1 hv2
    apply hne; ext i
    have h1 := hv1 i (Set.mem_univ i); have h2 := hv2 i (Set.mem_univ i)
    have hlt1 : (y₁ i).val < (y₂ i).val + 1 :=
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hNR).mp (h1.1.trans h2.2))
    have hlt2 : (y₂ i).val < (y₁ i).val + 1 :=
      Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hNR).mp (h2.1.trans h1.2))
    omega
  -- If `y` fails `GapGood k hk R δ`, then every `v ∈ B y` fails `GapGood k hk R (δ / 2)` on `circGaps`!
  let BadY : Finset (Fin k ↪ Fin N) := Finset.univ.filter fun y =>
    ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
  let BadV : Set (Fin k → ℝ) := {v : Fin k → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧
    ¬GapGood k hk R (δ / 2) (fun i => min ((k : ℝ) * circGaps hk v i) R)}
  have hsub_bad : (⋃ y ∈ BadY, B y) ⊆ BadV := by
    intro v hv
    simp only [Set.mem_iUnion, exists_prop] at hv
    obtain ⟨y, hyBad, hvB⟩ := hv
    have hy_not : ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R) :=
      (Finset.mem_filter.mp hyBad).2
    have hv01 : ∀ i : Fin k, 0 < v i ∧ v i < 1 := fun i => by
      have hi := hvB i (Set.mem_univ i)
      exact ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hNR.le) hi.1,
        lt_of_lt_of_le hi.2 ((div_le_one hNR).mpr (Nat.cast_le.mpr (y i).isLt))⟩
    refine ⟨hv01, fun hgood => hy_not ?_⟩
    -- Compare `b' y ∘ Tuple.sort v` with `fun i => min (k * circGaps hk v i) R`
    let s : G k := Tuple.sort v
    have hy_strict : StrictMono (fun i : Fin k => (y (s i)).val) := by
      intro i₁ i₂ hlt
      have hv_le : v (s i₁) ≤ v (s i₂) := Tuple.monotone_sort v hlt.le
      have h1 := hvB (s i₁) (Set.mem_univ _); have h2 := hvB (s i₂) (Set.mem_univ _)
      have hle' : (y (s i₁)).val < (y (s i₂)).val + 1 :=
        Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right hNR).mp (lt_of_lt_of_le h1.1 (hv_le.trans h2.2.le)))
      have hne' : (y (s i₁)).val ≠ (y (s i₂)).val := fun h => hlt.ne (s.injective (y.injective (Fin.ext h)))
      dsimp only; omega
    have hret_eq : ∀ i : Fin k,
        retTime (gammaN N hN) y (s i) =
          if h : i.val + 1 < k then (y (s ⟨i.val + 1, h⟩)).val - (y (s i)).val
          else N - (y (s ⟨k - 1, by omega⟩)).val + (y (s ⟨0, hk⟩)).val := fun i => by
      split_ifs with hlt
      · let d := (y (s ⟨i.val + 1, hlt⟩)).val - (y (s i)).val
        have hd_def : d = (y (s ⟨i.val + 1, hlt⟩)).val - (y (s i)).val := rfl
        have h1_lt : (y (s i)).val < (y (s ⟨i.val + 1, hlt⟩)).val :=
          hy_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
        have hd_pos : 0 < d := by omega
        have hhit : (gammaN N hN ^ d) (y (s i)) = y (s ⟨i.val + 1, hlt⟩) := Fin.ext (by
          rw [gammaN_pow_apply hN]
          have h2 := (y (s ⟨i.val + 1, hlt⟩)).isLt
          have hadd : (y (s i)).val + d = (y (s ⟨i.val + 1, hlt⟩)).val := by omega
          rw [hadd, Nat.mod_eq_of_lt h2])
        refine le_antisymm (Nat.find_min' _ ⟨hd_pos, s ⟨i.val + 1, hlt⟩, hhit.symm⟩) ?_
        by_contra hlt'; push Not at hlt'
        obtain ⟨j, hj⟩ := retTime_mem_range (gammaN N hN) y (s i)
        let r := s⁻¹ j
        have hr : y (s r) = (gammaN N hN ^ retTime (gammaN N hN) y (s i)) (y (s i)) := by simpa [r] using hj
        have hr_val : (y (s r)).val = (y (s i)).val + retTime (gammaN N hN) y (s i) := by
          have := congrArg Fin.val hr; rw [gammaN_pow_apply hN] at this
          have h2 := (y (s ⟨i.val + 1, hlt⟩)).isLt
          have hltN : (y (s i)).val + retTime (gammaN N hN) y (s i) < N := by omega
          rwa [Nat.mod_eq_of_lt hltN] at this
        have hpos := retTime_pos (gammaN N hN) y (s i)
        have hlt1 : (y (s i)).val < (y (s r)).val := by omega
        have hlt2 : (y (s r)).val < (y (s ⟨i.val + 1, hlt⟩)).val := by omega
        have hi_lt_r : i < r := hy_strict.lt_iff_lt.mp hlt1
        have hr_lt_i1 : r < ⟨i.val + 1, hlt⟩ := hy_strict.lt_iff_lt.mp hlt2
        have : i.val < r.val := hi_lt_r; have : r.val < i.val + 1 := hr_lt_i1; omega
      · have hk1 : k - 1 < k := by omega
        have hi_last : i = ⟨k - 1, hk1⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
        conv_lhs => rw [hi_last]
        let d := N - (y (s ⟨k - 1, hk1⟩)).val + (y (s ⟨0, hk⟩)).val
        have hd_def : d = N - (y (s ⟨k - 1, hk1⟩)).val + (y (s ⟨0, hk⟩)).val := rfl
        have hd_pos : 0 < d := by have := (y (s ⟨k - 1, hk1⟩)).isLt; omega
        have hhit : (gammaN N hN ^ d) (y (s ⟨k - 1, hk1⟩)) = y (s ⟨0, hk⟩) := Fin.ext (by
          rw [gammaN_pow_apply hN]
          have h1 := (y (s ⟨k - 1, hk1⟩)).isLt; have h2 := (y (s ⟨0, hk⟩)).isLt
          have hadd : (y (s ⟨k - 1, hk1⟩)).val + d = (y (s ⟨0, hk⟩)).val + N := by omega
          rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt h2])
        refine le_antisymm (Nat.find_min' _ ⟨hd_pos, s ⟨0, hk⟩, hhit.symm⟩) ?_
        by_contra hlt'; push Not at hlt'
        obtain ⟨j, hj⟩ := retTime_mem_range (gammaN N hN) y (s ⟨k - 1, hk1⟩)
        let r := s⁻¹ j
        have hr : y (s r) = (gammaN N hN ^ retTime (gammaN N hN) y (s ⟨k - 1, hk1⟩)) (y (s ⟨k - 1, hk1⟩)) := by
          simpa [r] using hj
        have hpos := retTime_pos (gammaN N hN) y (s ⟨k - 1, hk1⟩)
        have hval := congrArg Fin.val hr; rw [gammaN_pow_apply hN] at hval
        by_cases hwrap : (y (s ⟨k - 1, hk1⟩)).val + retTime (gammaN N hN) y (s ⟨k - 1, hk1⟩) < N
        · rw [Nat.mod_eq_of_lt hwrap] at hval
          have hgt : (y (s ⟨k - 1, hk1⟩)).val < (y (s r)).val := by omega
          have hr_gt : (⟨k - 1, hk1⟩ : Fin k) < r := hy_strict.lt_iff_lt.mp hgt
          have : k - 1 < r.val := hr_gt; have := r.isLt; omega
        · push Not at hwrap
          have hlt2 : (y (s ⟨k - 1, hk1⟩)).val + retTime (gammaN N hN) y (s ⟨k - 1, hk1⟩) - N < (y (s ⟨0, hk⟩)).val := by
            omega
          have hltN : (y (s ⟨k - 1, hk1⟩)).val + retTime (gammaN N hN) y (s ⟨k - 1, hk1⟩) - N < N :=
            lt_trans hlt2 (y (s ⟨0, hk⟩)).isLt
          have hadd2 : (y (s ⟨k - 1, hk1⟩)).val + retTime (gammaN N hN) y (s ⟨k - 1, hk1⟩) =
              ((y (s ⟨k - 1, hk1⟩)).val + retTime (gammaN N hN) y (s ⟨k - 1, hk1⟩) - N) + N := by omega
          rw [hadd2, Nat.add_mod_right, Nat.mod_eq_of_lt hltN] at hval
          have hlt0 : (y (s r)).val < (y (s ⟨0, hk⟩)).val := by omega
          have hr_lt : r < ⟨0, hk⟩ := hy_strict.lt_iff_lt.mp hlt0
          have : r.val < 0 := hr_lt; omega
    -- Bound pointwise difference `|min (k * retTime(s i) / N) R - min (k * circGaps v i) R| ≤ 2 * k / N ≤ δ / 4`
    let u₁ : Fin k → ℝ := fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y (s i) : ℝ) / (N : ℝ))) R
    let u₂ : Fin k → ℝ := fun i => min ((k : ℝ) * circGaps hk v i) R
    have hdiff : ∀ i : Fin k, |u₁ i - u₂ i| ≤ δ / 4 := fun i => by
      have hmin_lip : ∀ a b : ℝ, |min a R - min b R| ≤ |a - b| := fun a b => by
        rcases le_total a R with ha | ha <;> rcases le_total b R with hb | hb
        · simp [min_eq_left ha, min_eq_left hb]
        · rw [min_eq_left ha, min_eq_right hb, abs_le]
          constructor <;> linarith [le_abs_self (b - a), abs_sub_comm a b]
        · rw [min_eq_right ha, min_eq_left hb, abs_le]
          constructor <;> linarith [le_abs_self (a - b)]
        · simp [min_eq_right ha, min_eq_right hb]
      refine (hmin_lip _ _).trans ?_
      rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
      have hy_err : ∀ j : Fin k, |((y j).val : ℝ) / (N : ℝ) - v j| ≤ 1 / (N : ℝ) := fun j => by
        have hj := hvB j (Set.mem_univ j)
        rw [abs_le]; constructor
        · linarith [hj.2, show (((y j).val + 1 : ℕ) : ℝ) / (N : ℝ) = ((y j).val : ℝ) / (N : ℝ) + 1 / (N : ℝ) by
            rw [Nat.cast_succ, add_div]]
        · linarith [hj.1, div_nonneg zero_le_one hNR.le]
      have hab_sub : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
        simpa [sub_eq_add_neg] using abs_add_le x (-y)
      have hgap_err : |((retTime (gammaN N hN) y (s i) : ℝ) / (N : ℝ)) - circGaps hk v i| ≤ 2 / (N : ℝ) := by
        rw [hret_eq i]; unfold circGaps
        split_ifs with hlt
        · have hle : (y (s i)).val ≤ (y (s ⟨i.val + 1, hlt⟩)).val :=
            (hy_strict (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))).le
          rw [Nat.cast_sub hle, sub_div]
          have hre : ((y (s ⟨i.val + 1, hlt⟩)).val : ℝ) / (N : ℝ) - ((y (s i)).val : ℝ) / (N : ℝ) -
              (v (s ⟨i.val + 1, hlt⟩) - v (s i)) =
              (((y (s ⟨i.val + 1, hlt⟩)).val : ℝ) / (N : ℝ) - v (s ⟨i.val + 1, hlt⟩)) -
              (((y (s i)).val : ℝ) / (N : ℝ) - v (s i)) := by ring
          rw [hre]; linarith [hab_sub (((y (s ⟨i.val + 1, hlt⟩)).val : ℝ) / (N : ℝ) - v (s ⟨i.val + 1, hlt⟩))
            (((y (s i)).val : ℝ) / (N : ℝ) - v (s i)), hy_err (s ⟨i.val + 1, hlt⟩), hy_err (s i),
            show 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
        · have hle : (y (s ⟨k - 1, by omega⟩)).val ≤ N := (y (s ⟨k - 1, by omega⟩)).isLt.le
          rw [Nat.cast_add, Nat.cast_sub hle, add_div, sub_div, div_self hNR.ne']
          have hre : 1 - ((y (s ⟨k - 1, by omega⟩)).val : ℝ) / (N : ℝ) + ((y (s ⟨0, hk⟩)).val : ℝ) / (N : ℝ) -
              (1 - v (s ⟨k - 1, by omega⟩) + v (s ⟨0, hk⟩)) =
              (((y (s ⟨0, hk⟩)).val : ℝ) / (N : ℝ) - v (s ⟨0, hk⟩)) -
              (((y (s ⟨k - 1, by omega⟩)).val : ℝ) / (N : ℝ) - v (s ⟨k - 1, by omega⟩)) := by ring
          rw [hre]; linarith [hab_sub (((y (s ⟨0, hk⟩)).val : ℝ) / (N : ℝ) - v (s ⟨0, hk⟩))
            (((y (s ⟨k - 1, by omega⟩)).val : ℝ) / (N : ℝ) - v (s ⟨k - 1, by omega⟩)),
            hy_err (s ⟨0, hk⟩), hy_err (s ⟨k - 1, by omega⟩),
            show 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
      calc (k : ℝ) * |((retTime (gammaN N hN) y (s i) : ℝ) / (N : ℝ)) - circGaps hk v i|
          ≤ (k : ℝ) * (2 / (N : ℝ)) := mul_le_mul_of_nonneg_left hgap_err (Nat.cast_nonneg k)
        _ = 2 * (k : ℝ) / (N : ℝ) := by ring
        _ ≤ δ / 4 := h2kN
    rw [← GapGood_perm hk R δ _ s]
    change GapGood k hk R δ u₁
    have hlip := fun j : Fin k => sort_linf_lip (by positivity : 0 ≤ δ / 4) hdiff j
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · linarith [(abs_le.mp (hlip ⟨0, hk⟩)).2, hgood.1]
    · linarith [(abs_le.mp (hlip ⟨j.val + 1, hj⟩)).2, (abs_le.mp (hlip j)).1, hgood.2.1 j hj]
    · linarith [(abs_le.mp (hlip ⟨k - 1, by omega⟩)).1, hgood.2.2]
  -- Compare measures
  have hmeas_sum : ENNReal.ofReal ((BadY.card : ℝ) * (N : ℝ)⁻¹ ^ k) ≤ unifN k BadV := by
    have h1 : unifN k (⋃ y ∈ BadY, B y) = ∑ y ∈ BadY, unifN k (B y) :=
      measure_biUnion_finset (fun y₁ _ y₂ _ hne => hB_disj hne) (fun y _ => hB_meas y)
    refine le_trans ?_ (measure_mono hsub_bad)
    rw [h1]
    simp_rw [hB_vol, Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
    exact le_rfl
  have htoReal : (BadY.card : ℝ) * (N : ℝ)⁻¹ ^ k ≤ (unifN k BadV).toReal := by
    have hle := ENNReal.toReal_mono (measure_ne_top (unifN k) BadV) hmeas_sum
    rwa [ENNReal.toReal_ofReal (by positivity)] at hle
  have hcard_eq : Fintype.card (Fin k ↪ Fin N) = N.descFactorial k := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hsum_eq : ∑ y : Fin k ↪ Fin N,
      (if ¬GapGood k hk R δ (fun i => min ((k : ℝ) * ((retTime (gammaN N hN) y i : ℝ) / (N : ℝ))) R)
       then (1 : ℝ) else 0) = (BadY.card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_eq, hcard_eq]
  have hdesc_pos : (0 : ℝ) < (N.descFactorial k : ℝ) := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hNk)
  have hrew : ((N.descFactorial k : ℝ)⁻¹) * (BadY.card : ℝ) =
      ((N : ℝ) ^ k / (N.descFactorial k : ℝ)) * ((BadY.card : ℝ) * (N : ℝ)⁻¹ ^ k) := by
    rw [inv_pow]; field_simp [hNR.ne', hdesc_pos.ne']
  rw [hrew]
  have hrat2 : (N : ℝ) ^ k / (N.descFactorial k : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hdesc_pos]
    have := (le_div_iff₀ (pow_pos hNR k)).mp hrat; linarith
  exact (mul_le_mul hrat2 htoReal (by positivity) (by norm_num)).trans_eq rfl

/-! ### Exponential measure `exp1`, 1D Fubini transformations, and Exponential-Simplex identity -/

def exp1 : Measure ℝ :=
  (volume.restrict (Set.Ioi (0 : ℝ))).withDensity (fun x => ENNReal.ofReal (Real.exp (-x)))

lemma lintegral_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-c * x)) ∂volume = ENNReal.ofReal (c⁻¹) := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have heval : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x) = c⁻¹ := by
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t => -(c⁻¹) * Real.exp (-c * t)) (Real.exp (-c * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => -c * t) (-c) x := by
        simpa using (hasDerivAt_id x).const_mul (-c)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-c * t)) (Real.exp (-c * x) * (-c)) x :=
        (Real.hasDerivAt_exp (-c * x)).comp x h1
      exact (h2.const_mul (-(c⁻¹))).congr_deriv (by field_simp [hc.ne'])
    have htend : Tendsto (fun t : ℝ => -(c⁻¹) * Real.exp (-c * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -c * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(c⁻¹))
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
    simpa [mul_zero, Real.exp_zero] using h
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le), heval]

lemma exp1_isProb : IsProbabilityMeasure exp1 := by
  refine ⟨?_⟩
  rw [exp1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simpa using lintegral_exp_neg_mul (c := 1) zero_lt_one

lemma exp1_Icc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    exp1 (Set.Icc a b) = ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  rw [exp1, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hae : volume.restrict (Set.Icc a b ∩ Set.Ioi (0 : ℝ)) = volume.restrict (Set.Ioc a b) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨?_, ?_⟩)
    · have hsub : (Set.Icc a b ∩ Set.Ioi (0 : ℝ)) \ Set.Ioc a b ⊆ {a} := by
        intro x ⟨⟨⟨h1, h2⟩, _⟩, hnot⟩
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
        rcases hnot with h | h
        · exact Set.mem_singleton_iff.mpr (le_antisymm h h1)
        · linarith
      exact measure_mono_null hsub (measure_singleton a)
    · have hsub : Set.Ioc a b \ (Set.Icc a b ∩ Set.Ioi (0 : ℝ)) = ∅ := by
        ext x; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro ⟨h1, h2⟩ hnot; exact hnot ⟨h1.le, h2⟩ (lt_of_le_of_lt ha h1)
      rw [hsub, measure_empty]
  rw [hae]
  have hcont : Continuous (fun x : ℝ => Real.exp (-x)) := Real.continuous_exp.comp continuous_neg
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioc a b) volume :=
    (hcont.intervalIntegrable a b).1
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => (Real.exp_pos _).le),
    ← intervalIntegral.integral_of_le hab]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -Real.exp (-x)) (f' := fun x => Real.exp (-x))
    (fun x _ => ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg.congr_deriv (by ring))
    (hcont.intervalIntegrable a b)
  rw [hftc]; congr 1; ring

lemma exp1_Ioi_zero : exp1 (Set.Ioi (0 : ℝ)) = 1 := by
  rw [exp1, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_self]
  simpa using lintegral_exp_neg_mul (c := 1) zero_lt_one

lemma lintegral_pow_mul_exp_neg (n : ℕ) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ n * Real.exp (-s)) ∂volume = (n.factorial : ℝ≥0∞) := by
  have hΓ := Real.Gamma_nat_eq_factorial n
  have hdef : Real.Gamma ((n : ℝ) + 1) = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ n := by
    rw [Real.Gamma_eq_integral (by positivity)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    rw [add_sub_cancel_right, Real.rpow_natCast]
  have hint : IntegrableOn (fun s : ℝ => s ^ n * Real.exp (-s)) (Set.Ioi (0 : ℝ)) volume := by
    have h1 := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
    refine h1.congr_fun (fun s hs => ?_) measurableSet_Ioi
    dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast, mul_comm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => mul_nonneg (pow_nonneg hs.le n) (Real.exp_pos _).le)]
  have hcomm : ∫ s in Set.Ioi (0 : ℝ), s ^ n * Real.exp (-s) = ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ n :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ => mul_comm _ _
  rw [hcomm, ← hdef, hΓ, ENNReal.ofReal_natCast]

def rot1 (t x : ℝ) : ℝ := if t ≤ x then x - t else x - t + 1

lemma rot1_mp {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    MeasurePreserving (rot1 t) unif1 unif1 := by
  have hm : Measurable (rot1 t) :=
    Measurable.ite (measurableSet_Ici) (measurable_id.sub measurable_const)
      ((measurable_id.sub measurable_const).add measurable_const)
  refine ⟨hm, ?_⟩
  ext A hA
  rw [Measure.map_apply hm hA]
  have hsplit : unif1 A = volume (A ∩ Set.Ico 0 (1 - t)) + volume (A ∩ Set.Ico (1 - t) 1) := by
    rw [unif1, Measure.restrict_apply hA]
    have h1 : volume (A ∩ Set.Icc (0 : ℝ) 1) = volume (A ∩ Set.Ico (0 : ℝ) 1) := by
      refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right A Set.Ico_subset_Icc_self))
      have hsub : A ∩ Set.Icc (0 : ℝ) 1 ⊆ (A ∩ Set.Ico (0 : ℝ) 1) ∪ {1} := fun x ⟨hxA, h0, h1⟩ =>
        (eq_or_lt_of_le h1).elim (fun heq => Or.inr (Set.mem_singleton_iff.mpr heq))
          (fun hlt => Or.inl ⟨hxA, h0, hlt⟩)
      calc volume (A ∩ Set.Icc (0 : ℝ) 1) ≤ volume ((A ∩ Set.Ico (0 : ℝ) 1) ∪ {1}) := measure_mono hsub
        _ ≤ volume (A ∩ Set.Ico (0 : ℝ) 1) + volume ({1} : Set ℝ) := measure_union_le _ _
        _ = volume (A ∩ Set.Ico (0 : ℝ) 1) := by simp
    rw [h1]
    have hunion : A ∩ Set.Ico (0 : ℝ) 1 = (A ∩ Set.Ico 0 (1 - t)) ∪ (A ∩ Set.Ico (1 - t) 1) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]
      constructor
      · intro ⟨hxA, h0, h1⟩
        by_cases hxt : x < 1 - t
        · exact Or.inl ⟨hxA, h0, hxt⟩
        · exact Or.inr ⟨hxA, not_lt.mp hxt, h1⟩
      · rintro (⟨hxA, h0, h1⟩ | ⟨hxA, h0, h1⟩)
        · exact ⟨hxA, h0, by linarith [ht.1]⟩
        · exact ⟨hxA, by linarith [ht.2], h1⟩
    have hdisj : Disjoint (A ∩ Set.Ico 0 (1 - t)) (A ∩ Set.Ico (1 - t) 1) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.2, h2.2.1]
    rw [hunion, measure_union hdisj (hA.inter measurableSet_Ico)]
  have hpre : unif1 (rot1 t ⁻¹' A) =
      volume ((rot1 t ⁻¹' A) ∩ Set.Ico t 1) + volume ((rot1 t ⁻¹' A) ∩ Set.Ico 0 t) := by
    rw [unif1, Measure.restrict_apply (hm hA)]
    have h1 : volume ((rot1 t ⁻¹' A) ∩ Set.Icc (0 : ℝ) 1) = volume ((rot1 t ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) := by
      refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self))
      have hsub : (rot1 t ⁻¹' A) ∩ Set.Icc (0 : ℝ) 1 ⊆ ((rot1 t ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) ∪ {1} :=
        fun x ⟨hxA, h0, h1⟩ => (eq_or_lt_of_le h1).elim (fun heq => Or.inr (Set.mem_singleton_iff.mpr heq))
          (fun hlt => Or.inl ⟨hxA, h0, hlt⟩)
      calc volume ((rot1 t ⁻¹' A) ∩ Set.Icc (0 : ℝ) 1) ≤ volume (((rot1 t ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) ∪ {1}) := measure_mono hsub
        _ ≤ volume ((rot1 t ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) + volume ({1} : Set ℝ) := measure_union_le _ _
        _ = volume ((rot1 t ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1) := by simp
    rw [h1]
    have hunion : (rot1 t ⁻¹' A) ∩ Set.Ico (0 : ℝ) 1 =
        ((rot1 t ⁻¹' A) ∩ Set.Ico t 1) ∪ ((rot1 t ⁻¹' A) ∩ Set.Ico 0 t) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ico, Set.mem_union]
      constructor
      · intro ⟨hxA, h0, h1⟩
        by_cases hxt : t ≤ x
        · exact Or.inl ⟨hxA, hxt, h1⟩
        · exact Or.inr ⟨hxA, h0, not_le.mp hxt⟩
      · rintro (⟨hxA, h0, h1⟩ | ⟨hxA, h0, h1⟩)
        · exact ⟨hxA, by linarith [ht.1], h1⟩
        · exact ⟨hxA, h0, by linarith [ht.2]⟩
    have hdisj : Disjoint ((rot1 t ⁻¹' A) ∩ Set.Ico t 1) ((rot1 t ⁻¹' A) ∩ Set.Ico 0 t) :=
      Set.disjoint_left.mpr fun x h1 h2 => by linarith [h1.2.1, h2.2.2]
    rw [hunion, measure_union hdisj ((hm hA).inter measurableSet_Ico)]
  have hp1 : (rot1 t ⁻¹' A) ∩ Set.Ico t 1 = (fun x => x + (-t)) ⁻¹' (A ∩ Set.Ico 0 (1 - t)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, rot1]
    constructor
    · intro ⟨hA', htx, hx1⟩; rw [ite_eq_left htx] at hA'
      exact ⟨by simpa [sub_eq_add_neg] using hA', by linarith, by linarith⟩
    · intro ⟨hA', h0, h1⟩
      have htx : t ≤ x := by linarith
      rw [ite_eq_left htx]; exact ⟨by simpa [sub_eq_add_neg] using hA', htx, by linarith⟩
  have hp2 : (rot1 t ⁻¹' A) ∩ Set.Ico 0 t = (fun x => x + (1 - t)) ⁻¹' (A ∩ Set.Ico (1 - t) 1) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, rot1]
    constructor
    · intro ⟨hA', h0, hxt⟩; rw [ite_eq_right (not_le.mpr hxt)] at hA'
      exact ⟨by convert hA' using 1; ring, by linarith, by linarith⟩
    · intro ⟨hA', h0, h1⟩
      have hxt : x < t := by linarith
      rw [ite_eq_right (not_le.mpr hxt)]; exact ⟨by convert hA' using 1; ring, by linarith, hxt⟩
  rw [hpre, hsplit, hp1, hp2, measure_preimage_add_right, measure_preimage_add_right]

lemma vol_diff_mp : ∀ m : ℕ,
    MeasurePreserving (fun w : Fin m → ℝ => fun i : Fin m =>
        if _h : i.val = 0 then w i else w i - w ⟨i.val - 1, by omega⟩)
      (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))
      (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) := by
  intro m
  induction m with
  | zero =>
    have hfun : (fun w : Fin 0 → ℝ => fun i : Fin 0 =>
        if h : i.val = 0 then w i else w i - w ⟨i.val - 1, by omega⟩) = id :=
      funext fun w => funext fun i => Fin.elim0 i
    rw [hfun]; exact MeasurePreserving.id _
  | succ m ih =>
    let T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w i =>
      if h : i.val = 0 then w i else w i - w ⟨i.val - 1, by omega⟩
    let Tm : (Fin m → ℝ) → (Fin m → ℝ) := fun w i =>
      if h : i.val = 0 then w i else w i - w ⟨i.val - 1, by omega⟩
    have hTm : Measurable T := measurable_pi_iff.mpr fun i => by
      dsimp only [T]; split_ifs
      · exact measurable_pi_apply i
      · exact (measurable_pi_apply i).sub (measurable_pi_apply _)
    refine ⟨hTm, ?_⟩
    cases m with
    | zero =>
      have hTid : T = id := funext fun w => funext fun i => by
        have hi0 : i.val = 0 := by omega
        simp [T]
      change Measure.map T _ = _
      rw [hTid, Measure.map_id]
    | succ n =>
      -- Peel off the last coordinate `Fin.last (n + 1)`
      let eL := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
      have hmpL : MeasurePreserving eL (Measure.pi (fun _ : Fin (n + 2) => (volume : Measure ℝ)))
          (volume.prod (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)))) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => (volume : Measure ℝ)) (Fin.last (n + 1))
      -- Compare by `lintegral` against any measurable `f : (Fin (n+2) → ℝ) → ℝ≥0∞`
      change Measure.map T _ = _
      refine Measure.ext_of_lintegral _ fun f hf => ?_
      rw [lintegral_map hf hTm]
      have hcomp := hmpL.lintegral_comp_emb eL.measurableEmbedding (fun p => f (T (eL.symm p)))
      have hcomp2 := hmpL.lintegral_comp_emb eL.measurableEmbedding (fun p => f (eL.symm p))
      simp only [MeasurableEquiv.symm_apply_apply] at hcomp hcomp2
      rw [hcomp, hcomp2]
      rw [lintegral_prod_symm (fun p => f (T (eL.symm p))) (hf.comp (hTm.comp eL.symm.measurable)).aemeasurable,
          lintegral_prod_symm (fun p => f (eL.symm p)) (hf.comp eL.symm.measurable).aemeasurable]
      -- For fixed `y : Fin (n + 1) → ℝ`, `t ↦ T (eL.symm (t, y))` translates `t` by `-y (Fin.last n)`
      have hinner : ∀ y : Fin (n + 1) → ℝ,
          ∫⁻ t : ℝ, f (T (eL.symm (t, y))) ∂volume =
          ∫⁻ t : ℝ, f (eL.symm (t, Tm y)) ∂volume := fun y => by
        have hrew : ∀ t : ℝ, T (eL.symm (t, y)) = eL.symm (t - y (Fin.last n), Tm y) := fun t => by
          apply eL.injective
          rw [eL.apply_symm_apply]
          ext
          · -- Last coordinate: `T w (Fin.last (n+1)) = w (Fin.last (n+1)) - w (Fin.castSucc (Fin.last n))`
            have h0 : (Fin.last (n + 1) : Fin (n + 2)).val ≠ 0 := by simp
            change (if h : (Fin.last (n + 1) : Fin (n + 2)).val = 0 then eL.symm (t, y) (Fin.last (n + 1)) else
              eL.symm (t, y) (Fin.last (n + 1)) - eL.symm (t, y) ⟨(Fin.last (n + 1)).val - 1, _⟩) = t - y (Fin.last n)
            rw [dite_eq_right h0]
            have hlast : eL.symm (t, y) (Fin.last (n + 1)) = t :=
              congrArg Prod.fst (eL.apply_symm_apply (t, y))
            have hprev : eL.symm (t, y) ⟨(Fin.last (n + 1)).val - 1, by simp⟩ = y (Fin.last n) := by
              have h1 : eL.symm (t, y) ((Fin.last (n + 1)).succAbove (Fin.last n)) = y (Fin.last n) :=
                congrFun (congrArg Prod.snd (eL.apply_symm_apply (t, y))) (Fin.last n)
              convert h1 using 2; ext; simp [Fin.succAbove]
            rw [hlast, hprev]
          · rename_i i
            change T (eL.symm (t, y)) ((Fin.last (n + 1)).succAbove i) = Tm y i
            have hcast : (Fin.last (n + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
            have heval : ∀ j : Fin (n + 1), eL.symm (t, y) j.castSucc = y j := fun j => by
              have h1 : eL.symm (t, y) ((Fin.last (n + 1)).succAbove j) = y j :=
                congrFun (congrArg Prod.snd (eL.apply_symm_apply (t, y))) j
              rwa [Fin.succAbove_last] at h1
            rw [hcast]; dsimp only [T, Tm]; simp only [Fin.val_castSucc]
            by_cases hi0 : i.val = 0
            · rw [dite_eq_left hi0, dite_eq_left hi0, heval i]
            · rw [dite_eq_right hi0, dite_eq_right hi0, heval i]
              have hprev : (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = (⟨i.val - 1, by omega⟩ : Fin (n + 1)).castSucc :=
                Fin.ext rfl
              rw [hprev, heval]
        simp_rw [hrew]
        exact lintegral_sub_right_eq_self (fun t => f (eL.symm (t, Tm y))) (y (Fin.last n))
      simp_rw [hinner]
      have hmeas_int : Measurable (fun z : Fin (n + 1) → ℝ => ∫⁻ t : ℝ, f (eL.symm (t, z)) ∂volume) :=
        Measurable.lintegral_prod_left' (hf.comp eL.symm.measurable)
      have hTm_mp := ih
      have h1 := lintegral_map (μ := Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)))
        hmeas_int hTm_mp.measurable
      rw [hTm_mp.map_eq] at h1; exact h1.symm

lemma lintegral_vol_mul_left {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : ℝ, f x ∂volume = ENNReal.ofReal s * ∫⁻ u : ℝ, f (s * u) ∂volume := by
  have hmap : Measure.map (fun u : ℝ => s * u) volume = ENNReal.ofReal (s⁻¹) • (volume : Measure ℝ) := by
    ext A hA
    rw [Measure.map_apply (measurable_const_mul s) hA, Real.volume_preimage_mul_left hs.ne',
      abs_of_pos (inv_pos.mpr hs), smul_apply, smul_eq_mul]
  have h1 := lintegral_map (μ := volume) hf (measurable_const_mul s)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul hs.le, mul_inv_cancel₀ hs.ne', ENNReal.ofReal_one, one_mul]

lemma vol_smul_pi : ∀ (m : ℕ) {s : ℝ}, 0 < s →
    ∀ (F : (Fin m → ℝ) → ℝ≥0∞), Measurable F →
      ∫⁻ y : Fin m → ℝ, F y ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) =
      ENNReal.ofReal (s ^ m) *
        ∫⁻ z : Fin m → ℝ, F (fun i => s * z i) ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) := by
  intro m
  induction m with
  | zero =>
    intro s hs F hF
    simp only [pow_zero, ENNReal.ofReal_one, one_mul]
    refine lintegral_congr fun z => by congr 1; ext i; exact Fin.elim0 i
  | succ m ih =>
    intro s hs F hF
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e0 (Measure.pi (fun _ : Fin (m + 1) => (volume : Measure ℝ)))
        (volume.prod (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
    have h1 := hmp.lintegral_comp_emb e0.measurableEmbedding (fun p => F (e0.symm p))
    have h2 := hmp.lintegral_comp_emb e0.measurableEmbedding (fun p => F (fun i => s * e0.symm p i))
    simp only [MeasurableEquiv.symm_apply_apply] at h1 h2
    rw [h1, h2, lintegral_prod (fun p => F (e0.symm p)) (hF.comp e0.symm.measurable).aemeasurable,
      lintegral_prod (fun p => F (fun i => s * e0.symm p i)) (hF.comp ((measurable_pi_iff.mpr fun i => measurable_const.mul ((measurable_pi_apply i).comp e0.symm.measurable)))).aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : Fin m → ℝ, F (e0.symm (x, y)) ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) =
        ENNReal.ofReal (s ^ m) *
          ∫⁻ z : Fin m → ℝ, F (e0.symm (x, fun i => s * z i)) ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) := fun x =>
      ih hs (fun y => F (e0.symm (x, y))) (hF.comp (e0.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    have hF_pair : Measurable (fun p : ℝ × (Fin m → ℝ) => F (e0.symm (p.1, fun i => s * p.2 i))) :=
      hF.comp (e0.symm.measurable.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i =>
        (measurable_const_mul s).comp ((measurable_pi_apply i).comp measurable_snd))))
    have hmeas_g : Measurable (fun x : ℝ => ∫⁻ z : Fin m → ℝ, F (e0.symm (x, fun i => s * z i))
        ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) :=
      hF_pair.lintegral_prod_right'
    have hrew1 : ∫⁻ x : ℝ, (∫⁻ y : Fin m → ℝ, F (e0.symm (x, y))
          ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) ∂volume =
        ∫⁻ x : ℝ, ENNReal.ofReal (s ^ m) * (∫⁻ z : Fin m → ℝ, F (e0.symm (x, fun i => s * z i))
          ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) ∂volume :=
      lintegral_congr hinner
    rw [hrew1, lintegral_const_mul _ hmeas_g]
    have h1d : ∫⁻ x : ℝ, (∫⁻ z : Fin m → ℝ, F (e0.symm (x, fun i => s * z i))
          ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) ∂volume =
        ENNReal.ofReal s * ∫⁻ u : ℝ, (∫⁻ z : Fin m → ℝ, F (e0.symm (s * u, fun i => s * z i))
          ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) ∂volume :=
      lintegral_vol_mul_left hs _ hmeas_g
    rw [h1d, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le m), ← pow_succ]
    congr 1; refine lintegral_congr fun u => lintegral_congr fun z => ?_
    congr 1; ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : e0.symm (s * u, fun j => s * z j) 0 = s * u := congrArg Prod.fst (e0.apply_symm_apply (s * u, fun j => s * z j))
      have h0' : e0.symm (u, z) 0 = u := congrArg Prod.fst (e0.apply_symm_apply (u, z))
      rw [h0, h0']
    · have hj : e0.symm (s * u, fun j => s * z j) j.succ = s * z j := congrFun (congrArg Prod.snd (e0.apply_symm_apply (s * u, fun j => s * z j))) j
      have hj' : e0.symm (u, z) j.succ = z j := congrFun (congrArg Prod.snd (e0.apply_symm_apply (u, z))) j
      rw [hj, hj']

lemma lintegral_pi_exp1 : ∀ (m : ℕ) (Ψ : (Fin m → ℝ) → ℝ≥0∞), Measurable Ψ →
    ∫⁻ x : Fin m → ℝ, Ψ x ∂(Measure.pi (fun _ : Fin m => exp1)) =
    ∫⁻ x : Fin m → ℝ, (if ∀ i : Fin m, 0 < x i then Ψ x * ENNReal.ofReal (Real.exp (-∑ i : Fin m, x i)) else 0)
      ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) := by
  intro m
  have : IsProbabilityMeasure exp1 := exp1_isProb
  induction m with
  | zero =>
    intro Ψ _
    have h1 : (Measure.pi (fun _ : Fin 0 => exp1)) Set.univ = 1 := measure_univ
    have h2 : (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ))) Set.univ = 1 := by
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have hconst : ∀ (μ : Measure (Fin 0 → ℝ)), μ Set.univ = 1 →
        ∀ g : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, g x ∂μ = g Fin.elim0 := fun μ hμ g => by
      have hg : g = fun _ => g Fin.elim0 := funext fun x => congrArg g (funext fun i => Fin.elim0 i)
      rw [hg, lintegral_const, hμ, mul_one]
    rw [hconst _ h1, hconst _ h2]; simp
  | succ m ih =>
    intro Ψ hΨ
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmpE : MeasurePreserving e0 (Measure.pi (fun _ : Fin (m + 1) => exp1))
        (exp1.prod (Measure.pi (fun _ : Fin m => exp1))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => exp1) 0
    have hmpV : MeasurePreserving e0 (Measure.pi (fun _ : Fin (m + 1) => (volume : Measure ℝ)))
        (volume.prod (Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0
    have h1 := hmpE.lintegral_comp_emb e0.measurableEmbedding (fun p => Ψ (e0.symm p))
    have h2 := hmpV.lintegral_comp_emb e0.measurableEmbedding (fun p =>
      if ∀ i : Fin (m + 1), 0 < e0.symm p i then Ψ (e0.symm p) * ENNReal.ofReal (Real.exp (-∑ i, e0.symm p i)) else 0)
    simp only [MeasurableEquiv.symm_apply_apply] at h1 h2
    rw [h1, h2]
    have hm1 : Measurable (fun p : ℝ × (Fin m → ℝ) => Ψ (e0.symm p)) := hΨ.comp e0.symm.measurable
    have hm2 : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        if ∀ i : Fin (m + 1), 0 < e0.symm p i then Ψ (e0.symm p) * ENNReal.ofReal (Real.exp (-∑ i, e0.symm p i)) else 0) := by
      have hpos : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ i : Fin (m + 1), 0 < e0.symm p i} := by
        have heq : {p : ℝ × (Fin m → ℝ) | ∀ i : Fin (m + 1), 0 < e0.symm p i} =
            ⋂ i : Fin (m + 1), {p | 0 < e0.symm p i} := by ext p; simp
        rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).comp e0.symm.measurable)
      exact Measurable.ite hpos
        (hm1.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp e0.symm.measurable).neg)))
        measurable_const
    rw [lintegral_prod _ hm1.aemeasurable, lintegral_prod _ hm2.aemeasurable]
    have hinner : ∀ x : ℝ,
        ∫⁻ y : Fin m → ℝ, Ψ (e0.symm (x, y)) ∂(Measure.pi (fun _ : Fin m => exp1)) =
        ∫⁻ y : Fin m → ℝ, (if ∀ j : Fin m, 0 < y j then
          Ψ (e0.symm (x, y)) * ENNReal.ofReal (Real.exp (-∑ j : Fin m, y j)) else 0)
          ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ))) := fun x =>
      ih (fun y => Ψ (e0.symm (x, y))) (hm1.comp (measurable_const.prodMk measurable_id))
    simp_rw [hinner]
    have hm_inner : Measurable (fun p : ℝ × (Fin m → ℝ) =>
        if ∀ j : Fin m, 0 < p.2 j then Ψ (e0.symm p) * ENNReal.ofReal (Real.exp (-∑ j : Fin m, p.2 j)) else 0) := by
      have hpos : MeasurableSet {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j} := by
        have heq : {p : ℝ × (Fin m → ℝ) | ∀ j : Fin m, 0 < p.2 j} =
            ⋂ j : Fin m, {p | 0 < p.2 j} := by ext p; simp
        rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)
      exact Measurable.ite hpos
        (hm1.mul (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).comp measurable_snd).neg)))
        measurable_const
    have hdens_m : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_neg)
    have hint_m : Measurable (fun x : ℝ => ∫⁻ y : Fin m → ℝ, (if ∀ j : Fin m, 0 < y j then
        Ψ (e0.symm (x, y)) * ENNReal.ofReal (Real.exp (-∑ j : Fin m, y j)) else 0)
        ∂(Measure.pi (fun _ : Fin m => (volume : Measure ℝ)))) :=
      Measurable.lintegral_prod_right' hm_inner
    rw [exp1, lintegral_withDensity_eq_lintegral_mul _ hdens_m hint_m]
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem hx]
      dsimp only [Pi.mul_apply]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun y => ?_
      have h0 : e0.symm (x, y) 0 = x := congrArg Prod.fst (e0.apply_symm_apply (x, y))
      have hs : ∀ j : Fin m, e0.symm (x, y) j.succ = y j := fun j =>
        congrFun (congrArg Prod.snd (e0.apply_symm_apply (x, y))) j
      have hall : (∀ i : Fin (m + 1), 0 < e0.symm (x, y) i) ↔ ∀ j : Fin m, 0 < y j :=
        ⟨fun h j => by simpa [hs j] using h j.succ, fun h i => Fin.cases (by simpa [h0] using hx) (fun j => by simpa [hs j] using h j) i⟩
      have hsum : ∑ i : Fin (m + 1), e0.symm (x, y) i = x + ∑ j : Fin m, y j := by
        rw [Fin.sum_univ_succ, h0]; simp_rw [hs]
      by_cases hy : ∀ j : Fin m, 0 < y j
      · rw [ite_eq_left hy, ite_eq_left (hall.mpr hy), hsum, neg_add, Real.exp_add,
          ENNReal.ofReal_mul (Real.exp_pos _).le]; ring
      · rw [ite_eq_right hy, ite_eq_right (mt hall.mp hy), mul_zero]
    · rw [Set.indicator_of_notMem hx]
      symm; refine lintegral_eq_zero_iff' ?_ |>.mpr (ae_of_all _ fun y => ?_)
      · exact (hm2.comp (measurable_const.prodMk measurable_id)).aemeasurable
      · have hnot : ¬∀ i : Fin (m + 1), 0 < e0.symm (x, y) i := fun h => by
          have h0 : e0.symm (x, y) 0 = x := congrArg Prod.fst (e0.apply_symm_apply (x, y))
          exact hx (h0 ▸ h 0)
        simp [hnot]

lemma unifN_ae_ne_coord : ∀ {n : ℕ} (i j : Fin n), i ≠ j → ∀ᵐ w ∂(unifN n), w i ≠ w j
  | 0, i, _, _ => Fin.elim0 i
  | m + 1, i, j, hij => by
    rw [ae_iff]; simp only [not_not]
    let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
    have hmpi := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => unif1) i
    have hdiag_meas : MeasurableSet {w : Fin (m + 1) → ℝ | w i = w j} :=
      measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
    rw [show {w : Fin (m + 1) → ℝ | w i = w j} = ei ⁻¹' (ei.symm ⁻¹' {w | w i = w j}) by ext w; simp,
      unifN, ← Measure.map_apply hmpi.measurable (ei.symm.measurable hdiag_meas), hmpi.map_eq,
      Measure.prod_apply_symm (ei.symm.measurable hdiag_meas)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right (ei.symm.measurable hdiag_meas))).mpr
      (ae_of_all _ fun y => ?_)
    obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hij.symm
    have hset : (fun x : ℝ => (x, y)) ⁻¹' (ei.symm ⁻¹' {w | w i = w j}) ⊆ {y j'} := fun x hx => by
      have h1 : ei.symm (x, y) i = x := congrArg Prod.fst (ei.apply_symm_apply (x, y))
      have h2 : ei.symm (x, y) j = y j' := by
        have h' : ei.symm (x, y) (i.succAbove j') = y j' :=
          congrFun (congrArg Prod.snd (ei.apply_symm_apply (x, y))) j'
        rwa [hj'] at h'
      exact Set.mem_singleton_iff.mpr (by rw [← h1, ← h2]; exact hx)
    exact measure_mono_null hset (by rw [unif1, Measure.restrict_apply (measurableSet_singleton _)]; exact measure_mono_null Set.inter_subset_left (measure_singleton _))

def gaps0 {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.val = 0 then w (Tuple.sort w ⟨0, hn⟩)
  else if h2 : i.val < n then w (Tuple.sort w ⟨i.val, h2⟩) - w (Tuple.sort w ⟨i.val - 1, by omega⟩)
  else 1 - w (Tuple.sort w ⟨n - 1, by omega⟩)

lemma measurable_gaps0 {n : ℕ} (hn : 1 ≤ n) : Measurable (gaps0 hn) :=
  measurable_pi_iff.mpr fun i => by
    dsimp only [gaps0]; split_ifs
    · exact (continuous_sort_coord _).measurable
    · exact ((continuous_sort_coord _).sub (continuous_sort_coord _)).measurable
    · exact (continuous_const.sub (continuous_sort_coord _)).measurable

def extSimp {n : ℕ} (z : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.snoc z (1 - ∑ i : Fin n, z i)

lemma measurable_extSimp {n : ℕ} : Measurable (extSimp (n := n)) :=
  measurable_pi_iff.mpr fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [extSimp, Fin.snoc_last]
      exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)
    · simp only [extSimp, Fin.snoc_castSucc]; exact measurable_pi_apply j

lemma measurableSet_simpEvent {n : ℕ} {P : (Fin (n + 1) → ℝ) → Prop}
    (hPm : MeasurableSet {g : Fin (n + 1) → ℝ | P g}) :
    MeasurableSet {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)} := by
  have heq : {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)} =
      (⋂ i : Fin n, {z | 0 < z i}) ∩ ({z | (∑ i : Fin n, z i) < 1} ∩ (extSimp ⁻¹' {g | P g})) := by
    ext z; simp
  rw [heq]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
    ((measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i) measurable_const).inter
      (measurable_extSimp hPm))

lemma exp_simplex_step1a {n : ℕ} (hn : 1 ≤ n)
    {P : (Fin (n + 1) → ℝ) → Prop}
    (hPm : MeasurableSet {g : Fin (n + 1) → ℝ | P g})
    (hPperm : ∀ (g : Fin (n + 1) → ℝ) (σ : G (n + 1)), P (g ∘ σ) ↔ P g) :
    (unifN (n + 1)) {v : Fin (n + 1) → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧ P (circGaps (Nat.succ_pos n) v)} =
    (unifN n) {w : Fin n → ℝ | (∀ i, 0 < w i ∧ w i < 1) ∧ Function.Injective w ∧ P (gaps0 hn w)} := by
  let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp0 : MeasurePreserving e0 (unifN (n + 1)) (unif1.prod (unifN n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unif1) 0
  let A : Set (Fin (n + 1) → ℝ) := {v | (∀ i, 0 < v i ∧ v i < 1) ∧ P (circGaps (Nat.succ_pos n) v)}
  have hA_meas : MeasurableSet A := by
    have heq : A = (⋂ i : Fin (n + 1), ({v : Fin (n + 1) → ℝ | 0 < v i} ∩ {v | v i < 1})) ∩
        (circGaps (Nat.succ_pos n) ⁻¹' {g | P g}) := by
      ext v; simp [A]
    rw [heq]
    exact (MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) measurable_const)).inter ((continuous_circGaps (Nat.succ_pos n)).measurable hPm)
  change unifN (n + 1) A = _
  have h1 : unifN (n + 1) A = (unif1.prod (unifN n)) (e0.symm ⁻¹' A) := by
    rw [← hmp0.map_eq, Measure.map_apply hmp0.measurable (e0.symm.measurable hA_meas)]
    congr 1; ext v; simp
  rw [h1, Measure.prod_apply (e0.symm.measurable hA_meas)]
  have hae_t : ∀ᵐ t ∂unif1, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff, unif1, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {x : ℝ | ¬x ∈ Set.Ioo (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {(0 : ℝ), 1} := by
      intro x ⟨h1, h2, h3⟩; simp only [Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt] at h1
      rcases h1 with h | h
      · exact Set.mem_insert_iff.mpr (Or.inl (le_antisymm h h2))
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (le_antisymm h3 h))
    exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
  have hslice : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      unifN n (Prod.mk t ⁻¹' (e0.symm ⁻¹' A)) =
      unifN n {w : Fin n → ℝ | (∀ i, 0 < w i ∧ w i < 1) ∧ Function.Injective w ∧ P (gaps0 hn w)} := by
    intro t ht
    have hrot_mp : MeasurePreserving (fun w : Fin n → ℝ => fun i => rot1 t (w i)) (unifN n) (unifN n) := by
      have hm : Measurable (fun w : Fin n → ℝ => fun i => rot1 t (w i)) :=
        measurable_pi_iff.mpr fun i => (rot1_mp ht).measurable.comp (measurable_pi_apply i)
      refine ⟨hm, ?_⟩
      symm; refine Measure.pi_eq fun s hs => ?_
      rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
      have hpre : (fun w : Fin n → ℝ => fun i => rot1 t (w i)) ⁻¹' (Set.univ.pi s) =
          Set.univ.pi (fun i => rot1 t ⁻¹' (s i)) := by ext w; simp
      rw [hpre, unifN, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 := Measure.map_apply (μ := unif1) (rot1_mp ht).measurable (hs i)
      rw [(rot1_mp ht).map_eq] at h1; exact h1.symm
    let B : Set (Fin n → ℝ) := {w | (∀ i, 0 < w i ∧ w i < 1) ∧ Function.Injective w ∧ P (gaps0 hn w)}
    have hInj_ae : ∀ᵐ w ∂(unifN n), (∀ i, 0 < w i ∧ w i < 1) ∧ (∀ i, w i ≠ t) ∧ Function.Injective w := by
      have hae1 : ∀ᵐ w ∂(unifN n), ∀ i : Fin n, 0 < w i ∧ w i < 1 := by
        rw [ae_all_iff]; intro i
        have hmp_i := measurePreserving_eval (fun _ : Fin n => unif1) i
        exact hmp_i.quasiMeasurePreserving.ae hae_t
      have hae2 : ∀ᵐ w ∂(unifN n), ∀ i : Fin n, w i ≠ t := by
        rw [ae_all_iff]; intro i
        have hmp_i := measurePreserving_eval (fun _ : Fin n => unif1) i
        have hae_ne : ∀ᵐ x ∂unif1, x ≠ t := by
          rw [ae_iff]; simp only [not_not]
          have hset : {a : ℝ | a = t} = {t} := rfl
          rw [hset, unif1, Measure.restrict_apply (measurableSet_singleton t)]
          exact measure_mono_null Set.inter_subset_left (measure_singleton t)
        exact hmp_i.quasiMeasurePreserving.ae hae_ne
      have hae3 : ∀ᵐ w ∂(unifN n), ∀ i j : Fin n, i ≠ j → w i ≠ w j := by
        rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro hij
        exact unifN_ae_ne_coord i j hij
      filter_upwards [hae1, hae2, hae3] with w h1 h2 h3
      exact ⟨h1, h2, fun i j hij => by by_contra hne; exact h3 i j hne hij⟩
    have hB_meas : MeasurableSet B := by
      have h1 : MeasurableSet {w : Fin n → ℝ | ∀ i, 0 < w i ∧ w i < 1} := by
        have heq : {w : Fin n → ℝ | ∀ i, 0 < w i ∧ w i < 1} =
            ⋂ i : Fin n, ({w | 0 < w i} ∩ {w | w i < 1}) := by ext w; simp
        rw [heq]
        exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
          (measurableSet_lt (measurable_pi_apply i) measurable_const)
      have h2 : MeasurableSet {w : Fin n → ℝ | Function.Injective w} := by
        have heq : {w : Fin n → ℝ | Function.Injective w} =
            ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≠ j, {w | w i ≠ w j} := by
          ext w; simp [Function.Injective]
          exact ⟨fun h i j hij hw => hij (h hw), fun h i j hw => by by_contra hij; exact h i j hij hw⟩
        rw [heq]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
          (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
      have heq : B = {w : Fin n → ℝ | ∀ i, 0 < w i ∧ w i < 1} ∩
          ({w : Fin n → ℝ | Function.Injective w} ∩ (gaps0 hn ⁻¹' {g | P g})) := by ext w; simp [B]
      rw [heq]; exact h1.inter (h2.inter (measurable_gaps0 hn hPm))
    -- Show `e0.symm (t, w) ∈ A ↔ rot1 t ∘ w ∈ B` for all good `w`
    have hiff_ae : ∀ᵐ w ∂(unifN n),
        (w ∈ Prod.mk t ⁻¹' (e0.symm ⁻¹' A)) ↔ (w ∈ (fun w i => rot1 t (w i)) ⁻¹' B) := by
      filter_upwards [hInj_ae] with w ⟨hw01, hwt, hwinj⟩
      let v := e0.symm (t, w)
      let u : Fin n → ℝ := fun i => rot1 t (w i)
      have hv0 : v 0 = t := congrArg Prod.fst (e0.apply_symm_apply (t, w))
      have hvs : ∀ i : Fin n, v i.succ = w i := fun i => congrFun (congrArg Prod.snd (e0.apply_symm_apply (t, w))) i
      have hv01 : ∀ i : Fin (n + 1), 0 < v i ∧ v i < 1 := fun i =>
        Fin.cases (by simpa [hv0] using ht) (fun j => by simpa [hvs j] using hw01 j) i
      have hu01 : ∀ i : Fin n, 0 < u i ∧ u i < 1 := fun i => by
        dsimp only [u, rot1]
        split_ifs with hle
        · have hlt : t < w i := lt_of_le_of_ne hle (hwt i).symm
          exact ⟨by linarith, by linarith [(hw01 i).2, ht.1]⟩
        · push Not at hle
          exact ⟨by linarith [(hw01 i).1, ht.2], by linarith⟩
      have huinj : Function.Injective u := fun i₁ i₂ heq => by
        dsimp only [u, rot1] at heq
        by_cases h1 : t ≤ w i₁ <;> by_cases h2 : t ≤ w i₂
        · rw [ite_eq_left h1, ite_eq_left h2] at heq; exact hwinj (by linarith)
        · rw [ite_eq_left h1, ite_eq_right h2] at heq
          linarith [(hw01 i₁).2, (hw01 i₂).1]
        · rw [ite_eq_right h1, ite_eq_left h2] at heq
          linarith [(hw01 i₁).1, (hw01 i₂).2]
        · rw [ite_eq_right h1, ite_eq_right h2] at heq; exact hwinj (by linarith)
      -- `gaps0 u` is a cyclic permutation of `circGaps v`
      have hshift : ∃ σ : G (n + 1), gaps0 hn u = circGaps (Nat.succ_pos n) v ∘ σ := by
        let sv := Tuple.sort v; let su := Tuple.sort u
        have hvinj : Function.Injective v := fun a b hab =>
          Fin.cases (Fin.cases (fun _ => rfl) (fun j h => by rw [hv0, hvs j] at h; exact absurd h.symm (hwt j)) b)
            (fun i => Fin.cases (fun h => by rw [hv0, hvs i] at h; exact absurd h (hwt i))
              (fun j h => by rw [hvs i, hvs j] at h; exact congrArg Fin.succ (hwinj h)) b) a hab
        have hsv_strict : StrictMono (v ∘ sv) :=
          (Tuple.monotone_sort v).strictMono_of_injective (hvinj.comp sv.injective)
        have hsu_strict : StrictMono (u ∘ su) :=
          (Tuple.monotone_sort u).strictMono_of_injective (huinj.comp su.injective)
        let q : Fin (n + 1) := sv⁻¹ 0
        have hvq : v (sv q) = t := by simp [q, hv0]
        -- Characterize `u (su r)` in terms of `v (sv ...)`
        have hvals : ∀ r : Fin n,
            u (su r) = if h : r.val + q.val + 1 < n + 1 then v (sv ⟨r.val + q.val + 1, h⟩) - t
              else v (sv ⟨r.val + q.val - n, by omega⟩) - t + 1 := by
          let f : Fin n → ℝ := fun r =>
            if h : r.val + q.val + 1 < n + 1 then v (sv ⟨r.val + q.val + 1, h⟩) - t
            else v (sv ⟨r.val + q.val - n, by omega⟩) - t + 1
          have hf_strict : StrictMono f := by
            intro r₁ r₂ hlt
            dsimp only [f]
            split_ifs with h1 h2
            · have := hsv_strict (show (⟨r₁.val + q.val + 1, h1⟩ : Fin (n + 1)) < ⟨r₂.val + q.val + 1, h2⟩ from
                Fin.mk_lt_mk.mpr (by omega))
              dsimp at this; linarith
            · have hlo : v (sv ⟨r₁.val + q.val + 1, h1⟩) < 1 := (hv01 _).2
              have hhi : 0 < v (sv ⟨r₂.val + q.val - n, by omega⟩) := (hv01 _).1
              linarith
            · exfalso; omega
            · have := hsv_strict (show (⟨r₁.val + q.val - n, by omega⟩ : Fin (n + 1)) < ⟨r₂.val + q.val - n, by omega⟩ from
                Fin.mk_lt_mk.mpr (by omega))
              dsimp at this; linarith
          have hbij : ∃ φ : G n, ∀ r : Fin n, f r = u (φ r) := by
            let idx : Fin n → Fin (n + 1) := fun r =>
              if h : r.val + q.val + 1 < n + 1 then ⟨r.val + q.val + 1, h⟩ else ⟨r.val + q.val - n, by omega⟩
            have hne0 : ∀ r : Fin n, sv (idx r) ≠ 0 := by
              intro r h0
              have heq : idx r = q := sv.injective (by rw [h0]; simp [q])
              dsimp only [idx] at heq; split_ifs at heq with h
              · have := congrArg Fin.val heq; simp at this; omega
              · have := congrArg Fin.val heq; simp at this; have := r.isLt; omega
            have hidx_inj : Function.Injective idx := fun r₁ r₂ h => by
              dsimp only [idx] at h; split_ifs at h with h1 h2
              · exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
              · exfalso; have := congrArg Fin.val h; simp at this; have := r₂.isLt; omega
              · exfalso; have := congrArg Fin.val h; simp at this; have := r₁.isLt; omega
              · exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
            let φFun : Fin n → Fin n := fun r => (Fin.exists_succAbove_eq (hne0 r)).choose
            have hφ_spec : ∀ r : Fin n, (φFun r).succ = sv (idx r) := fun r =>
              (congrFun Fin.succAbove_zero (φFun r)).symm.trans (Fin.exists_succAbove_eq (hne0 r)).choose_spec
            have hφ_inj : Function.Injective φFun := fun r₁ r₂ h =>
              hidx_inj (sv.injective ((hφ_spec r₁).symm.trans ((congrArg Fin.succ h).trans (hφ_spec r₂))))
            refine ⟨Equiv.ofBijective φFun (Finite.injective_iff_bijective.mp hφ_inj), fun r => ?_⟩
            change f r = u (φFun r)
            dsimp only [f, u, rot1]
            have hwr : w (φFun r) = v (sv (idx r)) := by rw [← hφ_spec r, hvs]
            rw [hwr]
            split_ifs with h1 h2 h2
            · dsimp only [idx]; rw [dite_eq_left h1]
            · exfalso; apply h2
              have hlt : q < idx r := by
                dsimp only [idx]; rw [dite_eq_left h1]
                exact Fin.lt_def.mpr (by dsimp only; omega)
              have := hsv_strict hlt; dsimp only [Function.comp_apply] at this; rw [hvq] at this; exact this.le
            · exfalso
              have hlt : idx r < q := by
                dsimp only [idx]; rw [dite_eq_right h1]
                exact Fin.lt_def.mpr (by dsimp only; have := r.isLt; omega)
              have := hsv_strict hlt; dsimp only [Function.comp_apply] at this; rw [hvq] at this; linarith
            · dsimp only [idx]; rw [dite_eq_right h1]
          obtain ⟨φ, hφ⟩ := hbij
          have hperm : (List.ofFn (u ∘ su)).Perm (List.ofFn f) := by
            have hp1 : (List.ofFn (u ∘ su)).Perm (List.ofFn u) := Equiv.Perm.ofFn_comp_perm su u
            have hp2 : (List.ofFn f).Perm (List.ofFn u) := by
              have : f = u ∘ φ := funext hφ
              rw [this]; exact Equiv.Perm.ofFn_comp_perm φ u
            exact hp1.trans hp2.symm
          have hpw1 : (List.ofFn (u ∘ su)).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b _ _ hab => by
            simp only [List.getElem_ofFn]; exact hsu_strict.monotone (Fin.mk_le_mk.mpr hab.le)
          have hpw2 : (List.ofFn f).Pairwise (· ≤ ·) := List.pairwise_iff_getElem.mpr fun a b _ _ hab => by
            simp only [List.getElem_ofFn]; exact hf_strict.monotone (Fin.mk_le_mk.mpr hab.le)
          have heq := hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2
          intro r
          have hr := congrArg (fun l : List ℝ => l[r.val]?) heq
          have hr' : u (su r) = f r := by simpa [r.isLt] using hr
          exact hr'
        -- Now `gaps0 u r = circGaps v ((gammaN (n+1) ^ q.val) r)` for all `r : Fin (n+1)`!
        refine ⟨(gammaN (n + 1) (Nat.succ_pos n)) ^ q.val, funext fun r => ?_⟩
        dsimp only [Function.comp_apply, gaps0, circGaps]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
        have hγ : (((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r).val = (r.val + q.val) % (n + 1) :=
          gammaN_pow_apply (Nat.succ_pos n) q.val r
        by_cases hr0 : r.val = 0
        · rw [dite_eq_left hr0, hvals ⟨0, hn⟩]
          have hmod : (r.val + q.val) % (n + 1) = q.val := by rw [hr0, zero_add, Nat.mod_eq_of_lt q.isLt]
          have hγq : ((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r = q := Fin.ext (by rw [hγ, hmod])
          rw [hγq]; dsimp only
          split_ifs with h1 h2 h2
          · have hidx : (⟨0 + q.val + 1, h1⟩ : Fin (n + 1)) = ⟨q.val + 1, h2⟩ := Fin.ext (by dsimp only; omega)
            dsimp only [sv]; rw [hidx, ← hvq]
          · exfalso; omega
          · exfalso; omega
          · have hqn : q.val = n := by have := q.isLt; omega
            have hq_eq : q = ⟨n, by omega⟩ := Fin.ext hqn
            have h0_eq : (⟨0 + q.val - n, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
            have hv_last : v (sv ⟨n, by omega⟩) = t := by rw [← hq_eq, hvq]
            dsimp only [sv] at hv_last ⊢
            rw [h0_eq, hv_last]; ring
        · by_cases hrn : r.val < n
          · rw [dite_eq_right hr0, dite_eq_left hrn, hvals ⟨r.val, hrn⟩, hvals ⟨r.val - 1, by omega⟩]
            dsimp only
            by_cases hrq : r.val + q.val < n
            · have hmod : (r.val + q.val) % (n + 1) = r.val + q.val := Nat.mod_eq_of_lt (by omega)
              have hγeq : ((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r = ⟨r.val + q.val, by omega⟩ :=
                Fin.ext (by rw [hγ, hmod])
              rw [hγeq]; dsimp only
              rw [dite_eq_left (by omega : r.val + q.val + 1 < n + 1),
                dite_eq_left (by omega : r.val - 1 + q.val + 1 < n + 1),
                dite_eq_left (by omega : r.val + q.val + 1 < n + 1)]
              have heq1 : (⟨r.val - 1 + q.val + 1, by omega⟩ : Fin (n + 1)) = ⟨r.val + q.val, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [heq1]; dsimp only [sv]; ring
            · by_cases hrqeq : r.val + q.val = n
              · have hmod : (r.val + q.val) % (n + 1) = n := by rw [hrqeq, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
                have hγeq : ((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r = ⟨n, Nat.lt_succ_self n⟩ :=
                  Fin.ext (by rw [hγ, hmod])
                rw [hγeq]; dsimp only
                rw [dite_eq_right (by omega : ¬(r.val + q.val + 1 < n + 1)),
                  dite_eq_left (by omega : r.val - 1 + q.val + 1 < n + 1),
                  dite_eq_right (by omega : ¬(n + 1 < n + 1))]
                have heq1 : (⟨r.val + q.val - n, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.succ_pos n⟩ := Fin.ext (by dsimp only; omega)
                have heq2 : (⟨r.val - 1 + q.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]; dsimp only [sv]; ring
              · have hmod : (r.val + q.val) % (n + 1) = r.val + q.val - (n + 1) := by
                  have h1 : r.val + q.val - (n + 1) < n + 1 := by have := q.isLt; omega
                  conv_lhs => rw [show r.val + q.val = (r.val + q.val - (n + 1)) + (n + 1) by omega]
                  rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
                have hγeq : ((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r = ⟨r.val + q.val - (n + 1), by have := q.isLt; omega⟩ :=
                  Fin.ext (by rw [hγ, hmod])
                rw [hγeq]; dsimp only
                rw [dite_eq_right (by omega : ¬(r.val + q.val + 1 < n + 1)),
                  dite_eq_right (by omega : ¬(r.val - 1 + q.val + 1 < n + 1)),
                  dite_eq_left (by have := q.isLt; omega : (r.val + q.val - (n + 1)) + 1 < n + 1)]
                have heq1 : (⟨r.val + q.val - n, by omega⟩ : Fin (n + 1)) = ⟨r.val + q.val - (n + 1) + 1, by have := q.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
                have heq2 : (⟨r.val - 1 + q.val - n, by omega⟩ : Fin (n + 1)) = ⟨r.val + q.val - (n + 1), by have := q.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
                rw [heq1, heq2]; dsimp only [sv]; ring
          · have hr_eq : r.val = n := by have := r.isLt; omega
            rw [dite_eq_right hr0, dite_eq_right hrn, hvals ⟨n - 1, by omega⟩]
            dsimp only
            by_cases hq0 : q.val = 0
            · have hmod : (r.val + q.val) % (n + 1) = n := by rw [hr_eq, hq0, add_zero, Nat.mod_eq_of_lt (Nat.lt_succ_self n)]
              have hγeq : ((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r = ⟨n, Nat.lt_succ_self n⟩ :=
                Fin.ext (by rw [hγ, hmod])
              rw [hγeq]; dsimp only
              rw [dite_eq_left (by omega : n - 1 + q.val + 1 < n + 1),
                dite_eq_right (by omega : ¬(n + 1 < n + 1))]
              have heq1 : (⟨n - 1 + q.val + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp only; omega)
              have hq_eq : q = ⟨0, Nat.succ_pos n⟩ := Fin.ext hq0
              have hv0' : v (sv ⟨0, Nat.succ_pos n⟩) = t := by rw [← hq_eq, hvq]
              dsimp only [sv] at hv0' ⊢
              rw [heq1, hv0']; ring
            · have hmod : (r.val + q.val) % (n + 1) = q.val - 1 := by
                have h1 : q.val - 1 < n + 1 := by have := q.isLt; omega
                conv_lhs => rw [show r.val + q.val = (q.val - 1) + (n + 1) by omega]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt h1]
              have hγeq : ((gammaN (n + 1) (Nat.succ_pos n)) ^ q.val) r = ⟨q.val - 1, by have := q.isLt; omega⟩ :=
                Fin.ext (by rw [hγ, hmod])
              rw [hγeq]; dsimp only
              rw [dite_eq_right (by omega : ¬(n - 1 + q.val + 1 < n + 1)),
                dite_eq_left (by have := q.isLt; omega : (q.val - 1) + 1 < n + 1)]
              have heq1 : (⟨n - 1 + q.val - n, by omega⟩ : Fin (n + 1)) = ⟨q.val - 1, by have := q.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
              have heq2 : (⟨q.val - 1 + 1, by have := q.isLt; omega⟩ : Fin (n + 1)) = q := Fin.ext (by dsimp only; omega)
              rw [heq1, heq2, hvq]; dsimp only [sv]; ring
      obtain ⟨σ, hσ⟩ := hshift
      change ((∀ i, 0 < v i ∧ v i < 1) ∧ P (circGaps (Nat.succ_pos n) v)) ↔
          ((∀ i, 0 < u i ∧ u i < 1) ∧ Function.Injective u ∧ P (gaps0 hn u))
      simp [hv01, hu01, huinj, hσ, hPperm]
    rw [measure_congr hiff_ae]
    have hmap := Measure.map_apply (μ := unifN n) hrot_mp.measurable hB_meas
    rw [hrot_mp.map_eq] at hmap; exact hmap.symm
  rw [lintegral_congr_ae (hae_t.mono hslice), lintegral_const, measure_univ, mul_one]

lemma exp_simplex_lhs {n : ℕ} (hn : 1 ≤ n)
    {P : (Fin (n + 1) → ℝ) → Prop}
    (hPm : MeasurableSet {g : Fin (n + 1) → ℝ | P g})
    (hPperm : ∀ (g : Fin (n + 1) → ℝ) (σ : G (n + 1)), P (g ∘ σ) ↔ P g) :
    (unifN (n + 1)) {v : Fin (n + 1) → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧ P (circGaps (Nat.succ_pos n) v)} =
    (n.factorial : ℝ≥0∞) *
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
        {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)} := by
  let volN := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  let target : ℝ≥0∞ := (n.factorial : ℝ≥0∞) *
    volN {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)}
  have hSimp_meas := measurableSet_simpEvent (n := n) hPm
  rw [exp_simplex_step1a hn hPm hPperm]
  let B0 : Set (Fin n → ℝ) := {w | (∀ i, 0 < w i ∧ w i < 1) ∧ Function.Injective w ∧ P (gaps0 hn w)}
  let Ch : G n → Set (Fin n → ℝ) := fun σ => {w | (∀ i, 0 < w i ∧ w i < 1) ∧ StrictMono (w ∘ σ) ∧ P (gaps0 hn w)}
  have hB0_eq : B0 = ⋃ σ : G n, Ch σ := by
    ext w; simp only [B0, Ch, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro ⟨h01, hinj, hP⟩
      exact ⟨Tuple.sort w, h01, (Tuple.monotone_sort w).strictMono_of_injective (hinj.comp (Tuple.sort w).injective), hP⟩
    · rintro ⟨σ, h01, hst, hP⟩
      refine ⟨h01, fun i j h => ?_, hP⟩
      have := hst.injective (show (w ∘ σ) (σ⁻¹ i) = (w ∘ σ) (σ⁻¹ j) by simpa using h)
      exact σ⁻¹.injective this
  have hCh_disj : Pairwise fun σ₁ σ₂ : G n => Disjoint (Ch σ₁) (Ch σ₂) := by
    intro σ₁ σ₂ hne
    rw [Set.disjoint_left]; intro w h1 h2
    apply hne; exact Equiv.ext fun i => by
      have hperm : (List.ofFn (w ∘ σ₁)).Perm (List.ofFn (w ∘ σ₂)) :=
        (Equiv.Perm.ofFn_comp_perm σ₁ w).trans (Equiv.Perm.ofFn_comp_perm σ₂ w).symm
      have heq := hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
        (List.pairwise_iff_getElem.mpr fun a b _ _ hab => by simp; exact h1.2.1.monotone (Fin.mk_le_mk.mpr hab.le))
        (List.pairwise_iff_getElem.mpr fun a b _ _ hab => by simp; exact h2.2.1.monotone (Fin.mk_le_mk.mpr hab.le))
      have hi := congrArg (fun l : List ℝ => l[i.val]?) heq
      have hwi : w (σ₁ i) = w (σ₂ i) := by simpa [i.isLt] using hi
      have hwinj : Function.Injective w := fun a b h => σ₁⁻¹.injective (h1.2.1.injective (by simpa using h))
      exact hwinj hwi
  have hCh_meas : ∀ σ : G n, MeasurableSet (Ch σ) := fun σ => by
    have h1 : MeasurableSet {w : Fin n → ℝ | ∀ i, 0 < w i ∧ w i < 1} := by
      have heq : {w : Fin n → ℝ | ∀ i, 0 < w i ∧ w i < 1} =
          ⋂ i : Fin n, ({w | 0 < w i} ∩ {w | w i < 1}) := by ext w; simp
      rw [heq]
      exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
        (measurableSet_lt (measurable_pi_apply i) measurable_const)
    have h2 : MeasurableSet {w : Fin n → ℝ | StrictMono (w ∘ σ)} := by
      have heq : {w : Fin n → ℝ | StrictMono (w ∘ σ)} =
          ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i < j, {w | w (σ i) < w (σ j)} := by
        ext w; simp [StrictMono]
      rw [heq]; exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
    have heq : Ch σ = {w : Fin n → ℝ | ∀ i, 0 < w i ∧ w i < 1} ∩
        ({w : Fin n → ℝ | StrictMono (w ∘ σ)} ∩ (gaps0 hn ⁻¹' {g | P g})) := by ext w; simp [Ch]
    rw [heq]; exact h1.inter (h2.inter (measurable_gaps0 hn hPm))
  have hCh_eq : ∀ σ : G n, unifN n (Ch σ) = unifN n (Ch 1) := fun σ => by
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin n => unif1) σ⁻¹
    have heval : ∀ (w : Fin n → ℝ) (i : Fin n),
        (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ⁻¹ w) i = w (σ i) := fun w i => by
      simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.Perm.inv_def]
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ⁻¹) ⁻¹' (Ch 1) = Ch σ := by
      ext w; simp only [Set.mem_preimage, Ch, Set.mem_ofPred_eq]
      have heq_fun : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) σ⁻¹ w) = w ∘ σ :=
        funext (heval w)
      rw [heq_fun]
      have h01 : (∀ i : Fin n, 0 < w (σ i) ∧ w (σ i) < 1) ↔ (∀ i : Fin n, 0 < w i ∧ w i < 1) :=
        ⟨fun h i => by simpa using h (σ⁻¹ i), fun h i => h (σ i)⟩
      have hgp : gaps0 hn (w ∘ σ) = gaps0 hn w := funext fun i => by
        dsimp only [gaps0]; simp_rw [sort_perm_eq]
      simp [h01, hgp]
    rw [← hpre, unifN, ← Measure.map_apply hmp.measurable (hCh_meas 1), hmp.map_eq]
  change unifN n B0 = target
  rw [hB0_eq, measure_iUnion hCh_disj hCh_meas]
  simp_rw [hCh_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  congr 1
  have hCh1_vol : unifN n (Ch 1) = volN (Ch 1) := by
    have hrestrict : unifN n = volN.restrict (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) := by
      unfold unifN
      refine Measure.pi_eq fun s hs => ?_
      rw [Measure.restrict_apply (MeasurableSet.univ_pi hs),
        show (Set.univ.pi s) ∩ (Set.univ.pi fun _ : Fin n => Set.Icc (0 : ℝ) 1) =
          Set.univ.pi fun i => s i ∩ Set.Icc (0 : ℝ) 1 by ext x; simp [Set.mem_pi, forall_and, Pi.le_def],
        Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => by rw [unif1, Measure.restrict_apply (hs i)]
    rw [hrestrict, Measure.restrict_apply (hCh_meas 1)]
    congr 1; apply Set.inter_eq_left.mpr
    intro w hw i _; exact ⟨(hw.1 i).1.le, (hw.1 i).2.le⟩
  rw [hCh1_vol]
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun w i =>
    if h : i.val = 0 then w i else w i - w ⟨i.val - 1, by omega⟩
  have hT_pre : T ⁻¹' {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)} = Ch 1 := by
    ext w; simp only [Set.mem_preimage, Ch, Set.mem_ofPred_eq]
    have hsumT : ∀ m : ℕ, ∀ hm : m < n, ∑ i ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ m), T w i = w ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hf : Finset.univ.filter (fun j : Fin n => j.val ≤ 0) = {⟨0, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hf, Finset.sum_singleton]; simp [T]
      | succ m ihm =>
        intro hm
        have hf : Finset.univ.filter (fun j : Fin n => j.val ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter fun j : Fin n => j.val ≤ m) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
        have hnot : (⟨m + 1, hm⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val ≤ m) := by simp
        rw [hf, Finset.sum_insert hnot, ihm (by omega)]
        simp [T]
    have hsum_all : ∑ i : Fin n, T w i = w ⟨n - 1, by omega⟩ := by
      have hf : Finset.univ.filter (fun j : Fin n => j.val ≤ n - 1) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := j.isLt; omega
      rw [← hf]; exact hsumT (n - 1) (by omega)
    have hsort_id : StrictMono w → Tuple.sort w = 1 := fun hst => by
      have hperm : (List.ofFn (w ∘ Tuple.sort w)).Perm (List.ofFn w) := Equiv.Perm.ofFn_comp_perm _ w
      have heq := hperm.eq_of_pairwise (fun _ _ _ _ a b => le_antisymm a b)
        (List.pairwise_iff_getElem.mpr fun a b _ _ hab => by simp; exact Tuple.monotone_sort w (Fin.mk_le_mk.mpr hab.le))
        (List.pairwise_iff_getElem.mpr fun a b _ _ hab => by simp; exact hst.monotone (Fin.mk_le_mk.mpr hab.le))
      exact Equiv.ext fun i => by
        have hi := congrArg (fun l : List ℝ => l[i.val]?) heq
        have hwi : w (Tuple.sort w i) = w i := by simpa [i.isLt] using hi
        exact hst.injective hwi
    have hgap_eq : StrictMono w → extSimp (T w) = gaps0 hn w := fun hst => by
      have hsid := hsort_id hst
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [extSimp, Fin.snoc_last, hsum_all, gaps0, Fin.val_last, hsid, Equiv.Perm.one_apply]
        rw [dite_eq_right (by omega : ¬n = 0), dite_eq_right (lt_irrefl n)]
      · simp only [extSimp, Fin.snoc_castSucc, T, gaps0, Fin.val_castSucc, hsid, Equiv.Perm.one_apply]
        by_cases hj0 : j.val = 0
        · rw [dite_eq_left hj0, dite_eq_left hj0]; congr 1; exact Fin.ext hj0
        · rw [dite_eq_right hj0, dite_eq_right hj0, dite_eq_left j.isLt]
    constructor
    · intro ⟨hpos, hsum1, hP⟩
      have hst : StrictMono w := by
        intro i j hij
        have h1 : w i = ∑ r ∈ Finset.univ.filter (fun x : Fin n => x.val ≤ i.val), T w r := (hsumT i.val i.isLt).symm
        have h2 : w j = ∑ r ∈ Finset.univ.filter (fun x : Fin n => x.val ≤ j.val), T w r := (hsumT j.val j.isLt).symm
        rw [h1, h2]
        have hsub : Finset.univ.filter (fun x : Fin n => x.val ≤ i.val) ⊆ Finset.univ.filter (fun x : Fin n => x.val ≤ j.val) :=
          fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.trans hij.le⟩
        have hj_in : j ∈ Finset.univ.filter (fun x : Fin n => x.val ≤ j.val) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        have hj_not : j ∉ Finset.univ.filter (fun x : Fin n => x.val ≤ i.val) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]; exact hij
        exact Finset.sum_lt_sum_of_subset hsub hj_in hj_not (hpos j) (fun r _ _ => (hpos r).le)
      have h01 : ∀ i : Fin n, 0 < w i ∧ w i < 1 := fun i => by
        have h0 : 0 < w ⟨0, hn⟩ := by simpa [T] using hpos ⟨0, hn⟩
        have hlast : w ⟨n - 1, by omega⟩ < 1 := by rwa [← hsum_all]
        exact ⟨lt_of_lt_of_le h0 (hst.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))),
          lt_of_le_of_lt (hst.monotone (Fin.mk_le_mk.mpr (by have := i.isLt; omega))) hlast⟩
      exact ⟨h01, by simpa using hst, by rwa [← hgap_eq hst]⟩
    · intro ⟨h01, hst, hP⟩
      have hst' : StrictMono w := by simpa using hst
      have hpos : ∀ i : Fin n, 0 < T w i := fun i => by
        dsimp only [T]; split_ifs with hi0
        · exact (h01 i).1
        · exact sub_pos.mpr (hst' (Fin.mk_lt_mk.mpr (by omega)))
      exact ⟨hpos, by rw [hsum_all]; exact (h01 _).2, by rwa [hgap_eq hst']⟩
  rw [← hT_pre, ← Measure.map_apply (vol_diff_mp n).measurable hSimp_meas, (vol_diff_mp n).map_eq]

lemma exp_simplex_rhs {n : ℕ}
    {P : (Fin (n + 1) → ℝ) → Prop}
    (hPm : MeasurableSet {g : Fin (n + 1) → ℝ | P g}) :
    (Measure.pi (fun _ : Fin (n + 1) => exp1))
      {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ P (fun i => x i / ∑ j : Fin (n + 1), x j)} =
    (n.factorial : ℝ≥0∞) *
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
        {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)} := by
  classical
  have : IsProbabilityMeasure exp1 := exp1_isProb
  let volN := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  let target : ℝ≥0∞ := (n.factorial : ℝ≥0∞) *
    volN {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)}
  have hSimp_meas := measurableSet_simpEvent (n := n) hPm
  let Eset : Set (Fin (n + 1) → ℝ) := {x | (∀ i, 0 < x i) ∧ P (fun i => x i / ∑ j : Fin (n + 1), x j)}
  have hE_meas : MeasurableSet Eset := by
    have heq : Eset = (⋂ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | 0 < x i}) ∩
        ((fun x : Fin (n + 1) → ℝ => fun i => x i / ∑ j : Fin (n + 1), x j) ⁻¹' {g | P g}) := by
      ext x; simp [Eset]
    rw [heq]
    exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      ((measurable_pi_iff.mpr fun i => (measurable_pi_apply i).div
        (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)) hPm)
  change (Measure.pi (fun _ : Fin (n + 1) => exp1)) Eset = target
  rw [← lintegral_indicator_one hE_meas]
  change ∫⁻ x, Eset.indicator (fun _ => (1 : ℝ≥0∞)) x ∂(Measure.pi (fun _ : Fin (n + 1) => exp1)) = target
  rw [lintegral_pi_exp1 (n + 1) _ (measurable_const.indicator hE_meas)]
  let eL := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmpL : MeasurePreserving eL (Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ)))
      (volume.prod volN) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) (Fin.last n)
  let Ψ : (Fin (n + 1) → ℝ) → ℝ≥0∞ := fun x =>
    if ∀ i : Fin (n + 1), 0 < x i then
      Eset.indicator (fun _ => (1 : ℝ≥0∞)) x * ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1), x i))
    else 0
  have hΨ_meas : Measurable Ψ := by
    have hpos_m : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 < x i} := by
      have heq : {x : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 < x i} =
          ⋂ i : Fin (n + 1), {x | 0 < x i} := by ext x; simp
      rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact Measurable.ite hpos_m
      ((measurable_const.indicator hE_meas).mul (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).neg)))
      measurable_const
  have h1 := hmpL.lintegral_comp_emb eL.measurableEmbedding (fun p => Ψ (eL.symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  change ∫⁻ x, Ψ x ∂(Measure.pi (fun _ : Fin (n + 1) => (volume : Measure ℝ))) = target
  rw [h1, lintegral_prod_symm (fun p => Ψ (eL.symm p)) (hΨ_meas.comp eL.symm.measurable).aemeasurable]
  have htrans : ∀ y : Fin n → ℝ,
      ∫⁻ t : ℝ, Ψ (eL.symm (t, y)) ∂volume =
      ∫⁻ s : ℝ, (if 0 < s ∧ (∀ i : Fin n, 0 < y i) ∧ (∑ i : Fin n, y i) < s ∧
          P (extSimp (fun i : Fin n => y i / s)) then ENNReal.ofReal (Real.exp (-s)) else 0) ∂volume := fun y => by
    have h2 := lintegral_sub_right_eq_self (μ := volume) (fun t : ℝ => Ψ (eL.symm (t, y))) (∑ i : Fin n, y i)
    rw [← h2]
    refine lintegral_congr fun s => ?_
    have hlast : eL.symm (s - ∑ i, y i, y) (Fin.last n) = s - ∑ i, y i :=
      congrArg Prod.fst (eL.apply_symm_apply (s - ∑ i, y i, y))
    have hcast : ∀ i : Fin n, eL.symm (s - ∑ i, y i, y) i.castSucc = y i := fun i => by
      have h' : eL.symm (s - ∑ j, y j, y) ((Fin.last n).succAbove i) = y i :=
        congrFun (congrArg Prod.snd (eL.apply_symm_apply (s - ∑ j, y j, y))) i
      rwa [Fin.succAbove_last] at h'
    have hsum : ∑ i : Fin (n + 1), eL.symm (s - ∑ j, y j, y) i = s := by
      rw [Fin.sum_univ_castSucc, hlast]
      have h3 : ∑ i : Fin n, eL.symm (s - ∑ j, y j, y) i.castSucc = ∑ i : Fin n, y i :=
        Finset.sum_congr rfl fun i _ => hcast i
      rw [h3]; ring
    have hall : (∀ i : Fin (n + 1), 0 < eL.symm (s - ∑ j, y j, y) i) ↔
        ((∀ i : Fin n, 0 < y i) ∧ (∑ i : Fin n, y i) < s) := by
      constructor
      · intro h
        exact ⟨fun i => by simpa [hcast i] using h i.castSucc, by have := h (Fin.last n); rw [hlast] at this; linarith⟩
      · rintro ⟨hy, hs⟩ i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [hlast]; linarith
        · rw [hcast j]; exact hy j
    dsimp only [Ψ]
    by_cases hcond : (∀ i : Fin n, 0 < y i) ∧ (∑ i : Fin n, y i) < s
    · have hspos : 0 < s := lt_of_le_of_lt (Finset.sum_nonneg fun i _ => (hcond.1 i).le) hcond.2
      have hnorm : (fun i : Fin (n + 1) => eL.symm (s - ∑ j, y j, y) i / ∑ j, eL.symm (s - ∑ j, y j, y) j) =
          extSimp (fun i => y i / s) := by
        funext i; rw [hsum]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [hlast, extSimp, Fin.snoc_last, ← Finset.sum_div, sub_div, div_self hspos.ne']
        · simp only [hcast j, extSimp, Fin.snoc_castSucc]
      rw [ite_eq_left (hall.mpr hcond), hsum]
      by_cases hP' : P (extSimp (fun i => y i / s))
      · have hmem : eL.symm (s - ∑ j, y j, y) ∈ Eset := ⟨hall.mpr hcond, by rwa [hnorm]⟩
        rw [Set.indicator_of_mem hmem, one_mul, ite_eq_left ⟨hspos, hcond.1, hcond.2, hP'⟩]
      · have hnot : eL.symm (s - ∑ j, y j, y) ∉ Eset := fun hm => hP' (hnorm ▸ hm.2)
        rw [Set.indicator_of_notMem hnot, zero_mul, ite_eq_right (fun hc => hP' hc.2.2.2)]
    · rw [ite_eq_right (mt hall.mp hcond), ite_eq_right (fun hc => hcond ⟨hc.2.1, hc.2.2.1⟩)]
  simp_rw [htrans]
  have hjoint_meas : Measurable (fun p : (Fin n → ℝ) × ℝ =>
      if 0 < p.2 ∧ (∀ i : Fin n, 0 < p.1 i) ∧ (∑ i : Fin n, p.1 i) < p.2 ∧
        P (extSimp (fun i : Fin n => p.1 i / p.2)) then ENNReal.ofReal (Real.exp (-p.2)) else 0) := by
    refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp measurable_snd.neg)) measurable_const
    have heq : {p : (Fin n → ℝ) × ℝ | 0 < p.2 ∧ (∀ i : Fin n, 0 < p.1 i) ∧ (∑ i : Fin n, p.1 i) < p.2 ∧
          P (extSimp (fun i : Fin n => p.1 i / p.2))} =
        {p | 0 < p.2} ∩ ((⋂ i : Fin n, {p | 0 < p.1 i}) ∩
          ({p | (∑ i : Fin n, p.1 i) < p.2} ∩
           ((fun p : (Fin n → ℝ) × ℝ => extSimp (fun i => p.1 i / p.2)) ⁻¹' {g | P g}))) := by
      ext p; simp
    rw [heq]
    refine (measurableSet_lt measurable_const measurable_snd).inter
      ((MeasurableSet.iInter fun i => measurableSet_lt measurable_const ((measurable_pi_apply i).comp measurable_fst)).inter
        ((measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ => (measurable_pi_apply i).comp measurable_fst) measurable_snd).inter ?_))
    exact (measurable_extSimp.comp (measurable_pi_iff.mpr fun i => ((measurable_pi_apply i).comp measurable_fst).div measurable_snd)) hPm
  rw [lintegral_lintegral_swap hjoint_meas.aemeasurable]
  have hinner_s : ∀ s : ℝ,
      (∫⁻ y : Fin n → ℝ, (if 0 < s ∧ (∀ i : Fin n, 0 < y i) ∧ (∑ i : Fin n, y i) < s ∧
          P (extSimp (fun i : Fin n => y i / s)) then ENNReal.ofReal (Real.exp (-s)) else 0) ∂volN) =
      (Set.Ioi (0 : ℝ)).indicator (fun s => ENNReal.ofReal (s ^ n * Real.exp (-s)) *
        volN {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)}) s := fun s => by
    by_cases hs : 0 < s
    · rw [Set.indicator_of_mem hs]
      have hF_meas : Measurable (fun y : Fin n → ℝ =>
          if 0 < s ∧ (∀ i : Fin n, 0 < y i) ∧ (∑ i : Fin n, y i) < s ∧
            P (extSimp (fun i : Fin n => y i / s)) then ENNReal.ofReal (Real.exp (-s)) else 0) :=
        hjoint_meas.comp (measurable_id.prodMk measurable_const)
      rw [vol_smul_pi n hs _ hF_meas]
      have hsimp : ∀ z : Fin n → ℝ,
          (if 0 < s ∧ (∀ i : Fin n, 0 < s * z i) ∧ (∑ i : Fin n, s * z i) < s ∧
            P (extSimp (fun i : Fin n => s * z i / s)) then ENNReal.ofReal (Real.exp (-s)) else 0) =
          ENNReal.ofReal (Real.exp (-s)) *
            {z : Fin n → ℝ | (∀ i, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)}.indicator (fun _ => 1) z := fun z => by
        have hpos : (∀ i : Fin n, 0 < s * z i) ↔ ∀ i : Fin n, 0 < z i :=
          ⟨fun h i => pos_of_mul_pos_right (h i) hs.le, fun h i => mul_pos hs (h i)⟩
        have hsum : (∑ i : Fin n, s * z i) < s ↔ (∑ i : Fin n, z i) < 1 := by
          rw [← Finset.mul_sum]; exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
        have hdiv : (fun i : Fin n => s * z i / s) = z := funext fun i => mul_div_cancel_left₀ (z i) hs.ne'
        by_cases hz : (∀ i : Fin n, 0 < z i) ∧ (∑ i : Fin n, z i) < 1 ∧ P (extSimp z)
        · rw [ite_eq_left ⟨hs, hpos.mpr hz.1, hsum.mpr hz.2.1, by rw [hdiv]; exact hz.2.2⟩,
            Set.indicator_of_mem hz, mul_one]
        · rw [ite_eq_right (fun hc => hz ⟨hpos.mp hc.2.1, hsum.mp hc.2.2.1, by rw [← hdiv]; exact hc.2.2.2⟩),
            Set.indicator_of_notMem hz, mul_zero]
      rw [lintegral_congr hsimp, lintegral_const_mul _ (measurable_const.indicator hSimp_meas),
        lintegral_indicator hSimp_meas, setLIntegral_one, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hs.le n)]
    · rw [Set.indicator_of_notMem hs]
      simp [hs]
  have hmeas_s : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ n * Real.exp (-s))) :=
    ENNReal.measurable_ofReal.comp ((measurable_id.pow_const n).mul
      (Real.continuous_exp.measurable.comp measurable_neg))
  rw [lintegral_congr hinner_s, lintegral_indicator measurableSet_Ioi,
    lintegral_mul_const _ hmeas_s, lintegral_pow_mul_exp_neg n]

lemma exp_simplex_identity {n : ℕ} (hn : 1 ≤ n)
    {P : (Fin (n + 1) → ℝ) → Prop}
    (hPm : MeasurableSet {g : Fin (n + 1) → ℝ | P g})
    (hPperm : ∀ (g : Fin (n + 1) → ℝ) (σ : G (n + 1)), P (g ∘ σ) ↔ P g) :
    (unifN (n + 1)) {v : Fin (n + 1) → ℝ | (∀ i, 0 < v i ∧ v i < 1) ∧ P (circGaps (Nat.succ_pos n) v)} =
    (Measure.pi (fun _ : Fin (n + 1) => exp1))
      {x : Fin (n + 1) → ℝ | (∀ i, 0 < x i) ∧ P (fun i => x i / ∑ j : Fin (n + 1), x j)} :=
  (exp_simplex_lhs hn hPm hPperm).trans (exp_simplex_rhs hPm).symm

end TothMixing
end
