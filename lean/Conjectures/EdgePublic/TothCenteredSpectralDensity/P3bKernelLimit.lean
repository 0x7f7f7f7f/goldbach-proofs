import Mathlib
import Conjectures.EdgePublic.TothRefreshedDiagramPath
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1Frobenius
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1bCauchy
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1cEigen
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P1dEq65
import Conjectures.EdgePublic.TothCenteredSpectralDensity.P3aCoupling
noncomputable section

open MeasureTheory Filter Topology Equiv TothP1 TothP1B TothP1C TothP1D RefreshPath
open scoped Classical BigOperators

namespace TothP3

/-! ### Section C: Uniform convergence `Kperm N → K` on `Test f` -/

lemma cycNorm_mul_swap_disjoint {n : ℕ} (hn : 1 ≤ n) (σ : G n)
    (orb : Fin (orbits σ).card ≃ {C // C ∈ orbits σ})
    (hlt : ∀ i : Fin (orbits σ).card, cycNorm n σ i.1 = ((orb i).1.card : ℝ) / (n : ℝ))
    (hge : ∀ i : ℕ, (orbits σ).card ≤ i → cycNorm n σ i = 0)
    {i j : Fin (orbits σ).card} (hij : i ≠ j)
    {a b : Fin n} (ha : a ∈ (orb i).1) (hb : b ∈ (orb j).1) :
    cycNorm n (σ * Equiv.swap a b) = rank (join (cycNorm n σ) i.1 j.1) := by
  have horb_a : orbitOf σ a = (orb i).1 := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (orb i).2
    rw [← hx] at ha ⊢
    exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp ha).symm
  have horb_b : orbitOf σ b = (orb j).1 := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (orb j).2
    rw [← hx] at hb ⊢
    exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp hb).symm
  have hne_orb : (orb i).1 ≠ (orb j).1 := fun h => hij (orb.injective (Subtype.ext h))
  have hns : ¬ σ.SameCycle a b := fun hsc => hne_orb (horb_a.symm.trans ((orbitOf_eq_of_sameCycle hsc).trans horb_b))
  have horb_eq := orbits_mul_swap_disjoint σ hns
  rw [horb_a, horb_b] at horb_eq
  have hdisj : Disjoint (orb i).1 (orb j).1 := orbitOf_disjoint_of_ne (orb i).2 (orb j).2 hne_orb
  have hunion_notin : (orb i).1 ∪ (orb j).1 ∉ ((orbits σ).erase (orb i).1).erase (orb j).1 := by
    intro hmem
    have hmem' := Finset.mem_of_mem_erase hmem
    have hne1 := (Finset.mem_erase.mp hmem').1
    have hC := Finset.mem_of_mem_erase hmem'
    have hdisj1 := orbitOf_disjoint_of_ne hC (orb i).2 hne1
    exact Finset.disjoint_left.mp hdisj1 (Finset.mem_union_left _ ha) ha
  have hF_swap : cycFinsupp (σ * Equiv.swap a b) =
      Finsupp.single ((orb i).1.card + (orb j).1.card) 1 +
      ∑ u ∈ (Finset.univ.erase i).erase j, Finsupp.single (orb u).1.card 1 := by
    unfold cycFinsupp
    rw [horb_eq, Finset.sum_insert hunion_notin, Finset.card_union_of_disjoint hdisj]
    congr 1
    refine Finset.sum_bij (fun C hC => orb.symm ⟨C, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)⟩)
      (fun C hC => by
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun h => (Finset.mem_erase.mp hC).1 (by have := congrArg (fun u => (orb u).1) h; simpa using this),
                fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hC)).1
                  (by have := congrArg (fun u => (orb u).1) h; simpa using this),
                Finset.mem_univ _⟩)
      (fun C₁ _ C₂ _ h => congrArg Subtype.val (orb.symm.injective h))
      (fun u hu => by
        have hne_j : u ≠ j := (Finset.mem_erase.mp hu).1
        have hne_i : u ≠ i := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
        refine ⟨(orb u).1, Finset.mem_erase.mpr ⟨fun h => hne_j (orb.injective (Subtype.ext h)),
          Finset.mem_erase.mpr ⟨fun h => hne_i (orb.injective (Subtype.ext h)), (orb u).2⟩⟩, by simp⟩)
      (fun C _ => by simp)
  have hx_state := cycNorm_state hn σ
  refine rank_eq_of_posMultiset_eq (Sx := Finset.range (orbits (σ * Equiv.swap a b)).card)
    (Sy := Finset.range (orbits σ).card)
    (cycRaw_nonneg n (σ * Equiv.swap a b))
    (join_nn hx_state.2.1 i.1 j.1)
    (fun u hu => by unfold cycRaw; rw [dite_eq_right (mt Finset.mem_range.mpr hu)])
    (fun u hu => by
      have hu_ge : (orbits σ).card ≤ u := by simpa [Finset.mem_range] using hu
      have h1 : u ≠ i.1 := by omega
      have h2 : u ≠ j.1 := by omega
      simp [RefreshPath.join, h1, h2, hge u hu_ge]) ?_
  rw [cycRaw_posMultiset hn (σ * Equiv.swap a b), hF_swap, Finsupp.mapDomain_add,
    Finsupp.mapDomain_single, mapDomain_finset_sum]
  have hfilt : (Finset.range (orbits σ).card).filter (fun u => 0 < join (cycNorm n σ) i.1 j.1 u) =
      (Finset.range (orbits σ).card).erase j.1 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    constructor
    · rintro ⟨hu, hpos⟩
      refine ⟨fun heq => by subst heq; simp [RefreshPath.join, show j.1 ≠ i.1 from fun h => hij (Fin.ext h.symm)] at hpos, hu⟩
    · rintro ⟨hne_j, hu⟩
      refine ⟨hu, ?_⟩
      unfold RefreshPath.join
      split_ifs with h1
      · rw [hlt i, hlt j]
        have ci := orbitOf_card_pos σ (orb i).2
        have cj := orbitOf_card_pos σ (orb j).2
        positivity
      · rw [hlt ⟨u, hu⟩]
        have cu := orbitOf_card_pos σ (orb ⟨u, hu⟩).2
        positivity
  rw [hfilt]
  have hi_mem : i.1 ∈ (Finset.range (orbits σ).card).erase j.1 :=
    Finset.mem_erase.mpr ⟨fun h => hij (Fin.ext h), Finset.mem_range.mpr i.2⟩
  rw [← Finset.add_sum_erase _ _ hi_mem]
  congr 1
  · unfold RefreshPath.join; rw [ite_eq_left rfl, hlt i, hlt j, ← add_div, Nat.cast_add]
  · symm
    refine Finset.sum_bij (fun u hu => (⟨u, Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))⟩ : Fin (orbits σ).card))
      (fun u hu => by
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1 (congrArg Fin.val h),
                fun h => (Finset.mem_erase.mp hu).1 (congrArg Fin.val h), Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h => congrArg Fin.val h)
      (fun u hu => by
        have hne_j : u.1 ≠ j.1 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        have hne_i : u.1 ≠ i.1 := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1 (Fin.ext h)
        exact ⟨u.1, Finset.mem_erase.mpr ⟨hne_i, Finset.mem_erase.mpr ⟨hne_j, Finset.mem_range.mpr u.2⟩⟩, Fin.ext rfl⟩)
      (fun u hu => by
        have hne_i : u ≠ i.1 := (Finset.mem_erase.mp hu).1
        have hne_j : u ≠ j.1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
        have hlt_u : u < (orbits σ).card := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
        unfold RefreshPath.join
        rw [ite_eq_right hne_i, ite_eq_right hne_j, hlt ⟨u, hlt_u⟩, Finsupp.mapDomain_single])

lemma cycNorm_mul_swap_sameCycle {n : ℕ} (hn : 1 ≤ n) (σ : G n)
    (orb : Fin (orbits σ).card ≃ {C // C ∈ orbits σ})
    (hlt : ∀ i : Fin (orbits σ).card, cycNorm n σ i.1 = ((orb i).1.card : ℝ) / (n : ℝ))
    (hge : ∀ i : ℕ, (orbits σ).card ≤ i → cycNorm n σ i = 0)
    (i : Fin (orbits σ).card) {a : Fin n} (ha : a ∈ (orb i).1)
    {r : ℕ} (hr1 : 1 ≤ r) (hrlt : r < (orb i).1.card) :
    cycNorm n (σ * Equiv.swap a ((σ ^ r) a)) =
      rank (cut (cycNorm n σ) i.1 ((r : ℝ) / ((orb i).1.card : ℝ))) := by
  have horb_a : orbitOf σ a = (orb i).1 := by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (orb i).2
    rw [← hx] at ha ⊢
    exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp ha).symm
  have hrlt' : r < (orbitOf σ a).card := horb_a.symm ▸ hrlt
  have hab : a ≠ (σ ^ r) a := by
    intro h
    have hpa := orbit_pow_bijection σ a
    have := hpa.1 0 r (by omega) hrlt' (by simpa using h)
    omega
  have hsc := orbits_mul_swap_sameCycle σ hab hr1 hrlt' rfl
  dsimp only at hsc
  obtain ⟨hD1_card, hD2_card, hDne, hD1_notin, hD2_notin, horb_eq⟩ := hsc
  rw [horb_a] at hD1_card hDne hD1_notin hD2_notin horb_eq
  set m := (orb i).1.card
  have hm_pos : 0 < m := orbitOf_card_pos σ (orb i).2
  set t : ℝ := (r : ℝ) / (m : ℝ)
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hrlt.le)⟩
  have hF_swap : cycFinsupp (σ * Equiv.swap a ((σ ^ r) a)) =
      Finsupp.single (m - r) 1 + Finsupp.single r 1 +
      ∑ u ∈ Finset.univ.erase i, Finsupp.single (orb u).1.card 1 := by
    unfold cycFinsupp
    rw [horb_eq, Finset.sum_insert (by simp [hDne, hD1_notin]), Finset.sum_insert hD2_notin,
      hD1_card, hD2_card, add_assoc]
    congr 2
    refine Finset.sum_bij (fun C hC => orb.symm ⟨C, Finset.mem_of_mem_erase hC⟩)
      (fun C hC => Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hC).1 (by have := congrArg (fun u => (orb u).1) h; simpa using this),
         Finset.mem_univ _⟩)
      (fun C₁ _ C₂ _ h => congrArg Subtype.val (orb.symm.injective h))
      (fun u hu => ⟨(orb u).1, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hu).1 (orb.injective (Subtype.ext h)), (orb u).2⟩, by simp⟩)
      (fun C _ => by simp)
  have hx_state := cycNorm_state hn σ
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hcut0 : cut (cycNorm n σ) i.1 t 0 = (r : ℝ) / (n : ℝ) := by
    unfold cut; rw [ite_eq_left rfl, hlt i]; change (r : ℝ) / (m : ℝ) * ((m : ℝ) / (n : ℝ)) = _; field_simp [hm_ne]
  have hcut_i : cut (cycNorm n σ) i.1 t (i.1 + 1) = ((m - r : ℕ) : ℝ) / (n : ℝ) := by
    unfold cut
    rw [ite_eq_right (Nat.succ_ne_zero i.1), Nat.add_sub_cancel, ite_eq_left rfl, hlt i]
    rw [Nat.cast_sub hrlt.le]
    change (1 - (r : ℝ) / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) = _; field_simp [hm_ne]
  refine rank_eq_of_posMultiset_eq (Sx := Finset.range (orbits (σ * Equiv.swap a ((σ ^ r) a))).card)
    (Sy := Finset.range ((orbits σ).card + 1))
    (cycRaw_nonneg n (σ * Equiv.swap a ((σ ^ r) a)))
    (cut_nn hx_state.2.1 i.1 ht_mem)
    (fun u hu => by unfold cycRaw; rw [dite_eq_right (mt Finset.mem_range.mpr hu)])
    (fun u hu => by
      have hu_ge : (orbits σ).card + 1 ≤ u := by simpa [Finset.mem_range] using hu
      have hu0 : u ≠ 0 := by omega
      have hui : u - 1 ≠ i.1 := by omega
      unfold cut; rw [ite_eq_right hu0, ite_eq_right hui, hge (u - 1) (by omega)]) ?_
  rw [cycRaw_posMultiset hn (σ * Equiv.swap a ((σ ^ r) a)), hF_swap, Finsupp.mapDomain_add,
    Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    mapDomain_finset_sum]
  have hfilt : (Finset.range ((orbits σ).card + 1)).filter (fun u => 0 < cut (cycNorm n σ) i.1 t u) =
      Finset.range ((orbits σ).card + 1) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro hu
    by_cases hu0 : u = 0
    · subst hu0; rw [hcut0]; positivity
    · by_cases hui : u - 1 = i.1
      · have hu_eq : u = i.1 + 1 := by omega
        rw [hu_eq, hcut_i]
        have : 0 < m - r := by omega
        positivity
      · unfold cut; rw [ite_eq_right hu0, ite_eq_right hui, hlt ⟨u - 1, by omega⟩]
        have cu := orbitOf_card_pos σ (orb ⟨u - 1, by omega⟩).2
        positivity
  rw [hfilt]
  have h0_mem : 0 ∈ Finset.range ((orbits σ).card + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hi1_mem : i.1 + 1 ∈ (Finset.range ((orbits σ).card + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ hi1_mem, hcut0, hcut_i,
    ← add_assoc, add_comm (Finsupp.single ((r : ℝ) / (n : ℝ)) 1)]
  congr 1
  symm
  refine Finset.sum_bij (fun u hu => (⟨u - 1, by
      have hlt' := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
      have hu0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
      omega⟩ : Fin (orbits σ).card))
    (fun u hu => by
      have hne_i : u ≠ i.1 + 1 := (Finset.mem_erase.mp hu).1
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
      exact Finset.mem_erase.mpr ⟨fun h => hne_i (by have := congrArg Fin.val h; dsimp at this; omega),
        Finset.mem_univ _⟩)
    (fun u₁ hu₁ u₂ hu₂ h => by
      have h1 : u₁ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₁)).1
      have h2 : u₂ ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu₂)).1
      have := congrArg Fin.val h; dsimp at this; omega)
    (fun u hu => by
      have hne_i : u.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
      refine ⟨u.1 + 1, Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_erase.mpr ⟨Nat.succ_ne_zero _, Finset.mem_range.mpr (by omega)⟩⟩,
        Fin.ext (Nat.add_sub_cancel u.1 1)⟩)
    (fun u hu => by
      have hne_i : u ≠ i.1 + 1 := (Finset.mem_erase.mp hu).1
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hu)).1
      have hlt' := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
      have hui : u - 1 ≠ i.1 := by omega
      unfold cut
      rw [ite_eq_right hu0, ite_eq_right hui, hlt ⟨u - 1, by omega⟩, Finsupp.mapDomain_single])

/-- Uniform convergence of finite-`N` random transposition kernel `Kperm N` to `RefreshPath.kernel`
    on any continuous bounded test function `f` (`Test f`)! -/
theorem Kperm_uniform_tendsto_kernel (f : Y → ℝ) (hf : Test f) :
    ∀ ε > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ σ : G n,
      |Kperm n (f ∘ cycNorm n) σ - kernel f (cycNorm n σ)| ≤ ε := by
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := modulus hf.1 (show (0 : ℝ) < ε / 4 by linarith)
  obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / δ)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (8 / ε)
  refine ⟨max 2 (max N1 N2), le_max_left _ _, fun n hn σ => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1n_le_δ : 1 / (n : ℝ) ≤ δ := by
    have hgt : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN1 (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)))
    rw [div_lt_iff₀ hδ] at hgt
    rw [div_le_iff₀ hn_pos]; linarith
  have h2n_le_ε : 2 / (n : ℝ) ≤ ε / 4 := by
    have hgt : 8 / ε < (n : ℝ) := lt_of_lt_of_le hN2 (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
    rw [div_lt_iff₀ hε] at hgt
    rw [div_le_iff₀ hn_pos]; linarith
  obtain ⟨orb, hlt, hge⟩ := exists_sorted_orbits hn1 σ
  set x := cycNorm n σ
  have hx_state : State x := cycNorm_state hn1 σ
  let k := (orbits σ).card
  -- Step 1: compare Kperm with raw 1/n^2 normalization
  let rawSum : ℝ := ∑ p ∈ offDiagPairs n, f (cycNorm n (σ * Equiv.swap p.1 p.2))
  have hraw_bd : |rawSum| ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    calc |rawSum|
        ≤ ∑ p ∈ offDiagPairs n, |f (cycNorm n (σ * Equiv.swap p.1 p.2))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ offDiagPairs n, (1 : ℝ) := Finset.sum_le_sum fun p _ => hf.2 _
      _ = ((offDiagPairs n).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (n : ℝ) * ((n : ℝ) - 1) := by rw [card_offDiagPairs, Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one]
  have hstep1 : |Kperm n (f ∘ cycNorm n) σ - (1 / (n : ℝ) ^ 2) * rawSum| ≤ 1 / (n : ℝ) := by
    have hK : Kperm n (f ∘ cycNorm n) σ = (1 / ((n : ℝ) * ((n : ℝ) - 1))) * rawSum := by
      unfold Kperm; rfl
    rw [hK, ← sub_mul, abs_mul]
    have hdiff_nn : 0 ≤ 1 / ((n : ℝ) * ((n : ℝ) - 1)) - 1 / (n : ℝ) ^ 2 := by
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [abs_of_nonneg hdiff_nn]
    calc (1 / ((n : ℝ) * ((n : ℝ) - 1)) - 1 / (n : ℝ) ^ 2) * |rawSum|
        ≤ (1 / ((n : ℝ) * ((n : ℝ) - 1)) - 1 / (n : ℝ) ^ 2) * ((n : ℝ) * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hraw_bd hdiff_nn
      _ = 1 / (n : ℝ) := by
          have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            linarith
          field_simp [hn_pos.ne', hn1_ne]
          ring
  -- Step 2: expand rawSum by pairs of orbits (i, j) : Fin k × Fin k
  let block (i j : Fin k) : Finset (Fin n × Fin n) := ((orb i).1 ×ˢ (orb j).1).filter (fun p => p.1 ≠ p.2)
  have hpart : offDiagPairs n = Finset.univ.biUnion (fun ij : Fin k × Fin k => block ij.1 ij.2) := by
    ext ⟨a, b⟩
    simp only [offDiagPairs, block, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · intro hab
      let ia := orb.symm ⟨orbitOf σ a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
      let ib := orb.symm ⟨orbitOf σ b, Finset.mem_image_of_mem _ (Finset.mem_univ b)⟩
      refine ⟨(ia, ib), ⟨?_, ?_⟩, hab⟩
      · have : (orb ia).1 = orbitOf σ a := by simp [ia]
        rw [this]; exact self_mem_orbitOf σ a
      · have : (orb ib).1 = orbitOf σ b := by simp [ib]
        rw [this]; exact self_mem_orbitOf σ b
    · rintro ⟨_, _, hab⟩; exact hab
  have hdisj : ((Finset.univ : Finset (Fin k × Fin k)) : Set (Fin k × Fin k)).PairwiseDisjoint
      (fun ij => block ij.1 ij.2) := by
    intro ij₁ _ ij₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    have ha1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
    have hb1 := (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
    have ha2 := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
    have hb2 := (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
    have hi_eq : ij₁.1 = ij₂.1 := by
      by_contra h
      have hd := orbitOf_disjoint_of_ne (orb ij₁.1).2 (orb ij₂.1).2 (fun heq => h (orb.injective (Subtype.ext heq)))
      exact Finset.disjoint_left.mp hd ha1 ha2
    have hj_eq : ij₁.2 = ij₂.2 := by
      by_contra h
      have hd := orbitOf_disjoint_of_ne (orb ij₁.2).2 (orb ij₂.2).2 (fun heq => h (orb.injective (Subtype.ext heq)))
      exact Finset.disjoint_left.mp hd hb1 hb2
    exact hne (Prod.ext hi_eq hj_eq)
  have hraw_decomp : (1 / (n : ℝ) ^ 2) * rawSum =
      ∑ i : Fin k, ∑ j : Fin k,
        if i = j then
          (x i.1) ^ 2 * ((1 / ((orb i).1.card : ℝ)) *
            ∑ r ∈ Finset.Ico 1 (orb i).1.card, f (rank (cut x i.1 ((r : ℝ) / ((orb i).1.card : ℝ)))))
        else
          x i.1 * x j.1 * f (rank (join x i.1 j.1)) := by
    dsimp only [rawSum]
    rw [hpart, Finset.sum_biUnion hdisj, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      set m := (orb i).1.card
      have hm_pos : 0 < m := orbitOf_card_pos σ (orb i).2
      have hblock_sum : ∑ p ∈ block i i, f (cycNorm n (σ * Equiv.swap p.1 p.2)) =
          ∑ a ∈ (orb i).1, ∑ r ∈ Finset.Ico 1 m, f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) := by
        have h1 : block i i = ((orb i).1.sigma (fun a => (orb i).1.erase a)).image (fun q => (q.1, q.2)) := by
          ext ⟨a, b⟩
          simp only [block, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Finset.mem_sigma,
            Finset.mem_erase, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨⟨a, b⟩, ⟨ha, hab.symm, hb⟩, rfl, rfl⟩
          · rintro ⟨⟨a', b'⟩, ⟨ha, hba, hb⟩, rfl, rfl⟩; exact ⟨⟨ha, hb⟩, hba.symm⟩
        rw [h1, Finset.sum_image (fun p₁ _ p₂ _ h => by
          have h1' := congrArg Prod.fst h; have h2' := congrArg Prod.snd h
          exact Sigma.ext h1' (heq_of_eq h2'))]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a ha => ?_
        have horb_a : orbitOf σ a = (orb i).1 := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (orb i).2
          rw [← hu] at ha ⊢
          exact orbitOf_eq_of_sameCycle (mem_orbitOf.mp ha).symm
        have hpa := orbit_pow_bijection σ a
        rw [horb_a] at hpa
        symm
        refine Finset.sum_bij (fun r _ => (σ ^ r) a)
          (fun r hr => by
            have hr1 := (Finset.mem_Ico.mp hr).1
            have hr2 := (Finset.mem_Ico.mp hr).2
            refine Finset.mem_erase.mpr ⟨fun heq => ?_, ?_⟩
            · have := hpa.1 r 0 hr2 (by omega) (by simpa using heq); omega
            · rw [hpa.2.2]; exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hr2))
          (fun r₁ hr₁ r₂ hr₂ h => hpa.1 r₁ r₂ (Finset.mem_Ico.mp hr₁).2 (Finset.mem_Ico.mp hr₂).2 h)
          (fun b hb => by
            have hne := (Finset.mem_erase.mp hb).1
            have hb_mem := Finset.mem_of_mem_erase hb
            rw [hpa.2.2] at hb_mem
            obtain ⟨r, hr, hrb⟩ := Finset.mem_image.mp hb_mem
            have hr_lt := Finset.mem_range.mp hr
            have hr1 : 1 ≤ r := by
              by_contra h0; have : r = 0 := by omega
              subst this; exact hne (by simpa using hrb.symm)
            exact ⟨r, Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩, hrb⟩)
          (fun r hr => by
            dsimp only
            rw [cycNorm_mul_swap_sameCycle hn1 σ orb hlt hge i ha (Finset.mem_Ico.mp hr).1 (Finset.mem_Ico.mp hr).2])
      rw [hblock_sum, Finset.sum_const, nsmul_eq_mul, hlt i]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      field_simp [hn_pos.ne', hm_ne]
      dsimp only [m]; ring
    · rw [ite_eq_right hij]
      have hblock_eq : block i j = (orb i).1 ×ˢ (orb j).1 := by
        ext ⟨a, b⟩
        simp only [block, Finset.mem_filter, Finset.mem_product, and_iff_left_iff_imp]
        rintro ⟨ha, hb⟩ heq; subst heq
        have hd := orbitOf_disjoint_of_ne (orb i).2 (orb j).2 (fun h => hij (orb.injective (Subtype.ext h)))
        exact Finset.disjoint_left.mp hd ha hb
      rw [hblock_eq]
      have hconst : ∀ p ∈ (orb i).1 ×ˢ (orb j).1,
          f (cycNorm n (σ * Equiv.swap p.1 p.2)) = f (rank (join x i.1 j.1)) := fun p hp => by
        rw [cycNorm_mul_swap_disjoint hn1 σ orb hlt hge hij
          (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
        Nat.cast_mul, hlt i, hlt j]
      ring
  -- Step 3: expand kernel f x to Fin k × Fin k
  have hker_decomp : kernel f x =
      ∑ i : Fin k, ∑ j : Fin k,
        if i = j then (x i.1) ^ 2 * ∫ t in (0 : ℝ)..1, f (rank (cut x i.1 t))
        else x i.1 * x j.1 * f (rank (join x i.1 j.1)) := by
    unfold kernel
    rw [tsum_eq_sum (s := Finset.range k)]
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tsum_eq_sum (s := Finset.range k)]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold payoff
        by_cases hij : i = j
        · subst hij; simp [sq]
        · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
          simp [hij, hne]
      · intro j hj
        rw [hge j (by simpa [Finset.mem_range] using hj), mul_zero, zero_mul]
    · intro i hi
      simp only [hge i (by simpa [Finset.mem_range] using hi), zero_mul, tsum_zero]
  -- Step 4: bound diagonal Riemann-sum error for each i : Fin k
  have hdiag_err : ∀ i : Fin k,
      |(x i.1) ^ 2 * ((1 / ((orb i).1.card : ℝ)) *
          ∑ r ∈ Finset.Ico 1 (orb i).1.card, f (rank (cut x i.1 ((r : ℝ) / ((orb i).1.card : ℝ))))) -
        (x i.1) ^ 2 * ∫ t in (0 : ℝ)..1, f (rank (cut x i.1 t))| ≤
      ((orb i).1.card : ℝ) / (n : ℝ) ^ 2 + (x i.1) ^ 2 * (ε / 4) := by
    intro i
    set m := (orb i).1.card
    have hm_pos : 0 < m := orbitOf_card_pos σ (orb i).2
    have hm_rpos : (0 : ℝ) < m := by positivity
    set g : ℝ → ℝ := fun t => f (rank (cut x i.1 (clip t)))
    have hg_cont : Continuous g := by
      have hm : Continuous (fun t : ℝ => ((⟨x, state_mem hx_state⟩ : simplex), t)) :=
        continuous_const.prodMk continuous_id
      simpa only [Function.comp_def, g] using hf.1.comp ((cut_cont i.1).comp hm)
    have hint_eq : ∫ t in (0 : ℝ)..1, f (rank (cut x i.1 t)) = ∫ t in (0 : ℝ)..1, g t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [g, clip_eq ht]
    rw [hint_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg (x i.1))]
    have hsplit : ∫ t in (0 : ℝ)..1, g t =
        ∑ r ∈ Finset.range m, ∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)), g t := by
      have hsub := intervalIntegral.sum_integral_adjacent_intervals
        (μ := volume) (a := fun r : ℕ => (r : ℝ) / (m : ℝ)) (f := g) (n := m)
        (fun r _ => hg_cont.intervalIntegrable _ _)
      rw [Nat.cast_zero, zero_div, div_self hm_rpos.ne'] at hsub
      exact hsub.symm
    have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr hm_pos
    have hrange_erase : (Finset.range m).erase 0 = Finset.Ico 1 m := by
      ext r; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hsplit, ← Finset.add_sum_erase _ _ h0_mem, hrange_erase]
    have hsum_const : (1 / (m : ℝ)) * ∑ r ∈ Finset.Ico 1 m, f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) =
        ∑ r ∈ Finset.Ico 1 m, ∫ _t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
          f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hlen : (((r + 1 : ℕ) : ℝ) / (m : ℝ)) - ((r : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by push_cast; ring
      rw [hlen]
    rw [hsum_const]
    have hrew_diff : (∑ r ∈ Finset.Ico 1 m, ∫ _t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
          f (rank (cut x i.1 ((r : ℝ) / (m : ℝ))))) -
        ((∫ t in ((0 : ℕ) : ℝ) / (m : ℝ)..(((0 + 1 : ℕ) : ℝ) / (m : ℝ)), g t) +
          ∑ r ∈ Finset.Ico 1 m, ∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)), g t) =
        -(∫ t in ((0 : ℕ) : ℝ) / (m : ℝ)..(((0 + 1 : ℕ) : ℝ) / (m : ℝ)), g t) +
        ∑ r ∈ Finset.Ico 1 m, ∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
          (f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t) := by
      have hsub_sum : ∀ r ∈ Finset.Ico 1 m,
          (∫ _t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
            f (rank (cut x i.1 ((r : ℝ) / (m : ℝ))))) -
          (∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)), g t) =
          ∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
            (f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t) := fun r _ =>
        (intervalIntegral.integral_sub intervalIntegrable_const (hg_cont.intervalIntegrable _ _)).symm
      rw [← Finset.sum_congr rfl hsub_sum, Finset.sum_sub_distrib]; ring
    rw [hrew_diff]
    have hfirst_bd : |∫ t in ((0 : ℕ) : ℝ) / (m : ℝ)..(((0 + 1 : ℕ) : ℝ) / (m : ℝ)), g t| ≤ 1 / (m : ℝ) := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := ((0 : ℕ) : ℝ) / (m : ℝ))
        (b := (((0 + 1 : ℕ) : ℝ) / (m : ℝ))) (f := g) (C := 1) (fun t _ => by rw [Real.norm_eq_abs]; exact hf.2 _)
      rw [Real.norm_eq_abs] at hb
      have hlen : |(((0 + 1 : ℕ) : ℝ) / (m : ℝ)) - ((0 : ℕ) : ℝ) / (m : ℝ)| = 1 / (m : ℝ) := by
        rw [Nat.cast_zero, zero_div, zero_add, Nat.cast_one, sub_zero,
          abs_of_pos (one_div_pos.mpr hm_rpos)]
      rw [hlen, one_mul] at hb
      exact hb
    have hterm_bd : ∀ r ∈ Finset.Ico 1 m,
        |∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
          (f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t)| ≤ (1 / (m : ℝ)) * (ε / 4) := by
      intro r hr
      have hr1 := (Finset.mem_Ico.mp hr).1
      have hrm := (Finset.mem_Ico.mp hr).2
      have hle_ab : (r : ℝ) / (m : ℝ) ≤ ((r + 1 : ℕ) : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hm_rpos.le
      have hrm_mem : (r : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm_rpos).mpr (by exact_mod_cast hrm.le)⟩
      have hst_r : State (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) :=
        rank_state (cut_nn hx_state.2.1 i.1 hrm_mem) (cut_sum hx_state.2.2 i.1 _)
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (r : ℝ) / (m : ℝ)) (b := ((r + 1 : ℕ) : ℝ) / (m : ℝ))
        (f := fun t => f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t) (C := ε / 4)
        (fun t ht => by
          rw [Set.uIoc_of_le hle_ab] at ht
          have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨le_trans (by positivity) ht.1.le,
             ht.2.trans ((div_le_one hm_rpos).mpr (by exact_mod_cast (show r + 1 ≤ m by omega)))⟩
          rw [Real.norm_eq_abs, abs_sub_comm]
          dsimp only [g]; rw [clip_eq ht_mem]
          refine hmod _ (state_mem hst_r) _ (fun u => ?_)
          refine rank_close hδ.le (cut_bound (state_mem hx_state) i.1 ht_mem)
            (cut_bound (state_mem hx_state) i.1 hrm_mem) (fun v => ?_) u
          have htdiff : |t - (r : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := by
            rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
            have hlen : (((r + 1 : ℕ) : ℝ) / (m : ℝ)) - ((r : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by push_cast; ring
            linarith [ht.2]
          unfold cut
          split_ifs
          · rw [← sub_mul, abs_mul, abs_of_nonneg (hx_state.2.1 i.1), hlt i]
            calc |t - (r : ℝ) / (m : ℝ)| * ((m : ℝ) / (n : ℝ))
                ≤ (1 / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right htdiff (by positivity)
              _ = 1 / (n : ℝ) := by field_simp [hm_rpos.ne']
              _ ≤ δ := h1n_le_δ
          · have hrew : (1 - t) * x i.1 - (1 - (r : ℝ) / (m : ℝ)) * x i.1 = -(t - (r : ℝ) / (m : ℝ)) * x i.1 := by ring
            rw [hrew, abs_mul, abs_neg, abs_of_nonneg (hx_state.2.1 i.1), hlt i]
            calc |t - (r : ℝ) / (m : ℝ)| * ((m : ℝ) / (n : ℝ))
                ≤ (1 / (m : ℝ)) * ((m : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_right htdiff (by positivity)
              _ = 1 / (n : ℝ) := by field_simp [hm_rpos.ne']
              _ ≤ δ := h1n_le_δ
          · rw [sub_self, abs_zero]; exact hδ.le)
      rw [Real.norm_eq_abs] at hb
      have hlen : (((r + 1 : ℕ) : ℝ) / (m : ℝ)) - ((r : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by push_cast; ring
      rw [hlen, abs_of_pos (one_div_pos.mpr hm_rpos)] at hb
      linarith
    have htot_diff : |-(∫ t in ((0 : ℕ) : ℝ) / (m : ℝ)..(((0 + 1 : ℕ) : ℝ) / (m : ℝ)), g t) +
        ∑ r ∈ Finset.Ico 1 m, ∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
          (f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t)| ≤ 1 / (m : ℝ) + ε / 4 := by
      calc |_ + _|
          ≤ |-(∫ t in ((0 : ℕ) : ℝ) / (m : ℝ)..(((0 + 1 : ℕ) : ℝ) / (m : ℝ)), g t)| +
            |∑ r ∈ Finset.Ico 1 m, ∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
              (f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t)| := abs_add_le _ _
        _ ≤ 1 / (m : ℝ) + ∑ r ∈ Finset.Ico 1 m,
              |∫ t in ((r : ℝ) / (m : ℝ))..(((r + 1 : ℕ) : ℝ) / (m : ℝ)),
                (f (rank (cut x i.1 ((r : ℝ) / (m : ℝ)))) - g t)| := by
            rw [abs_neg]; exact add_le_add hfirst_bd (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ 1 / (m : ℝ) + ∑ _r ∈ Finset.Ico 1 m, (1 / (m : ℝ)) * (ε / 4) := by
            gcongr with r hr; exact hterm_bd r hr
        _ = 1 / (m : ℝ) + ((m - 1 : ℕ) : ℝ) * ((1 / (m : ℝ)) * (ε / 4)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 1 / (m : ℝ) + (m : ℝ) * ((1 / (m : ℝ)) * (ε / 4)) := by
            gcongr; exact_mod_cast Nat.sub_le m 1
        _ = 1 / (m : ℝ) + ε / 4 := by field_simp [hm_rpos.ne']
    calc (x i.1) ^ 2 * |_ + _|
        ≤ (x i.1) ^ 2 * (1 / (m : ℝ) + ε / 4) := mul_le_mul_of_nonneg_left htot_diff (sq_nonneg _)
      _ = (m : ℝ) / (n : ℝ) ^ 2 + (x i.1) ^ 2 * (ε / 4) := by
          rw [hlt i]; field_simp [hm_rpos.ne', hn_pos.ne']; dsimp only [m]; ring
  -- Step 5: combine all errors!
  have hstep2 : |(1 / (n : ℝ) ^ 2) * rawSum - kernel f x| ≤ 1 / (n : ℝ) + ε / 4 := by
    rw [hraw_decomp, hker_decomp, ← Finset.sum_sub_distrib]
    have hinner : ∀ i : Fin k,
        (∑ j : Fin k, if i = j then
          (x i.1) ^ 2 * ((1 / ((orb i).1.card : ℝ)) *
            ∑ r ∈ Finset.Ico 1 (orb i).1.card, f (rank (cut x i.1 ((r : ℝ) / ((orb i).1.card : ℝ)))))
          else x i.1 * x j.1 * f (rank (join x i.1 j.1))) -
        (∑ j : Fin k, if i = j then (x i.1) ^ 2 * ∫ t in (0 : ℝ)..1, f (rank (cut x i.1 t))
          else x i.1 * x j.1 * f (rank (join x i.1 j.1))) =
        (x i.1) ^ 2 * ((1 / ((orb i).1.card : ℝ)) *
            ∑ r ∈ Finset.Ico 1 (orb i).1.card, f (rank (cut x i.1 ((r : ℝ) / ((orb i).1.card : ℝ))))) -
        (x i.1) ^ 2 * ∫ t in (0 : ℝ)..1, f (rank (cut x i.1 t)) := fun i => by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    have hsum_m : ∑ i : Fin k, ((orb i).1.card : ℝ) = (n : ℝ) := by
      have h1 : ∑ i : Fin k, (orb i).1.card = ∑ C ∈ orbits σ, C.card := by
        refine Finset.sum_bij (fun i _ => (orb i).1) (fun i _ => (orb i).2)
          (fun i₁ _ i₂ _ h => orb.injective (Subtype.ext h))
          (fun C hC => ⟨orb.symm ⟨C, hC⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [← Nat.cast_sum, h1, sum_card_orbits σ]
    have hsum_x2 : ∑ i : Fin k, (x i.1) ^ 2 ≤ 1 := by
      have hle : ∀ i : Fin k, (x i.1) ^ 2 ≤ x i.1 := fun i => by
        rw [sq]; exact mul_le_of_le_one_left (hx_state.2.1 i.1) (unit (state_mem hx_state) i.1)
      calc ∑ i : Fin k, (x i.1) ^ 2
          ≤ ∑ i : Fin k, x i.1 := Finset.sum_le_sum fun i _ => hle i
        _ = ∑ i ∈ Finset.range k, x i := Fin.sum_univ_eq_sum_range x k
        _ ≤ 1 := (state_mem hx_state).2.2 (Finset.range k)
    calc |∑ i : Fin k, _|
        ≤ ∑ i : Fin k, |_ - _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin k, (((orb i).1.card : ℝ) / (n : ℝ) ^ 2 + (x i.1) ^ 2 * (ε / 4)) :=
          Finset.sum_le_sum fun i _ => hdiag_err i
      _ = (∑ i : Fin k, ((orb i).1.card : ℝ)) / (n : ℝ) ^ 2 + (∑ i : Fin k, (x i.1) ^ 2) * (ε / 4) := by
          rw [Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
      _ = 1 / (n : ℝ) + (∑ i : Fin k, (x i.1) ^ 2) * (ε / 4) := by
          rw [hsum_m]; field_simp [hn_pos.ne']
      _ ≤ 1 / (n : ℝ) + 1 * (ε / 4) := by gcongr
      _ = 1 / (n : ℝ) + ε / 4 := by ring
  have htri : Kperm n (f ∘ cycNorm n) σ - kernel f x =
      (Kperm n (f ∘ cycNorm n) σ - (1 / (n : ℝ) ^ 2) * rawSum) +
      ((1 / (n : ℝ) ^ 2) * rawSum - kernel f x) := by ring
  rw [htri]
  calc |_ + _|
      ≤ 1 / (n : ℝ) + (1 / (n : ℝ) + ε / 4) := (abs_add_le _ _).trans (add_le_add hstep1 hstep2)
    _ = 2 / (n : ℝ) + ε / 4 := by ring
    _ ≤ ε / 4 + ε / 4 := by gcongr
    _ ≤ ε := by linarith

/-- Iterated uniform convergence `(Kperm N)^[m] (f ∘ cycNorm N) → (kernel^[m] f) ∘ cycNorm N`! -/
lemma Kperm_iterate_uniform_tendsto (m : ℕ) (f : Y → ℝ) (hf : Test f) :
    ∀ ε > 0, ∃ N : ℕ, 2 ≤ N ∧ ∀ n ≥ N, ∀ σ : G n,
      |(Kperm n)^[m] (f ∘ cycNorm n) σ - (kernel^[m] f) (cycNorm n σ)| ≤ ε := by
  induction m with
  | zero =>
    intro ε hε
    exact ⟨2, le_rfl, fun _ _ _ => by simp [hε.le]⟩
  | succ m ih =>
    intro ε hε
    obtain ⟨g, hg, hgeq⟩ := kernel_iterate_extend m hf
    obtain ⟨N1, hN1_2, hN1⟩ := ih (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2_2, hN2⟩ := Kperm_uniform_tendsto_kernel g hg (ε / 2) (half_pos hε)
    refine ⟨max N1 N2, le_trans hN1_2 (le_max_left _ _), fun n hn σ => ?_⟩
    have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N2 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : 2 ≤ n := le_trans hN1_2 hn1
    have h1 : 1 ≤ n := by omega
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hdiff_eq : Kperm n ((Kperm n)^[m] (f ∘ cycNorm n)) σ - kernel ((kernel^[m] f)) (cycNorm n σ) =
        Kperm n (fun τ => (Kperm n)^[m] (f ∘ cycNorm n) τ - g (cycNorm n τ)) σ +
        (Kperm n (g ∘ cycNorm n) σ - kernel g (cycNorm n σ)) := by
      have hker_eq : kernel (kernel^[m] f) (cycNorm n σ) = kernel g (cycNorm n σ) :=
        kernel_congr (fun x hx => (hgeq x hx).symm) (cycNorm_state h1 σ)
      have hlin : Kperm n (fun τ => (Kperm n)^[m] (f ∘ cycNorm n) τ - g (cycNorm n τ)) σ =
          Kperm n ((Kperm n)^[m] (f ∘ cycNorm n)) σ - Kperm n (g ∘ cycNorm n) σ := by
        have hsub : (fun τ => (Kperm n)^[m] (f ∘ cycNorm n) τ - g (cycNorm n τ)) =
            (Kperm n)^[m] (f ∘ cycNorm n) + (-1 : ℝ) • (g ∘ cycNorm n) := by
          funext τ; simp [sub_eq_add_neg]
        rw [hsub, Kperm_add, Kperm_smul]; simp [sub_eq_add_neg]
      rw [hker_eq, hlin]; ring
    rw [hdiff_eq]
    have hbd1 : |Kperm n (fun τ => (Kperm n)^[m] (f ∘ cycNorm n) τ - g (cycNorm n τ)) σ| ≤ ε / 2 := by
      refine Kperm_abs_le_max h2 _ (ε / 2) (fun τ => ?_) σ
      rw [hgeq (cycNorm n τ) (cycNorm_state h1 τ)]
      exact hN1 n hn1 τ
    have hbd2 : |Kperm n (g ∘ cycNorm n) σ - kernel g (cycNorm n σ)| ≤ ε / 2 := hN2 n hn2 σ
    exact (abs_add_le _ _).trans (by linarith)

/-- Moment convergence for `Test f, Test g`:
    `ipPerm n (f ∘ cycNorm n) ((Kperm n)^[m] (g ∘ cycNorm n)) → ∫ θ, f (P θ) * (kernel^[m] g) (P θ) ∂ν`! -/
theorem ipPerm_Kperm_iterate_tendsto_pd
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hUm : Measurable U) (hu : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1 - U θ j))
    (m : ℕ) (f g : Y → ℝ) (hf : Test f) (hg : Test g) :
    Tendsto (fun n => ipPerm n (f ∘ cycNorm n) ((Kperm n)^[m] (g ∘ cycNorm n)))
      atTop (𝓝 (∫ θ, f (P θ) * (kernel^[m] g) (P θ) ∂ν)) := by
  obtain ⟨g', hg', hg'eq⟩ := kernel_iterate_extend m hg
  have hP_state : ∀ᵐ θ ∂ν, State (P θ) := initial_states hu hlaw hp
  have hint_eq : ∫ θ, f (P θ) * (kernel^[m] g) (P θ) ∂ν = ∫ θ, (f (P θ) * g' (P θ)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hP_state] with θ hθ
    rw [hg'eq (P θ) hθ]
  rw [hint_eq]
  have hlim := unif_perm_tendsto_pd hUm hu hlaw hp (fun x => f x * g' x) (test_mul hf hg')
  have hdiff : Tendsto (fun n => ipPerm n (f ∘ cycNorm n) ((Kperm n)^[m] (g ∘ cycNorm n)) -
      (1 / (n.factorial : ℝ)) * ∑ σ : G n, f (cycNorm n σ) * g' (cycNorm n σ)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN2, hN⟩ := Kperm_iterate_uniform_tendsto m g hg (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 : 1 ≤ n := by omega
    rw [Real.dist_eq, sub_zero]
    unfold ipPerm
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have hterm : ∀ σ : G n, |f (cycNorm n σ) * (Kperm n)^[m] (g ∘ cycNorm n) σ -
        f (cycNorm n σ) * g' (cycNorm n σ)| ≤ ε / 2 := fun σ => by
      rw [← mul_sub, abs_mul, hg'eq (cycNorm n σ) (cycNorm_state h1 σ)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf.2 _)).trans (hN n hn σ)
    have hle : (1 / (n.factorial : ℝ)) * |∑ σ : G n, (f (cycNorm n σ) * (Kperm n)^[m] (g ∘ cycNorm n) σ -
        f (cycNorm n σ) * g' (cycNorm n σ))| ≤ ε / 2 := by
      calc (1 / (n.factorial : ℝ)) * |∑ σ : G n, _|
          ≤ (1 / (n.factorial : ℝ)) * ∑ σ : G n, |f (cycNorm n σ) * (Kperm n)^[m] (g ∘ cycNorm n) σ -
              f (cycNorm n σ) * g' (cycNorm n σ)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (n.factorial : ℝ)) * ∑ _σ : G n, (ε / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hterm σ) (by positivity)
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    exact lt_of_le_of_lt hle (half_lt_self hε)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hlim

end TothP3
end
