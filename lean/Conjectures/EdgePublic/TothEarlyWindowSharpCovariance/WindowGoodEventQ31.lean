import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31

/-!
# Ineffective-Edge Removal and Good-Event Probability Bounds (Q31 Prep)

Provides:
1. `ranks_mul_swap_sub_le_of_not_eff`: removing a single ineffective swap (`¬ isEffEdge a_h σ e`)
   shifts `ranks d l σ` by at most `a_h / V` in `ℓ_∞`.
2. `ranks_mul_net_sub_eff_le`: for `h` pairwise separated proposal edges whose short `a_h`-orbits
   avoid cutpoints and other proposal endpoints, dropping all ineffective swaps from `σ' * net d l h e`
   shifts `ranks` by at most `h * a_h / V`.
3. Uniform edge-averaging identities:
   - `avg_edge_segWeight_eq`: `E_e[segWeight(arc of endpoint)] = ∑ w_j^2`
   - `avg_edge_pair_same_inArc_eq`: `P_{e₁, e₂}(endpoints in same inArc) = ∑ w_j^2`
   - `avg_edge_short_orbit_overlap_le`: short-orbit collision prob `≤ 4 (a_h + 1) / V`
   - `avg_edge_ball_overlap_le`: ball-overlap prob `≤ (4 R + 1)^d / V`
4. `prob_eff_edge_bad_le`: single effective edge failing to lie in two distinct cut segments,
   bounded via `prob_cycle_window_le`, `prob_nn_firstHit_le_Q28`, `prob_nn_firstHit_rev_le_Q28`,
   and `boxInj_arc_miss_prob_le`.
-/

namespace Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CyclicFourierFejer
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.DiscreteExposureBase
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SparsityBootstrap
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LatticeNashFlows
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcPrep
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.NearestArcTail
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31

section IneffectiveSwapRemoval

private lemma sum_cycle_above {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l) (j : ℕ) :
    (∑ w ∈ cycleFinset σ x, if j ≤ len d l σ w then (1 : ℝ) / (len d l σ w : ℝ) else 0) =
      if j ≤ len d l σ x then (1 : ℝ) else 0 := by
  have hlen_w : ∀ w ∈ cycleFinset σ x, len d l σ w = len d l σ x := fun w hw => by
    rcases (mem_cycleFinset_iff_exists_iterate σ x w).mp hw with ⟨m, rfl⟩
    exact len_iterate_eq d l σ x m
  have hcard : (cycleFinset σ x).card = len d l σ x := by
    rw [card_cycleFinset, ← len_eq_cycleLen d l σ x]
  have hpos : (0 : ℝ) < (len d l σ x : ℝ) := Nat.cast_pos.mpr (len_pos d l σ x)
  by_cases hj : j ≤ len d l σ x
  · rw [if_pos hj]
    have hcongr : ∑ w ∈ cycleFinset σ x, (if j ≤ len d l σ w then (1 : ℝ) / (len d l σ w : ℝ) else 0) =
        ∑ _w ∈ cycleFinset σ x, (1 : ℝ) / (len d l σ x : ℝ) :=
      Finset.sum_congr rfl fun w hw => by rw [hlen_w w hw, if_pos hj]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div, div_self hpos.ne']
  · rw [if_neg hj]
    apply Finset.sum_eq_zero; intro w hw
    rw [hlen_w w hw, if_neg hj]

private lemma len_le_of_iterate_eq {d l : ℕ} (σ : Equiv.Perm (X d l)) (x : X d l)
    {k : ℕ} (hk : 0 < k) (h : (σ : X d l → X d l)^[k] x = x) : len d l σ x ≤ k := by
  by_contra hgt; push Not at hgt
  exact (len_spec d l σ x).2.2.2 k hk hgt h

private lemma len_mul_swap_eq_of_not_mem {d l : ℕ} (σ : Equiv.Perm (X d l)) {u v x : X d l}
    (hu : x ∉ cycleFinset σ u) (hv : x ∉ cycleFinset σ v) :
    len d l (σ * Equiv.swap u v) x = len d l σ x := by
  have hiter : ∀ k : ℕ, ((σ * Equiv.swap u v : Equiv.Perm (X d l)) : X d l → X d l)^[k] x =
      (σ : X d l → X d l)^[k] x := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set y := (σ : X d l → X d l)^[k] x
      have hyu : y ≠ u := fun heq => hu (by
        have hmem : y ∈ cycleFinset σ x := (mem_cycleFinset_iff_exists_iterate σ x y).mpr ⟨k, rfl⟩
        rw [heq] at hmem
        rw [cycleFinset_eq_of_mem σ hmem]; exact mem_cycleFinset_self σ x)
      have hyv : y ≠ v := fun heq => hv (by
        have hmem : y ∈ cycleFinset σ x := (mem_cycleFinset_iff_exists_iterate σ x y).mpr ⟨k, rfl⟩
        rw [heq] at hmem
        rw [cycleFinset_eq_of_mem σ hmem]; exact mem_cycleFinset_self σ x)
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hyu hyv]
  obtain ⟨hpos1, _, hper1, _⟩ := len_spec d l σ x
  obtain ⟨hpos2, _, hper2, _⟩ := len_spec d l (σ * Equiv.swap u v) x
  rw [hiter] at hper2
  exact le_antisymm (len_le_of_iterate_eq (σ * Equiv.swap u v) x hpos1 (by rw [hiter]; exact hper1))
    (len_le_of_iterate_eq σ x hpos2 hper2)

private lemma cycle_merge_spec {d l : ℕ} (σ : Equiv.Perm (X d l)) {u v : X d l}
    (hdisj : v ∉ cycleFinset σ u) :
    let σ' := σ * Equiv.swap u v
    cycleFinset σ' u = cycleFinset σ u ∪ cycleFinset σ v ∧
    len d l σ' u = len d l σ u + len d l σ v := by
  intro σ'
  set Lu := len d l σ u
  set Lv := len d l σ v
  have hLu_pos : 0 < Lu := len_pos d l σ u
  have hLv_pos : 0 < Lv := len_pos d l σ v
  have hdisj_sets : Disjoint (cycleFinset σ u) (cycleFinset σ v) := by
    rw [Finset.disjoint_left]; intro w hwu hwv
    have h1 := cycleFinset_eq_of_mem σ hwu
    have h2 := cycleFinset_eq_of_mem σ hwv
    exact hdisj (by rw [← h1, h2]; exact mem_cycleFinset_self σ v)
  have hne_uv : ∀ a < Lu, ∀ b < Lv, (σ : X d l → X d l)^[a] u ≠ (σ : X d l → X d l)^[b] v := by
    intro a _ b _ heq
    have hmem1 : (σ : X d l → X d l)^[a] u ∈ cycleFinset σ u :=
      (mem_cycleFinset_iff_exists_iterate σ u _).mpr ⟨a, rfl⟩
    have hmem2 : (σ : X d l → X d l)^[b] v ∈ cycleFinset σ v :=
      (mem_cycleFinset_iff_exists_iterate σ v _).mpr ⟨b, rfl⟩
    exact Finset.disjoint_left.mp hdisj_sets hmem1 (heq ▸ hmem2)
  have hinj_u : ∀ a < Lu, ∀ b < Lu, (σ : X d l → X d l)^[a] u = (σ : X d l → X d l)^[b] u → a = b := by
    intro a ha b hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (σ : X d l → X d l)^[b - a] u = u := by
        apply σ.injective.iterate a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
      have := len_le_of_iterate_eq σ u (by omega) this; omega
    · have : (σ : X d l → X d l)^[a - b] u = u := by
        apply σ.injective.iterate b
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
      have := len_le_of_iterate_eq σ u (by omega) this; omega
  have hinj_v : ∀ a < Lv, ∀ b < Lv, (σ : X d l → X d l)^[a] v = (σ : X d l → X d l)^[b] v → a = b := by
    intro a ha b hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (σ : X d l → X d l)^[b - a] v = v := by
        apply σ.injective.iterate a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
      have := len_le_of_iterate_eq σ v (by omega) this; omega
    · have : (σ : X d l → X d l)^[a - b] v = v := by
        apply σ.injective.iterate b
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
      have := len_le_of_iterate_eq σ v (by omega) this; omega
  -- Walk of `σ'` from `u`: for `1 ≤ k ≤ Lv`, `σ'^[k] u = σ^[k] v`; for `Lv < k ≤ Lv + Lu`, `σ'^[k] u = σ^[k - Lv] u`:
  have hwalk1 : ∀ k : ℕ, 1 ≤ k → k ≤ Lv →
      (σ' : X d l → X d l)^[k] u = (σ : X d l → X d l)^[k] v := by
    intro k hk1 hkLv
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [σ', Equiv.Perm.mul_apply]
      · rw [Function.iterate_succ_apply', ih hk_pos (by omega), Function.iterate_succ_apply']
        have hne_u : (σ : X d l → X d l)^[k] v ≠ u := (hne_uv 0 hLu_pos k (by omega)).symm
        have hne_v : (σ : X d l → X d l)^[k] v ≠ v := fun heq =>
          absurd (hinj_v k (by omega) 0 hLv_pos heq) (by omega)
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
  have hwalk2 : ∀ m : ℕ, 1 ≤ m → m ≤ Lu →
      (σ' : X d l → X d l)^[Lv + m] u = (σ : X d l → X d l)^[m] u := by
    intro m hm1 hmLu
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · rw [show Lv + (0 + 1) = Lv + 1 by omega, Function.iterate_succ_apply', hwalk1 Lv hLv_pos le_rfl,
          (len_spec d l σ v).2.2.1]
        simp [σ']
      · rw [show Lv + (m + 1) = (Lv + m) + 1 by omega, Function.iterate_succ_apply',
          ih hm_pos (by omega), Function.iterate_succ_apply']
        have hne_u : (σ : X d l → X d l)^[m] u ≠ u := fun heq =>
          absurd (hinj_u m (by omega) 0 hLu_pos heq) (by omega)
        have hne_v : (σ : X d l → X d l)^[m] u ≠ v := hne_uv m (by omega) 0 hLv_pos
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
  have hper_tot : (σ' : X d l → X d l)^[Lv + Lu] u = u := by
    rw [hwalk2 Lu hLu_pos le_rfl]; exact (len_spec d l σ u).2.2.1
  have hlen_eq : len d l σ' u = Lu + Lv := by
    obtain ⟨hpos', _, hper', _⟩ := len_spec d l σ' u
    apply le_antisymm
    · rw [add_comm]; exact len_le_of_iterate_eq σ' u (by omega) hper_tot
    · by_contra hlt; push Not at hlt
      set k := len d l σ' u
      by_cases hkLv : k ≤ Lv
      · rw [hwalk1 k hpos' hkLv] at hper'
        by_cases hkeq : k = Lv
        · rw [hkeq, (len_spec d l σ v).2.2.1] at hper'
          exact hne_uv 0 hLu_pos 0 hLv_pos hper'.symm
        · exact hne_uv 0 hLu_pos k (by omega) hper'.symm
      · have hmk : 1 ≤ k - Lv ∧ k - Lv < Lu := by omega
        have hrew : k = Lv + (k - Lv) := by omega
        rw [hrew, hwalk2 (k - Lv) hmk.1 (by omega)] at hper'
        exact absurd (hinj_u (k - Lv) hmk.2 0 hLu_pos hper') (by omega)
  refine ⟨?_, hlen_eq⟩
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    rcases (mem_cycleFinset_iff_exists_iterate σ' u w).mp hw with ⟨r, rfl⟩
    have hmod : (σ' : X d l → X d l)^[r] u = (σ' : X d l → X d l)^[r % (Lv + Lu)] u := by
      have hdiv := Nat.div_add_mod r (Lv + Lu)
      conv_lhs => rw [← hdiv, add_comm, Function.iterate_add_apply]
      have hmul : ∀ q : ℕ, (σ' : X d l → X d l)^[(Lv + Lu) * q] u = u := by
        intro q; induction q with
        | zero => rfl
        | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper_tot, ih]
      rw [hmul]
    rw [hmod]
    set t := r % (Lv + Lu)
    have ht_lt : t < Lv + Lu := Nat.mod_lt r (by omega)
    rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
    · rw [ht0]; exact Finset.mem_union_left _ (mem_cycleFinset_self σ u)
    · by_cases htLv : t ≤ Lv
      · rw [hwalk1 t ht_pos htLv]
        exact Finset.mem_union_right _ ((mem_cycleFinset_iff_exists_iterate σ v _).mpr ⟨t, rfl⟩)
      · rw [show t = Lv + (t - Lv) by omega, hwalk2 (t - Lv) (by omega) (by omega)]
        exact Finset.mem_union_left _ ((mem_cycleFinset_iff_exists_iterate σ u _).mpr ⟨t - Lv, rfl⟩)
  · rw [Finset.card_union_of_disjoint hdisj_sets, card_cycleFinset, card_cycleFinset, card_cycleFinset,
      ← len_eq_cycleLen d l σ u, ← len_eq_cycleLen d l σ v, ← len_eq_cycleLen d l σ' u, hlen_eq]

private lemma cycle_split_spec {d l : ℕ} (σ : Equiv.Perm (X d l)) {u v : X d l}
    (hne : u ≠ v) (hmem : v ∈ cycleFinset σ u) :
    let σ' := σ * Equiv.swap u v
    ∃ p : ℕ, 1 ≤ p ∧ p < len d l σ u ∧
      (σ : X d l → X d l)^[p] u = v ∧
      (σ : X d l → X d l)^[len d l σ u - p] v = u ∧
      Disjoint (cycleFinset σ' u) (cycleFinset σ' v) ∧
      cycleFinset σ' u ∪ cycleFinset σ' v = cycleFinset σ u ∧
      len d l σ' u = len d l σ u - p ∧
      len d l σ' v = p := by
  intro σ'
  set L := len d l σ u
  have hL_pos : 0 < L := len_pos d l σ u
  have hinj : ∀ a < L, ∀ b < L, (σ : X d l → X d l)^[a] u = (σ : X d l → X d l)^[b] u → a = b := by
    intro a ha b hb heq
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have : (σ : X d l → X d l)^[b - a] u = u := by
        apply σ.injective.iterate a
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
      have := len_le_of_iterate_eq σ u (by omega) this; omega
    · have : (σ : X d l → X d l)^[a - b] u = u := by
        apply σ.injective.iterate b
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hgt)]; exact heq
      have := len_le_of_iterate_eq σ u (by omega) this; omega
  have hcard_u : (cycleFinset σ u).card = L := by rw [card_cycleFinset, ← len_eq_cycleLen d l σ u]
  rcases Finset.mem_image.mp hmem with ⟨p, hp_rng, hp_eq⟩
  have hp_lt : p < L := by rw [← len_eq_cycleLen d l σ u] at hp_rng; exact Finset.mem_range.mp hp_rng
  have hp1 : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · exact absurd hp_eq hne
    · exact h
  have hrev_eq : (σ : X d l → X d l)^[L - p] v = u := by
    rw [← hp_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp_lt)]
    exact (len_spec d l σ u).2.2.1
  -- Walk of `σ'` from `u`: for `1 ≤ k ≤ L - p`, `σ'^[k] u = σ^[p + k] u`:
  have hwalk_u : ∀ k : ℕ, 1 ≤ k → k ≤ L - p →
      (σ' : X d l → X d l)^[k] u = (σ : X d l → X d l)^[p + k] u := by
    intro k hk1 hkLp
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · change σ (Equiv.swap u v u) = (σ : X d l → X d l)^[p + 1] u
        rw [Equiv.swap_apply_left, ← hp_eq, ← Function.iterate_succ_apply' (σ : X d l → X d l) p u]
      · rw [Function.iterate_succ_apply', ih hk_pos (by omega), show p + (k + 1) = (p + k) + 1 by omega,
          Function.iterate_succ_apply']
        have hne_u : (σ : X d l → X d l)^[p + k] u ≠ u := fun heq =>
          absurd (hinj (p + k) (by omega) 0 hL_pos heq) (by omega)
        have hne_v : (σ : X d l → X d l)^[p + k] u ≠ v := fun heq =>
          absurd (hinj (p + k) (by omega) p hp_lt (heq.trans hp_eq.symm)) (by omega)
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
  -- Walk of `σ'` from `v`: for `1 ≤ k ≤ p`, `σ'^[k] v = σ^[k] u`:
  have hwalk_v : ∀ k : ℕ, 1 ≤ k → k ≤ p →
      (σ' : X d l → X d l)^[k] v = (σ : X d l → X d l)^[k] u := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp [σ', Equiv.Perm.mul_apply]
      · rw [Function.iterate_succ_apply', ih hk_pos (by omega), Function.iterate_succ_apply']
        have hne_u : (σ : X d l → X d l)^[k] u ≠ u := fun heq =>
          absurd (hinj k (by omega) 0 hL_pos heq) (by omega)
        have hne_v : (σ : X d l → X d l)^[k] u ≠ v := fun heq =>
          absurd (hinj k (by omega) p hp_lt (heq.trans hp_eq.symm)) (by omega)
        simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_u hne_v]
  have hper_u : (σ' : X d l → X d l)^[L - p] u = u := by
    rw [hwalk_u (L - p) (by omega) le_rfl, Nat.add_sub_of_le (le_of_lt hp_lt)]
    exact (len_spec d l σ u).2.2.1
  have hper_v : (σ' : X d l → X d l)^[p] v = v := by
    rw [hwalk_v p hp1 le_rfl]; exact hp_eq
  have hlen_u : len d l σ' u = L - p := by
    obtain ⟨hpos', _, hper', _⟩ := len_spec d l σ' u
    apply le_antisymm (len_le_of_iterate_eq σ' u (by omega) hper_u)
    by_contra hlt; push Not at hlt
    rw [hwalk_u (len d l σ' u) hpos' (le_of_lt hlt)] at hper'
    exact absurd (hinj (p + len d l σ' u) (by omega) 0 hL_pos hper') (by omega)
  have hlen_v : len d l σ' v = p := by
    obtain ⟨hpos', _, hper', _⟩ := len_spec d l σ' v
    apply le_antisymm (len_le_of_iterate_eq σ' v hp1 hper_v)
    by_contra hlt; push Not at hlt
    rw [hwalk_v (len d l σ' v) hpos' (le_of_lt hlt)] at hper'
    exact absurd (hinj (len d l σ' v) (by omega) p hp_lt (hper'.trans hp_eq.symm)) (by omega)
  have hsub_u : cycleFinset σ' u ⊆ cycleFinset σ u := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
    rw [← len_eq_cycleLen d l σ' u, hlen_u] at hr
    have hr_lt : r < L - p := Finset.mem_range.mp hr
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · exact mem_cycleFinset_self σ u
    · rw [hwalk_u r hr1 (le_of_lt hr_lt)]
      exact (mem_cycleFinset_iff_exists_iterate σ u _).mpr ⟨p + r, rfl⟩
  have hsub_v : cycleFinset σ' v ⊆ cycleFinset σ u := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨r, hr, rfl⟩
    rw [← len_eq_cycleLen d l σ' v, hlen_v] at hr
    have hr_lt : r < p := Finset.mem_range.mp hr
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · exact hmem
    · rw [hwalk_v r hr1 (le_of_lt hr_lt)]
      exact (mem_cycleFinset_iff_exists_iterate σ u _).mpr ⟨r, rfl⟩
  have hdisj_uv : Disjoint (cycleFinset σ' u) (cycleFinset σ' v) := by
    rw [Finset.disjoint_left]; intro w hwu hwv
    rcases Finset.mem_image.mp hwu with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hwv with ⟨b, hb, heq⟩
    rw [← len_eq_cycleLen d l σ' u, hlen_u] at ha
    rw [← len_eq_cycleLen d l σ' v, hlen_v] at hb
    have ha_lt : a < L - p := Finset.mem_range.mp ha
    have hb_lt : b < p := Finset.mem_range.mp hb
    rcases Nat.eq_zero_or_pos a with rfl | ha1 <;> rcases Nat.eq_zero_or_pos b with rfl | hb1
    · exact hne heq.symm
    · rw [hwalk_v b hb1 (le_of_lt hb_lt)] at heq
      exact absurd (hinj b (by omega) 0 hL_pos heq) (by omega)
    · rw [hwalk_u a ha1 (le_of_lt ha_lt)] at heq
      exact absurd (hinj (p + a) (by omega) p hp_lt (heq.symm.trans hp_eq.symm)) (by omega)
    · rw [hwalk_u a ha1 (le_of_lt ha_lt), hwalk_v b hb1 (le_of_lt hb_lt)] at heq
      exact absurd (hinj b (by omega) (p + a) (by omega) heq) (by omega)
  have hunion : cycleFinset σ' u ∪ cycleFinset σ' v = cycleFinset σ u := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hsub_u hsub_v)
    rw [Finset.card_union_of_disjoint hdisj_uv, hcard_u, card_cycleFinset, card_cycleFinset,
      ← len_eq_cycleLen d l σ' u, ← len_eq_cycleLen d l σ' v, hlen_u, hlen_v]
    omega
  exact ⟨p, hp1, hp_lt, hp_eq, hrev_eq, hdisj_uv, hunion, hlen_u, hlen_v⟩

private lemma ranks_sub_le_of_above_shift {d l a_h : ℕ} (σ₁ σ₂ : Equiv.Perm (X d l))
    (h12 : ∀ j : ℕ, a_h < j → above d l σ₁ j ≤ above d l σ₂ (j - a_h))
    (h21 : ∀ j : ℕ, a_h < j → above d l σ₂ j ≤ above d l σ₁ (j - a_h)) :
    ∀ i : ℕ, |ranks d l σ₁ i - ranks d l σ₂ i| ≤ (a_h : ℝ) / (V d l : ℝ) := by
  intro i
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  set S₁ := (Finset.range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ₁ j)
  set S₂ := (Finset.range (V d l + 1)).filter (fun j => (i : ℝ) < above d l σ₂ j)
  set L₁ : ℕ := S₁.sup id
  set L₂ : ℕ := S₂.sup id
  have hL1_le : L₁ ≤ L₂ + a_h := by
    by_cases h1 : a_h < L₁
    · have hne : S₁.Nonempty := by
        by_contra hempty
        have hL10 : L₁ = 0 := by dsimp only [L₁]; rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; rfl
        omega
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup S₁ hne id
      have hL1j : L₁ = j := hj_eq
      rw [hL1j] at h1 ⊢
      have hj' := Finset.mem_filter.mp hj
      have hj_lt : j - a_h < V d l + 1 := by have := Finset.mem_range.mp hj'.1; omega
      have hj2 : j - a_h ∈ S₂ :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, lt_of_lt_of_le hj'.2 (h12 j h1)⟩
      have hle : j - a_h ≤ L₂ := Finset.le_sup (f := id) hj2
      omega
    · omega
  have hL2_le : L₂ ≤ L₁ + a_h := by
    by_cases h2 : a_h < L₂
    · have hne : S₂.Nonempty := by
        by_contra hempty
        have hL20 : L₂ = 0 := by dsimp only [L₂]; rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; rfl
        omega
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_sup S₂ hne id
      have hL2j : L₂ = j := hj_eq
      rw [hL2j] at h2 ⊢
      have hj' := Finset.mem_filter.mp hj
      have hj_lt : j - a_h < V d l + 1 := by have := Finset.mem_range.mp hj'.1; omega
      have hj1 : j - a_h ∈ S₁ :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, lt_of_lt_of_le hj'.2 (h21 j h2)⟩
      have hle : j - a_h ≤ L₁ := Finset.le_sup (f := id) hj1
      omega
    · omega
  have hR1 : (L₁ : ℝ) ≤ (L₂ : ℝ) + (a_h : ℝ) := by exact_mod_cast hL1_le
  have hR2 : (L₂ : ℝ) ≤ (L₁ : ℝ) + (a_h : ℝ) := by exact_mod_cast hL2_le
  unfold ranks
  change |(L₁ : ℝ) / (V d l : ℝ) - (L₂ : ℝ) / (V d l : ℝ)| ≤ (a_h : ℝ) / (V d l : ℝ)
  rw [← sub_div, abs_div, abs_of_pos hV_pos]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hV_pos.le

/-- Removing a single ineffective swap (`¬ isEffEdge d l a_h σ e`) moves `ranks` by `≤ a_h / V`. -/
theorem ranks_mul_swap_sub_le_of_not_eff {d l a_h : ℕ} (σ : Equiv.Perm (X d l)) (e : E d l)
    (hneff : ¬ isEffEdge d l a_h σ e) :
    ∀ i : ℕ, |ranks d l (σ * step d l e) i - ranks d l σ i| ≤ (a_h : ℝ) / (V d l : ℝ) := by
  classical
  set u : X d l := e.1
  set v : X d l := e.1 + NearestArcPrep.eVecT d (l + 3) e.2
  have hstep_eq : step d l e = Equiv.swap u v := by
    unfold step; congr 1
  rw [hstep_eq]
  have huv_ne : u ≠ v := by
    intro heq
    have hc : u e.2 = u e.2 + (1 : ZMod (l + 3)) := by
      have h0 := congrFun heq e.2
      simpa [u, v, NearestArcPrep.eVecT] using h0
    have h10 : (1 : ZMod (l + 3)) = 0 := by
      have := sub_eq_zero.mpr hc.symm; simpa using this
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact one_ne_zero h10
  set σ' : Equiv.Perm (X d l) := σ * Equiv.swap u v
  set C_uv : Finset (X d l) := cycleFinset σ u ∪ cycleFinset σ v
  have hrest_eq : ∀ j : ℕ,
      (∑ x ∈ Finset.univ \ C_uv, if j ≤ len d l σ' x then (1 : ℝ) / (len d l σ' x : ℝ) else 0) =
      (∑ x ∈ Finset.univ \ C_uv, if j ≤ len d l σ x then (1 : ℝ) / (len d l σ x : ℝ) else 0) := by
    intro j; apply Finset.sum_congr rfl; intro x hx
    have hx' : x ∉ C_uv := (Finset.mem_sdiff.mp hx).2
    have hxu : x ∉ cycleFinset σ u := fun h => hx' (Finset.mem_union_left _ h)
    have hxv : x ∉ cycleFinset σ v := fun h => hx' (Finset.mem_union_right _ h)
    rw [len_mul_swap_eq_of_not_mem σ hxu hxv]
  have hrest_anti : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ →
      (∑ x ∈ Finset.univ \ C_uv, if j₂ ≤ len d l σ x then (1 : ℝ) / (len d l σ x : ℝ) else 0) ≤
      (∑ x ∈ Finset.univ \ C_uv, if j₁ ≤ len d l σ x then (1 : ℝ) / (len d l σ x : ℝ) else 0) := by
    intro j₁ j₂ hle
    apply Finset.sum_le_sum; intro x _
    split_ifs with h2 h1
    · exact le_rfl
    · omega
    · positivity
    · exact le_rfl
  have habove_split : ∀ (α : Equiv.Perm (X d l)) (j : ℕ),
      above d l α j =
        (∑ x ∈ C_uv, if j ≤ len d l α x then (1 : ℝ) / (len d l α x : ℝ) else 0) +
        (∑ x ∈ Finset.univ \ C_uv, if j ≤ len d l α x then (1 : ℝ) / (len d l α x : ℝ) else 0) := by
    intro α j; unfold above
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  -- Split into MERGE (`v ∉ cycleFinset σ u`) vs SPLIT (`v ∈ cycleFinset σ u`):
  by_cases hmem : v ∈ cycleFinset σ u
  · -- SPLIT case:
    obtain ⟨p, hp1, hp_lt, hp_eq, hrev_eq, hdisj', hunion', hlen_u', hlen_v'⟩ :=
      cycle_split_spec σ huv_ne hmem
    have hCuv_eq : C_uv = cycleFinset σ u := by
      dsimp only [C_uv]; rw [cycleFinset_eq_of_mem σ hmem, Finset.union_idempotent]
    have hsmall : p ≤ a_h ∨ len d l σ u - p ≤ a_h := by
      unfold isEffEdge at hneff; dsimp only at hneff
      by_contra hboth; push Not at hboth
      apply hneff
      have hlu_eq : len d l σ e.1 = len d l σ u := rfl
      have hlv_eq : len d l σ (e.1 + NearestArcPrep.eVecT d (l + 3) e.2) = len d l σ v := rfl
      have hlv : len d l σ v = len d l σ u := by
        rw [← hp_eq]; exact len_iterate_eq d l σ u p
      refine ⟨by omega, by omega, fun j hj1 hja => ⟨?_, ?_⟩⟩
      · intro heq
        have hsub : (σ : X d l → X d l)^[p - j] u = u := by
          apply σ.injective.iterate j
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega), hp_eq, heq]
        have := len_le_of_iterate_eq σ u (by omega) hsub
        omega
      · intro heq
        have hsub : (σ : X d l → X d l)^[len d l σ u - p - j] v = v := by
          apply σ.injective.iterate j
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (by omega), hrev_eq, heq]
        have := len_le_of_iterate_eq σ v (by omega) hsub
        omega
    have hC_σ : ∀ j : ℕ, (∑ x ∈ C_uv, if j ≤ len d l σ x then (1 : ℝ) / (len d l σ x : ℝ) else 0) =
        if j ≤ len d l σ u then (1 : ℝ) else 0 := fun j => by
      rw [hCuv_eq, sum_cycle_above]
    have hC_σ' : ∀ j : ℕ, (∑ x ∈ C_uv, if j ≤ len d l σ' x then (1 : ℝ) / (len d l σ' x : ℝ) else 0) =
        (if j ≤ len d l σ u - p then (1 : ℝ) else 0) + (if j ≤ p then (1 : ℝ) else 0) := fun j => by
      rw [hCuv_eq, ← hunion', Finset.sum_union hdisj', sum_cycle_above, sum_cycle_above, hlen_u', hlen_v']
    apply ranks_sub_le_of_above_shift σ' σ
    · intro j hj
      rw [habove_split σ' j, habove_split σ (j - a_h), hrest_eq, hC_σ', hC_σ]
      have hrest_le := hrest_anti (j - a_h) j (Nat.sub_le j a_h)
      have hC_le : (if j ≤ len d l σ u - p then (1 : ℝ) else 0) + (if j ≤ p then (1 : ℝ) else 0) ≤
          if j - a_h ≤ len d l σ u then (1 : ℝ) else 0 := by
        rcases hsmall with hpa | hLpa
        · rw [if_neg (by omega : ¬ j ≤ p), add_zero]
          split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        · rw [if_neg (by omega : ¬ j ≤ len d l σ u - p), zero_add]
          split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      linarith
    · intro j hj
      rw [habove_split σ j, habove_split σ' (j - a_h), hrest_eq, hC_σ, hC_σ']
      have hrest_le := hrest_anti (j - a_h) j (Nat.sub_le j a_h)
      have hC_le : (if j ≤ len d l σ u then (1 : ℝ) else 0) ≤
          (if j - a_h ≤ len d l σ u - p then (1 : ℝ) else 0) + (if j - a_h ≤ p then (1 : ℝ) else 0) := by
        rcases hsmall with hpa | hLpa
        · by_cases h1 : j ≤ len d l σ u
          · rw [if_pos h1, if_pos (by omega : j - a_h ≤ len d l σ u - p)]
            split_ifs <;> norm_num
          · rw [if_neg h1]; split_ifs <;> norm_num
        · by_cases h1 : j ≤ len d l σ u
          · rw [if_pos h1, if_pos (by omega : j - a_h ≤ p)]
            split_ifs <;> norm_num
          · rw [if_neg h1]; split_ifs <;> norm_num
      linarith
  · -- MERGE case (`v ∉ cycleFinset σ u`):
    obtain ⟨hC_merge, hlen_merge⟩ := cycle_merge_spec σ hmem
    have hdisj_sets : Disjoint (cycleFinset σ u) (cycleFinset σ v) := by
      rw [Finset.disjoint_left]; intro w hwu hwv
      exact hmem (by rw [← cycleFinset_eq_of_mem σ hwu, cycleFinset_eq_of_mem σ hwv]; exact mem_cycleFinset_self σ v)
    have hsmall : len d l σ u ≤ a_h ∨ len d l σ v ≤ a_h := by
      unfold isEffEdge at hneff; dsimp only at hneff
      by_contra hboth; push Not at hboth
      apply hneff
      refine ⟨hboth.1, hboth.2, fun j _ _ => ⟨?_, ?_⟩⟩
      · intro heq; exact hmem ((mem_cycleFinset_iff_exists_iterate σ u v).mpr ⟨j, heq⟩)
      · intro heq
        have hu_mem : u ∈ cycleFinset σ v := (mem_cycleFinset_iff_exists_iterate σ v u).mpr ⟨j, heq⟩
        exact hmem (by rw [cycleFinset_eq_of_mem σ hu_mem]; exact mem_cycleFinset_self σ v)
    have hC_σ : ∀ j : ℕ, (∑ x ∈ C_uv, if j ≤ len d l σ x then (1 : ℝ) / (len d l σ x : ℝ) else 0) =
        (if j ≤ len d l σ u then (1 : ℝ) else 0) + (if j ≤ len d l σ v then (1 : ℝ) else 0) := fun j => by
      dsimp only [C_uv]; rw [Finset.sum_union hdisj_sets, sum_cycle_above, sum_cycle_above]
    have hC_σ' : ∀ j : ℕ, (∑ x ∈ C_uv, if j ≤ len d l σ' x then (1 : ℝ) / (len d l σ' x : ℝ) else 0) =
        if j ≤ len d l σ u + len d l σ v then (1 : ℝ) else 0 := fun j => by
      dsimp only [C_uv]; rw [← hC_merge, sum_cycle_above, hlen_merge]
    apply ranks_sub_le_of_above_shift σ' σ
    · intro j hj
      rw [habove_split σ' j, habove_split σ (j - a_h), hrest_eq, hC_σ', hC_σ]
      have hrest_le := hrest_anti (j - a_h) j (Nat.sub_le j a_h)
      have hC_le : (if j ≤ len d l σ u + len d l σ v then (1 : ℝ) else 0) ≤
          (if j - a_h ≤ len d l σ u then (1 : ℝ) else 0) + (if j - a_h ≤ len d l σ v then (1 : ℝ) else 0) := by
        rcases hsmall with hua | hva
        · by_cases h1 : j ≤ len d l σ u + len d l σ v
          · rw [if_pos h1, if_pos (by omega : j - a_h ≤ len d l σ v)]
            split_ifs <;> norm_num
          · rw [if_neg h1]; split_ifs <;> norm_num
        · by_cases h1 : j ≤ len d l σ u + len d l σ v
          · rw [if_pos h1, if_pos (by omega : j - a_h ≤ len d l σ u)]
            split_ifs <;> norm_num
          · rw [if_neg h1]; split_ifs <;> norm_num
      linarith
    · intro j hj
      rw [habove_split σ j, habove_split σ' (j - a_h), hrest_eq, hC_σ, hC_σ']
      have hrest_le := hrest_anti (j - a_h) j (Nat.sub_le j a_h)
      have hC_le : (if j ≤ len d l σ u then (1 : ℝ) else 0) + (if j ≤ len d l σ v then (1 : ℝ) else 0) ≤
          if j - a_h ≤ len d l σ u + len d l σ v then (1 : ℝ) else 0 := by
        rcases hsmall with hua | hva
        · rw [if_neg (by omega : ¬ j ≤ len d l σ u), zero_add]
          split_ifs <;> first | (norm_num; done) | (exfalso; omega)
        · rw [if_neg (by omega : ¬ j ≤ len d l σ v), add_zero]
          split_ifs <;> first | (norm_num; done) | (exfalso; omega)
      linarith

/-- Endpoints of an edge `e : E d l`. -/
def edgeEnd2 {d l : ℕ} (e : E d l) : X d l := e.1 + NearestArcPrep.eVecT d (l + 3) e.2

lemma step_eq_swap_ends {d l : ℕ} (e : E d l) :
    step d l e = Equiv.swap e.1 (edgeEnd2 e) := by
  unfold step edgeEnd2; congr 1

lemma step_comm_of_disj_ends {d l : ℕ} {e₁ e₂ : E d l}
    (h1 : e₁.1 ≠ e₂.1) (h2 : e₁.1 ≠ edgeEnd2 e₂)
    (h3 : edgeEnd2 e₁ ≠ e₂.1) (h4 : edgeEnd2 e₁ ≠ edgeEnd2 e₂) :
    step d l e₁ * step d l e₂ = step d l e₂ * step d l e₁ := by
  rw [step_eq_swap_ends, step_eq_swap_ends]
  apply Equiv.ext; intro x
  simp only [Equiv.Perm.mul_apply]
  by_cases hx1 : x = e₁.1
  · subst hx1
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h3 h4]
  · by_cases hx2 : x = edgeEnd2 e₁
    · subst hx2
      rw [Equiv.swap_apply_of_ne_of_ne h3 h4, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · by_cases hx3 : x = e₂.1
      · subst hx3
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm,
            Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm, Equiv.swap_apply_left]
      · by_cases hx4 : x = edgeEnd2 e₂
        · subst hx4
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
              Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne hx3 hx4, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hx3 hx4]

/-- Peeling off all ineffective swaps from `(σ * liftPerm T hT τ) * net d l h e`:
when all `2 h` endpoints are pairwise distinct and every ineffective edge's `a_h`-orbit
avoids all cutpoints `T j` and all other proposal endpoints, dropping ineffective swaps
moves `ranks` by at most `h * a_h / V`. -/
theorem ranks_mul_net_sub_eff_le {d l k h a_h : ℕ}
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (τ : Equiv.Perm (Fin k)) (e : Fin h → E d l)
    (hdisj : ∀ i j : Fin h, i ≠ j →
      (e i).1 ≠ (e j).1 ∧ (e i).1 ≠ edgeEnd2 (e j) ∧
      edgeEnd2 (e i) ≠ (e j).1 ∧ edgeEnd2 (e i) ≠ edgeEnd2 (e j))
    (hno_cut : ∀ (i : Fin h) (s : ℕ), s ≤ a_h → ∀ j : Fin k,
      (σ : X d l → X d l)^[s] (e i).1 ≠ T j ∧ (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ T j)
    (hno_orb : ∀ (i j : Fin h), i ≠ j → ∀ s : ℕ, s ≤ a_h →
      (σ : X d l → X d l)^[s] (e i).1 ≠ (e j).1 ∧
      (σ : X d l → X d l)^[s] (e i).1 ≠ edgeEnd2 (e j) ∧
      (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ (e j).1 ∧
      (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ edgeEnd2 (e j))
    (P : Fin h → Bool) (hP : ∀ i : Fin h, P i = false → ¬ isEffEdge d l a_h σ (e i)) :
    let effL : List (Fin h) := (List.finRange h).filter (fun i => P i)
    ∀ r : ℕ,
      |ranks d l ((σ * liftPerm T hT τ) * net d l h e) r -
       ranks d l ((σ * liftPerm T hT τ) * (effL.map (fun i => step d l (e i))).prod) r| ≤
      (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
  intro effL r
  set σ' : Equiv.Perm (X d l) := σ * liftPerm T hT τ
  set ineffL : List (Fin h) := (List.finRange h).filter (fun i => !P i)
  have hcomm : ∀ i j : Fin h, step d l (e i) * step d l (e j) = step d l (e j) * step d l (e i) := by
    intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hdisj i j hij
      exact step_comm_of_disj_ends h1 h2 h3 h4
  have hcomm_prod : ∀ (a : Fin h) (M : List (Fin h)),
      step d l (e a) * (M.map (fun i => step d l (e i))).prod =
      (M.map (fun i => step d l (e i))).prod * step d l (e a) := by
    intro a M; induction M with
    | nil => simp
    | cons b tl ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [← mul_assoc, hcomm a b, mul_assoc, ih, ← mul_assoc]
  -- Factor `net d l h e = (effL.map step).prod * (ineffL.map step).prod` by pairwise commutativity:
  have hsplit_prod : ∀ L : List (Fin h),
      (L.map (fun i => step d l (e i))).prod =
      ((L.filter (fun i => P i)).map (fun i => step d l (e i))).prod *
      ((L.filter (fun i => !P i)).map (fun i => step d l (e i))).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.filter_cons, ih]
      cases hPa : P a
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons, List.prod_cons]
        rw [← mul_assoc, hcomm_prod a _, mul_assoc]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.map_cons, List.prod_cons, mul_assoc]
  have hnet_eq : net d l h e =
      (effL.map (fun i => step d l (e i))).prod * (ineffL.map (fun i => step d l (e i))).prod :=
    hsplit_prod (List.finRange h)
  rw [hnet_eq, ← mul_assoc]
  -- Helper: any list `M` of distinct indices disjoint from `i` leaves `isEffEdge σ (e i)` invariant!
  have heff_inv : ∀ (M : List (Fin h)) (i : Fin h), (∀ j ∈ M, j ≠ i) →
      let α : Equiv.Perm (X d l) := σ' * (M.map (fun j => step d l (e j))).prod
      isEffEdge d l a_h α (e i) ↔ isEffEdge d l a_h σ (e i) := by
    intro M i hM α
    have hprod_fix : ∀ (N : List (Fin h)) (x : X d l), (∀ j ∈ N, x ≠ (e j).1 ∧ x ≠ edgeEnd2 (e j)) →
        ((N.map (fun j => step d l (e j))).prod) x = x := by
      intro N x hx; induction N with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        rw [ih (fun j hj => hx j (List.mem_cons_of_mem a hj)), step_eq_swap_ends]
        exact Equiv.swap_apply_of_ne_of_ne (hx a List.mem_cons_self).1 (hx a List.mem_cons_self).2
    have hiter_eq : ∀ (v : X d l), (v = (e i).1 ∨ v = edgeEnd2 (e i)) →
        ∀ s : ℕ, s ≤ a_h → (α : X d l → X d l)^[s] v = (σ : X d l → X d l)^[s] v := by
      intro v hv s hs
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        set y := (σ : X d l → X d l)^[s] v
        have hy_prod : ((M.map (fun j => step d l (e j))).prod) y = y := by
          apply hprod_fix M; intro j hj
          have hij : i ≠ j := (hM j hj).symm
          obtain ⟨h1, h2, h3, h4⟩ := hno_orb i j hij s (by omega)
          rcases hv with rfl | rfl
          · exact ⟨h1, h2⟩
          · exact ⟨h3, h4⟩
        have hy_lift : liftPerm T hT τ y = y := by
          apply liftPerm_apply_not_mem hT τ
          intro j
          obtain ⟨hc1, hc2⟩ := hno_cut i s (by omega) j
          rcases hv with rfl | rfl
          · exact hc1.symm
          · exact hc2.symm
        dsimp only [α, σ', Equiv.Perm.mul_apply]
        rw [hy_prod, hy_lift]
    have hu_eq := hiter_eq (e i).1 (Or.inl rfl)
    have hv_eq := hiter_eq (edgeEnd2 (e i)) (Or.inr rfl)
    unfold isEffEdge; dsimp only
    change (a_h < len d l α (e i).1 ∧ a_h < len d l α (edgeEnd2 (e i)) ∧
        ∀ s, 1 ≤ s → s ≤ a_h → (α : X d l → X d l)^[s] (e i).1 ≠ edgeEnd2 (e i) ∧
          (α : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ (e i).1) ↔
      (a_h < len d l σ (e i).1 ∧ a_h < len d l σ (edgeEnd2 (e i)) ∧
        ∀ s, 1 ≤ s → s ≤ a_h → (σ : X d l → X d l)^[s] (e i).1 ≠ edgeEnd2 (e i) ∧
          (σ : X d l → X d l)^[s] (edgeEnd2 (e i)) ≠ (e i).1)
    rw [lt_len_iff_iter_ne α, lt_len_iff_iter_ne α, lt_len_iff_iter_ne σ, lt_len_iff_iter_ne σ]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun s hs1 hsa => by rw [← hu_eq s hsa]; exact h1 s hs1 hsa,
              fun s hs1 hsa => by rw [← hv_eq s hsa]; exact h2 s hs1 hsa,
              fun s hs1 hsa => by rw [← hu_eq s hsa, ← hv_eq s hsa]; exact h3 s hs1 hsa⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun s hs1 hsa => by rw [hu_eq s hsa]; exact h1 s hs1 hsa,
              fun s hs1 hsa => by rw [hv_eq s hsa]; exact h2 s hs1 hsa,
              fun s hs1 hsa => by rw [hu_eq s hsa, hv_eq s hsa]; exact h3 s hs1 hsa⟩
  -- Peel `ineffL` one element at a time by induction on `K : List (Fin h)`:
  have hpeel : ∀ (K : List (Fin h)), K.Nodup →
      (∀ i ∈ K, P i = false) →
      |ranks d l (σ' * (effL.map (fun i => step d l (e i))).prod * (K.map (fun i => step d l (e i))).prod) r -
       ranks d l (σ' * (effL.map (fun i => step d l (e i))).prod) r| ≤
      (K.length : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
    intro K hnd hKP
    induction K with
    | nil => simp
    | cons a tl ih =>
      obtain ⟨ha_not_tl, htl_nd⟩ := List.nodup_cons.mp hnd
      have hPa : P a = false := hKP a List.mem_cons_self
      have htl_P : ∀ i ∈ tl, P i = false := fun i hi => hKP i (List.mem_cons_of_mem a hi)
      have hcomm_a : step d l (e a) * (tl.map (fun i => step d l (e i))).prod =
          (tl.map (fun i => step d l (e i))).prod * step d l (e a) := hcomm_prod a tl
      -- Simplify `σ' * eff * (a :: tl) = (σ' * (eff ++ tl)) * step (e a)`:
      have hrew : σ' * (effL.map (fun i => step d l (e i))).prod * ((a :: tl).map (fun i => step d l (e i))).prod =
          (σ' * ((effL ++ tl).map (fun i => step d l (e i))).prod) * step d l (e a) := by
        simp only [List.map_cons, List.prod_cons, hcomm_a, List.map_append, List.prod_append, mul_assoc]
      have hrew_prev : σ' * ((effL ++ tl).map (fun i => step d l (e i))).prod =
          σ' * (effL.map (fun i => step d l (e i))).prod * (tl.map (fun i => step d l (e i))).prod := by
        simp only [List.map_append, List.prod_append, mul_assoc]
      have hdisj_a : ∀ j ∈ effL ++ tl, j ≠ a := by
        intro j hj hja; subst hja
        rcases List.mem_append.mp hj with heff | htl
        · have hPj : P j = true := (List.mem_filter.mp heff).2
          rw [hPa] at hPj; cases hPj
        · exact ha_not_tl htl
      have hneff_a : ¬ isEffEdge d l a_h (σ' * ((effL ++ tl).map (fun i => step d l (e i))).prod) (e a) :=
        (heff_inv (effL ++ tl) a hdisj_a).not.mpr (hP a hPa)
      have hstep1 := ranks_mul_swap_sub_le_of_not_eff _ (e a) hneff_a r
      have hstep2 := ih htl_nd htl_P
      rw [hrew]
      have htri := abs_sub_le
        (ranks d l ((σ' * ((effL ++ tl).map (fun i => step d l (e i))).prod) * step d l (e a)) r)
        (ranks d l (σ' * ((effL ++ tl).map (fun i => step d l (e i))).prod) r)
        (ranks d l (σ' * (effL.map (fun i => step d l (e i))).prod) r)
      rw [← hrew_prev] at hstep2
      have hlen_cast : (((a :: tl).length : ℕ) : ℝ) = (tl.length : ℝ) + 1 := by simp
      rw [hlen_cast]
      calc _ ≤ (a_h : ℝ) / (V d l : ℝ) + (tl.length : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
              linarith [htri, hstep1, hstep2]
        _ = ((tl.length : ℝ) + 1) * (a_h : ℝ) / (V d l : ℝ) := by ring
  have hind_nd : ineffL.Nodup := (List.nodup_finRange h).filter _
  have hind_P : ∀ i ∈ ineffL, P i = false := fun i hi => by
    have h1 := (List.mem_filter.mp hi).2
    cases hPi : P i <;> simp [hPi] at h1 ⊢
  have hlen_le : ineffL.length ≤ h :=
    (List.length_filter_le _ _).trans_eq (List.length_finRange)
  have hbd := hpeel ineffL hind_nd hind_P
  have hle_R : (ineffL.length : ℝ) * (a_h : ℝ) / (V d l : ℝ) ≤ (h : ℝ) * (a_h : ℝ) / (V d l : ℝ) := by
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen_le) (Nat.cast_nonneg _)
  exact hbd.trans hle_R

end IneffectiveSwapRemoval

section UniformEdgeAverages

/-- Average of `f e.1` over uniform `e : E d l` equals the uniform average over `x : X d l`. -/
lemma avg_edge_fst {d l : ℕ} (hd1 : 1 ≤ d) (f : X d l → ℝ) :
    (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, f e.1 =
      (1 / (V d l : ℝ)) * ∑ x : X d l, f x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  rw [card_E, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hd_pos.ne', hV_pos.ne']

/-- Average of `f (edgeEnd2 e)` over uniform `e : E d l` equals the uniform average over `x : X d l`. -/
lemma avg_edge_snd {d l : ℕ} (hd1 : 1 ≤ d) (f : X d l → ℝ) :
    (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, f (edgeEnd2 e) =
      (1 / (V d l : ℝ)) * ∑ x : X d l, f x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  rw [card_E, Nat.cast_mul, Fintype.sum_prod_type_right]
  have hdir : ∀ dir : Fin d, ∑ x : X d l, f (edgeEnd2 (x, dir)) = ∑ x : X d l, f x := fun dir => by
    unfold edgeEnd2
    exact Equiv.sum_comp (Equiv.addRight (NearestArcPrep.eVecT d (l + 3) dir)) f
  simp_rw [hdir, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne', hV_pos.ne']

open Classical in
/-- Uniform edge expectation of the weight of the segment containing `e.1` equals `∑ w_j^2`. -/
lemma avg_edge_segWeight_fst {d l k : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    (1 / (Fintype.card (E d l) : ℝ)) *
      ∑ e : E d l, (∑ j : Fin k, if e.1 ∈ inArc σ T hT j then segWeight σ T hT j else 0) =
      ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
  rw [avg_edge_fst hd1 (fun x => ∑ j : Fin k, if x ∈ inArc σ T hT j then segWeight σ T hT j else 0),
      Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : Finset.univ.filter (fun x : X d l => x ∈ inArc σ T hT j) = inArc σ T hT j := by
    ext x; simp
  rw [hfilt, card_inArc σ T hT j]
  unfold segWeight; ring

open Classical in
/-- Uniform edge expectation of the weight of the segment containing `edgeEnd2 e` equals `∑ w_j^2`. -/
lemma avg_edge_segWeight_snd {d l k : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    (1 / (Fintype.card (E d l) : ℝ)) *
      ∑ e : E d l, (∑ j : Fin k, if edgeEnd2 e ∈ inArc σ T hT j then segWeight σ T hT j else 0) =
      ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
  rw [avg_edge_snd hd1 (fun x => ∑ j : Fin k, if x ∈ inArc σ T hT j then segWeight σ T hT j else 0),
      Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hfilt : Finset.univ.filter (fun x : X d l => x ∈ inArc σ T hT j) = inArc σ T hT j := by
    ext x; simp
  rw [hfilt, card_inArc σ T hT j]
  unfold segWeight; ring

open Classical in
/-- Probability that two independent uniform edges share an incoming segment `inArc j`
(at any pair of their 4 endpoints) is at most `4 * ∑ w_j^2`. -/
lemma avg_edge_pair_same_inArc_le {d l k : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T) :
    (1 / (Fintype.card (E d l) : ℝ) ^ 2) *
      ∑ e₁ : E d l, ∑ e₂ : E d l,
        (if ∃ j : Fin k,
          (e₁.1 ∈ inArc σ T hT j ∨ edgeEnd2 e₁ ∈ inArc σ T hT j) ∧
          (e₂.1 ∈ inArc σ T hT j ∨ edgeEnd2 e₂ ∈ inArc σ T hT j)
         then (1 : ℝ) else 0) ≤
      4 * ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by
    rw [card_E]; have := V_pos d l; positivity
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hpt : ∀ e₁ e₂ : E d l,
      (if ∃ j : Fin k,
        (e₁.1 ∈ inArc σ T hT j ∨ edgeEnd2 e₁ ∈ inArc σ T hT j) ∧
        (e₂.1 ∈ inArc σ T hT j ∨ edgeEnd2 e₂ ∈ inArc σ T hT j)
       then (1 : ℝ) else 0) ≤
      ∑ j : Fin k,
        ((if e₁.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₁ ∈ inArc σ T hT j then (1 : ℝ) else 0)) *
        ((if e₂.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ inArc σ T hT j then (1 : ℝ) else 0)) := by
    intro e₁ e₂
    by_cases hex : ∃ j : Fin k,
        (e₁.1 ∈ inArc σ T hT j ∨ edgeEnd2 e₁ ∈ inArc σ T hT j) ∧
        (e₂.1 ∈ inArc σ T hT j ∨ edgeEnd2 e₂ ∈ inArc σ T hT j)
    · rw [if_pos hex]; obtain ⟨j₀, hj1, hj2⟩ := hex
      have h1 : (1 : ℝ) ≤ (if e₁.1 ∈ inArc σ T hT j₀ then (1 : ℝ) else 0) +
          (if edgeEnd2 e₁ ∈ inArc σ T hT j₀ then (1 : ℝ) else 0) := by
        rcases hj1 with h | h <;> simp [h] <;> split_ifs <;> norm_num
      have h2 : (1 : ℝ) ≤ (if e₂.1 ∈ inArc σ T hT j₀ then (1 : ℝ) else 0) +
          (if edgeEnd2 e₂ ∈ inArc σ T hT j₀ then (1 : ℝ) else 0) := by
        rcases hj2 with h | h <;> simp [h] <;> split_ifs <;> norm_num
      calc (1 : ℝ) ≤ _ := by nlinarith
        _ ≤ ∑ j : Fin k, _ := Finset.single_le_sum
            (f := fun j =>
              ((if e₁.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₁ ∈ inArc σ T hT j then (1 : ℝ) else 0)) *
              ((if e₂.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ inArc σ T hT j then (1 : ℝ) else 0)))
            (fun _ _ => by positivity) (Finset.mem_univ j₀)
    · rw [if_neg hex]; exact Finset.sum_nonneg fun _ _ => by positivity
  have h1 : ∀ j : Fin k,
      (1 / (Fintype.card (E d l) : ℝ)) *
        ∑ e : E d l, ((if e.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) +
          (if edgeEnd2 e ∈ inArc σ T hT j then (1 : ℝ) else 0)) =
      2 * segWeight σ T hT j := by
    intro j
    rw [Finset.sum_add_distrib, mul_add,
        avg_edge_fst hd1 (fun x => if x ∈ inArc σ T hT j then (1 : ℝ) else 0),
        avg_edge_snd hd1 (fun x => if x ∈ inArc σ T hT j then (1 : ℝ) else 0)]
    have hfilt : (∑ x : X d l, if x ∈ inArc σ T hT j then (1 : ℝ) else 0) = (inLen σ T hT j : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : Finset.univ.filter (fun x : X d l => x ∈ inArc σ T hT j) = inArc σ T hT j := by ext x; simp
      rw [this, card_inArc σ T hT j]
    rw [hfilt]; unfold segWeight; ring
  calc (1 / (Fintype.card (E d l) : ℝ) ^ 2) * ∑ e₁ : E d l, ∑ e₂ : E d l, _
      ≤ (1 / (Fintype.card (E d l) : ℝ) ^ 2) * ∑ e₁ : E d l, ∑ e₂ : E d l, ∑ j : Fin k,
          ((if e₁.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₁ ∈ inArc σ T hT j then (1 : ℝ) else 0)) *
          ((if e₂.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ inArc σ T hT j then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₁ _ => Finset.sum_le_sum fun e₂ _ => hpt e₁ e₂) (by positivity)
    _ = ∑ j : Fin k,
          ((1 / (Fintype.card (E d l) : ℝ)) *
            ∑ e₁ : E d l, ((if e₁.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) +
              (if edgeEnd2 e₁ ∈ inArc σ T hT j then (1 : ℝ) else 0))) *
          ((1 / (Fintype.card (E d l) : ℝ)) *
            ∑ e₂ : E d l, ((if e₂.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) +
              (if edgeEnd2 e₂ ∈ inArc σ T hT j then (1 : ℝ) else 0))) := by
        have hswap : ∀ e₁ : E d l,
            (∑ e₂ : E d l, ∑ j : Fin k,
              ((if e₁.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₁ ∈ inArc σ T hT j then (1 : ℝ) else 0)) *
              ((if e₂.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ inArc σ T hT j then (1 : ℝ) else 0))) =
            ∑ j : Fin k, ∑ e₂ : E d l,
              ((if e₁.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₁ ∈ inArc σ T hT j then (1 : ℝ) else 0)) *
              ((if e₂.1 ∈ inArc σ T hT j then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ inArc σ T hT j then (1 : ℝ) else 0)) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ = ∑ j : Fin k, (2 * segWeight σ T hT j) * (2 * segWeight σ T hT j) := by
        apply Finset.sum_congr rfl; intro j _; rw [h1 j]
    _ = 4 * ∑ j : Fin k, (segWeight σ T hT j) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

open Classical in
/-- Probability that a uniform edge `e₂` hits the `a_h`-step orbit of `e₁` is `≤ 4 (a_h + 1) / V`. -/
lemma avg_edge_short_orbit_overlap_le {d l a_h : ℕ} (hd1 : 1 ≤ d)
    (σ : Equiv.Perm (X d l)) (e₁ : E d l) :
    (1 / (Fintype.card (E d l) : ℝ)) *
      ∑ e₂ : E d l,
        (if ∃ s ≤ a_h,
          (σ : X d l → X d l)^[s] e₁.1 = e₂.1 ∨
          (σ : X d l → X d l)^[s] e₁.1 = edgeEnd2 e₂ ∨
          (σ : X d l → X d l)^[s] (edgeEnd2 e₁) = e₂.1 ∨
          (σ : X d l → X d l)^[s] (edgeEnd2 e₁) = edgeEnd2 e₂
         then (1 : ℝ) else 0) ≤
      4 * ((a_h + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
  let S : Finset (X d l) :=
    ((Finset.range (a_h + 1)).image fun s => (σ : X d l → X d l)^[s] e₁.1) ∪
    ((Finset.range (a_h + 1)).image fun s => (σ : X d l → X d l)^[s] (edgeEnd2 e₁))
  have hS_card : (S.card : ℝ) ≤ 2 * ((a_h + 1 : ℕ) : ℝ) := by
    have h1 : S.card ≤ (a_h + 1) + (a_h + 1) :=
      (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (Finset.card_image_le.trans (by simp)))
    have h2 : (S.card : ℝ) ≤ (((a_h + 1) + (a_h + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢; linarith
  have hpt : ∀ e₂ : E d l,
      (if ∃ s ≤ a_h,
        (σ : X d l → X d l)^[s] e₁.1 = e₂.1 ∨
        (σ : X d l → X d l)^[s] e₁.1 = edgeEnd2 e₂ ∨
        (σ : X d l → X d l)^[s] (edgeEnd2 e₁) = e₂.1 ∨
        (σ : X d l → X d l)^[s] (edgeEnd2 e₁) = edgeEnd2 e₂
       then (1 : ℝ) else 0) ≤
      (if e₂.1 ∈ S then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ S then (1 : ℝ) else 0) := by
    intro e₂
    by_cases h : ∃ s ≤ a_h,
        (σ : X d l → X d l)^[s] e₁.1 = e₂.1 ∨
        (σ : X d l → X d l)^[s] e₁.1 = edgeEnd2 e₂ ∨
        (σ : X d l → X d l)^[s] (edgeEnd2 e₁) = e₂.1 ∨
        (σ : X d l → X d l)^[s] (edgeEnd2 e₁) = edgeEnd2 e₂
    · rw [if_pos h]
      obtain ⟨s, hs, hor⟩ := h
      have hs_rng : s ∈ Finset.range (a_h + 1) := Finset.mem_range.mpr (by omega)
      rcases hor with h1 | h2 | h3 | h4
      · have hm : e₂.1 ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs_rng, h1⟩)
        rw [if_pos hm]; split_ifs <;> norm_num
      · have hm : edgeEnd2 e₂ ∈ S := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs_rng, h2⟩)
        rw [if_pos hm]; split_ifs <;> norm_num
      · have hm : e₂.1 ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs_rng, h3⟩)
        rw [if_pos hm]; split_ifs <;> norm_num
      · have hm : edgeEnd2 e₂ ∈ S := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs_rng, h4⟩)
        rw [if_pos hm]; split_ifs <;> norm_num
    · rw [if_neg h]; positivity
  have hsum_S : (1 / (V d l : ℝ)) * ∑ x : X d l, (if x ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) / (V d l : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    have hfilt : Finset.univ.filter (fun x : X d l => x ∈ S) = S := by ext x; simp
    rw [hfilt]
  calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l, _
      ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l,
          ((if e₂.1 ∈ S then (1 : ℝ) else 0) + (if edgeEnd2 e₂ ∈ S then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e₂ _ => hpt e₂) (by positivity)
    _ = (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l, (if e₂.1 ∈ S then (1 : ℝ) else 0) +
        (1 / (Fintype.card (E d l) : ℝ)) * ∑ e₂ : E d l, (if edgeEnd2 e₂ ∈ S then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, mul_add]
    _ = 2 * ((S.card : ℝ) / (V d l : ℝ)) := by
        rw [avg_edge_fst hd1 (fun x => if x ∈ S then (1 : ℝ) else 0),
            avg_edge_snd hd1 (fun x => if x ∈ S then (1 : ℝ) else 0), hsum_S]; ring
    _ ≤ 4 * ((a_h + 1 : ℕ) : ℝ) / (V d l : ℝ) := by
        have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
        rw [show 2 * ((S.card : ℝ) / (V d l : ℝ)) = (2 * (S.card : ℝ)) / (V d l : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hV_pos.le

open Classical in
/-- Probability that a uniform edge `e₂` lies within `2 * R` of `e₁.1` is `≤ (4 R + 1)^d / V`. -/
lemma avg_edge_ball_overlap_le {d l R : ℕ} (hd1 : 1 ≤ d) (e₁ : E d l) :
    (1 / (Fintype.card (E d l) : ℝ)) *
      ∑ e₂ : E d l, (if torusDist d (l + 3) e₁.1 e₂.1 ≤ 2 * R then (1 : ℝ) else 0) ≤
      ((4 * R + 1 : ℕ) : ℝ) ^ d / (V d l : ℝ) := by
  rw [avg_edge_fst hd1 (fun y => if torusDist d (l + 3) e₁.1 y ≤ 2 * R then (1 : ℝ) else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
  have hcard := card_dist_le d l (2 * R) e₁.1
  have hcard' : (Finset.univ.filter fun y : X d l => torusDist d (l + 3) e₁.1 y ≤ 2 * R).card ≤ (4 * R + 1) ^ d := by
    simpa [show 2 * (2 * R) + 1 = 4 * R + 1 by omega] using hcard
  have hR : (((Finset.univ.filter fun y : X d l => torusDist d (l + 3) e₁.1 y ≤ 2 * R).card : ℕ) : ℝ) ≤
      ((4 * R + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hcard'
  exact div_le_div_of_nonneg_right hR (Nat.cast_nonneg _)

end UniformEdgeAverages

section EffectiveEdgeSegmentCheck

/-- If `x, y` lie in the same `inArc σ T hT j`, then either the forward arc `x → y` or `y → x`
avoids all cutpoints `T i`. -/
lemma same_inArc_imp_arc_avoids_cut {d l k : ℕ}
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    {j : Fin k} {x y : X d l} (hxy : x ≠ y)
    (hx : x ∈ inArc σ T hT j) (hy : y ∈ inArc σ T hT j) :
    (∃ p : ℕ, 1 ≤ p ∧ p < len d l σ x ∧ (σ : X d l → X d l)^[p] x = y ∧
      ∀ r < p, ∀ i : Fin k, (σ : X d l → X d l)^[r] x ≠ T i) ∨
    (∃ p : ℕ, 1 ≤ p ∧ p < len d l σ y ∧ (σ : X d l → X d l)^[p] y = x ∧
      ∀ r < p, ∀ i : Fin k, (σ : X d l → X d l)^[r] y ≠ T i) := by
  unfold inArc at hx hy
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  obtain ⟨ha1, ha_le⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb1, hb_le⟩ := Finset.mem_Icc.mp hb
  set j₀ : Fin k := (segPerm σ T hT)⁻¹ j
  have hL_eq : inLen σ T hT j = outLen d l σ T j₀ := rfl
  have hspec := outLen_spec σ T j₀
  have hlen_x : len d l σ ((σ : X d l → X d l)^[a] (T j₀)) = len d l σ (T j₀) :=
    len_iterate_eq d l σ (T j₀) a
  have hlen_y : len d l σ ((σ : X d l → X d l)^[b] (T j₀)) = len d l σ (T j₀) :=
    len_iterate_eq d l σ (T j₀) b
  have hL_le : inLen σ T hT j ≤ len d l σ (T j₀) := inLen_le_len σ T hT j
  have hne_ab : a ≠ b := fun heq => hxy (by rw [heq])
  rcases lt_or_gt_of_ne hne_ab with hab | hba
  · left
    refine ⟨b - a, by omega, by omega, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, show b - a + a = b by omega]
    · intro r hr i heq
      rw [← Function.iterate_add_apply] at heq
      have hpos : 0 < r + a := by omega
      have hlt : r + a < outLen d l σ T j₀ := by omega
      exact hspec.2.2.2 (r + a) hpos hlt i heq
  · right
    refine ⟨a - b, by omega, by omega, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, show a - b + b = a by omega]
    · intro r hr i heq
      rw [← Function.iterate_add_apply] at heq
      have hpos : 0 < r + b := by omega
      have hlt : r + b < outLen d l σ T j₀ := by omega
      exact hspec.2.2.2 (r + b) hpos hlt i heq

/-- If `x` and `y` have `len > a_h` and no `≤ a_h` arc between them, yet either `x` is uncut,
`y` is uncut, or `x, y` lie in the same `inArc j`, then one of the 4 intermediate/uncut events holds! -/
lemma eff_bad_imp_cases {d l k a_h m : ℕ}
    (σ : Equiv.Perm (X d l)) (T : Fin k → X d l) (hT : Function.Injective T)
    (e : E d l) (heff : isEffEdge d l a_h σ e) (hm_ge : a_h ≤ m)
    (hbad : (∀ j : Fin k, e.1 ∉ inArc σ T hT j) ∨
            (∀ j : Fin k, edgeEnd2 e ∉ inArc σ T hT j) ∨
            (∃ j : Fin k, e.1 ∈ inArc σ T hT j ∧ edgeEnd2 e ∈ inArc σ T hT j)) :
    (a_h < len d l σ e.1 ∧ len d l σ e.1 ≤ m) ∨
    (a_h < len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m) ∨
    hasFirstHit d l σ e.1 (edgeEnd2 e) (a_h + 1) m ∨
    hasFirstHit d l σ (edgeEnd2 e) e.1 (a_h + 1) m ∨
    (m < len d l σ e.1 ∧ ∀ i : Fin k, T i ∉ arc d l σ e.1 m) ∨
    (m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, T i ∉ arc d l σ (edgeEnd2 e) m) := by
  have huv_ne : e.1 ≠ edgeEnd2 e := by
    intro heq
    have hc : e.1 e.2 = e.1 e.2 + (1 : ZMod (l + 3)) := by
      have h0 := congrFun heq e.2
      simpa [edgeEnd2, NearestArcPrep.eVecT] using h0
    have h10 : (1 : ZMod (l + 3)) = 0 := by
      have := sub_eq_zero.mpr hc.symm; simpa using this
    have : Fact (1 < l + 3) := ⟨by omega⟩
    exact one_ne_zero h10
  have hmem_bi : ∀ v : X d l, (∃ j : Fin k, v ∈ inArc σ T hT j) ↔ ∃ j : Fin k, T j ∈ cycleFinset σ v := by
    intro v
    have h1 := Finset.ext_iff.mp (biUnion_inArc_eq σ T hT) v
    simpa [Finset.mem_biUnion, Finset.mem_filter] using h1
  rcases hbad with h1 | h2 | ⟨j₀, hj1, hj2⟩
  · -- `e.1` uncut:
    have huncut : ∀ i : Fin k, T i ∉ cycleFinset σ e.1 := fun i hi => by
      obtain ⟨j, hj⟩ := (hmem_bi e.1).mpr ⟨i, hi⟩; exact h1 j hj
    by_cases hlm : len d l σ e.1 ≤ m
    · exact Or.inl ⟨heff.1, hlm⟩
    · right; right; right; right; left
      refine ⟨by omega, fun i hi => huncut i ?_⟩
      rcases Finset.mem_image.mp hi with ⟨r, hr, hr_eq⟩
      exact (mem_cycleFinset_iff_exists_iterate σ e.1 _).mpr ⟨r, hr_eq⟩
  · -- `edgeEnd2 e` uncut:
    have huncut : ∀ i : Fin k, T i ∉ cycleFinset σ (edgeEnd2 e) := fun i hi => by
      obtain ⟨j, hj⟩ := (hmem_bi (edgeEnd2 e)).mpr ⟨i, hi⟩; exact h2 j hj
    by_cases hlm : len d l σ (edgeEnd2 e) ≤ m
    · exact Or.inr (Or.inl ⟨heff.2.1, hlm⟩)
    · right; right; right; right; right
      refine ⟨by omega, fun i hi => huncut i ?_⟩
      rcases Finset.mem_image.mp hi with ⟨r, hr, hr_eq⟩
      exact (mem_cycleFinset_iff_exists_iterate σ (edgeEnd2 e) _).mpr ⟨r, hr_eq⟩
  · -- `e.1` and `edgeEnd2 e` in the same `inArc j₀`:
    rcases same_inArc_imp_arc_avoids_cut σ T hT huv_ne hj1 hj2 with
      ⟨p, hp1, hplen, hpeq, havoid⟩ | ⟨p, hp1, hplen, hpeq, havoid⟩
    · have hp_gt : a_h < p := by
        by_contra hle; push Not at hle
        exact (heff.2.2 p hp1 hle).1 hpeq
      by_cases hpm : p ≤ m
      · right; right; left
        refine ⟨p, by omega, hpm, hpeq, fun r hr1 hrp hr_y => ?_⟩
        have hsub : (σ : X d l → X d l)^[p - r] e.1 = e.1 := by
          apply σ.injective.iterate r
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hrp), hpeq, hr_y]
        have := len_le_of_iterate_eq σ e.1 (by omega) hsub; omega
      · right; right; right; right; left
        refine ⟨by omega, fun i hi => ?_⟩
        rcases Finset.mem_image.mp hi with ⟨r, hr, hr_eq⟩
        exact havoid r (by have := Finset.mem_range.mp hr; omega) i hr_eq
    · have hp_gt : a_h < p := by
        by_contra hle; push Not at hle
        exact (heff.2.2 p hp1 hle).2 hpeq
      by_cases hpm : p ≤ m
      · right; right; right; left
        refine ⟨p, by omega, hpm, hpeq, fun r hr1 hrp hr_x => ?_⟩
        have hsub : (σ : X d l → X d l)^[p - r] (edgeEnd2 e) = edgeEnd2 e := by
          apply σ.injective.iterate r
          rw [← Function.iterate_add_apply, Nat.add_sub_of_le (le_of_lt hrp), hpeq, hr_x]
        have := len_le_of_iterate_eq σ (edgeEnd2 e) (by omega) hsub; omega
      · right; right; right; right; right
        refine ⟨by omega, fun i hi => ?_⟩
        rcases Finset.mem_image.mp hi with ⟨r, hr, hr_eq⟩
        exact havoid r (by have := Finset.mem_range.mp hr; omega) i hr_eq

open Classical in
/-- Single effective-edge bad probability: averaged over `σ ~ avg d l a`, `z`, `t : BoxInj`,
and uniform `e : E d l`, the probability that `e` is effective yet fails to land in two
distinct cut segments is bounded by cycle-window + Q28 + `arcDiscrep`/arc-miss bounds. -/
theorem prob_eff_edge_bad_le {d l r k m : ℕ} (hd : 3 ≤ d) (hr1 : 1 ≤ r) (hr : r ≤ l + 3)
    (hkr : k ≤ r ^ d) {a : ℝ} (ha : β₀_Q5 d ≤ a)
    (hL : L₀_Q5 d a ≤ l + 3)
    (hm_ge : a_loc l + 1 ≤ m) (hmV : m ≤ V d l)
    (hq_lo : B_boot d a * (k_boot d a : ℝ) / (V d l : ℝ) ≤ 1 / (4 * (m : ℝ)))
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ (m : ℝ) / (V d l : ℝ)) :
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ =>
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if isEffEdge d l (a_loc l) σ e ∧
              ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                             edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
            then (1 : ℝ) else 0)) ≤
      (16 * (d : ℝ) + 6) * C_win d a *
        (Φ_fn d ((a_loc l + 1 : ℕ) : ℝ) + (m : ℝ) / (V d l : ℝ)) +
      8 * Real.exp (-((a_loc l + 1 : ℕ) : ℝ)) +
      2 * ((2 / δ) * ((1 / (V d l : ℝ)) * ∑ z : X d l, avg d l a (arcDiscrep d l r z)) +
           Real.exp (-((k : ℝ) * δ / 2))) := by
  have hd1 : 1 ≤ d := by omega
  have ha16 : 16 ≤ a := le_trans (sixteen_le_β₀_Q5 d) ha
  have ha1 : 1 ≤ a := by linarith
  have hV_pos : (0 : ℝ) < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have hBI_pos : (0 : ℝ) < (Fintype.card (BoxInj d l r k) : ℝ) := Nat.cast_pos.mpr (card_boxInj_pos hr hkr)
  have hE_pos : (0 : ℝ) < (Fintype.card (E d l) : ℝ) := by rw [card_E]; positivity
  set n0 : ℕ := a_loc l + 1
  have hn0_4 : 4 ≤ n0 := by have := a_loc_ge_4 l; omega
  have hpt : ∀ (z : X d l) (t : BoxInj d l r k) (σ : Equiv.Perm (X d l)) (e : E d l),
      (if isEffEdge d l (a_loc l) σ e ∧
        ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
         (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
         (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                       edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
       then (1 : ℝ) else 0) ≤
      (if n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m then (1 : ℝ) else 0) +
      (if n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m then (1 : ℝ) else 0) +
      (if hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m then (1 : ℝ) else 0) +
      (if hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m then (1 : ℝ) else 0) +
      (if m < len d l σ e.1 ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ e.1 m then (1 : ℝ) else 0) +
      (if m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ (edgeEnd2 e) m then (1 : ℝ) else 0) := by
    intro z t σ e
    by_cases h : isEffEdge d l (a_loc l) σ e ∧
        ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
         (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
         (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                       edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
    · rw [if_pos h]
      have hite : ∀ (P : Prop) [Decidable P], (0 : ℝ) ≤ if P then (1 : ℝ) else 0 :=
        fun _ _ => by split_ifs <;> norm_num
      have hcases := eff_bad_imp_cases (m := m) σ (shiftedCut t z) (shiftedCut_injective t z) e h.1 (by dsimp only [n0] at hm_ge; omega) h.2
      rcases hcases with c1 | c2 | c3 | c4 | c5 | c6
      · rw [if_pos (show n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m by omega)]
        linarith [hite (n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m),
                  hite (hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m),
                  hite (hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m),
                  hite (m < len d l σ e.1 ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ e.1 m),
                  hite (m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ (edgeEnd2 e) m)]
      · rw [if_pos (show n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m by omega)]
        linarith [hite (n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m),
                  hite (hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m),
                  hite (hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m),
                  hite (m < len d l σ e.1 ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ e.1 m),
                  hite (m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ (edgeEnd2 e) m)]
      · rw [if_pos c3]
        linarith [hite (n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m),
                  hite (n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m),
                  hite (hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m),
                  hite (m < len d l σ e.1 ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ e.1 m),
                  hite (m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ (edgeEnd2 e) m)]
      · rw [if_pos c4]
        linarith [hite (n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m),
                  hite (n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m),
                  hite (hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m),
                  hite (m < len d l σ e.1 ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ e.1 m),
                  hite (m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ (edgeEnd2 e) m)]
      · rw [if_pos c5]
        linarith [hite (n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m),
                  hite (n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m),
                  hite (hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m),
                  hite (hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m),
                  hite (m < len d l σ (edgeEnd2 e) ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ (edgeEnd2 e) m)]
      · rw [if_pos c6]
        linarith [hite (n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m),
                  hite (n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m),
                  hite (hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m),
                  hite (hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m),
                  hite (m < len d l σ e.1 ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ e.1 m)]
    · rw [if_neg h]; positivity
  -- Term bounds independent of `(z, t)` for Terms 1–4:
  have hwin : avg d l a (fun σ => if n0 ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) ≤
      C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) :=
    prob_cycle_window_le hd ha hL hn0_4 hm_ge hmV hq_lo 0
  have hwin_any : ∀ x : X d l,
      avg d l a (fun σ => if n0 ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0) ≤
      C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) := fun x =>
    prob_cycle_window_le hd ha hL hn0_4 hm_ge hmV hq_lo x
  have hT1 : avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
      if n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m then (1 : ℝ) else 0) ≤
      C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) := by
    have hrew : (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        if n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m then (1 : ℝ) else 0) =
        fun σ => (1 / (V d l : ℝ)) * ∑ x : X d l, if n0 ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0 := by
      funext σ; exact avg_edge_fst hd1 (fun x => if n0 ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0)
    rw [hrew, avg_mul_const, avg_sum]
    calc (1 / (V d l : ℝ)) * ∑ x : X d l, _
        ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hwin_any x) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hV_pos.ne', one_mul]
  have hT2 : avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
      if n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m then (1 : ℝ) else 0) ≤
      C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) := by
    have hrew : (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
        if n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m then (1 : ℝ) else 0) =
        fun σ => (1 / (V d l : ℝ)) * ∑ x : X d l, if n0 ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0 := by
      funext σ; exact avg_edge_snd hd1 (fun x => if n0 ≤ len d l σ x ∧ len d l σ x ≤ m then (1 : ℝ) else 0)
    rw [hrew, avg_mul_const, avg_sum]
    calc (1 / (V d l : ℝ)) * ∑ x : X d l, _
        ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hwin_any x) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hV_pos.ne', one_mul]
  have h2a_le : 2 / a ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h4a_le : 4 / a ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hwin_nn : 0 ≤ avg d l a (fun σ => if n0 ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) :=
    avg_nonneg d l (by linarith) fun _ => by split_ifs <;> norm_num
  have hT3 : avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
      if hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m then (1 : ℝ) else 0) ≤
      (8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) +
      4 * Real.exp (-(n0 : ℝ)) := by
    rw [avg_mul_const, avg_sum]
    have hbd_e : ∀ e : E d l,
        avg d l a (fun σ => if hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m then (1 : ℝ) else 0) ≤
        (8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) +
        4 * Real.exp (-(n0 : ℝ)) := fun e => by
      have h1 := prob_nn_firstHit_le_Q28 (d := d) (l := l) (n := n0) (m := m) ha1 (by omega) e.1 e.2
      have h2 : (8 * (d : ℝ) + 2 / a) * avg d l a (fun σ => if n0 ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) ≤
          (8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) :=
        mul_le_mul (by linarith) hwin hwin_nn (by positivity)
      have h3 : (4 / a) * Real.exp (-(n0 : ℝ)) ≤ 4 * Real.exp (-(n0 : ℝ)) :=
        mul_le_mul_of_nonneg_right h4a_le (Real.exp_pos _).le
      exact h1.trans (by linarith)
    calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, _
        ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l,
            ((8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) +
             4 * Real.exp (-(n0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hbd_e e) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hE_pos.ne', one_mul]
  have hT4 : avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
      if hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m then (1 : ℝ) else 0) ≤
      (8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) +
      4 * Real.exp (-(n0 : ℝ)) := by
    rw [avg_mul_const, avg_sum]
    have hbd_e : ∀ e : E d l,
        avg d l a (fun σ => if hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m then (1 : ℝ) else 0) ≤
        (8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) +
        4 * Real.exp (-(n0 : ℝ)) := fun e => by
      have h1 := prob_nn_firstHit_rev_le_Q28 (d := d) (l := l) (n := n0) (m := m) ha1 (by omega) e.1 e.2
      have h2 : (8 * (d : ℝ) + 2 / a) * avg d l a (fun σ => if n0 ≤ len d l σ 0 ∧ len d l σ 0 ≤ m then (1 : ℝ) else 0) ≤
          (8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) :=
        mul_le_mul (by linarith) hwin hwin_nn (by positivity)
      have h3 : (4 / a) * Real.exp (-(n0 : ℝ)) ≤ 4 * Real.exp (-(n0 : ℝ)) :=
        mul_le_mul_of_nonneg_right h4a_le (Real.exp_pos _).le
      exact h1.trans (by linarith)
    calc (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l, _
        ≤ (1 / (Fintype.card (E d l) : ℝ)) * ∑ _e : E d l,
            ((8 * (d : ℝ) + 2) * (C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ))) +
             4 * Real.exp (-(n0 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hbd_e e) (by positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            one_div_mul_cancel hE_pos.ne', one_mul]
  -- Terms 5 & 6: conditional arc-miss bound via `boxInj_arc_miss_prob_le` + Markov on `arcDiscrep`:
  have hmiss_z : ∀ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ =>
          (1 / (V d l : ℝ)) * ∑ x : X d l,
            if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)) ≤
      (2 / δ) * avg d l a (arcDiscrep d l r z) + Real.exp (-((k : ℝ) * δ / 2)) := by
    intro z
    have hswap : boxInjAvg d l r k (fun t =>
          avg d l a (fun σ =>
            (1 / (V d l : ℝ)) * ∑ x : X d l,
              if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)) =
        avg d l a (fun σ =>
          (1 / (V d l : ℝ)) * ∑ x : X d l,
            if m < len d l σ x then
              boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)
            else 0) := by
      unfold boxInjAvg
      rw [← avg_sum, ← avg_mul_const]
      apply congrArg (avg d l a); funext σ
      simp_rw [← Finset.mul_sum]
      rw [← mul_assoc, mul_comm (1 / (Fintype.card (BoxInj d l r k) : ℝ)), mul_assoc,
        Finset.sum_comm, Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro x _
      by_cases hlm : m < len d l σ x
      · simp [hlm]
      · simp [hlm]
    rw [hswap]
    have hσ_bd : ∀ σ : Equiv.Perm (X d l),
        (1 / (V d l : ℝ)) * ∑ x : X d l,
          (if m < len d l σ x then
            boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)
           else 0) ≤
        (2 / δ) * arcDiscrep d l r z σ + Real.exp (-((k : ℝ) * δ / 2)) := by
      intro σ
      by_cases hbig : δ / 2 < arcDiscrep d l r z σ
      · have hle1 : (1 / (V d l : ℝ)) * ∑ x : X d l,
            (if m < len d l σ x then
              boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)
             else 0) ≤ 1 := by
          calc _ ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, (1 : ℝ) := by
                apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by positivity)
                split_ifs
                · unfold boxInjAvg
                  calc _ ≤ (1 / (Fintype.card (BoxInj d l r k) : ℝ)) * ∑ _t : BoxInj d l r k, (1 : ℝ) :=
                        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num) (by positivity)
                    _ = 1 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                          one_div_mul_cancel hBI_pos.ne']
                · norm_num
            _ = 1 := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, mul_one,
                  one_div_mul_cancel hV_pos.ne']
        have hmk : 1 ≤ (2 / δ) * arcDiscrep d l r z σ := by
          rw [div_mul_eq_mul_div, one_le_div hδ_pos]; linarith
        linarith [Real.exp_pos (-((k : ℝ) * δ / 2))]
      · push Not at hbig
        have hpt_x : ∀ x : X d l,
            (if m < len d l σ x then
              boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)
             else 0) ≤ Real.exp (-((k : ℝ) * δ / 2)) := by
          intro x
          by_cases hlm : m < len d l σ x
          · rw [if_pos hlm]
            have hmiss := boxInj_arc_miss_prob_le hr1 hr hkr σ z x m (le_of_lt hlm)
            refine hmiss.trans (Real.exp_le_exp.mpr ?_)
            have hge : δ / 2 ≤ max 0 ((m : ℝ) / (V d l : ℝ) - arcDiscrep d l r z σ) :=
              le_trans (by linarith) (le_max_right _ _)
            have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
            nlinarith only [hge, hk_nn]
          · rw [if_neg hlm]; exact (Real.exp_pos _).le
        have hle_exp : (1 / (V d l : ℝ)) * ∑ x : X d l,
            (if m < len d l σ x then
              boxInjAvg d l r k (fun t => if ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)
             else 0) ≤ Real.exp (-((k : ℝ) * δ / 2)) := by
          calc _ ≤ (1 / (V d l : ℝ)) * ∑ _x : X d l, Real.exp (-((k : ℝ) * δ / 2)) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt_x x) (by positivity)
            _ = Real.exp (-((k : ℝ) * δ / 2)) := by
                rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc,
                  one_div_mul_cancel hV_pos.ne', one_mul]
        have hdisc_nn : 0 ≤ (2 / δ) * arcDiscrep d l r z σ :=
          mul_nonneg (by positivity) (arcDiscrep_nonneg d l r z σ hr1 hr)
        linarith
    exact (avg_mono d l a (by linarith) _ _ hσ_bd).trans_eq (by rw [avg_add, avg_mul_const, avg_const])
  -- Combine all 6 terms inside `∑ z`, `boxInjAvg`, `avg`, `∑ e`:
  have hconst_bi : ∀ c : ℝ, boxInjAvg d l r k (fun _ => c) = c := fun c => by
    unfold boxInjAvg
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hBI_pos.ne', one_mul]
  have hper_z : ∀ z : X d l,
      boxInjAvg d l r k (fun t =>
        avg d l a (fun σ =>
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if isEffEdge d l (a_loc l) σ e ∧
              ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                             edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
            then (1 : ℝ) else 0)) ≤
      (16 * (d : ℝ) + 6) * C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) +
      8 * Real.exp (-(n0 : ℝ)) +
      2 * ((2 / δ) * avg d l a (arcDiscrep d l r z) + Real.exp (-((k : ℝ) * δ / 2))) := by
    intro z
    have hle_sum : ∀ t : BoxInj d l r k,
        avg d l a (fun σ =>
          (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if isEffEdge d l (a_loc l) σ e ∧
              ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
               (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                             edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
            then (1 : ℝ) else 0) ≤
        avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          if n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m then (1 : ℝ) else 0) +
        avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          if n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m then (1 : ℝ) else 0) +
        avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          if hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m then (1 : ℝ) else 0) +
        avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
          if hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m then (1 : ℝ) else 0) +
        avg d l a (fun σ => (1 / (V d l : ℝ)) * ∑ x : X d l,
          if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0) +
        avg d l a (fun σ => (1 / (V d l : ℝ)) * ∑ x : X d l,
          if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0) := by
      intro t
      rw [← avg_add, ← avg_add, ← avg_add, ← avg_add, ← avg_add]
      apply avg_mono d l a (by linarith); intro σ
      have he1 := (avg_edge_fst hd1 (fun x => if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)).symm
      have he2 := (avg_edge_snd hd1 (fun x => if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)).symm
      conv_rhs => enter [1, 2]; rw [he1]
      conv_rhs => enter [2]; rw [he2]
      simp_rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hpt z t σ e) (by positivity)
    have hbi_mono :
        boxInjAvg d l r k (fun t =>
          avg d l a (fun σ =>
            (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
              if isEffEdge d l (a_loc l) σ e ∧
                ((∀ j : Fin k, e.1 ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
                 (∀ j : Fin k, edgeEnd2 e ∉ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j) ∨
                 (∃ j : Fin k, e.1 ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j ∧
                               edgeEnd2 e ∈ inArc σ (shiftedCut t z) (shiftedCut_injective t z) j))
              then (1 : ℝ) else 0)) ≤
        boxInjAvg d l r k (fun t =>
          avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if n0 ≤ len d l σ e.1 ∧ len d l σ e.1 ≤ m then (1 : ℝ) else 0) +
          avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if n0 ≤ len d l σ (edgeEnd2 e) ∧ len d l σ (edgeEnd2 e) ≤ m then (1 : ℝ) else 0) +
          avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if hasFirstHit d l σ e.1 (edgeEnd2 e) n0 m then (1 : ℝ) else 0) +
          avg d l a (fun σ => (1 / (Fintype.card (E d l) : ℝ)) * ∑ e : E d l,
            if hasFirstHit d l σ (edgeEnd2 e) e.1 n0 m then (1 : ℝ) else 0) +
          avg d l a (fun σ => (1 / (V d l : ℝ)) * ∑ x : X d l,
            if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0) +
          avg d l a (fun σ => (1 / (V d l : ℝ)) * ∑ x : X d l,
            if m < len d l σ x ∧ ∀ i : Fin k, shiftedCut t z i ∉ arc d l σ x m then (1 : ℝ) else 0)) := by
      unfold boxInjAvg
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => hle_sum t) (by positivity)
    have hbi_add : ∀ f₁ f₂ : BoxInj d l r k → ℝ,
        boxInjAvg d l r k (fun t => f₁ t + f₂ t) = boxInjAvg d l r k f₁ + boxInjAvg d l r k f₂ := fun f₁ f₂ => by
      unfold boxInjAvg; rw [Finset.sum_add_distrib, mul_add]
    rw [hbi_add, hbi_add, hbi_add, hbi_add, hbi_add, hconst_bi, hconst_bi, hconst_bi, hconst_bi] at hbi_mono
    have hmz := hmiss_z z
    linarith only [hbi_mono, hT1, hT2, hT3, hT4, hmz]
  calc (1 / (V d l : ℝ)) * ∑ z : X d l, _
      ≤ (1 / (V d l : ℝ)) * ∑ z : X d l,
          ((16 * (d : ℝ) + 6) * C_win d a * (Φ_fn d (n0 : ℝ) + (m : ℝ) / (V d l : ℝ)) +
           8 * Real.exp (-(n0 : ℝ)) +
           2 * ((2 / δ) * avg d l a (arcDiscrep d l r z) + Real.exp (-((k : ℝ) * δ / 2)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hper_z z) (by positivity)
    _ = _ := by
        have hV_ne : (V d l : ℝ) ≠ 0 := hV_pos.ne'
        have hδ_ne : δ ≠ 0 := hδ_pos.ne'
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul,
          ← Finset.mul_sum]
        field_simp [hV_ne, hδ_ne]

end EffectiveEdgeSegmentCheck

end Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowGoodEventQ31
