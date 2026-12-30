import Mathlib
import Conjectures.EdgePublic.TothPuncturedLatticeNashExtension
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.DiscretePropagation

noncomputable section

namespace TothCapstone

open scoped BigOperators Classical
open Finset

section DiscreteNash

variable (d L K : ℕ) [NeZero L]

/-- Local punctured-lattice Nash inequality directly on `Tor d L` via `TothPuncturedLatticeNashExtension`. -/
theorem torus_nash_params (hd3 : 3 ≤ d) :
    ∃ M_nash : ℕ, ∃ A_nash C_nash : ℝ,
      20 * d + 20 < M_nash ∧ 1 ≤ A_nash ∧ 0 < C_nash ∧
      ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
        A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
        (∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
        (∀ y ∈ B, v y = 0) →
        (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
        (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
          C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)) := by
  obtain ⟨M_nash, A_nash, C_nash, hM, hA0, hC, _, hNash⟩ :=
    Conjectures.EdgePublic.TothPuncturedLatticeNashExtension d hd3
  refine ⟨M_nash, A_nash, C_nash, hM, hA0, hC, ?_⟩
  intro L _ x₀ A B v hA hL_ge hreg hvB hvOut
  have hL_nat : 200 ≤ L := by
    have : (200 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hR_le : (L / 4 + 1 : ℕ) * 2 < L := by omega
  have hA1_le : A + 1 ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
    have h1 : (L : ℝ) ≤ 4 * ((L / 4 + 1 : ℕ) : ℝ) := by
      have : L ≤ 4 * (L / 4 + 1) := by omega
      exact_mod_cast this
    linarith
  have h2r_lt : 2 * ((L / 4 + 1 : ℕ) : ℝ) < (L : ℝ) := by exact_mod_cast (show 2 * (L / 4 + 1) < L by omega)
  let vLift : Lat d → ℝ := fun w => if rho w x₀ ≤ A then v (red L w) else 0
  have hsupp : (Function.support vLift).Finite := by
    refine (cubeBall d x₀ (L / 4 + 1)).finite_toSet.subset fun w hw => ?_
    simp only [Function.mem_support, vLift] at hw
    by_cases hle : rho w x₀ ≤ A
    · exact (mem_cubeBall_iff_rho d).mpr (by linarith)
    · simp [hle] at hw
  have hvLift_B : ∀ z ∈ liftBlocked d L x₀ B, vLift z = 0 := by
    intro z hz
    have hzB : red L z ∈ B := (Finset.mem_filter.mp hz).2
    simp [vLift, hvB _ hzB]
  have hvLift_out : ∀ z : Lat d, A < rho z x₀ → vLift z = 0 := by
    intro z hz; simp [vLift, not_le.mpr hz]
  have hNash_v := (hNash (liftBlocked d L x₀ B) x₀ A vLift hA hreg hsupp hvLift_B hvLift_out).2
  let S_lat : Finset (Lat d) := (cubeBall d x₀ (L / 4 + 1)).filter (fun w => rho w x₀ ≤ A)
  have hred_eq : ∀ w ∈ cubeBall d x₀ (L / 4 + 1), rhoT (red L w) (red L x₀) = rho w x₀ := fun w hw =>
    rhoT_red_eq_rho_of_two_mul_lt (by linarith [(mem_cubeBall_iff_rho d).mp hw])
  have hred_bij : ∀ y ∈ ballT d L (red L x₀) A, ∃! w, w ∈ S_lat ∧ red L w = y := by
    intro y hy
    have hyA : rhoT y (red L x₀) ≤ A := (Finset.mem_filter.mp hy).2
    let w : Lat d := fun j => x₀ j + (y j - red L x₀ j).valMinAbs
    have hw_red : red L w = y := by
      funext j; simp only [red, w, Int.cast_add, ZMod.coe_valMinAbs]; ring
    have hw_rho : rho w x₀ ≤ A := by
      rw [rho_le_iff (by linarith)]
      intro j
      have hcoord : |((w j : ℝ) - (x₀ j : ℝ))| = ((y j - red L x₀ j).valMinAbs.natAbs : ℝ) := by
        have : (w j : ℝ) - (x₀ j : ℝ) = ((y j - red L x₀ j).valMinAbs : ℝ) := by
          simp [w]
        rw [this, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcoord]
      have hnat : (y j - red L x₀ j).valMinAbs.natAbs =
          min (deltaZ (y j) (red L x₀ j)) (L - deltaZ (y j) (red L x₀ j)) := by
        have h1 := min_deltaZ_intCast_eq (L := L) (w j) (x₀ j) (by
          have hval := ZMod.natAbs_valMinAbs_le (y j - red L x₀ j)
          have hsub : (w j - x₀ j) = (y j - red L x₀ j).valMinAbs := by simp [w]
          rw [hsub]; omega)
        have h2 : min (deltaZ (red L w j) (red L x₀ j)) (L - deltaZ (red L w j) (red L x₀ j)) =
            min (w j - x₀ j).natAbs (L - (w j - x₀ j).natAbs) := h1
        rw [hw_red] at h2
        have hsub : (w j - x₀ j) = (y j - red L x₀ j).valMinAbs := by simp [w]
        rw [hsub] at h2
        have hval := ZMod.natAbs_valMinAbs_le (y j - red L x₀ j)
        rw [h2, min_eq_left (by omega)]
      rw [hnat, Nat.cast_min, Nat.cast_sub (le_of_lt (deltaZ_lt (y j) (red L x₀ j)))]
      have hnorm : ‖(min (deltaZ (y j) (red L x₀ j)) (L - deltaZ (y j) (red L x₀ j)) : ℝ)‖ ≤
          rhoT y (red L x₀) :=
        norm_le_pi_norm (fun i => (min (deltaZ (y i) (red L x₀ i)) (L - deltaZ (y i) (red L x₀ i)) : ℝ)) j
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Nat.cast_nonneg _)
        (sub_nonneg.mpr (Nat.cast_le.mpr (le_of_lt (deltaZ_lt (y j) (red L x₀ j))))))] at hnorm
      exact hnorm.trans hyA
    have hw_mem : w ∈ S_lat := Finset.mem_filter.mpr
      ⟨(mem_cubeBall_iff_rho d).mpr (by linarith), hw_rho⟩
    refine ⟨w, ⟨hw_mem, hw_red⟩, ?_⟩
    rintro w' ⟨hw'_mem, hw'_red⟩
    exact red_inj_on_ball (z := x₀) (r := (L / 4 + 1 : ℕ)) h2r_lt
      ((mem_cubeBall_iff_rho d).mp (Finset.mem_filter.mp hw'_mem).1)
      ((mem_cubeBall_iff_rho d).mp (Finset.mem_filter.mp hw_mem).1)
      (hw'_red.trans hw_red.symm)
  have hsum_fn : ∀ (φ : ℝ → ℝ), φ 0 = 0 →
      (∑' z : Lat d, φ (vLift z)) = ∑ y : Tor d L, φ (v y) := by
    intro φ hφ0
    have htsum : (∑' z : Lat d, φ (vLift z)) = ∑ z ∈ S_lat, φ (vLift z) := by
      refine tsum_eq_sum fun z hz => ?_
      have hnot : ¬ rho z x₀ ≤ A := fun hle => hz (Finset.mem_filter.mpr ⟨(mem_cubeBall_iff_rho d).mpr (by linarith), hle⟩)
      simp [vLift, hnot, hφ0]
    rw [htsum]
    have hball : (∑ y : Tor d L, φ (v y)) = ∑ y ∈ ballT d L (red L x₀) A, φ (v y) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have hgt : A < rhoT y (red L x₀) := lt_of_not_ge (fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hvOut y hgt, hφ0]
    rw [hball]
    refine Finset.sum_nbij (red L) ?_ ?_ ?_ ?_
    · intro z hz
      have h1 := (Finset.mem_filter.mp hz).1
      have h2 := (Finset.mem_filter.mp hz).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hred_eq z h1]⟩
    · intro z1 hz1 z2 hz2 heq
      exact red_inj_on_ball (z := x₀) (r := (L / 4 + 1 : ℕ)) h2r_lt
        ((mem_cubeBall_iff_rho d).mp (Finset.mem_filter.mp hz1).1)
        ((mem_cubeBall_iff_rho d).mp (Finset.mem_filter.mp hz2).1) heq
    · intro y hy
      rcases hred_bij y hy with ⟨w, ⟨hwm, hwr⟩, _⟩
      exact ⟨w, hwm, hwr⟩
    · intro z hz; simp [vLift, (Finset.mem_filter.mp hz).2]
  have hL2 : (∑' z : Lat d, |vLift z| ^ 2) = ipT d L v v := by
    have h1 := hsum_fn (fun t => |t| ^ 2) (by norm_num)
    rw [h1]; unfold ipT; refine Finset.sum_congr rfl fun y _ => by rw [sq_abs, sq]
  have hL1 : (∑' z : Lat d, |vLift z|) = ∑ y : Tor d L, |v y| :=
    hsum_fn (fun t => |t|) (by norm_num)
  let E_fin : Finset (Lat d × Fin d) := (cubeBall d x₀ (L / 4 + 1)) ×ˢ Finset.univ
  have hE_le : (∑' e : Lat d × Fin d,
      if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
      then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0) ≤
      dirForm d L B v := by
    have hstep_rho : ∀ (u : Lat d) (j : Fin d), rho (Function.update u j (u j + 1)) u ≤ 1 := by
      intro u j; rw [rho_le_iff zero_le_one]; intro i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have htsum : (∑' e : Lat d × Fin d,
        if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
        then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0) =
      ∑ e ∈ E_fin,
        if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
        then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0 := by
      refine tsum_eq_sum fun e he => ?_
      have hu_not : e.1 ∉ cubeBall d x₀ (L / 4 + 1) := fun h =>
        he (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
      have hu_gt : ((L / 4 + 1 : ℕ) : ℝ) < rho e.1 x₀ :=
        lt_of_not_ge fun h => hu_not ((mem_cubeBall_iff_rho d).mpr h)
      have h1 : A < rho e.1 x₀ := by linarith
      have h2 : A < rho (Function.update e.1 e.2 (e.1 e.2 + 1)) x₀ := by
        have htri := rho_triangle e.1 (Function.update e.1 e.2 (e.1 e.2 + 1)) x₀
        rw [rho_symm e.1 (Function.update e.1 e.2 (e.1 e.2 + 1))] at htri
        linarith [hstep_rho e.1 e.2]
      simp [vLift, not_le.mpr h1, not_le.mpr h2]
    rw [htsum]
    let E_act : Finset (Lat d × Fin d) := E_fin.filter (fun e => rho e.1 x₀ ≤ A + 1)
    have hE_act_eq : (∑ e ∈ E_fin,
        if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
        then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0) =
      ∑ e ∈ E_act,
        if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
        then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0 := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e _ he => ?_
      have hgt : A + 1 < rho e.1 x₀ := lt_of_not_ge fun h => he (Finset.mem_filter.mpr ⟨‹_›, h⟩)
      have h1 : A < rho e.1 x₀ := by linarith
      have h2 : A < rho (Function.update e.1 e.2 (e.1 e.2 + 1)) x₀ := by
        have htri := rho_triangle e.1 (Function.update e.1 e.2 (e.1 e.2 + 1)) x₀
        rw [rho_symm e.1 (Function.update e.1 e.2 (e.1 e.2 + 1))] at htri
        linarith [hstep_rho e.1 e.2]
      simp [vLift, not_le.mpr h1, not_le.mpr h2]
    rw [hE_act_eq]
    have hred_step : ∀ (u : Lat d) (j : Fin d),
        red L (Function.update u j (u j + 1)) = torTip (red L u, j) := by
      intro u j; funext i; unfold red torTip
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    have hterm_eq : ∀ e ∈ E_act,
        (if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
         then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0) =
        (if red L e.1 ∉ B ∧ torTip (red L e.1, e.2) ∉ B
         then (v (torTip (red L e.1, e.2)) - v (red L e.1)) ^ 2 else 0) := by
      intro e he
      have hu_rho : rho e.1 x₀ ≤ A + 1 := (Finset.mem_filter.mp he).2
      have hw_rho : rho (Function.update e.1 e.2 (e.1 e.2 + 1)) x₀ ≤ A + 2 :=
        (rho_triangle _ e.1 x₀).trans (by linarith [hstep_rho e.1 e.2])
      have hu_cube : e.1 ∈ cubeBall d x₀ (L / 4 + 1) := (mem_cubeBall_iff_rho d).mpr (by linarith)
      have hw_cube : Function.update e.1 e.2 (e.1 e.2 + 1) ∈ cubeBall d x₀ (L / 4 + 1) := by
        have hA2 : A + 2 ≤ ((L / 4 + 1 : ℕ) : ℝ) := by
          have h1 : (L : ℝ) ≤ 4 * ((L / 4 + 1 : ℕ) : ℝ) := by
            have : L ≤ 4 * (L / 4 + 1) := by omega
            exact_mod_cast this
          linarith
        exact (mem_cubeBall_iff_rho d).mpr (by linarith)
      have hu_lift : e.1 ∈ liftBlocked d L x₀ B ↔ red L e.1 ∈ B := by
        simp [liftBlocked, hu_cube]
      have hw_lift : Function.update e.1 e.2 (e.1 e.2 + 1) ∈ liftBlocked d L x₀ B ↔
          torTip (red L e.1, e.2) ∈ B := by
        rw [← hred_step]; simp [liftBlocked, hw_cube]
      have hv1 : vLift e.1 = v (red L e.1) := by
        dsimp only [vLift]; split_ifs with hle
        · rfl
        · symm; apply hvOut; rw [hred_eq e.1 hu_cube]; exact lt_of_not_ge hle
      have hv2 : vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) = v (torTip (red L e.1, e.2)) := by
        dsimp only [vLift]; rw [← hred_step]; split_ifs with hle
        · rfl
        · symm; apply hvOut; rw [hred_eq _ hw_cube]; exact lt_of_not_ge hle
      rw [hv1, hv2]
      exact if_congr (and_congr (not_congr hu_lift) (not_congr hw_lift)) rfl rfl
    rw [Finset.sum_congr rfl hterm_eq]
    unfold dirForm
    have hinj : Set.InjOn (fun e : Lat d × Fin d => (red L e.1, e.2)) (E_act : Set (Lat d × Fin d)) := by
      intro e1 he1 e2 he2 hEq
      have h1 : e1.1 ∈ cubeBall d x₀ (L / 4 + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp he1).1).1
      have h2 : e2.1 ∈ cubeBall d x₀ (L / 4 + 1) := (Finset.mem_product.mp (Finset.mem_filter.mp he2).1).1
      have hfst := red_inj_on_ball (z := x₀) (r := (L / 4 + 1 : ℕ)) h2r_lt
        ((mem_cubeBall_iff_rho d).mp h1) ((mem_cubeBall_iff_rho d).mp h2) (congr_arg Prod.fst hEq)
      exact Prod.ext hfst (congr_arg (fun p : Tor d L × Fin d => p.2) hEq)
    rw [← Finset.sum_image (f := fun e : TorEdge d L =>
        if e.1 ∉ B ∧ torTip e ∉ B then (v (torTip e) - v e.1) ^ 2 else 0) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ => by
      split_ifs <;> positivity
  rw [hL2, hL1] at hNash_v
  have h1 : 0 ≤ C_nash := hC.le
  have h2 : 0 ≤ (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun y _ => abs_nonneg _) _
  calc (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ))
      ≤ C_nash * (∑' e : Lat d × Fin d,
          if e.1 ∉ liftBlocked d L x₀ B ∧ Function.update e.1 e.2 (e.1 e.2 + 1) ∉ liftBlocked d L x₀ B
          then (vLift (Function.update e.1 e.2 (e.1 e.2 + 1)) - vLift e.1) ^ 2 else 0) *
        (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)) := hNash_v
    _ ≤ C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le h1) h2

/-- First-half `L²` Nash decay helper for `killedFwd` on `[0, K/2)`. -/
private lemma killedFwd_half_l2_le (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ)
    (hβ : 1 ≤ β) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hG1 : (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    {x : Tor d L} (hxB : x ∉ blockedAt d L K (by omega) T ω 0) :
    let c₀ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (9 / 100 : ℝ)
    let u_mid := killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 ((K / 2) * nE d L) (deltaT d L x)
    ipT d L u_mid u_mid ≤ max 1 (c₀ ^ (-(d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by
  intro c₀ u_mid
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc₀_pos : 0 < c₀ := by positivity
  have hL : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let isGoodSlice : ℕ → Prop := fun k =>
    ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
          (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
  have hG1_real : (9 / 100 : ℝ) * (K : ℝ) ≤ (((Finset.range (K / 2)).filter isGoodSlice).card : ℝ) := by
    have h1 : 9 * K ≤ 100 * (K / 10) := by omega
    have h2 : (9 : ℝ) * (K : ℝ) ≤ 100 * ((K / 10 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((K / 10 : ℕ) : ℝ) ≤ (((Finset.range (K / 2)).filter isGoodSlice).card : ℝ) := by
      exact_mod_cast hG1
    linarith
  set S := ballT d L (red L x₀) A
  let uf : ℕ → Tor d L → ℝ := fun k => killedFwd d L K hd pE T ω S 0 (k * nE d L) (deltaT d L x)
  let a : ℕ → ℝ := fun k => ipT d L (uf k) (uf k)
  let G1 := (Finset.range (K / 2)).filter isGoodSlice
  have hG1_pos : 0 < G1.card := by
    have : (0 : ℝ) < (G1.card : ℝ) := by linarith
    exact_mod_cast this
  have hstep_dec := discrete_nash_decay (α := 2 / (d : ℝ))
    (c_step := ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)))
    (by positivity) (by positivity) (N := K / 2) a
    (fun k _ => Finset.sum_nonneg fun z _ => mul_self_nonneg _)
    (fun k hk => by
      have hstep_u : uf (k + 1) =
          killedFwd d L K hd pE T ω S (k * nE d L) ((k + 1) * nE d L) (uf k) :=
        (killedFwd_add d L K hd pE T ω S (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ k))
          (Nat.mul_le_mul_right _ (by omega)) _).symm
      rw [show a (k + 1) = ipT d L (uf (k + 1)) (uf (k + 1)) from rfl, hstep_u]
      exact killedFwd_ip_le d L K hd hL hp0 (by linarith) T ω S
        (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ (by omega)) _)
    G1 (Finset.filter_subset _ _) hG1_pos
    (fun k hkG => by
      obtain ⟨hklt, hbf, hreg⟩ := (Finset.mem_filter.mp hkG).2
      have hstep_u : uf (k + 1) =
          killedFwd d L K hd pE T ω S (k * nE d L) ((k + 1) * nE d L) (uf k) :=
        (killedFwd_add d L K hd pE T ω S (Nat.zero_le _) (Nat.mul_le_mul_right _ (Nat.le_succ k))
          (Nat.mul_le_mul_right _ hklt) _).symm
      have huf_sup : ∀ z ∉ S, uf k z = 0 := fun z hz =>
        killedFwd_support d L K hd pE T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) _ hz
      have huf_nn : ∀ z, 0 ≤ uf k z := fun z =>
        killedFwd_nonneg d L K hd hp0 (by linarith) T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) (fun w => by unfold deltaT; split_ifs <;> norm_num) z
      have huf_sum : (∑ z : Tor d L, |uf k z|) ≤ 1 := by
        have h1 : (∑ z : Tor d L, |uf k z|) = ∑ z : Tor d L, uf k z :=
          Finset.sum_congr rfl fun z _ => abs_of_nonneg (huf_nn z)
        rw [h1]
        have h2 := killedFwd_sum_le d L K hd hp0 (by linarith) T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) (v := deltaT d L x)
          (fun w => by unfold deltaT; split_ifs <;> norm_num)
        have h3 : (∑ w : Tor d L, deltaT d L x w) = 1 := by unfold deltaT; simp
        linarith
      have huf_B : ∀ z ∈ blockedSlice d L K hd T ω ⟨k, hklt⟩, uf k z = 0 :=
        killedFwd_zero_on_blocked d L K hd hL pE T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) (fun w hw => by
            unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hxB; rfl)
      have huf_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → uf k z = 0 := fun z hz =>
        huf_sup z (fun hm => (not_le.mpr hz) (Finset.mem_filter.mp hm).2)
      have hN := hTorNash L x₀ A (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf k)
        hA hL_ge hreg huf_B huf_out
      have hl1_pow : (∑ z : Tor d L, |uf k z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        calc (∑ z : Tor d L, |uf k z|) ^ ((4 : ℝ) / (d : ℝ))
            ≤ (1 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => abs_nonneg _) huf_sum (by positivity)
          _ = 1 := Real.one_rpow _
      have hdir_lb : (a k) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf k) := by
        have h1 : (a k) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
            C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf k) := by
          have hdn : 0 ≤ C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf k) :=
            mul_nonneg hC.le (dirForm_nonneg d L _ _)
          nlinarith [hN, hl1_pow]
        exact (div_le_iff₀ hC).mpr (by linarith)
      have hdrop := killedFwd_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω S ⟨k, hklt⟩ hbf huf_sup
      rw [show a (k + 1) = ipT d L (uf (k + 1)) (uf (k + 1)) from rfl, hstep_u]
      have hlb_step : ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) *
          (a k) ^ (1 + 2 / (d : ℝ)) ≤ (19 / 10 : ℝ) * pE *
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf k) := by
        have hp_fac : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ (19 / 10 : ℝ) * pE := by linarith
        have ha_nn : 0 ≤ a k := Finset.sum_nonneg fun z _ => mul_self_nonneg _
        calc ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) * (a k) ^ (1 + 2 / (d : ℝ))
            = ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) * ((a k) ^ (1 + 2 / (d : ℝ)) / C_nash) := by ring
          _ ≤ ((19 / 10 : ℝ) * pE) * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf k) :=
              mul_le_mul hp_fac hdir_lb (div_nonneg (Real.rpow_nonneg ha_nn _) hC.le) (by positivity)
      linarith)
  have hbase_lb : c₀ * β ≤ (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
      (G1.card : ℝ) := by
    have hrew : c₀ * β = (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
        ((9 / 100 : ℝ) * (K : ℝ)) := by
      dsimp only [c₀]; field_simp [hKpos.ne', hC.ne', hd_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hG1_real (by positivity)
  have hexp_eq : -(1 : ℝ) / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
  rw [hexp_eq] at hstep_dec
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_lb (by
    rw [hexp_eq]; linarith : -(1 : ℝ) / (2 / (d : ℝ)) ≤ 0)
  rw [hexp_eq, Real.mul_rpow hc₀_pos.le (by linarith)] at hpow
  have hC_le : c₀ ^ (-(d : ℝ) / 2) ≤ max 1 (c₀ ^ (-(d : ℝ) / 2)) := le_max_right _ _
  have hβ_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  exact hstep_dec.trans (hpow.trans (mul_le_mul_of_nonneg_right hC_le hβ_nn))

/-- Second-half `L²` Nash decay helper for `killedBwd` on `[K/2, K)`. -/
private lemma killedBwd_half_l2_le (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ)
    (hβ : 1 ≤ β) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hG2 : (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    {y : Tor d L} (hyS : y ∈ ballT d L (red L x₀) A)
    (hyB : y ∉ blockedAt d L K (by omega) T ω 0) :
    let c₀ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (9 / 100 : ℝ)
    let v_mid := killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) ((K / 2) * nE d L) (nS d L K) (deltaT d L y)
    ipT d L v_mid v_mid ≤ max 1 (c₀ ^ (-(d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by
  intro c₀ v_mid
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc₀_pos : 0 < c₀ := by positivity
  have hL : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let isGoodSlice : ℕ → Prop := fun k =>
    ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
          (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
  have hG2_real : (9 / 100 : ℝ) * (K : ℝ) ≤ (((Finset.Ico (K / 2) K).filter isGoodSlice).card : ℝ) := by
    have h1 : 9 * K ≤ 100 * (K / 10) := by omega
    have h2 : (9 : ℝ) * (K : ℝ) ≤ 100 * ((K / 10 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((K / 10 : ℕ) : ℝ) ≤ (((Finset.Ico (K / 2) K).filter isGoodSlice).card : ℝ) := by
      exact_mod_cast hG2
    linarith
  set S := ballT d L (red L x₀) A
  have hdy_sup : ∀ z ∉ S, deltaT d L y z = 0 := fun z hz => by
    unfold deltaT; split_ifs with h; exact absurd (h ▸ hyS) hz; rfl
  let N2 := K - K / 2
  let vb : ℕ → Tor d L → ℝ := fun r =>
    killedBwd d L K hd pE T ω S ((K - r) * nE d L) (nS d L K) (deltaT d L y)
  let a : ℕ → ℝ := fun r => ipT d L (vb r) (vb r)
  let G2 := (Finset.range N2).filter (fun r => isGoodSlice (K - 1 - r))
  have hG2_card : G2.card = ((Finset.Ico (K / 2) K).filter isGoodSlice).card := by
    refine Finset.card_bij (fun r _ => K - 1 - r) ?_ ?_ ?_
    · intro r hr
      have hr1 : r < N2 := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr2 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hr2⟩
    · intro r1 hr1 r2 hr2 hEq
      have h1 : r1 < N2 := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have h2 : r2 < N2 := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      omega
    · intro k hk
      have hk1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hk2 := (Finset.mem_filter.mp hk).2
      refine ⟨K - 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have heq : K - 1 - (K - 1 - k) = k := by omega
      rwa [heq]
  have hG2_pos : 0 < G2.card := by
    rw [hG2_card]
    have : (0 : ℝ) < (((Finset.Ico (K / 2) K).filter isGoodSlice).card : ℝ) := by linarith
    exact_mod_cast this
  have hvb_step : ∀ r < N2,
      vb (r + 1) = killedBwd d L K hd pE T ω S ((K - 1 - r) * nE d L) ((K - r) * nE d L) (vb r) := by
    intro r hr
    have hsub1 : K - (r + 1) = K - 1 - r := by omega
    have hle_ab : (K - 1 - r) * nE d L ≤ (K - r) * nE d L := Nat.mul_le_mul_right _ (by omega)
    have hle_bc : (K - r) * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    dsimp only [vb]
    rw [hsub1]
    funext z
    by_cases hzS : z ∈ S
    · have hdz_sup : ∀ w ∉ S, deltaT d L z w = 0 := fun w hw => by
        unfold deltaT; split_ifs with h; exact absurd (h ▸ hzS) hw; rfl
      have h1 : ∀ f : Tor d L → ℝ, f z = ipT d L (deltaT d L z) f := fun f => by
        unfold ipT deltaT
        rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [h1 (killedBwd d L K hd pE T ω S ((K - 1 - r) * nE d L) (nS d L K) (deltaT d L y)),
        h1 (killedBwd d L K hd pE T ω S ((K - 1 - r) * nE d L) ((K - r) * nE d L)
          (killedBwd d L K hd pE T ω S ((K - r) * nE d L) (nS d L K) (deltaT d L y))),
        ← killedFwd_adjoint_killedBwd d L K hd pE T ω S (hle_ab.trans hle_bc) le_rfl hdz_sup hdy_sup,
        ← killedFwd_add d L K hd pE T ω S hle_ab hle_bc le_rfl,
        killedFwd_adjoint_killedBwd d L K hd pE T ω S hle_bc le_rfl
          (fun w hw => killedFwd_support d L K hd pE T ω S hle_ab hle_bc _ hw) hdy_sup,
        killedFwd_adjoint_killedBwd d L K hd pE T ω S hle_ab hle_bc hdz_sup
          (fun w hw => killedBwd_support d L K hd pE T ω S hle_bc le_rfl _ hw)]
    · rw [killedBwd_support d L K hd pE T ω S (hle_ab.trans hle_bc) le_rfl _ hzS,
        killedBwd_support d L K hd pE T ω S hle_ab hle_bc _ hzS]
  have hstep_dec := discrete_nash_decay (α := 2 / (d : ℝ))
    (c_step := ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)))
    (by positivity) (by positivity) (N := N2) a
    (fun r _ => Finset.sum_nonneg fun z _ => mul_self_nonneg _)
    (fun r hr => by
      rw [show a (r + 1) = ipT d L (vb (r + 1)) (vb (r + 1)) from rfl, hvb_step r hr]
      exact killedBwd_ip_le d L K hd hL hp0 (by linarith) T ω S
        (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    G2 (Finset.filter_subset _ _) hG2_pos
    (fun r hrG => by
      have hrlt : r < N2 := Finset.mem_range.mp (Finset.mem_filter.mp hrG).1
      obtain ⟨hklt, hbf, hreg⟩ := (Finset.mem_filter.mp hrG).2
      set k := K - 1 - r
      have hk1 : k + 1 = K - r := by omega
      have hvb_sup : ∀ z ∉ S, vb r z = 0 := fun z hz =>
        killedBwd_support d L K hd pE T ω S (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl _ hz
      have hvb_nn : ∀ z, 0 ≤ vb r z := fun z =>
        killedBwd_nonneg d L K hd hp0 (by linarith) T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl
          (fun w => by unfold deltaT; split_ifs <;> norm_num) z
      have hvb_sum : (∑ z : Tor d L, |vb r z|) ≤ 1 := by
        have h1 : (∑ z : Tor d L, |vb r z|) = ∑ z : Tor d L, vb r z :=
          Finset.sum_congr rfl fun z _ => abs_of_nonneg (hvb_nn z)
        rw [h1]
        have h2 := killedBwd_sum_le d L K hd hp0 (by linarith) T ω S
          (a := (K - r) * nE d L) (b := nS d L K)
          (Nat.mul_le_mul_right (nE d L) (Nat.sub_le K r)) le_rfl (v := deltaT d L y)
          (fun w => by unfold deltaT; split_ifs <;> norm_num)
        have h3 : (∑ w : Tor d L, deltaT d L y w) = 1 := by unfold deltaT; simp
        linarith
      have hvb_B : ∀ z ∈ blockedSlice d L K hd T ω ⟨k, hklt⟩, vb r z = 0 := by
        have hB_eq : blockedAt d L K hd T ω ⟨(k + 1) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hklt)⟩ =
            blockedSlice d L K hd T ω ⟨k, hklt⟩ := by
          have h1 := blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω ⟨k, hklt⟩ hbf (nE d L) le_rfl
          have h2 : k * nE d L + nE d L = (k + 1) * nE d L := by rw [Nat.add_mul, one_mul]
          simpa [h2] using h1
        intro z hz
        have hz1 : z ∈ blockedAt d L K hd T ω ⟨(k + 1) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hklt)⟩ := hB_eq.symm ▸ hz
        have hz' : z ∈ blockedAt d L K hd T ω ⟨(K - r) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))⟩ := by
          simpa [hk1] using hz1
        exact killedBwd_zero_on_blocked d L K hd hL pE T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl
          (fun w hw => by
            have hw0 : w ∈ blockedAt d L K hd T ω 0 := by
              have := blockedAt_last_eq_zero d L K hd hL T ω
              exact this ▸ hw
            unfold deltaT; split_ifs with h; exact absurd (h ▸ hw0) hyB; rfl) z hz'
      have hvb_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → vb r z = 0 := fun z hz =>
        hvb_sup z (fun hm => (not_le.mpr hz) (Finset.mem_filter.mp hm).2)
      have hN := hTorNash L x₀ A (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r)
        hA hL_ge hreg hvb_B hvb_out
      have hl1_pow : (∑ z : Tor d L, |vb r z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        calc (∑ z : Tor d L, |vb r z|) ^ ((4 : ℝ) / (d : ℝ))
            ≤ (1 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => abs_nonneg _) hvb_sum (by positivity)
          _ = 1 := Real.one_rpow _
      have hdir_lb : (a r) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) := by
        have h1 : (a r) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
            C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) := by
          have hdn : 0 ≤ C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) :=
            mul_nonneg hC.le (dirForm_nonneg d L _ _)
          nlinarith [hN, hl1_pow]
        exact (div_le_iff₀ hC).mpr (by linarith)
      have hdrop := killedBwd_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω S ⟨k, hklt⟩ hbf hvb_sup
      rw [show a (r + 1) = ipT d L (vb (r + 1)) (vb (r + 1)) from rfl, hvb_step r hrlt]
      have hdrop' : (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) ≤
          ipT d L (vb r) (vb r) -
          ipT d L (killedBwd d L K hd pE T ω S (k * nE d L) ((K - r) * nE d L) (vb r))
            (killedBwd d L K hd pE T ω S (k * nE d L) ((K - r) * nE d L) (vb r)) := by
        simpa [hk1] using hdrop
      have hlb_step : ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) *
          (a r) ^ (1 + 2 / (d : ℝ)) ≤ (19 / 10 : ℝ) * pE *
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) := by
        have hp_fac : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ (19 / 10 : ℝ) * pE := by linarith
        have ha_nn : 0 ≤ a r := Finset.sum_nonneg fun z _ => mul_self_nonneg _
        calc ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) * (a r) ^ (1 + 2 / (d : ℝ))
            = ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) * ((a r) ^ (1 + 2 / (d : ℝ)) / C_nash) := by ring
          _ ≤ ((19 / 10 : ℝ) * pE) * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) :=
              mul_le_mul hp_fac hdir_lb (div_nonneg (Real.rpow_nonneg ha_nn _) hC.le) (by positivity)
      linarith)
  have hbase_lb : c₀ * β ≤ (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
      (G2.card : ℝ) := by
    have hrew : c₀ * β = (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
        ((9 / 100 : ℝ) * (K : ℝ)) := by
      dsimp only [c₀]; field_simp [hKpos.ne', hC.ne', hd_pos.ne']
    rw [hrew, hG2_card]
    exact mul_le_mul_of_nonneg_left hG2_real (by positivity)
  have hexp_eq : -(1 : ℝ) / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
  rw [hexp_eq] at hstep_dec
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_lb (by
    rw [hexp_eq]; linarith : -(1 : ℝ) / (2 / (d : ℝ)) ≤ 0)
  rw [hexp_eq, Real.mul_rpow hc₀_pos.le (by linarith)] at hpow
  have hC_le : c₀ ^ (-(d : ℝ) / 2) ≤ max 1 (c₀ ^ (-(d : ℝ) / 2)) := le_max_right _ _
  have hβ_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hvb_N2 : vb N2 = v_mid := by
    have hsub : K - N2 = K / 2 := by dsimp only [N2]; omega
    simp [vb, v_mid, S, hsub]
  rw [show a N2 = ipT d L (vb N2) (vb N2) from rfl, hvb_N2] at hstep_dec
  exact hstep_dec.trans (hpow.trans (mul_le_mul_of_nonneg_right hC_le hβ_nn))

/-- **Pointwise Killed-Kernel Decay Bound**:
Whenever at least `K / 10` slices in `[0, K / 2)` AND at least `K / 10` slices in `[K / 2, K)` are
both bell-free and locally Nash-regular around `(x₀, A)`, we have for ALL `x, y ∈ ballT (red x₀) A`
outside `blockedAt 0`:
`killedFwd (ballT (red x₀) A) 0 nS (deltaT x) y ≤ C_dec * β ^ (-d / 2)`. -/
theorem killedFwd_pointwise_le (hd3 : 3 ≤ d) :
    ∃ M_nash : ℕ, ∃ A_nash C_dec : ℝ,
      20 * d + 20 < M_nash ∧ 1 ≤ A_nash ∧ 1 ≤ C_dec ∧
      ∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
        (x₀ : Lat d) (A : ℝ),
        1 ≤ β → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 100 ≤ K →
        0 ≤ pE → pE ≤ 1 / 100 →
        404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
        (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
        let isGoodSlice : ℕ → Prop := fun k =>
          ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
            ∀ z : Lat d, rho z x₀ ≤ 11 * A →
              ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
                (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
        (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter isGoodSlice).card →
        (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter isGoodSlice).card →
        ∀ x y : Tor d L,
          x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
          x ∉ blockedAt d L K (by omega) T ω 0 → y ∉ blockedAt d L K (by omega) T ω 0 →
          killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K) (deltaT d L x) y ≤
            C_dec * β ^ (-(d : ℝ) / 2) := by
  obtain ⟨M_nash, A_nash, C_nash, hM, hA0, hC, hTorNash⟩ := torus_nash_params d hd3
  let c₀ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (9 / 100 : ℝ)
  let C_dec : ℝ := max 1 (c₀ ^ (-(d : ℝ) / 2))
  refine ⟨M_nash, A_nash, C_dec, hM, hA0, le_max_left _ _, ?_⟩
  intro L K _ β pE T ω x₀ A hβ hA hL_ge hK hp0 hp1 hp_small hp_lb isGoodSlice hG1 hG2 x y _hxS hyS hxB hyB
  have hd : 0 < d := by omega
  set S := ballT d L (red L x₀) A
  set m := (K / 2) * nE d L
  have hm_le : m ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
  let u_mid : Tor d L → ℝ := killedFwd d L K hd pE T ω S 0 m (deltaT d L x)
  let v_mid : Tor d L → ℝ := killedBwd d L K hd pE T ω S m (nS d L K) (deltaT d L y)
  have hdy_sup : ∀ z ∉ S, deltaT d L y z = 0 := fun z hz => by
    unfold deltaT; split_ifs with h; exact absurd (h ▸ hyS) hz; rfl
  have hu_sup : ∀ z ∉ S, u_mid z = 0 := fun z hz =>
    killedFwd_support d L K hd pE T ω S (Nat.zero_le _) hm_le _ hz
  have hpair : killedFwd d L K hd pE T ω S 0 (nS d L K) (deltaT d L x) y = ipT d L u_mid v_mid := by
    have h1 : killedFwd d L K hd pE T ω S 0 (nS d L K) (deltaT d L x) y =
        ipT d L (killedFwd d L K hd pE T ω S 0 (nS d L K) (deltaT d L x)) (deltaT d L y) := by
      unfold ipT deltaT
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [h1, ← killedFwd_add d L K hd pE T ω S (Nat.zero_le m) hm_le le_rfl]
    exact killedFwd_adjoint_killedBwd d L K hd pE T ω S hm_le le_rfl hu_sup hdy_sup
  have hu_l2 : ipT d L u_mid u_mid ≤ C_dec * β ^ (-(d : ℝ) / 2) :=
    killedFwd_half_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb hG1 hxB
  have hv_l2 : ipT d L v_mid v_mid ≤ C_dec * β ^ (-(d : ℝ) / 2) :=
    killedBwd_half_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb hG2 hyS hyB
  rw [hpair]
  have hcs : ipT d L u_mid v_mid ≤ (ipT d L u_mid u_mid + ipT d L v_mid v_mid) / 2 := by
    unfold ipT
    have h1 : ∀ z : Tor d L, 2 * (u_mid z * v_mid z) ≤ u_mid z * u_mid z + v_mid z * v_mid z :=
      fun z => by nlinarith [sq_nonneg (u_mid z - v_mid z)]
    have h2 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h1 z
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
    linarith
  linarith

/-- General sub-interval `L²` Nash decay helper for `killedFwd` on `[a, b)`. -/
private lemma killedFwd_sub_l2_le (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ)
    (hβ : 1 ≤ β) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 300 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    {a0 b0 : ℕ} (hab : a0 ≤ b0) (hbK : b0 ≤ K)
    (hG : (K / 16 : ℕ) ≤ ((Finset.Ico a0 b0).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    {x : Tor d L}
    (hxB : x ∉ blockedAt d L K (by omega) T ω ⟨a0 * nE d L, Nat.lt_succ_of_le
      (Nat.mul_le_mul_right _ (hab.trans hbK))⟩) :
    let c₄ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (1 / 17 : ℝ)
    let u_end := killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A)
      (a0 * nE d L) (b0 * nE d L) (deltaT d L x)
    ipT d L u_end u_end ≤ max 1 (c₄ ^ (-(d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by
  intro c₄ u_end
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc₄_pos : 0 < c₄ := by positivity
  have hL : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let isGoodSlice : ℕ → Prop := fun k =>
    ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
          (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
  have hG_real : (1 / 17 : ℝ) * (K : ℝ) ≤ (((Finset.Ico a0 b0).filter isGoodSlice).card : ℝ) := by
    have h1 : K ≤ 17 * (K / 16) := by omega
    have h2 : (K : ℝ) ≤ 17 * ((K / 16 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((K / 16 : ℕ) : ℝ) ≤ (((Finset.Ico a0 b0).filter isGoodSlice).card : ℝ) := by
      exact_mod_cast hG
    linarith
  set S := ballT d L (red L x₀) A
  let N := b0 - a0
  let uf : ℕ → Tor d L → ℝ := fun r =>
    killedFwd d L K hd pE T ω S (a0 * nE d L) ((a0 + r) * nE d L) (deltaT d L x)
  let seq : ℕ → ℝ := fun r => ipT d L (uf r) (uf r)
  let G := (Finset.range N).filter (fun r => isGoodSlice (a0 + r))
  have hG_card : G.card = ((Finset.Ico a0 b0).filter isGoodSlice).card := by
    refine Finset.card_bij (fun r _ => a0 + r) ?_ ?_ ?_
    · intro r hr
      have hr1 : r < N := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr2 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hr2⟩
    · intro r1 _ r2 _ hEq; omega
    · intro k hk
      have hk1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hk2 := (Finset.mem_filter.mp hk).2
      refine ⟨k - a0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have heq : a0 + (k - a0) = k := by omega
      rwa [heq]
  have hG_pos : 0 < G.card := by
    rw [hG_card]
    have : (0 : ℝ) < (((Finset.Ico a0 b0).filter isGoodSlice).card : ℝ) := by linarith
    exact_mod_cast this
  have hstep_dec := discrete_nash_decay (α := 2 / (d : ℝ))
    (c_step := ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)))
    (by positivity) (by positivity) (N := N) seq
    (fun r _ => Finset.sum_nonneg fun z _ => mul_self_nonneg _)
    (fun r hr => by
      have hstep_u : uf (r + 1) =
          killedFwd d L K hd pE T ω S ((a0 + r) * nE d L) ((a0 + r + 1) * nE d L) (uf r) := by
        have h1 : a0 + (r + 1) = a0 + r + 1 := by omega
        dsimp only [uf]; rw [h1]
        exact (killedFwd_add d L K hd pE T ω S (Nat.mul_le_mul_right _ (Nat.le_add_right a0 r))
          (Nat.mul_le_mul_right _ (Nat.le_succ _))
          (Nat.mul_le_mul_right _ (by omega)) _).symm
      rw [show seq (r + 1) = ipT d L (uf (r + 1)) (uf (r + 1)) from rfl, hstep_u]
      exact killedFwd_ip_le d L K hd hL hp0 (by linarith) T ω S
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ (by omega)) _)
    G (Finset.filter_subset _ _) hG_pos
    (fun r hrG => by
      have hrlt : r < N := Finset.mem_range.mp (Finset.mem_filter.mp hrG).1
      obtain ⟨hklt, hbf, hreg⟩ := (Finset.mem_filter.mp hrG).2
      set k := a0 + r
      have hstep_u : uf (r + 1) =
          killedFwd d L K hd pE T ω S (k * nE d L) ((k + 1) * nE d L) (uf r) := by
        have h1 : a0 + (r + 1) = k + 1 := by omega
        dsimp only [uf]; rw [h1]
        exact (killedFwd_add d L K hd pE T ω S (Nat.mul_le_mul_right _ (Nat.le_add_right a0 r))
          (Nat.mul_le_mul_right _ (Nat.le_succ k)) (Nat.mul_le_mul_right _ hklt) _).symm
      have huf_sup : ∀ z ∉ S, uf r z = 0 := fun z hz =>
        killedFwd_support d L K hd pE T ω S (Nat.mul_le_mul_right _ (Nat.le_add_right a0 r))
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) _ hz
      have huf_nn : ∀ z, 0 ≤ uf r z := fun z =>
        killedFwd_nonneg d L K hd hp0 (by linarith) T ω S
          (Nat.mul_le_mul_right _ (Nat.le_add_right a0 r))
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) (fun w => by unfold deltaT; split_ifs <;> norm_num) z
      have huf_sum : (∑ z : Tor d L, |uf r z|) ≤ 1 := by
        have h1 : (∑ z : Tor d L, |uf r z|) = ∑ z : Tor d L, uf r z :=
          Finset.sum_congr rfl fun z _ => abs_of_nonneg (huf_nn z)
        rw [h1]
        have h2 := killedFwd_sum_le d L K hd hp0 (by linarith) T ω S
          (Nat.mul_le_mul_right _ (Nat.le_add_right a0 r))
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) (v := deltaT d L x)
          (fun w => by unfold deltaT; split_ifs <;> norm_num)
        have h3 : (∑ w : Tor d L, deltaT d L x w) = 1 := by unfold deltaT; simp
        linarith
      have huf_B : ∀ z ∈ blockedSlice d L K hd T ω ⟨k, hklt⟩, uf r z = 0 :=
        killedFwd_zero_on_blocked d L K hd hL pE T ω S
          (Nat.mul_le_mul_right _ (Nat.le_add_right a0 r))
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) (fun w hw => by
            unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hxB; rfl)
      have huf_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → uf r z = 0 := fun z hz =>
        huf_sup z (fun hm => (not_le.mpr hz) (Finset.mem_filter.mp hm).2)
      have hN := hTorNash L x₀ A (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf r)
        hA hL_ge hreg huf_B huf_out
      have hl1_pow : (∑ z : Tor d L, |uf r z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        calc (∑ z : Tor d L, |uf r z|) ^ ((4 : ℝ) / (d : ℝ))
            ≤ (1 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => abs_nonneg _) huf_sum (by positivity)
          _ = 1 := Real.one_rpow _
      have hdir_lb : (seq r) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf r) := by
        have h1 : (seq r) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
            C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf r) := by
          have hdn : 0 ≤ C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf r) :=
            mul_nonneg hC.le (dirForm_nonneg d L _ _)
          nlinarith [hN, hl1_pow]
        exact (div_le_iff₀ hC).mpr (by linarith)
      have hdrop := killedFwd_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω S ⟨k, hklt⟩ hbf huf_sup
      rw [show seq (r + 1) = ipT d L (uf (r + 1)) (uf (r + 1)) from rfl, hstep_u]
      have hlb_step : ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) *
          (seq r) ^ (1 + 2 / (d : ℝ)) ≤ (19 / 10 : ℝ) * pE *
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf r) := by
        have hp_fac : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ (19 / 10 : ℝ) * pE := by linarith
        have ha_nn : 0 ≤ seq r := Finset.sum_nonneg fun z _ => mul_self_nonneg _
        calc ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) * (seq r) ^ (1 + 2 / (d : ℝ))
            = ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) * ((seq r) ^ (1 + 2 / (d : ℝ)) / C_nash) := by ring
          _ ≤ ((19 / 10 : ℝ) * pE) * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf r) :=
              mul_le_mul hp_fac hdir_lb (div_nonneg (Real.rpow_nonneg ha_nn _) hC.le) (by positivity)
      linarith)
  have hbase_lb : c₄ * β ≤ (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
      (G.card : ℝ) := by
    have hrew : c₄ * β = (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
        ((1 / 17 : ℝ) * (K : ℝ)) := by
      dsimp only [c₄]; field_simp [hKpos.ne', hC.ne', hd_pos.ne']
    rw [hrew, hG_card]
    exact mul_le_mul_of_nonneg_left hG_real (by positivity)
  have hexp_eq : -(1 : ℝ) / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
  rw [hexp_eq] at hstep_dec
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_lb (by
    rw [hexp_eq]; linarith : -(1 : ℝ) / (2 / (d : ℝ)) ≤ 0)
  rw [hexp_eq, Real.mul_rpow hc₄_pos.le (by linarith)] at hpow
  have hC_le : c₄ ^ (-(d : ℝ) / 2) ≤ max 1 (c₄ ^ (-(d : ℝ) / 2)) := le_max_right _ _
  have hβ_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have huf_N : uf N = u_end := by
    have hadd : a0 + N = b0 := by dsimp only [N]; omega
    simp [uf, u_end, S, hadd]
  rw [show seq N = ipT d L (uf N) (uf N) from rfl, huf_N] at hstep_dec
  exact hstep_dec.trans (hpow.trans (mul_le_mul_of_nonneg_right hC_le hβ_nn))

/-- General sub-interval `L²` Nash decay helper for `killedBwd` on `[a, b)`. -/
private lemma killedBwd_sub_l2_le (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ)
    (hβ : 1 ≤ β) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 300 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    {a0 b0 : ℕ} (hab : a0 ≤ b0) (hbK : b0 ≤ K)
    (hG : (K / 16 : ℕ) ≤ ((Finset.Ico a0 b0).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    {y : Tor d L} (hyS : y ∈ ballT d L (red L x₀) A)
    (hyB : y ∉ blockedAt d L K (by omega) T ω ⟨b0 * nE d L, Nat.lt_succ_of_le
      (Nat.mul_le_mul_right _ hbK)⟩) :
    let c₄ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (1 / 17 : ℝ)
    let v_end := killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A)
      (a0 * nE d L) (b0 * nE d L) (deltaT d L y)
    ipT d L v_end v_end ≤ max 1 (c₄ ^ (-(d : ℝ) / 2)) * β ^ (-(d : ℝ) / 2) := by
  intro c₄ v_end
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc₄_pos : 0 < c₄ := by positivity
  have hL : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  let isGoodSlice : ℕ → Prop := fun k =>
    ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
          (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
  have hG_real : (1 / 17 : ℝ) * (K : ℝ) ≤ (((Finset.Ico a0 b0).filter isGoodSlice).card : ℝ) := by
    have h1 : K ≤ 17 * (K / 16) := by omega
    have h2 : (K : ℝ) ≤ 17 * ((K / 16 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((K / 16 : ℕ) : ℝ) ≤ (((Finset.Ico a0 b0).filter isGoodSlice).card : ℝ) := by
      exact_mod_cast hG
    linarith
  set S := ballT d L (red L x₀) A
  have hdy_sup : ∀ z ∉ S, deltaT d L y z = 0 := fun z hz => by
    unfold deltaT; split_ifs with h; exact absurd (h ▸ hyS) hz; rfl
  let N := b0 - a0
  let vb : ℕ → Tor d L → ℝ := fun r =>
    killedBwd d L K hd pE T ω S ((b0 - r) * nE d L) (b0 * nE d L) (deltaT d L y)
  let seq : ℕ → ℝ := fun r => ipT d L (vb r) (vb r)
  let G := (Finset.range N).filter (fun r => isGoodSlice (b0 - 1 - r))
  have hG_card : G.card = ((Finset.Ico a0 b0).filter isGoodSlice).card := by
    refine Finset.card_bij (fun r _ => b0 - 1 - r) ?_ ?_ ?_
    · intro r hr
      have hr1 : r < N := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr2 := (Finset.mem_filter.mp hr).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hr2⟩
    · intro r1 hr1 r2 hr2 hEq
      have h1 : r1 < N := Finset.mem_range.mp (Finset.mem_filter.mp hr1).1
      have h2 : r2 < N := Finset.mem_range.mp (Finset.mem_filter.mp hr2).1
      omega
    · intro k hk
      have hk1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
      have hk2 := (Finset.mem_filter.mp hk).2
      refine ⟨b0 - 1 - k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      have heq : b0 - 1 - (b0 - 1 - k) = k := by omega
      rwa [heq]
  have hG_pos : 0 < G.card := by
    rw [hG_card]
    have : (0 : ℝ) < (((Finset.Ico a0 b0).filter isGoodSlice).card : ℝ) := by linarith
    exact_mod_cast this
  have hvb_step : ∀ r < N,
      vb (r + 1) = killedBwd d L K hd pE T ω S ((b0 - 1 - r) * nE d L) ((b0 - r) * nE d L) (vb r) := by
    intro r hr
    have hsub1 : b0 - (r + 1) = b0 - 1 - r := by omega
    have hle_ab : (b0 - 1 - r) * nE d L ≤ (b0 - r) * nE d L := Nat.mul_le_mul_right _ (by omega)
    have hle_bc : (b0 - r) * nE d L ≤ b0 * nE d L := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hle_c : b0 * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ hbK
    dsimp only [vb]
    rw [hsub1]
    funext z
    by_cases hzS : z ∈ S
    · have hdz_sup : ∀ w ∉ S, deltaT d L z w = 0 := fun w hw => by
        unfold deltaT; split_ifs with h; exact absurd (h ▸ hzS) hw; rfl
      have h1 : ∀ f : Tor d L → ℝ, f z = ipT d L (deltaT d L z) f := fun f => by
        unfold ipT deltaT
        rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [h1 (killedBwd d L K hd pE T ω S ((b0 - 1 - r) * nE d L) (b0 * nE d L) (deltaT d L y)),
        h1 (killedBwd d L K hd pE T ω S ((b0 - 1 - r) * nE d L) ((b0 - r) * nE d L)
          (killedBwd d L K hd pE T ω S ((b0 - r) * nE d L) (b0 * nE d L) (deltaT d L y))),
        ← killedFwd_adjoint_killedBwd d L K hd pE T ω S (hle_ab.trans hle_bc) hle_c hdz_sup hdy_sup,
        ← killedFwd_add d L K hd pE T ω S hle_ab hle_bc hle_c,
        killedFwd_adjoint_killedBwd d L K hd pE T ω S hle_bc hle_c
          (fun w hw => killedFwd_support d L K hd pE T ω S hle_ab (hle_bc.trans hle_c) _ hw) hdy_sup,
        killedFwd_adjoint_killedBwd d L K hd pE T ω S hle_ab (hle_bc.trans hle_c) hdz_sup
          (fun w hw => killedBwd_support d L K hd pE T ω S hle_bc hle_c _ hw)]
    · rw [killedBwd_support d L K hd pE T ω S (hle_ab.trans hle_bc) hle_c _ hzS,
        killedBwd_support d L K hd pE T ω S hle_ab (hle_bc.trans hle_c) _ hzS]
  have hstep_dec := discrete_nash_decay (α := 2 / (d : ℝ))
    (c_step := ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)))
    (by positivity) (by positivity) (N := N) seq
    (fun r _ => Finset.sum_nonneg fun z _ => mul_self_nonneg _)
    (fun r hr => by
      rw [show seq (r + 1) = ipT d L (vb (r + 1)) (vb (r + 1)) from rfl, hvb_step r hr]
      exact killedBwd_ip_le d L K hd hL hp0 (by linarith) T ω S
        (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hbK)) _)
    G (Finset.filter_subset _ _) hG_pos
    (fun r hrG => by
      have hrlt : r < N := Finset.mem_range.mp (Finset.mem_filter.mp hrG).1
      obtain ⟨hklt, hbf, hreg⟩ := (Finset.mem_filter.mp hrG).2
      set k := b0 - 1 - r
      have hk1 : k + 1 = b0 - r := by omega
      have hle_bK : b0 * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ hbK
      have hvb_sup : ∀ z ∉ S, vb r z = 0 := fun z hz =>
        killedBwd_support d L K hd pE T ω S (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hle_bK _ hz
      have hvb_nn : ∀ z, 0 ≤ vb r z := fun z =>
        killedBwd_nonneg d L K hd hp0 (by linarith) T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hle_bK
          (fun w => by unfold deltaT; split_ifs <;> norm_num) z
      have hvb_sum : (∑ z : Tor d L, |vb r z|) ≤ 1 := by
        have h1 : (∑ z : Tor d L, |vb r z|) = ∑ z : Tor d L, vb r z :=
          Finset.sum_congr rfl fun z _ => abs_of_nonneg (hvb_nn z)
        rw [h1]
        have h2 := killedBwd_sum_le d L K hd hp0 (by linarith) T ω S
          (a := (b0 - r) * nE d L) (b := b0 * nE d L)
          (Nat.mul_le_mul_right (nE d L) (Nat.sub_le b0 r)) hle_bK (v := deltaT d L y)
          (fun w => by unfold deltaT; split_ifs <;> norm_num)
        have h3 : (∑ w : Tor d L, deltaT d L y w) = 1 := by unfold deltaT; simp
        linarith
      have hvb_B : ∀ z ∈ blockedSlice d L K hd T ω ⟨k, hklt⟩, vb r z = 0 := by
        have hB_eq : blockedAt d L K hd T ω ⟨(k + 1) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hklt)⟩ =
            blockedSlice d L K hd T ω ⟨k, hklt⟩ := by
          have h1 := blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω ⟨k, hklt⟩ hbf (nE d L) le_rfl
          have h2 : k * nE d L + nE d L = (k + 1) * nE d L := by rw [Nat.add_mul, one_mul]
          simpa [h2] using h1
        intro z hz
        have hz1 : z ∈ blockedAt d L K hd T ω ⟨(k + 1) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hklt)⟩ := hB_eq.symm ▸ hz
        have hz' : z ∈ blockedAt d L K hd T ω ⟨(b0 - r) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans hbK))⟩ := by
          simpa [hk1] using hz1
        exact killedBwd_zero_on_blocked d L K hd hL pE T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) hle_bK
          (fun w hw => by unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hyB; rfl) z hz'
      have hvb_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → vb r z = 0 := fun z hz =>
        hvb_sup z (fun hm => (not_le.mpr hz) (Finset.mem_filter.mp hm).2)
      have hN := hTorNash L x₀ A (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r)
        hA hL_ge hreg hvb_B hvb_out
      have hl1_pow : (∑ z : Tor d L, |vb r z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        calc (∑ z : Tor d L, |vb r z|) ^ ((4 : ℝ) / (d : ℝ))
            ≤ (1 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => abs_nonneg _) hvb_sum (by positivity)
          _ = 1 := Real.one_rpow _
      have hdir_lb : (seq r) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) := by
        have h1 : (seq r) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
            C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) := by
          have hdn : 0 ≤ C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) :=
            mul_nonneg hC.le (dirForm_nonneg d L _ _)
          nlinarith [hN, hl1_pow]
        exact (div_le_iff₀ hC).mpr (by linarith)
      have hdrop := killedBwd_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω S ⟨k, hklt⟩ hbf hvb_sup
      rw [show seq (r + 1) = ipT d L (vb (r + 1)) (vb (r + 1)) from rfl, hvb_step r hrlt]
      have hdrop' : (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) ≤
          ipT d L (vb r) (vb r) -
          ipT d L (killedBwd d L K hd pE T ω S (k * nE d L) ((b0 - r) * nE d L) (vb r))
            (killedBwd d L K hd pE T ω S (k * nE d L) ((b0 - r) * nE d L) (vb r)) := by
        simpa [hk1] using hdrop
      have hlb_step : ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) *
          (seq r) ^ (1 + 2 / (d : ℝ)) ≤ (19 / 10 : ℝ) * pE *
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) := by
        have hp_fac : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ (19 / 10 : ℝ) * pE := by linarith
        have ha_nn : 0 ≤ seq r := Finset.sum_nonneg fun z _ => mul_self_nonneg _
        calc ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) * (seq r) ^ (1 + 2 / (d : ℝ))
            = ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) * ((seq r) ^ (1 + 2 / (d : ℝ)) / C_nash) := by ring
          _ ≤ ((19 / 10 : ℝ) * pE) * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb r) :=
              mul_le_mul hp_fac hdir_lb (div_nonneg (Real.rpow_nonneg ha_nn _) hC.le) (by positivity)
      linarith)
  have hbase_lb : c₄ * β ≤ (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
      (G.card : ℝ) := by
    have hrew : c₄ * β = (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
        ((1 / 17 : ℝ) * (K : ℝ)) := by
      dsimp only [c₄]; field_simp [hKpos.ne', hC.ne', hd_pos.ne']
    rw [hrew, hG_card]
    exact mul_le_mul_of_nonneg_left hG_real (by positivity)
  have hexp_eq : -(1 : ℝ) / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
  rw [hexp_eq] at hstep_dec
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_lb (by
    rw [hexp_eq]; linarith : -(1 : ℝ) / (2 / (d : ℝ)) ≤ 0)
  rw [hexp_eq, Real.mul_rpow hc₄_pos.le (by linarith)] at hpow
  have hC_le : c₄ ^ (-(d : ℝ) / 2) ≤ max 1 (c₄ ^ (-(d : ℝ) / 2)) := le_max_right _ _
  have hβ_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hvb_N : vb N = v_end := by
    have hsub : b0 - N = a0 := by dsimp only [N]; omega
    simp [vb, v_end, S, hsub]
  rw [show seq N = ipT d L (vb N) (vb N) from rfl, hvb_N] at hstep_dec
  exact hstep_dec.trans (hpow.trans (mul_le_mul_of_nonneg_right hC_le hβ_nn))

/-- Multi-lap `L²` Nash decay helper for `r` full forward laps starting from any `v0` supported on `S`. -/
private lemma killedLapFwd_iter_l2_le (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ)
    (hβ : 1 ≤ β) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (r : ℕ) (hr : 1 ≤ r)
    (hG : (K / 2 : ℕ) ≤ ((Finset.range K).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    (v0 : Tor d L → ℝ)
    (hv0_nn : ∀ z, 0 ≤ v0 z) (hv0_sum : (∑ z : Tor d L, v0 z) ≤ 1)
    (hv0_sup : ∀ z ∉ ballT d L (red L x₀) A, v0 z = 0)
    (hv0_B : ∀ z ∈ blockedAt d L K (by omega) T ω 0, v0 z = 0) :
    let c_m : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (49 / 100 : ℝ)
    let K_S : (Tor d L → ℝ) → (Tor d L → ℝ) :=
      killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K)
    ipT d L (K_S^[r] v0) (K_S^[r] v0) ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
  intro c_m K_S
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc_m_pos : 0 < c_m := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hL : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hKpos_nat : 0 < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos_nat
  let isGoodSlice : ℕ → Prop := fun k =>
    ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
          (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
  set S := ballT d L (red L x₀) A
  have hKS_inv : ∀ m : ℕ,
      (∀ z, 0 ≤ (K_S^[m] v0) z) ∧
      (∑ z : Tor d L, (K_S^[m] v0) z) ≤ 1 ∧
      (∀ z ∉ S, (K_S^[m] v0) z = 0) ∧
      (∀ z ∈ blockedAt d L K hd T ω 0, (K_S^[m] v0) z = 0) := by
    intro m
    induction m with
    | zero => exact ⟨hv0_nn, hv0_sum, hv0_sup, hv0_B⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun z => killedFwd_nonneg d L K hd hp0 (by linarith) T ω S (Nat.zero_le _) le_rfl ih.1 z,
        (killedFwd_sum_le d L K hd hp0 (by linarith) T ω S (Nat.zero_le _) le_rfl ih.1).trans ih.2.1,
        fun z hz => killedFwd_support d L K hd pE T ω S (Nat.zero_le _) le_rfl _ hz,
        fun z hz => ?_⟩
      have hz_last : z ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩ := by
        have hEq := blockedAt_last_eq_zero d L K hd hL T ω
        exact hEq.symm ▸ hz
      exact killedFwd_zero_on_blocked d L K hd hL pE T ω S (Nat.zero_le _) le_rfl ih.2.2.2 z hz_last
  let uf : ℕ → Tor d L → ℝ := fun t =>
    killedFwd d L K hd pE T ω S 0 ((t % K) * nE d L) (K_S^[t / K] v0)
  let seq : ℕ → ℝ := fun t => ipT d L (uf t) (uf t)
  have huf_step : ∀ t : ℕ,
      uf (t + 1) =
        killedFwd d L K hd pE T ω S ((t % K) * nE d L) ((t % K + 1) * nE d L) (uf t) := fun t => by
    have hklt : t % K < K := Nat.mod_lt t hKpos_nat
    by_cases hwrap : t % K + 1 < K
    · have hdiv : (t + 1) / K = t / K := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_div hKpos_nat, Nat.div_eq_of_lt hwrap, add_zero]
      have hmod : (t + 1) % K = t % K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      dsimp only [uf]
      rw [hdiv, hmod]
      exact (killedFwd_add d L K hd pE T ω S (Nat.zero_le _)
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ hklt) _).symm
    · have hkeq : t % K + 1 = K := by omega
      have hdiv : (t + 1) / K = t / K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by nlinarith
        rw [h2, Nat.mul_div_right _ hKpos_nat]
      have hmod : (t + 1) % K = 0 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by nlinarith
        rw [h2, Nat.mul_mod_right]
      dsimp only [uf]
      rw [hdiv, hmod, Nat.zero_mul, killedFwd_self,
        killProj_eq_self d L (hKS_inv (t / K + 1)).2.2.1, Function.iterate_succ_apply']
      have h1 := killedFwd_add d L K hd pE T ω S (Nat.zero_le ((t % K) * nE d L))
        (Nat.mul_le_mul_right _ (Nat.le_succ (t % K))) (Nat.mul_le_mul_right _ hklt) (K_S^[t / K] v0)
      rw [show (t % K).succ = K by omega] at h1
      rw [hkeq]; exact h1.symm
  let G := (Finset.range (r * K)).filter (fun t => isGoodSlice (t % K))
  have hG_card : G.card = r * ((Finset.range K).filter isGoodSlice).card := by
    have hprod : ((Finset.range r) ×ˢ ((Finset.range K).filter isGoodSlice)).card =
        r * ((Finset.range K).filter isGoodSlice).card := by
      rw [Finset.card_product, Finset.card_range]
    rw [← hprod]
    refine Finset.card_bij (fun t _ => (t / K, t % K)) ?_ ?_ ?_
    · intro t ht
      have ht1 : t < r * K := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have ht2 := (Finset.mem_filter.mp ht).2
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt t hKpos_nat), ht2⟩⟩
    · intro t1 _ t2 _ hEq
      have h1 : t1 / K = t2 / K := congr_arg Prod.fst hEq
      have h2 : t1 % K = t2 % K := congr_arg Prod.snd hEq
      have hd1 := Nat.div_add_mod t1 K
      have hd2 := Nat.div_add_mod t2 K
      rw [← hd1, ← hd2, h1, h2]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 : p.1 < r := Finset.mem_range.mp hp1
      have h2 : p.2 < K := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
      have hg : isGoodSlice p.2 := (Finset.mem_filter.mp hp2).2
      refine ⟨p.1 * K + p.2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩, ?_⟩
      · rwa [mul_comm p.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
      · refine Prod.ext ?_ ?_
        · rw [mul_comm p.1 K, Nat.mul_add_div hKpos_nat, Nat.div_eq_of_lt h2, add_zero]
        · rw [mul_comm p.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  have hG_real : (49 / 100 : ℝ) * ((r : ℝ) * (K : ℝ)) ≤ (G.card : ℝ) := by
    have hG' : (K / 2 : ℕ) ≤ ((Finset.range K).filter isGoodSlice).card := by convert hG
    have h1 : 49 * K ≤ 100 * (K / 2) := by omega
    have h2 : 49 * (r * K) ≤ 100 * (r * ((Finset.range K).filter isGoodSlice).card) := by nlinarith
    have h3 : (49 : ℝ) * ((r : ℝ) * (K : ℝ)) ≤ 100 * (G.card : ℝ) := by
      rw [hG_card]; exact_mod_cast h2
    linarith
  have hG_pos : 0 < G.card := by
    have : (0 : ℝ) < (G.card : ℝ) := by linarith [show (0 : ℝ) < (49 / 100 : ℝ) * ((r : ℝ) * (K : ℝ)) by positivity]
    exact_mod_cast this
  have hstep_dec := discrete_nash_decay (α := 2 / (d : ℝ))
    (c_step := ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)))
    (by positivity) (by positivity) (N := r * K) seq
    (fun t _ => Finset.sum_nonneg fun z _ => mul_self_nonneg _)
    (fun t _ => by
      have hklt : t % K < K := Nat.mod_lt t hKpos_nat
      rw [show seq (t + 1) = ipT d L (uf (t + 1)) (uf (t + 1)) from rfl, huf_step t]
      exact killedFwd_ip_le d L K hd hL hp0 (by linarith) T ω S
        (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ hklt) _)
    G (Finset.filter_subset _ _) hG_pos
    (fun t htG => by
      obtain ⟨hklt, hbf, hreg⟩ := (Finset.mem_filter.mp htG).2
      set k := t % K
      have hinv := hKS_inv (t / K)
      have huf_sup : ∀ z ∉ S, uf t z = 0 := fun z hz =>
        killedFwd_support d L K hd pE T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) _ hz
      have huf_nn : ∀ z, 0 ≤ uf t z := fun z =>
        killedFwd_nonneg d L K hd hp0 (by linarith) T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) hinv.1 z
      have huf_sum : (∑ z : Tor d L, |uf t z|) ≤ 1 := by
        have h1 : (∑ z : Tor d L, |uf t z|) = ∑ z : Tor d L, uf t z :=
          Finset.sum_congr rfl fun z _ => abs_of_nonneg (huf_nn z)
        rw [h1]
        exact (killedFwd_sum_le d L K hd hp0 (by linarith) T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) hinv.1).trans hinv.2.1
      have huf_B : ∀ z ∈ blockedSlice d L K hd T ω ⟨k, hklt⟩, uf t z = 0 := fun z hz =>
        killedFwd_zero_on_blocked d L K hd hL pE T ω S (Nat.zero_le _)
          (Nat.mul_le_mul_right _ (le_of_lt hklt)) hinv.2.2.2 z hz
      have huf_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → uf t z = 0 := fun z hz =>
        huf_sup z (fun hm => (not_le.mpr hz) (Finset.mem_filter.mp hm).2)
      have hN := hTorNash L x₀ A (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf t)
        hA hL_ge hreg huf_B huf_out
      have hl1_pow : (∑ z : Tor d L, |uf t z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        calc (∑ z : Tor d L, |uf t z|) ^ ((4 : ℝ) / (d : ℝ))
            ≤ (1 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => abs_nonneg _) huf_sum (by positivity)
          _ = 1 := Real.one_rpow _
      have hdir_lb : (seq t) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf t) := by
        have h1 : (seq t) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
            C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf t) := by
          have hdn : 0 ≤ C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf t) :=
            mul_nonneg hC.le (dirForm_nonneg d L _ _)
          nlinarith [hN, hl1_pow]
        exact (div_le_iff₀ hC).mpr (by linarith)
      have hdrop := killedFwd_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω S ⟨k, hklt⟩ hbf huf_sup
      rw [show seq (t + 1) = ipT d L (uf (t + 1)) (uf (t + 1)) from rfl, huf_step t]
      have hlb_step : ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) *
          (seq t) ^ (1 + 2 / (d : ℝ)) ≤ (19 / 10 : ℝ) * pE *
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf t) := by
        have hp_fac : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ (19 / 10 : ℝ) * pE := by linarith
        have ha_nn : 0 ≤ seq t := Finset.sum_nonneg fun z _ => mul_self_nonneg _
        calc ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) * (seq t) ^ (1 + 2 / (d : ℝ))
            = ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) * ((seq t) ^ (1 + 2 / (d : ℝ)) / C_nash) := by ring
          _ ≤ ((19 / 10 : ℝ) * pE) * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (uf t) :=
              mul_le_mul hp_fac hdir_lb (div_nonneg (Real.rpow_nonneg ha_nn _) hC.le) (by positivity)
      linarith)
  have hbase_lb : c_m * ((r : ℝ) * β) ≤
      (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) * (G.card : ℝ) := by
    have hrew : c_m * ((r : ℝ) * β) =
        (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
        ((49 / 100 : ℝ) * ((r : ℝ) * (K : ℝ))) := by
      dsimp only [c_m]; field_simp [hKpos.ne', hC.ne', hd_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hG_real (by positivity)
  have hexp_eq : -(1 : ℝ) / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
  rw [hexp_eq] at hstep_dec
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_lb (by
    rw [hexp_eq]; linarith : -(1 : ℝ) / (2 / (d : ℝ)) ≤ 0)
  rw [hexp_eq, Real.mul_rpow hc_m_pos.le (by positivity)] at hpow
  have hC_le : c_m ^ (-(d : ℝ) / 2) ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) := le_max_right _ _
  have hrβ_nn : 0 ≤ ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have huf_end : uf (r * K) = K_S^[r] v0 := by
    dsimp only [uf]
    rw [Nat.mul_mod_left, Nat.mul_div_left r hKpos_nat, Nat.zero_mul, killedFwd_self,
      killProj_eq_self d L (hKS_inv r).2.2.1]
  rw [show seq (r * K) = ipT d L (uf (r * K)) (uf (r * K)) from rfl, huf_end] at hstep_dec
  exact hstep_dec.trans (hpow.trans (mul_le_mul_of_nonneg_right hC_le hrβ_nn))

/-- Multi-lap `L²` Nash decay helper for `r` full backward laps starting from any `w0` supported on `S`. -/
private lemma killedLapBwd_iter_l2_le (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ)
    (hβ : 1 ≤ β) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (r : ℕ) (hr : 1 ≤ r)
    (hG : (K / 2 : ℕ) ≤ ((Finset.range K).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    (w0 : Tor d L → ℝ)
    (hw0_nn : ∀ z, 0 ≤ w0 z) (hw0_sum : (∑ z : Tor d L, w0 z) ≤ 1)
    (hw0_sup : ∀ z ∉ ballT d L (red L x₀) A, w0 z = 0)
    (hw0_B : ∀ z ∈ blockedAt d L K (by omega) T ω 0, w0 z = 0) :
    let c_m : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (49 / 100 : ℝ)
    let K_Sb : (Tor d L → ℝ) → (Tor d L → ℝ) :=
      killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K)
    ipT d L (K_Sb^[r] w0) (K_Sb^[r] w0) ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
  intro c_m K_Sb
  have hd : 0 < d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hc_m_pos : 0 < c_m := by positivity
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hL : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hKpos_nat : 0 < K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos_nat
  let isGoodSlice : ℕ → Prop := fun k =>
    ∃ hk : k < K, isBellFreeSlice d L K hd ω k ∧
      ∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ (blockedSlice d L K hd T ω ⟨k, hk⟩)).filter
          (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
  set S := ballT d L (red L x₀) A
  have hKSb_inv : ∀ m : ℕ,
      (∀ z, 0 ≤ (K_Sb^[m] w0) z) ∧
      (∑ z : Tor d L, (K_Sb^[m] w0) z) ≤ 1 ∧
      (∀ z ∉ S, (K_Sb^[m] w0) z = 0) ∧
      (∀ z ∈ blockedAt d L K hd T ω 0, (K_Sb^[m] w0) z = 0) := by
    intro m
    induction m with
    | zero => exact ⟨hw0_nn, hw0_sum, hw0_sup, hw0_B⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨fun z => killedBwd_nonneg d L K hd hp0 (by linarith) T ω S (Nat.zero_le _) le_rfl ih.1 z,
        (killedBwd_sum_le d L K hd hp0 (by linarith) T ω S (Nat.zero_le _) le_rfl ih.1).trans ih.2.1,
        fun z hz => killedBwd_support d L K hd pE T ω S (Nat.zero_le _) le_rfl _ hz,
        fun z hz => killedBwd_zero_on_blocked d L K hd hL pE T ω S (Nat.zero_le _) le_rfl
          (fun w hw => ih.2.2.2 w ((blockedAt_last_eq_zero d L K hd hL T ω) ▸ hw)) z hz⟩
  have hkb_add : ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ nS d L K) (v : Tor d L → ℝ),
      (∀ z ∉ S, v z = 0) →
      killedBwd d L K hd pE T ω S a b (killedBwd d L K hd pE T ω S b (nS d L K) v) =
        killedBwd d L K hd pE T ω S a (nS d L K) v := fun a b hab hb v hv_sup => by
    funext z
    by_cases hzS : z ∈ S
    · have hdz_sup : ∀ w ∉ S, deltaT d L z w = 0 := fun w hw => by
        unfold deltaT; split_ifs with h; exact absurd (h ▸ hzS) hw; rfl
      have h1 : ∀ f : Tor d L → ℝ, f z = ipT d L (deltaT d L z) f := fun f => by
        unfold ipT deltaT
        rw [Finset.sum_eq_single z]; · simp
        · intro w _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ z) h
      have hkb_sup : ∀ w ∉ S, killedBwd d L K hd pE T ω S b (nS d L K) v w = 0 := fun w hw =>
        killedBwd_support d L K hd pE T ω S hb le_rfl _ hw
      have hkf_sup : ∀ w ∉ S, killedFwd d L K hd pE T ω S a b (deltaT d L z) w = 0 := fun w hw =>
        killedFwd_support d L K hd pE T ω S hab hb _ hw
      rw [h1 (killedBwd d L K hd pE T ω S a b _), h1 (killedBwd d L K hd pE T ω S a (nS d L K) v),
        ← killedFwd_adjoint_killedBwd d L K hd pE T ω S hab hb hdz_sup hkb_sup,
        ← killedFwd_adjoint_killedBwd d L K hd pE T ω S hb le_rfl hkf_sup hv_sup,
        killedFwd_add d L K hd pE T ω S hab hb le_rfl,
        killedFwd_adjoint_killedBwd d L K hd pE T ω S (hab.trans hb) le_rfl hdz_sup hv_sup]
    · rw [killedBwd_support d L K hd pE T ω S hab hb _ hzS,
        killedBwd_support d L K hd pE T ω S (hab.trans hb) le_rfl _ hzS]
  let vb : ℕ → Tor d L → ℝ := fun t =>
    killedBwd d L K hd pE T ω S ((K - (t % K)) * nE d L) (nS d L K) (K_Sb^[t / K] w0)
  let seq : ℕ → ℝ := fun t => ipT d L (vb t) (vb t)
  have hvb_step : ∀ t : ℕ,
      vb (t + 1) =
        killedBwd d L K hd pE T ω S ((K - 1 - t % K) * nE d L) ((K - t % K) * nE d L) (vb t) := fun t => by
    have hklt : t % K < K := Nat.mod_lt t hKpos_nat
    have hle1 : (K - 1 - t % K) * nE d L ≤ (K - t % K) * nE d L := Nat.mul_le_mul_right _ (by omega)
    have hle2 : (K - t % K) * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    by_cases hwrap : t % K + 1 < K
    · have hdiv : (t + 1) / K = t / K := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_div hKpos_nat, Nat.div_eq_of_lt hwrap, add_zero]
      have hmod : (t + 1) % K = t % K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K) + (t % K + 1) := by omega
        rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      have hsub : K - (t % K + 1) = K - 1 - t % K := by omega
      dsimp only [vb]
      rw [hdiv, hmod, hsub]
      exact (hkb_add _ _ hle1 hle2 _ (hKSb_inv (t / K)).2.2.1).symm
    · have hkeq : t % K + 1 = K := by omega
      have hdiv : (t + 1) / K = t / K + 1 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by nlinarith
        rw [h2, Nat.mul_div_right _ hKpos_nat]
      have hmod : (t + 1) % K = 0 := by
        have h1 := Nat.div_add_mod t K
        have h2 : t + 1 = K * (t / K + 1) := by nlinarith
        rw [h2, Nat.mul_mod_right]
      have hsub0 : K - 1 - t % K = 0 := by omega
      dsimp only [vb]
      rw [hdiv, hmod, Nat.sub_zero, show K * nE d L = nS d L K from rfl, killedBwd_self,
        killProj_eq_self d L (hKSb_inv (t / K + 1)).2.2.1, Function.iterate_succ_apply', hsub0, Nat.zero_mul]
      exact (hkb_add 0 _ (Nat.zero_le _) hle2 _ (hKSb_inv (t / K)).2.2.1).symm
  let G := (Finset.range (r * K)).filter (fun t => isGoodSlice (K - 1 - t % K))
  have hG_card : G.card = r * ((Finset.range K).filter isGoodSlice).card := by
    have hprod : ((Finset.range r) ×ˢ ((Finset.range K).filter isGoodSlice)).card =
        r * ((Finset.range K).filter isGoodSlice).card := by
      rw [Finset.card_product, Finset.card_range]
    rw [← hprod]
    refine Finset.card_bij (fun t _ => (t / K, K - 1 - t % K)) ?_ ?_ ?_
    · intro t ht
      have ht1 : t < r * K := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
      have ht2 := (Finset.mem_filter.mp ht).2
      have hmod_lt : t % K < K := Nat.mod_lt t hKpos_nat
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht2⟩⟩
    · intro t1 _ t2 _ hEq
      have h1 : t1 / K = t2 / K := congr_arg Prod.fst hEq
      have h2 : K - 1 - t1 % K = K - 1 - t2 % K := congr_arg Prod.snd hEq
      have hm1 := Nat.mod_lt t1 hKpos_nat
      have hm2 := Nat.mod_lt t2 hKpos_nat
      have hmod : t1 % K = t2 % K := by omega
      have hd1 := Nat.div_add_mod t1 K
      have hd2 := Nat.div_add_mod t2 K
      rw [← hd1, ← hd2, h1, hmod]
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
      have h1 : p.1 < r := Finset.mem_range.mp hp1
      have h2 : p.2 < K := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
      have hg : isGoodSlice p.2 := (Finset.mem_filter.mp hp2).2
      have hrev_lt : K - 1 - p.2 < K := by omega
      refine ⟨p.1 * K + (K - 1 - p.2), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), ?_⟩, ?_⟩
      · have hmod : (p.1 * K + (K - 1 - p.2)) % K = K - 1 - p.2 := by
          rw [mul_comm p.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt hrev_lt]
        rw [hmod, show K - 1 - (K - 1 - p.2) = p.2 by omega]; exact hg
      · refine Prod.ext ?_ ?_
        · rw [mul_comm p.1 K, Nat.mul_add_div hKpos_nat, Nat.div_eq_of_lt hrev_lt, add_zero]
        · rw [mul_comm p.1 K, Nat.mul_add_mod, Nat.mod_eq_of_lt hrev_lt]; omega
  have hG_real : (49 / 100 : ℝ) * ((r : ℝ) * (K : ℝ)) ≤ (G.card : ℝ) := by
    have hG' : (K / 2 : ℕ) ≤ ((Finset.range K).filter isGoodSlice).card := by convert hG
    have h1 : 49 * K ≤ 100 * (K / 2) := by omega
    have h2 : 49 * (r * K) ≤ 100 * (r * ((Finset.range K).filter isGoodSlice).card) := by nlinarith
    have h3 : (49 : ℝ) * ((r : ℝ) * (K : ℝ)) ≤ 100 * (G.card : ℝ) := by
      rw [hG_card]; exact_mod_cast h2
    linarith
  have hG_pos : 0 < G.card := by
    have : (0 : ℝ) < (G.card : ℝ) := by linarith [show (0 : ℝ) < (49 / 100 : ℝ) * ((r : ℝ) * (K : ℝ)) by positivity]
    exact_mod_cast this
  have hstep_dec := discrete_nash_decay (α := 2 / (d : ℝ))
    (c_step := ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)))
    (by positivity) (by positivity) (N := r * K) seq
    (fun t _ => Finset.sum_nonneg fun z _ => mul_self_nonneg _)
    (fun t _ => by
      have hklt : t % K < K := Nat.mod_lt t hKpos_nat
      rw [show seq (t + 1) = ipT d L (vb (t + 1)) (vb (t + 1)) from rfl, hvb_step t]
      exact killedBwd_ip_le d L K hd hL hp0 (by linarith) T ω S
        (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
    G (Finset.filter_subset _ _) hG_pos
    (fun t htG => by
      obtain ⟨hklt, hbf, hreg⟩ := (Finset.mem_filter.mp htG).2
      set k := K - 1 - t % K
      have hm_lt : t % K < K := Nat.mod_lt t hKpos_nat
      have hk1 : K - t % K = k + 1 := by omega
      have hinv := hKSb_inv (t / K)
      have hvb_sup : ∀ z ∉ S, vb t z = 0 := fun z hz =>
        killedBwd_support d L K hd pE T ω S (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl _ hz
      have hvb_nn : ∀ z, 0 ≤ vb t z := fun z =>
        killedBwd_nonneg d L K hd hp0 (by linarith) T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl hinv.1 z
      have hvb_sum : (∑ z : Tor d L, |vb t z|) ≤ 1 := by
        have h1 : (∑ z : Tor d L, |vb t z|) = ∑ z : Tor d L, vb t z :=
          Finset.sum_congr rfl fun z _ => abs_of_nonneg (hvb_nn z)
        rw [h1]
        exact (killedBwd_sum_le d L K hd hp0 (by linarith) T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl hinv.1).trans hinv.2.1
      have hvb_B : ∀ z ∈ blockedSlice d L K hd T ω ⟨k, hklt⟩, vb t z = 0 := by
        have hB_eq : blockedAt d L K hd T ω ⟨(k + 1) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hklt)⟩ =
            blockedSlice d L K hd T ω ⟨k, hklt⟩ := by
          have h1 := blockedAt_eq_blockedSlice_of_bellFree d L K hd hL T ω ⟨k, hklt⟩ hbf (nE d L) le_rfl
          have h2 : k * nE d L + nE d L = (k + 1) * nE d L := by rw [Nat.add_mul, one_mul]
          simpa [h2] using h1
        intro z hz
        have hz1 : z ∈ blockedAt d L K hd T ω ⟨(K - t % K) * nE d L, by
            unfold nS; exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))⟩ := by
          simpa [hk1] using (hB_eq.symm ▸ hz)
        exact killedBwd_zero_on_blocked d L K hd hL pE T ω S
          (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) le_rfl
          (fun w hw => hinv.2.2.2 w ((blockedAt_last_eq_zero d L K hd hL T ω) ▸ hw)) z hz1
      have hvb_out : ∀ z : Tor d L, A < rhoT z (red L x₀) → vb t z = 0 := fun z hz =>
        hvb_sup z (fun hm => (not_le.mpr hz) (Finset.mem_filter.mp hm).2)
      have hN := hTorNash L x₀ A (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t)
        hA hL_ge hreg hvb_B hvb_out
      have hl1_pow : (∑ z : Tor d L, |vb t z|) ^ ((4 : ℝ) / (d : ℝ)) ≤ 1 := by
        calc (∑ z : Tor d L, |vb t z|) ^ ((4 : ℝ) / (d : ℝ))
            ≤ (1 : ℝ) ^ ((4 : ℝ) / (d : ℝ)) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun z _ => abs_nonneg _) hvb_sum (by positivity)
          _ = 1 := Real.one_rpow _
      have hdir_lb : (seq t) ^ ((1 : ℝ) + 2 / (d : ℝ)) / C_nash ≤
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t) := by
        have h1 : (seq t) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
            C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t) := by
          have hdn : 0 ≤ C_nash * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t) :=
            mul_nonneg hC.le (dirForm_nonneg d L _ _)
          nlinarith [hN, hl1_pow]
        exact (div_le_iff₀ hC).mpr (by linarith)
      have hdrop := killedBwd_slice_dirForm_le d L K hd hL hp0 hp1 hp_small T ω S ⟨k, hklt⟩ hbf hvb_sup
      rw [show seq (t + 1) = ipT d L (vb (t + 1)) (vb (t + 1)) from rfl, hvb_step t]
      have hdrop' : (19 / 10 : ℝ) * pE * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t) ≤
          ipT d L (vb t) (vb t) -
          ipT d L (killedBwd d L K hd pE T ω S (k * nE d L) ((K - t % K) * nE d L) (vb t))
            (killedBwd d L K hd pE T ω S (k * nE d L) ((K - t % K) * nE d L) (vb t)) := by
        simpa [hk1] using hdrop
      have hlb_step : ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) *
          (seq t) ^ (1 + 2 / (d : ℝ)) ≤ (19 / 10 : ℝ) * pE *
          dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t) := by
        have hp_fac : (19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ (19 / 10 : ℝ) * pE := by linarith
        have ha_nn : 0 ≤ seq t := Finset.sum_nonneg fun z _ => mul_self_nonneg _
        calc ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ)) * (seq t) ^ (1 + 2 / (d : ℝ))
            = ((19 / 10 : ℝ) * (99 / 100 : ℝ) * (β / (K : ℝ))) * ((seq t) ^ (1 + 2 / (d : ℝ)) / C_nash) := by ring
          _ ≤ ((19 / 10 : ℝ) * pE) * dirForm d L (blockedSlice d L K hd T ω ⟨k, hklt⟩) (vb t) :=
              mul_le_mul hp_fac hdir_lb (div_nonneg (Real.rpow_nonneg ha_nn _) hC.le) (by positivity)
      linarith)
  have hbase_lb : c_m * ((r : ℝ) * β) ≤
      (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) * (G.card : ℝ) := by
    have hrew : c_m * ((r : ℝ) * β) =
        (2 / (d : ℝ)) * (((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (β / (K : ℝ))) *
        ((49 / 100 : ℝ) * ((r : ℝ) * (K : ℝ))) := by
      dsimp only [c_m]; field_simp [hKpos.ne', hC.ne', hd_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hG_real (by positivity)
  have hexp_eq : -(1 : ℝ) / (2 / (d : ℝ)) = -(d : ℝ) / 2 := by field_simp [hd_pos.ne']
  rw [hexp_eq] at hstep_dec
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hbase_lb (by
    rw [hexp_eq]; linarith : -(1 : ℝ) / (2 / (d : ℝ)) ≤ 0)
  rw [hexp_eq, Real.mul_rpow hc_m_pos.le (by positivity)] at hpow
  have hC_le : c_m ^ (-(d : ℝ) / 2) ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) := le_max_right _ _
  have hrβ_nn : 0 ≤ ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hvb_end : vb (r * K) = K_Sb^[r] w0 := by
    dsimp only [vb]
    rw [Nat.mul_mod_left, Nat.mul_div_left r hKpos_nat, Nat.sub_zero,
      show K * nE d L = nS d L K from rfl, killedBwd_self,
      killProj_eq_self d L (hKSb_inv r).2.2.1]
  rw [show seq (r * K) = ipT d L (vb (r * K)) (vb (r * K)) from rfl, hvb_end] at hstep_dec
  exact hstep_dec.trans (hpow.trans (mul_le_mul_of_nonneg_right hC_le hrβ_nn))

private lemma killed_multilap_pointwise_aux (hd3 : 3 ≤ d) {M_nash : ℕ} {A_nash C_nash : ℝ}
    (hC : 0 < C_nash)
    (hTorNash : ∀ (L : ℕ) [NeZero L] (x₀ : Lat d) (A : ℝ) (B : Finset (Tor d L)) (v : Tor d L → ℝ),
      A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) →
      (∀ z : Lat d, rho z x₀ ≤ 11 * A →
        ((liftBlocked d L x₀ B).filter (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d) →
      (∀ y ∈ B, v y = 0) →
      (∀ y : Tor d L, A < rhoT y (red L x₀) → v y = 0) →
      (ipT d L v v) ^ ((1 : ℝ) + 2 / (d : ℝ)) ≤
        C_nash * dirForm d L B v * (∑ y : Tor d L, |v y|) ^ ((4 : ℝ) / (d : ℝ)))
    {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K) (x₀ : Lat d) (A : ℝ) (r : ℕ)
    (hβ : 1 ≤ β) (hr : 1 ≤ r) (hA : A_nash ≤ A) (hA0 : 1 ≤ A_nash)
    (hL_ge : 100 * (A + 1) ≤ (L : ℝ)) (hK : 100 ≤ K)
    (hp0 : 0 ≤ pE) (hp1 : pE ≤ 1 / 100)
    (hp_small : 404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100)
    (hp_lb : (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE)
    (hG : (K / 2 : ℕ) ≤ ((Finset.range K).filter (fun k =>
      ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
        ∀ z : Lat d, rho z x₀ ≤ 11 * A →
          ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
            (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d)).card)
    (m_s : ℕ) (hm_s : m_s ≤ nS d L K) (x y : Tor d L)
    (hxS : x ∈ ballT d L (red L x₀) A) (hyS : y ∈ ballT d L (red L x₀) A)
    (hxB : x ∉ blockedAt d L K (by omega) T ω 0) :
    let c_m : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (49 / 100 : ℝ)
    killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 m_s
      ((killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K))^[2 * r]
        (deltaT d L x)) y ≤
      max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) ∧
    killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) m_s (nS d L K)
      ((killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K))^[2 * r]
        (deltaT d L x)) y ≤
      max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) := by
  intro c_m
  have hd : 0 < d := by omega
  have hL2 : 2 ≤ L := by
    have : (2 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  set S := ballT d L (red L x₀) A
  set K_S := killedFwd d L K hd pE T ω S 0 (nS d L K)
  set K_Sb := killedBwd d L K hd pE T ω S 0 (nS d L K)
  have hdx_nn : ∀ z, 0 ≤ deltaT d L x z := fun z => by unfold deltaT; split_ifs <;> norm_num
  have hdx_sum : (∑ z : Tor d L, deltaT d L x z) ≤ 1 := by unfold deltaT; simp
  have hdx_sup : ∀ z ∉ S, deltaT d L x z = 0 := fun z hz => by
    unfold deltaT; split_ifs with h; exact absurd (h ▸ hxS) hz; rfl
  have hdx_B : ∀ z ∈ blockedAt d L K hd T ω 0, deltaT d L x z = 0 := fun z hz => by
    unfold deltaT; split_ifs with h; exact absurd (h ▸ hz) hxB; rfl
  have hdy_nn : ∀ z, 0 ≤ deltaT d L y z := fun z => by unfold deltaT; split_ifs <;> norm_num
  have hdy_sum : (∑ z : Tor d L, deltaT d L y z) ≤ 1 := by unfold deltaT; simp
  have hdy_sup : ∀ z ∉ S, deltaT d L y z = 0 := fun z hz => by
    unfold deltaT; split_ifs with h; exact absurd (h ▸ hyS) hz; rfl
  have hKS_sup : ∀ (m : ℕ) (v : Tor d L → ℝ), (∀ z ∉ S, v z = 0) →
      ∀ z ∉ S, (K_S^[m] v) z = 0 := fun m v hv => by
    induction m with
    | zero => exact hv
    | succ m _ =>
      rw [Function.iterate_succ_apply']
      exact fun z hz => killedFwd_support d L K hd pE T ω S (Nat.zero_le _) le_rfl _ hz
  have hKSb_sup : ∀ (m : ℕ) (v : Tor d L → ℝ), (∀ z ∉ S, v z = 0) →
      ∀ z ∉ S, (K_Sb^[m] v) z = 0 := fun m v hv => by
    induction m with
    | zero => exact hv
    | succ m _ =>
      rw [Function.iterate_succ_apply']
      exact fun z hz => killedBwd_support d L K hd pE T ω S (Nat.zero_le _) le_rfl _ hz
  have hadj_iter : ∀ (m : ℕ) (u v : Tor d L → ℝ),
      (∀ z ∉ S, u z = 0) → (∀ z ∉ S, v z = 0) →
      ipT d L (K_S^[m] u) v = ipT d L u (K_Sb^[m] v) := by
    intro m
    induction m with
    | zero => intro u v _ _; rfl
    | succ m ih =>
      intro u v hu hv
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      rw [killedFwd_adjoint_killedBwd d L K hd pE T ω S (Nat.zero_le _) le_rfl (hKS_sup m u hu) hv]
      exact ih u (K_Sb v) hu (fun z hz => killedBwd_support d L K hd pE T ω S (Nat.zero_le _) le_rfl _ hz)
  have hcs_gen : ∀ u v : Tor d L → ℝ, ipT d L u v ≤ (ipT d L u u + ipT d L v v) / 2 := fun u v => by
    unfold ipT
    have h1 : ∀ z : Tor d L, 2 * (u z * v z) ≤ u z * u z + v z * v z :=
      fun z => by nlinarith [sq_nonneg (u z - v z)]
    have h2 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h1 z
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
    linarith
  constructor
  · by_cases hyB : y ∈ blockedAt d L K hd T ω ⟨m_s, Nat.lt_succ_of_le hm_s⟩
    · have hzero_iter : ∀ m : ℕ, ∀ z ∈ blockedAt d L K hd T ω 0, (K_S^[m] (deltaT d L x)) z = 0 := by
        intro m
        induction m with
        | zero => exact hdx_B
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          intro z hz
          have hz_last : z ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩ :=
            (blockedAt_last_eq_zero d L K hd hL2 T ω).symm ▸ hz
          exact killedFwd_zero_on_blocked d L K hd hL2 pE T ω S (Nat.zero_le _) le_rfl ih z hz_last
      have h0 : killedFwd d L K hd pE T ω S 0 m_s (K_S^[2 * r] (deltaT d L x)) y = 0 :=
        killedFwd_zero_on_blocked d L K hd hL2 pE T ω S (Nat.zero_le _) hm_s (hzero_iter (2 * r)) y hyB
      rw [h0]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    · let w0 : Tor d L → ℝ := killedBwd d L K hd pE T ω S 0 m_s (deltaT d L y)
      have hw0_nn : ∀ z, 0 ≤ w0 z := fun z =>
        killedBwd_nonneg d L K hd hp0 (by linarith) T ω S (Nat.zero_le _) hm_s hdy_nn z
      have hw0_sum : (∑ z : Tor d L, w0 z) ≤ 1 :=
        (killedBwd_sum_le d L K hd hp0 (by linarith) T ω S (Nat.zero_le _) hm_s hdy_nn).trans hdy_sum
      have hw0_sup : ∀ z ∉ S, w0 z = 0 := fun z hz =>
        killedBwd_support d L K hd pE T ω S (Nat.zero_le _) hm_s _ hz
      have hw0_B : ∀ z ∈ blockedAt d L K hd T ω 0, w0 z = 0 := fun z hz =>
        killedBwd_zero_on_blocked d L K hd hL2 pE T ω S (Nat.zero_le _) hm_s
          (fun w hw => by unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hyB; rfl) z hz
      let u_mid := K_S^[r] (deltaT d L x)
      let v_mid := K_Sb^[r] w0
      have hpair : killedFwd d L K hd pE T ω S 0 m_s (K_S^[2 * r] (deltaT d L x)) y =
          ipT d L u_mid v_mid := by
        have h1 : killedFwd d L K hd pE T ω S 0 m_s (K_S^[2 * r] (deltaT d L x)) y =
            ipT d L (killedFwd d L K hd pE T ω S 0 m_s (K_S^[2 * r] (deltaT d L x))) (deltaT d L y) := by
          unfold ipT deltaT
          rw [Finset.sum_eq_single y]; · simp
          · intro z _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [h1, killedFwd_adjoint_killedBwd d L K hd pE T ω S (Nat.zero_le _) hm_s
            (hKS_sup (2 * r) _ hdx_sup) hdy_sup,
          show 2 * r = r + r by omega, Function.iterate_add_apply]
        exact hadj_iter r (K_S^[r] (deltaT d L x)) w0 (hKS_sup r _ hdx_sup) hw0_sup
      have hu_l2 : ipT d L u_mid u_mid ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
        killedLapFwd_iter_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb
          r hr hG (deltaT d L x) hdx_nn hdx_sum hdx_sup hdx_B
      have hv_l2 : ipT d L v_mid v_mid ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
        killedLapBwd_iter_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb
          r hr hG w0 hw0_nn hw0_sum hw0_sup hw0_B
      rw [hpair]; linarith [hcs_gen u_mid v_mid]
  · by_cases hyB : y ∈ blockedAt d L K hd T ω ⟨m_s, Nat.lt_succ_of_le hm_s⟩
    · have hzero_iter : ∀ m : ℕ, ∀ z ∈ blockedAt d L K hd T ω 0, (K_Sb^[m] (deltaT d L x)) z = 0 := by
        intro m
        induction m with
        | zero => exact hdx_B
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          intro z hz
          have ih_last : ∀ w ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩,
              (K_Sb^[m] (deltaT d L x)) w = 0 := fun w hw =>
            ih w ((blockedAt_last_eq_zero d L K hd hL2 T ω) ▸ hw)
          exact killedBwd_zero_on_blocked d L K hd hL2 pE T ω S (Nat.zero_le _) le_rfl ih_last z hz
      have h2r_last : ∀ w ∈ blockedAt d L K hd T ω ⟨nS d L K, Nat.lt_succ_self _⟩,
          (K_Sb^[2 * r] (deltaT d L x)) w = 0 := fun w hw =>
        hzero_iter (2 * r) w ((blockedAt_last_eq_zero d L K hd hL2 T ω) ▸ hw)
      have h0 : killedBwd d L K hd pE T ω S m_s (nS d L K) (K_Sb^[2 * r] (deltaT d L x)) y = 0 :=
        killedBwd_zero_on_blocked d L K hd hL2 pE T ω S hm_s le_rfl h2r_last y hyB
      rw [h0]
      exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (by positivity) _)
    · let w0 : Tor d L → ℝ := killedFwd d L K hd pE T ω S m_s (nS d L K) (deltaT d L y)
      have hw0_nn : ∀ z, 0 ≤ w0 z := fun z =>
        killedFwd_nonneg d L K hd hp0 (by linarith) T ω S hm_s le_rfl hdy_nn z
      have hw0_sum : (∑ z : Tor d L, w0 z) ≤ 1 :=
        (killedFwd_sum_le d L K hd hp0 (by linarith) T ω S hm_s le_rfl hdy_nn).trans hdy_sum
      have hw0_sup : ∀ z ∉ S, w0 z = 0 := fun z hz =>
        killedFwd_support d L K hd pE T ω S hm_s le_rfl _ hz
      have hw0_B : ∀ z ∈ blockedAt d L K hd T ω 0, w0 z = 0 := fun z hz =>
        killedFwd_zero_on_blocked d L K hd hL2 pE T ω S hm_s le_rfl
          (fun w hw => by unfold deltaT; split_ifs with h; exact absurd (h ▸ hw) hyB; rfl)
          z ((blockedAt_last_eq_zero d L K hd hL2 T ω).symm ▸ hz)
      let u_mid := K_S^[r] w0
      let v_mid := K_Sb^[r] (deltaT d L x)
      have hpair : killedBwd d L K hd pE T ω S m_s (nS d L K) (K_Sb^[2 * r] (deltaT d L x)) y =
          ipT d L u_mid v_mid := by
        have h1 : killedBwd d L K hd pE T ω S m_s (nS d L K) (K_Sb^[2 * r] (deltaT d L x)) y =
            ipT d L (deltaT d L y)
              (killedBwd d L K hd pE T ω S m_s (nS d L K) (K_Sb^[2 * r] (deltaT d L x))) := by
          unfold ipT deltaT
          rw [Finset.sum_eq_single y]; · simp
          · intro z _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [h1, ← killedFwd_adjoint_killedBwd d L K hd pE T ω S hm_s le_rfl hdy_sup
            (hKSb_sup (2 * r) _ hdx_sup),
          show 2 * r = r + r by omega, Function.iterate_add_apply]
        exact (hadj_iter r w0 (K_Sb^[r] (deltaT d L x)) hw0_sup (hKSb_sup r _ hdx_sup)).symm
      have hu_l2 : ipT d L u_mid u_mid ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
        killedLapFwd_iter_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb
          r hr hG w0 hw0_nn hw0_sum hw0_sup hw0_B
      have hv_l2 : ipT d L v_mid v_mid ≤ max 1 (c_m ^ (-(d : ℝ) / 2)) * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
        killedLapBwd_iter_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb
          r hr hG (deltaT d L x) hdx_nn hdx_sum hdx_sup hdx_B
      rw [hpair]; linarith [hcs_gen u_mid v_mid]

/-- **Combined Full-Cycle, Mid-Slice, and Multi-Lap Pointwise Killed-Kernel Decay Bounds**:
Provides ONE uniform constant `C_dec ≥ 1` (with the same `M_nash, A_nash`) giving:
1. Full-cycle decay `killedFwd S 0 nS (deltaT x) y ≤ C_dec * β^(-d/2)`,
2. Mid-slice forward & backward decay at any bell-free slice `k ∈ [K/4, 3K/4)`, AND
3. Multi-lap decay (`2*r` full laps + fractional lap `0 → k*nE`) `≤ C_dec * (r * β)^(-d/2)`
   whenever at least `K/2` slices are good (used with `s = √(r * β)` in §7.1 Eq. (21)). -/
theorem killedFwd_and_mid_pointwise_le (hd3 : 3 ≤ d) :
    ∃ M_nash : ℕ, ∃ A_nash C_dec : ℝ,
      20 * d + 20 < M_nash ∧ 1 ≤ A_nash ∧ 1 ≤ C_dec ∧
      (∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
        (x₀ : Lat d) (A : ℝ),
        1 ≤ β → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 100 ≤ K →
        0 ≤ pE → pE ≤ 1 / 100 →
        404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
        (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
        let isGoodSlice : ℕ → Prop := fun k =>
          ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
            ∀ z : Lat d, rho z x₀ ≤ 11 * A →
              ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
                (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
        (K / 10 : ℕ) ≤ ((Finset.range (K / 2)).filter isGoodSlice).card →
        (K / 10 : ℕ) ≤ ((Finset.Ico (K / 2) K).filter isGoodSlice).card →
        ∀ x y : Tor d L,
          x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
          x ∉ blockedAt d L K (by omega) T ω 0 → y ∉ blockedAt d L K (by omega) T ω 0 →
          killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K) (deltaT d L x) y ≤
            C_dec * β ^ (-(d : ℝ) / 2)) ∧
      (∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
        (x₀ : Lat d) (A : ℝ),
        1 ≤ β → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 300 ≤ K →
        0 ≤ pE → pE ≤ 1 / 100 →
        404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
        (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
        let isGoodSlice : ℕ → Prop := fun k =>
          ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
            ∀ z : Lat d, rho z x₀ ≤ 11 * A →
              ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
                (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
        (K / 16 : ℕ) ≤ ((Finset.Ico 0 (K / 8)).filter isGoodSlice).card →
        (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) (K / 4)).filter isGoodSlice).card →
        (K / 16 : ℕ) ≤ ((Finset.Ico (3 * K / 4) (7 * K / 8)).filter isGoodSlice).card →
        (K / 16 : ℕ) ≤ ((Finset.Ico (7 * K / 8) K).filter isGoodSlice).card →
        ∀ (k : Fin K), K / 4 ≤ k.val → k.val < 3 * K / 4 →
        isBellFreeSlice d L K (by omega) ω k.val →
        ∀ x y : Tor d L,
          x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
          x ∉ blockedAt d L K (by omega) T ω 0 →
          y ∉ blockedSlice d L K (by omega) T ω k →
          killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (k.val * nE d L) (deltaT d L x) y ≤
            C_dec * β ^ (-(d : ℝ) / 2) ∧
          killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) (k.val * nE d L) (nS d L K) (deltaT d L x) y ≤
            C_dec * β ^ (-(d : ℝ) / 2)) ∧
      (∀ (L K : ℕ) [NeZero L] {β pE : ℝ} (T : Finset (Tor d L)) (ω : Cfg d L K)
        (x₀ : Lat d) (A : ℝ) (r : ℕ),
        1 ≤ β → 1 ≤ r → A_nash ≤ A → 100 * (A + 1) ≤ (L : ℝ) → 100 ≤ K →
        0 ≤ pE → pE ≤ 1 / 100 →
        404 * (nE d L : ℝ) ^ 2 * pE ^ 2 ≤ 1 / 100 →
        (99 / 100 : ℝ) * (β / (K : ℝ)) ≤ pE →
        let isGoodSlice : ℕ → Prop := fun k =>
          ∃ hk : k < K, isBellFreeSlice d L K (by omega) ω k ∧
            ∀ z : Lat d, rho z x₀ ≤ 11 * A →
              ((liftBlocked d L x₀ (blockedSlice d L K (by omega) T ω ⟨k, hk⟩)).filter
                (fun y => rho y z ≤ (M_nash : ℝ))).card < 2 * d
        (K / 2 : ℕ) ≤ ((Finset.range K).filter isGoodSlice).card →
        ∀ (m_s : ℕ), m_s ≤ nS d L K →
        ∀ x y : Tor d L,
          x ∈ ballT d L (red L x₀) A → y ∈ ballT d L (red L x₀) A →
          x ∉ blockedAt d L K (by omega) T ω 0 →
          killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 m_s
            ((killedFwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K))^[2 * r]
              (deltaT d L x)) y ≤
            C_dec * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) ∧
          killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) m_s (nS d L K)
            ((killedBwd d L K (by omega) pE T ω (ballT d L (red L x₀) A) 0 (nS d L K))^[2 * r]
              (deltaT d L x)) y ≤
            C_dec * ((r : ℝ) * β) ^ (-(d : ℝ) / 2)) := by
  obtain ⟨M_nash, A_nash, C_nash, hM, hA0, hC, hTorNash⟩ := torus_nash_params d hd3
  let c₀ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (9 / 100 : ℝ)
  let c₄ : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (1 / 17 : ℝ)
  let c_m : ℝ := (2 / (d : ℝ)) * ((19 / 10 : ℝ) * (99 / 100 : ℝ) / C_nash) * (49 / 100 : ℝ)
  let C_dec0 : ℝ := max 1 (c₀ ^ (-(d : ℝ) / 2))
  let C_dec4 : ℝ := max 1 (c₄ ^ (-(d : ℝ) / 2))
  let C_decm : ℝ := max 1 (c_m ^ (-(d : ℝ) / 2))
  let C_dec : ℝ := max (max C_dec0 C_dec4) C_decm
  have hCdec_ge1 : 1 ≤ C_dec := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨M_nash, A_nash, C_dec, hM, hA0, hCdec_ge1, ?_, ?_, ?_⟩
  · intro L K _ β pE T ω x₀ A hβ hA hL_ge hK hp0 hp1 hp_small hp_lb isGoodSlice hG1 hG2 x y _hxS hyS hxB hyB
    have hd : 0 < d := by omega
    set S := ballT d L (red L x₀) A
    set m := (K / 2) * nE d L
    have hm_le : m ≤ nS d L K := Nat.mul_le_mul_right _ (Nat.div_le_self K 2)
    let u_mid := killedFwd d L K hd pE T ω S 0 m (deltaT d L x)
    let v_mid := killedBwd d L K hd pE T ω S m (nS d L K) (deltaT d L y)
    have hdy_sup : ∀ z ∉ S, deltaT d L y z = 0 := fun z hz => by
      unfold deltaT; split_ifs with h; exact absurd (h ▸ hyS) hz; rfl
    have hu_sup : ∀ z ∉ S, u_mid z = 0 := fun z hz =>
      killedFwd_support d L K hd pE T ω S (Nat.zero_le _) hm_le _ hz
    have hpair : killedFwd d L K hd pE T ω S 0 (nS d L K) (deltaT d L x) y = ipT d L u_mid v_mid := by
      have h1 : killedFwd d L K hd pE T ω S 0 (nS d L K) (deltaT d L x) y =
          ipT d L (killedFwd d L K hd pE T ω S 0 (nS d L K) (deltaT d L x)) (deltaT d L y) := by
        unfold ipT deltaT
        rw [Finset.sum_eq_single y]; · simp
        · intro z _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [h1, ← killedFwd_add d L K hd pE T ω S (Nat.zero_le m) hm_le le_rfl]
      exact killedFwd_adjoint_killedBwd d L K hd pE T ω S hm_le le_rfl hu_sup hdy_sup
    have hu_l2 : ipT d L u_mid u_mid ≤ C_dec0 * β ^ (-(d : ℝ) / 2) :=
      killedFwd_half_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb hG1 hxB
    have hv_l2 : ipT d L v_mid v_mid ≤ C_dec0 * β ^ (-(d : ℝ) / 2) :=
      killedBwd_half_l2_le d L K hd3 hC hTorNash T ω x₀ A hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb hG2 hyS hyB
    rw [hpair]
    have hcs : ipT d L u_mid v_mid ≤ (ipT d L u_mid u_mid + ipT d L v_mid v_mid) / 2 := by
      unfold ipT
      have h1 : ∀ z : Tor d L, 2 * (u_mid z * v_mid z) ≤ u_mid z * u_mid z + v_mid z * v_mid z :=
        fun z => by nlinarith [sq_nonneg (u_mid z - v_mid z)]
      have h2 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h1 z
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
      linarith
    have hβ_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have hC0_le : C_dec0 * β ^ (-(d : ℝ) / 2) ≤ C_dec * β ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) hβ_nn
    linarith
  · intro L K _ β pE T ω x₀ A hβ hA hL_ge hK hp0 hp1 hp_small hp_lb isGoodSlice
      hG1 hG2 hG3 hG4 k hk_lo hk_hi hbf x y hxS hyS hxB hyB
    have hd : 0 < d := by omega
    have hL2 : 2 ≤ L := by
      have : (2 : ℝ) ≤ (L : ℝ) := by linarith
      exact_mod_cast this
    set S := ballT d L (red L x₀) A
    have hdx_sup : ∀ z ∉ S, deltaT d L x z = 0 := fun z hz => by
      unfold deltaT; split_ifs with h; exact absurd (h ▸ hxS) hz; rfl
    have hdy_sup : ∀ z ∉ S, deltaT d L y z = 0 := fun z hz => by
      unfold deltaT; split_ifs with h; exact absurd (h ▸ hyS) hz; rfl
    have hyB_at : y ∉ blockedAt d L K hd T ω ⟨k.val * nE d L,
        Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (le_of_lt k.isLt))⟩ := by
      have hEq := blockedAt_eq_blockedSlice_of_bellFree d L K hd hL2 T ω k hbf 0 (Nat.zero_le _)
      simpa only [Nat.add_zero] using (hEq.symm ▸ hyB)
    have hβ_nn : 0 ≤ β ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    have hC4_le : C_dec4 * β ^ (-(d : ℝ) / 2) ≤ C_dec * β ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_nn
    constructor
    · -- Forward `[0, k)` split at `K / 8`:
      set m1 := (K / 8) * nE d L
      have hm1_le : m1 ≤ k.val * nE d L := Nat.mul_le_mul_right _ (by omega)
      have hmk_le : k.val * nE d L ≤ nS d L K := Nat.mul_le_mul_right _ (le_of_lt k.isLt)
      let u1 := killedFwd d L K hd pE T ω S 0 m1 (deltaT d L x)
      let v1 := killedBwd d L K hd pE T ω S m1 (k.val * nE d L) (deltaT d L y)
      have hu1_sup : ∀ z ∉ S, u1 z = 0 := fun z hz =>
        killedFwd_support d L K hd pE T ω S (Nat.zero_le _) (hm1_le.trans hmk_le) _ hz
      have hpair : killedFwd d L K hd pE T ω S 0 (k.val * nE d L) (deltaT d L x) y = ipT d L u1 v1 := by
        have h1 : killedFwd d L K hd pE T ω S 0 (k.val * nE d L) (deltaT d L x) y =
            ipT d L (killedFwd d L K hd pE T ω S 0 (k.val * nE d L) (deltaT d L x)) (deltaT d L y) := by
          unfold ipT deltaT
          rw [Finset.sum_eq_single y]; · simp
          · intro z _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [h1, ← killedFwd_add d L K hd pE T ω S (Nat.zero_le m1) hm1_le hmk_le]
        exact killedFwd_adjoint_killedBwd d L K hd pE T ω S hm1_le hmk_le hu1_sup hdy_sup
      have hu1_l2 : ipT d L u1 u1 ≤ C_dec4 * β ^ (-(d : ℝ) / 2) := by
        have h0eq : (⟨0 * nE d L, Nat.lt_succ_of_le (by simp)⟩ : Fin (nS d L K + 1)) = 0 :=
          Fin.ext (Nat.zero_mul _)
        have hxB0 : x ∉ blockedAt d L K hd T ω ⟨0 * nE d L, Nat.lt_succ_of_le (by simp)⟩ :=
          h0eq.symm ▸ hxB
        have h := killedFwd_sub_l2_le d L K hd3 hC hTorNash T ω x₀ A
          hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb (Nat.zero_le (K / 8)) (by omega) hG1 hxB0
        simpa only [u1, m1, S, Nat.zero_mul] using h
      have hG2' : (K / 16 : ℕ) ≤ ((Finset.Ico (K / 8) k.val).filter isGoodSlice).card :=
        hG2.trans (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.Ico_subset_Ico_right hk_lo)))
      have hv1_l2 : ipT d L v1 v1 ≤ C_dec4 * β ^ (-(d : ℝ) / 2) :=
        killedBwd_sub_l2_le d L K hd3 hC hTorNash T ω x₀ A
          hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb (by omega) (le_of_lt k.isLt) hG2' hyS hyB_at
      rw [hpair]
      have hcs : ipT d L u1 v1 ≤ (ipT d L u1 u1 + ipT d L v1 v1) / 2 := by
        unfold ipT
        have h1 : ∀ z : Tor d L, 2 * (u1 z * v1 z) ≤ u1 z * u1 z + v1 z * v1 z :=
          fun z => by nlinarith [sq_nonneg (u1 z - v1 z)]
        have h2 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h1 z
        rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
        linarith
      linarith
    · -- Backward `[k, K)` split at `7 * K / 8`:
      set m2 := (7 * K / 8) * nE d L
      have hkm2 : k.val * nE d L ≤ m2 := Nat.mul_le_mul_right _ (by omega)
      have hm2_le : m2 ≤ nS d L K := Nat.mul_le_mul_right _ (by omega)
      let u2 := killedFwd d L K hd pE T ω S (k.val * nE d L) m2 (deltaT d L y)
      let v2 := killedBwd d L K hd pE T ω S m2 (nS d L K) (deltaT d L x)
      have hu2_sup : ∀ z ∉ S, u2 z = 0 := fun z hz =>
        killedFwd_support d L K hd pE T ω S hkm2 hm2_le _ hz
      have hpair : killedBwd d L K hd pE T ω S (k.val * nE d L) (nS d L K) (deltaT d L x) y =
          ipT d L u2 v2 := by
        have h1 : killedBwd d L K hd pE T ω S (k.val * nE d L) (nS d L K) (deltaT d L x) y =
            ipT d L (deltaT d L y)
              (killedBwd d L K hd pE T ω S (k.val * nE d L) (nS d L K) (deltaT d L x)) := by
          unfold ipT deltaT
          rw [Finset.sum_eq_single y]; · simp
          · intro z _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [h1, ← killedFwd_adjoint_killedBwd d L K hd pE T ω S (hkm2.trans hm2_le) le_rfl hdy_sup hdx_sup,
          ← killedFwd_add d L K hd pE T ω S hkm2 hm2_le le_rfl]
        exact killedFwd_adjoint_killedBwd d L K hd pE T ω S hm2_le le_rfl hu2_sup hdx_sup
      have hG3' : (K / 16 : ℕ) ≤ ((Finset.Ico k.val (7 * K / 8)).filter isGoodSlice).card :=
        hG3.trans (Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.Ico_subset_Ico_left (le_of_lt hk_hi))))
      have hu2_l2 : ipT d L u2 u2 ≤ C_dec4 * β ^ (-(d : ℝ) / 2) :=
        killedFwd_sub_l2_le d L K hd3 hC hTorNash T ω x₀ A
          hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb (by omega) (by omega) hG3' hyB_at
      have hxB_last : x ∉ blockedAt d L K hd T ω ⟨K * nE d L, Nat.lt_succ_of_le le_rfl⟩ := by
        have hlast := blockedAt_last_eq_zero d L K hd hL2 T ω
        exact fun h => hxB (hlast ▸ h)
      have hv2_l2 : ipT d L v2 v2 ≤ C_dec4 * β ^ (-(d : ℝ) / 2) := by
        have h := killedBwd_sub_l2_le d L K hd3 hC hTorNash T ω x₀ A
          hβ hA hA0 hL_ge hK hp0 hp1 hp_small hp_lb (by omega) le_rfl hG4 hxS hxB_last
        simpa only [v2, m2, S, nS] using h
      rw [hpair]
      have hcs : ipT d L u2 v2 ≤ (ipT d L u2 u2 + ipT d L v2 v2) / 2 := by
        unfold ipT
        have h1 : ∀ z : Tor d L, 2 * (u2 z * v2 z) ≤ u2 z * u2 z + v2 z * v2 z :=
          fun z => by nlinarith [sq_nonneg (u2 z - v2 z)]
        have h2 := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => h1 z
        rw [← Finset.mul_sum, Finset.sum_add_distrib] at h2
        linarith
      linarith
  · intro L K _ β pE T ω x₀ A r hβ hr hA hL_ge hK hp0 hp1 hp_small hp_lb isGoodSlice hG m_s hm_s x y hxS hyS hxB
    have haux := killed_multilap_pointwise_aux d L K hd3 hC hTorNash T ω x₀ A r hβ hr hA hA0 hL_ge hK
      hp0 hp1 hp_small hp_lb (by convert hG) m_s hm_s x y hxS hyS hxB
    have hCm_le : C_decm * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) ≤ C_dec * ((r : ℝ) * β) ^ (-(d : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
    exact ⟨haux.1.trans hCm_le, haux.2.trans hCm_le⟩

end DiscreteNash

end TothCapstone

end
