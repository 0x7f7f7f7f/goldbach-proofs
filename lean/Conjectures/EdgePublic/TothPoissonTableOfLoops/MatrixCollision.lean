import Mathlib
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiNash
import Conjectures.EdgePublic.TothPoissonTableOfLoops.MultiHeatKernel

/-!
# Matrix Exit Bounds & First-Hit Collision Bounds (`Pkill - Psep` and `Pprod - Psep`)

Pure finite-dimensional matrix algebra & ODE bounds (zero probability spaces or stopping times):
1. `Pkill_exit_prob_le`: Exponential box-exit decay
   `1 - ∑ y, Pkill d r M t x y ≤ 4 * (r * d)² * t * exp(2t) * exp(-(M - M₀))`.
2. Non-commutative matrix telescoping identities & symmetric half-time split
   `mat_pow_two_mul_sub_le`.
3. Exact discrete step matrices `Qkill`, `QsepInt`, `QsepRW`, `Q1RW`, `Qprod` and their
   entrywise domination / translation-shift inequalities.
4. Continuous-time collision bounds (`Pkill_sub_Psep_le` and `Pprod_sub_Psep_le`):
   for `d ≥ 3, r ≥ 2`, `β ≥ 1`, and `R ≥ 8` with `x, y` both `R`-separated in `ℓ^∞`,
   both `Pkill β x y - Psep β x y` and `(∏ u, Pkill_1 β (x u) (y u)) - Psep β x y` are
   bounded by `C_{d, r} * β^(-(r * d) / 2) * R^(2 - d)` (uniformly in box size `M`).
-/

namespace TothPTL

open Classical
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- Monotonicity of finite products of nonnegative reals. -/
lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Product of reals in `[0, 1]` is `≤ 1`. -/
lemma prod_le_one_nonneg {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using prod_le_prod_nonneg hf0 hf1

/-- Injection sum comparison for nonnegative reals (avoids `DecidableEq` unfolding on subtypes). -/
lemma sum_le_sum_of_inj_nonneg {α β : Type*} {f : α ↪ β} {s : Finset α}
    {t : Finset β} {g : β → ℝ} (hsub : ∀ a ∈ s, f a ∈ t) (hnn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, g (f a) ≤ ∑ b ∈ t, g b := by
  rw [← Finset.sum_map s f g]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hb; exact hsub a ha) (fun b hb _ => hnn b hb)

/-! ## Section 1: Exponential box-exit probability bound for `Pkill` -/

lemma card_incidentEdges_le {d : ℕ} (z : Lat d) : (incidentEdges z).card ≤ 2 * d := by
  unfold incidentEdges
  calc ((Finset.univ.image (fun j : Fin d => (z, j))) ∪
        (Finset.univ.image (fun j : Fin d => (fun i => z i - if i = j then 1 else 0, j)))).card
      ≤ (Finset.univ.image (fun j : Fin d => (z, j))).card +
        (Finset.univ.image (fun j : Fin d => (fun i => z i - if i = j then 1 else 0, j))).card :=
        Finset.card_union_le _ _
    _ ≤ (Finset.univ : Finset (Fin d)).card + (Finset.univ : Finset (Fin d)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * d := by simp; omega

lemma card_activeEdges_le {d r : ℕ} (z : Xr d r) : (activeEdges z).card ≤ 2 * r * d := by
  unfold activeEdges
  calc (Finset.univ.biUnion (fun u : Fin r => incidentEdges (z.1 u))).card
      ≤ ∑ u : Fin r, (incidentEdges (z.1 u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u : Fin r, (2 * d) := Finset.sum_le_sum fun u _ => card_incidentEdges_le (z.1 u)
    _ = 2 * r * d := by simp; ring

lemma Lkill_row_sum_ge {d r M : ℕ} (z : SM d r M) :
    -((2 * r * d : ℕ) : ℝ) ≤ ∑ y : SM d r M, Lkill d r M z y := by
  have hact_sub : activeEdges (toXr z) ⊆ boxEdges d M := by
    intro e he
    obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp he
    exact touches_mem_boxEdges (inBox_toXr z u) (mem_incidentEdges_iff.mp hu)
  have hsum : (∑ y : SM d r M, Lkill d r M z y) =
      ∑ e ∈ activeEdges (toXr z), ∑ y : SM d r M, edgeMat d r M e z y := by
    unfold Lkill; simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
    refine (Finset.sum_subset hact_sub fun e _ hne => ?_).symm
    have hself : swapXr e (toXr z) = toXr z := swapXr_eq_self_of_not_mem_activeEdges hne
    unfold edgeMat
    have hin : inBox M (swapXr e (toXr z)) := hself.symm ▸ inBox_toXr z
    simp only [hin, ↓reduceDIte]
    have heq : ofXr M (swapXr e (toXr z)) hin = z := toXr_injective (by rw [toXr_ofXr, hself])
    rw [heq]; simp
  rw [hsum]
  have hcard : ((activeEdges (toXr z)).card : ℝ) ≤ ((2 * r * d : ℕ) : ℝ) := by
    exact_mod_cast card_activeEdges_le (toXr z)
  have hterm : ∀ e : Edge d, (-1 : ℝ) ≤ ∑ y : SM d r M, edgeMat d r M e z y := fun e => by
    unfold edgeMat; rw [Finset.sum_sub_distrib]
    have h2 : (∑ y : SM d r M, if z = y then (1 : ℝ) else 0) = 1 := by simp
    rw [h2]; split_ifs <;> simp
  calc -((2 * r * d : ℕ) : ℝ) ≤ -((activeEdges (toXr z)).card : ℝ) := by linarith
    _ = ∑ _e ∈ activeEdges (toXr z), (-1 : ℝ) := by simp
    _ ≤ ∑ e ∈ activeEdges (toXr z), ∑ y : SM d r M, edgeMat d r M e z y :=
        Finset.sum_le_sum fun e _ => hterm e

lemma Lkill_row_sum_eq_zero_of_interior {d r M : ℕ} {z : SM d r M}
    (hint : ∀ (u : Fin r) (i : Fin d), ((z.1 u).1 i).natAbs < M) :
    ∑ y : SM d r M, Lkill d r M z y = 0 := by
  unfold Lkill; simp only [Matrix.sum_apply]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  have hin : inBox M (swapXr e (toXr z)) := by
    intro u; rw [mem_boxLat_iff]; intro i
    have h1 : l1Dist (swapSite e ((z.1 u).1)) ((z.1 u).1) ≤ 1 := l1Dist_swapSite_le e ((z.1 u).1)
    have h2 : (swapSite e ((z.1 u).1) i - (z.1 u).1 i).natAbs ≤ 1 :=
      (Finset.single_le_sum (f := fun j => (swapSite e ((z.1 u).1) j - (z.1 u).1 j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h1
    have h3 := hint u i
    change -(M : ℤ) ≤ swapSite e ((z.1 u).1) i ∧ swapSite e ((z.1 u).1) i ≤ (M : ℤ)
    omega
  unfold edgeMat
  rw [Finset.sum_sub_distrib]
  simp [hin]

/-- **Exponential box-exit decay for `Pkill`**:
if `x` stays inside `[-M₀, M₀]^d`, then the exit probability from `[-M, M]^d` by time `t ≥ 0`
is at most `4 * (r * d)² * t * exp(2t) * exp(-(M - M₀))`. -/
theorem Pkill_exit_prob_le {d r M M₀ : ℕ} (x : SM d r M)
    (hx : ∀ (u : Fin r) (i : Fin d), ((x.1 u).1 i).natAbs ≤ M₀)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - ∑ y : SM d r M, Pkill d r M t x y ≤
      4 * ((r * d : ℕ) : ℝ) ^ 2 * t * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
  let g : ℝ → ℝ := fun u => ∑ y : SM d r M, Pkill d r M u x y
  have hg_deriv : ∀ u : ℝ, HasDerivAt g (∑ z : SM d r M, Pkill d r M u x z * ∑ y : SM d r M, Lkill d r M z y) u := fun u => by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ => hasDerivAt_matSemigroup_apply (Lkill d r M) u x y
    have hswap : (∑ y : SM d r M, (Pkill d r M u * Lkill d r M) x y) =
        ∑ z : SM d r M, Pkill d r M u x z * ∑ y : SM d r M, Lkill d r M z y := by
      simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
    exact h1.congr_deriv (by simpa [Pkill] using hswap)
  have hg0 : g 0 = 1 := by
    simp only [g, Pkill, matSemigroup_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single x (fun y _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ x) h)]
    simp
  by_cases ht0 : t = 0
  · subst ht0; rw [show ∑ y, Pkill d r M 0 x y = g 0 from rfl, hg0]; simp
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope g
    (fun u => ∑ z : SM d r M, Pkill d r M u x z * ∑ y : SM d r M, Lkill d r M z y) ht_pos
    (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
    (fun u _ => hg_deriv u)
  have hdiff : 1 - g t = t * (-(∑ z : SM d r M, Pkill d r M c x z * ∑ y : SM d r M, Lkill d r M z y)) := by
    rw [← hg0]
    rw [sub_zero] at hmv
    have h1 := (eq_div_iff ht_pos.ne').mp hmv
    linarith
  have hc0 : 0 ≤ c := hc.1.le
  have hct : c ≤ t := hc.2.le
  have hbd_deriv : -(∑ z : SM d r M, Pkill d r M c x z * ∑ y : SM d r M, Lkill d r M z y) ≤
      4 * ((r * d : ℕ) : ℝ) ^ 2 * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
    have h1 : -(∑ z : SM d r M, Pkill d r M c x z * ∑ y : SM d r M, Lkill d r M z y) =
        ∑ z : SM d r M, Pkill d r M c x z * (-(∑ y : SM d r M, Lkill d r M z y)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    have hpt : ∀ z : SM d r M,
        Pkill d r M c x z * (-(∑ y : SM d r M, Lkill d r M z y)) ≤
          ((2 * r * d : ℕ) : ℝ) * ∑ u₀ : Fin r, ∑ i₀ : Fin d,
            ((if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) +
             (if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0)) := by
      intro z
      have hpnn : 0 ≤ Pkill d r M c x z := matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) hc0 x z
      by_cases hint : ∀ (u₀ : Fin r) (i₀ : Fin d), ((z.1 u₀).1 i₀).natAbs < M
      · rw [Lkill_row_sum_eq_zero_of_interior hint, neg_zero, mul_zero]
        refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
        apply add_nonneg <;> split_ifs <;> linarith
      · push Not at hint
        obtain ⟨u₀, i₀, hge⟩ := hint
        have hbox := (mem_boxLat_iff.mp (z.1 u₀).2) i₀
        have heq_bd : (z.1 u₀).1 i₀ = (M : ℤ) ∨ (z.1 u₀).1 i₀ = -(M : ℤ) := by omega
        have hinner : Pkill d r M c x z ≤
            ∑ u : Fin r, ∑ i : Fin d,
              ((if (z.1 u).1 i = (M : ℤ) then Pkill d r M c x z else 0) +
               (if (z.1 u).1 i = -(M : ℤ) then Pkill d r M c x z else 0)) := by
          have hterm_ge : Pkill d r M c x z ≤
              (if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) +
              (if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0) := by
            rcases heq_bd with h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;> linarith
          refine hterm_ge.trans (le_trans
            (Finset.single_le_sum (f := fun i : Fin d =>
              (if (z.1 u₀).1 i = (M : ℤ) then Pkill d r M c x z else 0) +
              (if (z.1 u₀).1 i = -(M : ℤ) then Pkill d r M c x z else 0))
              (fun _ _ => by apply add_nonneg <;> split_ifs <;> linarith) (Finset.mem_univ i₀))
            (Finset.single_le_sum (f := fun u : Fin r => ∑ i : Fin d,
              ((if (z.1 u).1 i = (M : ℤ) then Pkill d r M c x z else 0) +
               (if (z.1 u).1 i = -(M : ℤ) then Pkill d r M c x z else 0)))
              (fun _ _ => Finset.sum_nonneg fun _ _ => by apply add_nonneg <;> split_ifs <;> linarith)
              (Finset.mem_univ u₀)))
        have hrow_bd : -(∑ y : SM d r M, Lkill d r M z y) ≤ ((2 * r * d : ℕ) : ℝ) := by
          linarith [Lkill_row_sum_ge z]
        calc Pkill d r M c x z * (-(∑ y : SM d r M, Lkill d r M z y))
            ≤ Pkill d r M c x z * ((2 * r * d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hrow_bd hpnn
          _ = ((2 * r * d : ℕ) : ℝ) * Pkill d r M c x z := mul_comm _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
    have hcoord_bd : ∀ (u₀ : Fin r) (i₀ : Fin d),
        (∑ z : SM d r M, ((if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) +
            (if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0))) ≤
          2 * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
      intro u₀ i₀
      have hrate : (Real.exp 1 + Real.exp (-1) - 2) * c ≤ 2 * t := by
        have h2 := exp_add_exp_neg_sub_two_le (by norm_num : (0 : ℝ) ≤ 1) le_rfl
        have hnn : 0 ≤ Real.exp 1 + Real.exp (-1) - 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have := Real.add_one_le_exp (-1 : ℝ)
          linarith
        nlinarith
      have hpos_bd : (∑ z : SM d r M, if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) ≤
          Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
        have hmul : Real.exp ((M : ℝ) - (M₀ : ℝ)) *
            (∑ z : SM d r M, if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) ≤
            Real.exp (2 * t) := by
          rw [Finset.mul_sum]
          calc ∑ z : SM d r M, Real.exp ((M : ℝ) - (M₀ : ℝ)) *
                (if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0)
              ≤ ∑ z : SM d r M, Pkill d r M c x z *
                  Real.exp (1 * 1 * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ)) := by
                refine Finset.sum_le_sum fun z _ => ?_
                have hpnn : 0 ≤ Pkill d r M c x z := matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) hc0 x z
                split_ifs with hz
                · rw [mul_comm]
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpnn
                  have hxi := hx u₀ i₀
                  have hle : (M : ℤ) - (M₀ : ℤ) ≤ (z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ := by omega
                  have hle' : (M : ℝ) - (M₀ : ℝ) ≤ (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ) := by
                    exact_mod_cast hle
                  linarith
                · rw [mul_zero]; exact mul_nonneg hpnn (Real.exp_nonneg _)
            _ ≤ Real.exp ((Real.exp 1 + Real.exp (-1) - 2) * c) :=
                Pkill_exp_tilt_bound x u₀ i₀ (Or.inl rfl) hc0
            _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr hrate
        calc _ = Real.exp (-((M : ℝ) - (M₀ : ℝ))) *
              (Real.exp ((M : ℝ) - (M₀ : ℝ)) *
                ∑ z : SM d r M, if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-((M : ℝ) - (M₀ : ℝ))) * Real.exp (2 * t) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
          _ = _ := mul_comm _ _
      have hneg_bd : (∑ z : SM d r M, if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0) ≤
          Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
        have hmul : Real.exp ((M : ℝ) - (M₀ : ℝ)) *
            (∑ z : SM d r M, if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0) ≤
            Real.exp (2 * t) := by
          rw [Finset.mul_sum]
          calc ∑ z : SM d r M, Real.exp ((M : ℝ) - (M₀ : ℝ)) *
                (if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0)
              ≤ ∑ z : SM d r M, Pkill d r M c x z *
                  Real.exp (1 * (-1) * (((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ)) := by
                refine Finset.sum_le_sum fun z _ => ?_
                have hpnn : 0 ≤ Pkill d r M c x z := matSemigroup_nonneg (fun _ _ => Lkill_off_nonneg d r M) hc0 x z
                split_ifs with hz
                · rw [mul_comm]
                  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hpnn
                  have hxi := hx u₀ i₀
                  have hle : (M : ℤ) - (M₀ : ℤ) ≤ -((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀) := by omega
                  have hle' : (M : ℝ) - (M₀ : ℝ) ≤ -(((z.1 u₀).1 i₀ - (x.1 u₀).1 i₀ : ℤ) : ℝ) := by
                    exact_mod_cast hle
                  linarith
                · rw [mul_zero]; exact mul_nonneg hpnn (Real.exp_nonneg _)
            _ ≤ Real.exp ((Real.exp 1 + Real.exp (-1) - 2) * c) :=
                Pkill_exp_tilt_bound x u₀ i₀ (Or.inr rfl) hc0
            _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr hrate
        calc _ = Real.exp (-((M : ℝ) - (M₀ : ℝ))) *
              (Real.exp ((M : ℝ) - (M₀ : ℝ)) *
                ∑ z : SM d r M, if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-((M : ℝ) - (M₀ : ℝ))) * Real.exp (2 * t) :=
              mul_le_mul_of_nonneg_left hmul (Real.exp_nonneg _)
          _ = _ := mul_comm _ _
      rw [Finset.sum_add_distrib]; linarith
    calc ∑ z : SM d r M, Pkill d r M c x z * (-(∑ y : SM d r M, Lkill d r M z y))
        ≤ ∑ z : SM d r M, ((2 * r * d : ℕ) : ℝ) * ∑ u₀ : Fin r, ∑ i₀ : Fin d,
            ((if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) +
             (if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0)) :=
          Finset.sum_le_sum fun z _ => hpt z
      _ = ((2 * r * d : ℕ) : ℝ) * ∑ u₀ : Fin r, ∑ i₀ : Fin d, ∑ z : SM d r M,
            ((if (z.1 u₀).1 i₀ = (M : ℤ) then Pkill d r M c x z else 0) +
             (if (z.1 u₀).1 i₀ = -(M : ℤ) then Pkill d r M c x z else 0)) := by
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u₀ _ => Finset.sum_comm
      _ ≤ ((2 * r * d : ℕ) : ℝ) * ∑ _u₀ : Fin r, ∑ _i₀ : Fin d,
            (2 * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u₀ _ => Finset.sum_le_sum fun i₀ _ => hcoord_bd u₀ i₀)
            (Nat.cast_nonneg _)
      _ = 4 * ((r * d : ℕ) : ℝ) ^ 2 * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by
          simp; push_cast; ring
  change 1 - g t ≤ _
  rw [hdiff]
  calc t * (-(∑ z : SM d r M, Pkill d r M c x z * ∑ y : SM d r M, Lkill d r M z y))
      ≤ t * (4 * ((r * d : ℕ) : ℝ) ^ 2 * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ)))) :=
        mul_le_mul_of_nonneg_left hbd_deriv ht
    _ = 4 * ((r * d : ℕ) : ℝ) ^ 2 * t * Real.exp (2 * t) * Real.exp (-((M : ℝ) - (M₀ : ℝ))) := by ring

/-! ## Section 2: Non-commutative matrix telescoping & symmetric half-time split -/

lemma pow_sub_pow_eq_sum_left {R : Type*} [Ring R] (A B : R) :
    ∀ n : ℕ, A ^ n - B ^ n = ∑ j ∈ Finset.range n, B ^ j * (A - B) * A ^ (n - 1 - j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift : (∑ j ∈ Finset.range n, B ^ (j + 1) * (A - B) * A ^ (n - (j + 1))) =
        B * ∑ j ∈ Finset.range n, B ^ j * (A - B) * A ^ (n - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', mul_assoc, mul_assoc, mul_assoc, show n - (j + 1) = n - 1 - j by omega]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    rw [hshift, ← ih, pow_succ', pow_succ', sub_mul, mul_sub]
    abel

lemma pow_sub_pow_eq_sum_right {R : Type*} [Ring R] (A B : R) :
    ∀ n : ℕ, A ^ n - B ^ n = ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * (A - B) * B ^ j := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift : (∑ j ∈ Finset.range n, A ^ (n - (j + 1)) * (A - B) * B ^ (j + 1)) =
        (∑ j ∈ Finset.range n, A ^ (n - 1 - j) * (A - B) * B ^ j) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ, ← mul_assoc, show n - (j + 1) = n - 1 - j by omega]
    simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one]
    rw [hshift, ← ih, pow_succ, pow_succ, mul_sub, sub_mul]
    abel

lemma mat_pow_symm {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hSymm : ∀ x y, A x y = A y x) : ∀ n x y, (A ^ n) x y = (A ^ n) y x := by
  intro n
  induction n with
  | zero => intro x y; simp [Matrix.one_apply, eq_comm]
  | succ n ih =>
    intro x y
    conv_lhs => rw [pow_succ]
    conv_rhs => rw [pow_succ']
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [ih x z, hSymm z y, mul_comm]

lemma mat_pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ x y, 0 ≤ A x y) : ∀ n x y, 0 ≤ (A ^ n) x y := by
  intro n
  induction n with
  | zero => intro x y; simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ n ih =>
    intro x y; rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hA z y)

lemma mat_pow_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hB : ∀ x y, 0 ≤ B x y) (hle : ∀ x y, B x y ≤ A x y) :
    ∀ n x y, (B ^ n) x y ≤ (A ^ n) x y := by
  intro n
  induction n with
  | zero => intro x y; simp
  | succ n ih =>
    intro x y; rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_le_sum fun z _ =>
      mul_le_mul (ih x z) (hle z y) (hB z y) (mat_pow_nonneg (fun a b => (hB a b).trans (hle a b)) n x z)

theorem mat_pow_two_mul_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}
    (hAsymm : ∀ x y, A x y = A y x) (hBsymm : ∀ x y, B x y = B y x)
    (hBnn : ∀ x y, 0 ≤ B x y) (hle : ∀ x y, B x y ≤ A x y) (K₀ : ℕ) (x y : ι) :
    (A ^ (2 * K₀) - B ^ (2 * K₀)) x y ≤
      (∑ j ∈ Finset.range K₀, (B ^ j * (A - B) * A ^ (2 * K₀ - 1 - j)) x y) +
      (∑ j ∈ Finset.range K₀, (B ^ j * (A - B) * A ^ (2 * K₀ - 1 - j)) y x) := by
  have hAnn : ∀ a b, 0 ≤ A a b := fun a b => (hBnn a b).trans (hle a b)
  have hDnn : ∀ a b, 0 ≤ (A - B) a b := fun a b => sub_nonneg.mpr (hle a b)
  have hsplit : A ^ (2 * K₀) - B ^ (2 * K₀) =
      (A ^ K₀ - B ^ K₀) * A ^ K₀ + B ^ K₀ * (A ^ K₀ - B ^ K₀) := by
    rw [show 2 * K₀ = K₀ + K₀ by omega, pow_add, pow_add, sub_mul, mul_sub]
    abel
  have hleft : (A ^ K₀ - B ^ K₀) * A ^ K₀ =
      ∑ j ∈ Finset.range K₀, B ^ j * (A - B) * A ^ (2 * K₀ - 1 - j) := by
    rw [pow_sub_pow_eq_sum_left A B K₀, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < K₀ := Finset.mem_range.mp hj
    rw [mul_assoc, ← pow_add]
    congr 2; omega
  have hright_eq : B ^ K₀ * (A ^ K₀ - B ^ K₀) =
      ∑ j ∈ Finset.range K₀, B ^ K₀ * (A ^ (K₀ - 1 - j) * (A - B) * B ^ j) := by
    rw [pow_sub_pow_eq_sum_right A B K₀, Finset.mul_sum]
  have hright_le : (B ^ K₀ * (A ^ K₀ - B ^ K₀)) x y ≤
      ∑ j ∈ Finset.range K₀, (B ^ j * (A - B) * A ^ (2 * K₀ - 1 - j)) y x := by
    rw [hright_eq, Matrix.sum_apply]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' : j < K₀ := Finset.mem_range.mp hj
    have hMnn : ∀ a b, 0 ≤ (A ^ (K₀ - 1 - j) * (A - B) * B ^ j) a b := fun a b => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ => mul_nonneg
        (Finset.sum_nonneg fun z _ => mul_nonneg (mat_pow_nonneg hAnn _ a z) (hDnn z w))
        (mat_pow_nonneg hBnn _ w b)
    have h1 : (B ^ K₀ * (A ^ (K₀ - 1 - j) * (A - B) * B ^ j)) x y ≤
        (A ^ K₀ * (A ^ (K₀ - 1 - j) * (A - B) * B ^ j)) x y := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_le_sum fun z _ =>
        mul_le_mul_of_nonneg_right (mat_pow_le_of_le hBnn hle K₀ x z) (hMnn z y)
    have h2 : A ^ K₀ * (A ^ (K₀ - 1 - j) * (A - B) * B ^ j) =
        A ^ (2 * K₀ - 1 - j) * (A - B) * B ^ j := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add]
      congr 3; omega
    have hsym : (A ^ (2 * K₀ - 1 - j) * (A - B) * B ^ j) x y =
        (B ^ j * (A - B) * A ^ (2 * K₀ - 1 - j)) y x := by
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
      rw [mat_pow_symm hAsymm (2 * K₀ - 1 - j) x w, mat_pow_symm hBsymm j z y]
      have hDsymm : (A - B) w z = (A - B) z w := by
        simp only [Matrix.sub_apply, hAsymm w z, hBsymm w z]
      rw [hDsymm]; ring
    rw [h2, hsym] at h1
    exact h1
  rw [hsplit, Matrix.add_apply, hleft, Matrix.sum_apply]
  linarith

/-! ## Section 3: Discrete step matrices `Qkill`, `QsepInt`, `QsepRW`, `Q1RW`, `Qprod` -/

def Qkill (d r M : ℕ) (h : ℝ) : Matrix (SM d r M) (SM d r M) ℝ :=
  Real.exp (-(((boxEdges d M).card : ℝ) * h)) •
    ((1 + ((boxEdges d M).card : ℝ) * h) • (1 : Matrix (SM d r M) (SM d r M) ℝ) + h • Lkill d r M)

def QsepInt (d r M : ℕ) (h : ℝ) : Matrix (Ssep d r M) (Ssep d r M) ℝ :=
  Real.exp (-(((boxEdges d M).card : ℝ) * h)) •
    ((1 + ((boxEdges d M).card : ℝ) * h) • (1 : Matrix (Ssep d r M) (Ssep d r M) ℝ) + h • Lsep d r M)

def QsepRW (d r M : ℕ) (h : ℝ) : Matrix (Ssep d r M) (Ssep d r M) ℝ :=
  Real.exp (-(((2 * r * d : ℕ) : ℝ) * h)) •
    ((1 + ((2 * r * d : ℕ) : ℝ) * h) • (1 : Matrix (Ssep d r M) (Ssep d r M) ℝ) + h • Lsep d r M)

def Q1RW (d M : ℕ) (h : ℝ) : Matrix (SM d 1 M) (SM d 1 M) ℝ :=
  Real.exp (-(((2 * d : ℕ) : ℝ) * h)) •
    ((1 + ((2 * d : ℕ) : ℝ) * h) • (1 : Matrix (SM d 1 M) (SM d 1 M) ℝ) + h • Lkill d 1 M)

abbrev SProd (d r M : ℕ) := Fin r → SM d 1 M

def toProd {d r M : ℕ} (x : SM d r M) : SProd d r M :=
  fun u => ⟨fun _ => x.1 u, fun a b _ => Subsingleton.elim a b⟩

lemma toProd_injective {d r M : ℕ} : Function.Injective (@toProd d r M) := by
  intro x y h
  apply Subtype.ext; funext u
  exact congrFun (congrArg Subtype.val (congrFun h u)) 0

def Qprod (d r M : ℕ) (h : ℝ) : Matrix (SProd d r M) (SProd d r M) ℝ :=
  fun x y => ∏ u : Fin r, Q1RW d M h (x u) (y u)

lemma Qprod_pow (d r M : ℕ) (h : ℝ) :
    ∀ k (x y : SProd d r M), (Qprod d r M h ^ k) x y = ∏ u : Fin r, (Q1RW d M h ^ k) (x u) (y u) := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ u : Fin r, x u ≠ y u := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      obtain ⟨u, hu⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])).symm
  | succ k ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Qprod, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (u : Fin r) (z : SM d 1 M) => (Q1RW d M h ^ k) (x u) z * Q1RW d M h z (y u))]
    exact Finset.prod_congr rfl fun u _ => by rw [pow_succ, Matrix.mul_apply]

lemma Lkill_one_diag (d M : ℕ) (x : SM d 1 M) :
    Lkill d 1 M x x = -((2 * d : ℕ) : ℝ) := by
  have h1 : (Lkill d 1 M x x) = ∑ _e ∈ incidentEdges ((toXr x).1 0), (-1 : ℝ) := by
    have hsub : incidentEdges ((toXr x).1 0) ⊆ boxEdges d M := fun e he =>
      touches_mem_boxEdges (inBox_toXr x 0) (mem_incidentEdges_iff.mp he)
    unfold Lkill; simp only [Matrix.sum_apply]
    rw [← Finset.sum_subset hsub fun e _ hne => by
      have hself : swapXr e (toXr x) = toXr x := by
        apply swapXr_eq_self_of_not_touches; intro u ht
        rw [Subsingleton.elim u 0] at ht
        exact hne (mem_incidentEdges_iff.mpr ht)
      unfold edgeMat
      have hin : inBox M (swapXr e (toXr x)) := hself.symm ▸ inBox_toXr x
      simp only [hin, ↓reduceDIte]
      have heq : ofXr M (swapXr e (toXr x)) hin = x := toXr_injective (by rw [toXr_ofXr, hself])
      simp [heq]]
    refine Finset.sum_congr rfl fun e he => ?_
    unfold edgeMat
    have hne : swapXr e (toXr x) ≠ toXr x := by
      intro heq
      have h0 := congrFun (congrArg Subtype.val heq) 0
      change swapSite e ((toXr x).1 0) = (toXr x).1 0 at h0
      rcases mem_incidentEdges_iff.mp he with h1 | h2
      · rw [h1, swapSite, Equiv.swap_apply_left] at h0; exact edgeTip_ne e h0
      · rw [h2, swapSite, Equiv.swap_apply_right] at h0; exact edgeTip_ne e h0.symm
    simp only [↓reduceIte]
    split_ifs with hin heq
    · exfalso; exact hne (by have h := congrArg toXr heq; rwa [toXr_ofXr] at h)
    · ring
    · ring
  rw [h1]
  have hcard : (incidentEdges ((toXr x).1 0)).card = 2 * d := by
    unfold incidentEdges
    rw [Finset.card_union_of_disjoint (by
      rw [Finset.disjoint_left]; intro e h1 h2
      obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j2, _, heq⟩ := Finset.mem_image.mp h2
      have hj : j2 = j1 := congrArg Prod.snd heq
      subst hj
      have hf := congrFun (congrArg Prod.fst heq) j2
      simp at hf)]
    have hinj1 : Function.Injective (fun j : Fin d => ((toXr x).1 0, j)) := fun _ _ h => congrArg Prod.snd h
    have hinj2 : Function.Injective (fun j : Fin d => (fun i => (toXr x).1 0 i - if i = j then 1 else 0, j)) :=
      fun _ _ h => congrArg Prod.snd h
    rw [Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2]
    simp; omega
  rw [Finset.sum_const, hcard]; simp

lemma Q1RW_apply (d M : ℕ) (h : ℝ) (x y : SM d 1 M) :
    Q1RW d M h x y =
      if x = y then Real.exp (-(((2 * d : ℕ) : ℝ) * h))
      else if l1Dist ((toXr x).1 0) ((toXr y).1 0) = 1 then Real.exp (-(((2 * d : ℕ) : ℝ) * h)) * h
      else 0 := by
  unfold Q1RW
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, Lkill_one_diag]
    ring
  · simp only [hxy, ↓reduceIte, Matrix.one_apply_ne hxy, mul_zero, zero_add]
    have hL : Lkill d 1 M x y = if l1Dist ((toXr x).1 0) ((toXr y).1 0) = 1 then 1 else 0 := by
      unfold Lkill; simp only [Matrix.sum_apply]
      by_cases hdist : l1Dist ((toXr x).1 0) ((toXr y).1 0) = 1
      · simp only [hdist, ↓reduceIte]
        have hex : ∃ i : Fin d, ((toXr x).1 0 i - (toXr y).1 0 i).natAbs = 1 ∧
            ∀ j ≠ i, (toXr x).1 0 j = (toXr y).1 0 j := by
          have hne0 : ∃ i : Fin d, ((toXr x).1 0 i - (toXr y).1 0 i).natAbs ≠ 0 := by
            by_contra hall; push Not at hall
            have : l1Dist ((toXr x).1 0) ((toXr y).1 0) = 0 := Finset.sum_eq_zero fun j _ => hall j
            omega
          obtain ⟨i, hi⟩ := hne0
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun j => ((toXr x).1 0 j - (toXr y).1 0 j).natAbs) (Finset.mem_univ i)
          change ((toXr x).1 0 i - (toXr y).1 0 i).natAbs + _ = l1Dist ((toXr x).1 0) ((toXr y).1 0) at hsplit
          rw [hdist] at hsplit
          have hi1 : ((toXr x).1 0 i - (toXr y).1 0 i).natAbs = 1 := by omega
          have hrest0 : ∑ j ∈ Finset.univ.erase i, ((toXr x).1 0 j - (toXr y).1 0 j).natAbs = 0 := by omega
          refine ⟨i, hi1, fun j hj => ?_⟩
          have hj0 := (Finset.sum_eq_zero_iff.mp hrest0) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          omega
        obtain ⟨i, hi1, hother⟩ := hex
        let dir : Fin d × Bool := (i, decide ((toXr x).1 0 i < (toXr y).1 0 i))
        let e₀ : Edge d := edgeOfDir ((toXr x).1 0) dir
        have hmem_e₀ : e₀ ∈ boxEdges d M := touches_mem_boxEdges (inBox_toXr x 0) (edgeOfDir_touches _ _)
        have hsw_e₀ : swapXr e₀ (toXr x) = toXr y := by
          ext u j; rw [Subsingleton.elim u 0]
          change swapSite e₀ ((toXr x).1 0) j = (toXr y).1 0 j
          rw [swapSite_edgeOfDir]
          by_cases hj : j = i
          · subst hj; dsimp only [dir]; simp only [↓reduceIte, decide_eq_true_eq]; split_ifs <;> omega
          · simp only [dir, hj, ↓reduceIte, add_zero]; exact hother j hj
        rw [Finset.sum_eq_single e₀ (fun e _ hene => ?_) (fun h => absurd hmem_e₀ h)]
        · unfold edgeMat
          have hin : inBox M (swapXr e₀ (toXr x)) := hsw_e₀.symm ▸ inBox_toXr y
          have heq : ofXr M (swapXr e₀ (toXr x)) hin = y := toXr_injective (by rw [toXr_ofXr, hsw_e₀])
          simp [hin, heq, hxy]
        · unfold edgeMat; simp only [hxy, ↓reduceIte, sub_zero]
          split_ifs with hin heq
          · exfalso; apply hene
            have hsw : swapSite e ((toXr x).1 0) = (toXr y).1 0 :=
              congrFun (congrArg Subtype.val (toXr_ofXr M _ hin ▸ congrArg toXr heq)) 0
            have hxy0 : (toXr x).1 0 ≠ (toXr y).1 0 := fun h =>
              hxy (toXr_injective (by ext u j; rw [Subsingleton.elim u 0]; exact congrFun h j))
            have hte : edgeTouches e ((toXr x).1 0) := by
              by_contra hnt; rw [swapSite_apply_of_not_touches hnt] at hsw; exact hxy0 hsw
            rcases hte with h1 | h2
            · have htip : edgeTip e = (toXr y).1 0 := by rw [← hsw, h1, swapSite, Equiv.swap_apply_left]
              have he2 : e.2 = i := by
                by_contra hne2
                have htip' := congrFun htip e.2; simp [edgeTip] at htip'
                have h1' := congrFun h1 e.2
                have hoth := hother e.2 hne2
                omega
              have hlt : (toXr x).1 0 i < (toXr y).1 0 i := by
                have htip' := congrFun htip i; simp [edgeTip, he2] at htip'
                have h1' := congrFun h1 i; omega
              exact Prod.ext (by simp [e₀, edgeOfDir, dir, hlt, h1.symm]) (by simp [e₀, edgeOfDir, dir, hlt, he2])
            · have he1 : e.1 = (toXr y).1 0 := by rw [← hsw, h2, swapSite, Equiv.swap_apply_right]
              have he2 : e.2 = i := by
                by_contra hne2
                have h2' := congrFun h2 e.2; simp [edgeTip] at h2'
                have he1' := congrFun he1 e.2
                have hoth := hother e.2 hne2
                omega
              have hgt : ¬ (toXr x).1 0 i < (toXr y).1 0 i := by
                have h2' := congrFun h2 i; simp [edgeTip, he2] at h2'
                have he1' := congrFun he1 i; omega
              refine Prod.ext ?_ (by simp [e₀, edgeOfDir, dir, hgt, he2])
              funext j; simp only [e₀, edgeOfDir, dir, hgt, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
              have h2' := congrFun h2 j; simp only [edgeTip, he2] at h2'; split_ifs at h2' ⊢ <;> omega
          · rfl
          · rfl
      · simp only [hdist, ↓reduceIte]
        refine Finset.sum_eq_zero fun e _ => ?_
        unfold edgeMat; simp only [hxy, ↓reduceIte, sub_zero]
        split_ifs with hin heq
        · exfalso
          have hsw : swapSite e ((toXr x).1 0) = (toXr y).1 0 :=
            congrFun (congrArg Subtype.val (toXr_ofXr M _ hin ▸ congrArg toXr heq)) 0
          have hle1 : l1Dist ((toXr y).1 0) ((toXr x).1 0) ≤ 1 := hsw ▸ l1Dist_swapSite_le e ((toXr x).1 0)
          rw [l1Dist_comm] at hle1
          have hne0 : l1Dist ((toXr x).1 0) ((toXr y).1 0) ≠ 0 := fun h0 =>
            hxy (toXr_injective (by ext u j; rw [Subsingleton.elim u 0]; exact congrFun (l1Dist_eq_zero_iff.mp h0) j))
          omega
        · rfl
        · rfl
    rw [hL]; split_ifs <;> ring

lemma Q1RW_nonneg (d M : ℕ) {h : ℝ} (hh : 0 ≤ h) (x y : SM d 1 M) : 0 ≤ Q1RW d M h x y := by
  rw [Q1RW_apply]; split_ifs <;> positivity

lemma Q1RW_symm (d M : ℕ) (h : ℝ) (x y : SM d 1 M) : Q1RW d M h x y = Q1RW d M h y x := by
  rw [Q1RW_apply, Q1RW_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy, l1Dist_comm]

lemma Q1RW_row_sum_le_one (d M : ℕ) {h : ℝ} (hh : 0 ≤ h) (x : SM d 1 M) :
    ∑ y : SM d 1 M, Q1RW d M h x y ≤ 1 := by
  have h1 := (discrete_step_pow_error (L := Lkill d 1 M) (fun _ _ => Lkill_off_nonneg d 1 M)
    (Lkill_row_sum_nonpos d 1 M) (N := ((2 * d : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (fun z => by rw [Lkill_one_diag]; ring_nf; exact le_rfl)).2.1 h hh
  have hle : ∑ y : SM d 1 M, ‖Q1RW d M h x y‖ ≤ ‖Q1RW d M h‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hsup : (∑ y : SM d 1 M, ‖Q1RW d M h x y‖₊ : NNReal) ≤
        (Finset.univ : Finset (SM d 1 M)).sup (fun a => ∑ y, ‖Q1RW d M h a y‖₊) :=
      Finset.le_sup (f := fun a : SM d 1 M => (∑ y : SM d 1 M, ‖Q1RW d M h a y‖₊ : NNReal)) (Finset.mem_univ x)
    have hsup' : ((∑ y : SM d 1 M, ‖Q1RW d M h x y‖₊ : NNReal) : ℝ) ≤
        (((Finset.univ : Finset (SM d 1 M)).sup (fun a => ∑ y, ‖Q1RW d M h a y‖₊) : NNReal) : ℝ) := by
      exact_mod_cast hsup
    simpa [NNReal.coe_sum] using hsup'
  have heq : ∑ y : SM d 1 M, Q1RW d M h x y = ∑ y : SM d 1 M, ‖Q1RW d M h x y‖ :=
    Finset.sum_congr rfl fun y _ => (abs_of_nonneg (Q1RW_nonneg d M hh x y)).symm
  rw [heq]; exact hle.trans h1

lemma Q1RW_off_sum_le (d M : ℕ) {h : ℝ} (hh : 0 ≤ h) (x : SM d 1 M) :
    ∑ y ∈ Finset.univ.erase x, Q1RW d M h x y ≤ ((2 * d : ℕ) : ℝ) * h := by
  have h1 : Q1RW d M h x x = Real.exp (-(((2 * d : ℕ) : ℝ) * h)) := by rw [Q1RW_apply]; simp
  have hsum : Q1RW d M h x x + ∑ y ∈ Finset.univ.erase x, Q1RW d M h x y ≤ 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun y => Q1RW d M h x y) (Finset.mem_univ x)]
    exact Q1RW_row_sum_le_one d M hh x
  have hexp := abs_exp_neg_sub_one_le (show 0 ≤ ((2 * d : ℕ) : ℝ) * h by positivity)
  rw [abs_le] at hexp
  linarith

def shiftSM1 {d M : ℕ} (δ : Lat d) (hδ : l1Dist δ 0 ≤ 2) (x : SM d 1 M) : SM d 1 (M + 2) :=
  ⟨fun u => ⟨fun i => (x.1 u).1 i - δ i, by
    rw [mem_boxLat_iff]; intro i
    have hx := (mem_boxLat_iff.mp (x.1 u).2) i
    have hdi : (δ i - 0).natAbs ≤ 2 :=
      (Finset.single_le_sum (f := fun j => (δ j - (0 : Lat d) j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hδ
    omega⟩, fun a b _ => Subsingleton.elim a b⟩

lemma Q1RW_shift_le {d M : ℕ} (δ : Lat d) (hδ : l1Dist δ 0 ≤ 2) {h : ℝ} (hh : 0 ≤ h)
    (x y : SM d 1 M) :
    Q1RW d M h x y ≤ Q1RW d (M + 2) h (shiftSM1 δ hδ x) (shiftSM1 δ hδ y) := by
  rw [Q1RW_apply, Q1RW_apply]
  have heq_iff : shiftSM1 δ hδ x = shiftSM1 δ hδ y ↔ x = y := by
    constructor <;> intro h'
    · apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
      have := congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val h') 0)) i
      dsimp only [shiftSM1] at this; change (x.1 0).1 i = (y.1 0).1 i; omega
    · rw [h']
  have hdist : l1Dist ((toXr (shiftSM1 δ hδ x)).1 0) ((toXr (shiftSM1 δ hδ y)).1 0) =
      l1Dist ((toXr x).1 0) ((toXr y).1 0) := by
    unfold l1Dist; refine Finset.sum_congr rfl fun i _ => ?_
    change ((x.1 0).1 i - δ i - ((y.1 0).1 i - δ i)).natAbs = ((x.1 0).1 i - (y.1 0).1 i).natAbs
    congr 1; ring
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne' : shiftSM1 δ hδ x ≠ shiftSM1 δ hδ y := fun h' => hxy (heq_iff.mp h')
    simp [hxy, hne', hdist]

lemma Q1RW_pow_shift_le {d M : ℕ} (δ : Lat d) (hδ : l1Dist δ 0 ≤ 2) {h : ℝ} (hh : 0 ≤ h) :
    ∀ k (x y : SM d 1 M),
      (Q1RW d M h ^ k) x y ≤ (Q1RW d (M + 2) h ^ k) (shiftSM1 δ hδ x) (shiftSM1 δ hδ y) := by
  intro k
  induction k with
  | zero =>
    intro x y
    simp only [pow_zero, Matrix.one_apply]
    have heq_iff : shiftSM1 δ hδ x = shiftSM1 δ hδ y ↔ x = y := by
      constructor <;> intro h'
      · apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
        have := congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val h') 0)) i
        dsimp only [shiftSM1] at this; change (x.1 0).1 i = (y.1 0).1 i; omega
      · rw [h']
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne' : shiftSM1 δ hδ x ≠ shiftSM1 δ hδ y := fun h' => hxy (heq_iff.mp h')
      simp [hxy, hne']
  | succ k ih =>
    intro x y
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hinj : Function.Injective (@shiftSM1 d M δ hδ) := fun a b h' => by
      apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
      have := congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val h') 0)) i
      dsimp only [shiftSM1] at this; change (a.1 0).1 i = (b.1 0).1 i; omega
    let emb : SM d 1 M ↪ SM d 1 (M + 2) := ⟨shiftSM1 δ hδ, hinj⟩
    calc ∑ z : SM d 1 M, (Q1RW d M h ^ k) x z * Q1RW d M h z y
        ≤ ∑ z : SM d 1 M, (Q1RW d (M + 2) h ^ k) (shiftSM1 δ hδ x) (emb z) *
            Q1RW d (M + 2) h (emb z) (shiftSM1 δ hδ y) :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul (ih x z) (Q1RW_shift_le δ hδ hh z y) (Q1RW_nonneg d M hh z y)
              (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) k _ _)
      _ ≤ ∑ z : SM d 1 (M + 2),
            (Q1RW d (M + 2) h ^ k) (shiftSM1 δ hδ x) z * Q1RW d (M + 2) h z (shiftSM1 δ hδ y) :=
          sum_le_sum_of_inj_nonneg (f := emb) (fun _ _ => Finset.mem_univ _) fun z _ =>
            mul_nonneg (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) k _ _) (Q1RW_nonneg d (M + 2) hh _ _)

/-! ## Section 4: Extensions of `QsepInt` and `QsepRW` and comparison with `Qkill`, `Qprod` -/

lemma Lsep_eq_Lkill_on_Ssep (d r M : ℕ) (x y : Ssep d r M) :
    Lsep d r M x y = Lkill d r M x.1 y.1 := by
  unfold Lsep Lkill; simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold edgeMatSep edgeMat
  have hxy : (x = y) ↔ (x.1 = y.1) := Subtype.ext_iff
  have hsub_eq : (if x = y then (1 : ℝ) else 0) = (if x.1 = y.1 then 1 else 0) := by
    by_cases h : x = y
    · subst h; simp
    · have h' : x.1 ≠ y.1 := fun he => h (Subtype.ext he); simp [h, h']
  rw [hsub_eq]; congr 1
  by_cases h1 : isSepBox M (swapXr e (toXrSep x))
  · have h2 : inBox M (swapXr e (toXr x.1)) := h1.1
    simp only [h1, h2, ↓reduceDIte]
    have heq : (ofXrSep M (swapXr e (toXrSep x)) h1 = y) ↔ (ofXr M (swapXr e (toXr x.1)) h2 = y.1) := by
      constructor <;> intro h
      · exact congrArg Subtype.val h
      · exact Subtype.ext h
    simp [heq]
  · by_cases h2 : inBox M (swapXr e (toXr x.1))
    · simp only [h1, h2, ↓reduceDIte]
      have hne : ofXr M (swapXr e (toXr x.1)) h2 ≠ y.1 := fun h => by
        apply h1
        have heq : swapXr e (toXrSep x) = toXrSep y := by
          change swapXr e (toXr x.1) = toXr y.1
          rw [← h, toXr_ofXr]
        rw [heq]; exact isSepBox_toXrSep y
      simp [hne]
    · simp only [h1, h2, ↓reduceDIte]

lemma Lsep_diag_eq (d r M : ℕ) (x : Ssep d r M) :
    Lsep d r M x x = -((2 * r * d : ℕ) : ℝ) := by
  rw [Lsep_eq_rw_sum]
  have hterm : ∀ (u : Fin r) (dir : Fin d × Bool),
      edgeMatSep d r M (edgeOfDir ((toXrSep x).1 u) dir) x x = -1 := fun u dir => by
    unfold edgeMatSep; simp only [↓reduceIte]
    split_ifs with h' heq
    · exfalso
      have hsw := swapXr_edgeOfDir_eq_rwStep x u dir
      have h1 : (swapXr (edgeOfDir ((toXrSep x).1 u) dir) (toXrSep x)).1 u dir.1 = (toXrSep x).1 u dir.1 := by
        have := congrArg toXrSep heq
        rw [toXrSep_ofXrSep] at this
        exact congrFun (congrFun (congrArg Subtype.val this) u) dir.1
      rw [hsw] at h1
      simp only [rwStep, Function.update_self, ↓reduceIte] at h1
      cases hb : dir.2 <;> simp [hb] at h1
    · ring
    · ring
  simp_rw [hterm]
  simp; push_cast; ring

/-- On `Ssep × Ssep`, `QsepRW d r M h x y ≤ Qprod d r M h (toProd x.1) (toProd y.1)` for `h ≥ 0`. -/
lemma QsepRW_le_Qprod_on_Ssep (d r M : ℕ) {h : ℝ} (hh : 0 ≤ h) (x y : Ssep d r M) :
    QsepRW d r M h x y ≤ Qprod d r M h (toProd x.1) (toProd y.1) := by
  have hexp_prod : (∏ _u : Fin r, Real.exp (-(((2 * d : ℕ) : ℝ) * h))) =
      Real.exp (-(((2 * r * d : ℕ) : ℝ) * h)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  by_cases hxy : x = y
  · subst hxy
    unfold QsepRW Qprod
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Lsep_diag_eq]
    have h1 : (∏ u : Fin r, Q1RW d M h (toProd x.1 u) (toProd x.1 u)) =
        ∏ _u : Fin r, Real.exp (-(((2 * d : ℕ) : ℝ) * h)) :=
      Finset.prod_congr rfl fun u _ => by rw [Q1RW_apply]; simp
    rw [h1, hexp_prod]; ring_nf; exact le_rfl
  · unfold QsepRW
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hxy, smul_eq_mul, mul_zero, zero_add]
    by_cases hL0 : Lsep d r M x y = 0
    · rw [hL0, mul_zero, mul_zero]
      exact Finset.prod_nonneg fun u _ => Q1RW_nonneg d M hh _ _
    · -- Since `Lsep d r M x y ≠ 0`, there is `(u₀, dir₀)` stepping `x` to `y`!
      rw [Lsep_eq_rw_sum] at hL0 ⊢
      have hex : ∃ u₀ : Fin r, ∃ dir₀ : Fin d × Bool,
          edgeMatSep d r M (edgeOfDir ((toXrSep x).1 u₀) dir₀) x y ≠ 0 := by
        by_contra hall; push Not at hall
        exact hL0 (Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun dir _ => hall u dir)
      obtain ⟨u₀, dir₀, hne0⟩ := hex
      have hstep : swapXr (edgeOfDir ((toXrSep x).1 u₀) dir₀) (toXrSep x) = toXrSep y := by
        unfold edgeMatSep at hne0
        simp only [hxy, ↓reduceIte, sub_zero] at hne0
        split_ifs at hne0 with h1 heq
        · rw [← heq, toXrSep_ofXrSep]
        · exact absurd rfl hne0
        · exact absurd rfl hne0
      have hstep_rw : rwStep u₀ dir₀ (toXrSep x).1 = (toXrSep y).1 := by
        rw [← swapXr_edgeOfDir_eq_rwStep, hstep]
      have hrest : ∀ u ≠ u₀, toProd x.1 u = toProd y.1 u := fun u hu => by
        apply toXr_injective; ext a j; rw [Subsingleton.elim a 0]
        have := congrFun (congrFun hstep_rw u) j
        simp only [rwStep, Function.update_of_ne hu] at this
        exact this
      have hdist_u₀ : l1Dist ((toXrSep x).1 u₀) ((toXrSep y).1 u₀) = 1 := by
        have h1 : (toXrSep y).1 u₀ = fun j => (toXrSep x).1 u₀ j +
            if j = dir₀.1 then (if dir₀.2 then 1 else -1) else 0 := by
          rw [← hstep_rw]; simp [rwStep]
        rw [h1]; unfold l1Dist
        have hterm : ∀ j : Fin d, ((toXrSep x).1 u₀ j -
            ((toXrSep x).1 u₀ j + if j = dir₀.1 then (if dir₀.2 then 1 else -1) else 0)).natAbs =
            if j = dir₀.1 then 1 else 0 := fun j => by
          by_cases hj : j = dir₀.1
          · subst hj; cases dir₀.2 <;> simp
          · simp [hj]
        rw [Finset.sum_congr rfl fun j _ => hterm j]; simp
      -- Show `(u₀, dir₀)` is the UNIQUE nonzero term in `Lsep d r M x y` (so `Lsep x y = 1`)!
      have hL1 : (∑ u : Fin r, ∑ dir : Fin d × Bool, edgeMatSep d r M (edgeOfDir ((toXrSep x).1 u) dir) x y) = 1 := by
        rw [Finset.sum_eq_single u₀ (fun u _ hu => Finset.sum_eq_zero fun dir _ => ?_) (fun h => absurd (Finset.mem_univ _) h)]
        · rw [Finset.sum_eq_single dir₀ (fun dir _ hdir => ?_) (fun h => absurd (Finset.mem_univ _) h)]
          · unfold edgeMatSep
            have hsep : isSepBox M (swapXr (edgeOfDir ((toXrSep x).1 u₀) dir₀) (toXrSep x)) :=
              hstep.symm ▸ isSepBox_toXrSep y
            have heq : ofXrSep M (swapXr (edgeOfDir ((toXrSep x).1 u₀) dir₀) (toXrSep x)) hsep = y :=
              toXrSep_injective (by rw [toXrSep_ofXrSep, hstep])
            simp [hsep, heq, hxy]
          · unfold edgeMatSep; simp only [hxy, ↓reduceIte, sub_zero]
            split_ifs with h1 heq
            · exfalso; apply hdir
              have hsw2 : rwStep u₀ dir (toXrSep x).1 = (toXrSep y).1 := by
                rw [← swapXr_edgeOfDir_eq_rwStep, ← toXrSep_ofXrSep M _ h1, heq]
              have hboth : rwStep u₀ dir (toXrSep x).1 u₀ = rwStep u₀ dir₀ (toXrSep x).1 u₀ := by
                rw [hsw2, hstep_rw]
              have hi : dir.1 = dir₀.1 := by
                by_contra hnei
                have hpt := congrFun hboth dir.1
                simp only [rwStep, Function.update_self, ↓reduceIte, hnei, add_zero] at hpt
                cases hb : dir.2 <;> simp [hb] at hpt
              have hb : dir.2 = dir₀.2 := by
                have hpt := congrFun hboth dir.1
                simp only [rwStep, Function.update_self, ↓reduceIte, hi] at hpt
                cases hb1 : dir.2 <;> cases hb2 : dir₀.2 <;> simp [hb1, hb2] at hpt ⊢
              exact Prod.ext hi hb
            · rfl
            · rfl
        · unfold edgeMatSep; simp only [hxy, ↓reduceIte, sub_zero]
          split_ifs with h1 heq
          · exfalso
            have hsw2 : rwStep u dir (toXrSep x).1 = (toXrSep y).1 := by
              rw [← swapXr_edgeOfDir_eq_rwStep, ← toXrSep_ofXrSep M _ h1, heq]
            have hsame : (toXrSep x).1 u = (toXrSep y).1 u := by
              have := hrest u hu
              exact congrFun (congrArg Subtype.val (congrArg toXr this)) 0
            have hmove := congrFun (congrFun hsw2 u) dir.1
            simp only [rwStep, Function.update_self, ↓reduceIte, ← hsame] at hmove
            cases hb : dir.2 <;> simp [hb] at hmove
          · rfl
          · rfl
      rw [hL1, mul_one]
      have hu₀_ne : toProd x.1 u₀ ≠ toProd y.1 u₀ := fun h0 =>
        hxy (Subtype.ext (toProd_injective (funext fun u => if hu : u = u₀ then hu ▸ h0 else hrest u hu)))
      have hQp : Qprod d r M h (toProd x.1) (toProd y.1) =
          Real.exp (-(((2 * r * d : ℕ) : ℝ) * h)) * h := by
        unfold Qprod
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀)]
        have h0 : Q1RW d M h (toProd x.1 u₀) (toProd y.1 u₀) = Real.exp (-(((2 * d : ℕ) : ℝ) * h)) * h := by
          rw [Q1RW_apply]
          have hd1 : l1Dist ((toXr (toProd x.1 u₀)).1 0) ((toXr (toProd y.1 u₀)).1 0) = 1 := hdist_u₀
          simp [hu₀_ne, hd1]
        have hother : ∏ u ∈ Finset.univ.erase u₀, Q1RW d M h (toProd x.1 u) (toProd y.1 u) =
            ∏ _u ∈ Finset.univ.erase u₀, Real.exp (-(((2 * d : ℕ) : ℝ) * h)) :=
          Finset.prod_congr rfl fun u hu => by
            rw [Q1RW_apply, if_pos (hrest u (Finset.mem_erase.mp hu).1)]
        rw [h0, hother, mul_comm (Real.exp _) h, mul_assoc,
          Finset.mul_prod_erase Finset.univ (fun _ => Real.exp (-(((2 * d : ℕ) : ℝ) * h))) (Finset.mem_univ u₀),
          hexp_prod, mul_comm]
      rw [hQp]

/-- Zero-extension of `QsepInt` to `SM d r M`. -/
def QsepExtInt (d r M : ℕ) (h : ℝ) : Matrix (SM d r M) (SM d r M) ℝ :=
  fun x y =>
    if hx : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (x.1 u).1 (x.1 v).1 then
      if hy : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (y.1 u).1 (y.1 v).1 then
        QsepInt d r M h ⟨x, hx⟩ ⟨y, hy⟩
      else 0
    else 0

lemma QsepExtInt_pow (d r M : ℕ) (h : ℝ) :
    ∀ k (x : Ssep d r M) (w : SM d r M),
      (QsepExtInt d r M h ^ k) x.1 w =
        if hw : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (w.1 u).1 (w.1 v).1 then
          (QsepInt d r M h ^ k) x ⟨w, hw⟩
        else 0 := by
  intro k
  induction k with
  | zero =>
    intro x w
    simp only [pow_zero, Matrix.one_apply]
    by_cases hw : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (w.1 u).1 (w.1 v).1
    · rw [dif_pos hw]
      by_cases h1 : x.1 = w
      · have h2 : x = ⟨w, hw⟩ := Subtype.ext h1; simp [h1, h2]
      · have h2 : x ≠ ⟨w, hw⟩ := fun h => h1 (congrArg Subtype.val h); simp [h1, h2]
    · rw [dif_neg hw]
      have h1 : x.1 ≠ w := fun h => hw (h ▸ x.2)
      simp [h1]
  | succ k ih =>
    intro x w
    rw [pow_succ, Matrix.mul_apply]
    by_cases hw : ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (w.1 u).1 (w.1 v).1
    · rw [dif_pos hw, pow_succ, Matrix.mul_apply]
      have h1 : (∑ z : SM d r M, (QsepExtInt d r M h ^ k) x.1 z * QsepExtInt d r M h z w) =
          ∑ z ∈ Finset.univ.filter (fun z : SM d r M => ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist (z.1 u).1 (z.1 v).1),
            (QsepExtInt d r M h ^ k) x.1 z * QsepExtInt d r M h z w := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hz
        · rfl
        · rw [ih x z, dif_neg hz, zero_mul]
      rw [h1]
      refine Finset.sum_bij (fun (z : SM d r M) hz => (⟨z, (Finset.mem_filter.mp hz).2⟩ : Ssep d r M))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h' => congrArg Subtype.val h')
        (fun b _ => ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)
        (fun z hz => ?_)
      have hz' := (Finset.mem_filter.mp hz).2
      rw [ih x z, dif_pos hz']
      unfold QsepExtInt
      rw [dif_pos hz', dif_pos hw]
    · rw [dif_neg hw]
      refine Finset.sum_eq_zero fun z _ => ?_
      have h0 : QsepExtInt d r M h z w = 0 := by unfold QsepExtInt; simp [hw]
      rw [h0, mul_zero]

/-- Zero-extension of `QsepRW` to `SProd d r M`. -/
def isSepProd {d r M : ℕ} (x : SProd d r M) : Prop :=
  ∀ u v : Fin r, u ≠ v → 2 ≤ l1Dist ((x u).1 0).1 ((x v).1 0).1

def ofSepProd {d r M : ℕ} (x : SProd d r M) (hx : isSepProd x) : Ssep d r M :=
  ⟨⟨fun u => (x u).1 0, fun a b hab => by
    by_contra hne
    have h1 := hx a b hne
    have h2 : ((x a).1 0).1 = ((x b).1 0).1 := congrArg Subtype.val hab
    rw [h2, l1Dist_self] at h1; omega⟩, hx⟩

lemma toProd_ofSepProd {d r M : ℕ} (x : SProd d r M) (hx : isSepProd x) :
    toProd (ofSepProd x hx).1 = x := by
  funext u; apply Subtype.ext; funext a; rw [Subsingleton.elim a 0]; rfl

lemma ofSepProd_toProd {d r M : ℕ} (x : Ssep d r M) (hx : isSepProd (toProd x.1)) :
    ofSepProd (toProd x.1) hx = x := by
  apply Subtype.ext; apply Subtype.ext; funext u; rfl

def QsepExtRW (d r M : ℕ) (h : ℝ) : Matrix (SProd d r M) (SProd d r M) ℝ :=
  fun x y =>
    if hx : isSepProd x then
      if hy : isSepProd y then QsepRW d r M h (ofSepProd x hx) (ofSepProd y hy) else 0
    else 0

lemma QsepExtRW_pow (d r M : ℕ) (h : ℝ) :
    ∀ k (x : Ssep d r M) (w : SProd d r M),
      (QsepExtRW d r M h ^ k) (toProd x.1) w =
        if hw : isSepProd w then (QsepRW d r M h ^ k) x (ofSepProd w hw) else 0 := by
  intro k
  induction k with
  | zero =>
    intro x w
    simp only [pow_zero, Matrix.one_apply]
    by_cases hw : isSepProd w
    · rw [dif_pos hw]
      by_cases h1 : toProd x.1 = w
      · have h2 : x = ofSepProd w hw := by
          apply Subtype.ext; apply Subtype.ext; funext u
          exact congrFun (congrArg Subtype.val (congrFun h1 u)) 0
        simp only [h1, h2, toProd_ofSepProd, ↓reduceIte]
      · have h2 : x ≠ ofSepProd w hw := fun h => h1 (by rw [h, toProd_ofSepProd])
        simp [h1, h2]
    · rw [dif_neg hw]
      have h1 : toProd x.1 ≠ w := fun h => hw (h ▸ (show isSepProd (toProd x.1) from x.2))
      simp [h1]
  | succ k ih =>
    intro x w
    rw [pow_succ, Matrix.mul_apply]
    by_cases hw : isSepProd w
    · rw [dif_pos hw, pow_succ, Matrix.mul_apply]
      have h1 : (∑ z : SProd d r M, (QsepExtRW d r M h ^ k) (toProd x.1) z * QsepExtRW d r M h z w) =
          ∑ z ∈ Finset.univ.filter (fun z : SProd d r M => isSepProd z),
            (QsepExtRW d r M h ^ k) (toProd x.1) z * QsepExtRW d r M h z w := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs with hz
        · rfl
        · rw [ih x z, dif_neg hz, zero_mul]
      rw [h1]
      refine Finset.sum_bij (fun z hz => ofSepProd z (Finset.mem_filter.mp hz).2)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h' => by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          rw [← toProd_ofSepProd a ha', ← toProd_ofSepProd b hb', h'])
        (fun b _ => ⟨toProd b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, ofSepProd_toProd b b.2⟩)
        (fun z hz => ?_)
      have hz' := (Finset.mem_filter.mp hz).2
      rw [ih x z, dif_pos hz']
      unfold QsepExtRW
      rw [dif_pos hz', dif_pos hw]
    · rw [dif_neg hw]
      refine Finset.sum_eq_zero fun z _ => ?_
      have h0 : QsepExtRW d r M h z w = 0 := by unfold QsepExtRW; simp [hw]
      rw [h0, mul_zero]

/-- Key entrywise domination `QsepRW^k x z ≤ ∏ u, Q1RW^k (x u) (z u)`. -/
lemma QsepRW_pow_le_Qprod_pow (d r M : ℕ) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) (x z : Ssep d r M) :
    (QsepRW d r M h ^ k) x z ≤ ∏ u : Fin r, (Q1RW d M h ^ k) (toProd x.1 u) (toProd z.1 u) := by
  have hBnn : ∀ a b : SProd d r M, 0 ≤ QsepExtRW d r M h a b := fun a b => by
    unfold QsepExtRW; split_ifs with ha hb
    · exact (discrete_step_pow_error (L := Lsep d r M) (fun _ _ => Lsep_off_nonneg d r M)
        (Lsep_row_sum_nonpos d r M) (N := ((2 * r * d : ℕ) : ℝ)) (Nat.cast_nonneg _)
        (Lsep_diag_ge_rw d r M)).1 h hh _ _
    · exact le_rfl
    · exact le_rfl
  have hle : ∀ a b : SProd d r M, QsepExtRW d r M h a b ≤ Qprod d r M h a b := fun a b => by
    unfold QsepExtRW; split_ifs with ha hb
    · have := QsepRW_le_Qprod_on_Ssep d r M hh (ofSepProd a ha) (ofSepProd b hb)
      rwa [toProd_ofSepProd a ha, toProd_ofSepProd b hb] at this
    · exact Finset.prod_nonneg fun _ _ => Q1RW_nonneg d M hh _ _
    · exact Finset.prod_nonneg fun _ _ => Q1RW_nonneg d M hh _ _
  have hpow := mat_pow_le_of_le hBnn hle k (toProd x.1) (toProd z.1)
  have hz_sep : isSepProd (toProd z.1) := z.2
  rw [QsepExtRW_pow, dif_pos hz_sep, ofSepProd_toProd, Qprod_pow] at hpow
  exact hpow

/-- Clean version of the distance-2 pair sum bound using `shiftSM1`. -/
lemma sum_QsepRW_pow_dist2_le' {d r M : ℕ} {h : ℝ} (hh : 0 ≤ h) (j : ℕ) (x : Ssep d r M)
    {u₀ v₀ : Fin r} (huv : u₀ ≠ v₀) :
    let δSet : Finset (Lat d) := (l1Ball (0 : Lat d) 2).filter (fun δ => l1Dist δ 0 = 2)
    (∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
      (QsepRW d r M h ^ j) x z) ≤
      ∑ δ ∈ δSet, if hδ : l1Dist δ 0 ≤ 2 then
        (Q1RW d (M + 2) h ^ (2 * j))
          (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
          (shiftSM1 δ hδ (toProd x.1 v₀))
      else 0 := by
  intro δSet
  have hrow1 : ∀ (a : SM d 1 M), ∑ b : SM d 1 M, (Q1RW d M h ^ j) a b ≤ 1 := fun a => by
    induction j with
    | zero =>
      simp only [pow_zero, Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun b _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    | succ k ih =>
      simp_rw [pow_succ, Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ c : SM d 1 M, ∑ b : SM d 1 M, (Q1RW d M h ^ k) a c * Q1RW d M h c b
          = ∑ c : SM d 1 M, (Q1RW d M h ^ k) a c * ∑ b : SM d 1 M, Q1RW d M h c b :=
            Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ c : SM d 1 M, (Q1RW d M h ^ k) a c * 1 :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Q1RW_row_sum_le_one d M hh c)
              (mat_pow_nonneg (Q1RW_nonneg d M hh) k a c)
        _ ≤ 1 := by simpa using ih
  -- Map `z : Ssep` injectively into `SProd` via `toProd z.1`, then bound by pair sum over `(a, b)`!
  have hstep1 : (∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
      (QsepRW d r M h ^ j) x z) ≤
      ∑ w ∈ Finset.univ.filter (fun w : SProd d r M => l1Dist ((w u₀).1 0).1 ((w v₀).1 0).1 = 2),
        ∏ u : Fin r, (Q1RW d M h ^ j) (toProd x.1 u) (w u) := by
    let emb : Ssep d r M ↪ SProd d r M := ⟨fun z => toProd z.1, fun a b h' => Subtype.ext (toProd_injective h')⟩
    calc _ ≤ ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          ∏ u : Fin r, (Q1RW d M h ^ j) (toProd x.1 u) (emb z u) :=
          Finset.sum_le_sum fun z _ => QsepRW_pow_le_Qprod_pow d r M hh j x z
      _ ≤ _ := sum_le_sum_of_inj_nonneg (f := emb)
          (g := fun w : SProd d r M => ∏ u : Fin r, (Q1RW d M h ^ j) (toProd x.1 u) (w u))
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ => Finset.prod_nonneg fun _ _ => mat_pow_nonneg (Q1RW_nonneg d M hh) j _ _)
  -- Marginalize out all `u ∉ {u₀, v₀}` (each row sum `≤ 1`)!
  have hstep2 : (∑ w ∈ Finset.univ.filter (fun w : SProd d r M => l1Dist ((w u₀).1 0).1 ((w v₀).1 0).1 = 2),
        ∏ u : Fin r, (Q1RW d M h ^ j) (toProd x.1 u) (w u)) ≤
      ∑ a : SM d 1 M, ∑ b ∈ Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2),
        (Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b := by
    let F : SProd d r M → ℝ := fun w =>
      (if l1Dist ((w u₀).1 0).1 ((w v₀).1 0).1 = 2 then (1 : ℝ) else 0) *
      ∏ u : Fin r, (Q1RW d M h ^ j) (toProd x.1 u) (w u)
    have hL : (∑ w ∈ Finset.univ.filter (fun w : SProd d r M => l1Dist ((w u₀).1 0).1 ((w v₀).1 0).1 = 2),
        ∏ u : Fin r, (Q1RW d M h ^ j) (toProd x.1 u) (w u)) = ∑ w : SProd d r M, F w := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun w _ => by dsimp only [F]; split_ifs <;> simp
    rw [hL]
    have hsplit : (∑ w : SProd d r M, F w) =
        ∑ a : SM d 1 M, ∑ b : SM d 1 M,
          (if l1Dist ((a.1 0).1) ((b.1 0).1) = 2 then (1 : ℝ) else 0) *
          ((Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b) *
          ∏ u ∈ (Finset.univ.erase u₀).erase v₀, ∑ z : SM d 1 M, (Q1RW d M h ^ j) (toProd x.1 u) z := by
      -- Partition `w : Fin r → SM d 1 M` by `(w u₀, w v₀)`!
      let ePair : SProd d r M ≃ (SM d 1 M × SM d 1 M) × ({u : Fin r // u ≠ u₀ ∧ u ≠ v₀} → SM d 1 M) :=
        { toFun := fun w => ((w u₀, w v₀), fun u => w u.1)
          invFun := fun p u =>
            if hu : u = u₀ then p.1.1
            else if hv : u = v₀ then p.1.2
            else p.2 ⟨u, hu, hv⟩
          left_inv := fun w => by
            funext u; by_cases hu : u = u₀
            · subst hu; simp
            · by_cases hv : u = v₀
              · subst hv; simp [hu]
              · simp [hu, hv]
          right_inv := fun p => by
            refine Prod.ext (Prod.ext (by simp) (by simp [Ne.symm huv])) (funext fun u => ?_)
            simp [u.2.1, u.2.2] }
      rw [← Equiv.sum_comp ePair.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hterm : ∀ g : {u : Fin r // u ≠ u₀ ∧ u ≠ v₀} → SM d 1 M,
          F (ePair.symm ((a, b), g)) =
            ((if l1Dist ((a.1 0).1) ((b.1 0).1) = 2 then (1 : ℝ) else 0) *
              ((Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b)) *
            ∏ u : {u : Fin r // u ≠ u₀ ∧ u ≠ v₀}, (Q1RW d M h ^ j) (toProd x.1 u.1) (g u) := fun g => by
        have ha_eval : ePair.symm ((a, b), g) u₀ = a := by simp [ePair]
        have hb_eval : ePair.symm ((a, b), g) v₀ = b := by simp [ePair, Ne.symm huv]
        have hg_eval : ∀ u (h1 : u ≠ u₀) (h2 : u ≠ v₀), ePair.symm ((a, b), g) u = g ⟨u, h1, h2⟩ := fun u h1 h2 => by
          simp [ePair, h1, h2]
        dsimp only [F]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀),
          ← Finset.mul_prod_erase (Finset.univ.erase u₀) _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v₀⟩),
          ha_eval, hb_eval]
        have hrest_prod : ∏ u ∈ (Finset.univ.erase u₀).erase v₀,
              (Q1RW d M h ^ j) (toProd x.1 u) (ePair.symm ((a, b), g) u) =
            ∏ u : {u : Fin r // u ≠ u₀ ∧ u ≠ v₀}, (Q1RW d M h ^ j) (toProd x.1 u.1) (g u) := by
          refine Finset.prod_bij (fun u hu => ⟨u, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h' => congrArg Subtype.val h')
            (fun s _ => ⟨s.1, Finset.mem_erase.mpr ⟨s.2.2, Finset.mem_erase.mpr ⟨s.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
            (fun u hu => by
              have h1 := (Finset.mem_erase.mp hu).1
              have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
              rw [hg_eval u h2 h1])
        rw [hrest_prod]; ring
      simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum]
      congr 1
      refine Finset.prod_bij (fun (u : {u : Fin r // u ≠ u₀ ∧ u ≠ v₀}) _ => u.1)
        (fun u _ => Finset.mem_erase.mpr ⟨u.2.2, Finset.mem_erase.mpr ⟨u.2.1, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h' => Subtype.ext h')
        (fun u hu => ⟨⟨u, (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1, (Finset.mem_erase.mp hu).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun b _ => ?_
    have hprod_le : ∏ u ∈ (Finset.univ.erase u₀).erase v₀, ∑ z : SM d 1 M, (Q1RW d M h ^ j) (toProd x.1 u) z ≤ 1 :=
      prod_le_one_nonneg (fun u _ => Finset.sum_nonneg fun _ _ => mat_pow_nonneg (Q1RW_nonneg d M hh) j _ _)
        (fun u _ => hrow1 _)
    have hcoeff_nn : 0 ≤ (if l1Dist ((a.1 0).1) ((b.1 0).1) = 2 then (1 : ℝ) else 0) *
        ((Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b) := by
      refine mul_nonneg (by split_ifs <;> norm_num)
        (mul_nonneg (mat_pow_nonneg (Q1RW_nonneg d M hh) j _ _) (mat_pow_nonneg (Q1RW_nonneg d M hh) j _ _))
    refine (mul_le_of_le_one_right hcoeff_nn hprod_le).trans_eq ?_
    split_ifs <;> ring
  -- Re-index `b = a + δ` with `δ ∈ δSet`, shift into `boxLat d (M + 2)`, and contract by symmetry!
  have hstep3 : (∑ a : SM d 1 M, ∑ b ∈ Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2),
        (Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b) ≤
      ∑ δ ∈ δSet, if hδ : l1Dist δ 0 ≤ 2 then
        (Q1RW d (M + 2) h ^ (2 * j))
          (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
          (shiftSM1 δ hδ (toProd x.1 v₀))
      else 0 := by
    have hrew : ∀ a : SM d 1 M,
        (∑ b ∈ Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2),
          (Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b) ≤
        ∑ δ ∈ δSet, if hδ : l1Dist δ 0 ≤ 2 then
          (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
            (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a) *
          (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a)
            (shiftSM1 δ hδ (toProd x.1 v₀))
        else 0 := by
      intro a
      let toδ : SM d 1 M → Lat d := fun b => fun i => (b.1 0).1 i - (a.1 0).1 i
      have htoδ_mem : ∀ b ∈ Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2),
          toδ b ∈ δSet := fun b hb => by
        have hdist := (Finset.mem_filter.mp hb).2
        have hd0 : l1Dist (toδ b) 0 = 2 := by
          rw [l1Dist_comm] at hdist
          simpa [toδ, l1Dist] using hdist
        exact Finset.mem_filter.mpr ⟨mem_l1Ball_of_l1Dist_le (by omega), hd0⟩
      have htoδ_inj : Set.InjOn toδ (Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2)) := by
        intro b1 _ b2 _ heq
        apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
        have h1 := congrFun heq i; dsimp only [toδ] at h1
        change (b1.1 0).1 i = (b2.1 0).1 i; omega
      have hle_b : ∀ b ∈ Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2),
          (Q1RW d M h ^ j) (toProd x.1 u₀) a * (Q1RW d M h ^ j) (toProd x.1 v₀) b ≤
          if hδ : l1Dist (toδ b) 0 ≤ 2 then
            (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
              (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a) *
            (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a)
              (shiftSM1 (toδ b) hδ (toProd x.1 v₀))
          else 0 := fun b hb => by
        have hδ2 : l1Dist (toδ b) 0 ≤ 2 := by
          have := (Finset.mem_filter.mp (htoδ_mem b hb)).2; omega
        rw [dif_pos hδ2]
        have hshift_eq : shiftSM1 (toδ b) hδ2 b = shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a := by
          apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
          change (b.1 0).1 i - ((b.1 0).1 i - (a.1 0).1 i) = (a.1 0).1 i - 0; ring
        have h1 := Q1RW_pow_shift_le (0 : Lat d) (by simp [l1Dist_self]) hh j (toProd x.1 u₀) a
        have h2 := Q1RW_pow_shift_le (toδ b) hδ2 hh j (toProd x.1 v₀) b
        rw [hshift_eq, mat_pow_symm (Q1RW_symm d (M + 2) h) j] at h2
        exact mul_le_mul h1 h2 (mat_pow_nonneg (Q1RW_nonneg d M hh) j _ _)
          (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) j _ _)
      let embδ : SM d 1 M ↪ Lat d := ⟨toδ, fun b1 b2 heq => by
        apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
        have h1 := congrFun heq i; dsimp only [toδ] at h1
        change (b1.1 0).1 i = (b2.1 0).1 i; omega⟩
      let gδ : Lat d → ℝ := fun δ =>
        if hδ : l1Dist δ 0 ≤ 2 then
          (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
            (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a) *
          (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a)
            (shiftSM1 δ hδ (toProd x.1 v₀))
        else 0
      calc _ ≤ ∑ b ∈ Finset.univ.filter (fun b : SM d 1 M => l1Dist ((a.1 0).1) ((b.1 0).1) = 2), gδ (embδ b) :=
            Finset.sum_le_sum hle_b
        _ ≤ ∑ δ ∈ δSet, gδ δ :=
            sum_le_sum_of_inj_nonneg (f := embδ) (g := gδ) htoδ_mem (fun _ _ => by
              dsimp only [gδ]; split_ifs
              · exact mul_nonneg (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) j _ _)
                  (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) j _ _)
              · exact le_rfl)
    calc _ ≤ ∑ a : SM d 1 M, ∑ δ ∈ δSet, if hδ : l1Dist δ 0 ≤ 2 then
            (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
              (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a) *
            (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a)
              (shiftSM1 δ hδ (toProd x.1 v₀))
          else 0 := Finset.sum_le_sum fun a _ => hrew a
      _ = ∑ δ ∈ δSet, ∑ a : SM d 1 M, if hδ : l1Dist δ 0 ≤ 2 then
            (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd x.1 u₀))
              (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a) *
            (Q1RW d (M + 2) h ^ j) (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) a)
              (shiftSM1 δ hδ (toProd x.1 v₀))
          else 0 := Finset.sum_comm
      _ ≤ _ := by
          refine Finset.sum_le_sum fun δ _ => ?_
          split_ifs with hδ
          · have hinj0 : Function.Injective (shiftSM1 (M := M) (0 : Lat d) (by simp [l1Dist_self])) := fun a b h' => by
              apply toXr_injective; ext u i; rw [Subsingleton.elim u 0]
              have := congrFun (congrArg Subtype.val (congrFun (congrArg Subtype.val h') 0)) i
              dsimp only [shiftSM1] at this; change (a.1 0).1 i = (b.1 0).1 i; omega
            rw [show 2 * j = j + j by omega, pow_add, Matrix.mul_apply]
            let emb0 : SM d 1 M ↪ SM d 1 (M + 2) := ⟨shiftSM1 (0 : Lat d) (by simp [l1Dist_self]), hinj0⟩
            exact sum_le_sum_of_inj_nonneg (f := emb0) (fun _ _ => Finset.mem_univ _) fun _ _ =>
              mul_nonneg (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) j _ _)
                (mat_pow_nonneg (Q1RW_nonneg d (M + 2) hh) j _ _)
          · simp
  exact hstep1.trans (hstep2.trans hstep3)

/-! ## Section 5: Continuous-time collision bounds `Pkill_sub_Psep_le` & `Pprod_sub_Psep_le` -/

/-- Helper: if `x : Ssep d r M` has `∀ u ≠ v, 3 ≤ l1Dist (x u) (x v)` and `e : Edge d`,
then `swapXr e (toXrSep x)` STILL has `∀ u ≠ v, 2 ≤ l1Dist`! -/
lemma sep_after_single_swap {d r M : ℕ} {x : Ssep d r M}
    (h3 : ∀ u v : Fin r, u ≠ v → 3 ≤ l1Dist ((toXrSep x).1 u) ((toXrSep x).1 v))
    (e : Edge d) (u v : Fin r) (huv : u ≠ v) :
    2 ≤ l1Dist ((swapXr e (toXrSep x)).1 u) ((swapXr e (toXrSep x)).1 v) := by
  -- At most one of `x u, x v` can be touched by `e` (since `l1Dist ≥ 3 > 1`)!
  have h1 : l1Dist ((swapXr e (toXrSep x)).1 u) ((toXrSep x).1 u) ≤ 1 := l1Dist_swapSite_le e _
  have h2 : l1Dist ((swapXr e (toXrSep x)).1 v) ((toXrSep x).1 v) ≤ 1 := l1Dist_swapSite_le e _
  by_cases htu : edgeTouches e ((toXrSep x).1 u)
  · have hnv : ¬ edgeTouches e ((toXrSep x).1 v) := by
      intro htv
      have hdist : l1Dist ((toXrSep x).1 u) ((toXrSep x).1 v) ≤ 1 := by
        rcases htu with h | h <;> rcases htv with h' | h'
        · rw [h, h', l1Dist_self]; omega
        · rw [h, h', l1Dist_comm]
          have := l1Dist_swapSite_le e e.1; simpa [swapSite] using this
        · rw [h, h']
          have := l1Dist_swapSite_le e e.1; simpa [swapSite] using this
        · rw [h, h', l1Dist_self]; omega
      have := h3 u v huv; omega
    have hfv : (swapXr e (toXrSep x)).1 v = (toXrSep x).1 v := swapSite_apply_of_not_touches hnv
    rw [hfv]
    have htri := l1Dist_triangle ((toXrSep x).1 u) ((swapXr e (toXrSep x)).1 u) ((toXrSep x).1 v)
    rw [l1Dist_comm ((toXrSep x).1 u) ((swapXr e (toXrSep x)).1 u)] at htri
    have := h3 u v huv; omega
  · have hfu : (swapXr e (toXrSep x)).1 u = (toXrSep x).1 u := swapSite_apply_of_not_touches htu
    rw [hfu]
    have htri := l1Dist_triangle ((toXrSep x).1 u) ((swapXr e (toXrSep x)).1 v) ((toXrSep x).1 v)
    have := h3 u v huv; omega

/-- Helper: if `x : Ssep` has `l1Dist ≥ R` between `u₀` and `v₀` (`8 ≤ R`) and `l1Dist δ 0 ≤ 2`,
then `R / 2 ≤ linfDist (x u₀) (x v₀ - δ)` and `4 ≤ R / 2`! -/
lemma linfDist_shift_ge_half {d : ℕ} {a b δ : Lat d} {R : ℕ} (hR : 8 ≤ R)
    (hab : R ≤ linfDist a b) (hδ : l1Dist δ 0 ≤ 2) :
    4 ≤ R / 2 ∧ R / 2 ≤ linfDist a (fun i => b i - δ i) := by
  refine ⟨by omega, ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; unfold linfDist at hab; simp at hab; omega
  have hi_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup _ hi_ne (fun j : Fin d => (a j - b j).natAbs)
  have hdi : (δ i - 0).natAbs ≤ 2 :=
    (Finset.single_le_sum (f := fun j => (δ j - (0 : Lat d) j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hδ
  have hle : (a i - (b i - δ i)).natAbs ≤ linfDist a (fun j => b j - δ j) :=
    Finset.le_sup (f := fun j : Fin d => (a j - (b j - δ j)).natAbs) (Finset.mem_univ i)
  have hab_i : R ≤ (a i - b i).natAbs := by unfold linfDist at hab; rw [hi] at hab; exact hab
  omega

/-- Helper: if `a ≤ B + C / k` for all sufficiently large `k : ℕ`, then `a ≤ B`. -/
lemma le_of_le_add_div_eventually {a B C : ℝ} {Kmin : ℕ}
    (h : ∀ k : ℕ, Kmin ≤ k → a ≤ B + C / (k : ℝ)) : a ≤ B := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < a - B := sub_pos.mpr hlt
  let k : ℕ := max (max Kmin 1) (Nat.ceil (|C| / (a - B)) + 1)
  have hk_min : Kmin ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_gt : |C| / (a - B) < (k : ℝ) := by
    have h1 : |C| / (a - B) ≤ (Nat.ceil (|C| / (a - B)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (|C| / (a - B)) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  have hdiv : C / (k : ℝ) < a - B := by
    rw [div_lt_iff₀ hk_pos]
    have h1 : |C| < (a - B) * (k : ℝ) := by
      rw [div_lt_iff₀ hpos] at hk_gt; linarith
    linarith [le_abs_self C]
  linarith [h k hk_min]


/-- Telescoping bound for products in `[0, 1]`:
`|∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i|`. -/
lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {a b : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa0 : 0 ≤ ∏ i ∈ s, a i :=
      Finset.prod_nonneg fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have hpa1 : ∏ i ∈ s, a i ≤ 1 :=
      prod_le_one_nonneg (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
    have hbx0 : 0 ≤ b x := hb0 x (Finset.mem_insert_self x s)
    have hbx1 : b x ≤ 1 := hb1 x (Finset.mem_insert_self x s)
    have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb1 i (Finset.mem_insert_of_mem hi))
    calc |(a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)|
        ≤ |(a x - b x) * ∏ i ∈ s, a i| + |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| := abs_add_le _ _
      _ = |a x - b x| * ∏ i ∈ s, a i + b x * |∏ i ∈ s, a i - ∏ i ∈ s, b i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hpa0, abs_of_nonneg hbx0]
      _ ≤ |a x - b x| * 1 + 1 * ∑ i ∈ s, |a i - b i| := by
          have h1 := mul_le_mul_of_nonneg_left hpa1 (abs_nonneg (a x - b x))
          have h2 : b x * |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ 1 * ∑ i ∈ s, |a i - b i| :=
            mul_le_mul hbx1 hih (abs_nonneg _) (by norm_num)
          linarith
      _ = |a x - b x| + ∑ i ∈ s, |a i - b i| := by ring

/-- Elementary exponential remainder bound: for `S ≥ 0`, `exp S - 1 - S ≤ S^2 * exp S`. -/
lemma exp_sub_one_sub_le {S : ℝ} (hS : 0 ≤ S) :
    Real.exp S - 1 - S ≤ S ^ 2 * Real.exp S := by
  let g : ℝ → ℝ := fun u => u ^ 2 * Real.exp u - (Real.exp u - 1 - u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g ((2 * u + u ^ 2 - 1) * Real.exp u + 1) u := fun u => by
    have h1 : HasDerivAt (fun u => u ^ 2 * Real.exp u)
        ((2 * u) * Real.exp u + u ^ 2 * Real.exp u) u := by
      simpa [pow_one] using ((hasDerivAt_id u).fun_pow 2).fun_mul (Real.hasDerivAt_exp u)
    have h2 : HasDerivAt (fun u => Real.exp u - 1 - u) (Real.exp u - 1) u := by
      have ha := (Real.hasDerivAt_exp u).sub_const (1 : ℝ)
      simpa using ha.fun_sub (hasDerivAt_id u)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    rw [(hg_deriv u).deriv]
    have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
    -- `Real.exp u - 1 ≤ u * Real.exp u` (since `1 - u ≤ exp (-u)`):
    have hexp_ge : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u); linarith
    have h1 : (1 - u) * Real.exp u ≤ 1 := by
      calc (1 - u) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
            mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg u)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 : 0 ≤ (u + u ^ 2) * Real.exp u := mul_nonneg (by positivity) (Real.exp_nonneg u)
    linarith
  have hg0 : g 0 ≤ g S := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hS) hS
  have hval0 : g 0 = 0 := by dsimp only [g]; simp
  dsimp only [g] at hg0
  linarith

/-- Shared pair Green-sum bound for `QsepRW` over `j < K₀` at step `Δ = β / (2 K₀)`. -/
lemma QsepRW_pair_green_sum_le {d r M : ℕ} (hd : 3 ≤ d) {CG : ℝ} (hCG_pos : 0 < CG)
    (hGreen : ∀ (M' : ℕ) (x y : SM d 1 M') (R' : ℕ), 4 ≤ R' →
      R' ≤ linfDistXr (toXr x) (toXr y) →
      ∀ (K : ℕ) (h : ℝ), 0 < h → h ≤ 1 / 2 →
        h * ∑ j ∈ Finset.range K, Pkill d 1 M' (2 * (j : ℝ) * h) x y ≤
          CG * (R' : ℝ) ^ ((2 : ℝ) - (d : ℝ)))
    {a : Ssep d r M} {R : ℕ} (hR8 : 8 ≤ R)
    (haR : ∀ u v : Fin r, u ≠ v → R ≤ linfDist ((toXrSep a).1 u) ((toXrSep a).1 v))
    {u₀ v₀ : Fin r} (huv : u₀ ≠ v₀)
    {β : ℝ} (hβ : 1 ≤ β) {K₀ : ℕ} (hK₀_pos : 0 < K₀) (hβ_le_K₀ : β ≤ (K₀ : ℝ)) :
    let Δ : ℝ := β / (2 * (K₀ : ℝ))
    let N_1 : ℝ := ((2 * d : ℕ) : ℝ)
    let C_Q1 : ℝ := N_1 ^ 2 * ‖(1 : Matrix (SM d 1 (M + 2)) (SM d 1 (M + 2)) ℝ)‖ +
      N_1 * ‖Lkill d 1 (M + 2)‖ + ‖Lkill d 1 (M + 2)‖ ^ 2 * Real.exp ‖Lkill d 1 (M + 2)‖
    Δ * ∑ j ∈ Finset.range K₀,
      ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
        (QsepRW d r M Δ ^ j) a z ≤
      ((5 ^ d : ℕ) : ℝ) * CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
      β * ((5 ^ d : ℕ) : ℝ) * C_Q1 * β ^ 2 / (K₀ : ℝ) := by
  intro Δ N_1 C_Q1
  have hβ0 : 0 < β := by linarith
  have hK₀_rpos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr hK₀_pos
  have hΔ0 : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ 1 / 2 := by
    dsimp only [Δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hC_Q1_nn : 0 ≤ C_Q1 := by positivity
  obtain ⟨_, _, hQ1_err⟩ := discrete_step_pow_error (L := Lkill d 1 (M + 2))
    (fun _ _ => Lkill_off_nonneg d 1 (M + 2)) (Lkill_row_sum_nonpos d 1 (M + 2)) (N := N_1)
    (Nat.cast_nonneg _) (fun z => by dsimp only [N_1]; rw [Lkill_one_diag, neg_neg])
  have hQ1_vs_P1 : ∀ j ∈ Finset.range K₀, ∀ p q : SM d 1 (M + 2),
      (Q1RW d (M + 2) Δ ^ (2 * j)) p q ≤ Pkill d 1 (M + 2) (2 * (j : ℝ) * Δ) p q + C_Q1 * β ^ 2 / (K₀ : ℝ) := by
    intro j hj p q
    cases j with
    | zero => simp [Pkill, matSemigroup_zero]; positivity
    | succ k =>
      have hk_lt : k + 1 < K₀ := Finset.mem_range.mp hj
      let t2j : ℝ := ((2 * (k + 1) : ℕ) : ℝ) * Δ
      have ht2j_le : t2j ≤ ((2 * (k + 1) : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hΔ_le (Nat.cast_nonneg (2 * (k + 1))); linarith
      have hΔ_2j : t2j / ((2 * (k + 1) : ℕ) : ℝ) = Δ := by
        dsimp only [t2j]; field_simp [(Nat.cast_pos.mpr (by omega : 0 < 2 * (k + 1))).ne']
      have h2j_eq : 2 * ((k + 1 : ℕ) : ℝ) * Δ = t2j := by dsimp only [t2j]; push_cast; ring
      have e1 := Matrix.norm_apply_le_linfty_opNorm (Q1RW d (M + 2) Δ ^ (2 * (k + 1)) - Pkill d 1 (M + 2) t2j) p q
      rw [Matrix.sub_apply, Real.norm_eq_abs] at e1
      have e1' := hQ1_err (2 * (k + 1)) (by omega) t2j (by positivity) ht2j_le
      rw [hΔ_2j] at e1'
      have hb : C_Q1 * t2j ^ 2 / ((2 * (k + 1) : ℕ) : ℝ) ≤ C_Q1 * β ^ 2 / (K₀ : ℝ) := by
        have hpos2 : (0 : ℝ) < ((2 * (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have h1 : t2j ^ 2 / ((2 * (k + 1) : ℕ) : ℝ) = ((2 * (k + 1) : ℕ) : ℝ) * Δ ^ 2 := by
          dsimp only [t2j]; field_simp [hpos2.ne']
        have h2 : ((2 * (k + 1) : ℕ) : ℝ) * Δ ^ 2 ≤ (2 * (K₀ : ℝ)) * (β / (2 * (K₀ : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * (k + 1) ≤ 2 * K₀ by omega)) (sq_nonneg _)
        have h3 : (2 * (K₀ : ℝ)) * (β / (2 * (K₀ : ℝ))) ^ 2 ≤ β ^ 2 / (K₀ : ℝ) := by
          rw [div_pow, mul_pow]
          have : (2 * (K₀ : ℝ)) * (β ^ 2 / (2 ^ 2 * (K₀ : ℝ) ^ 2)) = β ^ 2 / (2 * (K₀ : ℝ)) := by
            field_simp [hK₀_rpos.ne']
          rw [this]; exact div_le_div_of_nonneg_left (sq_nonneg _) hK₀_rpos (by linarith)
        rw [mul_div_assoc, h1]
        exact (mul_le_mul_of_nonneg_left (h2.trans h3) hC_Q1_nn).trans_eq (mul_div_assoc _ _ _).symm
      rw [h2j_eq]
      linarith [(abs_le.mp (e1.trans (e1'.trans hb))).2]
  let δSet : Finset (Lat d) := (l1Ball (0 : Lat d) 2).filter (fun δ => l1Dist δ 0 = 2)
  have hδ_card : (δSet.card : ℝ) ≤ ((5 ^ d : ℕ) : ℝ) := by
    have h1 : δSet.card ≤ (l1Ball (0 : Lat d) 2).card := Finset.card_filter_le _ _
    rw [card_l1Ball] at h1
    exact_mod_cast h1
  have hK₀Δ : (K₀ : ℝ) * Δ = β / 2 := by dsimp only [Δ]; field_simp [hK₀_rpos.ne']
  have hhalf_pow : ((R / 2 : ℕ) : ℝ) ^ ((2 : ℝ) - (d : ℝ)) ≤
      (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
    have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hR_le : (R : ℝ) / 3 ≤ ((R / 2 : ℕ) : ℝ) := by
      have h1 : R ≤ 3 * (R / 2) := by omega
      have h2 : (R : ℝ) ≤ 3 * ((R / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hle1 : ((R / 2 : ℕ) : ℝ) ^ ((2 : ℝ) - (d : ℝ)) ≤ ((R : ℝ) / 3) ^ ((2 : ℝ) - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR_le (by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith)
    have heq : ((R : ℝ) / 3) ^ ((2 : ℝ) - (d : ℝ)) =
        (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
      rw [Real.div_rpow hR_pos.le (by norm_num : (0 : ℝ) ≤ 3), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), mul_comm]
      congr 2; ring
    exact hle1.trans_eq heq
  calc Δ * ∑ j ∈ Finset.range K₀,
        ∑ z ∈ Finset.univ.filter (fun z : Ssep d r M => l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2),
          (QsepRW d r M Δ ^ j) a z
      ≤ Δ * ∑ j ∈ Finset.range K₀, ∑ δ ∈ δSet, if hδ : l1Dist δ 0 ≤ 2 then
          (Q1RW d (M + 2) Δ ^ (2 * j))
            (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀))
            (shiftSM1 δ hδ (toProd a.1 v₀)) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => sum_QsepRW_pow_dist2_le' hΔ0.le j a huv) hΔ0.le
    _ = ∑ δ ∈ δSet, Δ * ∑ j ∈ Finset.range K₀, if hδ : l1Dist δ 0 ≤ 2 then
          (Q1RW d (M + 2) Δ ^ (2 * j))
            (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀))
            (shiftSM1 δ hδ (toProd a.1 v₀)) else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ _δ ∈ δSet, (CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
          β * C_Q1 * β ^ 2 / (K₀ : ℝ)) := by
        refine Finset.sum_le_sum fun δ _ => ?_
        split_ifs with hδ
        · have ⟨hR4, hRhalf⟩ := linfDist_shift_ge_half hR8 (haR u₀ v₀ huv) hδ
          have hdist_xr : R / 2 ≤ linfDistXr
              (toXr (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀)))
              (toXr (shiftSM1 δ hδ (toProd a.1 v₀))) := by
            have h1 : linfDistXr
                (toXr (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀)))
                (toXr (shiftSM1 δ hδ (toProd a.1 v₀))) =
                linfDist ((toXrSep a).1 u₀) (fun i => (toXrSep a).1 v₀ i - δ i) := by
              unfold linfDistXr
              have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
              rw [huniv, Finset.sup_singleton]
              congr 1; funext i; change (a.1.1 u₀).1 i - 0 = (a.1.1 u₀).1 i; ring
            rw [h1]; exact hRhalf
          have hG := hGreen (M + 2)
            (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀))
            (shiftSM1 δ hδ (toProd a.1 v₀)) (R / 2) hR4 hdist_xr K₀ Δ hΔ0 hΔ_le
          have hsum_le : Δ * ∑ j ∈ Finset.range K₀,
              (Q1RW d (M + 2) Δ ^ (2 * j))
                (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀))
                (shiftSM1 δ hδ (toProd a.1 v₀)) ≤
              (Δ * ∑ j ∈ Finset.range K₀,
                Pkill d 1 (M + 2) (2 * (j : ℝ) * Δ)
                  (shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀))
                  (shiftSM1 δ hδ (toProd a.1 v₀))) +
              β * C_Q1 * β ^ 2 / (K₀ : ℝ) := by
            let p1 : SM d 1 (M + 2) := shiftSM1 (0 : Lat d) (by simp [l1Dist_self]) (toProd a.1 u₀)
            let p2 : SM d 1 (M + 2) := shiftSM1 δ hδ (toProd a.1 v₀)
            calc Δ * ∑ j ∈ Finset.range K₀, (Q1RW d (M + 2) Δ ^ (2 * j)) p1 p2
                ≤ Δ * ∑ j ∈ Finset.range K₀, (Pkill d 1 (M + 2) (2 * (j : ℝ) * Δ) p1 p2 + C_Q1 * β ^ 2 / (K₀ : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => hQ1_vs_P1 j hj p1 p2) hΔ0.le
              _ = (Δ * ∑ j ∈ Finset.range K₀, Pkill d 1 (M + 2) (2 * (j : ℝ) * Δ) p1 p2) +
                  ((K₀ : ℝ) * Δ) * (C_Q1 * β ^ 2 / (K₀ : ℝ)) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_add]; ring
              _ ≤ (Δ * ∑ j ∈ Finset.range K₀, Pkill d 1 (M + 2) (2 * (j : ℝ) * Δ) p1 p2) +
                  β * C_Q1 * β ^ 2 / (K₀ : ℝ) := by
                  rw [hK₀Δ]
                  have hnn : 0 ≤ C_Q1 * β ^ 2 / (K₀ : ℝ) := by positivity
                  have hle : (β / 2) * (C_Q1 * β ^ 2 / (K₀ : ℝ)) ≤ β * (C_Q1 * β ^ 2 / (K₀ : ℝ)) :=
                    mul_le_mul_of_nonneg_right (by linarith) hnn
                  linarith [show β * (C_Q1 * β ^ 2 / (K₀ : ℝ)) = β * C_Q1 * β ^ 2 / (K₀ : ℝ) by ring]
          have hG2 : CG * ((R / 2 : ℕ) : ℝ) ^ ((2 : ℝ) - (d : ℝ)) ≤
              CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) := by
            calc CG * ((R / 2 : ℕ) : ℝ) ^ ((2 : ℝ) - (d : ℝ))
                ≤ CG * ((3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ))) :=
                  mul_le_mul_of_nonneg_left hhalf_pow hCG_pos.le
              _ = _ := by ring
          linarith
        · simp; positivity
    _ = (δSet.card : ℝ) * (CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
          β * C_Q1 * β ^ 2 / (K₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((5 ^ d : ℕ) : ℝ) * (CG * (3 : ℝ) ^ ((d : ℝ) - 2) * (R : ℝ) ^ ((2 : ℝ) - (d : ℝ)) +
          β * C_Q1 * β ^ 2 / (K₀ : ℝ)) :=
        mul_le_mul_of_nonneg_right hδ_card (by positivity)
    _ = _ := by ring

/-- Exact off-diagonal row sum of `Lsep` when `∀ u ≠ v, 3 ≤ l1Dist (z u) (z v)`:
it equals the sum of the single-particle off-diagonal row sums of `Lkill d 1 M`. -/
lemma Lsep_off_row_sum_eq_sum_Lkill_one {d r M : ℕ} (z : Ssep d r M)
    (h3 : ∀ u v : Fin r, u ≠ v → 3 ≤ l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v)) :
    (∑ w ∈ Finset.univ.erase z, Lsep d r M z w) =
      ∑ u : Fin r, ∑ b ∈ Finset.univ.erase (toProd z.1 u), Lkill d 1 M (toProd z.1 u) b := by
  -- For any `u : Fin r` and `dir : Fin d × Bool`, `swapXr (edgeOfDir (z u) dir) z ≠ z`:
  have hsw_ne : ∀ (u : Fin r) (dir : Fin d × Bool),
      swapXr (edgeOfDir ((toXrSep z).1 u) dir) (toXrSep z) ≠ toXrSep z := fun u dir h => by
    have hu := congrFun (congrArg Subtype.val h) u
    dsimp only [swapXr] at hu
    rw [swapSite_edgeOfDir] at hu
    rcases dir with ⟨i, b⟩
    have hi := congrFun hu i
    cases b <;> simp at hi
  -- Expand LHS using `Lsep_eq_rw_sum`:
  have hL : (∑ w ∈ Finset.univ.erase z, Lsep d r M z w) =
      ∑ u : Fin r, ∑ dir : Fin d × Bool,
        if swapSite (edgeOfDir ((toXrSep z).1 u) dir) ((toXrSep z).1 u) ∈ boxLat d M then (1 : ℝ) else 0 := by
    simp_rw [Lsep_eq_rw_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun dir _ => ?_
    let e := edgeOfDir ((toXrSep z).1 u) dir
    have hiff_sep : isSepBox M (swapXr e (toXrSep z)) ↔
        swapSite e ((toXrSep z).1 u) ∈ boxLat d M := by
      constructor
      · intro hs; exact hs.1 u
      · intro hbox
        refine ⟨fun v => ?_, fun u1 v1 huv => sep_after_single_swap h3 e u1 v1 huv⟩
        by_cases hv : v = u
        · subst hv; exact hbox
        · have hnt : ¬ edgeTouches e ((toXrSep z).1 v) := by
            intro ht
            have htu : edgeTouches e ((toXrSep z).1 u) := edgeOfDir_touches _ _
            have hd1 : l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) ≤ 1 := by
              rcases htu with h1 | h1 <;> rcases ht with h2 | h2
              · rw [h1, h2, l1Dist_self]; omega
              · rw [h1, h2, l1Dist_comm]
                have := l1Dist_swapSite_le e e.1; simpa [swapSite] using this
              · rw [h1, h2]
                have := l1Dist_swapSite_le e e.1; simpa [swapSite] using this
              · rw [h1, h2, l1Dist_self]; omega
            have := h3 u v (Ne.symm hv); omega
          change swapSite e ((toXrSep z).1 v) ∈ boxLat d M
          rw [swapSite_apply_of_not_touches hnt]
          exact inBox_toXr z.1 v
    by_cases hbox : swapSite e ((toXrSep z).1 u) ∈ boxLat d M
    · rw [if_pos hbox]
      have hsep : isSepBox M (swapXr e (toXrSep z)) := hiff_sep.mpr hbox
      let w₀ : Ssep d r M := ofXrSep M (swapXr e (toXrSep z)) hsep
      have hw₀_ne : w₀ ≠ z := fun heq => hsw_ne u dir (by
        have h := congrArg toXrSep heq; rwa [toXrSep_ofXrSep] at h)
      rw [Finset.sum_eq_single w₀]
      · unfold edgeMatSep; simp [e, hsep, w₀, hw₀_ne.symm]
      · intro w hw hne
        have hw_ne_z : w ≠ z := (Finset.mem_erase.mp hw).1
        unfold edgeMatSep; simp [e, hsep, w₀, hw_ne_z.symm, hne.symm]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ _⟩) hnot
    · rw [if_neg hbox]
      have hns : ¬ isSepBox M (swapXr e (toXrSep z)) := fun hs => hbox (hiff_sep.mp hs)
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw_ne_z : w ≠ z := (Finset.mem_erase.mp hw).1
      unfold edgeMatSep; simp [e, hns, hw_ne_z.symm]
  -- Expand RHS for each `u : Fin r` using `Lsep_eq_rw_sum` on `r = 1`!
  have hR : ∀ u : Fin r, (∑ b ∈ Finset.univ.erase (toProd z.1 u), Lkill d 1 M (toProd z.1 u) b) =
      ∑ dir : Fin d × Bool,
        if swapSite (edgeOfDir ((toXrSep z).1 u) dir) ((toXrSep z).1 u) ∈ boxLat d M then (1 : ℝ) else 0 := by
    intro u
    let a : SM d 1 M := toProd z.1 u
    have ha_sep : ∀ p q : Fin 1, p ≠ q → 2 ≤ l1Dist (a.1 p).1 (a.1 q).1 := fun p q h =>
      absurd (Subsingleton.elim p q) h
    let aS : Ssep d 1 M := ⟨a, ha_sep⟩
    have hbij : (∑ b ∈ Finset.univ.erase a, Lkill d 1 M a b) =
        ∑ w ∈ Finset.univ.erase aS, Lsep d 1 M aS w := by
      refine Finset.sum_bij (fun b _ => (⟨b, fun p q h => absurd (Subsingleton.elim p q) h⟩ : Ssep d 1 M))
        (fun b hb => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hb).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w hw => ⟨w.1, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hw).1 (Subtype.ext h), Finset.mem_univ _⟩, rfl⟩)
        (fun b _ => (Lsep_eq_Lkill_on_Ssep d 1 M aS ⟨b, fun p q h => absurd (Subsingleton.elim p q) h⟩).symm)
    rw [hbij]
    simp_rw [Lsep_eq_rw_sum]
    rw [Finset.sum_comm]
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by ext i; simp [Subsingleton.elim i 0]
    rw [huniv1, Finset.sum_singleton, Finset.sum_comm]
    refine Finset.sum_congr rfl fun dir _ => ?_
    have ha0 : (toXrSep aS).1 0 = (toXrSep z).1 u := rfl
    rw [ha0]
    let e := edgeOfDir ((toXrSep z).1 u) dir
    have hsw1_ne : swapXr e (toXrSep aS) ≠ toXrSep aS := fun h => by
      have h0 := congrFun (congrArg Subtype.val h) 0
      dsimp only [swapXr] at h0
      rw [ha0, swapSite_edgeOfDir] at h0
      rcases dir with ⟨i, b⟩
      have hi := congrFun h0 i
      cases b <;> simp at hi
    have hiff1 : isSepBox M (swapXr e (toXrSep aS)) ↔ swapSite e ((toXrSep z).1 u) ∈ boxLat d M := by
      constructor
      · intro hs; simpa [swapXr, ha0] using hs.1 0
      · intro hbox
        refine ⟨fun v => by rw [Subsingleton.elim v 0]; simpa [swapXr, ha0] using hbox,
          fun p q h => absurd (Subsingleton.elim p q) h⟩
    by_cases hbox : swapSite e ((toXrSep z).1 u) ∈ boxLat d M
    · rw [if_pos hbox]
      have hsep : isSepBox M (swapXr e (toXrSep aS)) := hiff1.mpr hbox
      let w₀ : Ssep d 1 M := ofXrSep M (swapXr e (toXrSep aS)) hsep
      have hw₀_ne : w₀ ≠ aS := fun heq => hsw1_ne (by
        have h := congrArg toXrSep heq; rwa [toXrSep_ofXrSep] at h)
      rw [Finset.sum_eq_single w₀]
      · unfold edgeMatSep; simp [e, hsep, w₀, hw₀_ne.symm]
      · intro w hw hne
        have hw_ne : w ≠ aS := (Finset.mem_erase.mp hw).1
        unfold edgeMatSep; simp [e, hsep, w₀, hw_ne.symm, hne.symm]
      · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hw₀_ne, Finset.mem_univ _⟩) hnot
    · rw [if_neg hbox]
      have hns : ¬ isSepBox M (swapXr e (toXrSep aS)) := fun hs => hbox (hiff1.mp hs)
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw_ne : w ≠ aS := (Finset.mem_erase.mp hw).1
      unfold edgeMatSep; simp [e, hns, hw_ne.symm]
  rw [hL]
  exact Finset.sum_congr rfl fun u _ => (hR u).symm

/-- Exact row-sum bound for `Qprod - QsepExtRW` from `z : Ssep d r M`:
- `≤ N_rw * Δ` if some pair has `l1Dist = 2`,
- `≤ (N_rw * Δ)^2` if all pairs have `l1Dist ≥ 3`! -/
lemma Qprod_sub_QsepExtRW_row_sum_le {d r M : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ) (z : Ssep d r M) :
    let N_rw : ℝ := ((2 * r * d : ℕ) : ℝ)
    (∑ w : SProd d r M, (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w) ≤
      if ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
      then N_rw * Δ else (N_rw * Δ) ^ 2 := by
  intro N_rw
  -- Helper: row sum of `Q1RW d M Δ a` = `exp(-2 d Δ) * (1 + Δ * d_in a)`!
  have hQ1_row : ∀ a : SM d 1 M,
      (∑ b : SM d 1 M, Q1RW d M Δ a b) =
        Real.exp (-(((2 * d : ℕ) : ℝ) * Δ)) *
          (1 + Δ * ∑ b ∈ Finset.univ.erase a, Lkill d 1 M a b) := fun a => by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hdiag : Q1RW d M Δ a a = Real.exp (-(((2 * d : ℕ) : ℝ) * Δ)) := by
      unfold Q1RW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
        Lkill_one_diag]
      ring
    have hoff : ∀ b ∈ Finset.univ.erase a,
        Q1RW d M Δ a b = Real.exp (-(((2 * d : ℕ) : ℝ) * Δ)) * Δ * Lkill d 1 M a b := fun b hb => by
      have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
      unfold Q1RW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hne,
        smul_eq_mul, mul_zero, zero_add]; ring
    rw [hdiag, Finset.sum_congr rfl hoff, ← Finset.mul_sum]; ring
  have hQprod_row : (∑ w : SProd d r M, Qprod d r M Δ (toProd z.1) w) =
      Real.exp (-(N_rw * Δ)) * ∏ u : Fin r,
        (1 + Δ * ∑ b ∈ Finset.univ.erase (toProd z.1 u), Lkill d 1 M (toProd z.1 u) b) := by
    have h1 : (∑ w : SProd d r M, Qprod d r M Δ (toProd z.1) w) =
        ∏ u : Fin r, ∑ b : SM d 1 M, Q1RW d M Δ (toProd z.1 u) b := by
      unfold Qprod; exact (Fintype.prod_sum (fun u b => Q1RW d M Δ (toProd z.1 u) b)).symm
    rw [h1]
    simp_rw [hQ1_row]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_nat_mul]
    congr 2; dsimp only [N_rw]; push_cast; ring
  have hQsepE_row : (∑ w : SProd d r M, QsepExtRW d r M Δ (toProd z.1) w) =
      ∑ w : Ssep d r M, QsepRW d r M Δ z w := by
    have hz_sep : isSepProd (toProd z.1) := z.2
    have hflt : (∑ w : SProd d r M, QsepExtRW d r M Δ (toProd z.1) w) =
        ∑ w ∈ Finset.univ.filter (fun w : SProd d r M => isSepProd w),
          QsepExtRW d r M Δ (toProd z.1) w := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs with hw
      · rfl
      · unfold QsepExtRW; rw [dif_pos hz_sep, dif_neg hw]
    rw [hflt]
    refine Finset.sum_bij (fun w hw => ofSepProd w (Finset.mem_filter.mp hw).2)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h' => by
        rw [← toProd_ofSepProd a (Finset.mem_filter.mp ha).2,
          ← toProd_ofSepProd b (Finset.mem_filter.mp hb).2, h'])
      (fun s _ => ⟨toProd s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, ofSepProd_toProd s s.2⟩)
      (fun w hw => by
        unfold QsepExtRW
        rw [dif_pos hz_sep, dif_pos (Finset.mem_filter.mp hw).2, ofSepProd_toProd])
  have hQsep_row : (∑ w : Ssep d r M, QsepRW d r M Δ z w) =
      Real.exp (-(N_rw * Δ)) * (1 + Δ * ∑ w ∈ Finset.univ.erase z, Lsep d r M z w) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
    have hdiag : QsepRW d r M Δ z z = Real.exp (-(N_rw * Δ)) := by
      unfold QsepRW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, smul_eq_mul,
        Lsep_diag_eq]; dsimp only [N_rw]; ring
    have hoff : ∀ w ∈ Finset.univ.erase z,
        QsepRW d r M Δ z w = Real.exp (-(N_rw * Δ)) * Δ * Lsep d r M z w := fun w hw => by
      have hne : z ≠ w := Ne.symm (Finset.mem_erase.mp hw).1
      unfold QsepRW; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_ne hne,
        smul_eq_mul, mul_zero, zero_add]; dsimp only [N_rw]; ring
    rw [hdiag, Finset.sum_congr rfl hoff, ← Finset.mul_sum]; ring
  have hsub_eq : (∑ w : SProd d r M, (Qprod d r M Δ - QsepExtRW d r M Δ) (toProd z.1) w) =
      (∑ w : SProd d r M, Qprod d r M Δ (toProd z.1) w) -
      (∑ w : SProd d r M, QsepExtRW d r M Δ (toProd z.1) w) := by
    simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
  rw [hsub_eq, hQsepE_row]
  by_cases hdist2 : ∃ u₀ : Fin r, ∃ v₀ : Fin r, u₀ ≠ v₀ ∧ l1Dist ((toXrSep z).1 u₀) ((toXrSep z).1 v₀) = 2
  · rw [if_pos hdist2]
    have hP_le1 : ∑ w : SProd d r M, Qprod d r M Δ (toProd z.1) w ≤ 1 := by
      unfold Qprod
      rw [← Fintype.prod_sum]
      exact prod_le_one_nonneg
        (fun u _ => Finset.sum_nonneg fun _ _ => Q1RW_nonneg d M hΔ _ _)
        (fun u _ => Q1RW_row_sum_le_one d M hΔ _)
    have hS_ge : Real.exp (-(N_rw * Δ)) ≤ ∑ w : Ssep d r M, QsepRW d r M Δ z w := by
      rw [hQsep_row]
      have hoff_nn : 0 ≤ ∑ w ∈ Finset.univ.erase z, Lsep d r M z w :=
        Finset.sum_nonneg fun w hw => Lsep_off_nonneg d r M (Ne.symm (Finset.mem_erase.mp hw).1)
      have h1 : 1 ≤ 1 + Δ * ∑ w ∈ Finset.univ.erase z, Lsep d r M z w := by nlinarith
      calc Real.exp (-(N_rw * Δ)) = Real.exp (-(N_rw * Δ)) * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)
    have hexp_ge : 1 - N_rw * Δ ≤ Real.exp (-(N_rw * Δ)) := by
      have := Real.add_one_le_exp (-(N_rw * Δ)); linarith
    linarith
  · rw [if_neg hdist2]
    have h3 : ∀ u v : Fin r, u ≠ v → 3 ≤ l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) := by
      intro u v huv
      have hge2 : 2 ≤ l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) := z.2 u v huv
      have hne2 : l1Dist ((toXrSep z).1 u) ((toXrSep z).1 v) ≠ 2 := fun h2 => hdist2 ⟨u, v, huv, h2⟩
      omega
    rw [hQprod_row, hQsep_row, Lsep_off_row_sum_eq_sum_Lkill_one z h3]
    let d_in : Fin r → ℝ := fun u => ∑ b ∈ Finset.univ.erase (toProd z.1 u), Lkill d 1 M (toProd z.1 u) b
    have hd_nn : ∀ u : Fin r, 0 ≤ d_in u := fun u =>
      Finset.sum_nonneg fun b hb => Lkill_off_nonneg d 1 M (Ne.symm (Finset.mem_erase.mp hb).1)
    have hd_le : ∀ u : Fin r, d_in u ≤ ((2 * d : ℕ) : ℝ) := fun u => by
      have hrow0 := Lkill_row_sum_nonpos d 1 M (toProd z.1 u)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (toProd z.1 u)), Lkill_one_diag] at hrow0
      dsimp only [d_in]; linarith
    let S : ℝ := ∑ u : Fin r, Δ * d_in u
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun u _ => mul_nonneg hΔ (hd_nn u)
    have hS_le : S ≤ N_rw * Δ := by
      calc S ≤ ∑ _u : Fin r, Δ * ((2 * d : ℕ) : ℝ) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hd_le u) hΔ
        _ = (r : ℝ) * (Δ * ((2 * d : ℕ) : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = N_rw * Δ := by dsimp only [N_rw]; push_cast; ring
    have hprod_le_exp : ∏ u : Fin r, (1 + Δ * d_in u) ≤ Real.exp S := by
      calc ∏ u : Fin r, (1 + Δ * d_in u)
          ≤ ∏ u : Fin r, Real.exp (Δ * d_in u) :=
            prod_le_prod_nonneg (fun u _ => by linarith [mul_nonneg hΔ (hd_nn u)])
              (fun u _ => by linarith [Real.add_one_le_exp (Δ * d_in u)])
        _ = Real.exp S := (Real.exp_sum Finset.univ (fun u => Δ * d_in u)).symm
    have hS_eq : Δ * ∑ u : Fin r, d_in u = S := Finset.mul_sum Finset.univ d_in Δ
    have hdiff_le : (∏ u : Fin r, (1 + Δ * d_in u)) - (1 + S) ≤ S ^ 2 * Real.exp S := by
      linarith [hprod_le_exp, exp_sub_one_sub_le hS_nn]
    calc Real.exp (-(N_rw * Δ)) * ∏ u : Fin r, (1 + Δ * d_in u) -
          Real.exp (-(N_rw * Δ)) * (1 + Δ * ∑ u : Fin r, d_in u)
        = Real.exp (-(N_rw * Δ)) * ((∏ u : Fin r, (1 + Δ * d_in u)) - (1 + S)) := by rw [hS_eq]; ring
      _ ≤ Real.exp (-(N_rw * Δ)) * (S ^ 2 * Real.exp S) :=
          mul_le_mul_of_nonneg_left hdiff_le (Real.exp_nonneg _)
      _ = S ^ 2 * Real.exp (S - N_rw * Δ) := by
          have hexp : Real.exp (-(N_rw * Δ)) * Real.exp S = Real.exp (S - N_rw * Δ) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [mul_left_comm, hexp]
      _ ≤ S ^ 2 * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) (sq_nonneg S)
      _ ≤ (N_rw * Δ) ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ hS_nn hS_le 2

end
end TothPTL
