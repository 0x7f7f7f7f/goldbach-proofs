import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl
open Filter Topology

private def gridPoint {I : Type} (x : I → ℝ) (n : ℕ) : I → ℕ :=
  fun i => ⌊(n : ℝ) * x i⌋₊

private theorem grid_limit (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ => (⌊(n : ℝ) * a⌋₊ : ℝ) / n) atTop (𝓝 a) := by
  have hl : Tendsto (fun n : ℕ => a - 1 / (n : ℝ)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith [Nat.lt_floor_add_one ((n : ℝ) * a)]
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_iff₀ hn', mul_comm a]
    exact Nat.floor_le (mul_nonneg hn'.le ha)

theorem transfer (I G : Type) [Fintype I] [Group G] [MulAction G I]
    (W : (I → ℕ) → ℕ) (H : (I → ℝ) → ℝ) :
    let Q := {x : I → ℝ | ∀ i, 0 ≤ x i}
    ContinuousOn H Q →
    (∀ x ∈ Q, ∀ t : ℝ, 0 ≤ t → H (fun i => t*x i) = t*H x) →
    (∃ C : ℝ, ∀ n : I → ℕ, |(W n : ℝ) - H (fun i => (n i : ℝ))| ≤ C) →
    (∀ x y : I → ℕ, W (x ⊔ y) + W (x ⊓ y) ≤ W x + W y) →
    (∀ (g:G) (x:I → ℕ), W (fun i => x (g • i)) = W x) →
    (∀ x ∈ Q, ∀ y ∈ Q, H (x ⊔ y) + H (x ⊓ y) ≤ H x + H y) ∧
    (∀ g : G, ∀ x ∈ Q, H (fun i => x (g • i)) = H x) := by
  intro Q hc hh hb hs hg
  obtain ⟨C, hC⟩ := hb
  have lim (x : I → ℝ) (hx : x ∈ Q) :
      Tendsto (fun n : ℕ => (W (gridPoint x n) : ℝ) / n) atTop (𝓝 (H x)) := by
    let f := fun n : ℕ => fun i => (gridPoint x n i : ℝ) / n
    have hf : Tendsto f atTop (𝓝[Q] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr (fun i => grid_limit _ (hx i)), ?_⟩
      exact Eventually.of_forall fun n i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have he (n : ℕ) : H (f n) = H (fun i => (gridPoint x n i : ℝ)) / n := by
      simpa only [f, div_eq_mul_inv, mul_comm] using
        hh (fun i => (gridPoint x n i : ℝ)) (fun i => Nat.cast_nonneg _) (n : ℝ)⁻¹
          (by positivity)
    have hlim := (hc x hx).tendsto.comp hf
    have herr := tendsto_const_div_atTop_nhds_zero_nat C
    have lo := hlim.sub herr
    have hi := hlim.add herr
    rw [sub_zero] at lo
    rw [add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · refine Eventually.of_forall fun n => ?_
      rw [Function.comp_apply, he, ← sub_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [(abs_le.mp (hC (gridPoint x n))).1]
    · refine Eventually.of_forall fun n => ?_
      rw [Function.comp_apply, he, ← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [(abs_le.mp (hC (gridPoint x n))).2]
  constructor
  · intro x hx y hy
    have hu : x ⊔ y ∈ Q := fun i => (hx i).trans (le_sup_left : x i ≤ x i ⊔ y i)
    have hd : x ⊓ y ∈ Q := fun i => le_inf (hx i) (hy i)
    apply le_of_tendsto_of_tendsto' ((lim _ hu).add (lim _ hd)) ((lim _ hx).add (lim _ hy))
    intro n
    have hm : Monotone (fun a : ℝ => ⌊(n : ℝ) * a⌋₊) :=
      fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
    have e₁ : gridPoint (x ⊔ y) n = gridPoint x n ⊔ gridPoint y n :=
      funext fun i => hm.map_max (a := x i) (b := y i)
    have e₂ : gridPoint (x ⊓ y) n = gridPoint x n ⊓ gridPoint y n :=
      funext fun i => hm.map_min (a := x i) (b := y i)
    rw [e₁, e₂, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hs (gridPoint x n) (gridPoint y n)
  · intro g x hx
    apply tendsto_nhds_unique_of_eventuallyEq
      (lim (fun i => x (g • i)) (fun i => hx _)) (lim x hx)
    refine Eventually.of_forall fun n => ?_
    exact congrArg (fun m : ℕ => (m : ℝ) / n) (hg g (gridPoint x n))

end Weyl
