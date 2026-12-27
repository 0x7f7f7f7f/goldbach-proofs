import Mathlib
import Conjectures.TriangleLogSaving.Ig02.Layers

/-!
The signed-layer construction is from the verified IG04 proof (including its
adaptation of IS2). We also use the BH03 identity for the two Dirichlet
series. The new step is a holomorphic correction for the logarithmic
derivative. It both detects the conjugate zeros and rules out real zeros,
for the very same generators realizing IG04's dyadic fluctuations.
-/

theorem Conjectures.TriangleLogSaving.Ig02 : (RiemannHypothesis →
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let L : (ℕ → Bool) → ℕ → ℝ := fun P n =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let S : (ℕ → ℝ) → ℕ → ℝ := fun f N =>
  ∑ a ∈ Finset.Icc 1 N, (f a-1) * ∑ b ∈ Finset.Icc 1 (N-a), (f b-1)
let diff := fun (P : ℕ → Bool) (N : ℕ) =>
 S (L P) N - S (fun n => ArithmeticFunction.vonMangoldt n) N
let law := fun (P : ℕ → Bool) (θ C : ℝ) =>
 0 < θ ∧ θ < 1/4 ∧ 1 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ
let unit := fun N : ℕ => (N:ℝ)*Real.log (N:ℝ)^2
let J := fun (P : ℕ → Bool) (s : ℂ) (x : ℝ) =>
  ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F := fun (P : ℕ → Bool) (s : ℂ) =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
∃ (P : ℕ → Bool) (θ C : ℝ), law P θ C ∧
 (∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ))) ∧
 (∀ β : ℝ, 1/2 < β → β < 1 → 0 < (F P β).re) ∧
 (∃ s : ℂ, 1/2 < s.re ∧ s.re < 1 ∧ s.im ≠ 0 ∧ F P s = 0) ∧
 ∀ j : ℕ, ∃ r : ℕ, j+2 ≤ r ∧ (j:ℝ)*unit (2^r) < |diff P (2^r)|) := by
  intro hrh
  obtain ⟨K,hK,hW,⟨R,D,hR,hh⟩,a,c,z,hp⟩ :=
    (Weave.strong_event.and (Ig04Core.large_scale.and
      ((Ig04Core.history_exists hrh).and (Shape.head_event.eventually Ig04Core.spectrum)))).exists
  have hd := Ig04Core.approximate hK hh
  obtain ⟨hpos,hzero⟩ := IGTwo.positive hK hW hp hd hR
  refine ⟨Shape.generators R,Shape.thetaB,max 1 D,
    ⟨Shape.thetaB_pos,Shape.thetaB_lt,le_max_left _ _,?_⟩,
    (fun s hs => (hR.regularity.1.2.2.2 s hs).1),hpos,
    ⟨z,hp.hs,by linarith only [hp.hs'],hp.ht.ne',hzero⟩,?_⟩
  · intro x hx
    exact (hR.count x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (zero_le_one.trans hx) _))
  · intro j
    obtain ⟨r,hr,hs⟩ := Ig04Core.combine hp hd (Ig04Core.shifted hK hW hp) j
    exact ⟨r,hr,IGTwo.fluctuation hs⟩
