import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt
import Conjectures.TriangleLogSaving.Ig03.Growth
import Conjectures.TriangleLogSaving.Ig03.RateCount
import Conjectures.TriangleLogSaving.Ig03.Rise

/- The construction refines Swing.witness in Conjectures.TriangleLogSaving.Is5.Z04Excess
   (Goldbach Proofs, cb1a45421289, Apache-2.0). We retain the uniform
   bound on added mass and then count dyadic scales with moderate growth. -/

open Shape Shape.Fill Extend Finset BH04 Swing Filter
open scoped Classical

theorem Conjectures.TriangleLogSaving.Ig03 : (open scoped Classical in
RiemannHypothesis →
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
∃ (P : ℕ → Bool) (θ C δ η : ℝ), law P θ C ∧ 0 < δ ∧ 0 < η ∧
 ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
 η * (M:ℝ) ≤ (((Finset.Icc 2 M).filter fun r =>
   ((2:ℝ)^r)^((1:ℝ)+δ) ≤ diff P (2^r)).card : ℝ)) := by
  intro hRH
  have core : ∃ (S : ℕ → Bool) (D : ℝ), Law S D ∧ value (quotient S) < 0 ∧
      ∀ N, (∑ n ∈ sectionAt S N, increase n) ≤ Swing.reserve := by
    obtain ⟨K,hK⟩ := (ready_event hRH).exists
    obtain ⟨R,h⟩ := stack_exists hK
    have ⟨hs,ht⟩ := slope_bounds _ (quotient_one R) h.small_one
    have hm := (h.test.control (capital_pos K) h.summable (by linarith)).delete_seven
    have hf : value (muAF 7 * quotient R) < 0 := by
      rw [h.slow.remove (by decide : 2 ≤ 7)]
      exact mul_neg_of_pos_of_neg (factor_pos (by decide : 2 ≤ 7)) h.negative
    have hn := normalized_neg h.valid hm hf
    exact ⟨_,_,⟨mul_pos (hm.pos.trans_le hm.le) (Real.exp_pos _),
      bound_limit h.valid (by linarith) (by linarith) hm⟩,hn,spent h _⟩
  obtain ⟨S,D,hS,hn,ha⟩ := core
  have hs := Swing.full_size hn ha (Extend.slow_law hS)
  obtain ⟨δ,hδ,gr⟩ := Swing.growth ha hs
  refine ⟨Shape.generators S,Shape.thetaB,max 1 D,δ,1/4,
    ⟨Shape.thetaB_pos,Shape.thetaB_lt,le_max_left _ _,?_⟩,hδ,by norm_num,?_⟩
  · intro x hx
    exact (hS.count _ hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (zero_le_one.trans hx) _))
  · exact RateCount.lower_density (Swing.size S)
      (fun r : ℕ => ((2:ℝ)^r)^((1:ℝ)+δ) ≤ Swing.change S (2^r))
      (RateCount.cardinal_mono S) (Swing.size_le S)
      (hs.mono fun m hm => (one_le_pow₀ Swing.rate_one).trans hm.le) gr
