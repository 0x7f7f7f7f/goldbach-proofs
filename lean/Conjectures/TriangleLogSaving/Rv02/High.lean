import Conjectures.TriangleLogSaving.Rv02.Combine
import Conjectures.TriangleLogSaving.Rv02.Numeric

noncomputable section
namespace TriangleRv02
open PrimeRows Finset TriangleRv03 MeasureTheory
variable {K : ℕ} {t E L A B C J : ℝ} {θ R : ℂ → ℂ}

lemma skip {n : ℕ} (hn : ¬ (n+1).Prime) (d : ℕ → ℝ) :
    usual (K:=K) (n+1) d = usual n d := by
  have hs : P (n+1) = P n := by
    ext j
    rw [PrimeRows.mem,PrimeRows.mem]
    constructor
    · rintro ⟨hj,hb⟩
      refine ⟨hj,?_⟩
      by_contra! ht
      have hq : j = n+1 := by omega
      exact hn (hq ▸ hj)
    · exact fun h => ⟨h.1,by omega⟩
  funext x m
  simp only [usual,Pi.add_apply,angle,rough,smooth,hs] <;> rfl

def delta (K : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (d e : ℕ → ℝ) (r : ℕ) :=
  modelMean K t E L θ R (usual r d) - modelMean K t E L θ R (usual r e)

lemma per_index (q : Package K t E L θ R A B C J) (hu : unitCost ≤ J)
    (d e : ℕ → ℝ) (n : ℕ) (hn : (n+1)^2 ≤ K) :
    |delta K t E L θ R d e (n+1) - delta K t E L θ R d e n| ≤
      6 * totalRate A B C J * Real.log K ^ 17 *
        (1 + K * ((n+1:ℕ):ℝ)^(-(9/16):ℝ)) := by
  by_cases hp : (n+1).Prime
  · exact differ ⟨q.large,hp,hn⟩ q hu d e
  simp only [delta,skip hp,sub_self,abs_zero]
  have ht := totalRate_nn (B:=B) q.size q.inv q.charge
  have hl := zero_le_one.trans q.hp
  positivity

set_option maxRecDepth 8192 in
theorem upper_tail (A B C J ε : ℝ) (ha : 1 ≤ A) (hc : 1 ≤ C) (hu : unitCost ≤ J)
    (he : 0 < ε) :
    ∃ N : ℕ, ∀ {K : ℕ} {t E L : ℝ} {θ R : ℂ → ℂ}, N ≤ K →
    Package K t E L θ R A B C J →
    ∀ (h : ℝ), Real.log K ≤ h → ∀ (d e : ℕ → ℝ) (s : Finset ℕ),
      (∀ n ∈ s, (n+1)^2 ≤ K ∧ Real.log K ^ 384 < ((n+1:ℕ):ℝ)) →
      (∑ n ∈ s, (max 0 (delta K t E L θ R d e (n+1) -
        delta K t E L θ R d e n))^2) ≤ ε * (E*h/Real.pi)^2 := by
  have h₀ := totalRate_nn (B:=B) ha hc (unitCost_ge.trans hu)
  obtain ⟨N,hN⟩ := tail (6*totalRate A B C J) ε (by positivity) he
  refine ⟨N,fun {K t E L θ R} hk q h hh d e s hs => ?_⟩
  apply le_trans _ (hN K E h hk q.len hh s hs)
  refine sum_le_sum fun n hn => pow_le_pow_left₀ (le_max_left _ _) ?_ 2
  exact (max_le (abs_nonneg _) (le_abs_self _)).trans (per_index q hu d e n (hs n hn).1)

end TriangleRv02
end
