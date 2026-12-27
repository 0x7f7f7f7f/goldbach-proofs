import Conjectures.TriangleLogSaving.Rv03.Switches
import Mathlib.Data.Nat.Sqrt

noncomputable section
namespace TriangleRv03
open MeasureTheory PrimeRows

def totalRate (A B C J : ℝ) :=
  2401 * (B * 20^2)^2 * (101 * J * (4 * (rate A C * 10000)))

lemma totalRate_nn {A B C J : ℝ} (ha : 1 ≤ A) (hc : 1 ≤ C) (hj : 1 ≤ J) :
    0 ≤ totalRate A B C J := by
  have hr := rate_pos ha hc
  have hj' := zero_le_one.trans hj
  unfold totalRate
  positivity

def upperSet (K Q : ℕ) :=
  (Finset.Ioc Q (Nat.sqrt K)).filter fun p => Nat.Prime p ∧ K < p^3

def measureGap (K p : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (d e : ℕ → ℝ) :=
  (modelMean K t E L θ R (usual p d) - modelMean K t E L θ R (usual p e)) -
  (modelMean K t E L θ R (mid p d) - modelMean K t E L θ R (mid p e))

def target (K Q : ℕ) (t E L : ℝ) (θ R : ℂ → ℂ) (d e : ℕ → ℝ) (cap : ℝ) : Prop :=
  (∀ q ∈ Finset.Icc Q (Nat.sqrt K),
    Integrable (fun x => observation K t E L θ R (usual q d x)) (μ K) ∧
      Integrable (fun x => observation K t E L θ R (usual q e x)) (μ K)) ∧
  (∀ p ∈ upperSet K Q,
    Integrable (fun x => observation K t E L θ R (mid p d x)) (μ K) ∧
      Integrable (fun x => observation K t E L θ R (mid p e x)) (μ K)) ∧
  (∑ p ∈ upperSet K Q, |measureGap K p t E L θ R d e|) ≤ cap

lemma mem_upper {K Q p : ℕ} (hk : 1000 ≤ K) (hp : p ∈ upperSet K Q) : Switch K p :=
  ⟨hk,(Finset.mem_filter.mp hp).2.1,
    Nat.le_sqrt'.mp (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2,
    (Finset.mem_filter.mp hp).2.2⟩

namespace Package
variable {K p Q : ℕ} {t E L A B C J : ℝ} {θ R : ℂ → ℂ} {d e : ℕ → ℝ}
  (q : Package K t E L θ R A B C J)
include q

lemma coefficient :
    2401 * (B*L^2)^2 * (101*(J*Real.log K)*(4*(costRate K A C * 10000))) ≤
      totalRate A B C J * Real.log K ^ 16 := by
  have hb := zero_le_one.trans q.win
  have hh := zero_le_one.trans q.hp
  have hj := zero_le_one.trans q.charge
  have hc := q.cp
  have hl := q.lp
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hl.le q.cap 2) hb) 2) (by norm_num : (0:ℝ) ≤ 2401))
      (by positivity : 0 ≤ 101*(J*Real.log K)*(4*(costRate K A C * 10000)))).trans
  unfold totalRate costRate
  exact le_of_eq (by ring)

lemma boundary : 4 * twoCost K L A B C ≤ totalRate A B C J * Real.log K ^ 16 := by
  apply le_trans _ q.coefficient
  have hb : 1 ≤ 2401 * (J*Real.log K) :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le q.charge q.hp)
  exact (le_mul_of_one_le_left
    (show 0 ≤ 4 * twoCost K L A B C by
      have := q.cp
      unfold twoCost
      positivity) hb).trans_eq (by unfold twoCost; ring)

lemma per_prime (h : Bridge K p d) :
    |modelMean K t E L θ R (usual p d) - modelMean K t E L θ R (mid p d)| ≤
      totalRate A B C J * Real.log K ^ 16 * (1 + K * (p:ℝ)^(-(9/8):ℝ)) := by
  apply (q.all_cells h).trans
  have hs := add_le_add (mul_le_mul_of_nonneg_right q.coefficient
    (show 0 ≤ K * (p:ℝ)^(-(9/8):ℝ) by positivity)) q.boundary
  unfold mixCost
  convert hs using 1 <;> ring

lemma difference (h : Bridge K p d) (g : Bridge K p e) :
    |measureGap K p t E L θ R d e| ≤
      (2*totalRate A B C J) * Real.log K ^ 16 * (1 + K * (p:ℝ)^(-(9/8):ℝ)) := by
  unfold measureGap
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (q.per_prime h) (q.per_prime g)).trans_eq (by ring))

lemma conclusion (Q : ℕ) (d e : ℕ → ℝ) (bound : ℝ)
    (main : ∀ q : ℕ, q^2 ≤ K → ∀ d : ℕ → ℝ, Valid d (usual (K := K) q d))
    (bridge : ∀ p, Switch K p → ∀ d, Bridge K p d)
    (hb : (∑ p ∈ upperSet K Q, (2*totalRate A B C J) * Real.log K ^ 16 *
      (1 + K * (p:ℝ)^(-(9/8):ℝ))) ≤ bound) :
    target K Q t E L θ R d e bound := by
  refine ⟨?_,?_,(Finset.sum_le_sum ?_).trans hb⟩
  · intro r hr
    have h := Nat.le_sqrt'.mp (Finset.mem_Icc.mp hr).2
    exact ⟨q.integrable (main r h d),q.integrable (main r h e)⟩
  · intro p hp
    have h := bridge p (mem_upper q.large hp)
    exact ⟨q.integrable (h d).second,q.integrable (h e).second⟩
  intro p hp
  have h := bridge p (mem_upper q.large hp)
  exact q.difference (h d) (h e)

end Package
end TriangleRv03
