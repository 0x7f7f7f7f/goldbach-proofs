import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.TwoList
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.JetData
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Exits

noncomputable section
open scoped Classical
namespace EIC

private def rows : List (L × I) :=
  [(![3,1,2,1,3,3,2,1], 1), (![3,2,2,1,3,2,2,1], 0),
   (![4,2,2,1,3,2,1,1], 2), (![4,2,3,1,3,2,1,0], 3),
   (![4,2,3,2,3,2,1,0], 7), (![4,2,3,2,3,2,1,1], 6),
   (![4,2,3,2,3,2,2,1], 5), (![4,2,3,2,3,3,2,1], 4),
   (![4,2,3,2,4,3,2,1], 0), (![5,3,3,1,4,3,2,1], 3),
   (![5,2,3,2,4,3,2,1], 2), (highA, 1),
   (![5,3,4,2,4,3,2,1], 0), (![6,3,4,2,4,3,2,1], 4),
   (![6,3,4,2,5,3,2,1], 5), (![6,3,4,2,5,4,2,1], 6),
   (![6,3,4,2,5,4,3,1], 7)]

private abbrev Ready (known : List L) (b : L) (i : I) : Prop :=
  Rt b ∧ 0 < b 3 ∧ b ≠ beta ∧ Rt (b + e i) ∧
    ∀ j : I, j ≠ i → Rt (b + e j) → b + e j ∈ known

private def verifyRows (known : List L) : List (L × I) → Bool
  | [] => decide (∀ b ∈ twos, b ∈ known)
  | (b, i) :: rest => decide (Ready known b i) && verifyRows ((b + e i) :: known) rest

private theorem rows_checked : verifyRows [] rows = true := by decide +kernel

variable {K : Type} [Field K]

private theorem eliminate_one (X : Space K)
    (h : ∀ b : L, Rt b → 0 < b 3 → b ≠ beta →
      ∑ i : I, (xiCoeff b i : K) * coord X (b + e i) = 0)
    {known : List L} {b : L} {i : I} (hr : Ready known b i)
    (hk : ∀ a ∈ known, coord X a = 0) : coord X (b + e i) = 0 := by
  obtain ⟨hb, hp, hn, hi, hj⟩ := hr
  have he := h b hb hp hn
  rw [Finset.sum_eq_single i] at he
  · rw [xiCoeff, ite_eq_left hi] at he
    split at he <;> simpa using he
  · intro j _ hji
    by_cases hj' : Rt (b + e j)
    · rw [hk _ (hj j hji hj'), mul_zero]
    · rw [xiCoeff, ite_eq_right hj', Int.cast_zero, zero_mul]
  · simp

theorem xi_twos_zero (X : Space K)
    (h : ∀ b : L, Rt b → 0 < b 3 → b ≠ beta →
      ∑ i : I, (xiCoeff b i : K) * coord X (b + e i) = 0) :
    ∀ b ∈ twos, coord X b = 0 := by
  suffices aux : ∀ (rs : List (L × I)) (known : List L),
      verifyRows known rs = true → (∀ a ∈ known, coord X a = 0) →
        ∀ b ∈ twos, coord X b = 0 from aux rows [] rows_checked (by simp)
  intro rs
  induction rs with
  | nil =>
    intro known hc hk b hb
    rw [verifyRows, decide_eq_true_eq] at hc
    exact hk b (hc b hb)
  | cons s rs ih =>
    obtain ⟨b, i⟩ := s
    intro known hc hk
    rw [verifyRows, Bool.and_eq_true, decide_eq_true_eq] at hc
    apply ih _ hc.2
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact eliminate_one X h hc.1 hk
    · exact hk a ha

theorem xi_cancel (Q : Space K) :
    (∑ i, (xiCoeff highA i : K) * coord Q (highA + e i)) +
    (∑ i, (xiCoeff highB i : K) * coord Q (highB + e i)) = 0 := by
  have ha : exits highA = [(![5,3,4,2,4,3,2,1], 1)] := by decide +kernel
  have hb : exits highB = [(![5,3,4,2,4,3,2,1], -1)] := by decide +kernel
  rw [sum_xiCoeff Q highA, sum_xiCoeff Q highB, ha, hb]
  simp

end EIC
