import Mathlib
import Conjectures.TriangleLogSaving.Ph03.Rank

namespace F.SixProbe
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem arithmetic (f : ℕ → ℕ)
    (size : f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 ≤ 15)
    (h0 : 1 ≤ f 0)
    (h1 : 1 ≤ f 1)
    (h2 : 1 ≤ f 3 + f 4)
    (h3 : 1 ≤ f 3 + f 5)
    (h4 : 1 ≤ f 6 + f 17)
    (h5 : 1 ≤ f 6 + f 7)
    (h6 : 1 ≤ f 2)
    (h7 : 1 ≤ f 7 + f 8)
    (h8 : 1 ≤ f 8 + f 9)
    (h9 : 6 ≤ f 4 + f 10 + f 16 + f 18)
    (h10 : 6 ≤ f 10 + f 13 + f 18)
    (h11 : 6 ≤ f 11 + f 17 + f 18)
    (h12 : 6 ≤ f 13 + f 16 + f 17 + f 18)
    (h13 : 6 ≤ f 5 + f 14 + f 16 + f 18)
    (h14 : 6 ≤ f 14 + f 15 + f 18)
    (h15 : 6 ≤ f 13 + f 15 + f 16 + f 18)
    (h16 : 6 ≤ f 9 + f 14 + f 17 + f 18)
    (h17 : 6 ≤ f 11 + f 12 + f 18)
    (h18 : 6 ≤ f 12 + f 15 + f 17 + f 18) :
    6 ≤ f 18 := by
  omega

def census (S : Finset ℕ) (c : ℕ) := (S.filter fun i => slot i = c).card

theorem total (S T : Finset ℕ) :
    (∑ j ∈ T, census S j) = (S.filter fun i => slot i ∈ T).card :=
  sum_card_fiberwise_eq_card_filter S T slot

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem bound (S : Finset ℕ) (sz : S.card = 15) (rd : Cup.ready S)
    (sixRows : ∀ k < 10, 6 ≤ (S.filter fun i => slot i ∈ selected k).card) :
    6 ≤ census S 18 := by
  apply arithmetic (census S)
  · have h : (∑ c ∈ range 19, census S c) ≤ 15 := by
      rw [total]
      exact (card_filter_le _ _).trans sz.le
    simpa only [sum_range_succ,sum_range_zero,zero_add] using h
  · have h := guides rd 0 (by decide)
    rw [← total, show wanted 0 = ({0} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 1 (by decide)
    rw [← total, show wanted 1 = ({1} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 2 (by decide)
    rw [← total, show wanted 2 = ({3,4} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 3 (by decide)
    rw [← total, show wanted 3 = ({3,5} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 4 (by decide)
    rw [← total, show wanted 4 = ({6,17} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 5 (by decide)
    rw [← total, show wanted 5 = ({6,7} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 6 (by decide)
    rw [← total, show wanted 6 = ({2} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 7 (by decide)
    rw [← total, show wanted 7 = ({7,8} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := guides rd 8 (by decide)
    rw [← total, show wanted 8 = ({8,9} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 0 (by decide)
    rw [← total, show selected 0 = ({4,10,16,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 1 (by decide)
    rw [← total, show selected 1 = ({10,13,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 2 (by decide)
    rw [← total, show selected 2 = ({11,17,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 3 (by decide)
    rw [← total, show selected 3 = ({13,16,17,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 4 (by decide)
    rw [← total, show selected 4 = ({5,14,16,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 5 (by decide)
    rw [← total, show selected 5 = ({14,15,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 6 (by decide)
    rw [← total, show selected 6 = ({13,15,16,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 7 (by decide)
    rw [← total, show selected 7 = ({9,14,17,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 8 (by decide)
    rw [← total, show selected 8 = ({11,12,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h
  · have h := sixRows 9 (by decide)
    rw [← total, show selected 9 = ({12,15,17,18} : Finset ℕ) by decide] at h
    simpa [sum_insert,add_assoc] using h

end F.SixProbe
