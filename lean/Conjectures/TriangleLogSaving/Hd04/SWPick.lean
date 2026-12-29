import Conjectures.TriangleLogSaving.Hd04.SWJump

namespace HD04.SW

theorem pick {R b C D d t t' s s' p q : ℕ}
    (hC : 0 < C) (hD : 0 < D)
    (ht : d < 2*t) (htt : t < t') (hs : d < 2*s) (hss : s < s')
    (hp : Window R b d t t' p) (hq : Window R b d s s' q) (hpq : p ≠ q)
    (hf : ∀ r : ℕ, r.Prime → R ≤ r → r ≤ 4*R → ¬r ∣ C ∧ ¬r ∣ D) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ (4*R)^2 ∧
      gap b d (r*C) t t' * gap b d (r*D) s s' ≠ 0 := by
  obtain ⟨hpc,hpd⟩ := hf p hp.prime hp.low hp.high
  obtain ⟨hqc,hqd⟩ := hf q hq.prime hq.low hq.high
  have pp := hp.prime.pos
  have pq := hq.prime.pos
  have le : p*q ≤ (4*R)^2 := by rw [sq]; exact Nat.mul_le_mul hp.high hq.high
  have lup : p ≤ (4*R)^2 := (Nat.le_mul_of_pos_right _ pq).trans le
  have luq : q ≤ (4*R)^2 := (Nat.le_mul_of_pos_left _ pp).trans le
  rcases mixed (a := gap b d C t t') (b := gap b d D s s')
      (jump_nonneg b d q htt) (jump_nonneg b d p hss) with h|h|h|h
  · exact ⟨1,le_rfl,le_trans pp lup,by simpa only [one_mul] using h⟩
  · refine ⟨p,pp,lup,?_⟩
    rw [gap_mul hC ht htt hp.prime hp.big hpc, hp.jump_eq,
      gap_mul hD hs hss hp.prime hp.big hpd]
    exact h
  · refine ⟨q,pq,luq,?_⟩
    rw [gap_mul hC ht htt hq.prime hq.big hqc,
      gap_mul hD hs hss hq.prime hq.big hqd, hq.jump_eq]
    exact h
  · refine ⟨p*q,Nat.mul_pos pp pq,le,?_⟩
    rw [gap_mul_pair hC ht htt hp.prime hp.big hpc hq.prime hq.big hqc hpq,
      gap_mul_pair hD hs hss hp.prime hp.big hpd hq.prime hq.big hqd hpq,
      hp.jump_eq, hq.jump_eq]
    exact h

end HD04.SW
