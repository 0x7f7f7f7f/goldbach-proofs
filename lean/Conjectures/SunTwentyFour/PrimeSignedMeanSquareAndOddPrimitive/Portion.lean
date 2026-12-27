import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Valuation

/- The hyperbola pairing and common smoothing grid are from allezgavin's
   S24.Charts and S24.Averaging. Keep the full mass, even on subrectangles. -/
open Finset S24 S24.XC
open scoped Classical BigOperators
noncomputable section
namespace OP

lemma pair_amount {P m : ℕ} (hp : 1 ≤ P) (hm : 0 < m) (hm4 : m % 4 = 1) (s : ℕ) :
    portion m (leftD P s) + portion m (rightD P s m) = mass m := by
  have rev (f : ℕ → ℝ) : (∑ d ∈ m.divisors, f d) = ∑ d ∈ m.divisors, f (m/d) :=
    (Nat.sum_divisorsAntidiagonal (n:=m) (fun i _ => f i)).symm.trans
      (Nat.sum_divisorsAntidiagonal' (n:=m) (fun i _ => f i))
  rw [portion_div hm, portion_div hm, rev (fun d => if d ≤ rightD P s m then chi d else 0),
    ← sum_add_distrib, mass]
  refine sum_congr rfl ?_
  intro d hd
  have hd' := (Nat.mem_divisors.mp hd).1
  simp only [chi_pair hm4 hd',split_iff hp hm hd']
  by_cases h : d ≤ leftD P s <;> simp [h]

private lemma value {L M m b n a t r : ℕ} (hb : b.Coprime L) (hl : L ∣ M)
    (hr : r ∣ L) (hle : F0 a t ≤ n) (he : n-F0 a t = r*m) (d : ℕ)
    (hd : d.Coprime M) :
    (fee L (b*d) * discrepancy d n a t).re =
      (if d ∣ m then chi (b*d) else 0) - chi b * XC.dens M n d := by
  have hc := hd.of_dvd_right hl
  have hi : F0 a t % d = n % d ↔ d ∣ m := by
    change Nat.ModEq d (F0 a t) n ↔ _
    rw [Nat.modEq_iff_dvd' hle,he]
    exact ⟨(hc.of_dvd_right hr).dvd_of_dvd_mul_left,fun h => dvd_mul_of_dvd_right h r⟩
  rw [fee,ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hb,hc⟩),
    XC.dens,ite_eq_left hd,MT.chi_mul]
  have v : (chi b:ℂ) * (chi d:ℂ) * discrepancy d n a t =
      (((if d ∣ m then chi b * chi d else 0) - chi b * (chi d * (rho d n:ℝ) / (d:ℝ)^2):ℝ):ℂ) := by
    by_cases hw : d ∣ m <;> simp [discrepancy,hi,hw] <;> ring
  rw [Complex.ofReal_mul,v,Complex.ofReal_re]

private def part (L M b n a t D d : ℕ) : ℝ :=
  if b*d ≤ D ∧ d.Coprime M then (fee L (b*d) * discrepancy d n a t).re else 0

private lemma part_sum {L M m b n a t r Q D : ℕ} (hb : b.Coprime L) (hb1 : 1 ≤ b)
    (hl : L ∣ M) (hr : r ∣ L) (hle : F0 a t ≤ n) (he : n-F0 a t = r*m) (hq : D ≤ Q) :
    (∑ d ∈ Icc 1 Q, part L M b n a t D d) =
      slice M m b D - chi b * MT.mainSum M n (D/b) := by
  have hs : (Icc 1 Q).filter (fun d => b*d ≤ D) = Icc 1 (D/b) := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.le_div_iff_mul_le hb1,mul_comm d b]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,((Nat.le_mul_of_pos_left _ hb1).trans h.2).trans hq⟩,h.2⟩⟩
  rw [slice,MT.mainSum,mul_sum,← sum_sub_distrib,← hs,sum_filter]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.Coprime M
  · simp only [part,ite_and,ite_eq_left hd,value hb hl hr hle he d hd,XC.dens]
  simp [part,hd]

def atCut (P L M r b n s : ℕ) (z : Head) : ℂ :=
  ∑ d ∈ Icc 1 (Qmax P), if b*d ≤ Qmax P ∧ d.Coprime M then
    fee L (b*d) * (firstCut P s (b*d) + secondCut P r s (b*d) (n-F0 z.1 z.2)) *
      discrepancy d n z.1 z.2 else 0

lemma dil_avg (P L M r b n : ℕ) (z : Head) :
    (dilErr P L M r b n z).re =
      𝔼 s : Four (slots P), (atCut P L M r b n (total s) z).re := by
  rw [← Complex.re_expect]
  unfold dilErr atCut
  rw [expect_sum_comm]
  congr 1
  apply sum_congr rfl
  intro d _
  split
  next => simp only [toll,expect_mul]
  next => simp


lemma cut_eq {P L M m b n a t r s : ℕ} (hp : 1 ≤ P) (hs : s < 4 * slots P)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (hrL : r ∣ L) (hb : b.Coprime L) (hb1 : 1 ≤ b) (hl : L ∣ M)
    (hle : F0 a t ≤ n) (he : n-F0 a t = r*m)
    (hy : 78*P^4 ≤ n-F0 a t) (hy' : n-F0 a t ≤ 1024*P^4) (hm : 0 < m) :
    (atCut P L M r b n s (a,t)).re =
      (slice M m b (leftD P s) - chi b * MT.mainSum M n (leftD P s / b)) +
      (slice M m b (rightD P s m) - chi b * MT.mainSum M n (rightD P s m / b)) := by
  obtain ⟨_,h₂⟩ := left_range hs
  obtain ⟨_,h₄⟩ := right_range hp hs hr hr' he hy hy' hm
  rw [atCut,Complex.re_sum,← part_sum hb hb1 hl hrL hle he h₂,← part_sum hb hb1 hl hrL hle he h₄,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  by_cases hc : d.Coprime M
  · by_cases hq : b*d ≤ Qmax P
    · simp only [part,ite_and,ite_eq_left hc,ite_eq_left hq]
      rw [mul_right_comm,firstCut,secondCut,← left_iff,← right_scaled hp hm hr he]
      by_cases h₁ : b*d ≤ leftD P s <;> by_cases h₃ : b*d ≤ rightD P s m <;> simp [flag,h₁,h₃]
      ring
    have h₁ : ¬ b*d ≤ leftD P s := fun h => hq (h.trans h₂)
    have h₃ : ¬ b*d ≤ rightD P s m := fun h => hq (h.trans h₄)
    simp [part,hq,h₁,h₃]
  simp [part,hc]

end OP
end
