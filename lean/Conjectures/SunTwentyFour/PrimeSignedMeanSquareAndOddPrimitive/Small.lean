import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Criteria
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Portion

/- A fourth power divides the quartic at a common prime of the two
   coordinates. Hence the valuation mask depends only on n, throughout
   the smaller rectangle. We keep the four signed discrepancies. -/
open Finset S24 S24.XC
open scoped Classical BigOperators
noncomputable section
namespace OP

private lemma mask {p L a t r n m j : ℕ} (hj : j ≤ 4) (hL : p.Coprime L) (hr : r ∣ L)
    (ha : p ∣ a) (ht : p ∣ t) (hle : F0 a t ≤ n) (he : n-F0 a t = r*m) :
    p^j ∣ m ↔ p^j ∣ n := by
  have hd : p^4 ∣ F0 a t := by
    obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := ht
    exact ⟨F0 x y, by unfold F0; ring⟩
  have hn : r*m + F0 a t = n := by rw [←he, Nat.sub_add_cancel hle]
  exact ((hL.of_dvd_right hr).pow_left j).dvd_mul_left.symm.trans
    ((Nat.dvd_add_iff_left ((pow_dvd_pow p hj).trans hd)).trans (by rw [hn]))

private lemma main_le {p L P n b : ℕ} {u : ℝ} (hb : 1 ≤ b) (hbP : b ≤ P)
    (hu : ∀ D : ℕ, P ≤ D → D ≤ Qmax P → |MT.mainSum (L*p) n D| ≤ 64*u)
    {D : ℕ} (hD : P^2 ≤ D ∧ D ≤ Qmax P) :
    chi b * MT.mainSum (L*p) n (D/b) ≤ 64*u := by
  have hd : P ≤ D/b := (Nat.le_div_iff_mul_le hb).mpr <| by
    rw [sq] at hD
    exact (Nat.mul_le_mul_left P hbP).trans hD.1
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (MT.abs_chi _)).trans
    (hu _ hd ((Nat.div_le_self _ _).trans hD.2))

private lemma at_shift {P L r n p a t m s : ℕ} {u : ℝ}
    (hP : 1 ≤ P) (hs : s < 4 * slots P) (hr : 1 ≤ r) (hr' : r ≤ 4) (hrL : r ∣ L)
    (hf : Free n) (hp : p.Prime) (hc : p.Coprime L) (hpP : p^3 ≤ P)
    (ha : p ∣ a) (ht : p ∣ t) (hle : F0 a t ≤ n) (he : n-F0 a t = r*m)
    (hy : 78*P^4 ≤ n-F0 a t) (hy' : n-F0 a t ≤ 1024*P^4) (hm : 0 < m)
    (hm4 : m % 4 = 1) (hmL : m.Coprime L) (hu : 0 < u)
    (hb : ∀ D : ℕ, P ≤ D → D ≤ Qmax P → |MT.mainSum (L*p) n D| ≤ 64*u) :
    mass m ≤ 512*u +
      ∑ j ∈ (range 4).filter (fun j => p^j ∣ n), (atCut P L (L*p) r (p^j) n s (a,t)).re := by
  have h4 : ¬ p^4 ∣ m := fun h => hf.2 _ hp ((mask le_rfl hc hrL ha ht hle he).mp h)
  have hs4 : (512:ℝ)*u = ∑ _j ∈ range 4, 128*u := by
    rw [sum_const,card_range,nsmul_eq_mul]
    norm_num
    ring
  rw [← pair_amount hP hm hm4 s, portion_slices hp hm hmL h4,
      portion_slices hp hm hmL h4, ← sum_add_distrib, hs4, sum_filter, ← sum_add_distrib]
  refine sum_le_sum ?_
  intro j hj
  have hj' : j ≤ 3 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hmj := mask (show j ≤ 4 by omega) hc hrL ha ht hle he
  by_cases hjm : p^j ∣ m
  · have hjn := hmj.mp hjm
    have hb1 : 1 ≤ p^j := pow_pos hp.pos _
    have hbP := (Nat.pow_le_pow_right hp.pos hj').trans hpP
    rw [ite_eq_left hjm,ite_eq_left hjm,ite_eq_left hjn,
      cut_eq hP hs hr hr' hrL (hc.pow_left j) hb1 (dvd_mul_right _ _) hle he hy hy' hm]
    linarith only [main_le hb1 hbP hb (left_range hs),
      main_le hb1 hbP hb (right_range hP hs hr hr' he hy hy' hm)]
  · simp only [ite_eq_right hjm, ite_eq_right (mt hmj.mpr hjm), add_zero]
    positivity

theorem small_est : SmallEst := by
  intro P L r n p u z hP hr hr' hrL hf hp hc hpP ha ht hz hu hb
  obtain ⟨a,t⟩ := z
  obtain ⟨hle,he,hy,hy',hm,hm4,hmL⟩ := hz
  let : NeZero (slots P) := ⟨Nat.ne_of_gt (slots_pos hP)⟩
  have hv : amount r n (a,t) ≤ 𝔼 s : Four (slots P), (512*u +
      ∑ j ∈ (range 4).filter (fun j => p^j ∣ n),
        (atCut P L (L*p) r (p^j) n (total s) (a,t)).re) :=
    le_expect univ_nonempty fun s _ =>
      at_shift hP (total_lt s) hr hr' hrL hf hp hc hpP ha ht hle he hy hy' hm hm4 hmL hu hb
  rw [expect_add_distrib,Fintype.expect_const,expect_sum_comm,sum_filter] at hv
  simp only [dil_avg]
  exact hv

end OP
end
