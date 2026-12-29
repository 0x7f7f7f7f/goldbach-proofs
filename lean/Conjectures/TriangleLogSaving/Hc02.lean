import Mathlib
import Conjectures.TriangleLogSaving.Hc02.Weights
import Conjectures.TriangleLogSaving.Hc02.Aggregate
import Conjectures.TriangleLogSaving.Hc02.Counting

-- SPDX-License-Identifier: Apache-2.0
-- Residue partitions of the two prime averages. The signed main terms
-- are small separately, including when the modulus divides the even number.
noncomputable section
namespace CellMod
open Finset Filter TwoSieve
open scoped Classical

def full (n : ℕ) := (Icc 1 n ×ˢ Icc 1 n).filter fun ab =>
  n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (uexp (1+Real.log n)) < ab.2 ∧ ab.2^3 ≤ n

def value (n m : ℕ) (s : Finset ℕ) (d : ℕ) :=
  ∑ p ∈ full n, coeff n p.1 * coeff n p.2 * fineRow n m p.1 p.2 s d

lemma reduceValue (n m : ℕ) (s : Finset ℕ) (d : ℕ) :
    value n m s d = ∑ p ∈ pairs n, coeff n p.1 * coeff n p.2 * fineRow n m p.1 p.2 s d := by
  have he : pairs n = (full n).filter fun p => p.1.gcd p.2 ∣ n := by
    ext p
    simp only [pairs,CellSpectrum.spreadPairs,full,mem_filter]
    tauto
  rw [he]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro p hp hx
  have hem : arena n m p.1 p.2 s = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    apply hx
    apply mem_filter.mpr
    refine ⟨hp, ?_⟩
    have h0 := (mem_filter.mp hz).2.1
    rw [← h0]
    exact dvd_add (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  simp only [fineRow,hem,image_empty,sum_empty,mul_zero]

lemma value_bound {n m d : ℕ} {s t : Finset ℕ} {U : ℝ}
    (h : Size n U) (hs : WindowOK n m s U) (ht : WindowOK n m t U)
    (hc : Cancels n U) (hd : 0 < d) (hde : (d:ℝ) ≤ U^100)
    (he : pr t = pr s * d)
    (hx : CellSpectrum.Sizes n s (U^100) (1+Real.log n))
    (hy : CellSpectrum.SquareBound (U^100)) :
    |value n m s d| ≤ (n:ℝ) / U^500 := by
  have hu := h.pos
  have h1 : Smooth n t U := by
    intro g H hg hgn hH hH' lo hi
    exact weighted h hc ht.hs ht.count hg hgn hH hH' lo hi
  have h2 : Points n m t U := by
    intro a b g A B N z
    exact lattice h ht z
  have hb := target_bound h ht h1 h2
  have herr := (compare n m s t d U h hs ht he).trans
    (mul_le_mul_of_nonneg_left (CellSpectrum.spread_total hx hy hd hde) (by positivity))
  rw [← reduceValue] at herr
  have hsum := abs_sub_le (value n m s d) (∑ p ∈ pairs n, target n m t p) 0
  rw [sub_zero,sub_zero] at hsum
  refine hsum.trans ((add_le_add herr hb).trans ?_)
  have e1 : U^2 * (2 * (U^100)^1192) ≤ (n:ℝ)/U^501 := by
    rw [le_div_iff₀ (by positivity), h.scale, mul_left_comm, ← pow_mul, ← pow_add, mul_assoc,
      ← pow_add]
    calc 2 * U^(2 + 100 * 1192 + 501) ≤ U * U^(2 + 100 * 1192 + 501) :=
           mul_le_mul_of_nonneg_right (by linarith [h.big]) (by positivity)
         _ ≤ U^120000 := by rw [← pow_succ'];exact pow_le_pow_right₀ h.one (by decide)
  have e2 : (n:ℝ)/U^584 ≤ (n:ℝ)/U^501 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h.one (by decide))
  refine (add_le_add e1 e2).trans ?_
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ U by linarith [h.big]) (by positivity)).trans_eq
    (by field_simp)

def smalls (n : ℕ) := (Icc 1 n).filter fun r => Nat.Prime r ∧ (r:ℝ) ≤ 1+Real.log n

def labels (n : ℕ) := (Icc 2 ⌊(1+Real.log n)^2⌋₊).filter fun l =>
  Nat.Prime l ∧ 1+Real.log n < (l:ℝ)

def gap (n : ℕ) := ⌊(n:ℝ)/(1+Real.log n)^12⌋₊

set_option maxHeartbeats 900000 in
lemma small_all (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∑ d ∈ labels n, |value n (gap n) (smalls n) d - value n (gap n) (smalls n) 1| ≤ ε*n := by
  have hu : Tendsto (fun n : ℕ => (n:ℝ)^((1:ℝ)/120000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/120000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ready, hu.eventually canEventually, hu.eventually (eventually_ge_atTop (2/ε)),
    CellSpectrum.scales 1 zero_lt_one] with n hh hc he hs
  let U := (n:ℝ)^((1:ℝ)/120000)
  let L := 1 + Real.log (n:ℝ)
  let s := smalls n
  obtain ⟨h,hw,hp⟩ : Size n U ∧ WindowOK n (gap n) s U ∧
      ∀ d : ℕ, d.Prime → L < d → (d:ℝ) ≤ L^2 → WindowOK n (gap n) (insert d s) U := hh
  obtain ⟨R,hs,hq,_⟩ := hs
  have hr : 1 ≤ R := by linarith [hs.big]
  have hu0 := h.pos
  have heq : R = U^100 := by
    rw [show U^100 = (n:ℝ)^((1:ℝ)/1200) from WindowSize.hundred n,
      ← hs.scale,← Real.rpow_natCast_mul (by linarith : 0 ≤ R)];norm_num
  subst R
  have hcoarse := value_bound h hw hw (hc n h) (show 0<1 by decide)
    (by rw [Nat.cast_one]; exact one_le_pow₀ h.one) (mul_one _).symm hs hq
  have hL : 0 ≤ L := by unfold L;positivity
  have hll : L^2 ≤ U^2 := pow_le_pow_left₀ hL h.log 2
  have hcard : ((labels n).card : ℝ) ≤ U^2 := by
    refine le_trans (b:=(↑(⌊L^2⌋₊:ℕ):ℝ)) ?_ ((Nat.floor_le (by positivity)).trans hll)
    refine Nat.cast_le.mpr ((card_filter_le _ _).trans ?_)
    rw [Nat.card_Icc]
    change ⌊L^2⌋₊ + 1 - 2 ≤ ⌊L^2⌋₊
    omega
  refine (sum_le_sum (g:=fun _ => (n:ℝ)/U^500 + (n:ℝ)/U^500) ?_).trans ?_
  · intro d hd
    obtain ⟨hmem,hdp,hdl⟩ := mem_filter.mp hd
    have hdl' : (d:ℝ) ≤ L^2 := (Nat.le_floor_iff (sq_nonneg L)).mp (mem_Icc.mp hmem).2
    have hnd : d ∉ s := fun hd' => hdl.not_ge (mem_filter.mp hd').2.2
    have hpr : pr (insert d s) = pr s * d := by rw [pr,prod_insert hnd,mul_comm];rfl
    have hu' : (d:ℝ) ≤ U^100 := hdl'.trans (hll.trans (pow_le_pow_right₀ h.one (by decide)))
    exact (abs_sub ..).trans (add_le_add
      (value_bound h hw (hp d hdp hdl hdl') (hc n h) hdp.pos hu' hpr hs hq) hcoarse)
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_
  have h1 : 2/U ≤ ε := (div_le_iff₀ hu0).mpr ((div_le_iff₀' hε).mp he)
  calc
    _ = 2 / U^498 * n := by field_simp;ring
    _ ≤ 2 / U * n := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hu0
      (le_self_pow₀ h.one (by decide))) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

end CellMod
end

open CellMod
theorem Conjectures.TriangleLogSaving.Hc02 : (open scoped Classical in
let F := fun p : ℕ => if Nat.Prime p then Real.log p else 0
let c := fun n a : ℕ =>
 -(∑ d ∈ a.divisors.filter (fun d => d^16 ≤ n), (ArithmeticFunction.moebius d : ℝ))
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
 let L := 1 + Real.log n
 let m := ⌊(n:ℝ)/L^12⌋₊
 let U := Finset.Icc 1 n
 let P := (U ×ˢ U).filter fun ab =>
   n < ab.1^4 ∧ (ab.1:ℝ)*Real.exp (L^((3:ℝ)/50)) < ab.2 ∧ ab.2^3 ≤ n
 let H := fun a b : ℕ => (U ×ˢ U).filter fun pq =>
   let p := pq.1
   let q := pq.2
   a*p + b*q = n ∧ m < a*p ∧ a*p + m < n ∧ p ≠ q ∧ n < p^2 ∧ n < q^2 ∧
    ∀ r ∈ Finset.Icc 2 n, Nat.Prime r → (r:ℝ) ≤ L → ¬ r ∣ p*q
 let avg := fun B : Finset (ℕ × ℕ) =>
  if B.Nonempty then (∑ x ∈ B, F x.1)*(∑ x ∈ B, F x.2)/(B.card:ℝ) else 0
 let K := ∑ ab ∈ P, c n ab.1 * c n ab.2 * avg (H ab.1 ab.2)
 let G := fun (l a b : ℕ) =>
  let label := fun x : ℕ × ℕ => (x.1 % l,x.2 % l)
  ∑ t ∈ (H a b).image label, avg ((H a b).filter fun x => label x = t)
 let V := fun l => ∑ ab ∈ P, c n ab.1 * c n ab.2 * G l ab.1 ab.2
 let primes : Finset ℕ := (Finset.Icc 2 ⌊L^2⌋₊).filter (fun l : ℕ => Nat.Prime l ∧ L < (l:ℝ))
 (∑ l ∈ primes, |V l - K|) ≤ ε*n) := by
  intro _ _ ε hε
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (small_all ε hε)
  refine ⟨max N 4, le_max_right _ _, ?_⟩
  intro n hn _ L m U P H avg K G V primes
  have eq (a b : ℕ) : H a b = TwoSieve.arena n (gap n) a b (smalls n) := by
    have hs : TwoSieve.primes (smalls n) := fun _ hu => (Finset.mem_filter.mp hu).2.1
    ext x
    have e : (x.1*x.2).Coprime (TwoSieve.pr (smalls n)) ↔
        ∀ r ∈ Finset.Icc 2 n, Nat.Prime r → (r:ℝ) ≤ L → ¬ r ∣ x.1*x.2 := by
      rw [hs.rough]
      constructor
      · intro h r hr hpr hl
        exact h r (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos,(Finset.mem_Icc.mp hr).2⟩,hpr,hl⟩)
      · intro h r hr
        obtain ⟨hu,hpr,hl⟩ := Finset.mem_filter.mp hr
        exact h r (Finset.mem_Icc.mpr ⟨hpr.two_le,(Finset.mem_Icc.mp hu).2⟩) hpr hl
    simp only [H,TwoSieve.arena,Finset.mem_filter,e]
    rfl
  have hf (d : ℕ) : V d = value n (gap n) (smalls n) d := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [G,eq,fineRow]
    rfl
  have hk : K = value n (gap n) (smalls n) 1 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [coarse_one,eq]
    rfl
  rw [hk]
  simp only [hf]
  exact hN n ((le_max_left _ _).trans hn)
