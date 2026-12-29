import Conjectures.TriangleLogSaving.Dg03.Weights
import Conjectures.TriangleLogSaving.Dg02

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

def en (N : ℕ) (z : ℕ → ℝ) := ∑ x ∈ X N, z x ^ 2
def box (N : ℕ) (z : ℕ → ℝ) (p : ℕ) := ∑ r ∈ range p, (∑ x ∈ cls (X N) p r, z x)^2
def total (J : Finset ℕ) (j : ℕ) (a w : ℕ → ℝ) (x : ℕ) :=
  ∑ p ∈ primes J.card, w p * row J j a p x
def avg (N : ℕ) (z : ℕ → ℝ) := (∑ x ∈ X N, z x) / N
def ctr (N : ℕ) (z : ℕ → ℝ) (x : ℕ) := z x - avg N z

lemma en_nonneg (N : ℕ) (z : ℕ → ℝ) : 0 ≤ en N z := sum_nonneg fun _ _ => sq_nonneg _
lemma box_nonneg (N : ℕ) (z : ℕ → ℝ) (p : ℕ) : 0 ≤ box N z p := sum_nonneg fun _ _ => sq_nonneg _

lemma primes_le (M : ℕ) : (primes M).card ≤ M :=
  (card_filter_le _ _).trans (by rw [Nat.card_Ico]; omega)

/- Orthogonality of residue classes as in DG02, with the energy of the
actual input retained in Montgomery and Vaughan's large sieve. -/
set_option maxHeartbeats 800000 in
lemma sieve (u : Setup N J ν) (z : ℕ → ℝ) (hz : ∑ x ∈ X N, z x = 0) :
    (∑ p ∈ primes J.card, box N z p) ≤ 5 * J.card * en N z := by
  classical
  have hn : 1 ≤ N := by exact_mod_cast u.np
  have hm := u.M2
  have hls := Conjectures.Goldbach.MontgomeryVaughan1973AdditiveLargeSieveSharp N
    (2*J.card) hn (by omega) (fun n => (z n:ℂ))
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hls
  have inc : primes J.card ⊆ Icc 1 (2*J.card) := by
    intro p hp
    have h := u.prime hp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply le_of_mul_le_mul_left _ u.mp
  calc
    _ ≤ ∑ p ∈ primes J.card, DG.U (X N) z p := by
      rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have h := u.prime hp
      letI : NeZero p := ⟨h.2.2.ne_zero⟩
      rw [← DG.bridge (X N) z p h.2.2, ← DG.parse, DG.V, hz]
      simp only [zero_div, sub_zero]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h.1) (box_nonneg _ _ _)
    _ ≤ ∑ p ∈ Icc 1 (2*J.card), DG.U (X N) z p :=
      sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ (((N-1+(2*J.card)^2 : ℕ) : ℝ)) * en N z := by
      unfold DG.U en X
      convert hls using 1
      congr! 12
    _ ≤ _ := by
      have hc : N-1+(2*J.card)^2 ≤ J.card * (5 * J.card) := by
        nlinarith [u.Msq,Nat.sub_le N 1]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (en_nonneg N z)

lemma cls_dot (N p : ℕ) (hp : 0 < p) (z b : ℕ → ℝ) :
    (∑ x ∈ X N, z x * b (x % p)) =
      ∑ r ∈ range p, (∑ x ∈ cls (X N) p r, z x) * b r := by
  rw [← cls_sum (X N) hp]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

lemma test_sq (u : Setup N J ν) {j p : ℕ} (hp : p ∈ primes J.card)
    (hj : j + 1 ≤ K N) {a : ℕ → ℝ} (ha : bounded J a) (z : ℕ → ℝ) :
    (∑ x ∈ X N, z x * row J j a p x)^2 ≤
      (2 * box N z p + 8 * en N z) * (J.card * C N) := by
  let b := full J j a p
  let r (x : ℕ) := row J j a p x - b (x % p)
  have h₁ : (∑ x ∈ X N, z x * b (x % p))^2 ≤ box N z p * (J.card * C N) := by
    rw [cls_dot N p (u.prime hp).2.2.pos]
    exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (full_sq u hp hj ha) (box_nonneg N z p))
  have h₂ : (∑ x ∈ X N, z x * r x)^2 ≤ en N z * (4 * (J.card * C N)) :=
    (sum_mul_sq_le_sq_mul_sq _ _ _).trans
      (mul_le_mul_of_nonneg_left (diff_sq u hp hj ha) (en_nonneg N z))
  have he : (∑ x ∈ X N, z x * row J j a p x) =
      (∑ x ∈ X N, z x * b (x % p)) + ∑ x ∈ X N, z x * r x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold r; ring
  rw [he]
  nlinarith only [h₁, h₂, sq_nonneg ((∑ x ∈ X N, z x * b (x % p)) - ∑ x ∈ X N, z x * r x)]

lemma weighted_test (u : Setup N J ν) {j : ℕ} (hj : j + 1 ≤ K N)
    {a w : ℕ → ℝ} (ha : bounded J a) (hw : bounded (primes J.card) w)
    (z : ℕ → ℝ) (hz : ∑ x ∈ X N, z x = 0) :
    (∑ x ∈ X N, z x * total J j a w x)^2 ≤
      (18 * (primes J.card).card * (J.card:ℝ)^2 * C N) * en N z := by
  let v (p : ℕ) := ∑ x ∈ X N, z x * row J j a p x
  have he : (∑ x ∈ X N, z x * total J j a w x) = ∑ p ∈ primes J.card, w p * v p := by
    simp only [total,v,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun x _ => by ring
  have hw₂ : (∑ p ∈ primes J.card, w p ^ 2) ≤ (primes J.card).card := by
    calc
      _ ≤ ∑ _p ∈ primes J.card, (1:ℝ) := by
        refine sum_le_sum fun p hp => ?_
        rw [← sq_abs]
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hw p hp) 2
      _ = _ := by simp
  rw [he]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  calc
    _ ≤ (primes J.card).card * (∑ p ∈ primes J.card,
        (2 * box N z p + 8 * en N z) * (J.card * C N)) :=
      mul_le_mul hw₂ (sum_le_sum fun p hp => test_sq u hp hj ha z)
        (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (primes J.card).card * ((2 * (∑ p ∈ primes J.card, box N z p) +
        (primes J.card).card * (8 * en N z)) * (J.card * C N)) := by
      rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ (primes J.card).card * ((2 * (5 * J.card * en N z) +
        J.card * (8 * en N z)) * (J.card * C N)) := by
      have h := en_nonneg N z
      have h' := u.cp
      gcongr _ * ((_ * ?_ + ?_ * _) * _)
      · exact sieve u z hz
      · exact Nat.cast_le.mpr (primes_le _)
    _ = _ := by ring

lemma sum_ctr (hn : 0 < (N:ℝ)) (z : ℕ → ℝ) : ∑ x ∈ X N, ctr N z x = 0 := by
  rw [show ctr N z = fun x => z x - avg N z from rfl, sum_sub_distrib, sum_const,
    Xcard, nsmul_eq_mul, avg, mul_div_cancel₀ _ hn.ne', sub_self]

lemma dot_ctr (hn : 0 < (N:ℝ)) (z : ℕ → ℝ) :
    ∑ x ∈ X N, ctr N z x * z x = en N (ctr N z) := by
  calc
    _ = ∑ x ∈ X N, (ctr N z x ^ 2 + ctr N z x * avg N z) :=
      sum_congr rfl fun x _ => by unfold ctr; ring
    _ = _ := by rw [sum_add_distrib, ← sum_mul, sum_ctr hn, zero_mul, add_zero]; rfl

set_option maxRecDepth 4096 in
lemma ambient_scalar (u : Setup N J ν) :
    18 * (primes J.card).card * (J.card:ℝ)^2 * C N ≤
      (N:ℝ) * ((primes J.card).card:ℝ)^2 / C N ^ 30 := by
  have rc : (R N:ℝ)^100 ≤ C N :=
    (pow_le_pow_right₀ (by linarith [u.r]) (by decide : (100:ℕ) ≤ 1000)).trans u.cbig
  have mb : (J.card : ℝ) * (L N:ℝ)^2 ≤ 2 * N * C N :=
    u.Mbound.trans (mul_le_mul_of_nonneg_left rc (by positivity))
  have hc := u.cp
  have hl := u.lp
  have h := u.c
  have hb : 36 * C N ^ 33 ≤ (L N:ℝ) := by
    apply le_trans _ u.cg
    rw [show (100:ℕ) = 67+33 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_right
      (show 36 ≤ C N ^ 67 from (show 36 ≤ C N ^ 2 by nlinarith).trans
        (pow_le_pow_right₀ (by linarith) (by decide))) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos hl 2)
  calc
    _ = 18 * (primes J.card).card * J.card * (J.card * (L N:ℝ)^2) * C N ^ 31 := by ring
    _ ≤ 18 * (primes J.card).card * ((primes J.card).card * (C N * L N)) *
        (2 * N * C N) * C N ^ 31 := by
      gcongr
      · exact u.Sge
    _ = (N:ℝ) * ((primes J.card).card:ℝ)^2 * L N * (36 * C N ^ 33) := by ring
    _ ≤ (N:ℝ) * ((primes J.card).card:ℝ)^2 * L N * L N := by gcongr
    _ = _ := by ring

lemma ambient (u : Setup N J ν) {j : ℕ} (hj : j + 1 ≤ K N)
    {a w : ℕ → ℝ} (ha : bounded J a) (hw : bounded (primes J.card) w) :
    en N (ctr N (total J j a w)) ≤ (N:ℝ) * ((primes J.card).card:ℝ)^2 / C N ^ 30 := by
  let z := total J j a w
  have h := weighted_test u hj ha hw (ctr N z) (sum_ctr u.np z)
  rw [dot_ctr u.np, sq] at h
  have hc := u.cp
  rcases (en_nonneg N (ctr N z)).eq_or_lt with e|e
  · rw [show total J j a w = z from rfl, ← e]
    positivity
  · exact (le_of_mul_le_mul_right h e).trans (ambient_scalar u)

end
end Dg03
