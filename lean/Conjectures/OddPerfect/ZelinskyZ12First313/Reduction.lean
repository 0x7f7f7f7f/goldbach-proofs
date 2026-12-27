import Mathlib
import Conjectures.OddPerfect.ZelinskyZ01
import Conjectures.OddPerfect.ZelinskyZ02
import Conjectures.OddPerfect.ZelinskyZ06

namespace Conjectures.OddPerfect.ZelinskyZ12First313

/- The upstream Z01, Z02 and Z06 modules use Apache-2.0.
   The reduction here uses only the stated hypotheses. -/
namespace Z12Reduce

open scoped Classical
open UniqueFactorizationMonoid

def sigma (n : ℕ) := ∑ d ∈ n.divisors, d

def Primitive (n : ℕ) := 2*n ≤ sigma n ∧ ∀ d ∈ n.properDivisors, sigma d < 2*d

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def P (n p : ℕ) := p^(n.factorization p+1)

def First (I U : Finset ℕ) (j : ℕ) : Prop :=
  U ⊆ I ∧ U.card = j ∧ ∀ p ∈ U, ∀ q ∈ I \ U, p < q

theorem rad_facts {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (h3 : 3 ∣ n)
    (hk : n.primeFactors.card = 8) :
    1 < rad n ∧ Odd (rad n) ∧ Squarefree (rad n) ∧ 3 ∣ rad n ∧
    (rad n).primeFactors.card = 8 ∧ (rad n).primeFactors = n.primeFactors := by
  rw [rad, ← Nat.radical_eq_prod_primeFactors, Nat.primeFactors_radical]
  refine ⟨Nat.one_lt_radical_iff.mpr hn, ho.of_dvd_nat radical_dvd_self,
    squarefree_radical, ?_, hk, rfl⟩
  apply Nat.dvd_of_mem_primeFactors
  rw [Nat.primeFactors_radical]
  exact Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩

/-- For squarefree multiples of three, a unit positive totient gap is impossible. -/
theorem gap_ne_one {R : ℕ} (hs : Squarefree R) (h3 : 3 ∣ R) :
    R ≠ 2*R.totient + 1 := by
  intro h
  have hφ : R.totient = ∏ p ∈ R.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  have mem : 3 ∈ R.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hs.ne_zero⟩
  have he : R.totient ≡ 3 - 1 [MOD 3] := by
    rw [hφ]
    refine Nat.prod_modEq_single (f := fun p : ℕ => p - 1) (fun h => (h mem).elim) ?_
    intro p hp hne
    have hn3 : ¬ 3 ∣ p := fun hdiv => hne ((Nat.prime_dvd_prime_iff_eq
      (by decide : Nat.Prime 3) (Nat.prime_of_mem_primeFactors hp)).mp hdiv).symm
    have hm : ¬ 3 ∣ p - 1 := by
      intro hdiv
      have hh : 3 ∣ R.totient := by
        rw [hφ]
        exact hdiv.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t - 1) hp)
      omega
    unfold Nat.ModEq
    omega
  unfold Nat.ModEq at he
  omega

theorem gap_three {n : ℕ} (hn : 2 ≤ n) (ho : Odd n) (h3 : 3 ∣ n)
    (hk : n.primeFactors.card = 8) (hpr : Primitive n)
    (hb : ∀ p ∈ n.primeFactors, 2*rad n ≤ P n p) :
    rad n = 2*(rad n).totient + 3 := by
  let R := rad n
  let S := ∑ p ∈ n.primeFactors, (R : ℚ) / P n p
  obtain ⟨hR,hodd,hs,h3R,_,_⟩ := rad_facts hn ho h3 hk
  have hR₂ : (2 : ℚ) ≤ R := by exact_mod_cast (show 2 ≤ R from hR)
  have hf (p : ℕ) (hp : p ∈ n.primeFactors) : (R : ℚ) / P n p ≤ 1/2 := by
    have ht : 2 * (R : ℚ) ≤ P n p := by exact_mod_cast hb p hp
    apply (div_le_iff₀ (by linarith : 0 < (P n p : ℚ))).mpr
    linarith
  have hupper : S ≤ 4 := by
    have he := n.primeFactors.sum_le_card_nsmul (fun p => (R : ℚ) / P n p) (1/2) hf
    rw [hk, nsmul_eq_mul] at he
    norm_num at he
    exact he
  have hpos : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  have hl : 0 ≤ S - S^2 / (2*(R : ℚ)) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by linarith : 0 < 2*(R : ℚ))).mpr
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hpos
  have hm : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩
  obtain ⟨hlo,hhi⟩ := (Conjectures.OddPerfect.ZelinskyZ01.2 n hn).2 hpr
  change S - S^2 / (2*(R : ℚ)) ≤ (R : ℚ) - 2*R.totient at hlo
  have htop : (R : ℚ) - 2*R.totient < S + ((3:ℚ)-1)*R/P n 3 := by
    simpa only [S, R, rad, P, Nat.cast_ofNat] using hhi 3 hm
  rw [mul_div_assoc] at htop
  have hlow : 2*R.totient ≤ R := by
    exact_mod_cast (show 2*(R.totient:ℚ) ≤ (R:ℚ) by linarith only [hl, hlo])
  have hhigh : R < 2*R.totient + 5 := by
    exact_mod_cast (show (R:ℚ) < 2*(R.totient:ℚ) + 5 by linarith only [htop,hupper,hf 3 hm])
  have hne : R ≠ 2*R.totient + 1 := gap_ne_one hs h3R
  obtain ⟨k,hk'⟩ := hodd
  change R = 2*k+1 at hk'
  change R = 2*R.totient + 3
  omega

theorem tail_certificate {R m : ℕ} {U : Finset ℕ} (ho : Odd R)
    (hs : Squarefree R) (hc : R.primeFactors.card = 8)
    (hg : R = 2 * R.totient + 3) (hfirst : First R.primeFactors U 4) (hm : m ∈ U) :
    ∃ l : List ℕ,
      l.toFinset = R.primeFactors \ U ∧
      (∏ p ∈ U, p) * l.prod = R ∧
      l.Pairwise (· < ·) ∧ (∀ p ∈ l, p.Prime ∧ Odd p ∧ m < p) ∧
      l.length = 4 ∧
      (∏ p ∈ U, p) * l.prod =
        (2 * ∏ p ∈ U, (p - 1)) * (l.map fun p => p - 1).prod + 3 := by
  obtain ⟨hu, hu4, hlt⟩ := hfirst
  let J := R.primeFactors \ U
  let l := J.sort
  have hJ : l.toFinset = J := by ext x; simp [l]
  have hpair : l.Pairwise (· < ·) := J.sortedLT_sort.pairwise
  have hprod (f : ℕ → ℕ) :
      (∏ p ∈ U, f p) * (l.map f).prod = ∏ p ∈ R.primeFactors, f p := by
    rw [← List.prod_toFinset f hpair.nodup, hJ, mul_comm]
    exact Finset.prod_sdiff hu
  have he : (∏ p ∈ U, p) * l.prod = R := by
    simpa only [List.map_id', Nat.prod_primeFactors_of_squarefree hs] using hprod (fun p => p)
  refine ⟨l, hJ, he, hpair, ?_, ?_, ?_⟩
  · intro p hp
    have hpJ : p ∈ J := hJ ▸ List.mem_toFinset.mpr hp
    have hpR := (Finset.mem_sdiff.mp hpJ).1
    exact ⟨Nat.prime_of_mem_primeFactors hpR, ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpR),
      hlt m hm p hpJ⟩
  · rw [← List.toFinset_card_of_nodup hpair.nodup, hJ, Finset.card_sdiff_of_subset hu, hc, hu4]
  · rw [he, mul_assoc, hprod (fun p => p - 1)]
    have hφ : R.totient = ∏ p ∈ R.primeFactors, (p - 1) := by
      rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
        Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
    rwa [← hφ]

end Z12Reduce

end Conjectures.OddPerfect.ZelinskyZ12First313
