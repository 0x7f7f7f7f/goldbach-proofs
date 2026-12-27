import Conjectures.Goldbach.BmorPsiPerQSmall.GrhTail
import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine2
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM29B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM31B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM37B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM41B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM43B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM47B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM53B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM55B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM57B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM59B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM61B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM63B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM65B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM67B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM69B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM71B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM73B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM75B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM77B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM79B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM81B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM83B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM85B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM87B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM89B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM91B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM93B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM95B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM97B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM99B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM101B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM103B
import Conjectures.Goldbach.BmorPsiPerQSmall.MidM105B

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

theorem bmor_w3_small6_nat (q a n : ℕ)
    (hq : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47)
    (ha : a < q) (hc : a.Coprime q) (h1 : 99999999999 < n) (h2 : n < 519000000001) :
    |Bmor10797aCore.Grid.psi q a n - (n : ℝ) / (q.totient : ℝ)| + (0 : ℝ) ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mid_bound_29 a n ha hc h1 h2
  · exact mid_bound_31 a n ha hc h1 h2
  · exact mid_bound_37 a n ha hc h1 h2
  · exact mid_bound_41 a n ha hc h1 h2
  · exact mid_bound_43 a n ha hc h1 h2
  · exact mid_bound_47 a n ha hc h1 h2

theorem bmor_w3_small6_real (q a : ℕ) (x : ℝ)
    (hq : q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47)
    (ha : a.Coprime q) (hx1 : (10 ^ 11 : ℝ) ≤ x) (hx2 : x ≤ (519 * 10 ^ 9 : ℝ)) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  have hq3 : 3 ≤ q := by rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  exact real_of_nat_1042 (lo := 100000000000) (hi := 519000000000) hq3 ha (by norm_num)
    (by norm_num at hx1 ⊢; linarith) (by norm_num at hx2 ⊢; linarith)
    (fun a' ha' hc' n h1 h2 => bmor_w3_small6_nat q a' n hq ha' hc' h1 h2)

theorem bmor_w3_mid_nat (q a n : ℕ) (hq53 : 53 ≤ q) (hq105 : q ≤ 105) (hodd : Odd q)
    (ha : a < q) (hc : a.Coprime q) (h1 : 99999999999 < n) (h2 : n < grhThreshold q + 1) :
    |Bmor10797aCore.Grid.psi q a n - (n : ℝ) / (q.totient : ℝ)| + (0 : ℝ) ≤
      (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hcases : q = 53 ∨ q = 55 ∨ q = 57 ∨ q = 59 ∨ q = 61 ∨ q = 63 ∨ q = 65 ∨ q = 67 ∨
      q = 69 ∨ q = 71 ∨ q = 73 ∨ q = 75 ∨ q = 77 ∨ q = 79 ∨ q = 81 ∨ q = 83 ∨ q = 85 ∨
      q = 87 ∨ q = 89 ∨ q = 91 ∨ q = 93 ∨ q = 95 ∨ q = 97 ∨ q = 99 ∨ q = 101 ∨ q = 103 ∨ q = 105 := by
    rcases hodd with ⟨k, rfl⟩; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mid_bound_53 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 53 + 1 = 491000000001))
  · exact mid_bound_55 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 55 + 1 = 445000000001))
  · exact mid_bound_57 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 57 + 1 = 464000000001))
  · exact mid_bound_59 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 59 + 1 = 497000000001))
  · exact mid_bound_61 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 61 + 1 = 498000000001))
  · exact mid_bound_63 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 63 + 1 = 447000000001))
  · exact mid_bound_65 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 65 + 1 = 450000000001))
  · exact mid_bound_67 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 67 + 1 = 505000000001))
  · exact mid_bound_69 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 69 + 1 = 466000000001))
  · exact mid_bound_71 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 71 + 1 = 509000000001))
  · exact mid_bound_73 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 73 + 1 = 511000000001))
  · exact mid_bound_75 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 75 + 1 = 451000000001))
  · exact mid_bound_77 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 77 + 1 = 457000000001))
  · exact mid_bound_79 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 79 + 1 = 517000000001))
  · exact mid_bound_81 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 81 + 1 = 478000000001))
  · exact mid_bound_83 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 83 + 1 = 521000000001))
  · exact mid_bound_85 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 85 + 1 = 466000000001))
  · exact mid_bound_87 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 87 + 1 = 476000000001))
  · exact mid_bound_89 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 89 + 1 = 528000000001))
  · exact mid_bound_91 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 91 + 1 = 471000000001))
  · exact mid_bound_93 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 93 + 1 = 480000000001))
  · exact mid_bound_95 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 95 + 1 = 475000000001))
  · exact mid_bound_97 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 97 + 1 = 536000000001))
  · exact mid_bound_99 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 99 + 1 = 463000000001))
  · exact mid_bound_101 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 101 + 1 = 540000000001))
  · exact mid_bound_103 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 103 + 1 = 542000000001))
  · exact mid_bound_105 a n ha hc h1 (lt_of_lt_of_eq h2 (rfl : grhThreshold 105 + 1 = 432000000001))

theorem bmor_w3_mid_real (q a : ℕ) (x : ℝ) (hq53 : 53 ≤ q) (hq105 : q ≤ 105) (hodd : Odd q)
    (ha : a.Coprime q) (hx1 : (10 ^ 11 : ℝ) ≤ x) (hx2 : x ≤ (grhThreshold q : ℝ)) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x :=
  real_of_nat_1042 (lo := 100000000000) (hi := grhThreshold q) (by omega) ha (by norm_num)
    (by norm_num at hx1 ⊢; linarith) hx2
    (fun a' ha' hc' n h1 h2 => bmor_w3_mid_nat q a' n hq53 hq105 hodd ha' hc' h1 h2)

end Conjectures.Goldbach.BmorPsiPerQSmall
end
