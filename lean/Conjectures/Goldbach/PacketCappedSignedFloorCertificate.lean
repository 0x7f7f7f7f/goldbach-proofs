import Mathlib

theorem Conjectures.Goldbach.PacketCappedSignedFloorCertificate : (∀ (n k q a : ℕ) (t : ℝ), 2 ≤ n → Even n → Nat.Prime k → k ≤ n → k ^ 3 ≤ n → 1 ≤ q → q ≤ ((Nat.log 2 (n + 2)) ^ 2) → a ≤ q → Nat.Coprime a q → |t - (a : ℝ) / (q : ℝ)| ≤ (((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)) → 2 ≤ n ∧ Even n ∧ n % 2 = 0 ∧ Nat.Prime k ∧ 2 ≤ k ∧ k ≤ n ∧ k < n + 1 ∧ k ^ 3 ≤ n ∧ (if Nat.Prime k then Real.log (k : ℝ) else 0) = Real.log (k : ℝ) ∧ 0 < (if Nat.Prime k then Real.log (k : ℝ) else 0) ∧ 0 ≤ (if Nat.Prime k then Real.log (k : ℝ) else 0) ∧ (if Nat.Prime k then Real.log (k : ℝ) else 0) ≤ Real.log (n : ℝ) ∧ (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0) = (if Nat.Prime k then Real.log (k : ℝ) else 0) ∧ ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) = 0 ∧ (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0) + ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) = (if Nat.Prime k then Real.log (k : ℝ) else 0) ∧ 0 ≤ (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0) ∧ 0 ≤ ((if Nat.Prime k then Real.log (k : ℝ) else 0) - (if k ^ 3 ≤ n then (if Nat.Prime k then Real.log (k : ℝ) else 0) else 0)) ∧ 1 ≤ (max 1 (Nat.log 2 n / 2)) ∧ (1 : ℝ) ≤ ((max 1 (Nat.log 2 n / 2)) : ℝ) ∧ 0 < ((max 1 (Nat.log 2 n / 2)) : ℝ) ∧ |((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ))| ≤ 1 ∧ -1 ≤ ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) ∧ ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) ≤ 1 ∧ min ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) (1 / 2) ≤ 1 / 2 ∧ min ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) (1 / 2) ≤ ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) ∧ -1 ≤ min ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) (1 / 2) ∧ |min ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) (1 / 2)| ≤ 1 ∧ (min ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) (1 / 2) = ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) ∨ min ((∑ j ∈ Finset.range (max 1 (Nat.log 2 n / 2)), Real.cos (2 * Real.pi * (2 : ℝ) ^ (j + 1) * t)) / ((max 1 (Nat.log 2 n / 2)) : ℝ)) (1 / 2) = 1 / 2) ∧ 1 ≤ q ∧ q ≤ ((Nat.log 2 (n + 2)) ^ 2) ∧ a ≤ q ∧ Nat.Coprime a q ∧ 0 < q ∧ (0 : ℝ) ≤ (a : ℝ) / (q : ℝ) ∧ (a : ℝ) / (q : ℝ) ≤ 1 ∧ |t - (a : ℝ) / (q : ℝ)| ≤ (((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)) ∧ (0 : ℝ) ≤ (((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)) ∧ |t| ≤ 1 + (((Nat.log 2 (n + 2)) ^ 2) : ℝ) / ((q : ℝ) * (n : ℝ)) ∧ -(n : ℝ) / 1152 ≤ 0 ∧ (∃ d : ℕ, k + d = n)) := by
  intro n k q a t hn he hk hkn hc hq hq' ha hcop hnear
  let m := max 1 (Nat.log 2 n / 2)
  let f := fun j : ℕ => Real.cos (2 * Real.pi * (2:ℝ)^(j+1) * t)
  let b := max 1 ((Nat.log 2 n:ℝ)/2)
  let w := (∑ j ∈ Finset.range m, f j) / b
  have hm : 1 ≤ m := le_max_left _ _
  have hm' : (1:ℝ) ≤ b := le_max_left _ _
  have hmb : (m:ℝ) ≤ b := by
    unfold m b
    rw [Nat.cast_max,Nat.cast_one]
    refine max_le_max le_rfl ?_
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast Nat.div_mul_le_self (Nat.log 2 n) 2
  have hpos := zero_lt_one.trans_le hm'
  have hw : |w| ≤ 1 := by
    unfold w
    rw [abs_div,abs_of_pos hpos,div_le_iff₀ hpos,one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ hmb
    simpa using Finset.sum_le_sum (s:=Finset.range m)
      (f:=fun j => |f j|) (g:=fun _ => (1:ℝ)) (fun j _ => Real.abs_cos_le_one _)
  have hw' := abs_le.mp hw
  have hp : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk.one_lt)
  have hkp : Real.log k ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast hk.pos) (by exact_mod_cast hkn)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have har : (a:ℝ)/q ≤ 1 := (div_le_one hq0).mpr (by exact_mod_cast ha)
  have hao : 0 ≤ (a:ℝ)/q := by positivity
  have hmin : -1 ≤ min w (1/2) := le_min hw'.1 (by norm_num)
  have ht := (abs_sub_le t ((a:ℝ)/q) 0)
  rw [sub_zero,sub_zero,abs_of_nonneg hao] at ht
  simp only [ite_eq_left hk,ite_eq_left hc,sub_self,add_zero]
  exact ⟨hn,he,Nat.even_iff.mp he,hk,hk.two_le,hkn,by omega,hc,True.intro,hp,hp.le,hkp,True.intro,True.intro,True.intro,
    hp.le,le_rfl,hm,hm',hpos,hw,hw'.1,hw'.2,min_le_right _ _,min_le_left _ _,hmin,
    abs_le.mpr ⟨hmin,(min_le_left _ _).trans hw'.2⟩,min_choice _ _,hq,hq',ha,hcop,hq,hao,har,hnear,
    by positivity,by linarith only [ht,hnear,har],div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by norm_num),⟨n-k,by omega⟩⟩
