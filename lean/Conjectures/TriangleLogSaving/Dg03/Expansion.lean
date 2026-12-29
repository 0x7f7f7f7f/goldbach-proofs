import Conjectures.TriangleLogSaving.Dg03.Transfer

namespace Dg03

open Finset
noncomputable section
variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

def gap (J : Finset ℕ) (a : ℕ → ℝ) {j : ℕ}
    (i : Option (Fin j)) (h z : ℤ) : ℝ :=
  match i with
  | none => lift J a z
  | some i => lift J (fun _ => 1) z - if h ∈ Icc 1 ((i.val:ℤ)+1) then 1 else 0

lemma gap_bound {j : ℕ} {a : ℕ → ℝ} (ha : bounded J a)
    (i : Option (Fin j)) (h z : ℤ) : |gap J a i h z| ≤ 1 := by
  cases i with
  | none =>
    simp only [gap, lift]
    split
    · next t => exact ha _ t.2
    · norm_num
  | some i =>
    simp only [gap, lift]
    split_ifs <;> norm_num

lemma kW (u : Large N) : K N ≤ W N := by
  apply (kR _).trans
  exact Nat.le_mul_of_pos_right _ (pow_pos (by have := u.r10; have := rL N; omega) _)

lemma step_indicator (u : Large N) {j : ℕ} (hj : j+1 ≤ K N) (i : Fin j) :
    (∑ h ∈ steps N, if h ∈ Icc 1 ((i.val:ℤ)+1) then (1:ℝ) else 0) = i.val + 1 := by
  have inc : Icc 1 ((i.val:ℤ)+1) ⊆ steps N := by
    intro h hh
    obtain ⟨a,b⟩ := mem_Icc.mp hh
    have := kW u
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr (by omega)⟩
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr inc,
    sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have he : ((i.val:ℤ) + 1 + 1 - 1).toNat = i.val+1 := by omega
  rw [he]
  push_cast
  rfl

lemma row_expand (u : Setup N J ν) {p x j : ℕ} (hp : p ∈ primes J.card)
    (hx : x ∈ X N) (hj : j+1 ≤ K N) (a : ℕ → ℝ) :
    row J j a p x =
      ∑ q : Option (Fin j) → steps N, ∏ i, gap J a i (q i).val (x+(q i).val*p) := by
  classical
  rw [← Fintype.prod_sum (κ := fun _ => ↥(steps N))
    (fun (i : Option (Fin j)) (h : steps N) => gap J a i h.val (x+h.val*p))]
  rw [Fintype.prod_option, row, wt]
  congr 1
  · change _ = ∑ h : steps N, lift J a (x+h.val*p)
    rw [sum_coe_sort (steps N) (fun h => lift J a (x+h*p)), shift_sum_erase u hx hp]
  · refine prod_congr rfl fun i _ => ?_
    rw [sum_coe_sort (steps N) (fun h => gap J a (some i) h (x+h*p))]
    simp only [gap, sum_sub_distrib, shift_sum_erase u hx hp, step_indicator u.toLarge hj,
      sum_const, nsmul_eq_mul, mul_one]

lemma total_expand (u : Setup N J ν) {j : ℕ} (hj : j+1 ≤ K N)
    {a w : ℕ → ℝ} (ha : bounded J a) (hw : bounded (primes J.card) w) :
    ∃ F : (Option (Fin j) → steps N) → ℕ → ℝ,
      (∀ q, Atom N (primes J.card) (F q)) ∧
      ∀ x ∈ X N, total J j a w x = ∑ q, F q x := by
  classical
  let F (q : Option (Fin j) → steps N) (x : ℕ) :=
    ∑ p ∈ primes J.card, w p * ∏ i, gap J a i (q i).val (x+(q i).val*p)
  refine ⟨F, ?_, ?_⟩
  · intro q
    refine ⟨Option (Fin j), inferInstance, by simpa using hj, fun i => (q i).val,
      fun i => gap J a i (q i).val, w, fun i => (q i).property,
      fun i z => gap_bound ha _ _ _, hw, fun _ => rfl⟩
  · intro x hx
    unfold F
    rw [sum_comm]
    exact sum_congr rfl fun p hp => by rw [row_expand u hp hx hj, mul_sum]

lemma count_steps (u : Large N) {j : ℕ} (hj : j+1 ≤ K N) :
    (Fintype.card (Option (Fin j) → steps N) : ℝ)^2 ≤ (L N:ℝ)^(8 * K N) := by
  classical
  have hl := u.l
  have hs : ((steps N).card : ℝ) ≤ (L N:ℝ)^4 := by
    rw [steps_card,Nat.cast_mul,Nat.cast_ofNat,pow_succ' (L N:ℝ) 3]
    exact mul_le_mul (by linarith) (by exact_mod_cast Wle N) (by positivity) (by positivity)
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_coe, Nat.cast_pow]
  calc
    _ ≤ (((L N:ℝ)^4) ^ (j+1))^2 := by gcongr
    _ = (L N:ℝ)^(8 * (j+1)) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

lemma Setup.Sbound (u : Setup N J ν) : (N:ℝ) ≤ (primes J.card).card * (L N:ℝ)^5 := by
  apply u.Nbound.trans
  have hl := u.lp
  calc
    _ ≤ ((primes J.card).card * ((L N:ℝ)*L N)) * ((L N:ℝ) * (L N:ℝ)^2) := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact u.Sge.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right u.cl hl.le) (by positivity))
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rL _)) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
lemma expansion_scalar (u : Setup N J ν) {j : ℕ} (hj : j+1 ≤ K N) :
    (Fintype.card (Option (Fin j) → steps N) : ℝ)^2 * (4 * err N) ≤
      (N:ℝ) * ((primes J.card).card:ℝ)^2 / C N ^ 30 := by
  have hl := u.lp
  have hc := u.cp
  have ht := u.l
  rw [err, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (N:ℝ) * ((N:ℝ)^2 * (Fintype.card (Option (Fin j) → steps N) : ℝ)^2 *
        4 * C N ^ 30) := by ring
    _ ≤ (N:ℝ) * ((((primes J.card).card:ℝ) * (L N:ℝ)^5)^2 *
        (L N:ℝ)^(8 * K N) * L N * (L N:ℝ)^30) := by
      have ht' : (4:ℝ) ≤ L N := by linarith
      have h₁ := u.Sbound
      have h₂ := count_steps u.toLarge hj
      have h₃ := u.cl
      gcongr
    _ = (N:ℝ) * ((primes J.card).card:ℝ)^2 * (L N:ℝ)^(8 * K N + 41) := by
      rw [pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by linarith) (by have := u.kg; omega)) (by positivity)

lemma transfer (u : Setup N J ν) (hν : Mixing N ν) {j : ℕ} (hj : j+1 ≤ K N)
    {a w : ℕ → ℝ} (ha : bounded J a) (hw : bounded (primes J.card) w) :
    (∑ x ∈ X N, ν x * (ctr N (total J j a w) x)^2) ≤
      2 * ((N:ℝ) * ((primes J.card).card:ℝ)^2 / C N ^ 30) := by
  obtain ⟨F, hF, he⟩ := total_expand u hj ha hw
  have hb := (le_abs_self _).trans ((sum_pair u hν F hF he).trans (expansion_scalar u hj))
  have ht := ambient u hj ha hw
  let g := ctr N (total J j a w)
  have e : (∑ x ∈ X N, ν x * (g x)^2) = pair N ν g g + en N g := by
    rw [pair, en, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e, two_mul]
  exact add_le_add hb ht

end
end Dg03
