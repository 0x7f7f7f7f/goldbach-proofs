import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Euler

/- One finite integer accounts for both factors in the truncated Euler product.
Every integer up to the cutoff is on its divisor list. -/

noncomputable section
namespace Annulus.Random
open Finset

def box (T : ℝ) : ℕ := ∏ p ∈ primes T, p ^ N T
def ds (T : ℝ) := (box T).divisors

abbrev Toss (T : ℝ) := ↥(primes T) → Fin (order T)

theorem in_primes {T : ℝ} {p : ℕ} : p ∈ primes T ↔ p.Prime ∧ p ≤ N T := by
  simp only [primes,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem box_ne (T : ℝ) : box T ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (in_primes.mp hp).1.ne_zero

theorem box_factor {T : ℝ} {p : ℕ} (hp : p ∈ primes T) :
    (box T).factorization p = N T := by
  rw [box,Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (in_primes.mp hq).1.ne_zero),sum_eq_single_of_mem p hp]
  · simp [(in_primes.mp hp).1.factorization]
  · intro q hq hne
    simp [(in_primes.mp hq).1.factorization,hne.symm]

theorem factor_zero {T : ℝ} {p : ℕ} (hp : p ∉ primes T) :
    (box T).factorization p = 0 := by
  rw [box,Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (in_primes.mp hq).1.ne_zero)]
  apply sum_eq_zero
  intro q hq
  have hne : q ≠ p := by rintro rfl; contradiction
  simp [(in_primes.mp hq).1.factorization,hne.symm]

theorem pf_box (T : ℝ) : (box T).primeFactors = primes T := by
  ext p
  rw [← Nat.support_factorization,Finsupp.mem_support_iff]
  constructor
  · exact fun h => of_not_not (fun h' => h (factor_zero h'))
  · intro hp
    rw [box_factor hp]
    exact ((in_primes.mp hp).1.pos.trans_le (in_primes.mp hp).2).ne'

lemma factor_small {T : ℝ} {m : ℕ} (hm : m ≤ N T) {p : ℕ} (hp : p.Prime) :
    m.factorization p ≤ N T := by
  exact (Nat.le_mul_of_pos_left _ hp.pos).trans (Nat.mul_factorization_le.trans hm)

lemma small_no_factor {T : ℝ} {m : ℕ} (hm : m ∈ Icc 1 (N T)) {p : ℕ}
    (hp : p ∉ primes T) : m.factorization p = 0 := by
  by_cases h : p.Prime
  · exact Nat.factorization_eq_zero_of_not_dvd fun hd => hp (in_primes.mpr
      ⟨h,(Nat.le_of_dvd (mem_Icc.mp hm).1 hd).trans (mem_Icc.mp hm).2⟩)
  · exact Nat.factorization_eq_zero_of_not_prime m h

theorem small_sub (T : ℝ) : Icc 1 (N T) ⊆ ds T := by
  intro m hm
  refine Nat.mem_divisors.mpr ⟨?_,box_ne _⟩
  rw [← Nat.factorization_le_iff_dvd (Nat.ne_of_gt (mem_Icc.mp hm).1) (box_ne T),
    Finsupp.le_def]
  intro p
  by_cases hp : p ∈ primes T
  · rw [box_factor hp]
    exact factor_small (mem_Icc.mp hm).2 (in_primes.mp hp).1
  · rw [small_no_factor hm hp]; exact Nat.zero_le _

def chip {T : ℝ} (draw : Toss T) (n : ℕ) : ℂ :=
  ∏ p : ↥(primes T), root T (draw p) ^ n.factorization p.val

lemma chip_one {T : ℝ} (draw : Toss T) : chip draw 1 = 1 := by simp [chip]

lemma chip_mul {T : ℝ} (draw : Toss T) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    chip draw (m*n) = chip draw m * chip draw n := by
  simp only [chip,Nat.factorization_mul hm hn,Finsupp.add_apply,pow_add,prod_mul_distrib]

lemma chip_prime {T : ℝ} (draw : Toss T) (p : ↥(primes T)) :
    chip draw p.val = root T (draw p) := by
  unfold chip
  rw [prod_eq_single p]
  · simp [(in_primes.mp p.property).1.factorization]
  · intro q _ hne
    have hne' : p.val ≠ q.val := fun he => hne (Subtype.ext he.symm)
    simp [(in_primes.mp p.property).1.factorization,hne'.symm]
  · simp

lemma chip_norm {T : ℝ} (draw : Toss T) (n : ℕ) : ‖chip draw n‖ = 1 := by
  simp [chip,norm_prod,root,e_norm]

end Annulus.Random
