import Conjectures.Goldbach.RoughShiftUniformCost.Part006
import Conjectures.Goldbach.RoughShiftUniformCost.Part008

/-! 剔除 N 的素因子，保留完整的奇异级数修正。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def oddPrefix (z : ℕ) := (range (z+1)).filter fun p => p.Prime ∧ Odd p
def sieving (N : ℕ) := (oddPrefix (cutoff N)).filter fun p => ¬p ∣ N

def euler (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - 1 / ((p:ℝ)-1))

theorem prefix_mem {z p : ℕ} (hp : p ∈ oddPrefix z) :
    p.Prime ∧ 2 < p ∧ p ≤ z := by
  obtain ⟨hr,prime,odd⟩ := mem_filter.mp hp
  have := prime.two_le
  have := Nat.odd_iff.mp odd
  exact ⟨prime,by omega,Nat.le_of_lt_succ (mem_range.mp hr)⟩

theorem sieve_mem {N p : ℕ} (hp : p ∈ sieving N) :
    p.Prime ∧ 2 < p ∧ p ≤ cutoff N := prefix_mem (mem_filter.mp hp).1

theorem euler_nonneg {P : Finset ℕ} (h : ∀ p ∈ P, 2 < p) : 0 ≤ euler P := by
  refine prod_nonneg fun p hp => ?_
  have ht : (2:ℝ) < p := by exact_mod_cast h p hp
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))

theorem euler_correction {N : ℕ} (hn : 0 < N) :
    euler (sieving N) ≤ euler (oddPrefix (cutoff N)) * correction N := by
  let P := oddPrefix (cutoff N)
  let T := P.filter fun p => p ∣ N
  let f (p : ℕ) := ((p:ℝ)-1) / ((p:ℝ)-2)
  have hT : T ⊆ N.primeFactors.filter (fun p => 2 < p) := by
    intro p hp
    obtain ⟨hp',hd⟩ := mem_filter.mp hp
    have h := prefix_mem hp'
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h.1,hd,hn.ne'⟩,h.2.1⟩
  have hf (p : ℕ) (hp : 2 < p) : 1 ≤ f p := by
    have h : (2:ℝ) < p := by exact_mod_cast hp
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hc : ∏ p ∈ T, f p ≤ correction N := by
    refine prod_le_prod_of_subset_of_one_le₀ hT ?_ ?_
    · exact fun p hp => zero_le_one.trans (hf _ (mem_filter.mp (hT hp)).2)
    · exact fun p hp _ => hf _ (mem_filter.mp hp).2
  have cancel : euler T * ∏ p ∈ T, f p = 1 := by
    rw [euler,← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp (hT hp)).2
    have ha : 0 < (p:ℝ)-1 := by linarith
    have hb : 0 < (p:ℝ)-2 := by linarith
    unfold f
    field_simp
    ring
  have split : euler P = euler T * euler (sieving N) :=
    (prod_filter_mul_prod_filter_not P (fun p => p ∣ N) (fun p => 1-1/((p:ℝ)-1))).symm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc
    (euler_nonneg fun _ h => (prefix_mem h).2.1))
  change euler (sieving N) ≤ euler P * _
  rw [split,mul_comm (euler T),mul_assoc,cancel,mul_one]

theorem twins_nat : twins =
    ∏' n : ℕ, (1 - if n.Prime ∧ 2 < n then 1 / ((n:ℝ)-1)^2 else 0) := by
  let f (n : ℕ) : ℝ := 1 - if n.Prime ∧ 2 < n then 1 / ((n:ℝ)-1)^2 else 0
  have hs : Function.mulSupport f ⊆ {n : ℕ | n.Prime} := by
    intro n hn
    change f n ≠ 1 at hn
    by_contra hp
    change ¬n.Prime at hp
    simp [f,hp] at hn
  apply Eq.trans _ (tprod_subtype_eq_of_mulSupport_subset hs)
  unfold twins
  refine tprod_congr fun p => ?_
  by_cases h : 2 < p.1 <;> simp [f,p.property,h]

theorem cover_eq {D m : ℕ} {w : ℕ → ℝ} (hm : 0 < m)
    (hs : ∀ d, w d ≠ 0 → d ∈ moduli D) :
    cover D w m = ∑ d ∈ m.divisors, w d := by
  rw [cover,← sum_filter]
  refine sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hm.ne'⟩) ?_
  intro d hd hn
  by_contra hne
  exact hn (mem_filter.mpr ⟨hs d hne,(Nat.mem_divisors.mp hd).1⟩)

theorem majorant_of_sandwich {N : ℕ} {w : ℕ → ℝ} (hn : 2 ≤ N)
    (ha : ∀ d, |w d| ≤ 1)
    (hs : ∀ d, w d ≠ 0 → d ∈ moduli (level N) ∧ d.primeFactors ⊆ sieving N)
    (hb : ∀ m : ℕ, m ≠ 0 → (if ∀ p ∈ sieving N, ¬p ∣ m then (1:ℝ) else 0) ≤
      ∑ d ∈ m.divisors, w d) : Majorant N (level N) w := by
  have he (m : ℕ) (h : 0 < m) := cover_eq h (fun d hd => (hs d hd).1)
  refine ⟨fun d _ => ha d,?_,?_,?_⟩
  · intro d hd hw
    have hd' : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    apply Nat.coprime_of_dvd'
    intro p hp hpn hpd
    have h := (hs d hw).2 (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd'.ne'⟩)
    exact ((mem_filter.mp h).2 hpn).elim
  · intro m hm
    rw [he m hm]
    apply le_trans _ (hb m hm.ne')
    split <;> norm_num
  · intro m hm
    have hm' : 0 < m := by have := rough_range hm; omega
    have hav : ∀ p ∈ sieving N, ¬p ∣ m := by
      intro p hp hd
      have hp' := sieve_mem hp
      have hge : (N:ℝ)^alpha ≤ (p:ℝ) := (mem_filter.mp hm).2 p
        (Nat.mem_primeFactors.mpr ⟨hp'.1,hd,hm'.ne'⟩)
      exact (cutoff_lt hn).not_ge (hge.trans (Nat.cast_le.mpr hp'.2.2))
    rw [he m hm']
    simpa only [ite_eq_left hav] using hb m hm'.ne'

end
end UniformCostResearch.RoughShift
