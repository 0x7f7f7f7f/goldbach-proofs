import Conjectures.TriangleLogSaving.Rv02.Rotation
import Conjectures.TriangleLogSaving.Rv03.Couple

noncomputable section
namespace TriangleRv02
open MeasureTheory Finset PrimeRows TriangleRv03
variable {K p q n : ℕ}

def oldTurn (p : ℕ) (d : ℕ → ℝ) : ℕ → ℝ :=
  fun n => if p ∣ n then d n + Real.pi else d n

def newTurn (p : ℕ) (a : ℝ) (d : ℕ → ℝ) : ℕ → ℝ :=
  fun n => d n + 2 * Real.pi * ((n.factorization p : ℝ) * a)

lemma vf (hp : p.Prime) (hn : 0 < n) : n.factorization p ≠ 0 ↔ p ∣ n := by
  rw [← Finsupp.mem_support_iff, Nat.support_factorization]
  rw [Nat.mem_primeFactors]
  simp [hp,hn.ne']

lemma move_coord {j : ℕ} (p : ℕ) (a : ℝ) (x : X K) (hj : j ≤ K) :
    coord (rotate p a x) j =
      if p ∣ j then circleStep a (coord x j) else coord x j := by
  simp only [coord, rotate, Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)]

lemma old_sum (hp : p.Prime) (hk : p ≤ K) (a : ℝ) (x : X K) (n : ℕ) :
    (∑ j ∈ P (p-1), (n.factorization j:ℝ)*coord (rotate p a x) j) =
      ∑ j ∈ P (p-1), (n.factorization j:ℝ)*coord x j := by
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨h₁,h₂⟩ := PrimeRows.mem.mp hj
  have hn : ¬p ∣ j := fun h => by
    have := Nat.le_of_dvd h₁.pos h
    have := hp.pos
    omega
  rw [move_coord p a x (by omega : j ≤ K), ite_eq_right hn]

lemma agree (hp : p.Prime) (hd : ¬p ∣ n) (x : X K) :
    angle p x n = angle (p-1) x n := by
  have hf := Nat.factorization_eq_zero_of_not_dvd hd
  simp only [angle, rough, smooth, prime_break hp, sum_insert (prime_new hp),
    prod_insert (prime_new hp),hf,Nat.cast_zero,zero_mul,zero_add,pow_zero,one_mul] <;> rfl

lemma old_phase (hp : p.Prime) (hk : p ≤ K) (d : ℕ → ℝ) (x : X K)
    (hn : n ∈ Icc 1 K) :
    ∃ m : ℤ, usual (p-1) (oldTurn p d) x n =
      usual (p-1) d (rotate p (1/2) x) n + 2 * Real.pi * m := by
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have hr : p ∣ rough (p-1) n ↔ p ∣ n := by
    rw [← vf hp (r_pos (p-1) hn₁), r_fact (p-1) hn₁, ite_eq_right (prime_new hp),
        vf hp hn₁]
  have hrk := (r_le (p-1) n).trans hn₂
  simp only [usual, Pi.add_apply, angle, old_sum hp hk, oldTurn,
    move_coord p (1/2) x hrk,hr]
  by_cases hd : p ∣ n
  · have h₁ : rough (p-1) n ≠ 1 := by
      intro he
      exact hp.not_dvd_one (he ▸ hr.mpr hd)
    obtain ⟨m,hm⟩ := circleStep_eq (1/2) (coord x (rough (p-1) n))
    refine ⟨m,?_⟩
    rw [ite_eq_left hd,ite_eq_right h₁,ite_eq_right h₁,ite_eq_left hd]
    linear_combination 2*Real.pi*hm
  · refine ⟨0,?_⟩
    simp [hd]

lemma new_phase (hp : p.Prime) (hk : p ≤ K) (a : ℝ) (d : ℕ → ℝ) (x : X K)
    (hn : n ∈ Icc 1 K) :
    ∃ m : ℤ, usual p (newTurn p a d) x n =
      usual p d (rotate p a x) n + 2 * Real.pi * m := by
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have hr : ¬p ∣ rough p n := fun h => (r_free p hn₁ p hp h).false
  have hrk := (r_le p n).trans hn₂
  obtain ⟨m,hm⟩ := circleStep_eq a (coord x p)
  refine ⟨(n.factorization p:ℤ) * m,?_⟩
  simp only [usual, Pi.add_apply, angle, prime_break hp, sum_insert (prime_new hp),
    old_sum hp hk, newTurn, move_coord p a x hrk, ite_eq_right hr,
    move_coord p a x hk, ite_eq_left (dvd_refl p)]
  push_cast
  linear_combination 2*Real.pi*(n.factorization p:ℝ)*hm

end TriangleRv02
end
