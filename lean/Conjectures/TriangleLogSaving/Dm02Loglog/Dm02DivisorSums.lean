import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Base

/-! 区间和因子集合上的有限二重和。 -/

open Finset Real
namespace DM02

variable {R : Type*} [AddCommMonoid R] {S : Finset ℕ} {T : ℕ → Finset ℕ}

theorem sum_divisor_swap (hs : ∀ n ∈ S, 0 < n) (hc : ∀ n ∈ S, n.divisors ⊆ S)
    (ht : ∀ a ∈ S, ∀ j, j ∈ T a ↔ a*j ∈ S) (f : ℕ → ℕ → R) :
    (∑ n ∈ S, ∑ a ∈ n.divisors, f a n) = ∑ a ∈ S, ∑ j ∈ T a, f a (a*j) := by
  have ho (n a : ℕ) : n ∈ S ∧ a ∈ n.divisors ↔ n ∈ S.filter (fun u => a ∣ u) ∧ a ∈ S := by
    constructor
    · rintro ⟨hn,ha⟩
      exact ⟨mem_filter.mpr ⟨hn,(Nat.mem_divisors.mp ha).1⟩,hc n hn ha⟩
    · rintro ⟨h,_⟩
      obtain ⟨hn,ha⟩ := mem_filter.mp h
      exact ⟨hn,Nat.mem_divisors.mpr ⟨ha,(hs _ hn).ne'⟩⟩
  rw [sum_comm' ho]
  refine sum_congr rfl fun a ha => ?_
  refine sum_bij' (fun n _ => n/a) (fun j _ => a*j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [ht a ha,Nat.mul_div_cancel' (mem_filter.mp hn).2]
    exact (mem_filter.mp hn).1
  · exact fun j hj => mem_filter.mpr ⟨(ht a ha j).mp hj,dvd_mul_right _ _⟩
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ (hs _ ha)
  · intro n hn
    rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

theorem sum_divisor_interval (X : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 X, ∑ a ∈ n.divisors, f a n) =
      ∑ a ∈ Icc 1 X, ∑ j ∈ Icc 1 (X/a), f a (a*j) := by
  apply sum_divisor_swap (T:=fun a => Icc 1 (X/a)) (fun _ hn => (mem_Icc.mp hn).1)
  · exact fun _ hn _ ha => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors ha,
      (Nat.divisor_le ha).trans (mem_Icc.mp hn).2⟩
  intro a ha j
  have ha0 : 0 < a := (mem_Icc.mp ha).1
  rw [mem_Icc,mem_Icc,Nat.le_div_iff_mul_le ha0,mul_comm j]
  exact and_congr_left fun _ => ⟨Nat.mul_pos ha0,fun h => (Nat.pos_of_mul_pos_left h)⟩

theorem sum_divisor_chain (m : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ m.divisors, ∑ a ∈ n.divisors, f a n) =
      ∑ a ∈ m.divisors, ∑ j ∈ (m/a).divisors, f a (a*j) := by
  apply sum_divisor_swap (T:=fun a => (m/a).divisors) (fun _ hn => Nat.pos_of_mem_divisors hn)
  · exact fun _ hn => Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hn).2 (Nat.mem_divisors.mp hn).1
  intro a ha j
  obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp ha
  have h : 0 < m/a := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd)
    (Nat.pos_of_mem_divisors ha)
  rw [Nat.mem_divisors,Nat.mem_divisors,Nat.dvd_div_iff_mul_dvd hd]
  exact ⟨fun H => ⟨H.1,hm⟩,fun H => ⟨H.1,h.ne'⟩⟩

theorem sum_complement (m : ℕ) (f : ℕ → R) :
    (∑ a ∈ m.divisors, f (m/a)) = ∑ b ∈ m.divisors, f b := by
  have h (a : ℕ) (ha : a ∈ m.divisors) : m/a ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp ha).1,(Nat.mem_divisors.mp ha).2⟩
  have e (a : ℕ) (ha : a ∈ m.divisors) : m/(m/a) = a :=
    Nat.div_div_self (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp ha).2
  exact sum_bij' (fun a _ => m/a) (fun b _ => m/b) h h e e (fun _ _ => rfl)

end DM02
