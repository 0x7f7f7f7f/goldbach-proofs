import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Basic

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace FWL

theorem f_expand (n lo hi x : ℕ) (g : ℕ → ℂ) :
    ∑ m ∈ Icc 1 x, (f n lo hi m : ℂ) * g m =
    ∑ a ∈ Ioc lo hi, (wt n a : ℂ) *
      ∑ k ∈ Ioc (U n) (x / a), (Mang k : ℂ) * g (a * k) := by
  simp only [f, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_sum]
  rw [sum_sigma', sum_sigma']
  apply sum_nbij'
    (fun v : Sigma (fun _ : ℕ => ℕ) => (⟨v.2, v.1 / v.2⟩ : Sigma (fun _ : ℕ => ℕ)))
    (fun v : Sigma (fun _ : ℕ => ℕ) => (⟨v.1 * v.2, v.1⟩ : Sigma (fun _ : ℕ => ℕ)))
  · rintro ⟨m,a⟩ hm
    obtain ⟨hm,ha⟩ := mem_sigma.mp hm
    obtain ⟨hd,hlo,hhi,hk⟩ := mem_filter.mp ha
    have ha0 := Nat.pos_of_mem_divisors hd
    have hdv := Nat.dvd_of_mem_divisors hd
    refine mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hlo,hhi⟩, mem_Ioc.mpr ⟨hk,?_⟩⟩
    exact (Nat.le_div_iff_mul_le ha0).mpr (by rw [Nat.div_mul_cancel hdv]; exact (mem_Icc.mp hm).2)
  · rintro ⟨a,k⟩ hk
    obtain ⟨ha,hk⟩ := mem_sigma.mp hk
    obtain ⟨hal,hau⟩ := mem_Ioc.mp ha
    obtain ⟨hkl,hku⟩ := mem_Ioc.mp hk
    have ha0 : 0 < a := Nat.zero_lt_of_lt hal
    have hk0 : 0 < k := Nat.zero_lt_of_lt hkl
    have hp := Nat.mul_pos ha0 hk0
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,?_⟩, mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right a k, hp.ne'⟩,hal,hau,?_⟩⟩
    · simpa only [mul_comm] using (Nat.le_div_iff_mul_le ha0).mp hku
    · simpa only [Nat.mul_div_cancel_left _ ha0] using hkl
  · rintro ⟨m,a⟩ hm
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hm).2).1
    change (⟨a * (m / a), a⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨m,a⟩
    rw [Nat.mul_div_cancel' hd]
  · rintro ⟨a,k⟩ hk
    have ha0 : 0 < a := Nat.zero_lt_of_lt (mem_Ioc.mp (mem_sigma.mp hk).1).1
    change (⟨a, a * k / a⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨a,k⟩
    rw [Nat.mul_div_cancel_left _ ha0]
  · rintro ⟨m,a⟩ hm
    have hd := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp hm).2).1
    dsimp
    rw [Nat.mul_div_cancel' hd, mul_assoc]

theorem full_residue_sum {q : ℕ} (hq : 0 < q) (y : ℕ) (g : ℕ → ℂ)
    (hg : ∀ k, g (k % q) = g k) :
    ∑ k ∈ Icc 1 y, (Mang k : ℂ) * g k =
    ∑ b ∈ range q, (err q b y : ℂ) * g b +
      (y : ℂ) * ((∑ b ∈ units q, g b) / q.totient) := by
  have hs : ∑ k ∈ Icc 1 y, (Mang k : ℂ) * g k =
      ∑ b ∈ range q, ((∑ k ∈ (Icc 1 y).filter (fun k => k % q = b), Mang k : ℝ) : ℂ) * g b := by
    simp only [Complex.ofReal_sum, sum_mul, sum_filter, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul]
    rw [sum_comm (s := range q)]
    apply sum_congr rfl
    intro k _
    rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.mod_lt k hq)), hg]
  rw [hs]
  simp only [err, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
  rw [← sub_eq_iff_eq_add, sub_right_inj]
  symm
  unfold units
  rw [sum_filter]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_zero, ite_mul, zero_mul]
  rw [← mul_div_assoc, mul_sum, sum_div]
  exact sum_congr rfl fun b _ => by split_ifs <;> ring

def blockErr (n q x a : ℕ) (g : ℕ → ℂ) (c : ℂ) :=
  (∑ b ∈ range q, (err q b (x / a) : ℂ) * g (a * b)) +
  ((((x / a : ℕ) : ℂ) - (x : ℂ) / a) * c -
    ∑ k ∈ Icc 1 (min (U n) (x / a)), (Mang k : ℂ) * g (a * k))

theorem truncated_sum (n q x a : ℕ) (hq : 0 < q) (g : ℕ → ℂ) (c : ℂ)
    (hg : ∀ k, g (a * (k % q)) = g (a * k))
    (hc : (∑ b ∈ units q, g (a * b)) / q.totient = c) :
    (∑ k ∈ Ioc (U n) (x / a), (Mang k : ℂ) * g (a * k)) =
    blockErr n q x a g c + (x : ℂ) / a * c := by
  let v := fun k : ℕ => (Mang k : ℂ) * g (a * k)
  have hp : (Icc 1 (min (U n) (x / a))) ∪ (Ioc (U n) (x / a)) = Icc 1 (x / a) := by
    ext k; simp only [mem_union,mem_Icc,mem_Ioc]; omega
  have hd : Disjoint (Icc 1 (min (U n) (x / a))) (Ioc (U n) (x / a)) := by
    rw [disjoint_left]; simp only [mem_Icc,mem_Ioc]; omega
  have he := full_residue_sum hq (x / a) (fun k => g (a * k)) hg
  rw [← hp, sum_union hd, hc] at he
  unfold blockErr
  linear_combination he

theorem f_model (n q lo hi x : ℕ) (hq : 0 < q) (g : ℕ → ℂ) (c : ℂ)
    (hg : ∀ a k, g (a * (k % q)) = g (a * k))
    (hc : ∀ a, (∑ b ∈ units q, g (a * b)) = ram q a * c) :
    (∑ m ∈ Icc 1 x, (f n lo hi m : ℂ) * g m) =
    (∑ a ∈ Ioc lo hi, (wt n a : ℂ) *
      blockErr n q x a g (ram q a / q.totient * c)) +
    (x : ℂ) * D n lo hi q * c := by
  rw [f_expand, D, mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [truncated_sum n q x a hq g (ram q a / q.totient * c) (hg a)
    (by rw [hc]; ring)]
  ring

theorem f_model_z (n q lo hi x r : ℕ) (hq : 0 < q) (hr : r ∈ units q) :
    (∑ m ∈ Icc 1 x, ((f n lo hi m : ℂ) * Z q m r - D n lo hi q)) =
    (∑ a ∈ Ioc lo hi, (wt n a : ℂ) *
      blockErr n q x a (fun k => Z q k r) (ram q a / q.totient)) := by
  have he := f_model n q lo hi x hq (fun k => Z q k r) 1
    (by intro a k; rw [mul_comm a, z_product, z_mod hq, ← z_product, mul_comm k])
    (fun a => by rw [z_perm hr, mul_one])
  simp only [mul_one] at he
  rw [sum_sub_distrib, he, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, add_sub_cancel_right]

end FWL
