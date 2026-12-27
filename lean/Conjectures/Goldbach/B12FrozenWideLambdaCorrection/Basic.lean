import Conjectures.Goldbach.B12FrozenWideLambdaCorrection.Defs

open Finset MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace FWL

theorem fw_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp only [E, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem fw_conj (x : ℝ) : conj (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj, map_ofNat]

theorem fw_norm (x : ℝ) : ‖E x‖ = 1 := by simp [E, Complex.norm_exp]

theorem fw_zero : E 0 = 1 := by simp [E]

theorem fw_nat (k : ℕ) : E k = 1 := by
  unfold E
  convert Complex.exp_nat_mul_two_pi_mul_I k using 2
  push_cast
  ring

theorem fw_pow (x : ℝ) (k : ℕ) : E x ^ k = E (x * k) := by
  induction k with
  | zero => simp [fw_zero]
  | succ k ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one, fw_add]

theorem fw_cont : Continuous E := by unfold E; fun_prop

theorem units_card (q : ℕ) : (units q).card = q.totient := by
  rw [Nat.totient_eq_card_coprime]
  unfold units
  congr 1
  ext x
  simp only [mem_filter, mem_range]
  exact and_congr_right (fun _ => Nat.coprime_comm)

theorem units_le (q : ℕ) : (units q).card ≤ q :=
  (units_card q).le.trans (Nat.totient_le q)

theorem unit_mem {q r : ℕ} (hr : r ∈ units q) : r < q ∧ Nat.Coprime r q :=
  ⟨mem_range.mp (mem_filter.mp hr).1, (mem_filter.mp hr).2⟩

theorem z_norm (q a r : ℕ) : ‖Z q a r‖ = 1 := fw_norm _

theorem z_mod {q : ℕ} (hq : 0 < q) (m r : ℕ) : Z q (m % q) r = Z q m r := by
  have h : (m % q : ℕ) + (q : ℝ) * ((m / q : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.mod_add_div m q
  unfold Z
  conv_rhs => rw [← h, add_mul, fw_add]
  rw [show (q : ℝ) * ((m / q : ℕ) : ℝ) * (r / (q : ℝ)) =
      (((m / q * r : ℕ)) : ℝ) by push_cast; field_simp, fw_nat, mul_one]

theorem z_swap (q a r : ℕ) : Z q a r = Z q r a := by
  unfold Z
  congr 1
  ring

theorem z_product (q a b r : ℕ) : Z q (a * b) r = Z q a (b * r) := by
  unfold Z
  congr 1
  push_cast
  ring

theorem z_mod_right {q : ℕ} (hq : 0 < q) (m r : ℕ) : Z q m (r % q) = Z q m r := by
  rw [z_swap, z_mod hq, z_swap]

theorem z_perm {q r : ℕ} (hr : r ∈ units q) (a : ℕ) :
    ∑ b ∈ units q, Z q (a * b) r = ram q a := by
  obtain ⟨hqr,hcr⟩ := unit_mem hr
  have hq : 0 < q := by omega
  let p := fun b : ℕ => b * r % q
  have hp : Set.InjOn p ↑(units q) := by
    intro b hb c hc he
    exact (Nat.ModEq.cancel_right_of_coprime hcr.symm he).eq_of_lt_of_lt
      (unit_mem hb).1 (unit_mem hc).1
  have he : (units q).image p = units q := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hp).ge
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    change Nat.gcd (x * r % q) q = 1
    rw [← Nat.gcd_rec]
    exact ((unit_mem hx).2.mul_left hcr).symm
  unfold ram
  conv_rhs => rw [← he, sum_image hp]
  exact sum_congr rfl fun b _ => by rw [z_product, show p b = b * r % q by rfl, z_mod_right hq]

theorem ram_card (q a : ℕ) : ‖ram q a‖ ≤ q.totient := by
  unfold ram
  apply (norm_sum_le _ _).trans
  simp [z_norm, units_card]

theorem ram_ratio {q : ℕ} (hq : 0 < q) (a : ℕ) : ‖ram q a / q.totient‖ ≤ 1 := by
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hq), one_mul]
  exact ram_card _ _

def R (n q m : ℕ) : ℂ := ∑ r ∈ units q, Z q m r * conj (Z q n r)

theorem r_le (n q m : ℕ) : ‖R n q m‖ ≤ (q : ℝ) := by
  unfold R
  apply (norm_sum_le _ _).trans
  simpa [norm_mul, z_norm] using (Nat.cast_le (α := ℝ)).mpr (units_le q)

theorem r_mod {q : ℕ} (hq : 0 < q) (n a m : ℕ) : R n q (a * (m % q)) = R n q (a * m) := by
  unfold R
  refine sum_congr rfl fun r _ => ?_
  rw [mul_comm a, z_product, z_mod hq, ← z_product, mul_comm m]

theorem r_perm (n q a : ℕ) :
    ∑ b ∈ units q, R n q (a * b) = ram q a * conj (ram q n) := by
  unfold R
  rw [sum_comm, show ram q n = ∑ r ∈ units q, Z q n r by rfl, map_sum, mul_sum]
  exact sum_congr rfl fun r hr => by rw [← sum_mul, z_perm hr]

theorem f_zero (n lo hi : ℕ) : f n lo hi 0 = 0 := by simp [f]

theorem s_eq (n lo hi : ℕ) (t : ℝ) :
    S n (f n lo hi) t = ∑ m ∈ Icc 1 n, (f n lo hi m : ℂ) * E (m * t) := by
  have h : range (n + 1) = insert 0 (Icc 1 n) := by ext x; simp; omega
  simp [S, h, f_zero]

end FWL
