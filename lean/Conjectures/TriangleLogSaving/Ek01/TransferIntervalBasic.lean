import Conjectures.TriangleLogSaving.Ek01.SmallMod
import Mathlib.Tactic.Ring

/-!
Residue classes in a short interval. The interval is strictly below the
modulus, so counting via the natural representative introduces no wraparound.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace EK01

def slab (X A t : ℕ) : Prop := X ≤ A * t ∧ A * t ≤ 2 * X ∧ 2 * (A * t) ≤ 3 * X ∧ t % Q = 1

instance slabDecidable (X A t : ℕ) : Decidable (slab X A t) := by
  unfold slab
  infer_instance

def slice {P : ℕ} [Fact P.Prime] (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : ℝ :=
  if slab X A x.val then mults S x else 0

variable {P : ℕ} [Fact P.Prime]

omit [Fact P.Prime] in
private theorem div_count_nonneg (S : Finset ℕ) (x : ZMod P) : 0 ≤ mults S x := by
  unfold mults
  refine sum_nonneg fun m _ => ?_
  split <;> simp

theorem slice_le (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : slice X A S x ≤ mults S x := by
  unfold slice
  split
  · exact le_rfl
  · exact div_count_nonneg _ _

theorem slice_nonneg (X A : ℕ) (S : Finset ℕ) (x : ZMod P) : 0 ≤ slice X A S x := by
  unfold slice
  split
  · exact div_count_nonneg _ _
  · exact le_rfl

namespace Transfer

def hits (P : ℕ) [Fact P.Prime] (X A m : ℕ) : Finset (ZMod P) :=
  univ.filter fun x => slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val

theorem mem_hits {X A m : ℕ} {x : ZMod P} :
    x ∈ hits P X A m ↔ slab X A x.val ∧ x.val ≠ 0 ∧ m ∣ x.val := by
  simp only [hits, mem_filter, mem_univ, true_and]

theorem divisor_pos {m : ℕ} (hm : m.Coprime Q) : 0 < m := by
  by_contra! h
  obtain rfl := Nat.eq_zero_of_le_zero h
  have hQ : Q = 1 := by simpa only [Nat.Coprime, Nat.gcd_zero_left] using hm
  have hlarge := Qlarge
  omega

private theorem inverse_residue {m W : ℕ} (hw : 0 < W) (hm : Nat.Coprime m W)
    (r : ℕ) : ∃ t : ℕ, t < W ∧ m * t ≡ r [MOD W] := by
  have : NeZero W := ⟨hw.ne'⟩
  let a := (m : ZMod W)⁻¹ * (r : ZMod W)
  refine ⟨a.val, ZMod.val_lt a, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  unfold a
  rw [← mul_assoc, ZMod.coe_mul_inv_eq_one _ hm, one_mul]

private def tick (X L W t j : ℕ) : ℕ :=
  W * (X / (W * L) + 1 + j) + t

private theorem tick_mod {X L W t m r : ℕ} (ht : m * t ≡ r [MOD W]) (j : ℕ) :
    m * tick X L W t j ≡ r [MOD W] := by
  unfold tick
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
    ← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht

private theorem tick_bounds {X L W t j : ℕ} (hL : 0 < L) (hw : 0 < W)
    (ht : t < W) (hj : j < X / (8 * W * L)) :
    X ≤ L * tick X L W t j ∧ 4 * (L * tick X L W t j) ≤ 5 * X := by
  let q := X / (W * L)
  have htime : W * (q + 1) ≤ tick X L W t j := by
    unfold tick
    exact (Nat.mul_le_mul_left W (Nat.le_add_right (q + 1) j)).trans (Nat.le_add_right _ _)
  have hres : t ≤ W * (j + 1) :=
    ht.le.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have htick : tick X L W t j ≤ W * (q + 1 + j) + W * (j + 1) :=
    Nat.add_le_add_left hres _
  constructor
  · calc
      X ≤ W * L * (q + 1) := (Nat.lt_mul_div_succ X (Nat.mul_pos hw hL)).le
      _ = L * (W * (q + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left L htime
  · calc
      _ ≤ 4 * (L * (W * (q + 1 + j) + W * (j + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ htick)
      _ = 4 * (W * L * q) + (j + 1) * (8 * W * L) := by ring
      _ ≤ 4 * X + X := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_div_le X (W * L)))
        ((Nat.le_div_iff_mul_le (by positivity : 0 < 8 * W * L)).mp hj)
      _ = 5 * X := by omega

theorem hits_lower {X A m : ℕ} (hA : 1 ≤ A) (hm : m.Coprime Q) (hp : 100 * X < P) :
    X / (8 * Q * (A * m)) ≤ (hits P X A m).card := by
  have hL := Nat.mul_pos hA (divisor_pos hm)
  have hQ := Qlarge
  have hq : 0 < Q := by omega
  obtain ⟨t, ht, hres⟩ := inverse_residue hq hm 1
  let u (j : ℕ) := m * tick X (A * m) Q t j
  let f (j : ℕ) : ZMod P := u j
  have hu (j : ℕ) (hj : j < X / (8 * Q * (A * m))) : slab X A (u j) := by
    have hh := tick_bounds hL hq ht hj
    simp only [mul_assoc A m] at hh
    have hc : u j % Q = 1 % Q := tick_mod hres j
    rw [Nat.mod_eq_of_lt (show 1 < Q by omega)] at hc
    change X ≤ A * u j ∧ 4 * (A * u j) ≤ 5 * X at hh
    exact ⟨hh.1, by omega, by omega, hc⟩
  have hf (j : ℕ) (hj : j < X / (8 * Q * (A * m))) : (f j).val = u j := by
    have h := (hu j hj).2.1
    have ht' : u j ≤ A * u j := Nat.le_mul_of_pos_left _ hA
    exact ZMod.val_natCast_of_lt (by omega)
  refine le_card_of_inj_on_range f ?_ ?_
  · intro j hj
    rw [mem_hits, hf j hj]
    refine ⟨hu j hj, ?_, dvd_mul_right _ _⟩
    intro h
    have hh := (hu j hj).2.2.2
    rw [h, Nat.zero_mod] at hh
    exact Nat.zero_ne_one hh
  · intro i hi j hj hij
    have h := congrArg ZMod.val hij
    rw [hf i hi, hf j hj] at h
    have hh := Nat.mul_left_cancel (divisor_pos hm) h
    unfold tick at hh
    exact Nat.add_left_cancel (Nat.mul_left_cancel hq (Nat.add_right_cancel hh))

theorem hits_upper {X A m : ℕ} (hA : 1 ≤ A) (hm : m.Coprime Q) :
    (hits P X A m).card ≤ 2 * X / (A * m) + 1 := by
  have hL := Nat.mul_pos hA (divisor_pos hm)
  let q (x : ZMod P) := x.val / m
  have hq (x : ZMod P) (hx : x ∈ hits P X A m) : q x * m = x.val :=
    Nat.div_mul_cancel (mem_hits.mp hx).2.2
  have h : (hits P X A m).card ≤ (range (2 * X / (A * m) + 1)).card := by
    refine card_le_card_of_injOn q ?_ ?_
    · intro x hx
      rw [mem_coe, mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hL]
      calc
        _ = A * (q x * m) := by ac_rfl
        _ = A * x.val := by rw [hq x hx]
        _ ≤ _ := (mem_hits.mp hx).1.2.1
    · intro x hx y hy heq
      exact ZMod.val_injective P ((hq x hx).symm.trans ((congrArg (· * m) heq).trans (hq y hy)))
  simpa only [card_range] using h

end Transfer
end EK01
