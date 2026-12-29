import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
section
 
noncomputable section
namespace MathFind.Prefix

open Finset
abbrev G (r s : ℕ) := ZMod (3^r * 3^s)

variable {N r s : ℕ}

 
def advance (T r : ℕ) (v : ZMod N) : ZMod N :=
  ((2 : ZMod N)^T)⁻¹ * ((3 : ZMod N)^r * v)

theorem two_inv (T r s : ℕ) :
    (2 : G r s)^T * ((2 : G r s)^T)⁻¹ = 1 := by
  have h : Nat.Coprime (2^T) (3^r * 3^s) := by
    rw [← pow_add]
    exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  simpa using ZMod.coe_mul_inv_eq_one (2^T) h

theorem advance_eq (T : ℕ) (v a : G r s) :
    advance T r v = advance T r a ↔ (3 : G r s)^r * (v-a) = 0 := by
  unfold advance
  rw [mul_sub, sub_eq_zero]
  constructor
  · intro h
    have h' := congrArg (fun z => (2 : G r s)^T*z) h
    have he (x : G r s) : (2 : G r s)^T * (((2 : G r s)^T)⁻¹*x) = x := by
      rw [← mul_assoc, two_inv, one_mul]
    rwa [he,he] at h'
  · exact fun h => by rw [h]

theorem kernel_iff {M K : ℕ} [NeZero M] [NeZero K] (z : ZMod (M*K)) :
    (M : ZMod (M*K)) * z = 0 ↔ K ∣ z.val := by
  have he : (M : ZMod (M*K)) * z = ((M * z.val : ℕ) : ZMod (M*K)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he, ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero (NeZero.ne M))

theorem annihilator_iff (v a : G r s) :
    (3 : G r s)^s * (v-a) = 0 ↔ v.val ≡ a.val [MOD 3^r] := by
  have h (x : G r s) : (3 : G r s)^s*x = ((x.val * 3^s : ℕ) : G r s) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  rw [mul_sub, sub_eq_zero, h v, h a, ZMod.natCast_eq_natCast_iff]
  exact Nat.ModEq.mul_right_cancel_iff' (by positivity)

def liftAt (a : G r s) (q : ℕ) : G r s := a + 3^s * (q : G r s)

theorem zero_product (r s : ℕ) : (3 : G r s)^r * 3^s = 0 := by
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^r * 3^s)

theorem advance_lift (T : ℕ) (a : G r s) (q : ℕ) :
    advance T r (liftAt a q) = advance T r a := by
  rw [advance_eq, liftAt, add_sub_cancel_left, ← mul_assoc, zero_product, zero_mul]

theorem lift_inj (a : G r s) {q j : ℕ} (hq : q < 3^r) (hj : j < 3^r)
    (he : liftAt a q = liftAt a j) : q = j := by
  have hi : ((q * 3^s : ℕ) : G r s) = ((j * 3^s : ℕ) : G r s) := by
    simp only [liftAt, add_right_inj] at he
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm, he, mul_comm]
  have hh := (ZMod.natCast_eq_natCast_iff ..).mp hi
  exact (Nat.ModEq.mul_right_cancel' (by positivity) hh).eq_of_lt_of_lt hq hj

theorem lift_surj (T : ℕ) (a v : G r s) (hv : advance T r v = advance T r a) :
    ∃ q < 3^r, liftAt a q = v := by
  have h : ((3^r : ℕ) : G r s) * (v-a) = 0 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (advance_eq T v a).mp hv
  obtain ⟨q,hq⟩ := (kernel_iff (v-a)).mp h
  have hlt : 3^s*q < 3^s*3^r := by
    rw [← hq, mul_comm (3^s)]
    exact ZMod.val_lt _
  refine ⟨q, Nat.lt_of_mul_lt_mul_left hlt, ?_⟩
  have he := ZMod.natCast_zmod_val (v-a)
  rw [hq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  rw [liftAt, he, add_sub_cancel]

def fiberAt (T : ℕ) (a : G r s) : Finset (G r s) :=
  univ.filter (fun v => advance T r v = advance T r a)

theorem fiber_sum {E : Type*} [AddCommMonoid E] (T : ℕ) (a : G r s) (F : G r s → E) :
    ∑ v ∈ fiberAt T a, F v = ∑ q ∈ range (3^r), F (liftAt a q) := by
  symm
  refine sum_bij (fun q _ => liftAt a q) ?_ ?_ ?_ (by intros; rfl)
  · exact fun q _ => mem_filter.mpr ⟨mem_univ _,advance_lift T a q⟩
  · exact fun _ hi _ hj he => lift_inj a (mem_range.mp hi) (mem_range.mp hj) he
  · intro v hv
    obtain ⟨q,hq,hv'⟩ := lift_surj T a v (mem_filter.mp hv).2
    exact ⟨q,mem_range.mpr hq,hv'⟩

theorem fiber_card (T : ℕ) (a : G r s) : (fiberAt T a).card = 3^r := by
  simpa using fiber_sum T a (fun _ => (1 : ℕ))

 
theorem same_layer (T : ℕ) (a v : G r (s+1)) (hv : v ∈ fiberAt T a) :
    (3 : G r (s+1))^(r+s)*v = 0 ↔ (3 : G r (s+1))^(r+s)*a = 0 := by
  have he := (advance_eq T v a).mp (mem_filter.mp hv).2
  rw [mul_sub, sub_eq_zero] at he
  rw [pow_add (3 : G r (s+1)) r s, mul_comm ((3 : G r (s+1))^r), mul_assoc, mul_assoc, he]

end MathFind.Prefix
end
end
