import Conjectures.Collatz.InverseUniformGrowth.G005
import Conjectures.Collatz.InverseUniformGrowth.G009
section
 

noncomputable section
namespace MathFind.Prefix
open Finset

variable {r s : ℕ} {A : Type*}

theorem coset_phase (T : ℕ) (a Y x : G r s) :
    ∑ v ∈ fiberAt T a, phase (v * (Y-x)) =
    if Y.val ≡ x.val [MOD 3^r] then ((3^r : ℕ) : ℂ) * phase (a * (Y-x)) else 0 := by
  let z : G r s := 3^s * (Y-x)
  have hz : ((3^r : ℕ) : G r s) * z = 0 := by
    unfold z
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, zero_product, zero_mul]
  have hh (q : ℕ) : phase (liftAt a q * (Y-x)) =
      phase ((q : G r s) * z) * phase (a * (Y-x)) := by
    rw [← phase_add]
    unfold liftAt z
    congr 1
    ring
  rw [fiber_sum]
  simp only [hh, ← sum_mul]
  rw [character_sum z _ hz, ite_mul, zero_mul]
  simp only [z, annihilator_iff]

def packet (rows : Finset A) (w : A → ℂ) (Y : A → G r s) (x v : G r s) : ℂ :=
  ∑ i ∈ rows, w i * phase (v * (Y i - x))

 
theorem coset_exact (T : ℕ) (a x : G r s)
    (rows : Finset A) (w : A → ℂ) (Y : A → G r s)
    (tail : G r s → ℂ) :
    ∑ v ∈ fiberAt T a, tail (advance T r v) * packet rows w Y x v =
      tail (advance T r a) * ((3^r : ℕ) : ℂ) *
        ∑ i ∈ rows with (Y i).val ≡ x.val [MOD 3^r], w i * phase (a * (Y i-x)) := by
  calc
    _ = tail (advance T r a) * ∑ v ∈ fiberAt T a, packet rows w Y x v := by
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    _ = _ := by
      unfold packet
      rw [sum_comm, sum_filter, mul_assoc]
      apply congrArg (fun z => tail (advance T r a) * z)
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_sum, coset_phase]
      split <;> ring

theorem coset_bound (T : ℕ) (a x : G r s)
    (rows : Finset A) (w : A → ℂ) (Y : A → G r s) (tail : G r s → ℂ) :
    ‖∑ v ∈ fiberAt T a, tail (advance T r v) * packet rows w Y x v‖ ≤
      ‖tail (advance T r a)‖ * (3:ℝ)^r *
        ∑ i ∈ rows with (Y i).val ≡ x.val [MOD 3^r], ‖w i‖ := by
  rw [coset_exact, norm_mul, norm_mul, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  rw [norm_mul, phase_norm, mul_one]

end MathFind.Prefix
end
end

section
 
noncomputable section
namespace MathFind.Prefix
open Finset

variable {r s : ℕ} {A : Type*}

def bit : Bool → ℕ
  | false => 0
  | true => 1

def successes : List Bool → ℕ
  | [] => 0
  | b :: bs => bit b + successes bs

 
def output {N : ℕ} : List Bool → ZMod N
  | [] => 0
  | b :: bs => 2⁻¹ * ((bit b : ZMod N) + 3^(bit b) * output bs)

theorem count_add (a b : List Bool) : successes (a ++ b) = successes a + successes b := by
  induction a with
  | nil => simp [successes]
  | cons h t ih => rw [List.cons_append, successes, ih, successes, add_assoc]

theorem clear_one (r s : ℕ) (a : Bool) (bs : List Bool) :
    2 * (output (a::bs) : G r s) = (bit a : G r s) + 3^(bit a) * output bs := by
  have h : (2 : G r s)*2⁻¹ = 1 := by simpa using two_inv 1 r s
  rw [output, ← mul_assoc, h, one_mul]

theorem clear_word (r s : ℕ) (a b : List Bool) :
    2^a.length * ((output (a++b) : G r s) - output a) =
      3^successes a * output b := by
  induction a with
  | nil => simp [output, successes]
  | cons h t ih =>
    rw [List.cons_append, List.length_cons, pow_succ (2 : G r s), mul_assoc,
      mul_sub (2 : G r s), clear_one, clear_one, successes, pow_add (3 : G r s)]
    calc
      _ = 3^bit h * (2^t.length * ((output (t++b) : G r s)-output t)) := by ring
      _ = _ := by rw [ih, mul_assoc]

theorem word_split (a b : List Bool) (v x : G r s) :
    phase (v * (output (a++b)-x)) =
      phase (advance a.length (successes a) v * output b) *
        phase (v * (output a-x)) := by
  have h := congrArg (fun z : G r s => ((2 : G r s)^a.length)⁻¹ * z)
    (clear_word r s a b)
  have e : ((2 : G r s)^a.length)⁻¹ * 2^a.length = 1 := by
    rw [mul_comm, two_inv]
  rw [← mul_assoc, e, one_mul] at h
  rw [← phase_add]
  congr 1
  unfold advance
  linear_combination v * h



 
theorem shifted_word_split (a b : List Bool) (v x shift : G r s) :
    phase (v * shift) * phase (v * (output (a++b)-x)) =
      phase (advance a.length (successes a) v * output b) *
        phase (v * (output a+shift-x)) := by
  rw [word_split, mul_left_comm, ← phase_add]
  have h : v * shift + v * (output a - x) = v * (output a + shift - x) := by ring
  rw [h]



 
theorem word_bound (T : ℕ) (a x : G r s) (rows : Finset A)
    (prefixWord : A → List Bool) (suffix : List Bool) (shift : A → G r s)
    (w : A → ℂ) (mask : G r s → ℂ)
    (ht : ∀ i ∈ rows, (prefixWord i).length = T)
    (hr : ∀ i ∈ rows, successes (prefixWord i) = r) :
    ‖∑ v ∈ fiberAt T a, mask (advance T r v) *
         ∑ i ∈ rows, w i *
           (phase (v * shift i) * phase (v * (output (prefixWord i ++ suffix)-x)))‖ ≤
      ‖mask (advance T r a)‖ * (3:ℝ)^r *
        ∑ i ∈ rows with ((output (prefixWord i) : G r s) + shift i).val ≡ x.val [MOD 3^r],
          ‖w i‖ := by
  let tail (y : G r s) := mask y * phase (y * output suffix)
  let Y (i : A) := (output (prefixWord i) : G r s) + shift i
  have h := coset_bound T a x rows w Y tail
  have hn (y : G r s) : ‖tail y‖ = ‖mask y‖ := by
    unfold tail
    rw [norm_mul, phase_norm, mul_one]
  rw [hn] at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg (fun z : ℂ => ‖z‖)
  apply sum_congr rfl
  intro v _
  unfold packet tail Y
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [shifted_word_split, ht i hi, hr i hi]
  ring

end MathFind.Prefix
end
end
