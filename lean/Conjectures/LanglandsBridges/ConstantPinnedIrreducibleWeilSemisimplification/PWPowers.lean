import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWShift
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWDefs

/-! Polynomial evaluation on powers of a triangular matrix. Entries in a fixed
column have a common generalized shift eigenvalue when the generalized eigenvalue
blocks are separated. -/

noncomputable section
namespace PW.Shift

variable {k : Type} [Field k] {n : ℕ}

theorem powers_mem (T : Matrix (Fin n) (Fin n) k)
    (ht : ∀ i j, (j < i ∨ T i i ≠ T j j) → T i j = 0)
    (i j : Fin n) : (fun m : ℕ => (T^m) i j) ∈ E (T j j) := by
  have hlt : WellFounded ((· < ·) : Fin n → Fin n → Prop) := wellFounded_lt
  induction j using hlt.induction with
  | h j ih =>
    apply of_delta_mem
    have he : delta (T j j) (fun m : ℕ => (T^m) i j) =
        ∑ l ∈ Finset.univ.erase j, T l j • (fun m : ℕ => (T^m) i l) := by
      funext m
      rw [Finset.sum_apply]
      change (T^(m+1)) i j - T j j * (T^m) i j =
        ∑ l ∈ Finset.univ.erase j, T l j * (T^m) i l
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), pow_succ, Matrix.mul_apply]
      simp only [mul_comm]
    rw [he]
    apply (E _).sum_mem
    intro l hl
    by_cases hz : T l j = 0
    · rw [hz,zero_smul]
      exact (E _).zero_mem
    have hlj : l < j := lt_of_le_of_ne
      (le_of_not_gt (fun h => hz (ht l j (Or.inl h)))) (Finset.mem_erase.mp hl).1
    have heq : T l l = T j j := by_contra fun h => hz (ht l j (Or.inr h))
    rw [← heq]
    exact (E _).smul_mem _ (ih l hlj)

/-- The relation of weighted evaluation holds entrywise. -/
def Weighted (v : k → ℚ) (d : ℕ) (a : kˣ)
    (X : ℕ → Matrix (Fin n) (Fin n) k) (Y : Matrix (Fin n) (Fin n) k) : Prop :=
  ∀ i j, Packet v d a (fun m => X m i j) (Y i j)

namespace Weighted
variable {v : k → ℚ} {d : ℕ} {a : kˣ}
  {X U : ℕ → Matrix (Fin n) (Fin n) k} {Y V : Matrix (Fin n) (Fin n) k}

theorem powers (T : Matrix (Fin n) (Fin n) k)
    (ht : ∀ i j, (j < i ∨ T i i ≠ T j j) → T i j = 0)
    (hne : ∀ i, T i i ≠ 0) (w : Fin n → ℤ)
    (hw : ∀ i, (w i : ℚ) = v (T i i) * d) :
    Weighted v d a (fun m : ℕ => T^m)
      (Matrix.diagonal (fun j => (a ^ w j : kˣ).val)) := by
  intro i j
  have hf := Packet.pure (a:=a) (v:=v) (d:=d) (w j) (hne j) (hw j) (powers_mem T ht i j)
  by_cases hij : i = j
  · subst j
    simpa using hf
  · simpa [Matrix.one_apply, Matrix.diagonal_apply, hij] using hf

variable (hv : ∀ x y, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y)
include hv

theorem const (B : Matrix (Fin n) (Fin n) k) : Weighted v d a (fun _ => B) B :=
  fun i j => Packet.const hv (B i j)

theorem mul (hX : Weighted v d a X Y) (hU : Weighted v d a U V) :
    Weighted v d a (fun m => X m * U m) (Y * V) := by
  intro i j
  simp only [Matrix.mul_apply]
  have hs := Packet.sum hv Finset.univ
    (fun l m => X m i l * U m l j) (fun l => Y i l * V l j)
    (fun l _ => Packet.mul hv (hX i l) (hU l j))
  have he : (fun m => ∑ l, X m i l * U m l j) = ∑ l, (fun m => X m i l * U m l j) := by
    funext m
    rw [Finset.sum_apply]
  rw [he]
  exact hs

theorem pow (hX : Weighted v d a X Y) (e : ℕ) :
    Weighted v d a (fun m => (X m)^e) (Y^e) := by
  induction e with
  | zero =>
    simp only [pow_zero]
    exact const hv 1
  | succ e ih =>
    simp only [pow_succ]
    exact mul hv ih hX

theorem eval (hX : Weighted v d a X Y) (f : MvPolynomial (Fin n × Fin n) k) :
    Packet v d a (fun m => ev f (X m)) (ev f Y) := by
  unfold ev
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact Packet.const hv c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p l hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact Packet.mul hv hp (hX l.1 l.2)

end Weighted
end PW.Shift
