import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitStationary
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Exp

open MeasureTheory Finset

namespace P61
noncomputable section

abbrev Word (n : ℕ) := Fin n → Bool

namespace Word

variable {n : ℕ}

def read (w : Word n) (j : ℕ) : Bool := if h : j < n then w ⟨j, h⟩ else false

def cons (a : Bool) (w : Word n) : Word (n + 1) := Fin.cons a w
def snoc (w : Word n) (a : Bool) : Word (n + 1) := Fin.snoc w a

@[simp] theorem read_cons_zero (a : Bool) (w : Word n) : read (cons a w) 0 = a := by
  rw [read, dite_eq_left (Nat.zero_lt_succ _)]
  exact Fin.cons_zero (α := fun _ => Bool) a w

@[simp] theorem read_cons_succ (a : Bool) (w : Word n) (i : ℕ) :
    read (cons a w) (i + 1) = read w i := by
  unfold read
  by_cases h : i < n
  · rw [dite_eq_left (Nat.succ_lt_succ h), dite_eq_left h]
    exact Fin.cons_succ (α := fun _ => Bool) a w ⟨i, h⟩
  · rw [dite_eq_right (by omega), dite_eq_right h]

theorem read_snoc (w : Word n) (a : Bool) (i : ℕ) (hi : i < n) :
    read (snoc w a) i = read w i := by
  rw [read, read, dite_eq_left (by omega), dite_eq_left hi]
  exact Fin.snoc_castSucc (α := fun _ => Bool) a w ⟨i, hi⟩

theorem sum_cons {E : Type*} [AddCommMonoid E] (f : Word (n + 1) → E) :
    ∑ u, f u = ∑ w : Word n, ∑ a : Bool, f (cons a w) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

theorem sum_snoc {E : Type*} [AddCommMonoid E] (f : Word (n + 1) → E) :
    ∑ u, f u = ∑ w : Word n, ∑ a : Bool, f (snoc w a) := by
  rw [← (Fin.snocEquiv (n := n) (fun _ => Bool)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

end Word

namespace Base

variable (B : Base) {n : ℕ}

def advance (a : Bool) (z : ℝ) : ℝ := -B.q * z + (1 + B.q) * (bit a - 1 / 2)

def prestate (a : Bool) (y : ℝ) : ℝ := (y - (1 + B.q) * (bit a - 1 / 2)) / (-B.q)

@[simp] theorem prestate_advance (a : Bool) (z : ℝ) : B.prestate a (B.advance a z) = z := by
  rw [prestate, advance, add_sub_cancel_right, mul_div_cancel_left₀ _ (neg_ne_zero.mpr B.q_pos.ne')]

@[simp] theorem advance_prestate (a : Bool) (y : ℝ) : B.advance a (B.prestate a y) = y := by
  rw [advance, prestate, mul_div_cancel₀ _ (neg_ne_zero.mpr B.q_pos.ne'), sub_add_cancel]

theorem state_cons (a : Bool) (w : Word n) (z : ℝ) (t : ℕ) :
    state B.q (Word.read (Word.cons a w)) z (t + 1) =
      state B.q (Word.read w) (B.advance a z) t := by
  induction t with
  | zero => simp [state, advance]
  | succ t ih =>
    rw [state, ih, Word.read_cons_succ]
    rfl

theorem phase_cons (a : Bool) (w : Word n) (z : ℝ) (t l : ℕ) (x y : ℝ) :
    B.phase (Word.read (Word.cons a w)) z (t + 1) l x y =
      B.phase (Word.read w) (B.advance a z) t l x y := by
  have hf : futureN B.α⁻¹ (Word.read (Word.cons a w)) (t + 1) l =
      futureN B.α⁻¹ (Word.read w) t l := by
    unfold futureN
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [show t + 1 + j = t + j + 1 by omega, Word.read_cons_succ]
  rw [phase, phase, hf, B.state_cons]

theorem phase_snoc (a : Bool) (w : Word n) (z : ℝ) {l : ℕ} (hl : l ≤ n) (x y : ℝ) :
    B.phase (Word.read (Word.snoc w a)) z 0 l x y =
      B.phase (Word.read w) z 0 l x y := by
  have hf := futureN_on_word B.α⁻¹ (Word.read (Word.snoc w a)) (Word.read w) 0 n 0 l
    (fun i hi => by rw [Nat.zero_add, Word.read_snoc w a i hi]) (by omega)
  simp only [phase, state, hf]

theorem continuous_phase (u : ℕ → Bool) (t l : ℕ) (x y : ℝ) :
    Continuous (fun z => B.phase u z t l x y) := by
  have hs : Continuous (fun z => state B.q u z t) := by
    induction t with
    | zero => exact continuous_id
    | succ t ih =>
      simp only [state]
      fun_prop
  unfold phase e
  fun_prop

theorem integrable_phase (u : ℕ → Bool) (t l : ℕ) (x y : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun z => f z • B.phase u z t l x y) :=
  hf.smul_bdd 1 (B.continuous_phase u t l x y).aestronglyMeasurable
    (ae_of_all _ fun _ => (norm_e _).le)

theorem integrable_prestate (a : Bool) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun y => f (B.prestate a y)) :=
  (measurePreserving_sub_right volume ((1 + B.q) * (bit a - 1 / 2))).integrable_comp_of_integrable
    (g := fun x => f (x / -B.q)) (hf.comp_div (neg_ne_zero.mpr B.q_pos.ne'))

theorem integral_advance (a : Bool) (f : ℝ → ℂ) :
    (∫ z, f (B.advance a z)) = B.q⁻¹ • ∫ y, f y := by
  have eq := Measure.integral_comp_mul_left
    (fun x : ℝ => f (x + (1 + B.q) * (bit a - 1 / 2))) (-B.q)
  rw [integral_add_right_eq_self, abs_inv, abs_neg, abs_of_pos B.q_pos] at eq
  exact eq

theorem integral_step (a : Bool) (f : ℝ → ℝ) (g : ℝ → ℂ) :
    (∫ z, f z • g (B.advance a z)) = B.q⁻¹ • ∫ y, f (B.prestate a y) • g y := by
  simpa only [B.prestate_advance] using B.integral_advance a (fun y => f (B.prestate a y) • g y)

end Base
end
end P61
