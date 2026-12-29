import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

noncomputable section
namespace Flag8
open HahnSeries Matrix

abbrev F (k : Type) [Field k] := LaurentSeries k
variable {k : Type} [Field k]

def vanishRing (k : Type) [Field k] (bad : ℤ → Prop) (hz : ¬ bad 0)
    (ha : ∀ i j, bad (i+j) → bad i ∨ bad j) : Subring (F k) :=
  { add_mem' hx hy := by
      intro i hi
      rw [coeff_add,hx i hi,hy i hi,zero_add]
    carrier := {x | ∀ i : ℤ, bad i → x.coeff i = 0}
    zero_mem' := by intro i _; rfl
    one_mem' := by
      intro i hi
      rw [coeff_one,ite_eq_right (show i ≠ 0 from fun he => hz (he ▸ hi))]
    neg_mem' hx := by
      intro i hi
      rw [coeff_neg,hx i hi,neg_zero]
    mul_mem' hx hy := by
      intro i hi
      rw [coeff_mul]
      apply Finset.sum_eq_zero
      intro z hz'
      have he := (Finset.mem_antidiagonal.mp hz').2.2
      rcases ha z.1 z.2 (he.symm ▸ hi) with h | h
      · rw [hx _ h,zero_mul]
      · rw [hy _ h,mul_zero] }

def reg (k : Type) [Field k] := vanishRing k (· < 0) (by decide) (by intros; omega)
def base (k : Type) [Field k] :=
  vanishRing k (fun n => n % 3 ≠ 0) (by decide) (by intros; omega)

def mono (n : ℤ) : F k := single n 1

theorem mono_zero : mono 0 = (1 : F k) := rfl
theorem mono_mul (i j : ℤ) : mono i * mono j = (mono (i+j) : F k) := by
  simp [mono,single_mul_single]
theorem mono_ne (i : ℤ) : (mono i : F k) ≠ 0 := by simp [mono]
theorem mono_base (i : ℤ) : (mono (3*i) : F k) ∈ base k := by
  intro j hj
  rw [mono,coeff_single,ite_eq_right (show j ≠ 3*i by omega)]
theorem mono_reg (i : ℤ) : (mono i : F k) ∈ reg k ↔ 0 ≤ i := by
  constructor
  · intro h
    by_contra! hi
    have hz := h i hi
    simp [mono] at hz
  · intro hi j hj
    rw [mono,coeff_single,ite_eq_right (show j ≠ i by omega)]

theorem single_reg {i : ℤ} {c : k} (hc : c ≠ 0) :
    (single i c : F k) ∈ reg k ↔ 0 ≤ i := by
  constructor
  · intro h
    by_contra! hi
    exact hc ((coeff_single_same i c).symm.trans (h i hi))
  · intro hi j hj
    rw [coeff_single,ite_eq_right (show j ≠ i by omega)]

theorem coeff_mul_zero {x y : F k} (hx : x ∈ reg k) (hy : y ∈ reg k) :
    (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_single (0,0)
  · rintro ⟨i,j⟩ h hne
    have he : i+j=0 := (Finset.mem_antidiagonal.mp h).2.2
    by_cases hi : i < 0
    · exact mul_eq_zero_of_left (hx _ hi) _
    have hj : j < 0 := by
      by_contra! hj
      exact hne (Prod.ext (show i = 0 by omega) (show j = 0 by omega))
    exact mul_eq_zero_of_right _ (hy _ hj)
  · intro h
    by_contra! he
    obtain ⟨hx',hy'⟩ := ne_zero_and_ne_zero_of_mul he
    exact h (Finset.mem_antidiagonal.mpr ⟨hx',hy',zero_add _⟩)

def ev (k : Type) [Field k] : reg k →+* k where
  toFun x := x.val.coeff 0
  map_zero' := rfl
  map_one' := coeff_single_same _ _
  map_add' _ _ := coeff_add
  map_mul' x y := coeff_mul_zero x.property y.property

variable {U V W : Type}

def Over (S : Subring (F k)) (M : Matrix U V (F k)) := ∀ i j, M i j ∈ S

theorem Over.mul [Fintype V] {S : Subring (F k)} {M : Matrix U V (F k)}
    {N : Matrix V W (F k)} (h : Over S M) (h' : Over S N) : Over S (M*N) :=
  fun i j => S.sum_mem (fun l _ => S.mul_mem (h i l) (h' l j))

theorem Over.one [DecidableEq U] (S : Subring (F k)) : Over S (1 : Matrix U U (F k)) := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

def initial (M : Matrix U V (F k)) : Matrix U V k := Matrix.of fun i j => (M i j).coeff 0

theorem initial_one [DecidableEq U] : initial (1 : Matrix U U (F k)) = 1 := by
  ext i j
  simp only [initial,of_apply,Matrix.one_apply]
  split <;> simp

theorem initial_mul [Fintype V] {M : Matrix U V (F k)}
    {N : Matrix V W (F k)} (h : Over (reg k) M) (h' : Over (reg k) N) :
    initial (M*N) = initial M * initial N := by
  ext i j
  simp only [initial,of_apply,Matrix.mul_apply,coeff_sum]
  exact Finset.sum_congr rfl (fun l _ => coeff_mul_zero (h i l) (h' l j))

theorem over_det [Fintype U] [DecidableEq U] {M : Matrix U U (F k)}
    (h : Over (reg k) M) :
    M.det ∈ reg k ∧ M.det.coeff 0 = (initial M).det := by
  let N : Matrix U U (reg k) := Matrix.of fun i j => ⟨M i j,h i j⟩
  have he : (reg k).subtype N.det = M.det := by rw [RingHom.map_det]; rfl
  rw [← he]
  exact ⟨N.det.property, (ev k).map_det N⟩

end Flag8
