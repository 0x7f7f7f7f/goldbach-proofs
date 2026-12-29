import Conjectures.Collatz.InverseUniformGrowth.G010
import Conjectures.Collatz.InverseUniformGrowth.G039
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed Finset Real

abbrev Counts := List ℕ

def width (d : ℕ) (c : Counts) := c.length*d
def fits (d : ℕ) (c : Counts) : Prop := ∀ j ∈ c, j ≤ d
def pay (d : ℕ) (c : Counts) : ℝ := (c.map (rowMass d)).prod

def book (d : ℕ) : ℕ → Finset Counts
  | 0 => {[]}
  | n+1 => ((range (d+1)) ×ˢ book d n).image (fun p => p.1::p.2)

variable {d n r j : ℕ} {c e : Counts}

@[simp] theorem width_nil (d : ℕ) : width d [] = 0 := by simp [width]
@[simp] theorem width_cons (d j : ℕ) (c : Counts) :
    width d (j::c) = d + width d c := by simp [width,Nat.succ_mul,add_comm]
@[simp] theorem width_add (d : ℕ) (c e : Counts) :
    width d (c++e) = width d c + width d e := by simp [width,add_mul]
@[simp] theorem pay_nil (d : ℕ) : pay d [] = 1 := rfl
@[simp] theorem pay_cons (d j : ℕ) (c : Counts) :
    pay d (j::c) = rowMass d j * pay d c := rfl
@[simp] theorem pay_add (d : ℕ) (c e : Counts) :
    pay d (c++e) = pay d c * pay d e := by simp [pay]
@[simp] theorem fits_nil (d : ℕ) : fits d [] := by simp [fits]
@[simp] theorem fits_cons : fits d (j::c) ↔ j ≤ d ∧ fits d c := by simp [fits]
@[simp] theorem fits_add : fits d (c++e) ↔ fits d c ∧ fits d e := by
  simp only [fits,List.mem_append]; grind

theorem fits.bound (h : fits d c) : c.sum ≤ width d c := by
  induction c with
  | nil => simp
  | cons j c ih =>
    obtain ⟨ha,hb⟩ := fits_cons.mp h
    rw [List.sum_cons,width_cons]
    exact Nat.add_le_add ha (ih hb)

theorem book_mem : c ∈ book d n ↔ c.length = n ∧ fits d c := by
  induction n generalizing c with
  | zero => cases c <;> simp [book]
  | succ n ih =>
    cases c with
    | nil => simp [book]
    | cons j c => simp [book,ih,and_comm,and_left_comm]

theorem book_width (h : c ∈ book d n) : width d c = n*d := by rw [width,(book_mem.mp h).1]
theorem book_fits (h : c ∈ book d n) : fits d c := (book_mem.mp h).2
theorem in_book (h : fits d c) : c ∈ book d c.length := book_mem.mpr ⟨rfl,h⟩

theorem book_step_inj (d n : ℕ) :
    Set.InjOn (fun p : ℕ × Counts => p.1::p.2) ↑(range (d+1) ×ˢ book d n) := by
  intro p _ q _ he
  exact Prod.ext (List.cons.inj he).1 (List.cons.inj he).2

theorem book_sum {α : Type*} [AddCommMonoid α] (f : Counts → α) (d n : ℕ) :
    (∑ c ∈ book d (n+1), f c) = ∑ j ∈ range (d+1), ∑ c ∈ book d n, f (j::c) := by
  rw [book,sum_image (book_step_inj d n),sum_product]

theorem book_card (d n : ℕ) : (book d n).card = (d+1)^n := by
  induction n with
  | zero => simp [book]
  | succ n ih =>
    rw [book,card_image_of_injOn (book_step_inj ..),card_product,card_range,ih,pow_succ']

theorem book_join {α : Type*} [AddCommMonoid α] (f : Counts → α) (d n m : ℕ) :
    ∑ c ∈ book d (n+m), f c =
      ∑ a ∈ book d n, ∑ b ∈ book d m, f (a++b) := by
  induction n generalizing f with
  | zero => simp [book]
  | succ n ih =>
    rw [Nat.succ_add,book_sum,book_sum (fun c => ∑ b ∈ book d m, f (c++b))]
    exact sum_congr rfl (fun i _ => ih (fun a => f (i::a)))

theorem row_nonneg (d j : ℕ) : 0 ≤ rowMass d j := by unfold rowMass; positivity

theorem row_pos (h : j ≤ d) : 0 < rowMass d j := by
  have := Nat.choose_pos h
  unfold rowMass
  positivity

theorem pay_nonneg (d : ℕ) (c : Counts) : 0 ≤ pay d c := by
  induction c with
  | nil => exact zero_le_one
  | cons _ _ ih => exact mul_nonneg (row_nonneg ..) ih

theorem pay_pos (h : fits d c) : 0 < pay d c := by
  induction c with
  | nil => exact one_pos
  | cons _ _ ih =>
    obtain ⟨hj,hc⟩ := fits_cons.mp h
    exact mul_pos (row_pos hj) (ih hc)

theorem row_total (d : ℕ) : (∑ j ∈ range (d+1), rowMass d j) = 1 := by
  simp_rw [← row_mass]
  rw [← avg_sum d (range (d+1)) (fun j w => mark (ones w=j))]
  refine (avg_eqOn d (g:=fun _ => 1) ?_).trans (avg_const d 1)
  intro w hw
  have hh : ones w ∈ range (d+1) := mem_range.mpr
      (Nat.lt_succ_of_le ((ones_bound _).trans_eq hw))
  rw [sum_eq_single_of_mem _ hh]
  · simp [mark]
  · intro j _ hj
    simp [mark,Ne.symm hj]

theorem pay_total (d n : ℕ) : (∑ c ∈ book d n, pay d c) = 1 := by
  induction n with
  | zero => simp [book]
  | succ n ih =>
    rw [book_sum]
    simp only [pay_cons,← mul_sum,ih,mul_one,row_total]

theorem pay_le (h : fits d c) : pay d c ≤ 1 :=
  (single_le_sum (f:=pay d) (fun _ _ => pay_nonneg ..) (in_book h)).trans
    (pay_total ..).le

end MathFind.Raw
end
end
