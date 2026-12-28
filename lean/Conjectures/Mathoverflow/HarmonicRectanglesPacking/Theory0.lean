import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section
/-!
For a strip with two rows of rectangles, arrange the lower edges of
the top row above a descending staircase. Horizontal offsets leave
vertical seams. Each pair gives only one long gap.
-/

namespace ReciprocalStrips

structure Cell where
  l : ℝ
  r : ℝ
  b : ℝ
  t : ℝ

def Cell.apart (a b : Cell) : Prop :=
  a.r ≤ b.l ∨ b.r ≤ a.l ∨ a.t ≤ b.b ∨ b.t ≤ a.b

def Cell.inside (a : Cell) (W H : ℝ) : Prop :=
  0 ≤ a.l ∧ a.l ≤ a.r ∧ a.r ≤ W ∧ 0 ≤ a.b ∧ a.b ≤ a.t ∧ a.t ≤ H

def Cell.area (a : Cell) := (a.r - a.l) * (a.t - a.b)

inductive Part where
  | base
  | cap
  | gap
  | seam
deriving DecidableEq

structure Strip where
  n : ℕ
  W : ℝ
  H : ℝ
  l : ℕ → ℝ
  r : ℕ → ℝ
  z : ℕ → ℝ
  d : ℕ → ℝ
  l0 : l 0 = 0
  z0 : z 0 = H
  lmono : Monotone l
  rmono : Monotone r
  zanti : Antitone z
  right : ∀ i, i ≤ n → l i ≤ r i
  finish : l n = r n
  bounded : r n ≤ W
  hgt : 0 ≤ z n
  seats : ∀ i, i < n → z (i+1) ≤ d i ∧ d i ≤ H

namespace Strip

variable (s : Strip)

def cell (i : ℕ) : Part → Cell
  | .base => ⟨s.l i, s.l (i+1), 0, s.z (i+1)⟩
  | .cap => ⟨s.r i, s.r (i+1), s.d i, s.H⟩
  | .gap => ⟨s.r i, s.r (i+1), s.z (i+1), s.d i⟩
  | .seam => ⟨s.l i, s.r i, s.z (i+1), s.z i⟩

def rest : Cell := ⟨s.r s.n, s.W, 0, s.H⟩

theorem inside {i : ℕ} (hi : i < s.n) (a : Part) : (s.cell i a).inside s.W s.H := by
  have L : 0 ≤ s.l i := s.l0 ▸ s.lmono (Nat.zero_le i)
  have LR := s.right i hi.le
  have L1 := s.right (i+1) hi
  have R := (s.rmono hi).trans s.bounded
  have Z := s.hgt.trans (s.zanti hi)
  have Z' : s.z i ≤ s.H := s.z0 ▸ s.zanti (Nat.zero_le i)
  have A := s.lmono (Nat.le_succ i)
  have B := s.rmono (Nat.le_succ i)
  have C := s.zanti (Nat.le_succ i)
  obtain ⟨D,E⟩ := s.seats i hi
  cases a <;> simp only [cell, Cell.inside] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem rest_inside : s.rest.inside s.W s.H := by
  have h := s.right 0 (Nat.zero_le _)
  rw [s.l0] at h
  have h' := s.hgt.trans (s.zanti (Nat.zero_le _))
  rw [s.z0] at h'
  exact ⟨h.trans (s.rmono (Nat.zero_le _)), s.bounded, le_rfl,
    le_rfl, h', le_rfl⟩

theorem apart_rest {i : ℕ} (hi : i < s.n) (a : Part) : (s.cell i a).apart s.rest := by
  have h := s.rmono (show i+1 ≤ s.n from hi)
  have L := (s.right (i+1) hi).trans h
  have R := s.rmono hi.le
  left
  cases a <;> simp only [cell, rest] <;> assumption

theorem apart_lt {i j : ℕ} (hij : i < j) (hj : j < s.n) (a b : Part) :
    (s.cell i a).apart (s.cell j b) := by
  have L := s.lmono (show i+1 ≤ j from hij)
  have R := s.rmono (show i+1 ≤ j from hij)
  have LR := L.trans (s.right j hj.le)
  have R' := s.rmono hij.le
  have Z := s.zanti (show i+1 ≤ j from hij)
  have Z' := (s.zanti (Nat.le_succ j)).trans Z
  have D := (s.seats i (hij.trans hj)).1
  have D' := Z'.trans D
  have D'' := Z.trans D
  cases a <;> cases b <;> simp only [Cell.apart, cell] <;>
    first | exact Or.inl (by assumption) | exact Or.inr (Or.inr (Or.inr (by assumption)))

theorem apart_same {i : ℕ} (hi : i < s.n) (a b : Part) (hab : a ≠ b) :
    (s.cell i a).apart (s.cell i b) := by
  have D := (s.seats i hi).1
  cases a <;> cases b <;> simp_all only [Cell.apart, cell, ne_eq, not_true_eq_false,
    le_refl, or_true, true_or]

theorem apart {i j : ℕ} (hi : i < s.n) (hj : j < s.n) (a b : Part)
    (h : i ≠ j ∨ a ≠ b) : (s.cell i a).apart (s.cell j b) := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact s.apart_lt hij hj a b
  · subst j
    exact s.apart_same hi a b (h.resolve_left (by simp))
  · rcases s.apart_lt hij hi b a with e | e | e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inr e))
    · exact Or.inr (Or.inr (Or.inl e))

def widthArea (i : ℕ) := s.H * s.r i - (s.r i - s.l i) * s.z i

def rowArea (i : ℕ) :=
  (s.cell i .base).area + (s.cell i .cap).area +
  (s.cell i .gap).area + (s.cell i .seam).area

theorem area_step (i : ℕ) : s.rowArea i = s.widthArea (i+1) - s.widthArea i := by
  simp only [rowArea, widthArea, cell, Cell.area]
  ring

theorem area_sum : (∑ i ∈ Finset.range s.n, s.rowArea i) + s.rest.area = s.W * s.H := by
  simp only [area_step]
  rw [Finset.sum_range_sub s.widthArea]
  simp only [widthArea, s.l0, s.z0, s.finish, rest, Cell.area]
  ring

end Strip
end ReciprocalStrips
end

section
namespace ReciprocalStrips.Spacing
open Finset

/-- Finite counting bound for any subsequence of an increasing list of gaps. -/
theorem window (s : Finset ℕ) (g w : ℕ → ℝ) {x z W D : ℝ} (hz : x ≤ z)
    (hW : 0 ≤ W) (hd : 0 < D)
    (hg : ∀ i ∈ s, x ≤ g i ∧ g i ≤ z)
    (hw : ∀ i ∈ s, w i ≤ W)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → ((j:ℝ)-i)*D ≤ g j - g i) :
    (∑ i ∈ s, w i) ≤ (1 + (z-x)/D) * W := by
  have sumW : (∑ i ∈ s, w i) ≤ (s.card:ℝ)*W := by
    simpa using (sum_le_sum hw)
  refine sumW.trans (mul_le_mul_of_nonneg_right ?_ hW)
  by_cases h : s.Nonempty
  · let a := s.min' h
    let b := s.max' h
    have ha : a ∈ s := min'_mem s h
    have hb : b ∈ s := max'_mem s h
    have hab : a ≤ b := min'_le s b hb
    have hsub : s ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨min'_le s i hi, le_max' s i hi⟩
    have hc := card_le_card hsub
    rw [Nat.card_Icc] at hc
    have he : (s.card:ℝ) + a ≤ b + (1:ℝ) := by
      exact_mod_cast (show s.card + a ≤ b + 1 by omega)
    have hD : (b:ℝ) - a ≤ (z-x)/D := by
      rw [le_div_iff₀ hd]
      exact (hs a ha b hb hab).trans (sub_le_sub (hg b hb).2 (hg a ha).1)
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    exact add_nonneg zero_le_one (div_nonneg (sub_nonneg.mpr hz) hd.le)

theorem inv_diff {A B b : ℝ} (ha : 0 < A) (hab : A ≤ B)
    (hb : 0 ≤ b) (h : b ≤ 1/B) :
    (B-A)*b^2 ≤ 1/A - 1/B := by
  have hb' := ha.trans_le hab
  have h' : b ≤ 1/A := h.trans (one_div_le_one_div_of_le ha hab)
  calc
    _ ≤ (B-A)*(1/A*(1/B)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h' h hb (by positivity))
        (sub_nonneg.mpr hab)
    _ = _ := by field_simp

noncomputable def gap (H : ℕ → ℝ) (a d : ℝ) (r i : ℕ) : ℝ :=
  H i - ∑ k ∈ range r, 1/(a+d*i+k:ℝ)

/-- Applies both to a row receiving an arithmetic progression of labels, with
    nondecreasing row heights, and to a staggered grid with r tiles per column. -/
theorem gap_diff (H : ℕ → ℝ) {a d b : ℝ} (ha : 0 < a) (hd : 0 ≤ d)
    (hb : 0 ≤ b) {r i j : ℕ} (hij : i ≤ j) (hH : H i ≤ H j)
    (hj : ∀ k ∈ range r, b ≤ 1/(a+d*j+k:ℝ)) :
    ((j:ℝ)-i)*(r*d*b^2) ≤ gap H a d r j - gap H a d r i := by
  have h' : (i:ℝ) ≤ j := by exact_mod_cast hij
  have h (k : ℕ) (hk : k ∈ range r) :
      ((j:ℝ)-i)*(d*b^2) ≤ 1/(a+d*i+k:ℝ) - 1/(a+d*j+k:ℝ) := by
    have hle : a+d*i+k ≤ a+d*j+k := by gcongr
    have hdiff := inv_diff (by positivity) hle hb (hj k hk)
    convert hdiff using 1
    ring
  have hh := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,sum_sub_distrib] at hh
  unfold gap
  linarith

theorem gap_window (s : Finset ℕ) (H w : ℕ → ℝ)
    {x z W a d b : ℝ} {r : ℕ} (hz : x ≤ z) (hW : 0 ≤ W)
    (ha : 0 < a) (hd : 0 < d) (hb : 0 < b) (hr : 0 < r)
    (hm : MonotoneOn H s)
    (hc : ∀ i ∈ s, ∀ k ∈ range r, b ≤ 1/(a+d*i+k:ℝ))
    (hg : ∀ i ∈ s, x ≤ gap H a d r i ∧ gap H a d r i ≤ z)
    (hw : ∀ i ∈ s, w i ≤ W) :
    (∑ i ∈ s, w i) ≤ (1 + (z-x)/(r*d*b^2)) * W := by
  exact window s _ _ hz hW (by positivity) hg hw fun i hi j hj h =>
    gap_diff H ha hd.le hb.le h (hm hi hj h) (hc j hj)

end ReciprocalStrips.Spacing
end

section
namespace ReciprocalStrips.Spacing
open Finset
noncomputable section

private theorem linear_sum (a d : ℝ) (c : ℕ) :
    (∑ i ∈ range c, (a+d*i)) = c*(a+d*((c:ℝ)-1)/2) := by
  induction c with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem reciprocal_mean {a d : ℝ} {c : ℕ} (ha : 0 < a) (hd : 0 ≤ d) (hc : 0 < c) :
    (c:ℝ)/(a+d*((c:ℝ)-1)/2) ≤ ∑ i ∈ range c, 1/(a+d*i) := by
  let b := a+d*((c:ℝ)-1)/2
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have h0 : 0 ≤ (c:ℝ)-1 := by linarith
  have hb : 0 < b := by unfold b;positivity
  have h (i : ℕ) (_ : i ∈ range c) :
      2*b - (a+d*i) ≤ b^2 * (1/(a+d*i)) := by
    have hA : 0 < a+d*i := by positivity
    field_simp
    nlinarith [sq_nonneg (b-(a+d*i))]
  have H := sum_le_sum h
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,linear_sum,← mul_sum] at H
  change (c:ℝ)/b ≤ _
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hb)).mp
  refine le_trans ?_ H
  change b^2*((c:ℝ)/b) ≤ c*(2*b)-c*b
  field_simp
  linarith

theorem mean_interpolation {a D E : ℝ} (ha : 0 < a) (hD : 0 ≤ D) (hE : D ≤ E*a) :
    1/a + 1/(a+D) - E*(1/a-1/(a+D)) ≤ 2/(a+D/2) := by
  have ha' : 0 < a+D := by positivity
  have ha'' : 0 < a+D/2 := by positivity
  have hE' : 0 ≤ E := nonneg_of_mul_nonneg_left (hD.trans hE) ha
  field_simp
  nlinarith [mul_nonneg hD (sub_nonneg.mpr hE),mul_nonneg hE' (sq_nonneg D)]

theorem mean_column {a d E : ℝ} {c : ℕ} (ha : 0 < a) (hd : 0 ≤ d)
    (hc : 0 < c) (hE : d*((c:ℝ)-1) ≤ E*a) :
    c * (1/a + 1/(a+d*((c:ℝ)-1)) - E*(1/a-1/(a+d*((c:ℝ)-1)))) ≤
    2 * ∑ i ∈ range c, 1/(a+d*i) := by
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hD := mul_nonneg hd (show 0 ≤ (c:ℝ)-1 by linarith)
  have h := mul_le_mul_of_nonneg_left (mean_interpolation ha hD hE)
    (Nat.cast_nonneg (α:=ℝ) c)
  have hm := reciprocal_mean ha hd hc
  simp only [div_eq_mul_inv] at hm h ⊢
  linarith

/-- An upper bound on the total height of the caps in a consecutive run.
The only required cap evaluations are bounds on the first and last caps.
Each intermediate height may be replaced by a common upper level Y. -/
theorem gap_mean {a d E Y lo hi : ℝ} {c r : ℕ}
    (ha : 0 < a) (hd : 0 ≤ d) (hc : 0 < c)
    (hE : d*((c:ℝ)-1) ≤ E*a) (hE' : E ≤ 1)
    (hlo : gap (fun _ => Y) a d r 0 ≤ lo)
    (hhi : gap (fun _ => Y) a d r (c-1) ≤ hi)
    (g : ℕ → ℝ) (hg : ∀ i ∈ range c, g i ≤ gap (fun _ => Y) a d r i) :
    ∑ i ∈ range c, g i ≤ c*(lo+hi+E*(hi-lo))/2 := by
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hD := mul_nonneg hd (show 0 ≤ (c:ℝ)-1 by linarith)
  have he : 0 ≤ E := nonneg_of_mul_nonneg_left (hD.trans hE) ha
  have h (k : ℕ) (_ : k ∈ range r) := mean_column (show 0 < a+k by positivity) hd hc
    (show d*((c:ℝ)-1) ≤ E*(a+k) by nlinarith [mul_nonneg he (Nat.cast_nonneg (α:=ℝ) k)])
  have hs := sum_le_sum h
  simp only [← mul_sum,sum_sub_distrib,sum_add_distrib] at hs
  have H := sum_le_sum hg
  simp only [gap,Nat.cast_zero,mul_zero,add_zero,Nat.cast_sub hc,Nat.cast_one] at hlo hhi
  simp only [gap,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at H
  have hlo' := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (c:ℝ)*(1-E) by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hE'))
  have hhi' := mul_le_mul_of_nonneg_left hhi (show 0 ≤ (c:ℝ)*(1+E) by positivity)
  have hsum : (∑ i ∈ range c, ∑ k ∈ range r, 1/(a+d*i+k:ℝ)) =
      ∑ k ∈ range r, ∑ i ∈ range c, 1/(a+k+d*i:ℝ) := by
    rw [sum_comm]
    exact sum_congr rfl fun k hk => sum_congr rfl fun i hi =>
      congrArg (fun x : ℝ => 1/x) (by ring)
  rw [hsum] at H
  have hswap : (∑ k ∈ range r, 1/(a+d*((c:ℝ)-1)+k)) =
      ∑ k ∈ range r, 1/(a+k+d*((c:ℝ)-1)) :=
    sum_congr rfl fun k _ => congrArg (fun x : ℝ => 1/x) (by ring)
  rw [hswap] at hhi'
  linarith only [hs,H,hlo',hhi']

end
end ReciprocalStrips.Spacing
end

section
namespace ReciprocalStrips.Moments
open Finset
noncomputable section

def offset (n k : ℕ) : ℝ := 2*k - n + 1

private theorem telescope (f F : ℝ → ℝ) (hf : ∀ x, f x = F (x+2) - F x) (n : ℕ) :
    (∑ i ∈ range n, f (offset n i)) = F (n+1) - F (1-n) := by
  let g := fun i => F (offset n i)
  have h (i : ℕ) : f (offset n i) = g (i+1) - g i := by
    rw [hf]
    simp only [g, offset, Nat.cast_add, Nat.cast_one]
    ring_nf
  simp_rw [h]
  rw [sum_range_sub g]
  have hn : offset n n = n+1 := by unfold offset; ring
  have h0 : offset n 0 = 1-n := by simp [offset]; ring
  simp only [g, hn,h0]

theorem moment₁ (n : ℕ) : (∑ i ∈ range n, offset n i) = 0 := by
  have h := telescope (fun x => x) (fun x => x^2/4-x/2) (by intro; ring) n
  rw [h]
  ring

theorem moment₂ (n : ℕ) :
    (∑ i ∈ range n, (offset n i)^2) = n*((n:ℝ)^2-1)/3 := by
  rw [telescope (fun x => x^2) (fun x => x^3/6-x^2/2+x/3) (by intro; ring) n]
  ring

theorem moment₃ (n : ℕ) : (∑ i ∈ range n, (offset n i)^3) = 0 := by
  rw [telescope (fun x => x^3) (fun x => x^4/8-x^3/2+x^2/2) (by intro; ring) n]
  ring

theorem moment₄ (n : ℕ) :
    (∑ i ∈ range n, (offset n i)^4) = n*((n:ℝ)^2-1)*(3*(n:ℝ)^2-7)/15 := by
  rw [telescope (fun x => x^4) (fun x => x^5/10-x^4/2+2*x^3/3-4*x/15) (by intro; ring) n]
  ring

def center (S d : ℝ) (n : ℕ) : ℝ := 2*n/S + (2*d^2/S^3) * (n*((n:ℝ)^2-1)/3)

def rem (S d v : ℝ) (n : ℕ) : ℝ :=
  (d^4/S^4/v) * (n*((n:ℝ)^2-1)*(3*(n:ℝ)^2-7)/15)

def poly (S d x : ℝ) : ℝ :=
  2/S - 2*d/S^2*x + 2*d^2/S^3*x^2 - 2*d^3/S^4*x^3

theorem poly_sum (S d : ℝ) (n : ℕ) :
    (∑ i ∈ range n, poly S d (offset n i)) = center S d n := by
  simp only [poly, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, moment₁, moment₂, moment₃]
  unfold center
  ring

theorem rem_sum (S d v : ℝ) (n : ℕ) :
    (∑ i ∈ range n, d^4/S^4/v * offset n i ^ 4) = rem S d v n := by
  rw [← mul_sum, moment₄]
  rfl

theorem expand (S d v x : ℝ) (hS : 0 < S) (hv : 0 < v) (h : S+d*x = 2*v) :
    1/v = poly S d x + d^4/S^4/v * x^4 := by
  have e : v = (S+d*x)/2 := by linarith
  have hp : 0 < S+d*x := by linarith
  rw [e]
  unfold poly
  field_simp
  ring

/-- Both endpoints use a closed formula, with an error of sixth order
in the relative length of the denominator interval. -/
theorem harmonic_bounds (a b d S : ℝ) (n : ℕ)
    (ha : 0 < a) (hd : 0 ≤ d) (hb : b = a+d*((n:ℝ)-1)) (hS : S = a+b) :
    center S d n + rem S d b n ≤ (∑ i ∈ range n, 1/(a+d*i)) ∧
    (∑ i ∈ range n, 1/(a+d*i)) ≤ center S d n + rem S d a n := by
  by_cases hn : n = 0
  · subst n
    simp [center,rem]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hb' : 0 < b := hb ▸ add_pos_of_pos_of_nonneg ha (mul_nonneg hd (sub_nonneg.mpr hn'))
  have hS' : 0 < S := hS ▸ add_pos ha hb'
  rw [← poly_sum, ← rem_sum, ← rem_sum, ← sum_add_distrib, ← sum_add_distrib]
  have helper (i : ℕ) (hi : i ∈ range n) :
      poly S d (offset n i) + d^4/S^4/b * offset n i ^ 4 ≤ 1/(a+d*i) ∧
      1/(a+d*i) ≤ poly S d (offset n i) + d^4/S^4/a * offset n i ^ 4 := by
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hi)
    have lo : a ≤ a+d*i := le_add_of_nonneg_right (by positivity)
    have up : a+d*i ≤ b := by rw [hb]; gcongr; linarith
    rw [expand S d (a+d*i) (offset n i) hS' (ha.trans_le lo) (by rw [hS,hb]; unfold offset; ring)]
    constructor
    · exact add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (ha.trans_le lo) up)
        (by positivity)) _
    · exact add_le_add_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) ha lo) (by positivity)) _
  exact ⟨sum_le_sum fun i hi => (helper i hi).1, sum_le_sum fun i hi => (helper i hi).2⟩

end
end ReciprocalStrips.Moments
end

section
/-!
For row ends split a width w and height s into two rows at heights u s
and (1-u)s. Here 0.1 ≤ u ≤ 0.9. Put v=w/s and t=x/s for a test height x.
The prospective child end in units of s has sides u and e, where
v−m u ≤ e ≤ v−(199/200)m u, m = floor(v/u).
We use two prices, depending on whether its short side exceeds 2t.
-/

namespace ReciprocalStrips.EndBound

def ceilDiv (x d : ℕ) : ℕ := (x+d-1)/d

/-- Conservative loss from a common subinterval of floor(v/u)=m.
Coordinates are on a scale of 10000. The return value has denominator
160 times the square of the scale. -/
def saving (p q t z m : ℕ) : ℕ :=
  let l := max 1000 (ceilDiv q (m+1))
  let h := min 9000 (p/m)
  let a := max l (ceilDiv (200*(q-t)) (199*m))
  let b := max l (ceilDiv (200*q) (200+199*m))
  let c := min h ((p-2*z)/m)
  560*(h*h-a*a) + (c-b)*((200+199*m)*(c+b)-400*q)

def total (p q t z : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => total p q t z m + saving p q t z (m+1)

def test (i j : ℕ) : Bool :=
  let p := 10000+250*i
  let q := p+250
  let t := 200*j
  let z := t+210
  let A := 700+44*j
  decide (160*(2520*q*z+28*q*10000+15*10000*10000) ≤
          1000*total p q t z 7 + 160*A*(p-10000)*10000)

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

private theorem every_spec (f : ℕ → Bool) {i n : ℕ} (hi : i < n)
    (h : every f n = true) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|h'
    · exact ih h' h.1
    · exact h' ▸ h.2

set_option maxHeartbeats 4000000 in
private theorem verified : every (fun i => every (test i) 45) 40 = true := by
  decide +kernel

theorem certificate (i j : ℕ) (hi : i < 40) (hj : j < 45) :
    test i j = true := by
  have h := every_spec (fun k => every (test k) 45) hi verified
  exact every_spec (test i) hj h

noncomputable def price (t : ℝ) : ℝ := 7/10+11/5*t

/-- In the broad case use only the probability that the height is at least t.
For v ≥ 5, the long side alone covers this charge after subdividing into parts. -/
theorem broad {t v : ℝ} (_ht : 0 ≤ t) (ht' : t ≤ 9/10) (hv : 2 ≤ v) :
    let cost := (63/25*t+7/250)*v + 7/2*((9/10)^2-t^2)
    cost + 4/125 ≤ price t*(v-1) + 14/5 ∧
    (5 ≤ v → cost + 4/125 ≤ price t*v) := by
  dsimp only [price]
  have h1 : 0 ≤ 7/10+11/5*t - (63/25*t+7/250) := by linarith
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hv) h1, sq_nonneg (t-71/175)]
  · intro h5
    nlinarith [mul_nonneg (sub_nonneg.mpr h5) h1, sq_nonneg (t-8/35)]

noncomputable def potential (t w s : ℝ) : ℝ :=
  if s < t then 0 else min (14/5) (price (t/s))*(w-s)+14/5*s

noncomputable def cost (t u e : ℝ) : ℝ :=
  let s := min u e
  let w := max u e
  if s < t then 0 else if 2*t ≤ s then 9/5*(w-s)+14/5*s else 14/5*w

theorem potential_le {t u e : ℝ} (ht : 0 ≤ t) :
    potential t (max u e) (min u e) ≤ cost t u e := by
  have hle : min u e ≤ max u e := (min_le_left u e).trans (le_max_left u e)
  have hw := sub_nonneg.mpr hle
  dsimp only [cost, potential]
  split
  · exact le_rfl
  · split
    · rename_i h
      have hd : t / min u e ≤ 1/2 := by
        by_cases hh : 0 < min u e
        · rw [div_le_iff₀ hh]
          linarith
        · have he : min u e = 0 := by linarith
          rw [he, div_zero]
          norm_num
      have hq : min (14/5) (price (t/min u e)) ≤ 9/5 := by
        apply (min_le_right _ _).trans
        unfold price
        linarith
      exact add_le_add_left (mul_le_mul_of_nonneg_right hq hw) _
    · have hq := min_le_left (14/5 : ℝ) (price (t/min u e))
      nlinarith [mul_le_mul_of_nonneg_right hq hw]

theorem cost_cap {t u e v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : e ≤ u+v/200) :
    cost t u e ≤ 14/5*(u+v/200) := by
  have h1 : max u e ≤ u+v/200 := max_le (by linarith) he
  have h2 : min u e ≤ u := min_le_left _ _
  dsimp only [cost]
  split_ifs <;> linarith

theorem cost_missing {t u e : ℝ} (h : e < t) : cost t u e = 0 := by
  exact ite_eq_left ((min_le_right _ _).trans_lt h)

theorem cost_discount {t u e : ℝ} (hu : e ≤ u) (ht : 2*t ≤ e) (ht0 : 0 ≤ t) :
    cost t u e = 14/5*u - (u-e) := by
  simp only [cost, min_eq_right hu, max_eq_left hu, ite_eq_right (show ¬ e < t by linarith),
    ite_eq_left ht]
  ring

end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
noncomputable section

structure Box where
  p : ℕ
  q : ℕ
  t : ℕ
  z : ℕ

def Box.holds (a : Box) (v t : ℝ) : Prop :=
  10000 ≤ a.p ∧ a.t ≤ a.q ∧
  a.p ≤ 10000*v ∧ 10000*v ≤ a.q ∧
  a.t ≤ 10000*t ∧ 10000*t ≤ a.z

def Box.lb (a : Box) (m : ℕ) := max 1000 (ceilDiv a.q (m+1))
def Box.ub (a : Box) (m : ℕ) := min 9000 (a.p/m)
def Box.a (a : Box) (m : ℕ) := max (a.lb m) (ceilDiv (200*(a.q-a.t)) (199*m))
def Box.b (a : Box) (m : ℕ) := max (a.lb m) (ceilDiv (200*a.q) (200+199*m))
def Box.c (a : Box) (m : ℕ) := min (a.ub m) ((a.p-2*a.z)/m)
def Box.value (a : Box) : ℝ := (total a.p a.q a.t a.z 7 : ℝ)/(160*10000*10000)

def box (i j : ℕ) : Box := ⟨10000+250*i,10000+250*i+250,200*j,200*j+210⟩

private theorem locate (x : ℝ) (n : ℕ) (hn : 0 < n) (hx : 0 ≤ x) (hy : x ≤ n) :
    ∃ i : ℕ, i < n ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one] at hy
    by_cases h : (n:ℝ) ≤ x
    · exact ⟨n,Nat.lt_succ_self n,h,hy⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero (fun hn' => h (by simpa [hn'] using hx))
      obtain ⟨i,hi,hl,hr⟩ := ih hn' (le_of_not_ge h)
      exact ⟨i, Nat.lt_succ_of_lt hi,hl,hr⟩

theorem choose_interval {v t : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 9/10) :
    ∃ i j, i < 40 ∧ j < 45 ∧ (∀ y : ℝ, t ≤ y → y ≤ t+1/1000 → (box i j).holds v y) := by
  obtain ⟨i,hi,hi1,hi2⟩ := locate (40*(v-1)) 40 (by decide) (by linarith)
    (by norm_num; linarith)
  obtain ⟨j,hj,hj1,hj2⟩ := locate (50*t) 45 (by decide) (by linarith)
    (by norm_num; linarith)
  refine ⟨i,j,hi,hj,?_⟩
  intro y hy hy'
  dsimp only [Box.holds, box]
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩ <;> push_cast <;> linarith

theorem choose_box {v t : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 9/10) :
    ∃ i j, i < 40 ∧ j < 45 ∧ (box i j).holds v t := by
  obtain ⟨i,hi,hi1,hi2⟩ := locate (40*(v-1)) 40 (by decide) (by linarith)
    (by norm_num; linarith)
  obtain ⟨j,hj,hj1,hj2⟩ := locate (50*t) 45 (by decide) (by linarith)
    (by norm_num; linarith)
  refine ⟨i,j,hi,hj,?_⟩
  dsimp only [Box.holds, box]
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩ <;> push_cast <;> linarith

private theorem test_parse (i j : ℕ) (hi : i < 40) (hj : j < 45) :
    let a := box i j
    (63/25*(a.z/10000)+7/250)*(a.q/10000) + 3/200 ≤
      a.value + price (a.t/10000)*(a.p/10000-1) := by
  let a := box i j
  have h : 160*(2520*a.q*a.z+28*a.q*10000+15*10000*10000) ≤
      1000*total a.p a.q a.t a.z 7 + 160*(700+44*j)*(a.p-10000)*10000 :=
    of_decide_eq_true (certificate i j hi hj)
  have hh : (160:ℝ)*(2520*a.q*a.z+28*a.q*10000+15*10000*10000) ≤
      1000*(total a.p a.q a.t a.z 7 : ℝ) +
        160*(700+44*(j:ℝ))*((a.p-10000:ℕ):ℝ)*10000 := by exact_mod_cast h
  have hp : 10000 ≤ a.p := Nat.le_add_right _ _
  rw [Nat.cast_sub hp] at hh
  push_cast at hh
  have ht : (a.t:ℝ) = 200*j := by simp [a,box]
  change (63/25*(a.z/10000)+7/250)*(a.q/10000) + 3/200 ≤
      a.value + price (a.t/10000)*(a.p/10000-1)
  rw [ht]
  unfold Box.value price
  linarith

theorem test_real (i j : ℕ) (hi : i < 40) (hj : j < 45) {v t : ℝ}
    (h : (box i j).holds v t) :
    (63/25*t+7/250)*v + 3/200 ≤ (box i j).value + price t*(v-1) := by
  let a := box i j
  obtain ⟨hp,_,hv,hv',ht,ht'⟩ := h
  have hp' : (10000:ℝ) ≤ a.p := by exact_mod_cast hp
  have ht0 : 0 ≤ (a.t:ℝ) := by positivity
  have hL : (63/25*t+7/250)*v ≤ (63/25*(a.z/10000)+7/250)*(a.q/10000) := by
    exact mul_le_mul (by change 10000*t ≤ (a.z:ℝ) at ht'; linarith)
      (by change 10000*v ≤ (a.q:ℝ) at hv'; linarith)
      (by change (a.p:ℝ) ≤ 10000*v at hv; linarith) (by positivity)
  have hR : price (a.t/10000)*(a.p/10000-1) ≤ price t*(v-1) := by
    change (a.t:ℝ) ≤ 10000*t at ht
    change (a.p:ℝ) ≤ 10000*v at hv
    unfold price
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  exact ((add_le_add_left hL _).trans (test_parse i j hi hj)).trans (add_le_add_right hR _)

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
noncomputable section

def Member (m : ℕ) (v u : ℝ) : Prop := m*u ≤ v ∧ v < ((m:ℝ)+1)*u

theorem Member_unique {m n : ℕ} {v u : ℝ} (hu : 0 ≤ u)
    (hm : Member m v u) (hn : Member n v u) : m = n := by
  have f (i j : ℕ) (hi : Member i v u) (hj : Member j v u) : ¬ i < j := by
    intro h
    have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    exact (hi.2.trans_le ((mul_le_mul_of_nonneg_right h' hu).trans hj.1)).false
  exact le_antisymm (not_lt.mp (f n m hn hm)) (not_lt.mp (f m n hm hn))

theorem ceil_bound (x d : ℕ) (hd : 0 < d) : x ≤ ceilDiv x d*d := by
  have h := Nat.div_add_mod (x+d-1) d
  have h' := Nat.mod_lt (x+d-1) hd
  rw [Nat.mul_comm] at h
  unfold ceilDiv
  omega

variable {a : Box} {v t u e : ℝ} {m : ℕ}

theorem Box.member (h : a.holds v t) (hm : 0 < m)
    (hl : a.lb m < 10000*u) (hr : 10000*u < a.ub m) :
    Member m v u := by
  have h1 : (a.q:ℝ) ≤ a.lb m * ((m:ℝ)+1) := by
    have e : a.q ≤ a.lb m * (m+1) := (ceil_bound _ _ (Nat.succ_pos _)).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
    exact_mod_cast e
  have h2 : (a.ub m:ℝ) * m ≤ a.p := by
    have e : a.ub m * m ≤ a.p := (Nat.mul_le_mul_right m (min_le_right _ _)).trans
      (Nat.div_mul_le_self _ _)
    exact_mod_cast e
  have hm' : (0:ℝ) < m := by positivity
  obtain ⟨_,_,hv,hv',_,_⟩ := h
  exact ⟨by nlinarith [mul_lt_mul_of_pos_right hr hm'],
         by nlinarith [mul_lt_mul_of_pos_right hl (show 0<(m:ℝ)+1 by positivity)]⟩

theorem Box.low (h : a.holds v t) (hm : 0 < m)
    (hl : a.a m < 10000*u) (he : e ≤ v-199/200*m*u) : e < t := by
  obtain ⟨_,htq,_,hv',ht,_⟩ := h
  have h1 : (200:ℝ)*(a.q-a.t) ≤ (a.a m:ℝ)*(199*m) := by
    have e1 : 200*(a.q-a.t) ≤ a.a m * (199*m) :=
      (ceil_bound _ _ (by positivity)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    have e2 : (200:ℝ)*((a.q-a.t:ℕ):ℝ) ≤ (a.a m:ℝ)*(199*m) := by exact_mod_cast e1
    rwa [Nat.cast_sub htq] at e2
  have h2 := mul_lt_mul_of_pos_right hl (show (0:ℝ)<199*m by positivity)
  linarith

theorem Box.high (h : a.holds v t) (hm : 0 < m)
    (hl : a.b m < 10000*u) (hr : 10000*u < a.c m)
    (he : v-m*u ≤ e) (he' : e ≤ v-199/200*m*u) :
    2*t ≤ e ∧ e ≤ u ∧ e ≤ a.q/10000-199/200*m*u := by
  obtain ⟨_,_,hv,hv',_,ht'⟩ := h
  have h1 : (200:ℝ)*a.q ≤ (a.b m:ℝ)*(200+199*m) := by
    have e1 : 200*a.q ≤ a.b m*(200+199*m) :=
      (ceil_bound _ _ (by positivity)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
    exact_mod_cast e1
  have hm' : 0 < (m:ℝ) := by positivity
  have hp : 0 < (a.c m:ℝ) := lt_of_le_of_lt (by positivity) (hl.trans hr)
  have hc : 0 < a.c m := by exact_mod_cast hp
  have h2 : (a.c m:ℝ)*m+2*a.z ≤ a.p := by
    have h3 : a.c m * m ≤ a.p-2*a.z := (Nat.mul_le_mul_right m (min_le_right _ _)).trans
      (Nat.div_mul_le_self _ _)
    have h4 : 0 < a.c m * m := by positivity
    exact_mod_cast (show a.c m*m + 2*a.z ≤ a.p by omega)
  have h3 := mul_lt_mul_of_pos_right hl (show (0:ℝ)<200+199*m by positivity)
  have h4 := mul_lt_mul_of_pos_right hr hm'
  exact ⟨by linarith, by linarith, by linarith⟩

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
open Finset
noncomputable section

def splitPoint (n k : ℕ) : ℝ := (2*k+1)/(20000*n:ℝ)
def choices (n : ℕ) : Finset ℕ := Ico (1000*n) (9000*n)

theorem split_mem {n k a b : ℕ} (hn : 0 < n) (hk : k ∈ Ico (a*n) (b*n)) :
    a < 10000*splitPoint n k ∧ 10000*splitPoint n k < b := by
  obtain ⟨hk1,hk2⟩ := mem_Ico.mp hk
  have h1 : (a:ℝ)*n ≤ k := by exact_mod_cast hk1
  have h2 : (k:ℝ)+1 ≤ b*n := by exact_mod_cast hk2
  unfold splitPoint
  constructor <;> field_simp <;> linarith

theorem odd_sum (a b : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Ico a b, (2*k+1:ℝ)) = (b:ℝ)^2-a^2 := by
  have prefixSum (n : ℕ) : (∑ k ∈ range n, (2*k+1:ℝ)) = (n:ℝ)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  have he : range a ∪ Ico a b = range b := by
    ext k
    simp only [mem_union,mem_range,mem_Ico]
    omega
  have hd : Disjoint (range a) (Ico a b) := by
    rw [disjoint_left]
    intro k hk hk'
    exact (not_le.mpr (mem_range.mp hk)) (mem_Ico.mp hk').1
  have h := sum_union (f:=fun k : ℕ => (2*k+1:ℝ)) hd
  rw [he,prefixSum,prefixSum] at h
  linarith

theorem split_sum {n : ℕ} (hn : 0 < n) (a b : ℕ) (hab : a ≤ b) :
    (∑ k ∈ Ico (a*n) (b*n), splitPoint n k) = n*((b:ℝ)^2-a^2)/20000 := by
  unfold splitPoint
  simp only [div_eq_mul_inv,← sum_mul]
  rw [odd_sum _ _ (Nat.mul_le_mul_right _ hab)]
  push_cast
  field_simp

theorem low_sum {n : ℕ} (hn : 0 < n) (a h : ℕ) :
    (∑ k ∈ Ico (a*n) (h*n), 14/5*splitPoint n k) =
      n/4000000 * (560*((h*h-a*a:ℕ):ℝ)) := by
  by_cases hah : a ≤ h
  · have hm := Nat.mul_le_mul hah hah
    rw [← mul_sum, split_sum hn _ _ hah, Nat.cast_sub hm]
    push_cast
    ring
  · have hle := le_of_not_ge hah
    rw [Ico_eq_empty_of_le (Nat.mul_le_mul_right _ hle),sum_empty,
        Nat.sub_eq_zero_of_le (Nat.mul_le_mul hle hle)]
    simp

theorem high_sum {n : ℕ} (hn : 0 < n) (b c q m : ℕ)
    (hb : 200*q ≤ b*(200+199*m)) :
    (∑ k ∈ Ico (b*n) (c*n), ((1+199/200*m)*splitPoint n k-q/10000)) =
      n/4000000 * (((c-b)*((200+199*m)*(c+b)-400*q):ℕ):ℝ) := by
  by_cases hbc : b ≤ c
  · have hl : 400*q ≤ (200+199*m)*(c+b) := by
      have hh := Nat.mul_le_mul_right (200+199*m) hbc
      nlinarith
    have he : c*n-b*n = (c-b)*n := (Nat.sub_mul _ _ _).symm
    rw [sum_sub_distrib, ← mul_sum, split_sum hn _ _ hbc, sum_const, Nat.card_Ico, he,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hbc, Nat.cast_mul,
      Nat.cast_sub hbc, Nat.cast_sub hl]
    push_cast
    ring
  · have hle := le_of_not_ge hbc
    rw [Ico_eq_empty_of_le (Nat.mul_le_mul_right _ hle),sum_empty,Nat.sub_eq_zero_of_le hle]
    simp

def low (a : Box) (n m : ℕ) := Ico (a.a m*n) (a.ub m*n)
def high (a : Box) (n m : ℕ) := Ico (a.b m*n) (a.c m*n)
def loss (a : Box) (n m k : ℕ) : ℝ :=
  (if k ∈ low a n m then 14/5*splitPoint n k else 0) +
  (if k ∈ high a n m then (1+199/200*m)*splitPoint n k-a.q/10000 else 0)

theorem loss_sum (a : Box) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∑ k ∈ choices n, loss a n m k) =
     n/4000000*(saving a.p a.q a.t a.z m:ℝ) := by
  have hl : low a n m ⊆ choices n := by
    apply Ico_subset_Ico
    · exact Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _))
    · exact Nat.mul_le_mul_right _ (min_le_left _ _)
  have hh : high a n m ⊆ choices n := by
    apply Ico_subset_Ico
    · exact Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_left _ _))
    · exact Nat.mul_le_mul_right _ ((min_le_left _ _).trans (min_le_left _ _))
  have hb : 200*a.q ≤ a.b m*(200+199*m) :=
    (ceil_bound _ _ (by positivity)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))
  unfold loss
  rw [sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,filter_mem_eq_inter,
    inter_eq_right.mpr hl, inter_eq_right.mpr hh]
  unfold low high
  rw [low_sum hn, high_sum hn _ _ _ _ hb, ← mul_add]
  simp only [saving,Box.a,Box.b,Box.c,Box.lb,Box.ub,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
open Finset
noncomputable section

/-- The actual width of the endpoint need not be known when choosing the cut.
All allowed label assignments stay in this interval. -/
def FitsEnd (v u e : ℝ) (m : ℕ) : Prop :=
  Member m v u ∧ v-m*u ≤ e ∧ e ≤ v-199/200*m*u

theorem FitsEnd.cap {v u e : ℝ} {m : ℕ} (h : FitsEnd v u e m) :
    e ≤ u+v/200 := by
  obtain ⟨⟨h1,h2⟩,_,h3⟩ := h
  linarith

variable {a : Box} {v t u e : ℝ} {m n k j : ℕ}

theorem low_valid (hb : a.holds v t) (hn : 0 < n) (hm : 0 < m)
    (he : FitsEnd v (splitPoint n k) e j)
    (hk : k ∈ low a n m) : m = j ∧ e < t := by
  have hu : 0 ≤ splitPoint n k := by unfold splitPoint; positivity
  obtain ⟨hl,hh⟩ := split_mem hn hk
  have h₀ : (a.lb m:ℝ) ≤ a.a m := by exact_mod_cast (show a.lb m ≤ a.a m from le_max_left _ _)
  have h := Member_unique hu (Box.member hb hm (h₀.trans_lt hl) hh) he.1
  subst j
  exact ⟨rfl, Box.low hb hm hl he.2.2⟩

theorem high_valid (hb : a.holds v t) (hn : 0 < n) (hm : 0 < m)
    (he : FitsEnd v (splitPoint n k) e j)
    (hk : k ∈ high a n m) :
    m = j ∧ 2*t ≤ e ∧ e ≤ splitPoint n k ∧
      e ≤ a.q/10000-199/200*m*splitPoint n k := by
  have hu : 0 ≤ splitPoint n k := by unfold splitPoint; positivity
  obtain ⟨hl,hh⟩ := split_mem hn hk
  have h₀ : (a.lb m:ℝ) ≤ a.b m := by exact_mod_cast (show a.lb m ≤ a.b m from le_max_left _ _)
  have h₁ : (a.c m:ℝ) ≤ a.ub m := by exact_mod_cast (show a.c m ≤ a.ub m from min_le_left _ _)
  have h := Member_unique hu (Box.member hb hm (h₀.trans_lt hl) (hh.trans_le h₁)) he.1
  subst j
  exact ⟨rfl, Box.high hb hm hl hh he.2.1 he.2.2⟩

theorem loss_le (hb : a.holds v t) (hn : 0 < n) (hm : 0 < m) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (he : FitsEnd v (splitPoint n k) e j) :
    loss a n m k ≤ if m = j then
      14/5*(splitPoint n k+v/200) - cost t (splitPoint n k) e else 0 := by
  have hu : 0 ≤ splitPoint n k := by unfold splitPoint; positivity
  by_cases hl : k ∈ low a n m
  · obtain ⟨hj,hlt⟩ := low_valid hb hn hm he hl
    have hh : k ∉ high a n m := by
      intro h
      have h2 := (high_valid hb hn hm he h).2.1
      linarith
    rw [loss,ite_eq_left hl,ite_eq_right hh,ite_eq_left hj,cost_missing hlt]
    linarith
  · rw [loss,ite_eq_right hl,zero_add]
    by_cases hh : k ∈ high a n m
    · obtain ⟨hj,ht',hu',hq⟩ := high_valid hb hn hm he hh
      rw [ite_eq_left hh,ite_eq_left hj,cost_discount hu' ht' ht]
      linarith
    · rw [ite_eq_right hh]
      split
      · exact sub_nonneg.mpr (cost_cap hu hv he.cap)
      · exact le_rfl

theorem loss_charge (hb : a.holds v t) (hn : 0 < n) (ht : 0 ≤ t)
    (hv : 0 ≤ v) (he : FitsEnd v (splitPoint n k) e j) :
    (∑ i ∈ range 7, loss a n (i+1) k) ≤
      14/5*(splitPoint n k+v/200) - cost t (splitPoint n k) e := by
  let cap := 14/5*(splitPoint n k+v/200) - cost t (splitPoint n k) e
  have hc : 0 ≤ cap := sub_nonneg.mpr
    (cost_cap (by unfold splitPoint; positivity) hv he.cap)
  have ha (i : ℕ) : loss a n (i+1) k ≤ if i = j-1 then cap else 0 := by
    refine (loss_le hb hn (Nat.succ_pos i) ht hv he).trans ?_
    change (if i+1 = j then cap else 0) ≤ _
    split_ifs <;> first | exact hc | exact le_rfl | omega
  refine (sum_le_sum (s:=range 7) (fun i _ => ha i)).trans ?_
  rw [sum_ite_eq']
  split <;> first | exact hc | exact le_rfl

theorem total_charge (a : Box) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (∑ k ∈ choices n, ∑ i ∈ range m, loss a n (i+1) k) =
      n/4000000*(total a.p a.q a.t a.z m:ℝ) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [sum_range_succ,sum_add_distrib,ih,loss_sum a hn,total,
      Nat.cast_add, mul_add]

theorem small_average {v t : ℝ} (hv : 1 ≤ v) (hv' : v ≤ 2) (ht : 0 ≤ t)
    (ht' : t ≤ 9/10) (hn : 0 < n) (e : ℕ → ℝ)
    (he : ∀ k ∈ choices n, ∃ m, FitsEnd v (splitPoint n k) (e k) m) :
    (∑ k ∈ choices n, cost t (splitPoint n k) (e k)) ≤
      4000*n*(price t*(v-1)+14/5-63/25*t*v-3/200) := by
  obtain ⟨i,j,hi,hj,h⟩ := choose_box hv hv' ht ht'
  have hc (k : ℕ) (hk : k ∈ choices n) :=
    loss_charge h hn ht (zero_le_one.trans hv) (he k hk).choose_spec
  have hs := sum_le_sum hc
  have hh : ∑ k ∈ choices n, splitPoint n k = 4000*n := by
    unfold choices
    rw [split_sum hn _ _ (by decide)]
    norm_num
    ring
  have hcard : (choices n).card = 8000*n := by rw [choices, Nat.card_Ico]; omega
  rw [total_charge _ hn,sum_sub_distrib,← mul_sum,sum_add_distrib,hh,sum_const,
    hcard,nsmul_eq_mul] at hs
  push_cast at hs
  have hq := mul_le_mul_of_nonneg_left (test_real i j hi hj h) (Nat.cast_nonneg (α:=ℝ) n)
  unfold Box.value at hq
  linarith only [hs,hq]

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
open Finset
noncomputable section

private theorem bracket (x : ℝ) (n : ℕ) (hn : 0 < n) (hx : 0 ≤ x) (hy : x ≤ n) :
    ∃ i : ℕ, i < n ∧ i ≤ x ∧ x ≤ (i:ℝ)+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one] at hy
    by_cases h : (n:ℝ) ≤ x
    · exact ⟨n,Nat.lt_succ_self n,h,hy⟩
    · have hn' : 0 < n := Nat.pos_of_ne_zero (fun hn' => h (by simpa [hn'] using hx))
      obtain ⟨i,hi,hl,hr⟩ := ih hn' (le_of_not_ge h)
      exact ⟨i, Nat.lt_succ_of_lt hi,hl,hr⟩

private theorem sq_est {t : ℝ} {j : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 9/10)
    (hj : 10000*t ≤ j + (1:ℝ)) :
    (14/5)*((9000:ℝ)^2-j^2)/20000 ≤ 4000*(7/2*((9/10)^2-t^2)+1/1000) := by
  have h1 : 10000*t - 1 ≤ j := by linarith
  have h2 : 10000*t*(10000*t-1) ≤ 10000*t*j :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg (α:=ℝ) j)
  by_cases h : (j:ℝ) ≤ 9000
  · nlinarith
  · have h4 := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 9000) (le_of_not_ge h)
    nlinarith [sq_nonneg t]

theorem broad_average {t v : ℝ} {n : ℕ} (ht : 0 ≤ t) (ht' : t ≤ 9/10)
    (hv : 2 ≤ v) (hn : 0 < n) (e : ℕ → ℝ)
    (he : ∀ k ∈ choices n, ∃ m, FitsEnd v (splitPoint n k) (e k) m) :
    let charge := ∑ k ∈ choices n, cost t (splitPoint n k) (e k)
    charge ≤ 4000*n*(price t*(v-1)+14/5-63/25*t*v-31/1000) ∧
    (5 ≤ v → charge ≤ 4000*n*(price t*v-63/25*t*v-31/1000)) := by
  obtain ⟨j,hj,hj1,hj2⟩ := bracket (10000*t) 9000 (by decide)
    (by positivity) (by norm_num;linarith)
  let S := Ico (j*n) (9000*n)
  have hcap (k : ℕ) (hk : k ∈ choices n) :
      cost t (splitPoint n k) (e k) ≤
        (14/5)*(if k ∈ S then splitPoint n k else 0) + 14/5*(v/200) := by
    obtain ⟨m,em⟩ := he k hk
    have hu : 0 ≤ splitPoint n k := by unfold splitPoint; positivity
    by_cases hs : k ∈ S
    · rw [ite_eq_left hs,← mul_add]
      exact cost_cap hu (by linarith) em.cap
    · have hu' : splitPoint n k < t := by
        have hk' : k < j*n := lt_of_not_ge (fun hh => hs (mem_Ico.mpr ⟨hh,(mem_Ico.mp hk).2⟩))
        have hx := (split_mem hn (show k ∈ Ico (0*n) (j*n) from
          mem_Ico.mpr ⟨by simp,hk'⟩)).2
        linarith
      have hzero : min (splitPoint n k) (e k) < t := (min_le_left _ _).trans_lt hu'
      dsimp only [cost]
      rw [ite_eq_left hzero,ite_eq_right hs]
      linarith
  have s_le :
      (∑ k ∈ choices n with k ∈ S, splitPoint n k) ≤ ∑ k ∈ S, splitPoint n k := by
    exact sum_le_sum_of_subset_of_nonneg (fun k hk => (mem_filter.mp hk).2)
      (fun k _ _ => by unfold splitPoint; positivity)
  have hsum := sum_le_sum hcap
  have hc : (choices n).card = 8000*n := by rw [choices,Nat.card_Ico];omega
  rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,hc,nsmul_eq_mul] at hsum
  push_cast at hsum
  dsimp only [S] at s_le hsum
  rw [split_sum hn _ _ hj.le] at s_le
  have hh := mul_le_mul_of_nonneg_left (sq_est ht ht' hj2) (Nat.cast_nonneg (α:=ℝ) n)
  obtain ⟨b1,b2⟩ := broad ht ht' hv
  have hn' : (0:ℝ) < n := by positivity
  dsimp only
  constructor
  · have b := mul_le_mul_of_nonneg_left b1 hn'.le
    linarith only [hsum,s_le,hh,b,hn']
  · intro h5
    have b := mul_le_mul_of_nonneg_left (b2 h5) hn'.le
    linarith only [hsum,s_le,hh,b,hn']

end
end ReciprocalStrips.EndBound
end

section
namespace ReciprocalStrips.EndBound
open Finset
noncomputable section

def partner (n k : ℕ) := 10000*n-1-k

theorem partner_mem {n k : ℕ} (hk : k ∈ choices n) : partner n k ∈ choices n := by
  simp only [partner,choices,mem_Ico] at *
  omega

theorem split_pair {n k : ℕ} (hn : 0 < n) (hk : k ∈ choices n) :
    splitPoint n k + splitPoint n (partner n k) = 1 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hk
  have h : (partner n k:ℝ) + k + 1 = 10000*n := by
    exact_mod_cast (show partner n k + k + 1 = 10000*n by unfold partner;omega)
  unfold splitPoint
  field_simp
  linarith

theorem partner_sum (n : ℕ) (f : ℕ → ℝ) :
    (∑ k ∈ choices n, f (partner n k)) = ∑ k ∈ choices n, f k := by
  have h (k : ℕ) (hk : k ∈ choices n) : partner n (partner n k) = k := by
    obtain ⟨h1,h2⟩ := mem_Ico.mp hk
    unfold partner
    omega
  exact sum_bij' (fun i _ => partner n i) (fun i _ => partner n i)
    (fun _ h => partner_mem h) (fun _ h => partner_mem h) h h (fun _ _ => rfl)

def tag (v t z L u : ℝ) := if t < u ∧ u ≤ z then v/L else 0

theorem tag_sum {n : ℕ} (hn : 0 < n) {v t z L : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 10) (hz : t ≤ z)
    (hL : 0 < L) (hw : z-t ≤ 126/125*t*L) (hnL : 1 ≤ n*L) :
    (∑ k ∈ choices n, tag v t z L (splitPoint n k)) ≤
      4000*n*(63/25*t*v+1/400) := by
  let S := (choices n).filter (fun k => t < splitPoint n k ∧ splitPoint n k ≤ z)
  have hh (k : ℕ) (hk : k ∈ S) : t ≤ splitPoint n k ∧ splitPoint n k ≤ z := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hk
    exact ⟨h1.le,h2⟩
  have hspace (i : ℕ) (_ : i ∈ S) (j : ℕ) (_ : j ∈ S) (_ : i ≤ j) :
      ((j:ℝ)-i) * (1/(10000*n)) ≤ splitPoint n j - splitPoint n i := by
    apply le_of_eq
    unfold splitPoint
    field_simp
    ring
  have hw' (k : ℕ) (_ : k ∈ S) : v/L ≤ v/L := le_rfl
  have hc := Spacing.window S (splitPoint n) (fun _ => v/L) hz (by positivity)
    (by positivity) hh hw' hspace
  unfold tag
  rw [← sum_filter]
  refine hc.trans ?_
  have hw2 := mul_le_mul_of_nonneg_right hw (show 0 ≤ (n:ℝ)*v by positivity)
  field_simp
  linarith

/-- One pair of split rows. The costs charge a test window and the
continuation potential at the two new ends. The estimate holds for an
arbitrary assignment of labels satisfying the width bounds. -/
def charge (v t z L u e : ℝ) :=
  tag v t z L u + potential t (max u e) (min u e)

theorem pair_estimate {n : ℕ} (hn : 0 < n) {v t z L : ℝ}
    (hv : 1 ≤ v) (hv' : v ≤ 10) (ht : 0 ≤ t) (ht' : t ≤ 9/10)
    (hz : t ≤ z) (hL : 0 < L) (hw : z-t ≤ 126/125*t*L) (hnL : 1 ≤ n*L)
    (e : ℕ → ℝ) (he : ∀ k ∈ choices n, ∃ m, FitsEnd v (splitPoint n k) (e k) m) :
    let f := fun k => charge v t z L (splitPoint n k) (e k)
    let S := ∑ k ∈ choices n, (f k + f (partner n k))
    S ≤ 8000*n*(price t*(v-1)+14/5-3/400) ∧
    (5 ≤ v → S ≤ 8000*n*(price t*v-3/400)) := by
  let f := fun k => charge v t z L (splitPoint n k) (e k)
  have hc : (∑ k ∈ choices n, f k) ≤
      4000*n*(63/25*t*v+1/400) + ∑ k ∈ choices n, cost t (splitPoint n k) (e k) := by
    dsimp only [f,charge]
    rw [sum_add_distrib]
    exact add_le_add (tag_sum hn (zero_le_one.trans hv) hv' hz hL hw hnL)
      (sum_le_sum fun _ _ => potential_le ht)
  have heq : (∑ k ∈ choices n, (f k+f (partner n k))) = 2*∑ k ∈ choices n, f k := by
    rw [sum_add_distrib,partner_sum,two_mul]
  change (∑ k ∈ choices n, (f k+f (partner n k))) ≤ _ ∧
    (5 ≤ v → (∑ k ∈ choices n, (f k+f (partner n k))) ≤ _)
  rw [heq]
  rcases lt_or_ge v 2 with h|h
  · have hs := small_average hv h.le ht ht' hn e he
    exact ⟨by linarith [Nat.cast_nonneg (α:=ℝ) n],fun h' => by linarith⟩
  · obtain ⟨hs,hs'⟩ := broad_average ht ht' h hn e he
    exact ⟨by linarith, fun h' => by linarith [hs' h']⟩

end
end ReciprocalStrips.EndBound
end

section
/-! Rounding a convex allocation of each job to a single option.
Every column has nonnegative costs of sum at most D. The rounded
load exceeds its original value by at most D at any resource. -/

namespace ReciprocalStrips.Allocation
open scoped Classical
open Finset

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

private noncomputable def lin (c : A → I → ℝ) : (I → ℝ) →ₗ[ℝ] (A → ℝ) where
  toFun v a := ∑ i, c a i * v i
  map_add' v w := by
    ext
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' x v := by
    ext
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem nullvec (c : A → I → ℝ) (h : Fintype.card A < Fintype.card I) :
    ∃ v : I → ℝ, (∀ a, ∑ i, c a i * v i = 0) ∧ ∃ i, 0 < v i := by
  have hk : LinearMap.ker (lin c) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hz (a : A) : ∑ i, c a i * v i = 0 :=
    congrFun (LinearMap.mem_ker.mp hv) a
  by_cases hp : ∃ i, 0 < v i
  · exact ⟨v,hz,hp⟩
  · refine ⟨-v, ?_, ?_⟩
    · intro a
      simp only [Pi.neg_apply, mul_neg, sum_neg_distrib, hz, neg_zero]
    · by_contra hneg
      apply hv0
      funext i
      have h1 : v i ≤ 0 := not_lt.mp (fun he => hp ⟨i,he⟩)
      have h2 : -v i ≤ 0 := not_lt.mp (fun he => hneg ⟨i,he⟩)
      exact le_antisymm h1 (neg_nonpos.mp h2)

noncomputable def eval (w x : I → ℝ) : ℝ := ∑ i, w i * x i
noncomputable def ind (o : I → A) (a : A) (i : I) : ℝ := if o i = a then 1 else 0
noncomputable def live (x : I → ℝ) (i : I) : ℝ := if x i = 0 then 0 else 1
noncomputable def killed (x : I → ℝ) : Finset I := univ.filter (fun i => x i = 0)

omit [Fintype A] in
private theorem live_upper {x : I → ℝ} (o : I → A)
    (hx : ∀ i, 0 ≤ x i) (ho : ∀ a, eval (ind o a) x = 1) (i : I) :
    x i ≤ live x i := by
  by_cases h : x i = 0
  · simp [live,h]
  rw [live, ite_eq_right h, ← ho (o i)]
  have hm : ind o (o i) i * x i ≤ ∑ j, ind o (o i) j * x j := by
    refine single_le_sum (f := fun j => ind o (o i) j * x j) ?_ (mem_univ i)
    intro j _
    exact mul_nonneg (by unfold ind; split <;> norm_num) (hx j)
  simpa only [ind, ite_true, one_mul, eval] using hm

private theorem eval_sum (o : I → A) (x : I → ℝ) (ho : ∀ a, eval (ind o a) x = 1) :
    ∑ i, x i = (Fintype.card A : ℝ) := by
  calc
    ∑ i, x i = ∑ i, ∑ a, ind o a i * x i := by
      simp [ind, ite_mul]
    _ = ∑ a, eval (ind o a) x := sum_comm
    _ = _ := by simp [ho]

private theorem live_sum (x : I → ℝ) :
    ∑ i, live x i = (Fintype.card I : ℝ) - (killed x).card := by
  have e : ∀ i, live x i = 1 - (if x i = 0 then (1:ℝ) else 0) := by
    intro i
    unfold live
    split <;> simp
  simp only [e, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    mul_one, sum_boole, killed]

noncomputable def urgent (w : B → I → ℝ) (L : B → ℝ) (D : ℝ) (x : I → ℝ) :
    Finset B := univ.filter fun b => L b + D < eval (w b) (live x)

private theorem resource_count (o : I → A) (w : B → I → ℝ) (L : B → ℝ)
    (D : ℝ) (hD : 0 < D) (hw : ∀ b i, 0 ≤ w b i) (hs : ∀ i, ∑ b, w b i ≤ D)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (ho : ∀ a, eval (ind o a) x = 1)
    (hL : ∀ b, eval (w b) x ≤ L b ∨ eval (w b) (live x) ≤ L b + D)
    (hbad : ¬ ∀ i, x i = 0 ∨ x i = 1) :
    Fintype.card A + ((killed x).card + (urgent w L D x).card) < Fintype.card I := by
  let S := urgent w L D x
  let g := fun i => live x i - x i
  have hg (i : I) : 0 ≤ g i := sub_nonneg.mpr (live_upper o hx ho i)
  have hgpos : 0 < ∑ i, g i := by
    push Not at hbad
    obtain ⟨i,hi,hi'⟩ := hbad
    apply sum_pos' (fun j _ => hg j)
    refine ⟨i,mem_univ _,lt_of_le_of_ne (hg i) ?_⟩
    simp [g,live,hi]
    exact fun e => hi' (by linarith)
  have hb (b : B) (hb : b ∈ S) : D < ∑ i, w b i * g i := by
    obtain ⟨_,hu⟩ := mem_filter.mp hb
    have he := (hL b).resolve_right (not_le.mpr hu)
    change L b + D < eval (w b) (live x) at hu
    simp only [g, mul_sub, sum_sub_distrib]
    change D < eval (w b) (live x) - eval (w b) x
    linarith
  have hlt : (S.card : ℝ) * D < D * ∑ i, g i := by
    by_cases hS : S.Nonempty
    · calc
        _ = ∑ _ ∈ S, D := by simp
        _ < ∑ b ∈ S, ∑ i, w b i * g i := sum_lt_sum_of_nonempty hS hb
        _ = ∑ i, ∑ b ∈ S, w b i * g i := sum_comm
        _ ≤ _ := by
          rw [mul_sum]
          refine sum_le_sum fun i _ => ?_
          rw [← sum_mul]
          apply mul_le_mul_of_nonneg_right _ (hg i)
          exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
            (fun b _ _ => hw b i)).trans (hs i)
    · rw [not_nonempty_iff_eq_empty.mp hS, card_empty, Nat.cast_zero, zero_mul]
      exact mul_pos hD hgpos
  rw [mul_comm (S.card : ℝ)] at hlt
  have hlt' := (mul_lt_mul_iff_right₀ hD).mp hlt
  dsimp only [g] at hlt'
  rw [sum_sub_distrib, live_sum, eval_sum o x ho] at hlt'
  have hh : (Fintype.card A : ℝ) + ((killed x).card + (S.card : ℝ)) < Fintype.card I :=
    by linarith
  exact_mod_cast hh

omit [Fintype B] in
private theorem direction (o : I → A) (w : B → I → ℝ) (x : I → ℝ) (S : Finset B)
    (h : Fintype.card A + ((killed x).card + S.card) < Fintype.card I) :
    ∃ v : I → ℝ, (∀ a, eval (ind o a) v = 0) ∧ (∀ i, x i = 0 → v i = 0) ∧
      (∀ b ∈ S, eval (w b) v = 0) ∧ ∃ i, 0 < v i := by
  let c : (A ⊕ (killed x) ⊕ S) → I → ℝ := Sum.elim (ind o)
    (Sum.elim (fun j i => if (j:I) = i then 1 else 0) (fun b => w b))
  obtain ⟨v,hv,hpos⟩ := nullvec c (by simpa only [Fintype.card_sum, Fintype.card_coe] using h)
  refine ⟨v, fun a => hv (.inl a), ?_, fun b hb => hv (.inr (.inr ⟨b,hb⟩)), hpos⟩
  intro i hi
  have hz := hv (.inr (.inl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
  simpa [c,ite_mul] using hz

theorem advance (x v : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ i, x i = 0 → v i = 0) (hp : ∃ i, 0 < v i) :
    ∃ t : ℝ, let y := fun i => x i - t*v i
             (∀ i, 0 ≤ y i) ∧ killed x ⊂ killed y := by
  let P := univ.filter fun i => 0 < v i
  have hP : P.Nonempty := by
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := exists_min_image P (fun j => x j / v j) hP
  have hvi := (mem_filter.mp hi).2
  let t := x i / v i
  have ht : 0 ≤ t := div_nonneg (hx i) hvi.le
  refine ⟨t,?_,?_,?_⟩
  · intro j
    apply sub_nonneg.mpr
    by_cases hj : 0 < v j
    · exact (le_div_iff₀ hj).mp (hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht (not_lt.mp hj)).trans (hx j)
  · intro j hj
    have h := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by simp [h,hz j h]⟩
  · intro h
    have hxi : x i ≠ 0 := fun he => hvi.ne' (hz i he)
    apply hxi
    exact (mem_filter.mp (h (show i ∈ _ from mem_filter.mpr ⟨mem_univ _,by
      change x i - x i / v i * v i = 0
      rw [div_mul_cancel₀ _ hvi.ne', sub_self]⟩))).2

theorem preserve (w x v : I → ℝ) (t : ℝ) (hv : eval w v = 0) :
    eval w (fun i => x i - t*v i) = eval w x := by
  have e : (∑ i, w i * (t*v i)) = 0 := by
    calc
      _ = t * eval w v := by
        rw [eval,mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by rw [hv,mul_zero]
  simp only [eval, mul_sub, sum_sub_distrib, e, sub_zero]

private theorem live_mono {x y : I → ℝ} (h : killed x ⊆ killed y)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) : eval w (live y) ≤ eval w (live x) := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases hi : x i = 0
  · have hj : y i = 0 := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,hi⟩))).2
    simp [live,hi,hj]
  · simp only [live,ite_eq_right hi]
    split <;> norm_num

private theorem round_aux (o : I → A) (w : B → I → ℝ) (L : B → ℝ)
    (D : ℝ) (hD : 0 < D) (hw : ∀ b i, 0 ≤ w b i) (hs : ∀ i, ∑ b, w b i ≤ D)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (ho : ∀ a, eval (ind o a) x = 1)
    (hL : ∀ b, eval (w b) x ≤ L b ∨ eval (w b) (live x) ≤ L b + D) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ a, eval (ind o a) y = 1) ∧
      (∀ b, eval (w b) y ≤ L b + D) ∧ killed x ⊆ killed y := by
  by_cases hbad : ∀ i, x i = 0 ∨ x i = 1
  · refine ⟨x,hbad,ho,?_,Subset.rfl⟩
    intro b
    rcases hL b with he|he
    · exact he.trans (le_add_of_nonneg_right hD.le)
    · have hl : live x = x := by
        funext i
        rcases hbad i with hi|hi <;> simp [live,hi]
      exact hl ▸ he
  · obtain ⟨v,hv,hz,hu,hp⟩ := direction o w x (urgent w L D x)
        (resource_count o w L D hD hw hs x hx ho hL hbad)
    obtain ⟨t,hy,hxy⟩ := advance x v hx hz hp
    let y := fun i => x i - t*v i
    have ho' (a : A) : eval (ind o a) y = 1 :=
      (preserve _ x v t (hv a)).trans (ho a)
    have hL' (b : B) : eval (w b) y ≤ L b ∨ eval (w b) (live y) ≤ L b + D := by
      by_cases hb : L b + D < eval (w b) (live x)
      · have he := hu b (mem_filter.mpr ⟨mem_univ _,hb⟩)
        left
        exact (preserve _ x v t he).trans_le ((hL b).resolve_right (not_le.mpr hb))
      · exact Or.inr ((live_mono hxy.1 _ (hw b)).trans (not_lt.mp hb))
    obtain ⟨z,hz1,hz2,hz3,hz4⟩ := round_aux o w L D hD hw hs y hy ho' hL'
    exact ⟨z,hz1,hz2,hz3,hxy.1.trans hz4⟩
termination_by Fintype.card I - (killed x).card
decreasing_by
  have h1 : (killed x).card < (killed y).card := card_lt_card hxy
  have h2 := card_le_univ (killed y)
  change Fintype.card I - (killed y).card < Fintype.card I - (killed x).card
  omega

/-- Round an assignment with nonnegative costs, preserving every unit quota
    and never using a forbidden option. -/
theorem round (o : I → A) (w : B → I → ℝ) (D : ℝ) (hD : 0 < D)
    (hw : ∀ b i, 0 ≤ w b i) (hs : ∀ i, ∑ b, w b i ≤ D)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) (ho : ∀ a, eval (ind o a) x = 1) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ a, eval (ind o a) y = 1) ∧
      (∀ b, eval (w b) y ≤ eval (w b) x + D) ∧ (∀ i, x i = 0 → y i = 0) := by
  obtain ⟨y,hy,hy1,hy2,hy3⟩ := round_aux o w (fun b => eval (w b) x) D hD hw hs x hx ho
    (fun _ => Or.inl le_rfl)
  exact ⟨y,hy,hy1,hy2,fun i hi => (mem_filter.mp (hy3 (mem_filter.mpr ⟨mem_univ _,hi⟩))).2⟩

end ReciprocalStrips.Allocation
end

section
namespace ReciprocalStrips.Allocation
open scoped Classical
open Finset

namespace Quota

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

noncomputable section

def fixed (x : I → ℝ) := univ.filter (fun i => x i = 0 ∨ x i = 1)
def active (o : I → A) (x : I → ℝ) :=
  univ.filter (fun a => ∃ i, o i = a ∧ x i ≠ 0 ∧ x i ≠ 1)

def lower (x : I → ℝ) (i : I) : ℝ := if x i = 1 then 1 else 0
def up (x : I → ℝ) (i : I) : ℝ := if x i = 0 then 0 else 1
def f (x : I → ℝ) (i : I) := x i - lower x i
def g (x : I → ℝ) (i : I) := up x i - x i
def Inside (x : I → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Extends (x y : I → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1 → y i = x i

omit [Fintype I] in
theorem Inside.f_nonneg {x : I → ℝ} (hx : Inside x) (i : I) : 0 ≤ f x i := by
  unfold f lower
  split <;> linarith [(hx i).1]

omit [Fintype I] in
theorem Inside.g_nonneg {x : I → ℝ} (hx : Inside x) (i : I) : 0 ≤ g x i := by
  unfold g up
  split <;> linarith [(hx i).2]

omit [Fintype I] in
theorem Extends.monotone {x y : I → ℝ} (h : Extends x y) (i : I) :
    up y i ≤ up x i ∧ lower x i ≤ lower y i := by
  by_cases he : x i = 0 ∨ x i = 1
  · simp only [up,lower,h i he,le_refl,and_self]
  · push Not at he
    simp only [up,lower,ite_eq_right he.1,ite_eq_right he.2]
    split_ifs <;> norm_num

theorem card_eq (x : I → ℝ) :
    (∑ i, f x i) + ∑ i, g x i = (Fintype.card I : ℝ) - (fixed x).card := by
  have h (i : I) : f x i + g x i = 1-(if x i = 0 ∨ x i = 1 then (1:ℝ) else 0) := by
    unfold f g lower up
    by_cases h0 : x i = 0
    · simp [h0]
    by_cases h1 : x i = 1
    · simp [h1]
    simp [h0,h1]
  simp only [← sum_add_distrib,h,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,
    card_univ,sum_boole,fixed]

omit [Fintype A] in
theorem discrete (o : I → A) (x : I → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1)
    (a : A) : ∃ n : ℕ, eval (ind o a) x = (n:ℝ) := by
  have h (i : I) : ind o a i * x i = if o i = a ∧ x i = 1 then 1 else 0 := by
    rcases hx i with h|h <;> simp [ind,h]
  refine ⟨(univ.filter (fun i => o i = a ∧ x i = 1)).card,?_⟩
  simp only [eval,h,sum_boole]

theorem partition_sum (o : I → A) (x : I → ℝ) :
    (∑ a, eval (ind o a) x) = ∑ i, x i := by
  simp only [eval,ind,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

theorem active_count (o : I → A) (q : A → ℕ) {x : I → ℝ}
    (hx : Inside x) (ho : ∀ a, eval (ind o a) x = q a) :
    ((active o x).card : ℝ) ≤ ∑ i, f x i ∧
    ((active o x).card : ℝ) ≤ ∑ i, g x i := by
  have h (a : A) : (if a ∈ active o x then (1:ℝ) else 0) ≤ eval (ind o a) (f x) ∧
      (if a ∈ active o x then (1:ℝ) else 0) ≤ eval (ind o a) (g x) := by
    have hi (i : I) : 0 ≤ ind o a i := by unfold ind; split <;> norm_num
    have hf (i : I) : 0 ≤ ind o a i * f x i := mul_nonneg (hi i) (hx.f_nonneg i)
    have hg (i : I) : 0 ≤ ind o a i * g x i := mul_nonneg (hi i) (hx.g_nonneg i)
    by_cases ha : a ∈ active o x
    · rw [ite_eq_left ha]
      obtain ⟨i,hi',h0,h1⟩ := (mem_filter.mp ha).2
      have hn : 0 < x i := lt_of_le_of_ne (hx i).1 (Ne.symm h0)
      have hs : x i < 1 := lt_of_le_of_ne (hx i).2 h1
      have hfp : 0 < eval (ind o a) (f x) := sum_pos' (fun i _ => hf i)
        ⟨i,mem_univ _,by simp [ind,hi',f,lower,h1,hn]⟩
      have hgp : 0 < eval (ind o a) (g x) := sum_pos' (fun i _ => hg i)
        ⟨i,mem_univ _,by simp [ind,hi',g,up,h0,sub_pos.mpr hs]⟩
      obtain ⟨l,hl⟩ := discrete o (lower x) (by intro i;unfold lower;split <;> simp) a
      obtain ⟨u,hu⟩ := discrete o (up x) (by intro i;unfold up;split <;> simp) a
      have e₁ : eval (ind o a) (f x) = (q a : ℝ) - l := by
        simp only [f,eval,mul_sub,sum_sub_distrib]
        exact congrArg₂ (· - ·) (ho a) hl
      have e₂ : eval (ind o a) (g x) = (u:ℝ) - q a := by
        simp only [g,eval,mul_sub,sum_sub_distrib]
        exact congrArg₂ (· - ·) hu (ho a)
      rw [e₁] at hfp
      rw [e₂] at hgp
      have h₁ : l < q a := by exact_mod_cast (sub_pos.mp hfp)
      have h₂ : q a < u := by exact_mod_cast (sub_pos.mp hgp)
      have h₁' : (l:ℝ)+1 ≤ q a := by exact_mod_cast h₁
      have h₂' : (q a:ℝ)+1 ≤ u := by exact_mod_cast h₂
      constructor <;> linarith
    · rw [ite_eq_right ha]
      exact ⟨sum_nonneg (fun i _ => hf i),sum_nonneg (fun i _ => hg i)⟩
  have h₁ := sum_le_sum (s:=univ) (fun a _ => (h a).1)
  have h₂ := sum_le_sum (s:=univ) (fun a _ => (h a).2)
  simpa only [partition_sum,sum_boole,filter_mem_eq_inter,univ_inter] using And.intro h₁ h₂

end
end Quota
end ReciprocalStrips.Allocation
end

section
namespace ReciprocalStrips.Allocation.Quota
open scoped Classical
open Finset

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

noncomputable section

def net (p n : B → I → ℝ) (b : B) (i : I) := p b i - n b i

def limit (p n : B → I → ℝ) (b : B) (x : I → ℝ) :=
  eval (p b) (up x) - eval (n b) (lower x)

def hot (p n : B → I → ℝ) (L : B → ℝ) (D : ℝ) (x : I → ℝ) :=
  univ.filter fun b => L b + D < limit p n b x

omit [Fintype B] in
theorem spread (p n : B → I → ℝ) (b : B) (x : I → ℝ) :
    limit p n b x - eval (net p n b) x = eval (p b) (g x) + eval (n b) (f x) := by
  simp only [limit,net,eval,f,g,sub_mul,mul_sub,sum_sub_distrib]
  ring

omit [Fintype B] in
theorem Extends.limit_le {x y : I → ℝ} (h : Extends x y)
    {p n : B → I → ℝ} (hp : ∀ b i, 0 ≤ p b i) (hn : ∀ b i, 0 ≤ n b i)
    (b : B) : limit p n b y ≤ limit p n b x :=
  sub_le_sub
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.monotone i).1 (hp b i))
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.monotone i).2 (hn b i))

theorem layer_sum (p : B → I → ℝ) (P : ℝ) (S : Finset B) (z : I → ℝ)
    (hp : ∀ b i, 0 ≤ p b i) (hP : ∀ i, ∑ b, p b i ≤ P)
    (hz : ∀ i, 0 ≤ z i) : ∑ b ∈ S, eval (p b) z ≤ P * ∑ i, z i := by
  unfold eval
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun b _ _ => hp b i)).trans (hP i))
    (hz i)

theorem count (o : I → A) (q : A → ℕ) (p n : B → I → ℝ) (L : B → ℝ)
    {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hD : 0 < P+N)
    (hp : ∀ b i, 0 ≤ p b i) (hn : ∀ b i, 0 ≤ n b i)
    (hp' : ∀ i, ∑ b, p b i ≤ P) (hn' : ∀ i, ∑ b, n b i ≤ N)
    {x : I → ℝ} (hx : Inside x) (ho : ∀ a, eval (ind o a) x = q a)
    (hL : ∀ b, eval (net p n b) x ≤ L b ∨ limit p n b x ≤ L b+(P+N))
    (hbad : ¬ ∀ i, x i = 0 ∨ x i = 1) :
    (active o x).card + ((fixed x).card + (hot p n L (P+N) x).card) < Fintype.card I := by
  let S := hot p n L (P+N) x
  have hsum : (∑ i, f x i) + ∑ i, g x i = (Fintype.card I : ℝ) - (fixed x).card :=
    card_eq x
  obtain ⟨hc₁,hc₂⟩ := active_count o q hx ho
  let D := (Fintype.card I : ℝ) - (fixed x).card - (active o x).card
  have hf : ∑ i, f x i ≤ D := by unfold D;linarith
  have hg : ∑ i, g x i ≤ D := by unfold D;linarith
  have hDp : 0 < D := by
    push Not at hbad
    obtain ⟨i,h0,h1⟩ := hbad
    have hh : 0 < x i := lt_of_le_of_ne (hx i).1 (Ne.symm h0)
    exact (sum_pos' (fun j _ => hx.f_nonneg j)
      ⟨i,mem_univ _,by simp [f,lower,h1,hh]⟩).trans_le hf
  have hb (b : B) (hb : b ∈ S) : P+N < eval (p b) (g x) + eval (n b) (f x) := by
    have hu : L b + (P+N) < limit p n b x := (mem_filter.mp hb).2
    have hl := (hL b).resolve_right (not_le.mpr hu)
    rw [← spread]
    linarith
  have hr : (S.card:ℝ)*(P+N) < D*(P+N) := by
    by_cases hs : S.Nonempty
    · calc
        _ = ∑ _ ∈ S, (P+N) := by simp [mul_add]
        _ < ∑ b ∈ S, (eval (p b) (g x) + eval (n b) (f x)) := sum_lt_sum_of_nonempty hs hb
        _ ≤ P*D + N*D := by
          rw [sum_add_distrib]
          exact add_le_add
            ((layer_sum p P S (g x) hp hp' hx.g_nonneg).trans (mul_le_mul_of_nonneg_left hg hP))
            ((layer_sum n N S (f x) hn hn' hx.f_nonneg).trans (mul_le_mul_of_nonneg_left hf hN))
        _ = _ := by ring
    · rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,zero_mul]
      exact mul_pos hDp hD
  have hu := (mul_lt_mul_iff_left₀ hD).mp hr
  unfold D at hu
  have hw : ((active o x).card:ℝ) + ((fixed x).card + (S.card:ℝ)) < Fintype.card I := by
    linarith
  exact_mod_cast hw

end
end ReciprocalStrips.Allocation.Quota
end

section
namespace ReciprocalStrips.Allocation.Quota
open scoped Classical
open Finset

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

noncomputable section

omit [Fintype B] in
theorem direction (o : I → A) (x : I → ℝ) (w : B → I → ℝ) (S : Finset B)
    (hc : (active o x).card + ((fixed x).card + S.card) < Fintype.card I) :
    ∃ v : I → ℝ, (∀ a, eval (ind o a) v = 0) ∧
      (∀ i, x i = 0 ∨ x i = 1 → v i = 0) ∧
      (∀ b ∈ S, eval (w b) v = 0) ∧ ∃ i, 0 < v i := by
  let c : (active o x ⊕ fixed x ⊕ S) → I → ℝ :=
    Sum.elim (fun a => ind o a.val)
      (Sum.elim (fun j i => if (j:I) = i then 1 else 0) (fun b => w b.val))
  obtain ⟨v,hv,hpos⟩ := nullvec c (by simpa only [Fintype.card_sum,Fintype.card_coe] using hc)
  have hz (i : I) (hi : x i = 0 ∨ x i = 1) : v i = 0 := by
    have h := hv (.inr (.inl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩))
    simpa [c,ite_mul] using h
  refine ⟨v,?_,hz,fun b hb => hv (.inr (.inr ⟨b,hb⟩)),hpos⟩
  intro a
  by_cases ha : a ∈ active o x
  · exact hv (.inl ⟨a,ha⟩)
  apply sum_eq_zero
  intro i _
  by_cases hi : o i = a
  · have hh : x i = 0 ∨ x i = 1 := by
      by_contra h
      push Not at h
      exact ha (mem_filter.mpr ⟨mem_univ _,i,hi,h⟩)
    rw [hz i hh,mul_zero]
  · simp [ind,hi]

theorem move (x v : I → ℝ) (hx : Inside x)
    (hz : ∀ i, x i = 0 ∨ x i = 1 → v i = 0) (hp : ∃ i, 0 < v i) :
    ∃ t : ℝ, let y := fun i => x i - t*v i
             Inside y ∧ Extends x y ∧ fixed x ⊂ fixed y := by
  let X : I ⊕ I → ℝ := Sum.elim x (fun i => 1-x i)
  let V : I ⊕ I → ℝ := Sum.elim v (fun i => -v i)
  have hX (a : I ⊕ I) : 0 ≤ X a := by
    cases a with
    | inl i => exact (hx i).1
    | inr i => exact sub_nonneg.mpr (hx i).2
  have hV (a : I ⊕ I) (ha : X a = 0) : V a = 0 := by
    cases a with
    | inl i => exact hz i (.inl ha)
    | inr i =>
      have h : 1-x i = 0 := ha
      exact neg_eq_zero.mpr (hz i (.inr (by linarith)))
  obtain ⟨a,ha⟩ := hp
  obtain ⟨t,ht,hs⟩ := advance X V hX hV ⟨.inl a,ha⟩
  let y := fun i => x i - t*v i
  have he : Extends x y := by
    intro i hi
    simp [y,hz i hi]
  refine ⟨t,?_,he,?_,?_⟩
  · intro i
    have h : 0 ≤ (1-x i) - t*(-v i) := ht (.inr i)
    exact ⟨ht (.inl i), by linarith⟩
  · intro i hi
    have h := (mem_filter.mp hi).2
    change i ∈ fixed y
    exact mem_filter.mpr ⟨mem_univ _,by rw [he i h];exact h⟩
  · intro hh
    apply hs.2
    intro j hj
    have h := (mem_filter.mp hj).2
    cases j with
    | inl i =>
      have hy : y i = 0 := h
      have hf := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,Or.inl hy⟩))).2
      exact mem_filter.mpr ⟨mem_univ _,(he i hf).symm.trans hy⟩
    | inr i =>
      change 1-x i - t*(-v i) = 0 at h
      have hy : y i = 1 := by unfold y;linarith
      have hf := (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,Or.inr hy⟩))).2
      have hb : X (.inr i) = 0 := sub_eq_zero.mpr (hy.symm.trans (he i hf))
      exact mem_filter.mpr ⟨mem_univ _,hb⟩

omit [Fintype B] in
theorem integer_limit (p n : B → I → ℝ) (b : B) {x : I → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) : limit p n b x = eval (net p n b) x := by
  have h₁ : up x = x := by funext i;rcases hx i with h|h <;> simp [up,h]
  have h₂ : lower x = x := by funext i;rcases hx i with h|h <;> simp [lower,h]
  simp only [limit,h₁,h₂,eval,net,sub_mul,sum_sub_distrib]

private theorem recurse (o : I → A) (q : A → ℕ) (p n : B → I → ℝ) (L : B → ℝ)
    {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hD : 0 < P+N)
    (hp : ∀ b i, 0 ≤ p b i) (hn : ∀ b i, 0 ≤ n b i)
    (hp' : ∀ i, ∑ b, p b i ≤ P) (hn' : ∀ i, ∑ b, n b i ≤ N)
    (x : I → ℝ) (hx : Inside x) (ho : ∀ a, eval (ind o a) x = q a)
    (hL : ∀ b, eval (net p n b) x ≤ L b ∨ limit p n b x ≤ L b+(P+N)) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ a, eval (ind o a) y = q a) ∧
      (∀ b, eval (net p n b) y ≤ L b+(P+N)) ∧ Extends x y := by
  by_cases hx' : ∀ i, x i = 0 ∨ x i = 1
  · refine ⟨x,hx',ho,?_,fun i _ => rfl⟩
    intro b
    rcases hL b with h|h
    · exact h.trans (le_add_of_nonneg_right hD.le)
    · rwa [integer_limit p n b hx'] at h
  · let S := hot p n L (P+N) x
    obtain ⟨v,hv,hz,hu,hpos⟩ := direction o x (net p n) S
      (count o q p n L hP hN hD hp hn hp' hn' hx ho hL hx')
    obtain ⟨t,hy,he,hs⟩ := move x v hx hz hpos
    let y := fun i => x i - t*v i
    have ho' (a : A) : eval (ind o a) y = q a :=
      (preserve _ x v t (hv a)).trans (ho a)
    have hL' (b : B) : eval (net p n b) y ≤ L b ∨ limit p n b y ≤ L b+(P+N) := by
      by_cases hb : L b+(P+N) < limit p n b x
      · have h := hu b (mem_filter.mpr ⟨mem_univ _,hb⟩)
        exact .inl ((preserve _ x v t h).trans_le ((hL b).resolve_right (not_le.mpr hb)))
      · exact .inr ((he.limit_le hp hn b).trans (not_lt.mp hb))
    obtain ⟨z,hz1,hz2,hz3,hz4⟩ := recurse o q p n L hP hN hD hp hn hp' hn' y hy ho' hL'
    refine ⟨z,hz1,hz2,hz3,?_⟩
    intro i hi
    have h : y i = x i := he i hi
    exact (hz4 i (by rw [h]; exact hi)).trans h
termination_by Fintype.card I - (fixed x).card
decreasing_by
  have h1 : (fixed x).card < (fixed y).card := card_lt_card hs
  have h2 := card_le_univ (fixed y)
  change Fintype.card I - (fixed y).card < Fintype.card I - (fixed x).card
  omega

/-- A partition of the variables has specified integer sums. Rounding
preserves each such sum, while every linear form increases by at most
the sum of the largest positive and negative column masses. -/
theorem signed (o : I → A) (q : A → ℕ) (p n : B → I → ℝ)
    {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hD : 0 < P+N)
    (hp : ∀ b i, 0 ≤ p b i) (hn : ∀ b i, 0 ≤ n b i)
    (hp' : ∀ i, ∑ b, p b i ≤ P) (hn' : ∀ i, ∑ b, n b i ≤ N)
    (x : I → ℝ) (hx : Inside x) (ho : ∀ a, eval (ind o a) x = q a) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ a, eval (ind o a) y = q a) ∧
      (∀ b, eval (net p n b) y ≤ eval (net p n b) x+(P+N)) ∧ Extends x y :=
  recurse o q p n (fun b => eval (net p n b) x) hP hN hD hp hn hp' hn' x hx ho
    (fun _ => .inl le_rfl)
end
end ReciprocalStrips.Allocation.Quota
end

section
namespace ReciprocalStrips.Allocation.Quota
open Finset
open scoped Classical
noncomputable section

theorem all_tests {A B : Type} [Fintype A] (valid : A → Prop) (test : A → B → Prop)
    (h : ∀ s : Finset B, ∃ a, valid a ∧ ∀ b ∈ s, test a b) :
    ∃ a, valid a ∧ ∀ b, test a b := by
  by_contra! hc
  have he (a : {x // valid x}) : ∃ b, ¬ test a.val b := hc a.val a.property
  choose fail hfail using he
  obtain ⟨a,ha,hs⟩ := h (univ.image fail)
  let x : {x // valid x} := ⟨a,ha⟩
  exact hfail x (hs (fail x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩))

variable {I A B : Type} [Fintype I] [Fintype A]

def oneAt (s : Finset I) : I → ℝ := fun i => if i ∈ s then 1 else 0

omit [Fintype I] in
theorem oneAt_range (s : Finset I) (i : I) : oneAt s i = 0 ∨ oneAt s i = 1 := by
  by_cases h : i ∈ s <;> simp [oneAt,h]

theorem oneAt_eq {x : I → ℝ} (h : ∀ i, x i = 0 ∨ x i = 1) :
    oneAt (univ.filter (fun i => x i = 1)) = x := by
  funext i
  rcases h i with h|h <;> simp [oneAt,h]

/-- A finite set of variables allows arbitrary resource sets. -/
theorem unlimited (o : I → A) (q : A → ℕ) (p n : B → I → ℝ)
    {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hD : 0 < P+N)
    (hp : ∀ b i, 0 ≤ p b i) (hn : ∀ b i, 0 ≤ n b i)
    (hp' : ∀ i (s : Finset B), ∑ b ∈ s, p b i ≤ P)
    (hn' : ∀ i (s : Finset B), ∑ b ∈ s, n b i ≤ N)
    (x : I → ℝ) (hx : Inside x) (ho : ∀ a, eval (ind o a) x = q a) :
    ∃ y : I → ℝ, (∀ i, y i = 0 ∨ y i = 1) ∧ (∀ a, eval (ind o a) y = q a) ∧
      (∀ b, eval (net p n b) y ≤ eval (net p n b) x+(P+N)) ∧ Extends x y := by
  let valid := fun v : Finset I =>
    (∀ a, eval (ind o a) (oneAt v) = q a) ∧ Extends x (oneAt v)
  let test := fun (v : Finset I) b =>
    eval (net p n b) (oneAt v) ≤ eval (net p n b) x+(P+N)
  have he (s : Finset B) : ∃ v, valid v ∧ ∀ b ∈ s, test v b := by
    let ps := fun b : s => p b.val
    let ns := fun b : s => n b.val
    have hp₁ (i : I) : ∑ b : s, ps b i ≤ P := by
      rw [Finset.univ_eq_attach]
      exact (s.sum_attach (fun a => p a i)).trans_le (hp' i s)
    have hn₁ (i : I) : ∑ b : s, ns b i ≤ N := by
      rw [Finset.univ_eq_attach]
      exact (s.sum_attach (fun a => n a i)).trans_le (hn' i s)
    obtain ⟨y,hi,ho',hc,he⟩ := signed o q ps ns hP hN hD
      (fun b => hp b.val) (fun b => hn b.val) hp₁ hn₁ x hx ho
    refine ⟨univ.filter (fun i => y i = 1),?_,?_⟩
    · dsimp only [valid]
      rw [oneAt_eq hi]
      exact ⟨ho',he⟩
    · intro b hb
      dsimp only [test]
      rw [oneAt_eq hi]
      exact hc ⟨b,hb⟩
  obtain ⟨v,⟨hu,hv⟩,ht⟩ := all_tests valid test he
  exact ⟨oneAt v,oneAt_range v,hu,ht,hv⟩

end
end ReciprocalStrips.Allocation.Quota
end

section
namespace ReciprocalStrips.Allocation.Quota
open Finset
open scoped Classical
noncomputable section

theorem select {O : Type} [Fintype O] (x : O → ℝ)
    (hx : ∀ o, x o = 0 ∨ x o = 1) (hs : ∑ o, x o = 1) :
    ∃ u, ∀ f : O → ℝ, ∑ o, f o * x o = f u := by
  have ht : ∃ o, x o = 1 := by
    by_contra! h
    have he : ∑ o, x o = 0 := sum_eq_zero fun o _ => (hx o).resolve_right (h o)
    linarith
  obtain ⟨u,hu⟩ := ht
  have hz : ∑ o ∈ univ.erase u, x o = 0 := by
    rw [← add_sum_erase _ _ (mem_univ u),hu] at hs
    linarith
  have hn (o : O) : 0 ≤ x o := by rcases hx o with h|h <;> simp [h]
  refine ⟨u,fun f => ?_⟩
  rw [sum_eq_single u,hu,mul_one]
  · intro o ho hne
    have hh := single_le_sum (f:=x) (fun o _ => hn o) (mem_erase.mpr ⟨hne,ho⟩)
    rw [le_antisymm (hh.trans_eq hz) (hn o),mul_zero]
  · simp

variable {A B : Type} [Fintype A] {O : A → Type} [∀ a, Fintype (O a)]

theorem partition (x : (a : A) → O a → ℝ) (a : A) :
    eval (ind Sigma.fst a) (fun o : (Σ i, O i) => x o.1 o.2) = ∑ u, x a u := by
  rw [eval,Fintype.sum_sigma]
  simp [ind,ite_mul]

theorem option (p n : B → (a : A) → O a → ℝ)
    {P N : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hD : 0 < P+N)
    (hp : ∀ b a u, 0 ≤ p b a u) (hn : ∀ b a u, 0 ≤ n b a u)
    (hp' : ∀ a u (s : Finset B), ∑ b ∈ s, p b a u ≤ P)
    (hn' : ∀ a u (s : Finset B), ∑ b ∈ s, n b a u ≤ N)
    (x : (a : A) → O a → ℝ) (hx : ∀ a u, 0 ≤ x a u)
    (ho : ∀ a, ∑ u, x a u = 1) :
    ∃ f : (a : A) → O a, ∀ b,
      ∑ a, (p b a (f a) - n b a (f a)) ≤
        ∑ a, ∑ u, (p b a u - n b a u) * x a u + (P+N) := by
  let X := fun z : (Σ i, O i) => x z.1 z.2
  let p' := fun b (z : (Σ i, O i)) => p b z.1 z.2
  let n' := fun b (z : (Σ i, O i)) => n b z.1 z.2
  have hX : Inside X := by
    rintro ⟨a,u⟩
    exact ⟨hx a u,(single_le_sum (f:=x a) (fun i _ => hx a i) (mem_univ u)).trans_eq (ho a)⟩
  have hq (a : A) : eval (ind Sigma.fst a) X = ((1:ℕ):ℝ) := by
    rw [Nat.cast_one]
    exact (partition x a).trans (ho a)
  obtain ⟨y,hy,h₁,h₂,_⟩ := unlimited Sigma.fst (fun _ => 1) p' n' hP hN hD
    (fun b z => hp b z.1 z.2) (fun b z => hn b z.1 z.2)
    (fun z => hp' z.1 z.2) (fun z => hn' z.1 z.2) X hX hq
  have hY (a : A) : ∑ u, y ⟨a,u⟩ = 1 := by
    rw [← partition (fun a u => y ⟨a,u⟩)]
    exact (h₁ a).trans Nat.cast_one
  choose f hf using fun a => select (fun u => y ⟨a,u⟩) (fun u => hy ⟨a,u⟩) (hY a)
  refine ⟨f,fun b => ?_⟩
  have h := h₂ b
  unfold eval net at h
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at h
  apply le_trans _ h
  apply sum_le_sum
  exact fun a _ => (hf a (fun u => p b a u - n b a u)).symm.le

end
end ReciprocalStrips.Allocation.Quota
end
