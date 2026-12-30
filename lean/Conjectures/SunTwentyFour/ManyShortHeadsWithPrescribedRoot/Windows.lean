import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Averages
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Product
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Residual

open Finset
namespace Heads
structure Ready (A D X H k T U Z : ℕ) : Prop where
  x : 3 ≤ X
  h : 1 ≤ H
  kpos : 1 ≤ k
  low : 1 + Real.log X ≤ (H:ℝ)
  top : k * H^(A+5) ≤ Nat.sqrt X
  windows : Nat.sqrt X / k ≤ 2 * H^(A+5)
  up : H^(2*A+8) ≤ U
  pos : 1 ≤ U
  z : Z = U^10
  two : 2 ≤ Z
  short : Z^4 ≤ T
  mid : T ≤ k
  loc : 8*(1+Real.log Z)^72 ≤ (H:ℝ)
  cut : (H:ℝ)*Real.exp (50*(1+Real.log Z)^2) ≤ (k:ℝ)^(1/Real.log Z)
  t : T = H^(D-1)
  d : A+6 ≤ D
  sizes : ∀ n a r : ℕ, 128*k^2 ≤ n → a ∈ Icc 1 2 → r ∈ range 96 →
    ∀ j < T, poly a r j ≤ k^2 ∧ step r j ≤ n ∧
      (yy a (step r j) : ℝ) ≤ Real.log n ^ (2*D)

noncomputable def trouble (a r v X A H k T : ℕ) :=
  (dense (poly a r) X A H T ∪ fringe (poly a r) v X H k T) ∪
    (Icc 1 (Nat.sqrt X / k)).biUnion (fun i => misses a r X H T (i*k))

variable {A D X H k T U Z : ℕ} (h : Ready A D X H k T U Z)
include h
lemma Ready.tpos : 1 ≤ T := by rw [h.t]; exact one_le_pow₀ h.h

private lemma one_window (a r i : ℕ) (hi : i ∈ Icc 1 (Nat.sqrt X / k)) :
    ((misses a r X H T (i*k)).card:ℝ) ≤ 20000000000000*(X:ℝ)*H^3/U := by
  have hk := h.kpos
  have hH := h.h
  have hz := h.two
  have hb : k ≤ i*k := le_mul_of_one_le_left (Nat.zero_le k) (mem_Icc.mp hi).1
  have ht := h.mid.trans hb
  have hx : (i*k)^2 ≤ X := by
    rw [sq]
    exact Nat.le_sqrt.mp ((Nat.le_div_iff_mul_le hk).mp (mem_Icc.mp hi).2)
  refine few a r X H U Z T (i*k) h.h h.pos h.z h.short ht hx ?_
    (residual_sq a r X H U Z T (i*k) h.pos h.z h.short ht hx h.low)
  intro n hn
  apply product_lower a r n Z _ H h.two (by positivity) h.loc _ hn
  exact h.cut.trans (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hb)
    (one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Z by omega)))))

lemma trouble_le (a r v : ℕ) (hv : v ∈ Icc 1 8) :
    ((trouble a r v X A H k T).card:ℝ) ≤ 50000000000000 * (X:ℝ)/H^A := by
  have hH := h.h
  have hu := h.pos
  have hx := h.x
  let S := Icc 1 (Nat.sqrt X / k)
  have hw : (S.card:ℝ) ≤ 2*(H:ℝ)^(A+5) := by
    dsimp [S]
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact_mod_cast h.windows
  have hu' : (H:ℝ)^(2*A+8) ≤ U := by exact_mod_cast h.up
  have hr := calc
    ((S.biUnion fun i => misses a r X H T (i*k)).card:ℝ)
        ≤ (S.card:ℝ)*(20000000000000*(X:ℝ)*H^3/U) := many_sets S _ _ (one_window h a r)
    _ ≤ (2*(H:ℝ)^(A+5)) * (20000000000000*(X:ℝ)*H^3/(H:ℝ)^(2*A+8)) := by gcongr
    _ = 40000000000000 * (X:ℝ) / H^A := by
      rw [pow_add,pow_add,pow_mul]
      field_simp
      ring
  have hd := dense_le (poly a r) X A H T h.tpos h.h (by omega) h.low
  have hf := fringe_le (poly a r) v X A H k T h.tpos h.h hv h.kpos h.top
  unfold trouble
  refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
  rw [Nat.cast_add]
  apply le_trans (add_le_add (Nat.cast_le.mpr (card_union_le _ _)) hr)
  rw [Nat.cast_add]
  apply le_trans (add_le_add_left (add_le_add hd hf) _)
  field_simp
  linarith
