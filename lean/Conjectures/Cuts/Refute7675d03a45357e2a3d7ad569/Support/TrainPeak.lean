import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.TrainEnergy

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

namespace TrainAux

variable {N L H d r m : ℕ} {g : Seq} {Z : ℝ} {o : ℕ → ℕ}

theorem at_zero (g : Seq) (d : ℕ) : S g d 0 = 0 := by simp [S]

private theorem tri_slide {a b : ℕ} (ha : a+d ≤ L) (hb : b+d ≤ L) (g : Seq) (t : ℕ) :
    tri (slide a d g) (slide b d g) L t = S g d (t-(a+b)) := by
  rw [← tri_self, tri, tri, slide_eval ha]
  refine sum_congr rfl fun i hi => ?_
  rw [slide_eval hb]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have hi' := (mem_Icc.mp hi).1
  simp only [test, show a+i+(b+j) ≤ t ↔ i+j ≤ t-(a+b) by omega]

private theorem tri_sub_left (a b g : Seq) (L t : ℕ) :
    tri (a-b) g L t = tri a g L t - tri b g L t := by
  simp only [tri, Pi.sub_apply, sub_mul, sum_sub_distrib]

private theorem tri_sub_right (a b g : Seq) (L t : ℕ) :
    tri g (a-b) L t = tri g a L t - tri g b L t := by
  simp only [tri, Pi.sub_apply, sub_mul, mul_sub, sum_sub_distrib]

/-- The self-convolution of the two opposite translates has three phases. -/
theorem three_convolution (hl : 3*d ≤ L) (g : Seq) (t : ℕ) :
    S (three d g) L t = S g d t - 2 * S g d (t-2*d) + S g d (t-4*d) := by
  have ha : 0+d ≤ L := by omega
  have hb : 2*d+d ≤ L := by omega
  rw [← tri_self, three, tri_sub_left, tri_sub_right, tri_sub_right,
    tri_slide ha ha, tri_slide ha hb, tri_slide hb ha, tri_slide hb hb]
  rw [show 2*d+2*d = 4*d by omega]
  simp only [zero_add, add_zero, Nat.sub_zero]
  ring

def near (d x : ℕ) : Prop :=
  (3*d < 4*x ∧ 4*x < 5*d) ∨ (11*d < 4*x ∧ 4*x < 13*d) ∨
    (19*d < 4*x ∧ 4*x < 21*d)

theorem three_local (hl : 3*d ≤ L) (hg : Packet m d Z g)
    (hoff : ∀ t : ℕ, (4*t ≤ 3*d ∨ 5*d ≤ 4*t) → |S g d t| ≤ (m:ℝ)*Z^2/10000)
    (x : ℕ) :
    let W := if near d x then S g d d else 0
    let E := (m:ℝ)*Z^2/10000
    (-(2*W) - 4*E ≤ S (three d g) L x ∧ S (three d g) L x ≤ W + 4*E) := by
  dsimp only
  rw [three_convolution hl]
  by_cases h : near d x
  · rw [ite_eq_left h]
    have hE : 0 ≤ (m:ℝ)*Z^2/10000 := by positivity
    constructor
    · linarith only [hg.lower x, hg.upper (x-2*d), hg.lower (x-4*d)]
    · by_cases ht : 2*d ≤ x
      · rw [tri_full hg.bal ht]
        linarith only [hg.upper (x-4*d), hg.lower (x-2*d), hE]
      · rw [show x-4*d = 0 by omega, at_zero]
        linarith only [hg.upper x, hg.lower (x-2*d), hE]
  · rw [ite_eq_right h]
    unfold near at h
    have ha := abs_le.mp (hoff x (by omega))
    have hb := abs_le.mp (hoff (x-2*d) (by omega))
    have hc := abs_le.mp (hoff (x-4*d) (by omega))
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2]

private theorem mass_increase (hg : Packet m d Z g) {a b s : ℕ}
    (hab : a ≤ b) (hb : b ≤ d) (hs : b ≤ a+s) : |mass g b - mass g a| ≤ (s:ℝ) := by
  have hu : Icc 1 a ∪ Ioc a b = Icc 1 b := by
    ext i
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hdj : Disjoint (Icc 1 a) (Ioc a b) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rw [mem_Icc] at hi
    rw [mem_Ioc] at hj
    omega
  rw [mass, mass, ← hu, sum_union hdj, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
  · intro i hi
    rw [mem_Ioc] at hi
    exact (hg.small i (mem_Icc.mpr (by omega))).trans (by norm_num)
  · rw [nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact Nat.cast_le.mpr (by omega)

private theorem triangle_increase (hg : Packet m d Z g) (s : ℕ) :
    |S g d (d+s) - S g d d| ≤ (d:ℝ) * s := by
  rw [S, S, min_eq_left (show d ≤ d+s by omega), min_self, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (s:ℝ) ?_).trans ?_
  · intro i hi
    rw [← mul_sub, abs_mul]
    have hi' := (hg.small i hi).trans (by norm_num : (1:ℝ)/4 ≤ 1)
    have hb := mass_increase (a := min d (d-i)) (b := min d (d+s-i)) (s := s)
      hg (by omega) (by omega) (by omega)
    exact (mul_le_mul hi' hb (abs_nonneg _) zero_le_one).trans (one_mul _).le
  · rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

theorem centre (hl : L = 3*d + 3*r) (hd : 100*r ≤ d) (hg : Packet m d Z g) :
    S (three d g) L L ≤ -(2 * S g d d) + 6 * r * d := by
  rw [three_convolution (show 3*d ≤ L by omega), tri_full hg.bal (show 2*d ≤ L by omega),
    show L-2*d = d+3*r by omega, show L-4*d = 0 by omega, at_zero]
  have ha := (abs_le.mp (triangle_increase hg (3*r))).1
  push_cast at ha
  linarith only [ha]

theorem train_row_centre (ho : Seating N L H o) (hb : mass g L = 0)
    (i : ℕ) (hi : i ∈ range (2*H)) :
    (∑ j ∈ range (2*H), S g L (N-(o i+o j))) = S g L L := by
  let j := 2*H-1-i
  have hi' := mem_range.mp hi
  have hj : j < 2*H := by unfold j; omega
  have he : o i + L + o j = N := ho.symm i hi'
  rw [sum_eq_single_of_mem j (mem_range.mpr hj), show N-(o i+o j) = L by omega]
  intro k hk hne
  rcases lt_or_gt_of_ne hne with h|h
  · have := ho.sep k j h hj
    exact tri_full hb (by omega)
  · have := ho.sep j k h (mem_range.mp hk)
    rw [show N-(o i+o k) = 0 by omega, at_zero]

end TrainAux
end
end GS03Support
