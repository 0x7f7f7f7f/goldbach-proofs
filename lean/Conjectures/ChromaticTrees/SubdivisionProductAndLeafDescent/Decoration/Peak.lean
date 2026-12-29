import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Squares

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! For a product of true open polynomials, the first possible difference
is additive over the labels. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open scoped Classical

def delta (B : RTree) (k : ℕ) (A : RTree) := (A.L-B.L).coeff (B.order-k)
def residual (B : RTree) (s : Bag) := body id s - body (fun _ => B) s

structure Peak (B : RTree) (k : ℕ) (s : Bag) : Prop where
  fit : Fit id B.order s
  upper : ∀ A ∈ s, (A.L-B.L).natDegree ≤ B.order-k

namespace Peak

variable {B : RTree} {k : ℕ} {s t : Bag}

theorem left (h : Peak B k (s+t)) : Peak B k s :=
  ⟨h.fit.left,fun A ha => h.upper A (Multiset.mem_add.mpr (.inl ha))⟩

theorem right (h : Peak B k (s+t)) : Peak B k t :=
  ⟨h.fit.right,fun A ha => h.upper A (Multiset.mem_add.mpr (.inr ha))⟩

theorem first (h : Peak B k s) (hk : k ≤ B.order) (hs : 0 < s.card) :
    (residual B s).natDegree ≤ B.order*s.card-k ∧
    (residual B s).coeff (B.order*s.card-k) = over s (delta B k) := by
  induction s using Multiset.induction_on with
  | empty => simp at hs
  | cons A t ih =>
    have ha := h.upper A (by simp)
    have ht : Peak B k t :=
      ⟨fun x hx => h.fit x (by simp [hx]),fun x hx => h.upper x (by simp [hx])⟩
    by_cases hz : t = 0
    · subst t
      simpa [residual,body,delta,over] using And.intro ha
        (rfl : (A.L - B.L).coeff (B.order-k) = _)
    have hp := Multiset.card_pos.mpr hz
    obtain ⟨hb,hc⟩ := ih ht hp
    have ht' : B.order ≤ B.order*t.card := by simpa using Nat.mul_le_mul_left B.order hp
    have he : residual B (A ::ₘ t) =
        (A.L-B.L) * body id t + B.L * residual B t := by
      rw [residual,body_cons,body_cons,residual,id_eq]; ring
    have h₁ : B.order*(A ::ₘ t).card-k = B.order-k + B.order*t.card := by
      rw [Multiset.card_cons,Nat.mul_succ]; omega
    have h₂ : B.order-k + B.order*t.card = B.order + (B.order*t.card-k) := by omega
    rw [he,h₁]
    constructor
    · apply (natDegree_add_le ..).trans
      apply max_le
      · exact natDegree_mul_le.trans (Nat.add_le_add ha ht.fit.degree.le)
      rw [h₂]
      exact natDegree_mul_le.trans (Nat.add_le_add B.L_degree.le hb)
    rw [coeff_add, coeff_mul_add_eq_of_natDegree_le ha ht.fit.degree.le, ht.fit.leading,
      mul_one, h₂, coeff_mul_add_eq_of_natDegree_le B.L_degree.le hb, hc]
    have hl := B.L_monic.coeff_natDegree
    rw [L_degree] at hl
    rw [hl, one_mul]
    simp [over,delta]

end Peak

namespace Pack
variable {P : Pack} {B : RTree} {c d i j : ℕ}

theorem Comparison.pair (h : P.Comparison B) (hi : Window B.order c i)
    (hj : Window B.order d j) (he : c+d=P.size) :
    over (P.orientations d) (fun z => (body id z.1).coeff i * (body id z.2).coeff j) =
    over (P.orientations d) (fun z => (body (fun _ => B) z.1).coeff i *
      (body (fun _ => B) z.2).coeff j) := by
  rw [← pair_row h.fit hi hj he, ← pair_row (Fit.ref B _) hi hj he,h.equal]

theorem Comparison.first_sum (h : P.Comparison B) {k : ℕ} (hN : 2 ≤ P.size)
    (a : Peak B k P.labels) (hk : k < B.order) :
    over P.labels (delta B k) = 0 := by
  rw [← (a.first hk.le P.size_pos).2, residual, coeff_sub]
  have hw := Window.inside hN hk
  change (P.whole id).coeff (B.order*P.size-k) -
    (P.whole (fun _ => B)).coeff (B.order*P.size-k) = _
  rw [← top_row h.fit hw,← top_row (Fit.ref B _) hw,h.equal,sub_self]

theorem Comparison.left_sum (h : P.Comparison B) (hi : Window B.order c i)
    (hd : 0 < d) (he : c+d=P.size) :
    over (P.orientations d) (fun z => (body id z.1).coeff i) =
    over (P.orientations d) (fun z => (body (fun _ => B) z.1).coeff i) := by
  have ht := h.pair hi (Window.top B.order_pos hd) he
  refine Eq.trans (over_congr ?_) (ht.trans (over_congr ?_))
  · intro z hz
    obtain ⟨hz',_,hzd⟩ := orient_spec hz he
    have hf := h.fit
    rw [← hz'] at hf
    rw [← hzd,hf.right.leading,mul_one]
  intro z hz
  rw [← (orient_spec hz he).2.2,(Fit.ref B z.2).leading,mul_one]

theorem Comparison.right_sum (h : P.Comparison B) (hc : 0 < c)
    (hj : Window B.order d j) (he : c+d=P.size) :
    over (P.orientations d) (fun z => (body id z.2).coeff j) =
    over (P.orientations d) (fun z => (body (fun _ => B) z.2).coeff j) := by
  have ht := h.pair (Window.top B.order_pos hc) hj he
  refine Eq.trans (over_congr ?_) (ht.trans (over_congr ?_))
  · intro z hz
    obtain ⟨hz',hzc,_⟩ := orient_spec hz he
    have hf := h.fit
    rw [← hz'] at hf
    rw [← hzc,hf.left.leading,one_mul]
  intro z hz
  rw [← (orient_spec hz he).2.1,(Fit.ref B z.1).leading,one_mul]

private theorem translate {ι : Type} (s : Multiset ι) (f g : ι → R) (a b : R) :
    over s (fun z => (f z - a) * (g z - b)) =
    over s (fun z => f z * g z) - over s f * b - a * over s g +
    over s (fun _ => a*b) := by
  simp only [over, ← Multiset.sum_map_mul_right, ← Multiset.sum_map_mul_left,
    ← Multiset.sum_map_sub, ← Multiset.sum_map_add]
  apply over_congr
  intro z _
  ring

theorem Comparison.centered (h : P.Comparison B) (hc : 0 < c) (hd : 0 < d)
    (hi : Window B.order c i) (hj : Window B.order d j) (he : c+d=P.size) :
    over (P.orientations d)
      (fun z => (residual B z.1).coeff i * (residual B z.2).coeff j) = 0 := by
  let a := (B.L^c).coeff i
  let b := (B.L^d).coeff j
  let m := P.orientations d
  let f := fun z : Bag × Bag => (body id z.1).coeff i
  let g := fun z : Bag × Bag => (body id z.2).coeff j
  let F := fun z : Bag × Bag => (body (fun _ => B) z.1).coeff i
  let G := fun z : Bag × Bag => (body (fun _ => B) z.2).coeff j
  have ref (z : Bag × Bag) (hz : z ∈ m) : F z = a ∧ G z = b := by
    obtain ⟨_,h₁,h₂⟩ := orient_spec hz he
    simp [F,G,a,b,body_const,h₁,h₂]
  have hfg : over m (fun z => f z * g z) = over m (fun z => F z * G z) :=
    h.pair hi hj he
  have hf : over m f = over m F := h.left_sum hi hd he
  have hg : over m g = over m G := h.right_sum hc hj he
  have hs : over m (fun z => (f z-a)*(g z-b)) = 0 := by
    rw [translate, hfg, hf, hg, ← translate]
    apply over_zero
    intro z hz
    rw [(ref z hz).1, sub_self, zero_mul]
  refine Eq.trans (over_congr ?_) hs
  intro z hz
  unfold residual
  rw [coeff_sub,coeff_sub]
  change (f z-F z)*(g z-G z) = _
  rw [(ref z hz).1, (ref z hz).2]

theorem Comparison.internal (h : P.Comparison B) {k : ℕ} (a : Peak B k P.labels)
    (hk : k < B.order) (hc : 2 ≤ c) (hd : 2 ≤ d) (he : c+d=P.size)
    {z : Bag × Bag} (hz : z ∈ P.orientations d) : over z.2 (delta B k) = 0 := by
  have htot := h.first_sum (by omega) a hk
  have ht := h.centered (by omega) (by omega) (Window.inside hc hk)
    (Window.inside hd hk) he
  let f := fun t : Bag × Bag => over t.2 (delta B k)
  have hs : over (P.orientations d) (fun t => -(f t * f t)) = 0 := by
    refine Eq.trans (over_congr ?_) ht
    intro t hm
    obtain ⟨hu,h₁,h₂⟩ := orient_spec hm he
    rw [← hu] at a htot
    rw [over, Multiset.map_add, Multiset.sum_add] at htot
    have hp : over t.1 (delta B k) = -f t := eq_neg_of_add_eq_zero_left htot
    rw [← h₁,← h₂,(a.left.first hk.le (by omega)).2,(a.right.first hk.le (by omega)).2,
      hp, neg_mul]
  unfold over at hs
  rw [Multiset.sum_map_neg, neg_eq_zero] at hs
  exact zero_squares (f:=f) hs hz

end Pack
end StanleyRed.Decoration
