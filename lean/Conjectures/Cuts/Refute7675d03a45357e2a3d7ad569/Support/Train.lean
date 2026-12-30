import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.TrainPeak

namespace GS03Support
noncomputable section
open Finset TH
open scoped Classical

namespace TrainAux

variable {N L H d r m : ℕ} {g : Seq} {Z : ℝ} {o : ℕ → ℕ}

/-- Only cells with a triangle cutoff strictly between 0 and 2L contribute. -/
private def active (L H : ℕ) (o : ℕ → ℕ) (t : ℕ) :=
  (range (2*H)).filter fun j => 0 < t-o j ∧ t-o j < 2*L

private theorem active_next (ho : Seating N L H o) {i j t : ℕ}
    (hi : i ∈ active L H o t) (hj : j ∈ active L H o t) (h : i < j) : j = i+1 := by
  simp only [active, mem_filter, mem_range] at hi hj
  by_contra he
  have h₁ := ho.sep i (i+1) (by omega) (by omega)
  have h₂ := ho.sep (i+1) j (by omega) hj.1
  omega

private theorem active_card (ho : Seating N L H o) (t : ℕ) :
    ((active L H o t).card : ℝ) ≤ 2 := by
  suffices he : (active L H o t).card ≤ 2 by exact_mod_cast he
  let s := active L H o t
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have hi : i ∈ s := min'_mem s hs
    have hsub : s ⊆ {i, i+1} := by
      intro j hj
      have hj' : i ≤ j := min'_le s j hj
      simp only [mem_insert, mem_singleton]
      rcases hj'.eq_or_lt with h|h
      · exact Or.inl h.symm
      · exact Or.inr (active_next ho hi hj h)
    exact (card_le_card hsub).trans card_le_two
  · change s.card ≤ 2
    rw [not_nonempty_iff_eq_empty.mp hs, card_empty]
    omega

private theorem near_sep (hd : 100*r ≤ d) (hr : 1 ≤ r) (hl : L = 3*d + 3*r)
    (ho : Seating N L H o) {i j t : ℕ} (hi : i ∈ active L H o t)
    (hj : j ∈ active L H o t) (pi : near d (t-o i)) (pj : near d (t-o j))
    (h : i < j) : False := by
  have hn := active_next ho hi hj h
  subst j
  have hj' := mem_range.mp (mem_filter.mp hj).1
  have hlower := ho.sep i (i+1) (by omega) hj'
  have hupper := ho.next i hj'
  unfold near at pi pj
  omega

private theorem near_card (hd : 100*r ≤ d) (hr : 1 ≤ r) (hl : L = 3*d + 3*r)
    (ho : Seating N L H o) (t : ℕ) :
    (((active L H o t).filter fun j => near d (t-o j)).card : ℝ) ≤ 1 := by
  suffices he : ((active L H o t).filter fun j => near d (t-o j)).card ≤ 1 by
    exact_mod_cast he
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨hi,pi⟩ := mem_filter.mp hi
  obtain ⟨hj,pj⟩ := mem_filter.mp hj
  rcases lt_trichotomy i j with h|h|h
  · exact (near_sep hd hr hl ho hi hj pi pj h).elim
  · exact h
  · exact (near_sep hd hr hl ho hj hi pj pi h).elim

theorem row_bounds (hd : 100*r ≤ d) (hr : 1 ≤ r) (hl : L = 3*d + 3*r)
    (ho : Seating N L H o) (hg : Packet m d Z g)
    (hoff : ∀ t : ℕ, (4*t ≤ 3*d ∨ 5*d ≤ 4*t) → |S g d t| ≤ (m:ℝ)*Z^2/10000)
    (t : ℕ) :
    let F := S g d d
    let E := (m:ℝ)*Z^2/100 + 100*r*d
    let V := ∑ j ∈ range (2*H), S (three d g) L (t-o j)
    (-(2*F) - E ≤ V ∧ V ≤ F + E) := by
  let s := active L H o t
  let F := S g d d
  let A := (m:ℝ)*Z^2/10000
  let W (j : ℕ) := if near d (t-o j) then F else 0
  let f (j : ℕ) := S (three d g) L (t-o j)
  have heq : (∑ j ∈ s, f j) = ∑ j ∈ range (2*H), f j := by
    refine sum_subset (filter_subset _ _) ?_
    intro j hj hn
    by_cases he : t-o j = 0
    · unfold f
      rw [he, at_zero]
    · have hbig : 2*L ≤ t-o j := le_of_not_gt fun h =>
        hn (mem_filter.mpr ⟨hj,Nat.pos_of_ne_zero he,h⟩)
      exact tri_full (three_mass (by omega) hg.bal) hbig
  have hF : 0 ≤ F := le_trans (by positivity) hg.big
  have hW : (∑ j ∈ s, W j) ≤ F := by
    unfold W
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (near_card hd hr hl ho t) hF).trans (one_mul F).le
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : (∑ _ ∈ s, 4*A) ≤ (m:ℝ)*Z^2/100 + 100*r*d := by
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (active_card ho t) (by positivity : 0 ≤ 4*A)).trans ?_
    have hp : 0 ≤ 100 * (r:ℝ) * d := by positivity
    unfold A at *
    linarith only [hA,hp]
  have hstep (j : ℕ) : -(2 * W j) - 4*A ≤ f j ∧ f j ≤ W j + 4*A :=
    three_local (by omega) hg hoff (t-o j)
  change -(2 * F) - _ ≤ (∑ j ∈ range (2*H), f j) ∧ (∑ j ∈ range (2*H), f j) ≤ F + _
  rw [← heq]
  constructor
  · have hsum := sum_le_sum (s := s) (fun j _ => (hstep j).1)
    rw [sum_sub_distrib, sum_neg_distrib, ← mul_sum] at hsum
    linarith only [hW,hE,hsum]
  · have hsum := sum_le_sum (s := s) (fun j _ => (hstep j).2)
    rw [sum_add_distrib] at hsum
    exact hsum.trans (add_le_add hW hE)

end TrainAux

open TrainAux

theorem train_bounds {N L H d r m : ℕ} {g : Seq} {Z : ℝ}
    (hd : 100*r ≤ d) (hr : 1 ≤ r) (hl : L = 3*d + 3*r)
    (hh : 1 ≤ H) {o : ℕ → ℕ} (ho : Seating N L H o) (hz : 0 < Z) (hg : Packet m d Z g)
    (hoff : ∀ t : ℕ, (4*t ≤ 3*d ∨ 5*d ≤ 4*t) → |S g d t| ≤ (m:ℝ)*Z^2/10000) :
    let J := ((2*H:ℕ):ℝ)
    let w := train L H d o g
    let F := S g d d
    let err := J * ((m:ℝ)*Z^2/100 + 100*r*d)
    mass w N = 0 ∧
    (∀ x ≤ N, |mass w x| ≤ 10 * d) ∧
    (∀ p : Bool, ∀ h : ℕ, 1 ≤ h → h ≤ N →
      (∑ x ∈ Icc 1 (2*N), (D (dir N w p) N h x)^2) ≤
        1000000 * J * Z^2 * min (h:ℝ) (d:ℝ)) ∧
    (∀ t : ℕ, -(2*J*F) - err ≤ S w N t ∧ S w N t ≤ J*F + err) ∧
    S w N N ≤ -(2*J*F) + err := by
  have hfit : ∀ j ∈ range (2*H), o j + L ≤ N := fun j hj => ho.fit j (mem_range.mp hj)
  have hL : 3*d ≤ L := by omega
  have hbal := three_mass hL hg.bal
  have eq (t : ℕ) : S (train L H d o g) N t =
      ∑ i ∈ range (2*H), ∑ j ∈ range (2*H), S (three d g) L (t-(o i+o j)) := by
    rw [train, S_grid hfit, sum_product]
  refine ⟨mass_grid hfit hbal, train_mass_le hl hd ho hg, fun p h hp _ =>
    train_energy hL ho hg p h hp, ?_, ?_⟩
  · intro t
    rw [eq]
    have hrow (i : ℕ) := row_bounds hd hr hl ho hg hoff (t-o i)
    simp only [Nat.sub_sub] at hrow
    constructor
    · have ha := sum_le_sum (s := range (2*H)) (fun i _ => (hrow i).1)
      rw [sum_const, card_range, nsmul_eq_mul] at ha
      exact le_trans (by apply le_of_eq; ring) ha
    · have ha := sum_le_sum (s := range (2*H)) (fun i _ => (hrow i).2)
      rw [sum_const, card_range, nsmul_eq_mul] at ha
      exact ha.trans (by apply le_of_eq; ring)
  · rw [eq]
    have hrow (i : ℕ) (hi : i ∈ range (2*H)) :
        (∑ j ∈ range (2*H), S (three d g) L (N-(o i+o j))) ≤
          -(2*S g d d) + ((m:ℝ)*Z^2/100 + 100*r*d) := by
      rw [train_row_centre ho hbal i hi]
      have h₁ : 0 ≤ (m:ℝ)*Z^2 := by positivity
      have h₂ : 0 ≤ (r:ℝ)*d := by positivity
      linarith only [centre hl hd hg, h₁,h₂]
    have ha := sum_le_sum hrow
    rw [sum_const, card_range, nsmul_eq_mul] at ha
    exact ha.trans (by apply le_of_eq; ring)

end
end GS03Support
