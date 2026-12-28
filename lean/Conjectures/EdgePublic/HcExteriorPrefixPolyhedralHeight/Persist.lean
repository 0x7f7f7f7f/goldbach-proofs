import Conjectures.EdgePublic.HcExteriorPrefixPolyhedralHeight.Defs

namespace PrefixH

private theorem interpolate_endpoint (s t : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ z ∈ Set.Icc (0:ℝ) 1, ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ t = u*s + (1-u)*z := by
  rcases le_total t s with h | h
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, t/s, div_pos ht.1 hs.1,
      (div_le_one hs.1).mpr h, ?_⟩
    rw [div_mul_cancel₀ _ hs.1.ne', mul_zero, add_zero]
  · have hpos := sub_pos.mpr hs.2
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, (1-t)/(1-s), div_pos (sub_pos.mpr ht.2) hpos,
      (div_le_one hpos).mpr (sub_le_sub_left h _), ?_⟩
    linear_combination div_mul_cancel₀ (1-t) hpos.ne'

private theorem persist_eq {d : ℕ} (f g : Space d → ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hle : ∀ x, f x ≤ g x)
    (a b : Space d) (hg : ∀ w ∈ Set.Icc (0:ℝ) 1,
      g ((1-w) • a + w • b) = (1-w)*g a + w*g b)
    (s t : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (he : f ((1-t) • a + t • b) = g ((1-t) • a + t • b)) :
    f ((1-s) • a + s • b) = g ((1-s) • a + s • b) := by
  let x := fun w : ℝ => (1-w) • a + w • b
  obtain ⟨z, hz, u, hu, hu', ht'⟩ := interpolate_endpoint s t hs ht
  have hx : u • x s + (1-u) • x z = x t := by
    ext i
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht']
    ring
  have hgy : g (x t) = u * g (x s) + (1-u) * g (x z) := by
    unfold x
    rw [hg t ⟨ht.1.le, ht.2.le⟩, hg s ⟨hs.1.le, hs.2.le⟩, hg z hz, ht']
    ring
  have hconv := hc.2 (Set.mem_univ (x s)) (Set.mem_univ (x z))
    hu.le (sub_nonneg.mpr hu') (add_sub_cancel _ _)
  rw [hx, smul_eq_mul, smul_eq_mul] at hconv
  change f (x t) = g (x t) at he
  rw [he, hgy] at hconv
  refine le_antisymm (hle _) ?_
  exact le_of_mul_le_mul_left (le_of_add_le_add_right (hconv.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hle (x z)) (sub_nonneg.mpr hu')) _))) hu

theorem persist : ∀ (N d D : ℕ) (S : Fin (N+1) → Space d → ℝ)
, 0 < D →
 let X := Space d
 (∀ j, ConvexOn ℝ Set.univ (S j)) →
 (∀ x r, ∀ i : Fin N, inc S x i = r →
   hinge S r x = S i.castSucc x - (i.val:ℝ)*r ∧
   hinge S r x = S i.succ x - (i.succ.val:ℝ)*r) →
 ∀ a b : X, (∀ k : ℤ, ∀ t ∈ Set.Icc (0:ℝ) 1,
   hinge S ((k:ℝ)/D) ((1-t) • a+t • b)=(1-t)*hinge S ((k:ℝ)/D) a+t*hinge S ((k:ℝ)/D) b) →
 ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ i : Fin N, ∀ k : ℤ,
   inc S ((1-t) • a+t • b) i=(k:ℝ)/D →
   ∀ s ∈ Set.Ioo (0:ℝ) 1, inc S ((1-s) • a+s • b) i=(k:ℝ)/D := by
  intro N d D S _ X hc hm a b hh t ht i k hi s hs
  let r := (k : ℝ) / D
  let x := fun w : ℝ => (1-w) • a + w • b
  have reach (j : Fin (N+1))
      (hj : hinge S r (x t) = S j (x t) - (j.val:ℝ)*r) :
      S j (x s) = hinge S r (x s) + (j.val:ℝ)*r := by
    apply persist_eq (S j) (fun y => hinge S r y + (j.val:ℝ)*r) (hc j) _ a b _ s t hs ht
    · change S j (x t) = hinge S r (x t) + (j.val:ℝ)*r
      rw [hj, sub_add_cancel]
    · intro y
      exact sub_le_iff_le_add.mp (Finset.le_sup'
        (fun l : Fin (N+1) => S l y - (l.val:ℝ)*r) (Finset.mem_univ j))
    · intro w hw
      dsimp only [r]
      rw [hh k w hw]
      ring
  obtain ⟨h₁, h₂⟩ := hm (x t) r i hi
  change S i.succ (x s) - S i.castSucc (x s) = r
  rw [reach i.succ h₂, reach i.castSucc h₁, Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
    Nat.cast_one]
  ring

end PrefixH
