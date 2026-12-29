import Conjectures.Collatz.InverseUniformGrowth.G016
section
 

noncomputable section
namespace MathFind.Bridge

open Ternary.Cover

def visible (d N : ℕ) (u v : Word) : Prop :=
  ∀ i : ℕ, i ≤ N → d ∣ i → ones (u.take i) = ones (v.take i)

variable {d N M a H : ℕ} {u v : Word}

theorem visible_refl (d N : ℕ) (w : Word) : visible d N w w :=
  fun _ _ _ => rfl

theorem visible_symm (h : visible d N u v) : visible d N v u :=
  fun i hi hdi => (h i hi hdi).symm

theorem visible_restrict (h : visible d N u v) (hm : M ≤ N) : visible d M u v :=
  fun i hi hdi => h i (hi.trans hm) hdi

theorem visible_ones (h : visible d N u v) (hu : u.length = N)
    (hv : v.length = N) (hd : d ∣ N) : ones u = ones v := by
  simpa only [← hu,List.take_length,show v.take u.length = v by rw [hu,← hv,List.take_length]]
    using h N le_rfl hd


 
theorem visible_append (h : visible d N u v) (hu : u.length = N)
    (hv : v.length = N) (hd : d ∣ N) (t : Word) (M : ℕ) :
    visible d M (u++t) (v++t) := by
  intro i _ hdi
  by_cases hi : i ≤ N
  · rw [List.take_append_of_le_length (show i ≤ u.length by omega),
        List.take_append_of_le_length (show i ≤ v.length by omega)]
    exact h i hi hdi
  · rw [List.take_append,List.take_append (l₁ := v),
      List.take_of_length_le (show u.length ≤ i by omega),
      List.take_of_length_le (show v.length ≤ i by omega),
      ones_append,ones_append,visible_ones h hu hv hd,hu,hv]

theorem visible_prefix (w : Word) (N d : ℕ) : visible d N (w.take N) w := by
  intro i hi _
  rw [List.take_take,min_eq_left hi]

theorem bad_visible (h : visible d N u v) {l r : ℕ} (hlr : l ≤ r) (hr : r ≤ N) :
    bad d u l r ↔ bad d v l r := by
  simp only [bad,high]
  constructor
  · rintro ⟨hl,hd,hb⟩
    refine ⟨hl,hd,?_⟩
    rwa [← h r hr hd,← h l (hlr.trans hr) hl]
  · rintro ⟨hl,hd,hb⟩
    refine ⟨hl,hd,?_⟩
    rwa [h r hr hd,h l (hlr.trans hr) hl]

theorem legal_visible (h : visible d N u v) {xs : Plan} (hu : Legal (bad d u) H a N xs) :
    Legal (bad d v) H a N xs := by
  induction xs generalizing a with
  | nil => exact hu
  | cons y xs ih =>
    obtain ⟨l,r⟩ := y
    obtain ⟨ha,hl,hs,hb,ht⟩ := hu
    have hr := (legal_bounds ht).1.trans (legal_bounds ht).2.1
    exact ⟨ha,hl,hs,(bad_visible h hl.le hr).mp hb,ih ht⟩

theorem cover_visible_le (h : visible d N u v) (H : ℕ) (ε : ℝ) :
    cover d H N ε u ≤ cover d H N ε v := by
  obtain ⟨xs,⟨hl,hp⟩,he⟩ := best_attained (bad d u) logSegment logGap ε H (Nat.zero_le N)
  unfold cover S
  apply Nat.cast_le.mpr
  rw [← he]
  exact le_best ⟨legal_visible h hl,hp⟩

theorem cover_visible (h : visible d N u v) (H : ℕ) (ε : ℝ) :
    cover d H N ε u = cover d H N ε v :=
  le_antisymm (cover_visible_le h H ε) (cover_visible_le (visible_symm h) H ε)

theorem closeEvent_visible (h : visible d N u v) (H : ℕ → ℕ) (L : ℕ) (ε δ z : ℝ) :
    closeEvent d N H L ε δ z u ↔ closeEvent d N H L ε δ z v := by
  have he : (fun i => cover d (H i) N ε u) = (fun i => cover d (H i) N ε v) :=
    funext fun i => cover_visible h (H i) ε
  unfold closeEvent
  rw [he]

end MathFind.Bridge
end
end
