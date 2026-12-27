import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastSeparation

/-! 有向图上带任意符号边权的分层。所有非平凡割严格为正，就能控制所有非常数实势。 -/

noncomputable section
namespace ContrastCut

open Finset
open scoped Classical

variable {V E : Type} [Fintype E] [Fintype V]

def mark (s : Finset V) (x : V) : ℝ := if x ∈ s then 1 else 0

def energy (a b : E → V) (w z : E → ℝ) (p g : V → ℝ) : ℝ :=
  (∑ e, (w e * |g (b e)-g (a e)| + z e * (g (b e)-g (a e)))) + ∑ v, p v * g v

variable (a b : E → V) (w z : E → ℝ) (p : V → ℝ)

theorem translate (hp : ∑ v, p v = 0) (g : V → ℝ) (c : ℝ) :
    energy a b w z p (fun x => g x - c) = energy a b w z p g := by
  simp only [energy, sub_sub_sub_cancel_right, mul_sub (p _) _ _, sum_sub_distrib, ← sum_mul, hp,
    zero_mul, sub_zero]

/-- 从非负实势剥去一层，所有跨层边的增量都同向。 -/
private theorem peel (g : V → ℝ) (h : ∀ x, 0 ≤ g x)
    (s : Finset V) (hs : ∀ x, x ∈ s ↔ 0 < g x) (c : ℝ) (hc : 0 ≤ c)
    (hm : ∀ x ∈ s, c ≤ g x) :
    energy a b w z p g = energy a b w z p (fun x => max 0 (g x-c)) +
      c*energy a b w z p (mark s) := by
  let r := fun x => max 0 (g x-c)
  have eq (x) : g x = r x+c*mark s x := by
    by_cases hx : x ∈ s
    · simp [r, mark, hx, max_eq_right (sub_nonneg.mpr (hm x hx))]
    have e := le_antisymm (le_of_not_gt (mt (hs x).mpr hx)) (h x)
    simp [r, mark, hx, e, max_eq_left (neg_nonpos.mpr hc)]
  have mono : Monotone (fun x : ℝ => max 0 (x-c)) :=
    fun _ _ hxy => max_le_max le_rfl (sub_le_sub hxy le_rfl)
  have ord (x y) (he : g x ≤ g y) : mark s x ≤ mark s y := by
    by_cases hx : x ∈ s
    · have hy := (hs y).mpr (((hs x).mp hx).trans_le he)
      simp [mark, hx, hy]
    simp [mark, hx]
    split <;> norm_num
  have splitAbs (x y) : |g y-g x| = |r y-r x|+c*|mark s y-mark s x| := by
    rcases le_total (g x) (g y) with e | e
    · rw [abs_of_nonneg (sub_nonneg.mpr e),
        abs_of_nonneg (sub_nonneg.mpr (show r x ≤ r y from mono e)),
        abs_of_nonneg (sub_nonneg.mpr (ord x y e))]
      rw [eq x, eq y]
      ring
    rw [abs_of_nonpos (sub_nonpos.mpr e),
      abs_of_nonpos (sub_nonpos.mpr (show r y ≤ r x from mono e)),
      abs_of_nonpos (sub_nonpos.mpr (ord y x e))]
    rw [eq x, eq y]
    ring
  unfold energy
  rw [mul_add, add_add_add_comm, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun e _ => ?_
    rw [splitAbs, eq (b e), eq (a e)]
    dsimp [r]
    ring
  refine sum_congr rfl fun v _ => ?_
  rw [eq v]
  dsimp [r]
  ring

theorem layers (hc : ∀ s : Finset V, s.Nonempty → s ≠ univ → 0 < energy a b w z p (mark s))
    (g : V → ℝ) (h : ∀ x, 0 ≤ g x) (root : V) (h0 : g root = 0) (h1 : ∃ v, 0 < g v) :
    0 < energy a b w z p g := by
  let s := univ.filter fun x => 0 < g x
  have hs (x) : x ∈ s ↔ 0 < g x := by simp [s]
  obtain ⟨v, hv⟩ := h1
  have hn : s.Nonempty := ⟨v, (hs v).mpr hv⟩
  have proper : s ≠ univ := fun e =>
    (lt_irrefl _) (h0 ▸ (hs root).mp (e.symm ▸ mem_univ root))
  obtain ⟨u, hu, small⟩ := exists_min_image s g hn
  have pos := (hs u).mp hu
  let r := fun x => max 0 (g x-g u)
  have hr (x) : 0 ≤ r x := le_max_left _ _
  have hroot : r root = 0 := by simp [r, h0, max_eq_left (neg_nonpos.mpr pos.le)]
  have dec : (univ.filter (fun x => 0 < r x)).card < s.card := by
    apply card_lt_card
    have sub : univ.filter (fun x => 0 < r x) ⊆ s := by
      intro x hx
      have e : 0 < max 0 (g x-g u) := (mem_filter.mp hx).2
      exact (hs x).mpr (pos.trans (sub_pos.mp ((lt_max_iff.mp e).resolve_left (lt_irrefl _))))
    exact (ssubset_iff_of_subset sub).mpr ⟨u, hu, by simp [r]⟩
  rw [peel a b w z p g h s hs (g u) pos.le small]
  refine add_pos_of_nonneg_of_pos ?_ (mul_pos pos (hc s hn proper))
  by_cases e : ∃ v, 0 < r v
  · exact (layers hc r hr root hroot e).le
  have hz : r = fun _ => 0 :=
    funext fun i => le_antisymm (le_of_not_gt fun hi => e ⟨i, hi⟩) (hr i)
  change 0 ≤ energy a b w z p r
  simp [hz, energy]
termination_by (univ.filter (fun x => 0 < g x)).card
decreasing_by exact dec

theorem positive (hp : ∑ v, p v = 0)
    (hc : ∀ s : Finset V, s.Nonempty → s ≠ univ → 0 < energy a b w z p (mark s))
    (g : V → ℝ) (u v : V) (hne : g u ≠ g v) : 0 < energy a b w z p g := by
  obtain ⟨x, _, h⟩ := exists_min_image univ g ⟨u, mem_univ u⟩
  rw [← translate a b w z p hp g (g x)]
  refine layers a b w z p hc _ (fun i => sub_nonneg.mpr (h i (mem_univ i))) x (sub_self _) ?_
  by_contra! e
  exact hne ((le_antisymm (sub_nonpos.mp (e u)) (h u (mem_univ _))).trans
    (le_antisymm (sub_nonpos.mp (e v)) (h v (mem_univ _))).symm)

end ContrastCut
