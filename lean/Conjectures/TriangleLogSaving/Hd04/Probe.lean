import Conjectures.TriangleLogSaving.Hd04.ProbeTag
import Conjectures.TriangleLogSaving.Hd04.RApply
import Conjectures.TriangleLogSaving.Hd04.RFDef

/-!
For a joint probe below Y²⁵⁰, one of the two divisors is below Y¹²⁵.
On a fixed profile the inner difference thus depends on only one label,
so its alternating sum on the outer rectangle is zero.
-/

open Finset

namespace HD04.Cell

noncomputable def probe (d f : ℕ) (e : Edge) : ℝ :=
  if d ∣ e.1.1 ∧ f ∣ e.1.2 then 1 else 0

private lemma probe_congr {i j : ℕ} {x y : Edge} (hi : i ∣ x.1.1 ↔ i ∣ y.1.1)
    (hj : j ∣ x.1.2 ↔ j ∣ y.1.2) : probe i j x = probe i j y := by
  unfold probe
  by_cases h : i ∣ x.1.1 ∧ j ∣ x.1.2
  · rw [ite_eq_left h, ite_eq_left (And.intro (hi.mp h.1) (hj.mp h.2))]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨hi.mpr h'.1,hj.mpr h'.2⟩)]

theorem probe_agree {Y Z z d ℓ i j : ℕ} {D : Finset ℕ} {x y : Cell Y Z z D}
    (hd : 2*Y^125 ≤ d) (ht : Thin Y d D) (hi : i < Y^400) (hj : j < Y^400)
    (heq : x.profile = y.profile)
    (hr : x.row = y.row ∨ i < Y^125) (hc : x.col = y.col ∨ j < Y^125) :
    (sites ℓ x).diff (probe i j) = (sites ℓ y).diff (probe i j) := by
  simp only [profile, Prod.mk.injEq] at heq
  obtain ⟨_,ha,hb,hc',he⟩ := heq
  have hA := x.A.tag_agree y.A hd ht hi ha hr
  have hB := x.B.tag_agree y.B hd ht hj hb hc
  have hC := x.C.tag_same y.C hi hc'
    ((mem_singleton.mp x.C.ht).trans (mem_singleton.mp y.C.ht).symm)
  have hE := x.E.tag_same y.E hj he
    ((mem_singleton.mp x.E.ht).trans (mem_singleton.mp y.E.ht).symm)
  rw [Rect.diff, Rect.diff]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
  · exact probe_congr (hA _) (hB _)
  · exact probe_congr (hA _) (hE _)
  · exact probe_congr (hC _) (hB _)
  · exact probe_congr (hC _) (hE _)

theorem probe_zero {Y Z z d ℓ n i j : ℕ} {D : Finset ℕ} {g : ℝ}
    (q : Rect (Cell Y Z z D)) (hy : 2 ≤ Y) (hd : 2*Y^125 ≤ d) (ht : Thin Y d D)
    (ha : Grid.Pattern row col g q) (hb : Grid.Same profile q)
    (hn : n ≤ Y^2001) (hi : i^16 ≤ n) (hj : j^16 ≤ n) (hij : i*j < Y^250) :
    q.diff (fun x => (sites ℓ x).diff (probe i j)) = 0 := by
  have hi' := Part.probe_size hy (hi.trans hn)
  have hj' := Part.probe_size hy (hj.trans hn)
  have tiny : i < Y^125 ∨ j < Y^125 := by
    by_contra! h
    have h' := Nat.mul_le_mul h.1 h.2
    rw [← pow_add] at h'
    exact hij.not_ge h'
  obtain ⟨hab,hce,hac,hbe,_⟩ := ha
  obtain ⟨hb,hc,he⟩ := hb
  have same (x y : Cell Y Z z D) := @probe_agree Y Z z d ℓ i j D x y hd ht hi' hj'
  rw [Rect.diff]
  rcases tiny with h | h
  · rw [same q.a q.c hc.symm (Or.inr h) (Or.inl hac),
      same q.b q.e (hb.trans he.symm) (Or.inr h) (Or.inl hbe)]
    ring
  · rw [same q.a q.b hb.symm (Or.inl hab) (Or.inr h),
      same q.c q.e (hc.trans he.symm) (Or.inl hce) (Or.inr h)]
    ring

end HD04.Cell
