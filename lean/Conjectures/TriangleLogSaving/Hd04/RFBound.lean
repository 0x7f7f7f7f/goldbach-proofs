import Conjectures.TriangleLogSaving.Hd04.RFDef

open Finset
noncomputable section
namespace HD04.Rect

variable {ι α : Type}

def delta (e u : α) : ℝ := by
  classical
  exact if e = u then 1 else 0

private theorem four_abs {a b c e B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : |c| ≤ B) (he : |e| ≤ B) : |a - b - c + e| ≤ 4*B := by
  rw [abs_le] at *
  constructor <;> linarith

/-- For each of the sixteen ordered pairs of positions, at most one outer
rectangle can contribute to a given edge. -/
theorem contribution_bound {Q : Finset (Rect ι)} {r : ι → Rect α} (hsep : Sep Q)
    (hinj : ∀ q ∈ Q, ∀ a ∈ q.pts, ∀ q' ∈ Q, ∀ b ∈ q'.pts,
      ((r a).a = (r b).a ∨ (r a).b = (r b).b ∨ (r a).c = (r b).c ∨ (r a).e = (r b).e) →
        a = b)
    (σ : Rect ι → ℝ) (hσ : ∀ q, |σ q| ≤ 1) (e : α) :
    |∑ q ∈ Q, σ q * q.diff (fun i => (r i).diff (delta e))| ≤ 16 := by
  classical
  have single (k : Rect ι → ι) (hk : ∀ q, k q ∈ q.pts)
      (j : Rect α → α) (hj : ∀ u w, j u = j w →
        (u.a = w.a ∨ u.b = w.b ∨ u.c = w.c ∨ u.e = w.e)) :
      |∑ q ∈ Q, σ q * delta e (j (r (k q)))| ≤ 1 := by
    by_cases he : ∃ q ∈ Q, e = j (r (k q))
    · obtain ⟨q,hq,he⟩ := he
      rw [sum_eq_single_of_mem q hq]
      · simpa only [delta, ite_eq_left he, mul_one] using hσ q
      · intro p hp hpq
        have hne : e ≠ j (r (k p)) := by
          intro he'
          have hkp := hinj p hp (k p) (hk p) q hq (k q) (hk q)
            (hj _ _ (he'.symm.trans he))
          exact disjoint_left.mp (hsep p hp q hq hpq) (hk p) (hkp.symm ▸ hk q)
        simp [delta,hne]
    · rw [sum_eq_zero (fun q hq => by
        have hne : e ≠ j (r (k q)) := fun h => he ⟨q,hq,h⟩
        simp [delta,hne])]
      simp
  have inner (k : Rect ι → ι) (hk : ∀ q, k q ∈ q.pts) :
      |∑ q ∈ Q, σ q * (r (k q)).diff (delta e)| ≤ 4 := by
    simp only [diff, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    exact (four_abs (single k hk Rect.a (fun _ _ h => .inl h))
      (single k hk Rect.b (fun _ _ h => .inr (.inl h)))
      (single k hk Rect.c (fun _ _ h => .inr (.inr (.inl h))))
      (single k hk Rect.e (fun _ _ h => .inr (.inr (.inr h))))).trans (by norm_num)
  have hout := four_abs (inner Rect.a (fun _ => mem_pts.mpr (.inl rfl)))
    (inner Rect.b (fun _ => mem_pts.mpr (.inr (.inl rfl))))
    (inner Rect.c (fun _ => mem_pts.mpr (.inr (.inr (.inl rfl)))))
    (inner Rect.e (fun _ => mem_pts.mpr (.inr (.inr (.inr rfl)))))
  norm_num at hout
  simpa only [diff, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib] using hout

end HD04.Rect
