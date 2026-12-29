import Conjectures.TriangleLogSaving.Hd04.Tuning

open Finset Real
noncomputable section
namespace HD04

variable {Y Z z R K d L n ℓ : ℕ} {D : Finset ℕ} {ε A : ℝ}

/-- Hold both the center and the new multiplier fixed. -/
theorem concentrate (b : Batch Y Z (K*Y^125) R ε A) (hy : 2 ≤ Y)
    (ha : 0 < A) (h : Tunable Z R K L ε) :
    ∃ (ℓ m : ℕ) (F : Finset (Rect (Cell Y Z b.z b.D))),
      1 ≤ ℓ ∧ ℓ ≤ L ∧ Y^2000 ≤ m ∧ m ≤ 75*Z*Y^2000 ∧ Even m ∧
      F ⊆ b.G ∧ b.G.card ≤ L*(75*Z*Y^2000)*F.card ∧
      ∀ q ∈ F, q.a.n = m ∧ 1 ≤ |Cell.swing ℓ q| := by
  classical
  have hx : 0 < Y := by omega
  have hg : b.G.Nonempty := by
    by_contra hn
    have hn' := b.size
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_mul] at hn'
    exact (by positivity : 0 < A*(Y:ℝ)^4000).not_ge hn'
  choose! f hf using h b
  let key := fun q : Rect (Cell Y Z b.z b.D) => (f q,q.a.n)
  let T := b.G.image key
  let fib := fun p => b.G.filter fun q => key q = p
  have hm : T ⊆ Icc 1 L ×ˢ Icc 1 (75*Z*Y^2000) := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(hf q hq).1,(hf q hq).2.1⟩,
      mem_Icc.mpr ⟨q.a.fr.xpos.trans_le q.a.fr.lower,q.a.fr.normal.2⟩⟩
  have hsize : T.card ≤ L*(75*Z*Y^2000) := by
    simpa only [card_product,Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hm
  obtain ⟨v,hv,hmax⟩ := exists_max_image T (fun p => (fib p).card) (hg.image key)
  have hcnt : b.G.card ≤ L*(75*Z*Y^2000)*(fib v).card := by
    have he : b.G.card = ∑ p ∈ T, (fib p).card :=
      card_eq_sum_card_fiberwise (f := key) (t := T) (fun _ hq => mem_image_of_mem _ hq)
    calc
      _ = _ := he
      _ ≤ ∑ _p ∈ T, (fib v).card := sum_le_sum hmax
      _ = T.card * (fib v).card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hsize
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  have h4 : 4 ∣ q.a.n := q.a.fr.parity.2.2.2.2.2.2
  refine ⟨f q, q.a.n, fib (key q), (hf q hq).1,(hf q hq).2.1, q.a.fr.lower,
    q.a.fr.normal.2, even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) h4),
    filter_subset _ _, hcnt, ?_⟩
  intro r hr
  obtain ⟨hg',hk⟩ := mem_filter.mp hr
  obtain ⟨hl,hn⟩ := Prod.mk.inj hk
  exact ⟨hn,hl ▸ (hf r hg').2.2⟩

namespace Cell

theorem one_center {q : Rect (Cell Y Z z D)} (h : Ready ε d q)
    (hn : q.a.n = n) (x : Cell Y Z z D) (hx : x ∈ q.pts) : x.n = n := by
  rcases Rect.mem_pts.mp hx with rfl|rfl|rfl|rfl
  · exact hn
  · exact (same_profile h.2.1).1.trans hn
  · exact (same_profile h.2.2.1).1.trans hn
  · exact (same_profile h.2.2.2).1.trans hn

theorem row_test (ℓ t : ℕ) (x : Cell Y Z z D) :
    (sites ℓ x).diff (fun e => if e.2.1 = t then 1 else 0) = 0 := by
  simp only [sites,Rect.diff,Part.link]
  exact (show ∀ a b : ℝ, a - a - b + b = 0 from by intros; ring) _ _

theorem col_test (ℓ t : ℕ) (x : Cell Y Z z D) :
    (sites ℓ x).diff (fun e => if e.2.2 = t then 1 else 0) = 0 := by
  simp only [sites,Rect.diff,Part.link]
  exact (show ∀ a b : ℝ, a - b - a + b = 0 from by intros; ring) _ _

end Cell
end HD04
