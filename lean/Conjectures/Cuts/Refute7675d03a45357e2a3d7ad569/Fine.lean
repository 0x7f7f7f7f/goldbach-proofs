import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Sites

namespace GS03
noncomputable section
open Finset TH GS03Support
open scoped Classical

variable {N L A d J q B W : ℕ} {o : ℕ → ℕ} {c : ℝ} {g : Seq}

private def starts (L A d : ℕ) (o : ℕ → ℕ) (g : Seq) :=
  fill L A o (fun _ => slide 0 d g)

private lemma starts_zero (ho : Seating N L A o) (hl : 3*d ≤ L)
    {x : ℕ} (hx : x = 0 ∨ N < x + 2*d) : starts L A d o g x = 0 := by
  unfold starts fill
  refine sum_eq_zero fun j hj => ?_
  have := ho.fit j (mem_range.mp hj)
  simp only [slide]
  split_ifs <;> first | rfl | omega

private lemma starts_small (ho : Seating N L A o) (hc : 0 ≤ c)
    (hs : ∀ i ∈ Icc 1 d, |g i| ≤ c) (x : ℕ) : |starts L A d o g x| ≤ c := by
  by_cases h : ∃ j < 2*A, o j < x ∧ x ≤ o j + L
  · obtain ⟨j,hj,hx⟩ := h
    rw [starts,fill_on ho _ hj hx]
    unfold slide
    split
    · exact hs _ (mem_Icc.mpr (by omega))
    · rwa [abs_zero]
  · have he : starts L A d o g x = 0 :=
      sum_eq_zero fun j hj => ite_eq_right (fun hh => h ⟨j,mem_range.mp hj,hh⟩)
    rwa [he,abs_zero]

private lemma starts_train (ho : Seating N L A o) (hl : 3*d ≤ L) (hn : N = J+2*d)
    {x : ℕ} (hx : x ∈ Icc 1 N) :
    diff (2*d) J (starts L A d o g) x = train L A d o g x := by
  rw [mem_Icc] at hx
  have h₁ : slide 0 J (starts L A d o g) x = starts L A d o g x := by
    rw [slide,Nat.sub_zero]
    split
    · rfl
    · exact (starts_zero ho hl (Or.inr (by omega))).symm
  have h₂ : slide (2*d) J (starts L A d o g) x = starts L A d o g (x-2*d) := by
    rw [slide]
    split
    · rfl
    · exact (starts_zero ho hl (Or.inl (by omega))).symm
  rw [diff,Pi.sub_apply,h₁,h₂,starts,fill,fill,← sum_sub_distrib,train,grid]
  refine sum_congr rfl fun j hj => ?_
  simp only [slide,three,Pi.sub_apply,Nat.sub_zero,
    show x-2*d-o j = x-o j-2*d by omega]
  split_ifs <;> first | omega | ring

private lemma digit_diff {H : Seq} (hw : W % 4 = 0) (hw' : W % 3 ≠ 0)
    (hd : ∀ i ∈ Icc 1 J, Dig (H i)) (hr : ∀ i, H i ≠ 0 → i % 12 = 0)
    (x : ℕ) : Dig (diff W J H x) ∧ (diff W J H x ≠ 0 → x % 4 = 0) := by
  have h₀ (u : ℕ) (hu : slide u J H x ≠ 0) :
      u < x ∧ (x-u) % 12 = 0 ∧ Dig (slide u J H x) := by
    unfold slide at hu ⊢
    by_cases h : u < x ∧ x ≤ u+J
    · rw [if_pos h] at hu ⊢
      exact ⟨by omega,hr _ hu,hd _ (mem_Icc.mpr (by omega))⟩
    · exact (hu (if_neg h)).elim
  rw [diff,Pi.sub_apply]
  by_cases ha : slide 0 J H x = 0
  · rw [ha,zero_sub]
    by_cases hb : slide W J H x = 0
    · simp [Dig,hb]
    · obtain ⟨hh,hb,hb'⟩ := h₀ _ hb
      refine ⟨?_,fun _ => by omega⟩
      rcases hb' with h|h|h <;> simp [Dig,h]
  · obtain ⟨_,ha',hd'⟩ := h₀ _ ha
    have ht : slide W J H x = 0 := by
      by_contra hn
      obtain ⟨hh,hb,_⟩ := h₀ _ hn
      omega
    rw [ht,sub_zero]
    exact ⟨hd',fun _ => by omega⟩

theorem fine {F : Locations} {U : Finset ℕ}
    (ho : Seating N L A o) (hl : 3*d ≤ L) (hn : N = J+2*d)
    (hw : (2*d) % 4 = 0) (hw' : (2*d) % 3 ≠ 0)
    (hs : ∀ i ∈ Icc 1 d, |g i| ≤ c)
    (hd : Dense N B F U) (hb : 256*q ≤ B) (hq : 0 < q)
    (hc : 0 ≤ c) (hsmall : c * (4*(B:ℝ)) ≤ q) :
    ∃ H : Seq, Short N q (train L A d o g) (diff (2*d) J H) ∧
      (∀ y ∈ Icc 1 J, H y ≠ 0 → Disjoint U (F y)) := by
  obtain ⟨H,hH,hsp,hD,hr⟩ := place hd hb hq (show J ≤ N by omega)
    hc (fun i _ => starts_small ho hc hs i) hsmall
  have hdig := digit_diff hw hw' hD (fun i hi => (hr i hi).1)
  refine ⟨H,⟨fun i _ => (hdig i).1,fun i _ => (hdig i).2,hsp.diff_pair _ _,
    diff_bal _ hn,?_⟩,fun y _ hy => (hr y hy).2⟩
  intro x hx
  rw [← mass_congr (fun _ hi => starts_train (g := g) ho hl hn hi) hx]
  convert hH.diff_pair (2*d) N x hx using 1
  norm_num

end
end GS03
