import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Words

noncomputable section
open scoped Classical
namespace Flag8
open EIC Matrix

def height : L →+ ℤ := ⟨⟨ht,by simp [ht]⟩,ht_add⟩
def depth : L →+ ℤ := ⟨⟨fun u => u 6 + u 7,by simp⟩,by intros; simp; abel⟩

theorem negative {a : L} (ha : Rt a) (hn : extNeg a) : depth a < 0 := by
  have h₀ := rt_neg_coord ha hn.1 6
  have h₁ := rt_neg_coord ha hn.1 7
  have := (neg_iff ha).mp hn
  change a 6 + a 7 < 0
  omega

namespace Lab
variable {K : Type} [Field K] {l : Lab} {M N : Mat K} {P : L → K → Prop}
  {S : L → Prop} {w : L →+ ℤ} {r : ℤ}

theorem X_support {a : L} {t : K} (i j : J)
    (hne : l.X a t i j ≠ (1 : Mat K) i j) :
    l.root i - l.root j = a ∨ l.root i - l.root j = a+a := by
  rw [Matrix.one_apply] at hne
  cases j with
  | inl q =>
    by_cases h : l.root i = a
    · exact .inl (by rw [l.cart,sub_zero,h])
    · exact (hne (by simp only [X,of_apply,ite_eq_right h,add_zero])).elim
  | inr q =>
    rw [l.X_right] at hne
    by_cases h : l.a q = -a
    · rw [ite_eq_left h] at hne
      cases i with
      | inl i => exact .inl (by rw [l.cart,l.rad,h,zero_sub,neg_neg])
      | inr i =>
        by_cases he : l.root (.inr i) = a
        · exact .inr (by rw [he,l.rad,h,sub_neg_eq_add])
        · exact (hne (by simp only [ite_eq_right he,add_zero])).elim
    by_cases he : l.root i = a + l.a q
    · exact .inl (by rw [he,l.rad,add_sub_cancel_right])
    · exact (hne (by rw [ite_eq_right h,ite_eq_right he,add_zero])).elim

def Tri (l : Lab) (w : L →+ ℤ) (r : ℤ) (S : L → Prop) (M : Mat K) : Prop :=
  ∀ i j, M i j ≠ (1 : Mat K) i j →
    w (l.root i - l.root j) ≤ r ∧ (w (l.root i - l.root j) = r → S (l.root i - l.root j))

theorem Tri.mul (hr : r < 0) (h : l.Tri w r S M) (g : l.Tri w r S N) :
    l.Tri w r S (M*N) := by
  intro i j hn
  by_cases hm : M i j ≠ (1 : Mat K) i j
  · exact h i j hm
  by_cases hg : N i j ≠ (1 : Mat K) i j
  · exact g i j hg
  have he : ∃ q, M i q ≠ (1 : Mat K) i q ∧ N q j ≠ (1 : Mat K) q j := by
    by_contra! hh
    have hz : ((M-1) * (N-1)) i j = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro q _
      rw [Matrix.sub_apply,Matrix.sub_apply]
      by_cases hq : M i q = (1 : Mat K) i q
      · rw [hq,sub_self,zero_mul]
      · rw [hh q hq,sub_self,mul_zero]
    simp only [sub_mul,mul_sub,mul_one,one_mul,Matrix.sub_apply,not_not.mp hm,
      not_not.mp hg,sub_self,sub_zero] at hz
    exact hn (sub_eq_zero.mp hz)
  obtain ⟨q,hq,hq'⟩ := he
  have h₁ := (h i q hq).1
  have h₂ := (g q j hq').1
  rw [map_sub] at h₁ h₂ ⊢
  exact ⟨by omega,by omega⟩

theorem Wd.tri (h : l.Wd P M) (hr : r < 0)
    (hs : ∀ a t, Rt a → P a t → w a ≤ r ∧ S a) :
    l.Tri w r S M := by
  induction h with
  | one => exact fun _ _ hn => (hn rfl).elim
  | @step a t M ha ht _ ih =>
    apply Tri.mul hr _ ih
    intro i j hn
    obtain ⟨hle,ha'⟩ := hs a t ha ht
    rcases X_support i j hn with he|he
    · rw [he]
      exact ⟨hle,fun _ => ha'⟩
    rw [he,map_add]
    exact ⟨by omega,by omega⟩

theorem Tri.eq (h : l.Tri w r S M) (i j : J)
    (he : r < w (l.root i - l.root j) ∨
      (r = w (l.root i - l.root j) ∧ ¬ S (l.root i - l.root j))) :
    M i j = (1 : Mat K) i j := by
  by_contra hn
  obtain ⟨h₁,h₂⟩ := h i j hn
  rcases he with he|⟨he,hn⟩
  · exact he.not_ge h₁
  · exact hn (h₂ he.symm)

theorem Tri.diag (h : l.Tri w r S M) (hr : r < 0) (i : J) : M i i = 1 := by
  rw [h.eq i i (Or.inl (by rw [sub_self,map_zero]; exact hr)),Matrix.one_apply_eq]

theorem lower (h : l.Roots extNeg M) : l.Tri height (-1) extNeg M :=
  Wd.tri h (by decide) (fun a _ _ ha => ⟨Int.le_sub_one_of_lt ha.1,ha⟩)

theorem lowerDepth (h : l.Roots extNeg M) : l.Tri depth (-1) extNeg M :=
  Wd.tri h (by decide) (fun _ _ hu ha => ⟨Int.le_sub_one_of_lt (negative hu ha),ha⟩)

end Lab
end Flag8
