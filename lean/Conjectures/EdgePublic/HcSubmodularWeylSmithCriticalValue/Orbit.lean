import Mathlib
noncomputable section
open Finset
open scoped Classical
namespace Weyl

theorem orbit (I G : Type) [Fintype I] [Group G] [Fintype G] [MulAction G I]
    (H : (I → ℝ) → ℝ) (c : ℝ) :
    let Q := {x : I → ℝ | ∀ i, 0 ≤ x i}
    let T := fun x : I → ℝ => H x = c * ∑ i, x i
    (∀ x ∈ Q, c * (∑ i, x i) ≤ H x) →
    (∀ x ∈ Q, ∀ y ∈ Q, H (x ⊔ y) + H (x ⊓ y) ≤ H x + H y) →
    (∀ g : G, ∀ x ∈ Q, H (fun i => x (g • i)) = H x) →
    (∀ x ∈ Q, ∀ y ∈ Q, T x → T y → T (x ⊔ y) ∧ T (x ⊓ y)) ∧
    (∀ x ∈ Q, x ≠ 0 → T x →
      ∃ y ∈ Q, y ≠ 0 ∧ T y ∧
        (∀ i, (∀ g : G, x (g • i) ≤ y i) ∧ ∃ g : G, y i = x (g • i)) ∧
        (∀ g : G, ∀ i, y (g • i) = y i)) := by
  intro Q T hl hs hi
  have tight (x) (hx:x∈Q) (y) (hy:y∈Q) (ht:T x) (hu:T y) :
      T (x ⊔ y) ∧ T (x ⊓ y) := by
    have h1 := hl (x ⊔ y) (fun i => le_max_of_le_left (hx i))
    have h2 := hl (x ⊓ y) (fun i => le_min (hx i) (hy i))
    have he : (∑ i, (x ⊔ y) i) + (∑ i, (x ⊓ y) i) = (∑ i, x i) + ∑ i, y i := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => max_add_min _ _
    unfold T at *
    have h := hs x hx y hy
    have hg := congrArg (c * ·) he
    constructor <;> linarith
  refine ⟨tight, ?_⟩
  intro x hx hn ht
  let f : G → I → ℝ := fun g i => x (g • i)
  have ht' (g:G) : T (f g) := by
    unfold T
    rw [show H (f g) = H x from hi g x hx, ht]
    exact congrArg (c * ·) (Equiv.sum_comp (MulAction.toPerm g) x).symm
  have hsup (s:Finset G) (h:s.Nonempty) : s.sup' h f ∈ Q ∧ T (s.sup' h f) := by
    induction s using Finset.induction_on with
    | empty => simp at h
    | @insert g s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hn'
      · simpa using And.intro (show f g ∈ Q from fun i => hx _) (ht' g)
      rw [sup'_insert hn' f]
      exact ⟨fun i => le_max_of_le_left (hx _),
        (tight (f g) (fun i => hx _) _ (ih hn').1 (ht' g) (ih hn').2).1⟩
  let y := univ.sup' (univ_nonempty : (univ:Finset G).Nonempty) f
  have hm (i:I) : (∀ g:G, x (g • i) ≤ y i) ∧ ∃ g:G, y i = x (g • i) := by
    refine ⟨fun g => (le_sup' f (mem_univ g) : f g ≤ y) i, ?_⟩
    obtain ⟨g,_,hg⟩ := exists_mem_eq_sup' univ_nonempty (fun g:G => x (g • i))
    exact ⟨g, by unfold y; rw [Finset.sup'_apply]; exact hg⟩
  refine ⟨y,(hsup _ univ_nonempty).1,?_,(hsup _ univ_nonempty).2,hm,?_⟩
  · intro hy
    apply hn
    ext i
    exact le_antisymm (by simpa [hy] using (hm i).1 1) (hx i)
  · intro g i
    obtain ⟨h,h1⟩ := (hm (g • i)).2
    obtain ⟨k,h2⟩ := (hm i).2
    apply le_antisymm
    · rw [h1, ← mul_smul]
      exact (hm i).1 _
    · rw [h2]
      simpa [mul_smul] using (hm (g • i)).1 (k * g⁻¹)
end Weyl
