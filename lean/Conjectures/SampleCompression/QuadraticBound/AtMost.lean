import Conjectures.SampleCompression.QuadraticBound.Quadratic

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression
open Compactness Finset
open scoped Classical

theorem quadraticAtMost : ∃ C : ℕ, 1 ≤ C ∧
    ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ), H.Nonempty → 1 ≤ d →
      (∀ S, Shattered H S → S.card ≤ d) →
        ∃ k b : ℕ, k+b ≤ C*d^2 ∧ Compressible H k b := by
  obtain ⟨C,hC,scheme⟩ := (show Pinned.goal (fun C d => C*d^2) from quadratic)
  refine ⟨C,hC,?_⟩
  intro X H d ne _ upper
  obtain ⟨f,hf⟩ := ne
  by_cases fixed : ∀ g ∈ H, ∀ x, f x = g x
  · refine ⟨0,0,Nat.zero_le _,fun _ => (∅,fun _ => false),fun _ => f,?_⟩
    rintro S ⟨g,hg,h⟩
    exact ⟨empty_subset _,le_rfl,fun z hz => (fixed g hg z.1).trans (h z hz)⟩
  push Not at fixed
  obtain ⟨g,hg,x,neq⟩ := fixed
  have sh : Shattered H {x} := by
    intro lab
    by_cases e : f x = lab x
    · exact ⟨f,hf,by simpa using e⟩
    · refine ⟨g,hg,?_⟩
      simp only [mem_singleton,forall_eq]
      cases a : f x <;> cases b : g x <;> cases c : lab x <;> simp_all
  let D := (range (d+1)).filter (fun k => ∃ S, Shattered H S ∧ S.card = k)
  have mem (S : Finset X) (hs : Shattered H S) : S.card ∈ D :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (upper S hs)),S,hs,rfl⟩
  obtain ⟨k,hk,big⟩ := exists_max_image D id ⟨_,mem _ sh⟩
  obtain ⟨_,S,hs,eq⟩ := mem_filter.mp hk
  have hk' : 1 ≤ k := by simpa using big _ (mem _ sh)
  obtain ⟨a,b,cost,ok⟩ := scheme X H k ⟨f,hf⟩ hk' ⟨fun U hu => big _ (mem U hu),S,hs,eq⟩
  exact ⟨a,b,cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (eq.symm.trans_le (upper S hs)) 2)),ok⟩

end SampleCompression
