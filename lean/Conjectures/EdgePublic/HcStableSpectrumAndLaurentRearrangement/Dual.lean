import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Stable

theorem dual : ∀ (V J:Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ev:J → Module.Dual ℂ V) (N b:ℕ) (x:ℤ → Fin b → V),
      0<N → 0<b → (∀ y, (∀ t, ev t y=0) → y=0) →
      (∀ t, ∃ l:ℤ, ∀ n<l, ∀ e, ev t (x n e)=0) →
      ∃ (s:Finset J) (l:ℤ),
        (∀ L:Module.Dual ℂ V, ∃ c:J → ℂ, L=∑ t∈s, c t • ev t) ∧
        (∀ n<l, ∀ e, x n e=0) ∧
        ∀ n:ℤ, {p:ℤ × Fin b × ℕ | p.1+↑(2*N*(b*p.2.2+p.2.1.val))=n ∧
          x p.1 p.2.1≠0}.Finite := by
  intro V J _ _ _ ev N b x hN hb hsep ht
  have hspan : Submodule.span ℂ (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro y hy
    obtain ⟨t, h⟩ := not_forall.mp (mt (hsep y) hy)
    exact ⟨ev t, ⟨t, rfl⟩, h⟩
  obtain ⟨f, hf, hfspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range ev)
  choose g hg using hf
  let s : Finset J := univ.image g
  have hs : Submodule.span ℂ (ev '' (s : Set J)) = ⊤ := by
    apply top_unique
    rw [← hspan, ← hfspan]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, mem_image.mpr ⟨i, mem_univ _, rfl⟩, hg i⟩
  have repr (L : Module.Dual ℂ V) : ∃ c : J → ℂ, L = ∑ t ∈ s, c t • ev t := by
    have hm : L ∈ Submodule.span ℂ (ev '' (s : Set J)) := by rw [hs]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hm
    exact ⟨c, hc.symm⟩
  choose l hl using ht
  obtain ⟨a, ha⟩ := (s.finite_toSet.image l).bddBelow
  have hx (n : ℤ) (hn : n < a) (e : Fin b) : x n e = 0 := by
    apply hsep
    intro t
    obtain ⟨c, hc⟩ := repr (ev t)
    rw [hc, LinearMap.sum_apply]
    exact sum_eq_zero fun i hi => by
      rw [LinearMap.smul_apply, hl i n (hn.trans_le (ha ⟨i, hi, rfl⟩)) e, smul_zero]
  refine ⟨s, a, repr, hx, fun n => ?_⟩
  apply ((Set.finite_Icc a n).prod
    ((Set.finite_univ (α := Fin b)).prod (Set.finite_Iic (n-a).toNat))).subset
  rintro ⟨m, e, k⟩ ⟨he, hne⟩
  change m + ↑(2*N*(b*k+e.val)) = n at he
  have hma : a ≤ m := le_of_not_gt fun h => hne (hx m h e)
  have hk : k ≤ 2*N*(b*k+e.val) := by
    exact (Nat.le_mul_of_pos_left k hb).trans
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega)))
  exact ⟨⟨hma, by omega⟩, Set.mem_univ _, show k ≤ (n-a).toNat by omega⟩

end Stable
