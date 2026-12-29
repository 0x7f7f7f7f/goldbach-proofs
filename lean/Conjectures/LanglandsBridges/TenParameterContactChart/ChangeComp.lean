import Conjectures.LanglandsBridges.TenParameterContactChart.Basic
import Conjectures.LanglandsBridges.TenParameterContactChart.WeightedBind

noncomputable section
open scoped Classical
open MvPolynomial
namespace TC.Change

variable {R : Type} [CommRing R]

-- The two weight functions may differ when the variables have been relabeled.
def Preserves (wt wt' : I → ℕ) (f : I → A R) : Prop :=
  (∀ i, Hom wt (f i) 0 (wt' i)) ∧
    ∀ i : Fin 128, ∀ j : Fin 57, Sum.inr j ∉ (f (.inl i)).vars

variable {wt wt' wt'' : I → ℕ} {f g : I → A R}

theorem Preserves.of_weight (hf : weight wt f) : Preserves wt wt f := by
  constructor
  · intro i m hm
    simpa only [Nat.add_zero, Nat.mul_comm] using hf.1 i m hm
  · intro i j hj
    obtain ⟨m, hm, h⟩ := (mem_vars_iff_mem_support _).mp hj
    exact Finsupp.mem_support_iff.mp h (hf.2 i m hm j)

theorem Preserves.weight (hf : Preserves wt wt f) : weight wt f := by
  constructor
  · intro i m hm
    simpa only [Nat.add_zero, Nat.mul_comm] using hf.1 i m hm
  · intro i m hm j
    exact Finsupp.notMem_support_iff.mp fun h =>
      hf.2 i j ((mem_vars_iff_mem_support _).mpr ⟨m, hm, h⟩)

theorem Preserves.of_inl (hf : ∀ i, Hom wt (f i) 0 (wt' i))
    (τ : Fin 128 → Fin 128) (hd : ∀ i, f (.inl i) = X (.inl (τ i))) :
    Preserves wt wt' f := by
  refine ⟨hf, ?_⟩
  intro i j hj
  rw [hd] at hj
  obtain ⟨m, hm, h⟩ := (mem_vars_iff_mem_support _).mp hj
  rw [MvPolynomial.X] at hm
  obtain rfl := Finset.mem_singleton.mp (support_monomial_subset hm)
  simp at h

theorem Preserves.comp (hf : Preserves wt wt' f) (hg : Preserves wt' wt'' g) :
    Preserves wt wt'' (fun i => bind₁ f (g i)) := by
  constructor
  · exact fun i => (hg.1 i).bind_with wt f (fun j _ => hf.1 j)
  · intro i j hj
    obtain ⟨k, hk, h⟩ := mem_vars_bind₁ _ _ hj
    rcases k with k | k
    · exact hf.2 k j h
    · exact hg.2 i k hk

theorem weight_comp (wt : I → ℕ) (f g : I → A R) (hf : weight wt f) (hg : weight wt g) :
    weight wt (fun i => bind₁ f (g i)) :=
  ((Preserves.of_weight hf).comp (Preserves.of_weight hg)).weight

end TC.Change
