import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Coords

noncomputable section
open scoped Classical
namespace ACG

variable {A K V : Type}

section

variable [Field K] [AddCommGroup V] [Module K V] (B : Module.Basis A K V) {n : ℕ}

theorem basis_ext {f g : W K V n}
    (h : ∀ u : Fin n → A, f (B ∘ u) = g (B ∘ u)) : f = g :=
  Module.Basis.ext_multilinear (ιM := fun _ : Fin n => A) (fun _ => B) h

private def repMap (n : ℕ) : W K V n →ₗ[K] (List A → K) :=
  LinearMap.pi (Function.extend List.ofFn (fun u : Fin n → A => word K V n (B ∘ u)) 0)

private theorem repMap_rep (f : W K V n) : Rep B f (repMap B n f) := by
  constructor
  · intro w hw
    by_contra hn
    have h : ¬∃ u : Fin n → A, List.ofFn u = w := by
      rintro ⟨u, rfl⟩
      exact hn List.length_ofFn
    apply hw
    rw [repMap, LinearMap.pi_apply, Function.extend_apply' _ _ _ h]
    rfl
  · intro u
    rw [repMap, LinearMap.pi_apply, List.ofFn_injective.extend_apply]
    rfl

private theorem repMap_injective (n : ℕ) : Function.Injective (repMap B n) := by
  intro f g h
  apply basis_ext B
  intro u
  rw [← (repMap_rep B f).2 u, ← (repMap_rep B g).2 u, h]

end

variable [Fintype A] [DecidableEq A] [Field K] [AddCommGroup V] [Module K V]
  (B : Module.Basis A K V)

theorem basis_lift {n : ℕ} (g : (Fin n → A) → K) :
    ∃ f : W K V n, ∀ u : Fin n → A, f (B ∘ u) = g u := by
  refine ⟨∑ u : Fin n → A, (MultilinearMap.mkPiRing K (Fin n) (g u)).compLinearMap
    (fun i => B.coord (u i)), ?_⟩
  intro u
  rw [sum_apply, Finset.sum_eq_single u]
  · simp [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
      Module.Basis.coord_apply]
  · intro v _ hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    rw [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
      Finset.prod_eq_zero (Finset.mem_univ i), zero_smul]
    simp only [Function.comp_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Ne.symm hi, ↓reduceIte]
  · simp

theorem rep_equiv (n : ℕ) :
    ∃ L : W K V n →ₗ[K] (List A → K), (∀ f, Rep B f (L f)) ∧ Function.Injective L ∧
      ∀ g, deg n g → ∃ f, L f = g := by
  refine ⟨repMap B n, repMap_rep B, repMap_injective B n, ?_⟩
  intro g hg
  obtain ⟨f, hf⟩ := basis_lift B (fun u : Fin n → A => g (List.ofFn u))
  refine ⟨f, ?_⟩
  funext w
  by_cases hw : w.length = n
  · subst n
    simpa only [List.ofFn_get] using ((repMap_rep B f).2 w.get).trans (hf w.get)
  · exact (not_ne_iff.mp (mt ((repMap_rep B f).1 w) hw)).trans
      (not_ne_iff.mp (mt (hg w) hw)).symm

end ACG
