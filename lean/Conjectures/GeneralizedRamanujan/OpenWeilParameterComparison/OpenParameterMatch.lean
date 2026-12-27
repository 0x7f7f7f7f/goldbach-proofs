import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.WeilParameterOrbit
import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromyOrbit
import Conjectures.GeneralizedRamanujan.WeilBoundTransfer.PositiveBlock

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {G : Subgroup (Module.End ℂ V)ˣ}

/-- C3, line 336. Both parameters may be chosen independently over the open
monodromy orbits. The conjugator is required to lie in the designated subgroup,
even when the common Weil image lies only in the ambient extension. -/
theorem openParameterMatch (J : Subgroup (Module.End ℂ V)ˣ) (hj : J ≤ G)
    (hc : RelativelyClosed J) (hnorm : ∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J)
    (L : Submodule ℂ (Module.End ℂ V)) (ht : ∀ x ∈ L, Tangent J x)
    (r : W →* G) (z : W →* ℂˣ)
    (N M : monodromySpace L (G.subtype.comp r) (z^2))
    (hn : OpenMonodromy J L (G.subtype.comp r) (z^2) N)
    (hm : OpenMonodromy J L (G.subtype.comp r) (z^2) M)
    (φ ψ : W × SL →* G) (hp : RealizesWD r z N.val φ) (hq : RealizesWD r z M.val ψ) :
    ∃ u : G, u.val ∈ J ∧ (∀ a, u*r a*u⁻¹ = r a) ∧ conjMap u.val N.val = M.val ∧
      ∀ a, u * φ a * u⁻¹ = ψ a := by
  obtain ⟨v,hv,hr,he⟩ := simultaneousMonodromy hn hm
  let w : G := ⟨v,hj hv⟩
  apply wdConjugate J hj hc hnorm r r z M.val N.val (ht _ M.property.1) ψ φ hq hp w hv
  · intro a
    have hh : w*r a = r a*w := Subtype.ext (hr a).eq
    rw [hh,mul_assoc,mul_inv_cancel,mul_one]
  · change v.val * N.val * (v⁻¹).val = M.val
    rw [he,mul_assoc,Units.mul_inv,mul_one]

theorem transferWeilCompact {H : Type} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] (j : G →* H) (φ ψ : W × SL →* G)
    (u : G) (hu : ∀ a, u * φ a * u⁻¹ = ψ a)
    (hk : IsCompact (closure (Set.range fun w : W => j (φ (w,1))))) :
    IsCompact (closure (Set.range fun w : W => j (ψ (w,1)))) ∧ ¬ PositiveBlock (j.comp ψ) := by
  suffices hh : IsCompact (closure (Set.range fun w : W => j (ψ (w,1)))) from
    ⟨hh,noPositiveBlock (φ := j.comp ψ) hh⟩
  let c : H → H := fun x => j u * x * (j u)⁻¹
  have hc : Continuous c := (continuous_id.const_mul (j u)).mul_const (j u)⁻¹
  have hi := hk.image hc
  refine hi.of_isClosed_subset isClosed_closure (closure_minimal ?_ hi.isClosed)
  rintro _ ⟨w,rfl⟩
  refine ⟨j (φ (w,1)), subset_closure (Set.mem_range_self w),?_⟩
  simpa only [c,map_mul,map_inv] using congrArg j (hu (w,1))

end
end ResearchSupport.Defs.Ramanujan.Integration
