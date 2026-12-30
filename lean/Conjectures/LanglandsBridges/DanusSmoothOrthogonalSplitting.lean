import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusSmoothOrthogonalSplitting : (by
  classical
  exact
    ∀ (G V I : Type) [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (ρ : Representation ℂ G V) (K : I → Subgroup G)
      (F : I → Submodule ℂ V) [∀ i, FiniteDimensional ℂ (F i)],
      (∀ g x y, inner ℂ (ρ g x) (ρ g y) = inner ℂ x y) →
      (∀ i v, v ∈ F i ↔ ∀ g ∈ K i, ρ g v = v) →
      (∀ v, ∃ i, v ∈ F i) →
      (∀ i v, ∃ w ∈ F i,
        w ∈ Submodule.span ℂ (Set.range fun g : ↥(K i) => ρ g.val v) ∧
        ∀ x ∈ F i, inner ℂ w x = inner ℂ v x) →
      ∀ U : Submodule ℂ V, (∀ g v, v ∈ U → ρ g v ∈ U) →
        IsCompl U Uᗮ ∧ (∀ g v, v ∈ Uᗮ → ρ g v ∈ Uᗮ) ∧
        ∃ p : Module.End ℂ V, LinearMap.range p = U ∧ LinearMap.ker p = Uᗮ ∧
          p * p = p ∧ ∀ g, Commute p (ρ g)) := by
  classical
  intro G V I _ _ _ ρ K F _ hu _ hall hav U hi
  have inv (g : G) (v) (hv : v ∈ Uᗮ) : ρ g v ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro w hw
    have h := hu g (ρ g⁻¹ w) v
    rw [← mul_apply_eq_comp, ← map_mul,mul_inv_cancel,map_one] at h
    exact h.trans (hv _ (hi _ _ hw))
  have hc : IsCompl U Uᗮ := by
    refine ⟨U.orthogonal_disjoint, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
    intro v _
    obtain ⟨i,hv⟩ := hall v
    let H := U ⊓ F i
    letI : FiniteDimensional ℂ H := Submodule.finiteDimensional_of_le (show H ≤ F i from inf_le_right)
    have hc : IsCompl H Hᗮ := Submodule.isCompl_orthogonal_of_hasOrthogonalProjection
    obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
      (show v ∈ H ⊔ Hᗮ by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    have hf : b ∈ F i := by rw [show b = v - a by rw [← e]; abel]; exact (F i).sub_mem hv ha.2
    refine Submodule.mem_sup.mpr ⟨a,ha.1,b,?_,e⟩
    rw [Submodule.mem_orthogonal] at hb ⊢
    intro x hx
    obtain ⟨w,hw,hs,he⟩ := hav i x
    have hw' : w ∈ U := (Submodule.span_le.mpr (by
      rintro _ ⟨g,rfl⟩
      exact hi _ _ hx) : Submodule.span ℂ (Set.range fun g : ↥(K i) => ρ g.val x) ≤ U) hs
    exact (he b hf).symm.trans (hb w ⟨hw',hw⟩)
  let p := U.projection Uᗮ hc
  have left {x} (h : x ∈ U) : p x = x := Submodule.projection_apply_left hc ⟨x,h⟩
  have right {x} (h : x ∈ Uᗮ) : p x = 0 := Submodule.projection_apply_right hc ⟨x,h⟩
  have hr : LinearMap.range p = U := Submodule.range_projection hc
  refine ⟨hc,inv,p,hr,Submodule.ker_projection hc,?_,?_⟩
  · apply LinearMap.ext; intro x
    exact left (show p x ∈ U by rw [← hr]; exact ⟨x,rfl⟩)
  intro g
  apply LinearMap.ext
  intro v
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp
    (show v ∈ U ⊔ Uᗮ by rw [hc.sup_eq_top]; exact Submodule.mem_top)
  change p (ρ g v) = ρ g (p v)
  rw [← e,map_add,map_add,left (hi _ _ ha),right (inv _ _ hb),map_add,left ha,right hb]
  simp
