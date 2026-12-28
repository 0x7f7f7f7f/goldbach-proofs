import Mathlib

namespace IsoDesc

theorem conn : (∀ (G H:Type) [Group G] [TopologicalSpace G] [ConnectedSpace G]
 [Group H] [TopologicalSpace H] [ConnectedSpace H] (q:G →* H)
 (ρ:G →* Equiv.Perm q.ker),
 (∀ h:H,Continuous (fun x => h*x)) → IsOpen (q.range:Set H) →
 (∀ g k,((ρ g k):G)=g*k.val*g⁻¹) →
 (∀ k:q.ker,Continuous (fun g => ρ g k)) →
 DiscreteTopology q.ker → Function.Surjective q ∧ q.ker≤Subgroup.center G) := by
  intro G H _ _ _ _ _ _ q ρ hmul hopen hact hcont hdisc
  constructor
  · have hc : IsClosed (q.range : Set H) := by
      refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr ?_)
      intro x hx
      refine ⟨(fun y => x⁻¹ * y) ⁻¹' (q.range : Set H), ?_, hopen.preimage (hmul x⁻¹), ?_⟩
      · intro y hy hy'
        change x⁻¹ * y ∈ q.range at hy
        apply hx
        simpa using q.range.mul_mem hy' (q.range.inv_mem hy)
      · change x⁻¹ * x ∈ q.range
        rw [inv_mul_cancel]
        exact q.range.one_mem
    have he : (q.range : Set H) = Set.univ :=
      IsClopen.eq_univ ⟨hc, hopen⟩ ⟨1, q.range.one_mem⟩
    intro x
    have hx : x ∈ (q.range : Set H) := he.symm ▸ Set.mem_univ x
    exact hx
  · intro k hk
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    let z : q.ker := ⟨k, hk⟩
    have hz : ρ g z = ρ 1 z := (hcont z).isConst_of_preconnectedSpace g 1
    apply mul_inv_eq_iff_eq_mul.mp
    change g * z.val * g⁻¹ = z.val
    rw [← hact, hz, hact]
    simp

end IsoDesc
