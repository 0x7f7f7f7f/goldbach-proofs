import Mathlib
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section

variable {W B : Type} [Group W] [Group B]

/-- The finite quotient used in averaging can be taken to be the actual
image of the inertia subgroup. -/
def inertiaImage (r : W →* B) (U : Subgroup W) : Subgroup B := (r.comp U.subtype).range

theorem conjImage (r : W →* B) (U : Subgroup W) [U.Normal] (w : W)
    (b : inertiaImage r U) : r w * b.val * (r w)⁻¹ ∈ inertiaImage r U := by
  obtain ⟨u,h⟩ := b.property
  refine ⟨⟨w * u.val * w⁻¹,Subgroup.Normal.conj_mem u.val u.property w⟩,?_⟩
  change r u.val = b.val at h
  change r (w * u.val * w⁻¹) = _
  rw [map_mul,map_mul,map_inv,h]

def inertiaPerm (r : W →* B) (U : Subgroup W) [U.Normal] (w : W) :
    Equiv.Perm (inertiaImage r U) where
  toFun b := ⟨_,conjImage r U w b⟩
  invFun b := ⟨_,conjImage r U w⁻¹ b⟩
  left_inv b := by apply Subtype.ext; simp; group
  right_inv b := by apply Subtype.ext; simp; group

theorem inertiaLaw (r : W →* B) (U : Subgroup W) [U.Normal] (w : W)
    (b : inertiaImage r U) : r w * b.val = (inertiaPerm r U w b).val * r w := by
  change _ = (r w * b.val * (r w)⁻¹) * r w
  group

end
end ResearchSupport.Defs.Ramanujan.Integration
