import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.RecoverTriple
import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.ConcreteWeilLift
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {G : Subgroup (Module.End ℂ V)ˣ}

def RealizesWD (r : W →* G) (z : W →* ℂˣ) (e : Module.End ℂ V) (ψ : W × SL →* G) :=
  (∀ a, ψ (a,diagonal (z a)) = r a) ∧ ∃ n : ℕ, 2 ≤ n ∧ e^n = 0 ∧
    ∀ t, wdValue ψ (1,upper t) = truncated n e t

theorem wdUnique (J : Subgroup (Module.End ℂ V)ˣ) (hj : J ≤ G) (hc : RelativelyClosed J)
    (hnorm : ∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J) (r : W →* G) (z : W →* ℂˣ)
    (e : Module.End ℂ V) (ht : Tangent J e) (ψ φ : W × SL →* G)
    (hp : RealizesWD r z e ψ) (hq : RealizesWD r z e φ) :
    ∃ u : G, u.val ∈ J ∧ (∀ a, Commute u (r a)) ∧ conjMap u.val e = e ∧
      ∀ a, u * φ a * u⁻¹ = ψ a := by
  obtain ⟨hd,n,hn,he,hu⟩ := hp
  obtain ⟨hd',m,hm,he',hu'⟩ := hq
  obtain ⟨p⟩ := recoverTriple J hnorm r z ψ hd e ht n hn he hu
  obtain ⟨q⟩ := recoverTriple J hnorm r z φ hd' e ht m hm he' hu'
  exact realizationOrbit J hj hc r z e ψ φ p q

theorem wdConjugate (J : Subgroup (Module.End ℂ V)ˣ) (hj : J ≤ G) (hc : RelativelyClosed J)
    (hnorm : ∀ u ∈ G, ∀ g ∈ J, u*g*u⁻¹ ∈ J) (r s : W →* G) (z : W →* ℂˣ)
    (e f : Module.End ℂ V) (ht : Tangent J e) (ψ φ : W × SL →* G)
    (hp : RealizesWD r z e ψ) (hq : RealizesWD s z f φ)
    (v : G) (vj : v.val ∈ J) (hr : ∀ a, v*s a*v⁻¹ = r a) (hv : conjMap v.val f = e) :
    ∃ u : G, u.val ∈ J ∧ (∀ a, u*s a*u⁻¹ = r a) ∧ conjMap u.val f = e ∧
      ∀ a, u * φ a * u⁻¹ = ψ a := by
  let χ := (MulAut.conj v).toMonoidHom.comp φ
  have hx : RealizesWD r z e χ := by
    obtain ⟨hd,n,hn,hf,hu⟩ := hq
    have sc : SemiconjBy v.val.val f e := by
      change v.val.val * f = e * v.val.val
      rw [← hv,conj_apply,mul_assoc _ (v.val⁻¹).val,Units.inv_mul,mul_one]
    have he : e^n = 0 := by
      apply v.val.mul_left_inj.mp
      rw [← (sc.pow_right n).eq,hf,mul_zero,zero_mul]
    refine ⟨fun a => ?_,n,hn,he,fun t => ?_⟩
    · change v * φ _ * v⁻¹ = _
      rw [hd,hr]
    · change v.val.val * wdValue φ (1,upper t) * (v.val⁻¹).val = _
      rw [hu,rootIntertwine v.val e f n n he hf hv t,mul_assoc,Units.mul_inv,mul_one]
  obtain ⟨a,aj,ha,he,h⟩ := wdUnique J hj hc hnorm r z e ht ψ χ hp hx
  refine ⟨a*v,J.mul_mem aj vj,fun b => ?_,?_,fun b => ?_⟩
  · rw [show a*v*s b*(a*v)⁻¹ = a*(v*s b*v⁻¹)*a⁻¹ by group,hr,(ha b).eq]
    group
  · change conjMap (a.val*v.val) f = _
    rw [← conj_mul,hv,he]
  · rw [show a*v*φ b*(a*v)⁻¹ = a*(v*φ b*v⁻¹)*a⁻¹ by group]
    exact h b

end
end ResearchSupport.Defs.Ramanujan.Integration
