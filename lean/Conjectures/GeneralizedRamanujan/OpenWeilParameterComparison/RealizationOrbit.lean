import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.TripleOrbit

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem rootIntertwine (u : (Module.End ℂ V)ˣ) (x y : Module.End ℂ V)
    (n m : ℕ) (hx : x^n = 0) (hy : y^m = 0) (h : conjMap u y = x) (t : ℂ) :
    u.val * truncated m y t = truncated n x t * u.val := by
  have hc : SemiconjBy u.val y x := by
    rw [← h,conj_apply]
    change u.val * y = u.val * y * (u⁻¹).val * u.val
    rw [mul_assoc _ (u⁻¹).val,Units.inv_mul,mul_one]
  have hx' : x^m = 0 := by
    apply u.mul_left_inj.mp
    rw [← (hc.pow_right m).eq,hy,mul_zero,zero_mul]
  have eq : truncated n x t = truncated m x t :=
    (expTruncated x n hx t).symm.trans (expTruncated x m hx' t)
  rw [eq]
  unfold truncated
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,smul_mul_assoc,(hc.pow_right i).eq]

variable {W : Type} [Group W] {G : Subgroup (Module.End ℂ V)ˣ}

def wdValue (ψ : W × SL →* G) : W × SL →* Module.End ℂ V :=
  (Units.coeHom _).comp (G.subtype.comp ψ)

structure TripleRealization (J G : Subgroup (Module.End ℂ V)ˣ) (r : W →* G)
    (z : W →* ℂˣ) (e : Module.End ℂ V) (ψ : W × SL →* G) where
  h : Module.End ℂ V
  f : Module.End ℂ V
  n : ℕ
  tangent : Tangent J h
  ef : e*f-f*e = h
  he : h*e-e*h = (2 : ℂ) • e
  hf : h*f-f*h = (-2 : ℂ) • f
  fixed : ∀ a, Commute h (r a).val.val
  diagonalValue : ∀ a, ψ (a,diagonal (z a)) = r a
  nilE : e^n = 0
  nilF : f^n = 0
  up : ∀ t, wdValue ψ (1,upper t) = truncated n e t
  low : ∀ t, wdValue ψ (1,lower t) = truncated n f t

theorem realizationOrbit [Module.Finite ℂ V] (J : Subgroup (Module.End ℂ V)ˣ) (hj : J ≤ G) (hc : RelativelyClosed J)
    (r : W →* G) (z : W →* ℂˣ) (e : Module.End ℂ V) (ψ φ : W × SL →* G)
    (p : TripleRealization J G r z e ψ) (q : TripleRealization J G r z e φ) :
    ∃ u : G, u.val ∈ J ∧ (∀ a, Commute u (r a)) ∧ conjMap u.val e = e ∧
      ∀ a, u * φ a * u⁻¹ = ψ a := by
  obtain ⟨u,hu,hr,he,_,hf⟩ := tripleOrbit J hc p.h e p.f q.h q.f p.tangent q.tangent
    p.ef p.he p.hf q.ef q.he q.hf (Set.range fun a => (r a).val.val)
    (by rintro _ ⟨a,rfl⟩; exact ⟨p.fixed a,q.fixed a⟩)
  let v : G := ⟨u,hj hu⟩
  have comm (a : W) : Commute v (r a) :=
    Subtype.ext (Units.ext (hr _ ⟨a,rfl⟩).eq)
  have sl (s : SL) : v * φ (1,s) = ψ (1,s) * v := by
    have hs : s ∈ Submonoid.closure (Set.range roots) := by rw [generate]; trivial
    induction hs using Submonoid.closure_induction with
    | mem g hg =>
      obtain ⟨⟨b,t⟩,rfl⟩ := hg
      apply Subtype.ext
      apply Units.ext
      change u.val * wdValue φ (1,roots (b,t)) = wdValue ψ (1,roots (b,t)) * u.val
      cases b
      · change u.val * wdValue φ (1,lower t) = wdValue ψ (1,lower t) * u.val
        rw [q.low,p.low]
        exact rootIntertwine u _ _ _ _ p.nilF q.nilF hf t
      · change u.val * wdValue φ (1,upper t) = wdValue ψ (1,upper t) * u.val
        rw [q.up,p.up]
        exact rootIntertwine u _ _ _ _ p.nilE q.nilE he t
    | one => change v * φ 1 = ψ 1 * v; simp
    | mul a b _ _ ha hb =>
      rw [show ((1 : W),a*b) = (1,a)*(1,b) by simp,map_mul,map_mul,← mul_assoc,ha,
        mul_assoc,hb,mul_assoc]
  refine ⟨v,hu,comm,he,?_⟩
  rintro ⟨w,s⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [show (w,s) = (w,diagonal (z w)) * (1,(diagonal (z w))⁻¹*s) by simp,
    map_mul,map_mul,q.diagonalValue,p.diagonalValue,← mul_assoc,(comm w).eq,mul_assoc,sl,mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.Integration
