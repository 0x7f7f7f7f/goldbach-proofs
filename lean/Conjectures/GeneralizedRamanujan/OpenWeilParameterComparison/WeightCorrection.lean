import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.WeightProduct
import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.MatrixAdjoint
import Conjectures.GeneralizedRamanujan.WeightSpanBracket
import Conjectures.GeneralizedRamanujan.WeightSpanCutoff
import Conjectures.GeneralizedRamanujan.InvariantWeightSlice

namespace ResearchSupport.Defs.Ramanujan.Integration
open Conjectures.GeneralizedRamanujan
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A]

def weightOp (h : A) : Module.End ℂ A := LinearMap.mulLeft ℂ h - LinearMap.mulRight ℂ h

theorem layerBound [Module.Finite ℂ A] (h : A) : ∃ n : ℕ, ∀ m ≥ n, layer h m = ⊥ :=
  WeightSpanCutoff A (weightOp h)

theorem layerError (h b x u : A) (m : ℕ) (hm : 1 ≤ m)
    (hx : h*x-x*h = (m : ℂ) • x) (hb : b ∈ layer h m) (hr : b-x ∈ layer h (m+1))
    (hu : u - (1 + (m : ℂ)⁻¹ • x) ∈ layer h (2*m)) :
    u*(h+b)-h*u ∈ layer h (m+1) := by
  let a := (m : ℂ)⁻¹ • x
  have ha : a ∈ layer h m := Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,le_rfl,hx⟩)
  have he : h*a-a*h = x := by
    unfold a
    rw [mul_smul_comm,smul_mul_assoc,← smul_sub,hx,inv_smul_smul₀]
    exact_mod_cast (show m ≠ 0 by omega)
  have hd : u-1 ∈ layer h m := by
    rw [show u-1 = u-(1+a)+a by abel]
    exact Submodule.add_mem _ (layerMono h (by omega : m ≤ 2*m) hu) ha
  have ht : h ∈ layer h 0 := Submodule.subset_span ⟨0,le_rfl,by simp⟩
  have hc : (u-(1+a))*h-h*(u-(1+a)) ∈ layer h (2*m+0) :=
    WeightSpanBracket A h (2*m) 0 _ _ hu ht
  have id : u*(h+b)-h*u = b-x + ((u-(1+a))*h-h*(u-(1+a))) + (u-1)*b := by
    rw [← he]
    noncomm_ring
  rw [id]
  exact Submodule.add_mem _ (Submodule.add_mem _ hr
    (layerMono h (by omega : m+1 ≤ 2*m+0) hc))
    (layerMono h (by omega : m+1 ≤ m+m) (layerMul h hd hb))

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem layerCorrection (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (h b : Module.End ℂ V) (S : Submodule ℂ (Module.End ℂ V))
    (hs : ∀ x ∈ S, h*x-x*h ∈ S) (ht : ∀ x ∈ S, Tangent G x)
    (m : ℕ) (hm : 1 ≤ m) (hsb : b ∈ S) (hb : b ∈ layer h m) :
    ∃ u ∈ G, (∀ z : Module.End ℂ V, (∀ x ∈ S, Commute x z) → Commute u.val z) ∧
      conjMap u (h+b)-h ∈ layer h (m+1) := by
  obtain ⟨x,hxs,hx,hr⟩ := InvariantWeightSlice _ (weightOp h) S hs m b hsb hb
  change h*x-x*h = (m : ℂ) • x at hx
  obtain ⟨k,hk⟩ := layerBound h
  let n := k+2
  have hn : 2 ≤ n := by unfold n; omega
  have hn' : n ≤ n*m := by simpa using Nat.mul_le_mul_left n hm
  have hz := layerPowers h x m hx n
  rw [hk _ (by unfold n at *; omega),Submodule.mem_bot] at hz
  let t := (m : ℂ)⁻¹
  obtain ⟨u,hu,he,hi⟩ := tangentUnit G hc x (ht x hxs) n hz t
  refine ⟨u,hu,?_,?_⟩
  · intro z hz'
    rw [he]
    change truncated n x t * z = z * truncated n x t
    unfold truncated
    rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,mul_smul_comm,((hz' x hxs).pow_left i).eq]
  · have hi0 : (u⁻¹).val ∈ layer h 0 := by
      rw [hi]
      exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
        (layerMono h (Nat.zero_le _) (layerPowers h x m hx i)))
    have hh := layerError h b x u.val m hm hx hb hr (he.symm ▸ layerTaylor h x m hx n hn t)
    have hh' := layerMul h hh hi0
    rw [sub_mul,mul_assoc h,Units.mul_inv,mul_one,Nat.add_zero] at hh'
    exact hh'

end
end ResearchSupport.Defs.Ramanujan.Integration
