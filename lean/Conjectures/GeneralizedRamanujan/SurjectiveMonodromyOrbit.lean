import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.Core
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.Rel
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.SmoExp

open ResearchSupport.Defs.Ramanujan
open ResearchSupport.Defs.Ramanujan.Integration
open NormedSpace
open scoped Matrix.Norms.Operator
set_option maxHeartbeats 400000 in
theorem Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), (∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X → (∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r w).val X = (D.half w : ℂ)^2 • X) → ∃ Y : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J Y ∧ (∀ w, Commute (P.r w).val.val Y) ∧ Y*P.N-P.N*Y = X) → ∃ q : ResearchSupport.Defs.Ramanujan.MatrixPolynomial (Module.End ℂ V), ResearchSupport.Defs.Ramanujan.atMatrix q P.N ≠ 0 ∧ ∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X → (∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r w).val X = (D.half w : ℂ)^2 • X) → ResearchSupport.Defs.Ramanujan.atMatrix q X ≠ 0 → ∃ g ∈ B.J, (∀ w, Commute g (P.r w).val) ∧ g.val*P.N = X*g.val) := by
  classical
  intro W V _ _ _ _ _ D B P h
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V)
  letI : NormedRing (Module.End ℂ V) := NormedRing.induced _ _ e e.injective
  letI : NormedAlgebra ℂ (Module.End ℂ V) := NormedAlgebra.induced ℂ _ _ e
  obtain ⟨L,hl⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (Module.End ℂ V) B.J
  have hL (x) : x ∈ L ↔ Tangent B.J x := hl x
  let r := fun w : W => (P.r w).val
  let a := fun w : W => (D.half w : ℂ)^2
  let S : Submodule ℂ (Module.End ℂ V) :=
    { carrier := {x | x ∈ L ∧ ∀ w, conjMap (r w) x = a w • x}
      zero_mem' := ⟨L.zero_mem, by simp⟩, add_mem' := by
        rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
        exact ⟨L.add_mem hx hy,fun w => by rw [map_add,ex w,ey w,smul_add]⟩
      smul_mem' := by
        rintro c x ⟨hx,ex⟩
        exact ⟨L.smul_mem c hx,fun w => by rw [map_smul,ex w,smul_comm]⟩ }
  let T : Submodule ℂ (Module.End ℂ V) :=
    { carrier := {y | y ∈ L ∧ ∀ w, Commute (r w).val y}
      zero_mem' := ⟨L.zero_mem, fun _ => Commute.zero_right _⟩, add_mem' := by
        rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
        exact ⟨L.add_mem hx hy,fun w => (ex w).add_right (ey w)⟩
      smul_mem' := by
        rintro c x ⟨hx,ex⟩
        exact ⟨L.smul_mem c hx,fun w => (ex w).smul_right c⟩ }
  let n : S := ⟨P.N,(hL _).mpr P.tangent,P.covariance⟩
  let R := fun z : Module.End ℂ V =>
    ∃ g ∈ B.J, (∀ w, Commute g (r w)) ∧ g.val * P.N = z * g.val
  have hr : R n.val := ⟨1,B.J.one_mem,fun _ => Commute.one_left _,by simp [n]⟩
  have hs (x : S) : ∃ y ∈ T, y * n.val - n.val * y = x.val := by
    obtain ⟨y,hy,hc,he⟩ := h x.val ((hL _).mp x.property.1) x.property.2
    exact ⟨y,⟨(hL _).mpr hy,hc⟩,he⟩
  have hact (y : Module.End ℂ V) (hy : y ∈ T) (x : S) :
      exp y * x.val * exp (-y) ∈ S ∧ (R (exp y * x.val * exp (-y)) ↔ R x.val) := by
    obtain ⟨u,hu,eu,ei,ec⟩ := smoExp B.J y B.closed ((hL _).mp hy.1)
    have hcr (w) : Commute u (r w) := ec _ (hy.2 w)
    rw [← eu,← ei]
    change conjMap u x.val ∈ S ∧ (R (conjMap u x.val) ↔ R x.val)
    refine ⟨⟨(hL _).mpr ?_,?_⟩,smoRel B.J r P.N x.val _ u hu hcr ?_⟩
    · exact Conjectures.GeneralizedRamanujan.TangentConjugation _ B.J u
        (fun v hv => B.J.mul_mem (B.J.mul_mem hu hv) (B.J.inv_mem hu))
        x.val ((hL _).mp x.property.1)
    · intro w
      have hx : conjMap (r w) x.val = a w • x.val := x.property.2 w
      rw [Integration.conj_mul,← (hcr w).eq,← Integration.conj_mul,hx,map_smul]
    · simp [conj_apply,mul_assoc]
  obtain ⟨q,hq,hz⟩ := smoCore S T n R hr hs hact restrictLine
  exact ⟨q,hq,fun x hx hc => hz ⟨x,(hL _).mpr hx,hc⟩⟩
