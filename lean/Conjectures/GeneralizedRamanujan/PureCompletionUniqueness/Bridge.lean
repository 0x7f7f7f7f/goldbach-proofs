import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.PureZeroOrbitRank
import Conjectures.GeneralizedRamanujan.PureZeroTransport

open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.Integration
open Conjectures.GeneralizedRamanujan

theorem pureCompletionByOrbit (orbit : (by
      classical
      exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), (∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X → (∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r w).val X = (D.half w : ℂ)^2 • X) → ∃ Y : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J Y ∧ (∀ w, Commute (P.r w).val.val Y) ∧ Y*P.N-P.N*Y = X) → ∃ q : ResearchSupport.Defs.Ramanujan.MatrixPolynomial (Module.End ℂ V), ResearchSupport.Defs.Ramanujan.atMatrix q P.N ≠ 0 ∧ ∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X → (∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (P.r w).val X = (D.half w : ℂ)^2 • X) → ResearchSupport.Defs.Ramanujan.atMatrix q X ≠ 0 → ∃ g ∈ B.J, (∀ w, Commute g (P.r w).val) ∧ g.val*P.N = X*g.val)) : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B), ResearchSupport.Defs.Ramanujan.C3.PureZero P → ResearchSupport.Defs.Ramanujan.C3.PureZero Q → (∃ g : B.G, g.val ∈ B.J ∧ ∀ w, g * P.r w * g⁻¹ = Q.r w) → ResearchSupport.Defs.Ramanujan.C3.Matches P Q) := by
  classical
  rintro W V _ _ _ _ _ D B P Q hp hq ⟨g,hg,hr⟩
  let R : LocalWD D B := {
    Q with
    N := conjMap g.val P.N
    tangent := TangentConjugation _ B.J g.val (B.normal _ g.property) P.N P.tangent
    nilpotent := by
      have sc : SemiconjBy g.val.val P.N (conjMap g.val P.N) := by
        change g.val.val * P.N = _ * g.val.val
        rw [conj_apply, mul_assoc _ (g.val⁻¹).val, Units.inv_mul, mul_one]
      obtain ⟨n,hn⟩ := P.nilpotent
      refine ⟨n, g.val.mul_left_inj.mp ?_⟩
      rw [← (sc.pow_right n).eq, hn, mul_zero, zero_mul]
    covariance := by
      intro w
      rw [← hr w]
      change conjMap (g.val * (P.r w).val * g.val⁻¹) (conjMap g.val P.N) = _
      rw [Integration.conj_mul, mul_assoc _ g.val⁻¹, inv_mul_cancel, mul_one, ← Integration.conj_mul,
        P.covariance, map_smul] }
  have hR : PureZero R := (PureZeroTransport W V D B P R ⟨g,hg,hr,rfl⟩).mp hp
  obtain ⟨L,hL⟩ := TangentLinearSpace _ B.J
  let ρ := B.G.subtype.comp Q.r
  let ν := D.half ^ 2
  let U := monodromySpace L ρ ν
  have hA : R.N ∈ U := ⟨(hL _).mpr R.tangent, R.covariance⟩
  have hC : Q.N ∈ U := ⟨(hL _).mpr Q.tangent, Q.covariance⟩
  have h1 : OpenMonodromy B.J L ρ ν ⟨R.N,hA⟩ := by
    obtain ⟨p,hn,h⟩ := orbit W V D B R (PureZeroOrbitRank W V D B R hR)
    exact ⟨p,hn,fun X => h X.val ((hL _).mp X.property.1) X.property.2⟩
  have h2 : OpenMonodromy B.J L ρ ν ⟨Q.N,hC⟩ := by
    obtain ⟨p,hn,h⟩ := orbit W V D B Q (PureZeroOrbitRank W V D B Q hq)
    exact ⟨p,hn,fun X => h X.val ((hL _).mp X.property.1) X.property.2⟩
  obtain ⟨u,hu,hc,he⟩ := simultaneousMonodromy h1 h2
  let a : B.G := ⟨u, B.sub hu⟩
  refine ⟨a * g, B.J.mul_mem hu hg, fun w => ?_, ?_⟩
  · have ha : a * Q.r w = Q.r w * a := Subtype.ext (hc w).eq
    rw [mul_inv_rev, mul_assoc a g, ← mul_assoc _ g⁻¹, mul_assoc a, hr w,
      ha, mul_assoc, mul_inv_cancel, mul_one]
  · change conjMap (u * g.val) P.N = Q.N
    rw [← Integration.conj_mul]
    change u.val * R.N * (u⁻¹).val = Q.N
    change u.val * R.N = Q.N * u.val at he
    rw [he, mul_assoc, Units.mul_inv, mul_one]
