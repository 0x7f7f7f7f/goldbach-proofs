import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.GradedOrbit
import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.PrimitiveFiltration

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
local instance (priority := 100) tripleOrbitLieRing {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem tripleDifference (h e f h' f' : Module.End ℂ V)
    (ef : e*f-f*e = h) (he : h*e-e*h = (2 : ℂ) • e)
    (ef' : e*f'-f'*e = h') (he' : h'*e-e*h' = (2 : ℂ) • e) :
    h'-h ∈ layer h 1 := by
  let E := weightOp e
  let H := weightOp h
  let F := weightOp f
  have bracket (a b x : Module.End ℂ V) :
      weightOp a (weightOp b x) - weightOp b (weightOp a x) = weightOp (a*b-b*a) x := by
    change a*(b*x-x*b)-(b*x-x*b)*a-(b*(a*x-x*a)-(a*x-x*a)*b) =
      (a*b-b*a)*x-x*(a*b-b*a)
    noncomm_ring
  have h1 (x) : E (F x) = F (E x) + H x := by
    rw [add_comm,← sub_eq_iff_eq_add]
    simpa only [ef] using bracket e f x
  have h2 (x) : E (H x) = H (E x) - (2 : ℂ) • E x := by
    have hh := bracket h e x
    rw [he] at hh
    have eq : H (E x) - E (H x) = (2 : ℂ) • E x := by
      rw [hh]
      change ((2 : ℂ) • e)*x-x*((2 : ℂ) • e) = (2 : ℂ) • (e*x-x*e)
      rw [smul_mul_assoc,mul_smul_comm,smul_sub]
    rw [← eq]; abel
  have zero : E (h'-h) = 0 := by
    change e*(h'-h)-(h'-h)*e = 0
    rw [mul_sub,sub_mul,sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp he']
    abel
  have im : (E^1) (f'-f) = h'-h := by
    rw [pow_one,map_sub]
    exact congrArg₂ (· - ·) ef' ef
  have incl : primitiveSpan E H 1 ≤ layer h 1 :=
    Submodule.span_le.mpr (fun x hx => Submodule.subset_span hx.2)
  exact incl (primitiveFiltration E H F h1 h2 (rootNilpotent E H h2) 1 _ zero ⟨_,im⟩)

theorem tripleOrbit (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (h e f h' f' : Module.End ℂ V) (ht : Tangent G h) (ht' : Tangent G h')
    (ef : e*f-f*e = h) (he : h*e-e*h = (2 : ℂ) • e) (hf : h*f-f*h = (-2 : ℂ) • f)
    (ef' : e*f'-f'*e = h') (he' : h'*e-e*h' = (2 : ℂ) • e) (hf' : h'*f'-f'*h' = (-2 : ℂ) • f')
    (R : Set (Module.End ℂ V)) (hr : ∀ z ∈ R, Commute h z ∧ Commute h' z) :
    ∃ u ∈ G, (∀ z ∈ R, Commute u.val z) ∧ conjMap u e = e ∧
      conjMap u h' = h ∧ conjMap u f' = f := by
  have eq : ∀ z ∈ insert e R, ∃ c : ℂ, h*z-z*h = c • z ∧ h'*z-z*h' = c • z := by
    rintro z (rfl|hz)
    · exact ⟨2,he,he'⟩
    · exact ⟨0,by rw [(hr z hz).1.eq,sub_self,zero_smul],by rw [(hr z hz).2.eq,sub_self,zero_smul]⟩
  obtain ⟨u,hu,hz,hh⟩ := gradedOrbit G hc h h' _ ht ht' eq (tripleDifference h e f h' f' ef he ef' he')
  have fix : conjMap u e = e := by
    rw [conj_apply,(hz e (Set.mem_insert _ _)).eq,mul_assoc,Units.mul_inv,mul_one]
  refine ⟨u,hu,fun z hz' => hz z (Set.mem_insert_of_mem _ hz'),fix,hh,?_⟩
  have efx : ⁅e,conjMap u f'⁆ = h := by
    rw [← fix,← conj_bracket,show ⁅e,f'⁆ = h' from ef',hh]
  have hfx : ⁅h,conjMap u f'⁆ = (-2 : ℂ) • conjMap u f' := by
    rw [← hh,← conj_bracket,show ⁅h',f'⁆ = (-2 : ℂ) • f' from hf',map_smul]
  change ⁅h,f⁆ = (-2 : ℂ) • f at hf
  by_cases hn : h = 0
  · rw [hn,zero_lie,eq_comm,smul_eq_zero] at hf hfx
    exact (hfx.resolve_left (by norm_num)).trans (hf.resolve_left (by norm_num)).symm
  have tr : IsSl2Triple h e f := ⟨hn,ef,by simpa only [two_smul] using
    (show ⁅h,e⁆ = (2 : ℂ) • e from he),by simpa only [neg_smul,two_smul] using hf⟩
  exact (Conjectures.GeneralizedRamanujan.LoweringRigidity _ h e f tr).1 _
    ⟨hn,efx,tr.lie_h_e_nsmul,by simpa only [neg_smul,two_smul] using hfx⟩

end
end ResearchSupport.Defs.Ramanujan.Integration
