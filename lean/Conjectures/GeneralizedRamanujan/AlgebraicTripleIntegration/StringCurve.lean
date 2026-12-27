import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.DividedString
import Conjectures.GeneralizedRamanujan.StringCurveSpan
import Conjectures.GeneralizedRamanujan.SpanningActionDescent
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
namespace Integration
open scoped Matrix
abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev Plane := Fin 2 → ℂ

def upper (t : ℂ) : SL :=
  Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2)) (j := 1) zero_ne_one t
def lower (t : ℂ) : SL :=
  Matrix.SpecialLinearGroup.transvection (i := (1 : Fin 2)) (j := 0) one_ne_zero t

def roots : Bool × ℂ → SL := fun j => if j.1 then upper j.2 else lower j.2

theorem generate : Submonoid.closure (Set.range roots) = ⊤ := by
  apply top_unique
  intro g _
  apply Matrix.SL2.transvection_induction (fun x => x ∈ Submonoid.closure (Set.range roots)) _ _ g
  · intro i j h c
    apply Submonoid.subset_closure
    fin_cases i <;> fin_cases j
    · exact (h rfl).elim
    · exact ⟨(true,c),rfl⟩
    · exact ⟨(false,c),rfl⟩
    · exact (h rfl).elim
  · intro a b ha hb
    exact Submonoid.mul_mem _ ha hb

theorem upperAct (t : ℂ) (u : Plane) :
    (upper t • u) 0 = u 0 + t*u 1 ∧ (upper t • u) 1 = u 1 := by
  change (((upper t).val *ᵥ u) 0 = _) ∧ (((upper t).val *ᵥ u) 1 = _)
  simp [upper,Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two, Matrix.single_apply]

theorem lowerAct (t : ℂ) (u : Plane) :
    (lower t • u) 0 = u 0 ∧ (lower t • u) 1 = u 1 + t*u 0 := by
  change (((lower t).val *ᵥ u) 0 = _) ∧ (((lower t).val *ᵥ u) 1 = _)
  simp [lower,Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.mulVec,dotProduct,Fin.sum_univ_two, Matrix.single_apply,add_comm]

variable {V : Type} [AddCommGroup V] [Module ℂ V]
structure StringPoint (E H : Module.End ℂ V) (n : ℕ) where
  m : ℕ
  v : V
  bound : m < n
  primitive : E v = 0
  wt : H v = (m : ℂ) • v
  u : Plane

variable {E H : Module.End ℂ V} {n : ℕ}
instance : MulAction SL (StringPoint E H n) where
  smul g x := { x with u := g • x.u }
  one_smul x := by change { x with u := (1 : SL) • x.u } = x; rw [one_smul]
  mul_smul g h x := by
    change { x with u := (g*h) • x.u } = { x with u := g • h • x.u }
    rw [mul_smul]

def curve (F : Module.End ℂ V) (x : StringPoint E H n) : V :=
  ∑ i ∈ Finset.range (x.m+1), (x.u 0 ^ (x.m-i) * x.u 1 ^ i) • dividedString F x.v i

theorem curveSpan (E H F : Module.End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (n : ℕ) (hn : E ^ n = 0) :
    Submodule.span ℂ (Set.range (curve (E := E) (H := H) (n := n) F)) = ⊤ := by
  apply top_unique
  rw [← stringSpan E H F ef eh hf n hn]
  apply Submodule.span_le.mpr
  rintro _ ⟨m,v,k,hm,hv,hw,hk,rfl⟩
  let S := Submodule.span ℂ (Set.range (curve (E := E) (H := H) (n := n) F))
  have hs : Submodule.span ℂ (Set.image (dividedString F v) (Set.Iic m)) ≤ S := by
    rw [← Conjectures.GeneralizedRamanujan.StringCurveSpan V m (dividedString F v)]
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    apply Submodule.subset_span
    exact ⟨⟨m,v,hm,hv,hw,![1,t]⟩,by simp [curve]⟩
  have hh : dividedString F v k ∈ S := hs (Submodule.subset_span ⟨k,hk,rfl⟩)
  have hc : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h := S.smul_mem (k.factorial : ℂ) hh
  rwa [dividedString, smul_inv_smul₀ hc] at h

end Integration
end
end ResearchSupport.Defs.Ramanujan
