import Mathlib
import Conjectures.GeneralizedRamanujan.StandardQuotientMatching
import Conjectures.GeneralizedRamanujan.KummerInertiaNonzero
import Conjectures.GeneralizedRamanujan.WeilRestrictionUniqueness
section SourceCentralTangent
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

theorem tangent_linear_zero {N : Module.End ℂ V} (h : Tangent J N)
    (f : Module.Dual ℂ (Module.End ℂ V)) (hf : ∀ g ∈ J, f g.val = 0) : f N = 0 := by
  have he (x : Module.End ℂ V) : test (X f) x = f x := eval_X _
  have hv : Vanishes J (X f) := fun g hg => (he g.val).trans (hf g hg)
  have hd := h _ hv
  simp only [he,map_add,map_smul,smul_eq_mul] at hd
  have ha := (hasDerivAt_const (0 : ℂ) (f 1)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (f N))
  simpa using ha.unique hd

theorem tangent_commute {N : Module.End ℂ V} (h : Tangent J N)
    (z : (Module.End ℂ V)ˣ) (hz : ∀ g ∈ J, Commute z g) : conjMap z N = N := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  refine tangent_linear_zero h (l.comp (conjMap z - LinearMap.id)) ?_
  intro g hg
  have e : conjMap z g.val = g.val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mpr (hz g hg).eq)
  change l (conjMap z g.val - g.val) = 0
  rw [e,sub_self,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceCentralTangent
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

def CorrectedMatch : Prop :=
  ∃! P : LocalWD p.frame (localDual B p), WDRestriction s p t P ∧
    ∃ g : B.G, g.val ∈ B.J ∧
      (∀ w, g * (show B.G from P.r w) * g⁻¹ =
        z ^ (p.frame.degree w).toAdd * (show B.G from Q.r w)) ∧
      conjMap g.val P.N = Q.N

def degreeAction (ρ : p.weil →* B.G) (hc : ∀ a, Commute z a) : p.weil →* B.G where
  toFun w := z ^ (p.frame.degree w).toAdd * ρ w
  map_one' := by simp
  map_mul' w u := by
    rw [map_mul p.frame.degree,map_mul ρ,show (p.frame.degree w * p.frame.degree u).toAdd = (p.frame.degree w).toAdd + (p.frame.degree u).toAdd from rfl,zpow_add]
    rw [mul_assoc,← mul_assoc (z ^ (p.frame.degree u).toAdd),
      ((hc (ρ w)).zpow_left (p.frame.degree u).toAdd).eq,mul_assoc,mul_assoc]

theorem degree_inertia :
    (degreeAction p z Q.r hc).comp p.frame.degree.ker.subtype =
      (show p.weil →* B.G from Q.r).comp p.frame.degree.ker.subtype := by
  apply MonoidHom.ext
  intro a
  have e : (p.frame.degree a.val).toAdd = 0 := congrArg Multiplicative.toAdd a.property
  change z ^ (p.frame.degree a.val).toAdd * _ = _
  rw [e,zpow_zero,one_mul]
  rfl
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

def correctedWD (hz : z.val ∈ B.J) (hn : ∀ a : ℤ, conjMap (z.val ^ a) Q.N = Q.N)
    (g : B.G) (hg : g.val ∈ B.J)
    (hs : End.IsSemisimple (conjMap g.val (z.val * (Q.r p.geometricFrob).val).val)) :
    LocalWD p.frame (localDual B p) where
  r := rebaseWeil g (degreeAction p z Q.r hc)
  overAction w := by
    let _ := B.groupDelta
    change B.proj (g * (z ^ (p.frame.degree w).toAdd * (show B.G from Q.r w)) * g⁻¹) = _
    rw [map_mul,map_mul,map_inv,(B.kernel g).mpr hg,map_mul,
      (B.kernel _).mpr (B.J.zpow_mem hz _),one_mul,one_mul,inv_one,mul_one]
    exact Q.overAction w
  inertiaFinite := by
    apply rebase_finite
    unfold inertiaImage
    erw [degree_inertia p Q z hc]
    exact Q.inertiaFinite
  inertiaSmooth := by
    erw [rebase_kernel,degree_inertia p Q z hc]
    exact Q.inertiaSmooth
  frobeniusSemisimple := by
    change End.IsSemisimple (conjMap g.val
      ((z ^ (p.frame.degree p.frame.frob).toAdd).val * (Q.r p.frame.frob).val).val)
    rw [p.frame.degree_frob,zpow_one]
    exact hs
  N := conjMap g.val Q.N
  tangent := TangentConjugation _ B.J g.val (B.normal _ g.property) Q.N Q.tangent
  nilpotent := by
    obtain ⟨n,h⟩ := Q.nilpotent
    exact ⟨n,by rw [← conjugate_power,h,map_zero]⟩
  covariance w := by
    apply rebase_covariance g.val (z.val ^ (p.frame.degree w).toAdd * (Q.r w).val)
    rw [← Integration.conj_mul,Q.covariance,map_smul,hn]
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

theorem corrected_raw (h : CorrectedMatch s p t Q z) :
    TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N := by
  obtain ⟨P,⟨hw,g,hg,hr,hn⟩,_⟩ := h
  have hm : FullMatchAt s p t P := by
    refine ⟨P,hw,1,B.J.one_mem,by simp,?_⟩
    simp [conjMap]
  refine (twist_match_iff s p t P _ _ _ g⁻¹ (B.J.inv_mem hg) ?_ ?_).mp hm
  · intro w
    have e : g.val * (P.r w).val * g.val⁻¹ =
        z.val ^ (p.frame.degree w).toAdd * (Q.r w).val := congrArg Subtype.val (hr w)
    rw [← e]
    change g.val⁻¹ * (g.val * (P.r w).val * g.val⁻¹) * (g.val⁻¹)⁻¹ = _
    group
  · rw [← hn]
    exact conjugate_cancel _ _

theorem same_restriction [Module.Finite ℂ V] (P : LocalWD p.frame (localDual B p))
    (hp : WDRestriction s p t P) (hq : WDRestriction s p t Q) : P = Q := by
  obtain ⟨hN,hr⟩ := restrictionUnique s p t (KummerInertiaNonzero F v p ℓ t ι) P Q hp hq
  cases P;cases Q
  congr
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

include hc in
theorem corrected_iff [Module.Finite ℂ V] (hz : z.val ∈ B.J)
    (hn : ∀ a : ℤ, conjMap (z.val ^ a) Q.N = Q.N) :
    CorrectedMatch s p t Q z ↔ TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N := by
  refine ⟨corrected_raw s p t Q z,?_⟩
  rintro ⟨g,hg,hf,n,h2,hN,ha⟩
  let P := correctedWD p Q z hc hz hn g hg hf.1
  have hw : WDRestriction s p t P := by
    refine ⟨?_,n,h2,?_,?_⟩
    · change FrobeniusPart (conjMap g.val
        ((z ^ (p.frame.degree p.frame.frob).toAdd).val * (Q.r p.frame.frob).val).val) _
      rw [p.frame.degree_frob,zpow_one]
      exact hf
    · change (conjMap g.val Q.N)^n = 0
      rw [← conjugate_power,hN,map_zero]
    intro a
    have e : (p.frame.degree a.val).toAdd = 0 := congrArg Multiplicative.toAdd a.property
    rw [ha,conjugate_product,conjugate_truncated]
    change _ = conjMap g.val
      ((z ^ (p.frame.degree a.val).toAdd).val * (Q.r a.val).val).val * _
    rw [e,zpow_zero,Subgroup.coe_one,one_mul]
    rfl
  refine ⟨P,⟨hw,g⁻¹,B.J.inv_mem hg,?_,conjugate_cancel g.val Q.N⟩,
    fun R h => same_restriction s p t P R h.1 hw⟩
  intro w
  change g⁻¹ * (g * degreeAction p z Q.r hc w * g⁻¹) * (g⁻¹)⁻¹ =
    degreeAction p z Q.r hc w
  group
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Field Module Integration Conjectures.GeneralizedRamanujan
noncomputable section
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]
  {ℓ : ℕ} [Fact ℓ.Prime] {v : Place F} {B : DualFrame (absoluteGaloisGroup F) V}
  {ι : PadicAlgCl ℓ ≃+* ℂ}
  (s : GlobalLabel F ℓ ι B) (p : PlaceLift v) (t : TameSystem p ℓ)
  (Q : LocalWD p.frame (localDual B p))
  (z : B.G) (hc : ∀ a, Commute z a)

include hc in
theorem central_iff [Module.Finite ℂ V] (hz : z.val ∈ B.J) :
    CorrectedMatch s p t Q z ↔ TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N := by
  apply corrected_iff s p t Q z hc hz
  intro a
  apply tangent_commute Q.tangent
  intro x hx
  have e : Commute z.val x := congrArg Subtype.val (hc ⟨x,B.sub hx⟩).eq
  exact e.zpow_left a
end
end ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3
theorem Conjectures.GeneralizedRamanujan.CentralDegreeMatch : (by
  classical
  exact ∀ (F V : Type) [Field F] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (ℓ : ℕ) [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)
    (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame (Field.absoluteGaloisGroup F) V) (v : ResearchSupport.Defs.Ramanujan.C3.Place F)
    (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (s : ResearchSupport.Defs.Ramanujan.C3.GlobalLabel F ℓ ι B) (t : ResearchSupport.Defs.Ramanujan.C3.TameSystem p ℓ)
    (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p)) (z : B.G),
    z.val ∈ B.J → (∀ a : B.G, Commute z a) →
    ((∃! P : ResearchSupport.Defs.Ramanujan.C3.LocalWD p.frame (ResearchSupport.Defs.Ramanujan.C3.localDual B p), ResearchSupport.Defs.Ramanujan.C3.WDRestriction s p t P ∧
       ∃ g : B.G, g.val ∈ B.J ∧
         (∀ w, g * (show B.G from P.r w) * g⁻¹ =
           z ^ (p.frame.degree w).toAdd * (show B.G from Q.r w)) ∧
         ResearchSupport.Defs.Ramanujan.Integration.conjMap g.val P.N = Q.N) ↔
     ResearchSupport.Defs.Ramanujan.C3.TwistedMatch s p t z.val (fun w => (Q.r w).val) Q.N)) := by
  intro F V _ _ _ _ ℓ _ ι B v p s t Q z hz hc
  exact central_iff s p t Q z hc hz
