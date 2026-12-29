import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
open scoped Matrix
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (E H F : End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (n : ℕ) (ρ : SL →* End ℂ V)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t)

include ef hf hu hl in
theorem string_action [Module.Finite ℂ V] (g : SL) (x : StringPoint E H n) :
    ρ g (curve F x) = curve F (g • x) := by
  have hs : g ∈ Submonoid.closure (Set.range roots) := by rw [generate];trivial
  induction hs using Submonoid.closure_induction generalizing x with
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul,mul_apply_eq_comp,hb,ha,mul_smul]
  | mem a ha =>
    obtain ⟨⟨b,t⟩,rfl⟩ := ha
    obtain ⟨he,hup,hd,hlo⟩ := stringRules E H F ef hf x.v x.m x.primitive x.wt
    let P := fun a b : ℂ => ∑ i ∈ Finset.range (x.m+1),
      (a^(x.m-i) * b^i) • dividedString F x.v i
    cases b
    · change ρ (lower t) (P (x.u 0) (x.u 1)) = P ((lower t • x.u) 0) ((lower t • x.u) 1)
      rw [hl,(lowerAct t x.u).1,(lowerAct t x.u).2]
      exact Conjectures.GeneralizedRamanujan.LowerStringExponential V F x.m n (dividedString F x.v)
        x.bound hd hlo t (x.u 0) (x.u 1)
    · change ρ (upper t) (P (x.u 0) (x.u 1)) = P ((upper t • x.u) 0) ((upper t • x.u) 1)
      rw [hu,(upperAct t x.u).1,(upperAct t x.u).2]
      exact Conjectures.GeneralizedRamanujan.UpperStringExponential V E x.m n (dividedString F x.v)
        x.bound he hup t (x.u 0) (x.u 1)

theorem string_axis (x : StringPoint E H n) (h : x.u 1 = 0) :
    curve F x = x.u 0 ^ x.m • x.v := by
  unfold curve
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [dividedString]
  · intro i _ hi
    simp [h,zero_pow hi]

include ef hf hu hl in
theorem string_diagonal [Module.Finite ℂ V] (z : ℂˣ) (v : V) (m : ℕ)
    (hb : m < n) (he : E v = 0) (hh : H v = (m : ℂ) • v) :
    ρ (diagonal z) v = (z : ℂ)^m • v := by
  let x : StringPoint E H n := ⟨m,v,hb,he,hh,![1,0]⟩
  have hx : curve F x = v := by
    rw [string_axis E H F n x rfl]
    change (1 : ℂ)^m • v = v
    simp
  have hd : (diagonal z • x).u 0 = (z : ℂ) ∧ (diagonal z • x).u 1 = 0 := by
    change (((Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero).val *ᵥ ![1,0]) 0 = _) ∧ (((Matrix.SpecialLinearGroup.diag2 (z : ℂ) z.ne_zero).val *ᵥ ![1,0]) 1 = _)
    simp [Matrix.SpecialLinearGroup.diag2_coe,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have e := string_action E H F ef hf n ρ hu hl (diagonal z) x
  rw [hx,string_axis E H F n _ hd.2,hd.1] at e
  exact e
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
open scoped Matrix
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (E H F : End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (n : ℕ) (ρ : SL →* End ℂ V)
    (hu : ∀ t, ρ (upper t) = truncated n E t)
    (hl : ∀ t, ρ (lower t) = truncated n F t)

include ef eh hf hu hl in
theorem diagonal_grade [Module.Finite ℂ V] (hn : E^n = 0) (z : ℂˣ)
    (x : V) (m : ℕ) (he : E x = 0) (hx : x ∈ LinearMap.range (E^m)) :
    ρ (diagonal z) x - (z : ℂ)^m • x ∈ LinearMap.range (E^(m+1)) := by
  have hs := primitiveFiltration E H F ef eh ⟨n,hn⟩ m x he hx
  clear he hx
  unfold primitiveSpan at hs
  induction hs using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ ha hb
  | smul c x _ ih =>
    rw [map_smul,smul_comm ((z : ℂ)^m),← smul_sub]
    exact Submodule.smul_mem _ c ih
  | mem v h =>
    obtain ⟨he,k,hk,hw⟩ := h
    by_cases hb : k < n
    · rw [string_diagonal E H F ef hf n ρ hu hl z v k hb he hw]
      rcases hk.eq_or_lt with rfl|hlt
      · simp
      obtain ⟨a,ha,heq⟩ := recoverPrimitive E H F ef hf v k he hw (m+1) hlt
      have hv : v ∈ LinearMap.range (E^(m+1)) :=
        ⟨a⁻¹ • (F^(m+1)) v,by rw [map_smul,heq,inv_smul_smul₀ ha]⟩
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ hv)
    · obtain ⟨a,ha,heq⟩ := recoverPrimitive E H F ef hf v k he hw n (le_of_not_gt hb)
      rw [hn,LinearMap.zero_apply] at heq
      rw [(smul_eq_zero_iff_right ha).mp heq.symm]
      simp
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)


theorem commutes_root (A E : End ℂ V) (n : ℕ) (hn : E^n = 0)
    (h : ∀ t, Commute A (truncated n E t)) : Commute A E := by
  have hv := truncVelocity E n hn
  have ha := Velocity.const A
  have he := (ha.mul hv).unique ((hv.mul ha).congr (Filter.Eventually.of_forall fun t => (h t).eq))
  change A * E = E * A
  simpa only [zero_mul,mul_zero,zero_add,add_zero] using he

def GradeAction (A : End ℂ V) : Prop :=
  Commute A P.N ∧
  ∀ (x : V) (j : ℕ) (a : ℂ), P.N x = 0 → x ∈ LinearMap.range (P.N^j) →
    A x = a • x → (P.r D.frob).val.val x - (a * (D.half D.frob : ℂ)^j) • x ∈
      LinearMap.range (P.N^(j+1))
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (u : (End ℂ V)ˣ)


def PrimitiveValue (U : Submodule ℂ V) (a : ℂ) : Prop :=
  ∃ (j : ℕ) (x : V), x ∈ U ∧ P.N x = 0 ∧ x ∈ LinearMap.range (P.N^j) ∧
    x ∉ LinearMap.range (P.N^(j+1)) ∧
    (P.r D.frob).val.val x - (a * (D.half D.frob : ℂ)^j) • x ∈ LinearMap.range (P.N^(j+1))

omit [FiniteDimensional ℂ V] in
theorem last_vector (U : Submodule ℂ V) (A : End ℂ V)
    (hm : ∀ x ∈ U, P.N x ∈ U) (ha : Commute A P.N) (a : ℂ) (x : V)
    (hx : x ∈ U) (hne : x ≠ 0) (he : A x = a • x) (j : ℕ) (hj : (P.N^j) x = 0) :
    ∃ y ∈ U, y ≠ 0 ∧ P.N y = 0 ∧ A y = a • y := by
  induction j generalizing x with
  | zero => exact (hne (by simpa using hj)).elim
  | succ j ih =>
    by_cases h : P.N x = 0
    · exact ⟨x,hx,hne,h,he⟩
    apply ih _ (hm _ hx) h
    · rw [← mul_apply_eq_comp,ha.eq,mul_apply_eq_comp,he,map_smul]
    · simpa only [pow_succ,mul_apply_eq_comp] using hj

omit [FiniteDimensional ℂ V] in
theorem detects_grade (U : Submodule ℂ V) (A : End ℂ V)
    (hm : ∀ x ∈ U, P.N x ∈ U) (ha : GradeAction P A) (a : ℂ) (x : V)
    (hx : x ∈ U) (hne : x ≠ 0) (he : A x = a • x) : PrimitiveValue P U a := by
  classical
  obtain ⟨n,hn⟩ := P.nilpotent
  obtain ⟨y,hy,hy0,hk,he'⟩ := last_vector P U A hm ha.1 a x hx hne he n (by simp [hn])
  let S := fun j : ℕ => y ∈ LinearMap.range (P.N^j)
  have h0 : S 0 := ⟨y,by simp⟩
  let j := Nat.findGreatest S n
  have hj : S j := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨j,y,hy,hk,hj,?_,ha.2 _ _ _ hk hj he'⟩
  intro h
  by_cases e : j+1 ≤ n
  · exact (Nat.not_succ_le_self j) (Nat.le_findGreatest e (show S (j+1) from h))
  · obtain ⟨w,hw⟩ := h
    rw [pow_eq_zero_of_le (by omega : n ≤ j+1) hn,LinearMap.zero_apply] at hw
    exact hy0 hw.symm
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem eigen_of_quotient (A : End ℂ V) (S : Submodule ℂ V)
    (hs : ∀ v ∈ S, A v ∈ S) (a : ℂ) (x : V) (hx : x ∉ S)
    (he : A x - a • x ∈ S) : ∃ y : V, y ≠ 0 ∧ A y = a • y := by
  by_contra! h
  let T := A - a • (1 : End ℂ V)
  have hi : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro y hy
    by_contra hn
    exact h y hn (sub_eq_zero.mp hy)
  let f := T.restrict (p := S) (fun y hy => S.sub_mem (hs y hy) (S.smul_mem _ hy))
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hf) ⟨_,he⟩
  exact hx ((hi (show T y.val = T x from congrArg Subtype.val hy)) ▸ y.property)

omit [Module.Finite ℂ V] in
theorem range_invariant (A N : End ℂ V) (h : Commute A N) (j : ℕ) :
    ∀ x ∈ LinearMap.range (N^j), A x ∈ LinearMap.range (N^j) := by
  rintro _ ⟨y,rfl⟩
  exact ⟨A y,by rw [← mul_apply_eq_comp,← (h.pow_right j).eq,mul_apply_eq_comp]⟩
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (ψ : W × SL →* B.G)


theorem completion_grade (hp : Completes P ψ) :
    Commute (ψ (D.frob,1)).val.val P.N ∧ ∀ (x : V) (j : ℕ), P.N x = 0 →
    x ∈ LinearMap.range (P.N^j) →
    (P.r D.frob).val.val x - (D.half D.frob : ℂ)^j • (ψ (D.frob,1)).val.val x ∈
      LinearMap.range (P.N^(j+1)) := by
  obtain ⟨⟨hd,n,h2,hz,hup⟩,_⟩ := hp
  obtain ⟨q⟩ := recoverTriple B.J B.normal P.r D.half ψ hd P.N P.tangent n h2 hz hup
  have a (x : V) := LinearMap.congr_fun q.ef x
  have b (x : V) := LinearMap.congr_fun q.he x
  have c (x : V) := LinearMap.congr_fun q.hf x
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,neg_smul,LinearMap.neg_apply] at a b c
  have ef (x : V) : P.N (q.f x) = q.f (P.N x) + q.h x := by rw [← a x];abel
  have eh (x : V) : P.N (q.h x) = q.h (P.N x) - (2 : ℂ) • P.N x := by rw [← b x];abel
  have hf (x : V) : q.h (q.f x) = q.f (q.h x) - (2 : ℂ) • q.f x := by
    have e := c x
    rw [← neg_neg ((2 : ℂ) • q.f x),← e];abel
  let A := (ψ (D.frob,1)).val.val
  let ρ := (Units.coeHom _).comp (slUnits ψ)
  have hc : Commute A P.N := by
    apply commutes_root A _ n hz
    intro t
    rw [← hup]
    change (ψ (D.frob,1)).val.val * (ψ (1,upper t)).val.val =
      (ψ (1,upper t)).val.val * (ψ (D.frob,1)).val.val
    rw [← Units.val_mul,← Units.val_mul,← Subgroup.coe_mul,← Subgroup.coe_mul,← map_mul,← map_mul]
    simp
  refine ⟨hc,?_⟩
  intro x j hx he
  have h := diagonal_grade P.N q.h q.f ef eh hf q.n ρ q.up q.low q.nilE (D.half D.frob) x j hx he
  have h' := range_invariant A P.N hc _ _ h
  rw [map_sub,map_smul,← mul_apply_eq_comp] at h'
  have e : A * ρ (diagonal (D.half D.frob)) = (P.r D.frob).val.val := by
    change (ψ (D.frob,1)).val.val * (ψ (1,diagonal (D.half D.frob))).val.val = _
    rw [← Units.val_mul,← Subgroup.coe_mul,← map_mul,← hd]
    simp
  rw [e] at h'
  exact h'
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

namespace ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V}
    (P : LocalWD D B) (ψ : W × SL →* B.G)



theorem primitive_iff_root (hp : Completes P ψ) (a : ℂ) :
    PrimitiveValue P ⊤ a ↔ ∃ y : V, y ≠ 0 ∧ (ψ (D.frob,1)).val.val y = a • y := by
  obtain ⟨hc,hd⟩ := completion_grade P ψ hp
  constructor
  · rintro ⟨j,x,_,hx,hm,hn,he⟩
    apply eigen_of_quotient _ _ (range_invariant _ _ hc (j+1)) _ x hn
    let c := (D.half D.frob : ℂ)^j
    have hne : c ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
    have h := (LinearMap.range (P.N^(j+1))).sub_mem he (hd x j hx hm)
    rw [sub_sub_sub_cancel_left,mul_comm a,← smul_smul,← smul_sub] at h
    exact (Submodule.smul_mem_iff _ hne).mp h
  · rintro ⟨x,hx,he⟩
    apply detects_grade P ⊤ _ (fun _ _ => Submodule.mem_top) _ a x Submodule.mem_top hx he
    refine ⟨hc,?_⟩
    intro y j b hy hm hb
    have e := hd y j hy hm
    rw [hb,smul_smul,mul_comm _ b] at e
    exact e
end
end ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum

theorem Conjectures.GeneralizedRamanujan.PrimitiveFrobeniusSpectrum : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (P : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B)
    (ψ : W × ResearchSupport.Defs.Ramanujan.Integration.SL →* B.G) (_h : ResearchSupport.Defs.Ramanujan.C3.Completes P ψ) (a : ℂ),
    (∃ (j : ℕ) (x : V), P.N x = 0 ∧ x ∈ LinearMap.range (P.N^j) ∧
      x ∉ LinearMap.range (P.N^(j+1)) ∧
      (P.r D.frob).val.val x - (a * (D.half D.frob : ℂ)^j) • x ∈ LinearMap.range (P.N^(j+1))) ↔
    ∃ y : V, y ≠ 0 ∧ (ψ (D.frob,1)).val.val y = a • y) := by
  intro W V _ _ _ _ _ D B P ψ hp a
  rw [← ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum.primitive_iff_root P ψ hp a]
  simp only [ResearchSupport.Defs.Ramanujan.C3.PrimitiveSpectrum.PrimitiveValue,
    Submodule.mem_top,true_and]
