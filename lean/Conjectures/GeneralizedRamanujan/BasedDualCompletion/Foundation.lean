import Mathlib
import Conjectures.GeneralizedRamanujan.FullMatchCriterion
import Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace
import Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
import Conjectures.GeneralizedRamanujan.UnipotentIrreducible

section SourcePolynomialFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial Filter Topology
namespace PolynomialFlow
variable {A : Type} [AddCommGroup A] [Module ℂ A]

abbrev Test (A : Type) [AddCommGroup A] [Module ℂ A] := MvPolynomial (Module.Dual ℂ A) ℂ

def read (p : Test A) (x : A) : ℂ := eval (fun l => l x) p

def Jet (f : ℂ → A) (t : ℂ) (Y : A) : Prop :=
  ∀ l : Module.Dual ℂ A, HasDerivAt (fun s => l (f s)) (l Y) t

def Along (S : Set A) (D : A → A) : Prop :=
  ∀ x ∈ S, ∃ f : ℂ → A, f 0 = x ∧ Jet f 0 (D x) ∧
    ∀ p : Test A, (∀ y ∈ S, read p y = 0) → HasDerivAt (fun t => read p (f t)) 0 0

theorem differentiate (D : A → A) (hD : ∀ l : Module.Dual ℂ A, ∃ q : Test A, ∀ x, read q x = l (D x))
    (p : Test A) : ∃ q : Test A, ∀ (f : ℂ → A) (t : ℂ), Jet f t (D (f t)) →
      HasDerivAt (fun s => read p (f s)) (read q (f t)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun f t _ => ?_⟩
    simpa [read] using hasDerivAt_const (𝕜 := ℂ) t c
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun f t h => by simpa only [read,map_add] using (hu f t h).fun_add (hv f t h)⟩
  | mul_X p l hp =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hD l
    refine ⟨u * X l + p * v,fun f t h => ?_⟩
    have he := (hu f t h).fun_mul (h l)
    rw [← hv] at he
    simpa only [read,map_add,map_mul,eval_X] using he

end PolynomialFlow
end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePolynomialFlow



section SourceFlowPreservation
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration MvPolynomial Filter Topology
namespace PolynomialFlow
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem preserve {S : Set A} {D : A → A}
    (hD : ∀ l : Module.Dual ℂ A, ∃ q : Test A, ∀ x, read q x = l (D x))
    (hs : Along S D) (u : ℂ → A) (hu : u 0 ∈ S) (hd : ∀ t, Jet u t (D (u t)))
    (p : Test A) (hp : ∀ y ∈ S, read p y = 0) (z : ℂ) :
    read p (u z) = 0 := by
  have van (n : ℕ) : iteratedDeriv n (fun t => read p (u t)) 0 = 0 := by
    induction n generalizing p with
    | zero => simpa using hp _ hu
    | succ n ih =>
      obtain ⟨q,hq⟩ := differentiate D hD p
      have hz (x) (hx : x ∈ S) : read q x = 0 := by
        obtain ⟨f,hf,he,hv⟩ := hs x hx
        rw [← hf] at he ⊢
        exact (hq f 0 he).unique (hv p hp)
      have e : deriv (fun t => read p (u t)) = fun t => read q (u t) :=
        funext fun t => (hq u t (hd t)).deriv
      rw [iteratedDeriv_succ',e]
      exact ih q hz
  obtain ⟨q,hq⟩ := differentiate D hD p
  have ha : Differentiable ℂ (fun t => read p (u t)) :=
    fun t => (hq u t (hd t)).differentiableAt
  have he : analyticOrderAt (fun t => read p (u t)) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun _ =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.analyticAt 0)).mpr fun i _ => van i
  have hn : AnalyticOnNhd ℂ (fun t => read p (u t)) Set.univ := fun t _ => ha.analyticAt t
  exact congrFun (hn.eq_of_eventuallyEq (g := fun _ => 0) (fun _ _ => analyticAt_const)
    (analyticOrderAt_eq_top.mp he)) z

end PolynomialFlow
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFlowPreservation



section SourceTangentFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow MvPolynomial
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def groupMatrices (J : Subgroup (Module.End ℂ V)ˣ) : Set (Module.End ℂ V) :=
  {x | ∃ g ∈ J, g.val = x}

theorem right_field {J : Subgroup (Module.End ℂ V)ˣ} {Y : Module.End ℂ V}
    (h : Tangent J Y) : Along (groupMatrices J) (fun x => x * Y) := by
  rintro _ ⟨a,ha,rfl⟩
  refine ⟨fun t => a.val * (1 + t • Y),by simp,?_,?_⟩
  · intro l
    simpa only [zero_add,one_mul,mul_add,mul_one,mul_smul_comm,map_add,map_smul,smul_eq_mul] using
      (hasDerivAt_const (0 : ℂ) (l a.val)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (l (a.val * Y)))
  · intro p hp
    let r := fun l : Module.Dual ℂ (Module.End ℂ V) => l.comp (LinearMap.mulLeft ℂ a.val)
    have e (x : Module.End ℂ V) : test (rename r p) x = PolynomialFlow.read p (a.val*x) := by
      unfold test PolynomialFlow.read
      rw [eval_rename]
      rfl
    have hr : Vanishes J (rename r p) := by
      intro b hb
      rw [e]
      exact hp _ ⟨a*b,J.mul_mem ha hb,rfl⟩
    simpa only [e] using h _ hr

theorem tangent_flow {J : Subgroup (Module.End ℂ V)ˣ} (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (h : Tangent J Y) (u : ℂ → (Module.End ℂ V)ˣ)
    (hu : (u 0).val = 1)
    (hd : ∀ t, Jet (fun s => (u s).val) t ((u t).val * Y)) (z : ℂ) : u z ∈ J := by
  apply hc
  intro p hp
  exact preserve (fun l => ⟨X (l.comp (LinearMap.mulRight ℂ Y)),fun _ => eval_X _⟩)
    (right_field h) (fun t => (u t).val) ⟨1,J.one_mem,hu.symm⟩ hd p
    (by rintro _ ⟨g,hg,rfl⟩; exact hp g hg) z

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentFlow



section SourceEndomorphismExponential
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

abbrev toOp : Module.End ℂ V ≃ₗ[ℂ] (V →L[ℂ] V) := LinearMap.toContinuousLinearMap

def expLine (Y : Module.End ℂ V) (z : ℂ) : Module.End ℂ V :=
  (exp (z • toOp Y)).toLinearMap

theorem expLine_zero (Y : Module.End ℂ V) : expLine Y 0 = 1 := by
  unfold expLine
  rw [zero_smul,exp_zero]
  rfl

theorem expLine_add (Y : Module.End ℂ V) (z t : ℂ) :
    expLine Y (z+t) = expLine Y z * expLine Y t := by
  let _ := FiniteDimensional.completeSpace ℂ V
  unfold expLine
  rw [add_smul,exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (((Commute.refl (toOp Y)).smul_left z).smul_right t)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)]
  rfl

def exponentialUnit (Y : Module.End ℂ V) (z : ℂ) : (Module.End ℂ V)ˣ where
  val := expLine Y z
  inv := expLine Y (-z)
  val_inv := by rw [← expLine_add,add_neg_cancel,expLine_zero]
  inv_val := by rw [← expLine_add,neg_add_cancel,expLine_zero]

theorem expLine_jet (Y : Module.End ℂ V) (z : ℂ) :
    Jet (expLine Y) z (expLine Y z * Y) := by
  let _ := FiniteDimensional.completeSpace ℂ V
  intro l
  let m := LinearMap.toContinuousLinearMap (l.comp toOp.symm.toLinearMap)
  exact m.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const (toOp Y) z)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceEndomorphismExponential



section SourceTangentExponentialFlow
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration PolynomialFlow NormedSpace
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem exponential_mem {J : Subgroup (Module.End ℂ V)ˣ} (hc : RelativelyClosed J)
    {Y : Module.End ℂ V} (h : Tangent J Y) (z : ℂ) :
    exponentialUnit Y z ∈ J :=
  tangent_flow hc h (exponentialUnit Y) (expLine_zero Y) (expLine_jet Y) z

theorem exponential_commutes {Y : Module.End ℂ V} (a : (Module.End ℂ V)ˣ)
    (h : Commute a.val Y) (z : ℂ) :
    Commute a (exponentialUnit Y z) := by
  have e : Commute (toOp a.val) (toOp Y) := by
    apply ContinuousLinearMap.ext
    intro x
    exact LinearMap.congr_fun h.eq x
  apply Units.ext
  exact congrArg ContinuousLinearMap.toLinearMap (e.smul_right z).exp_right.eq

theorem expLine_velocity (Y : Module.End ℂ V) : Velocity (expLine Y) Y := by
  have h := expLine_jet Y 0
  rw [expLine_zero,one_mul] at h
  exact h

theorem inverse_velocity (Y : Module.End ℂ V) : Velocity (fun t => expLine Y (-t)) (-Y) := by
  have h := (expLine_velocity Y).reparam (f := fun t => -t) (by simp) (hasDerivAt_id' (0 : ℂ)).fun_neg
  simpa only [neg_smul,one_smul] using h

theorem conjugation_velocity (Y X : Module.End ℂ V) :
    Velocity (fun t => conjMap (exponentialUnit Y t) X) (Y * X - X * Y) := by
  have h := ((expLine_velocity Y).mul (Velocity.const X)).mul (inverse_velocity Y)
  simp only [neg_zero,expLine_zero,mul_one,one_mul,mul_zero,add_zero,mul_neg,← sub_eq_add_neg] at h
  exact h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentExponentialFlow



section SourceTangentTraceDual
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

def TangentTraceFaithful (J : Subgroup (Module.End ℂ V)ˣ) : Prop :=
  ∀ X, Tangent J X → (∀ Y, Tangent J Y → trace ℂ V (X * Y) = 0) → X = 0

theorem TangentTraceFaithful.represents (h : TangentTraceFaithful J)
    (l : Module.Dual ℂ (Module.End ℂ V)) :
    ∃ X, Tangent J X ∧ ∀ Y, Tangent J Y → l Y = trace ℂ V (X * Y) := by
  obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J
  let f : L →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun X => (trace ℂ V).comp ((mulLeft ℂ X.val).comp L.subtype)
      map_add' := by
        intro X Y
        ext Z
        simp [add_mul]
      map_smul' := by
        intro c X
        ext Z
        simp }
  have hi : Function.Injective f := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro X hx
    change f X = 0 at hx
    change X = 0
    apply Subtype.ext
    apply h _ ((hL _).mp X.property)
    intro Y hy
    exact DFunLike.congr_fun hx (⟨Y,(hL _).mpr hy⟩ : L)
  have hs := (injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℂ L = Module.finrank ℂ (Module.Dual ℂ L) by simp)).mp hi
  obtain ⟨X,hX⟩ := hs (l.comp L.subtype)
  exact ⟨X.val,(hL _).mp X.property,fun Y hy =>
    (DFunLike.congr_fun hX (⟨Y,(hL _).mpr hy⟩ : L)).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTangentTraceDual



section SourceTraceCentralizer
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration LinearMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}


omit [Module.Finite ℂ V] in
theorem tangent_inner {u : (Module.End ℂ V)ˣ} (hu : u ∈ J)
    {X : Module.End ℂ V} (hx : Tangent J X) : Tangent J (conjMap u X) :=
  Conjectures.GeneralizedRamanujan.TangentConjugation _ J u
    (fun _ hg => J.mul_mem (J.mul_mem hu hg) (J.inv_mem hu)) X hx

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTraceCentralizer



section SourceWordFirstOrder
namespace ResearchSupport.Defs.Ramanujan.C3.UniCurve
noncomputable section
open Integration MvPolynomial
variable {A : Type} [AddCommGroup A] [Module ℂ A] {I : Type}

theorem first_order (p : MvPolynomial I ℂ) (b : I → ℂ) (d : I → Module.Dual ℂ A) :
    ∃ l : Module.Dual ℂ A, ∀ (x : A) (f : ℂ → I → ℂ), f 0 = b →
      (∀ i, HasDerivAt (fun t => f t i) (d i x) 0) →
      HasDerivAt (fun t => eval (f t) p) (l x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun x f _ _ => ?_⟩
    simpa using hasDerivAt_const (𝕜 := ℂ) 0 c
  | add p q hp hq =>
    obtain ⟨l,hl⟩ := hp
    obtain ⟨m,hm⟩ := hq
    exact ⟨l+m, fun x f e h => by simpa using (hl x f e h).fun_add (hm x f e h)⟩
  | mul_X p i hp =>
    obtain ⟨l,hl⟩ := hp
    refine ⟨(b i) • l + (eval b p) • d i,fun x f e h => ?_⟩
    have hv := (hl x f e h).fun_mul (h i)
    rw [e,mul_comm (l x)] at hv
    simpa using hv

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {J : Subgroup (Module.End ℂ V)ˣ}

theorem velocity_tangent {Y : Module.End ℂ V} (f : ℂ → (Module.End ℂ V)ˣ)
    (hf : ∀ z, f z ∈ J) (h0 : (f 0).val = 1) (hv : Velocity (fun z => (f z).val) Y) :
    Tangent J Y := by
  intro p hp
  obtain ⟨l,hl⟩ := first_order p (fun i => i 1) (fun i => i)
  have e := hl Y (fun z i => i (f z).val) (by rw [h0]) hv
  have ez : l Y = 0 := by
    have he : (fun z => eval (fun i => i (f z).val) p) = fun _ => 0 :=
      funext fun z => hp (f z) (hf z)
    rw [he] at e
    exact e.unique (hasDerivAt_const _ _)
  nth_rw 1 [← ez]
  apply hl Y (fun z i => i (1 + z • Y)) (by simp)
  intro i
  simpa using (hasDerivAt_const (𝕜 := ℂ) 0 (i 1)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (i Y))

end
end ResearchSupport.Defs.Ramanujan.C3.UniCurve
end SourceWordFirstOrder



section SourceWeightSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

def weightCharacter (K : Type) [Field K] (a : Weight r) : SplitPoints r K →* K where
  toFun t := (wtEval a t : K)
  map_one' := by simp [wtEval]
  map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib]

def weightSpan (K : Type) [Field K] (r : ℕ) : Submodule K (SplitPoints r K → K) :=
  span K (Set.range (fun a : Weight r => ⇑(weightCharacter K a)))

theorem weightSpan.one : (1 : SplitPoints r K → K) ∈ weightSpan K r := by
  apply subset_span
  refine ⟨0,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem weightSpan.mul {f g : SplitPoints r K → K}
    (hf : f ∈ weightSpan K r) (hg : g ∈ weightSpan K r) : f * g ∈ weightSpan K r := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    refine subset_span ⟨a+b,?_⟩
    funext t
    simp [weightCharacter,wtEval,zpow_add,Finset.prod_mul_distrib]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightSpan



section SourceWeightCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

theorem LaurentCoord.span_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    f ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : f = ∑ a ∈ s, c a • ⇑(weightCharacter K a) := by
    funext t
    rw [hc,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨a,rfl⟩)

theorem LaurentCoord.inv_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    (fun t => f t⁻¹) ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : (fun t => f t⁻¹) = ∑ a ∈ s, c a • ⇑(weightCharacter K (-a)) := by
    funext t
    rw [Finset.sum_apply,hc]
    simp [weightCharacter,wtEval]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨-a,rfl⟩)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightCharacter



section SourceTorusRegularSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

open MvPolynomial
variable {n : ℕ} {H : Subgroup (GLPoints n K)} (T : TorusChart r H)

theorem TorusChart.entries_span (i : MatrixSlot n) :
    (fun t => entriesInv (T.t t) i) ∈ weightSpan K r := by
  rcases i with ⟨b,j,l⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,map_inv] using (T.regular j l).inv_mem
  · exact (T.regular j l).span_mem

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTorusRegularSpan



section SourceReynoldsRead
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

theorem span_dual {X V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : X → Dual ℂ V) (hl : ∀ v, (∀ x, l x v = 0) → v = 0) :
    Submodule.span ℂ (Set.range l) = ⊤ := by
  let U := Submodule.span ℂ (Set.range l)
  have hz : U.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    exact hl g (fun x => ((Submodule.mem_dualCoannihilator g).mp hg) _
      (Submodule.subset_span (Set.mem_range_self x)))
  change U = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U),hz]
  simp

variable [Module.Finite ℂ A]
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRead



section SourceReynoldsShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

abbrev inside (G J : Subgroup Aˣ) := J.comap G.subtype

variable [Module.Finite ℂ A]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsShift



section SourceReynoldsLattice
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {r : ℕ}

def lattice (z : ℂˣ) : Multiplicative (Weight r) →* SplitPoints r ℂ where
  toFun s i := z ^ (s.toAdd i)
  map_one' := by ext i; simp
  map_mul' := by intro s t; ext i; simp [zpow_add]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsLattice



section SourceReynoldsCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MvPolynomial
variable {m r : ℕ} {H : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)

theorem torus_linear (b : Bool) (l : Dual ℂ (End ℂ (Fin m → ℂ))) :
    (fun t => l (if b then (asGL m (T.t t)).val else ((asGL m (T.t t))⁻¹).val))
      ∈ weightSpan ℂ r := by
  let e : Fin m × Fin m → Dual ℂ (Matrix (Fin m) (Fin m) ℂ) :=
    fun i => ⟨⟨fun M => M i.1 i.2,by intros; rfl⟩,by intros; rfl⟩
  have hs := span_dual e (fun _ h => Matrix.ext fun i j => h (i,j))
  let d := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  have hd : d ∈ Submodule.span ℂ (Set.range e) := hs.symm ▸ Submodule.mem_top
  have h : (fun t => d (if b then (T.t t).val else ((T.t t)⁻¹).val)) ∈ weightSpan ℂ r := by
    clear_value d
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have h := T.entries_span (b,i)
      cases b <;> exact h
    | zero => exact (weightSpan ℂ r).zero_mem
    | add _ _ _ _ h k => exact add_mem h k
    | smul a _ _ h => exact Submodule.smul_mem _ a h
  cases b <;> exact h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsCoordinates



section SourceReynoldsTorus
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m} (T : TorusChart r (neutral B))

def torusPoint (t : SplitPoints r ℂ) : B.G :=
  ⟨asGL m (T.t t), B.sub (T.inside ⟨t,rfl⟩)⟩

theorem torus_regular (f : regularTuples B.G 1) :
    (fun t => f.val (fun _ => torusPoint T t)) ∈ weightSpan ℂ r := by
  obtain ⟨_,p,rfl⟩ := f
  change (fun t => eval (fun i : Fin 1 × Bool × Dual ℂ (End ℂ (Fin m → ℂ)) =>
    i.2.2 (if i.2.1 then (asGL m (T.t t)).val else ((asGL m (T.t t))⁻¹).val)) p)
      ∈ weightSpan ℂ r
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    rw [show (fun _ : SplitPoints r ℂ => a) = a • (1 : SplitPoints r ℂ → ℂ) by ext; simp]
    exact (weightSpan ℂ r).smul_mem a weightSpan.one
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact weightSpan.mul hp (torus_linear T i.2.1 i.2.2)

variable {C : Type} [Group C] (u : C →* inside B.G B.J)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsTorus



section SourceReynoldsRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {r m : ℕ}

theorem unit_power (n : ℤ) (hn : n ≠ 0) (x : ℂˣ) : ∃ u : ℂˣ, u ^ n = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Int.natAbs_pos.mpr hn)
  have h : z ≠ 0 := by
    intro e
    rw [e,zero_pow (Int.natAbs_pos.mpr hn).ne'] at hz
    exact x.ne_zero hz.symm
  let u := Units.mk0 z h
  have hu : u ^ n.natAbs = x := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  rcases le_total n 0 with e|e
  · exact ⟨u⁻¹,by rw [zpow_eq_inv_pow_natAbs _ e,inv_inv,hu]⟩
  · exact ⟨u,by simpa only [← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg e] using hu⟩

theorem weight_onto {a : Weight r} (ha : a ≠ 0) (x : ℂˣ) :
    ∃ t : SplitPoints r ℂ, wtEval a t = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨u,hu⟩ := unit_power (a i) hi x
  exact ⟨lattice u (Multiplicative.ofAdd (Pi.single i (1 : ℤ))),
    by simp [wtEval,lattice,Pi.single_apply,apply_ite,hu]⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRoot



section SourceReynoldsRotation
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Real

def rotation : ℂˣ := Circle.toUnits (Circle.exp 1)

theorem rotation_injective : Function.Injective (fun n : ℤ => rotation ^ n) := by
  intro a b e
  change Circle.toUnits (Circle.exp 1) ^ a = Circle.toUnits (Circle.exp 1) ^ b at e
  rw [← map_zpow Circle.toUnits,← map_zpow Circle.toUnits,← Circle.exp_intCast_mul,← Circle.exp_intCast_mul,
    mul_one,mul_one] at e
  have h : Circle.exp a = Circle.exp b := Subtype.ext (congrArg Units.val e)
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  by_cases hz : m = 0
  · simp [hz] at hm
    exact hm
  exfalso
  apply (irrational_pi.intCast_mul (m := m*2) (by omega)).ne_int (a-b)
  push_cast
  linarith

variable {r : ℕ}
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRotation



section SourceRankOneWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

theorem weight_const (c : ℂ) : (fun _ : SplitPoints r ℂ => c) ∈ weightSpan ℂ r := by
  rw [show (fun _ : SplitPoints r ℂ => c) = c • (1 : SplitPoints r ℂ → ℂ) by ext; simp]
  exact (weightSpan ℂ r).smul_mem _ weightSpan.one

theorem weight_sum (f : Fin m → SplitPoints r ℂ → ℂ)
    (h : ∀ i, f i ∈ weightSpan ℂ r) :
    (fun t => ∑ i, f i t) ∈ weightSpan ℂ r := by
  have e : (fun t => ∑ i, f i t) = ∑ i, f i := by ext; rw [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => h i

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneWeights



section SourceRankOneConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m : ℕ}
abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneConjugate



section SourceRankOneVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ}

def velocity (u : ℂ → GLPoints m ℂ) : Square m :=
  Matrix.of fun i j => deriv (fun z => (u z).val i j) 0

theorem velocity_deriv (h : RootMap T U b u) :
    HasDerivAt (fun z => (u z).val) (velocity u) 0 := by
  change HasDerivAt (fun z i j => (u z).val i j)
    (fun i j => deriv (fun z => (u z).val i j) 0) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  obtain ⟨p,hp⟩ := h.2.2.2.2.1 i j
  apply DifferentiableAt.hasDerivAt
  simp_rw [hp]
  exact p.differentiableAt

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneVelocity



section SourceAdjointShiftLaws
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

open scoped ComplexOrder
theorem velocity_scale {v : ℂ → GLPoints m ℂ} (hv : RootMap T J b v)
    (w : ℂ) (e : ∀ z, u z = v (w*z)) :
    velocity u = w • velocity v := by
  ext i j
  have hu := velocity_deriv hv
  change HasDerivAt (fun z i j => (v z).val i j) (fun i j => velocity v i j) 0 at hu
  have ha : HasDerivAt (fun z => (v z).val i j) (velocity v i j) (w * 0) := by
    simpa using (hasDerivAt_pi.mp (hasDerivAt_pi.mp hu i) j)
  have hh := ha.comp (0 : ℂ) ((hasDerivAt_id' (0 : ℂ)).const_mul w)
  change deriv (fun z => (u z).val i j) 0 = w * velocity v i j
  simpa only [e,Function.comp_def,mul_one,mul_comm] using! hh.deriv

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointShiftLaws



section SourceRankOneRealVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open scoped Matrix.Norms.Operator
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ}

theorem real_velocity (h : RootMap T U b u) :
    HasDerivAt (fun z : ℝ => (u z).val) (velocity u) 0 := by
  have hu := velocity_deriv h
  change HasDerivAt (fun z i j => (u z).val i j)
    (fun i j => velocity u i j) 0 at hu
  change HasDerivAt (fun (z : ℝ) i j => (u z).val i j)
    (fun i j => velocity u i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  have hc := hasDerivAt_pi.mp (hasDerivAt_pi.mp hu i) j
  apply HasDerivAt.comp_ofReal (e := fun z => (u z).val i j)
  simpa using hc

theorem velocity_at (h : RootMap T U b u) (t : ℝ) :
    HasDerivAt (fun z : ℝ => (u z).val) (velocity u * (u t).val) t := by
  have a := (show HasDerivAt (fun z : ℝ => (u z).val) (velocity u) (t-t) by
    simpa using real_velocity h).comp_sub_const t t
  have e (x : ℝ) : (u (x-t : ℝ)).val * (u t).val = (u x).val := by
    rw [← Units.val_mul,← h.2.2.1,Complex.ofReal_sub,sub_add_cancel]
  simpa only [e] using! a.mul_const (u t).val

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneRealVelocity



section SourceAdjointVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J U : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b : Weight r} {u : ℂ → GLPoints m ℂ} (P : GLPoints m ℂ)

open scoped Matrix.Norms.Operator
theorem velocity_nonzero (h : RootMap T U b u) : velocity u ≠ 0 := by
  intro e
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => (u y).val) 0 x := by
    simpa [e] using velocity_at h x
  have eq : (u 1).val = (u 0).val := by
    simpa using is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
      (fun x => (hd x).deriv) 1 0
  obtain ⟨p,hp⟩ := h.2.2.2.2.2.1
  have he := hp 1
  rw [eq,hp] at he
  exact zero_ne_one he

theorem velocity_conjugate (h : RootMap T U b u) (g : GLPoints m ℂ) :
    g.val * velocity u * (g⁻¹).val = velocity (fun z => g * u z * g⁻¹) := by
  have hd : HasDerivAt (fun z => g.val * (u z).val * (g⁻¹).val)
      (g.val * velocity u * (g⁻¹).val) 0 :=
    ((velocity_deriv h).const_mul g.val).mul_const (g⁻¹).val
  change HasDerivAt (fun z i j => (g.val * (u z).val * (g⁻¹).val) i j)
    (fun i j => (g.val * velocity u * (g⁻¹).val) i j) 0 at hd
  exact Matrix.ext fun i j => (hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j).deriv.symm

theorem velocity_weight (h : RootMap T J b u) (t : SplitPoints r ℂ) :
    (T.t t).val * velocity u * ((T.t t)⁻¹).val = (wtEval b t : ℂ) • velocity u := by
  rw [velocity_conjugate h]
  exact velocity_scale h (wtEval b t) (h.2.2.2.2.2.2 t)

theorem velocity_nilpotent (h : RootMap T J b u) : IsNilpotent (velocity u) := by
  obtain ⟨t,e⟩ := weight_onto h.1 (Units.mk0 (1/2 : ℂ) (by norm_num))
  have he := velocity_weight h t
  rw [e,Units.val_mk0] at he
  exact scaledNilpotent (T.t t) (velocity u) (1/2) (by norm_num) (by norm_num) he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointVelocity



section SourceAdjointTangent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

open scoped Matrix.Norms.Operator
abbrev lin (x : Square m) := Matrix.toLinAlgEquiv' x

theorem root_tangent (hu : RootMap T (neutral B) b u) :
    Tangent B.J (lin (velocity u)) := by
  apply UniCurve.velocity_tangent (fun z => asGL m (u z)) (fun z => hu.2.2.2.1 z)
  · rw [hu.2.1,map_one]; rfl
  intro l
  let f : Square m →ₗ[ℂ] ℂ := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  let g : Square m →L[ℂ] ℂ := ⟨f,f.continuous_of_finiteDimensional⟩
  exact g.hasFDerivAt.comp_hasDerivAt (0 : ℂ) (velocity_deriv hu)

theorem pair_tangent (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v) :
    Tangent B.J (lin (velocity u) * lin (velocity v) - lin (velocity v) * lin (velocity u)) :=
  Conjectures.GeneralizedRamanujan.TangentCommutator _ B.J _ _ (root_tangent hu) (root_tangent hv)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointTangent



section SourceAdjointFixed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem lin_weight (hu : RootMap T (neutral B) b u) (t : SplitPoints r ℂ) :
    conjMap (asGL m (T.t t)) (lin (velocity u)) = (wtEval b t : ℂ) • lin (velocity u) := by
  have h := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) (velocity_weight hu t)
  rw [map_mul,map_mul,map_smul] at h
  exact h

theorem commute_product {A : Type} [Monoid A] (g : Aˣ) (E N : A)
    (h : (g.val * E * (g⁻¹).val) * (g.val * N * (g⁻¹).val) = E * N) :
    Commute g.val (E*N) := by
  have k := congrArg (fun X => X * g.val) h
  change g.val * (E*N) = E*N*g.val
  simp only [mul_assoc,Units.inv_mul,mul_one] at k ⊢
  rwa [← mul_assoc (g⁻¹).val,Units.inv_mul,one_mul] at k

theorem fixed_product (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (t : SplitPoints r ℂ) :
    Commute (asGL m (T.t t)).val (lin (velocity u) * lin (velocity v)) := by
  let g := asGL m (T.t t)
  let E := lin (velocity u)
  let N := lin (velocity v)
  have h : (g.val * E * (g⁻¹).val) * (g.val * N * (g⁻¹).val) = E * N := by
    change conjMap g E * conjMap g N = _
    rw [lin_weight hu,lin_weight hv,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval,Finset.prod_inv_distrib],
      Units.mul_inv,one_smul]
  exact commute_product g E N h

theorem fixed_bracket (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (t : SplitPoints r ℂ) :
    Commute (asGL m (T.t t)).val
      (lin (velocity u) * lin (velocity v) - lin (velocity v) * lin (velocity u)) :=
  (fixed_product hu hv t).sub_right (fixed_product hv (by simpa using hu) t)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointFixed



section SourceAdjointLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem exp_in_torus {Y : Module.End ℂ (Fin m → ℂ)} (hy : Tangent B.J Y)
    (hc : ∀ t, Commute (asGL m (T.t t)).val Y) (z : ℂ) :
    ∃ t, asGL m (T.t t) = exponentialUnit Y z := by
  let g := (asGL m).symm (exponentialUnit Y z)
  have hg : asGL m g = exponentialUnit Y z := (asGL m).apply_symm_apply _
  have gj : g ∈ neutral B := by
    change asGL m g ∈ B.J
    rw [hg]
    exact exponential_mem B.closed hy z
  have h (t) : g * T.t t = T.t t * g := by
    apply (asGL m).injective
    rw [map_mul,map_mul,hg]
    exact (exponential_commutes _ (hc t) z).eq.symm
  obtain ⟨t,e⟩ := T.maximal g gj h
  exact ⟨t,by rw [e,hg]⟩

theorem tangent_preserves_line {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (Y X : Module.End ℂ V)
    (h : ∀ z, ∃ c : ℂ, conjMap (exponentialUnit Y z) X = c • X) :
    ∃ c : ℂ, Y * X - X * Y = c • X := by
  have hv := conjugation_velocity Y X
  let S := Submodule.span ℂ ({X} : Set (Module.End ℂ V))
  suffices Y*X-X*Y ∈ S by
    obtain ⟨c,e⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨c,e.symm⟩
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),Submodule.mem_dualCoannihilator]
  intro l hl
  have hz : (fun z => l (conjMap (exponentialUnit Y z) X)) = fun _ => 0 := by
    funext z
    obtain ⟨c,e⟩ := h z
    have hx : l X = 0 := ((Submodule.mem_dualAnnihilator l).mp hl) X (Submodule.subset_span (Set.mem_singleton X))
    rw [e,map_smul,hx,smul_zero]
  have hd := hv l
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const _ _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointLine



section SourceAdjointRootLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

theorem root_bracket_line (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v) :
    let E := velocity u
    let N := velocity v
    let Y := E*N-N*E
    ∃ c : ℂ, Y * E - E * Y = c • E := by
  let E := lin (velocity u)
  let N := lin (velocity v)
  let Y := E*N-N*E
  have h (z : ℂ) : ∃ c : ℂ, conjMap (exponentialUnit Y z) E = c • E := by
    obtain ⟨t,e⟩ := exp_in_torus (pair_tangent hu hv) (fixed_bracket hu hv) z
    refine ⟨(wtEval b t : ℂ),?_⟩
    change conjMap (exponentialUnit (lin (velocity u) * lin (velocity v) -
      lin (velocity v) * lin (velocity u)) z) E = _
    rw [← e]
    exact lin_weight hu t
  obtain ⟨c,hc⟩ := tangent_preserves_line Y E h
  refine ⟨c,?_⟩
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_sub,map_mul,map_smul]
  exact hc

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointRootLine



section SourceTorusCoefficients
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

theorem character_injective : Function.Injective (weightCharacter (r := r) ℂ) := by
  intro a b e
  funext i
  apply rotation_injective
  apply Units.ext
  have he := DFunLike.congr_fun e (lattice rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))
  simpa [weightCharacter,wtEval,lattice,Pi.single_apply,apply_ite] using he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusCoefficients



section SourceOppositeDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow

theorem opposite_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (Y E N : Module.End ℂ V) (hne : E ≠ 0)
    (h : ∀ z, ∃ c : ℂˣ, conjMap (exponentialUnit Y z) E = (c : ℂ) • E ∧
      conjMap (exponentialUnit Y z) N = (↑c⁻¹ : ℂ) • N)
    (d : ℂ) (hd : Y * E - E * Y = d • E) :
    Y * N - N * Y = (-d) • N := by
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ E).mp hne)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  have e : (fun z => l (conjMap (exponentialUnit Y z) E) * k (conjMap (exponentialUnit Y z) N)) =
      fun _ => l E * k N := by
    funext z
    obtain ⟨c,a,b⟩ := h z
    rw [a,b,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,Units.mul_inv,one_mul]
  have a := ((conjugation_velocity Y E) l).mul ((conjugation_velocity Y N) k)
  have q := a.unique (e.symm ▸ (hasDerivAt_const (0 : ℂ) (l E * k N)))
  have z : exponentialUnit Y 0 = 1 := Units.ext (expLine_zero Y)
  have u (X : Module.End ℂ V) : conjMap (exponentialUnit Y 0) X = X := by
    rw [z]
    change (1 : Module.End ℂ V) * X * ((1 : (Module.End ℂ V)ˣ)⁻¹).val = X
    simp
  simp only [u,hd,map_smul,smul_eq_mul] at q
  rw [map_sub,map_smul,smul_eq_mul]
  apply mul_left_cancel₀ hl
  linear_combination q

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeDerivative



section SourceOppositeWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

theorem opposite_bracket_weight (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (d : ℂ) (hd : let Y := velocity u * velocity v - velocity v * velocity u
                  Y * velocity u - velocity u * Y = d • velocity u) :
    let Y := velocity u * velocity v - velocity v * velocity u
    Y * velocity w - velocity w * Y = (-d) • velocity w := by
  dsimp only at hd ⊢
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_sub,map_mul,map_smul]
  apply opposite_derivative
  · exact (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  · intro z
    obtain ⟨t,e⟩ := exp_in_torus (pair_tangent hu hv) (fixed_bracket hu hv) z
    refine ⟨wtEval b t,?_,?_⟩
    · rw [← e]
      exact lin_weight hu t
    · rw [← e]
      simpa only [show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval,Finset.prod_inv_distrib]]
        using lin_weight hw t
  · simpa only [map_sub,map_mul,map_smul] using congrArg Matrix.toLinAlgEquiv' hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeWeight



section SourceRootTraceScale
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

theorem root_trace_scale (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u := by
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  refine ⟨d,?_,hd⟩
  rintro rfl
  rw [zero_smul,sub_eq_zero] at hd
  apply ht
  apply Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace
  · exact (velocity_nilpotent hu).map (Matrix.toLinAlgEquiv' (R := ℂ))
  · simpa only [map_mul,map_sub] using congrArg Matrix.toLinAlgEquiv' hd.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootTraceScale



section SourceRootSlTriple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem root_sl2 (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v)
    (scale : ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u) :
    ∃ a : ℂ, IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v) ∧
      ∀ w, RootMap T (neutral B) (-b) w →
        ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (-2 : ℂ) • velocity w := by
  obtain ⟨d,hn,hd⟩ := scale
  let a := 2 / d
  have ha : a * d = 2 := div_mul_cancel₀ _ hn
  have he : ⁅⁅velocity u, a • velocity v⁆, velocity u⁆ = (2 : ℂ) • velocity u := by
    rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,hd,smul_smul,ha]
  have hw (w) (h : RootMap T (neutral B) (-b) w) :
      ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (-2 : ℂ) • velocity w := by
    rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,opposite_bracket_weight hu hv h d hd,smul_smul,mul_neg,ha]
  refine ⟨a,⟨?_,rfl,by rw [he,two_smul,two_smul],?_⟩,hw⟩
  · intro e
    rw [e,zero_lie] at he
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (velocity_nonzero hu)) he.symm
  · rw [lie_smul,hw v hv,neg_smul,two_smul,two_smul,smul_neg,smul_add]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootSlTriple



section SourceWordClosed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial

def reverseSlots (i : MatrixSlot m) : Reg m ℂ := X (!i.1,i.2)

theorem reverse_eval (p : Reg m ℂ) (x : GLPoints m ℂ) :
    eval (entriesInv x) (bind₁ reverseSlots p) = eval (entriesInv x⁻¹) p := by
  have e (i : MatrixSlot m) : eval (entriesInv x) (reverseSlots i) = entriesInv x⁻¹ i := by
    rcases i with ⟨b,j,k⟩
    cases b <;> simp [reverseSlots,entriesInv]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ (entriesInv x) reverseSlots p

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordClosed



section SourceWordHeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial

def matrixIdeal (J : Subgroup (GLPoints m ℂ)) : Ideal (Reg m ℂ) :=
  Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk ({p | ∀ x ∈ J, eval (entriesInv x) p = 0}) (by
    intro p q hp hq x hx
    rw [map_add,hp x hx,hq x hx,add_zero])) (fun x _ => map_zero _)) (by
    intro p q hq x hx
    rw [smul_eq_mul,map_mul,hq x hx,mul_zero])

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordHeight



section SourceMatrixDifferential
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def deltaSlot (i : MatrixSlot m) : Module.Dual ℂ (Square m) where
  toFun Y := if i.1 then Y i.2.1 i.2.2 else -Y i.2.1 i.2.2
  map_add' a b := by split <;> simp [add_comm]
  map_smul' c a := by split <;> simp

def baseSlot (i : MatrixSlot m) := entriesInv (1 : GLPoints m ℂ) i

def lineSlots (Y : Square m) (t : ℂ) (i : MatrixSlot m) := baseSlot i + t * deltaSlot i Y

theorem line_slots_deriv (Y : Square m) (i : MatrixSlot m) :
    HasDerivAt (fun t => lineSlots Y t i) (deltaSlot i Y) 0 := by
  simpa only [lineSlots,zero_add,one_mul] using (hasDerivAt_const (𝕜 := ℂ) 0 (baseSlot i)).fun_add
    ((hasDerivAt_id' (0 : ℂ)).mul_const (deltaSlot i Y))

theorem diff_exists (p : Reg m ℂ) : ∃ l : Module.Dual ℂ (Square m), ∀ Y,
    HasDerivAt (fun t => eval (lineSlots Y t) p) (l Y) 0 := by
  obtain ⟨l,h⟩ := UniCurve.first_order p baseSlot deltaSlot
  exact ⟨l,fun Y => h Y (lineSlots Y) (by funext i; simp [lineSlots]) (line_slots_deriv Y)⟩

def matrixDiff (p : Reg m ℂ) := (diff_exists p).choose

theorem matrix_diff (p : Reg m ℂ) (Y : Square m) :
    HasDerivAt (fun t => eval (lineSlots Y t) p) (matrixDiff p Y) 0 := (diff_exists p).choose_spec Y

def lieSpace : Submodule ℂ (Square m) :=
  ⨅ p : matrixIdeal J, LinearMap.ker (matrixDiff p.val)

theorem mem_lieSpace (Y : Square m) :
    Y ∈ lieSpace J ↔ ∀ p ∈ matrixIdeal J, matrixDiff p Y = 0 := by
  simp only [lieSpace,Submodule.mem_iInf,LinearMap.mem_ker,Subtype.forall]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixDifferential



section SourceCurveLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem diff_curve (p : Reg m ℂ) (Y : Square m) (f : ℂ → MatrixSlot m → ℂ)
    (h0 : f 0 = baseSlot) (h : ∀ i, HasDerivAt (fun t => f t i) (deltaSlot i Y) 0) :
    HasDerivAt (fun t => eval (f t) p) (matrixDiff p Y) 0 := by
  obtain ⟨l,hl⟩ := UniCurve.first_order p baseSlot deltaSlot
  have el : matrixDiff p Y = l Y := (matrix_diff p Y).unique
    (hl Y (lineSlots Y) (by funext i; simp [lineSlots]) (line_slots_deriv Y))
  rw [el]
  exact hl Y f h0 h

theorem zero_slope {v : ℂ} {f : ℂ → ℂ} (h : HasDerivAt f v 0) (e : ∀ t, f t = 0) : v = 0 := by
  rw [show f = fun _ => 0 from funext e] at h
  exact h.unique (hasDerivAt_const _ _)

theorem slots_lie (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (Y : Square m)
    (a : ∀ i, HasDerivAt (fun t => entriesInv (u t) i) (deltaSlot i Y) 0) :
    Y ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  have k := diff_curve p Y (fun t => entriesInv (u t)) (by rw [h0]; rfl) a
  apply zero_slope k
  change ∀ x ∈ J, eval (entriesInv x) p = 0 at hp
  exact fun t => hp _ (hu t)

open scoped Matrix.Norms.Operator
theorem curve_lie (u : ℂ → GLPoints m ℂ) (hu : ∀ z, u z ∈ J)
    (h0 : u 0 = 1) (hi : ∀ z, (u z)⁻¹ = u (-z)) (Y : Square m)
    (hd : HasDerivAt (fun z => (u z).val) Y 0) : Y ∈ lieSpace J := by
  have h (i j : Fin m) : HasDerivAt (fun z => (u z).val i j) (Y i j) 0 := by
    change HasDerivAt (fun z i j => (u z).val i j) (fun i j => Y i j) 0 at hd
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  apply slots_lie J u hu h0 Y
  intro i
  ·
    rcases i with ⟨b,i,j⟩
    cases b
    · change HasDerivAt (fun t => ((u t)⁻¹).val i j) (-Y i j) 0
      simp_rw [hi]
      have k : HasDerivAt (fun z => (u z).val i j) (Y i j) (-0) := by
        rw [neg_zero]
        exact h i j
      simpa [Function.comp_def] using k.comp 0 (hasDerivAt_id' (0 : ℂ)).fun_neg
    · exact h i j
end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCurveLie



section SourceConjugateSlots
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

def conjSlots (g : GLPoints m ℂ) (i : MatrixSlot m) : Reg m ℂ :=
  ∑ k, (∑ j, C (g.val i.2.1 j) * X (i.1,j,k)) * C ((g⁻¹).val k i.2.2)

def actMatrix (g : GLPoints m ℂ) (Y : Square m) := g.val * Y * (g⁻¹).val

def readBlock (p : MatrixSlot m → ℂ) (b : Bool) : Square m := Matrix.of fun i j => p (b,i,j)

theorem conj_eval (p : MatrixSlot m → ℂ) (g : GLPoints m ℂ) (q : Reg m ℂ) :
    eval p (bind₁ (conjSlots g) q) =
    eval (fun i => actMatrix g (readBlock p i.1) i.2.1 i.2.2) q := by
  have e (i : MatrixSlot m) :
      eval p (conjSlots g i) = actMatrix g (readBlock p i.1) i.2.1 i.2.2 := by
    simp [conjSlots,actMatrix,readBlock,Matrix.mul_apply]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ p (conjSlots g) q

theorem line_conj_eval (Y : Square m) (t : ℂ) (g : GLPoints m ℂ) (q : Reg m ℂ) :
    eval (lineSlots Y t) (bind₁ (conjSlots g) q) =
      eval (lineSlots (actMatrix g Y) t) q := by
  have e (b : Bool) : readBlock (lineSlots Y t) b =
      1 + t • (if b then Y else -Y) := by
    ext i j
    cases b <;> simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
  rw [conj_eval]
  congr 2
  funext i
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [e,actMatrix,Matrix.mul_add,Matrix.add_mul,
    lineSlots,baseSlot,entriesInv,deltaSlot]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceConjugateSlots



section SourceLieConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} (J : Subgroup (GLPoints m ℂ))

theorem conjugate_ideal (g : GLPoints m ℂ) (hg : g ∈ J) (p : Reg m ℂ)
    (hp : p ∈ matrixIdeal J) : bind₁ (conjSlots g) p ∈ matrixIdeal J := by
  intro x hx
  rw [conj_eval]
  have e : (fun i : MatrixSlot m => actMatrix g (readBlock (entriesInv x) i.1) i.2.1 i.2.2) =
      entriesInv (g*x*g⁻¹) := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b
    · change (g.val * (x⁻¹).val * (g⁻¹).val) i j = ((g*x*g⁻¹)⁻¹).val i j
      rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
      rfl
    · rfl
  rw [e]
  exact hp _ (J.mul_mem (J.mul_mem hg hx) (J.inv_mem hg))

theorem lie_conjugate (g : GLPoints m ℂ) (hg : g ∈ J) (Y : Square m) (hy : Y ∈ lieSpace J) :
    actMatrix g Y ∈ lieSpace J := by
  rw [mem_lieSpace] at hy ⊢
  intro p hp
  have h := matrix_diff (bind₁ (conjSlots g) p) Y
  rw [hy _ (conjugate_ideal J g hg p hp)] at h
  simp_rw [line_conj_eval] at h
  exact (matrix_diff _ _).unique h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLieConjugate



section SourceOrbitExpansion
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)


theorem orbit_expansion (Y : Square m) (i j : Fin m) :
    ∃ (s : Finset (Weight r)) (c : Weight r → ℂ), ∀ t,
      actMatrix (T.t t) Y i j = ∑ b ∈ s, c b * weightCharacter ℂ b t := by
  have h : (fun t => actMatrix (T.t t) Y i j) ∈ weightSpan ℂ r := by
    simp only [actMatrix,Matrix.mul_apply]
    apply weight_sum
    intro l
    refine weightSpan.mul ?_ (T.entries_span (false,l,j))
    apply weight_sum
    intro k
    exact weightSpan.mul (T.entries_span (true,i,k)) (weight_const (Y k l))
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨c.support,c,?_⟩
  intro t
  simpa only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using (congrFun hc t).symm

structure OrbitExpansion (Y : Square m) where
  support : Finset (Weight r)
  coeff : Weight r → Square m
  expand : ∀ t i j, actMatrix (T.t t) Y i j =
    ∑ a ∈ support, coeff a i j * weightCharacter ℂ a t

def orbitExpansion (Y : Square m) : OrbitExpansion T Y := by
  classical
  let I (i j : Fin m) := (orbit_expansion T Y i j).choose
  let c (i j : Fin m) := (orbit_expansion T Y i j).choose_spec.choose
  let S := Finset.univ.biUnion (fun i => Finset.univ.biUnion (I i))
  refine ⟨S,fun a => Matrix.of fun i j => if a ∈ I i j then c i j a else 0,?_⟩
  intro t i j
  have e := (orbit_expansion T Y i j).choose_spec.choose_spec t
  change actMatrix (T.t t) Y i j = ∑ a ∈ I i j, c i j a * weightCharacter ℂ a t at e
  rw [e]
  have hs : I i j ⊆ S := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩
  simp only [Matrix.of_apply,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show S.filter (fun a => a ∈ I i j) = I i j from Finset.ext fun a =>
    Finset.mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩]


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitExpansion



section SourceOrbitComponents
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable {Y : Square m} (A : OrbitExpansion T Y)

theorem OrbitExpansion.matrix_sum (t : SplitPoints r ℂ) :
    actMatrix (T.t t) Y = ∑ b ∈ A.support, (weightCharacter ℂ b t) • A.coeff b := by
  ext i j
  rw [Matrix.sum_apply,A.expand]
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem OrbitExpansion.total : Y = ∑ b ∈ A.support, A.coeff b := by
  simpa [actMatrix] using A.matrix_sum 1

theorem OrbitExpansion.zero (f : Weight r → ℂ)
    (h : ∀ t, ∑ b ∈ A.support, f b * weightCharacter ℂ b t = 0)
    (b : Weight r) (hb : b ∈ A.support) : f b = 0 := by
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  refine linearIndependent_iff'.mp hi A.support f ?_ b hb
  funext s
  simpa only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h s

theorem OrbitExpansion.in_lie (hy : Y ∈ lieSpace J) (b : Weight r) (hb : b ∈ A.support) :
    A.coeff b ∈ lieSpace J := by
  rw [mem_lieSpace]
  intro p hp
  apply A.zero (fun a => matrixDiff p (A.coeff a)) _ b hb
  intro t
  have h := (mem_lieSpace J _).mp (lie_conjugate J _ (T.inside ⟨t,rfl⟩) Y hy) p hp
  rw [A.matrix_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOrbitComponents



section SourceTorusOrbitWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
  {Y : Square m} (A : OrbitExpansion T Y)

theorem OrbitExpansion.eigen (t : SplitPoints r ℂ) (b : Weight r) (hb : b ∈ A.support) :
    actMatrix (T.t t) (A.coeff b) = (wtEval b t : ℂ) • A.coeff b := by
  let f := LinearMap.mulLeftRight ℂ ((T.t t).val,((T.t t)⁻¹).val)
  have e (s : SplitPoints r ℂ) : f (actMatrix (T.t s) Y) = actMatrix (T.t (t*s)) Y := by
    rw [map_mul]
    change (T.t t).val * actMatrix (T.t s) Y * ((T.t t)⁻¹).val = _
    simp only [actMatrix,mul_inv_rev,Units.val_mul,mul_assoc]
  have he (l : Module.Dual ℂ (Square m)) :
      l (f (A.coeff b)) - l (A.coeff b) * weightCharacter ℂ b t = 0 := by
    apply A.zero (fun i => l (f (A.coeff i)) - l (A.coeff i) * weightCharacter ℂ i t) _ b hb
    intro s
    have h := congrArg l (e s)
    rw [A.matrix_sum,A.matrix_sum] at h
    simp only [map_sum,map_smul,smul_eq_mul,map_mul] at h
    simp only [sub_mul,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans (Finset.sum_congr rfl ?_))
    · intro i _;exact mul_comm _ _
    · intro i _;ring
  apply (Module.finBasis ℂ (Square m)).repr.injective
  ext i
  let l := (Module.finBasis ℂ (Square m)).coord i
  change l (f (A.coeff b)) = l (_ • _)
  rw [map_smul,smul_eq_mul,mul_comm]
  exact sub_eq_zero.mp (he l)


end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusOrbitWeight



section SourceLieTangent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

def testSlot (l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) : Reg m ℂ :=
  ∑ i, ∑ j, X (true,i,j) * C (l (lin (Matrix.single i j 1)))

theorem eval_testSlot (v : MatrixSlot m → ℂ) (l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ))) :
    eval v (testSlot l) = l (lin (readBlock v true)) := by
  let M := readBlock v true
  have e : M = ∑ i, ∑ j, (M i j) • Matrix.single i j (1 : ℂ) := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  change _ = l (lin M)
  rw [e]
  simp only [testSlot,map_sum,map_mul,eval_X,eval_C,lin,map_smul,smul_eq_mul]
  rfl

theorem eval_test_poly (v : MatrixSlot m → ℂ) (p : MatrixTest (Fin m → ℂ)) :
    eval v (bind₁ testSlot p) = test p (lin (readBlock v true)) := by
  simpa only [aeval_eq_eval,eval_testSlot,test] using aeval_bind₁ v testSlot p

theorem lie_tangent (h : Y ∈ lieSpace (neutral B)) : Tangent B.J (lin Y) := by
  intro p hp
  have k : bind₁ testSlot p ∈ matrixIdeal (neutral B) := by
    intro x hx
    rw [eval_test_poly]
    exact hp (asGL m x) hx
  have hd := matrix_diff (bind₁ testSlot p) Y
  rw [(mem_lieSpace _ _).mp h _ k] at hd
  have e (t : ℂ) : readBlock (lineSlots Y t) true = 1 + t • Y := by
    ext i j
    simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
  simpa only [eval_test_poly,e,lin,map_add,map_one,map_smul] using hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceLieTangent



section SourceZeroWeightLie
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

def expMatrix (Y : Square m) (z : ℂ) :=
  (asGL m).symm (exponentialUnit (lin Y) z)

open scoped Matrix.Norms.Operator
theorem expMatrix_deriv (Y : Square m) :
    HasDerivAt (fun z => (expMatrix Y z).val) Y 0 := by
  let l (i j : Fin m) : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ)) :=
    (deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  have e (i j : Fin m) (z : ℂ) :
      l i j (expLine (lin Y) z) = (expMatrix Y z).val i j := rfl
  have k (i j : Fin m) : l i j (lin Y) = Y i j := by
    change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' Y)) i j = _
    rw [AlgEquiv.symm_apply_apply]
  change HasDerivAt (fun z i j => (expMatrix Y z).val i j) (fun i j => Y i j) 0
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simpa only [e,k] using expLine_velocity (lin Y) (l i j)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceZeroWeightLie



section SourceExpTruncated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem op_pow (Y : Module.End ℂ V) (n : ℕ) : toOp (Y^n) = toOp Y ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    rfl

theorem exp_truncated (Y : Module.End ℂ V) (n : ℕ) (h : Y^n = 0) (z : ℂ) :
    expLine Y z = truncated n Y z := by
  apply toOp.injective
  change NormedSpace.exp (z • toOp Y) = _
  simp only [NormedSpace.exp_eq_tsum ℂ]
  rw [tsum_eq_sum (s := Finset.range n)]
  · unfold truncated
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,op_pow,smul_pow,smul_smul,div_eq_mul_inv,mul_comm]
  · intro i hi
    have e := pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) h
    rw [smul_pow,← op_pow,e,map_zero,smul_zero,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpTruncated



section SourceReadTruncated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem penultimate {A : Type} [MonoidWithZero A] {x : A} (hx : x ≠ 0)
    (hn : IsNilpotent x) : ∃ k : ℕ, x^(k+1) ≠ 0 ∧ x^(k+2) = 0 := by
  obtain ⟨n,hn⟩ := hn
  suffices ∀ j : ℕ, x^(j+1) = 0 → ∃ k : ℕ, x^(k+1) ≠ 0 ∧ x^(k+2) = 0 from
    this n (by rw [pow_succ,hn,zero_mul])
  intro j
  induction j with
  | zero => simp [hx]
  | succ j ih =>
    intro e
    by_cases h : x^(j+1) = 0
    · exact ih h
    · exact ⟨j,h,e⟩

theorem read_truncated {V : Type} [AddCommGroup V] [Module ℂ V]
    (D : Module.End ℂ V) (hd : D ≠ 0) (hn : IsNilpotent D) (n : ℕ) (h : 2 ≤ n) :
    ∃ (l : Module.Dual ℂ (Module.End ℂ V)) (a b : ℂ), ∀ z : ℂ,
      (l (truncated n D z) - a) * b = z := by
  obtain ⟨k,hk,he⟩ := penultimate hd hn
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ _).mp hk)
  let f : Module.Dual ℂ (Module.End ℂ V) := l.comp (LinearMap.mulRight ℂ (D^k))
  refine ⟨f,l (D^k),(l (D^(k+1)))⁻¹,?_⟩
  intro z
  change (l (truncated n D z * D^k) - _) * _ = _
  rw [exponential_top_term D z n k h he,map_add,map_smul,add_sub_cancel_left,
    smul_eq_mul,mul_assoc,mul_inv_cancel₀ hl,mul_one]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReadTruncated



section SourceExpPolynomialRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem exp_lin (Y : Square m) (z : ℂ) : lin (expMatrix Y z).val = expLine (lin Y) z := by
  exact congrArg Units.val ((asGL m).apply_symm_apply (exponentialUnit (lin Y) z))

theorem exp_polynomial (h : IsNilpotent Y) (i j : Fin m) :
    ∃ p : Polynomial ℂ, ∀ z, (expMatrix Y z).val i j = p.eval z := by
  obtain ⟨n,hn⟩ := h.map (Matrix.toLinAlgEquiv' (R := ℂ))
  let l : Module.Dual ℂ (Module.End ℂ (Fin m → ℂ)) :=
    (deltaSlot (true,i,j)).comp Matrix.toLinAlgEquiv'.symm.toLinearMap
  obtain ⟨p,hp⟩ := (Conjectures.GeneralizedRamanujan.TruncatedRootCoordinates _
    (lin Y) (n+2) (by omega) l).1
  refine ⟨p,?_⟩
  intro z
  have e : l (lin (expMatrix Y z).val) = (expMatrix Y z).val i j := by
    change (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' _)) i j = _
    rw [AlgEquiv.symm_apply_apply]
  rw [← e,exp_lin,exp_truncated _ (n+2) (pow_eq_zero_of_le (by omega) hn)]
  exact hp z

theorem exp_inverse_polynomial (hy : Y ≠ 0) (h : IsNilpotent Y) :
    ∃ q : MvPolynomial (Fin m × Fin m) ℂ, ∀ z,
      eval (fun i => (expMatrix Y z).val i.1 i.2) q = z := by
  have e : lin Y ≠ 0 := (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr hy
  have k : IsNilpotent (lin Y) := h.map Matrix.toLinAlgEquiv'
  obtain ⟨n,hn⟩ := k
  obtain ⟨l,a,b,hl⟩ := read_truncated _ e ⟨n,hn⟩ (n+2) (by omega)
  refine ⟨(rename Prod.snd (testSlot l) - C a) * C b,?_⟩
  intro z
  rw [map_mul,map_sub,eval_C,eval_C,eval_rename,eval_testSlot]
  change (l (lin (expMatrix Y z).val) - a) * b = z
  rw [exp_lin,exp_truncated _ (n+2) (pow_eq_zero_of_le (by omega) hn)]
  exact hl z

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpPolynomialRoot



section SourceExpConjugate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem exp_conjugate (h : IsNilpotent Y) (g : GLPoints m ℂ)
    (c : ℂ) (hc : actMatrix g Y = c • Y) (z : ℂ) :
    g * expMatrix Y z * g⁻¹ = expMatrix Y (c*z) := by
  have e : conjMap (asGL m g) (lin Y) = c • lin Y := by
    unfold actMatrix at hc
    have k := congrArg (Matrix.toLinAlgEquiv' (R := ℂ)) hc
    rw [map_mul,map_mul,map_smul] at k
    exact k
  obtain ⟨n,hn⟩ := h.map (Matrix.toLinAlgEquiv' (R := ℂ))
  apply (asGL m).injective
  rw [map_mul,map_mul,map_inv]
  apply Units.ext
  change conjMap (asGL m g) (lin (expMatrix Y z).val) = lin (expMatrix Y (c*z)).val
  rw [exp_lin,exp_lin,exp_truncated _ n hn,exp_truncated _ n hn,conjugate_truncated,e]
  unfold truncated
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_pow,smul_smul,mul_pow]
  congr 1
  ring

theorem exp_velocity (Y : Square m) : velocity (expMatrix Y) = Y := by
  have k := expMatrix_deriv Y
  change HasDerivAt (fun z i j => (expMatrix Y z).val i j) (fun i j => Y i j) 0 at k
  ext i j
  exact (hasDerivAt_pi.mp (hasDerivAt_pi.mp k i) j).deriv

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpConjugate



section SourceWeightRootMap
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
open MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {Y : Square m}

theorem nonzero_weight_root (hy : Y ∈ lieSpace (neutral B)) (hne : Y ≠ 0)
    (b : Weight r) (hb : b ≠ 0)
    (he : ∀ t, actMatrix (T.t t) Y = (wtEval b t : ℂ) • Y) :
    RootMap T (neutral B) b (expMatrix Y) := by
  have hn : IsNilpotent Y := by
    obtain ⟨t,e⟩ := weight_onto hb (Units.mk0 (1/2 : ℂ) (by norm_num))
    have k := he t
    rw [e,Units.val_mk0] at k
    exact scaledNilpotent (T.t t) Y (1/2) (by norm_num) (by norm_num) k
  refine ⟨hb,?_,?_,?_,exp_polynomial hn,exp_inverse_polynomial hne hn,
    fun t => exp_conjugate hn _ _ (he t)⟩
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro x y
    unfold expMatrix
    rw [← map_mul]
    exact congrArg (asGL m).symm (Units.ext (expLine_add (lin Y) x y))
  · intro z
    change asGL m (expMatrix Y z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed (lie_tangent hy) z

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWeightRootMap



section SourceNoOppositeSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing



def SupportsTriple (T : TorusChart r (neutral B)) (b : Weight r) (u : ℂ → GLPoints m ℂ) :=
  ∃ (v : ℂ → GLPoints m ℂ) (a : ℂ), RootMap T (neutral B) (-b) v ∧
    IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v)

theorem triple_scale (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) {a : ℂ}
    (hs : IsSl2Triple ⁅velocity u,a • velocity v⁆ (velocity u) (a • velocity v)) :
    ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u := by
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  refine ⟨d,?_,hd⟩
  intro he
  have h := hs.lie_h_e_smul ℂ
  rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
    LieRing.of_associative_ring_bracket,hd,he,zero_smul,smul_zero] at h
  exact smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (velocity_nonzero hu) h.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNoOppositeSolvable



section SourceTraceWeights
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding zpow_add mul_inv_rev
open Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing



theorem tangent_to_lie {Y : Square m} (h : Tangent B.J (lin Y)) :
    Y ∈ lieSpace (neutral B) := by
  apply curve_lie _ (expMatrix Y) _ _ _ _ (expMatrix_deriv Y)
  · intro z
    change asGL m (expMatrix Y z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed h z
  · have e : exponentialUnit (lin Y) 0 = 1 := Units.ext (expLine_zero _)
    rw [expMatrix,e,map_one]
  · intro z
    rw [expMatrix,expMatrix,← map_inv]
    exact congrArg (asGL m).symm (Units.ext rfl)

def rootTrace (X Y : Square m) := LinearMap.trace ℂ _ (lin X * lin Y)

theorem rootTrace_conj (g : GLPoints m ℂ) (X Y : Square m) :
    rootTrace (actMatrix g X) (actMatrix g Y) = rootTrace X Y := by
  unfold rootTrace lin
  rw [← map_mul,← map_mul,show actMatrix g X * actMatrix g Y = actMatrix g (X*Y) by
    simp only [actMatrix,mul_assoc]; rw [← mul_assoc (g⁻¹).val g.val,Units.inv_mul,one_mul]]
  rw [actMatrix,map_mul Matrix.toLinAlgEquiv',map_mul Matrix.toLinAlgEquiv',LinearMap.trace_mul_comm ℂ _ (Matrix.toLinAlgEquiv' (g⁻¹).val),
    ← mul_assoc,← map_mul,Units.inv_mul,map_one,one_mul]

theorem trace_weights {x y : Weight r} {X Y : Square m}
    (hx : ∀ t, actMatrix (T.t t) X = (wtEval x t : ℂ) • X)
    (hy : ∀ t, actMatrix (T.t t) Y = (wtEval y t : ℂ) • Y)
    (h : rootTrace X Y ≠ 0) : y = -x := by
  by_contra he
  have hn : x+y ≠ 0 := fun e => he (eq_neg_of_add_eq_zero_right e)
  obtain ⟨t,ht⟩ := weight_onto hn (Units.mk0 (2 : ℂ) (by norm_num))
  have eq : (wtEval x t : ℂ) * (wtEval y t : ℂ) = 2 := by
    rw [← Units.val_mul,← show wtEval (x+y) t = wtEval x t * wtEval y t by
      simp [wtEval,zpow_add,Finset.prod_mul_distrib],ht]; rfl
  have k := rootTrace_conj (T.t t) X Y
  rw [hx,hy] at k
  unfold rootTrace lin at k
  rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,eq,map_smul,two_smul] at k
  exact h (add_left_cancel (k.trans (add_zero _).symm))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceWeights



section SourceTraceToTriple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing



theorem trace_to_triple (hu : RootMap T (neutral B) b u)
    {Y : Square m} (hy : Y ∈ lieSpace (neutral B)) (h : rootTrace (velocity u) Y ≠ 0) :
    SupportsTriple T b u := by
  let A := orbitExpansion T Y
  have hex : ∃ y ∈ A.support, rootTrace (velocity u) (A.coeff y) ≠ 0 := by
    by_contra! e
    apply h
    rw [A.total]
    unfold rootTrace lin
    rw [map_sum,Finset.mul_sum,map_sum]
    exact Finset.sum_eq_zero e
  obtain ⟨y,hys,he⟩ := hex
  have eq := trace_weights (T := T) (x := b) (velocity_weight hu) (fun t => A.eigen t y hys) he
  subst y
  have hn : A.coeff (-b) ≠ 0 := by
    intro hz
    apply he
    simp [rootTrace,lin,hz]
  have hv := nonzero_weight_root (A.in_lie hy _ hys) hn _ (neg_ne_zero.mpr hu.1)
    (fun t => A.eigen t _ hys)
  have ht := root_trace_scale hu hv (by rw [exp_velocity]; exact he)
  obtain ⟨a,hsl,_⟩ := root_sl2 hu hv ht
  exact ⟨_,a,hv,hsl⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceToTriple



section SourceTraceZeroSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem trace_zero_solvable (L : LieSubalgebra ℂ (Module.End ℂ V))
    (ht : LieModule.traceForm ℂ L V = 0) : LieAlgebra.IsSolvable L := by
  let I := derivedSeries ℂ L 1
  have hn : LieModule.IsNilpotent I V := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero ht
  have hi : LieRing.IsNilpotent I := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
    intro x
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (I : LieSubalgebra ℂ L)
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).mp hn x
  obtain ⟨k,hk⟩ := LieAlgebra.IsSolvable.solvable ℂ I
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  apply LieAlgebra.IsSolvable.mk (R := ℂ) (k := k+1)
  change derivedSeriesOfIdeal ℂ L (k+1) ⊤ = ⊥
  rw [derivedSeriesOfIdeal_add]
  exact hk

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceZeroSolvable



section SourceTraceKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

variable (J : Subgroup (Module.End ℂ V)ˣ)

def tangentSpace : Submodule ℂ (Module.End ℂ V) :=
  (Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J).choose

omit [Module.Finite ℂ V] in
theorem tangentSpace_spec (X : Module.End ℂ V) : X ∈ tangentSpace J ↔ Tangent J X :=
  (Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J).choose_spec X

def traceKernel : LieSubalgebra ℂ (Module.End ℂ V) :=
  LieSubalgebra.mk (Submodule.mk (AddSubmonoid.mk (AddSubsemigroup.mk ({X | Tangent J X ∧ ∀ Y, Tangent J Y → trace ℂ V (X*Y) = 0}) (by
    rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨(tangentSpace_spec J _).mp ((tangentSpace J).add_mem
      ((tangentSpace_spec J _).mpr hx) ((tangentSpace_spec J _).mpr hy)),?_⟩
    intro Z hz
    rw [add_mul,map_add,ex Z hz,ey Z hz,add_zero])) (⟨(tangentSpace_spec J _).mp (Submodule.zero_mem _),fun _ _ => by simp⟩)) (by
    rintro c X ⟨hx,ex⟩
    refine ⟨(tangentSpace_spec J _).mp ((tangentSpace J).smul_mem c
      ((tangentSpace_spec J _).mpr hx)),?_⟩
    intro Z hz
    rw [smul_mul_assoc,map_smul,ex Z hz,smul_zero])) (by
    rintro X Y ⟨hx,ex⟩ ⟨hy,_⟩
    refine ⟨Conjectures.GeneralizedRamanujan.TangentCommutator _ J X Y hx hy,?_⟩
    intro Z hz
    have e := ex _ (Conjectures.GeneralizedRamanujan.TangentCommutator _ J Y Z hy hz)
    rw [mul_sub,map_sub] at e
    rw [LieRing.of_associative_ring_bracket,sub_mul,map_sub,mul_assoc,mul_assoc,
      trace_mul_comm ℂ Y,mul_assoc]
    exact e)

theorem traceKernel_solvable : LieAlgebra.IsSolvable (traceKernel J) := by
  apply trace_zero_solvable
  ext X Y
  exact X.property.2 _ Y.property.1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceKernel



section SourceKernelProducts
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

def NilProducts : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSolvable L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (l : List L), Module.finrank ℂ V ≤ l.length →
    (∀ x ∈ l, IsNilpotent (LieModule.toEnd ℂ L V x)) →
    (l.map (LieModule.toEnd ℂ L V)).prod = 0

omit [Module.Finite ℂ V] in
theorem kernel_conj {J : Subgroup (Module.End ℂ V)ˣ} {X : Module.End ℂ V}
    (h : X ∈ traceKernel J) (g : (Module.End ℂ V)ˣ) (hg : g ∈ J) :
    conjMap g X ∈ traceKernel J := by
  refine ⟨tangent_inner hg h.1,fun Y hy => ?_⟩
  have he := h.2 _ (tangent_inner (J.inv_mem hg) hy)
  simp only [conj_apply,inv_inv,mul_assoc] at he ⊢
  rw [trace_mul_comm ℂ g.val,mul_assoc,mul_assoc]
  exact he

theorem kernel_products (np : NilProducts) (J : Subgroup (Module.End ℂ V)ˣ)
    (l : List (Module.End ℂ V)) (hl : Module.finrank ℂ V ≤ l.length)
    (h : ∀ X ∈ l, X ∈ traceKernel J ∧ IsNilpotent X) : l.prod = 0 := by
  have := traceKernel_solvable J
  let a : List (traceKernel J) := l.attach.map fun x => ⟨x.val,(h _ x.property).1⟩
  have e : a.map (LieModule.toEnd ℂ (traceKernel J) V) = l := by
    change (l.attach.map _).map _ = _
    rw [List.map_map]
    change l.attach.map Subtype.val = l
    simp
  rw [← e]
  apply np
  · simpa [a] using hl
  intro x hx
  exact (h _ (e ▸ List.mem_map_of_mem (f := LieModule.toEnd ℂ (traceKernel J) V) hx)).2

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceKernelProducts



section SourceNullPower
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration

def nullGenerator (B : MatrixFrame F m) (X : Square m) :=
  lin X ∈ traceKernel B.J ∧ IsNilpotent X

def nullPower (B : MatrixFrame F m) (k : ℕ) : Submodule ℂ (Square m) :=
  Submodule.span ℂ {X | ∃ l : List (Square m), k ≤ l.length ∧
    (∀ Y ∈ l, nullGenerator B Y) ∧ l.prod = X}

theorem nullPower_mul {X Y : Square m} {i j : ℕ}
    (h : X ∈ nullPower B i) (k : Y ∈ nullPower B j) :
    X*Y ∈ nullPower B (i+j) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,pl,rfl⟩ := hx
    induction k using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s,hs,ps,rfl⟩ := hy
      exact Submodule.subset_span ⟨l++s,by rw [List.length_append]; omega,
        fun z hz => (List.mem_append.mp hz).elim (pl z) (ps z), List.prod_append⟩
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add]; exact Submodule.add_mem _ p q
    | smul c _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ c p
  | zero => simp
  | add _ _ _ _ p q => rw [add_mul]; exact Submodule.add_mem _ p q
  | smul c _ _ p => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c p

theorem nullPower_vanish (np : NilProducts) {X : Square m} (h : X ∈ nullPower B m) :
    X = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,pl,rfl⟩ := hx
    let e := Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)
    apply e.injective
    rw [map_zero,map_list_prod]
    apply kernel_products np B.J
    · simpa using hl
    intro Y hy
    obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp hy
    exact ⟨(pl _ hz).1,(pl _ hz).2.map e⟩
  | zero => rfl
  | add _ _ _ _ p q => simp [p,q]
  | smul c _ _ p => simp [p]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullPower



section SourceNullGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding zpow_add mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem nullPower_mono {i j : ℕ} (h : i ≤ j) : nullPower B j ≤ nullPower B i := by
  apply Submodule.span_mono
  rintro _ ⟨l,k,hl,rfl⟩
  exact ⟨l,h.trans k,hl,rfl⟩

theorem nullPower_nilpotent (np : NilProducts) {X : Square m} (h : X ∈ nullPower B 1) :
    IsNilpotent X := by
  have he (k : ℕ) : X^k ∈ nullPower B k := by
    induction k with
    | zero => exact Submodule.subset_span ⟨[],le_rfl,by simp,by simp⟩
    | succ k ih => rw [pow_succ]; exact nullPower_mul ih h
  exact ⟨m,nullPower_vanish np (he m)⟩

theorem nullPower_mult_step {X Y : Square m} (h : X - 1 ∈ nullPower B 1)
    (k : Y - 1 ∈ nullPower B 1) : X*Y - 1 ∈ nullPower B 1 := by
  have he := nullPower_mono (by decide : 1 ≤ 1+1) (nullPower_mul h k)
  rw [show X*Y - 1 = (X-1)*(Y-1) + (X-1) + (Y-1) by noncomm_ring]
  exact Submodule.add_mem _ (Submodule.add_mem _ he h) k

def nullGroup (B : MatrixFrame F m) : Subgroup (GLPoints m ℂ) where
  carrier := {g | g ∈ neutral B ∧ g.val - 1 ∈ nullPower B 1 ∧
    (g⁻¹).val - 1 ∈ nullPower B 1}
  one_mem' := ⟨Subgroup.one_mem _,by simp,by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨(neutral B).mul_mem hx.1 hy.1,
    nullPower_mult_step hx.2.1 hy.2.1,by
      rw [mul_inv_rev]; exact nullPower_mult_step hy.2.2 hx.2.2⟩
  inv_mem' := fun {x} hx => ⟨(neutral B).inv_mem hx.1,hx.2.2,by rw [inv_inv]; exact hx.2.1⟩

theorem null_unipotent (np : NilProducts) : AllUnipotent (nullGroup B) :=
  fun _ hx => nullPower_nilpotent np hx.2.1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullGroup



section SourceNullClosed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
theorem closed_linear_test (L : Subgroup (GLPoints m ℂ)) (S : Submodule ℂ (Square m))
    (h : ∀ g ∈ L, g.val - 1 ∈ S) (x : GLPoints m ℂ)
    (hx : ∀ p : Reg m ℂ, (∀ g ∈ L, eval (entriesInv g) p = 0) → eval (entriesInv x) p = 0) :
    x.val - 1 ∈ S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),Submodule.mem_dualCoannihilator]
  intro l hl
  let p := testSlot (l.comp Matrix.toLinAlgEquiv'.symm.toLinearMap) - C (l 1)
  have e (g : GLPoints m ℂ) : eval (entriesInv g) p = l (g.val - 1) := by
    unfold p
    rw [map_sub,eval_testSlot,eval_C,map_sub]
    change l (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' g.val)) - _ = _
    rw [AlgEquiv.symm_apply_apply]
  rw [← e]
  apply hx
  intro g hg
  rw [e]
  exact ((Submodule.mem_dualAnnihilator l).mp hl) _ (h g hg)

theorem null_closed (hc : ZClosed (neutral B)) : ZClosed (nullGroup B) := by
  intro x hx
  refine ⟨hc x (fun p hp => hx p (fun y hy => hp y hy.1)),
    closed_linear_test (nullGroup B) _ (fun _ h => h.2.1) x hx,?_⟩
  apply closed_linear_test (nullGroup B) _ (fun _ h => h.2.1)
  intro p hp
  rw [← reverse_eval]
  apply hx
  intro y hy
  rw [reverse_eval]
  exact hp _ ((nullGroup B).inv_mem hy)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullClosed



section SourceNullNormal
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding zpow_add mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def innerSquare (g : GLPoints m ℂ) : Square m →+* Square m where
  toFun := actMatrix g
  map_one' := by simp [actMatrix]
  map_zero' := by simp [actMatrix]
  map_add' := by intros; simp [actMatrix,mul_add,add_mul]
  map_mul' X Y := by
    simp only [actMatrix,mul_assoc]
    rw [← mul_assoc (g⁻¹).val g.val,Units.inv_mul,one_mul]

theorem nullGenerator.inner {X : Square m} (h : nullGenerator B X)
    (g : GLPoints m ℂ) (hg : g ∈ neutral B) : nullGenerator B (innerSquare g X) := by
  refine ⟨?_,h.2.map (innerSquare g)⟩
  change lin (g.val * X * (g⁻¹).val) ∈ _
  unfold lin
  rw [map_mul,map_mul]
  exact kernel_conj h.1 (asGL m g) hg

theorem nullPower_inner {X : Square m} {k : ℕ} (h : X ∈ nullPower B k)
    (g : GLPoints m ℂ) (hg : g ∈ neutral B) : innerSquare g X ∈ nullPower B k := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,pl,rfl⟩ := hx
    rw [map_list_prod]
    refine Submodule.subset_span ⟨l.map (innerSquare g),by simpa using hl,?_,rfl⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (pl z hz).inner g hg
  | zero => simp
  | add _ _ _ _ p q => rw [map_add]; exact Submodule.add_mem _ p q
  | smul c x _ p =>
    change actMatrix g (c • x) ∈ _
    simp only [actMatrix, Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c p

theorem null_normal (B : MatrixFrame F m) : NormalIn (nullGroup B) (neutral B) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro g hg x hx
  have e (y : GLPoints m ℂ) (h : y.val - 1 ∈ nullPower B 1) :
      (g*y*g⁻¹).val - 1 ∈ nullPower B 1 := by
    have a := nullPower_inner h g hg
    rw [map_sub,map_one] at a
    exact a
  refine ⟨(neutral B).mul_mem ((neutral B).mul_mem hg hx.1) ((neutral B).inv_mem hg),e x hx.2.1,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact e _ hx.2.2

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullNormal



section SourceExpNullGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration PolynomialFlow

theorem exp_nullPower {X : Square m} (h : nullGenerator B X) (z : ℂ) :
    (expMatrix X z).val - 1 ∈ nullPower B 1 := by
  obtain ⟨d,hd⟩ := h.2.map (Matrix.toLinAlgEquiv' (R := ℂ))
  have e : (expMatrix X z).val =
      ∑ i ∈ Finset.range (d+1), (z^i / (i.factorial : ℂ)) • X^i := by
    apply Matrix.toLinAlgEquiv'.injective
    change lin (expMatrix X z).val = _
    rw [exp_lin,exp_truncated _ (d+1) (pow_eq_zero_of_le (by omega) hd)]
    simp only [truncated,map_sum,map_smul,map_pow]
  rw [e,Finset.sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨List.replicate (i+1) X,by simp,
    fun y hy => (List.mem_replicate.mp hy).2.symm ▸ h, List.prod_replicate _ _⟩

theorem exp_nullGroup {X : Square m} (h : nullGenerator B X) (z : ℂ) :
    expMatrix X z ∈ nullGroup B := by
  refine ⟨?_,exp_nullPower h z,?_⟩
  · change asGL m (expMatrix X z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed h.1.1 z
  have he : (expMatrix X z)⁻¹ = expMatrix X (-z) := by
    rw [expMatrix,expMatrix,← map_inv]
    exact congrArg (asGL m).symm (Units.ext rfl)
  rw [he]
  exact exp_nullPower h _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpNullGroup



section SourceReductiveHeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration PolynomialFlow
open scoped Matrix.Norms.Operator

def UnipotentIrr : Prop :=
  ∀ (m : ℕ) (H : Subgroup (GLPoints m ℂ)), AllUnipotent H → ZIrreducible H

theorem null_trivial (np : NilProducts) (ui : UnipotentIrr) (hr : GeomReductive (neutral B)) :
    nullGroup B = ⊥ := by
  have h : AllUnipotent (nullGroup B) := null_unipotent np
  exact hr.2.2 _ (null_closed hr.1) (ui _ _ h) (null_normal B) h

theorem null_zero (np : NilProducts) (ui : UnipotentIrr) (hr : GeomReductive (neutral B))
    {X : Square m} (hx : nullGenerator B X) : X = 0 := by
  have e (z : ℂ) : expMatrix X z = 1 := by
    have h := exp_nullGroup hx z
    rw [null_trivial np ui hr] at h
    exact Subgroup.mem_bot.mp h
  have hd := expMatrix_deriv X
  simp only [e,Units.val_one] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem reductive_triple (np : NilProducts) (ui : UnipotentIrr) (hr : GeomReductive (neutral B))
    {T : TorusChart r (neutral B)} {b : Weight r} {u : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) : SupportsTriple T b u := by
  by_contra h
  apply velocity_nonzero hu
  apply null_zero np ui hr
  refine ⟨⟨root_tangent hu,?_⟩,velocity_nilpotent hu⟩
  intro Y hy
  obtain ⟨Z,rfl⟩ := Matrix.toLinAlgEquiv'.surjective Y
  by_contra he
  exact h (trace_to_triple hu (tangent_to_lie hy) he)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductiveHeight



section SourceProjectionSpace
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}

def repConj (ρ : Γ →* Module.End ℂ V) : Γ →* Module.End ℂ (Module.End ℂ V) where
  toFun g := {
    toFun X := ρ g * X * ρ g⁻¹
    map_add' X Y := by rw [mul_add,add_mul]
    map_smul' c X := by simp }
  map_one' := by
    apply LinearMap.ext
    intro X
    change ρ 1 * X * ρ (1 : Γ)⁻¹ = X
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    change ρ (g*h) * X * ρ (g*h)⁻¹ = ρ g * (ρ h * X * ρ h⁻¹) * ρ g⁻¹
    rw [mul_inv_rev,map_mul,map_mul]
    simp only [mul_assoc]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceProjectionSpace



section SourcePairConj
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  {σ : (Fin 2 → inside G J) →* Module.End ℂ V}

variable [FiniteDimensional ℂ V]

def endRead (p : V × Dual ℂ V) : Dual ℂ (Module.End ℂ V) where
  toFun T := p.2 (T p.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem endRead_span : Submodule.span ℂ (Set.range (endRead (V := V))) = ⊤ := by
  apply span_dual
  intro T h
  apply LinearMap.ext
  intro v
  let b := finBasis ℂ V
  have he : b.repr (T v) = 0 := by
    ext i
    exact h (v,b.coord i)
  exact b.repr.injective (he.trans (map_zero b.repr).symm)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairConj



section SourcePairFactor
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  {σ : (Fin 2 → inside G J) →* Module.End ℂ V}

def RationalSingle (ρ : inside G J →* Module.End ℂ V) :=
  ∀ x : V, ∀ l : Dual ℂ V, ∃ f : regularTuples G 1,
    ∀ a : inside G J, f.val (fun _ => a.val) = l (ρ a x)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairFactor


