import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords


/-! Regular functions of several legs have finite-dimensional spaces of
right translates. The two sides of the product must be kept in the
opposite order on inverse matrix entries. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {X Y : Type}
def FiniteKernel (f : X → Y → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → X → ℂ) (b : I → Y → ℂ),
    ∀ x y, f x y = ∑ i, a i x * b i y

theorem FiniteKernel.sum {f g : X → Y → ℂ} (hf : FiniteKernel f) (hg : FiniteKernel g) :
    FiniteKernel (fun x y => f x y + g x y) := by
  obtain ⟨I,_,a,b,h⟩ := hf
  obtain ⟨J,_,c,d,k⟩ := hg
  refine ⟨I ⊕ J,inferInstance,Sum.elim a c,Sum.elim b d,fun x y => ?_⟩
  simp [Fintype.sum_sum_type,h,k]

theorem FiniteKernel.prod {f g : X → Y → ℂ} (hf : FiniteKernel f) (hg : FiniteKernel g) :
    FiniteKernel (fun x y => f x y * g x y) := by
  obtain ⟨I,_,a,b,h⟩ := hf
  obtain ⟨J,_,c,d,k⟩ := hg
  refine ⟨I × J,inferInstance,fun i x => a i.1 x * c i.2 x,
    fun i y => b i.1 y * d i.2 y,fun x y => ?_⟩
  dsimp only
  rw [h,k,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
theorem finite_mul_eval (u : X → A) (v : Y → A) (l : A →ₗ[ℂ] ℂ) :
    FiniteKernel (fun x y => l (u x * v y)) := by
  let e := Module.finBasis ℂ A
  refine ⟨_,inferInstance,fun i x => e.repr (u x) i,fun i y => l (e i * v y),fun x y => ?_⟩
  dsimp only
  conv_lhs => rw [← e.sum_repr (u x)]
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]

variable {n : ℕ} (G : Subgroup Aˣ)
def evalLegs (p : TuplePolynomial A n) (x : Fin n → G) : ℂ :=
  tupleEval p (fun i => (x i).val)

theorem finite_leg_kernel (p : TuplePolynomial A n) :
    FiniteKernel (fun x y => evalLegs G p (x*y)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨Unit,inferInstance,fun _ _ => a,fun _ _ => 1,
      fun x y => by simp [evalLegs,tupleEval]⟩
  | add p q hp hq =>
    simp only [evalLegs,tupleEval,map_add]
    exact hp.sum hq
  | mul_X p b hp =>
    simp only [evalLegs,tupleEval,map_mul,eval_X]
    apply hp.prod
    rcases b with ⟨i,(_|_),l⟩
    · obtain ⟨I,fi,a,b,h⟩ := finite_mul_eval
        (fun y : Fin n → G => ((y i).val⁻¹).val)
        (fun x : Fin n → G => ((x i).val⁻¹).val) l
      refine ⟨I,fi,b,a,fun x y => ?_⟩
      simp only [Pi.mul_apply,Subgroup.coe_mul,mul_inv_rev,Units.val_mul, Bool.false_eq_true,
        ↓reduceIte,h]
      exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    · exact finite_mul_eval (fun x : Fin n → G => (x i).val.val)
        (fun y : Fin n → G => (y i).val.val) l

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {X : Type} [Group X] (f : X → ℂ)

def rightShift (a : X) : Module.End ℂ (X → ℂ) where
  toFun g x := g (x * a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def translateSpan : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ (Set.range fun a => rightShift a f)

theorem translate_finite (hf : FiniteKernel (fun x y => f (x*y))) :
    FiniteDimensional ℂ (translateSpan f) := by
  obtain ⟨I,_,a,b,h⟩ := hf
  let S := Submodule.span ℂ (Set.range a)
  have hi : translateSpan f ≤ S := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    have e : rightShift y f = ∑ i, b i y • a i := by
      funext x
      simp only [rightShift,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    change rightShift y f ∈ S
    rw [e]
    exact Submodule.sum_mem S fun i _ =>
      S.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  have : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range a)
  exact FiniteDimensional.of_injective (Submodule.inclusion hi) (Submodule.inclusion_injective hi)

theorem right_stable (a : X) {g : X → ℂ} (hg : g ∈ translateSpan f) :
    rightShift a g ∈ translateSpan f := by
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨b,rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨a*b,by funext x; change f (x*(a*b)) = f ((x*a)*b); rw [mul_assoc]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add g h _ _ hg hh => rw [map_add]; exact Submodule.add_mem _ hg hh
  | smul c g _ hg => rw [map_smul]; exact Submodule.smul_mem _ c hg

def cyclicAction : X →* Module.End ℂ (translateSpan f) where
  toFun a := (rightShift a).restrict (fun _ h => right_stable f a h)
  map_one' := by
    ext g x
    change g.val (x*1) = g.val x
    rw [mul_one]
  map_mul' a b := by
    ext g x
    change g.val (x*(a*b)) = g.val ((x*a)*b)
    rw [mul_assoc]

def cyclicVector : translateSpan f :=
  ⟨f, Submodule.subset_span ⟨1,by funext x; change f (x*1) = f x; rw [mul_one]⟩⟩

def cyclicCovector : translateSpan f →ₗ[ℂ] ℂ :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) 1).comp (translateSpan f).subtype

theorem cyclic_coefficient (a : X) :
    cyclicCovector f (cyclicAction f a (cyclicVector f)) = f a := by
  change f (1*a) = f a
  rw [one_mul]

theorem fixed_covector (a : X) (hl : ∀ x, f (a*x) = f x) (g : translateSpan f) :
    cyclicCovector f (cyclicAction f a g) = cyclicCovector f g := by
  change g.val (1*a) = g.val 1
  rw [one_mul]
  obtain ⟨g,hg⟩ := g
  change g a = g 1
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨b,rfl⟩ := h
    change f (a*b) = f (1*b)
    rw [one_mul,hl]
  | zero => rfl
  | add g h _ _ hg hh => simp only [Pi.add_apply,hg,hh]
  | smul c g _ hg => simp only [Pi.smul_apply,hg]

theorem fixed_vector (a : X) (hr : ∀ x, f (x*a) = f x) :
    cyclicAction f a (cyclicVector f) = cyclicVector f := by
  apply Subtype.ext
  exact funext hr

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {X : Type}
def evalAt (S : Submodule ℂ (X → ℂ)) (x : X) : Module.Dual ℂ S :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : X => ℂ) x).comp S.subtype

theorem eval_spans (S : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ S] :
    Submodule.span ℂ (Set.range (evalAt S)) = ⊤ := by
  let W := Submodule.span ℂ (Set.range (evalAt S))
  have hz : W.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 0
    apply Subtype.ext
    funext x
    exact ((Submodule.mem_dualCoannihilator g).mp hg) _ (Submodule.subset_span (Set.mem_range_self x))
  change W = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),hz]
  simp

variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
  (G : Subgroup Aˣ) (p : TuplePolynomial A n)

theorem translate_regular (a b : Fin n → G) :
    ∃ q : TuplePolynomial A n, ∀ x, evalLegs G p (a*x*b) = evalLegs G q x := by
  let l (u v : A) := (LinearMap.mulLeft ℂ u).comp (LinearMap.mulRight ℂ v)
  let r : Fin n × Bool × (A →ₗ[ℂ] ℂ) → Fin n × Bool × (A →ₗ[ℂ] ℂ) :=
    fun z => (z.1,z.2.1,z.2.2.comp (if z.2.1 then
      l (a z.1).val.val (b z.1).val.val else l ((b z.1).val⁻¹).val ((a z.1).val⁻¹).val))
  refine ⟨rename r p,fun x => ?_⟩
  unfold evalLegs tupleEval
  rw [eval_rename]
  apply congrArg (fun h => eval h p)
  funext z
  rcases z with ⟨i,(_|_),u⟩ <;>
    simp [r,l,mul_assoc]

theorem regular_at_point (a : Fin n → G) (v : translateSpan (evalLegs G p)) :
    ∃ q : TuplePolynomial A n, ∀ x, (cyclicAction (evalLegs G p) x v).val a = evalLegs G q x := by
  obtain ⟨v,hv⟩ := v
  change ∃ q : TuplePolynomial A n, ∀ x, v (a*x) = evalLegs G q x
  induction hv using Submodule.span_induction with
  | mem g h =>
    obtain ⟨b,rfl⟩ := h
    exact translate_regular G p a b
  | zero => exact ⟨0,fun _ => by simp [evalLegs,tupleEval]⟩
  | add g h _ _ hg hh =>
    obtain ⟨s,hs⟩ := hg
    obtain ⟨t,ht⟩ := hh
    exact ⟨s+t, fun x => by rw [Pi.add_apply,hs,ht]; simp [evalLegs,tupleEval]⟩
  | smul c g _ hg =>
    obtain ⟨s,hs⟩ := hg
    exact ⟨C c*s, fun x => by rw [Pi.smul_apply,hs]; simp [evalLegs,tupleEval]⟩

theorem regular_leg_action [Module.Finite ℂ A] (v : translateSpan (evalLegs G p))
    (l : Module.Dual ℂ (translateSpan (evalLegs G p))) :
    ∃ q : TuplePolynomial A n, ∀ x, l (cyclicAction (evalLegs G p) x v) = evalLegs G q x := by
  have : FiniteDimensional ℂ (translateSpan (evalLegs G p)) :=
    translate_finite _ (finite_leg_kernel G p)
  have hl : l ∈ Submodule.span ℂ (Set.range (evalAt (translateSpan (evalLegs G p)))) := by
    rw [eval_spans]
    exact Submodule.mem_top
  induction hl using Submodule.span_induction with
  | mem g h =>
    obtain ⟨a,rfl⟩ := h
    exact regular_at_point G p a v
  | zero => exact ⟨0,fun _ => by simp [evalLegs,tupleEval]⟩
  | add g h _ _ hg hh =>
    obtain ⟨s,hs⟩ := hg
    obtain ⟨t,ht⟩ := hh
    exact ⟨s+t,fun x => by rw [LinearMap.add_apply,hs,ht]; simp [evalLegs,tupleEval]⟩
  | smul c g _ hg =>
    obtain ⟨s,hs⟩ := hg
    exact ⟨C c*s,fun x => by rw [LinearMap.smul_apply,hs]; simp [evalLegs,tupleEval]⟩

end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
  {Γ : Type} {G J : Subgroup Aˣ} (i : ExcursionWord Γ G J)

theorem word_realization :
    let f := evalLegs G i.test
    FiniteDimensional ℂ (translateSpan f) ∧
    (∀ v l, ∃ q : TuplePolynomial A i.arity, ∀ x,
      (l : Module.Dual ℂ (translateSpan f)) (cyclicAction f x v) = evalLegs G q x) ∧
    (∀ a : G, a.val ∈ J →
      cyclicAction f (fun _ => a) (cyclicVector f) = cyclicVector f ∧
      ∀ v, cyclicCovector f (cyclicAction f (fun _ => a) v) = cyclicCovector f v) ∧
    ∀ x, cyclicCovector f (cyclicAction f x (cyclicVector f)) = f x := by
  refine ⟨translate_finite _ (finite_leg_kernel G i.test), regular_leg_action G i.test,
    ?_, cyclic_coefficient _⟩
  intro a ha
  constructor
  · apply fixed_vector
    intro x
    have h := i.invariant 1 J.one_mem a.val ha (fun k => (x k).val) (fun k => (x k).property)
    simp only [one_mul] at h
    exact h
  · apply fixed_covector
    intro x
    have h := i.invariant a.val ha 1 J.one_mem (fun k => (x k).val) (fun k => (x k).property)
    simp only [mul_one] at h
    exact h

omit [Module.Finite ℂ A] in
theorem word_joint_value [Group Γ] (σ : Γ →* G) :
    let f := evalLegs G i.test
    cyclicCovector f (cyclicAction f (fun k => σ (i.legs k)) (cyclicVector f)) =
      jointValue σ i := by
  exact cyclic_coefficient (evalLegs G i.test) (fun k => σ (i.legs k))

end
end ResearchSupport.Defs.Ramanujan.C3
