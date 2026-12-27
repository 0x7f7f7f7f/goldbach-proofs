import Conjectures.GeneralizedRamanujan.ExcursionWordRealization

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
  (ρ : X →* Module.End ℂ V) (v : V) (l : Module.Dual ℂ V)

def orbitSpace := Submodule.span ℂ (Set.range fun x => ρ x v)

theorem orbit_stable (a : X) (w : V) (h : w ∈ orbitSpace ρ v) :
    ρ a w ∈ orbitSpace ρ v := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,rfl⟩ := hw
    exact Submodule.subset_span ⟨a*b,DFunLike.congr_fun (map_mul ρ a b) v⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def orbitAction : X →* Module.End ℂ (orbitSpace ρ v) where
  toFun a := (ρ a).restrict (orbit_stable ρ v a)
  map_one' := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change ρ 1 w.val = w.val
    rw [map_one]; rfl
  map_mul' a b := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change ρ (a*b) w.val = ρ a (ρ b w.val)
    rw [map_mul]; rfl

def origin : orbitSpace ρ v :=
  ⟨v,Submodule.subset_span ⟨1,DFunLike.congr_fun (map_one ρ) v⟩⟩

def coefficients : V →ₗ[ℂ] (X → ℂ) where
  toFun w x := l (ρ x w)
  map_add' u w := by ext x; simp
  map_smul' c w := by ext x; simp

variable {f : X → ℂ} (h : ∀ a, l (ρ a v) = f a)
include h in
theorem coefficient_mem (w : orbitSpace ρ v) :
    coefficients ρ l w.val ∈ translateSpan f := by
  obtain ⟨w,hw⟩ := w
  change coefficients ρ l w ∈ translateSpan f
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨b,rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨b,?_⟩
    funext x
    change f (x*b) = l (ρ x (ρ b v))
    rw [← h,map_mul];rfl
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

def toCanonical (h : ∀ a, l (ρ a v) = f a) : orbitSpace ρ v →ₗ[ℂ] translateSpan f :=
  ((coefficients ρ l).comp (orbitSpace ρ v).subtype).codRestrict _ (coefficient_mem ρ v l h)

theorem intertwines (a : X) (w : orbitSpace ρ v) :
    toCanonical ρ v l h (orbitAction ρ v a w) = cyclicAction f a (toCanonical ρ v l h w) := by
  apply Subtype.ext
  funext x
  change l (ρ x (ρ a w.val)) = l (ρ (x*a) w.val)
  rw [map_mul];rfl

theorem preserves_origin : toCanonical ρ v l h (origin ρ v) = cyclicVector f :=
  Subtype.ext (funext h)

theorem preserves_evaluation :
    (cyclicCovector f).comp (toCanonical ρ v l h) = l.comp (orbitSpace ρ v).subtype := by
  apply LinearMap.ext
  intro w
  change l (ρ 1 w.val) = l w.val
  rw [map_one];rfl

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {X V : Type} [Group X] [AddCommGroup V] [Module ℂ V]
  (ρ : X →* Module.End ℂ V) (v : V) (l : Module.Dual ℂ V)
  {f : X → ℂ} (h : ∀ a, l (ρ a v) = f a)

theorem canonical_surjective : Function.Surjective (toCanonical ρ v l h) := by
  let T := toCanonical ρ v l h
  let S := (translateSpan f).subtype.comp T
  have he : translateSpan f ≤ LinearMap.range S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨orbitAction ρ v a (origin ρ v),?_⟩
    change (toCanonical ρ v l h (orbitAction ρ v a (origin ρ v))).val = rightShift a f
    rw [intertwines,preserves_origin]
    rfl
  intro w
  obtain ⟨u,hu⟩ := he w.property
  exact ⟨u,Subtype.ext hu⟩

include h in
theorem dimension_minimal [FiniteDimensional ℂ V] :
    Module.finrank ℂ (translateSpan f) ≤ Module.finrank ℂ V := by
  exact (LinearMap.finrank_le_finrank_of_surjective
    (canonical_surjective ρ v l h)).trans (Submodule.finrank_le (orbitSpace ρ v))

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3


namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

structure Coefficient (G J : Subgroup Aˣ) (n : ℕ) where
  V : Type
  [add : AddCommGroup V]
  [linear : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  ρ : (Fin n → G) →* Module.End ℂ V
  v : V
  l : Module.Dual ℂ V
  regular : ∀ w (u : Module.Dual ℂ V), ∃ q : TuplePolynomial A n, ∀ x, u (ρ x w) = evalLegs G q x
  fixed : ∀ a : G, a.val ∈ J →
    ρ (fun _ => a) v = v ∧ ∀ w, l (ρ (fun _ => a) w) = l w

local instance (C : Coefficient G J n) : AddCommGroup C.V := C.add
local instance (C : Coefficient G J n) : Module ℂ C.V := C.linear
local instance (C : Coefficient G J n) : FiniteDimensional ℂ C.V := C.finite

def Arrow (C D : Coefficient G J n) : Prop :=
  ∃ T : C.V →ₗ[ℂ] D.V, (∀ a w, T (C.ρ a w) = D.ρ a (T w)) ∧
    T C.v = D.v ∧ D.l.comp T = C.l

def restrictOrbit (C : Coefficient G J n) : Coefficient G J n where
  V := orbitSpace C.ρ C.v
  ρ := orbitAction C.ρ C.v
  v := origin C.ρ C.v
  l := C.l.comp (orbitSpace C.ρ C.v).subtype
  regular w u := by
    obtain ⟨l,hl⟩ := LinearMap.exists_extend u
    rw [← hl]
    exact C.regular w.val l
  fixed a ha := by
    obtain ⟨hv,hl⟩ := C.fixed a ha
    exact ⟨Subtype.ext hv,fun w => hl w.val⟩

theorem orbit_arrow (C : Coefficient G J n) : Arrow (restrictOrbit C) C :=
  ⟨(orbitSpace C.ρ C.v).subtype,fun _ _ => rfl,rfl,rfl⟩

variable [Module.Finite ℂ A] {Γ : Type} (i : ExcursionWord Γ G J)

def canonical : Coefficient G J i.arity where
  V := translateSpan (evalLegs G i.test)
  finite := (word_realization i).1
  ρ := cyclicAction (evalLegs G i.test)
  v := cyclicVector (evalLegs G i.test)
  l := cyclicCovector (evalLegs G i.test)
  regular := (word_realization i).2.1
  fixed := (word_realization i).2.2.1

theorem canonical_arrow (C : Coefficient G J i.arity)
    (h : ∀ a, C.l (C.ρ a C.v) = evalLegs G i.test a) :
    Arrow (restrictOrbit C) (canonical i) :=
  ⟨toCanonical C.ρ C.v C.l h,intertwines C.ρ C.v C.l h,
    preserves_origin C.ρ C.v C.l h,preserves_evaluation C.ρ C.v C.l h⟩

theorem independent {U : Type*} (T : Coefficient G J i.arity → U)
    (hT : ∀ C D, Arrow C D → T C = T D)
    (C : Coefficient G J i.arity)
    (h : ∀ a, C.l (C.ρ a C.v) = evalLegs G i.test a) :
    T C = T (canonical i) :=
  (hT _ _ (orbit_arrow C)).symm.trans (hT _ _ (canonical_arrow i C h))

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3


/-! Naturality for creation, transport and annihilation separately.
This is a linear algebra comparison, with no geometric realization assumed canonical. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace WordComparison
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]

structure LegMaps (U Γ : Type) [AddCommGroup U] [Module ℂ U] [Group Γ]
    (G J : Subgroup Aˣ) (n : ℕ) where
  M : Coefficient G J n → Type
  [add : ∀ C, AddCommGroup (M C)]
  [linear : ∀ C, Module ℂ (M C)]
  create : ∀ C, U →ₗ[ℂ] M C
  act : ∀ C, (Fin n → Γ) →* Module.End ℂ (M C)
  annihilate : ∀ C, M C →ₗ[ℂ] U
  natural : ∀ C D, Arrow C D → ∃ t : M C →ₗ[ℂ] M D,
    (∀ x, t (create C x) = create D x) ∧
    (∀ g y, t (act C g y) = act D g (t y)) ∧
    ∀ y, annihilate D (t y) = annihilate C y

local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Γ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

def threeSteps (L : LegMaps U Γ G J n) (g : Fin n → Γ) (C : Coefficient G J n) :
    Module.End ℂ U :=
  (L.annihilate C).comp ((L.act C g).comp (L.create C))

theorem threeSteps_arrow (L : LegMaps U Γ G J n) (g : Fin n → Γ)
    (C D : Coefficient G J n) (h : Arrow C D) :
    threeSteps L g C = threeSteps L g D := by
  obtain ⟨t,hc,ha,hd⟩ := L.natural C D h
  apply LinearMap.ext
  intro x
  change L.annihilate C (L.act C g (L.create C x)) = L.annihilate D (L.act D g (L.create D x))
  rw [← hd,ha,hc]

variable [Module.Finite ℂ A]
def wordOperator (L : ∀ n, LegMaps U Γ G J n) (i : ExcursionWord Γ G J) : Module.End ℂ U :=
  threeSteps (L i.arity) i.legs (canonical i)

local instance (C : Coefficient G J n) : AddCommGroup C.V := C.add
local instance (C : Coefficient G J n) : Module ℂ C.V := C.linear

theorem wordOperator_eq (L : ∀ n, LegMaps U Γ G J n) (i : ExcursionWord Γ G J)
    (C : Coefficient G J i.arity) (h : ∀ a, C.l (C.ρ a C.v) = evalLegs G i.test a) :
    threeSteps (L i.arity) i.legs C = wordOperator L i :=
  independent i _ (threeSteps_arrow (L i.arity) i.legs) C h

end WordComparison
end
end ResearchSupport.Defs.Ramanujan.C3
