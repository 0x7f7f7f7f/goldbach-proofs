import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.AdeleChart
open Filter Topology
open scoped RestrictedProduct
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (v : Place F)

theorem eventuallyAway {p : Place F → Prop} (hp : ∀ᶠ w : Away v in cofinite, p w.val) :
    ∀ᶠ w in cofinite, p w := by
  rw [eventually_cofinite] at hp ⊢
  apply ((hp.image Subtype.val).insert v).subset
  intro w hw
  by_cases he : w = v
  · exact Or.inl he
  · exact Or.inr ⟨⟨w,he⟩,hw,rfl⟩

variable [DecidableEq (Place F)]

def extendAway (t : LocalField v) (x : AwayAdeles v) : Adeles F :=
  ⟨fun w => if h : w = v then h.symm ▸ t else x ⟨w,h⟩, by
    apply eventuallyAway v
    filter_upwards [x.2] with w hw
    rw [dite_eq_right w.property]
    exact hw⟩

@[simp] theorem extendAway_at (t : LocalField v) (x : AwayAdeles v) :
    extendAway v t x v = t := by simp [extendAway]

theorem extendAway_other (t : LocalField v) (x : AwayAdeles v) {w : Place F} (h : w ≠ v) :
    extendAway v t x w = x ⟨w,h⟩ := by simp [extendAway,h]

theorem continuous_extendAway (t : LocalField v) : Continuous (extendAway v t) := by
  let A (w : Away v) := (LocalIntegers w.val : Set (LocalField w.val))
  let B (w : Place F) := (LocalIntegers w : Set (LocalField w))
  let G (w : Away v) := LocalField w.val
  rw [RestrictedProduct.continuous_dom]
  intro S hS
  let T : Set (Place F) := Subtype.val '' S
  have ht : cofinite ≤ 𝓟 T := by
    rw [le_principal_iff] at hS ⊢
    apply eventuallyAway v
    filter_upwards [hS] with w hw
    exact ⟨w,hw,rfl⟩
  let j := RestrictedProduct.inclusion G A hS
  let e (x : RestrictedProduct G A (𝓟 S)) : RestrictedProduct LocalField B (𝓟 T) :=
    ⟨(extendAway v t (j x)).val, by
      rw [eventually_principal]
      rintro _ ⟨w,hw,rfl⟩
      change extendAway v t (j x) w.val ∈ B w.val
      rw [extendAway_other v t (j x) w.property]
      exact eventually_principal.mp x.2 w hw⟩
  change Continuous (RestrictedProduct.inclusion LocalField B ht ∘ e)
  apply (RestrictedProduct.continuous_inclusion ht).comp
  rw [RestrictedProduct.continuous_rng_of_principal]
  apply continuous_pi
  intro w
  change Continuous (fun x => extendAway v t (j x) w)
  by_cases h : w = v
  · subst w
    simp only [extendAway_at]
    exact continuous_const
  · simp only [extendAway_other v t _ h]
    exact RestrictedProduct.continuous_eval (R := G) (A := A) (𝓕 := 𝓟 S) (⟨w,h⟩ : Away v)

def singleLocal : LocalField v →+ Adeles F :=
  RestrictedProduct.singleAddMonoidHom (fun w : Place F => LocalIntegers w) v

@[simp] theorem singleLocal_at (t : LocalField v) : singleLocal v t v = t :=
  RestrictedProduct.single_eq_same _ _ _

theorem singleLocal_other (t : LocalField v) {w : Place F} (h : w ≠ v) :
    singleLocal v t w = 0 := RestrictedProduct.single_eq_of_ne _ _ h

def dropPlace (x : Adeles F) : AwayAdeles v :=
  ⟨fun w => x w.val, Subtype.val_injective.tendsto_cofinite.eventually x.2⟩

theorem recover (x : Adeles F) : extendAway v (x v) (dropPlace v x) = x := by
  apply RestrictedProduct.ext
  intro w
  by_cases h : w = v
  · subst w; exact extendAway_at _ _ _
  · rw [extendAway_other v _ _ h]
    rfl

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

include k in
omit [DecidableEq (Place F)] in
theorem integralAlmostEverywhere (x : F) :
    ∀ᶠ w : Place F in cofinite, embedLocal w x ∈ LocalIntegers w := by
  by_cases hn : Nonempty (Place F)
  · obtain ⟨w⟩ := hn
    obtain ⟨g,_,hg⟩ := awayDensity w k
    apply eventuallyAway w
    filter_upwards [(g x).2] with z hz
    rw [← hg x z]
    exact hz
  · exact Eventually.of_forall (fun w => (hn ⟨w⟩).elim)

def globalDiagonal : F →+* Adeles F where
  toFun x := ⟨fun w => embedLocal w x, integralAlmostEverywhere k x⟩
  map_zero' := RestrictedProduct.ext _ _ fun w => map_zero (embedLocal w)
  map_one' := RestrictedProduct.ext _ _ fun w => map_one (embedLocal w)
  map_add' x y := RestrictedProduct.ext _ _ fun w => map_add (embedLocal w) x y
  map_mul' x y := RestrictedProduct.ext _ _ fun w => map_mul (embedLocal w) x y

theorem adelicStrongApproximation :
    Dense {x : Adeles F | ∃ d ∈ (globalDiagonal k (F := F)).toAddMonoidHom.range,
      ∃ t, x = d + singleLocal v t} := by
  intro x
  obtain ⟨g,hg,he⟩ := awayDensity v k
  rw [← recover v x]
  refine map_mem_closure (continuous_extendAway v (x v)) (hg (dropPlace v x)) ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨globalDiagonal k a, ⟨a,rfl⟩, x v - embedLocal v a, ?_⟩
  apply RestrictedProduct.ext
  intro w
  change extendAway v (x v) (g a) w = embedLocal w a + singleLocal v (x v - embedLocal v a) w
  by_cases h : w = v
  · subst w
    rw [extendAway_at, singleLocal_at, add_sub_cancel]
  · rw [extendAway_other v _ _ h, singleLocal_other v _ h, add_zero]
    exact he _ _

theorem globalCharacterEverywhere (χ : Adeles F → ℂˣ) (hc : Continuous χ)
    (ha : ∀ x y, χ (x + y) = χ x * χ y)
    (hd : ∀ a, χ (globalDiagonal k a) = 1) (hn : ∃ x, χ x ≠ 1) :
    ∃ t, χ (singleLocal v t) ≠ 1 := by
  refine localCharacterNontrivial (singleLocal v) (globalDiagonal k (F := F)).toAddMonoidHom.range
    χ hc ha ?_ hn (adelicStrongApproximation v k)
  intro z hz
  obtain ⟨t, ht⟩ := hz
  exact (congrArg χ ht).symm.trans (hd t)


end
end ResearchSupport.Defs.Ramanujan
