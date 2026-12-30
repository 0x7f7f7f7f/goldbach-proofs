module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Fixed levels and scalar realization of normalized parabolic induction

Jihao Liu, *Global Langlands functoriality over function fields*, liuxiv:2612.0205v1,
Theorem 3.2, p. 13, first paragraph (T000049). The cover by double cosets `P rᵢ K`
makes evaluation injective, with values fixed by the projections of `P ∩ rᵢ K rᵢ⁻¹`.
On the full space, right translation gives `φᵤ(p g) = δhalf(p) * u(g)(prM(p))`
for `φᵤ(g) = u(g)(1)`. A surjective `prM` thus recovers every value of the section.
-/

public section

namespace Liuxiv.ParabolicScalarRealization

variable {k G M V : Type*} [CommRing k] [Group G] [Group M] [AddCommGroup V] [Module k V]

section Sections

variable {P : Subgroup G} (prM : P →* M) (δhalf : P →* kˣ) (τ : M →* Module.End k V)

/-- Sections transforming on the left by the normalized inducing representation. -/
def inducedSpace : Submodule k (G → V) :=
  Submodule.ofLinearComb
    {f | ∀ (p : P) (g : G), f (p.1 * g) = (δhalf p : k) • τ (prM p) (f g)}
    ⟨0, by intro p g; simp⟩ (by
      intro f hf h hh a b p g
      simp only [Pi.add_apply, Pi.smul_apply, hf p g, hh p g, map_add, map_smul, smul_add]
      rw [smul_comm a (δhalf p : k), smul_comm b (δhalf p : k)])

/-- Right `K`-invariants inside the space of sections. -/
def fixedLevel (K : Subgroup G) : Submodule k (inducedSpace prM δhalf τ) :=
  Submodule.ofLinearComb
    {f | ∀ (g x : G), x ∈ K → f.1 (g * x) = f.1 g}
    ⟨0, by intro g x hx; rfl⟩ (by
      intro f hf h hh a b g x hx
      change a • f.1 (g * x) + b • h.1 (g * x) = a • f.1 g + b • h.1 g
      rw [hf g x hx, hh g x hx])

/-- Fixed space of the projection of the intersection of `P` with `r K r⁻¹`. -/
def conjLeviFixed (K : Subgroup G) (r : G) : Submodule k V :=
  Submodule.ofLinearComb
    {v | ∀ p : P, r⁻¹ * p.1 * r ∈ K → τ (prM p) v = v}
    ⟨0, by intro p hp; exact map_zero _⟩ (by
      intro v hv w hw a b p hp
      rw [map_add, map_smul, map_smul, hv p hp, hw p hp])

variable (K : Subgroup G) {ι : Type*} (rep : ι → G)
  (hδ : ∀ (i : ι) (p : P), (rep i)⁻¹ * p.1 * rep i ∈ K → δhalf p = 1)

/-- Evaluation lands in the indicated fixed spaces even without a covering assumption. -/
def evalAtReps : fixedLevel prM δhalf τ K →ₗ[k] ((i : ι) → conjLeviFixed prM τ K (rep i)) where
  toFun s i := ⟨s.1.1 (rep i), by
    intro p hp
    have h := s.1.2 p (rep i)
    rw [hδ i p hp, Units.val_one, one_smul] at h
    have hK := s.2 (rep i) _ hp
    rw [mul_assoc (rep i)⁻¹, mul_inv_cancel_left] at hK
    exact h.symm.trans hK⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cover_of_iwasawa_and_cosets {P K Kstar : Subgroup G} {ι : Type*} (rep : ι → G)
    (hIwasawa : ∀ g : G, ∃ (p : P) (kstar : G), kstar ∈ Kstar ∧ g = p.1 * kstar)
    (hcosets : ∀ kstar ∈ Kstar, ∃ (i : ι) (u : G), u ∈ K ∧ kstar = rep i * u) :
    ∀ g : G, ∃ (p : P) (i : ι) (u : G), u ∈ K ∧ g = p.1 * rep i * u := by
  intro g
  obtain ⟨p, a, ha, rfl⟩ := hIwasawa g
  obtain ⟨i, u, hu, rfl⟩ := hcosets a ha
  exact ⟨p, i, u, hu, (mul_assoc _ _ _).symm⟩

theorem evalAtReps_injective
    (hcover : ∀ g : G, ∃ (p : P) (i : ι) (u : G), u ∈ K ∧ g = p.1 * rep i * u) :
    Function.Injective (evalAtReps prM δhalf τ K rep hδ) := by
  intro s t h
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨p, i, u, hu, rfl⟩ := hcover g
  have hi : s.1.1 (rep i) = t.1.1 (rep i) := congrArg Subtype.val (congrFun h i)
  rw [s.2 _ u hu, t.2 _ u hu, s.1.2 p, t.1.2 p, hi]

end Sections

/-- The product is finite over `k`. Noetherianity passes finiteness to the embedded level. -/
theorem finite_fixedLevel_of_finite_reps [IsNoetherianRing k] {P : Subgroup G}
    (prM : P →* M) (δhalf : P →* kˣ) (τ : M →* Module.End k V) (K : Subgroup G)
    {ι : Type*} [Finite ι] (rep : ι → G)
    (hδ : ∀ (i : ι) (p : P), (rep i)⁻¹ * p.1 * rep i ∈ K → δhalf p = 1)
    (hcover : ∀ g : G, ∃ (p : P) (i : ι) (u : G), u ∈ K ∧ g = p.1 * rep i * u)
    (hfin : ∀ i : ι, Module.Finite k (conjLeviFixed prM τ K (rep i))) :
    Module.Finite k (fixedLevel prM δhalf τ K) := by
  exact Module.Finite.of_injective _ (evalAtReps_injective prM δhalf τ K rep hδ hcover)

section Scalar

variable {P : Subgroup G} (prM : P →* M) (δhalf : P →* kˣ) (τ : M →* Module.End k V)
  (ev₁ : V →ₗ[k] k)

/-- Apply a linear functional to the section at every point. -/
def scalarRealization : inducedSpace prM δhalf τ →ₗ[k] (G → k) where
  toFun u g := ev₁ (u.1 g)
  map_add' u v := funext fun g => map_add ev₁ (u.1 g) (v.1 g)
  map_smul' c u := funext fun g => map_smul ev₁ c (u.1 g)

theorem scalarRealization_mul (u : inducedSpace prM δhalf τ) (p : P) (g : G) :
    scalarRealization prM δhalf τ ev₁ u (p.1 * g) =
      (δhalf p : k) * ev₁ (τ (prM p) (u.1 g)) := by
  change ev₁ (u.1 (p.1 * g)) = _
  rw [u.2 p, map_smul, smul_eq_mul]

theorem scalarRealization_ker_mul (u : inducedSpace prM δhalf τ) {p : P}
    (hp : p ∈ prM.ker) (hδp : δhalf p = 1) (g : G) :
    scalarRealization prM δhalf τ ev₁ u (p.1 * g) = scalarRealization prM δhalf τ ev₁ u g := by
  rw [scalarRealization_mul, MonoidHom.mem_ker.mp hp, map_one, hδp, Units.val_one, one_mul]
  rfl

theorem scalarRealization_right_fixed (K : Subgroup G) (u : fixedLevel prM δhalf τ K)
    {x : G} (hx : x ∈ K) (g : G) :
    scalarRealization prM δhalf τ ev₁ u.1 (g * x) = scalarRealization prM δhalf τ ev₁ u.1 g :=
  congrArg ev₁ (u.2 g x hx)

/-- The translates need only detect zero. The modulus takes values in units, so this
argument does not require a domain or even a nontrivial coefficient ring. -/
theorem scalarRealization_injective (hsurj : Function.Surjective prM)
    (hdetect : ∀ v : V, (∀ m : M, ev₁ (τ m v) = 0) → v = 0) :
    Function.Injective (scalarRealization prM δhalf τ ev₁) := by
  intro u v h
  apply Subtype.ext
  funext g
  apply sub_eq_zero.mp
  apply hdetect
  intro m
  obtain ⟨p, rfl⟩ := hsurj m
  have he := congrFun h (p.1 * g)
  rw [scalarRealization_mul, scalarRealization_mul] at he
  rw [map_sub, map_sub, sub_eq_zero]
  exact (δhalf p).isUnit.mul_right_inj.mp he

end Scalar

section Functions

variable (V : Submodule k (M → k))
  (hV : ∀ (m : M) (f : M → k), f ∈ V → (fun x => f (x * m)) ∈ V)

/-- Right translation `R m f x = f (x * m)`, with composition in that order. -/
def rightTranslateRep : M →* Module.End k V where
  toFun m :=
    { toFun := fun f => ⟨fun x => f.1 (x * m), hV m f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.1 (mul_one x)
  map_mul' m n := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    exact congrArg f.1 (mul_assoc x m n).symm

/-- Evaluation at the identity of the Levi group. -/
def evalOneFunc : V →ₗ[k] k where
  toFun f := f.1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Functions

variable {P : Subgroup G} (prM : P →* M) (δhalf : P →* kˣ) (V : Submodule k (M → k))
  (hV : ∀ (m : M) (f : M → k), f ∈ V → (fun x => f (x * m)) ∈ V)

theorem funcSpace_scalarRealization_mul
    (u : inducedSpace prM δhalf (rightTranslateRep V hV)) (p : P) (g : G) :
    scalarRealization prM δhalf (rightTranslateRep V hV) (evalOneFunc V) u (p.1 * g) =
      (δhalf p : k) * (u.1 g).1 (prM p) := by
  rw [scalarRealization_mul]
  change (δhalf p : k) * (u.1 g).1 (1 * prM p) = _
  rw [one_mul]

theorem funcSpace_scalarRealization_injective (hsurj : Function.Surjective prM) :
    Function.Injective (scalarRealization prM δhalf (rightTranslateRep V hV) (evalOneFunc V)) := by
  apply scalarRealization_injective _ _ _ _ hsurj
  intro v h
  apply Subtype.ext
  funext m
  have hm : v.1 (1 * m) = 0 := h m
  rw [one_mul] at hm
  exact hm

end Liuxiv.ParabolicScalarRealization
