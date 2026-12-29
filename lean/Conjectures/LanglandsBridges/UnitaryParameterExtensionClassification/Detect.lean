import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Transcend

noncomputable section
open scoped Classical
namespace UPEC
namespace Detection

variable {k H V W Z L : Type} [Field k] [Field L] [Algebra k L]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup Z] [Module k Z] [FiniteDimensional k Z]

private theorem fun_induct (k : Type) [Field k]
    {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (P : (H → V) → Prop)
    (add : ∀ f g, P f → P g → P (fun h => f h + g h))
    (simple : ∀ (a : H → k) (v : V), P (fun h => a h • v)) (f : H → V) :
    P f := by
  let b := Module.finBasis k V
  have aux (s : Finset (Fin (Module.finrank k V))) :
      P (fun h => ∑ i ∈ s, (b.repr (f h)) i • b i) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa using simple (fun _ => 0) 0
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact add _ _ (simple (fun h => (b.repr (f h)) i) (b i)) ih
  simpa only [b.sum_repr] using aux Finset.univ

variable (θ : (H → k) →ₐ[k] L) (δ : Derivation k L L)

private def pairing (f : H → V) (p : H → Module.Dual k V) : L :=
  let b := Module.finBasis k V
  ∑ i, δ (θ (fun h => b.coord i (f h))) * θ (fun h => p h (b i))

private theorem pairing_add_left (f g : H → V) (p : H → Module.Dual k V) :
    pairing θ δ (fun h => f h + g h) p = pairing θ δ f p + pairing θ δ g p := by
  simp only [pairing, map_add, ← Pi.add_def, add_mul, Finset.sum_add_distrib]

private theorem pairing_add_right (f : H → V) (p q : H → Module.Dual k V) :
    pairing θ δ f (fun h => p h + q h) = pairing θ δ f p + pairing θ δ f q := by
  simp only [pairing, LinearMap.add_apply, ← Pi.add_def, map_add, mul_add,
    Finset.sum_add_distrib]

private theorem pairing_smul_left (a : k) (f : H → V) (p : H → Module.Dual k V) :
    pairing θ δ (fun h => a • f h) p = a • pairing θ δ f p := by
  simp only [pairing, map_smul, Derivation.map_smul, ← Pi.smul_def, smul_mul_assoc,
    Finset.smul_sum]

private theorem pairing_smul_right (a : k) (f : H → V) (p : H → Module.Dual k V) :
    pairing θ δ f (fun h => a • p h) = a • pairing θ δ f p := by
  simp only [pairing, LinearMap.smul_apply, ← Pi.smul_def, map_smul, mul_smul_comm,
    Finset.smul_sum]

private theorem pairing_scale_right (a : H → k) (f : H → V) (p : H → Module.Dual k V) :
    pairing θ δ f (fun h => a h • p h) = θ a * pairing θ δ f p := by
  simp only [pairing, LinearMap.smul_apply, smul_eq_mul, ← Pi.mul_def, map_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem pairing_simple (a : H → k) (v : V) (p : H → Module.Dual k V) :
    pairing θ δ (fun h => a h • v) p = δ (θ a) * θ (fun h => p h v) := by
  let b := Module.finBasis k V
  have h₁ (i) : (fun h => b.coord i (a h • v)) = b.coord i v • a := by
    funext h
    simp [mul_comm]
  have h₂ : (fun h => p h v) = ∑ i, b.coord i v • (fun h => p h (b i)) := by
    funext h
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum,
      Module.Basis.coord_apply, b.sum_repr]
  change ∑ i, δ (θ (fun h => b.coord i (a h • v))) * θ (fun h => p h (b i)) = _
  rw [h₂]
  simp only [h₁]
  simp only [map_smul, Derivation.map_smul, smul_mul_assoc, map_sum, Finset.mul_sum,
    mul_smul_comm]

private theorem pairing_linear (f : H → V) (A : V →ₗ[k] W) (p : H → Module.Dual k W) :
    pairing θ δ (fun h => A (f h)) p =
      pairing θ δ f (fun h => (p h).comp A) := by
  induction f using fun_induct (H := H) k (V := V) with
  | add f g hf hg => simp only [map_add, pairing_add_left, hf, hg]
  | simple a v => simp only [map_smul, pairing_simple, LinearMap.comp_apply]

private theorem pairing_bilinear (f : H → V) (g : H → W) (A : V →ₗ[k] W →ₗ[k] Z)
    (p : H → Module.Dual k Z) :
    pairing θ δ (fun h => A (f h) (g h)) p =
      pairing θ δ f (fun h => (p h).comp (A.flip (g h))) +
      pairing θ δ g (fun h => (p h).comp (A (f h))) := by
  induction f using fun_induct (H := H) k (V := V) with
  | add f₁ f₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, pairing_add_left, LinearMap.comp_add,
      pairing_add_right, h₁, h₂]
    abel
  | simple a v =>
    induction g using fun_induct (H := H) k (V := W) with
    | add g₁ g₂ h₁ h₂ =>
      simp only [map_add, pairing_add_left, LinearMap.comp_add,
        pairing_add_right, h₁, h₂]
      abel
    | simple b w =>
      simp only [map_smul, LinearMap.smul_apply, smul_smul, pairing_simple,
        LinearMap.comp_apply, LinearMap.flip_apply, smul_eq_mul, ← Pi.mul_def, map_mul,
        Derivation.leibniz]
      ring

private theorem pairing_const (f : H → V) (p : Module.Dual k V) :
    pairing θ δ f (fun _ => p) = δ (θ (fun h => p (f h))) := by
  induction f using fun_induct (H := H) k (V := V) with
  | add f g hf hg =>
    rw [pairing_add_left, hf, hg]
    simp only [map_add, ← Pi.add_def]
  | simple a v =>
    rw [pairing_simple]
    have e : (fun h => p (a h • v)) = p v • a := by
      funext h
      simp [mul_comm]
    have e' : (fun _ : H => p v) = algebraMap k (H → k) (p v) := rfl
    rw [e, map_smul, Derivation.map_smul, e', AlgHom.commutes, Algebra.smul_def, mul_comm]

variable [Group H] (ℓ : Module.Dual k L)

private def actionDual (ρ : Representation k H V) (v : V) :
    Module.Dual k (Module.Dual k V) where
  toFun p := ℓ (pairing θ δ (fun h => ρ h v) (fun h => p.comp (ρ h⁻¹)))
  map_add' p q := by
    simp only [LinearMap.add_comp, pairing_add_right, map_add]
  map_smul' a p := by
    simp only [LinearMap.smul_comp, pairing_smul_right, map_smul, RingHom.id_apply]

private def action (ρ : Representation k H V) : Module.End k V where
  toFun v := (Module.evalEquiv k V).symm (actionDual θ δ ℓ ρ v)
  map_add' v w := by
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro p
    simp only [actionDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      map_add, pairing_add_left]
  map_smul' a v := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply LinearMap.ext
    intro p
    simp only [actionDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      map_smul, pairing_smul_left]

private theorem action_apply (ρ : Representation k H V) (v : V) (p : Module.Dual k V) :
    p (action θ δ ℓ ρ v) =
      ℓ (pairing θ δ (fun h => ρ h v) (fun h => p.comp (ρ h⁻¹))) := by
  change (Module.evalEquiv k V) ((Module.evalEquiv k V).symm (actionDual θ δ ℓ ρ v)) p = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem action_nat (ρ : Representation k H V) (σ : Representation k H W)
    (A : V →ₗ[k] W) (hA : ∀ g v, A (ρ g v) = σ g (A v)) (v : V) :
    action θ δ ℓ σ (A v) = A (action θ δ ℓ ρ v) := by
  apply (Module.evalEquiv k W).injective
  apply LinearMap.ext
  intro p
  change p (action θ δ ℓ σ (A v)) = (p.comp A) (action θ δ ℓ ρ v)
  rw [action_apply, action_apply]
  simp only [← hA, pairing_linear]
  congr 2
  funext g
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, hA]

private theorem action_leib (ρ : Representation k H V) (σ : Representation k H W)
    (π : Representation k H Z) (A : V →ₗ[k] W →ₗ[k] Z)
    (hA : ∀ g v w, A (ρ g v) (σ g w) = π g (A v w)) (v : V) (w : W) :
    action θ δ ℓ π (A v w) =
      A (action θ δ ℓ ρ v) w + A v (action θ δ ℓ σ w) := by
  apply (Module.evalEquiv k Z).injective
  apply LinearMap.ext
  intro p
  change p (action θ δ ℓ π (A v w)) =
    p (A (action θ δ ℓ ρ v) w + A v (action θ δ ℓ σ w))
  rw [map_add]
  change _ = (p.comp (A.flip w)) (action θ δ ℓ ρ v) +
    (p.comp (A v)) (action θ δ ℓ σ w)
  rw [action_apply, action_apply, action_apply, ← map_add]
  simp only [← hA, pairing_bilinear]
  congr 3
  · funext g
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, ← hA, σ.inv_self_apply]
  · funext g
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, ← hA, ρ.inv_self_apply]

private def family : Tangent k H where
  act := action θ δ ℓ
  nat := action_nat θ δ ℓ
  leib := action_leib θ δ ℓ

private theorem pairing_zero (ρ : Representation k H V) (h : ∀ X : Tangent k H, X.act ρ = 0)
    (v : V) (p : H → Module.Dual k V) :
    pairing θ δ (fun g => ρ g v) (fun g => (p g).comp (ρ g⁻¹)) = 0 := by
  induction p using fun_induct (H := H) k (V := Module.Dual k V) with
  | add f g hf hg => simp only [LinearMap.add_comp, pairing_add_right, hf, hg, add_zero]
  | simple a q =>
    simp only [LinearMap.smul_comp, pairing_scale_right]
    apply mul_eq_zero_of_right
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro t
    rw [← action_apply]
    change q ((family θ δ t).act ρ v) = 0
    rw [h]
    simp

private theorem coefficient_zero (ρ : Representation k H V)
    (h : ∀ X : Tangent k H, X.act ρ = 0) (v : V) (p : Module.Dual k V) :
    δ (θ (fun g => p (ρ g v))) = 0 := by
  rw [← pairing_const θ δ (fun g => ρ g v) p]
  have e : (fun g : H => p) = fun g => (p.comp (ρ g)).comp (ρ g⁻¹) := by
    funext g
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, ρ.self_inv_apply]
  rw [e]
  exact pairing_zero θ δ ρ h v (fun g => p.comp (ρ g))

end Detection

theorem finite_of_tangent_zero {k H V : Type} [Field k] [CharZero k] [Group H]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] (ρ : Representation k H V)
    (h : ∀ X : Tangent k H, X.act ρ = 0) : (Set.range ρ).Finite := by
  have hc (v : V) (p : Module.Dual k V) : (Set.range (fun g => p (ρ g v))).Finite := by
    by_contra hn
    obtain ⟨L, _, _, θ, δ, hd⟩ := exists_detect_derivation (fun g => p (ρ g v)) hn
    exact hd (Detection.coefficient_zero θ δ ρ h v p)
  let b := Module.finBasis k V
  let I := Fin (Module.finrank k V)
  let m : Module.End k V → I × I → k := fun A i => b.coord i.1 (A (b i.2))
  have hi : Function.Injective m := by
    intro A B he
    apply b.ext
    intro i
    apply b.ext_elem
    intro j
    exact congrFun he (j, i)
  apply Set.Finite.of_finite_image (f := m) _ hi.injOn
  refine (Set.Finite.pi' (fun i : I × I => hc (b i.2) (b.coord i.1))).subset ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩ i
  exact ⟨g, rfl⟩

end UPEC
