import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent

noncomputable section
open scoped Classical TensorProduct
namespace UPEC
namespace Tangent

variable {k H : Type} [Field k] [Group H] {n : ℕ}

private def HasExpCoeff (X : Tangent k H) (f : H → k) (a : k) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module k V) (_ : FiniteDimensional k V)
    (_ : Module ℚ V) (ρ : Representation k H V) (v : V) (ℓ : V →ₗ[k] k),
    IsNilpotent (X.act ρ) ∧ (∀ h, ℓ (ρ h v) = f h) ∧ ℓ (IsNilpotent.exp (X.act ρ) v) = a

section

variable {V W : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Module ℚ V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Module ℚ W]
    (X : Tangent k H) (ρ : Representation k H V) (σ : Representation k H W)

private theorem prod_exp (hρ : IsNilpotent (X.act ρ)) (hσ : IsNilpotent (X.act σ)) :
    IsNilpotent (X.act (ρ.prod σ)) ∧ ∀ (v : V) (w : W),
      IsNilpotent.exp (X.act (ρ.prod σ)) (v, w) =
        (IsNilpotent.exp (X.act ρ) v, IsNilpotent.exp (X.act σ) w) := by
  have hf : X.act ρ ∘ₗ LinearMap.fst k V W =
      LinearMap.fst k V W ∘ₗ X.act (ρ.prod σ) :=
    LinearMap.ext (X.nat (ρ.prod σ) ρ (LinearMap.fst k V W) (fun _ _ => rfl))
  have hs : X.act σ ∘ₗ LinearMap.snd k V W =
      LinearMap.snd k V W ∘ₗ X.act (ρ.prod σ) :=
    LinearMap.ext (X.nat (ρ.prod σ) σ (LinearMap.snd k V W) (fun _ _ => rfl))
  have h : IsNilpotent (X.act (ρ.prod σ)) := by
    obtain ⟨a, ha⟩ := hρ
    obtain ⟨b, hb⟩ := hσ
    refine ⟨a + b, LinearMap.ext fun v => Prod.ext ?_ ?_⟩
    · have e := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hf (a + b)) v
      rw [pow_eq_zero_of_le (Nat.le_add_right a b) ha] at e
      exact e.symm
    · have e := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hs (a + b)) v
      rw [pow_eq_zero_of_le (Nat.le_add_left b a) hb] at e
      exact e.symm
  refine ⟨h, fun v w => Prod.ext ?_ ?_⟩
  · exact (LinearMap.congr_fun (Module.End.commute_exp_left_of_commute h hρ hf) (v, w)).symm
  · exact (LinearMap.congr_fun (Module.End.commute_exp_left_of_commute h hσ hs) (v, w)).symm

private theorem tprod_exp (hρ : IsNilpotent (X.act ρ)) (hσ : IsNilpotent (X.act σ)) :
    IsNilpotent (X.act (ρ.tprod σ)) ∧ ∀ (v : V) (w : W),
      IsNilpotent.exp (X.act (ρ.tprod σ)) (v ⊗ₜ[k] w) =
        IsNilpotent.exp (X.act ρ) v ⊗ₜ[k] IsNilpotent.exp (X.act σ) w := by
  let A : Module.End k (V ⊗[k] W) := (X.act ρ).rTensor W
  let B : Module.End k (V ⊗[k] W) := (X.act σ).lTensor V
  have hA : IsNilpotent A := hρ.map (Module.End.rTensorAlgHom k V W)
  have hB : IsNilpotent B := hσ.map (Module.End.lTensorAlgHom k W V)
  have hc : Commute A B := by
    apply TensorProduct.ext'
    intro v w
    simp [A, B]
  have he : X.act (ρ.tprod σ) = A + B := by
    apply TensorProduct.ext'
    intro v w
    exact X.leib ρ σ (ρ.tprod σ) (TensorProduct.mk k V W)
      (fun _ _ _ => by simp) v w
  have ea : IsNilpotent.exp A = (IsNilpotent.exp (X.act ρ)).rTensor W :=
    (hρ.map_exp (Module.End.rTensorAlgHom k V W)).symm
  have eb : IsNilpotent.exp B = (IsNilpotent.exp (X.act σ)).lTensor V :=
    (hσ.map_exp (Module.End.lTensorAlgHom k W V)).symm
  rw [he]
  refine ⟨hc.isNilpotent_add hA hB, fun v w => ?_⟩
  rw [IsNilpotent.exp_add_of_commute hc hA hB, ea, eb, mul_apply_eq_comp,
    LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

end

variable [CharZero k]

private theorem poly_exp_coeff (X : Tangent k H) (r : H →* Mat k n)
    (hx : IsNilpotent (X.act (matRep r))) (p : MvPolynomial (Fin n × Fin n) k) :
    HasExpCoeff X (fun h => MvPolynomial.eval (fun i => r h i.1 i.2) p)
      (MvPolynomial.eval (fun i => IsNilpotent.exp (X.act (matRep r)) (Pi.single i.2 1) i.1) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    let τ := Representation.trivial k H k
    have he : X.act τ 1 = X.act τ 1 + X.act τ 1 := by
      simpa using X.leib τ τ τ (LinearMap.mul k k) (fun _ _ _ => rfl) 1 1
    have h1 : X.act τ 1 = 0 := (add_left_cancel ((add_zero _).trans he)).symm
    have hz : X.act τ = 0 := by
      apply LinearMap.ext
      intro x
      simpa [h1] using (X.act τ).map_smul x (1 : k)
    refine ⟨k, inferInstance, inferInstance, inferInstance, inferInstance,
      τ, c, LinearMap.id, ?_, ?_, ?_⟩
    · rw [hz]
      exact IsNilpotent.zero
    · intro h
      dsimp only
      rw [MvPolynomial.eval_C]
      rfl
    · rw [hz, IsNilpotent.exp_zero, MvPolynomial.eval_C]
      rfl
  | add p q hp hq =>
    obtain ⟨V, _, _, _, _, ρ, v, ℓ, hρ, hv, he⟩ := hp
    obtain ⟨W, _, _, _, _, σ, w, m, hσ, hw, hd⟩ := hq
    obtain ⟨h, hs⟩ := prod_exp X ρ σ hρ hσ
    refine ⟨V × W, inferInstance, inferInstance, inferInstance, inferInstance,
      ρ.prod σ, (v, w), ℓ.coprod m, h, ?_, ?_⟩
    · intro g
      dsimp only
      rw [Representation.prod_apply_apply, LinearMap.coprod_apply, map_add]
      exact congrArg₂ (· + ·) (hv g) (hw g)
    · rw [hs, LinearMap.coprod_apply, map_add]
      exact congrArg₂ (· + ·) he hd
  | mul_X p i hp =>
    obtain ⟨V, _, _, _, _, ρ, v, ℓ, hρ, hv, he⟩ := hp
    obtain ⟨h, hs⟩ := tprod_exp X ρ (matRep r) hρ hx
    let m : Vec k n →ₗ[k] k := LinearMap.proj i.1
    let L := (TensorProduct.lid k k).toLinearMap ∘ₗ TensorProduct.map ℓ m
    have hL (x : V) (y : Vec k n) : L (x ⊗ₜ[k] y) = ℓ x * y i.1 := by
      simp [L, m]
    refine ⟨V ⊗[k] Vec k n, inferInstance, inferInstance, inferInstance, inferInstance,
      ρ.tprod (matRep r), v ⊗ₜ[k] Pi.single i.2 1, L, h, ?_, ?_⟩
    · intro g
      dsimp only
      rw [Representation.tprod_apply, TensorProduct.map_tmul, hL, hv g, map_mul,
        MvPolynomial.eval_X]
      have hc : matRep r g (Pi.single i.2 1) = (r g).col i.2 :=
        Matrix.mulVec_single_one (r g) i.2
      rw [hc]
      rfl
    · rw [hs, hL, he, map_mul, MvPolynomial.eval_X]

theorem exp_mem_closure (X : Tangent k H) (r : H →* Mat k n)
    (hx : IsNilpotent (X.act (matRep r))) (p : MvPolynomial (Fin n × Fin n) k)
    (hp : ∀ h : H, MvPolynomial.eval (fun i => r h i.1 i.2) p = 0) :
    MvPolynomial.eval (fun i => IsNilpotent.exp (X.act (matRep r)) (Pi.single i.2 1) i.1) p = 0 := by
  obtain ⟨V, _, _, _, _, ρ, v, ℓ, _, hv, he⟩ := poly_exp_coeff X r hx p
  let P : Submodule k V := Submodule.span k (Set.range fun h : H => ρ h v)
  have hvP : v ∈ P := Submodule.subset_span ⟨1, by simp⟩
  have hk : P ≤ LinearMap.ker ℓ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact (hv g).trans (hp g)
  have hs (g : H) (x : V) (hx : x ∈ P) : ρ g x ∈ P := by
    have hl : P ≤ P.comap (ρ g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t, rfl⟩
      change ρ g (ρ t v) ∈ P
      exact Submodule.subset_span ⟨g * t, by simp [map_mul]⟩
    exact hl hx
  have hpow (i : ℕ) : (X.act ρ ^ i) v ∈ P := by
    induction i with
    | zero => simpa using hvP
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact X.stable ρ P hs ih
  rw [← he]
  apply LinearMap.mem_ker.mp
  apply hk
  rw [IsNilpotent.exp, LinearMap.sum_apply]
  apply P.sum_mem
  intro i _
  rw [LinearMap.smul_apply]
  exact P.smul_of_tower_mem _ (hpow i)

end Tangent
end UPEC
