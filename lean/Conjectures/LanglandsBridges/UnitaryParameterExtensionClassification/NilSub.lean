import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.NilCenter

noncomputable section
open scoped Classical
namespace UPEC

variable {k H V : Type} [Field k] [Group H] [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

private theorem nilsub_act (ρ : Representation k H V) (X : Tangent k H) (A : Module.End k V) :
    X.act (ρ.linHom ρ) A = X.act ρ * A - A * X.act ρ := by
  have he : ∀ g B v, (ρ.linHom ρ) g B (ρ g v) = ρ g (B v) := by
    intro g B v
    change ρ g (B (ρ g⁻¹ (ρ g v))) = _
    rw [← mul_apply_eq_comp (ρ g⁻¹) (ρ g), ← map_mul, inv_mul_cancel, map_one]
    rfl
  apply LinearMap.ext
  intro v
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, eq_sub_iff_add_eq]
  exact (X.leib (ρ.linHom ρ) ρ ρ LinearMap.id he A v).symm

private theorem nilsub_bracket (ρ : Representation k H V)
    (W : Submodule k (Module.End k V)) (hw : W ≤ tangSpace ρ)
    (hc : ∀ g : H, ∀ A ∈ W, ρ g * A * ρ g⁻¹ ∈ W)
    {A B : Module.End k V} (ha : A ∈ W) (hb : B ∈ W) :
    A * B - B * A ∈ W := by
  obtain ⟨X, rfl⟩ := mem_tangSpace.mp (hw ha)
  rw [← nilsub_act ρ X B]
  exact X.stable (ρ.linHom ρ) W hc hb

private def nilsub_center (W : Submodule k (Module.End k V)) :
    Submodule k (Module.End k V) := by
  refine closedSubspace k {A | A ∈ W ∧ ∀ B ∈ W, Commute B A} ?_ ?_ ?_
  · exact ⟨W.zero_mem, fun B _ => Commute.zero_right B⟩
  · rintro A B ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨W.add_mem ha hb, fun C h => (ha' C h).add_right (hb' C h)⟩
  · rintro c A ⟨ha, ha'⟩
    exact ⟨W.smul_mem c ha, fun C h => (ha' C h).smul_right c⟩

omit [FiniteDimensional k V] in
private theorem nilsub_conj (ρ : Representation k H V)
    (W : Submodule k (Module.End k V)) (hc : ∀ g : H, ∀ A ∈ W, ρ g * A * ρ g⁻¹ ∈ W)
    (g : H) (A : Module.End k V) (ha : A ∈ nilsub_center W) :
    ρ g * A * ρ g⁻¹ ∈ nilsub_center W := by
  refine ⟨hc g A ha.1, ?_⟩
  intro B hb
  have hm : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hb' := hc g⁻¹ B hb
  rw [inv_inv] at hb'
  calc
    B * (ρ g * A * ρ g⁻¹) = ρ g * (ρ g⁻¹ * B * ρ g * A) * ρ g⁻¹ := by
      simp only [← mul_assoc, hm, one_mul]
    _ = ρ g * (A * (ρ g⁻¹ * B * ρ g)) * ρ g⁻¹ := by rw [(ha.2 _ hb').eq]
    _ = ρ g * A * ρ g⁻¹ * B := by simp only [mul_assoc, hm, mul_one]

private theorem nilsub_center_ne_bot (W : Submodule k (Module.End k V))
    (hb : ∀ {A B : Module.End k V}, A ∈ W → B ∈ W → A * B - B * A ∈ W)
    (hn : ∀ A ∈ W, IsNilpotent A) (hW : W ≠ ⊥) : nilsub_center W ≠ ⊥ := by
  let _ : LieRing (Module.End k V) := LieRing.ofAssociativeRing
  let L : LieSubalgebra k (Module.End k V) := ⟨W, fun ha hb' => hb ha hb'⟩
  have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hW
  have : LieRing.IsNilpotent L := by
    apply (LieAlgebra.isNilpotent_iff_forall (R := k)).mpr
    intro x
    exact LieAlgebra.isNilpotent_ad_of_isNilpotent (x := x) (hn x x.property)
  have := LieModule.nontrivial_max_triv_of_isNilpotent k L L
  obtain ⟨z, hz⟩ := exists_ne (0 : LieModule.maxTrivSubmodule k L L)
  have hm : (z.val.val : Module.End k V) ∈ nilsub_center W := by
    refine ⟨z.val.property, ?_⟩
    intro B hB
    have he := (LieModule.mem_maxTrivSubmodule k L L _).mp z.property ⟨B, hB⟩
    exact sub_eq_zero.mp (congrArg (fun x : L => x.val) he)
  intro hZ
  exact hz (Subtype.ext (Subtype.ext ((Submodule.eq_bot_iff _).mp hZ _ hm)))

theorem nilsub_zero {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H]
    {n : ℕ} (r : H →* Mat k n) (hr : Red r) (W : Submodule k (Module.End k (Vec k n)))
    (hw : W ≤ tangSpace (matRep r))
    (hc : ∀ g : H, ∀ A ∈ W, matRep r g * A * matRep r g⁻¹ ∈ W)
    (hn : ∀ A ∈ W, IsNilpotent A) : W = ⊥ := by
  by_contra hW
  apply nilsub_center_ne_bot W (nilsub_bracket (matRep r) W hw hc) hn hW
  exact nilcenter_zero r hr (nilsub_center W) (fun _ ha => hw ha.1)
    (nilsub_conj (matRep r) W hc) (fun A ha => hn A ha.1)
    (fun A ha _ hb => hb.2 A ha.1)

end UPEC
