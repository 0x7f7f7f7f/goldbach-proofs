import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Simple
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Dual

noncomputable section
open scoped Classical Matrix
namespace UPEC

variable {k H : Type} [Field k] [Group H] {n m : ℕ}
  {τ : H →* H} {u : H} {r : H →* Mat k n} {a b : H →* Mat k m}
  {ε : k} {B : Mat k n} {D : Mat k m}

private theorem separating_finrank_le {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] [FiniteDimensional k W]
    {f : V →ₗ[k] W →ₗ[k] k} (hf : f.SeparatingLeft) :
    Module.finrank k V ≤ Module.finrank k W := by
  calc
    Module.finrank k V ≤ Module.finrank k (Module.Dual k W) :=
      LinearMap.finrank_le_finrank_of_injective
        (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hf))
    _ = _ := Subspace.dual_finrank_eq

private theorem even_of_alternating [CharZero k] {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {f : LinearMap.BilinForm k V}
    (hf : f.SeparatingLeft) (h : f.IsAlt) : Even (Module.finrank k V) := by
  let e := Module.finBasis k V
  let M := LinearMap.BilinForm.toMatrix e f
  have hM : M.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e).mp
    (LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hf)
  have hskew : -M = Mᵀ := by
    ext i j
    simp only [M, Matrix.neg_apply, Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact h.neg_eq (e i) (e j)
  by_contra hodd
  have hd : (-M).det = M.det := hskew ▸ Matrix.det_transpose M
  rw [Matrix.det_neg, Fintype.card_fin, (Nat.not_even_iff_odd.mp hodd).neg_one_pow,
    neg_one_mul] at hd
  exact hM (neg_eq_self.mp hd)

private def pairing_entry (r : H →* Mat k n) (a b : H →* Mat k m) (B : Mat k n)
    (i j : Fin m) : HomSpace r a →ₗ[k] HomSpace r b →ₗ[k] k :=
  LinearMap.mk₂ k (fun X Y => (Y.valᵀ * B * X.val) i j)
    (by intros; simp only [Submodule.coe_add, Matrix.mul_add, Matrix.add_apply])
    (by intros; simp only [Submodule.coe_smul_of_tower, Matrix.mul_smul, Matrix.smul_apply])
    (by intros; simp only [Submodule.coe_add, Matrix.transpose_add, Matrix.add_mul,
      Matrix.add_apply])
    (by intros; simp only [Submodule.coe_smul_of_tower, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.smul_apply])

private theorem exists_nonzero_entry (hm : 0 < m) (hD : IsUnit D) :
    ∃ i j, D i j ≠ 0 := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  by_contra! h
  exact hD.ne_zero (Matrix.ext h)

private theorem pullback_hom (hB : Pair τ u r ε B)
    (hD : ∀ h, (b h)ᵀ * D * a (τ h) = D) {P : RecMat k m n}
    (hP : P ∈ HomSpace a r) {Y : RecMat k n m} (hY : Yᵀ * B = D * P) :
    Y ∈ HomSpace r b := by
  intro h
  have heq : (r h * Y)ᵀ * B * r (τ h) = (Y * b h)ᵀ * B * r (τ h) := by
    calc
      _ = Yᵀ * ((r h)ᵀ * B * r (τ h)) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (b h)ᵀ * D * a (τ h) * P := by rw [hB.inv h, hD h, hY]
      _ = (b h)ᵀ * (Yᵀ * B) * r (τ h) := by
        rw [Matrix.mul_assoc, hP (τ h), hY]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.transpose_mul, ← Matrix.mul_assoc]
  have hunit := (Matrix.isUnit_iff_isUnit_det B).mp hB.unit
  have hcancel (Z : RecMat k m n) :
      Z * B * r (τ h) * r ((τ h)⁻¹) * B⁻¹ = Z := by
    rw [Matrix.mul_assoc (Z * B), ← map_mul, mul_inv_cancel, map_one,
      Matrix.mul_one, Matrix.mul_nonsing_inv_cancel_right _ _ hunit]
  apply Matrix.transpose_injective
  have h' := congrArg (fun Z : RecMat k m n => Z * r ((τ h)⁻¹) * B⁻¹) heq
  exact (hcancel _).symm.trans (h'.trans (hcancel _))

-- A retraction P of X yields Y with Yᵀ B X = D. A single nonzero entry of D thus
-- detects every nonzero X when Y ranges over the second multiplicity space.
private theorem pairing_entry_separating (hs : SS r) (ha : Irr a)
    (hB : Pair τ u r ε B) (hD : ∀ h, (b h)ᵀ * D * a (τ h) = D)
    {i j : Fin m} (hij : D i j ≠ 0) :
    (pairing_entry r a b B i j).SeparatingLeft := by
  intro X hX
  apply Subtype.ext
  change X.val = 0
  by_contra hn
  obtain ⟨P, hP, hPX⟩ := simple_retraction hs ha X.property hn
  let Y := (D * P * B⁻¹)ᵀ
  have hY : Yᵀ * B = D * P := by
    unfold Y
    rw [Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB.unit), Matrix.mul_one]
  have hzero := hX ⟨Y, pullback_hom hB hD hP hY⟩
  change (Yᵀ * B * X.val) i j = 0 at hzero
  rw [hY, Matrix.mul_assoc, hPX, Matrix.mul_one] at hzero
  exact hij hzero

private theorem mult_le_of_cross (hs : SS r) (hm : 0 < m) (ha : Irr a)
    (hB : Pair τ u r ε B) (hunit : IsUnit D)
    (hD : ∀ h, (b h)ᵀ * D * a (τ h) = D) :
    Mult r a ≤ Mult r b := by
  obtain ⟨i, j, hij⟩ := exists_nonzero_entry hm hunit
  exact separating_finrank_le (pairing_entry_separating hs ha hB hD hij)

private theorem pullback_invariant (hB : Pair τ u r ε B) {X : RecMat k n m}
    (hX : X ∈ HomSpace r a) (h : H) :
    (a h)ᵀ * (Xᵀ * B * X) * a (τ h) = Xᵀ * B * X := by
  calc
    _ = (X * a h)ᵀ * B * (X * a (τ h)) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Xᵀ * ((r h)ᵀ * B * r (τ h)) * X := by
      rw [← hX h, ← hX (τ h)]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hB.inv h]

private theorem pullback_symmetry (hB : Pair τ u r ε B) {X : RecMat k n m}
    (hX : X ∈ HomSpace r a) :
    (Xᵀ * B * X)ᵀ = ε • (Xᵀ * B * X * a u) := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hB.sym,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc B, hX u]
  simp only [Matrix.mul_assoc]

private theorem dual_cross (τ : H →* H) (a : H →* Mat k m) (h : H) :
    (Dual τ a h)ᵀ * (1 : Mat k m) * a (τ h) = 1 := by
  change (a ((τ h)⁻¹))ᵀᵀ * 1 * a (τ h) = 1
  rw [Matrix.transpose_transpose, Matrix.mul_one, ← map_mul, inv_mul_cancel, map_one]

private theorem cross_dual (ht : Twist τ u) (a : H →* Mat k m) (h : H) :
    (a h)ᵀ * (a u)ᵀ * Dual τ a (τ h) = (a u)ᵀ := by
  change (a h)ᵀ * (a u)ᵀ * (a ((τ (τ h))⁻¹))ᵀ = (a u)ᵀ
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, ← map_mul, ← map_mul, ht.sq]
  group

theorem balance_of_sign {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H]
    {n : ℕ} {τ : H →* H} {u : H} {r : H →* Mat k n} {ε : k}
    (ht : Twist τ u) (he : ε * ε = 1) (hs : SS r) (hb : Sign τ u r ε) :
    Balance τ u r ε := by
  obtain ⟨B, hB⟩ := hb
  intro m hm a ha
  constructor
  -- The two orders of a and its twisted dual give invariant matrices 1 and (a u)ᵀ.
  · apply Nat.le_antisymm
    · exact mult_le_of_cross hs hm ha hB isUnit_one (dual_cross τ a)
    · exact mult_le_of_cross hs hm (irr_dual ht ha) hB
        ((Matrix.isUnit_transpose (a u)).mpr ((Group.isUnit u).map a)) (cross_dual ht a)
  -- For the opposite sign, every diagonal pullback vanishes by uniqueness of sign.
  · rintro ⟨D, hD⟩
    obtain ⟨i, j, hij⟩ := exists_nonzero_entry hm hD.unit
    apply even_of_alternating (pairing_entry_separating hs ha hB hD.inv hij)
    intro X
    change (X.valᵀ * B * X.val) i j = 0
    suffices hz : X.valᵀ * B * X.val = 0 by rw [hz, Matrix.zero_apply]
    by_contra hn
    have hi := pullback_invariant hB X.property
    have hsign : Sign τ u a ε :=
      ⟨_, isUnit_invariant ht ha hi hn, hi, pullback_symmetry hB X.property⟩
    exact not_opposite_sign ht he hm ha hsign ⟨D, hD⟩

end UPEC
