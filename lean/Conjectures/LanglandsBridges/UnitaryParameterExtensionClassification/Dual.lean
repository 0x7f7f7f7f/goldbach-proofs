import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Schur
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Simple

noncomputable section
open scoped Classical Matrix
namespace UPEC
variable {k H : Type} [Field k] [Group H] {m n : ℕ}
variable {τ : H →* H} {u : H}
variable {a : H →* Mat k m} {b : H →* Mat k n} {ε δ : k}

namespace DualProof

theorem twist_contragredient_surj (t : Twist τ u) :
    Function.Surjective (fun h : H => (τ h)⁻¹) := by
  intro h
  refine ⟨τ (u⁻¹ * h⁻¹ * u), ?_⟩
  dsimp
  rw [t.sq]
  group

theorem hom_transpose (τ : H →* H) {X : RecMat k m n} (hx : X ∈ HomSpace a b) :
    Xᵀ ∈ HomSpace (Dual τ b) (Dual τ a) := by
  intro h
  change (b ((τ h)⁻¹))ᵀ * Xᵀ = Xᵀ * (a ((τ h)⁻¹))ᵀ
  rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, mem_homSpace.mp hx]

theorem hom_transpose_rev (t : Twist τ u) {X : RecMat k m n}
    (hx : X ∈ HomSpace (Dual τ a) (Dual τ b)) : Xᵀ ∈ HomSpace b a := by
  intro h
  obtain ⟨g, rfl⟩ := twist_contragredient_surj t h
  have hg := mem_homSpace.mp hx g
  change (a ((τ g)⁻¹))ᵀ * X = X * (b ((τ g)⁻¹))ᵀ at hg
  simpa only [Matrix.transpose_mul, Matrix.transpose_transpose] using
    (congrArg Matrix.transpose hg).symm

theorem hom_twice (t : Twist τ u) (a : H →* Mat k m) :
    a u ∈ HomSpace (Dual τ (Dual τ a)) a := by
  intro h
  change (a (τ ((τ h)⁻¹))⁻¹)ᵀᵀ * a u = a u * a h
  rw [Matrix.transpose_transpose, map_inv τ, inv_inv, t.sq, ← map_mul, ← map_mul]
  group

theorem hom_flip (t : Twist τ u) {X : RecMat k m n}
    (hx : X ∈ HomSpace (Dual τ a) b) :
    Xᵀ * a u ∈ HomSpace (Dual τ b) a :=
  hom_mul (hom_transpose τ hx) (hom_twice t a)

theorem flip_inj (u : H) (a : H →* Mat k m) :
    Function.Injective (fun X : RecMat k m n => Xᵀ * a u) := by
  intro X Y h
  apply Matrix.transpose_injective
  have h' := congrArg (fun Z : RecMat k n m => Z * a u⁻¹) h
  simpa only [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] using h'

theorem transpose_invariant {D : Mat k m} :
    Dᵀ ∈ HomSpace (Dual τ a) a ↔ ∀ h, (a h)ᵀ * D * a (τ h) = D := by
  constructor
  · intro hd h
    have he := mem_homSpace.mp hd h⁻¹
    change (a (τ h⁻¹)⁻¹)ᵀ * Dᵀ = Dᵀ * a h⁻¹ at he
    rw [map_inv τ, inv_inv, ← Matrix.transpose_mul] at he
    have ht := congrArg Matrix.transpose he
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose] at ht
    rw [Matrix.mul_assoc, ht, ← Matrix.mul_assoc, ← Matrix.transpose_mul, ← map_mul,
      inv_mul_cancel, map_one, Matrix.transpose_one, Matrix.one_mul]
  · intro hd h
    change (a ((τ h)⁻¹))ᵀ * Dᵀ = Dᵀ * a h
    apply Matrix.transpose_injective
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose]
    have he := congrArg (fun Z : Mat k m => Z * a ((τ h)⁻¹)) (hd h)
    simpa only [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one] using he.symm

end DualProof

open DualProof

theorem mult_dual_dual_rev (t : Twist τ u) (a : H →* Mat k m) (b : H →* Mat k n) :
    Mult (Dual τ a) (Dual τ b) = Mult b a := by
  let e : HomSpace (Dual τ a) (Dual τ b) ≃ₗ[k] HomSpace b a :=
    { toFun := fun X => ⟨X.valᵀ, hom_transpose_rev t X.property⟩
      invFun := fun Y => ⟨Y.valᵀ, hom_transpose τ Y.property⟩
      left_inv := fun X => Subtype.ext (Matrix.transpose_transpose X.val)
      right_inv := fun Y => Subtype.ext (Matrix.transpose_transpose Y.val)
      map_add' := fun X Y => Subtype.ext (Matrix.transpose_add X.val Y.val)
      map_smul' := fun c X => Subtype.ext (Matrix.transpose_smul c X.val) }
  exact e.finrank_eq

namespace DualProof

variable {r s : H → Mat k m} {X : Mat k m}

theorem unit_symm (hX : X ∈ HomSpace r s) (hu : IsUnit X) :
    ∃ Y ∈ HomSpace s r, X * Y = 1 ∧ Y * X = 1 := by
  obtain ⟨Y, h1, h2⟩ := isUnit_iff_exists.mp hu
  refine ⟨Y, ?_, h1, h2⟩
  intro h
  apply hu.mul_left_cancel
  rw [← Matrix.mul_assoc, ← mem_homSpace.mp hX, Matrix.mul_assoc, h1,
    Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem mult_left_congr (hX : X ∈ HomSpace r s) (hu : IsUnit X) (f : H → Mat k n) :
    Mult r f = Mult s f := by
  obtain ⟨Y, hY, h1, h2⟩ := unit_symm hX hu
  let e : HomSpace r f ≃ₗ[k] HomSpace s f :=
    { toFun := fun Z => ⟨Y * Z.val, hom_mul hY Z.property⟩
      invFun := fun Z => ⟨X * Z.val, hom_mul hX Z.property⟩
      left_inv := by
        intro Z
        apply Subtype.ext
        change X * (Y * Z.val) = Z.val
        rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
      right_inv := by
        intro Z
        apply Subtype.ext
        change Y * (X * Z.val) = Z.val
        rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      map_add' := fun Z W => Subtype.ext (Matrix.mul_add Y Z.val W.val)
      map_smul' := fun c Z => Subtype.ext (Matrix.mul_smul Y c Z.val) }
  exact e.finrank_eq

theorem mult_right_congr (f : H → Mat k n) (hX : X ∈ HomSpace r s) (hu : IsUnit X) :
    Mult f r = Mult f s := by
  obtain ⟨Y, hY, h1, h2⟩ := unit_symm hX hu
  let e : HomSpace f r ≃ₗ[k] HomSpace f s :=
    { toFun := fun Z => ⟨Z.val * X, hom_mul Z.property hX⟩
      invFun := fun Z => ⟨Z.val * Y, hom_mul Z.property hY⟩
      left_inv := by
        intro Z
        apply Subtype.ext
        change Z.val * X * Y = Z.val
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      right_inv := by
        intro Z
        apply Subtype.ext
        change Z.val * Y * X = Z.val
        rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      map_add' := fun Z W => Subtype.ext (Matrix.add_mul Z.val W.val X)
      map_smul' := fun c Z => Subtype.ext (Matrix.smul_mul c Z.val X) }
  exact e.finrank_eq

end DualProof

theorem mult_dual_left_of_sign (sa : Sign τ u a ε) (b : H → Mat k n) :
    Mult (Dual τ a) b = Mult a b := by
  obtain ⟨D, hD⟩ := sa
  exact mult_left_congr (transpose_invariant.mpr hD.inv) ((Matrix.isUnit_transpose D).mpr hD.unit) b

theorem mult_dual_right_of_sign (a : H → Mat k m) (sb : Sign τ u b ε) :
    Mult a (Dual τ b) = Mult a b := by
  obtain ⟨D, hD⟩ := sb
  exact mult_right_congr a (transpose_invariant.mpr hD.inv) ((Matrix.isUnit_transpose D).mpr hD.unit)

theorem mult_dual_rev (t : Twist τ u) (a : H →* Mat k m) (b : H →* Mat k n) :
    Mult (Dual τ a) b = Mult (Dual τ b) a := by
  rw [← mult_dual_dual_rev t b (Dual τ a)]
  exact mult_right_congr (Dual τ b) (hom_twice t a) ((Group.isUnit u).map a)

theorem irr_dual (t : Twist τ u) (ha : Irr a) : Irr (Dual τ a) := by
  intro U hU
  by_cases h : U = ⊥
  · exact Or.inl h
  right
  obtain ⟨p, _, b, X, hX, _, hr⟩ := stable_embedding hU h
  have hn : X ≠ 0 := by
    intro h0
    apply h
    rw [← hr, h0, Matrix.mulVecLin_zero, LinearMap.range_zero]
  have hf : Xᵀ * a u ≠ 0 := by
    intro h0
    apply hn
    apply flip_inj u a
    simpa only [Matrix.transpose_zero, Matrix.zero_mul] using h0
  have hi : Function.Injective (Xᵀ * a u).mulVecLin :=
    hom_injective ha (hom_flip t hX) hf
  have he : (Xᵀ * a u).rank = Fintype.card (Fin m) :=
    (LinearMap.finrank_range_of_inj hi).trans (Module.finrank_pi k)
  have hs : Function.Surjective X.mulVec := by
    apply Matrix.mulVec_surjective_iff_rank_eq_card.mpr
    apply le_antisymm X.rank_le_card_height
    rw [← he, ← Matrix.rank_transpose X]
    exact Matrix.rank_mul_le_left _ _
  rw [← hr, LinearMap.range_eq_top]
  exact hs

theorem isUnit_invariant (t : Twist τ u) (ha : Irr a) {D : Mat k m}
    (hd : ∀ h, (a h)ᵀ * D * a (τ h) = D) (hn : D ≠ 0) : IsUnit D :=
  (Matrix.isUnit_transpose D).mp
    (hom_isUnit (irr_dual t ha) ha (transpose_invariant.mpr hd)
      (Matrix.transpose_eq_zero.not.mpr hn))

variable [IsAlgClosed k]

theorem mult_dual (t : Twist τ u) (ha : Irr a) (hb : Irr b) :
    Mult (Dual τ a) b = Mult a (Dual τ b) :=
  (mult_dual_rev t a b).trans (mult_symm (irr_dual t hb) ha)

theorem mult_dual_dual (t : Twist τ u) (ha : Irr a) (hb : Irr b) :
    Mult (Dual τ a) (Dual τ b) = Mult a b :=
  (mult_dual_dual_rev t a b).trans (mult_symm hb ha)

theorem sign_unique (t : Twist τ u) (hm : 0 < m) (ha : Irr a)
    (sa : Sign τ u a ε) (sb : Sign τ u a δ) : ε = δ := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨D, hD⟩ := sa
  obtain ⟨E, hE⟩ := sb
  obtain ⟨c, hc⟩ := hom_proportional (irr_dual t ha) ha (transpose_invariant.mpr hD.inv)
    (Matrix.transpose_eq_zero.not.mpr hD.unit.ne_zero) (transpose_invariant.mpr hE.inv)
  have ht : E = c • D := by
    rw [← Matrix.transpose_inj, Matrix.transpose_smul, hc]
  apply smul_left_injective k (hE.unit.mul ((Group.isUnit u).map a)).ne_zero
  change ε • (E * a u) = δ • (E * a u)
  rw [← hE.sym, hc, hD.sym, ht, Matrix.smul_mul, smul_comm]

theorem sign_of_mult_dual_ne_zero (t : Twist τ u) (he : ε * ε = 1) (hm : 0 < m)
    (ha : Irr a) (h : Mult a (Dual τ a) ≠ 0) :
    Sign τ u a ε ∨ Sign τ u a (-ε) := by
  let : NeZero m := ⟨hm.ne'⟩
  have hd := irr_dual t ha
  rw [mult_symm ha hd] at h
  obtain ⟨Y, hY, hn⟩ := mult_ne_zero_iff.mp h
  have hu := hom_isUnit hd ha hY hn
  have hinv : ∀ g, (a g)ᵀ * Yᵀ * a (τ g) = Yᵀ := by
    rw [← transpose_invariant, Matrix.transpose_transpose]
    exact hY
  obtain ⟨c, hc⟩ := hom_proportional hd ha hY hn (hom_flip t hY)
  have hi : (Yᵀ * a u)ᵀ * a u = Y := by
    have h1 := hinv u
    rw [t.fix] at h1
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose h1
  have hs : Y = c • (Yᵀ * a u) := by
    calc
      Y = (Yᵀ * a u)ᵀ * a u := hi.symm
      _ = c • (Yᵀ * a u) := by rw [hc, Matrix.transpose_smul, Matrix.smul_mul, hc]
  have he' : c * c = 1 := by
    apply smul_left_injective k hu.ne_zero
    simpa only [one_smul, smul_smul, hc] using hs.symm
  have hsign : Sign τ u a c := by
    refine ⟨Yᵀ, (Matrix.isUnit_transpose Y).mpr hu, hinv, ?_⟩
    rw [Matrix.transpose_transpose, ← hs]
  have hsq : c ^ 2 = ε ^ 2 := by rw [sq, sq, he', he]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
  · exact Or.inl hsign
  · exact Or.inr hsign

omit [IsAlgClosed k] in
theorem sign_of_mult_ne_zero (ha : Irr a) (hb : Irr b)
    (h : Mult a b ≠ 0) (sb : Sign τ u b ε) : Sign τ u a ε := by
  obtain ⟨X, hX, hn⟩ := mult_ne_zero_iff.mp h
  obtain rfl := hom_dim_eq ha hb hX hn
  obtain ⟨Y, hY, hyx, hxy⟩ := hom_inverse ha hb hX hn
  have hu : IsUnit Y := isUnit_iff_exists.mpr ⟨X, hyx, hxy⟩
  obtain ⟨B, hB⟩ := sb
  refine ⟨Yᵀ * B * Y, (((Matrix.isUnit_transpose Y).mpr hu).mul hB.unit).mul hu, ?_, ?_⟩
  · rw [← transpose_invariant, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    exact hom_mul (hom_transpose τ hY) (hom_mul (transpose_invariant.mpr hB.inv) hY)
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hB.sym, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc B, hY u]
    simp only [Matrix.mul_assoc]

variable [CharZero k]

theorem not_opposite_sign (t : Twist τ u) (he : ε * ε = 1) (hm : 0 < m)
    (ha : Irr a) (sa : Sign τ u a ε) : ¬ Sign τ u a (-ε) := by
  intro sb
  have hne : ε ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at he
    exact zero_ne_one he
  exact (neg_ne_self.mpr hne) (sign_unique t hm ha sb sa)

theorem mult_eq_zero_of_opposite_sign (t : Twist τ u) (he : ε * ε = 1)
    (ha : Irr a) (hb : Irr b) (sa : Sign τ u a ε) (sb : Sign τ u b (-ε)) :
    Mult a b = 0 := by
  by_contra h
  have hm : 0 < m := by
    obtain ⟨X, _, hn⟩ := mult_ne_zero_iff.mp h
    apply Nat.pos_of_ne_zero
    intro heq
    subst m
    exact hn (Subsingleton.elim X 0)
  exact not_opposite_sign t he hm ha sa (sign_of_mult_ne_zero ha hb h sb)

end UPEC
