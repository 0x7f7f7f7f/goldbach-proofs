import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical
namespace UPEC

variable {k H : Type} [Field k] {n m l : ℕ}
variable {r : H → Mat k n} {a : H → Mat k m} {b : H → Mat k l}
variable {X Y : RecMat k n m}

theorem hom_mul {Z : RecMat k m l} (hX : X ∈ HomSpace r a)
    (hZ : Z ∈ HomSpace a b) : X * Z ∈ HomSpace r b := by
  intro h
  rw [← Matrix.mul_assoc, hX h, Matrix.mul_assoc,
    hZ h, Matrix.mul_assoc]

theorem hom_stable_ker (hX : X ∈ HomSpace r a) :
    Stable a (LinearMap.ker X.mulVecLin) := by
  intro h v hv
  change X.mulVec v = 0 at hv
  change X.mulVec ((a h).mulVec v) = 0
  rw [Matrix.mulVec_mulVec, ← hX h, ← Matrix.mulVec_mulVec,
    hv, Matrix.mulVec_zero]

theorem hom_stable_range (hX : X ∈ HomSpace r a) :
    Stable r (LinearMap.range X.mulVecLin) := by
  rintro h _ ⟨v, rfl⟩
  refine ⟨(a h).mulVec v, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hX h]

private theorem schur_mulVecLin_ne_zero (hn : X ≠ 0) : X.mulVecLin ≠ 0 := by
  intro h
  apply hn
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec]
  exact LinearMap.congr_fun h v

theorem hom_injective (ha : Irr a) (hX : X ∈ HomSpace r a) (hn : X ≠ 0) :
    Function.Injective X.mulVec := by
  have hker := ha _ (hom_stable_ker hX)
  exact LinearMap.ker_eq_bot.mp <|
    hker.resolve_right (fun ht => schur_mulVecLin_ne_zero hn (LinearMap.ker_eq_top.mp ht))

theorem hom_surjective (hr : Irr r) (hX : X ∈ HomSpace r a) (hn : X ≠ 0) :
    Function.Surjective X.mulVec := by
  have hran := hr _ (hom_stable_range hX)
  exact LinearMap.range_eq_top.mp <|
    hran.resolve_left (fun hb => schur_mulVecLin_ne_zero hn (LinearMap.range_eq_bot.mp hb))

theorem hom_dim_eq (hr : Irr r) (ha : Irr a) (hX : X ∈ HomSpace r a) (hn : X ≠ 0) :
    n = m := by
  let e := LinearEquiv.ofBijective X.mulVecLin
    ⟨hom_injective ha hX hn, hom_surjective hr hX hn⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using e.finrank_eq.symm

theorem hom_inverse (hr : Irr r) (ha : Irr a) (hX : X ∈ HomSpace r a) (hn : X ≠ 0) :
    ∃ Z ∈ HomSpace a r, Z * X = 1 ∧ X * Z = 1 := by
  let e := LinearEquiv.ofBijective X.mulVecLin
    ⟨hom_injective ha hX hn, hom_surjective hr hX hn⟩
  let Z := LinearMap.toMatrix' e.symm.toLinearMap
  have hZX : Z * X = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    exact (LinearMap.toMatrix'_mulVec e.symm.toLinearMap (X.mulVec v)).trans
      (e.symm_apply_apply v)
  have hXZ : X * Z = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    unfold Z
    rw [LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply v
  refine ⟨Z, ?_, hZX, hXZ⟩
  intro h
  calc
    a h * Z = Z * (X * a h) * Z := by rw [← Matrix.mul_assoc Z X, hZX, Matrix.one_mul]
    _ = Z * r h := by
      rw [← hX h, Matrix.mul_assoc Z, Matrix.mul_assoc (r h),
        hXZ, Matrix.mul_one]

theorem hom_isUnit {s : H → Mat k n} {T : Mat k n} (hr : Irr r) (hs : Irr s)
    (hT : T ∈ HomSpace r s) (hn : T ≠ 0) : IsUnit T := by
  obtain ⟨Z, _, hZT, hTZ⟩ := hom_inverse hr hs hT hn
  exact ⟨⟨T, Z, hTZ, hZT⟩, rfl⟩

theorem mult_ne_zero_iff :
    Mult r a ≠ 0 ↔ ∃ X ∈ HomSpace r a, X ≠ 0 := by
  exact Submodule.finrank_eq_zero.not.trans (Submodule.ne_bot_iff _)

variable [IsAlgClosed k]

theorem hom_scalar {T : Mat k m} (ha : Irr a) (hT : T ∈ HomSpace a a) :
    ∃ c : k, T = c • (1 : Mat k m) := by
  cases isEmpty_or_nonempty (Fin m) with
  | inl h => exact ⟨0, Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T.mulVecLin
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    refine ⟨c, sub_eq_zero.mp ?_⟩
    by_contra hn
    have h1 : (1 : Mat k m) ∈ HomSpace a a := by
      intro g
      rw [Matrix.mul_one, Matrix.one_mul]
    have hsub := (HomSpace a a).sub_mem hT ((HomSpace a a).smul_mem c h1)
    apply hv.2
    apply hom_injective ha hsub hn
    rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact sub_eq_zero.mpr hv.apply_eq_smul

theorem hom_proportional (hr : Irr r) (ha : Irr a)
    (hX : X ∈ HomSpace r a) (hn : X ≠ 0) (hY : Y ∈ HomSpace r a) :
    ∃ c : k, Y = c • X := by
  obtain ⟨Z, hZ, _, hXZ⟩ := hom_inverse hr ha hX hn
  obtain ⟨c, hc⟩ := hom_scalar ha (hom_mul hZ hY)
  refine ⟨c, ?_⟩
  calc
    Y = X * (Z * Y) := by rw [← Matrix.mul_assoc, hXZ, Matrix.one_mul]
    _ = c • X := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

theorem mult_eq_one (hr : Irr r) (ha : Irr a) (hX : X ∈ HomSpace r a) (hn : X ≠ 0) :
    Mult r a = 1 := by
  let x : HomSpace r a := ⟨X, hX⟩
  have hx : x ≠ 0 := fun h => hn (congrArg Subtype.val h)
  apply (finrank_eq_one_iff_of_ne_zero' (K := k) x hx).mpr
  intro y
  obtain ⟨c, hc⟩ := hom_proportional hr ha hX hn y.property
  exact ⟨c, Subtype.ext hc.symm⟩

theorem mult_le_one (hr : Irr r) (ha : Irr a) : Mult r a ≤ 1 := by
  by_cases hz : Mult r a = 0
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨_, hX, hn⟩ := mult_ne_zero_iff.mp hz
  exact (mult_eq_one hr ha hX hn).le

theorem mult_self (ha : Irr a) (hm : 0 < m) : Mult a a = 1 := by
  let : NeZero m := ⟨hm.ne'⟩
  apply mult_eq_one ha ha (X := 1) _ one_ne_zero
  intro h
  rw [Matrix.mul_one, Matrix.one_mul]

private theorem schur_mult_le_rev (hr : Irr r) (ha : Irr a) :
    Mult r a ≤ Mult a r := by
  by_cases hz : Mult r a = 0
  · exact hz.le.trans (Nat.zero_le _)
  obtain ⟨X, hX, hn⟩ := mult_ne_zero_iff.mp hz
  obtain ⟨Z, hZ, hZX, _⟩ := hom_inverse hr ha hX hn
  have hnZ : Z ≠ 0 := by
    intro he
    apply hn
    calc
      X = X * (Z * X) := by rw [hZX, Matrix.mul_one]
      _ = 0 := by rw [he, Matrix.zero_mul, Matrix.mul_zero]
  rw [mult_eq_one hr ha hX hn, mult_eq_one ha hr hZ hnZ]

theorem mult_symm (hr : Irr r) (ha : Irr a) : Mult r a = Mult a r :=
  le_antisymm (schur_mult_le_rev hr ha) (schur_mult_le_rev ha hr)

end UPEC
