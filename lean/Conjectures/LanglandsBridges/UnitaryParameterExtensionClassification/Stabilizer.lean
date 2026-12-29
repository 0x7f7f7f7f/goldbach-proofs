import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Simple

noncomputable section
open scoped Classical Matrix
namespace UPEC

namespace Stabilizer

variable {k H : Type} [Field k] [Group H] {n m : ℕ}
  {τ : H →* H} {u : H} {r : H →* Mat k n} {a : H →* Mat k m}
  {ε : k} {B : Mat k n} {C : Mat k m}

/- For a nonzero skew-adjoint endomorphism this gives distinct isometries
   for all scalars outside the spectra of A and -A. -/
private def cayley (A : Mat k n) (t : k) : Mat k n :=
  (t • (1 : Mat k n) - A) * (t • (1 : Mat k n) + A)⁻¹

private theorem cayley_mul {A : Mat k n} {t : k}
    (hd : IsUnit (t • (1 : Mat k n) + A)) :
    cayley A t * (t • (1 : Mat k n) + A) = t • (1 : Mat k n) - A :=
  Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hd)

private theorem cayley_isometry {A : Mat k n} (hsk : Aᵀ * B = -(B * A)) {t : k}
    (hd : IsUnit (t • (1 : Mat k n) + A)) :
    (cayley A t)ᵀ * B * cayley A t = B := by
  let D := t • (1 : Mat k n) + A
  let N := t • (1 : Mat k n) - A
  have hD : Dᵀ * B = B * N := by
    unfold D N
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hsk, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.mul_one, sub_eq_add_neg]
  have hN : Nᵀ * B = B * D := by
    unfold D N
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hsk, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_one, sub_neg_eq_add]
  have hDN : D * N = N * D := by
    unfold D N
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub]
    abel
  have hdt : IsUnit Dᵀ := (Matrix.isUnit_transpose _).mpr hd
  apply hd.mul_right_cancel
  apply hdt.mul_left_cancel
  calc
    Dᵀ * ((cayley A t)ᵀ * B * cayley A t * D) =
        (cayley A t * D)ᵀ * B * (cayley A t * D) := by
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = Nᵀ * B * N := by rw [show cayley A t * D = N from cayley_mul hd]
    _ = Dᵀ * (B * D) := by
      rw [← Matrix.mul_assoc Dᵀ, hD, hN, Matrix.mul_assoc, Matrix.mul_assoc, hDN]

private theorem cayley_mem {A : Mat k n} (hA : A ∈ HomSpace r r)
    (hsk : Aᵀ * B = -(B * A)) {t : k} (hd : IsUnit (t • (1 : Mat k n) + A))
    (hn : IsUnit (t • (1 : Mat k n) - A)) : cayley A t ∈ IsomSet r B B := by
  refine ⟨hn.mul (Matrix.isUnit_nonsing_inv_iff.mpr hd), ?_, cayley_isometry hsk hd⟩
  intro h
  have hD : r h * (t • (1 : Mat k n) + A) = (t • (1 : Mat k n) + A) * r h := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, (mem_homSpace.mp hA) h]
  apply hd.mul_right_cancel
  rw [Matrix.mul_assoc, hD, ← Matrix.mul_assoc, cayley_mul hd, Matrix.mul_assoc,
    cayley_mul hd, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, (mem_homSpace.mp hA) h]

private theorem cayley_inj [CharZero k] {A : Mat k n} (ha : A ≠ 0) {s t : k}
    (hs : IsUnit (s • (1 : Mat k n) + A)) (ht : IsUnit (t • (1 : Mat k n) + A))
    (he : cayley A s = cayley A t) : s = t := by
  by_contra hst
  have hsub : cayley A s * ((s - t) • (1 : Mat k n)) = (s - t) • (1 : Mat k n) := by
    rw [sub_smul, ← add_sub_add_right_eq_sub (s • (1 : Mat k n)) (t • (1 : Mat k n)) A,
      Matrix.mul_sub, cayley_mul hs, he, cayley_mul ht]
    abel
  have h1 : cayley A s = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_one] at hsub
    exact smul_right_injective _ (sub_ne_zero.mpr hst) hsub
  have heq := cayley_mul hs
  rw [h1, Matrix.one_mul, sub_eq_add_neg] at heq
  have h2 : (2 : k) • A = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (add_left_cancel heq)
  exact ha ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

private theorem skew_eq_zero [CharZero k] (hf : (IsomSet r B B).Finite)
    {A : Mat k n} (hA : A ∈ HomSpace r r) (hsk : Aᵀ * B = -(B * A)) : A = 0 := by
  by_contra ha
  let S := (spectrum k A ∪ spectrum k (-A))ᶜ
  have hS : S.Infinite := ((Matrix.finite_spectrum A).union
    (Matrix.finite_spectrum (-A))).infinite_compl
  have good (t : k) (ht : t ∈ S) :
      IsUnit (t • (1 : Mat k n) + A) ∧ IsUnit (t • (1 : Mat k n) - A) := by
    have h₁ : t ∉ spectrum k A := fun h => ht (Or.inl h)
    have h₂ : t ∉ spectrum k (-A) := fun h => ht (Or.inr h)
    simpa only [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, sub_neg_eq_add]
      using And.intro h₂ h₁
  apply hS.not_finite
  refine Set.Finite.of_injOn (f := cayley A) ?_ ?_ hf
  · exact fun t ht => cayley_mem hA hsk (good t ht).1 (good t ht).2
  · exact fun s hs t ht => cayley_inj ha (good s hs).1 (good t ht).1

private theorem pair_inv' (hb : Pair τ u r ε B) (h : H) :
    (r h)ᵀ * B = B * r (τ (h⁻¹)) := by
  calc
    _ = (r h)ᵀ * B * r (τ h) * r (τ (h⁻¹)) := by
      rw [Matrix.mul_assoc, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
        Matrix.mul_one]
    _ = _ := by rw [hb.inv]

/- Using the transpose of the adjoint equation avoids inverting τ. -/
private theorem adjoint_exists (hb : Pair τ u r ε B) (hc : Pair τ u a ε C)
    {Y : RecMat k m n} (hy : Y ∈ HomSpace a r) :
    ∃ Z ∈ HomSpace r a, Zᵀ * B = C * Y := by
  let Z := (C * Y * B⁻¹)ᵀ
  have hdet := (Matrix.isUnit_iff_isUnit_det B).mp hb.unit
  have hz : Zᵀ * B = C * Y := by
    unfold Z
    rw [Matrix.transpose_transpose, Matrix.nonsing_inv_mul_cancel_right _ _ hdet]
  refine ⟨Z, ?_, hz⟩
  intro h
  apply Matrix.transpose_injective
  have hh : (r h * Z)ᵀ * B = (Z * a h)ᵀ * B := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc, pair_inv' hb,
      ← Matrix.mul_assoc, hz, Matrix.mul_assoc (a h)ᵀ, hz, ← Matrix.mul_assoc (a h)ᵀ,
      pair_inv' hc, Matrix.mul_assoc, Matrix.mul_assoc, (mem_homSpace.mp hy) (τ (h⁻¹))]
  simpa only [Matrix.mul_nonsing_inv_cancel_right _ _ hdet] using
    congrArg (fun T : RecMat k m n => T * B⁻¹) hh

private theorem selfadjoint [CharZero k] (he : ε ≠ 0) (hb : Pair τ u r ε B)
    (hf : (IsomSet r B B).Finite) {X : Mat k n} (hx : X ∈ HomSpace r r) :
    Xᵀ * B = B * X := by
  obtain ⟨Z, hz, hzx⟩ := adjoint_exists hb hb hx
  have hxz : B * Z = Xᵀ * B := by
    have hu : IsUnit (r u) := (Group.isUnit u).map r
    apply hu.mul_right_cancel
    apply smul_right_injective _ he
    have h := congrArg Matrix.transpose hzx
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hb.sym,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, (mem_homSpace.mp hz) u,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h
    exact h
  have hsk : (X - Z)ᵀ * B = -(B * (X - Z)) := by
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hzx, hxz, neg_sub]
  have heq := sub_eq_zero.mp (skew_eq_zero hf ((HomSpace r r).sub_mem hx hz) hsk)
  exact hxz.symm.trans (congrArg (B * ·) heq.symm)

private theorem centralizer_comm [CharZero k] (he : ε ≠ 0) (hb : Pair τ u r ε B)
    (hf : (IsomSet r B B).Finite) {X Y : Mat k n}
    (hx : X ∈ HomSpace r r) (hy : Y ∈ HomSpace r r) : X * Y = Y * X := by
  apply hb.unit.mul_left_cancel
  rw [← selfadjoint he hb hf (hom_mul hx hy), Matrix.transpose_mul, Matrix.mul_assoc,
    selfadjoint he hb hf hx, ← Matrix.mul_assoc, selfadjoint he hb hf hy, Matrix.mul_assoc]

/- Self-adjointness of the projection X Y supplies a left inverse for the
   restricted form Xᵀ B X. -/
private theorem restrict_pair [CharZero k] (he : ε ≠ 0) (hb : Pair τ u r ε B)
    (hf : (IsomSet r B B).Finite) {X : RecMat k n m} {Y : RecMat k m n}
    (hx : X ∈ HomSpace r a) (hy : Y ∈ HomSpace a r) (hyx : Y * X = 1) :
    Pair τ u a ε (Xᵀ * B * X) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hb.unit
  constructor
  · have hproj : Yᵀ * (Xᵀ * B * X) = B * X := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
        selfadjoint he hb hf (hom_mul hx hy), Matrix.mul_assoc, Matrix.mul_assoc,
        hyx, Matrix.mul_one]
    have hleft : Y * B⁻¹ * Yᵀ * (Xᵀ * B * X) = 1 := by
      rw [Matrix.mul_assoc, hproj, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ hdet, hyx]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse hleft)
  · intro h
    calc
      _ = (X * a h)ᵀ * B * (X * a (τ h)) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = Xᵀ * ((r h)ᵀ * B * r (τ h)) * X := by
        rw [← (mem_homSpace.mp hx) h, ← (mem_homSpace.mp hx) (τ h), Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hb.inv]
  · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hb.sym,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc B, (mem_homSpace.mp hx) u]
    simp only [Matrix.mul_assoc]

private theorem mult_one_iff {X : RecMat k n m} (hx : X ∈ HomSpace r a) (hx0 : X ≠ 0) :
    Mult r a = 1 ↔ ∀ Z ∈ HomSpace r a, ∃ c : k, Z = c • X := by
  have hle : Submodule.span k {X} ≤ HomSpace r a :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hx
  constructor
  · intro hm Z hz
    have heq : Submodule.span k {X} = HomSpace r a :=
      Submodule.eq_of_le_of_finrank_eq hle ((finrank_span_singleton hx0).trans hm.symm)
    rw [← heq, Submodule.mem_span_singleton] at hz
    obtain ⟨c, hc⟩ := hz
    exact ⟨c, hc.symm⟩
  · intro h
    have heq : HomSpace r a = Submodule.span k {X} := by
      apply le_antisymm _ hle
      intro Z hz
      obtain ⟨c, hc⟩ := h Z hz
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    unfold Mult
    rw [heq, finrank_span_singleton hx0]

private theorem mult_one_of_finite [CharZero k] [IsAlgClosed k] (he : ε ≠ 0)
    (hb : Pair τ u r ε B) (hf : (IsomSet r B B).Finite) (ha : Irr a)
    {X : RecMat k n m} {Y : RecMat k m n} (hx : X ∈ HomSpace r a) (hx0 : X ≠ 0)
    (hy : Y ∈ HomSpace a r) (hyx : Y * X = 1) : Mult r a = 1 := by
  apply (mult_one_iff hx hx0).mpr
  intro Z hz
  obtain ⟨c, hc⟩ := hom_scalar ha (hom_mul hy hz)
  have hcomm := centralizer_comm he hb hf (hom_mul hx hy) (hom_mul hz hy)
  refine ⟨c, ?_⟩
  calc
    Z = Z * Y * (X * Y) * X := by simp only [Matrix.mul_assoc, hyx, Matrix.mul_one]
    _ = X * Y * (Z * Y) * X := by rw [hcomm]
    _ = X * (Y * Z) := by simp only [Matrix.mul_assoc, hyx, Matrix.mul_one]
    _ = c • X := by rw [hc, Matrix.mul_smul, Matrix.mul_one]

private theorem restrict_ne_zero (hm : 0 < m) (hb : Pair τ u r ε B) (hc : Pair τ u a ε C)
    {X : RecMat k n m} {Y : RecMat k m n} (hx : X ∈ HomSpace r a) (hx0 : X ≠ 0)
    (hy : Y ∈ HomSpace a r) (hyx : Y * X = 1) (hmult : Mult r a = 1) :
    Xᵀ * B * X ≠ 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨Z, hz, hzy⟩ := adjoint_exists hb hc hy
  obtain ⟨z, heq⟩ := (mult_one_iff hx hx0).mp hmult Z hz
  have hC : z • (Xᵀ * B * X) = C := by
    calc
      _ = Zᵀ * B * X := by rw [heq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul]
      _ = C := by rw [hzy, Matrix.mul_assoc, hyx, Matrix.mul_one]
  intro he
  apply hc.unit.ne_zero
  rw [← hC, he, smul_zero]

private theorem acts_by_sign {X : RecMat k n m} (hx : X ∈ HomSpace r a) (hx0 : X ≠ 0)
    (hmult : Mult r a = 1) (hn : Xᵀ * B * X ≠ 0)
    {T : Mat k n} (ht : T ∈ IsomSet r B B) : T * X = X ∨ T * X = -X := by
  have ht' : T ∈ HomSpace r r := fun h => (ht.2.1 h).symm
  obtain ⟨t, heq⟩ := (mult_one_iff hx hx0).mp hmult _ (hom_mul ht' hx)
  have ht2 : t ^ 2 = 1 := by
    apply smul_left_injective k hn
    calc
      t ^ 2 • (Xᵀ * B * X) = (T * X)ᵀ * B * (T * X) := by
        rw [heq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
          Matrix.mul_smul, smul_smul, sq]
      _ = Xᵀ * (Tᵀ * B * T) * X := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = (1 : k) • (Xᵀ * B * X) := by rw [ht.2.2, one_smul]
  rcases sq_eq_one_iff.mp ht2 with h | h
  · left
    rw [heq, h, one_smul]
  · right
    rw [heq, h, neg_smul, one_smul]

/- Each simple submodule consists of vectors with at most two images.
   Semisimplicity then forces the finite-orbit submodule to be the whole space. -/
private def finiteOrbit (S : Set (Mat k n)) : Submodule k (Vec k n) := by
  refine closedSubspace k {v | ((fun T => T.mulVec v) '' S).Finite} ?_ ?_ ?_
  · refine (Set.finite_singleton 0).subset ?_
    rintro _ ⟨T, _, rfl⟩
    exact Matrix.mulVec_zero T
  · intro v w hv hw
    refine (Set.Finite.image2 (· + ·) hv hw).subset ?_
    rintro _ ⟨T, ht, rfl⟩
    exact ⟨_, ⟨T, ht, rfl⟩, _, ⟨T, ht, rfl⟩, (Matrix.mulVec_add T v w).symm⟩
  · intro c v hv
    refine (Set.Finite.image (c • ·) hv).subset ?_
    rintro _ ⟨T, ht, rfl⟩
    exact ⟨_, ⟨T, ht, rfl⟩, (Matrix.mulVec_smul T c v).symm⟩

private theorem finiteOrbit_stable : Stable r (finiteOrbit (IsomSet r B B)) := by
  intro h v hv
  refine (Set.Finite.image (r h).mulVec hv).subset ?_
  rintro _ ⟨T, ht, rfl⟩
  refine ⟨_, ⟨T, ht, rfl⟩, ?_⟩
  change (r h).mulVec (T.mulVec v) = T.mulVec ((r h).mulVec v)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ht.2.1 h]

private theorem range_le_finiteOrbit {X : RecMat k n m} {S : Set (Mat k n)}
    (h : ∀ T ∈ S, T * X = X ∨ T * X = -X) :
    LinearMap.range X.mulVecLin ≤ finiteOrbit S := by
  rintro _ ⟨v, rfl⟩
  refine ((Set.finite_singleton (-X.mulVec v)).insert (X.mulVec v)).subset ?_
  rintro _ ⟨T, ht, rfl⟩
  change T.mulVec (X.mulVec v) ∈ _
  rw [Matrix.mulVec_mulVec]
  rcases h T ht with hT | hT
  · exact Or.inl (by rw [hT])
  · exact Or.inr (show (T * X).mulVec v = -X.mulVec v by rw [hT, Matrix.neg_mulVec])

private theorem finite_of_finiteOrbit_eq_top {S : Set (Mat k n)}
    (h : finiteOrbit S = ⊤) : S.Finite := by
  have hcol (j : Fin n) : ((fun T => T.col j) '' S).Finite := by
    have hj : ((fun T => T.mulVec (Pi.single j 1)) '' S).Finite :=
      Submodule.eq_top_iff'.mp h (Pi.single j 1)
    simpa only [Matrix.mulVec_single_one] using hj
  refine Set.Finite.of_injOn (f := Matrix.col) ?_ Matrix.col_injective.injOn
    (Set.Finite.pi hcol)
  exact fun T ht j _ => ⟨T, ht, rfl⟩

private theorem finite_of_elliptic (hs : SS r) (hb : Pair τ u r ε B)
    (hell : Elliptic τ u r ε) : (IsomSet r B B).Finite := by
  apply finite_of_finiteOrbit_eq_top
  obtain ⟨V, hv, hc⟩ := hs _ (finiteOrbit_stable (B := B))
  by_contra hne
  have hv0 : V ≠ ⊥ := by
    intro h
    apply hne
    simpa only [h, sup_bot_eq] using hc.sup_eq_top
  obtain ⟨m, hm, a, ha, X, hx, hx0, hXV⟩ := stable_simple hv hv0
  obtain ⟨hmult, C, hC⟩ := hell m hm a ha (mult_ne_zero_iff.mpr ⟨X, hx, hx0⟩)
  obtain ⟨Y, hy, hyx⟩ := simple_retraction hs ha hx hx0
  have hn := restrict_ne_zero hm hb hC hx hx0 hy hyx hmult
  have hle : LinearMap.range X.mulVecLin ≤ finiteOrbit (IsomSet r B B) :=
    range_le_finiteOrbit (fun _ ht => acts_by_sign hx hx0 hmult hn ht)
  have hbot : LinearMap.range X.mulVecLin = ⊥ :=
    le_bot_iff.mp ((le_inf hle hXV).trans hc.disjoint.le_bot)
  apply hx0
  apply Matrix.mulVec_injective
  funext v
  rw [Matrix.zero_mulVec]
  exact LinearMap.congr_fun (LinearMap.range_eq_bot.mp hbot) v

end Stabilizer

theorem finite_iff_elliptic {k H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H]
    {n : ℕ} {τ : H →* H} {u : H} {r : H →* Mat k n} {ε : k} {B : Mat k n}
    (_ht : Twist τ u) (he : ε * ε = 1) (hs : SS r) (hb : Pair τ u r ε B) :
    (IsomSet r B B).Finite ↔ Elliptic τ u r ε := by
  refine ⟨?_, Stabilizer.finite_of_elliptic hs hb⟩
  intro hf m _ a ha hmult
  have he0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one he
  obtain ⟨X, hx, hx0⟩ := mult_ne_zero_iff.mp hmult
  obtain ⟨Y, hy, hyx⟩ := simple_retraction hs ha hx hx0
  exact ⟨Stabilizer.mult_one_of_finite he0 hb hf ha hx hx0 hy hyx,
    Xᵀ * B * X, Stabilizer.restrict_pair he0 hb hf hx hy hyx⟩

end UPEC
