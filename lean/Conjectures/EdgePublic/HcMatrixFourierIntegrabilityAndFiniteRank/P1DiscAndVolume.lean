import Mathlib

noncomputable section

open MeasureTheory Filter Topology Polynomial
open scoped Classical BigOperators ENNReal NNReal

namespace HcMatFourier

/-! ### Module 1: Diagonal discriminant slice `D₀`, 1D polynomial sublevel bound, and Clause 2 box/subgroup volume -/

section Defs

variable {F : Type*} [Ring F] {a : ℕ}

def adMat (X : Matrix (Fin a) (Fin a) F) :
    Matrix (Fin a × Fin a) (Fin a × Fin a) F :=
  fun i j => X i.1 j.1 * (if j.2 = i.2 then 1 else 0) -
    (if i.1 = j.1 then 1 else 0) * X j.2 i.2

def discD {F : Type*} [CommRing F] {a : ℕ} (X : Matrix (Fin a) (Fin a) F) : F :=
  (Matrix.charpoly (adMat X)).coeff a

def unitO {F : Type*} [NontriviallyNormedField F] {a : ℕ}
    (g : (Matrix (Fin a) (Fin a) F)ˣ) : Prop :=
  ∀ i j, ‖(g : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1 ∧
    ‖(↑g⁻¹ : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1

end Defs

/-! #### Small helpers -/

section Helpers

lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Polynomial.coeff_add, ih, Finset.sum_insert hxs]

lemma finset_prod_lt_prod_pos {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) (hs : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs]
    have hfx : 0 < f x := hf x (Finset.mem_insert_self x s)
    have hfgx : f x < g x := hfg x (Finset.mem_insert_self x s)
    by_cases hse : s.Nonempty
    · have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)) hse
      have hfs_pos : 0 < ∏ i ∈ s, f i :=
        Finset.prod_pos fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact mul_lt_mul'' hfgx ih' hfx.le hfs_pos.le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse, Finset.prod_empty, mul_one,
        Finset.prod_empty, mul_one]
      exact hfgx

lemma ultrametric_norm_sum_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {ι : Type*} (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hf x (Finset.mem_insert_self x s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma ultrametric_norm_sum_lt {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {ι : Type*} (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 < C) (hf : ∀ i ∈ s, ‖f i‖ < C) :
    ‖∑ i ∈ s, f i‖ < C := by
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | @insert x s hxs ih =>
    rw [Finset.sum_insert hxs]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (hf x (Finset.mem_insert_self x s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma continuous_prod_finset {α β ι : Type*} [TopologicalSpace α] [CommMonoid β]
    [TopologicalSpace β] [ContinuousMul β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s his ih =>
    simp_rw [Finset.prod_insert his]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! #### Clause 1: Diagonal `D₀` and polynomial `P(u) = D(Z + u • D₀)` -/

section Clause1

variable {F : Type*} [CommRing F] {a : ℕ}

lemma adMat_add (X Y : Matrix (Fin a) (Fin a) F) :
    adMat (X + Y) = adMat X + adMat Y := by
  ext i j
  simp only [adMat, Matrix.add_apply]
  ring

lemma adMat_smul (c : F) (X : Matrix (Fin a) (Fin a) F) :
    adMat (c • X) = c • adMat X := by
  ext i j
  simp only [adMat, Matrix.smul_apply, smul_eq_mul]
  ring

lemma adMat_diagonal (v : Fin a → F) :
    adMat (Matrix.diagonal v) =
      Matrix.diagonal (fun ij : Fin a × Fin a => v ij.1 - v ij.2) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [adMat, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, eq_comm]

lemma charpoly_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → F) :
    (Matrix.diagonal w).charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (w i)) := by
  unfold Matrix.charpoly Matrix.charmatrix
  have heq : Matrix.scalar ι Polynomial.X - Polynomial.C.mapMatrix (Matrix.diagonal w) =
      Matrix.diagonal (fun i : ι => Polynomial.X - Polynomial.C (w i)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [heq, Matrix.det_diagonal]

lemma discD_diagonal (v : Fin a → F) :
    discD (Matrix.diagonal v) =
      ∏ ij ∈ Finset.univ.filter (fun p : Fin a × Fin a => p.1 ≠ p.2), -(v ij.1 - v ij.2) := by
  unfold discD
  rw [adMat_diagonal, charpoly_diagonal]
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    (s := (Finset.univ : Finset (Fin a × Fin a)))
    (p := fun p : Fin a × Fin a => p.1 = p.2)
    (f := fun ij : Fin a × Fin a => Polynomial.X - Polynomial.C (v ij.1 - v ij.2))
  rw [← hsplit]
  have hdiag : (∏ ij ∈ Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2),
      (Polynomial.X - Polynomial.C (v ij.1 - v ij.2))) = Polynomial.X ^ a := by
    have h1 : ∀ ij ∈ Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2),
        Polynomial.X - Polynomial.C (v ij.1 - v ij.2) = Polynomial.X := by
      intro ij hij
      have h := (Finset.mem_filter.mp hij).2
      simp [h]
    rw [Finset.prod_congr rfl h1, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2)).card = a := by
      have he : Finset.univ.filter (fun p : Fin a × Fin a => p.1 = p.2) =
          Finset.univ.image (fun i : Fin a => (i, i)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨k, h1, h2⟩ => h1.symm.trans h2⟩
      rw [he, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_univ, Fintype.card_fin]
    rw [hcard]
  rw [hdiag, Polynomial.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]

/-- Degree bound for coefficients of `charpoly` of a linear matrix pencil `C A + X * C B`. -/
lemma natDegree_charpoly_pencil_coeff_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι F) (k : ℕ) :
    ((Matrix.charpoly (fun i j : ι => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j))).coeff k).natDegree ≤
      Fintype.card ι - k := by
  -- Use `Polynomial.degree_le_iff_coeff_zero` / expand `det` as a sum over permutations!
  let M : Matrix ι ι (Polynomial F) :=
    fun i j => Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)
  have hdeg_entry : ∀ i j : ι, (M i j).natDegree ≤ 1 := fun i j => by
    calc (Polynomial.C (A i j) + Polynomial.X * Polynomial.C (B i j)).natDegree
        ≤ max (Polynomial.C (A i j)).natDegree (Polynomial.X * Polynomial.C (B i j)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by
          rw [Polynomial.natDegree_C]
          refine max_le (Nat.zero_le 1) ?_
          calc (Polynomial.X * Polynomial.C (B i j)).natDegree
              ≤ Polynomial.X.natDegree + (Polynomial.C (B i j)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 1 := by simp [Polynomial.natDegree_X_le]
  -- Prove by induction on any `s : Finset ι` that for `P = ∏ i ∈ s, (if p i then Y - C (f i) else C (g i))`
  -- the Y^k coefficient has X-natDegree ≤ s.card - k!
  have hprod_deg : ∀ (s : Finset ι) (isDiag : ι → Bool) (f : ι → Polynomial F),
      (∀ i ∈ s, (f i).natDegree ≤ 1) →
      ∀ m : ℕ, ((∏ i ∈ s, (if isDiag i then Polynomial.X - Polynomial.C (f i)
          else Polynomial.C (f i))).coeff m).natDegree ≤ s.card - m := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ _ m
      simp only [Finset.prod_empty, Finset.card_empty, Nat.zero_sub]
      cases m <;> simp [Polynomial.coeff_one]
    | @insert x s hxs ih =>
      intro isDiag f hf m
      rw [Finset.prod_insert hxs, Finset.card_insert_of_notMem hxs]
      have hfs : ∀ i ∈ s, (f i).natDegree ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hfx : (f x).natDegree ≤ 1 := hf x (Finset.mem_insert_self x s)
      set Q : Polynomial (Polynomial F) :=
        ∏ i ∈ s, (if isDiag i then Polynomial.X - Polynomial.C (f i) else Polynomial.C (f i))
      have hmul_fx : (f x * Q.coeff m).natDegree ≤ s.card + 1 - m := by
        by_cases hm : m ≤ s.card
        · calc (f x * Q.coeff m).natDegree
              ≤ (f x).natDegree + (Q.coeff m).natDegree := Polynomial.natDegree_mul_le
            _ ≤ 1 + (s.card - m) := Nat.add_le_add hfx (ih isDiag f hfs m)
            _ = s.card + 1 - m := by omega
        · have hQdeg : Q.natDegree ≤ s.card := by
            refine (Polynomial.natDegree_prod_le s _).trans ?_
            calc ∑ i ∈ s, (if isDiag i then Polynomial.X - Polynomial.C (f i) else Polynomial.C (f i)).natDegree
                ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum fun i _ => by
                  cases isDiag i
                  · simp
                  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
              _ = s.card := by simp
          have hzero : Q.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero, mul_zero, Polynomial.natDegree_zero]
          exact Nat.zero_le _
      cases hbx : isDiag x
      · simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.coeff_C_mul]
        exact hmul_fx
      · simp only [↓reduceIte, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hmul_fx)
        cases m with
        | zero => simp
        | succ m' =>
          rw [Polynomial.coeff_X_mul, Nat.add_sub_add_right]
          exact ih isDiag f hfs m'
  let CM : Matrix ι ι (Polynomial (Polynomial F)) := Matrix.charmatrix M
  change (CM.det.coeff k).natDegree ≤ Fintype.card ι - k
  rw [Matrix.det_apply, coeff_finset_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Units.smul_def]
  have hcoeff_z : (((Equiv.Perm.sign σ : ℤ) • ∏ i : ι, CM (σ i) i)).coeff k =
      ((Equiv.Perm.sign σ : ℤ) : Polynomial F) * (∏ i : ι, CM (σ i) i).coeff k := by
    change (Polynomial.lcoeff (Polynomial F) k) ((Equiv.Perm.sign σ : ℤ) • _) = _
    rw [map_zsmul, zsmul_eq_mul]; rfl
  rw [hcoeff_z]
  have h1 : (((Equiv.Perm.sign σ : ℤ) : Polynomial F) * (∏ i : ι, CM (σ i) i).coeff k).natDegree ≤
      ((∏ i : ι, CM (σ i) i).coeff k).natDegree := by
    calc (((Equiv.Perm.sign σ : ℤ) : Polynomial F) * (∏ i : ι, CM (σ i) i).coeff k).natDegree
        ≤ (((Equiv.Perm.sign σ : ℤ) : Polynomial F)).natDegree +
            ((∏ i : ι, CM (σ i) i).coeff k).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + ((∏ i : ι, CM (σ i) i).coeff k).natDegree := by
          have : (((Equiv.Perm.sign σ : ℤ) : Polynomial F)) =
              Polynomial.C ((Equiv.Perm.sign σ : ℤ) : F) := by simp
          rw [this, Polynomial.natDegree_C]
      _ = ((∏ i : ι, CM (σ i) i).coeff k).natDegree := zero_add _
  refine h1.trans ?_
  have hprod_eq : (∏ i : ι, CM (σ i) i) =
      ∏ i : ι, (if decide (σ i = i) then Polynomial.X - Polynomial.C (M (σ i) i)
        else Polynomial.C (-M (σ i) i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [CM, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
    by_cases h : σ i = i <;> simp [h]
  rw [hprod_eq]
  have hdeg_f : ∀ i ∈ (Finset.univ : Finset ι),
      (if decide (σ i = i) then M (σ i) i else -M (σ i) i).natDegree ≤ 1 := by
    intro i _
    by_cases h : σ i = i
    · simp only [h, decide_true, ↓reduceIte]; exact hdeg_entry i i
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Polynomial.natDegree_neg]
      exact hdeg_entry (σ i) i
  have hprod_eq2 : (∏ i : ι, (if decide (σ i = i) then Polynomial.X - Polynomial.C (M (σ i) i)
        else Polynomial.C (-M (σ i) i))) =
      ∏ i : ι, (if decide (σ i = i) then Polynomial.X - Polynomial.C (if decide (σ i = i) then M (σ i) i else -M (σ i) i)
        else Polynomial.C (if decide (σ i = i) then M (σ i) i else -M (σ i) i)) := by
    refine Finset.prod_congr rfl fun i _ => by by_cases h : σ i = i <;> simp [h]
  rw [hprod_eq2]
  simpa [Finset.card_univ] using hprod_deg Finset.univ (fun i => decide (σ i = i))
    (fun i => if decide (σ i = i) then M (σ i) i else -M (σ i) i) hdeg_f k

lemma discD_smul {F : Type*} [Field F] {a : ℕ} (ha : 1 < a) (c : F)
    (X : Matrix (Fin a) (Fin a) F) :
    discD (c • X) = c ^ (a * (a - 1)) * discD X := by
  by_cases hc : c = 0
  · subst hc
    have hd_pos : 0 < a * (a - 1) := Nat.mul_pos (by omega) (by omega)
    rw [zero_smul, zero_pow hd_pos.ne', zero_mul]
    unfold discD
    have h0 : adMat (0 : Matrix (Fin a) (Fin a) F) = 0 := by ext i j; simp [adMat]
    rw [h0]
    have hcp : (0 : Matrix (Fin a × Fin a) (Fin a × Fin a) F).charpoly = Polynomial.X ^ (a * a) := by
      have : (0 : Matrix (Fin a × Fin a) (Fin a × Fin a) F) = Matrix.diagonal (fun _ => 0) := by
        ext i j; simp [Matrix.diagonal_apply]
      rw [this, charpoly_diagonal]
      simp [Finset.prod_const, Fintype.card_prod, Fintype.card_fin]
    rw [hcp, Polynomial.coeff_X_pow]
    have hne : a ≠ a * a := by nlinarith
    simp [hne]
  · unfold discD
    rw [adMat_smul]
    -- `charpoly (c • A)` evaluated at `c * Y` equals `c^(a*a) * charpoly A` evaluated at `Y`!
    set A := adMat X
    have hscale : ((c • A).charpoly).comp (Polynomial.C c * Polynomial.X) =
        Polynomial.C (c ^ (a * a)) * A.charpoly := by
      unfold Matrix.charpoly Matrix.charmatrix
      have hmap : Polynomial.comp (Matrix.det (Matrix.scalar (Fin a × Fin a) Polynomial.X -
          Polynomial.C.mapMatrix (c • A))) (Polynomial.C c * Polynomial.X) =
          (Matrix.scalar (Fin a × Fin a) (Polynomial.C c * Polynomial.X) -
            Polynomial.C.mapMatrix (c • A)).det := by
        change (Polynomial.compRingHom (Polynomial.C c * Polynomial.X))
          (Matrix.det (Matrix.scalar (Fin a × Fin a) Polynomial.X - Polynomial.C.mapMatrix (c • A))) = _
        rw [RingHom.map_det]
        congr 1
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
          Matrix.scalar_apply, Matrix.diagonal_apply, Polynomial.coe_compRingHom,
          Polynomial.sub_comp, Polynomial.C_comp]
        split_ifs <;> simp
      rw [hmap]
      have hfac : Matrix.scalar (Fin a × Fin a) (Polynomial.C c * Polynomial.X) -
          Polynomial.C.mapMatrix (c • A) =
          Polynomial.C c • (Matrix.scalar (Fin a × Fin a) Polynomial.X - Polynomial.C.mapMatrix A) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.scalar_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, map_mul]
        by_cases hij : i = j <;> simp [hij, mul_sub]
      rw [hfac, Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, ← map_pow]
    have hcoeff := congrArg (fun p => p.coeff a) hscale
    have hL : (((c • A).charpoly).comp (Polynomial.C c * Polynomial.X)).coeff a =
        c ^ a * (c • A).charpoly.coeff a := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, coeff_finset_sum]
      have hterm' : ∀ k ∈ (c • A).charpoly.support,
          (Polynomial.C ((c • A).charpoly.coeff k) *
            (Polynomial.C c * Polynomial.X) ^ k).coeff a =
          if k = a then c ^ a * (c • A).charpoly.coeff a else 0 := fun k _ => by
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases h : k = a
        · subst h; simp [mul_comm]
        · have h' : a ≠ k := Ne.symm h
          simp [h, h']
      rw [Finset.sum_congr rfl hterm']
      by_cases ha_mem : a ∈ (c • A).charpoly.support
      · rw [Finset.sum_ite_eq' _ a]; simp [ha_mem]
      · rw [Finset.sum_ite_eq' _ a]; simp only [ha_mem, ↓reduceIte]
        rw [Polynomial.notMem_support_iff.mp ha_mem, mul_zero]
    rw [hL, Polynomial.coeff_C_mul] at hcoeff
    have hpow_split : c ^ (a * a) = c ^ a * c ^ (a * (a - 1)) := by
      rw [← pow_add]
      congr 1
      have : a + a * (a - 1) = a * (1 + (a - 1)) := by ring
      rw [this, Nat.add_sub_of_le (by omega : 1 ≤ a)]
    rw [hpow_split, mul_assoc] at hcoeff
    exact mul_left_cancel₀ (pow_ne_zero a hc) hcoeff

/-- Clause 1 of `HcMatrixFourierIntegrabilityAndFiniteRank`! -/
theorem clause1_diag_D0 {F : Type*} [NontriviallyNormedField F] [DecidableEq F]
    {a : ℕ} {π : F} {q : ℝ} (ha : 1 < a) (hq : 1 < q) (hπ : ‖π‖ = q⁻¹) :
    let M := Matrix (Fin a) (Fin a) F
    ∃ D₀ : M, (∀ i j, i ≠ j → D₀ i j = 0) ∧ (∀ i, ‖D₀ i i‖ ≤ 1) ∧
      (∀ i j, i ≠ j → D₀ i i ≠ D₀ j j) ∧ discD D₀ ≠ 0 ∧
      ∀ Z : M, ∃ P : Polynomial F, P.natDegree = a * (a - 1) ∧ P.leadingCoeff = discD D₀ ∧
        ∀ u : F, Polynomial.eval u P = discD (Z + u • D₀) := by
  intro M
  have hq_pos : 0 < q := by linarith
  have hπ_lt1 : ‖π‖ < 1 := by rw [hπ]; exact inv_lt_one_of_one_lt₀ hq
  have hπ_pos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ_pos.ne'
  let D₀ : M := Matrix.diagonal (fun i : Fin a => π ^ i.val)
  have hdiag0 : ∀ i j : Fin a, i ≠ j → D₀ i j = 0 := fun i j hij =>
    Matrix.diagonal_apply_ne _ hij
  have hnorm_le1 : ∀ i : Fin a, ‖D₀ i i‖ ≤ 1 := fun i => by
    simp only [D₀, Matrix.diagonal_apply_eq, norm_pow]
    exact pow_le_one₀ hπ_pos.le hπ_lt1.le
  have hdistinct : ∀ i j : Fin a, i ≠ j → D₀ i i ≠ D₀ j j := by
    intro i j hij heq
    have hneq : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hnorm := congrArg norm heq
    simp only [D₀, Matrix.diagonal_apply_eq, norm_pow] at hnorm
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · exact (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt1 hlt).ne' hnorm
    · exact (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt1 hgt).ne hnorm
  have hD₀_ne : discD D₀ ≠ 0 := by
    rw [discD_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun ij hij => ?_
    have hne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    rw [neg_ne_zero, sub_ne_zero]
    simpa [D₀] using hdistinct ij.1 ij.2 hne
  refine ⟨D₀, hdiag0, hnorm_le1, hdistinct, hD₀_ne, ?_⟩
  intro Z
  set d : ℕ := a * (a - 1)
  let A_poly : Matrix (Fin a × Fin a) (Fin a × Fin a) (Polynomial F) :=
    fun i j => Polynomial.C (adMat Z i j) + Polynomial.X * Polynomial.C (adMat D₀ i j)
  let Q_poly : Matrix (Fin a × Fin a) (Fin a × Fin a) (Polynomial F) :=
    fun i j => Polynomial.C (adMat D₀ i j) + Polynomial.X * Polynomial.C (adMat Z i j)
  let P : Polynomial F := A_poly.charpoly.coeff a
  let Q : Polynomial F := Q_poly.charpoly.coeff a
  have hP_eval : ∀ u : F, P.eval u = discD (Z + u • D₀) := fun u => by
    unfold P discD
    have hmap := Matrix.charpoly_map A_poly (Polynomial.evalRingHom u)
    have hmat : A_poly.map (Polynomial.evalRingHom u) = adMat (Z + u • D₀) := by
      rw [adMat_add, adMat_smul]
      ext i j
      rw [Matrix.map_apply]
      simp [A_poly]; ring
    rw [← hmat, hmap, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  have hQ_eval : ∀ u : F, Q.eval u = discD (D₀ + u • Z) := fun u => by
    unfold Q discD
    have hmap := Matrix.charpoly_map Q_poly (Polynomial.evalRingHom u)
    have hmat : Q_poly.map (Polynomial.evalRingHom u) = adMat (D₀ + u • Z) := by
      rw [adMat_add, adMat_smul]
      ext i j
      rw [Matrix.map_apply]
      simp [Q_poly]; ring
    rw [← hmat, hmap, Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  have hP_deg : P.natDegree ≤ d := by
    have h := natDegree_charpoly_pencil_coeff_le (adMat Z) (adMat D₀) a
    have hcard : Fintype.card (Fin a × Fin a) - a = d := by
      rw [Fintype.card_prod, Fintype.card_fin]
      change a * a - a = a * (a - 1)
      rw [Nat.mul_sub_left_distrib, mul_one]
    rwa [hcard] at h
  have hQ_deg : Q.natDegree ≤ d := by
    have h := natDegree_charpoly_pencil_coeff_le (adMat D₀) (adMat Z) a
    have hcard : Fintype.card (Fin a × Fin a) - a = d := by
      rw [Fintype.card_prod, Fintype.card_fin]
      change a * a - a = a * (a - 1)
      rw [Nat.mul_sub_left_distrib, mul_one]
    rwa [hcard] at h
  -- Relate P and the reversed Q via homogeneity `discD (u • (D₀ + u⁻¹ • Z)) = u^d * Q(u⁻¹)`!
  let R : Polynomial F := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial (d - k) (Q.coeff k)
  have hR_eval : ∀ u : F, u ≠ 0 → R.eval u = P.eval u := fun u hu => by
    have hQ_sum : Q.eval u⁻¹ = ∑ k ∈ Finset.range (d + 1), Q.coeff k * (u⁻¹) ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg) u⁻¹
    have hR_sum : R.eval u = ∑ k ∈ Finset.range (d + 1), Q.coeff k * u ^ (d - k) := by
      dsimp only [R]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    have hmul : R.eval u = u ^ d * Q.eval u⁻¹ := by
      rw [hR_sum, hQ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [inv_pow]
      have hsplit : u ^ d = u ^ (d - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel hkd]
      rw [hsplit]
      field_simp [pow_ne_zero k hu]
    rw [hmul, hQ_eval, hP_eval, ← discD_smul ha u (D₀ + u⁻¹ • Z)]
    congr 1
    rw [smul_add, smul_smul, mul_inv_cancel₀ hu, one_smul, add_comm]
  -- Infinite field: `P = R`!
  have hinf : Infinite F := by
    refine Infinite.of_injective (fun n : ℕ => π ^ n) fun m n h => ?_
    have hnorm := congrArg norm h
    simp only [norm_pow] at hnorm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt1 hlt).ne' hnorm
    · exact (pow_lt_pow_right_of_lt_one₀ hπ_pos hπ_lt1 hgt).ne hnorm
  have hPR : P = R := by
    by_contra hne
    have hdiff_ne : P - R ≠ 0 := sub_ne_zero.mpr hne
    have hroots : ∀ u : F, u ≠ 0 → u ∈ (P - R).roots := fun u hu =>
      (Polynomial.mem_roots hdiff_ne).mpr (by rw [Polynomial.IsRoot, Polynomial.eval_sub, hR_eval u hu, sub_self])
    have hfin : Set.Finite {u : F | u ≠ 0} :=
      ((P - R).roots.toFinset.finite_toSet).subset fun u hu => Multiset.mem_toFinset.mpr (hroots u hu)
    have huniv : Set.Finite (Set.univ : Set F) := by
      have : (Set.univ : Set F) = {0} ∪ {u : F | u ≠ 0} := by ext u; simp [em]
      rw [this]; exact (Set.finite_singleton 0).union hfin
    exact Set.infinite_univ huniv
  have hP_coeff_d : P.coeff d = discD D₀ := by
    rw [hPR]
    dsimp only [R]
    rw [coeff_finset_sum]
    rw [Finset.sum_eq_single 0]
    · simp [Polynomial.coeff_monomial, Polynomial.coeff_zero_eq_eval_zero, hQ_eval 0]
    · intro k hk hk0
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne : d - k ≠ d := by omega
      simp [Polynomial.coeff_monomial, hne]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ d)) h0
  have hP_natDeg : P.natDegree = d :=
    le_antisymm hP_deg (Polynomial.le_natDegree_of_ne_zero (hP_coeff_d.trans_ne hD₀_ne))
  exact ⟨P, hP_natDeg, by rw [Polynomial.leadingCoeff, hP_natDeg, hP_coeff_d], hP_eval⟩

end Clause1

/-! #### 1D Ultrametric Polynomial Sublevel Measure Bound (`F : Type*`) -/

section Sublevel1D

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
  [MeasurableSpace F] [BorelSpace F]

omit [IsUltrametricDist F] in
lemma ν₀_closedBall_scaling {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) (k : ℤ) :
    ν₀ {x : F | ‖x‖ ≤ q ^ (k : ℝ)} = ENNReal.ofReal (q ^ (k : ℝ)) := by
  have hq_pos : 0 < q := by linarith
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp (by rw [hπ]; positivity)
  have hpow_ne : π ^ (-k) ≠ 0 := zpow_ne_zero (-k) hπ_ne
  have hpow_norm : ‖π ^ (-k)‖ = q ^ (k : ℝ) := by
    rw [norm_zpow, hπ, inv_zpow, zpow_neg, inv_inv, Real.rpow_intCast]
  have himg : (fun x : F => π ^ (-k) * x) '' {x : F | ‖x‖ ≤ 1} = {x : F | ‖x‖ ≤ q ^ (k : ℝ)} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [norm_mul, hpow_norm]
      exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hq_pos _).le hx
    · intro hy
      refine ⟨(π ^ (-k))⁻¹ * y, ?_, mul_inv_cancel_left₀ hpow_ne y⟩
      rw [norm_mul, norm_inv, hpow_norm]
      exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mpr (by simpa using hy)
  have hunit_meas : MeasurableSet {x : F | ‖x‖ ≤ (1 : ℝ)} :=
    isClosed_le continuous_norm continuous_const |>.measurableSet
  rw [← himg, hscale (π ^ (-k)) hpow_ne _ hunit_meas, hpow_norm, hunit, mul_one]

omit [IsUltrametricDist F] in
lemma ν₀_closedBall_le {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) (z : F) {r : ℝ} (hr : 0 < r) :
    ν₀ (Metric.closedBall z r) ≤ ENNReal.ofReal (q * r) := by
  have hq_pos : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  let k : ℤ := ⌈Real.log r / Real.log q⌉
  have hr_le : r ≤ q ^ (k : ℝ) := by
    have hk : Real.log r / Real.log q ≤ (k : ℝ) := Int.le_ceil _
    have hk' : Real.log r ≤ (k : ℝ) * Real.log q := (div_le_iff₀ hlog).mp hk
    rw [Real.rpow_def_of_pos hq_pos, ← Real.log_le_iff_le_exp hr, mul_comm]
    exact hk'
  have hqk_le : q ^ (k : ℝ) ≤ q * r := by
    have hk : (k : ℝ) < Real.log r / Real.log q + 1 := Int.ceil_lt_add_one _
    have hk' : (k : ℝ) * Real.log q < Real.log r + Real.log q := by
      have := (mul_lt_mul_iff_left₀ hlog).mpr hk
      rwa [add_mul, div_mul_cancel₀ _ hlog.ne', one_mul] at this
    rw [Real.rpow_def_of_pos hq_pos, mul_comm (Real.log q)]
    calc Real.exp ((k : ℝ) * Real.log q)
        ≤ Real.exp (Real.log r + Real.log q) := (Real.exp_lt_exp.mpr hk').le
      _ = r * q := by rw [Real.exp_add, Real.exp_log hr, Real.exp_log hq_pos]
      _ = q * r := mul_comm r q
  have hpre : Metric.closedBall z r = (fun x => (-z) + x) ⁻¹' Metric.closedBall (0 : F) r := by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, sub_zero, neg_add_eq_sub]
  calc ν₀ (Metric.closedBall z r)
      = ν₀ (Metric.closedBall (0 : F) r) := by
        rw [hpre, measure_preimage_add]
    _ ≤ ν₀ {x : F | ‖x‖ ≤ q ^ (k : ℝ)} :=
        measure_mono fun x hx => by
          simp only [Metric.mem_closedBall, dist_zero_right] at hx
          exact hx.trans hr_le
    _ = ENNReal.ofReal (q ^ (k : ℝ)) := ν₀_closedBall_scaling ν₀ hq hπ hscale hunit k
    _ ≤ ENNReal.ofReal (q * r) := ENNReal.ofReal_le_ofReal hqk_le

/-- 1D ultrametric polynomial sublevel bound via greedy separated points + Lagrange interpolation! -/
lemma poly_sublevel_measure_le {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1)
    {d : ℕ} (hd : 0 < d) {a₀ : F} (ha₀ : a₀ ≠ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (P : Polynomial F), P.natDegree = d → P.leadingCoeff = a₀ →
      ∀ n : ℕ, ν₀ {u : F | ‖u‖ ≤ 1 ∧ ‖P.eval u‖ ≤ q ^ (-(n : ℝ))} ≤
        ENNReal.ofReal (M * q ^ (-(n : ℝ) / (d : ℝ))) := by
  have hq_pos : 0 < q := by linarith
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let M : ℝ := ((d : ℝ) + 1) * q * (‖a₀‖⁻¹) ^ (1 / (d : ℝ))
  have hM_pos : 0 < M := by positivity
  refine ⟨M, hM_pos, fun P hdeg hlead n => ?_⟩
  set S : Set F := {u : F | ‖u‖ ≤ 1 ∧ ‖P.eval u‖ ≤ q ^ (-(n : ℝ))}
  have hS_le1 : ν₀ S ≤ 1 := (measure_mono (fun u (hu : u ∈ S) => hu.1)).trans_eq hunit
  have hS_fin : ν₀ S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hS_le1
  by_contra hgt
  push Not at hgt
  set r : ℝ := q ^ (-(n : ℝ) / (d : ℝ)) * (‖a₀‖⁻¹) ^ (1 / (d : ℝ))
  have hr_pos : 0 < r := by positivity
  have hMr_eq : M * q ^ (-(n : ℝ) / (d : ℝ)) = ((d : ℝ) + 1) * (q * r) := by
    dsimp [M, r]; ring
  -- Construct `d + 1` points in `S` with pairwise distances `> r`!
  have hpick : ∀ k : ℕ, k ≤ d + 1 →
      ∃ x : Fin k → F, (∀ i, x i ∈ S) ∧ ∀ i j, i ≠ j → r < ‖x i - x j‖ := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro hk
      obtain ⟨x, hxS, hxsep⟩ := ih (by omega)
      have hunion_lt : ν₀ (⋃ i : Fin k, Metric.closedBall (x i) r) < ν₀ S := by
        calc ν₀ (⋃ i : Fin k, Metric.closedBall (x i) r)
            ≤ ∑ i : Fin k, ν₀ (Metric.closedBall (x i) r) := measure_iUnion_fintype_le _ _
          _ ≤ ∑ _i : Fin k, ENNReal.ofReal (q * r) :=
              Finset.sum_le_sum fun i _ => ν₀_closedBall_le ν₀ hq hπ hscale hunit (x i) hr_pos
          _ = ENNReal.ofReal ((k : ℝ) * (q * r)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
          _ ≤ ENNReal.ofReal (M * q ^ (-(n : ℝ) / (d : ℝ))) := by
              rw [hMr_eq]
              refine ENNReal.ofReal_le_ofReal ?_
              have hk' : (k : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ d + 1)
              exact mul_le_mul_of_nonneg_right hk' (by positivity)
          _ < ν₀ S := hgt
      have hdiff_ne : (S \ ⋃ i : Fin k, Metric.closedBall (x i) r).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        exact (measure_mono hemp).not_gt hunion_lt
      obtain ⟨y, hyS, hynot⟩ := hdiff_ne
      refine ⟨Fin.snoc x y, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hyS
        · simpa [Fin.snoc_castSucc] using hxS j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
        · intro hij; exact absurd rfl hij
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          have hnot : y ∉ Metric.closedBall (x j') r := fun hm => hynot (Set.mem_iUnion.mpr ⟨j', hm⟩)
          simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
        · intro _
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hnot : y ∉ Metric.closedBall (x i') r := fun hm => hynot (Set.mem_iUnion.mpr ⟨i', hm⟩)
          rw [norm_sub_rev]
          simpa [Metric.mem_closedBall, dist_eq_norm] using hnot
        · intro hij
          simp only [Fin.snoc_castSucc]
          exact hxsep i' j' fun h => hij (by rw [h])
  obtain ⟨x, hxS, hxsep⟩ := hpick (d + 1) le_rfl
  have hx_inj : Function.Injective x := fun i j hij => by
    by_contra hne
    have hlt := hxsep i j hne
    rw [hij, sub_self, norm_zero] at hlt
    linarith
  have hP_lt : P.degree < ((Finset.univ : Finset (Fin (d + 1))).card : WithBot ℕ) := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [hdeg, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self d
  have hlag := Lagrange.coeff_eq_sum (s := Finset.univ) hx_inj.injOn hP_lt
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hlag
  have ha₀_eq : a₀ = ∑ i : Fin (d + 1), P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    rw [← hlead, Polynomial.leadingCoeff, hdeg, hlag]
  -- Apply ultrametric triangle inequality to bound `‖a₀‖`!
  have hterm_lt : ∀ i : Fin (d + 1),
      ‖P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)‖ < ‖a₀‖ := by
    intro i
    rw [norm_div, norm_prod]
    have hprod_gt : r ^ d < ∏ j ∈ Finset.univ.erase i, ‖x i - x j‖ := by
      have hcard_er : (Finset.univ.erase i).card = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        omega
      have hpow : r ^ d = ∏ _j ∈ Finset.univ.erase i, r := by
        rw [Finset.prod_const, hcard_er]
      rw [hpow]
      have hne_er : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by omega)
      exact finset_prod_lt_prod_pos (Finset.univ.erase i) (fun _ => r) (fun j => ‖x i - x j‖)
        (fun _ _ => hr_pos) (fun j hj => hxsep i j (Finset.mem_erase.mp hj).1.symm) hne_er
    have hnum_le : ‖P.eval (x i)‖ ≤ q ^ (-(n : ℝ)) := (hxS i).2
    have hrd_eq : r ^ d = q ^ (-(n : ℝ)) * ‖a₀‖⁻¹ := by
      dsimp [r]
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_mul (inv_nonneg.mpr ha₀_pos.le), div_mul_cancel₀ _ hd_pos.ne',
        div_mul_cancel₀ _ hd_pos.ne', Real.rpow_one]
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i, ‖x i - x j‖ :=
      lt_trans (pow_pos hr_pos d) hprod_gt
    rw [div_lt_iff₀ hprod_pos]
    calc ‖P.eval (x i)‖ ≤ q ^ (-(n : ℝ)) := hnum_le
      _ = ‖a₀‖ * (q ^ (-(n : ℝ)) * ‖a₀‖⁻¹) := by field_simp [ha₀_pos.ne']
      _ = ‖a₀‖ * r ^ d := by rw [hrd_eq]
      _ < ‖a₀‖ * ∏ j ∈ Finset.univ.erase i, ‖x i - x j‖ :=
          mul_lt_mul_of_pos_left hprod_gt ha₀_pos
  have hlt_self : ‖a₀‖ < ‖a₀‖ :=
    calc ‖a₀‖ = ‖∑ i : Fin (d + 1), P.eval (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j)‖ := by
          rw [ha₀_eq]
      _ < ‖a₀‖ := ultrametric_norm_sum_lt Finset.univ _ ha₀_pos (fun i _ => hterm_lt i)
  exact lt_irrefl _ hlt_self

end Sublevel1D

/-! #### Clause 2: Box volume, congruence subgroup ratio `ξ J`, and discriminant sublevel on `box` -/

section Clause2

variable {F : Type*} [NontriviallyNormedField F] [DecidableEq F] [IsUltrametricDist F]
  [ProperSpace F] [CompleteSpace F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]

omit [DecidableEq F] [IsUltrametricDist F] [ProperSpace F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma continuous_discD {a : ℕ} :
    Continuous (discD : Matrix (Fin a) (Fin a) F → F) := by
  let M := Matrix (Fin a) (Fin a) F
  have hentry : ∀ (i j : Fin a), Continuous (fun X : M => X i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  have had_cont : Continuous (adMat : M → Matrix (Fin a × Fin a) (Fin a × Fin a) F) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact ((hentry i.1 j.1).mul continuous_const).sub (continuous_const.mul (hentry j.2 i.2))
  have hcoeff_cont : ∀ (k : ℕ), Continuous (fun A : Matrix (Fin a × Fin a) (Fin a × Fin a) F =>
      A.charpoly.coeff k) := by
    intro k
    have hprod_cont : ∀ (s : Finset (Fin a × Fin a)) (isD : Fin a × Fin a → Bool)
        (f : Fin a × Fin a → Matrix (Fin a × Fin a) (Fin a × Fin a) F → F),
        (∀ i ∈ s, Continuous (f i)) →
        ∀ m : ℕ, Continuous (fun A =>
          (∏ i ∈ s, (if isD i then Polynomial.X - Polynomial.C (f i A) else Polynomial.C (f i A))).coeff m) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _ _ _ m; simp only [Finset.prod_empty]; exact continuous_const
      | @insert x s hxs ih =>
        intro isD f hf m
        simp_rw [Finset.prod_insert hxs]
        have hfx := hf x (Finset.mem_insert_self x s)
        have hfs : ∀ i ∈ s, Continuous (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
        cases isD x
        · simp only [Bool.false_eq_true, ↓reduceIte, Polynomial.coeff_C_mul]
          exact hfx.mul (ih isD f hfs m)
        · simp only [↓reduceIte, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          refine Continuous.sub ?_ (hfx.mul (ih isD f hfs m))
          cases m with
          | zero => simp only [Polynomial.coeff_X_mul_zero]; exact continuous_const
          | succ m' => simp only [Polynomial.coeff_X_mul]; exact ih isD f hfs m'
    have heq : (fun A : Matrix (Fin a × Fin a) (Fin a × Fin a) F => A.charpoly.coeff k) =
        fun A => ∑ σ : Equiv.Perm (Fin a × Fin a),
          ((Equiv.Perm.sign σ : ℤ) : F) *
            (∏ i : Fin a × Fin a,
              (if decide (σ i = i) then Polynomial.X - Polynomial.C (A (σ i) i)
                else Polynomial.C (-A (σ i) i))).coeff k := by
      funext A
      let CM : Matrix (Fin a × Fin a) (Fin a × Fin a) (Polynomial F) := Matrix.charmatrix A
      change CM.det.coeff k = _
      rw [Matrix.det_apply, coeff_finset_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def]
      have hcoeff_z : (((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin a × Fin a, CM (σ i) i)).coeff k =
          ((Equiv.Perm.sign σ : ℤ) : F) * (∏ i : Fin a × Fin a, CM (σ i) i).coeff k := by
        change (Polynomial.lcoeff F k) ((Equiv.Perm.sign σ : ℤ) • _) = _
        rw [map_zsmul, zsmul_eq_mul]; rfl
      rw [hcoeff_z]
      refine congrArg (((Equiv.Perm.sign σ : ℤ) : F) * ·)
        (congrArg (fun p : Polynomial F => p.coeff k) ?_)
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [CM, Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply,
        RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
      by_cases h : σ i = i <;> simp [h]
    rw [heq]
    refine continuous_sum_finset Finset.univ _ fun σ _ => continuous_const.mul ?_
    have hterm_eq : (fun A : Matrix (Fin a × Fin a) (Fin a × Fin a) F =>
          (∏ i : Fin a × Fin a,
            (if decide (σ i = i) then Polynomial.X - Polynomial.C (A (σ i) i)
              else Polynomial.C (-A (σ i) i))).coeff k) =
        fun A => (∏ i : Fin a × Fin a,
          (if decide (σ i = i) then Polynomial.X - Polynomial.C (if decide (σ i = i) then A (σ i) i else -A (σ i) i)
            else Polynomial.C (if decide (σ i = i) then A (σ i) i else -A (σ i) i))).coeff k := by
      funext A; congr 2; refine Finset.prod_congr rfl fun i _ => by by_cases h : σ i = i <;> simp [h]
    rw [hterm_eq]
    have hentry2 : ∀ (p r : Fin a × Fin a), Continuous (fun A : Matrix (Fin a × Fin a) (Fin a × Fin a) F => A p r) :=
      fun p r => (continuous_apply r).comp (continuous_apply p)
    refine hprod_cont Finset.univ (fun i => decide (σ i = i))
      (fun i A => if decide (σ i = i) then A (σ i) i else -A (σ i) i) (fun i _ => ?_) k
    by_cases h : σ i = i
    · simp only [h, decide_true, ↓reduceIte]
      exact hentry2 i i
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (hentry2 (σ i) i).neg
  exact (hcoeff_cont a).comp had_cont

omit [DecidableEq F] [ProperSpace F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
lemma norm_matrix_mul_le {a : ℕ} (A B : Matrix (Fin a) (Fin a) F) {cA cB : ℝ}
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB)
    (hA : ∀ i j, ‖A i j‖ ≤ cA) (hB : ∀ i j, ‖B i j‖ ≤ cB) :
    ∀ i j, ‖(A * B) i j‖ ≤ cA * cB := by
  intro i j
  rw [Matrix.mul_apply]
  refine ultrametric_norm_sum_le Finset.univ _ (mul_nonneg hcA hcB) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hcA

omit [DecidableEq F] [ProperSpace F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
/-- Every element of `I = {g | ‖(g - 1) i j‖ ≤ q^(-s)}` (`s > 0`) lies in `unitO`. -/
lemma mem_unitO_of_mem_congr {a : ℕ} {q : ℝ} {s : ℕ}
    (hq : 1 < q) (I : Subgroup (Matrix (Fin a) (Fin a) F)ˣ)
    (hI : ∀ g : (Matrix (Fin a) (Fin a) F)ˣ, g ∈ I ↔
      ∀ i j, ‖((g : Matrix (Fin a) (Fin a) F) - 1) i j‖ ≤ q ^ (-(s : ℝ)))
    {g : (Matrix (Fin a) (Fin a) F)ˣ} (hg : g ∈ I) : unitO g := by
  have hqs_le1 : q ^ (-(s : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hq.le (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have h1 : ∀ h ∈ I, ∀ i j, ‖(h : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1 := by
    intro h hh i j
    have hsub := ((hI h).mp hh i j).trans hqs_le1
    have h1ij : ‖(1 : Matrix (Fin a) (Fin a) F) i j‖ ≤ 1 := by
      simp only [Matrix.one_apply]; split_ifs <;> simp
    have heq : (h : Matrix (Fin a) (Fin a) F) i j =
        ((h : Matrix (Fin a) (Fin a) F) - 1) i j + (1 : Matrix (Fin a) (Fin a) F) i j := by
      simp
    rw [heq]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsub h1ij)
  exact fun i j => ⟨h1 g hg i j, h1 g⁻¹ (I.inv_mem hg) i j⟩

omit [DecidableEq F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] in
/-- Left multiplication by `r ∈ unitO` preserves any additive Haar measure `μ` on `M`! -/
lemma map_leftMul_eq_of_unitO {a : ℕ} :
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure],
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∀ (r : Mˣ), unitO r →
      μ.map (fun Z => (r : M) * Z) = μ := by
  intro M μ _ hμ1 r hr
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → F))
  have : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin a → Fin a → F))
  let φ : M ≃ₜ+ M :=
    { toFun := fun Z => (r : M) * Z
      invFun := fun Z => (↑r⁻¹ : M) * Z
      left_inv := fun Z => by simp
      right_inv := fun Z => by simp
      map_add' := fun X Y => Matrix.mul_add _ _ _
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have hφ_m : Measurable (φ : M → M) := φ.continuous.measurable
  set μ' : Measure M := μ.map (φ : M → M)
  have hinv : μ'.IsAddLeftInvariant := by
    refine ⟨fun X => ?_⟩
    dsimp only [μ']
    have hadd_m : Measurable (fun Z : M => X + Z) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hadd_m hφ_m]
    have hcomp : ((fun Z : M => X + Z) ∘ (φ : M → M)) = (φ : M → M) ∘ (fun Z : M => φ.symm X + Z) := by
      funext Z
      change X + φ Z = φ (φ.symm X + Z)
      rw [map_add, φ.apply_symm_apply]
    have hadd_m' : Measurable (fun Z : M => φ.symm X + Z) := (continuous_const.add continuous_id).measurable
    rw [hcomp, ← Measure.map_map hφ_m hadd_m', map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts μ' := by
    refine ⟨fun K hK => ?_⟩
    dsimp only [μ']
    rw [Measure.map_apply hφ_m hK.measurableSet]
    have hpre : (φ : M → M) ⁻¹' K = φ.symm '' K := by
      ext Z; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨φ Z, h, φ.symm_apply_apply Z⟩, fun ⟨Y, hY, hYZ⟩ => by rw [← hYZ, φ.apply_symm_apply]; exact hY⟩
    rw [hpre]
    exact (hK.image φ.symm.continuous).measure_lt_top
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ' μ
  let B₀ : Set M := {Z : M | ∀ i j, ‖Z i j‖ ≤ 1}
  have hB₀_m : MeasurableSet B₀ := by
    have : B₀ = ⋂ i : Fin a, ⋂ j : Fin a, {Z : M | ‖Z i j‖ ≤ 1} := by ext Z; simp [B₀]
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const |>.measurableSet
  have hpreB₀ : (φ : M → M) ⁻¹' B₀ = B₀ := by
    ext Z
    simp only [Set.mem_preimage, B₀, Set.mem_ofPred_eq, φ]
    constructor
    · intro h i j
      have heq : Z = (↑r⁻¹ : M) * ((r : M) * Z) := by simp
      rw [heq]
      simpa using norm_matrix_mul_le (↑r⁻¹ : M) ((r : M) * Z) zero_le_one zero_le_one
        (fun i' j' => (hr i' j').2) h i j
    · intro h i j
      simpa using norm_matrix_mul_le (r : M) Z zero_le_one zero_le_one
        (fun i' j' => (hr i' j').1) h i j
  have hμ'B₀ : μ' B₀ = 1 := by
    dsimp only [μ']
    rw [Measure.map_apply hφ_m hB₀_m, hpreB₀, hμ1]
  have hc_eq : μ'.addHaarScalarFactor μ = 1 := by
    have h1 := congrArg (fun ρ : Measure M => ρ B₀) hsmul
    rw [hμ'B₀, smul_apply, hμ1, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_injective h1.symm
  change μ' = μ
  rw [hsmul, hc_eq, one_smul]

omit [DecidableEq F] [ProperSpace F] [CompleteSpace F]
  [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] in
/-- Every matrix `X` with `‖X i j‖ ≤ q^(-s)` (`s > 0`) makes `1 + X` a unit in `Mˣ`! -/
lemma isUnit_one_add_of_small {a : ℕ} {q : ℝ} {s : ℕ}
    (hq : 1 < q) (hs : 0 < s) (X : Matrix (Fin a) (Fin a) F)
    (hX : ∀ i j, ‖X i j‖ ≤ q ^ (-(s : ℝ))) :
    IsUnit ((1 : Matrix (Fin a) (Fin a) F) + X) := by
  have hq_pos : 0 < q := by linarith
  have hqs_lt1 : q ^ (-(s : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith [Nat.cast_pos (α := ℝ).mpr hs])
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet_close : ‖((1 : Matrix (Fin a) (Fin a) F) + X).det - 1‖ < 1 := by
    rw [Matrix.det_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin a)))]
    have hrearr : (Equiv.Perm.sign (1 : Equiv.Perm (Fin a)) •
        ∏ i : Fin a, ((1 : Matrix (Fin a) (Fin a) F) + X) ((1 : Equiv.Perm (Fin a)) i) i) +
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin a)),
          Equiv.Perm.sign σ • ∏ i : Fin a, ((1 : Matrix (Fin a) (Fin a) F) + X) (σ i) i) - 1 =
        ((∏ i : Fin a, (1 + X i i)) - 1) +
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin a)),
          Equiv.Perm.sign σ • ∏ i : Fin a, ((1 : Matrix (Fin a) (Fin a) F) + X) (σ i) i) := by
      simp only [Equiv.Perm.coe_one, id_eq, map_one, one_smul, Matrix.add_apply,
        Matrix.one_apply_eq]
      ring
    rw [hrearr]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · have hprod : ∀ t : Finset (Fin a), ‖(∏ i ∈ t, (1 + X i i)) - 1‖ ≤ q ^ (-(s : ℝ)) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, sub_self, norm_zero]
          exact Real.rpow_nonneg hq_pos.le _
        | @insert i t hit ih =>
          rw [Finset.prod_insert hit]
          have hsplit : (1 + X i i) * (∏ j ∈ t, (1 + X j j)) - 1 =
              ((∏ j ∈ t, (1 + X j j)) - 1) + X i i * ((∏ j ∈ t, (1 + X j j)) - 1) + X i i := by ring
          rw [hsplit]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hX i i))
          refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ?_)
          rw [norm_mul]
          exact (mul_le_mul (hX i i) ih (norm_nonneg _) (Real.rpow_nonneg hq_pos.le _)).trans
            (mul_le_of_le_one_left (Real.rpow_nonneg hq_pos.le _) hqs_lt1.le)
      exact (hprod Finset.univ).trans_lt hqs_lt1
    · refine ultrametric_norm_sum_lt (Finset.univ.erase (1 : Equiv.Perm (Fin a))) _ zero_lt_one ?_
      intro σ hσ
      have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin a, σ i₀ ≠ i₀ := by
        by_contra hall; push Not at hall; exact hσ_ne (Equiv.ext hall)
      have hsign : ‖Equiv.Perm.sign σ •
          ∏ i : Fin a, ((1 : Matrix (Fin a) (Fin a) F) + X) (σ i) i‖ =
          ∏ i : Fin a, ‖((1 : Matrix (Fin a) (Fin a) F) + X) (σ i) i‖ := by
        rw [Units.smul_def, zsmul_eq_mul, norm_mul, norm_prod]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      have hle1 : ∀ i : Fin a, ‖((1 : Matrix (Fin a) (Fin a) F) + X) (σ i) i‖ ≤ 1 := fun i => by
        rw [Matrix.add_apply]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ((hX _ _).trans hqs_lt1.le))
        simp only [Matrix.one_apply]; split_ifs <;> simp
      have hlt_i0 : ‖((1 : Matrix (Fin a) (Fin a) F) + X) (σ i₀) i₀‖ ≤ q ^ (-(s : ℝ)) := by
        rw [Matrix.add_apply, Matrix.one_apply_ne hi₀, zero_add]; exact hX (σ i₀) i₀
      have hprod_le : ∏ i : Fin a, ‖((1 : Matrix (Fin a) (Fin a) F) + X) (σ i) i‖ ≤ q ^ (-(s : ℝ)) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
        exact (mul_le_of_le_one_right (norm_nonneg _)
          (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hle1 i))).trans hlt_i0
      rw [hsign]
      exact hprod_le.trans_lt hqs_lt1
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hdet_close
  exact lt_irrefl 1 hdet_close

omit [DecidableEq F] [IsUltrametricDist F] [CompleteSpace F] in
/-- Exact product-rectangle measure under normalized additive Haar measure `μ` on `M`! -/
lemma mu_rect_eq {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) :
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure],
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∀ (r : Fin a → Fin a → ℤ),
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((r i j : ℤ) : ℝ)} =
        ENNReal.ofReal (q ^ (∑ i : Fin a, ∑ j : Fin a, ((r i j : ℤ) : ℝ))) := by
  intro M μ _ hμ1 r
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → F))
  have : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin a → Fin a → F))
  let e : (Fin a × Fin a → F) ≃ₜ+ M :=
    { toFun := fun f i j => f (i, j)
      invFun := fun Z ij => Z ij.1 ij.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
      continuous_invFun := continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1) }
  let μ_prod : Measure M := (Measure.pi fun _ : Fin a × Fin a => ν₀).map (e : (Fin a × Fin a → F) → M)
  have he_m : Measurable (e : (Fin a × Fin a → F) → M) := e.continuous.measurable
  have hμp_inv : μ_prod.IsAddLeftInvariant := by
    refine ⟨fun X => ?_⟩
    dsimp only [μ_prod]
    have hadd_m : Measurable (fun Z : M => X + Z) := (continuous_const.add continuous_id).measurable
    rw [Measure.map_map hadd_m he_m]
    have hcomp : ((fun Z : M => X + Z) ∘ (e : (Fin a × Fin a → F) → M)) =
        (e : (Fin a × Fin a → F) → M) ∘ (fun z => e.symm X + z) := by
      funext z; ext i j; rfl
    have hadd_m' : Measurable (fun z : Fin a × Fin a → F => e.symm X + z) :=
      (continuous_const.add continuous_id).measurable
    rw [hcomp, ← Measure.map_map he_m hadd_m', map_add_left_eq_self]
  have hμp_rect : ∀ (k : Fin a → Fin a → ℤ),
      μ_prod {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((k i j : ℤ) : ℝ)} =
        ENNReal.ofReal (q ^ (∑ i : Fin a, ∑ j : Fin a, ((k i j : ℤ) : ℝ))) := by
    intro k
    have hS_m : MeasurableSet {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((k i j : ℤ) : ℝ)} := by
      have : {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((k i j : ℤ) : ℝ)} =
          ⋂ i : Fin a, ⋂ j : Fin a, {Z : M | ‖Z i j‖ ≤ q ^ ((k i j : ℤ) : ℝ)} := by ext Z; simp
      rw [this]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const |>.measurableSet
    dsimp only [μ_prod]
    rw [Measure.map_apply he_m hS_m]
    have hpre : e ⁻¹' {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((k i j : ℤ) : ℝ)} =
        Set.univ.pi (fun ij : Fin a × Fin a => {x : F | ‖x‖ ≤ q ^ ((k ij.1 ij.2 : ℤ) : ℝ)}) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        Prod.forall]
      rfl
    rw [hpre, Measure.pi_pi]
    simp_rw [ν₀_closedBall_scaling ν₀ hq hπ hscale hunit]
    have hq_pos : 0 < q := by linarith
    rw [← ENNReal.ofReal_prod_of_nonneg (fun ij _ => Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_sum_of_pos hq_pos, Fintype.sum_prod_type]
  have hμp_fin : IsFiniteMeasureOnCompacts μ_prod := by
    refine ⟨fun K hK => ?_⟩
    have hK_img : IsCompact (e.symm '' K) := hK.image e.symm.continuous
    obtain ⟨C, hC⟩ := hK_img.isBounded.subset_closedBall (0 : Fin a × Fin a → F)
    obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hq).eventually_ge_atTop (max C 1) |>.exists
    have hsub : K ⊆ {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ (((N : ℤ) : ℝ))} := fun Z hZ i j => by
      have hZ_le : ‖e.symm Z‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC (Set.mem_image_of_mem _ hZ)
      have hij : ‖Z i j‖ ≤ ‖e.symm Z‖ := norm_le_pi_norm (e.symm Z) (i, j)
      rw [Real.rpow_intCast, zpow_natCast]
      exact hij.trans (hZ_le.trans ((le_max_left C 1).trans hN))
    exact lt_of_le_of_lt (measure_mono hsub) (by rw [hμp_rect]; exact ENNReal.ofReal_lt_top)
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ_prod μ
  have hμp1 : μ_prod {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 := by
    have h := hμp_rect (fun _ _ => 0)
    simpa using h
  have hc1 : μ_prod.addHaarScalarFactor μ = 1 := by
    have h1 := congrArg (fun ρ : Measure M => ρ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1}) hsmul
    rw [hμp1, smul_apply, hμ1, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact ENNReal.coe_injective h1.symm
  have hEq : μ_prod = μ := by rw [hsmul, hc1, one_smul]
  rw [← hEq]
  exact hμp_rect r

omit [CompleteSpace F] in
/-- Clause 2 of `HcMatrixFourierIntegrabilityAndFiniteRank`! -/
theorem clause2_box_volume_and_sublevel {a : ℕ} {π : F} {q : ℝ}
    (ν₀ : Measure F) [ν₀.IsAddHaarMeasure]
    (ha : 1 < a) (hq : 1 < q) (hπ : ‖π‖ = q⁻¹)
    (hscale : ∀ b : F, b ≠ 0 → ∀ S : Set F, MeasurableSet S →
      ν₀ ((fun x => b * x) '' S) = ENNReal.ofReal ‖b‖ * ν₀ S)
    (hunit : ν₀ {x : F | ‖x‖ ≤ 1} = 1) :
    let M := Matrix (Fin a) (Fin a) F
    letI : MeasurableSpace M := borel M
    letI : MeasurableSpace Mˣ := borel Mˣ
    ∀ (μ : Measure M) [μ.IsAddHaarMeasure] (ξ : Measure Mˣ) [ξ.IsHaarMeasure],
      μ {Z : M | ∀ i j, ‖Z i j‖ ≤ 1} = 1 →
      ∀ (m s : ℕ) (I : Subgroup Mˣ), 0 < s →
      (∀ g : Mˣ, g ∈ I ↔ ∀ i j, ‖((g : M) - 1) i j‖ ≤ q ^ (-(s : ℝ))) →
      ∃ C : ℝ, 0 < C ∧ ∀ (lam : Fin a → ℤ),
      let t : M := Matrix.diagonal (fun i => π ^ (lam i))
      let box := {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ (m : ℝ) ∧ ‖(t⁻¹ * Z * t) i j‖ ≤ q ^ (m : ℝ)}
      let J := {g : Mˣ | g ∈ I ∧ ∀ i j, ‖(t⁻¹ * ((g : M) - 1) * t) i j‖ ≤ q ^ (-(s : ℝ))}
      μ box = ENNReal.ofReal (q ^ ((m * a * a : ℕ) -
        (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((|lam i - lam j| : ℤ) : ℝ)))) ∧
      μ box ≤ ENNReal.ofReal C * ξ J ∧
      ∀ n : ℕ, μ (box ∩ {Z : M | ‖discD Z‖ ≤ q ^ (-(n : ℝ))}) ≤
        ENNReal.ofReal (C * q ^ (-(n : ℝ) / (a * (a - 1) : ℕ))) * ξ J := by
  intro M μ _ ξ _ hμ1 m s I hs hI
  let : MeasurableSpace M := borel M
  let : MeasurableSpace Mˣ := borel Mˣ
  have : BorelSpace M := ⟨rfl⟩
  have : BorelSpace Mˣ := ⟨rfl⟩
  have : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin a → Fin a → F))
  have : SecondCountableTopology M := inferInstanceAs (SecondCountableTopology (Fin a → Fin a → F))
  have hq_pos : 0 < q := by linarith
  have hπ_pos : 0 < ‖π‖ := by rw [hπ]; positivity
  have hπ_ne : π ≠ 0 := norm_ne_zero_iff.mp hπ_pos.ne'
  set d : ℕ := a * (a - 1)
  have hd_pos : 0 < d := Nat.mul_pos (by omega) (by omega)
  have hentry : ∀ (i j : Fin a), Continuous (fun X : M => X i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  -- Helper: identity for diagonal conjugation `t⁻¹ * Z * t`!
  have hconj_entry : ∀ (lam : Fin a → ℤ) (Z : M) (i j : Fin a),
      let t : M := Matrix.diagonal (fun k => π ^ (lam k))
      ‖(t⁻¹ * Z * t) i j‖ = q ^ (((lam i - lam j : ℤ) : ℝ)) * ‖Z i j‖ := by
    intro lam Z i j t
    have ht_inv : t⁻¹ = Matrix.diagonal (fun k => (π ^ (lam k))⁻¹) := by
      have hmul : t * Matrix.diagonal (fun k => (π ^ (lam k))⁻¹) = 1 := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1; ext p; exact mul_inv_cancel₀ (zpow_ne_zero _ hπ_ne)
      exact Matrix.inv_eq_right_inv hmul
    rw [ht_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [norm_mul, norm_mul, norm_inv, norm_zpow, norm_zpow, hπ, inv_zpow, inv_zpow, inv_inv,
      ← zpow_neg, mul_right_comm, ← zpow_add₀ hq_pos.ne', ← sub_eq_add_neg, Real.rpow_intCast]
  -- Helper: exponent sum identity `∑ i, ∑ j, (k - max 0 (lam i - lam j)) = k*a*a - ∑_{i<j} |lam i - lam j|`!
  have hexp_sum : ∀ (k : ℤ) (lam : Fin a → ℤ),
      (∑ i : Fin a, ∑ j : Fin a, (((k - max 0 (lam i - lam j) : ℤ) : ℝ))) =
        (k : ℝ) * (a : ℝ) * (a : ℝ) -
        (∑ i : Fin a, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((|lam i - lam j| : ℤ) : ℝ)) := by
    intro k lam
    have hsplit : (∑ i : Fin a, ∑ j : Fin a, (((k - max 0 (lam i - lam j) : ℤ) : ℝ))) =
        (∑ _i : Fin a, ∑ _j : Fin a, (k : ℝ)) -
        (∑ i : Fin a, ∑ j : Fin a, ((max 0 (lam i - lam j) : ℤ) : ℝ)) := by
      simp only [Int.cast_sub, Finset.sum_sub_distrib]
    rw [hsplit]
    have h1 : (∑ _i : Fin a, ∑ _j : Fin a, (k : ℝ)) = (k : ℝ) * (a : ℝ) * (a : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    congr 1
    -- Pair `(i, j)` with `(j, i)`!
    have hpair : ∑ i : Fin a, ∑ j : Fin a, ((max 0 (lam i - lam j) : ℤ) : ℝ) =
        ∑ p ∈ (Finset.univ : Finset (Fin a × Fin a)).filter (fun p => p.1 < p.2),
          (((max 0 (lam p.1 - lam p.2) : ℤ) : ℝ) + ((max 0 (lam p.2 - lam p.1) : ℤ) : ℝ)) := by
      rw [← Fintype.sum_prod_type (fun p : Fin a × Fin a => ((max 0 (lam p.1 - lam p.2) : ℤ) : ℝ))]
      let L := (Finset.univ : Finset (Fin a × Fin a)).filter (fun p => p.1 < p.2)
      let G := (Finset.univ : Finset (Fin a × Fin a)).filter (fun p => p.2 < p.1)
      let E := (Finset.univ : Finset (Fin a × Fin a)).filter (fun p => p.1 = p.2)
      have hdisj1 : Disjoint L G := Finset.disjoint_filter.mpr fun p _ h1 h2 => lt_asymm h1 h2
      have hdisj2 : Disjoint (L ∪ G) E := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have he := (Finset.mem_filter.mp hp2).2
        rcases Finset.mem_union.mp hp1 with h | h
        · exact (Finset.mem_filter.mp h).2.ne he
        · exact (Finset.mem_filter.mp h).2.ne' he
      have hunion : (L ∪ G) ∪ E = Finset.univ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_union, L, G, E, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases lt_trichotomy i j with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
        · exact Or.inl (Or.inr h)
      conv_lhs => rw [← hunion]
      rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      have hE0 : ∑ p ∈ E, ((max 0 (lam p.1 - lam p.2) : ℤ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      have hG_eq : ∑ p ∈ G, ((max 0 (lam p.1 - lam p.2) : ℤ) : ℝ) =
          ∑ p ∈ L, ((max 0 (lam p.2 - lam p.1) : ℤ) : ℝ) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun p₁ _ p₂ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
          (fun _ _ => rfl)
      rw [hE0, add_zero, hG_eq, ← Finset.sum_add_distrib]
    rw [hpair]
    have habs : ∀ x y : ℤ, ((max 0 (x - y) : ℤ) : ℝ) + ((max 0 (y - x) : ℤ) : ℝ) = ((|x - y| : ℤ) : ℝ) := by
      intro x y
      rcases le_total x y with h | h
      · rw [max_eq_left (by omega), max_eq_right (by omega), abs_of_nonpos (by omega)]; push_cast; ring
      · rw [max_eq_right (by omega), max_eq_left (by omega), abs_of_nonneg (by omega)]; push_cast; ring
    simp_rw [habs]
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  -- Helper: box characterization as a product rectangle!
  have hrect_char : ∀ (k : ℤ) (lam : Fin a → ℤ) (Z : M),
      let t : M := Matrix.diagonal (fun i => π ^ (lam i))
      (∀ i j, ‖Z i j‖ ≤ q ^ (k : ℝ) ∧ ‖(t⁻¹ * Z * t) i j‖ ≤ q ^ (k : ℝ)) ↔
      (∀ i j, ‖Z i j‖ ≤ q ^ (((k - max 0 (lam i - lam j) : ℤ) : ℝ))) := by
    intro k lam Z t
    refine ⟨fun h i j => ?_, fun h i j => ?_⟩
    · have h1 := (h i j).1
      have h2 := (h i j).2
      rw [hconj_entry lam Z i j] at h2
      rcases le_total (0 : ℤ) (lam i - lam j) with hle | hle
      · rw [max_eq_right hle, Int.cast_sub, Real.rpow_sub hq_pos]
        exact (le_div_iff₀' (Real.rpow_pos_of_pos hq_pos _)).mpr h2
      · rw [max_eq_left hle, sub_zero]; exact h1
    · have hi := h i j
      rw [hconj_entry lam Z i j]
      constructor
      · exact hi.trans (Real.rpow_le_rpow_of_exponent_le hq.le (by
          push_cast; linarith [le_max_left (0 : ℝ) ((lam i : ℝ) - lam j)]))
      · rcases le_total (0 : ℤ) (lam i - lam j) with hle | hle
        · rw [max_eq_right hle, Int.cast_sub, Real.rpow_sub hq_pos] at hi
          exact (le_div_iff₀' (Real.rpow_pos_of_pos hq_pos _)).mp hi
        · rw [max_eq_left hle, sub_zero] at hi
          have hq_le1 : q ^ (((lam i - lam j : ℤ) : ℝ)) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hq.le (by exact_mod_cast hle)
          exact (mul_le_of_le_one_left (norm_nonneg _) hq_le1).trans hi
  -- Compute `ξ I > 0` and `ξ I < ⊤` because `I` is compact and open in `Mˣ`!
  let Bs : Set M := {X : M | ∀ i j, ‖X i j‖ ≤ q ^ (-(s : ℝ))}
  have hclosedBall_open : ∀ r : ℝ, 0 < r → IsOpen {x : F | ‖x‖ ≤ r} := fun r hr => by
    have heq : {x : F | ‖x‖ ≤ r} = Metric.closedBall (0 : F) r := by
      ext x; simp [Metric.mem_closedBall, dist_zero_right]
    rw [heq]; exact IsUltrametricDist.isOpen_closedBall (0 : F) hr.ne'
  have hBs_open : IsOpen Bs := by
    have : Bs = ⋂ i : Fin a, ⋂ j : Fin a, {X : M | ‖X i j‖ ≤ q ^ (-(s : ℝ))} := by ext X; simp [Bs]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact (hclosedBall_open _ (Real.rpow_pos_of_pos hq_pos _)).preimage (hentry i j)
  have hBs_compact : IsCompact Bs := by
    let e : (Fin a × Fin a → F) ≃ₜ M :=
      { toFun := fun f i j => f (i, j)
        invFun := fun Z ij => Z ij.1 ij.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_pi fun i => continuous_pi fun j => continuous_apply (i, j)
        continuous_invFun := continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1) }
    have himg : Bs = e '' Set.univ.pi (fun _ : Fin a × Fin a => Metric.closedBall (0 : F) (q ^ (-(s : ℝ)))) := by
      ext X
      simp only [Bs, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies,
        Metric.mem_closedBall, dist_zero_right]
      exact ⟨fun h => ⟨e.symm X, fun ij => h ij.1 ij.2, rfl⟩, fun ⟨f, hf, hfe⟩ i j => by rw [← hfe]; exact hf (i, j)⟩
    rw [himg]
    exact (isCompact_univ_pi fun _ => isCompact_closedBall (0 : F) _).image e.continuous
  have hI_open : IsOpen (I : Set Mˣ) := by
    have hpre : (I : Set Mˣ) = (fun g : Mˣ => (g : M) - 1) ⁻¹' Bs := by
      ext g; exact hI g
    rw [hpre]
    exact hBs_open.preimage (Units.continuous_val.sub continuous_const)
  have hI_compact : IsCompact (I : Set Mˣ) := by
    have himg : (I : Set Mˣ) = (fun X : Bs => (isUnit_one_add_of_small hq hs X.1 X.2).unit) '' Set.univ := by
      ext g
      simp only [Set.mem_image, Set.mem_univ, true_and, Subtype.exists]
      constructor
      · intro hg
        refine ⟨(g : M) - 1, (hI g).mp hg, ?_⟩
        ext i j; simp
      · rintro ⟨X, hX, rfl⟩
        refine (hI _).mpr fun i j => ?_
        have hspec : (((isUnit_one_add_of_small hq hs X hX).unit : M) - 1) = X := by
          rw [(isUnit_one_add_of_small hq hs X hX).unit_spec]; abel
        rw [hspec]; exact hX i j
    have hcont : Continuous (fun X : Bs => (isUnit_one_add_of_small hq hs X.1 X.2).unit) := by
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · change Continuous (fun X : Bs => ((isUnit_one_add_of_small hq hs X.1 X.2).unit : M))
        have hval : (fun X : Bs => ((isUnit_one_add_of_small hq hs X.1 X.2).unit : M)) =
            fun X : Bs => (1 : M) + X.1 := funext fun X => (isUnit_one_add_of_small hq hs X.1 X.2).unit_spec
        rw [hval]
        exact continuous_const.add continuous_subtype_val
      · have hdet : ∀ X : Bs, ((1 : M) + X.1).det ≠ 0 := fun X =>
          isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_of_small hq hs X.1 X.2))
        have heq : (fun X : Bs => (↑((isUnit_one_add_of_small hq hs X.1 X.2).unit⁻¹) : M)) =
            fun X : Bs => ((1 : M) + X.1)⁻¹ := by
          funext X
          have h1 : ((1 : M) + X.1) * (↑((isUnit_one_add_of_small hq hs X.1 X.2).unit⁻¹) : M) = 1 := by
            have hmul := (isUnit_one_add_of_small hq hs X.1 X.2).unit.mul_inv
            simpa only [(isUnit_one_add_of_small hq hs X.1 X.2).unit_spec] using hmul
          exact (Matrix.inv_eq_right_inv h1).symm
        change Continuous (fun X : Bs => (↑((isUnit_one_add_of_small hq hs X.1 X.2).unit⁻¹) : M))
        rw [heq]
        have hinv_eq : (fun X : Bs => ((1 : M) + X.1)⁻¹) =
            fun X : Bs => (((1 : M) + X.1).det)⁻¹ • Matrix.adjugate ((1 : M) + X.1) := by
          funext X
          rw [Matrix.inv_def, Ring.inverse_eq_inv']
        rw [hinv_eq]
        have hadd_cont : Continuous (fun X : Bs => (1 : M) + X.1) := continuous_const.add continuous_subtype_val
        have hdet_cont : Continuous (fun X : Bs => ((1 : M) + X.1).det) := by
          simp_rw [Matrix.det_apply]
          refine continuous_sum_finset (Finset.univ : Finset (Equiv.Perm (Fin a))) _ fun σ _ =>
            continuous_const.smul (continuous_prod_finset Finset.univ _ fun i _ =>
              (hentry (σ i) i).comp hadd_cont)
        have hadj_cont : Continuous (fun X : Bs => Matrix.adjugate ((1 : M) + X.1)) := by
          refine continuous_pi fun i => continuous_pi fun j => ?_
          simp only [Matrix.adjugate_apply, Matrix.det_apply]
          refine continuous_sum_finset (Finset.univ : Finset (Equiv.Perm (Fin a))) _ fun σ _ =>
            continuous_const.smul (continuous_prod_finset Finset.univ _ fun k _ => ?_)
          by_cases hk : σ k = j
          · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]; exact continuous_const
          · simp only [Matrix.updateRow_apply, hk, ↓reduceIte]
            exact (hentry (σ k) k).comp hadd_cont
        exact (hdet_cont.inv₀ hdet).smul hadj_cont
    rw [himg]
    have : CompactSpace Bs := isCompact_iff_compactSpace.mp hBs_compact
    exact isCompact_univ.image hcont
  have hξI_pos : 0 < ξ (I : Set Mˣ) := hI_open.measure_pos ξ ⟨1, I.one_mem⟩
  have hξI_lt : ξ (I : Set Mˣ) < ⊤ := hI_compact.measure_lt_top
  have hξI_real_pos : 0 < (ξ (I : Set Mˣ)).toReal := ENNReal.toReal_pos hξI_pos.ne' hξI_lt.ne
  -- Grab Clause 1 diagonal `D₀` and 1D polynomial sublevel constant `M_sub`!
  obtain ⟨D₀, hD₀_diag, hD₀_norm, _, hD₀_ne, hD₀_poly⟩ := clause1_diag_D0 ha hq hπ
  obtain ⟨M_sub, hM_sub_pos, hsub_bound⟩ := poly_sublevel_measure_le ν₀ hq hπ hscale hunit hd_pos hD₀_ne
  let C₀ : ℝ := q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ) / (ξ (I : Set Mˣ)).toReal
  have hC₀_pos : 0 < C₀ := by positivity
  let C : ℝ := max C₀ (M_sub * C₀)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  refine ⟨C, hC_pos, fun lam => ?_⟩
  intro t box J
  -- Part (a): Exact `μ box`!
  have hbox_eq : box = {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((((m : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} := by
    ext Z; exact hrect_char (m : ℤ) lam Z
  have hμ_box : μ box = ENNReal.ofReal (q ^ ((m * a * a : ℕ) -
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((|lam i - lam j| : ℤ) : ℝ)))) := by
    rw [hbox_eq, mu_rect_eq ν₀ hq hπ hscale hunit μ hμ1 (fun i j => (m : ℤ) - max 0 (lam i - lam j)),
      hexp_sum (m : ℤ) lam]
    congr 2; push_cast; ring
  -- Part (b): Exact ratio `μ box = ENNReal.ofReal C₀ * ξ J` via finite coset decomposition of `I / J`!
  let J_box : Set M := {X : M | ∀ i j, ‖X i j‖ ≤ q ^ (-(s : ℝ)) ∧ ‖(t⁻¹ * X * t) i j‖ ≤ q ^ (-(s : ℝ))}
  have hJ_box_eq : J_box = {X : M | ∀ i j, ‖X i j‖ ≤ q ^ ((((-(s : ℤ) - max 0 (lam i - lam j) : ℤ)) : ℝ))} := by
    ext X
    have h := hrect_char (-(s : ℤ)) lam X
    simp only [Int.cast_neg, Int.cast_natCast] at h
    exact h
  have hμ_Jbox : μ J_box = ENNReal.ofReal (q ^ ((-(s : ℤ) : ℝ) * (a : ℝ) * (a : ℝ) -
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((|lam i - lam j| : ℤ) : ℝ)))) := by
    rw [hJ_box_eq, mu_rect_eq ν₀ hq hπ hscale hunit μ hμ1 (fun i j => -(s : ℤ) - max 0 (lam i - lam j)),
      hexp_sum (-(s : ℤ)) lam]
    push_cast; rfl
  have hμ_Bs : μ Bs = ENNReal.ofReal (q ^ ((-(s : ℤ) : ℝ) * (a : ℝ) * (a : ℝ))) := by
    have hBs_eq : Bs = {X : M | ∀ i j, ‖X i j‖ ≤ q ^ (((-(s : ℤ) : ℤ) : ℝ))} := by
      ext X; simp [Bs]
    rw [hBs_eq, mu_rect_eq ν₀ hq hπ hscale hunit μ hμ1 (fun _ _ => -(s : ℤ))]
    congr 2; simp [Finset.sum_const, nsmul_eq_mul]; ring
  -- Show `J` is an open subgroup of `I`!
  have ht_unit : IsUnit t := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero (lam i) hπ_ne
  let tu : Mˣ := ht_unit.unit
  have htu_val : (tu : M) = t := ht_unit.unit_spec
  have htu_inv : (↑tu⁻¹ : M) = t⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [← htu_val]; exact tu.mul_inv)).symm
  have ht_inv_mul : t⁻¹ * t = 1 := by rw [← htu_inv, ← htu_val]; exact tu.inv_mul
  let J_sub : Subgroup Mˣ := I ⊓ I.map (MulAut.conj tu).toMonoidHom
  have hJ_sub_carrier : (J_sub : Set Mˣ) = J := by
    ext g
    simp only [SetLike.mem_coe, J_sub, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, J, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hgI, h, hhI, rfl⟩
      refine ⟨hgI, fun i j => ?_⟩
      have hconj : t⁻¹ * ((↑(tu * h * tu⁻¹) : M) - 1) * t = (h : M) - 1 := by
        simp only [Units.val_mul, htu_val, htu_inv, mul_sub, sub_mul, mul_one]
        have h1 : t⁻¹ * (t * (h : M) * t⁻¹) * t = (h : M) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ht_inv_mul, Matrix.one_mul,
            Matrix.mul_assoc, ht_inv_mul, Matrix.mul_one]
        rw [h1, ht_inv_mul]
      rw [hconj]; exact (hI h).mp hhI i j
    · rintro ⟨hgI, hgt⟩
      refine ⟨hgI, tu⁻¹ * g * tu, (hI _).mpr fun i j => ?_, by group⟩
      have hconj : ((↑(tu⁻¹ * g * tu) : M) - 1) = t⁻¹ * ((g : M) - 1) * t := by
        simp only [Units.val_mul, htu_val, htu_inv, mul_sub, sub_mul, mul_one]
        rw [ht_inv_mul]
      rw [hconj]; exact hgt i j
  have hJ_open : IsOpen J := by
    have hJbox_open : IsOpen J_box := by
      rw [hJ_box_eq]
      have : {X : M | ∀ i j, ‖X i j‖ ≤ q ^ (((-(s : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} =
          ⋂ i : Fin a, ⋂ j : Fin a, {X : M | ‖X i j‖ ≤ q ^ (((-(s : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} := by
        ext X; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        (hclosedBall_open _ (Real.rpow_pos_of_pos hq_pos _)).preimage (hentry i j)
    have hpre : J = (fun g : Mˣ => (g : M) - 1) ⁻¹' J_box := by
      ext g; simp only [Set.mem_preimage, J, J_box, Set.mem_ofPred_eq, hI g]
      exact ⟨fun ⟨h1, h2⟩ i j => ⟨h1 i j, h2 i j⟩, fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩⟩
    rw [hpre]
    exact hJbox_open.preimage (Units.continuous_val.sub continuous_const)
  -- Finite coset decomposition of `I` by `J_sub`!
  let J_in_I : Subgroup I := J_sub.comap I.subtype
  have hcoset_open : ∀ r : I, IsOpen ((fun g : Mˣ => r.1 * g) '' J) := fun r =>
    (Homeomorph.mulLeft r.1).isOpenMap _ hJ_open
  have hcov : (I : Set Mˣ) ⊆ ⋃ r : I, (fun g : Mˣ => r.1 * g) '' J := fun g hg =>
    Set.mem_iUnion.mpr ⟨⟨g, hg⟩, 1, by rw [← hJ_sub_carrier]; exact J_sub.one_mem, mul_one g⟩
  obtain ⟨R₀, hR₀⟩ := hI_compact.elim_finite_subcover _ hcoset_open hcov
  -- Deduplicate coset representatives in `R₀` via `QuotientGroup.mk`!
  let Q := I ⧸ J_in_I
  have : Finite Q := by
    have hsurj : Set.Finite (Set.univ : Set Q) := by
      refine (R₀.image (fun r : I => (r : Q))).finite_toSet.subset fun c _ => ?_
      obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨r', hr'R, g, hgJ, hrg⟩ := Set.mem_iUnion₂.mp (hR₀ r.2)
      refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r', hr'R, ?_⟩)
      rw [QuotientGroup.eq]
      change r'⁻¹ * r ∈ J_in_I
      change (r'.1⁻¹ * r.1 : Mˣ) ∈ J_sub
      rw [← hrg, inv_mul_cancel_left]
      change g ∈ (J_sub : Set Mˣ)
      rwa [hJ_sub_carrier]
    exact Set.finite_univ_iff.mp hsurj
  have : Fintype Q := Fintype.ofFinite Q
  let rep : Q → I := fun c => Quotient.out c
  have hrep_disj : Pairwise (fun c₁ c₂ : Q =>
      Disjoint ((fun g : Mˣ => (rep c₁).1 * g) '' J) ((fun g : Mˣ => (rep c₂).1 * g) '' J)) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, heq⟩
    dsimp only at heq
    apply hne
    rw [← Quotient.out_eq c₁, ← Quotient.out_eq c₂]
    change (rep c₁ : Q) = (rep c₂ : Q)
    rw [QuotientGroup.eq]
    change ((rep c₁).1⁻¹ * (rep c₂).1 : Mˣ) ∈ J_sub
    have h1 : (rep c₁).1⁻¹ * (rep c₂).1 = g₁ * g₂⁻¹ := by
      calc (rep c₁).1⁻¹ * (rep c₂).1 = (rep c₁).1⁻¹ * ((rep c₂).1 * g₂) * g₂⁻¹ := by group
        _ = (rep c₁).1⁻¹ * ((rep c₁).1 * g₁) * g₂⁻¹ := by rw [heq]
        _ = g₁ * g₂⁻¹ := by group
    rw [h1]
    exact J_sub.mul_mem (by rwa [← hJ_sub_carrier] at hg₁) (J_sub.inv_mem (by rwa [← hJ_sub_carrier] at hg₂))
  have hrep_union : (⋃ c : Q, (fun g : Mˣ => (rep c).1 * g) '' J) = (I : Set Mˣ) := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨c, h, hhJ, rfl⟩
      exact I.mul_mem (rep c).2 hhJ.1
    · intro hgI
      let c : Q := (⟨g, hgI⟩ : I)
      refine ⟨c, (rep c).1⁻¹ * g, ?_, mul_inv_cancel_left _ _⟩
      rw [← hJ_sub_carrier]
      have hmem : (rep c)⁻¹ * ⟨g, hgI⟩ ∈ J_in_I := by
        rw [← QuotientGroup.eq]
        exact Quotient.out_eq c
      exact hmem
  -- 1) Under `ξ`: `ξ I = Fintype.card Q * ξ J`!
  have hξ_eq : ξ (I : Set Mˣ) = (Fintype.card Q : ENNReal) * ξ J := by
    rw [← hrep_union, measure_iUnion hrep_disj (fun c => (hcoset_open (rep c)).measurableSet)]
    have hterm : ∀ c : Q, ξ ((fun g : Mˣ => (rep c).1 * g) '' J) = ξ J := fun c => by
      have hpre : (fun g : Mˣ => (rep c).1 * g) '' J = (fun g : Mˣ => (rep c).1⁻¹ * g) ⁻¹' J := by
        ext g; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨h, hh, hg⟩ => by rw [← hg, inv_mul_cancel_left]; exact hh,
          fun hg => ⟨(rep c).1⁻¹ * g, hg, mul_inv_cancel_left _ _⟩⟩
      rw [hpre, measure_preimage_mul]
    simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- 2) Under `μ` via `g ↦ (g : M) - 1`: `μ Bs = Fintype.card Q * μ J_box`!
  have hμ_eq : μ Bs = (Fintype.card Q : ENNReal) * μ J_box := by
    let ψ : Mˣ → M := fun g => (g : M) - 1
    have hψ_inj : Function.Injective ψ := fun g₁ g₂ h => Units.ext (sub_left_inj.mp h)
    have hψ_I : ψ '' (I : Set Mˣ) = Bs := by
      ext X
      simp only [Set.mem_image, ψ, SetLike.mem_coe]
      refine ⟨fun ⟨g, hg, h⟩ => by rw [← h]; exact (hI g).mp hg, fun hX => ?_⟩
      refine ⟨(isUnit_one_add_of_small hq hs X hX).unit, (hI _).mpr fun i j => ?_, ?_⟩
      · rw [(isUnit_one_add_of_small hq hs X hX).unit_spec]; simpa using hX i j
      · rw [(isUnit_one_add_of_small hq hs X hX).unit_spec]; abel
    have hψ_J : ψ '' J = J_box := by
      ext X
      simp only [Set.mem_image, ψ]
      constructor
      · rintro ⟨g, ⟨hgI, hgt⟩, rfl⟩
        exact fun i j => ⟨(hI g).mp hgI i j, hgt i j⟩
      · intro hX
        have hBs_X : X ∈ Bs := fun i j => (hX i j).1
        refine ⟨(isUnit_one_add_of_small hq hs X hBs_X).unit,
          ⟨(hI _).mpr fun i j => ?_, fun i j => ?_⟩, ?_⟩
        · rw [(isUnit_one_add_of_small hq hs X hBs_X).unit_spec]; simpa using hBs_X i j
        · rw [(isUnit_one_add_of_small hq hs X hBs_X).unit_spec]; simpa using (hX i j).2
        · rw [(isUnit_one_add_of_small hq hs X hBs_X).unit_spec]; abel
    have hψ_coset : ∀ c : Q,
        ψ '' ((fun g : Mˣ => (rep c).1 * g) '' J) =
          (fun X : M => ((rep c).1 : M) - 1 + ((rep c).1 : M) * X) '' J_box := fun c => by
      rw [← hψ_J, Set.image_image, Set.image_image]
      refine Set.image_congr fun g _ => ?_
      simp only [ψ, Units.val_mul, mul_sub, mul_one]
      abel
    have hμ_coset_eq : ∀ c : Q,
        μ (ψ '' ((fun g : Mˣ => (rep c).1 * g) '' J)) = μ J_box := fun c => by
      rw [hψ_coset c]
      have hcomp : (fun X : M => ((rep c).1 : M) - 1 + ((rep c).1 : M) * X) '' J_box =
          (fun Y : M => -(((rep c).1 : M) - 1) + Y) ⁻¹' ((fun X : M => ((rep c).1 : M) * X) '' J_box) := by
        ext Y; simp only [Set.mem_image, Set.mem_preimage]
        refine ⟨fun ⟨X, hX, hXY⟩ => ⟨X, hX, by rw [← hXY]; abel⟩,
          fun ⟨X, hX, hXY⟩ => ⟨X, hX, ?_⟩⟩
        have h' := congrArg ((((rep c).1 : M) - 1) + ·) hXY
        simpa [← add_assoc] using h'
      rw [hcomp, measure_preimage_add]
      have hJbox_m : MeasurableSet J_box := by
        rw [hJ_box_eq]
        have : {X : M | ∀ i j, ‖X i j‖ ≤ q ^ (((-(s : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} =
            ⋂ i : Fin a, ⋂ j : Fin a, {X : M | ‖X i j‖ ≤ q ^ (((-(s : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} := by
          ext X; simp
        rw [this]
        exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
          isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const |>.measurableSet
      have himg_pre : (fun X : M => ((rep c).1 : M) * X) '' J_box =
          (fun Y : M => (↑(rep c).1⁻¹ : M) * Y) ⁻¹' J_box := by
        ext Y
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨X, hX, hXY⟩ => by rw [← hXY, ← Matrix.mul_assoc]; simpa using hX,
          fun hY => ⟨(↑(rep c).1⁻¹ : M) * Y, hY, by rw [← Matrix.mul_assoc]; simp⟩⟩
      have hmap_inv := map_leftMul_eq_of_unitO μ hμ1 (rep c).1⁻¹
        (fun i j => ⟨(mem_unitO_of_mem_congr hq I hI (rep c).2 i j).2,
          by simpa using (mem_unitO_of_mem_congr hq I hI (rep c).2 i j).1⟩)
      have hmul_m : Measurable (fun Y : M => (↑(rep c).1⁻¹ : M) * Y) :=
        (continuous_const.mul continuous_id).measurable
      rw [himg_pre, ← Measure.map_apply hmul_m hJbox_m, hmap_inv]
    have hdisj_M : Pairwise (fun c₁ c₂ : Q =>
        Disjoint (ψ '' ((fun g : Mˣ => (rep c₁).1 * g) '' J))
          (ψ '' ((fun g : Mˣ => (rep c₂).1 * g) '' J))) :=
      fun c₁ c₂ hne => (hrep_disj hne).image hψ_inj.injOn (Set.subset_univ _) (Set.subset_univ _)
    have hmeas_M : ∀ c : Q, MeasurableSet (ψ '' ((fun g : Mˣ => (rep c).1 * g) '' J)) := fun c => by
      rw [hψ_coset c]
      have hJbox_open : IsOpen J_box := by
        rw [hJ_box_eq]
        have : {X : M | ∀ i j, ‖X i j‖ ≤ q ^ (((-(s : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} =
            ⋂ i : Fin a, ⋂ j : Fin a, {X : M | ‖X i j‖ ≤ q ^ (((-(s : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} := by
          ext X; simp
        rw [this]
        exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
          (hclosedBall_open _ (Real.rpow_pos_of_pos hq_pos _)).preimage (hentry i j)
      have hhomeo : IsOpen ((fun X : M => ((rep c).1 : M) - 1 + ((rep c).1 : M) * X) '' J_box) := by
        let φ : M ≃ₜ M :=
          { toFun := fun X => ((rep c).1 : M) - 1 + ((rep c).1 : M) * X
            invFun := fun Y => (↑(rep c).1⁻¹ : M) * (Y - (((rep c).1 : M) - 1))
            left_inv := fun X => by simp
            right_inv := fun Y => by simp
            continuous_toFun := continuous_const.add (continuous_const.mul continuous_id)
            continuous_invFun := continuous_const.mul (continuous_id.sub continuous_const) }
        exact φ.isOpenMap _ hJbox_open
      exact hhomeo.measurableSet
    rw [← hψ_I, ← hrep_union, Set.image_iUnion, measure_iUnion hdisj_M hmeas_M]
    simp_rw [hμ_coset_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  -- Deduce `μ box = ENNReal.ofReal C₀ * ξ J`!
  have hμ_box_eq_C0 : μ box = ENNReal.ofReal C₀ * ξ J := by
    have hratio : μ box * ENNReal.ofReal (q ^ ((-(s : ℤ) : ℝ) * (a : ℝ) * (a : ℝ))) =
        ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) * μ J_box := by
      rw [hμ_box, hμ_Jbox, ← ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hq_pos.le _),
        ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 2; push_cast; ring
    have h1 : ((Fintype.card Q : ENNReal) * μ box) * μ Bs =
        ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) * μ Bs := by
      calc ((Fintype.card Q : ENNReal) * μ box) * μ Bs
          = (Fintype.card Q : ENNReal) * (μ box * ENNReal.ofReal (q ^ ((-(s : ℤ) : ℝ) * (a : ℝ) * (a : ℝ)))) := by
            rw [hμ_Bs, mul_assoc]
        _ = (Fintype.card Q : ENNReal) * (ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) * μ J_box) := by
            rw [hratio]
        _ = ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) * ((Fintype.card Q : ENNReal) * μ J_box) := by
            ring
        _ = ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) * μ Bs := by
            rw [← hμ_eq]
    have hBs_ne0 : μ Bs ≠ 0 := by rw [hμ_Bs]; exact (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hq_pos _)).ne'
    have hBs_ne_top : μ Bs ≠ ⊤ := by rw [hμ_Bs]; exact ENNReal.ofReal_ne_top
    have h2 : (Fintype.card Q : ENNReal) * μ box =
        ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) :=
      (ENNReal.mul_left_inj hBs_ne0 hBs_ne_top).mp h1
    have h3 : μ box * ξ (I : Set Mˣ) =
        ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) * ξ J := by
      rw [hξ_eq, ← mul_assoc, mul_comm (μ box), h2]
    have h4 : μ box = ENNReal.ofReal C₀ * ξ J := by
      have hξI_eq : ξ (I : Set Mˣ) = ENNReal.ofReal (ξ (I : Set Mˣ)).toReal :=
        (ENNReal.ofReal_toReal hξI_lt.ne).symm
      rw [hξI_eq] at h3
      have hC0_mul : ENNReal.ofReal C₀ * ENNReal.ofReal (ξ (I : Set Mˣ)).toReal =
          ENNReal.ofReal (q ^ (((m : ℤ) * (a : ℤ) * (a : ℤ) : ℤ) : ℝ)) := by
        rw [← ENNReal.ofReal_mul hC₀_pos.le]
        dsimp [C₀]
        rw [div_mul_cancel₀ _ hξI_real_pos.ne']
      rw [← hC0_mul, mul_assoc, mul_comm (ENNReal.ofReal (ξ (I : Set Mˣ)).toReal), ← mul_assoc] at h3
      exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr hξI_real_pos).ne' ENNReal.ofReal_ne_top).mp h3
    exact h4
  have hbox_le_C : μ box ≤ ENNReal.ofReal C * ξ J := by
    rw [hμ_box_eq_C0]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_left _ _)) zero_le
  -- Part (c): Fubini along `u ∈ {‖u‖ ≤ 1}` using `D₀`!
  refine ⟨hμ_box, hbox_le_C, fun n => ?_⟩
  let S_n : Set M := box ∩ {Z : M | ‖discD Z‖ ≤ q ^ (-(n : ℝ))}
  let O_F : Set F := {u : F | ‖u‖ ≤ 1}
  let E_prod : Set (M × F) := {p : M × F | p.1 + p.2 • D₀ ∈ S_n ∧ p.2 ∈ O_F}
  have hdisc_cont : Continuous (discD : M → F) := continuous_discD
  have hbox_meas : MeasurableSet box := by
    rw [hbox_eq]
    have : {Z : M | ∀ i j, ‖Z i j‖ ≤ q ^ ((((m : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} =
        ⋂ i : Fin a, ⋂ j : Fin a, {Z : M | ‖Z i j‖ ≤ q ^ ((((m : ℤ) - max 0 (lam i - lam j) : ℤ) : ℝ))} := by
      ext Z; simp
    rw [this]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      isClosed_le ((continuous_apply j).comp (continuous_apply i)).norm continuous_const |>.measurableSet
  have hSn_meas : MeasurableSet S_n :=
    hbox_meas.inter (isClosed_le hdisc_cont.norm continuous_const).measurableSet
  have hOF_meas : MeasurableSet O_F := (isClosed_le continuous_norm continuous_const).measurableSet
  have hE_meas : MeasurableSet E_prod :=
    ((continuous_fst.add (continuous_snd.smul continuous_const)).measurable hSn_meas).inter
      (measurable_snd hOF_meas)
  -- `box` is invariant under `+ u • D₀` for `u ∈ O_F`!
  have hbox_shift : ∀ Z ∈ box, ∀ u : F, ‖u‖ ≤ 1 → Z + u • D₀ ∈ box := by
    intro Z hZ u hu
    rw [hbox_eq] at hZ ⊢
    intro i j
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hZ i j) ?_)
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, max_self, sub_zero, Int.cast_natCast]
      rw [norm_mul]
      exact (mul_le_mul hu (hD₀_norm i) (norm_nonneg _) zero_le_one).trans
        (by rw [mul_one]; exact Real.one_le_rpow hq.le (Nat.cast_nonneg m))
    · rw [hD₀_diag i j hij, mul_zero, norm_zero]
      exact Real.rpow_nonneg hq_pos.le _
  -- Fubini equality `μ S_n = (μ.prod ν₀) E_prod`!
  have hFub : μ S_n = (μ.prod ν₀) E_prod := by
    rw [Measure.prod_apply_symm hE_meas]
    have hslice : ∀ u : F, μ ((fun Z : M => (Z, u)) ⁻¹' E_prod) = O_F.indicator (fun _ => μ S_n) u := by
      intro u
      by_cases hu : u ∈ O_F
      · rw [Set.indicator_of_mem hu]
        have hpre : (fun Z : M => (Z, u)) ⁻¹' E_prod = (fun Z : M => Z + u • D₀) ⁻¹' S_n := by
          ext Z; simp [E_prod, hu]
        rw [hpre, measure_preimage_add_right]
      · rw [Set.indicator_of_notMem hu]
        have hemp : (fun Z : M => (Z, u)) ⁻¹' E_prod = ∅ := by
          ext Z; simp [E_prod, hu]
        rw [hemp, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator hOF_meas, setLIntegral_const, hunit, mul_one]
  -- Slice over `Z ∈ box`!
  have hZslice : ∀ Z : M,
      ν₀ (Prod.mk Z ⁻¹' E_prod) ≤
        box.indicator (fun _ => ENNReal.ofReal (M_sub * q ^ (-(n : ℝ) / (d : ℝ)))) Z := by
    intro Z
    by_cases hZ : Z ∈ box
    · rw [Set.indicator_of_mem hZ]
      obtain ⟨P, hPdeg, hPlead, hPeval⟩ := hD₀_poly Z
      refine (measure_mono fun u hu => ?_).trans (hsub_bound P hPdeg hPlead n)
      exact ⟨hu.2, by rw [hPeval u]; exact hu.1.2⟩
    · rw [Set.indicator_of_notMem hZ]
      have hemp : Prod.mk Z ⁻¹' E_prod = ∅ := by
        ext u
        simp only [Set.mem_preimage, E_prod, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hshift, _⟩, hu⟩
        have hback := hbox_shift (Z + u • D₀) hshift (-u) (by rwa [norm_neg])
        exact hZ (by simpa [neg_smul] using hback)
      rw [hemp, measure_empty]
  calc μ S_n = (μ.prod ν₀) E_prod := hFub
    _ = ∫⁻ Z, ν₀ (Prod.mk Z ⁻¹' E_prod) ∂μ := Measure.prod_apply hE_meas
    _ ≤ ∫⁻ Z, box.indicator (fun _ => ENNReal.ofReal (M_sub * q ^ (-(n : ℝ) / (d : ℝ)))) Z ∂μ :=
        lintegral_mono hZslice
    _ = ENNReal.ofReal (M_sub * q ^ (-(n : ℝ) / (d : ℝ))) * μ box := by
        rw [lintegral_indicator hbox_meas, setLIntegral_const]
    _ = ENNReal.ofReal (M_sub * q ^ (-(n : ℝ) / (d : ℝ))) * (ENNReal.ofReal C₀ * ξ J) := by
        rw [hμ_box_eq_C0]
    _ = ENNReal.ofReal ((M_sub * C₀) * q ^ (-(n : ℝ) / (d : ℝ))) * ξ J := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ENNReal.ofReal (C * q ^ (-(n : ℝ) / (d : ℝ))) * ξ J := by
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hq_pos.le _)

end Clause2

end HcMatFourier
