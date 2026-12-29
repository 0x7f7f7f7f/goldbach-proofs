import Mathlib


open Matrix

theorem tdMat {B : Type} [CommRing B] [Nontrivial B] (x y z : B) :
  let E := fun i j : Fin 8 => Matrix.single i j (1 : B)
  let comm := fun P Q : Matrix (Fin 8) (Fin 8) B => P * Q - Q * P
  let a := E 1 0 - E 4 5
  let b := E 2 1 - E 5 6
  let h := E 3 2 - E 6 7
  let l := E 7 2 - E 6 3
  let v₀ := comm h (comm l b)
  let v₁ := comm l (comm a b)
  let v₂ := comm a (comm h b)
  let Z := comm a v₀
  Z ≠ 0 ∧ comm (a + b + h + l) (x • v₀ + y • v₁ + z • v₂) = (x + y + z) • Z := by
  intro E comm a b h l v₀ v₁ v₂ Z
  have hv₀ : v₀ = E 5 2 - E 6 1 := by
    simp (disch := decide) [v₀, comm, h, l, b, E, mul_sub, sub_mul] <;> abel
  have hv₁ : v₁ = E 4 3 - E 7 0 := by
    simp (disch := decide) [v₁, comm, l, a, b, E, mul_sub, sub_mul] <;> abel
  have hv₂ : v₂ = E 4 7 - E 3 0 := by
    simp (disch := decide) [v₂, comm, a, h, b, E, mul_sub, sub_mul] <;> abel
  have hZ : Z = E 6 0 - E 4 2 := by
    dsimp only [Z]
    rw [hv₀]
    simp (disch := decide) [comm, a, E, mul_sub, sub_mul] <;> abel
  have h₀ : comm (a + b + h + l) v₀ = Z := by
    rw [hv₀, hZ]
    simp (disch := decide) [comm, a, b, h, l, E, add_mul, mul_add, sub_mul, mul_sub] <;> abel
  have h₁ : comm (a + b + h + l) v₁ = Z := by
    rw [hv₁, hZ]
    simp (disch := decide) [comm, a, b, h, l, E, add_mul, mul_add, sub_mul, mul_sub] <;> abel
  have h₂ : comm (a + b + h + l) v₂ = Z := by
    rw [hv₂, hZ]
    simp (disch := decide) [comm, a, b, h, l, E, add_mul, mul_add, sub_mul, mul_sub] <;> abel
  constructor
  · rw [hZ]
    intro he
    have he' := congrArg (fun M : Matrix (Fin 8) (Fin 8) B => M 6 0) he
    simp [E, Matrix.single_apply] at he'
  · rw [add_smul, add_smul]
    conv_rhs =>
      arg 1
      arg 1
      rw [← h₀]
    conv_rhs =>
      arg 1
      arg 2
      rw [← h₁]
    conv_rhs =>
      arg 2
      rw [← h₂]
    simp only [comm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
    abel



theorem tdtr {R B G : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.Finite R B] [Group G] [Fintype G] [DecidableEq G]
    (α : G →* (B ≃ₐ[R] B)) (m : ℕ) (X Y : Fin m → B) (a : R) (ha : a ≠ 0)
    (ht : ∀ g : G, (∑ i, X i * α g (Y i)) = if g = 1 then algebraMap R B a else 0) :
    ∃ b : R, b ≠ 0 ∧ ∃ y : B, ∑ g, α g y = algebraMap R B b := by
  classical
  let A : Subalgebra R B :=
    { carrier := { y | ∀ g : G, α g y = y }, add_mem' := by intro x y hx hy g; rw [map_add, hx g, hy g]
      mul_mem' := by intro x y hx hy g; rw [map_mul, hx g, hy g]
      zero_mem' := fun g => map_zero _
      one_mem' := fun g => map_one _
      algebraMap_mem' := fun t g => (α g).commutes t }
  letI : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  let F : B →ₗ[A] A :=
    { toFun := fun y => ⟨∑ g, α g y, by
        intro h
        rw [map_sum]
        refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => α g y))
        · refine Finset.sum_congr rfl fun g _ => ?_
          change α h (α g y) = α (h * g) y
          rw [map_mul]
          rfl⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change ∑ g, α g (x + y) = ∑ g, α g x + ∑ g, α g y
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro t y
        apply Subtype.ext
        change ∑ g, α g (t.val * y) = t.val * ∑ g, α g y
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [map_mul, (show α g t.val = t.val from t.property g)] }
  let J : Ideal A := LinearMap.range F
  have he : (∑ i, X i * (F (Y i)).val) = algebraMap R B a := by
    change (∑ i, X i * ∑ g, α g (Y i)) = _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [ht]
    simp
  have hp : algebraMap R A a ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    haveI : P.IsPrime := hP.2
    obtain ⟨Q, _, _, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal B)
      (by intro t ht'; rw [show t = 0 from Subtype.ext (show t.val = 0 from ht')]; exact P.zero_mem)
    rw [← hQ]
    change algebraMap R B a ∈ Q
    rw [← he]
    refine Q.sum_mem fun i _ => Q.mul_mem_left _ ?_
    have hmem : F (Y i) ∈ P := hP.1 ⟨Y i, rfl⟩
    rw [← hQ] at hmem
    exact hmem
  obtain ⟨n, hn⟩ := hp
  rw [← map_pow] at hn
  obtain ⟨y, hy⟩ := hn
  exact ⟨a ^ n, pow_ne_zero _ ha, y, congrArg Subtype.val hy⟩

theorem tdG {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.Finite R B] (G : Subgroup (Equiv.Perm (Fin 3))) (s : G) (α : G →* (B ≃ₐ[R] B))
    (C D : Submodule R B) (h₀ : s.val 0 = 1) (h₁ : s.val 1 = 2)
    (hC : ∀ x : B, (x ∈ C ↔ (∀ g : G, ((g : Equiv.Perm (Fin 3)) 0 = 0 → α g x = x))))
    (hD : ∀ x : B, (x ∈ D ↔ (∀ g : G, α g x = x)))
    (ht : ∃ (m : ℕ) (X Y : Fin m → B) (a : R), a ≠ 0 ∧
        ∀ g : G, (∑ i, X i * α g (Y i)) = if g = 1 then algebraMap R B a else 0) :
    let T := fun x : B => x + α s x + α (s ^ 2) x
    (∀ x ∈ C, T x ∈ D) ∧ ∃ a : R, a ≠ 0 ∧ ∀ x ∈ D, ∃ y ∈ C, T y = a • x := by
  classical
  intro T
  let t : Fin 3 → G := ![1,s,s^2]
  have ht0 (i : Fin 3) : (t i).val 0 = i := by
    fin_cases i
    · rfl
    · exact h₀
    · change (s ^ 2 : G).val 0 = 2
      rw [sq]
      change s.val (s.val 0) = 2
      rw [h₀, h₁]
  have hT (x : B) : T x = ∑ i, α (t i) x := by
    simp [Fin.sum_univ_succ, t, T, add_assoc]
  have hmul (g h : G) (x : B) : α (g * h) x = α g (α h x) := by rw [map_mul]; rfl
  constructor
  · intro x hx
    rw [hT, hD]
    intro g
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp g.val (fun i => α (t i) x))
    refine Finset.sum_congr rfl fun i _ => ?_
    let z := t (g.val i)
    have hfix : (z⁻¹ * (g * t i)).val 0 = 0 := by
      change z.val.symm (g.val ((t i).val 0)) = 0
      rw [ht0]
      exact z.val.symm_apply_eq.mpr (ht0 (g.val i)).symm
    have hh := (hC x).mp hx _ hfix
    have he := congrArg (α z) hh
    rw [← hmul, mul_inv_cancel_left, hmul] at he
    exact he
  obtain ⟨m, X, Y, a, ha, hall⟩ := ht
  obtain ⟨b, hb, y, hy⟩ := tdtr α m X Y a ha hall
  let L (i : Fin 3) := ∑ g : G, if g.val 0 = i then α g y else 0
  have hL (g : G) : α g (L 0) = L (g.val 0) := by
    unfold L
    rw [map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft g) (fun h : G => if h.val 0 = g.val 0 then α h y else 0))
    refine Finset.sum_congr rfl fun h _ => ?_
    change α g (if h.val 0 = 0 then α h y else 0) =
      if g.val (h.val 0) = g.val 0 then α (g * h) y else 0
    by_cases hh : h.val 0 = 0
    · rw [if_pos hh, if_pos (congrArg g.val hh), hmul]
    · rw [if_neg hh, if_neg (g.val.injective.ne hh), map_zero]
  have hL0 : T (L 0) = algebraMap R B b := by
    rw [hT, ← hy]
    simp_rw [hL, ht0, L]
    rw [Finset.sum_comm]
    simp
  refine ⟨b, hb, fun x hx => ⟨L 0 * x, ?_, ?_⟩⟩
  · rw [hC]
    intro g hg
    rw [map_mul, hL, hg, (hD x).mp hx g]
  · rw [Algebra.smul_def, ← hL0]
    dsimp only [T]
    rw [map_mul, map_mul, (hD x).mp hx s, (hD x).mp hx (s ^ 2), add_mul, add_mul]



open Matrix

theorem tdCols {m n : Type} [Fintype m] [Fintype n] {K : Type} [Field K]
    (A : Matrix m n K) (r : ℕ) (hr : A.rank = r) :
    ∃ c : Fin r → n, (A.submatrix id c).rank = r := by
  subst r
  rw [Matrix.rank_eq_finrank_span_cols]
  obtain ⟨f, hmem, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  choose c hc using hmem
  have hcf : (A.submatrix id c).col = f := funext hc
  exact ⟨c, by rw [rank_eq_finrank_span_cols, hcf, hspan]⟩

theorem tdCmp {R K k m n : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field k] [Algebra R k] [Fintype m] [Fintype n]
    (A : Matrix m n R) :
    (A.map (algebraMap R k)).rank ≤ (A.map (algebraMap R K)).rank := by
  classical
  let B := A.map (algebraMap R k)
  let r := B.rank
  obtain ⟨c, hc⟩ := tdCols B r rfl
  obtain ⟨t, ht⟩ := tdCols (B.submatrix id c)ᵀ r (by rw [rank_transpose, hc])
  have hr : (B.submatrix t c).rank = r := by
    rw [← rank_transpose]
    exact ht
  have hd : IsUnit (B.submatrix t c).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    exact hr
  have hdet : (A.submatrix t c).det ≠ 0 := by
    intro h
    have hm := congrArg (algebraMap R k) h
    rw [RingHom.map_det, map_zero] at hm
    exact hd.ne_zero hm
  have hK := (IsFractionRing.injective R K).ne hdet
  rw [RingHom.map_det, map_zero] at hK
  have h := Matrix.rank_submatrix_le (A.map (algebraMap R K)) t c
  rw [Matrix.rank_of_det_ne_zero (show ((A.map (algebraMap R K)).submatrix t c).det ≠ 0 from hK),
    Fintype.card_fin] at h
  exact h

theorem tdBlock {K m n i j : Type} [Field K] [Fintype m] [Fintype n] [Fintype i] [Fintype j]
    (A : Matrix m n K) (B : Matrix i j K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let L := LinearEquiv.sumArrowLequivProdArrow m i K K
  let N := LinearEquiv.sumArrowLequivProdArrow n j K K
  let F := (Matrix.fromBlocks A 0 0 B).mulVecLin
  have h : L.toLinearMap.comp F = (A.mulVecLin.prodMap B.mulVecLin).comp N.toLinearMap := by
    apply LinearMap.ext
    intro x
    change L ((Matrix.fromBlocks A 0 0 B) *ᵥ x) = (A *ᵥ (x ∘ Sum.inl), B *ᵥ (x ∘ Sum.inr))
    rw [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
    rfl
  let P := LinearMap.range A.mulVecLin
  let Q := LinearMap.range B.mulVecLin
  have he : (LinearMap.range F).map L.toLinearMap = P.prod Q := by
    rw [← LinearMap.range_comp, h, LinearMap.range_comp_of_range_eq_top _ N.range,
      LinearMap.range_prodMap]
  let E : (P.prod Q) ≃ₗ[K] (P × Q) :=
    { toFun := fun x => (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
      invFun := fun x => ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ((L.ofSubmodules _ _ he).trans E).finrank_eq.trans Module.finrank_prod


theorem Conjectures.LanglandsBridges.TrialityPrincipalRankDrop : (by
  classical
  exact
    ∀ (R B K k : Type) [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
      [Module.Finite R B] [Field K] [Algebra R K] [IsFractionRing R K]
      [Field k] [CharP k 3] [Algebra R k]
      (G : Subgroup (Equiv.Perm (Fin 3))) (s : G) (α : G →* (B ≃ₐ[R] B))
      (d : ℕ) (c : Fin (3 * d) → B) (u : Fin d → B),
      let C := Submodule.span R (Set.range c)
      let D := Submodule.span R (Set.range u)
      let rot := (s : Equiv.Perm (Fin 3))
      IsUnit (2 : R) → 0 < d →
      rot 0 = 1 → rot 1 = 2 → rot 2 = 0 →
      LinearIndependent R c → LinearIndependent R u →
      (∀ x : B, (x ∈ C ↔ (∀ g : G, ((g : Equiv.Perm (Fin 3)) 0 = 0 → α g x = x)))) →
      (∀ x : B, (x ∈ D ↔ (∀ g : G, α g x = x))) →
      (∃ (m : ℕ) (X Y : Fin m → B) (a : R), a ≠ 0 ∧
        ∀ g : G, (∑ i, X i * α g (Y i)) = if g = 1 then algebraMap R B a else 0) →
      let E := fun i j : Fin 8 => Matrix.single i j (1 : B)
      let comm := fun P Q : Matrix (Fin 8) (Fin 8) B => P * Q - Q * P
      let a := E 1 0 - E 4 5
      let b := E 2 1 - E 5 6
      let h := E 3 2 - E 6 7
      let l := E 7 2 - E 6 3
      let v₀ := comm h (comm l b)
      let v₁ := comm l (comm a b)
      let v₂ := comm a (comm h b)
      let Z := comm a v₀
      let tr := fun x : B => x + α s x + α (s ^ 2) x
      (Z ≠ 0 ∧ ∀ x ∈ C,
        tr x ∈ D ∧
        comm (a + b + h + l)
          (x • v₀ + α s x • v₁ + α (s ^ 2) x • v₂) = tr x • Z) ∧
      ∃ T : Matrix (Fin d) (Fin (3 * d)) R,
        (∀ j, tr (c j) = ∑ i, T i j • u i) ∧
        (T.map (algebraMap R K)).rank = d ∧
        ∀ φ : B →ₐ[R] k, (∀ x : B, φ (α s x) = φ x) →
          (T.map (algebraMap R k)).rank < d ∧
          ∀ U : Matrix (Fin (27 * d)) (Fin (25 * d)) R,
            let F := Matrix.fromBlocks T 0 0 U
            (F.map (algebraMap R k)).rank < (F.map (algebraMap R K)).rank) := by
  classical
  intro R B K k _ _ _ _ _ _ _ _ _ _ _ G s α d c u C D rot _ hd hs hs' _ _ hu hC hD ht
  intro E comm a b h l v₀ v₁ v₂ Z tr
  haveI : Nontrivial B := ⟨u ⟨0, hd⟩, 0, hu.ne_zero _⟩
  obtain ⟨htD, t, ht0, hsur⟩ := tdG G s α C D hs hs' hC hD ht
  refine ⟨⟨(tdMat (0 : B) 0 0).1, fun x hx =>
    ⟨htD x hx, (tdMat x (α s x) (α (s ^ 2) x)).2⟩⟩, ?_⟩
  have hcoords (j : Fin (3 * d)) : ∃ f : Fin d → R, ∑ i, f i • u i = tr (c j) :=
    (Submodule.mem_span_range_iff_exists_fun R).mp (htD _ (Submodule.subset_span ⟨j, rfl⟩))
  choose f hf using hcoords
  let T : Matrix (Fin d) (Fin (3 * d)) R := Matrix.of (fun i j => f j i)
  have hT (j : Fin (3 * d)) : tr (c j) = ∑ i, T i j • u i := (hf j).symm
  let L : B →ₗ[R] B := LinearMap.id + (α s).toLinearMap + (α (s ^ 2)).toLinearMap
  have hcol (j : Fin d) : ∃ g : Fin (3 * d) → R, T *ᵥ g = t • (1 : Matrix (Fin d) (Fin d) R).col j := by
    obtain ⟨y, hy, he⟩ := hsur (u j) (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hy
    have h1 : ∑ i, g i • L (c i) = t • u j := by
      have hh := congrArg L hg
      rw [map_sum] at hh
      simp only [map_smul] at hh
      exact hh.trans he
    refine ⟨g, funext ?_⟩
    apply (Fintype.linearIndependent_iffₛ.mp hu)
    calc
      (∑ i, (T *ᵥ g) i • u i) = ∑ w, g w • ∑ i, T i w • u i := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        simp [mul_comm]
      _ = t • u j := by
        simp_rw [← hT]
        exact h1
      _ = _ := by simp [Matrix.col, Matrix.one_apply, ite_mul, mul_ite]
  choose g hg using hcol
  let Y : Matrix (Fin (3 * d)) (Fin d) R := Matrix.of (fun i j => g j i)
  have hTY : T * Y = t • (1 : Matrix (Fin d) (Fin d) R) := by
    ext i j
    exact congrFun (hg j) i
  have hgen : (T.map (algebraMap R K)).rank = d := by
    have hne := (IsFractionRing.injective R K).ne ht0
    rw [map_zero] at hne
    have hTY' : T.map (algebraMap R K) * Y.map (algebraMap R K) =
        algebraMap R K t • (1 : Matrix (Fin d) (Fin d) K) := by
      rw [← Matrix.map_mul, hTY]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hle := Matrix.rank_mul_le_left (T.map (algebraMap R K)) (Y.map (algebraMap R K))
    rw [hTY', Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hne),
      Matrix.rank_one, Fintype.card_fin] at hle
    exact le_antisymm (Matrix.rank_le_height _) hle
  refine ⟨T, hT, hgen, ?_⟩
  intro φ hφ
  have hspec : (T.map (algebraMap R k)).rank < d := by
    let w : Fin d → k := fun i => φ (u i)
    let A := T.map (algebraMap R k)
    have hzero : w ᵥ* A = 0 := by
      funext j
      have hh := congrArg φ (hT j)
      have htφ : φ (tr (c j)) = 0 := by
        dsimp only [tr]
        rw [map_add, map_add, hφ, sq, map_mul]
        change φ (c j) + φ (c j) + φ (α s (α s (c j))) = 0
        rw [hφ, hφ]
        have he : (3 : k) = 0 := by simpa using CharP.cast_eq_zero k 3
        linear_combination φ (c j) * he
      rw [htφ, map_sum] at hh
      simpa [w, A, Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm] using hh.symm
    refine lt_of_le_of_ne (Matrix.rank_le_height _) ?_
    intro heq
    have hsA : Function.Surjective A.mulVec :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by rw [Fintype.card_fin]; exact heq)
    have hD1 : (1 : B) ∈ D := (hD 1).mpr fun g => map_one _
    obtain ⟨t', ht'⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hD1
    obtain ⟨v, hv⟩ := hsA (fun i => algebraMap R k (t' i))
    have hh : w ⬝ᵥ (fun i => algebraMap R k (t' i)) = 0 := by
      rw [← hv, Matrix.dotProduct_mulVec, hzero, zero_dotProduct]
    have hh' := congrArg φ ht'
    rw [map_sum, map_one] at hh'
    have h1 : w ⬝ᵥ (fun i => algebraMap R k (t' i)) = 1 := by
      simpa [w, dotProduct, Algebra.smul_def, mul_comm] using hh'
    exact zero_ne_one (hh.symm.trans h1)
  refine ⟨hspec, ?_⟩
  intro U F
  dsimp only [F]
  have hmap {L : Type} [Field L] [Algebra R L] {m n : Type} :
      (0 : Matrix m n R).map (algebraMap R L) = 0 := by ext; simp
  rw [Matrix.fromBlocks_map, Matrix.fromBlocks_map, hmap, hmap, hmap, hmap, tdBlock, tdBlock, hgen]
  exact Nat.add_lt_add_of_lt_of_le hspec (tdCmp U)

