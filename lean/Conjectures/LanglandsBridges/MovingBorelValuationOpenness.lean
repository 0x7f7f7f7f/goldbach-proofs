import Mathlib

open Polynomial (X C irreducible_X_sub_C dvd_iff_isRoot pairwise_coprime_X_sub_C) in
private theorem mbDeg {K : Type} [Field K] [IsAlgClosed K] {r : ℕ} (S : Finset K)
    (e l : K → ℕ) (u : Fin r → Polynomial K) (hle : ∀ z ∈ S, l z ≤ e z)
    (hw : ∀ z ∈ S, ∃ w : Fin r → Polynomial K,
          (∃ j, Polynomial.eval z (w j) ≠ 0) ∧
          ∀ j, (Polynomial.X - Polynomial.C z)^(e z) ∣ u j - (Polynomial.X - Polynomial.C z)^(l z) * w j) :
    Ideal.span {∏ z ∈ S, (Polynomial.X - Polynomial.C z)^(l z)} =
      Ideal.span {∏ z ∈ S, (Polynomial.X - Polynomial.C z)^(e z)} ⊔ Ideal.span (Set.range u) := by
  classical
  let L := fun z : K => (X - C z) ^ l z
  let M := fun z : K => (X - C z) ^ e z
  let A := ∏ z ∈ S, L z
  let B := ∏ z ∈ S, M z
  let J := Ideal.span {B} ⊔ Ideal.span (Set.range u)
  have hlm (z : K) (hz : z ∈ S) : L z ∣ M z := pow_dvd_pow _ (hle z hz)
  change Ideal.span {A} = J
  apply le_antisymm
  · let q := Ideal.Quotient.mk J
    have hB : q B = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_left : Ideal.span {B} ≤ J) (Ideal.mem_span_singleton_self B))
    have hu (j : Fin r) : q (u j) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      ((le_sup_right : Ideal.span (Set.range u) ≤ J)
        (Ideal.subset_span (Set.mem_range_self j)))
    have hd : q B ∣ q A := by
      dsimp only [B, A]
      rw [map_prod, map_prod]
      apply Finset.prod_dvd_prod_of_dvd
      intro z hz
      obtain ⟨w, ⟨j, hj⟩, hj'⟩ := hw z hz
      have hc : IsCoprime (X - C z) (w j) :=
        (irreducible_X_sub_C z).coprime_iff_not_dvd.mpr (fun hd => hj (dvd_iff_isRoot.mp hd))
      have hc' : IsCoprime (M z) (w j) := hc.pow_left
      apply (hc'.map q).dvd_of_dvd_mul_right
      have hm : q (M z) ∣ q (u j - L z * w j) := map_dvd q (hj' j)
      rwa [map_sub, map_mul, hu, zero_sub, dvd_neg] at hm
    rw [hB, zero_dvd_iff] at hd
    exact J.span_singleton_le_iff_mem.mpr (Ideal.Quotient.eq_zero_iff_mem.mp hd)
  · refine sup_le ((Ideal.span {A}).span_singleton_le_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (Finset.prod_dvd_prod_of_dvd L M hlm))) (Ideal.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    apply Ideal.mem_span_singleton.mpr
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact (pairwise_coprime_X_sub_C (Function.injective_id : Function.Injective (id : K → K)) hab).pow
    · intro z hz
      obtain ⟨w, _, hw'⟩ := hw z hz
      have hsub : L z ∣ u j - L z * w j := (hlm z hz).trans (hw' j)
      exact (dvd_sub_left (dvd_mul_right (L z) (w j))).mp hsub


private theorem mbOpen {K X Y I J : Type} [Field K] [TopologicalSpace X] [TopologicalSpace Y]
    [Fintype I] [Fintype J] (π : X → Y) (d : Y → ℚ) (mat : X → Matrix I J K)
    (b : ℚ) (hπ : IsClosedMap π) (hs : Function.Surjective π)
    (hd : ∀ x, 3*d (π x) + ((mat x).rank : ℚ) = b)
    (hop : ∀ (m : ℕ) (i : Fin m → I) (j : Fin m → J),
        IsOpen {x : X | ((mat x).submatrix i j).det ≠ 0}) :
      (∀ M : ℚ, IsOpen {y : Y | d y ≤ M}) ∧
      (∀ M : ℝ, IsOpen {y : Y | (d y : ℝ) ≤ M}) := by
  classical
  have sel {ι W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (s : ι → W) (n : ℕ) (h : Module.finrank K (Submodule.span K (Set.range s)) = n) :
      ∃ c : Fin n → ι, LinearIndependent K (s ∘ c) := by
    subst n
    obtain ⟨f,hf,_,hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range s)
    choose c hc using hf
    have he : s ∘ c = f := funext hc
    exact ⟨c,he.symm ▸ hli⟩
  have minor (M : Matrix I J K) : ∃ (r : Fin M.rank → I) (c : Fin M.rank → J),
      (M.submatrix r c).det ≠ 0 := by
    obtain ⟨c,hc⟩ := sel M.col M.rank M.rank_eq_finrank_span_cols.symm
    let N := M.submatrix id c
    have hN : LinearIndependent K N.col := hc
    have hnr : Module.finrank K (Submodule.span K (Set.range N.row)) = M.rank := by
      rw [← Matrix.rank_eq_finrank_span_row,
        ← Matrix.rank_transpose,LinearIndependent.rank_matrix (show
          LinearIndependent K N.transpose.row from hN),Fintype.card_fin]
    obtain ⟨r,hr⟩ := sel N.row M.rank hnr
    let A := M.submatrix r c
    have hA : LinearIndependent K A.row := hr
    exact ⟨r,c,((Matrix.isUnit_iff_isUnit_det A).mp
      (Matrix.mulVec_surjective_iff_isUnit.mp hA.mulVec_surjective)).ne_zero⟩
  have low (x y : X) (hr : (mat x).rank ≤ (mat y).rank) : d (π y) ≤ d (π x) := by
    have h : ((mat x).rank : ℚ) ≤ ((mat y).rank : ℚ) := by exact_mod_cast hr
    linarith only [hd x,hd y,h]
  have descend (U : Set Y) (hu : ∀ x y : X, d (π y) ≤ d (π x) → π x ∈ U → π y ∈ U) :
      IsOpen U := by
    have hopen : IsOpen (π ⁻¹' U) := by
      apply isOpen_iff_forall_mem_open.mpr
      intro x hx
      obtain ⟨r,c,hdet⟩ := minor (mat x)
      refine ⟨_,?_,hop _ r c,hdet⟩
      intro y hy
      have hle := (mat y).rank_submatrix_le r c
      rw [Matrix.rank_of_det_ne_zero hy,Fintype.card_fin] at hle
      exact hu x y (low x y hle) hx
    rw [← isClosed_compl_iff,← Set.image_preimage_eq (Uᶜ) hs]
    exact hπ _ hopen.isClosed_compl
  constructor
  · intro M
    exact descend _ (fun _ _ h hx => le_trans h hx)
  · intro M
    apply descend
    intro x y h hx
    have hr : (d (π y) : ℝ) ≤ (d (π x) : ℝ) := by exact_mod_cast h
    exact le_trans hr hx


open Polynomial in
private theorem mbRank {K : Type} [Field K] (N r : ℕ) (P G : Polynomial K)
    (u : Fin r → Polynomial K) (hP : P.Monic) (hN : P.natDegree = N)
    (hG : G.Monic)
    (hideal : Ideal.span {G} = Ideal.span {P} ⊔ Ideal.span (Set.range u)) :
    let mat := Matrix.of (fun i : Fin N => fun j : Fin N × Fin r =>
      Polynomial.lcoeff K i.val (Polynomial.modByMonic ((Polynomial.X : Polynomial K) ^ j.1.val * u j.2) P))
    mat.rank + G.natDegree = N := by
  subst N
  intro mat
  have hdiv : G ∣ P := by
    rw [← Ideal.mem_span_singleton, hideal]
    exact Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton P))
  let T := AdjoinRoot.algHomOfDvd K P G hdiv
  have hmk (f : K[X]) : T (AdjoinRoot.mk P f) = AdjoinRoot.mk G f := by
    have hh : T.toRingHom.comp (AdjoinRoot.mk P) = AdjoinRoot.mk G := by
      apply Polynomial.ringHom_ext
      · intro a
        change T (AdjoinRoot.mk P (C a)) = AdjoinRoot.mk G (C a)
        rw [AdjoinRoot.mk_C, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
          ← AdjoinRoot.algebraMap_eq, T.commutes]
      · change T (AdjoinRoot.mk P X) = AdjoinRoot.mk G X
        rw [AdjoinRoot.mk_X, AdjoinRoot.mk_X]
        exact AdjoinRoot.algHomOfDvd_root P G hdiv
    exact DFunLike.congr_fun hh f
  have hsurj : Function.Surjective T.toLinearMap := by
    intro y
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    exact ⟨AdjoinRoot.mk P f, hmk f⟩
  -- The quotient kernel consists of all polynomial multiples of the u's
  -- modulo P. The power basis makes the finite column list sufficient.
  let b := AdjoinRoot.powerBasisAux' hP
  let c : Fin P.natDegree × Fin r → AdjoinRoot P :=
    fun j => AdjoinRoot.mk P (X ^ j.1.val * u j.2)
  let S := Submodule.span K (Set.range c)
  have hmul (a : AdjoinRoot P) (j : Fin r) : a * AdjoinRoot.mk P (u j) ∈ S := by
    rw [← b.sum_repr a, Finset.sum_mul]
    apply S.sum_mem
    intro i _
    rw [smul_mul_assoc]
    apply S.smul_mem
    have hi : b i = AdjoinRoot.root P ^ i.val := (AdjoinRoot.powerBasis' hP).basis_eq_pow i
    have hc : c (i, j) ∈ S := Submodule.subset_span (Set.mem_range_self _)
    simpa only [c, map_mul, map_pow, AdjoinRoot.mk_X, hi] using hc
  have hker : S = LinearMap.ker T.toLinearMap := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, j⟩, rfl⟩
      change T (AdjoinRoot.mk P (X ^ i.val * u j)) = 0
      rw [hmk, AdjoinRoot.mk_eq_zero, ← Ideal.mem_span_singleton, hideal]
      exact Submodule.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j)))
    · intro a ha
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective a
      change T (AdjoinRoot.mk P f) = 0 at ha
      rw [hmk, AdjoinRoot.mk_eq_zero, ← Ideal.mem_span_singleton, hideal] at ha
      obtain ⟨g, hg, h, hh, rfl⟩ := Submodule.mem_sup.mp ha
      have hg0 := AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hg)
      rw [map_add, hg0, zero_add]
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K[X] (v := u)).mp hh
      rw [map_sum]
      apply S.sum_mem
      intro j _
      rw [smul_eq_mul, map_mul]
      exact hmul _ _
  have hcols : mat.col = b.equivFun.toLinearMap ∘ c := by
    funext j i
    rfl
  have hr : mat.rank = Module.finrank K ↥(LinearMap.ker T.toLinearMap) := by
    rw [Matrix.rank_eq_finrank_span_cols, hcols, Set.range_comp, ← Submodule.map_span,
      LinearEquiv.finrank_map_eq, ← hker]
  have := hP.finite_adjoinRoot
  have hs := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_eq_card_basis
    (AdjoinRoot.powerBasisAux' hG), Module.finrank_eq_card_basis b,
    Fintype.card_fin, Fintype.card_fin] at hs
  rw [hr, add_comm]
  exact hs


theorem Conjectures.LanglandsBridges.MovingBorelValuationOpenness : (by
  classical
  exact
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K 2]
      (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      (π : X → Y) (n h r : ℕ) (a : X → Fin n → K)
      (u : X → Fin r → Polynomial K) (v : X → K → ℤ) (d : Y → ℚ),
      IsClosedMap π → Function.Surjective π → 0 < h → 0 < r →
      let I := Fin (2*h*n)
      let J := I × Fin r
      let t := fun z : K => (Polynomial.X : Polynomial K) - Polynomial.C z
      let P := fun x : X => ∏ i : Fin n, t (a x i)
      let sites := fun x : X => Finset.univ.image (a x)
      let b := fun (x : X) (z : K) =>
        h * (Finset.univ.filter (fun i : Fin n => a x i = z)).card
      let mat := fun x : X => Matrix.of (fun i : I => fun j : J =>
        Polynomial.lcoeff K i.val
          (Polynomial.modByMonic
            ((Polynomial.X : Polynomial K) ^ j.1.val * u x j.2) ((P x)^(2*h))))
      (∀ x, 3*d (π x) = ∑ z ∈ sites x, (v x z : ℚ)) →
      (∀ x, ∀ z ∈ sites x,
        let e := b x z
        let l := ((e : ℤ) + v x z).toNat;
        -(e : ℤ) ≤ v x z ∧ v x z ≤ (e : ℤ) ∧
        ∃ w : Fin r → Polynomial K,
          (∃ j, Polynomial.eval z (w j) ≠ 0) ∧
          ∀ j, (t z)^(2*e) ∣ u x j - (t z)^l * w j) →
      (∀ (m : ℕ) (i : Fin m → I) (j : Fin m → J),
        IsOpen {x : X | ((mat x).submatrix i j).det ≠ 0}) →
      (∀ x, 3*d (π x) + ((mat x).rank : ℚ) = (h : ℚ)*n) ∧
      (∀ M : ℚ, IsOpen {y : Y | d y ≤ M}) ∧
      (∀ M : ℝ, IsOpen {y : Y | (d y : ℝ) ≤ M})) := by

  classical
  intro K _ _ _ X Y _ _ π n h r a u v d hπ hs _ _ I J t P sites b mat hd hv hop
  have hm (x : X) : 3*d (π x) + ((mat x).rank : ℚ) = (h : ℚ)*n := by
    let l : K → ℕ := fun z => ((b x z : ℤ) + v x z).toNat
    let G := ∏ z ∈ sites x, t z ^ l z
    have ht : ∀ z, (t z).Monic := fun z => Polynomial.monic_X_sub_C z
    have hG : G.Monic := Polynomial.monic_prod_of_monic _ _ (fun z _ => (ht z).pow _)
    have hP : (P x).Monic := Polynomial.monic_prod_of_monic _ _ (fun j _ => ht (a x j))
    have hPN : ((P x)^(2*h)).natDegree = 2*h*n := by
      rw [Polynomial.natDegree_pow]
      unfold P
      rw [Polynomial.natDegree_prod _ _ (fun j _ => (ht (a x j)).ne_zero)]
      simp [t]
    have hmap : ∀ j ∈ Finset.univ, a x j ∈ sites x := by
      intro j _
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have heq : ∏ z ∈ sites x, t z ^ (2*b x z) = P x ^ (2*h) := by
      unfold P
      rw [← Finset.prod_fiberwise_of_maps_to hmap (fun j => t (a x j)), ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun z hz => ?_
      let Z := Finset.univ.filter (fun j => a x j = z)
      have hZ : ∏ j ∈ Z, t (a x j) = t z ^ Z.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun j hj => congrArg t (Finset.mem_filter.mp hj).2
      rw [hZ, ← pow_mul]
      change t z ^ (2 * (h * Z.card)) = _
      congr 1
      ring
    have hbs : ∑ z ∈ sites x, b x z = h*n := by
      unfold b
      rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise
        (show Set.MapsTo (a x) (↑(Finset.univ : Finset (Fin n))) (↑(sites x)) from hmap)]
      simp
    have hl (z : K) (hz : z ∈ sites x) : (l z : ℤ) = b x z + v x z :=
      Int.toNat_of_nonneg (by have := (hv x z hz).1; omega)
    have hle (z : K) (hz : z ∈ sites x) : l z ≤ 2*b x z := by
      have := hl z hz
      have := (hv x z hz).2.1
      omega
    have hideal : Ideal.span {G} =
        Ideal.span {P x ^ (2*h)} ⊔ Ideal.span (Set.range (u x)) := by
      rw [← heq]
      exact mbDeg (sites x) (fun z => 2*b x z) l (u x) hle fun z hz => (hv x z hz).2.2
    have hr : (mat x).rank + G.natDegree = 2*h*n :=
      mbRank (2*h*n) r _ _ (u x) (hP.pow _) hPN hG hideal
    have hGd : G.natDegree = ∑ z ∈ sites x, l z := by
      unfold G
      rw [Polynomial.natDegree_prod _ _ (fun j _ => ((ht j).pow _).ne_zero)]
      simp [t]
    have hlQ : (G.natDegree : ℚ) = (h:ℚ)*n + 3*d (π x) := by
      rw [hGd, hd, ← Nat.cast_mul, ← hbs, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      exact_mod_cast hl z hz
    have hQ := congrArg (Nat.cast : ℕ → ℚ) hr
    push_cast at hQ
    linarith
  exact ⟨hm, (mbOpen π d mat _ hπ hs hm hop).1, (mbOpen π d mat _ hπ hs hm hop).2⟩
