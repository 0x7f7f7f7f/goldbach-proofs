import Mathlib

open scoped BigOperators

namespace AffineTorsorAux

private theorem ker_nonempty_iff_minors_zero {K : Type*} [Field K] {Row Col : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Row] [DecidableEq Col]
    (M : Matrix Row Col K) :
    (∃ w : Col → K, w ≠ 0 ∧ M.mulVec w = 0) ↔
      ∀ r : Col → Row, (M.submatrix r id).det = 0 := by
  classical
  constructor
  · rintro ⟨w, hw, hMw⟩ r
    have hsub : (M.submatrix r id).mulVec w = 0 := by
      funext j
      have := congrFun hMw (r j)
      simpa [Matrix.mulVec, dotProduct] using this
    by_contra hdet
    have hunit : IsUnit (M.submatrix r id) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have h0 : w = 0 := by
      have h1 := congrArg (M.submatrix r id)⁻¹.mulVec hsub
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    exact hw h0
  · intro hall
    by_contra hno
    push_neg at hno
    have hinj : Function.Injective M.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hne
      exact hno w hne (LinearMap.mem_ker.mp hw)
    -- Rows of M span (Col → K) since M.mulVecLin is injective -> Mᵀ.mulVecLin is surjective!
    have hsurjT : Function.Surjective M.transpose.mulVecLin := by
      have h1 : Module.finrank K (LinearMap.range M.mulVecLin) = Fintype.card Col := by
        rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
      have h2 : Module.finrank K (LinearMap.range M.transpose.mulVecLin) =
          Module.finrank K (LinearMap.range M.mulVecLin) := by
        simpa only [Matrix.rank] using Matrix.rank_transpose M
      have htop : LinearMap.range M.transpose.mulVecLin = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [h2, h1, Module.finrank_pi])
      exact LinearMap.range_eq_top.mp htop
    have hspan : Submodule.span K (Set.range (fun i : Row => M i)) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rcases hsurjT v with ⟨w, hw⟩
      have hv : v = ∑ i : Row, w i • M i := by
        funext j
        have hj := congrFun hw j
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj ⊢
        rw [← hj]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hv]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rcases exists_linearIndependent K (Set.range (fun i : Row => M i)) with ⟨B, hBsub, hBspan, hBli⟩
    rw [hspan] at hBspan
    have hBfin : Set.Finite B := (Set.finite_range _).subset hBsub
    letI : Fintype B := hBfin.fintype
    have hcard : Fintype.card B = Fintype.card Col := by
      have h1 := finrank_span_eq_card hBli
      rw [Subtype.range_coe, hBspan, finrank_top, Module.finrank_pi] at h1
      exact h1.symm
    let eB : Col ≃ B := (Fintype.equivOfCardEq hcard).symm
    let r : Col → Row := fun j => (hBsub (eB j).2).choose
    have hr_eq (j : Col) : M (r j) = (eB j).1 := (hBsub (eB j).2).choose_spec
    have hli_rows : LinearIndependent K (Matrix.row (M.submatrix r id)) := by
      have h1 : Matrix.row (M.submatrix r id) = (fun b : B => b.1) ∘ eB := by
        funext j c; exact congrFun (hr_eq j) c
      rw [h1]
      exact hBli.comp eB eB.injective
    have hunit : IsUnit (M.submatrix r id) :=
      Matrix.linearIndependent_row_iff_isUnit.mp hli_rows
    have hdet_ne : (M.submatrix r id).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    exact hdet_ne (hall r)

private theorem exists_forall_iff_prod {V K α : Type*} [CommRing V] [DecidableEq V] [Field K]
    [Fintype α] [DecidableEq α]
    (eval : V →+* K) (A : α → Finset V) :
    (∃ a : α, ∀ p ∈ A a, eval p = 0) ↔
      ∀ q ∈ (Finset.univ : Finset (∀ a : α, ↥(A a))).image (fun f => ∏ a : α, (f a).1),
        eval q = 0 := by
  classical
  constructor
  · rintro ⟨a₀, ha₀⟩ q hq
    rcases Finset.mem_image.mp hq with ⟨f, _, rfl⟩
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (ha₀ (f a₀).1 (f a₀).2)
  · intro hall
    by_contra hno
    push_neg at hno
    let f : ∀ a : α, ↥(A a) := fun a => ⟨(hno a).choose, (hno a).choose_spec.1⟩
    have h0 := hall (∏ a : α, (f a).1) (Finset.mem_image_of_mem _ (Finset.mem_univ f))
    rw [map_prod, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨a, _, ha⟩
    exact (hno a).choose_spec.2 ha

private theorem card_le_of_mem_adjoin_inv {k K : Type*} [Field k] [Field K] [Algebra k K]
    (Gen : Finset K) (Q : K) (hQ : Q ∈ Algebra.adjoin k (Gen : Set K)) (hQne : Q ≠ 0)
    {ι : Type*} [Fintype ι] (f : ι → K)
    (hli : AlgebraicIndependent k f)
    (hmem : ∀ i : ι, f i ∈ Algebra.adjoin k ((Gen : Set K) ∪ {Q⁻¹})) :
    Fintype.card ι ≤ Gen.card := by
  classical
  let R0 : Subalgebra k K := Algebra.adjoin k (Gen : Set K)
  let R1 : Subalgebra k K := Algebra.adjoin k ((Gen : Set K) ∪ {Q⁻¹})
  have hsub : (Gen : Set K) ⊆ (R1 : Set K) := fun x hx =>
    Algebra.subset_adjoin (Set.mem_union_left _ hx)
  let s1 : Set R1 := {y : R1 | y.1 ∈ (Gen : Set K)}
  have hR0_le : R0 ≤ R1 := Algebra.adjoin_mono Set.subset_union_left
  -- Every element z of R1 satisfies Q^n * z ∈ R0 for some n : ℕ
  have hclear : ∀ z : K, z ∈ R1 → ∃ n : ℕ, Q ^ n * z ∈ R0 := by
    intro z hz
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      rcases hx with hxG | hxQ
      · exact ⟨0, by rw [pow_zero, one_mul]; exact Algebra.subset_adjoin hxG⟩
      · rw [Set.mem_singleton_iff] at hxQ
        subst hxQ
        exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hQne]; exact R0.one_mem⟩
    · intro r
      exact ⟨0, by rw [pow_zero, one_mul]; exact R0.algebraMap_mem r⟩
    · rintro x y _ _ ⟨nx, hnx⟩ ⟨ny, hny⟩
      refine ⟨nx + ny, ?_⟩
      have h1 : Q ^ (nx + ny) * (x + y) = Q ^ ny * (Q ^ nx * x) + Q ^ nx * (Q ^ ny * y) := by
        rw [pow_add]; ring
      rw [h1]
      exact R0.add_mem (R0.mul_mem (R0.pow_mem hQ ny) hnx) (R0.mul_mem (R0.pow_mem hQ nx) hny)
    · rintro x y _ _ ⟨nx, hnx⟩ ⟨ny, hny⟩
      refine ⟨nx + ny, ?_⟩
      have h1 : Q ^ (nx + ny) * (x * y) = (Q ^ nx * x) * (Q ^ ny * y) := by
        rw [pow_add]; ring
      rw [h1]
      exact R0.mul_mem hnx hny
  -- Show R1 is algebraic over Algebra.adjoin k s1
  have hR0_in : ∀ (x : K) (hx : x ∈ R0), (⟨x, hR0_le hx⟩ : R1) ∈ Algebra.adjoin k s1 := by
    intro x hx
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Algebra.subset_adjoin hy
    · intro r
      exact (Algebra.adjoin k s1).algebraMap_mem r
    · intro y z hy hz ihy ihz
      exact (Algebra.adjoin k s1).add_mem ihy ihz
    · intro y z hy hz ihy ihz
      exact (Algebra.adjoin k s1).mul_mem ihy ihz
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k s1) R1 := by
    constructor
    intro z
    rcases hclear z.1 z.2 with ⟨n, hn⟩
    let a : Algebra.adjoin k s1 := ⟨⟨Q ^ n, hR0_le (R0.pow_mem hQ n)⟩, hR0_in (Q ^ n) (R0.pow_mem hQ n)⟩
    let b : Algebra.adjoin k s1 := ⟨⟨Q ^ n * z.1, hR0_le hn⟩, hR0_in (Q ^ n * z.1) hn⟩
    let P : Polynomial (Algebra.adjoin k s1) := Polynomial.C a * Polynomial.X - Polynomial.C b
    refine ⟨P, ?_, ?_⟩
    · intro hP0
      have hc1 := congrArg (fun p : Polynomial (Algebra.adjoin k s1) => p.coeff 1) hP0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
        mul_one, Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero] at hc1
      have ha_ne : a ≠ 0 := fun h0 => pow_ne_zero n hQne (congrArg (fun u : Algebra.adjoin k s1 => u.1.1) h0)
      exact ha_ne hc1
    · simp only [P, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, sub_eq_zero]
      apply Subtype.ext
      rfl
  let f1 : ι → R1 := fun i => ⟨f i, hmem i⟩
  have hli1 : AlgebraicIndependent k f1 := by
    have hcomp : R1.val ∘ f1 = f := rfl
    exact hli.of_comp R1.val
  have hcard2 : Algebra.trdeg k R1 ≤ Cardinal.mk s1 := by
    haveI := halg
    exact Algebra.IsAlgebraic.trdeg_le_cardinalMk k s1
  have hs1_eq : Cardinal.mk s1 = (Gen.card : Cardinal) := by
    let e : s1 ≃ ↥Gen :=
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun x => ⟨⟨x.1, hsub x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_fintype, Fintype.card_coe]
  have h3 := le_trans hli1.lift_cardinalMk_le_trdeg
    (Cardinal.lift_le.mpr (hcard2.trans hs1_eq.le))
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, Cardinal.lift_natCast] at h3
  exact_mod_cast h3

end AffineTorsorAux

theorem Conjectures.LanglandsBridges.AffineTorsorInterpolationClosure : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2] (h m e : ℕ),
      0 < h → e ≤ 7 * h →
      let I := Fin m
      let G := Fin (7 * h)
      let A := Fin (9 * h + e)
      let B := Fin (15 * h + e)
      let J := (I × G) ⊕ ((I × G) ⊕ ((I × A) ⊕ ((I × B) ⊕ (I ⊕ (I ⊕ I)))))
      let V := MvPolynomial J k
      ∃ (F : Finset I → Finset V) (H : Finset V),
        ∀ (K : Type) [Field K] [Algebra k K]
          (g t : Matrix I G K) (a : Matrix I A K) (b : Matrix I B K)
          (x y z : I → K),
          let code : J → K := Sum.elim (fun j => g j.1 j.2)
            (Sum.elim (fun j => t j.1 j.2)
              (Sum.elim (fun j => a j.1 j.2)
                (Sum.elim (fun j => b j.1 j.2) (Sum.elim x (Sum.elim y z)))))
          let bounded := fun {U : Type} [Fintype U] (M : Matrix I U K) (d : ℕ) =>
            ∀ u : U → K, (u ≠ 0 →
              (Finset.univ.filter (fun i => M.mulVec u i = 0)).card ≤ d)
          bounded g (8 * h) → bounded a (10 * h + e) → bounded b (16 * h + e) →
          let fit := fun S : Finset I =>
            ∃ (u : G → K) (v : A → K) (w : B → K), u ≠ 0 ∧ ∀ i ∈ S,
              (g.mulVec u i ≠ 0 →
                x i * g.mulVec u i = a.mulVec v i + t.mulVec u i ∧
                y i * g.mulVec u i = b.mulVec w i)
          let ok := fun S : Finset I => S.card ≤ 34 * h ∨ fit S
          let support := Finset.univ.filter (fun i => z i ≠ 0)
          (∀ S, (ok S ↔ ∀ p ∈ F S, MvPolynomial.aeval code p = 0)) ∧
          (ok support ↔ ∃ S, ok S ∧ ∀ i, (i ∉ S → z i = 0)) ∧
          (ok support ↔ ∀ p ∈ H, MvPolynomial.aeval code p = 0) ∧
          (∀ S : Finset I, (34 * h < S.card → fit S →
            (∀ i j, g i j ∈ Set.range (algebraMap k K)) →
            (∀ i j, t i j ∈ Set.range (algebraMap k K)) →
            (∀ i j, a i j ∈ Set.range (algebraMap k K)) →
            (∀ i j, b i j ∈ Set.range (algebraMap k K)) →
            ∀ D : Finset (I ⊕ I), ((∀ j ∈ D, Sum.elim (fun i => i ∈ S) (fun i => i ∈ S) j) →
              AlgebraicIndependent k (fun j : ↥D => Sum.elim x y j.val) →
              D.card ≤ 61 * h - 1)))) := by
  classical
  intro k _ _ _ h m e hh he I G A B J V
  -- Variable shorthands in V = MvPolynomial J k
  let gV : I → G → V := fun i j => MvPolynomial.X (Sum.inl (i, j))
  let tV : I → G → V := fun i j => MvPolynomial.X (Sum.inr (Sum.inl (i, j)))
  let aV : I → A → V := fun i j => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl (i, j))))
  let bV : I → B → V := fun i j => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))
  let xV : I → V := fun i => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
  let yV : I → V := fun i => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))))
  let zV : I → V := fun i => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))))
  let Col := G ⊕ (A ⊕ B)
  -- For S : Finset I and Z ⊆ S, define the polynomial system matrix MZ S Z
  let MZ (S Z : Finset I) : Matrix (↥Z ⊕ (↥(S \ Z) ⊕ ↥(S \ Z))) Col V :=
    Matrix.of fun row col =>
      match row, col with
      | Sum.inl i, Sum.inl j => gV i.1 j
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr (Sum.inl i), Sum.inl j => xV i.1 * gV i.1 j - tV i.1 j
      | Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => -(aV i.1 j)
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => 0
      | Sum.inr (Sum.inr i), Sum.inl j => yV i.1 * gV i.1 j
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr i), Sum.inr (Sum.inr j) => -(bV i.1 j)
  let minorsOf (S Z : Finset I) : Finset V :=
    Finset.univ.image (fun r : Col → ↥Z ⊕ (↥(S \ Z) ⊕ ↥(S \ Z)) => ((MZ S Z).submatrix r id).det)
  let Zs (S : Finset I) : Finset (Finset I) := S.powerset.filter (fun Z => Z.card ≤ 8 * h)
  let F : Finset I → Finset V := fun S =>
    if S.card ≤ 34 * h then ∅
    else (Finset.univ : Finset (∀ Z : ↥(Zs S), ↥(minorsOf S Z.1))).image
      (fun f => ∏ Z : ↥(Zs S), (f Z).1)
  let branchH (S : Finset I) : Finset V :=
    F S ∪ (Finset.univ.filter (fun i : I => i ∉ S)).image zV
  let H : Finset V :=
    (Finset.univ : Finset (∀ S : Finset I, ↥(branchH S))).image
      (fun f => ∏ S : Finset I, (f S).1)
  refine ⟨F, H, ?_⟩
  intro K _ _ g t a b x y z code bounded hbg hba hbb fit ok support
  have hF_iff : ∀ S : Finset I, ok S ↔ ∀ p ∈ F S, MvPolynomial.aeval code p = 0 := by
    intro S
    by_cases hle : S.card ≤ 34 * h
    · simp [ok, F, hle]
    · have hgt : 34 * h < S.card := Nat.lt_of_not_le hle
      have hok_eq : ok S ↔ fit S := by simp [ok, hle]
      rw [hok_eq]
      dsimp only [F]
      rw [ite_eq_right hle]
      have hprod : (∃ Z : ↥(Zs S), ∀ p ∈ minorsOf S Z.1, (MvPolynomial.aeval code).toRingHom p = 0) ↔
          ∀ p ∈ (Finset.univ : Finset (∀ Z : ↥(Zs S), ↥(minorsOf S Z.1))).image
            (fun f => ∏ Z : ↥(Zs S), (f Z).1), MvPolynomial.aeval code p = 0 :=
        AffineTorsorAux.exists_forall_iff_prod (MvPolynomial.aeval code).toRingHom
          (fun Z : ↥(Zs S) => minorsOf S Z.1)
      rw [← hprod]
      -- Evaluate MZ S Z under code
      have hMZ_eval (Z : Finset I) (u : G → K) (v : A → K) (w : B → K) :
          ((MZ S Z).map (MvPolynomial.aeval code)).mulVec (Sum.elim u (Sum.elim v w)) = 0 ↔
          (∀ i ∈ Z, g.mulVec u i = 0) ∧
          (∀ i ∈ S \ Z, x i * g.mulVec u i = a.mulVec v i + t.mulVec u i ∧
                        y i * g.mulVec u i = b.mulVec w i) := by
        have hrow1 (i : ↥Z) :
            (((MZ S Z).map (MvPolynomial.aeval code)).mulVec (Sum.elim u (Sum.elim v w))) (Sum.inl i) =
              g.mulVec u i.1 := by
          dsimp only [Matrix.mulVec, dotProduct, Col]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [Matrix.map_apply, MZ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, gV,
            MvPolynomial.aeval_X, code, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
        have hrow2 (i : ↥(S \ Z)) :
            (((MZ S Z).map (MvPolynomial.aeval code)).mulVec (Sum.elim u (Sum.elim v w))) (Sum.inr (Sum.inl i)) =
              x i.1 * g.mulVec u i.1 - (a.mulVec v i.1 + t.mulVec u i.1) := by
          dsimp only [Matrix.mulVec, dotProduct, Col]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [Matrix.map_apply, MZ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, gV, tV, aV,
            xV, map_sub, map_mul, map_neg, map_zero, MvPolynomial.aeval_X, code, zero_mul,
            Finset.sum_const_zero, add_zero, sub_mul, neg_mul, Finset.sum_sub_distrib,
            Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
          ring
        have hrow3 (i : ↥(S \ Z)) :
            (((MZ S Z).map (MvPolynomial.aeval code)).mulVec (Sum.elim u (Sum.elim v w))) (Sum.inr (Sum.inr i)) =
              y i.1 * g.mulVec u i.1 - b.mulVec w i.1 := by
          dsimp only [Matrix.mulVec, dotProduct, Col]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          simp only [Matrix.map_apply, MZ, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, gV, bV, yV,
            map_mul, map_neg, map_zero, MvPolynomial.aeval_X, code, zero_mul, Finset.sum_const_zero,
            zero_add, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
          ring
        constructor
        · intro h0
          refine ⟨fun i hi => by have := congrFun h0 (Sum.inl ⟨i, hi⟩); rwa [hrow1] at this,
            fun i hi => ⟨sub_eq_zero.mp (by have := congrFun h0 (Sum.inr (Sum.inl ⟨i, hi⟩)); rwa [hrow2] at this),
                         sub_eq_zero.mp (by have := congrFun h0 (Sum.inr (Sum.inr ⟨i, hi⟩)); rwa [hrow3] at this)⟩⟩
        · rintro ⟨h1, h2⟩
          funext row
          rcases row with i | (i | i)
          · rw [hrow1]; exact h1 i.1 i.2
          · rw [hrow2, (h2 i.1 i.2).1, sub_self]; rfl
          · rw [hrow3, (h2 i.1 i.2).2, sub_self]; rfl
      have hmin_iff (Z : ↥(Zs S)) :
          (∀ p ∈ minorsOf S Z.1, (MvPolynomial.aeval code).toRingHom p = 0) ↔
            ∃ (u : G → K) (v : A → K) (w : B → K),
              (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
              (∀ i ∈ Z.1, g.mulVec u i = 0) ∧
              (∀ i ∈ S \ Z.1, x i * g.mulVec u i = a.mulVec v i + t.mulVec u i ∧
                              y i * g.mulVec u i = b.mulVec w i) := by
        have h1 : (∀ p ∈ minorsOf S Z.1, (MvPolynomial.aeval code).toRingHom p = 0) ↔
            ∀ r : Col → ↥Z.1 ⊕ (↥(S \ Z.1) ⊕ ↥(S \ Z.1)),
              (((MZ S Z.1).map (MvPolynomial.aeval code)).submatrix r id).det = 0 := by
          have hmap (r : Col → ↥Z.1 ⊕ (↥(S \ Z.1) ⊕ ↥(S \ Z.1))) :
              ((MZ S Z.1).map (MvPolynomial.aeval code)).submatrix r id =
                (MvPolynomial.aeval code).toRingHom.mapMatrix ((MZ S Z.1).submatrix r id) := by
            ext i j; rfl
          constructor
          · intro hall r
            have h0 := hall _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))
            rw [hmap r, ← RingHom.map_det]
            exact h0
          · intro hall p hp
            rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
            rw [RingHom.map_det, ← hmap r]
            exact hall r
        rw [h1, ← AffineTorsorAux.ker_nonempty_iff_minors_zero]
        constructor
        · rintro ⟨vec, hne, hker⟩
          let u : G → K := fun j => vec (Sum.inl j)
          let v : A → K := fun j => vec (Sum.inr (Sum.inl j))
          let w : B → K := fun j => vec (Sum.inr (Sum.inr j))
          have hvec : vec = Sum.elim u (Sum.elim v w) := by
            funext c; rcases c with j | (j | j) <;> rfl
          rw [hvec, hMZ_eval] at hker
          have hne3 : u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0 := by
            by_contra h0; push_neg at h0
            apply hne; rw [hvec, h0.1, h0.2.1, h0.2.2]
            funext c; rcases c with j | (j | j) <;> rfl
          exact ⟨u, v, w, hne3, hker.1, hker.2⟩
        · rintro ⟨u, v, w, hne3, h1', h2'⟩
          refine ⟨Sum.elim u (Sum.elim v w), ?_, (hMZ_eval Z.1 u v w).mpr ⟨h1', h2'⟩⟩
          intro h0
          rcases hne3 with hu | hv | hw
          · apply hu; funext j; exact congrFun h0 (Sum.inl j)
          · apply hv; funext j; exact congrFun h0 (Sum.inr (Sum.inl j))
          · apply hw; funext j; exact congrFun h0 (Sum.inr (Sum.inr j))
      constructor
      · rintro ⟨u, v, w, hu, hfit⟩
        let Z0 : Finset I := S.filter (fun i => g.mulVec u i = 0)
        have hZ0_sub : Z0 ⊆ S := Finset.filter_subset _ _
        have hZ0_card : Z0.card ≤ 8 * h :=
          le_trans (Finset.card_le_card fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) (hbg u hu)
        have hZ0_mem : Z0 ∈ Zs S :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hZ0_sub, hZ0_card⟩
        refine ⟨⟨Z0, hZ0_mem⟩, (hmin_iff ⟨Z0, hZ0_mem⟩).mpr ⟨u, v, w, Or.inl hu, ?_, ?_⟩⟩
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i hi
          rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiZ⟩
          have hne0 : g.mulVec u i ≠ 0 := fun h0 => hiZ (Finset.mem_filter.mpr ⟨hiS, h0⟩)
          exact hfit i hiS hne0
      · rintro ⟨⟨Z, hZ⟩, hmin⟩
        rcases (hmin_iff ⟨Z, hZ⟩).mp hmin with ⟨u, v, w, hne3, hZ0, hSZ⟩
        have hZsub : Z ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1
        have hZcard : Z.card ≤ 8 * h := (Finset.mem_filter.mp hZ).2
        have hSZcard : 26 * h < (S \ Z).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hZsub]; omega
        have hu : u ≠ 0 := by
          intro hu0
          subst hu0
          have hv0 : v = 0 := by
            by_contra hvne
            have hsub : S \ Z ⊆ Finset.univ.filter (fun i => a.mulVec v i = 0) := by
              intro i hi
              have h1 := (hSZ i hi).1
              simp only [Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩
            have hle1 := le_trans (Finset.card_le_card hsub) (hba v hvne)
            omega
          have hw0 : w = 0 := by
            by_contra hwne
            have hsub : S \ Z ⊆ Finset.univ.filter (fun i => b.mulVec w i = 0) := by
              intro i hi
              have h1 := (hSZ i hi).2
              simp only [Matrix.mulVec_zero, Pi.zero_apply, mul_zero] at h1
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.symm⟩
            have hle1 := le_trans (Finset.card_le_card hsub) (hbb w hwne)
            omega
          rcases hne3 with h1 | h2 | h3
          · exact h1 rfl
          · exact h2 hv0
          · exact h3 hw0
        refine ⟨u, v, w, hu, fun i hiS hgu => ?_⟩
        have hnotZ : i ∉ Z := fun hiZ => hgu (hZ0 i hiZ)
        exact hSZ i (Finset.mem_sdiff.mpr ⟨hiS, hnotZ⟩)
  have hok_mono : ∀ {T S : Finset I}, T ⊆ S → ok S → ok T := by
    intro T S hTS hS
    rcases hS with hcard | ⟨u, v, w, hu, hfit⟩
    · exact Or.inl (le_trans (Finset.card_le_card hTS) hcard)
    · exact Or.inr ⟨u, v, w, hu, fun i hiT => hfit i (hTS hiT)⟩
  have hsupp_iff : ok support ↔ ∃ S : Finset I, ok S ∧ ∀ i : I, i ∉ S → z i = 0 := by
    constructor
    · intro hok
      refine ⟨support, hok, fun i hi => ?_⟩
      by_contra hnz
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
    · rintro ⟨S, hokS, hz0⟩
      have hsub : support ⊆ S := by
        intro i hi
        by_contra hnot
        exact (Finset.mem_filter.mp hi).2 (hz0 i hnot)
      exact hok_mono hsub hokS
  have hH_iff : ok support ↔ ∀ p ∈ H, MvPolynomial.aeval code p = 0 := by
    rw [hsupp_iff]
    have hprodH : (∃ S : Finset I, ∀ p ∈ branchH S, MvPolynomial.aeval code p = 0) ↔
        ∀ p ∈ H, MvPolynomial.aeval code p = 0 :=
      AffineTorsorAux.exists_forall_iff_prod (MvPolynomial.aeval code).toRingHom branchH
    rw [← hprodH]
    refine exists_congr fun S => ?_
    dsimp only [branchH]
    rw [hF_iff S]
    constructor
    · rintro ⟨hFS, hz0⟩ p hp
      rcases Finset.mem_union.mp hp with hpF | hpz
      · exact hFS p hpF
      · rcases Finset.mem_image.mp hpz with ⟨i, hi, rfl⟩
        simpa [zV, code] using hz0 i (Finset.mem_filter.mp hi).2
    · intro hall
      refine ⟨fun p hp => hall p (Finset.mem_union_left _ hp), fun i hi => ?_⟩
      have h0 := hall (zV i) (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)))
      simpa [zV, code] using h0
  refine ⟨hF_iff, hsupp_iff, hH_iff, ?_⟩
  intro S _ hfit hgK htK haK hbK D hDsub hDind
  rcases hfit with ⟨u, v, w, hu, hSfit⟩
  have hex_j0 : ∃ j0 : G, u j0 ≠ 0 := by
    by_contra hno; exact hu (funext fun j => by by_contra hj; exact hno ⟨j, hj⟩)
  rcases hex_j0 with ⟨j0, hj0⟩
  let s : K := (u j0)⁻¹
  let u' : G → K := fun j => s * u j
  let v' : A → K := fun j => s * v j
  let w' : B → K := fun j => s * w j
  have hu'j0 : u' j0 = 1 := inv_mul_cancel₀ hj0
  have hs_ne : s ≠ 0 := inv_ne_zero hj0
  have hu'_ne : u' ≠ 0 := fun h0 => one_ne_zero (hu'j0 ▸ congrFun h0 j0)
  have hmul_scale_g (i : I) : g.mulVec u' i = s * g.mulVec u i := by
    simp only [Matrix.mulVec, dotProduct, u', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmul_scale_t (i : I) : t.mulVec u' i = s * t.mulVec u i := by
    simp only [Matrix.mulVec, dotProduct, u', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmul_scale_a (i : I) : a.mulVec v' i = s * a.mulVec v i := by
    simp only [Matrix.mulVec, dotProduct, v', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmul_scale_b (i : I) : b.mulVec w' i = s * b.mulVec w i := by
    simp only [Matrix.mulVec, dotProduct, w', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  let Z : Finset I := S.filter (fun i => g.mulVec u' i = 0)
  have hZcard : Z.card ≤ 8 * h :=
    le_trans (Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩) (hbg u' hu'_ne)
  let Gen : Finset K :=
    ((Finset.univ.erase j0).image u') ∪ (Finset.univ.image v') ∪ (Finset.univ.image w') ∪
    (Z.image x) ∪ (Z.image y)
  have hGen_card : Gen.card ≤ 61 * h - 1 := by
    have h1 : ((Finset.univ.erase j0).image u').card ≤ 7 * h - 1 := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    have h2 : (Finset.univ.image v').card ≤ 9 * h + e := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_univ, Fintype.card_fin]
    have h3 : (Finset.univ.image w').card ≤ 15 * h + e := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_univ, Fintype.card_fin]
    have h4 : (Z.image x).card ≤ 8 * h := le_trans Finset.card_image_le hZcard
    have h5 : (Z.image y).card ≤ 8 * h := le_trans Finset.card_image_le hZcard
    have hu1 := Finset.card_union_le (((Finset.univ.erase j0).image u') ∪ (Finset.univ.image v') ∪ (Finset.univ.image w') ∪ (Z.image x)) (Z.image y)
    have hu2 := Finset.card_union_le (((Finset.univ.erase j0).image u') ∪ (Finset.univ.image v') ∪ (Finset.univ.image w')) (Z.image x)
    have hu3 := Finset.card_union_le (((Finset.univ.erase j0).image u') ∪ (Finset.univ.image v')) (Finset.univ.image w')
    have hu4 := Finset.card_union_le ((Finset.univ.erase j0).image u') (Finset.univ.image v')
    dsimp only [Gen]
    omega
  let R0 : Subalgebra k K := Algebra.adjoin k (Gen : Set K)
  have hu'_mem (j : G) : u' j ∈ R0 := by
    by_cases hj : j = j0
    · rw [hj, hu'j0]; exact R0.one_mem
    · refine Algebra.subset_adjoin ?_
      simp only [Gen, Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)))))
  have hv'_mem (j : A) : v' j ∈ R0 := by
    refine Algebra.subset_adjoin ?_
    simp only [Gen, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
  have hw'_mem (j : B) : w' j ∈ R0 := by
    refine Algebra.subset_adjoin ?_
    simp only [Gen, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
  have hg_mem (i : I) : g.mulVec u' i ∈ R0 := by
    change ∑ j, g i j * u' j ∈ R0
    refine R0.sum_mem fun j _ => ?_
    rcases hgK i j with ⟨c, hc⟩
    rw [← hc]
    exact R0.mul_mem (R0.algebraMap_mem c) (hu'_mem j)
  have ht_mem (i : I) : t.mulVec u' i ∈ R0 := by
    change ∑ j, t i j * u' j ∈ R0
    refine R0.sum_mem fun j _ => ?_
    rcases htK i j with ⟨c, hc⟩
    rw [← hc]
    exact R0.mul_mem (R0.algebraMap_mem c) (hu'_mem j)
  have ha_mem (i : I) : a.mulVec v' i ∈ R0 := by
    change ∑ j, a i j * v' j ∈ R0
    refine R0.sum_mem fun j _ => ?_
    rcases haK i j with ⟨c, hc⟩
    rw [← hc]
    exact R0.mul_mem (R0.algebraMap_mem c) (hv'_mem j)
  have hb_mem (i : I) : b.mulVec w' i ∈ R0 := by
    change ∑ j, b i j * w' j ∈ R0
    refine R0.sum_mem fun j _ => ?_
    rcases hbK i j with ⟨c, hc⟩
    rw [← hc]
    exact R0.mul_mem (R0.algebraMap_mem c) (hw'_mem j)
  let Q : K := ∏ i ∈ S \ Z, g.mulVec u' i
  have hQ_mem : Q ∈ R0 := R0.prod_mem fun i _ => hg_mem i
  have hQ_ne : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiZ⟩
    exact fun h0 => hiZ (Finset.mem_filter.mpr ⟨hiS, h0⟩)
  let R1 : Subalgebra k K := Algebra.adjoin k ((Gen : Set K) ∪ {Q⁻¹})
  have hR0_le : R0 ≤ R1 := Algebra.adjoin_mono Set.subset_union_left
  have hQinv_mem : Q⁻¹ ∈ R1 := Algebra.subset_adjoin (Set.mem_union_right _ rfl)
  have hinv_mem (i : I) (hi : i ∈ S \ Z) : (g.mulVec u' i)⁻¹ ∈ R1 := by
    have hsplit : Q = g.mulVec u' i * ∏ j ∈ (S \ Z).erase i, g.mulVec u' j :=
      (Finset.mul_prod_erase (S \ Z) (fun j => g.mulVec u' j) hi).symm
    have hgi_ne : g.mulVec u' i ≠ 0 := by
      rcases Finset.mem_sdiff.mp hi with ⟨hiS, hiZ⟩
      exact fun h0 => hiZ (Finset.mem_filter.mpr ⟨hiS, h0⟩)
    have heq : (g.mulVec u' i)⁻¹ = Q⁻¹ * ∏ j ∈ (S \ Z).erase i, g.mulVec u' j := by
      rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by
        intro h0; apply hQ_ne; rw [hsplit, h0, mul_zero]), mul_one]
    rw [heq]
    exact R1.mul_mem hQinv_mem (hR0_le (R0.prod_mem fun j _ => hg_mem j))
  have hD_mem (d : ↥D) : Sum.elim x y d.1 ∈ R1 := by
    have hdS := hDsub d.1 d.2
    rcases d with ⟨i | i, hd⟩
    · dsimp only [Sum.elim_inl] at hdS ⊢
      by_cases hiZ : i ∈ Z
      · refine Algebra.subset_adjoin (Set.mem_union_left _ ?_)
        simp only [Gen, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hiZ))
      · have hiSZ : i ∈ S \ Z := Finset.mem_sdiff.mpr ⟨hdS, hiZ⟩
        have hgi' : g.mulVec u' i ≠ 0 := fun h0 => hiZ (Finset.mem_filter.mpr ⟨hdS, h0⟩)
        have hgi : g.mulVec u i ≠ 0 := fun h0 => hgi' (by rw [hmul_scale_g, h0, mul_zero])
        have h1 := (hSfit i hdS hgi).1
        have h2 : x i * g.mulVec u' i = a.mulVec v' i + t.mulVec u' i := by
          rw [hmul_scale_g, hmul_scale_a, hmul_scale_t]; linear_combination s * h1
        have hx_eq : x i = (a.mulVec v' i + t.mulVec u' i) * (g.mulVec u' i)⁻¹ := by
          rw [← h2, mul_assoc, mul_inv_cancel₀ hgi', mul_one]
        rw [hx_eq]
        exact R1.mul_mem (hR0_le (R0.add_mem (ha_mem i) (ht_mem i))) (hinv_mem i hiSZ)
    · dsimp only [Sum.elim_inr] at hdS ⊢
      by_cases hiZ : i ∈ Z
      · refine Algebra.subset_adjoin (Set.mem_union_left _ ?_)
        simp only [Gen, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        exact Or.inr (Finset.mem_image_of_mem _ hiZ)
      · have hiSZ : i ∈ S \ Z := Finset.mem_sdiff.mpr ⟨hdS, hiZ⟩
        have hgi' : g.mulVec u' i ≠ 0 := fun h0 => hiZ (Finset.mem_filter.mpr ⟨hdS, h0⟩)
        have hgi : g.mulVec u i ≠ 0 := fun h0 => hgi' (by rw [hmul_scale_g, h0, mul_zero])
        have h1 := (hSfit i hdS hgi).2
        have h2 : y i * g.mulVec u' i = b.mulVec w' i := by
          rw [hmul_scale_g, hmul_scale_b]; linear_combination s * h1
        have hy_eq : y i = b.mulVec w' i * (g.mulVec u' i)⁻¹ := by
          rw [← h2, mul_assoc, mul_inv_cancel₀ hgi', mul_one]
        rw [hy_eq]
        exact R1.mul_mem (hR0_le (hb_mem i)) (hinv_mem i hiSZ)
  have hle_gen := AffineTorsorAux.card_le_of_mem_adjoin_inv Gen Q hQ_mem hQ_ne
    (fun d : ↥D => Sum.elim x y d.1) hDind hD_mem
  rw [Fintype.card_coe] at hle_gen
  exact le_trans hle_gen hGen_card
