import Mathlib

theorem Conjectures.LanglandsBridges.FixedBundleCompletePencil : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] (n g u N : ℕ),
      1 ≤ n → g < u →
      let I := Fin (n + 2)
      let S := Fin u → k
      let V := Fin N → k
      ∀ (L : S →ₗ[k] V →ₗ[k] (Fin g → k))
        (A : MvPolynomial (Fin u) k) (D : MvPolynomial (Fin u ⊕ Fin N) k)
        (E : S → I → V) (a : S → V → I → k),
        (∀ s, s ≠ 0 → Function.Surjective (L s)) →
        (∃ s : S, s ≠ 0 ∧ MvPolynomial.eval s A ≠ 0) →
        (∀ s : S, s ≠ 0 → MvPolynomial.eval s A ≠ 0 →
          (∀ c : I → k, ((∑ i, c i • E s i) = 0 ↔ ∀ i j, c i = c j)) ∧
          (∀ i, L s (E s i) = 0) ∧
          ∀ v : V, L s v = 0 →
            (∑ i, a s v i • E s i) = v ∧
            (MvPolynomial.eval (Sum.elim s v) D ≠ 0 ↔ Function.Injective (a s v))) →
        let good := fun s v => s ≠ 0 ∧ MvPolynomial.eval s A ≠ 0 ∧ L s v = 0 ∧
          MvPolynomial.eval (Sum.elim s v) D ≠ 0
        ∃ P : MvPolynomial (Fin N) k, P ≠ 0 ∧
          ∀ v, MvPolynomial.eval v P ≠ 0 →
            (∃ s, good s v) ∧
            ∀ s, good s v →
              let r := fun (c : k) (i : I) => a s v i + c
              (∃ c, ∀ i, r c i ≠ 0) ∧
              ∀ c, (∀ i, r c i ≠ 0) →
                let p := fun i => -(r c i)⁻¹
                let miss := fun t : k => ∃ i, ∀ x y : k, x = r c i * y → t * x + y = 0
                let den := fun t : k => ∏ i, (t - p i)
                let ext := fun t : k => ∑ i, (r c i / (1 + t * r c i)) • E s i
                Function.Injective p ∧ (∀ t, (miss t ↔ t ∈ Set.range p)) ∧
                ∃ b : Fin (n+1) → V, LinearIndependent k b ∧
                  Submodule.span k (Set.range b) = Submodule.span k (Set.range (E s)) ∧
                  let f := fun x y : k => ∑ i : Fin (n+1),
                    (x ^ (n - i.val) * y ^ i.val) • b i
                  (∀ t, ¬ miss t → f 1 t = den t • ext t) ∧
                  (∀ i, f 1 (p i) = (∏ j ∈ Finset.univ.erase i, (p i - p j)) • E s i) ∧
                  f 0 1 = ∑ i, p i • E s i ∧
                  (∀ x y : k, (x,y) ≠ (0,0) → f x y ≠ 0) ∧
                  ∀ x y z w : k, (x,y) ≠ (0,0) → (z,w) ≠ (0,0) →
                    ((∃ d : k, d ≠ 0 ∧ f x y = d • f z w) ↔ x*w = y*z)) := by
  classical
  intro k _ _ n g u N hn hgu I S V L A D E a hLsurj hex_s0 hgood_ax good
  -- Helper: algebraically closed field is infinite, so nonzero univariate polynomials have non-roots
  have hpoly_nonroot : ∀ P : Polynomial k, P ≠ 0 → ∃ t : k, P.eval t ≠ 0 := by
    intro P hP
    have hinf : (Set.univ \ (P.roots.toFinset : Set k)).Infinite :=
      Set.infinite_univ.sdiff (Finset.finite_toSet _)
    obtain ⟨t, _, ht⟩ := hinf.nonempty
    refine ⟨t, fun h0 => ht ?_⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP).mpr h0
  -- Helper: matrix surjectivity yields an invertible square submatrix
  have hminor_surj : ∀ {d m : ℕ} (M : Matrix (Fin d) (Fin m) k),
      Function.Surjective M.mulVec →
      ∃ col : Fin d → Fin m, Function.Injective col ∧ (M.submatrix id col).det ≠ 0 := by
    intro d m M hMs
    let colV : Fin m → (Fin d → k) := fun j i => M i j
    have hspan_univ : Submodule.span k (colV '' (Finset.univ : Finset (Fin m))) = ⊤ := by
      rw [eq_top_iff]
      intro w _
      obtain ⟨v, hv⟩ := hMs w
      have hw : w = ∑ j : Fin m, v j • colV j := by
        funext i
        rw [Finset.sum_apply, ← hv]
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, colV]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hw]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ (v j) (Submodule.subset_span ⟨j, Finset.mem_univ j, rfl⟩)
    let goodS : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun T => Submodule.span k (colV '' (T : Set (Fin m))) = ⊤)
    have hgood_ne : goodS.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspan_univ⟩⟩
    obtain ⟨T, hTgood, hTmin⟩ := goodS.exists_min_image Finset.card hgood_ne
    have hTspan : Submodule.span k (colV '' (T : Set (Fin m))) = ⊤ := (Finset.mem_filter.mp hTgood).2
    have hTind : LinearIndependent k (fun j : ↥T => colV j.val) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      by_contra hne
      push Not at hne
      rcases hne with ⟨j0, hj0⟩
      have hcol_j0 : colV j0.val ∈ Submodule.span k (colV '' ((T.erase j0.val : Finset (Fin m)) : Set (Fin m))) := by
        have hsum : c j0 • colV j0.val + ∑ j ∈ Finset.univ.erase j0, c j • colV j.val = 0 := by
          rwa [Finset.add_sum_erase Finset.univ (fun j : ↥T => c j • colV j.val) (Finset.mem_univ j0)]
        have heq : colV j0.val = ∑ j ∈ Finset.univ.erase j0, (-(c j0)⁻¹ * c j) • colV j.val := by
          have h1 : c j0 • colV j0.val = -(∑ j ∈ Finset.univ.erase j0, c j • colV j.val) :=
            eq_neg_of_add_eq_zero_left hsum
          have h2 := congrArg (fun v : Fin d → k => (c j0)⁻¹ • v) h1
          rw [smul_smul, inv_mul_cancel₀ hj0, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
          rw [h2]
          refine Finset.sum_congr rfl fun j _ => by rw [smul_smul, ← neg_smul, neg_mul]
        rw [heq]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        apply Submodule.subset_span
        refine ⟨j.val, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_erase]
        exact ⟨fun hEq => (Finset.mem_erase.mp hj).1 (Subtype.ext hEq), j.property⟩
      have herase_top : Submodule.span k (colV '' ((T.erase j0.val : Finset (Fin m)) : Set (Fin m))) = ⊤ := by
        rw [eq_top_iff, ← hTspan, Submodule.span_le]
        rintro _ ⟨j, hjT, rfl⟩
        by_cases hjj : j = j0.val
        · subst hjj; exact hcol_j0
        · exact Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hjj, hjT⟩), rfl⟩
      have hle := hTmin (T.erase j0.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, herase_top⟩)
      have hlt : (T.erase j0.val).card < T.card := Finset.card_erase_lt_of_mem j0.property
      omega
    have hspan_range : Submodule.span k (Set.range (fun j : ↥T => colV j.val)) = ⊤ := by
      have hEq : Set.range (fun j : ↥T => colV j.val) = colV '' (T : Set (Fin m)) := by ext x; simp
      rw [hEq, hTspan]
    let bas := Module.Basis.mk hTind (by rw [hspan_range])
    have hcard : T.card = d := by
      have h1 := Module.finrank_eq_card_basis bas
      rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
      exact h1.symm
    let eqv : Fin d ≃ ↥T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let col : Fin d → Fin m := fun j => (eqv j).val
    refine ⟨col, fun j1 j2 hEq => eqv.injective (Subtype.ext hEq), ?_⟩
    intro hdet0
    have hnot_inj : ¬ Function.Injective (M.submatrix id col).mulVec := by
      intro hinj
      have hbij : Function.Bijective (Matrix.toLin' (M.submatrix id col)) :=
        ⟨hinj, LinearMap.surjective_of_injective hinj⟩
      let eL := LinearEquiv.ofBijective _ hbij
      have hmul : (M.submatrix id col) * LinearMap.toMatrix' eL.symm.toLinearMap = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
        apply LinearMap.ext; intro v; exact eL.apply_symm_apply v
      have h1 := congrArg Matrix.det hmul
      rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1
      exact zero_ne_one h1
    apply hnot_inj
    intro u1 u2 hu
    have hsub : (M.submatrix id col).mulVec (u1 - u2) = 0 := by rw [Matrix.mulVec_sub, hu, sub_self]
    have hlin : (∑ j : ↥T, (u1 (eqv.symm j) - u2 (eqv.symm j)) • colV j.val) = 0 := by
      funext i
      rw [Finset.sum_apply, Pi.zero_apply]
      have hi := congrFun hsub i
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.sub_apply,
        Pi.zero_apply] at hi
      rw [← hi]
      rw [← Fintype.sum_equiv eqv (fun l => (u1 l - u2 l) * M i (col l))
        (fun j => ((u1 (eqv.symm j) - u2 (eqv.symm j)) • colV j.val) i)
        (fun l => by simp only [Equiv.symm_apply_apply]; rfl)]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hall0 := Fintype.linearIndependent_iff.mp hTind _ hlin
    funext l
    have hl := hall0 (eqv l)
    rw [eqv.symm_apply_apply] at hl
    exact sub_eq_zero.mp hl
  -- Helper: every matrix of rank r has an invertible r × r submatrix
  have hminor_rank : ∀ {d m : ℕ} (M : Matrix (Fin d) (Fin m) k),
      let r := Module.finrank k (LinearMap.range (Matrix.toLin' M))
      ∃ (row : Fin r → Fin d) (col : Fin r → Fin m),
        Function.Injective row ∧ Function.Injective col ∧ (M.submatrix row col).det ≠ 0 := by
    intro d m M r
    -- Pick a minimal set of rows whose restrictions span the row space (or apply hminor_surj to a basis of range)
    let R := LinearMap.range (Matrix.toLin' M)
    have hr : Module.finrank k ↥R = r := rfl
    let goodR : Finset (Finset (Fin d)) :=
      Finset.univ.filter (fun T => ∀ w ∈ R, (∀ i ∈ T, w i = 0) → w = 0)
    have hgoodR_ne : goodR.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun w _ hw => funext fun i => hw i (Finset.mem_univ i)⟩⟩
    obtain ⟨TR, hTRgood, hTRmin⟩ := goodR.exists_min_image Finset.card hgoodR_ne
    have hTR_inj : Function.Injective (fun w : ↥R => fun i : ↥TR => w.val i.val) := by
      intro w1 w2 hEq
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply (Finset.mem_filter.mp hTRgood).2 (w1.val - w2.val) (R.sub_mem w1.2 w2.2)
      intro i hi
      exact sub_eq_zero.mpr (congrFun hEq ⟨i, hi⟩)
    let restR : ↥R →ₗ[k] (↥TR → k) :=
      { toFun := fun w i => w.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrest_surj : Function.Surjective restR := by
      -- Minimal TR implies restR is surjective (otherwise some coordinate in TR is a linear combination of the others on R)
      by_contra hns
      -- Since range restR ≠ ⊤, there is a nonzero dual functional φ : (↥TR → k) →ₗ[k] k vanishing on range restR
      have hex_phi : ∃ φ : (↥TR → k) →ₗ[k] k, φ ≠ 0 ∧ ∀ w : ↥R, φ (restR w) = 0 := by
        have hne : LinearMap.range restR ≠ ⊤ := fun htop => hns (LinearMap.range_eq_top.mp htop)
        obtain ⟨x0, hx0⟩ : ∃ x0 : ↥TR → k, x0 ∉ LinearMap.range restR := by
          by_contra hall; push Not at hall
          apply hne; rw [eq_top_iff]; intro x _; exact hall x
        let qmap := (LinearMap.range restR).mkQ
        have hqx0 : qmap x0 ≠ 0 := by
          intro h0
          exact hx0 ((Submodule.Quotient.mk_eq_zero _).mp h0)
        let Bq := Module.Basis.ofVectorSpace k ((↥TR → k) ⧸ LinearMap.range restR)
        have hex_idx : ∃ idx, Bq.repr (qmap x0) idx ≠ 0 := by
          by_contra hall; push Not at hall
          apply hqx0
          apply Bq.repr.injective
          ext idx; simp [hall idx]
        obtain ⟨idx, hidx⟩ := hex_idx
        refine ⟨(Bq.coord idx).comp qmap, ?_, ?_⟩
        · intro h0
          have hv := LinearMap.congr_fun h0 x0
          simp only [LinearMap.comp_apply, LinearMap.zero_apply, Module.Basis.coord_apply] at hv
          exact hidx hv
        · intro w
          have h0 : qmap (restR w) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨w, rfl⟩
          simp only [LinearMap.comp_apply, h0, map_zero]
      obtain ⟨φ, hφne, hφvan⟩ := hex_phi
      have hex_i0 : ∃ i0 : ↥TR, φ (Pi.single i0 1) ≠ 0 := by
        by_contra hall; push Not at hall
        apply hφne; apply LinearMap.ext; intro x
        have hx : x = ∑ i : ↥TR, x i • Pi.single i (1 : k) := by
          funext j; rw [Finset.sum_apply]; simp [Pi.single_apply]
        rw [hx, map_sum, LinearMap.zero_apply]
        exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hall i, smul_zero]
      obtain ⟨i0, hi0⟩ := hex_i0
      have herase_good : TR.erase i0.val ∈ goodR := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw hzero => ?_⟩
        apply (Finset.mem_filter.mp hTRgood).2 w hw
        intro j hj
        by_cases hji : j = i0.val
        · subst hji
          have h0 := hφvan ⟨w, hw⟩
          have hrw : restR ⟨w, hw⟩ = ∑ t : ↥TR, w t.val • Pi.single t (1 : k) := by
            funext t; rw [Finset.sum_apply]; simp [restR, Pi.single_apply]
          rw [hrw, map_sum] at h0
          rw [Finset.sum_eq_single i0] at h0
          · rw [map_smul, smul_eq_mul] at h0
            exact (mul_eq_zero.mp h0).resolve_right hi0
          · intro t _ ht
            have htmem : t.val ∈ TR.erase i0.val :=
              Finset.mem_erase.mpr ⟨fun h => ht (Subtype.ext h), t.property⟩
            rw [hzero t.val htmem, zero_smul, map_zero]
          · intro hnot; exact absurd (Finset.mem_univ i0) hnot
        · exact hzero j (Finset.mem_erase.mpr ⟨hji, hj⟩)
      have hle := hTRmin (TR.erase i0.val) herase_good
      have hlt' : (TR.erase i0.val).card < TR.card := Finset.card_erase_lt_of_mem i0.property
      omega
    have hcardTR : TR.card = r := by
      have hbij : Function.Bijective restR := ⟨hTR_inj, hrest_surj⟩
      let eTR := LinearEquiv.ofBijective restR hbij
      have h1 := LinearEquiv.finrank_eq eTR
      rw [hr, Module.finrank_pi, Fintype.card_coe] at h1
      exact h1.symm
    let eqvR : Fin r ≃ ↥TR := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardTR])).symm
    let row : Fin r → Fin d := fun a => (eqvR a).val
    have hrow_inj : Function.Injective row := fun a1 a2 hEq => eqvR.injective (Subtype.ext hEq)
    have hsub_surj : Function.Surjective (M.submatrix row id).mulVec := by
      intro y
      obtain ⟨⟨w, hw⟩, hwy⟩ := hrest_surj (fun t : ↥TR => y (eqvR.symm t))
      obtain ⟨v, hv⟩ := hw
      refine ⟨v, ?_⟩
      funext a
      have ha := congrFun hwy (eqvR a)
      rw [eqvR.symm_apply_apply] at ha
      rw [← ha]
      change ((M.submatrix row id).mulVec v) a = w (eqvR a).val
      rw [← hv]
      rfl
    obtain ⟨col, hcol_inj, hdet⟩ := hminor_surj (M.submatrix row id) hsub_surj
    refine ⟨row, col, hrow_inj, hcol_inj, ?_⟩
    simpa [Matrix.submatrix_submatrix] using hdet
  -- Step 1: Matrix M(v) for s ↦ L s v and polynomial matrix Mpoly over MvPolynomial (Fin N) k
  let M : V → Matrix (Fin g) (Fin u) k := fun v => Matrix.of fun i j => L (Pi.single j 1) v i
  have hM_mulVec : ∀ (v : V) (s : S), (M v).mulVec s = L s v := by
    intro v s
    have hs : s = ∑ j : Fin u, s j • Pi.single j (1 : k) := by
      funext l; rw [Finset.sum_apply]; simp [Pi.single_apply]
    conv_rhs => rw [hs, map_sum, LinearMap.sum_apply]
    funext i
    rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, map_smul, LinearMap.smul_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hM_smul : ∀ (c : k) (v : V), M (c • v) = c • M v := by
    intro c v; ext i j; simp [M]
  let Mpoly : Matrix (Fin g) (Fin u) (MvPolynomial (Fin N) k) :=
    Matrix.of fun i j => ∑ m : Fin N, MvPolynomial.C (L (Pi.single j 1) (Pi.single m 1) i) * MvPolynomial.X m
  have hMpoly_eval : ∀ v : V, Mpoly.map (MvPolynomial.eval v) = M v := by
    intro v
    ext i j
    simp only [Matrix.map_apply, Mpoly, Matrix.of_apply, map_sum, map_mul,
      MvPolynomial.eval_C, MvPolynomial.eval_X, M]
    have hv : v = ∑ m : Fin N, v m • Pi.single m (1 : k) := by
      funext l; rw [Finset.sum_apply]; simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  -- Pick v_max maximizing rank(M v) over all v : V
  let rk : V → ℕ := fun v => Module.finrank k (LinearMap.range (Matrix.toLin' (M v)))
  have hrk_le : ∀ v : V, rk v ≤ g := fun v => by
    have h1 := Submodule.finrank_le (LinearMap.range (Matrix.toLin' (M v)))
    simpa [Module.finrank_fin_fun] using h1
  let rkSet : Finset ℕ := (Finset.range (g + 1)).filter (fun r => ∃ v : V, rk v = r)
  have hrkSet_ne : rkSet.Nonempty := ⟨rk 0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le 0)), ⟨0, rfl⟩⟩⟩
  let r : ℕ := rkSet.max' hrkSet_ne
  have hr_mem : r ∈ rkSet := Finset.max'_mem rkSet hrkSet_ne
  have hr_le_g : r ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  obtain ⟨v_max, hv_max_rk⟩ := (Finset.mem_filter.mp hr_mem).2
  have hrk_all_le : ∀ v : V, rk v ≤ r := fun v =>
    Finset.le_max' rkSet (rk v) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hrk_le v)), ⟨v, rfl⟩⟩)
  -- Pick r × r invertible submatrix of M v_max
  obtain ⟨row0, col0, hrow0_inj, hcol0_inj, hdet0_max⟩ := hminor_rank (M v_max)
  let e_rk : Fin r ≃ Fin (Module.finrank k (LinearMap.range (Matrix.toLin' (M v_max)))) :=
    finCongr hv_max_rk.symm
  let row : Fin r → Fin g := row0 ∘ e_rk
  let col : Fin r → Fin u := col0 ∘ e_rk
  have hrow_inj : Function.Injective row := hrow0_inj.comp e_rk.injective
  have hcol_inj : Function.Injective col := hcol0_inj.comp e_rk.injective
  have hdet_max : ((M v_max).submatrix row col).det ≠ 0 := by
    have h1 : (M v_max).submatrix row col =
        ((M v_max).submatrix row0 col0).reindex e_rk.symm e_rk.symm := by
      ext a b; rfl
    rw [h1, Matrix.det_reindex_self]
    exact hdet0_max
  let Bpoly : Matrix (Fin r) (Fin r) (MvPolynomial (Fin N) k) := Mpoly.submatrix row col
  let Δ : MvPolynomial (Fin N) k := Bpoly.det
  have hΔ_eval : ∀ v : V, MvPolynomial.eval v Δ = ((M v).submatrix row col).det := by
    intro v
    dsimp only [Δ, Bpoly]
    rw [RingHom.map_det (MvPolynomial.eval v)]
    congr 1
    ext a b
    have h1 := congrFun (congrFun (hMpoly_eval v) (row a)) (col b)
    simpa using h1
  have hΔ_max : MvPolynomial.eval v_max Δ ≠ 0 := by rw [hΔ_eval]; exact hdet_max
  have hΔ_smul : ∀ (c : k) (v : V), MvPolynomial.eval (c • v) Δ = c ^ r * MvPolynomial.eval v Δ := by
    intro c v
    rw [hΔ_eval, hΔ_eval, hM_smul]
    have hsub : (c • M v).submatrix row col = c • (M v).submatrix row col := rfl
    rw [hsub, Matrix.det_smul, Fintype.card_fin]
  -- Define polynomial Cramer kernel vectors σ j0 for each j0 ∉ Set.range col
  let freeCols : Finset (Fin u) := Finset.univ.filter (fun j => j ∉ Set.range col)
  have hfree_ne : freeCols.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsurj : Function.Surjective col := by
      intro j
      by_contra hnot
      have hj : j ∈ freeCols := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot⟩
      rw [hemp] at hj
      exact Finset.notMem_empty j hj
    have hcard : u ≤ r := by
      have h1 := Fintype.card_le_of_surjective col hsurj
      simpa using h1
    omega
  let σ : Fin u → Fin u → MvPolynomial (Fin N) k := fun j0 j =>
    if j = j0 then Δ
    else if h : ∃ l : Fin r, col l = j then
      -(Bpoly.adjugate.mulVec (fun a => Mpoly (row a) j0)) h.choose
    else 0
  -- Whenever eval v Δ ≠ 0, each eval v (σ j0) is in ker (L · v) and they span ker (L · v)!
  have hσ_ker : ∀ (v : V) (j0 : Fin u), j0 ∈ freeCols → MvPolynomial.eval v Δ ≠ 0 →
      L (fun j => MvPolynomial.eval v (σ j0 j)) v = 0 := by
    intro v j0 hj0 hΔv
    have hj0_not : j0 ∉ Set.range col := (Finset.mem_filter.mp hj0).2
    rw [← hM_mulVec]
    let Bv : Matrix (Fin r) (Fin r) k := (M v).submatrix row col
    have hBv_det : Bv.det ≠ 0 := by rwa [hΔ_eval] at hΔv
    let s0 : S := fun j => MvPolynomial.eval v (σ j0 j)
    have hs0_j0 : s0 j0 = Bv.det := by
      dsimp only [s0, σ]; rw [if_pos rfl, hΔ_eval]
    have hs0_col : ∀ l : Fin r, s0 (col l) = -(Bv.adjugate.mulVec (fun a => M v (row a) j0)) l := by
      intro l
      have hne : col l ≠ j0 := fun hEq => hj0_not ⟨l, hEq⟩
      have hex : ∃ l' : Fin r, col l' = col l := ⟨l, rfl⟩
      have hch : hex.choose = l := hcol_inj hex.choose_spec
      dsimp only [s0, σ]
      rw [if_neg hne, dif_pos hex, hch, map_neg]
      congr 1
      have hBv_map : Bpoly.map (MvPolynomial.eval v) = Bv := by
        ext a b; simpa [Bpoly, Bv] using congrFun (congrFun (hMpoly_eval v) (row a)) (col b)
      have hadj : Bpoly.adjugate.map (MvPolynomial.eval v) = Bv.adjugate := by
        rw [← hBv_map]
        exact RingHom.map_adjugate (MvPolynomial.eval v) Bpoly
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := congrFun (congrFun hadj l) a
      have h2 := congrFun (congrFun (hMpoly_eval v) (row a)) j0
      simpa using congrArg₂ (· * ·) h1 h2
    have hs0_other : ∀ j : Fin u, j ≠ j0 → j ∉ Set.range col → s0 j = 0 := by
      intro j hne hnot
      have hnot' : ¬ ∃ l : Fin r, col l = j := hnot
      dsimp only [s0, σ]
      rw [if_neg hne, dif_neg hnot', map_zero]
    -- First show ((M v).mulVec s0) (row a) = 0 for all a : Fin r
    have hrow_zero : ∀ a : Fin r, ((M v).mulVec s0) (row a) = 0 := by
      intro a
      have hsum : ((M v).mulVec s0) (row a) =
          M v (row a) j0 * s0 j0 + ∑ l : Fin r, M v (row a) (col l) * s0 (col l) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase Finset.univ (fun j => M v (row a) j * s0 j) (Finset.mem_univ j0)]
        congr 1
        have hcol_img : Finset.univ.image col ⊆ Finset.univ.erase j0 := by
          intro j hj
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_erase.mpr ⟨fun hEq => hj0_not ⟨l, hEq⟩, Finset.mem_univ _⟩
        rw [← Finset.sum_subset hcol_img]
        · rw [Finset.sum_image (fun l1 _ l2 _ hEq => hcol_inj hEq)]
        · intro j hj hnot
          have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hnotr : j ∉ Set.range col := by
            rintro ⟨l, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)
          rw [hs0_other j hne hnotr, mul_zero]
      rw [hsum, hs0_j0]
      have h2 : (∑ l : Fin r, M v (row a) (col l) * s0 (col l)) =
          -((Bv * Bv.adjugate).mulVec (fun b => M v (row b) j0)) a := by
        rw [← Matrix.mulVec_mulVec]
        change (∑ l : Fin r, Bv a l * s0 (col l)) =
          -(∑ l : Fin r, Bv a l * (Bv.adjugate.mulVec (fun b => M v (row b) j0)) l)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hs0_col l, mul_neg]
      rw [h2, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      ring
    -- Since Bv is invertible and rank(M v) ≤ r, the r rows span all rows of M v!
    -- Equivalently: any w ∈ range(M v) vanishing at all row a must be 0!
    have hrange_inj : ∀ w ∈ LinearMap.range (Matrix.toLin' (M v)),
        (∀ a : Fin r, w (row a) = 0) → w = 0 := by
      let rest : ↥(LinearMap.range (Matrix.toLin' (M v))) →ₗ[k] (Fin r → k) :=
        { toFun := fun w a => w.val (row a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hrest_surj : Function.Surjective rest := by
        intro y
        let z := Bv⁻¹.mulVec y
        let x : Fin u → k := ∑ l : Fin r, z l • Pi.single (col l) (1 : k)
        refine ⟨⟨(M v).mulVec x, ⟨x, rfl⟩⟩, ?_⟩
        funext a
        have hMx : ((M v).mulVec x) (row a) = (Bv.mulVec z) a := by
          simp only [Matrix.mulVec, dotProduct, x, Finset.sum_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.mul_sum, Bv,
            Matrix.submatrix_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single (col l)]
          · simp
          · intro j _ hj; simp [hj]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        change ((M v).mulVec x) (row a) = y a
        rw [hMx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bv (isUnit_iff_ne_zero.mpr hBv_det),
          Matrix.one_mulVec]
      have hfin_le : Module.finrank k ↥(LinearMap.range (Matrix.toLin' (M v))) ≤ r := hrk_all_le v
      have hker0 : LinearMap.ker rest = ⊥ := by
        have hrk_null := LinearMap.finrank_range_add_finrank_ker rest
        rw [LinearMap.range_eq_top.mpr hrest_surj, finrank_top, Module.finrank_fin_fun] at hrk_null
        have hk0 : Module.finrank k (LinearMap.ker rest) = 0 := by omega
        exact Submodule.finrank_eq_zero.mp hk0
      intro w hw hzero
      have hmem : (⟨w, hw⟩ : ↥(LinearMap.range (Matrix.toLin' (M v)))) ∈ LinearMap.ker rest := by
        rw [LinearMap.mem_ker]; funext a; exact hzero a
      rw [hker0, Submodule.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    exact hrange_inj ((M v).mulVec s0) ⟨s0, rfl⟩ hrow_zero
  -- Whenever eval v Δ ≠ 0, any s ∈ ker (L · v) is a linear combination of eval v (σ j0)
  have hσ_span : ∀ (v : V) (s : S), MvPolynomial.eval v Δ ≠ 0 → L s v = 0 →
      s = ∑ j0 ∈ freeCols, (s j0 * (MvPolynomial.eval v Δ)⁻¹) • (fun j => MvPolynomial.eval v (σ j0 j)) := by
    intro v s hΔv hLsv
    let s' : S := ∑ j0 ∈ freeCols, (s j0 * (MvPolynomial.eval v Δ)⁻¹) • (fun j => MvPolynomial.eval v (σ j0 j))
    have hLs' : L s' v = 0 := by
      dsimp only [s']
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun j0 hj0 => ?_
      rw [map_smul, LinearMap.smul_apply, hσ_ker v j0 hj0 hΔv, smul_zero]
    have hdiff_ker : (M v).mulVec (s - s') = 0 := by
      rw [hM_mulVec, map_sub, LinearMap.sub_apply, hLsv, hLs', sub_self]
    have hfree_eq : ∀ j ∈ freeCols, (s - s') j = 0 := by
      intro j hj
      rw [Pi.sub_apply, sub_eq_zero]
      dsimp only [s']
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · change s j = (s j * (MvPolynomial.eval v Δ)⁻¹) * MvPolynomial.eval v (σ j j)
        simp only [σ, if_pos rfl]
        rw [mul_assoc, inv_mul_cancel₀ hΔv, mul_one]
      · intro j0 hj0 hne
        have hnot' : ¬ ∃ l : Fin r, col l = j := (Finset.mem_filter.mp hj).2
        change (s j0 * (MvPolynomial.eval v Δ)⁻¹) * MvPolynomial.eval v (σ j0 j) = 0
        simp only [σ, if_neg (Ne.symm hne), dif_neg hnot', map_zero, mul_zero]
      · intro hnot; exact absurd hj hnot
    have hcol_eq : ∀ l : Fin r, (s - s') (col l) = 0 := by
      let Bv : Matrix (Fin r) (Fin r) k := (M v).submatrix row col
      have hBv_det : Bv.det ≠ 0 := by rwa [hΔ_eval] at hΔv
      have hBv_zero : Bv.mulVec (fun l => (s - s') (col l)) = 0 := by
        funext a
        have ha := congrFun hdiff_ker (row a)
        simp only [Matrix.mulVec, dotProduct, Bv, Matrix.submatrix_apply, Pi.zero_apply] at ha ⊢
        rw [← ha]
        have hsub : Finset.univ.image col ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_image (fun l1 _ l2 _ hEq => hcol_inj hEq)]
        · intro j _ hnot
          have hjf : j ∈ freeCols := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
            rintro ⟨l, rfl⟩; exact hnot (Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩)⟩
          rw [hfree_eq j hjf, mul_zero]
      have hvec0 := congrArg Bv⁻¹.mulVec hBv_zero
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Bv (isUnit_iff_ne_zero.mpr hBv_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hvec0
      exact fun l => congrFun hvec0 l
    funext j
    apply sub_eq_zero.mp
    by_cases hmem : j ∈ Set.range col
    · obtain ⟨l, rfl⟩ := hmem; exact hcol_eq l
    · exact hfree_eq j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩)
  -- Step 2: Find (s₁, v*) with good s₁ v* AND eval v* Δ ≠ 0!
  obtain ⟨j_free, hj_free⟩ := hfree_ne
  let s_star : S := fun j => MvPolynomial.eval v_max (σ j_free j)
  have hs_star_ne : s_star ≠ 0 := by
    intro h0
    have h1 := congrFun h0 j_free
    simp only [s_star, σ, if_pos rfl, Pi.zero_apply] at h1
    exact hΔ_max h1
  have hLs_star : L s_star v_max = 0 := hσ_ker v_max j_free hj_free hΔ_max
  obtain ⟨s0, hs0_ne, hs0_A⟩ := hex_s0
  -- Perturb s(τ) = (1 - τ) • s_star + τ • s0 and lift v_max into ker(L (s(τ)))!
  let matL : S → Matrix (Fin g) (Fin N) k := fun s => Matrix.of fun i m => L s (Pi.single m 1) i
  have hmatL_mulVec : ∀ (s : S) (v : V), (matL s).mulVec v = L s v := by
    intro s v
    have hv : v = ∑ m : Fin N, v m • Pi.single m (1 : k) := by
      funext l; rw [Finset.sum_apply]; simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    funext i; rw [Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, matL, Matrix.of_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hmatL_surj : Function.Surjective (matL s_star).mulVec := by
    intro w
    obtain ⟨v, hv⟩ := hLsurj s_star hs_star_ne w
    exact ⟨v, by rw [hmatL_mulVec, hv]⟩
  obtain ⟨colV, hcolV_inj, hG0_det⟩ := hminor_surj (matL s_star) hmatL_surj
  let Gpoly : Matrix (Fin g) (Fin N) (Polynomial k) :=
    Matrix.of fun i m =>
      Polynomial.C (matL s_star i m) * (1 - Polynomial.X) + Polynomial.C (matL s0 i m) * Polynomial.X
  let Bv_poly : Matrix (Fin g) (Fin g) (Polynomial k) := Gpoly.submatrix id colV
  let freeV : Finset (Fin N) := Finset.univ.filter (fun m => m ∉ Set.range colV)
  let rest_poly : Fin g → Polynomial k := fun i =>
    ∑ m ∈ freeV, Gpoly i m * Polynomial.C (v_max m)
  let v_poly : Fin N → Polynomial k := fun m =>
    if h : ∃ i : Fin g, colV i = m then
      -(Bv_poly.adjugate.mulVec rest_poly) h.choose
    else Bv_poly.det * Polynomial.C (v_max m)
  have hGpoly_eval : ∀ τ : k, Gpoly.map (Polynomial.eval τ) = matL ((1 - τ) • s_star + τ • s0) := by
    intro τ; ext i m
    simp only [Matrix.map_apply, Gpoly, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      matL, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hBv_poly_eval : ∀ τ : k,
      Bv_poly.map (Polynomial.eval τ) = (matL ((1 - τ) • s_star + τ • s0)).submatrix id colV := by
    intro τ; ext i j
    simpa [Bv_poly] using congrFun (congrFun (hGpoly_eval τ) i) (colV j)
  have hv_poly_ker : ∀ τ : k, L ((1 - τ) • s_star + τ • s0) (fun m => (v_poly m).eval τ) = 0 := by
    intro τ
    rw [← hmatL_mulVec, ← hGpoly_eval τ]
    funext i
    let Gτ := Gpoly.map (Polynomial.eval τ)
    let Bτ := Bv_poly.map (Polynomial.eval τ)
    let vτ : V := fun m => (v_poly m).eval τ
    have hvτ_col : ∀ l : Fin g, vτ (colV l) = -(Bτ.adjugate.mulVec (fun a => (rest_poly a).eval τ)) l := by
      intro l
      have hex : ∃ l' : Fin g, colV l' = colV l := ⟨l, rfl⟩
      have hch : hex.choose = l := hcolV_inj hex.choose_spec
      dsimp only [vτ, v_poly]
      rw [dif_pos hex, hch, Polynomial.eval_neg]
      congr 1
      have hadj : Bv_poly.adjugate.map (Polynomial.eval τ) = Bτ.adjugate :=
        RingHom.map_adjugate (Polynomial.evalRingHom τ) Bv_poly
      have heval_sum : (∑ a : Fin g, Bv_poly.adjugate l a * rest_poly a).eval τ =
          ∑ a : Fin g, (Bv_poly.adjugate l a).eval τ * (rest_poly a).eval τ := by
        change Polynomial.evalRingHom τ (∑ a : Fin g, Bv_poly.adjugate l a * rest_poly a) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => by rw [map_mul]; rfl
      change (∑ a : Fin g, Bv_poly.adjugate l a * rest_poly a).eval τ =
          ∑ a : Fin g, Bτ.adjugate l a * (rest_poly a).eval τ
      rw [heval_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 := congrFun (congrFun hadj l) a
      exact congrArg (· * (rest_poly a).eval τ) h1
    have hvτ_free : ∀ m ∈ freeV, vτ m = Bτ.det * v_max m := by
      intro m hm
      have hnot : ¬ ∃ l : Fin g, colV l = m := (Finset.mem_filter.mp hm).2
      dsimp only [vτ, v_poly]
      rw [dif_neg hnot, Polynomial.eval_mul, Polynomial.eval_C]
      congr 1
      have h1 := RingHom.map_det (Polynomial.evalRingHom τ) Bv_poly
      exact h1
    have hsplit : (Gτ.mulVec vτ) i =
        (∑ l : Fin g, Gτ i (colV l) * vτ (colV l)) + ∑ m ∈ freeV, Gτ i m * vτ m := by
      simp only [Matrix.mulVec, dotProduct]
      have hdisj : Disjoint (Finset.univ.image colV) freeV := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hm1
        exact (Finset.mem_filter.mp hm2).2 ⟨l, rfl⟩
      have hunion : Finset.univ.image colV ∪ freeV = Finset.univ := by
        ext m; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          freeV, Finset.mem_filter, iff_true]
        exact em (∃ l, colV l = m)
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun l1 _ l2 _ hEq => hcolV_inj hEq)]
    change (Gτ.mulVec vτ) i = 0
    rw [hsplit]
    have hpart1 : (∑ l : Fin g, Gτ i (colV l) * vτ (colV l)) =
        -(Bτ.det * (rest_poly i).eval τ) := by
      have h1 : (∑ l : Fin g, Gτ i (colV l) * vτ (colV l)) =
          -((Bτ * Bτ.adjugate).mulVec (fun a => (rest_poly a).eval τ)) i := by
        rw [← Matrix.mulVec_mulVec]
        change (∑ l : Fin g, Bτ i l * vτ (colV l)) =
          -(∑ l : Fin g, Bτ i l * (Bτ.adjugate.mulVec (fun a => (rest_poly a).eval τ)) l)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by rw [hvτ_col l, mul_neg]
      rw [h1, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hpart2 : (∑ m ∈ freeV, Gτ i m * vτ m) = Bτ.det * (rest_poly i).eval τ := by
      have hre : (rest_poly i).eval τ = ∑ m ∈ freeV, (Gpoly i m).eval τ * v_max m := by
        change Polynomial.evalRingHom τ (∑ m ∈ freeV, Gpoly i m * Polynomial.C (v_max m)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [map_mul]; simp
      rw [hre, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hvτ_free m hm]
      have h1 : Gτ i m = (Gpoly i m).eval τ := rfl
      rw [h1]; ring
    rw [hpart1, hpart2, neg_add_cancel]
  have hv_poly_zero : (fun m => (v_poly m).eval 0) = ((matL s_star).submatrix id colV).det • v_max := by
    let B0 : Matrix (Fin g) (Fin g) k := (matL s_star).submatrix id colV
    have hB0_eq : Bv_poly.map (Polynomial.eval 0) = B0 := by
      rw [hBv_poly_eval 0]; simp [B0]
    have hB0_det : Bv_poly.det.eval 0 = B0.det := by
      have h1 := RingHom.map_det (Polynomial.evalRingHom (0 : k)) Bv_poly
      rw [← hB0_eq]
      exact h1
    let v0 : V := fun m => (v_poly m).eval 0
    have hv0_free : ∀ m ∈ freeV, v0 m = B0.det * v_max m := by
      intro m hm
      have hnot : ¬ ∃ l : Fin g, colV l = m := (Finset.mem_filter.mp hm).2
      dsimp only [v0, v_poly]
      rw [dif_neg hnot, Polynomial.eval_mul, Polynomial.eval_C, hB0_det]
    have hdiff_ker : (matL s_star).mulVec (v0 - B0.det • v_max) = 0 := by
      rw [hmatL_mulVec, map_sub, map_smul, hLs_star, smul_zero, sub_zero]
      have hker0 := hv_poly_ker 0
      simpa [v0] using hker0
    have hv0_col : ∀ l : Fin g, (v0 - B0.det • v_max) (colV l) = 0 := by
      have hB0v : B0.mulVec (fun l => (v0 - B0.det • v_max) (colV l)) = 0 := by
        funext i
        have hi := congrFun hdiff_ker i
        simp only [Matrix.mulVec, dotProduct, B0, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hi ⊢
        rw [← hi]
        have hdisj : Disjoint (Finset.univ.image colV) freeV := by
          rw [Finset.disjoint_left]; intro m hm1 hm2
          obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hm1
          exact (Finset.mem_filter.mp hm2).2 ⟨l, rfl⟩
        have hunion : Finset.univ.image colV ∪ freeV = Finset.univ := by
          ext m; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            freeV, Finset.mem_filter, iff_true]; exact em (∃ l, colV l = m)
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun l1 _ l2 _ hEq => hcolV_inj hEq)]
        have hrest0 : (∑ m ∈ freeV, matL s_star i m * (v0 - B0.det • v_max) m) = 0 :=
          Finset.sum_eq_zero fun m hm => by
            rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv0_free m hm, sub_self, mul_zero]
        rw [hrest0, add_zero]
      have hvec0 := congrArg B0⁻¹.mulVec hB0v
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B0 (isUnit_iff_ne_zero.mpr hG0_det),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hvec0
      exact fun l => congrFun hvec0 l
    funext m
    apply sub_eq_zero.mp
    by_cases hm : ∃ l : Fin g, colV l = m
    · obtain ⟨l, rfl⟩ := hm; exact hv0_col l
    · change v0 m - B0.det * v_max m = 0
      rw [hv0_free m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩), sub_self]
  -- Helper: evaluating aeval of a polynomial vector at τ
  have haeval_poly_eval : ∀ {α : Type} (q : α → Polynomial k) (Q : MvPolynomial α k) (τ : k),
      (MvPolynomial.aeval q Q).eval τ = MvPolynomial.eval (fun j => (q j).eval τ) Q := by
    intro α q Q τ
    have haev : ∀ p : Polynomial k, Polynomial.aeval τ p = p.eval τ := fun p => by
      induction p using Polynomial.induction_on' with
      | add p1 p2 ih1 ih2 => simp [ih1, ih2]
      | monomial m a => simp
    have heq : (Polynomial.aeval τ).comp (MvPolynomial.aeval q) =
        MvPolynomial.aeval (fun j => (q j).eval τ) := by
      apply MvPolynomial.algHom_ext; intro j; simp [haev]
    have h1 := AlgHom.congr_fun heq Q
    simpa [haev] using h1
  -- Pick τ₁ where Δ(v_poly τ₁) ≠ 0, A(s(τ₁)) ≠ 0, and s(τ₁) ≠ 0
  have hex_j_nz : ∃ j_nz : Fin u, s0 j_nz ≠ 0 := by
    by_contra hall; push Not at hall; exact hs0_ne (funext hall)
  obtain ⟨j_nz, hj_nz⟩ := hex_j_nz
  let s_poly : Fin u → Polynomial k := fun j =>
    Polynomial.C (s_star j) * (1 - Polynomial.X) + Polynomial.C (s0 j) * Polynomial.X
  have hs_poly_eval : ∀ (τ : k) (j : Fin u), (s_poly j).eval τ = ((1 - τ) • s_star + τ • s0) j := by
    intro τ j
    change (s_poly j).eval τ = (1 - τ) * s_star j + τ * s0 j
    simp [s_poly]; ring
  let p_Δ : Polynomial k := MvPolynomial.aeval v_poly Δ
  let p_A : Polynomial k := MvPolynomial.aeval s_poly A
  let p_s : Polynomial k := s_poly j_nz
  have hp_Δ_ne : p_Δ ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : k)) h0
    rw [Polynomial.eval_zero, haeval_poly_eval, hv_poly_zero, hΔ_smul] at h1
    exact mul_ne_zero (pow_ne_zero r hG0_det) hΔ_max h1
  have hp_A_ne : p_A ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : k)) h0
    rw [Polynomial.eval_zero, haeval_poly_eval] at h1
    have hfun : (fun j => (s_poly j).eval 1) = s0 := by funext j; simp [s_poly]
    rw [hfun] at h1
    exact hs0_A h1
  have hp_s_ne : p_s ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : k)) h0
    simp [p_s, s_poly] at h1
    exact hj_nz h1
  obtain ⟨τ₁, hτ₁⟩ := hpoly_nonroot (p_Δ * p_A * p_s) (mul_ne_zero (mul_ne_zero hp_Δ_ne hp_A_ne) hp_s_ne)
  simp only [Polynomial.eval_mul] at hτ₁
  have hτ₁_Δ : p_Δ.eval τ₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hτ₁)
  have hτ₁_A : p_A.eval τ₁ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hτ₁)
  have hτ₁_s : p_s.eval τ₁ ≠ 0 := right_ne_zero_of_mul hτ₁
  let s1 : S := (1 - τ₁) • s_star + τ₁ • s0
  let v1 : V := fun m => (v_poly m).eval τ₁
  have hs1_ne : s1 ≠ 0 := by
    intro h0
    have h1 := congrFun h0 j_nz
    dsimp only [s1] at h1
    rw [← hs_poly_eval τ₁ j_nz] at h1
    exact hτ₁_s h1
  have hs1_A : MvPolynomial.eval s1 A ≠ 0 := by
    have hfun : (fun j => (s_poly j).eval τ₁) = s1 := funext (hs_poly_eval τ₁)
    rw [← hfun, ← haeval_poly_eval]; exact hτ₁_A
  have hv1_Δ : MvPolynomial.eval v1 Δ ≠ 0 := by
    rw [← haeval_poly_eval]; exact hτ₁_Δ
  have hLs1v1 : L s1 v1 = 0 := hv_poly_ker τ₁
  -- Perturb v inside ker(L s1) to also achieve D(s1, v*) ≠ 0!
  obtain ⟨hE_rel, hE_ker, ha_prop⟩ := hgood_ax s1 hs1_ne hs1_A
  let α : I → k := fun i => Infinite.natEmbedding k i.val
  have hα_inj : Function.Injective α := fun i1 i2 hEq =>
    Fin.ext ((Infinite.natEmbedding k).injective hEq)
  let v0' : V := ∑ i : I, α i • E s1 i
  have hLs1v0' : L s1 v0' = 0 := by
    dsimp only [v0']; rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hE_ker i, smul_zero]
  have hv0'_D : MvPolynomial.eval (Sum.elim s1 v0') D ≠ 0 := by
    rw [(ha_prop v0' hLs1v0').2]
    have hdiff0 : (∑ i : I, (a s1 v0' i - α i) • E s1 i) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, (ha_prop v0' hLs1v0').1]
      exact sub_self v0'
    have hconst := (hE_rel _).mp hdiff0
    intro i1 i2 hEq
    have hc := hconst i1 i2
    apply hα_inj
    linear_combination -hc + hEq
  let w_poly : Fin N → Polynomial k := fun m =>
    Polynomial.C (v1 m) * (1 - Polynomial.X) + Polynomial.C (v0' m) * Polynomial.X
  let q_Δ : Polynomial k := MvPolynomial.aeval w_poly Δ
  let q_D : Polynomial k := MvPolynomial.aeval (Sum.elim (fun j => Polynomial.C (s1 j)) w_poly) D
  have hq_Δ_ne : q_Δ ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : k)) h0
    rw [Polynomial.eval_zero, haeval_poly_eval] at h1
    have hfun : (fun m => (w_poly m).eval 0) = v1 := by funext m; simp [w_poly]
    rw [hfun] at h1
    exact hv1_Δ h1
  have hq_D_ne : q_D ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (1 : k)) h0
    rw [Polynomial.eval_zero, haeval_poly_eval] at h1
    have hfun : (fun idx => (Sum.elim (fun j => Polynomial.C (s1 j)) w_poly idx).eval 1) =
        Sum.elim s1 v0' := by
      funext idx; rcases idx with j | m <;> simp [w_poly]
    rw [hfun] at h1
    exact hv0'_D h1
  obtain ⟨lam1, hlam1⟩ := hpoly_nonroot (q_Δ * q_D) (mul_ne_zero hq_Δ_ne hq_D_ne)
  rw [Polynomial.eval_mul] at hlam1
  let v_star : V := fun m => (w_poly m).eval lam1
  have hv_star_eq : v_star = (1 - lam1) • v1 + lam1 • v0' := by
    funext m
    change (w_poly m).eval lam1 = (1 - lam1) * v1 m + lam1 * v0' m
    simp [w_poly]; ring
  have hLs1_vstar : L s1 v_star = 0 := by
    rw [hv_star_eq, map_add, map_smul, map_smul, hLs1v1, hLs1v0', smul_zero, smul_zero, add_zero]
  have hv_star_Δ : MvPolynomial.eval v_star Δ ≠ 0 := by
    have h1 := left_ne_zero_of_mul hlam1
    rwa [haeval_poly_eval] at h1
  have hv_star_D : MvPolynomial.eval (Sum.elim s1 v_star) D ≠ 0 := by
    have h1 := right_ne_zero_of_mul hlam1
    rw [haeval_poly_eval] at h1
    have hfun : (fun idx => (Sum.elim (fun j => Polynomial.C (s1 j)) w_poly idx).eval lam1) =
        Sum.elim s1 v_star := by
      funext idx; rcases idx with j | m
      · exact Polynomial.eval_C
      · rfl
    rwa [hfun] at h1
  -- Step 3: Build polynomial map S_poly : Fin u → MvPolynomial (Fin N) k with eval v_star S_poly = s1!
  let S_poly : Fin u → MvPolynomial (Fin N) k := fun j =>
    ∑ j0 ∈ freeCols, MvPolynomial.C (s1 j0 * (MvPolynomial.eval v_star Δ)⁻¹) * σ j0 j
  have hS_poly_star : (fun j => MvPolynomial.eval v_star (S_poly j)) = s1 := by
    have hspan := hσ_span v_star s1 hv_star_Δ hLs1_vstar
    conv_rhs => rw [hspan]
    funext j
    simp only [S_poly, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hS_poly_ker : ∀ v : V, MvPolynomial.eval v Δ ≠ 0 →
      L (fun j => MvPolynomial.eval v (S_poly j)) v = 0 := by
    intro v hΔv
    have hvec : (fun j => MvPolynomial.eval v (S_poly j)) =
        ∑ j0 ∈ freeCols, (s1 j0 * (MvPolynomial.eval v_star Δ)⁻¹) • (fun j => MvPolynomial.eval v (σ j0 j)) := by
      funext j
      simp only [S_poly, map_sum, map_mul, MvPolynomial.eval_C, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hvec, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j0 hj0 => ?_
    rw [map_smul, LinearMap.smul_apply, hσ_ker v j0 hj0 hΔv, smul_zero]
  have haeval_mv_eval : ∀ {α : Type} (q : α → MvPolynomial (Fin N) k) (Q : MvPolynomial α k) (v : V),
      MvPolynomial.eval v (MvPolynomial.aeval q Q) = MvPolynomial.eval (fun j => MvPolynomial.eval v (q j)) Q := by
    intro α q Q v
    have heq : (MvPolynomial.aeval v).comp (MvPolynomial.aeval q) =
        MvPolynomial.aeval (fun j => MvPolynomial.eval v (q j)) := by
      apply MvPolynomial.algHom_ext; intro j; simp
    exact AlgHom.congr_fun heq Q
  obtain ⟨j1_nz, hj1_nz⟩ : ∃ j1_nz : Fin u, s1 j1_nz ≠ 0 := by
    by_contra hall; push Not at hall; exact hs1_ne (funext hall)
  let P : MvPolynomial (Fin N) k :=
    Δ * S_poly j1_nz * MvPolynomial.aeval S_poly A *
      MvPolynomial.aeval (Sum.elim S_poly (fun m => MvPolynomial.X m)) D
  have hP_ne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval v_star) h0
    simp only [P, map_zero, map_mul, haeval_mv_eval] at h1
    have hS1 : MvPolynomial.eval v_star (S_poly j1_nz) = s1 j1_nz := congrFun hS_poly_star j1_nz
    have hSD : (fun idx => MvPolynomial.eval v_star (Sum.elim S_poly (fun m => MvPolynomial.X m) idx)) =
        Sum.elim s1 v_star := by
      funext idx; rcases idx with j | m
      · exact congrFun hS_poly_star j
      · simp
    rw [hS1, hS_poly_star, hSD] at h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hv_star_Δ hj1_nz) hs1_A) hv_star_D h1
  refine ⟨P, hP_ne, fun v hvP => ?_⟩
  -- Part A: existence of good s v from eval v P ≠ 0
  have hex_good : ∃ s, good s v := by
    simp only [P, map_mul, haeval_mv_eval] at hvP
    have hΔv : MvPolynomial.eval v Δ ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hvP))
    have hSv_nz : MvPolynomial.eval v (S_poly j1_nz) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hvP))
    have hSv_A : MvPolynomial.eval (fun j => MvPolynomial.eval v (S_poly j)) A ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul hvP)
    have hSv_D : MvPolynomial.eval (fun idx => MvPolynomial.eval v
        (Sum.elim S_poly (fun m => MvPolynomial.X m) idx)) D ≠ 0 :=
      right_ne_zero_of_mul hvP
    let sv : S := fun j => MvPolynomial.eval v (S_poly j)
    have hSD : (fun idx => MvPolynomial.eval v (Sum.elim S_poly (fun m => MvPolynomial.X m) idx)) =
        Sum.elim sv v := by
      funext idx; rcases idx with j | m <;> simp [sv]
    rw [hSD] at hSv_D
    refine ⟨sv, fun h0 => hSv_nz (congrFun h0 j1_nz), hSv_A, hS_poly_ker v hΔv, hSv_D⟩
  refine ⟨hex_good, ?_⟩
  -- Part B: Lagrange pencil construction for any good s v
  intro s ⟨hs_ne, hs_A, hLsv, hs_D⟩ r
  obtain ⟨hE_rel, _, ha_prop⟩ := hgood_ax s hs_ne hs_A
  have ha_inj : Function.Injective (a s v) := (ha_prop v hLsv).2.mp hs_D
  have hsum_E : (∑ i : I, E s i) = 0 := by
    have h1 := (hE_rel (fun _ => (1 : k))).mpr (fun _ _ => rfl)
    simpa using h1
  have hex_c : ∃ c : k, ∀ i : I, r c i ≠ 0 := by
    have hinf : (Set.univ \ ((Finset.univ.image (fun i : I => -a s v i) : Finset k) : Set k)).Infinite :=
      Set.infinite_univ.sdiff (Finset.finite_toSet _)
    obtain ⟨c, _, hc⟩ := hinf.nonempty
    refine ⟨c, fun i h0 => hc ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨i, Finset.mem_univ i, ?_⟩
    linear_combination -h0
  refine ⟨hex_c, ?_⟩
  intro c hrc_ne p miss den ext
  have hp_inj : Function.Injective p := by
    intro i1 i2 hEq
    dsimp only [p] at hEq
    have hinv : (r c i1)⁻¹ = (r c i2)⁻¹ := neg_inj.mp hEq
    have hr_eq : r c i1 = r c i2 := inv_injective hinv
    exact ha_inj (add_right_cancel hr_eq)
  have hmiss_iff : ∀ t : k, miss t ↔ t ∈ Set.range p := by
    intro t
    constructor
    · rintro ⟨i, hi⟩
      have h1 := hi (r c i) 1 (by ring)
      refine ⟨i, ?_⟩
      have hne := hrc_ne i
      change -(r c i)⁻¹ = t
      apply mul_right_cancel₀ hne
      rw [neg_mul, inv_mul_cancel₀ hne]
      linear_combination -h1
    · rintro ⟨i, rfl⟩
      refine ⟨i, fun x y hxy => ?_⟩
      rw [hxy]
      have hne := hrc_ne i
      change -(r c i)⁻¹ * (r c i * y) + y = 0
      rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul, neg_add_cancel]
  -- Define the Lagrange numerator polynomials Q i = ∏_{j ≠ i} (X - C (p j))
  let Q : I → Polynomial k := fun i =>
    ∏ j ∈ (Finset.univ : Finset I).erase i, (Polynomial.X - Polynomial.C (p j))
  have hprod_props : ∀ T : Finset I,
      (∏ j ∈ T, (Polynomial.X - Polynomial.C (p j))).natDegree = T.card ∧
      (∏ j ∈ T, (Polynomial.X - Polynomial.C (p j))).coeff T.card = 1 ∧
      (0 < T.card → (∏ j ∈ T, (Polynomial.X - Polynomial.C (p j))).coeff (T.card - 1) =
        -(∑ j ∈ T, p j)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Finset.sum_insert ha]
      set qT := ∏ j ∈ T, (Polynomial.X - Polynomial.C (p j))
      have hlin_mon : (Polynomial.X - Polynomial.C (p a)).Monic := Polynomial.monic_X_sub_C (p a)
      have hqT_mon : qT.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff, ih.1]; exact ih.2.1
      have hdeg : ((Polynomial.X - Polynomial.C (p a)) * qT).natDegree = T.card + 1 := by
        rw [hlin_mon.natDegree_mul hqT_mon, Polynomial.natDegree_X_sub_C, ih.1, Nat.add_comm]
      have htop : ((Polynomial.X - Polynomial.C (p a)) * qT).coeff (T.card + 1) = 1 := by
        rw [← hdeg]
        exact (hlin_mon.mul hqT_mon).leadingCoeff
      refine ⟨hdeg, htop, fun _ => ?_⟩
      simp only [Nat.add_sub_cancel, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
        Polynomial.coeff_C_mul]
      rw [ih.2.1, mul_one]
      by_cases hT0 : T.card = 0
      · have hTe : T = ∅ := Finset.card_eq_zero.mp hT0
        subst hTe
        simp [qT]
      · have hpos : 0 < T.card := Nat.pos_of_ne_zero hT0
        have hXcoeff : (Polynomial.X * qT).coeff T.card = qT.coeff (T.card - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos]
          exact Polynomial.coeff_X_mul qT (T.card - 1)
        rw [hXcoeff, ih.2.2 hpos]
        ring
  have hQ_deg : ∀ i : I, (Q i).natDegree = n + 1 := by
    intro i
    have h1 := (hprod_props ((Finset.univ : Finset I).erase i)).1
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    simpa [Q] using h1
  have hQ_top : ∀ i : I, (Q i).coeff (n + 1) = 1 := by
    intro i
    have h1 := (hprod_props ((Finset.univ : Finset I).erase i)).2.1
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h1
    simpa [Q] using h1
  have hQ_pred : ∀ i : I, (Q i).coeff n = -(∑ j ∈ (Finset.univ : Finset I).erase i, p j) := by
    intro i
    have hcard : ((Finset.univ : Finset I).erase i).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega
    have h1 := (hprod_props ((Finset.univ : Finset I).erase i)).2.2 (by omega)
    rw [hcard] at h1
    simpa [Q] using h1
  -- Define b : Fin (n+1) → V as the coefficients of ∑ i, Q i • E s i
  let b : Fin (n + 1) → V := fun m => ∑ i : I, ((Q i).coeff m.val) • E s i
  let f : k → k → V := fun x y => ∑ m : Fin (n + 1), (x ^ (n - m.val) * y ^ m.val) • b m
  have hf1_eq : ∀ t : k, f 1 t = ∑ i : I, ((Q i).eval t) • E s i := by
    intro t
    have hQeval : ∀ i : I, (Q i).eval t =
        (∑ m : Fin (n + 1), (Q i).coeff m.val * t ^ m.val) + t ^ (n + 1) := by
      intro i
      rw [Polynomial.eval_eq_sum_range' (by rw [hQ_deg i]; omega : (Q i).natDegree < n + 2),
        Finset.sum_range_succ, hQ_top i, one_mul, Fin.sum_univ_eq_sum_range (fun m => (Q i).coeff m * t ^ m)]
    calc f 1 t = ∑ m : Fin (n + 1), t ^ m.val • ∑ i : I, ((Q i).coeff m.val) • E s i := by
          refine Finset.sum_congr rfl fun m _ => by simp [b]
      _ = ∑ m : Fin (n + 1), ∑ i : I, ((Q i).coeff m.val * t ^ m.val) • E s i := by
          refine Finset.sum_congr rfl fun m _ => by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm]
      _ = ∑ i : I, ∑ m : Fin (n + 1), ((Q i).coeff m.val * t ^ m.val) • E s i := Finset.sum_comm
      _ = ∑ i : I, (∑ m : Fin (n + 1), (Q i).coeff m.val * t ^ m.val) • E s i := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_smul]
      _ = (∑ i : I, (∑ m : Fin (n + 1), (Q i).coeff m.val * t ^ m.val) • E s i) +
          t ^ (n + 1) • (∑ i : I, E s i) := by rw [hsum_E, smul_zero, add_zero]
      _ = ∑ i : I, ((Q i).eval t) • E s i := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [hQeval i, add_smul]
  have hf1_ext : ∀ t : k, ¬ miss t → f 1 t = den t • ext t := by
    intro t ht
    rw [hf1_eq t]
    dsimp only [den, ext]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
    congr 1
    have htp_ne : t - p i ≠ 0 := by
      intro h0
      apply ht
      rw [hmiss_iff]
      exact ⟨i, (sub_eq_zero.mp h0).symm⟩
    have hden_split : (∏ j : I, (t - p j)) = (t - p i) * (Q i).eval t := by
      dsimp only [Q]
      rw [Polynomial.eval_prod, ← Finset.mul_prod_erase Finset.univ (fun j => t - p j) (Finset.mem_univ i)]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by simp
    have hrc_id : (t - p i) * (r c i / (1 + t * r c i)) = 1 := by
      have hne := hrc_ne i
      have h1tr : 1 + t * r c i = r c i * (t - p i) := by
        change 1 + t * r c i = r c i * (t - -(r c i)⁻¹)
        rw [sub_neg_eq_add, mul_add (r c i), mul_inv_cancel₀ hne, add_comm, mul_comm]
      rw [h1tr]
      have hden_ne : r c i * (t - p i) ≠ 0 := mul_ne_zero hne htp_ne
      field_simp [hden_ne]
    rw [hden_split]
    calc (Q i).eval t = (Q i).eval t * 1 := (mul_one _).symm
      _ = (Q i).eval t * ((t - p i) * (r c i / (1 + t * r c i))) := by rw [hrc_id]
      _ = (t - p i) * (Q i).eval t * (r c i / (1 + t * r c i)) := by ring
  have hf1_pi : ∀ i : I, f 1 (p i) = (∏ j ∈ (Finset.univ : Finset I).erase i, (p i - p j)) • E s i := by
    intro i
    rw [hf1_eq (p i), Finset.sum_eq_single i]
    · dsimp only [Q]; rw [Polynomial.eval_prod]
      congr 1; refine Finset.prod_congr rfl fun j _ => by simp
    · intro i' _ hi'
      have hzero : (Q i').eval (p i) = 0 := by
        dsimp only [Q]; rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi'.symm, Finset.mem_univ i⟩) ?_
        simp
      rw [hzero, zero_smul]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hf01 : f 0 1 = ∑ i : I, p i • E s i := by
    let last_m : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hf01_eq : f 0 1 = b last_m := by
      dsimp only [f]
      rw [Finset.sum_eq_single last_m]
      · simp [last_m]
      · intro m _ hm
        have hlt : m.val < n := by
          have := m.isLt
          have hne : m.val ≠ n := fun h => hm (Fin.ext h)
          omega
        have hpos : n - m.val ≠ 0 := by omega
        rw [zero_pow hpos, zero_mul, zero_smul]
      · intro hnot; exact absurd (Finset.mem_univ last_m) hnot
    rw [hf01_eq]
    dsimp only [b, last_m]
    calc ∑ i : I, ((Q i).coeff n) • E s i
        = ∑ i : I, (p i - ∑ j : I, p j) • E s i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hQ_pred i]
            congr 1
            have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
            linear_combination -hadd
      _ = (∑ i : I, p i • E s i) - (∑ j : I, p j) • (∑ i : I, E s i) := by
            simp_rw [sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
      _ = ∑ i : I, p i • E s i := by rw [hsum_E, smul_zero, sub_zero]
  -- Prove span (range b) = span (range (E s)) and LinearIndependent k b
  have hspan_b : Submodule.span k (Set.range b) = Submodule.span k (Set.range (E s)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hprod_ne : (∏ j ∈ (Finset.univ : Finset I).erase i, (p i - p j)) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun hEq =>
          (Finset.mem_erase.mp hj).1 (hp_inj hEq.symm)
      have hmem_f : f 1 (p i) ∈ Submodule.span k (Set.range b) :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
      have hE_eq : E s i = (∏ j ∈ (Finset.univ : Finset I).erase i, (p i - p j))⁻¹ • f 1 (p i) := by
        rw [hf1_pi i, smul_smul, inv_mul_cancel₀ hprod_ne, one_smul]
      rw [hE_eq]
      exact Submodule.smul_mem _ _ hmem_f
  have hb_ind : LinearIndependent k b := by
    -- Show finrank (span (range (E s))) = n + 1 via the basis {E s i | i ≠ 0}
    let e0 : I := ⟨0, by omega⟩
    let E' : Fin (n + 1) → V := fun m => E s m.succ
    have hE'_ind : LinearIndependent k E' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let c_ext : I → k := Fin.cons 0 c
      have hcext_sum : (∑ i : I, c_ext i • E s i) = 0 := by
        rw [Fin.sum_univ_succ]
        simpa [c_ext, E'] using hc
      have hconst := (hE_rel c_ext).mp hcext_sum
      intro m
      have h1 := hconst m.succ 0
      simpa [c_ext] using h1
    have hE'_span : Submodule.span k (Set.range E') = Submodule.span k (Set.range (E s)) := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨m, rfl⟩; exact Submodule.subset_span ⟨m.succ, rfl⟩
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine Fin.cases ?_ (fun m => Submodule.subset_span ⟨m, rfl⟩) i
        have h0eq : E s 0 = -∑ m : Fin (n + 1), E' m := by
          have h1 := hsum_E
          rw [Fin.sum_univ_succ] at h1
          exact eq_neg_of_add_eq_zero_left h1
        rw [h0eq]
        exact Submodule.neg_mem _ (Submodule.sum_mem _ fun m _ => Submodule.subset_span ⟨m, rfl⟩)
    have hfin_E : Module.finrank k ↥(Submodule.span k (Set.range b)) = n + 1 := by
      rw [hspan_b, ← hE'_span, finrank_span_eq_card hE'_ind, Fintype.card_fin]
    have hcard_b : Fintype.card (Fin (n + 1)) = Module.finrank k ↥(Submodule.span k (Set.range b)) := by
      rw [hfin_E, Fintype.card_fin]
    -- A family of (n+1) vectors spanning an (n+1)-dimensional subspace is linearly independent!
    let b_sub : Fin (n + 1) → ↥(Submodule.span k (Set.range b)) :=
      fun m => ⟨b m, Submodule.subset_span ⟨m, rfl⟩⟩
    have hspan_sub : Submodule.span k (Set.range b_sub) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨v, hv⟩ _
      refine Submodule.span_induction ?_ (Submodule.zero_mem _) (fun x y _ _ hx hy => Submodule.add_mem _ hx hy)
        (fun r x _ hx => Submodule.smul_mem _ r hx) hv
      rintro _ ⟨m, rfl⟩
      exact Submodule.subset_span ⟨m, rfl⟩
    have hind_sub : LinearIndependent k b_sub :=
      linearIndependent_of_top_le_span_of_card_eq_finrank (le_of_eq hspan_sub.symm) hcard_b
    rw [Fintype.linearIndependent_iff] at hind_sub ⊢
    intro c hc
    apply hind_sub c
    apply Subtype.ext
    simpa [b_sub] using hc
  -- Nonvanishing and projective injectivity of the Veronese curve f x y
  have hf_ne : ∀ x y : k, (x, y) ≠ (0, 0) → f x y ≠ 0 := by
    intro x y hxy h0
    have hall := Fintype.linearIndependent_iff.mp hb_ind _ h0
    have hx0 : x = 0 := by
      have h1 := hall ⟨0, Nat.succ_pos n⟩
      simp only [Nat.sub_zero, pow_zero, mul_one] at h1
      exact eq_zero_of_pow_eq_zero h1
    have hy0 : y = 0 := by
      have h1 := hall ⟨n, Nat.lt_succ_self n⟩
      simp only [Nat.sub_self, pow_zero, one_mul] at h1
      exact eq_zero_of_pow_eq_zero h1
    exact hxy (Prod.ext hx0 hy0)
  have hf_proj : ∀ x y z w : k, (x, y) ≠ (0, 0) → (z, w) ≠ (0, 0) →
      ((∃ d : k, d ≠ 0 ∧ f x y = d • f z w) ↔ x * w = y * z) := by
    intro x y z w hxy hzw
    constructor
    · rintro ⟨d, hd, hEq⟩
      have hdiff : (∑ m : Fin (n + 1),
          (x ^ (n - m.val) * y ^ m.val - d * (z ^ (n - m.val) * w ^ m.val)) • b m) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul d, ← Finset.smul_sum]
        exact sub_eq_zero.mpr hEq
      have hcoeff : ∀ m : Fin (n + 1),
          x ^ (n - m.val) * y ^ m.val = d * (z ^ (n - m.val) * w ^ m.val) := fun m =>
        sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hb_ind _ hdiff m)
      have h0 := hcoeff ⟨0, Nat.succ_pos n⟩
      have h1 := hcoeff ⟨1, by omega⟩
      simp only [Nat.sub_zero, pow_zero, mul_one, pow_one] at h0 h1
      by_cases hx : x = 0
      · subst hx
        have hz0 : z = 0 := by
          rw [zero_pow (by omega : n ≠ 0)] at h0
          exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h0.symm).resolve_left hd)
        rw [hz0]; ring
      · have hmul : (x * w) * x ^ (n - 1) = (y * z) * x ^ (n - 1) := by
          have hpow : x * x ^ (n - 1) = x ^ n := by
            conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
          have hpowz : z * z ^ (n - 1) = z ^ n := by
            conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
          calc (x * w) * x ^ (n - 1) = x ^ n * w := by rw [← hpow]; ring
            _ = d * z ^ n * w := by rw [h0]
            _ = z * (d * (z ^ (n - 1) * w)) := by rw [← hpowz]; ring
            _ = z * (x ^ (n - 1) * y) := by rw [← h1]
            _ = (y * z) * x ^ (n - 1) := by ring
        exact mul_right_cancel₀ (pow_ne_zero (n - 1) hx) hmul
    · intro hdet
      have hratio : ∃ lam : k, lam ≠ 0 ∧ x = lam * z ∧ y = lam * w := by
        by_cases hz : z = 0
        · subst hz
          have hw : w ≠ 0 := fun h0 => hzw (Prod.ext rfl h0)
          have hx0 : x = 0 := (mul_eq_zero.mp (by simpa using hdet)).resolve_right hw
          have hy : y ≠ 0 := fun h0 => hxy (Prod.ext hx0 h0)
          refine ⟨y * w⁻¹, mul_ne_zero hy (inv_ne_zero hw), ?_, ?_⟩
          · rw [hx0, mul_zero]
          · rw [mul_assoc, inv_mul_cancel₀ hw, mul_one]
        · have hx : x ≠ 0 := by
            intro h0
            have hy0 : y = 0 := (mul_eq_zero.mp (by simpa [h0] using hdet.symm)).resolve_right hz
            exact hxy (Prod.ext h0 hy0)
          refine ⟨x * z⁻¹, mul_ne_zero hx (inv_ne_zero hz), ?_, ?_⟩
          · rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
          · apply mul_right_cancel₀ hz
            calc y * z = x * w := hdet.symm
              _ = (x * z⁻¹) * w * z := by
                rw [mul_assoc (x * z⁻¹), mul_comm w z, ← mul_assoc (x * z⁻¹),
                  mul_assoc x, inv_mul_cancel₀ hz, mul_one]
      obtain ⟨lam, hlam, rfl, rfl⟩ := hratio
      refine ⟨lam ^ n, pow_ne_zero n hlam, ?_⟩
      dsimp only [f]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul]
      congr 1
      have hadd : (n - m.val) + m.val = n := Nat.sub_add_cancel (Nat.le_of_lt_succ m.isLt)
      calc (lam * z) ^ (n - m.val) * (lam * w) ^ m.val
          = (lam ^ (n - m.val) * lam ^ m.val) * (z ^ (n - m.val) * w ^ m.val) := by
              rw [mul_pow, mul_pow]; ring
        _ = lam ^ n * (z ^ (n - m.val) * w ^ m.val) := by rw [← pow_add, hadd]
  exact ⟨hp_inj, hmiss_iff, b, hb_ind, hspan_b, hf1_ext, hf1_pi, hf01, hf_ne, hf_proj⟩
