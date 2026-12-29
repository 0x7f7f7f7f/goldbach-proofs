import Mathlib

open scoped BigOperators

namespace QuotientPencilAux

private theorem exists_nonzero_minor_of_surjective {k : Type*} [Field k] {d n : ℕ}
    (M : Matrix (Fin d) (Fin n) k) (hsurj : Function.Surjective M.mulVec) :
    ∃ s : Fin d → Fin n, (M.submatrix id s).det ≠ 0 := by
  classical
  -- Columns of M span Fin d → k, so some d columns form a basis!
  have hspan : Submodule.span k (Set.range (fun j : Fin n => fun i : Fin d => M i j)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    rcases hsurj v with ⟨w, hw⟩
    have hv : v = ∑ j : Fin n, w j • (fun i : Fin d => M i j) := by
      funext i
      have hi := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [← hi]; refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hv]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  rcases exists_linearIndependent k (Set.range (fun j : Fin n => fun i : Fin d => M i j)) with
    ⟨B, hBsub, hBspan, hBli⟩
  rw [hspan] at hBspan
  have hBfin : Set.Finite B := (Set.finite_range _).subset hBsub
  letI : Fintype B := hBfin.fintype
  have hcard : Fintype.card B = d := by
    have h1 := finrank_span_eq_card hBli
    rw [Subtype.range_coe, hBspan, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
    exact h1.symm
  let eB : Fin d ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  let s : Fin d → Fin n := fun j => (hBsub (eB j).2).choose
  have hs_eq (j : Fin d) : (fun i : Fin d => M i (s j)) = (eB j).1 :=
    (hBsub (eB j).2).choose_spec
  refine ⟨s, ?_⟩
  have hli_cols : LinearIndependent k (fun j : Fin d => fun i : Fin d => (M.submatrix id s) i j) := by
    have h1 : (fun j : Fin d => fun i : Fin d => (M.submatrix id s) i j) =
        (fun b : B => b.1) ∘ eB := by
      funext j i; exact congrFun (hs_eq j) i
    rw [h1]
    exact hBli.comp eB eB.injective
  have hli_rows : LinearIndependent k (Matrix.row (M.submatrix id s).transpose) := hli_cols
  have hdet_ne : (M.submatrix id s).transpose.det ≠ 0 := by
    have hu := Matrix.linearIndependent_row_iff_isUnit.mp hli_rows
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  rwa [Matrix.det_transpose] at hdet_ne

private theorem pl_affine {k : Type*} [Field k] {d n : ℕ} (J : Set k) (hJne : J.Nonempty)
    (A₀ A₁ : Matrix (Fin d) (Fin n) k)
    (hsurj : ∀ t ∈ J, Function.Surjective (A₀ + t • A₁).mulVec) :
    ∃ (q : ℕ) (P : (Fin d → Fin n) → Polynomial k),
      q ≤ d ∧ (∀ s, (P s).natDegree ≤ q) ∧
      (∀ t : k, ∃ s, (P s).eval t ≠ 0) ∧ (∃ s, (P s).coeff q ≠ 0) ∧
      ∀ t ∈ J, ∃ c : k, c ≠ 0 ∧
        ∀ s, (P s).eval t = c * (((A₀ + t • A₁).submatrix id s).det) := by
  classical
  let Ap : Matrix (Fin d) (Fin n) (Polynomial k) :=
    Matrix.of fun i j => Polynomial.C (A₀ i j) + Polynomial.X * Polynomial.C (A₁ i j)
  let M : (Fin d → Fin n) → Polynomial k := fun s => (Ap.submatrix id s).det
  have hM_eval (s : Fin d → Fin n) (t : k) :
      (M s).eval t = ((A₀ + t • A₁).submatrix id s).det := by
    dsimp only [M]
    have h1 := RingHom.map_det (Polynomial.evalRingHom t) (Ap.submatrix id s)
    rw [Polynomial.coe_evalRingHom] at h1
    rw [h1]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Ap,
      Matrix.of_apply, Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hM_deg (s : Fin d → Fin n) : (M s).natDegree ≤ d := by
    dsimp only [M]
    rw [Matrix.det_apply']
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    refine Finset.sup_le fun σ _ => ?_
    dsimp only [Function.comp_apply]
    have h1 : ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : Polynomial k) * ∏ i : Fin d, (Ap.submatrix id s) (σ i) i).natDegree ≤
        (∏ i : Fin d, (Ap.submatrix id s) (σ i) i).natDegree := by
      rw [← Polynomial.C_eq_intCast]
      exact Polynomial.natDegree_C_mul_le _ _
    refine le_trans h1 (le_trans (Polynomial.natDegree_prod_le _ _) ?_)
    have hle1 (i : Fin d) : ((Ap.submatrix id s) (σ i) i).natDegree ≤ 1 := by
      simp only [Matrix.submatrix_apply, id_eq, Ap, Matrix.of_apply]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      rw [mul_comm]
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    calc ∑ i : Fin d, ((Ap.submatrix id s) (σ i) i).natDegree
        ≤ ∑ _i : Fin d, 1 := Finset.sum_le_sum fun i _ => hle1 i
      _ = d := by simp
  -- At least one minor M s₀ is nonzero (witnessed at any t₀ ∈ J)
  rcases hJne with ⟨t₀, ht₀⟩
  rcases exists_nonzero_minor_of_surjective (A₀ + t₀ • A₁) (hsurj t₀ ht₀) with ⟨s₀, hs₀⟩
  have hMs₀_ne : M s₀ ≠ 0 := by
    intro h0; apply hs₀; rw [← hM_eval s₀ t₀, h0, Polynomial.eval_zero]
  -- Take g := gcd of all M s over EuclideanDomain (Polynomial k)
  let g : Polynomial k := Finset.univ.gcd M
  have hg_dvd (s : Fin d → Fin n) : g ∣ M s := Finset.gcd_dvd (Finset.mem_univ s)
  have hg_ne : g ≠ 0 := fun h0 => hMs₀_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd s₀))
  let P : (Fin d → Fin n) → Polynomial k := fun s => M s / g
  have hP_mul (s : Fin d → Fin n) : g * P s = M s :=
    EuclideanDomain.mul_div_cancel' hg_ne (hg_dvd s)
  have hP_ne : P s₀ ≠ 0 := fun h0 => by
    have := hP_mul s₀; rw [h0, mul_zero] at this; exact hMs₀_ne this.symm
  have hP_deg (s : Fin d → Fin n) : (P s).natDegree ≤ d := by
    by_cases hPs : P s = 0
    · rw [hPs, Polynomial.natDegree_zero]; exact Nat.zero_le d
    · have h1 := hP_mul s
      have h2 := Polynomial.natDegree_mul hg_ne hPs
      rw [h1] at h2
      have h3 := hM_deg s
      omega
  have hP_gcd_dvd (r : Polynomial k) (hr : ∀ s, r ∣ P s) : r ∣ 1 := by
    have hgr : g * r ∣ g := by
      refine Finset.dvd_gcd fun s _ => ?_
      rw [← hP_mul s]
      exact mul_dvd_mul_left g (hr s)
    rcases hgr with ⟨u, hu⟩
    have h1 : g * (r * u) = g * 1 := by rw [← mul_assoc, ← hu, mul_one]
    have h2 : r * u = 1 := mul_left_cancel₀ hg_ne h1
    exact ⟨u, h2.symm⟩
  let q : ℕ := Finset.univ.sup (fun s => (P s).natDegree)
  have hq_le : q ≤ d := Finset.sup_le fun s _ => hP_deg s
  have hdeg_le (s : Fin d → Fin n) : (P s).natDegree ≤ q :=
    Finset.le_sup (f := fun s => (P s).natDegree) (Finset.mem_univ s)
  have hq_att : ∃ s, (P s).coeff q ≠ 0 := by
    by_cases hq0 : q = 0
    · refine ⟨s₀, ?_⟩
      have hdeg0 : (P s₀).natDegree = 0 := by have := hdeg_le s₀; omega
      rw [hq0, ← hdeg0, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    · have hne_univ : (Finset.univ : Finset (Fin d → Fin n)).Nonempty := ⟨s₀, Finset.mem_univ s₀⟩
      rcases Finset.exists_mem_eq_sup Finset.univ hne_univ (fun s => (P s).natDegree) with ⟨s₁, _, hs₁⟩
      have hPs₁_ne : P s₁ ≠ 0 := by
        intro h0; rw [h0, Polynomial.natDegree_zero] at hs₁; exact hq0 hs₁
      refine ⟨s₁, ?_⟩
      dsimp only [q]
      rw [hs₁, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hPs₁_ne
  have hno_root : ∀ t : k, ∃ s, (P s).eval t ≠ 0 := by
    intro t
    by_contra hno; push_neg at hno
    have hdvd : ∀ s, Polynomial.X - Polynomial.C t ∣ P s := fun s =>
      Polynomial.dvd_iff_isRoot.mpr (hno s)
    have hunit : Polynomial.X - Polynomial.C t ∣ 1 := hP_gcd_dvd _ hdvd
    have hdeg1 : (Polynomial.X - Polynomial.C t).natDegree = 1 := Polynomial.natDegree_X_sub_C t
    rcases hunit with ⟨u, hu⟩
    have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact one_ne_zero hu
    have hneX : Polynomial.X - Polynomial.C t ≠ 0 := Polynomial.X_sub_C_ne_zero t
    have hdm := Polynomial.natDegree_mul hneX hu_ne
    rw [← hu, Polynomial.natDegree_one, hdeg1] at hdm
    omega
  refine ⟨q, P, hq_le, hdeg_le, hno_root, hq_att, ?_⟩
  intro t ht
  rcases exists_nonzero_minor_of_surjective (A₀ + t • A₁) (hsurj t ht) with ⟨st, hst⟩
  have hgt_ne : g.eval t ≠ 0 := by
    intro h0
    apply hst
    rw [← hM_eval st t, ← hP_mul st, Polynomial.eval_mul, h0, zero_mul]
  refine ⟨(g.eval t)⁻¹, inv_ne_zero hgt_ne, fun s => ?_⟩
  have h1 := congrArg (Polynomial.eval t) (hP_mul s)
  rw [Polynomial.eval_mul, hM_eval s t] at h1
  calc (P s).eval t = (g.eval t)⁻¹ * (g.eval t * (P s).eval t) := by
        rw [← mul_assoc, inv_mul_cancel₀ hgt_ne, one_mul]
    _ = (g.eval t)⁻¹ * ((A₀ + t • A₁).submatrix id s).det := by rw [h1]

end QuotientPencilAux

theorem Conjectures.LanglandsBridges.QuotientPencilTangentFlags : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      (a e x y z b : ℕ) (J : Set k),
      let V := fun n : ℕ => Fin n → k
      let T := V 6 × V a × V e × V x × V y × V z
      let I := fun f : V 6 => ∑ i, f i
      let shift := fun {n : ℕ} (v : ℕ → V n) (j : ℕ) => if j = 0 then 0 else v (j-1)
      let back := fun (v : ℕ → k) (j : ℕ) => if j < 2 then 0 else v (j-2)
      let pl := fun (d n : ℕ) (A : k → Matrix (Fin d) (Fin n) k) =>
        ∃ (q : ℕ) (P : (Fin d → Fin n) → Polynomial k),
          q ≤ d ∧ (∀ s, (P s).natDegree ≤ q) ∧
          (∀ t : k, ∃ s, (P s).eval t ≠ 0) ∧ (∃ s, (P s).coeff q ≠ 0) ∧
          ∀ t ∈ J, ∃ c : k, c ≠ 0 ∧
            ∀ s, (P s).eval t = c * ((A t).submatrix id s).det
      ∀ (l₀ l₁ : V x →ₗ[k] k) (Q₀ Q₁ : V z →ₗ[k] V b),
        let l := fun t : k => l₀ + t • l₁
        let Q := fun t : k => Q₀ + t • Q₁
        J.Nonempty →
        (∀ t ∈ J, Function.Surjective (l t) ∧ Function.Surjective (Q t)) →
        pl 1 x (fun t => Matrix.of (fun _ j => l t (Pi.single j 1))) ∧
        pl b z (fun t => Matrix.of (fun i j => Q t (Pi.single j 1) i)) ∧
        ∀ t ∈ J,
          ∀ (r s : ℕ) (X : V r →ₗ[k] V x) (Z : V s →ₗ[k] V z)
            (u : V x) (W : V b →ₗ[k] V z),
            LinearMap.range X = LinearMap.ker (l t) →
            LinearMap.range Z = LinearMap.ker (Q t) →
            l t u = 1 → (∀ p, Q t (W p) = p) →
            let D := fun h : T =>
              h.2.2.1 = 0 ∧ l t h.2.2.2.1 = 0 ∧
              h.2.2.2.2.1 = 0 ∧ h.2.2.2.2.2 = 0
            let D' := fun h : T =>
              l t h.2.2.2.1 = 0 ∧ Q t h.2.2.2.2.2 = 0
            let image := fun f : ℕ → T =>
              ∃ (c : ℕ → V 6) (A : ℕ → V a) (E : ℕ → V e)
                (v : ℕ → V r) (Y : ℕ → V y) (w : ℕ → V s)
                (p : ℕ → k) (q : ℕ → V b),
                ∀ j, f j = (c j, A j, shift E j,
                  X (v j) + (back p j - I (shift c j)) • u, shift Y j,
                  Z (shift w j) + W (shift (shift q) j))
            (∀ f : ℕ → T, (image f ↔
              D (f 0) ∧ Q t (f 1).2.2.2.2.2 = 0 ∧
                l t (f 1).2.2.2.1 = -I (f 0).1)) ∧
            (∀ h : T,
              ((∃ f, image f ∧ f 0 = h) ↔ D h) ∧
              ((∃ f, image f ∧ f 0 = 0 ∧ f 1 = h) ↔ D' h) ∧
              (D h → D' h)) ∧
            ∀ h j : T, ((∃ f, image f ∧ f 0 = h ∧ f 1 = j) ↔
              h.2.2.1 = 0 ∧ h.2.2.2.2.1 = 0 ∧ h.2.2.2.2.2 = 0 ∧
              l₀ h.2.2.2.1 + t * l₁ h.2.2.2.1 = 0 ∧
              Q₀ j.2.2.2.2.2 + t • Q₁ j.2.2.2.2.2 = 0 ∧
              l₀ j.2.2.2.1 + I h.1 + t * l₁ j.2.2.2.1 = 0)) := by
  classical
  intro k _ _ _ a e x y z b J V T I shift back pl l₀ l₁ Q₀ Q₁ l Q hJne hsurj
  -- Part 1: pl for l
  have hpl_l : pl 1 x (fun t => Matrix.of (fun _ j => l t (Pi.single j 1))) := by
    let A₀ : Matrix (Fin 1) (Fin x) k := Matrix.of fun _ j => l₀ (Pi.single j 1)
    let A₁ : Matrix (Fin 1) (Fin x) k := Matrix.of fun _ j => l₁ (Pi.single j 1)
    have hA_eq (t : k) : A₀ + t • A₁ = Matrix.of fun _ j => l t (Pi.single j 1) := by
      ext _ j; simp [A₀, A₁, l]
    have hsurjA : ∀ t ∈ J, Function.Surjective (A₀ + t • A₁).mulVec := by
      intro t ht w
      rcases (hsurj t ht).1 (w 0) with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      funext i; fin_cases i
      rw [hA_eq t]
      have hdecomp : v = ∑ j : Fin x, v j • Pi.single j (1 : k) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : l t v = ∑ j : Fin x, l t (Pi.single j 1) * v j := by
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      simpa [Matrix.mulVec, dotProduct, ← h1] using hv
    have hres := QuotientPencilAux.pl_affine J hJne A₀ A₁ hsurjA
    simpa only [hA_eq] using hres
  -- Part 2: pl for Q
  have hpl_Q : pl b z (fun t => Matrix.of (fun i j => Q t (Pi.single j 1) i)) := by
    let B₀ : Matrix (Fin b) (Fin z) k := Matrix.of fun i j => Q₀ (Pi.single j 1) i
    let B₁ : Matrix (Fin b) (Fin z) k := Matrix.of fun i j => Q₁ (Pi.single j 1) i
    have hB_eq (t : k) : B₀ + t • B₁ = Matrix.of fun i j => Q t (Pi.single j 1) i := by
      ext i j
      change Q₀ (Pi.single j 1) i + t * Q₁ (Pi.single j 1) i =
        Q₀ (Pi.single j 1) i + t * Q₁ (Pi.single j 1) i
      rfl
    have hsurjB : ∀ t ∈ J, Function.Surjective (B₀ + t • B₁).mulVec := by
      intro t ht w
      rcases (hsurj t ht).2 w with ⟨v, hv⟩
      refine ⟨v, ?_⟩
      funext i
      rw [hB_eq t]
      have hdecomp : v = ∑ j : Fin z, v j • Pi.single j (1 : k) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : Q t v i = ∑ j : Fin z, Q t (Pi.single j 1) i * v j := by
        conv_lhs => rw [hdecomp]
        rw [map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      simpa [Matrix.mulVec, dotProduct, ← h1] using congrFun hv i
    have hres := QuotientPencilAux.pl_affine J hJne B₀ B₁ hsurjB
    simpa only [hB_eq] using hres
  refine ⟨hpl_l, hpl_Q, ?_⟩
  intro t ht r s X Z u W hrX hrZ hlu hQW D D' image
  have hlX (v : V r) : l t (X v) = 0 :=
    LinearMap.mem_ker.mp (hrX ▸ LinearMap.mem_range_self X v)
  have hQZ (w : V s) : Q t (Z w) = 0 :=
    LinearMap.mem_ker.mp (hrZ ▸ LinearMap.mem_range_self Z w)
  have himg_iff : ∀ f : ℕ → T,
      image f ↔ D (f 0) ∧ Q t (f 1).2.2.2.2.2 = 0 ∧ l t (f 1).2.2.2.1 = -I (f 0).1 := by
    intro f
    constructor
    · rintro ⟨c, A, E, v, Y, w, p, q, hf⟩
      have h0 := hf 0
      have h1 := hf 1
      have hs0 : ∀ {m : ℕ} (g : ℕ → V m), shift g 0 = 0 := fun _ => if_pos rfl
      have hs1 : ∀ {m : ℕ} (g : ℕ → V m), shift g 1 = g 0 := fun _ => if_neg (by decide)
      have hb0 : back p 0 = 0 := if_pos (by decide)
      have hb1 : back p 1 = 0 := if_pos (by decide)
      have hI0 : I (0 : V 6) = 0 := by change ∑ _i : Fin 6, (0 : k) = 0; simp
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [h0]; exact hs0 E
      · rw [h0]; dsimp only; rw [hb0, hs0 c, hI0, sub_self, zero_smul, add_zero]; exact hlX (v 0)
      · rw [h0]; exact hs0 Y
      · rw [h0]; dsimp only; rw [hs0 w, hs0 (shift q), map_zero, map_zero, add_zero]
      · rw [h1]; dsimp only; rw [hs1 w, hs1 (shift q), hs0 q, map_zero, add_zero]; exact hQZ (w 0)
      · rw [h1, h0]; dsimp only
        rw [hb1, hs1 c, zero_sub, map_add, hlX (v 1), zero_add, map_smul, hlu, smul_eq_mul, mul_one]
    · rintro ⟨⟨h0e, h0x, h0y, h0z⟩, h1z, h1x⟩
      let c : ℕ → V 6 := fun j => (f j).1
      let A : ℕ → V a := fun j => (f j).2.1
      let E : ℕ → V e := fun j => (f (j + 1)).2.2.1
      let Y : ℕ → V y := fun j => (f (j + 1)).2.2.2.2.1
      let p : ℕ → k := fun j => l t (f (j + 2)).2.2.2.1 + I (f (j + 1)).1
      let q : ℕ → V b := fun j => Q t (f (j + 2)).2.2.2.2.2
      have hv_ex (j : ℕ) : ∃ v0 : V r,
          X v0 = (f j).2.2.2.1 - (back p j - I (shift c j)) • u := by
        have hmem : (f j).2.2.2.1 - (back p j - I (shift c j)) • u ∈ LinearMap.ker (l t) := by
          rw [LinearMap.mem_ker, map_sub, map_smul, hlu, smul_eq_mul, mul_one]
          cases j with
          | zero =>
            simp only [back, shift, Nat.zero_lt_two, ↓reduceIte]
            have hI0 : I (0 : V 6) = 0 := by change ∑ _i : Fin 6, (0 : k) = 0; simp
            rw [hI0, h0x]; ring
          | succ j =>
            cases j with
            | zero =>
              simp only [back, shift, show (1 : ℕ) < 2 by decide, Nat.succ_ne_zero, ↓reduceIte,
                Nat.add_sub_cancel]
              rw [h1x]; dsimp only [c]; ring
            | succ j =>
              rw [show j + 1 + 1 = j + 2 by omega]
              simp only [back, shift, show ¬ (j + 2 < 2) by omega, show j + 2 ≠ 0 by omega,
                ↓reduceIte, show j + 2 - 2 = j by omega, show j + 2 - 1 = j + 1 by omega, p, c]
              ring
        rw [← hrX] at hmem; exact hmem
      have hw_ex (j : ℕ) : ∃ w0 : V s,
          Z w0 = (f (j + 1)).2.2.2.2.2 - W (shift q j) := by
        have hmem : (f (j + 1)).2.2.2.2.2 - W (shift q j) ∈ LinearMap.ker (Q t) := by
          rw [LinearMap.mem_ker, map_sub, hQW]
          cases j with
          | zero =>
            simp only [shift, ↓reduceIte, h1z, sub_self]
          | succ j =>
            simp only [shift, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, q, sub_self]
        rw [← hrZ] at hmem; exact hmem
      let v : ℕ → V r := fun j => (hv_ex j).choose
      let w : ℕ → V s := fun j => (hw_ex j).choose
      refine ⟨c, A, E, v, Y, w, p, q, fun j => ?_⟩
      apply Prod.ext; · rfl
      apply Prod.ext; · rfl
      apply Prod.ext
      · cases j with
        | zero => simp [shift, h0e]
        | succ j => simp [shift, E]
      apply Prod.ext
      · have hvj := (hv_ex j).choose_spec
        dsimp only [v]; rw [hvj, sub_add_cancel]
      apply Prod.ext
      · cases j with
        | zero => simp [shift, h0y]
        | succ j => simp [shift, Y]
      · cases j with
        | zero => simp [shift, h0z]
        | succ j =>
          have hwj := (hw_ex j).choose_spec
          have hsh1 : shift w (j + 1) = w j := by simp [shift]
          have hsh2 : shift (shift q) (j + 1) = shift q j := by simp [shift]
          rw [hsh1, hsh2]
          dsimp only [w]
          rw [hwj, sub_add_cancel]
  refine ⟨himg_iff, ?_, ?_⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨f, hf, rfl⟩; exact ((himg_iff f).mp hf).1
      · intro hDh
        let f : ℕ → T := fun j =>
          if j = 0 then h else if j = 1 then (0, 0, 0, (-I h.1) • u, 0, 0) else 0
        refine ⟨f, (himg_iff f).mpr ?_, by simp [f]⟩
        refine ⟨by simpa [f] using hDh, ?_, ?_⟩
        · simp [f]
        · simp [f, map_smul, hlu]
    · constructor
      · rintro ⟨f, hf, hf0, hf1⟩
        have h1 := (himg_iff f).mp hf
        rw [hf0, hf1] at h1
        have hI0 : I (0 : V 6) = 0 := by change ∑ _i : Fin 6, (0 : k) = 0; simp
        exact ⟨by simpa [hI0] using h1.2.2, h1.2.1⟩
      · intro hD'h
        let f : ℕ → T := fun j => if j = 1 then h else 0
        refine ⟨f, (himg_iff f).mpr ?_, by simp [f], by simp [f]⟩
        have hI0 : I (0 : V 6) = 0 := by change ∑ _i : Fin 6, (0 : k) = 0; simp
        refine ⟨⟨rfl, by simp [f], rfl, rfl⟩, by simpa [f] using hD'h.2, ?_⟩
        simpa [f, hI0] using hD'h.1
    · intro hDh
      exact ⟨hDh.2.1, by rw [hDh.2.2.2, map_zero]⟩
  · intro h j
    constructor
    · rintro ⟨f, hf, hf0, hf1⟩
      have h1 := (himg_iff f).mp hf
      rw [hf0, hf1] at h1
      rcases h1 with ⟨⟨h1e, h1x, h1y, h1z⟩, h2z, h2x⟩
      refine ⟨h1e, h1y, h1z, ?_, ?_, ?_⟩
      · simpa [l] using h1x
      · simpa [Q] using h2z
      · simp only [l, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h2x
        linear_combination h2x
    · rintro ⟨h1e, h1y, h1z, h1x, h2z, h2x⟩
      let f : ℕ → T := fun n => if n = 0 then h else if n = 1 then j else 0
      refine ⟨f, (himg_iff f).mpr ?_, by simp [f], by simp [f]⟩
      refine ⟨⟨by simpa [f] using h1e, by simpa [f, l] using h1x,
        by simpa [f] using h1y, by simpa [f] using h1z⟩,
        by simpa [f, Q] using h2z, ?_⟩
      simp only [f, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, l, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      linear_combination h2x
