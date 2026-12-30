import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.SatakeMultiplicativeJordanFunctor : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (m n : ℕ)
      (G : Subgroup (Matrix (Fin m) (Fin m) k)ˣ)
      (r : G →* (Matrix (Fin n) (Fin n) k)ˣ)
      (P : Fin n → Fin n → MvPolynomial (Bool × Fin m × Fin m) k),
      (∀ g : G, ∀ i j, (r g).val i j = MvPolynomial.eval
        (fun s => (if s.1 then g.val else g.val⁻¹).val s.2.1 s.2.2) (P i j)) →
      ∀ s u : G, Commute s u → Module.End.IsSemisimple s.val.val.toLin' →
      IsNilpotent (u.val.val - 1) →
      Module.End.IsSemisimple (r s).val.toLin' ∧ IsNilpotent ((r u).val - 1) ∧
      ∀ a b : (Matrix (Fin n) (Fin n) k)ˣ, Commute a b →
        Module.End.IsSemisimple a.val.toLin' → IsNilpotent (b.val - 1) →
        a * b = r (s*u) → a = r s ∧ b = r u) := by
  classical
  intro k _ _ _ m n G r P hP s u hsu hs hu
  let coords := fun (g : G) (d : ℕ) (x : Bool × Fin m × Fin m) =>
    ((if x.1 then g.val else g.val⁻¹).val ^ d) x.2.1 x.2.2
  have hp (g : G) (d : ℕ) i j :
      ((r g).val ^ d) i j = MvPolynomial.eval (coords g d) (P i j) := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hP]
    congr 2
    funext x
    simp [coords, apply_ite, inv_pow]
  let e := fun a : k => fun t : ℕ => a ^ t
  let E := Submodule.span k (Set.range e)
  have ge (a : k) : e a ∈ E := Submodule.subset_span ⟨a, rfl⟩
  have gm (f g : ℕ → k) (hf : f ∈ E) (hg : g ∈ E) : f*g ∈ E := by
    refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ E)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
    · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      rw [show e a * e b = e (a*b) by ext t; simp [e,mul_pow]]
      exact ge _
    · intros; simp
    · intros; simp
    · intro x y z _ _ _ h l
      rw [add_mul]; exact E.add_mem h l
    · intro x y z _ _ _ h l
      rw [mul_add]; exact E.add_mem h l
    · intro a x y _ _ h
      rw [smul_mul_assoc]; exact E.smul_mem a h
    · intro a x y _ _ h
      rw [mul_smul_comm]; exact E.smul_mem a h
  have entry (L C : Matrix (Fin m) (Fin m) k) (hL : Module.End.IsSemisimple L.toLin')
      (hC : ∀ (a : k) (v : Fin m → k), L.toLin' v = a • v → ∃ b : k, C.toLin' v = b • v)
      (i j : Fin m) : (fun d : ℕ => (C^d) i j) ∈ E := by
    let F : (Fin m → k) →ₗ[k] (ℕ → k) := {
      toFun := fun v d => (C^d).toLin' v i
      map_add' := by intros; funext; simp
      map_smul' := by intros; funext; simp }
    have hl : (⊤ : Submodule k (Fin m → k)) ≤ E.comap F := by
      rw [← hL.iSup_eigenspace_eq_top]
      refine iSup_le fun a v hv => ?_
      obtain ⟨b,hb⟩ := hC a v (Module.End.mem_eigenspace_iff.mp hv)
      have eq (d : ℕ) : (C^d).toLin' v = b^d • v := by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [pow_succ, Matrix.toLin'_mul, LinearMap.comp_apply, hb, map_smul, ih,
            smul_smul, pow_succ']
      change F v ∈ E
      have hh : F v = (v i) • e b := by
        ext d
        change (C^d).toLin' v i = v i * b^d
        rw [eq, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [hh]
      exact E.smul_mem _ (ge _)
    have h : F (Pi.single j 1) ∈ E := hl Submodule.mem_top
    convert h using 1
    funext d
    change (C^d) i j = (C^d).toLin' (Pi.single j 1) i
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  have sout {σ : Type} (a : ℕ → σ → k) (ha : ∀ j, (fun r => a r j) ∈ E)
      (B : Matrix (Fin n) (Fin n) k) (p : Fin n → Fin n → MvPolynomial σ k)
      (hh : ∀ (r : ℕ) i j, (B^r) i j = MvPolynomial.eval (a r) (p i j)) :
      ∃ T : Finset k, minpoly k B ∣ (∏ b ∈ T, (Polynomial.X - Polynomial.C b)) ∧
        Module.End.IsSemisimple B.toLin' := by
    have good (P : MvPolynomial σ k) : (fun r => MvPolynomial.eval (a r) P) ∈ E := by
      induction P using MvPolynomial.induction_on with
      | C c =>
        convert E.smul_mem c (ge 1) using 1
        ext r; simp [e]
      | add p q h1 h2 =>
        simp only [map_add]
        exact E.add_mem h1 h2
      | mul_X p s h =>
        simp only [map_mul, MvPolynomial.eval_X]
        exact gm _ _ h (ha s)
    have repr (ij : Fin n × Fin n) :
        ∃ c : k →₀ k, ∀ r : ℕ, (B^r) ij.1 ij.2 = ∑ b ∈ c.support, c b * b^r := by
      obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (good (p ij.1 ij.2))
      refine ⟨c, fun r => ?_⟩
      rw [hh]
      simpa [Finsupp.sum, Finset.sum_apply, e] using (congrFun hc r).symm
    choose c hc using repr
    let T := Finset.univ.biUnion fun ij => (c ij).support
    let L : Polynomial k := ∏ b ∈ T, (Polynomial.X - Polynomial.C b)
    have root : Polynomial.aeval B L = 0 := by
      ext i j
      have val (f : Polynomial k) : Polynomial.aeval B f i j =
          ∑ b ∈ (c (i,j)).support, c (i,j) b * f.eval b := by
        induction f using Polynomial.induction_on' with
        | add f g h1 h2 =>
          simp only [map_add, Matrix.add_apply, Polynomial.eval_add, mul_add, Finset.sum_add_distrib, h1, h2]
        | monomial d x =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
            Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
            Matrix.smul_apply, smul_eq_mul, show (B^d) i j = _ from hc (i,j) d, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          ring
      rw [val, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun b hb => ?_
      apply mul_eq_zero_of_right
      unfold L
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_biUnion.mpr ⟨(i,j), Finset.mem_univ _, hb⟩) (by simp)
    have dvd := minpoly.dvd k B root
    refine ⟨T,dvd,?_⟩
    have sep : L.Separable := Polynomial.separable_prod_X_sub_C_iff'.mpr (fun x _ y _ h => h)
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree
    refine Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero ?_ (minpoly.aeval k B.toLin')
    rw [Matrix.minpoly_toLin']
    exact dvd
  have rs : Module.End.IsSemisimple (r s).val.toLin' := by
    have he (x : Bool × Fin m × Fin m) : (fun d => coords s d x) ∈ E := by
      unfold coords
      split
      · exact entry _ _ hs (fun a v h => ⟨a,h⟩) _ _
      · refine entry _ _ hs ?_ _ _
        intro a v hv
        have h : a • (s.val⁻¹).val.toLin' v = v := by
          rw [← map_smul, ← hv, ← LinearMap.comp_apply, ← Matrix.toLin'_mul,
            Units.inv_mul, Matrix.toLin'_one, LinearMap.id_apply]
        by_cases ha : a = 0
        · rw [ha, zero_smul] at h
          rw [← h]
          exact ⟨0, by simp⟩
        exact ⟨a⁻¹, by simpa [inv_smul_smul₀ ha] using (congrArg (a⁻¹ • ·) h)⟩
    obtain ⟨_,_,h⟩ := sout _ he _ P (hp s)
    exact h
  let D : Module.End k (ℕ → k) := {
    toFun := fun f r => f (r+1) - f r
    map_add' := by intros; funext r; simp; ring
    map_smul' := by intros; funext r; simp [mul_sub] }
  let U := fun f : ℕ → k => ∃ t : ℕ, (D^t) f = 0
  have up (f : ℕ → k) (i j : ℕ) (h : (D^i) f = 0) (hij : i ≤ j) :
      (D^j) f = 0 := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hij
    rw [pow_add, Module.End.mul_apply, h, map_zero]
  have ua (f g) (hf : U f) (hg : U g) : U (f+g) := by
    obtain ⟨i,hi⟩ := hf
    obtain ⟨j,hj⟩ := hg
    exact ⟨i+j, by rw [map_add, up f i _ hi (by omega), up g j _ hj (by omega), zero_add]⟩
  have um (i j : ℕ) (f g : ℕ → k) (hf : (D^i) f = 0) (hg : (D^j) g = 0) :
      U (f*g) := by
    induction i generalizing j f g with
    | zero =>
      simp at hf
      exact ⟨0, by simp [hf]⟩
    | succ i ih =>
      induction j generalizing g with
      | zero =>
        simp at hg
        exact ⟨0, by simp [hg]⟩
      | succ j jh =>
        have hf' : (D^i) (D f) = 0 := by rw [pow_succ, Module.End.mul_apply] at hf; exact hf
        have hg' : (D^j) (D g) = 0 := by rw [pow_succ, Module.End.mul_apply] at hg; exact hg
        have main : U (D (f*g)) := by
          rw [show D (f*g) = (D f)*g + f*(D g) + (D f)*(D g) by
            funext r; simp [D]; ring]
          exact ua _ _ (ua _ _ (ih _ _ _ hf' hg) (jh _ hg')) (ih _ _ _ hf' hg')
        obtain ⟨t,ht⟩ := main
        exact ⟨t+1, by rw [pow_succ, Module.End.mul_apply]; exact ht⟩
  have diff {l : ℕ} (C : Matrix (Fin l) (Fin l) k) (i j : Fin l) (t r : ℕ) :
      (D^t) (fun d : ℕ => (C^d) i j) r = (C^r * (C-1)^t) i j := by
    induction t generalizing r with
    | zero => simp
    | succ t ih =>
      rw [pow_succ' D, Module.End.mul_apply]
      rw [show ∀ (f : ℕ → k), D f r = f (r+1) - f r from fun f => rfl]
      rw [ih, ih, pow_succ' (C-1), ← mul_assoc, mul_sub, mul_one, sub_mul, pow_succ]
      rfl
  have uentry {l : ℕ} (C : Matrix (Fin l) (Fin l) k) (h : IsNilpotent (C-1)) (i j) :
      U (fun d : ℕ => (C^d) i j) := by
    obtain ⟨t,ht⟩ := h
    exact ⟨t, by funext r; simp only [diff, ht, mul_zero]; rfl⟩
  have uout {σ : Type} (a : ℕ → σ → k) (ha : ∀ s, U (fun r => a r s))
      (C : Matrix (Fin n) (Fin n) k) (p : Fin n → Fin n → MvPolynomial σ k)
      (hh : ∀ (r : ℕ) i j, (C^r) i j = MvPolynomial.eval (a r) (p i j)) :
      IsNilpotent (C-1) := by
    have good (P : MvPolynomial σ k) : U (fun r => MvPolynomial.eval (a r) P) := by
      induction P using MvPolynomial.induction_on with
      | C c => exact ⟨1, by funext r; simp [D]⟩
      | add p q h1 h2 =>
        simp only [map_add]
        exact ua _ _ h1 h2
      | mul_X p s h =>
        simp only [map_mul, MvPolynomial.eval_X]
        obtain ⟨i,hi⟩ := h
        obtain ⟨j,hj⟩ := ha s
        exact um _ _ _ _ hi hj
    have out (ij : Fin n × Fin n) : ∃ t : ℕ, (D^t) (fun r : ℕ => (C^r) ij.1 ij.2) = 0 := by
      simp_rw [hh]
      exact good _
    choose t ht using out
    let N := Finset.univ.sup t
    refine ⟨N, ?_⟩
    ext i j
    have eq := congrFun (up _ _ N (ht (i,j)) (Finset.le_sup (Finset.mem_univ (i,j)))) 0
    simpa only [diff, pow_zero, one_mul, Pi.zero_apply, Matrix.zero_apply] using eq
  have ru : IsNilpotent ((r u).val - 1) := by
    refine uout (coords u) ?_ _ P (hp u)
    intro x
    unfold coords
    split
    · exact uentry _ hu _ _
    · apply uentry
      have h : Commute (u.val⁻¹).val u.val.val := by
        show (u.val⁻¹).val * u.val.val = u.val.val * (u.val⁻¹).val
        rw [Units.inv_mul, Units.mul_inv]
      have hh := ((h.sub_right (Commute.one_right _)).isNilpotent_mul_left hu).neg
      simpa only [mul_sub, Units.inv_mul, mul_one, neg_sub] using hh
  refine ⟨rs,ru,?_⟩
  intro a b hab ha hb eq
  rw [map_mul] at eq
  let L : Matrix (Fin n) (Fin n) k ≃ₐ[k] Module.End k (Fin n → k) := Matrix.toLinAlgEquiv'
  have h1 := hab.units_val.sub_right (Commute.one_right _)
  have h2 := (hsu.map r).units_val.sub_right (Commute.one_right _)
  have he : L (a.val * (b.val - 1)) + L a.val =
      L ((r s).val * ((r u).val - 1)) + L (r s).val := by
    rw [← map_add, ← map_add, mul_sub, mul_one, sub_add_cancel, mul_sub, mul_one, sub_add_cancel]
    exact congrArg L (congrArg Units.val eq)
  have hc1 := ((Commute.refl _).mul_right h1).symm.map L
  have hc2 := ((Commute.refl _).mul_right h2).symm.map L
  have hh := Module.End.isNilpotent_isSemisimple_unique
    ((h1.isNilpotent_mul_left hb).map L) ha ((h2.isNilpotent_mul_left ru).map L) rs hc1 hc2 he
  have ea : a = r s := Units.ext (L.injective hh.2)
  rw [ea] at eq
  exact ⟨ea, mul_left_cancel eq⟩
