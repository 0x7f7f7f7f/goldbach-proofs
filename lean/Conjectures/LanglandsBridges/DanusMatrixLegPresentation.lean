import Mathlib

theorem Conjectures.LanglandsBridges.DanusMatrixLegPresentation : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (M : Matrix (Fin 2) (Fin 2) R)
      (p : Fin 2 → Polynomial R),
      let A := Matrix.of fun i j => (if i = j then Polynomial.X else 0) - Polynomial.C (M i j)
      ∃! v : Fin 2 → R, ∃ q : Fin 2 → Polynomial R,
        p = A.mulVec q + fun i => Polynomial.C (v i)) := by
  classical
  intro R _ M p A
  have hm (q : Fin 2 → Polynomial R) (i : Fin 2) :
      A.mulVec q i = Polynomial.X * q i -
        (Polynomial.C (M i 0) * q 0 + Polynomial.C (M i 1) * q 1) := by
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have bound (q : Fin 2 → Polynomial R) :
      ∃ m : ℕ, ∀ i n, m ≤ n → (q i).coeff n = 0 := by
    refine ⟨(q 0).natDegree + (q 1).natDegree + 1, fun i n hn => ?_⟩
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    fin_cases i <;> simp <;> omega
  have ex (m : ℕ) (u : Fin 2 → Polynomial R)
      (hu : ∀ i n, m ≤ n → (u i).coeff n = 0) :
      ∃ v : Fin 2 → R, ∃ q : Fin 2 → Polynomial R,
        u = A.mulVec q + fun i => Polynomial.C (v i) := by
    induction m generalizing u with
    | zero =>
      refine ⟨0,0,?_⟩
      funext i
      ext n
      simp [hu i n (Nat.zero_le n)]
    | succ m ih =>
      obtain ⟨v,q,hq⟩ := ih (fun i => (u i).divX)
        (fun i n hn => by rw [Polynomial.coeff_divX]; exact hu i _ (Nat.succ_le_succ hn))
      refine ⟨fun i => M i 0 * v 0 + M i 1 * v 1 + (u i).coeff 0,
        (Polynomial.X : Polynomial R) • q + fun i => Polynomial.C (v i), ?_⟩
      funext i
      rw [Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hm (fun i => Polynomial.C (v i))]
      have he := Polynomial.X_mul_divX_add (u i)
      rw [show (u i).divX = _ from congrFun hq i, Pi.add_apply] at he
      simp only [map_add, map_mul]
      exact he.symm.trans (by ring)
  obtain ⟨m,hm'⟩ := bound p
  obtain ⟨v,q,hq⟩ := ex m p hm'
  refine ⟨v, ⟨q,hq⟩, ?_⟩
  rintro w ⟨s,hs⟩
  have eq (i : Fin 2) := congrFun (hs.symm.trans hq) i
  simp only [Pi.add_apply, hm] at eq
  obtain ⟨b,hb⟩ := bound q
  obtain ⟨c,hc⟩ := bound s
  have hcoeff (m : ℕ) : ∀ n, b+c ≤ n+m → ∀ i, (s i).coeff n = (q i).coeff n := by
    induction m with
    | zero =>
      intro n hn i
      rw [hb i n (by omega), hc i n (by omega)]
    | succ m ih =>
      intro n hn i
      have h := congrArg (fun t : Polynomial R => t.coeff (n+1)) (eq i)
      simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih (n+1) (by omega), Polynomial.coeff_C, Nat.succ_ne_zero,
        ↓reduceIte, add_zero] at h
      exact sub_left_inj.mp h
  have hsq : s = q := by
    funext i
    ext n
    exact hcoeff (b+c) n (by omega) i
  funext i
  have hi := eq i
  rw [hsq] at hi
  exact Polynomial.C_injective (add_left_cancel hi)
