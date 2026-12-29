import Mathlib

set_option maxHeartbeats 4000000 in
theorem Conjectures.LanglandsBridges.SkewDiagonalTraceDuality : (by
  classical
  exact
    ∀ (F K : Type*) [Field F] [Field K] [Algebra F K]
      (σ : K ≃ₐ[F] K) (n : ℕ),
      Function.Involutive σ →
      (∃ u : K, σ u ≠ u) →
      (∀ u : K, σ u = u → ∃ a : F, algebraMap F K a = u) →
      let skew : (m : ℕ) → (Fin m → K) → Prop :=
        fun m z => ∀ i : Fin m, z (Fin.rev i) = -σ (z i)
      let pair : (Fin (n + 1) → K) → (Fin n → K) → K := fun x y =>
        let t := ∑ i : Fin n, x i.castSucc * y i
        t + σ t
      (∀ (x : Fin (n + 1) → K) (y : Fin n → K),
        skew (n + 1) x → skew n y →
          pair x y = ∑ i : Fin n, (x i.castSucc + x i.succ) * y i) ∧
      (∀ L : (Fin n → K) → F,
        (∀ y z : Fin n → K, skew n y → skew n z → L (y + z) = L y + L z) →
        (∀ (a : F) (y : Fin n → K), skew n y → L (a • y) = a * L y) →
        ∃ x : Fin (n + 1) → K, skew (n + 1) x ∧
          ∀ y : Fin n → K, skew n y → pair x y = algebraMap F K (L y)) ∧
      ∀ x : Fin (n + 1) → K, skew (n + 1) x →
        ((∀ y : Fin n → K, skew n y → pair x y = 0) ↔
          ∀ i : Fin n, x i.succ = -x i.castSucc)) := by
  classical
  intro F K _ _ _ σ n inv nontriv fixed skew pair
  obtain ⟨u, hu⟩ := nontriv
  let tr := fun a : K => a + σ a
  let d := u - σ u
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have sd : σ d = -d := by simp [d, inv _]
  let t := u / d
  have ht : tr t = 1 := by
    unfold tr t
    rw [map_div₀, sd, div_neg, ← sub_eq_add_neg, ← sub_div]
    exact div_self hd
  let S := fun (m : ℕ) (z : Fin m → K) (i : Fin m) => z i - σ (z i.rev)
  have hs (m) (z : Fin m → K) : skew m (S m z) := by
    intro i
    simp [S, inv _]
  let D := fun (x : Fin (n+1) → K) (i : Fin n) => x i.castSucc + x i.succ
  have formula (x : Fin (n+1) → K) (y : Fin n → K)
      (hx : skew (n+1) x) (hy : skew n y) :
      pair x y = ∑ i, D x i * y i := by
    unfold pair D
    simp only [map_sum, map_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    change σ (x i.castSucc) * σ (y i) = x i.rev.succ * y i.rev
    rw [← Fin.rev_castSucc, hx, hy, neg_mul_neg]
  have symmDot (z y : Fin n → K) (hy : skew n y) :
      (∑ i, S n z i * y i) = tr (∑ i, z i * y i) := by
    simp only [S, sub_mul, Finset.sum_sub_distrib, tr, map_sum, map_mul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ ?_
    intro i
    change -(σ (z i.rev) * y i) = σ (z i.rev) * σ (y i.rev)
    rw [hy, map_neg, inv, mul_neg]
  have liftD (z : Fin n → K) : ∃ w, D w = z := by
    let a : ℕ → K := fun k => if h : k < n then z ⟨k,h⟩ else 0
    let b : ℕ → K := Nat.rec 0 (fun k r => a k - r)
    refine ⟨fun i => b i.val, ?_⟩
    funext i
    change b i.val + (a i.val - b i.val) = z i
    rw [add_sub_cancel, show a i.val = z i by simp [a, i.isLt]]
  refine ⟨formula, ?_, ?_⟩
  · intro L plus scale
    let A := algebraMap F K
    have traceF (a : K) : ∃ r : F, A r = tr a :=
      fixed _ (by simp [tr, inv _, add_comm])
    choose r hr using traceF
    let p := -σ u / d * t
    let q := 1 / d * t
    have decomp (a : K) : A (r (p*a)) + A (r (q*a)) * u = t * a := by
      rw [hr, hr]
      simp only [tr, p, q, map_mul, map_div₀, map_neg, map_one, inv _, sd]
      field_simp
      ring
    let e := fun (i : Fin n) (a : K) (j : Fin n) => if i = j then a else 0
    let v := fun i => S n (e i 1)
    let w := fun i => S n (e i u)
    let c := fun i => p * A (L (v i)) + q * A (L (w i))
    obtain ⟨b, hb⟩ := liftD c
    refine ⟨S (n+1) b, hs _ _, ?_⟩
    intro y hy
    have ds : D (S (n+1) b) = S n c := by
      rw [← hb]
      funext i
      simp only [D, S, Fin.rev_castSucc, Fin.rev_succ, map_add]
      ring
    rw [formula _ _ (hs _ _) hy, ds, symmDot _ _ hy]
    let f := fun i => r (p*y i) • v i + r (q*y i) • w i
    have skadd (a b : Fin n → K) (ha : skew n a) (hb' : skew n b) :
        skew n (a+b) := by
      intro i
      simp [ha i, hb' i, add_comm]
    have sksmul (a : F) (z : Fin n → K) (hz : skew n z) : skew n (a • z) := by
      intro i
      simp [hz i, Algebra.smul_def, σ.commutes]
    have hf (i) : skew n (f i) :=
      skadd _ _ (sksmul _ _ (hs _ _)) (sksmul _ _ (hs _ _))
    have sumf : (∑ i, f i) = y := by
      funext j
      have step (i : Fin n) :
          f i j = (if i = j then t * y i else 0) -
            σ (if i = j.rev then t * y i else 0) := by
        have h := decomp (y i)
        simp only [f, Pi.add_apply, Pi.smul_apply, v, w, S, e]
        unfold A at h
        rw [← h]
        split_ifs <;> simp only [Algebra.smul_def, map_zero, map_one, map_add, map_mul, σ.commutes] <;> ring
      rw [Finset.sum_apply]
      simp only [step, Finset.sum_sub_distrib, ← map_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [hy, map_mul, map_neg, inv, mul_neg, sub_neg_eq_add, ← add_mul]
      exact congrArg (fun k => k * y j) ht |>.trans (one_mul _)
    have sums (s : Finset (Fin n)) :
        skew n (∑ i ∈ s, f i) ∧ L (∑ i ∈ s, f i) = ∑ i ∈ s, L (f i) := by
      induction s using Finset.induction_on with
      | empty =>
        have h0 : skew n 0 := by intro i; simp
        exact ⟨by simpa using h0, by simpa using scale 0 0 h0⟩
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        exact ⟨skadd _ _ (hf i) ih.1, by rw [plus _ _ (hf i) ih.1, ih.2]⟩
    have ly := (sums Finset.univ).2
    rw [sumf] at ly
    rw [ly]
    simp only [tr, map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hv : skew n (v i) := hs _ _
    have hw : skew n (w i) := hs _ _
    unfold f
    rw [plus _ _ (sksmul _ _ hv) (sksmul _ _ hw), scale _ _ hv, scale _ _ hw,
      map_add, map_mul (algebraMap F K), map_mul (algebraMap F K), hr, hr]
    simp only [c, tr, A, map_add, map_mul, σ.commutes]
    ring
  · intro x hx
    constructor
    · intro h i
      have hD : skew n (D x) := by
        intro j
        simp only [D, ← Fin.rev_castSucc, ← Fin.rev_succ, hx j.castSucc, hx j.succ, map_add]
        ring
      by_cases hi : D x i = 0
      · exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hi)
      let z := fun j => if i = j then t / D x i else 0
      have hz := h _ (hs n z)
      rw [formula _ _ hx (hs _ _)] at hz
      simp_rw [mul_comm (D x _) (S n z _)] at hz
      rw [symmDot _ _ hD] at hz
      simp [z, ite_mul, div_mul_cancel₀ _ hi, ht] at hz
    · intro h y hy
      rw [formula _ _ hx hy]
      simp [D, h]
