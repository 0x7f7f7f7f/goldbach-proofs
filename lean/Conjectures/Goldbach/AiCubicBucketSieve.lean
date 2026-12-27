import Mathlib

theorem Conjectures.Goldbach.AiCubicBucketSieve : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N → ∀ (M : Finset ℕ) (K u : ℕ),
    u + 2 ≤ K → K < M.card → (∀ m ∈ M, 2 ≤ m) →
    (∀ m ∈ M, ∀ n ∈ M, m ≠ n → Nat.Coprime m n) →
    (∀ T : Finset ℕ, T ⊆ M → T.card = K + 1 → N < ∏ m ∈ T, m) →
    let P := (Finset.Icc 2 (N - 2)).filter Nat.Prime
    let A := P ×ˢ P
    let C : ℕ → ℤ := fun m => ((A.filter fun z => (z.1 + z.2) % m = N % m).card : ℤ)
    let R : ℤ := ((A.filter fun z => z.1 + z.2 = N).card : ℤ)
    let a : ℤ := u
    let k : ℤ := K
    let r : ℤ := M.card
    (∑ i ∈ M, ∑ j ∈ M, ∑ l ∈ M, C (Nat.lcm (Nat.lcm i j) l)) -
      (2*a+1+k) * (∑ i ∈ M, ∑ j ∈ M, C (Nat.lcm i j)) +
      (a*(a+1)+k*(2*a+1)) * (∑ i ∈ M, C i) - k*a*(a+1)*(A.card : ℤ) ≤
      (r-a)*(r-a-1)*(r-k)*R) := by
  classical
  intro N n _ M K u h k _ co big P A C R a b r
  let w (z : ℕ × ℕ) (i : ℕ) : ℤ := if (z.1+z.2) % i=N % i then 1 else 0
  let t := fun z => ∑ i ∈ M, w z i
  have m (z : ℕ × ℕ) (i j : ℕ) : w z (Nat.lcm i j) = w z i * w z j := by
    have p : (z.1+z.2)  %  Nat.lcm i j = N  %  Nat.lcm i j ↔ (z.1+z.2) % i=N % i ∧ (z.1+z.2) % j=N % j := by
      change Nat.ModEq _ _ _ ↔ Nat.ModEq _ _ _ ∧ Nat.ModEq _ _ _
      simp only [Nat.modEq_iff_dvd,Int.natCast_dvd,Int.natAbs_natCast,Nat.lcm_dvd_iff]
    simp [w,p,ite_and] <;> split_ifs <;> simp_all only [not_true_eq_false]
  have c (i) : C i = ∑ z ∈ A, w z i := by simp only [C,w,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  have d (i j) : C (Nat.lcm i j) = ∑ z ∈ A, w z i * w z j := by simp_rw [c,m]
  have g (i j l) : C (Nat.lcm (Nat.lcm i j) l) = ∑ z ∈ A, w z i * w z j * w z l := by simp_rw [c,m]
  have c1 : (∑ i ∈ M, C i) = ∑ z ∈ A, t z := by simp_rw [c];rw [Finset.sum_comm]
  have c2 : (∑ i ∈ M, ∑ j ∈ M, C (Nat.lcm i j)) = ∑ z ∈ A, t z*t z := by
    simp_rw [d,Finset.sum_comm (s := M) (t := A),← Finset.mul_sum,← Finset.sum_mul]
    rfl
  have c3 : (∑ i ∈ M, ∑ j ∈ M, ∑ l ∈ M, C (Nat.lcm (Nat.lcm i j) l)) = ∑ z ∈ A, t z*t z*t z := by
    simp_rw [g,Finset.sum_comm (s := M) (t := A),← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum,← Finset.sum_mul]
    rfl
  have count : (A.card : ℤ) = ∑ _z ∈ A, (1:ℤ) := by simp
  have rr : R = ∑ z ∈ A, if z.1+z.2=N then (1:ℤ) else 0 := by simp only [R,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [c1,c2,c3,count,rr]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  by_cases E : z.1+z.2=N
  · have y : t z = r := by simp [t,w,E,r]
    rw [if_pos E,y]
    exact le_of_eq (by ring)
  rw [if_neg E,mul_zero]
  let S := M.filter fun i => (z.1+z.2) % i=N % i
  have e : t z = (S.card : ℤ) := by simp only [t,S,w,Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  have f : S.card ≤ K := by
    by_contra! j
    obtain ⟨T,v,sz⟩ := Finset.exists_subset_card_eq (show K+1 ≤ S.card by omega)
    let q := ((N:ℤ)-(z.1+z.2:ℕ)).natAbs
    have aux (U : Finset ℕ) (s : U ⊆ S) : (∏ i ∈ U,i) ∣ q := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert i U hi ih =>
        rw [Finset.prod_insert hi]
        obtain ⟨l,o⟩ := Finset.insert_subset_iff.mp s
        obtain ⟨y,p⟩ := Finset.mem_filter.mp l
        have cop : Nat.Coprime i (∏ x ∈ U,x) := Nat.Coprime.prod_right fun x hx => co _ y _ (Finset.mem_filter.mp (o hx)).1 (by rintro rfl;contradiction)
        exact cop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp p)) (ih o)
    have above := big T (v.trans (Finset.filter_subset _ _)) sz
    obtain ⟨x,y⟩ := Finset.mem_product.mp hz
    have x1 := Finset.mem_Icc.mp (Finset.mem_filter.mp x).1
    have x2 := Finset.mem_Icc.mp (Finset.mem_filter.mp y).1
    have bound := Nat.le_of_dvd (show 0 < q by unfold q;omega) (aux T v)
    unfold q at bound
    omega
  have lt : t z - b ≤ 0 := by unfold b;omega
  have pos : 0 ≤ (t z-a)*(t z-a-1) := by
    rcases le_or_gt (t z) a with l|l
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  linarith only [mul_nonpos_of_nonneg_of_nonpos pos lt]
