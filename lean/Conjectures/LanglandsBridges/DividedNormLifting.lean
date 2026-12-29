import Mathlib

theorem Conjectures.LanglandsBridges.DividedNormLifting : (by
  classical
  exact
    ∀ (R : Type*) [CommRing R] (T N κ : R),
      let F : R × R → R := fun x => x.2 - κ * (x.1 ^ 2 + T * x.1 * x.2 + N * x.2 ^ 2)
      let h : R × R → R := fun x => 1 - κ * (T * x.1 + 2 * N * x.2)
      let k : R × R → R := fun x => κ * (2 * x.1 + T * x.2)
      let M : R × R → R × R → R × R := fun x y =>
        (h x * y.1 - N * k x * y.2, k x * y.1 + (h x + T * k x) * y.2)
      let D : R × R → R := fun x => h x ^ 2 + T * h x * k x + N * k x ^ 2
      (∀ x, D x = 1 + κ * (T ^ 2 - 4 * N) * F x) ∧
      (∀ x y, F (x + M x y) = F x + D x * F y) ∧
      ∀ I : Ideal R, I ^ 2 = ⊥ →
        ∀ x : R × R, F x ∈ I → ∀ z : R × R,
          ((F z = 0 ∧ z.1 - x.1 ∈ I ∧ z.2 - x.2 ∈ I) ↔
            (∃! r : R, r ∈ I ∧ z = x + M x (r, -(F x))))) := by
  intro R _ T N κ F h k M D
  have det (x : R × R) : D x = 1 + κ * (T ^ 2 - 4 * N) * F x := by
    dsimp only [D, h, k, F]
    ring
  have shift (x y : R × R) :
      F (x + y) = F x + h x * y.2 - k x * y.1 -
        κ * (y.1 ^ 2 + T * y.1 * y.2 + N * y.2 ^ 2) := by
    dsimp [F, h, k]
    ring
  have comp (x y : R × R) : F (x + M x y) = F x + D x * F y := by
    rw [shift]
    change F x + h x * (k x * y.1 + (h x + T * k x) * y.2) -
      k x * (h x * y.1 - N * k x * y.2) -
      κ * ((h x * y.1 - N * k x * y.2) ^ 2 +
        T * (h x * y.1 - N * k x * y.2) * (k x * y.1 + (h x + T * k x) * y.2) +
        N * (k x * y.1 + (h x + T * k x) * y.2) ^ 2) =
      F x + (h x ^ 2 + T * h x * k x + N * k x ^ 2) *
        (y.2 - κ * (y.1 ^ 2 + T * y.1 * y.2 + N * y.2 ^ 2))
    ring
  refine ⟨det, comp, ?_⟩
  intro I hI x hx z
  have vanish {a b : R} (ha : a ∈ I) (hb : b ∈ I) : a * b = 0 := by
    have e : a * b ∈ I * I := Ideal.mul_mem_mul ha hb
    rwa [← pow_two, hI, Ideal.mem_bot] at e
  have quad {a b : R} (ha : a ∈ I) (hb : b ∈ I) :
      a ^ 2 + T * a * b + N * b ^ 2 = 0 := by
    rw [pow_two, pow_two, mul_assoc T, vanish ha ha, vanish ha hb, vanish hb hb]
    simp
  have fixD {a : R} (ha : a ∈ I) : D x * a = a := by
    rw [det, add_mul, one_mul, mul_assoc _ (F x), vanish hx ha, mul_zero, add_zero]
  let A (y : R × R) := (h x + T * k x) * y.1 + N * k x * y.2
  let B (y : R × R) := h x * y.2 - k x * y.1
  have left (y : R × R) : A (M x y) = D x * y.1 := by
    dsimp only [A, M, D]
    ring
  have right (y : R × R) : M x (A y, B y) = (D x * y.1, D x * y.2) := by
    apply Prod.ext <;> dsimp only [A, B, M, D] <;> ring
  constructor
  · rintro ⟨hz, hu, hv⟩
    let y := z - x
    have hu' : y.1 ∈ I := hu
    have hv' : y.2 ∈ I := hv
    have hy : x + y = z := by dsimp only [y]; abel
    have hb : B y = -F x := by
      have e := shift x y
      rw [hy, hz, quad hu' hv', mul_zero, sub_zero] at e
      dsimp only [B]
      linear_combination -e
    refine ⟨A y, ⟨I.add_mem (I.mul_mem_left _ hu') (I.mul_mem_left _ hv'), ?_⟩, ?_⟩
    · rw [← hb, right, fixD hu', fixD hv']
      exact hy.symm
    · rintro r ⟨hr, he⟩
      have ey : y = M x (r, -F x) := by
        dsimp only [y]
        rw [he, add_sub_cancel_left]
      rw [ey, left]
      exact (fixD hr).symm
  · rintro ⟨r, ⟨hr, rfl⟩, _⟩
    have hn := I.neg_mem hx
    have ef : F (r, -F x) = -F x := by
      change -F x - κ * (r ^ 2 + T * r * -F x + N * (-F x) ^ 2) = -F x
      rw [quad hr hn, mul_zero, sub_zero]
    refine ⟨by rw [comp, ef, fixD hn, add_neg_cancel], ?_, ?_⟩
    · change x.1 + (h x * r - N * k x * -F x) - x.1 ∈ I
      rw [add_sub_cancel_left]
      exact I.sub_mem (I.mul_mem_left _ hr) (I.mul_mem_left _ hn)
    · change x.2 + (k x * r + (h x + T * k x) * -F x) - x.2 ∈ I
      rw [add_sub_cancel_left]
      exact I.add_mem (I.mul_mem_left _ hr) (I.mul_mem_left _ hn)
