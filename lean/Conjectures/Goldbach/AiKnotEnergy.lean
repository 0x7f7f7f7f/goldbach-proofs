import Mathlib

private noncomputable def knotStep (t : ℝ) : ℝ := 1 - 1 / (4 * (1 + t))

private noncomputable def knotC (k : ℕ) : ℝ := knotStep^[k] 1

private lemma knotC_succ (k : ℕ) :
    knotC (k + 1) = 1 - 1 / (4 * (1 + knotC k)) := by
  simp [knotC, knotStep, Function.iterate_succ_apply']

private lemma knotC_pos : ∀ k : ℕ, 0 < knotC k
  | 0 => by simp [knotC]
  | k + 1 => by
    rw [knotC_succ]
    have hk : 0 < knotC k := knotC_pos k
    have hden : 1 < 4 * (1 + knotC k) := by linarith
    have hdiv : 1 / (4 * (1 + knotC k)) < 1 := by
      rw [div_lt_one (by linarith)]
      exact hden
    linarith

private lemma knot_sum_ge : ∀ (k : ℕ) (y : ℕ → ℝ), y 0 = 0 →
    knotC k * (y (k + 1)) ^ 2 ≤
      ∑ i ∈ Finset.range (k + 1), ((y i) ^ 2 + y i * y (i + 1) + (y (i + 1)) ^ 2)
  | 0, y, hy0 => by
    simp [knotC, hy0]
  | k + 1, y, hy0 => by
    rw [Finset.sum_range_succ, knotC_succ]
    have ih := knot_sum_ge k y hy0
    have hk : 0 < knotC k := knotC_pos k
    have hden : 0 < 4 * (1 + knotC k) := by linarith
    have hsq : 0 ≤ (2 * (1 + knotC k) * y (k + 1) + y (k + 2)) ^ 2 := sq_nonneg _
    have hdiff :
        knotC k * (y (k + 1)) ^ 2 +
          ((y (k + 1)) ^ 2 + y (k + 1) * y (k + 2) + (y (k + 2)) ^ 2) -
          (1 - 1 / (4 * (1 + knotC k))) * (y (k + 2)) ^ 2 =
        (2 * (1 + knotC k) * y (k + 1) + y (k + 2)) ^ 2 / (4 * (1 + knotC k)) := by
      field_simp [hden.ne']
      ring
    linarith [div_nonneg hsq hden.le]

private lemma knot_sum_eq_exists : ∀ (k : ℕ) (X : ℝ),
    ∃ y : ℕ → ℝ, y 0 = 0 ∧ y (k + 1) = X ∧
      ∑ i ∈ Finset.range (k + 1), ((y i) ^ 2 + y i * y (i + 1) + (y (i + 1)) ^ 2) =
        knotC k * X ^ 2
  | 0, X => by
    refine ⟨fun i => if i = 0 then 0 else X, ?_, ?_, ?_⟩ <;> simp [knotC]
  | k + 1, X => by
    have hk : 0 < knotC k := knotC_pos k
    have h1 : 0 < 1 + knotC k := by linarith
    let u : ℝ := -X / (2 * (1 + knotC k))
    obtain ⟨y0, hy0_zero, hy0_end, hy0_sum⟩ := knot_sum_eq_exists k u
    let y : ℕ → ℝ := fun i => if i = k + 2 then X else y0 i
    refine ⟨y, ?_, ?_, ?_⟩
    · simp [y, hy0_zero]
    · simp [y]
    · rw [Finset.sum_range_succ]
      have hcongr :
          ∑ i ∈ Finset.range (k + 1), ((y i) ^ 2 + y i * y (i + 1) + (y (i + 1)) ^ 2) =
            ∑ i ∈ Finset.range (k + 1), ((y0 i) ^ 2 + y0 i * y0 (i + 1) + (y0 (i + 1)) ^ 2) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i < k + 1 := Finset.mem_range.mp hi
        simp [y, show i ≠ k + 2 by omega, show i ≠ k + 1 by omega]
      rw [hcongr, hy0_sum, knotC_succ]
      have hy_k1 : y (k + 1) = u := by simp [y, hy0_end]
      have hy_k2 : y (k + 2) = X := by simp [y]
      rw [hy_k1, hy_k2]
      dsimp only [u]
      field_simp [h1.ne']
      ring

theorem Conjectures.Goldbach.AiKnotEnergy : (by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    let R : ℕ → ℝ := fun i => (((Finset.range (2*i+1)).filter fun p =>
      Nat.Prime p ∧ Nat.Prime (2*i-p)).card : ℝ)
    let E := fun b : ℕ → ℝ =>
      let x := fun i => if i = 0 ∨ i = 2*n then (0 : ℝ) else R i - b i
      ∑ i ∈ Finset.range (2*n), ((x i)^2 + x i * x (i+1) + (x (i+1))^2)
    let c : ℝ := (fun t : ℝ => 1 - 1 / (4*(1+t)))^[n-1] 1
    ∀ a : ℝ, 0 < a →
      IsLeast {v : ℝ | ∃ b : ℕ → ℝ, b n = a ∧ E b = v} (2*c*(R n-a)^2) ∧
      (∀ b : ℕ → ℝ, b n = a → E b < 2*c*a^2 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = 2*n)) := by
  classical
  intro n hn R E c a _ha
  have hk_eq : n - 1 + 1 = n := by omega
  have hc_eq : c = knotC (n - 1) := rfl
  have hlow : ∀ b : ℕ → ℝ, b n = a → 2 * c * (R n - a) ^ 2 ≤ E b := by
    intro b hbn
    let x : ℕ → ℝ := fun i => if i = 0 ∨ i = 2 * n then 0 else R i - b i
    have hxn : x n = R n - a := by
      simp [x, show n ≠ 0 by omega, show n ≠ 2 * n by omega, hbn]
    have hx0 : x 0 = 0 := by simp [x]
    have hx2n : x (2 * n) = 0 := by simp [x]
    have hsplit : E b =
        (∑ i ∈ Finset.range n, ((x i) ^ 2 + x i * x (i + 1) + (x (i + 1)) ^ 2)) +
        (∑ i ∈ Finset.range n, ((x (n + i)) ^ 2 + x (n + i) * x (n + i + 1) + (x (n + i + 1)) ^ 2)) := by
      change ∑ i ∈ Finset.range (2 * n), ((x i) ^ 2 + x i * x (i + 1) + (x (i + 1)) ^ 2) = _
      rw [show 2 * n = n + n by omega, Finset.sum_range_add]
    have hleft : c * (R n - a) ^ 2 ≤
        ∑ i ∈ Finset.range n, ((x i) ^ 2 + x i * x (i + 1) + (x (i + 1)) ^ 2) := by
      have h := knot_sum_ge (n - 1) x hx0
      rw [hk_eq, hxn] at h
      rwa [hc_eq]
    have hright_eq :
        ∑ i ∈ Finset.range n, ((x (n + i)) ^ 2 + x (n + i) * x (n + i + 1) + (x (n + i + 1)) ^ 2) =
        ∑ i ∈ Finset.range n,
          ((x (2 * n - i)) ^ 2 + x (2 * n - i) * x (2 * n - (i + 1)) +
            (x (2 * n - (i + 1))) ^ 2) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have h1 : n + (n - 1 - i) = 2 * n - (i + 1) := by omega
      have h2 : n + (n - 1 - i) + 1 = 2 * n - i := by omega
      rw [h2, h1]
      ring
    have hright : c * (R n - a) ^ 2 ≤
        ∑ i ∈ Finset.range n, ((x (n + i)) ^ 2 + x (n + i) * x (n + i + 1) + (x (n + i + 1)) ^ 2) := by
      rw [hright_eq]
      have h := knot_sum_ge (n - 1) (fun i => x (2 * n - i)) (by simp [hx2n])
      rw [hk_eq, show 2 * n - n = n by omega, hxn] at h
      rwa [hc_eq]
    linarith [hsplit, hleft, hright]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · obtain ⟨y, hy0, hyn, hysum⟩ := knot_sum_eq_exists (n - 1) (R n - a)
    rw [hk_eq] at hyn hysum
    let b : ℕ → ℝ := fun i =>
      if i = n then a else if i < n then R i - y i else R i - y (2 * n - i)
    refine ⟨b, by simp [b], ?_⟩
    let x : ℕ → ℝ := fun i => if i = 0 ∨ i = 2 * n then 0 else R i - b i
    have hx_left : ∀ i, i ≤ n → x i = y i := by
      intro i hi
      by_cases h0 : i = 0
      · subst h0; simp [x, hy0]
      · by_cases hnn : i = n
        · rw [hnn]; simp [x, b, show n ≠ 0 by omega, show n ≠ 2 * n by omega, hyn]
        · have hlt : i < n := by omega
          simp [x, b, h0, hnn, hlt, show i ≠ 2 * n by omega]
    have hx_right : ∀ i, n ≤ i → i ≤ 2 * n → x i = y (2 * n - i) := by
      intro i hni hi2
      by_cases h2n : i = 2 * n
      · subst h2n; simp [x, hy0]
      · by_cases hnn : i = n
        · rw [hnn]; simp [x, b, show n ≠ 0 by omega, show n ≠ 2 * n by omega,
            show 2 * n - n = n by omega, hyn]
        · have hlt : ¬ i < n := by omega
          simp [x, b, show i ≠ 0 by omega, h2n, hnn, hlt]
    have hsplit : E b =
        (∑ i ∈ Finset.range n, ((x i) ^ 2 + x i * x (i + 1) + (x (i + 1)) ^ 2)) +
        (∑ i ∈ Finset.range n, ((x (n + i)) ^ 2 + x (n + i) * x (n + i + 1) + (x (n + i + 1)) ^ 2)) := by
      change ∑ i ∈ Finset.range (2 * n), ((x i) ^ 2 + x i * x (i + 1) + (x (i + 1)) ^ 2) = _
      rw [show 2 * n = n + n by omega, Finset.sum_range_add]
    have hL : ∑ i ∈ Finset.range n, ((x i) ^ 2 + x i * x (i + 1) + (x (i + 1)) ^ 2) =
        c * (R n - a) ^ 2 := by
      rw [hc_eq, ← hysum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [hx_left i (by omega), hx_left (i + 1) (by omega)]
    have hR : ∑ i ∈ Finset.range n, ((x (n + i)) ^ 2 + x (n + i) * x (n + i + 1) + (x (n + i + 1)) ^ 2) =
        c * (R n - a) ^ 2 := by
      rw [← Finset.sum_range_reflect]
      rw [hc_eq, ← hysum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      have h1 : n + (n - 1 - i) = 2 * n - (i + 1) := by omega
      have h2 : n + (n - 1 - i) + 1 = 2 * n - i := by omega
      rw [h2, h1, hx_right (2 * n - (i + 1)) (by omega) (by omega),
          hx_right (2 * n - i) (by omega) (by omega)]
      rw [show 2 * n - (2 * n - (i + 1)) = i + 1 by omega,
          show 2 * n - (2 * n - i) = i by omega]
      ring
    linarith [hsplit, hL, hR]
  · rintro v ⟨b, hbn, rfl⟩
    exact hlow b hbn
  · intro b hbn hlt
    have hle := hlow b hbn
    have hRne : R n ≠ 0 := by
      intro hR0
      rw [hR0] at hle
      linarith
    have hcard : 0 < ((Finset.range (2 * n + 1)).filter fun p =>
        Nat.Prime p ∧ Nat.Prime (2 * n - p)).card := by
      have h0 : ((Finset.range (2 * n + 1)).filter fun p =>
          Nat.Prime p ∧ Nat.Prime (2 * n - p)).card ≠ 0 := by
        intro hz
        apply hRne
        simp [R, hz]
      omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hcard
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨p, 2 * n - p, hp.2.1, hp.2.2, by omega⟩
