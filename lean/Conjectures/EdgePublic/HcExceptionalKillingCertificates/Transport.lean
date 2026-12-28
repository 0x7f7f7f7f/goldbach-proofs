import Mathlib

namespace ExKill

private theorem simple_trace {ι : Type} [Fintype ι] {K : Type*} [Field K]
    (H E F : Matrix ι ι K) (hEF : E * F - F * E = H) (hHE : H * E - E * H = (2 : K) • E) :
    2 * (E * F).trace = (H * H).trace := by
  calc
    _ = ((H * E - E * H) * F).trace := by
      rw [hHE, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    _ = (H * (E * F - F * E)).trace := by
      rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle E H F,
        Matrix.trace_mul_cycle F E H]
    _ = _ := by rw [hEF]

private theorem conj_trace {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (P Q A B X Y : Matrix ι ι K) (u v : K) (hp : Q * P = 1) (hu : u * v = 1)
    (hx : P * A * Q = u • X) (hy : P * B * Q = v • Y) :
    (X * Y).trace = (A * B).trace := by
  calc
    _ = ((P * A * Q) * (P * B * Q)).trace := by
      rw [hx, hy, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, one_smul]
    _ = ((P * A * B) * Q).trace := by simp only [← mul_assoc, mul_assoc (P * A) Q P, hp, mul_one]
    _ = _ := by rw [Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hp, one_mul]

private theorem orbit_transport {n N : ℕ} {K : Type*}
    (C : Matrix (Fin n) (Fin n) ℤ) (ρ : Fin N → Fin n → ℤ)
    (s : Fin n → Fin N) (σ : Fin n → Equiv.Perm (Fin N))
    (hs : ∀ i j, ρ (s i) j = C i j)
    (hσ : ∀ i a j, ρ (σ i a) j = ρ a j - ρ a i * C i j)
    (g : Fin N → K) (d : Fin n → K)
    (base : ∀ i, g (s i) = d i) (inv : ∀ i a, g (σ i a) = g a) :
    let step := fun U : Finset (Fin n → Int) =>
      U ∪ Finset.univ.biUnion (fun i : Fin n => U.image (fun r => fun j => r j - r i * C i j))
    ∀ k : ℕ, ∀ r ∈ Nat.iterate step k (Finset.univ.image (fun i : Fin n => C i)),
      ∃ a i, ρ a = r ∧ r ∈ Nat.iterate step k {C i} ∧ g a = d i := by
  intro step k
  induction k with
  | zero =>
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨s i, i, funext (hs i), Finset.mem_singleton_self _, base i⟩
  | succ k ih =>
    intro r hr
    rw [Function.iterate_succ_apply'] at hr
    rcases Finset.mem_union.mp hr with hold | hnew
    · obtain ⟨a, i, ha, hi, hg⟩ := ih r hold
      refine ⟨a, i, ha, ?_, hg⟩
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union.mpr (.inl hi)
    · obtain ⟨j, hj, hr'⟩ := Finset.mem_biUnion.mp hnew
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr'
      obtain ⟨a, i, rfl, hi, hg⟩ := ih t ht
      refine ⟨σ j a, i, funext (hσ j a), ?_, (inv j a).trans hg⟩
      rw [Function.iterate_succ_apply']
      exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨j, hj, Finset.mem_image.mpr ⟨ρ a, hi, rfl⟩⟩))

private theorem orbit_result {n N : ℕ} {K : Type*}
    (C : Matrix (Fin n) (Fin n) ℤ) (ρ : Fin N → Fin n → ℤ)
    (hinj : Function.Injective ρ) (s : Fin n → Fin N) (σ : Fin n → Equiv.Perm (Fin N))
    (hs : ∀ i j, ρ (s i) j = C i j)
    (hσ : ∀ i a j, ρ (σ i a) j = ρ a j - ρ a i * C i j)
    (g : Fin N → K) (d : Fin n → K)
    (base : ∀ i, g (s i) = d i) (inv : ∀ i a, g (σ i a) = g a) :
    let step := fun U : Finset (Fin n → Int) =>
      U ∪ Finset.univ.biUnion (fun i : Fin n => U.image (fun r => fun j => r j - r i * C i j))
    ∀ k : ℕ, (∀ r, r ∈ Nat.iterate step k (Finset.univ.image (fun i : Fin n => C i)) ↔
      ∃ a, ρ a = r) →
      ∀ a, ∃ i, ρ a ∈ Nat.iterate step k {C i} ∧ g a = d i := by
  intro step k hΦ a
  have ha := (hΦ (ρ a)).mpr ⟨a, rfl⟩
  obtain ⟨b, i, hb, hi, hg⟩ := orbit_transport C ρ s σ hs hσ g d base inv k (ρ a) ha
  exact ⟨i, hi, (congrArg g (hinj hb).symm).trans hg⟩

theorem transport : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ),
    let step := fun U : Finset (Fin n → Int) =>
      U ∪ Finset.univ.biUnion (fun i : Fin n => U.image (fun r => fun j => r j - r i * C i j))
    let Φ := Nat.iterate step 240 (Finset.univ.image (fun i : Fin n => C i))
    let T : Matrix (Fin n) (Fin n) Int := fun i j => ∑ r ∈ Φ, r i * r j
    let h := fun i => T i i / 2
    (∀ i, C i i = 2) → (∀ i, 2 ∣ T i i) →
    ∀ (𝕜 : Type*) [Field 𝕜], (2 : 𝕜) ≠ 0 → (3 : 𝕜) ≠ 0 →
      ∀ (N : Nat) (ρ : Fin N → Fin n → Int), Function.Injective ρ →
      (∀ r : (Fin n → Int), r ∈ Φ ↔ ∃ a, ρ a = r) →
      ∀ (o : Fin N → Fin N) (s : Fin n → Fin N),
      (∀ a j, ρ (o a) j = -ρ a j) → (∀ i j, ρ (s i) j = C i j) →
      ∀ (σ : Fin n → Equiv.Perm (Fin N)),
      (∀ i a j, ρ (σ i a) j = ρ a j - ρ a i * C i j) →
      ∀ ad : (Fin n ⊕ Fin N) → Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜,
      (∀ x y z, ad x y z = -ad z y x) →
      (∀ x y, ad x * ad y - ad y * ad x = ∑ z, (ad x z y) • ad z) →
      (∀ i x y, ad (Sum.inl i) x y =
        if x = y then (match x with | Sum.inl _ => 0 | Sum.inr a => (ρ a i : 𝕜)) else 0) →
      (∀ i x, ad (Sum.inr (s i)) x (Sum.inr (o (s i))) = if x = Sum.inl i then 1 else 0) →
      ∀ (P Q : Fin n → Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜) (ε : Fin n → Fin N → 𝕜),
      (∀ i, P i * Q i = 1 ∧ Q i * P i = 1) →
      (∀ i x, P i * ad x * Q i = ∑ y, (P i y x) • ad y) →
      (∀ i a j, P i (Sum.inl j) (Sum.inr a) = 0) →
      (∀ i a b, P i (Sum.inr b) (Sum.inr a) = if b = σ i a then ε i a else 0) →
      (∀ i a, ε i a * ε i (o a) = 1) →
      let G : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜 := fun x y => Matrix.trace (ad x * ad y)
      (∀ i j, G (Sum.inl i) (Sum.inl j) = (T i j : 𝕜)) →
      (∀ a, ∃ i, ρ a ∈ Nat.iterate step 240 {C i} ∧ G (Sum.inr a) (Sum.inr (o a)) = (h i : 𝕜)) := by
  intro n C step Φ T h hC heven 𝕜 _ htwo _ N ρ hinj hΦ o s ho hs σ hσ ad _ hbr hdiag hroot
    P Q ε hinv hconj hzero hperm heps G hG
  let g := fun a => G (Sum.inr a) (Sum.inr (o a))
  have base : ∀ i, g (s i) = (h i : 𝕜) := by
    intro i
    have hEF : ad (.inr (s i)) * ad (.inr (o (s i))) -
        ad (.inr (o (s i))) * ad (.inr (s i)) = ad (.inl i) := by
      rw [hbr, Finset.sum_eq_single (Sum.inl i)]
      · simp [hroot]
      · intro z _ hz
        rw [hroot, ite_eq_right hz, zero_smul]
      · simp
    have hHE : ad (.inl i) * ad (.inr (s i)) - ad (.inr (s i)) * ad (.inl i) =
        (2 : 𝕜) • ad (.inr (s i)) := by
      rw [hbr, Finset.sum_eq_single (Sum.inr (s i))]
      · simp [hdiag, hs, hC]
      · intro z _ hz
        rw [hdiag, ite_eq_right hz, zero_smul]
      · simp
    apply mul_left_cancel₀ htwo
    calc
      2 * g (s i) = G (.inl i) (.inl i) := simple_trace _ _ _ hEF hHE
      _ = (T i i : 𝕜) := hG i i
      _ = 2 * (h i : 𝕜) := by
        have ht : T i i = 2 * h i := (Int.mul_ediv_cancel' (heven i)).symm
        rw [ht, Int.cast_mul, Int.cast_ofNat]
  have act : ∀ i a, P i * ad (.inr a) * Q i = ε i a • ad (.inr (σ i a)) := by
    intro i a
    rw [hconj, Finset.sum_eq_single (Sum.inr (σ i a))]
    · simp [hperm]
    · intro z _ hz
      cases z with
      | inl j => rw [hzero, zero_smul]
      | inr b =>
        rw [hperm, ite_eq_right (show b ≠ σ i a from fun hb => hz (congrArg Sum.inr hb)), zero_smul]
    · simp
  have inv : ∀ i a, g (σ i a) = g a := by
    intro i a
    have hop : o (σ i a) = σ i (o a) := by
      apply hinj
      funext j
      rw [ho, hσ, hσ, ho, ho]
      ring
    unfold g
    rw [hop]
    exact conj_trace _ _ _ _ _ _ _ _ (hinv i).2 (heps i a) (act i a) (act i (o a))
  exact orbit_result C ρ hinj s σ hs hσ g (fun i => (h i : 𝕜)) base inv 240 hΦ

end ExKill
