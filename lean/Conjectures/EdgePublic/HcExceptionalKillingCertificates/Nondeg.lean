import Mathlib

namespace ExKill

private theorem good_cast (D : ℤ) (bad : Finset ℕ) (hD : D ≠ 0)
    (hbad : ∀ p : ℕ, p.Prime → (p ∣ D.natAbs ↔ p ∈ bad))
    (K : Type*) [Field K] (hk : ∀ p ∈ bad, (p : K) ≠ 0) : (D : K) ≠ 0 := by
  intro hd
  have hdiv := (CharP.intCast_eq_zero_iff K (ringChar K) D).mp hd
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
  · exact hk _ ((hbad _ hp).mp (Int.natCast_dvd.mp hdiv)) (CharP.cast_eq_zero K _)
  · rw [hz, Nat.cast_zero, zero_dvd_iff] at hdiv
    exact hD hdiv

private theorem block_nonsingular {n N : ℕ} {K : Type*} [Field K]
    (T : Matrix (Fin n) (Fin n) ℤ) (hT : (T.det : K) ≠ 0)
    (ρ : Fin N → Fin n → ℤ) (hinj : Function.Injective ρ) (o : Fin N → Fin N)
    (ho : ∀ a j, ρ (o a) j = -ρ a j)
    (G : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) K)
    (hg : ∀ i j, G (.inl i) (.inl j) = (T i j : K))
    (hm : ∀ i a, G (.inl i) (.inr a) = 0 ∧ G (.inr a) (.inl i) = 0)
    (hr : ∀ a b, (∃ j, ρ b j ≠ -ρ a j) → G (.inr a) (.inr b) = 0)
    (hne : ∀ a, G (.inr a) (.inr (o a)) ≠ 0) : G.det ≠ 0 := by
  have hov : Function.Involutive o := by
    intro a
    apply hinj
    funext j
    rw [ho, ho, neg_neg]
  let R : Matrix (Fin N) (Fin N) K := fun a b => G (.inr a) (.inr b)
  let e : Equiv.Perm (Fin N) := Function.Involutive.toPerm o hov
  have hd : R.submatrix id e = Matrix.diagonal (fun a => R a (o a)) := by
    ext a b
    change R a (o b) = _
    by_cases hab : a = b
    · subst b
      rw [Matrix.diagonal_apply_eq]
    rw [Matrix.diagonal_apply_ne _ hab]
    apply hr
    by_contra! h
    apply hab
    apply hinj
    funext j
    exact (neg_injective (by rw [← ho b j, h j])).symm
  have hn : R.det ≠ 0 := by
    intro hz
    have hz' := Matrix.det_permute' e R
    rw [hd, Matrix.det_diagonal, hz, mul_zero] at hz'
    exact (Finset.prod_ne_zero_iff.mpr fun a _ => hne a) hz'
  have he : G = Matrix.fromBlocks (T.map (Int.castRingHom K)) 0 0 R := by
    ext (i | a) (j | b)
    · exact hg i j
    · exact (hm i b).1
    · exact (hm j a).2
    · rfl
  rw [he, Matrix.det_fromBlocks_zero₂₁]
  apply mul_ne_zero _ hn
  change ((Int.castRingHom K).mapMatrix T).det ≠ 0
  rw [← RingHom.map_det]
  exact hT

theorem nondeg : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ),
    let step := fun U : Finset (Fin n → Int) =>
      U ∪ Finset.univ.biUnion (fun i : Fin n => U.image (fun r => fun j => r j - r i * C i j))
    let Φ := Nat.iterate step 240 (Finset.univ.image (fun i : Fin n => C i))
    let T : Matrix (Fin n) (Fin n) Int := fun i j => ∑ r ∈ Φ, r i * r j
    let h := fun i => T i i / 2
    ∀ bad : Finset ℕ,
    (T.det * C.det * (∏ i, h i) ≠ 0) →
    (∀ p : Nat, p.Prime → (p ∣ (T.det * C.det * (∏ i, h i)).natAbs ↔ p ∈ bad)) →
    ∀ (𝕜 : Type*) [Field 𝕜], (∀ p ∈ bad, (p : 𝕜) ≠ 0) →
      ∀ (N : Nat) (ρ : Fin N → Fin n → Int), Function.Injective ρ →
      ∀ (o : Fin N → Fin N),
      (∀ a j, ρ (o a) j = -ρ a j) →
      ∀ G : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜 ,
      (∀ i j, G (Sum.inl i) (Sum.inl j) = (T i j : 𝕜)) →
      (∀ i a, G (Sum.inl i) (Sum.inr a) = 0 ∧ G (Sum.inr a) (Sum.inl i) = 0) →
      (∀ a b, (∃ j, ρ b j ≠ -ρ a j) → G (Sum.inr a) (Sum.inr b) = 0) →
      (∀ a, ∃ i, ρ a ∈ Nat.iterate step 240 {C i} ∧ G (Sum.inr a) (Sum.inr (o a)) = (h i : 𝕜)) →
      G.det ≠ 0 ∧
      (∀ (F : Type*) [Field F] (ι : F →+* 𝕜)
        (A : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) F)
        (Z : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜),
        Z.det ≠ 0 → A.map ι = Z.transpose * G * Z → A.det ≠ 0) ∧
      (∀ A B : Matrix (Fin n) (Fin n) Int, A * B = C →
        let Z : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜 := Matrix.fromBlocks (A.map (Int.castRingHom 𝕜)) 0 0 1
        (Z.transpose * G * Z).det ≠ 0) := by
  intro n C step Φ T h bad hD hbad K _ hk N ρ hinj o ho G hg hm hr hp
  have hd := good_cast _ bad hD hbad K hk
  rw [Int.cast_mul, Int.cast_mul, Int.cast_prod] at hd
  have ht := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).1
  have hc := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).1).2
  have hh := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hd).2
  have hG : G.det ≠ 0 := by
    apply block_nonsingular T ht ρ hinj o ho G hg hm hr
    intro a
    obtain ⟨i, _, hi⟩ := hp a
    rw [hi]
    exact hh i (Finset.mem_univ _)
  have cong_det (Z : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) K)
      (hz : Z.det ≠ 0) : (Z.transpose * G * Z).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hz hG) hz
  refine ⟨hG, ?_, ?_⟩
  · intro F _ ι A Z hz he ha
    apply cong_det Z hz
    rw [← he]
    change (ι.mapMatrix A).det = 0
    rw [← RingHom.map_det, ha, map_zero]
  · intro A B hab Z
    apply cong_det
    dsimp only [Z]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    change ((Int.castRingHom K).mapMatrix A).det ≠ 0
    rw [← RingHom.map_det]
    rw [← hab, Matrix.det_mul, Int.cast_mul] at hc
    exact (mul_ne_zero_iff.mp hc).1

end ExKill
