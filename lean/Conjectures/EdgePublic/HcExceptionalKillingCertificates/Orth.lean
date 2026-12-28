import Mathlib

namespace ExKill

private theorem small_weight {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0)
    (h₃ : (3 : K) ≠ 0) {m : ℤ} (hm : m ≠ 0) (hb : m.natAbs ≤ 4) : (m : K) ≠ 0 := by
  have h₄ : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h₂ h₂
  have lo : -4 ≤ m := by omega
  have hi : m ≤ 4 := by omega
  interval_cases m <;> norm_num [h₂, h₃, h₄] at *

private theorem orth_weights {K I : Type*} [Field K] [Fintype I] [DecidableEq I]
    (D X Y : Matrix I I K) {x y : K} (hx : D * X - X * D = x • X)
    (hy : D * Y - Y * D = y • Y) (hn : x + y ≠ 0) : Matrix.trace (X * Y) = 0 := by
  apply (mul_eq_zero.mp (show (x + y) * Matrix.trace (X * Y) = 0 from ?_)).resolve_left hn
  have he : D * (X * Y) - X * Y * D = x • (X * Y) + y • (X * Y) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hx, ← hy, sub_mul, mul_sub,
      mul_assoc D X Y, mul_assoc X D Y, mul_assoc X Y D]
    abel
  rw [add_mul, ← smul_eq_mul, ← smul_eq_mul (a := y), ← Matrix.trace_smul,
    ← Matrix.trace_smul, ← Matrix.trace_add, ← he, Matrix.trace_sub, Matrix.trace_mul_comm D,
    sub_self]

theorem orth : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℤ),
    let step := fun U : Finset (Fin n → Int) =>
      U ∪ Finset.univ.biUnion (fun i : Fin n => U.image (fun r => fun j => r j - r i * C i j))
    let Φ := Nat.iterate step 240 (Finset.univ.image (fun i : Fin n => C i))
    let T : Matrix (Fin n) (Fin n) Int := fun i j => ∑ r ∈ Φ, r i * r j
    let _h := fun i => T i i / 2
    (∀ x ∈ Φ, ∃ j, x j ≠ 0 ∧ (x j).natAbs ≤ 4) →
    (∀ x ∈ Φ, ∀ y ∈ Φ, (∃ j, y j ≠ -x j) → ∃ j, x j + y j ≠ 0 ∧ (x j + y j).natAbs ≤ 4) →
    ∀ (𝕜 : Type*) [Field 𝕜], (2 : 𝕜) ≠ 0 → (3 : 𝕜) ≠ 0 →
      ∀ (N : Nat) (ρ : Fin N → Fin n → Int), Function.Injective ρ →
      (∀ r : (Fin n → Int), r ∈ Φ ↔ ∃ a, ρ a = r) →
      ∀ ad : (Fin n ⊕ Fin N) → Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜,
      (∀ x y z, ad x y z = -ad z y x) →
      (∀ x y, ad x * ad y - ad y * ad x = ∑ z, (ad x z y) • ad z) →
      (∀ i x y, ad (Sum.inl i) x y =
        if x = y then (match x with | Sum.inl _ => 0 | Sum.inr a => (ρ a i : 𝕜)) else 0) →
      let G : Matrix (Fin n ⊕ Fin N) (Fin n ⊕ Fin N) 𝕜 := fun x y => Matrix.trace (ad x * ad y)
      (∀ i j, G (Sum.inl i) (Sum.inl j) = (T i j : 𝕜)) ∧
      (∀ i a, G (Sum.inl i) (Sum.inr a) = 0 ∧ G (Sum.inr a) (Sum.inl i) = 0) ∧
      (∀ a b, (∃ j, ρ b j ≠ -ρ a j) → G (Sum.inr a) (Sum.inr b) = 0) := by
  intro n C step Φ T _h hroot hpair K _ h₂ h₃ N ρ hinj hr ad _hanti hcomm hd G
  clear_value Φ
  have hmem (a : Fin N) : ρ a ∈ Φ := (hr _).mpr ⟨a, rfl⟩
  let w (i : Fin n) : Fin n ⊕ Fin N → K := Sum.elim (fun _ => 0) (fun a => (ρ a i : K))
  have hdiag (i : Fin n) : ad (.inl i) = Matrix.diagonal (w i) := by
    ext x y
    rw [hd, Matrix.diagonal_apply]
    cases x <;> rfl
  have hw (i : Fin n) (x : Fin n ⊕ Fin N) :
      ad (.inl i) * ad x - ad x * ad (.inl i) = w i x • ad x := by
    rw [hcomm]
    simp [hdiag, Matrix.diagonal_apply, ite_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change Matrix.trace (ad (.inl i) * ad (.inl j)) = (∑ r ∈ Φ, r i * r j : ℤ)
    rw [hdiag, hdiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      zero_add, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_bij (fun a _ => ρ a) (fun a _ => hmem a)
      (fun _ _ _ _ e => hinj e) ?_ (fun _ _ => rfl)
    intro r h
    obtain ⟨a, rfl⟩ := (hr r).mp h
    exact ⟨a, Finset.mem_univ _, rfl⟩
  · intro i a
    obtain ⟨j, hn, hb⟩ := hroot _ (hmem a)
    have h : w j (.inl i) + w j (.inr a) ≠ 0 := by
      change 0 + (ρ a j : K) ≠ 0
      rw [zero_add]
      exact small_weight h₂ h₃ hn hb
    have hz := orth_weights _ _ _ (hw j (.inl i)) (hw j (.inr a)) h
    exact ⟨hz, (Matrix.trace_mul_comm _ _).trans hz⟩
  · intro a b hab
    obtain ⟨j, hn, hb⟩ := hpair _ (hmem a) _ (hmem b) hab
    apply orth_weights _ _ _ (hw j (.inr a)) (hw j (.inr b))
    change (ρ a j : K) + (ρ b j : K) ≠ 0
    rw [← Int.cast_add]
    exact small_weight h₂ h₃ hn hb

end ExKill
