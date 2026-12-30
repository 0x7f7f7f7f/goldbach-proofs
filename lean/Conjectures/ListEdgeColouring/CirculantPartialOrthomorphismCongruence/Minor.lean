import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Defs

noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]

/- Following Sebastian Sonntag, PROOF_OMEGA. The adjacent swaps move row b
   to the second position, keeping the other rows in increasing order. -/
private theorem small_ne {x y : ℕ} (hx : x < p) (hy : y < p) (hne : x ≠ y) :
    (x : ZMod p) ≠ (y : ZMod p) := by
  rwa [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem row_order (b : ℕ) (hb : 1 ≤ b) (hlt : b < p) :
    ∃ P : Perm (ZMod p), P 0 = 0 ∧ P 1 = (b : ZMod p) ∧
      (∀ i : Fin (p-2), P (dom i) = cod b i) ∧
      ((Perm.sign P : ℤ) : ℂ) = (-1 : ℂ)^(b-1) := by
  induction b, hb using Nat.le_induction with
  | base =>
    refine ⟨1, rfl, by simp, ?_, by simp⟩
    intro i
    simp [cod, dom]
  | succ b hb ih =>
    obtain ⟨P,h0,h1,hc,hs⟩ := ih (by omega)
    have ht : (b : ZMod p) ≠ ((b+1 : ℕ) : ZMod p) :=
      small_ne (by omega) hlt (by omega)
    refine ⟨swap (b : ZMod p) ((b+1 : ℕ) : ZMod p) * P, ?_, ?_, ?_, ?_⟩
    · rw [Perm.mul_apply, h0]
      apply swap_apply_of_ne_of_ne
      · simpa only [Nat.cast_zero] using small_ne (p := p) (x := 0) (y := b) (by omega) (by omega) (by omega)
      · simpa only [Nat.cast_zero] using small_ne (x := 0) (by omega) hlt (by omega)
    · rw [Perm.mul_apply, h1, swap_apply_left]
    · intro i
      rw [Perm.mul_apply, hc]
      by_cases hl : i.val+1 < b
      · rw [cod, ite_eq_left hl, cod, ite_eq_left (by omega)]
        exact swap_apply_of_ne_of_ne
          (small_ne (by omega) (by omega) (by omega)) (small_ne (by omega) hlt (by omega))
      by_cases he : i.val+1 = b
      · rw [cod, ite_eq_right hl, cod, ite_eq_left (by omega), show i.val+2 = b+1 by omega,
          he, swap_apply_right]
      · rw [cod, ite_eq_right hl, cod, ite_eq_right (by omega)]
        exact swap_apply_of_ne_of_ne
          (small_ne (by omega) (by omega) (by omega)) (small_ne (by omega) hlt (by omega))
    · rw [map_mul, Perm.sign_swap ht, Units.val_mul, Int.cast_mul, hs,
        show b+1-1 = (b-1)+1 by omega, pow_succ]
      simp [mul_comm]

private theorem col_order :
    ∃ E : (Bool ⊕ Fin (p-2)) ≃ ZMod p, E (.inl false) = 0 ∧ E (.inl true) = 1 ∧
      ∀ i : Fin (p-2), E (.inr i) = dom i := by
  let f : Bool ⊕ Fin (p-2) → ZMod p := Sum.elim (fun j => if j then 1 else 0) dom
  have h : Function.Bijective f := by
    refine (Fintype.bijective_iff_surjective_and_card f).2 ⟨?_, ?_⟩
    · intro z
      have hz := z.val_lt
      by_cases h0 : z.val = 0
      · refine ⟨.inl false, ?_⟩
        simpa [h0, f] using ZMod.natCast_zmod_val z
      by_cases h1 : z.val = 1
      · refine ⟨.inl true, ?_⟩
        simpa [h1, f] using ZMod.natCast_zmod_val z
      refine ⟨.inr ⟨z.val-2, by omega⟩, ?_⟩
      change ((z.val-2+2 : ℕ) : ZMod p) = z
      rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    · have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
      rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, ZMod.card]
      omega
  exact ⟨Equiv.ofBijective f h, rfl, rfl, fun _ => rfl⟩

private theorem block_det (b : ℕ) (σ P : Perm (ZMod p)) (h0 : P 0 = 0)
    (h1 : P 1 = (b : ZMod p)) (hc : ∀ i : Fin (p-2), P (dom i) = cod b i) :
    ((Perm.sign P : ℤ) : ℂ) * (mat (atom (0 : ZMod p)) (atom (b : ZMod p)) σ).det =
    (Matrix.of fun j i : Fin (p-2) => atom (dom i + σ (dom i)) (cod b j)).det := by
  obtain ⟨E, e0, e1, ec⟩ := col_order (p := p)
  let M := mat (atom (0 : ZMod p)) (atom (b : ZMod p)) σ
  let B := Matrix.of fun (j : Bool) (i : Fin (p-2)) => M (P (E (.inl j))) (dom i)
  let D := Matrix.of fun j i : Fin (p-2) => atom (dom i + σ (dom i)) (cod b j)
  have left (r : Bool ⊕ Fin (p-2)) (j : Bool) :
      M (P (E r)) (E (.inl j)) = if r = .inl j then 1 else 0 := by
    cases j
    · have he : P (E r) = 0 ↔ r = .inl false := by
        calc P (E r) = 0 ↔ P (E r) = P (E (.inl false)) := by rw [e0, h0]
          _ ↔ _ := by simp
      simp [M, mat, e0, atom, he]
    · have he : P (E r) = (b : ZMod p) ↔ r = .inl true := by
        calc P (E r) = (b : ZMod p) ↔ P (E r) = P (E (.inl true)) := by rw [e1, h1]
          _ ↔ _ := by simp
      simp [M, mat, e1, atom, he]
  have heq : (M.submatrix P id).submatrix E E =
      Matrix.fromBlocks (1 : Matrix Bool Bool ℂ) B 0 D := by
    ext r c
    cases r with
    | inl j =>
      cases c with
      | inl i =>
        change M (P (E (.inl j))) (E (.inl i)) = (1 : Matrix Bool Bool ℂ) j i
        simp [left, Matrix.one_apply]
      | inr i =>
        change M (P (E (.inl j))) (E (.inr i)) = M (P (E (.inl j))) (dom i)
        rw [ec]
    | inr j =>
      cases c with
      | inl i =>
        change M (P (E (.inr j))) (E (.inl i)) = 0
        simp [left]
      | inr i =>
        have d0 : dom i ≠ (0 : ZMod p) := by rw [← ec, ← e0]; simp
        have d1 : dom i ≠ (1 : ZMod p) := by rw [← ec, ← e1]; simp
        change M (P (E (.inr j))) (E (.inr i)) = D j i
        rw [ec, ec, hc]
        simp [M, mat, d0, d1, D]
  change ((Perm.sign P : ℤ) : ℂ) * M.det = D.det
  rw [← Matrix.det_permute, ← Matrix.det_submatrix_equiv_self E, heq,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

theorem minor (ho : Odd p) (b : ℕ) (hb : 1 ≤ b) (hlt : b < p) :
    ∃ e : ℂ, e ≠ 0 ∧ (b = 1 → e = 1) ∧ (b = p-1 → e = -1) ∧
      ∀ σ : Perm (ZMod p),
        (mat (atom (0 : ZMod p)) (atom (b : ZMod p)) σ).det =
        ∑ τ : Perm (Fin (p-2)),
          if (∀ i : Fin (p-2), σ (dom i) = cod b (τ i) - dom i) then
             e * ((Perm.sign τ : ℤ) : ℂ) else 0 := by
  obtain ⟨P,h0,h1,hc,hs⟩ := row_order b hb hlt
  let e : ℂ := (-1 : ℂ)^(b-1)
  refine ⟨e, by unfold e; exact pow_ne_zero _ (by norm_num), ?_, ?_, ?_⟩
  · intro h
    simp [e, h]
  · intro h
    have hd : Odd (b-1) := by
      obtain ⟨k,hk⟩ := ho
      exact ⟨k-1, by omega⟩
    exact hd.neg_one_pow
  intro σ
  have hsquare : e * e = 1 := by
    unfold e
    rw [← mul_pow]
    simp
  have hdet := block_det b σ P h0 h1 hc
  rw [hs] at hdet
  let M := mat (atom (0 : ZMod p)) (atom (b : ZMod p)) σ
  have hm : M.det = e * (e * M.det) := by rw [← mul_assoc, hsquare, one_mul]
  rw [hm, hdet, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro τ _
  simp only [Matrix.of_apply]
  by_cases h : ∀ i : Fin (p-2), σ (dom i) = cod b (τ i) - dom i
  · rw [ite_eq_left h]
    have he (i : Fin (p-2)) : cod b (τ i) = dom i + σ (dom i) := by
      rw [h i, add_sub_cancel]
    simp [atom, he]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i,hi⟩ := h
    have hn : cod b (τ i) ≠ dom i + σ (dom i) := by
      intro he
      apply hi
      rw [he, add_sub_cancel_left]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [atom, hn]), mul_zero, mul_zero]

end OrthoP
