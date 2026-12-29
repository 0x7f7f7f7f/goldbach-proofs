import Mathlib

namespace Rect
theorem box (r M : ℕ) (δ : Fin r → ℕ) (_hr : 2 ≤ r) (_hm : r < M)
    (ha : Antitone δ) (hb : ∀ i, δ i ≤ M) :
    ∃ L : Fin r → ℕ, Antitone L ∧ (∀ i, δ i ≤ L i ∧ L i ≤ M ∧ M ≤ L i + (i.val + 1) ∧ Even (L i - δ i)) := by
  clear _hr _hm
  induction r generalizing M with
  | zero => exact ⟨δ,ha,fun i => Fin.elim0 i⟩
  | succ r ih =>
    let t := M - (M - δ 0) % 2
    have ht : δ 0 ≤ t ∧ t ≤ M ∧ M ≤ t + 1 ∧ Even (t - δ 0) := by
      have := hb 0
      rw [Nat.even_iff]
      unfold t
      omega
    obtain ⟨L,hL,h⟩ := ih t (fun i => δ i.succ)
      (fun _ _ hij => ha (Fin.succ_le_succ_iff.mpr hij))
      (fun i => (ha (Fin.zero_le i.succ)).trans ht.1)
    refine ⟨Fin.cons t L,?_,?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa using (h j).2.1
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j => simpa using hL (Fin.succ_le_succ_iff.mp hij)
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ht
      | succ i =>
        simp only [Fin.cons_succ, Fin.val_succ]
        obtain ⟨h1,h2,h3,h4⟩ := h i
        exact ⟨h1,h2.trans ht.2.1,by omega,h4⟩
end Rect

theorem Conjectures.LanglandsBridges.NearRectangleAlternant : (by
  classical
  exact
    ∀ (r M : ℕ) (δ : Fin r → ℕ), 2 ≤ r → r < M →
      Antitone δ → (∀ i, δ i ≤ M) →
      ∃ L : Fin r → ℕ,
        Antitone L ∧
        (∀ i, δ i ≤ L i ∧ L i ≤ M ∧ M ≤ L i + (i.val + 1) ∧ Even (L i - δ i)) ∧
        (let x : Equiv.Perm (Fin r) → Fin r → ℤ :=
           fun σ i => ((L i : ℤ) - (i.val : ℤ)) -
             ((δ (σ i) : ℤ) - ((σ i).val : ℤ))
         let q : (Fin r → ℤ) → ℤ := fun a => ∑ i, (a i) ^ 2
         (∀ σ : Equiv.Perm (Fin r),
           q (x 1) + (∑ i, ((i.val : ℤ) - ((σ i).val : ℤ)) ^ 2) ≤ q (x σ)) ∧
         ∀ f : (Fin r → ℤ) → ℤ, (∀ a, q (x 1) < q a → f a = 0) →
           (∑ σ : Equiv.Perm (Fin r),
             ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * f (x σ)) = f (x 1))) := by
  classical
  intro r M δ hr hm ha hb
  obtain ⟨L,hL,hb'⟩ := Rect.box r M δ hr hm ha hb
  refine ⟨L,hL,hb',?_⟩
  intro x q
  have bound (σ : Equiv.Perm (Fin r)) :
      q (x 1) + (∑ i, ((i.val : ℤ) - ((σ i).val : ℤ)) ^ 2) ≤ q (x σ) := by
    let F := fun i => (L i : ℤ)
    let D := fun i => (δ i : ℤ)
    let I := fun i : Fin r => -(i.val : ℤ)
    let H := fun i => D i + I i
    let B := fun i => (D i)^2 + 2 * I i * D i
    have hf : Antitone F := fun i j hij => Int.ofNat_le.mpr (hL hij)
    have hd : Antitone D := fun i j hij => Int.ofNat_le.mpr (ha hij)
    have hi : Antitone I := fun i j hij => neg_le_neg (Int.ofNat_le.mpr (Fin.le_def.mp hij))
    have hh : Antitone H := fun i j hij => add_le_add (hd hij) (hi hij)
    have a := (hf.monovary hh).sum_mul_comp_perm_le_sum_mul (σ := σ)
    have b := (hi.monovary hd).sum_mul_comp_perm_le_sum_mul (σ := σ)
    have e : q (x σ) - q (x 1) - (∑ i, ((i.val : ℤ) - ((σ i).val : ℤ)) ^ 2) =
        2 * ((∑ i, F i * H i) - ∑ i, F i * H (σ i)) +
        2 * ((∑ i, I i * D i) - ∑ i, I i * D (σ i)) +
        ((∑ i, B (σ i)) - ∑ i, B i) := by
      unfold q
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [x,F,H,D,B,I,Equiv.Perm.one_apply]
      ring
    rw [Equiv.sum_comp σ B] at e
    linarith only [e,a,b]
  refine ⟨bound, fun f hf => ?_⟩
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · simp
  · intro σ _ hσ
    obtain ⟨i,hi⟩ := not_forall.mp (mt Equiv.Perm.ext hσ)
    have hn : (i.val : ℤ) ≠ (σ i).val := by
      intro he
      exact hi (Fin.ext (Int.ofNat_injective he).symm)
    have hp : 0 < ∑ j, ((j.val : ℤ) - ((σ j).val : ℤ)) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)⟩
    rw [hf _ (lt_of_lt_of_le (lt_add_of_pos_right _ hp) (bound σ)),mul_zero]
  · simp
