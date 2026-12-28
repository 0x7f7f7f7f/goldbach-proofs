import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Jump

private theorem with_space (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Module (ZMod p) G] [Finite G] :
    ∃ n : ℕ, Nat.card G = p ^ n ∧ Nonempty (G ≃+ (Fin n → ZMod p)) := by
  let e := (Module.finBasis (ZMod p) G).equivFun.toAddEquiv
  exact ⟨Module.finrank (ZMod p) G,by rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod],⟨e⟩⟩

private theorem as_space (p : ℕ) [Fact p.Prime] (G : Type) [AddCommGroup G] [Finite G]
    (hk : ∀ x : G, p • x = 0) :
    ∃ n : ℕ, Nat.card G = p ^ n ∧ Nonempty (G ≃+ (Fin n → ZMod p)) := by
  let inst : Module (ZMod p) G := AddCommGroup.zmodModule hk
  exact with_space p G

private theorem log_factor (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m ≠ 0) (n : ℕ) :
    Nat.log p (p^n*m) = Nat.log p m + n := by
  have hp := (Fact.out : p.Prime)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_right_comm, Nat.log_mul_base hp.one_lt (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm), ih,
      Nat.add_assoc, Nat.add_one]

theorem jump (p : ℕ) [Fact p.Prime] (r : ℕ) :
    let E := Fin r → ℚ_[p]
    ∀ (L Z : Submodule ℤ_[p] E),
    let mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let Q := fun (S T : Submodule ℤ_[p] E) => ↥S ⧸ (T.comap S.subtype)
    let P := mul p L
    Finite (Q L Z) →
    Nat.card (Q L Z) = Nat.card (Q L (P ⊔ Z)) * Nat.card (Q (P ⊔ Z) Z) →
    Nat.card (Q L (P ⊔ Z)) = Nat.card (Q (Z ⊓ P) (mul p Z)) →
    let b := Nat.log p (Nat.card (Q L Z))
    let c := Nat.log p (Nat.card (Q (P ⊔ Z) Z))
    c ≤ b ∧ Nonempty (Q L (P ⊔ Z) ≃+ (Fin (b-c) → ZMod p)) ∧
      Nonempty (Q (Z ⊓ P) (mul p Z) ≃+ (Fin (b-c) → ZMod p)) ∧
      Nat.card (Q (Z ⊓ P) (mul p Z)) = p^(b-c) := by
  intro E L Z mul Q P hf hcard he b c
  have hp := (Fact.out : p.Prime)
  have hn : Nat.card (Q L Z) ≠ 0 := Nat.card_pos.ne'
  rw [hcard] at hn
  have hx := left_ne_zero_of_mul hn
  have hy := right_ne_zero_of_mul hn
  have : Finite (Q L (P ⊔ Z)) := Nat.finite_of_card_ne_zero hx
  have : Finite (Q (Z ⊓ P) (mul p Z)) := Nat.finite_of_card_ne_zero (he ▸ hx)
  have pk (S T : Submodule ℤ_[p] E) (h : mul p S ≤ T) (x : Q S T) : p • x = 0 := by
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      apply h
      exact ⟨x.val,x.property,by
        change (p : ℤ_[p]) • x.val = p • x.val
        rw [Nat.cast_smul_eq_nsmul]⟩
  obtain ⟨n,hn1,eqn⟩ := as_space p (Q L (P ⊔ Z)) (pk _ _ le_sup_left)
  obtain ⟨m,hm1,eqm⟩ := as_space p (Q (Z ⊓ P) (mul p Z)) (pk _ _
    (Submodule.map_mono (show Z ⊓ P ≤ Z from inf_le_left)))
  have hm : m = n := by
    have hpow : p^m = p^n := hm1.symm.trans (he.symm.trans hn1)
    simpa only [Nat.log_pow hp.one_lt] using congrArg (Nat.log p) hpow
  subst m
  have hbc : b = c+n := by
    dsimp only [b,c]
    rw [hcard, hn1, log_factor p _ hy]
  have hh : b-c = n := by omega
  rw [hh]
  exact ⟨by omega,eqn,eqm,hm1⟩

theorem gap (h D : ℕ) (k : Fin h → ℕ) :
    ∃ b : ℕ, b + D + 1 < (h+1)*(D+1)+1 ∧ ∀ i, k i ≤ b ∨ b + D + 1 < k i := by
  by_contra! H
  have hall (x : Fin (h+1)) : ∃ i, x.val * (D+1) < k i ∧ k i ≤ (x.val+1)*(D+1) := by
    have hlt := Nat.mul_le_mul_right (D+1) x.isLt
    obtain ⟨i,hi,hj⟩ := H (x.val * (D+1)) (by rw [Nat.succ_mul] at hlt; omega)
    exact ⟨i,hi,by rw [add_mul,one_mul]; omega⟩
  choose f hf using hall
  obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have ord (i j : Fin (h+1)) (hij : i < j) : k (f i) < k (f j) :=
    (hf i).2.trans_lt ((Nat.mul_le_mul_right (D+1) hij).trans_lt (hf j).1)
  rcases lt_or_gt_of_ne hne with l|l
  · exact (ord _ _ l).ne (congrArg k he)
  · exact (ord _ _ l).ne (congrArg k he.symm)
end Jump
