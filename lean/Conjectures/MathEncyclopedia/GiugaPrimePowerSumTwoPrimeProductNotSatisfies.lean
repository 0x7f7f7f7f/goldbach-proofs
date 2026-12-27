import Mathlib

theorem Conjectures.MathEncyclopedia.GiugaPrimePowerSumTwoPrimeProductNotSatisfies : (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p ≠ q → (1 + ∑ j ∈ Finset.Ioo 0 (p * q), j ^ (p * q - 1)) % (p * q) ≠ 0) := by
  intro p q a b n e
  have z : ∀ n p : ℕ, 2 ≤ n → Nat.Prime p → p ∣ n → (1 + ∑ j ∈ Finset.Ioo 0 n, j ^ (n - 1)) % n = 0 → p - 1 ∣ n - 1 := by
    intro n p b hp d e
    classical
    letI : Fact p.Prime := ⟨hp⟩
    let f := fun j : ℕ => (j : ZMod p)^(n-1)
    have aux (m : ℕ) : ∑ j ∈ Finset.range (p*m), f j = (m : ZMod p) * ∑ j ∈ Finset.range p, f j := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.mul_succ,Finset.sum_range_add,ih]
        simp [f,add_mul]
    have u : (1 + ∑ j ∈ Finset.Ioo 0 n, j^(n-1) : ℕ) = 1 + ∑ j ∈ Finset.range n, j^(n-1) := by
      rw [show Finset.Ioo 0 n = (Finset.range n).erase 0 by ext; simp;omega]
      have h := Finset.sum_erase_add (Finset.range n) (fun j => j^(n-1)) (Finset.mem_range.mpr (by omega : 0 < n))
      simpa [zero_pow (by omega : n-1 ≠ 0)] using h
    rw [u] at e
    have r := (ZMod.natCast_eq_zero_iff _ p).mpr (d.trans (Nat.dvd_of_mod_eq_zero e))
    by_contra hn
    have s : ∑ j ∈ Finset.range p, f j = 0 := by
      have j : ∑ j ∈ Finset.range p, f j = ∑ x : ZMod p, x^(n-1) := by
        apply Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod p))
        · intros; simp
        · intro a ha c hc z
          simpa [ZMod.val_natCast,Nat.mod_eq_of_lt (Finset.mem_range.mp ha),Nat.mod_eq_of_lt (Finset.mem_range.mp hc)] using congrArg ZMod.val z
        · intro x _
          exact ⟨x.val,Finset.mem_range.mpr x.val_lt,ZMod.natCast_zmod_val x⟩
        · intros; rfl
      rw [j]
      let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x,Units.val_injective⟩
      have y : Finset.univ.map φ = Finset.univ \ {0} := by
        ext x
        simpa only [Finset.mem_map,Finset.mem_univ,Function.Embedding.coeFn_mk,true_and,Finset.mem_sdiff,Finset.mem_singleton,φ] using! isUnit_iff_ne_zero
      rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ,Finset.sum_singleton,zero_pow (by omega : n-1 ≠ 0),add_zero,← y,Finset.sum_map]
      change ∑ x : (ZMod p)ˣ, (x : ZMod p)^(n-1) = 0
      rw [FiniteField.sum_pow_units,if_neg (by simpa [ZMod.card] using hn)]
    obtain ⟨k,hk⟩ := d
    have t : ∑ j ∈ Finset.range n, f j = 0 := by
      rw [hk,aux,s,mul_zero]
    push_cast at r
    unfold f at t
    rw [t,add_zero] at r
    exact one_ne_zero r
  
  
  
  have m : 2 ≤ p*q := a.two_le.trans (Nat.le_mul_of_pos_right p b.pos)
  have l (x y : ℕ) (h : x.Prime) (g : y.Prime) (d : x-1 ∣ x*y-1) : x ≤ y := by
    have t := h.two_le
    have u := g.two_le
    have v : x*y-1 = (x-1)*y + (y-1) := by rw [Nat.sub_mul,one_mul]; have := Nat.le_mul_of_pos_left y h.pos;omega
    rw [v,Nat.dvd_add_right (dvd_mul_right _ _)] at d
    have := Nat.le_of_dvd (by omega : 0 < y-1) d
    omega
  exact n (le_antisymm (l p q a b (z _ _ m a (dvd_mul_right _ _) e)) (l q p b a (by rw [mul_comm]; exact z _ _ m b (dvd_mul_left _ _) e)))
