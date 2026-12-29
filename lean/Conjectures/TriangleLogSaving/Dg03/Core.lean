import Conjectures.TriangleLogSaving.Dg03.Defs

namespace Dg03

open Finset Filter
noncomputable section

def X (N : ℕ) := Icc 1 N
def primes (M : ℕ) := (Ico M (2*M)).filter Nat.Prime
def H (J : Finset ℕ) (p x : ℕ) := J.filter fun y => y % p = x % p
def U (J : Finset ℕ) (p x : ℕ) := (H J p x).erase x
def m (J : Finset ℕ) (p x : ℕ) := (H J p x).card
def ind (J : Finset ℕ) (x : ℕ) : ℝ := if x ∈ J then 1 else 0
def lift (J : Finset ℕ) (a : ℕ → ℝ) (z : ℤ) : ℝ :=
  if 0 ≤ z ∧ z.toNat ∈ J then a z.toNat else 0
def W (N : ℕ) : ℕ := R N * L N ^ 2
def hops (N : ℕ) := Icc (-(W N : ℤ)) (W N : ℤ)
def steps (N : ℕ) := (hops N).erase 0
def C (N : ℕ) : ℝ := (R N : ℝ) ^ (1000 * K N)
def dens (N : ℕ) : ℝ := (R N : ℝ)^100 / (L N : ℝ)^2

structure Large (N : ℕ) : Prop where
  k1 : 1 ≤ K N
  kg : 100 * (K N + 1) ≤ R N
  r10 : 10 ≤ R N
  cg : C N ^ 100 ≤ (L N : ℝ)
  ln : L N ^ 10 ≤ N
  fac : (R N : ℝ)^110 * 3^(K N) ≤ ((K N).factorial : ℝ)

structure Setup (N : ℕ) (J : Finset ℕ) (ν : ℤ → ℝ) : Prop extends Large N where
  flat : Flat N ν
  sub : J ⊆ X N
  lower : ∀ x ∈ J, 1 ≤ dens N * ν x
  M2 : 2 ≤ J.card
  Mle : (J.card:ℝ) ≤ 2 * N * dens N
  Mge : N ≤ J.card * W N
  Sle : primes J.card ⊆ X N
  Sge : (J.card:ℝ) ≤ (primes J.card).card * (C N * L N)

variable {N : ℕ} {J : Finset ℕ} {ν : ℤ → ℝ}

lemma rL (N : ℕ) : R N ≤ L N := Nat.log_le_self _ _
lemma kR (N : ℕ) : K N ≤ R N := Nat.log_le_self _ _
lemma lN (N : ℕ) : L N ≤ N := Nat.log_le_self _ _

lemma Large.r (u : Large N) : (10:ℝ) ≤ R N := by exact_mod_cast u.r10
lemma Large.rp (u : Large N) : 0 < (R N : ℝ) := by linarith [u.r]
lemma Large.cbig (u : Large N) : (R N : ℝ)^1000 ≤ C N :=
  pow_le_pow_right₀ (by linarith [u.r]) (by have := u.k1; omega : 1000 ≤ 1000 * K N)
lemma Large.rc (u : Large N) : (R N : ℝ) ≤ C N :=
  (le_self_pow₀ (by linarith [u.r]) (by decide : (1000:ℕ) ≠ 0)).trans u.cbig
lemma Large.c (u : Large N) : (10:ℝ) ≤ C N := u.r.trans u.rc
lemma Large.cp (u : Large N) : 0 < C N := u.rp.trans_le u.rc
lemma Large.cl (u : Large N) : C N ≤ (L N : ℝ) :=
  (le_self_pow₀ (by linarith [u.c]) (by decide : (100:ℕ) ≠ 0)).trans u.cg
lemma Large.l (u : Large N) : (10:ℝ) ≤ L N := u.c.trans u.cl
lemma Large.lp (u : Large N) : 0 < (L N : ℝ) := by linarith [u.l]
lemma Large.np (u : Large N) : 0 < (N : ℝ) :=
  u.lp.trans_le (Nat.cast_le.mpr (lN N))
lemma Large.dp (u : Large N) : 0 < dens N := by
  unfold dens
  have := u.rp
  have := u.lp
  positivity

lemma Setup.mp (u : Setup N J ν) : (0:ℝ) < J.card := by
  exact_mod_cast (by have := u.M2; omega : 0 < J.card)
lemma Setup.sp (u : Setup N J ν) : (0:ℝ) < (primes J.card).card := by
  have h := u.Sge
  by_contra! e
  exact (not_lt_of_ge (h.trans (mul_nonpos_of_nonpos_of_nonneg e
    (mul_nonneg u.cp.le u.lp.le)))) u.mp

lemma Setup.Mbound (u : Setup N J ν) :
    (J.card : ℝ) * (L N : ℝ)^2 ≤ 2 * N * (R N : ℝ)^100 := by
  have h := u.Mle
  rw [dens, ← mul_div_assoc, le_div_iff₀ (pow_pos u.lp _)] at h
  exact h

lemma Setup.Nbound (u : Setup N J ν) :
    (N : ℝ) ≤ (J.card : ℝ) * ((R N : ℝ) * (L N : ℝ)^2) := by
  exact_mod_cast u.Mge

lemma Setup.Msq (u : Setup N J ν) : N ≤ J.card^2 := by
  have h₁ : W N ≤ L N ^ 3 := by
    unfold W
    rw [pow_succ' (L N) 2]
    exact Nat.mul_le_mul_right _ (rL N)
  have h₂ : W N ^ 2 ≤ N := calc
    _ ≤ (L N ^ 3)^2 := by gcongr
    _ = L N ^ 6 := by rw [← pow_mul]
    _ ≤ L N ^ 10 := Nat.pow_le_pow_right (by have := rL N; have := u.r10; omega) (by decide)
    _ ≤ _ := u.ln
  have h₃ : 0 < W N := by
    unfold W
    have hr := u.r10
    have hl := rL N
    exact Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hw : W N ≤ J.card := by
    apply le_of_mul_le_mul_right _ h₃
    rw [← sq]
    exact h₂.trans u.Mge
  exact u.Mge.trans (by rw [sq]; gcongr)

lemma Setup.prime (u : Setup N J ν) {p : ℕ} (hp : p ∈ primes J.card) :
    J.card ≤ p ∧ p < 2 * J.card ∧ p.Prime := by
  obtain ⟨ha, hb⟩ := mem_filter.mp hp
  exact ⟨(mem_Ico.mp ha).1, (mem_Ico.mp ha).2, hb⟩

lemma sum_int {A : Type} [AddCommMonoid A] (N : ℕ) (f : ℤ → A) :
    ∑ x ∈ I N, f x = ∑ x ∈ X N, f x := by
  symm
  refine sum_bij (fun x _ => (x : ℤ)) ?_ ?_ ?_ (by intros; rfl)
  · intro x hx
    simpa [I, X] using hx
  · intro x _ y _ h
    exact_mod_cast h
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_Icc.mp hx
    exact ⟨x.toNat, mem_Icc.mpr (by omega), by omega⟩

lemma sum_int' {A : Type} [AddCommMonoid A] (N : ℕ) (f : ℤ → A) :
    ∑ x ∈ Ico (1:ℤ) (1+N), f x = ∑ x ∈ X N, f x := by
  rw [← sum_int]
  congr 1
  ext x
  simp only [I, mem_Ico, mem_Icc]
  omega

lemma Xcard (N : ℕ) : (X N).card = N := by simp [X]

lemma Hsub (J : Finset ℕ) (p x : ℕ) : H J p x ⊆ J := filter_subset _ _
lemma Usub (J : Finset ℕ) (p x : ℕ) : U J p x ⊆ J :=
  (erase_subset _ _).trans (Hsub _ _ _)
lemma Hmem {x : ℕ} (hx : x ∈ J) (p : ℕ) : x ∈ H J p x := mem_filter.mpr ⟨hx,rfl⟩
lemma Umem {x y p : ℕ} : y ∈ U J p x ↔ y ≠ x ∧ y ∈ J ∧ y % p = x % p := by
  simp [U, H]

lemma Wle (N : ℕ) : W N ≤ L N ^ 3 := by
  unfold W
  rw [pow_succ' (L N) 2]
  exact Nat.mul_le_mul_right _ (rL N)

lemma hops_card (N : ℕ) : (hops N).card = 2 * W N + 1 := by
  rw [hops, Int.card_Icc]
  omega

lemma steps_card (N : ℕ) : (steps N).card = 2 * W N := by
  rw [steps, card_erase_of_mem (by simp [hops]), hops_card]
  omega

lemma shift_sum (u : Setup N J ν) {x p : ℕ} (hx : x ∈ X N) (hp : p ∈ primes J.card)
    (a : ℕ → ℝ) :
    ∑ h ∈ hops N, lift J a (x + h*p) = ∑ y ∈ H J p x, a y := by
  have pp := (u.prime hp).2.2.pos
  have hpz : (0 : ℤ) < p := by omega
  let v (h : ℤ) := (x : ℤ) + h*p
  let Q (h : ℤ) := 0 ≤ v h ∧ (v h).toNat ∈ J
  letI : DecidablePred Q := fun _ => inferInstanceAs (Decidable (_ ∧ _))
  change (∑ h ∈ hops N, if Q h then a (v h).toNat else 0) = _
  rw [← sum_filter]
  refine sum_bij (fun h _ => (v h).toNat) ?_ ?_ ?_ (by intros; rfl)
  · intro h hh
    obtain ⟨_, hz, hy⟩ := mem_filter.mp hh
    refine mem_filter.mpr ⟨hy, ?_⟩
    have he : x ≡ (v h).toNat [MOD p] := by
      apply Nat.modEq_iff_dvd.mpr
      exact ⟨h, by dsimp [v] at *; rw [Int.toNat_of_nonneg hz]; ring⟩
    exact he.symm
  · intro h hh k hk e
    have hz := (mem_filter.mp hh).2.1
    have kz := (mem_filter.mp hk).2.1
    apply mul_right_cancel₀ hpz.ne'
    unfold v at *
    omega
  · intro y hy
    obtain ⟨hJ, he⟩ := mem_filter.mp hy
    obtain ⟨h, hdiff⟩ := Nat.modEq_iff_dvd.mp (show x ≡ y [MOD p] from he.symm)
    have hv : v h = y := by unfold v; rw [mul_comm h, ← hdiff]; ring
    refine ⟨h, mem_filter.mpr ⟨?_, ?_⟩, by rw [hv]; simp⟩
    · have hm := u.Mge.trans (Nat.mul_le_mul_right _ (u.prime hp).1)
      have hz : (N : ℤ) ≤ (p : ℤ) * W N := by exact_mod_cast hm
      have hx1 := mem_Icc.mp hx
      have hy1 := mem_Icc.mp (u.sub hJ)
      apply mem_Icc.mpr
      constructor
      · apply le_of_mul_le_mul_left _ hpz
        rw [mul_neg]
        omega
      · apply le_of_mul_le_mul_left _ hpz
        omega
    · unfold Q
      rw [hv]
      simpa

lemma shift_sum_erase (u : Setup N J ν) {x p : ℕ} (hx : x ∈ X N)
    (hp : p ∈ primes J.card) (a : ℕ → ℝ) :
    ∑ h ∈ steps N, lift J a (x+h*p) = ∑ y ∈ U J p x, a y := by
  rw [steps, sum_erase_eq_sub (by simp [hops]), shift_sum u hx hp]
  by_cases ha : x ∈ J
  · rw [U, sum_erase_eq_sub (Hmem ha p)]
    simp [lift,ha]
  · rw [U, erase_eq_of_notMem (show x ∉ H J p x from fun h => ha (Hsub _ _ _ h))]
    simp [lift,ha]

end
end Dg03
