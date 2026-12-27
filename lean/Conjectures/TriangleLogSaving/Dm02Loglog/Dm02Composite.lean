import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02PrimePower

/-! 合并同一模数所有素数幂拆法。每层可用素因子的个数累乘为阶乘。 -/

open Finset
namespace DM02

variable {H N K d p w L j Q u x y : ℕ} {A B : Finset ℕ}

def omegaCount (d : ℕ) : ℕ := d.primeFactors.card

def budget (H K d j : ℕ) : Prop :=
  (j+1)*d*(3*H)^(omegaCount d) ≤ K*(omegaCount d).factorial

theorem rad_lower (d : ℕ) : 2^(omegaCount d) ≤ ∏ p ∈ d.primeFactors, p :=
  pow_card_le_prod _ _ _ fun _ h => (Nat.prime_of_mem_primeFactors h).two_le

theorem omega_le {d : ℕ} (hd : 0 < d) : 2^(omegaCount d) ≤ d :=
  (rad_lower d).trans (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))

theorem omega_erase (hp : p ∈ d.primeFactors) :
    omegaCount (d / p^d.factorization p) + 1 = omegaCount d := by
  unfold omegaCount
  rw [← Nat.support_factorization, Nat.factorization_ordCompl,
    Finsupp.support_erase, Nat.support_factorization, card_erase_of_mem hp]
  have := card_pos.mpr (show d.primeFactors.Nonempty from ⟨p,hp⟩)
  omega

theorem congr_product (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    (h : ∀ p ∈ S, x ≡ y [MOD p^L]) : x ≡ y [MOD (∏ p ∈ S, p)^L] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq, Nat.mod_one]
  | @insert p S hp ih =>
    have hp' := hs p (mem_insert_self p S)
    have hc : p.Coprime (∏ q ∈ S, q) := by
      apply Nat.Coprime.symm
      apply Nat.Coprime.prod_left
      intro q hq
      exact (Nat.coprime_primes (hs q (mem_insert_of_mem hq)) hp').mpr
        (fun he => hp (he ▸ hq))
    rw [prod_insert hp, mul_pow, ← Nat.modEq_and_modEq_iff_modEq_mul (hc.pow L L)]
    exact ⟨h p (mem_insert_self p S), ih (fun q hq => hs q (mem_insert_of_mem hq))
      (fun q hq => h q (mem_insert_of_mem hq))⟩

/-- 单个素因子只须提供总精度的约 1/w。 -/
def prec (H j w : ℕ) : ℕ := H*(j+1)/w + 1

theorem prec_large (hw : 0 < w) (H j : ℕ) : H*(j+1) < w * prec H j w := by
  rw [mul_comm w, ← Nat.div_lt_iff_lt_mul hw]
  exact Nat.lt_succ_self _

private theorem prec_bound (hw : w ≤ H) (hQ : 0 < Q) :
    (j + Q * prec H j w)*w ≤ (j+1)*Q*(3*H) := by
  have h1 : prec H j w * w ≤ H*(j+1) + w := by
    rw [prec, add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h2 : prec H j w * w ≤ 2*H*(j+1) := by nlinarith
  have h3 : j*w ≤ Q*(H*(j+1)) := by
    exact (Nat.mul_le_mul_left _ hw).trans
      (le_trans (by nlinarith : j*H ≤ H*(j+1)) (Nat.le_mul_of_pos_left _ hQ))
  rw [add_mul, mul_assoc Q]
  nlinarith only [h3, Nat.mul_le_mul_left Q h2]

private theorem transfer_arith {w' : ℕ} (hw : 0 < w) (hww : w'+1=w)
    (he : Q*u=d) (hQ : 0 < Q) (hwH : w ≤ H)
    (hb : (j+1)*d*(3*H)^w ≤ K*w.factorial)
    (ht : x < j + Q * prec H j w) :
    (x+1)*u*(3*H)^w' ≤ K*w'.factorial := by
  have hk := (Nat.mul_le_mul_right w (show x+1 ≤ j + Q*prec H j w from ht)).trans
    (prec_bound hwH hQ)
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    _ = ((x+1)*w)*(u*(3*H)^w') := by ring
    _ ≤ ((j+1)*Q*(3*H))*(u*(3*H)^w') := Nat.mul_le_mul_right _ hk
    _ = (j+1)*d*(3*H)^w := by rw [← he, ← hww, pow_succ]; ring
    _ ≤ K*w.factorial := hb
    _ = _ := by rw [← hww, Nat.factorial_succ]; ring

theorem budget_parent (hD : d ≤ 2^H) (hp : p ∈ d.primeFactors) (hb : budget H K d j)
    (ht : x < j + p^d.factorization p * prec H j (omegaCount d)) :
    budget H K (d / p^d.factorization p) x := by
  have hw : 0 < omegaCount d := card_pos.mpr ⟨p, hp⟩
  have hd := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have hwh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((omega_le hd).trans hD)
  exact transfer_arith hw (omega_erase hp) (Nat.ordProj_mul_ordCompl_eq_self d p)
    (Nat.ordProj_pos _ _) hwh hb ht

theorem fibre_bound (ha : A ⊆ Icc 0 N) (hn : N+1 ≤ 2^H) (d r j : ℕ) :
    mass (fibre A d r) j ≤ 2^(H*(j+1)) := by
  have hsub : fibre A d r ⊆ Icc 0 N := (filter_subset _ _).trans ha
  have hc : (fibre A d r).card ≤ N+1 := by simpa using card_le_card hsub
  apply (moment_le hsub j).trans
  calc
    _ ≤ 2^H * (2^H)^j := Nat.mul_le_mul (hc.trans hn)
      (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [pow_mul, pow_succ]; ring

/-- 反向转换的有限版本，对 d 的所有不同素因子同时递归，保留每个余类的矩。 -/
theorem recover_moment (ha : A ⊆ Icc 0 N) (hb : B ⊆ Icc 0 N) (hn : N+1 ≤ 2^H)
    (hm : ∀ i < K, mass A i = mass B i) (hd : 0 < d) (hD : d ≤ 2^H)
    (hc : budget H K d j) (r : ℕ) :
    mass (fibre A d (r % d)) j = mass (fibre B d (r % d)) j := by
  induction d using Nat.strong_induction_on generalizing j with
  | ind d ih =>
    by_cases hone : d = 1
    · subst d
      have hk : j < K := by simpa [budget,omegaCount] using hc
      simpa [fibre, Nat.mod_one] using hm j hk
    have hw : 0 < omegaCount d := card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    let t := prec H j (omegaCount d)
    let M := (∏ p ∈ d.primeFactors, p)^t
    have hM : 2^(H*(j+1)) < M := by
      apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) (prec_large hw H j))
      rw [pow_mul]
      exact Nat.pow_le_pow_left (rad_lower d) t
    have hv : mass (fibre A d (r % d)) j ≡ mass (fibre B d (r % d)) j [MOD M] := by
      apply congr_product _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      intro p hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      let a := d.factorization p
      let u := d / p^a
      have hu : 0 < u := Nat.ordCompl_pos p hd.ne'
      have hul : u < d := by
        apply Nat.div_lt_self hd
        exact one_lt_pow₀ hpp.one_lt
          (hpp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hp)).ne'
      have hc' : (p^a).Coprime u := (Nat.coprime_ordCompl hpp hd.ne').pow_left _
      have hlow : ∀ i < j+p^a*t,
          mass (fibre A u (r % u)) i = mass (fibre B u (r % u)) i :=
        fun i hi => ih u hul hu (hul.le.trans hD) (budget_parent hD hp hc hi)
      have hv' := split_power hpp a r hc' hlow (le_refl (j+p^a*t))
      have he : p^a*u=d := Nat.ordProj_mul_ordCompl_eq_self d p
      rw [he] at hv'
      exact hv'
    exact hv.eq_of_lt_of_lt ((fibre_bound ha hn _ _ _).trans_lt hM)
      ((fibre_bound hb hn _ _ _).trans_lt hM)

theorem recover_same {D : ℕ} (ha : A ⊆ Icc 0 N) (hb : B ⊆ Icc 0 N) (hn : N+1 ≤ 2^H)
    (hm : ∀ i < K, mass A i = mass B i) (hD : D ≤ 2^H)
    (hc : ∀ d ∈ Icc 1 D, d*(3*H)^(omegaCount d) ≤ K*(omegaCount d).factorial) :
    Same D A B := by
  intro d hd r hr
  have hh : budget H K d 0 := by simpa only [budget,zero_add,one_mul] using hc d hd
  have ht := recover_moment ha hb hn hm (mem_Icc.mp hd).1 ((mem_Icc.mp hd).2.trans hD) hh r
  simpa [mass, Nat.mod_eq_of_lt (mem_range.mp hr)] using ht

end DM02
