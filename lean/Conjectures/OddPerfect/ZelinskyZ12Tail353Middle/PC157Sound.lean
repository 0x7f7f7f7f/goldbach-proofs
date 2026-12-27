import Conjectures.OddPerfect.ZelinskyZ12Tail353Middle.PC157
import Conjectures.OddPerfect.ZelinskyZ08.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12Tail353Middle

namespace PC157
open Zed08

/-- A prime-power order witnessed modulo m survives modulo each divisor p
which is prime. -/
theorem order_dvd {m p q h j w : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (hm : 1 < m) (hq : q.Prime)
    (hc : Nat.gcd ((if j = 0 then h else digitPow m 22 h (q^j)) + m - 1) m = 1)
    (he : digitPow m w (if j = 0 then h else digitPow m 22 h (q^j)) q = 1) :
    q^j*q ∣ p-1 := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  let x := if j = 0 then h else digitPow m 22 h (q^j)
  change Nat.gcd (x+m-1) m = 1 at hc
  change digitPow m w x q = 1 at he
  have hcast (a : ℕ) : ((a % m : ℕ) : ZMod p) = ↑a :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd a hd)
  have hx : (x : ZMod p) = (h : ZMod p) ^ (q^j) := by
    dsimp [x]
    split
    · rename_i hz; simp [hz]
    · rw [digitPow_eq, hcast, Nat.cast_pow]
  have hx' : (x : ZMod p) ^ q = 1 := by
    rw [digitPow_eq] at he
    rw [← Nat.cast_pow, ← hcast, he, Nat.cast_one]
  have hx1 : (x : ZMod p) ≠ 1 := by
    intro heq
    have hm0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hdiv : p ∣ x + m - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega), Nat.cast_add, heq, hm0, Nat.cast_one]
      simp
    exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hdiv hd)
  have hpow : (h : ZMod p) ^ (q^j*q) = 1 := by rw [pow_mul, ← hx, hx']
  have hord : orderOf (h : ZMod p) = q^j*q := by
    apply orderOf_eq_of_pow_and_pow_div_prime hpow
    intro r hr hd'
    have hq' : r ∣ q := hr.dvd_of_dvd_pow (n:=j+1) (by rwa [pow_succ])
    rw [(Nat.prime_dvd_prime_iff_eq hr hq).mp hq', Nat.mul_div_cancel _ hq.pos, ← hx]
    exact hx1
  have hn : (h : ZMod p) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (Nat.mul_pos (pow_pos hq.pos j) hq.pos).ne'] at hpow
    exact zero_ne_one hpow
  exact hord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

theorem parts_sound {test : ℕ → ℕ → Bool} {m k a c p : ℕ}
    (ht : ∀ q t, test q t = true → q.Prime) (hm : 1 < m)
    (hp : p.Prime) (hd : p ∣ m) (ha : a ∣ p-1) (h : parts test m k a c = true) :
    m < p*p := by
  have finish (x : ℕ) (hdx : x ∣ p-1) (h : m.succ ≤ x*x) : m < p*p := by
    have hxp : x ≤ p := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdx).trans (Nat.sub_le _ _)
    exact (show m < x*x from h).trans_le (Nat.mul_le_mul hxp hxp)
  induction k generalizing a c with
  | zero =>
    rw [parts, Nat.ble_eq] at h
    exact finish a ha h
  | succ k ih =>
    rw [parts] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
    rcases h with h | ⟨⟨⟨⟨hq,hg⟩,hc⟩,he⟩,hy⟩
    · exact finish a ha h
    have hq' := ht _ _ hq
    have hb := order_dvd hp hd hm hq' hc he
    have hcop := Nat.coprime_iff_gcd_eq_one.mpr hg
    apply ih _ hy
    exact (show Nat.Coprime a _ by rw [← pow_succ]; exact hcop.pow_right _).mul_dvd_of_dvd_of_dvd ha hb

theorem validate_sound {k p c : ℕ} (h : validate k p c = true) : p.Prime := by
  induction k generalizing p c with
  | zero => exact smallPc_sound h
  | succ k ih =>
    rw [validate] at h
    split at h
    · exact smallPc_sound h
    have hp : 1 < p := by omega
    by_contra hn
    have hh := parts_sound (fun _ _ => ih) hp (Nat.minFac_prime hp.ne') (Nat.minFac_dvd p)
      (one_dvd _) h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hn
    rw [pow_two] at hsq
    omega

theorem unpack_sound (k c : ℕ) : ∀ p ∈ unpack k c, p.Prime := by
  induction k generalizing c with
  | zero => simp [unpack]
  | succ k ih =>
    rw [unpack]
    split
    · simp
    split <;> split
    all_goals
      first
      | simp only [List.not_mem_nil, false_implies, implies_true]
      | rename_i ht
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact validate_sound ht
        exact ih _ _ hp

/-- Every divisor of n either uses one copy of p or divides n/p already. -/
theorem walk_sound {e n w u : ℕ} {ps : List ℕ}
    (hs : ∀ p ∈ ps, p.Prime) (hc : walk e ps n w = true)
    (hu : u ∣ n) (hl : 100000000000000 ≤ w*u)
    (hh : w*u ≤ 10000000000000000) (he : e ∣ w*u + 18446744069414584320)
    (hn : 0 < n) : False := by
  have step (a b x : ℕ) (hx : x ∣ a) (ha : 0 < a)
      (h₀ : 100000000000000 ≤ b*x) (h₁ : b*x ≤ 10000000000000000) :
      ¬ 10000000000000001 ≤ b ∧ ¬ a*b ≤ 99999999999999 := by
    have hx1 := Nat.pos_of_dvd_of_pos hx ha
    have hxb := Nat.le_of_dvd ha hx
    have hi := Nat.mul_le_mul_left b hx1
    have lo := Nat.mul_le_mul_left b hxb
    rw [Nat.mul_comm a b]
    omega
  induction ps generalizing n w u with
  | nil =>
    obtain ⟨hhi,hlo⟩ := step n w u hu hn hl hh
    rw [walk] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hc
    rcases hc with h|⟨rfl,h⟩
    · exact h.elim hhi hlo
    rw [Nat.eq_one_of_dvd_one hu, Nat.mul_one] at he
    exact (show 1 ≤ 0 from (Nat.mod_eq_zero_of_dvd he) ▸ h).not_gt (by decide)
  | cons p ps ih =>
    obtain ⟨hhi,hlo⟩ := step n w u hu hn hl hh
    rw [walk] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hc
    rcases hc with h|⟨⟨hmod,h1⟩,h2⟩
    · exact h.elim hhi hlo
    have hp := hs p List.mem_cons_self
    have ht : ∀ q ∈ ps, q.Prime := fun _ hq => hs _ (List.mem_cons_of_mem _ hq)
    have heq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have hpos : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)) hp.pos
    by_cases hpu : p ∣ u
    · obtain ⟨x,rfl⟩ := hpu
      rw [← Nat.mul_assoc] at hl hh he
      have hx : x ∣ n/p := Nat.dvd_of_mul_dvd_mul_left hp.pos (by rwa [heq])
      exact ih ht h2 hx hl hh he hpos
    · have hx : u ∣ n/p := (hp.coprime_iff_not_dvd.mpr hpu).symm.dvd_of_dvd_mul_left
        (by rwa [heq])
      exact ih ht h1 hx hl hh he hpos

theorem point_sound {e c w : ℕ} (hc : point e c = true)
    (hw : w ∣ (18446744069414584320*(e+4294967296)*(e+4294967296-1)-3*e))
    (hl : 100000000000000 ≤ w) (hh : w ≤ 10000000000000000)
    (he : e ∣ w + 18446744069414584320) : False := by
  apply walk_sound (unpack_sound 80 c) hc hw
  · rwa [one_mul]
  · rwa [one_mul]
  · rwa [one_mul]
  have h := Nat.mul_le_mul_left (18446744069414584320*(e+4294967296)) (by omega :
    1 ≤ e+4294967296-1)
  omega

end PC157

end Conjectures.OddPerfect.ZelinskyZ12Tail353Middle
