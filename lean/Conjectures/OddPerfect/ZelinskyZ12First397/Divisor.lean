import Conjectures.OddPerfect.ZelinskyZ08.Pair

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! Last-pair certificates for the Z12 primitive nondeficient number problem.
The Lucas checker and packed witnesses adapt ZelinskyZ08/Lucas and Factors
from CGandGameEngineLearner/goldbach-proofs at f0e308466cd828fef25f4eb8aa162e6b3126ecd8,
Apache-2.0. We use longer entries and leave the last prime implicit.
No computational oracle is assumed. -/
namespace Z12Divisor
open Zed08

theorem powTest (m a k : ℕ) (hm : 1 < m) :
    (a : ZMod m) ^ k = 1 ↔ digitPow m 17 a k = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod m), ZMod.natCast_eq_natCast_iff, digitPow_eq]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hm]

def lucasList (g : ℕ → ℕ → Bool) (m a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, x, _ => x == 1
  | t+1, x, c =>
    if c % 16 = 0 then g x (c/16) && (digitPow m 17 a ((m-1)/x) != 1) else
    let w := 8*(c % 16)
    let p := c / 16 % (2^w)
    let f := c / (2^(w+4))
    let k := if p ≤ 4294967296 then 0 else f / (2^16) % (2^(f % (2^16)))
    let y := if p ≤ 4294967296 then f else f / (2^(16 + f % (2^16)))
    (x % p == 0) && g p k && (digitPow m 17 a ((m-1)/p) != 1) &&
      lucasList g m a t (x/p) y

theorem lucasList_sound {g : ℕ → ℕ → Bool} {m a t x c : ℕ}
    (hg : ∀ p k, g p k = true → p.Prime) (h : lucasList g m a t x c = true)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ x) :
    digitPow m 17 a ((m-1)/q) ≠ 1 := by
  induction t generalizing x c with
  | zero =>
    rw [lucasList, beq_iff_eq] at h
    exact (hq.not_dvd_one (h ▸ hd)).elim
  | succ t ih =>
    rw [lucasList] at h
    split at h
    · rw [Bool.and_eq_true, bne_iff_ne] at h
      exact ((Nat.prime_dvd_prime_iff_eq hq (hg _ _ h.1)).mp hd).symm ▸ h.2
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      obtain ⟨⟨⟨hx, hproofTest⟩, hn⟩, ht⟩ := h
      have hp := hg _ _ hproofTest
      have he := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)
      rcases hq.dvd_mul.mp (he.symm ▸ hd) with h1|h2
      · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h1).symm ▸ hn
      · exact ih ht h2

def proofTest : ℕ → ℕ → ℕ → Bool
  | 0, n, _ => smallPc n
  | depth + 1, n, c =>
    if n ≤ 4294967296 then smallPc n else
    (digitPow n 17 (c % 256) (n-1) == 1) &&
    lucasList (proofTest depth) n (c % 256) 112 (n-1) (c/256)

theorem proofTest_sound {depth n c : ℕ} (h : proofTest depth n c = true) : n.Prime := by
  induction depth generalizing n c with
  | zero => exact smallPc_sound h
  | succ depth ih =>
    rw [proofTest] at h
    split at h
    · exact smallPc_sound h
    · rw [Bool.and_eq_true, beq_iff_eq] at h
      have hn : 1 < n := by omega
      apply lucas_primality n ((c % 256 : ℕ) : ZMod n) ((powTest n _ _ hn).mpr h.1)
      intro q hq hd
      exact mt (powTest n _ _ hn).mp
        (lucasList_sound (fun p k => ih) h.2 q hq hd)

def readList : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | t+1, n, c =>
    if c % 16 = 0 then
      if proofTest 16 n (c/16) then [n] else []
    else
      let w := 8*(c % 16)
      let p := c / 16 % (2^w)
      let f := c / (2^(w+4))
      let k := if p ≤ 4294967296 then 0 else f / (2^16) % (2^(f % (2^16)))
      let y := if p ≤ 4294967296 then f else f / (2^(16 + f % (2^16)))
      if proofTest 16 p k then p :: readList t (n/p) y else []

theorem readList_ok (t n c : ℕ) : ∀ p ∈ readList t n c, Nat.Prime p := by
  induction t generalizing n c with
  | zero => simp [readList]
  | succ t ih =>
    rw [readList]
    split
    · split
      · rename_i h
        simpa using proofTest_sound h
      · simp
    · dsimp only
      split <;> split
      all_goals
        first
        | exact fun _ h => (List.not_mem_nil h).elim
        | rename_i h
          intro p hp
          rcases List.mem_cons.mp hp with rfl|hp
          · exact proofTest_sound h
          · exact ih _ _ _ hp

def reject (D T N m w : ℕ) : Bool :=
  (w+T) % D != 0 || w*w ≥ N || (w+T)/D ≤ m ||
  (N/w+T) % D != 0 || !(couldPrime ((w+T)/D)) || !(couldPrime ((N/w+T)/D))

def skip (P T d m c : ℕ) : Bool :=
  let D := T-P
  let N := P*T-D*d
  let fs := readList 112 N c
  (fs.prod == N) && allDivs (reject D T N m) fs 1

theorem skip_sound {P T d m c u v : ℕ}
    (hc : skip P T d m c = true) (hpt : P < T) (hu : u.Prime) (hv : v.Prime)
    (huv : u < v) (hm : m < u) (ht : T < (T-P)*u)
    (he : P*u*v = T*(u-1)*(v-1)+d) : False := by
  let D := T-P
  let N := P*T-D*d
  let w := D*u-T
  let z := D*v-T
  have hd : 0 < D := Nat.sub_pos_of_lt hpt
  have hw : 0 < w := Nat.sub_pos_of_lt ht
  have hwz : w < z := Nat.sub_lt_sub_right ht.le (Nat.mul_lt_mul_of_pos_left huv hd)
  have hn : N = w*z := (pairProduct hpt ht hu hv huv
    (by rw [← mul_assoc,← mul_assoc]; exact he)).symm
  have hw' : w+T = D*u := Nat.sub_add_cancel ht.le
  have hz : N/w+T = D*v := by
    rw [Nat.div_eq_of_eq_mul_right hw hn]
    exact Nat.sub_add_cancel (ht.le.trans (Nat.mul_le_mul_left D huv.le))
  have hw2 : w*w < N := hn.symm ▸ Nat.mul_lt_mul_of_pos_left hwz hw
  unfold skip at hc
  dsimp only at hc
  rw [Bool.and_eq_true,beq_iff_eq] at hc
  have hdiv : w ∣ (readList 112 N c).prod := hc.1.symm ▸ (show w ∣ N from ⟨z,hn⟩)
  have h := allDivs_ok (readList_ok 112 N c) 1 hc.2 w hdiv
  change reject D T N m (1*w) = true at h
  rw [one_mul,reject,hw',hz,Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel_left _ hd,
    Nat.mul_mod_right,Nat.mul_mod_right,couldPrime_ok hu,couldPrime_ok hv] at h
  simp [hw2.not_ge,hm.not_ge] at h

end Z12Divisor

end Conjectures.OddPerfect.ZelinskyZ12First397
