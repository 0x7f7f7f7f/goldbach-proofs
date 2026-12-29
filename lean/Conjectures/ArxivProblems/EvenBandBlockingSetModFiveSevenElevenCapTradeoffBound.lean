import Mathlib
import Conjectures.ArxivProblems.EvenBandBlockingSetModFiveSevenCapTradeoffBound

/- The central band problem is posed in arXiv 2612.11603, Conjecture 5.2.
   The approved mod-five-seven theorem supplies the order map and the tradeoff.
   For the extra sieve modulo eleven we translate the progression by a multiple
   of twelve. This leaves just four periodic words for each sieve modulus. -/

namespace BandEleven

open Finset

def passes (e M i : ℕ) : Bool :=
  decide ((e*i % 12 = 0 ∨ e*i % 12 = 5 ∨ e*i % 12 = 8 ∨ e*i % 12 = 9) ∧ i.Coprime M)

def countTo (e M n : ℕ) : ℕ :=
  ∑ i ∈ range n, if passes e M (i+1) then 1 else 0

-- Upper discrepancy is needed everywhere, lower discrepancy only at possible starts.
def scan (e M p q U V : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, i, c => decide (q*c = p*i)
  | k+1, i, c =>
    decide (q*c ≤ p*i + U) &&
    (if i % 12 = 0 ∧ i.Coprime M then decide (p*i ≤ q*c + V) else true) &&
    scan e M p q U V k (i+1) (c + if passes e M (i+1) then 1 else 0)

def bounds (e M p q U V n : ℕ) : Prop :=
  q*countTo e M n ≤ p*n + U ∧
    (n % 12 = 0 → n.Coprime M → p*n ≤ q*countTo e M n + V)

theorem read_scan (e M p q U V k i : ℕ)
    (h : scan e M p q U V k i (countTo e M i) = true) :
    q*countTo e M (i+k) = p*(i+k) ∧
    ∀ n, i ≤ n → n < i+k → bounds e M p q U V n := by
  induction k generalizing i with
  | zero =>
    simp only [scan, decide_eq_true_eq] at h
    exact ⟨h, fun n h₁ h₂ => by omega⟩
  | succ k ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    have hs : countTo e M (i+1) =
        countTo e M i + if passes e M (i+1) then 1 else 0 := by
      simp only [countTo, sum_range_succ]
    obtain ⟨last, rest⟩ := ih (i+1) (by rw [hs]; exact h.2)
    rw [show i+k.succ = i+1+k by omega]
    refine ⟨last, fun n hi hn => ?_⟩
    by_cases he : i = n
    · subst n
      refine ⟨h.1.1, fun ha hb => ?_⟩
      have hv := h.1.2
      rw [ite_eq_left ⟨ha,hb⟩] at hv
      exact of_decide_eq_true hv
    exact rest n (by omega) hn

theorem passes_period (e M i : ℕ) :
    passes e M (12*M+i) = passes e M i := by
  have h : e*(12*M+i) % 12 = e*i % 12 := by
    rw [show e*(12*M+i) = e*i + 12*(e*M) by ring, Nat.add_mul_mod_self_left]
  simp only [passes, h, Nat.add_coprime_iff_right (show M ∣ 12*M from dvd_mul_left M 12)]

theorem count_period (e M n : ℕ) :
    countTo e M (12*M+n) = countTo e M (12*M) + countTo e M n := by
  unfold countTo
  rw [sum_range_add]
  simp only [Nat.add_assoc, passes_period]

theorem all_bounds {e M p q U V : ℕ} (pos : 0 < M)
    (h : scan e M p q U V (12*M) 0 0 = true) (n : ℕ) :
    bounds e M p q U V n := by
  have hs := read_scan e M p q U V (12*M) 0 (by simpa [countTo] using h)
  rw [zero_add] at hs
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 12*M
    · exact hs.2 n (Nat.zero_le _) hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
    have hr := ih k (by omega)
    unfold bounds
    rw [count_period, Nat.mul_add, hs.1, Nat.mul_add p]
    refine ⟨by have := hr.1; omega, fun ha hb => ?_⟩
    have hk := hr.2 (by omega) ((Nat.add_coprime_iff_right (dvd_mul_left M 12)).mp hb)
    omega

def Certificate (e M p q C : ℕ) : Prop :=
  ∃ U V : ℕ, U+V ≤ q*C ∧ scan e M p q U V (12*M) 0 0 = true

theorem tables {d : ℕ} (ho : Odd d) (h3 : ¬ 3 ∣ d) :
    Certificate (d % 12) 11 10 33 3 ∧ Certificate (d % 12) 55 8 33 4 ∧
    Certificate (d % 12) 77 20 77 4 ∧ Certificate (d % 12) 385 16 77 6 := by
  obtain ⟨a, ha⟩ := ho
  have hd : d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 := by omega
  let u (e : ℕ) := if e = 1 ∨ e = 7 then 24 else 112
  let v (e : ℕ) := if e = 1 ∨ e = 7 then 63 else 0
  refine ⟨⟨74, 21, by decide, ?_⟩, ⟨u (d % 12), v (d % 12), ?_, ?_⟩,
    ⟨192, 115, by decide, ?_⟩, ⟨248, 171, by decide, ?_⟩⟩
  all_goals rcases hd with h | h | h | h <;> rw [h] <;> try unfold u v
  all_goals decide +kernel

theorem interval_bound {e M p q C : ℕ} (hc : Certificate e M p q C)
    (hm : 0 < M) (b K : ℕ) (hb : b % 12 = 0) (hu : b.Coprime M) :
    q*((range K).filter (fun i => passes e M (b+i+1))).card ≤ p*K + q*C := by
  obtain ⟨U, V, hcap, hscan⟩ := hc
  have lo := (all_bounds hm hscan b).2 hb hu
  have hi := (all_bounds hm hscan (b+K)).1
  unfold countTo at lo hi
  rw [sum_range_add, Nat.mul_add, Nat.mul_add p] at hi
  rw [card_filter]
  omega

theorem shift {d M : ℕ} (hM : 0 < M) (h : (24*d).Coprime M) :
    ∃ b : ℕ, b % 12 = 0 ∧ b.Coprime M ∧ 2*d*b ≡ 1 [MOD M] := by
  let t := ((↑(24*d) : ZMod M)⁻¹).val
  have hmod : 2*d*(12*t) ≡ 1 [MOD M] := by
    rw [show 2*d*(12*t) = 24*d*t by ring, ← ZMod.natCast_eq_natCast_iff]
    rw [Nat.cast_mul, Nat.cast_one]
    unfold t
    let : NeZero M := ⟨hM.ne'⟩
    rw [ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one _ h]
  refine ⟨12*t, by simp, ?_, hmod⟩
  exact Nat.coprime_of_mul_modEq_one (2*d) (by rw [mul_comm]; exact hmod)

def Allowed (d Y : ℕ) (S : Finset ℕ) : Prop :=
  ∀ l ∈ S, l.Prime ∧ 43 ≤ l ∧ l ≤ Y ∧ 2*d ∣ l-1 ∧
    (l % 24 = 1 ∨ l % 24 = 11 ∨ l % 24 = 17 ∨ l % 24 = 19)

theorem shift_passes {e M d b a l : ℕ}
    (he : e = d % 12) (hb : b % 12 = 0) (hmod : 2*d*b ≡ 1 [MOD M])
    (hl : l = 2*d*a+1) (hu : l.Coprime M)
    (hr : l % 24 = 1 ∨ l % 24 = 11 ∨ l % 24 = 17 ∨ l % 24 = 19) :
    passes e M (b+a) = true := by
  unfold passes
  apply decide_eq_true
  constructor
  · have heq : e*(b+a) % 12 = d*a % 12 := by
      subst e
      rw [Nat.mul_mod, Nat.mod_mod, Nat.add_mod, hb, zero_add, Nat.mod_mod]
      exact (Nat.mul_mod d a 12).symm
    rw [heq]
    rw [hl, Nat.mul_assoc] at hr
    omega
  · have hg : 2*d*(b+a) ≡ l [MOD M] := by
      rw [Nat.mul_add, hl, add_comm (2*d*a)]
      exact hmod.add_right _
    have hc : (2*d*(b+a)).Coprime M := hg.gcd_eq.trans hu
    exact hc.of_dvd_left (dvd_mul_left _ _)

theorem progression {d Y M p q C : ℕ} {S : Finset ℕ}
    (hd : 0 < d) (hS : Allowed d Y S) (hM : 0 < M) (hq : 0 < q)
    (hc : Certificate (d % 12) M (2*p) q C)
    (hcop : (24*d).Coprime M) (hp : ∀ l ∈ S, l.Coprime M) :
    S.card ≤ p*Y/(q*d)+C ∧ 2*d*S.card ≤ Y := by
  obtain ⟨b, hb, hu, hmod⟩ := shift hM hcop
  let K := Y/(2*d)
  let T := (range K).filter (fun i => passes (d % 12) M (b+i+1))
  let f := fun l : ℕ => (l-1)/(2*d)-1
  have h2 : 0 < 2*d := by omega
  have pos : ∀ l ∈ S, l = 2*d*(f l+1)+1 := by
    intro l hl
    have hh := hS l hl
    have hmul := Nat.mul_div_cancel' hh.2.2.2.1
    have hp' : 0 < (l-1)/(2*d) := by
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at hmul
      have := hh.2.1
      omega
    unfold f
    rw [Nat.sub_add_cancel hp', hmul, Nat.sub_add_cancel (show 1 ≤ l from by
      have := hh.2.1
      omega)]
  have hcard : S.card ≤ T.card := by
    apply card_le_card_of_injOn f
    · intro l hl
      have hh := hS l hl
      refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
      · apply (Nat.le_div_iff_mul_le h2).2
        rw [mul_comm]
        exact (Nat.le_succ _).trans ((pos l hl).symm.le.trans hh.2.2.1)
      · rw [Nat.add_assoc]
        exact shift_passes rfl hb hmod (pos l hl) (hp l hl) hh.2.2.2.2
    · intro l hl j hj he
      exact (pos l hl).trans (by rw [he]; exact (pos j hj).symm)
  have hl : 2*d*K ≤ Y := Nat.mul_div_le Y (2*d)
  have hq' : q*S.card ≤ 2*p*K + q*C :=
    (Nat.mul_le_mul_left _ hcard).trans (interval_bound hc hM b K hb hu)
  constructor
  · apply Nat.sub_le_iff_le_add.mp
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hq hd)).2
    have hsub : q*(S.card-C) ≤ 2*p*K := by
      rw [Nat.mul_sub]
      omega
    calc
      (S.card-C)*(q*d) = q*(S.card-C)*d := by ring
      _ ≤ 2*p*K*d := Nat.mul_le_mul_right _ hsub
      _ = p*(2*d*K) := by ring
      _ ≤ p*Y := Nat.mul_le_mul_left _ hl
  · exact (Nat.mul_le_mul_left _ (hcard.trans ((card_filter_le _ _).trans
      (le_of_eq (card_range K))))).trans hl

-- Balancing the density bound with the length of an order fibre.
theorem root_bound {d Y m p q C R : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hp : q ≤ 10*p) (hc : 3 ≤ R ∧ R ≤ C ∧ C ≤ R+1)
    (h7 : 7*m ≤ d+6) (h : m ≤ p*Y/(q*d)+C ∧ 2*d*m ≤ Y) :
    m ≤ Nat.sqrt (p*Y/(7*q)) + R := by
  apply Nat.sub_le_iff_le_add.mp
  rw [Nat.le_sqrt', Nat.le_div_iff_mul_le (by omega : 0 < 7*q)]
  by_cases hR : m ≤ R
  · simp [Nat.sub_eq_zero_of_le hR]
  by_cases small : m ≤ C
  · have hm : 4 ≤ m := by omega
    have hy : 70 ≤ Y := by
      have := (Nat.mul_le_mul_left (2*d) hm).trans h.2
      omega
    rw [show m-R = 1 by omega]
    nlinarith [Nat.mul_le_mul_left p hy]
  have hlin := (Nat.le_div_iff_mul_le (Nat.mul_pos hq hd)).mp
    (Nat.sub_le_iff_le_add.mpr h.1)
  have aux : 7*(m-R)^2 ≤ (m-C)*d := by
    by_cases he : C = R
    · rw [he]
      have hd' : 7*(m-R) ≤ d := by omega
      nlinarith [Nat.mul_le_mul_left (m-R) hd']
    · have hs : 1 ≤ m-C := by omega
      have hd' : 22 + 7*(m-C) ≤ d := by omega
      rw [show m-R = m-C+1 by omega]
      nlinarith [Nat.mul_le_mul_left (m-C) hd']
  calc
    (m-R)^2*(7*q) = 7*(m-R)^2*q := by ring
    _ ≤ (m-C)*d*q := Nat.mul_le_mul_right _ aux
    _ = (m-C)*(q*d) := by ring
    _ ≤ p*Y := hlin

theorem sieve {d Y : ℕ} {S : Finset ℕ} (hd : 0 < d) (hS : Allowed d Y S)
    (h7 : 7*S.card ≤ d+6) {M p q C R : ℕ}
    (cert : Certificate (d % 12) M (2*p) q C)
    (hM : M ∣ 385) (hq : 0 < q) (hp : q ≤ 10*p)
    (hR : 3 ≤ R ∧ R ≤ C ∧ C ≤ R+1) (hcop : d.Coprime M) :
    S.card ≤ p*Y/(q*d)+C ∧ S.card ≤ Nat.sqrt (p*Y/(7*q)) + R := by
  have hm := Nat.pos_of_dvd_of_pos hM (by decide)
  have h24 : (24*d).Coprime M :=
    Nat.coprime_mul_iff_left.mpr
      ⟨(show Nat.Coprime 24 385 by decide).of_dvd_right hM, hcop⟩
  have prime : ∀ l ∈ S, l.Coprime M := by
    intro l hl
    have h := hS l hl
    have hh : ∀ i : ℕ, 0 < i → i < 43 → l.Coprime i := by
      intro i hi hi'
      apply h.1.coprime_iff_not_dvd.mpr
      intro he
      exact (not_lt_of_ge (Nat.le_of_dvd hi he)) (hi'.trans_le h.2.1)
    apply Nat.Coprime.of_dvd_right hM
    rw [show 385 = 5*7*11 by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨⟨hh 5 (by decide) (by decide), hh 7 (by decide) (by decide)⟩,
      hh 11 (by decide) (by decide)⟩
  have h := progression (p := p) hd hS hm hq cert h24 prime
  exact ⟨h.1, root_bound hd hq hp hR h7 h⟩

theorem extra {d Y : ℕ} {S : Finset ℕ} (hd : 0 < d) (hS : Allowed d Y S)
    (ho : Odd d) (h3 : ¬ 3 ∣ d) (h7 : 7*S.card ≤ d+6) :
    let m := S.card
    (¬ 11 ∣ d → m ≤ 5*Y/(33*d)+3) ∧
    (¬ 5 ∣ d → ¬ 11 ∣ d → m ≤ 4*Y/(33*d)+4) ∧
    (¬ 7 ∣ d → ¬ 11 ∣ d → m ≤ 10*Y/(77*d)+4) ∧
    (¬ 5 ∣ d → ¬ 7 ∣ d → ¬ 11 ∣ d → m ≤ 8*Y/(77*d)+6) ∧
    (¬ 11 ∣ d → m ≤ Nat.sqrt (5*Y/231)+3) ∧
    (¬ 5 ∣ d → ¬ 11 ∣ d → m ≤ Nat.sqrt (4*Y/231)+3) ∧
    (¬ 7 ∣ d → ¬ 11 ∣ d → m ≤ Nat.sqrt (10*Y/539)+3) ∧
    (¬ 5 ∣ d → ¬ 7 ∣ d → ¬ 11 ∣ d → m ≤ Nat.sqrt (8*Y/539)+5) := by
  obtain ⟨a,b,c,e⟩ := tables ho h3
  have cp (p : ℕ) (h : Nat.Prime p) (hn : ¬ p ∣ d) := (h.coprime_iff_not_dvd.mpr hn).symm
  have a' (x : ¬ 11 ∣ d) :=
    sieve (p := 5) (R := 3) hd hS h7 a (by decide) (by decide) (by decide)
      (by decide) (cp 11 (by decide) x)
  have b' (u : ¬ 5 ∣ d) (x : ¬ 11 ∣ d) :=
    sieve (p := 4) (R := 3) hd hS h7 b (by decide) (by decide) (by decide)
      (by decide) (show d.Coprime (5*11) from Nat.coprime_mul_iff_right.mpr
        ⟨cp 5 (by decide) u, cp 11 (by decide) x⟩)
  have c' (v : ¬ 7 ∣ d) (x : ¬ 11 ∣ d) :=
    sieve (p := 10) (R := 3) hd hS h7 c (by decide) (by decide) (by decide)
      (by decide) (show d.Coprime (7*11) from Nat.coprime_mul_iff_right.mpr
        ⟨cp 7 (by decide) v, cp 11 (by decide) x⟩)
  have e' (u : ¬ 5 ∣ d) (v : ¬ 7 ∣ d) (x : ¬ 11 ∣ d) :=
    sieve (p := 8) (R := 5) hd hS h7 e (by decide) (by decide) (by decide)
      (by decide) (show d.Coprime (5*7*11) from Nat.coprime_mul_iff_right.mpr
        ⟨Nat.coprime_mul_iff_right.mpr ⟨cp 5 (by decide) u, cp 7 (by decide) v⟩,
          cp 11 (by decide) x⟩)
  exact ⟨fun x => (a' x).1, fun u x => (b' u x).1, fun v x => (c' v x).1,
    fun u v x => (e' u v x).1, fun x => (a' x).2, fun u x => (b' u x).2,
    fun v x => (c' v x).2, fun u v x => (e' u v x).2⟩

end BandEleven

set_option maxHeartbeats 1200000 in
theorem Conjectures.ArxivProblems.EvenBandBlockingSetModFiveSevenElevenCapTradeoffBound : (∀ t B: ℕ, ∀ L: Finset ℕ, 0 < t→ 2^(6*t)≤ 2*3^(B+1)+1→ L= (2^(6*t - 1)+1).divisors.filter (fun ℓ => Nat.Prime ℓ∧ ℓ ≠ 3∧ ℓ ≠ 11∧ ℓ≤ 2*3^B+1)→ (∀ ℓ∈ L, 43≤ ℓ∧ (ℓ % 24= 1 ∨ ℓ % 24= 11 ∨ ℓ % 24= 17 ∨ ℓ % 24= 19)∧ ∃ d: ℕ, 7≤ d∧ d ∣ 6*t - 1∧ ¬ 3 ∣ d∧ Odd d∧ ℓ ∣ 2^d+1∧ 2*d ∣ ℓ - 1∧ 2*d+1≤ ℓ)∧ 6*t - 1≤ 2*B+2∧ 5*(6*t - 1)≤ 8*B+11∧ (∏ ℓ∈ L, ℓ)≤ 3^B∧ ∀ Y: ℕ, ∃ D: Finset ℕ, ∃ f: ℕ→ ℕ, D= (6*t - 1).divisors.filter (fun d => 7≤ d∧ ¬ 3 ∣ d∧ Odd d)∧ (∀ ℓ∈ L, f ℓ∈ D∧ ℓ ∣ 2^(f ℓ)+1∧ 2*f ℓ ∣ ℓ - 1)∧ (∀ d∈ D, let m:=((L.filter (fun ℓ => ℓ≤ Y)).filter (fun ℓ => f ℓ= d)).card; m≤ Y/(6*d)+4∧ (¬ 5 ∣ d→ m≤ 2*Y/(15*d)+2)∧ (¬ 7 ∣ d→ m≤ Y/(7*d)+2)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ m≤ 4*Y/(35*d)+4)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ m≤ Nat.sqrt (4*Y/245)+3)∧ 7*m≤ d+6∧ 15*m≤ 2*d+17∧ 8*m≤ d+13∧ (¬ 11 ∣ d→ m≤ 5*Y/(33*d)+3)∧ (¬ 5 ∣ d→ ¬ 11 ∣ d→ m≤ 4*Y/(33*d)+4)∧ (¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ 10*Y/(77*d)+4)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ 8*Y/(77*d)+6)∧ (¬ 11 ∣ d→ m≤ Nat.sqrt (5*Y/231)+3)∧ (¬ 5 ∣ d→ ¬ 11 ∣ d→ m≤ Nat.sqrt (4*Y/231)+3)∧ (¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ Nat.sqrt (10*Y/539)+3)∧ (¬ 5 ∣ d→ ¬ 7 ∣ d→ ¬ 11 ∣ d→ m≤ Nat.sqrt (8*Y/539)+5))∧ (Y+1)^(L.filter (fun ℓ => Y < ℓ)).card≤ 3^B∧ (∀ w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8: ℕ, ∀ F: ℕ→ ℕ, (∀ s: ℕ, F s= (let cap:=fun sn sd rn rd C=>if rd=7 then Nat.min (Nat.sqrt (sn*s^2/sd)+C) (Nat.min (Nat.max 61 (Nat.sqrt (rn*s^2/(rd*29))+C)) (Nat.min (Nat.max 71 (Nat.sqrt (rn*s^2/(rd*33))+C)) (Nat.min (Nat.max 132 (Nat.sqrt (rn*s^2/(rd*37))+C)) (Nat.min (Nat.max 248 (Nat.sqrt (rn*s^2/(rd*41))+C)) (Nat.min (Nat.max 470 (Nat.sqrt (rn*s^2/(rd*45))+C)) (Nat.min (Nat.max 893 (Nat.sqrt (rn*s^2/(rd*49))+C)) (Nat.min (Nat.max 1707 (Nat.sqrt (rn*s^2/(rd*53))+C)) (Nat.min (Nat.max 3273 (Nat.sqrt (rn*s^2/(rd*57))+C)) (Nat.min (Nat.max 6298 (Nat.sqrt (rn*s^2/(rd*61))+C)) (Nat.min (Nat.max 12149 (Nat.sqrt (rn*s^2/(rd*65))+C)) (Nat.min (Nat.max 23495 (Nat.sqrt (rn*s^2/(rd*69))+C)) (Nat.min (Nat.max 45532 (Nat.sqrt (rn*s^2/(rd*73))+C)) (Nat.max 181337 (Nat.sqrt (rn*s^2/(rd*81))+C)))))))))))))) else Nat.min (Nat.sqrt (sn*s^2/sd)+C) (Nat.min (Nat.max 61 (Nat.sqrt (rn*s^2/87)+C)) (Nat.min (Nat.max 71 (Nat.sqrt (rn*s^2/99)+C)) (Nat.min (Nat.max 132 (Nat.sqrt (rn*s^2/111)+C)) (Nat.min (Nat.max 248 (Nat.sqrt (rn*s^2/123)+C)) (Nat.min (Nat.max 470 (Nat.sqrt (rn*s^2/135)+C)) (Nat.min (Nat.max 893 (Nat.sqrt (rn*s^2/147)+C)) (Nat.min (Nat.max 1707 (Nat.sqrt (rn*s^2/159)+C)) (Nat.min (Nat.max 3273 (Nat.sqrt (rn*s^2/171)+C)) (Nat.min (Nat.max 6298 (Nat.sqrt (rn*s^2/183)+C)) (Nat.min (Nat.max 12149 (Nat.sqrt (rn*s^2/195)+C)) (Nat.min (Nat.max 23495 (Nat.sqrt (rn*s^2/207)+C)) (Nat.min (Nat.max 45532 (Nat.sqrt (rn*s^2/219)+C)) (Nat.max 181337 (Nat.sqrt (rn*s^2/243)+C))))))))))))));let small:=fun a=>min ((a*s+6)/7) (min (max ((2*(a*s)+1)/29) 61) (min (max ((2*(a*s)+1)/33) 71) (min (max ((2*(a*s)+1)/37) 132) (min (max ((2*(a*s)+1)/41) 248) (min (max ((2*(a*s)+1)/45) 470) (min (max ((2*(a*s)+1)/49) 893) (min (max ((2*(a*s)+1)/53) 1707) (min (max ((2*(a*s)+1)/57) 3273) (min (max ((2*(a*s)+1)/61) 6298) (min (max ((2*(a*s)+1)/65) 12149) (min (max ((2*(a*s)+1)/69) 23495) (min (max ((2*(a*s)+1)/73) 45532) (max ((2*(a*s)+1)/81) 181337)))))))))))));let c:=cap 8 49 16 7 3;let c5:=cap 4 21 8 3 2;let c7:=cap 10 49 20 7 2;let e:=cap 5 21 10 3 5;(w-min w ((8*B+11)/(75*s)+1))*min (small 5) c+(min w ((8*B+11)/(75*s)+1)-min w ((8*B+11)/(105*s)+1))*min (small 7) c+(min w ((8*B+11)/(105*s)+1)-min w ((8*B+11)/(150*s)+1))*min (small 10) c+min w ((8*B+11)/(150*s)+1)*c+w5*(c7-c)+w7*(c5-c)+w35*(e+c-c7-c5)))→ 1170320*((8*B+11) / 5)^4 < (w+2)^17 ∨ 110172446671147734642461*((8*B+11) / 5)^8 < (w+2)^39→ 1170320*((8*B+11)/25)^4<(w5+2)^17∨110172446671147734642461*((8*B+11)/25)^8<(w5+2)^39→ 1170320*((8*B+11)/35)^4<(w7+1)^17∨110172446671147734642461*((8*B+11)/35)^8<(w7+1)^39→ 663*((8*B+11)/175)<50*(w35+1)^4∨1170320*((8*B+11)/175)^4<(w35+1)^17∨110172446671147734642461*((8*B+11)/175)^8<(w35+1)^39→ s1≤ s2→ s2≤ s3→ s3≤ s4→ s4≤ s5→ s5≤ s6→ s6≤ s7→ s7≤ s8→ k0≤ k1→ k1≤ k2→ k2≤ k3→ k3≤ k4→ k4≤ k5→ k5≤ k6→ k6≤ k7→ k7≤ k8→ 3^k0≤ 43^m→ 3^k1≤ (10*s1^2+1)^m→ 3^k2≤ (10*s2^2+1)^m→ 3^k3≤ (10*s3^2+1)^m→ 3^k4≤ (10*s4^2+1)^m→ 3^k5≤ (10*s5^2+1)^m→ 3^k6≤ (10*s6^2+1)^m→ 3^k7≤ (10*s7^2+1)^m→ 3^k8≤ (10*s8^2+1)^m→ (∑ ℓ∈ L, if ℓ≤ 10*s1^2 then k0 else if ℓ≤ 10*s2^2 then k1 else if ℓ≤ 10*s3^2 then k2 else if ℓ≤ 10*s4^2 then k3 else if ℓ≤ 10*s5^2 then k4 else if ℓ≤ 10*s6^2 then k5 else if ℓ≤ 10*s7^2 then k6 else if ℓ≤ 10*s8^2 then k7 else k8)≤ m*B∧ k8*L.card≤ m*B+(k1 - k0)*F s1+(k2 - k1)*F s2+(k3 - k2)*F s3+(k4 - k3)*F s4+(k5 - k4)*F s5+(k6 - k5)*F s6+(k7 - k6)*F s7+(k8 - k7)*F s8)) := by
  intro t B L ht hb hL
  obtain ⟨hpr, hsmall, hbig, hprod, hY⟩ :=
    Conjectures.ArxivProblems.EvenBandBlockingSetModFiveSevenCapTradeoffBound t B L ht hb hL
  refine ⟨hpr, hsmall, hbig, hprod, fun Y => ?_⟩
  obtain ⟨D, f, hD, hf, hcount, htail, htrade⟩ := hY Y
  refine ⟨D, f, hD, hf, ?_, htail, ?_⟩
  swap
  · intro w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F hF
    refine htrade w w5 w7 w35 m s1 s2 s3 s4 s5 s6 s7 s8 k0 k1 k2 k3 k4 k5 k6 k7 k8 F ?_
    intro s
    simpa only [Nat.reduceMul, show (3 : ℕ) ≠ 7 by decide, ↓reduceIte] using hF s
  intro d hd
  obtain ⟨a, b, c, e, g, h7, h15, h8⟩ := hcount d hd
  refine ⟨a, b, c, e, g, h7, h15, h8, ?_⟩
  rw [hD] at hd
  obtain ⟨_, hd7, h3, ho⟩ := Finset.mem_filter.mp hd
  refine BandEleven.extra (by omega : 0 < d) ?_ ho h3 h7
  intro l hl
  obtain ⟨hl', hlY⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hl).1
  have hdiv := (hf l hl').2.2
  rw [(Finset.mem_filter.mp hl).2] at hdiv
  refine ⟨?_, (hpr l hl').1, hlY, hdiv, (hpr l hl').2.1⟩
  rw [hL] at hl'
  exact (Finset.mem_filter.mp hl').2.1
