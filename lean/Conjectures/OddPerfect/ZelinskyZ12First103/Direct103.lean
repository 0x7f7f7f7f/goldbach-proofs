import Conjectures.OddPerfect.ZelinskyZ12First103.UData103

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! The fixed point equation for u gives certified lower and upper endpoints
by iterating monotone maps, then (E u - A) must divide A (u - 1) - 1. -/

namespace Z12Gen.Example103
open Z12Reduce

private theorem monotoneF (p A : ℕ) {x y : ℕ} (h : x ≤ y) :
    p*x*(A*(x-1)-1) ≤ p*y*(A*(y-1)-1) :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ h)
    (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h _)) _)

private theorem step_lo {p A E R hi u x : ℕ} (hx : x ≤ u)
    (hr : R ≤ hi) (hl : A < E*u)
    (hprod : p*u*(A*(u-1)-1) = (E*u-A)*R) :
    stepU p A E hi x ≤ u := by
  have hw : p*x*(A*(x-1)-1)/hi ≤ E*u-A := by
    apply Nat.div_le_of_le_mul
    exact (monotoneF p A hx).trans
      (hprod.trans_le (by rw [Nat.mul_comm hi]; exact Nat.mul_le_mul_left _ hr))
  exact Nat.div_le_of_le_mul (by omega)

private theorem step_hi {p A E R lo u x : ℕ} (hx : u ≤ x)
    (hr : lo ≤ R) (hlo : 0 < lo) (he : 0 < E) (hl : A < E*u)
    (hprod : p*u*(A*(u-1)-1) = (E*u-A)*R) :
    u ≤ stepU p A E lo x := by
  have hw : E*u-A ≤ p*x*(A*(x-1)-1)/lo := by
    apply (Nat.le_div_iff_mul_le hlo).mpr
    exact (Nat.mul_le_mul_left _ hr).trans (hprod.symm.trans_le (monotoneF p A hx))
  apply (Nat.le_div_iff_mul_le he).mpr
  rw [Nat.mul_comm u]
  omega

private theorem walk_sound {A E H t i j : ℕ} (hc : walk A E H t i = true)
    (hij : i ≤ j) (hj : 2*j+1 ≤ H) (hb : (A*(2*j)-1) % (E*(2*j+1)-A) = 0) :
    False := by
  induction t generalizing i with
  | zero => rw [walk, decide_eq_true_eq] at hc; omega
  | succ t ih =>
    simp only [walk,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hc
    rcases hc with h|⟨ha,ht⟩
    · omega
    rcases hij.eq_or_lt with e|e
    · subst i; exact ha hb
    · exact ih ht e

private theorem coprime103 {y u v : ℕ}
    (hev : ((y-13689216)*u-13689216*(y-1))*v+1 = 13689216*(y-1)*(u-1)) :
    Nat.gcd 13689215 (y-1) = 1 := by
  let d := Nat.gcd 13689215 (y-1)
  have hd1 : d ∣ 13689215 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ y-1 := Nat.gcd_dvd_right _ _
  have hdE : d ∣ y-13689216 := by
    rw [show y-13689216 = y-1-13689215 by omega]
    exact Nat.dvd_sub hd2 hd1
  have hdA : d ∣ 13689216*(y-1) := dvd_mul_of_dvd_right hd2 _
  have hdW := Nat.dvd_sub (dvd_mul_of_dvd_left hdE u) hdA
  have hone : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hdW v)).mp (by
    rw [hev]; exact dvd_mul_of_dvd_left hdA _)
  exact Nat.eq_one_of_dvd_one hone

private theorem closed_of {b : Rect} (hpositive : 0 < b.lo)
    (hsweep : Swept b.lo b.hi (b.y0/2) ((b.y1+1)/2)) : Closed b := by
  intro n y u v s hyu _ h
  obtain ⟨hy,hy',hlo,hhi⟩ := h
  have hyB : 13689216 < y := s.yB
  obtain ⟨i,hi⟩ := s.yo
  have hc := hsweep i (by omega) (by omega)
  unfold oddCheck at hc
  dsimp only at hc
  rw [← hi] at hc
  let A := 13689216*(y-1)
  let E := y-13689216
  let p := 41067645*y
  have low : A < E*u := s.uLo
  have high : E*u ≤ 2*A := s.uHi
  have ev : (E*u-A)*v+1 = A*(u-1) := s.eq
  have hco := coprime103 (u := u) (y := y) (v := v) ev
  have hsmall := Zed08.gcdSmall_of_prime (k := 9) s.yp (by omega)
  simp only [hco,hsmall,bne_self_eq_false,Bool.not_true,Bool.false_or] at hc
  have hp : p*u*(A*(u-1)-1) = (E*u-A)*rad n := by
    rw [← ev, Nat.add_sub_cancel, show rad n = p*(u*v) from s.product]
    ring
  have hE : 0 < E := Nat.sub_pos_of_lt hyB
  have hseed : A/E ≤ u := Nat.div_le_of_le_mul low.le
  have hseed' : u ≤ 2*A/E := (Nat.le_div_iff_mul_le hE).mpr (by
    rw [Nat.mul_comm u]; exact high)
  have l1 := step_lo hseed hhi low hp
  have l2 := step_lo l1 hhi low hp
  have r1 := step_hi hseed' hlo hpositive hE low hp
  have r2 := step_hi r1 hlo hpositive hE low hp
  have r3 := step_hi r2 hlo hpositive hE low hp
  have hupr : u.Prime := Nat.prime_of_mem_primeFactors (show u ∈ n.primeFactors by
    rw [← s.primes]; simp [Param.support])
  obtain ⟨j,hj⟩ := hupr.odd_of_ne_two (by omega)
  have hm : (A*(2*j)-1) % (E*(2*j+1)-A) = 0 := by
    rw [hj, Nat.add_sub_cancel] at ev
    rw [← ev,Nat.add_sub_cancel,Nat.mul_mod_right]
  have hjl : stepU p A E b.hi (stepU p A E b.hi (A/E))/2 ≤ j := by omega
  rw [hj] at r3
  exact walk_sound hc hjl r3 hm

theorem close12 : Done 12 :=
  closed_of (b := boxes.getD 12 ⟨0,0,0,0⟩) (by decide +kernel) sweep12

theorem close13 : Done 13 :=
  closed_of (b := boxes.getD 13 ⟨0,0,0,0⟩) (by decide +kernel) sweep13

theorem close14 : Done 14 :=
  closed_of (b := boxes.getD 14 ⟨0,0,0,0⟩) (by decide +kernel) sweep14

theorem close15 : Done 15 :=
  closed_of (b := boxes.getD 15 ⟨0,0,0,0⟩) (by decide +kernel) sweep15

theorem close27 : Done 27 :=
  closed_of (b := boxes.getD 27 ⟨0,0,0,0⟩) (by decide +kernel) sweep27

theorem close28 : Done 28 :=
  closed_of (b := boxes.getD 28 ⟨0,0,0,0⟩) (by decide +kernel) sweep28

theorem close29 : Done 29 :=
  closed_of (b := boxes.getD 29 ⟨0,0,0,0⟩) (by decide +kernel) sweep29

theorem close30 : Done 30 :=
  closed_of (b := boxes.getD 30 ⟨0,0,0,0⟩) (by decide +kernel) sweep30

theorem close33 : Done 33 :=
  closed_of (b := boxes.getD 33 ⟨0,0,0,0⟩) (by decide +kernel) sweep33

theorem close34 : Done 34 :=
  closed_of (b := boxes.getD 34 ⟨0,0,0,0⟩) (by decide +kernel) sweep34

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
