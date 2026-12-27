import Conjectures.OddPerfect.ZelinskyZ12First103.Half103Defs

namespace Conjectures.OddPerfect.ZelinskyZ12First103
open Conjectures.OddPerfect.ZelinskyZ12First313

/-! The half-sum congruence step follows Z12Pair.sumCheck_sound.
Here both half-sum bounds use the radical interval directly. -/
namespace Z12Gen.Example103
open Z12Pair Zed08 Z12Reduce

theorem scanHalf_sound {P T l h u v : ℕ}
    (hc : scanHalf P T l h = true)
    (hp : 0 < P) (hpt : P < T) (hu : 1 < u)
    (huo : Odd u) (hvo : Odd v) (huv : u < v)
    (he : P*u*v = T*(u-1)*(v-1)+3)
    (hl : l ≤ P*(u*v)) (hh : P*(u*v) ≤ h) : False := by
  simp only [scanHalf,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨heq,hall⟩ := hc
  let D := T-P
  let L := (D*l + (T+3)*P)/(2*T*P)
  let U := (D*h + (T+3)*P)/(2*T*P)
  let g := Nat.gcd D (2*T)
  let M := D/g
  let r := (T+3)/g * hint D 64 D (2*T % D) 0 1 + M - (L % M)
  let b := L + r % M
  have hD : 0 < D := Nat.sub_pos_of_lt hpt
  have hM : 0 < M := Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ hD)
  let s := (u+v)/2
  have hsu : 2*s = u+v := by unfold s; rw [Nat.odd_iff] at huo hvo; omega
  have hprod := product_eq hpt hu huv hsu he
  have hcalc : D*(P*(u*v))+(T+3)*P = 2*T*P*s := by
    calc
      _ = ((T-P)*(u*v)+(T+3))*P := by unfold D; ring
      _ = _ := by rw [← hprod]; ring
  have hfloor : L ≤ s := by
    apply Nat.div_le_of_le_mul
    rw [← hcalc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left D hl) _
  have hcap : s ≤ U := by
    have ht := hp.trans hpt
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*T*P)).mpr
    rw [mul_comm s,← hcalc]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left D hh) _
  have hs : (2*T)*s ≡ T+3 [MOD T-P] := by
    change (2*T)*s % (T-P) = (T+3) % (T-P)
    rw [hprod,Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]
  have h₀ : (2*T)*b ≡ (2*T)*s [MOD D] := Nat.ModEq.trans heq hs.symm
  have hcancel : b ≡ s [MOD M] := Nat.ModEq.cancel_left_div_gcd hD h₀
  have hbs : b ≤ s := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hfloor
    rw [ha] at hcancel
    have hmod : (r % M) % M = a % M := Nat.ModEq.add_left_cancel' L hcancel
    rw [Nat.mod_mod] at hmod
    unfold b
    have hle := (show r % M = a % M from hmod).le.trans (Nat.mod_le a M)
    omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hbs).mp hcancel
  have hi' : b + M*i = s := by omega
  have hlim : i < (U+M-b)/M := by
    apply (Nat.le_div_iff_mul_le hM).mpr
    rw [Nat.succ_mul i M,mul_comm i]
    omega
  have hbad : skipsSum D T (b+M*i) = true :=
    allBetween_sound (i := i) hall (Nat.zero_le _) hlim
  unfold D at hbad
  rw [hi',skipsSum_false hpt hu huv hsu he] at hbad
  contradiction

theorem scanBox_sound {b : Rect} (hc : scanBox b = true) : Closed b := by
  intro n y u v s hyu huv h
  obtain ⟨hy0,hy1,hl,hh⟩ := h
  have hB : 13689216 < y := s.yB
  have he : 41067645*y*u*v = 41067648*(y-1)*(u-1)*(v-1)+3 := by
    have hsum := s.sum
    change (y-13689216)*(u*v) + 13689216*(y-1) + 1 = 13689216*(y-1)*(u+v) at hsum
    zify [hB.le,show 1 ≤ y by omega,show 1 ≤ u by omega,show 1 ≤ v by omega] at hsum ⊢
    linarith only [hsum]
  have hg : 3 % Nat.gcd 41067645 (y-1) = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    have hd := dvd_mul_of_dvd_right (Nat.gcd_dvd_right 41067645 (y-1)) 41067648
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd (u-1)) (v-1))).mp
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) _) _
  have hp := gcdSmall_of_prime (k := 8) s.yp (by norm_num; omega)
  obtain ⟨i,hi⟩ := s.yo
  have hcheck := allBetween_sound (i:=i) (show allBetween
    (fun i => scanY b.lo b.hi (2*i+1)) 20 (b.y0/2) ((b.y1+1)/2) = true from hc)
    (by omega) (by omega)
  rw [← hi] at hcheck
  simp only [scanY,hp,hg,couldPrime_ok s.yp,bne_self_eq_false,
    Bool.not_true,Bool.false_or] at hcheck
  have hpu := Nat.prime_of_mem_primeFactors (show u ∈ n.primeFactors by
    rw [← s.primes]; simp [Param.support])
  have hpv := Nat.prime_of_mem_primeFactors (show v ∈ n.primeFactors by
    rw [← s.primes]; simp [Param.support])
  have hr : Z12Reduce.rad n = 41067645*y*(u*v) := s.product
  rw [hr] at hl hh
  exact scanHalf_sound hcheck (by omega) (by omega) hpu.one_lt
    (hpu.odd_of_ne_two (by omega)) (hpv.odd_of_ne_two (by omega)) huv he hl hh

theorem scanIndex_sound {i : ℕ} (hc : scanIndex i = true) : Done i :=
  scanBox_sound hc

end Z12Gen.Example103

end Conjectures.OddPerfect.ZelinskyZ12First103
