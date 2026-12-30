import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Run
import Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013.Double
import Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374.Rows

namespace Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013

open Conjectures.OddPerfect.ZelinskyZ12Tail353Middle Conjectures.OddPerfect.ZelinskyZ12Tail277Part3365Part3374
namespace HalfFast

set_option maxHeartbeats 4000000 in
theorem table : ∀ i j : Fin 64, nonSquare i.val (j.val*j.val) = false := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem primorial_mod : Z12Fast.intervalProduct 13 0 % primorial = 0 := by
  decide +kernel
end HalfFast
namespace HalfFast
open Z11

lemma nonSquare_false {q z : ℕ} (hq : q < 64) : nonSquare q (z*z) = false := by
  by_cases h0 : q = 0
  · subst q; rfl
  have hm := Nat.mod_lt z (Nat.pos_of_ne_zero h0)
  have h := table ⟨q,hq⟩ ⟨z % q,hm.trans hq⟩
  change nonSquare q ((z % q)*(z % q)) = false at h
  unfold nonSquare at h ⊢
  have he : ((z % q)*(z % q)) % q = z*z % q := (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
  change (Nat.ble 1 q && Nat.ble 1 (Nat.mod
    (Nat.shiftRight mask (Nat.add (Nat.mul 64 q) (((z % q)*(z % q)) % q))) 2)) = false at h
  rw [he] at h
  exact h

variable {P T u v m s n j qs : ℕ}

lemma sieve_bound (h : Z12Double.Solution P T u v)
    (hs : sieve (T-P) T (P*T-(T-P)*3) (Z12Double.period P T) j s qs = true)
    (hl : s ≤ Z12Double.half u v)
    (he : Z12Double.half u v ≡ s [MOD Z12Double.period P T]) :
    s + Z12Double.period P T * j ≤ Z12Double.half u v := by
  induction j generalizing s qs with
  | zero => simpa using hl
  | succ j ih =>
    rw [sieve,Bool.and_eq_true] at hs
    have hlt : s < Z12Double.half u v := by
      rcases lt_or_eq_of_le hl with h'|rfl
      · exact h'
      let z := (T-P)*((v-u)/2)
      have hh : ((T-P)*Z12Double.half u v-T)^2 - (P*T-(T-P)*3) = z*z := by
        have hp := h.large
        have ht := h.less
        have hi := Nat.mul_le_mul (Nat.sub_le T P) hp.le
        rw [Nat.mul_comm T P] at hi
        have hx := Z12Double.discriminant h
        change _ = z^2 + P*T at hx
        rw [pow_two z] at hx
        omega
      have ha := hs.1
      rw [pow_two] at hh
      change nonSquare (qs % 64) (((T-P)*Z12Double.half u v-T)*
        ((T-P)*Z12Double.half u v-T) - (P*T-(T-P)*3)) = true at ha
      rw [hh, nonSquare_false (Nat.mod_lt qs (by decide : 0 < 64))] at ha
      contradiction
    have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) he.symm.dvd'
    have hz : Z12Double.half u v ≡ s + Z12Double.period P T [MOD Z12Double.period P T] := by
      change Z12Double.half u v % Z12Double.period P T =
        (s+Z12Double.period P T) % Z12Double.period P T
      rw [Nat.add_mod_right]
      exact he
    rw [Nat.mul_succ]
    have := ih (s:=s + Z12Double.period P T) hs.2 (by omega) hz
    omega

lemma trials_bound {a : ℕ} (h : Z12Double.Solution P T u v)
    (ht : trials T (T-P) n a = true) (ha : Odd a) (hl : a ≤ u) : a + 2*n ≤ u := by
  induction n generalizing a with
  | zero => simpa using hl
  | succ n ih =>
    rw [trials,Bool.and_eq_true,Nat.ble_eq] at ht
    have hlt : a < u := by
      rcases hl.eq_or_lt with rfl|hc
      · have hh := ht.1
        change 1 ≤ (T*(a-1)-3) % ((T-P)*a-T) at hh
        rw [← Z12Double.equation h,Nat.mul_mod_right] at hh
        omega
      exact hc
    obtain ⟨i,hi⟩ := ha
    obtain ⟨k,hk⟩ := h.oddU
    have := ih (a:=a+2) ht.2 ⟨i+1,by omega⟩ (by omega)
    omega

theorem half_sound (hc : half P T m s n j qs = true)
    (h : Z12Double.Solution P T u v) (hm : m < u) : False := by
  simp only [half, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨hl,he⟩,hs⟩,ht⟩,hc⟩ := hc
  have hmod := Z12Double.half_mod (s:=s) h he
  have hk := sieve_bound (j:=j) (qs:=qs) h hs (Z12Double.start_bound h hl hmod) hmod
  have hu : Z12Double.firstOdd P T m + 2*n ≤ u := by
    refine trials_bound h ht ⟨_,rfl⟩ ?_
    have hx : T/(T-P) < u := Nat.div_lt_of_lt_mul h.lower
    obtain ⟨a,ha⟩ := h.oddU
    unfold Z12Double.firstOdd
    omega
  have hf := Z12Double.cap h hu (Z12Double.lower_pos _ _ _ _ h.less).le
  let l := Z12Double.firstOdd P T m + 2*n
  have hb := Nat.mul_le_mul_left (2*((T-P)*l-T)) hk
  change (T-P)*l*l < 2*((T-P)*l-T)*(s + Z12Double.period P T*j) + (T+3) at hc
  change 2*((T-P)*l-T)*Z12Double.half u v + T+3 ≤ (T-P)*l*l at hf
  omega

private theorem eq_choose {α : Type} (n m : Nat) (x y : α) :
    (bif Nat.beq n m then x else y) = (if n = m then x else y) := by
  by_cases h : n = m
  · rw [ite_eq_left h, Nat.beq_eq.mpr h]; rfl
  rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp h)]; rfl

theorem point_ok {c : Nat} {xs : List Nat}
    (hc : point P T m c = true)
    (hp : Odd P) (ht : Even T) (hT : 4 ≤ T) (hpt : P < T) (hm : 16 ≤ m) (hp3 : 3 < P)
    (hs : tailOK P T m 2 xs) : False := by
  rw [point,eq_choose] at hc
  split at hc
  case isFalse => exact Z11Compact.point_ok hc hp ht hT hpt hm hs
  cases xs with
  | nil => have := hs.2.2.1; simp at this
  | cons x xs =>
    obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds hp ht hT hpt (by omega) hs
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hrest.2.2.1
    obtain ⟨_,hoy,hxy⟩ := hrest.2.1 y List.mem_cons_self
    obtain ⟨hx,hox,hmx⟩ := hs.2.1 x List.mem_cons_self
    have he := hrest.2.2.2
    simp only [List.prod_cons,List.prod_nil,Zed08.mProd_cons,mul_one,
      show Zed08.mProd [] = 1 by rfl] at he
    have hx' : T < (T-P)*x := by
      rw [Nat.sub_mul]
      rw [Nat.mul_sub_one] at hlt
      omega
    exact half_sound hc (u:=x) (v:=y)
      ⟨hp3,hpt,hp,ht,hox,hoy,hx.one_lt,hxy,hx',he⟩ hmx

theorem drop_off {x P : Nat} (hp : x.Prime) (_hx : 16 < x)
    (hg : 3 % Nat.gcd P (x-1) = 0) : drop P x = false := by
  change (Nat.ble 1 (3 % Nat.gcd P (x-1)) ||
    Nat.ble 8193 x && Nat.ble 2 (Nat.gcd x primorial)) = false
  rw [hg]
  by_cases ha : 8193 ≤ x
  · have hn : ¬ x ∣ primorial := by
      intro hd
      have hh : x ∣ Z12Fast.intervalProduct 13 0 := hd.trans (Nat.dvd_of_mod_eq_zero primorial_mod)
      rw [Z11Compact.interval_eq] at hh
      exact Zed08.primeAvoidsInterval hp (by norm_num; omega) hh
    rw [(hp.coprime_iff_not_dvd.mpr hn).gcd_eq_one, Nat.ble_eq.mpr ha]; rfl
  rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp ha)]
  rfl

theorem gap_ok {P a b x : Nat} (hc : gap P a b = true)
    (hp : x.Prime) (hx : 16 < x) (ho : Odd x) (hg : 3 % Nat.gcd P (x-1) = 0)
    (hl : a ≤ x) (hu : x < b) : False := by
  have h : ∀ k d j : Nat, jump P d k j = true → ∀ i, j ≤ i → i < d → drop P (2*i+1) = true := by
    intro k d
    induction k with
    | zero =>
      intro j ht i h1 h2
      rw [jump,Nat.ble_eq] at ht
      omega
    | succ k ih =>
      intro j ht i h1 h2
      rw [jump,Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at ht
      rcases ht with ht|⟨hf,hr⟩
      · omega
      rcases eq_or_lt_of_le h1 with rfl|hle
      · exact hf
      exact ih _ hr i hle h2
  obtain ⟨i,rfl⟩ := ho
  have bad := h 700 (b/2) (a/2) hc i (by omega) (by omega)
  rw [drop_off hp hx hg] at bad
  contradiction

theorem gap_block {P T m r a b : Nat} (hc : gap P a b = true) : Z11Compact.Block P T m r a b := by
  rintro x hl hu xs ⟨hp,ht,hT,hpt,hm⟩ hs
  obtain ⟨_,_,_,hg,_⟩ := step_bounds (r:=r+1) hp ht hT hpt (by omega) hs
  obtain ⟨hx,ho,hmx⟩ := hs.2.1 x List.mem_cons_self
  exact gap_ok hc hx (by omega) ho hg hl hu

theorem scan_block {P T m k a b c : Nat} (hc : scan P T b k a c = true) :
    Z11Compact.Block P T m 0 a b := by
  induction k generalizing a c with
  | zero => contradiction
  | succ k ih =>
    rw [scan,eq_choose] at hc
    split at hc
    · exact gap_block hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hleft,hpoint⟩,hright⟩ := hc
    intro x ha hb
    rcases lt_trichotomy x (Nat.add a (Nat.mod c 2048)) with h|h|h
    · exact gap_block hleft x ha h
    · subst x
      rintro xs ⟨hp,ht,hT,hpt,hm⟩ hs
      obtain ⟨_,_,hlt,_,hrest⟩ := step_bounds (r:=1) hp ht hT hpt (by omega) hs
      obtain ⟨_,ho,hmx⟩ := hs.2.1 _ List.mem_cons_self
      exact point_ok hpoint (hp.mul ho) (ht.mul_right _) (hT.trans
        (Nat.le_mul_of_pos_right _ (by change 0 < _ - 1;omega))) hlt (by omega) (by
        have hp0 := hp.pos
        exact lt_of_lt_of_le (by omega : 3 < _) (Nat.le_mul_of_pos_left _ hp0)) hrest
    · exact ih hright x h hb

theorem Ys.block {P T m a b : Nat} (hc : Ys P T a b) : Z11Compact.Block P T m 0 a b := by
  induction hc with
  | join _ _ hl hr => exact hl.join hr
  | @leaf a b cs h =>
    induction cs generalizing a with
    | nil =>
      rw [batch,Nat.ble_eq] at h
      intro x ha hb
      omega
    | cons c cs ih =>
      rw [batch,Bool.and_eq_true] at h
      intro x ha hb
      rcases lt_or_ge x (a+1200) with ht|ht
      · exact scan_block h.1 x ha (lt_min hb ht)
      exact ih h.2 x ht hb

end HalfFast

end Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013
