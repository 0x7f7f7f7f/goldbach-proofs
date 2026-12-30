import Mathlib

namespace Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013

/- The doubled half-sum progression for Puv = T(u-1)(v-1)+3, together
   with a square-residue obstruction for a proposed half-sum. -/
namespace Z12Double

structure Solution (P T u v : ℕ) : Prop where
  large : 3 < P
  less : P < T
  oddP : Odd P
  oddT : Even T
  oddU : Odd u
  oddV : Odd v
  one : 1 < u
  order : u < v
  lower : T < (T-P)*u
  eq : P*u*v = T*(u-1)*(v-1)+3

def half (u v : ℕ) := (u+v)/2

def period (P T : ℕ) := 2*(T-P) / Nat.gcd (2*(T-P)) P

variable {P T u v : ℕ}

lemma doubled (h : Solution P T u v) :
    P*half u v ≡ (P+3)/2 [MOD 2*(T-P)] := by
  obtain ⟨a,ha⟩ := h.oddU
  obtain ⟨b,hb⟩ := h.oddV
  have hk : half u v = a+b+1 := by unfold half; omega
  have ht := h.less
  have he := h.eq
  rw [ha,hb,Nat.add_sub_cancel,Nat.add_sub_cancel] at he
  have hm : 2*(P*half u v) = 2*(2*(T-P)*(a*b))+P+3 := by
    rw [hk]
    zify [ht.le] at he ⊢
    linear_combination he
  have hk' : P*half u v = 2*(T-P)*(a*b)+(P+3)/2 := by omega
  change (P*half u v) % (2*(T-P)) = _
  rw [hk',Nat.add_mod,Nat.mul_mod_right,zero_add,Nat.mod_mod]

lemma doubled_period (h : Solution P T u v) :
    period P T = 2*((T-P)/Nat.gcd (T-P) (2*T)) := by
  have hcop : Nat.Coprime 2 P := Nat.coprime_two_left.mpr h.oddP
  have ho : Odd (T-P) := Nat.Even.sub_odd h.less.le h.oddT h.oddP
  have hg : Nat.gcd (T-P) T = Nat.gcd (T-P) P := by
    rw [Nat.gcd_comm _ T,Nat.gcd_comm _ P]
    exact Nat.ModEq.gcd_eq (Nat.modEq_sub (Nat.le_of_lt h.less))
  unfold period
  rw [hcop.gcd_mul_left_cancel, (Nat.coprime_two_left.mpr ho).gcd_mul_left_cancel_right,
    hg, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]

lemma half_mod {s : ℕ} (h : Solution P T u v)
    (hs : P*s ≡ (P+3)/2 [MOD 2*(T-P)]) :
    half u v ≡ s [MOD period P T] :=
  Nat.ModEq.cancel_left_div_gcd (Nat.mul_pos (by decide) (Nat.sub_pos_of_lt h.less))
    ((doubled h).trans hs.symm)

lemma twice (h : Solution P T u v) : 2*half u v = u+v := by
  obtain ⟨_,ha⟩ := h.oddU
  obtain ⟨_,hb⟩ := h.oddV
  unfold half
  omega

lemma discriminant (h : Solution P T u v) :
    ((T-P)*half u v-T)^2 + (T-P)*3 =
      ((T-P)*((v-u)/2))^2 + P*T := by
  have he := h.eq
  have ht := h.less
  have hu := h.one
  have hv := h.order
  have hk := twice h
  have hh : u ≤ half u v := by omega
  have hpos := h.lower.trans_le (Nat.mul_le_mul_left _ hh)
  have h1 : u + (v-u)/2 = half u v := by omega
  have h2 : v = half u v+(v-u)/2 := by omega
  generalize (v-u)/2 = z at h1 h2 ⊢
  generalize half u v = k at h1 h2 hpos ⊢
  zify [ht.le,hpos.le,hu.le,(hu.trans hv).le] at he h1 h2 ⊢
  have hu' : (u:ℤ) = k-z := by linarith only [h1]
  rw [hu',h2] at he
  linear_combination -((T:ℤ)-P)*he

lemma first_half (h : Solution P T u v) : 2*T/(T-P) ≤ half u v := by
  have hs := discriminant h
  have hp := h.large
  have ht := h.less
  have had : P^2 < ((T-P)*half u v-T)^2 := by
    have hgt := Nat.mul_lt_mul_of_pos_left hp (Nat.sub_pos_of_lt ht)
    rw [Nat.sub_mul T P P, Nat.sub_mul T P 3] at hgt
    have hu := Nat.mul_le_mul_right P ht.le
    have hv := Nat.mul_le_mul_right 3 ht.le
    have hpos := Nat.zero_le (((T-P)*((v-u)/2))^2)
    rw [Nat.sub_mul T P 3] at hs
    rw [pow_two P]
    rw [Nat.mul_comm P T] at hs
    omega
  have ha : P < (T-P)*half u v-T := by
    by_contra! hn
    exact had.not_ge (Nat.pow_le_pow_left hn 2)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt ht)).mpr
  rw [Nat.succ_mul (half u v), Nat.mul_comm (half u v)]
  omega

/-- A certificate for the absence of a square at the proposed half-sum.
The modulus can be composite. -/
def obstructed (P T k q : ℕ) : Bool :=
  decide (0 < q) && (List.range q).all fun z =>
    ((((T-P)*k-T)^2+(T-P)*3) % q) != ((z^2+P*T) % q)

lemma obstruction {q : ℕ} (h : Solution P T u v) :
    obstructed P T (half u v) q = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rw [obstructed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  let w := (T-P)*((v-u)/2)
  have hfail := ht.2 (w % q) (List.mem_range.mpr (Nat.mod_lt _ ht.1))
  rw [discriminant h] at hfail
  have hw : (w % q)^2 % q = w^2 % q := (Nat.mod_modEq w q).pow 2
  have hw' : ((w % q)^2+P*T) % q = (w^2+P*T) % q :=
    (Nat.ModEq.add_right _ (show (w % q)^2 ≡ w^2 [MOD q] from hw))
  rw [hw'] at hfail
  exact (bne_iff_ne.mp hfail) rfl

lemma cap (h : Solution P T u v) {l : ℕ} (hl : l ≤ u) (hd : T ≤ (T-P)*l) :
    2*((T-P)*l-T)*half u v + T+3 ≤ (T-P)*l*l := by
  have hk := twice h
  have hv := h.order
  have he := h.eq
  have hu := h.one
  have ht := h.less
  have hpos := Nat.zero_le ((T-P)*((u-l)*(v-l)))
  zify [ht.le,hd,hu.le,(hu.trans hv).le,hl,hl.trans hv.le] at hk he hpos ⊢
  linear_combination hpos + ((T:ℤ)-P)*l * hk - T*hk - he

end Z12Double
namespace Z12Double

/-- Each list element supplies one modulus for one successive candidate half-sum. -/
def skip (P T : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | s, q::qs => obstructed P T s q && skip P T (s+period P T) qs

def firstOdd (P T m : ℕ) : ℕ :=
  2*(max (m+1) (T/(T-P)+1) / 2)+1

def trial (P T m n : ℕ) : Bool :=
  (List.range n).all fun i =>
    let u := firstOdd P T m + 2*i
    (T*(u-1)-3) % ((T-P)*u-T) != 0

/-- Certificate data consist of the starting half-sum, a count of trial divisions,
    and a list of small moduli. None of these fields is trusted. -/
def check (P T m s n : ℕ) (qs : List ℕ) : Bool :=
  let D := T-P
  let l := firstOdd P T m + 2*n
  let k := s + period P T * qs.length
  decide (s < 2*T/D + period P T) &&
    (P*s % (2*D) == (P+3)/2 % (2*D)) &&
    skip P T s qs &&
    trial P T m n &&
    decide (D*l*l < 2*(D*l-T)*k + T+3)

variable {P T u v s n m : ℕ}

lemma start_bound (h : Solution P T u v)
    (hl : s < 2*T/(T-P) + period P T)
    (he : half u v ≡ s [MOD period P T]) : s ≤ half u v := by
  by_contra! hlt
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) he.dvd'
  have := first_half h
  omega

lemma skip_bound {qs : List ℕ} (h : Solution P T u v)
    (hs : skip P T s qs = true) (hl : s ≤ half u v)
    (he : half u v ≡ s [MOD period P T]) :
    s + period P T * qs.length ≤ half u v := by
  induction qs generalizing s with
  | nil => simpa using hl
  | cons q qs ih =>
    rw [skip,Bool.and_eq_true] at hs
    have hlt : s < half u v := by
      rcases lt_or_eq_of_le hl with h'|rfl
      · exact h'
      · have := hs.1
        rw [obstruction h] at this
        contradiction
    have hg := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) he.symm.dvd'
    have hz : half u v ≡ s + period P T [MOD period P T] := by
      change half u v % period P T = (s+period P T) % period P T
      rw [Nat.add_mod_right]
      exact he
    rw [List.length_cons, Nat.mul_succ]
    have := ih hs.2 (by omega) hz
    omega

lemma equation (h : Solution P T u v) :
    ((T-P)*u-T)*v = T*(u-1)-3 := by
  have ht := h.less
  have hu := h.one
  have hv := h.order
  have he := h.eq
  have hd := h.lower
  have hh : ((T-P)*u-T)*v + 3 = T*(u-1) := by
    zify [ht.le,hu.le,(hu.trans hv).le,hd.le] at he ⊢
    linear_combination -he
  omega

lemma trial_bound (h : Solution P T u v) (hm : m < u)
    (ht : trial P T m n = true) : firstOdd P T m + 2*n ≤ u := by
  have hu : T/(T-P) < u := Nat.div_lt_of_lt_mul h.lower
  have hf : firstOdd P T m ≤ u := by
    obtain ⟨a,ha⟩ := h.oddU
    unfold firstOdd
    omega
  by_contra! hlt
  let i := (u-firstOdd P T m)/2
  have hi : i < n := by unfold i; omega
  have heq : firstOdd P T m + 2*i = u := by
    obtain ⟨a,ha⟩ := h.oddU
    unfold i firstOdd
    unfold firstOdd at hf
    omega
  rw [trial,List.all_eq_true] at ht
  have bad := ht i (List.mem_range.mpr hi)
  dsimp only at bad
  rw [heq, ← equation h, Nat.mul_mod_right] at bad
  contradiction

lemma lower_pos (P T m n : ℕ) (hpt : P < T) :
    T < (T-P)*(firstOdd P T m + 2*n) := by
  rw [Nat.mul_comm]
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hpt)).mp
  unfold firstOdd
  omega

theorem check_sound {qs : List ℕ} (hc : check P T m s n qs = true)
    (h : Solution P T u v) (hm : m < u) : False := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hl,he⟩,hs⟩,ht⟩,hc⟩ := hc
  have hmod := half_mod (s:=s) h he
  have hk := skip_bound h hs (start_bound h hl hmod) hmod
  have hu := trial_bound h hm ht
  have hf := cap h hu (lower_pos _ _ _ _ h.less).le
  have hb := Nat.mul_le_mul_left (2*((T-P)*(firstOdd P T m + 2*n)-T)) hk
  omega

/-- One checked pair of initial segment products excludes all larger odd u,v satisfying the equation. -/
theorem excludes {qs : List ℕ} (hc : check P T m s n qs = true)
    (hp : 3 < P) (hpt : P < T) (ho : Odd P) (ht : Even T)
    (hu : 1 < u) (huv : u < v) (hou : Odd u) (hov : Odd v) (hm : m < u)
    (he : P*u*v = T*(u-1)*(v-1)+3) : False := by
  have hd : T < (T-P)*u := by
    have hh : (T-P)*u*v = T*(u+v)-T-3 := by
      have heq : (T-P)*u*v + T+3 = T*(u+v) := by
        zify [hpt.le,hu.le,(hu.trans huv).le] at he ⊢
        linear_combination -he
      omega
    have hh' : 3 < T*(u-1) :=
      (hp.trans hpt).trans_le (Nat.le_mul_of_pos_right _ (by omega))
    have hg : T*(u+v) = T*(u-1)+T+T*v := by
      rw [Nat.mul_add,Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
    exact Nat.lt_of_mul_lt_mul_right (show T*v < (T-P)*u*v from by omega)
  exact check_sound hc ⟨hp,hpt,ho,ht,hou,hov,hu,huv,hd,he⟩ hm

end Z12Double

end Conjectures.OddPerfect.ZelinskyZ12Tail257Middle75013Part75013
