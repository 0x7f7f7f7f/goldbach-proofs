import Conjectures.OddPerfect.ZelinskyZ12.Bounds
import Conjectures.OddPerfect.ZelinskyZ12.Boxes

-- SPDX-License-Identifier: Apache-2.0

section
namespace Zed12.Periodic
open Newton

/-- The p-bit row with index r, repeated to cover a window of length n. -/
def spread (t p r n : ℕ) :=
  let m := Nat.sub (bit p) 1
  let h := Nat.div (Nat.sub (bit (Nat.mul p (Nat.add (Nat.div n p) 2))) 1) m
  Nat.mul h (Nat.land (Nat.shiftRight t (Nat.mul p r)) m)

theorem spread_eq {p : ℕ} (hp : 0 < p) (t r n : ℕ) :
    spread t p r n = fill (2^p) (n/p+2) (lane (2^p) t r) := by
  have h : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  change (bit (p*(n/p+2))-1)/(bit p-1)*((t >>> (p*r)) &&& (bit p-1)) = _
  rw [bit_eq,bit_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul, pow_mul, fill, rep_eq h, lane]

theorem raised {p n r i t : ℕ} (hp : 0 < p) (hi : i < p+n)
    (h : t.testBit (p*r+i % p) = true) :
    (spread t p r n).testBit i = true := by
  have hr := Nat.mod_lt i hp
  have hg : i / p < n/p+2 := by
    rw [Nat.div_lt_iff_lt_mul hp,Nat.add_mul,Nat.mul_comm (n / p)]
    have := Nat.div_add_mod n p
    have := Nat.mod_lt n hp
    omega
  rw [spread_eq hp]
  have hb := Nat.one_lt_two_pow hp.ne'
  have he := bit_lane hr (fill (2^p) (n/p+2) (lane (2^p) t r)) (i/p)
  rw [Nat.div_add_mod, lane_fill hb (show lane (2^p) t r < 2^p from Nat.mod_lt _ (by positivity)) hg,
    bit_lane hr] at he
  exact he.symm.trans h

def window (t p y x n : ℕ) :=
  Nat.shiftRight (spread t p (Nat.mod y p) n) (Nat.mod x p)

theorem window_hit {t p y x n j : ℕ} (hp : 0 < p) (hj : j < n)
    (h : t.testBit (p*(y % p)+(x+j) % p) = true) :
    (window t p y x n).testBit j = true := by
  change ((spread t p (y % p) n) >>> (x % p)).testBit j = true
  rw [Nat.testBit_shiftRight]
  apply raised hp (Nat.add_lt_add (Nat.mod_lt _ hp) hj)
  rwa [Nat.mod_add_mod]

theorem meet {a b i : ℕ} (ha : a.testBit i = true) (hb : b.testBit i = true) :
    (Nat.land a b).testBit i = true := by
  change (a &&& b).testBit i = true
  rw [Nat.testBit_and,ha,hb]
  rfl

def clip (n : ℕ) := Nat.sub (bit n) 1

theorem clip_spec {i n : ℕ} (hi : i < n) : (clip n).testBit i = true := by
  change (bit n - 1).testBit i = true
  rw [bit_eq,Nat.testBit_two_pow_sub_one]
  simp [hi]

end Zed12.Periodic
end

section
namespace Zed12.Mask
open Residues Periodic

noncomputable section

def allowed (p i : ℕ) :=
  cond (Nat.beq p 90) (admissible i) (!Nat.beq i 0)

theorem allow_prime {p y : ℕ} (hp : 1 < p) (hy : y.Prime) (hl : p < y) :
    allowed p (y % p) = true := by
  simp only [allowed,Bool.cond_eq_ite,Nat.beq_eq]
  split
  · rename_i he
    subst p
    exact adm hy (by omega)
  · rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun h => prime_remainder hy p hp hl (Nat.beq_eq.mp h)

def checked (A C p t : ℕ) :=
  every (fun y => Bool.or (!allowed p y)
    (every (fun z => Bool.or (!allowed p z) (Bool.or (t.testBit (p*y+z))
      (every (fun w => Bool.or (!allowed p w) (!equation A C p y z w)) p))) p)) p

theorem checked_hit {a b q y z w p t : ℕ}
    (h : Frame a b q y z w) (hp : 1 < p) (hq : p ≤ q)
    (hc : checked (A5 a b q) (C5 a b q) p t = true) :
    t.testBit (p*(y % p)+z % p) = true := by
  have hy := hq.trans_lt h.sixth.grow
  have hz := hy.trans h.yz
  have hw := hz.trans h.zw
  have hp₀ : 0 < p := by omega
  have he := h.residue_eq p
    (Nat.pos_of_ne_zero (prime_remainder h.sixth.prime p hp hy))
    (Nat.pos_of_ne_zero (prime_remainder h.lastPair.pz p hp hz))
    (Nat.pos_of_ne_zero (prime_remainder h.lastPair.pw p hp hw))
  unfold checked at hc
  have h₁ := every_spec hc (Nat.mod_lt y hp₀)
  rw [allow_prime hp h.sixth.prime hy,Bool.not_true,Bool.false_or] at h₁
  have h₂ := every_spec h₁ (Nat.mod_lt z hp₀)
  rw [allow_prime hp h.lastPair.pz hz,Bool.not_true,Bool.false_or,Bool.or_eq_true] at h₂
  rcases h₂ with h₂ | h₂
  · exact h₂
  · have h₃ := every_spec h₂ (Nat.mod_lt w hp₀)
    rw [allow_prime hp h.lastPair.pw hw,he] at h₃
    contradiction

def Window (a b q : ℕ) (g : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {y z w n x j}, Frame a b q y z w → j < n → z = x+j →
    (g n y x).testBit j = true

theorem term {a b q t p : ℕ} (hp : 1 < p) (hq : p ≤ q)
    (hc : checked (A5 a b q) (C5 a b q) p t = true) :
    Window a b q (fun n y x => window t p y x n) := by
  intro y z w n x j h hj he
  subst z
  exact window_hit (by omega) hj (checked_hit h hp hq hc)

def both (f g : ℕ → ℕ → ℕ → ℕ) (n y x : ℕ) :=
  Nat.land (f n y x) (g n y x)

theorem Window.join {a b q : ℕ} {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : Window a b q f) (hg : Window a b q g) :
    Window a b q (both f g) :=
  fun h hj he => meet (hf h hj he) (hg h hj he)

end
end Zed12.Mask
end

section
namespace Zed12.Mask
open Periodic Newton

noncomputable section

/-- A lookup table for single-bit indices. Every result is checked by visit. -/
def lookup (bits m t v : ℕ) :=
  Nat.land (Nat.sub (bit bits) 1) (Nat.shiftRight t (Nat.mul bits (Nat.mod v m)))

end
end Zed12.Mask
end

section
namespace Zed12.Half

def step (d T : ℕ) := Nat.div d (Nat.gcd d (Nat.add T T))

def point (d T P r : ℕ) :=
  Nat.div (Nat.add (Nat.mul d r) (Nat.mul P (Nat.add T 3))) (Nat.mul P (Nat.add T T))

structure Pair (d T P R z w s : ℕ) : Prop where
  sides : Sides d T P R z w
  half : z+w = 2*s
  cross : (T+T)*s = d*(z*w)+(T+3)

namespace Pair

variable {d T P R z w s : ℕ} (h : Pair d T P R z w s)
include h

theorem pos : 0 < step d T := by
  have hd := h.sides.positive
  exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d (T+T))) (Nat.gcd_pos_of_pos_left _ hd)

theorem linear : d*R+P*(T+3) = P*(T+T)*s := by
  rw [Nat.mul_assoc P (T+T), h.cross, h.sides.prod]
  ring

theorem interval {lo hi : ℕ} (hl : lo ≤ R) (hr : R ≤ hi) :
    point d T P lo ≤ s ∧ s ≤ point d T P hi := by
  have ht := h.sides.tpos
  have hp := Nat.mul_pos h.sides.ppos (by omega : 0 < T+T)
  change (d*lo+P*(T+3))/(P*(T+T)) ≤ s ∧ s ≤ (d*hi+P*(T+3))/(P*(T+T))
  have he := Nat.mul_div_cancel_left s hp
  rw [← h.linear] at he
  exact ⟨(Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left d hl) _)).trans he.le,
    he.ge.trans (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left d hr) _))⟩

theorem congr : (T+T)*s ≡ T+3 [MOD d] := by
  change (T+T)*s % d = (T+3) % d
  rw [h.cross,Nat.mul_add_mod]

theorem position {r : ℕ} (hr : (T+T)*r ≡ T+3 [MOD d]) :
    s ≡ r [MOD step d T] :=
  Nat.ModEq.cancel_left_div_gcd h.sides.positive (h.congr.trans hr.symm)

theorem representation {r l : ℕ} (hr : (T+T)*r ≡ T+3 [MOD d]) (hl : l ≤ s) :
    ∃ j, s = step d T*(l/step d T) + r % step d T + step d T*j := by
  let e := step d T
  have he : s % e = r % e := h.position hr
  have hu : l/e ≤ s/e := Nat.div_le_div_right hl
  refine ⟨s/e-l/e,?_⟩
  change s = e*(l/e) + r % e + e*(s/e - l/e)
  rw [Nat.add_right_comm,← Nat.left_distrib,Nat.add_sub_of_le hu,← he,Nat.div_add_mod]

theorem delta :
    s*s-((T+T)*s-(T+3))/d = (s-z)*(s-z) := by
  have hz := h.sides.order
  have hs := h.half
  rw [h.cross,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ h.sides.positive]
  have hq : s*s = z*w+(s-z)*(s-z) := by
    zify [show z ≤ s by omega] at hs ⊢
    linear_combination - (z:ℤ) * hs
  omega

theorem restore : z = s-(s-z) ∧ w = s+(s-z) := by
  have := h.sides.order
  have := h.half
  omega

end Pair
end Zed12.Half

namespace Zed12.Frame

theorem half {a b q y z w : ℕ} (h : Frame a b q y z w) :
    ∃ s, Half.Pair (gap (A5 a b q) (C5 a b q) y) (C5 a b q * (y-1))
      (A5 a b q * y) (rad8 a b q y z w) z w s := by
  have hz := h.pair.step.1.odd
  have hw := (h.pair.step.2.tail.2.1 w List.mem_cons_self).2.1
  rw [Nat.odd_iff] at hz hw
  have hs : z+w = 2*((z+w)/2) := by omega
  refine ⟨_,h.sides,hs,?_⟩
  have he := h.sum
  rw [hs,← Nat.mul_assoc _ 2,Nat.mul_two,Nat.add_assoc _ _ 3] at he
  exact he

end Zed12.Frame
end

section
namespace Zed12.Half

noncomputable section

/-- Newton iteration only supplies a candidate separator. -/
def polish (J : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun x => x)
    (fun _ f x => f (Nat.shiftRight (Nat.add x (Nat.div J x)) 1))

def separate (J r : ℕ) :=
  let v := Nat.mul r r
  cond (Nat.ble (Nat.add v 1) J)
    (Nat.ble (Nat.add J 1) (Nat.mul (Nat.add r 1) (Nat.add r 1)))
    (Bool.and (Nat.ble (Nat.add J 1) v)
      (Nat.ble (Nat.add (Nat.mul (Nat.sub r 1) (Nat.sub r 1)) 1) J))

theorem not_separate (k r : ℕ) : separate (k*k) r = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  change cond (Nat.ble (r*r+1) (k*k)) (Nat.ble (k*k+1) ((r+1)*(r+1)))
    (Nat.ble (k*k+1) (r*r) && Nat.ble ((r-1)*(r-1)+1) (k*k)) = true at h
  simp only [Bool.cond_eq_ite,Nat.ble_eq] at h
  split at h
  · rename_i ht
    rw [Nat.ble_eq] at h
    have hl : r < k := by
      by_contra! he
      exact (show r*r < k*k from ht).not_ge (Nat.mul_le_mul he he)
    exact (show k*k < (r+1)*(r+1) from h).not_ge (Nat.mul_le_mul hl hl)
  · rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
    have ht : k < r := by
      by_contra! he
      exact (show k*k < r*r from h.1).not_ge (Nat.mul_le_mul he he)
    have hk : k ≤ r-1 := by omega
    exact (show (r-1)*(r-1) < k*k from h.2).not_ge (Nat.mul_le_mul hk hk)

def finish (J y s r : ℕ) :=
  Bool.and (Nat.beq J (Nat.mul r r))
    (Bool.or (Nat.ble (Nat.sub s r) y)
      (Bool.or (composite y)
        (Bool.or (composite (Nat.sub s r)) (composite (Nat.add s r)))))

def check (k d T y s : ℕ) :=
  let J := Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)
  let r := polish J k s
  Bool.or (Nat.beq J 0)
    (Bool.or (separate J r)
      (let t := polish J 160 r
       Bool.or (separate J t) (finish J y s t)))

theorem check_false {d T P R y z w s : ℕ} (h : Pair d T P R z w s) (k : ℕ)
    (hy : y < z) (py : y.Prime) (pz : z.Prime) (pw : w.Prime) :
    check k d T y s = false := by
  have hr := h.restore
  have hz := h.sides.order
  have hp : 0 < s-z := by omega
  have hj : Nat.beq ((s-z)*(s-z)) 0 = false := Bool.eq_false_iff.mpr
    (fun he => (Nat.mul_pos hp hp).ne' (Nat.beq_eq.mp he))
  have hf (r : ℕ) : finish ((s-z)*(s-z)) y s r = false := by
    by_cases he : (s-z)*(s-z) = r*r
    · have hh : r = s-z := by nlinarith
      subst r
      have hl : Nat.ble z y = false := Bool.eq_false_iff.mpr (fun he => hy.not_ge (Nat.ble_eq.mp he))
      change (Nat.beq ((s-z)*(s-z)) ((s-z)*(s-z)) &&
        (Nat.ble (s-(s-z)) y || (composite y ||
          (composite (s-(s-z)) || composite (s+(s-z)))))) = false
      rw [← hr.1,← hr.2,hl,not_composite py,not_composite pz,not_composite pw,Nat.beq_refl]
      rfl
    · have hx : Nat.beq ((s-z)*(s-z)) (Nat.mul r r) = false :=
        Bool.eq_false_iff.mpr (fun he' => he (Nat.beq_eq.mp he'))
      rw [finish,hx,Bool.false_and]
  let J := s*s-((T+T)*s-(T+3))/d
  let r := polish J k s
  let t := polish J 160 r
  change (Nat.beq J 0 || (separate J r || (separate J t || finish J y s t))) = false
  rw [show J = (s-z)*(s-z) from h.delta, hj, not_separate, not_separate, hf]
  rfl

end
end Zed12.Half
end

section
namespace Zed12.Half

noncomputable section

def Intervals (a b q : ℕ) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :=
  ∀ {y z w s e d T x t j : ℕ}, Frame a b q y z w →
    Pair d T (A5 a b q * y) (rad8 a b q y z w) z w s →
    d = gap (A5 a b q) (C5 a b q) y → T = C5 a b q*(y-1) →
    e = step d T → s = x+e*j → s ≤ t → ok d T y e x t = true → False

def row (start : ℕ → ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (A C lo hi y : ℕ) :=
  let P := Nat.mul A y
  let T := Nat.mul C (Nat.sub y 1)
  let d := Nat.sub T P
  let g := Nat.gcd d (Nat.add T T)
  let e := Nat.div d g
  let r := start d T e
  let u := point d T P lo
  let t := point d T P hi
  let x := Nat.add (Nat.mul e (Nat.div u e)) (Nat.mod r e)
  Bool.or (Nat.beq d 0)
    (Bool.or (Bool.not (Nat.beq (Nat.mod (Nat.add T 3) g) 0))
      (Bool.and (Nat.beq (Nat.mod (Nat.mul (Nat.add T T) r) d)
        (Nat.mod (Nat.add T 3) d))
        (Bool.or (Nat.ble (Nat.add t 1) x) (ok d T y e x t))))

theorem row_spec {a b q A C y z w lo hi : ℕ}
    (hA : A5 a b q = A) (hC : C5 a b q = C)
    {start : ℕ → ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (ho : Intervals a b q ok) (h : Frame a b q y z w)
    (hl : lo ≤ rad8 a b q y z w) (hr : rad8 a b q y z w ≤ hi)
    (hc : row start ok A C lo hi y = true) : False := by
  subst A C
  let P := A5 a b q * y
  let T := C5 a b q * (y-1)
  let d := gap (A5 a b q) (C5 a b q) y
  let g := d.gcd (T+T)
  let e := step d T
  let r := start d T e
  let u := point d T P lo
  let t := point d T P hi
  let x := e*(u/e)+r % e
  obtain ⟨s,hp⟩ := h.half
  obtain ⟨h₁,h₂⟩ : u ≤ s ∧ s ≤ t := hp.interval hl hr
  have hd : Nat.beq d 0 = false := Bool.eq_false_iff.mpr
    (fun he => h.lastPair.pd.ne' (Nat.beq_eq.mp he))
  have hg : g ∣ T+3 := by
    have h₃ : g ∣ (T+T)*s := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d _) _
    have h₄ : g ∣ d*(z*w) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    rw [show (T+T)*s = d*(z*w)+(T+3) from hp.cross] at h₃
    exact (Nat.dvd_add_iff_right h₄).mpr h₃
  change (Nat.beq d 0 || (!Nat.beq ((T+3) % g) 0 ||
    (Nat.beq ((T+T)*r % d) ((T+3) % d) && (Nat.ble (t+1) x || ok d T y e x t)))) = true at hc
  rw [hd,Nat.mod_eq_zero_of_dvd hg,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.false_or,
    Bool.and_eq_true,Nat.beq_eq,Bool.or_eq_true,Nat.ble_eq] at hc
  obtain ⟨j,hj⟩ : ∃ j, s=x+e*j := hp.representation hc.1 h₁
  rcases hc.2 with hx|ht
  · omega
  · exact ho h hp rfl rfl rfl hj h₂ ht

def direct (k : ℕ) (d T y e x t : ℕ) :=
  every (fun j => check k d T y (Nat.add x (Nat.mul e j)))
    (Nat.add (Nat.div (Nat.sub t x) e) 1)

theorem straight (a b q k : ℕ) : Intervals a b q (direct k) := by
  intro y z w s e d T x t j h hp _ _ he hx ht hc
  have h₀ : 0 < e := he.symm ▸ hp.pos
  have hj : j < (t-x)/e+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le h₀, Nat.mul_comm j]
    omega
  have hu : check k d T y (x+e*j) = true := every_spec (test := fun i =>
    check k d T y (x+e*i)) hc hj
  exact Bool.false_ne_true ((check_false hp k h.yz h.sixth.prime
    h.lastPair.pz h.lastPair.pw).symm.trans (hx.symm ▸ hu))

end
end Zed12.Half
end

section
namespace Zed12.Half
noncomputable section

def mark (t i : ℕ) := Nat.beq (Nat.mod (Nat.shiftRight t i) 2) 1

theorem mark_iff {t i : ℕ} : mark t i = true ↔ t.testBit i = true := by
  change Nat.beq ((t >>> i) % 2) 1 = true ↔ _
  rw [Nat.beq_eq,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]

def oddRep (i : ℕ) := Nat.add (Nat.mul 2 i) 1

theorem remainder {p x : ℕ} (hp : 0 < p) (ho : x % 2 = 1) :
    ∃ i < p, x % (2*p) = oddRep i := by
  have h := (Nat.mod_mod_of_dvd x (dvd_mul_right 2 p)).trans ho
  have hh := Nat.mod_lt x (show 0 < 2*p by omega)
  refine ⟨x % (2*p) / 2,by omega,?_⟩
  change x % (2*p) = 2 * (x % (2*p) / 2) + 1
  omega

def sums (A C base stride p t : ℕ) :=
  every (fun i =>
    let y := Nat.mod (Nat.add base (Nat.mul stride (oddRep i))) (Nat.mul 2 p)
    Bool.or (Nat.beq (Nat.mod y p) 0)
      (every (fun j =>
        let z := oddRep j
        Bool.or (Nat.beq (Nat.mod z p) 0) (every (fun k =>
          let w := oddRep k
          Bool.or (Nat.beq (Nat.mod w p) 0)
            (Bool.or (!Residues.equation A C (Nat.mul 2 p) y z w)
              (mark t (Nat.add (Nat.mul p i) (Nat.mod (Nat.add (Nat.add j k) 1) p))))) p)) p)) p

theorem local_sum {a b q base stride p t y z w e i s : ℕ}
    (hp : 1 < p) (hq : 2*p ≤ q)
    (hc : sums (A5 a b q) (C5 a b q) base stride p t = true)
    (h : Frame a b q y z w) (hy : y = base+stride*e) (hs : z+w = 2*s)
    (hi : i < p) (he : e % (2*p) = oddRep i) :
    mark t (p*i+s % p) = true := by
  have h₀ : 0 < p := by omega
  have hy' := hq.trans_lt h.sixth.grow
  have hz := hy'.trans h.yz
  have hw := hz.trans h.zw
  have nonzero {x : ℕ} (hx : x.Prime) (hx' : 2*p < x) :
      Nat.beq (x % (2*p) % p) 0 = false := by
    rw [Nat.mod_mod_of_dvd x (dvd_mul_left p 2)]
    exact Bool.eq_false_iff.mpr (fun ha => prime_remainder hx p hp (by omega) (Nat.beq_eq.mp ha))
  have hpos {x : ℕ} (hx : x.Prime) (hx' : 2*p < x) : 1 ≤ x % (2*p) :=
    Nat.pos_of_ne_zero (prime_remainder hx _ (by omega) hx')
  have ho {x : ℕ} (hx : x.Prime) (hx' : 2*p < x) : x % 2 = 1 :=
    Nat.odd_iff.mp (hx.odd_of_ne_two (by omega))
  obtain ⟨j,hj,ej⟩ := remainder h₀ (ho h.lastPair.pz hz)
  obtain ⟨k,hk,ek⟩ := remainder h₀ (ho h.lastPair.pw hw)
  have ey : (base+stride*oddRep i) % (2*p) = y % (2*p) := by
    rw [hy,← he]
    exact (Nat.ModEq.refl _).add ((Nat.ModEq.refl _).mul (Nat.mod_modEq _ _))
  have es : (j+k+1) % p = s % p := by
    have h₁ := (Nat.mod_modEq z (2*p)).add (Nat.mod_modEq w (2*p))
    rw [ej,ek,hs,show oddRep j + oddRep k = 2*(j+k+1) by
      change 2*j+1+(2*k+1) = _
      omega] at h₁
    exact Nat.ModEq.mul_left_cancel' (by decide) h₁
  have hu := h.residue_eq _ (hpos h.sixth.prime hy') (hpos h.lastPair.pz hz) (hpos h.lastPair.pw hw)
  have mod (a b : ℕ) : Nat.mod a b = a % b := rfl
  have mul (a b : ℕ) : Nat.mul a b = a*b := rfl
  have plus (a b : ℕ) : Nat.add a b = a+b := rfl
  unfold sums at hc
  have h₁ := every_spec hc hi
  dsimp only at h₁
  change (Nat.beq ((base+stride*oddRep i) % (2*p) % p) 0 || _) = true at h₁
  simp only [plus,mul,mod,ey,nonzero h.sixth.prime hy',Bool.false_or] at h₁
  have h₂ := every_spec h₁ hj
  simp only [← ej,nonzero h.lastPair.pz hz,Bool.false_or] at h₂
  have h₃ := every_spec h₂ hk
  simp only [← ek,nonzero h.lastPair.pw hw,Bool.false_or,
    hu,Bool.not_true,es] at h₃
  exact h₃

end
end Zed12.Half
end

section
namespace Zed12.Half
noncomputable section

def QR (m t : ℕ) :=
  every (fun i => mark t (Nat.mod (Nat.mul i i) m)) m

theorem retained {m t : ℕ} (hm : 0 < m) (hc : QR m t = true) (x : ℕ) :
    mark t (x*x % m) = true := by
  have h := every_spec hc (Nat.mod_lt x hm)
  change mark t (x % m * (x % m) % m) = true at h
  rw [← Nat.mul_mod] at h
  exact h

def short (k m tab d T y s : ℕ) :=
  let J := Nat.sub (Nat.mul s s)
    (Nat.div (Nat.sub (Nat.mul (Nat.add T T) s) (Nat.add T 3)) d)
  Bool.or (!mark tab (Nat.mod J m)) (check k d T y s)

theorem short_false {d T P R y z w s : ℕ} (h : Pair d T P R z w s) (k : ℕ)
    {m tab : ℕ} (hm : 0 < m) (hc : QR m tab = true) (hy : y < z)
    (py : y.Prime) (pz : z.Prime) (pw : w.Prime) : short k m tab d T y s = false := by
  change (!mark tab ((s*s-((T+T)*s-(T+3))/d) % m) || check k d T y s) = false
  rw [h.delta, retained hm hc, check_false h k hy py pz pw]
  rfl

def quick (k m tab d T y e x t : ℕ) :=
  every (fun j => short k m tab d T y (Nat.add x (Nat.mul e j)))
    (Nat.add (Nat.div (Nat.sub t x) e) 1)

theorem quick_spec (a b q k : ℕ) {m tab : ℕ} (hm : 0 < m) (hc : QR m tab = true) :
    Intervals a b q (quick k m tab) := by
  intro y z w s e d T x t j h hp _ _ he hx ht hf
  have h₀ : 0 < e := he.symm ▸ hp.pos
  have hj : j < (t-x)/e+1 := by
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le h₀, Nat.mul_comm j]
    omega
  have hu : short k m tab d T y (x+e*j) = true := every_spec (test := fun i =>
    short k m tab d T y (x+e*i)) hf hj
  rw [← hx, short_false hp k hm hc h.yz h.sixth.prime h.lastPair.pz h.lastPair.pw] at hu
  contradiction

end
end Zed12.Half
end

section
namespace Zed12.Half
noncomputable section

def qr20160 : ℕ := 0x2000000000000000000000002000000000000000200000002010002000000000000000000000000000002000012000200000000000002010000000000000000000000000002000000000002000000000000000002000002000002000010000000010000000000010002000000000200000000000002000200000000001000000002000002000000000000000010000000010002000002000010000000000002000000000200000000000000000002000000000002000200000000000002000002010002000000000000000000000000000202000010000000000000000002010010000200000000001002000002000000000000000200010000000002000002000000000010000002010000000000000200000000000002000000000002000000000200000002000002000202000000000000000000000000010002000000000010000000000003000000000000000200000002000002000011000000000000000000000002000002000200000000000002000000000000000000000010000002000000000002000010000000000002000002000012000000000000000000010001000002000000000200000000000002010200000000000000000002000002000000000000000000010000000002000012000000000000000002000000000200000000001000010002000000000002000200000000000002000002000002000010000000000000001000000202000000000000000000000002000000000201000000000002000002000000000000000210000000000002000002000010000000000002000000010000000200000000000002000000000002000000000200010002000002000203000000000000000000010000000002000010000000000000000002000010000000000200000002010002000000000000000000000000000002000002000200000010000002000000000000000000000000010002001000000003000000000000000002000002000002000000000000010000000000000002000000000210000000000002000200000000000000000002000002000010000000000000001000010002000002000000000000000002000000010200000000000010000002000000000002000210000000010002000002010012000000000000000000000000000202000000000000000000000002000000000200000000000002010002000000000000000200000000001002000012000000000000000002010000000000000200000000000002000000000002000000000200000002000002000202000010000000010000000000010002000000000000001000000002000000000000000200000002000002000001000000000010000000010002000002000211000000000002000000000000000000000000000002000000000002000000001000000002000002010002000000000000000000000001000002000010000200000000000002010210000000000000000002000002000000000000000000010000000002000002000000000010000002010000000200000000000000000002000000000002000200000000001002000002000002000000000000000000000000010202000000000010000000000002000000000200000000000002000002000010000000000200000000000002000002000000001000000002000000000000000200000010000002000000000002000010000200000002001002000212000000000000000000010000000002000000000000000000000002010000000000000200000002000002000000000000000000010000000002000012000200000000000002000000000000000000000000010002000000000003000000000000000002000002000002000011000000000000000000000002000000000200000000000002000200000000001000000002000002000000000000000010000000000002000002000010000000000002000000010201000000000000000002000000000002000200000000010002000002000002000000000000000000010000000202000010000000000000000002000010000200000000001002010003000000000000000200000000000002000002000000000010000002000000000000000200000000010002000000000002000000000200000002000002000202000000000000010000000000000002000000000010000000000002000000000000000200000002000002000010000000000000000000010002000002000201000000000002000000010000000000000010000002000000000002000010000000010002000002010012000000000000000000000000000002000000000200000000000002000200000000000000000002010002000000000001000000000000000002000012000000000000000002010000000200000000001000000002000000000002000200000000000002000002000002000010000000010000001000010202000000000000000000000002000000000200000000000002000002000000000000000210000000010002000002000010000000000002000000000000000200000000000002000001000002000000000200000002000002010202000000000000000000000000000002000010000000000000000002010010000000000200000002000002000000000000000000010000000002000002000200000010000002010000000000000000000000000002001000000002000000000000000002000002000002000001000000000000000000010002000000000210000000000002000200000000000000000002000002000010000000000000001000000002000002000000000000000002000000000201000000000010000002000000000002000210000000000002000002000012000000000000000000010000000202000000000000000000000002010000000200000000000002000003000000000000000200010000001002000012000000000000000002000000000000000200000000010002000000000002000000000200000002000002000202000010000000000000000000000002000000000000001000000003000000000000000200000002000002000000000000000010000000000002000002000210000000000002000000010000000000000000000002000000000002000000001000010002000002000002000000000000000000010000000002000010000200000000000002000210000000000000000002010002000000000001000000000000000002000002000000000010000002000000000200000000000000010002000000000002000200000000001002000002000002000000000000010000000000000202000000000010000000000002000000000201000000000002000002000010000000000200000000010002000002000000001000000002000000010000000200000010000002000001000002000010000200010002001002010213

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem qr20160_spec : QR 20160 qr20160 = true := by decide +kernel

def shift (start : ℕ → ℕ → ℕ → ℕ) (ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (A C lo hi y : ℕ) :=
  let P := Nat.mul A y
  let T := Nat.mul C (Nat.sub y 1)
  let d := Nat.sub T P
  let g := Nat.gcd d (Nat.add T T)
  let e := Nat.div d g
  let r := start d T e
  let u := point d T P lo
  let t := point d T P hi
  let x := Nat.add (Nat.mul e (Nat.div u e)) (Nat.mod r e)
  let x := cond (Nat.ble u x) x (Nat.add x e)
  Bool.or (Nat.beq d 0)
    (Bool.or (Bool.not (Nat.beq (Nat.mod (Nat.add T 3) g) 0))
      (Bool.and (Nat.beq (Nat.mod (Nat.mul (Nat.add T T) r) d)
        (Nat.mod (Nat.add T 3) d))
        (Bool.or (Nat.ble (Nat.add t 1) x) (ok d T y e x t))))

theorem shift_spec {a b q A C y z w lo hi : ℕ}
    (hA : A5 a b q = A) (hC : C5 a b q = C)
    {start : ℕ → ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (ho : Intervals a b q ok) (h : Frame a b q y z w)
    (hl : lo ≤ rad8 a b q y z w) (hr : rad8 a b q y z w ≤ hi)
    (hc : shift start ok A C lo hi y = true) : False := by
  subst A C
  let P := A5 a b q * y
  let T := C5 a b q * (y-1)
  let d := gap (A5 a b q) (C5 a b q) y
  let g := d.gcd (T+T)
  let e := step d T
  let r := start d T e
  let u := point d T P lo
  let t := point d T P hi
  let v := e*(u/e)+r % e
  let x := cond (Nat.ble u v) v (Nat.add v e)
  obtain ⟨s,hp⟩ := h.half
  obtain ⟨h₁,h₂⟩ : u ≤ s ∧ s ≤ t := hp.interval hl hr
  have hd : Nat.beq d 0 = false := Bool.eq_false_iff.mpr
    (fun he => h.lastPair.pd.ne' (Nat.beq_eq.mp he))
  have hg : g ∣ T+3 := by
    have h₃ : g ∣ (T+T)*s := dvd_mul_of_dvd_left (Nat.gcd_dvd_right d _) _
    have h₄ : g ∣ d*(z*w) := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    rw [show (T+T)*s = d*(z*w)+(T+3) from hp.cross] at h₃
    exact (Nat.dvd_add_iff_right h₄).mpr h₃
  change (Nat.beq d 0 || (!Nat.beq ((T+3) % g) 0 ||
    (Nat.beq ((T+T)*r % d) ((T+3) % d) && (Nat.ble (t+1) x || ok d T y e x t)))) = true at hc
  rw [hd,Nat.mod_eq_zero_of_dvd hg,Nat.beq_refl,Bool.not_true,Bool.false_or,Bool.false_or,
    Bool.and_eq_true,Nat.beq_eq,Bool.or_eq_true,Nat.ble_eq] at hc
  obtain ⟨i,hj⟩ : ∃ j, s=v+e*j := hp.representation hc.1 h₁
  have he : ∃ j, s=x+e*j := by
    unfold x
    simp only [Bool.cond_eq_ite,Nat.ble_eq]
    split
    · exact ⟨i,hj⟩
    · cases i with
      | zero => simp only [mul_zero] at hj; omega
      | succ k =>
        refine ⟨k,?_⟩
        change s = v+e+e*k
        rw [Nat.mul_succ] at hj
        omega
  obtain ⟨j,hj⟩ := he
  rcases hc.2 with hx|ht
  · omega
  · exact ho h hp rfl rfl rfl hj h₂ ht

end
end Zed12.Half
end

section
namespace Zed12.Direct
open Alpha
noncomputable section

def oddBase (x : ℕ) := Nat.add (Nat.mul 2 (Nat.div x 2)) 1

def hit (d T F y b i : ℕ) :=
  let a := Nat.sub (Nat.mul d (Nat.add b (Nat.mul 2 i))) T
  Bool.or (Bool.not (Nat.beq (Nat.mod F a) 0)) (pass d T F y a)

def byZ (d T P y x X : ℕ) :=
  let b := oddBase x
  every (hit d T (Nat.sub (Nat.mul P T) (Nat.mul 3 d)) y b)
    (Nat.div (Nat.sub (Nat.add X 2) b) 2)

theorem byZ_spec {a b q y z w x X : ℕ} (h : Frame a b q y z w)
    (hx : x ≤ z) (hX : z ≤ X)
    (hc : byZ (gap (A5 a b q) (C5 a b q) y) (C5 a b q*(y-1)) (A5 a b q*y)
      y x X = true) : False := by
  let B := oddBase x
  let i := (z-B)/2
  let d := gap (A5 a b q) (C5 a b q) y
  let T := C5 a b q*(y-1)
  let F := target (A5 a b q) (C5 a b q) y
  have hb : B = 2*(x/2)+1 := rfl
  have he := Nat.odd_iff.mp h.pair.step.1.odd
  have hz : B+2*i = z := by unfold i; omega
  have hi : i < (X+2-B)/2 := by omega
  change every (hit d T F y B) ((X+2-B)/2) = true at hc
  have hh := every_spec hc hi
  change (!Nat.beq (F % (d*(B+2*i)-T)) 0 || pass d T F y (d*(B+2*i)-T)) = true at hh
  rw [hz,pass_false h.lastPair h.yz,Nat.mod_eq_zero_of_dvd h.lastPair.dvd] at hh
  contradiction

/-- An untrusted choice of the initial residue for the half-sum. The linear
    congruence it must satisfy is checked inside Half.shift. -/
def candidate : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun _ _ => 0)
    (fun _ recursor x m =>
      let t := Nat.mod x m
      cond (Nat.ble t 1) 1
        (Nat.sub m (Nat.div (Nat.sub (Nat.mul m (recursor m t)) 1) t)))

def start (d T e : ℕ) :=
  let g := Nat.gcd d (Nat.add T T)
  let w := candidate 64 (Nat.div (Nat.add T T) g) e
  Nat.mod (Nat.mul w (Nat.div (Nat.add T 3) g)) e

def byS (A C l r y : ℕ) :=
  Half.shift start (Half.quick 3 20160 Half.qr20160) A C l r y

theorem byS_spec {a b q y z w l r : ℕ} (h : Frame a b q y z w)
    (hx : l ≤ rad8 a b q y z w) (hX : rad8 a b q y z w ≤ r)
    (hc : byS (A5 a b q) (C5 a b q) l r y = true) : False :=
  Half.shift_spec rfl rfl
    (Half.quick_spec a b q 3 (by decide : 0 < 20160) Half.qr20160_spec) h hx hX hc

def run (A C l r y : ℕ) (saved : Bool) : Bool :=
  let P := Nat.mul A y
  let T := Nat.mul C (Nat.sub y 1)
  let d := Nat.sub T P
  let x := Alpha.first d T P r
  let X := Cost.lower (Alpha.last d T P l) (Nat.div (Nat.add T T) d)
  let nz := Nat.sub (Nat.add X 1) x
  let ns := Nat.add (Nat.div
    (Nat.mul (Nat.gcd d (Nat.add T T)) (Nat.sub r l))
    (Nat.mul P (Nat.add T T))) 3
  cond (Nat.ble nz 18) (byZ d T P y x X)
    (cond (Nat.ble ns 4200)
      (cond (Bool.and (Nat.ble nz (Nat.add 18 (Nat.mul 3 ns))) (Nat.ble nz 2400))
        (byZ d T P y x X) (byS A C l r y))
      (cond (Nat.ble nz 2400) (byZ d T P y x X) saved))

theorem run_spec {a b q y z w l r : ℕ} (h : Frame a b q y z w)
    (hl : 0 < l) (hx : l ≤ rad8 a b q y z w) (hX : rad8 a b q y z w ≤ r)
    {saved : Bool} (hh : saved = true → False)
    (hc : run (A5 a b q) (C5 a b q) l r y saved = true) : False := by
  let P := A5 a b q*y
  let T := C5 a b q*(y-1)
  let d := gap (A5 a b q) (C5 a b q) y
  obtain ⟨h₁,h₂⟩ := h.sides.z_interval hl hx hX
  have h₃ : z ≤ Cost.lower (Alpha.last d T P l) ((T+T)/d) := by
    rw [Cost.lower_eq]
    refine le_min h₂ ?_
    rw [Nat.le_div_iff_mul_le h.lastPair.pd,Nat.mul_comm,← Nat.two_mul]
    exact h.sides.twice.le
  have ha := byZ_spec h h₁ h₃
  have hb := byS_spec h hx hX
  simp only [run,Bool.cond_eq_ite] at hc
  split_ifs at hc <;> first | exact ha hc | exact hb hc | exact hh hc

end
end Zed12.Direct
end

section
namespace Zed12.Half

/-- Candidate half-sums from small fixed moduli. The checker independently
    tests the required congruence before using either candidate. -/
def start65537 (_ _ e : ℕ) : ℕ :=
  let w := Nat.land 511 (Nat.shiftRight 0x8015600668036e001c803460062801de007880036009e8034e001480026001a803be00f08031600d68032e000c8010600d28019e0068801f6000e8030e0004801e6008a8037e00e0800d60046802ee00fc802c600428015e0058803b6007e802ce00f4803a600fa8033e00d08029600b6802ae00ec8008600b28011e00488017600ee8028e00e480166006a802fe00c08005600268026e00dc802460022800de003880336005e8024e00d48032600da802be00b08021600968022e00cc8000600928009e0028800f600ce8020e00c4800e6004a8027e00a0803d60006801ee00bc801c600028005e0018802b6003e801ce00b4802a600ba8023e0090801960076801ae00ac8038600728001e00088007600ae8018e00a480066002a801fe00808035600e68016e009c8014600e2803de00f880236001e8014e009480226009a801be00708011600568012e008c8030600528039e00e8803f6008e8010e0084803e6000a8017e0060802d600c6800ee007c800c600c28035e00d8801b600fe800ce0074801a6007a8013e0050800960036800ae006c8028600328031e00c880376006e8008e00648036600ea800fe00408025600a68006e005c8004600a2802de00b88013600de8004e005480126005a800be00308001600168002e004c8020600128029e00a8802f6004e8000e0044802e600ca8007e0020801d60086803ee003c803c600828025e0098800b600be803ce0034800a6003a8003e00108039600f6803ae002c8018600f28021e008880276002e8038e00248026600aa803fe00 (Nat.mul 9 (Nat.mod e 512)))
  let w := Nat.land 262143 (Nat.mul w (Nat.add 2 (Nat.mul e w)))
  let i0 := Nat.add 4294967296 (Nat.mul w (Nat.add 2 (Nat.mul e w)))
  let i1 := Nat.land 127 (Nat.shiftRight 0x156e60008f25013007e7489e008006824051749538048fe92c002c4430000d175e60038a608e807a99f3b000094d94014832cc402e606c200988404500186876c02135183801538aaa00 (Nat.mul 7 (Nat.mod e 85)))
  let i2 := Nat.land 511 (Nat.shiftRight 0x140959826715a4dc2c85a2ed2cb2651e1e27932398b4316f2f896482cbb8cac31e31df2945ebac648439a445aa34c818de282fabd4c15121f95a613bbcd66f8710f43c3b72199fa57253a9be957b2d432a92106174f764bd12ea5691819a7f01905701a0a34560986c0b8a63545a1c241c1f815aea458bd578e07d0b1b4743e098e2864f8d81e114f230e4dc19955fe02563384a8f3a98de0f265988f6906da151a276a81c424506140ba2a7e309caef3d1d998ae698a4d251183b5ce49603f90434508bcb86a068e0144774afcb0e82602cd8220badd54044d8758ce36207c124e07229405441b75d85b29289b2927d9a0bcd438238facf0b110da081d3147c9c09aa172b62188da0a70da751010448dc9e6b23134722037359344055a020000 (Nat.mul 9 (Nat.mod e 257)))
  let x := Nat.mod (Nat.pow (Nat.mod e 65537) 15) 65537
  let x := Nat.mod (Nat.mul x (Nat.pow x 16)) 65537
  let i3 := Nat.sub 65537 (Nat.mod (Nat.mul x (Nat.pow x 256)) 65537)
  let v := Nat.mod (Nat.add (Nat.add (Nat.mul 6148914685509894145 i0) (Nat.mul 4629771060558954496 i1)) (Nat.add (Nat.mul 4593741713784176640 i2) (Nat.mul 9223231299366420480 i3))) 12297829379609722880
  Nat.div (Nat.add 6148914689804861441 (Nat.mul e v)) 12297829379609722880

def start65539 (_ _ e : ℕ) : ℕ :=
  let w := Nat.land 511 (Nat.shiftRight 0x8015600668036e001c803460062801de007880036009e8034e001480026001a803be00f08031600d68032e000c8010600d28019e0068801f6000e8030e0004801e6008a8037e00e0800d60046802ee00fc802c600428015e0058803b6007e802ce00f4803a600fa8033e00d08029600b6802ae00ec8008600b28011e00488017600ee8028e00e480166006a802fe00c08005600268026e00dc802460022800de003880336005e8024e00d48032600da802be00b08021600968022e00cc8000600928009e0028800f600ce8020e00c4800e6004a8027e00a0803d60006801ee00bc801c600028005e0018802b6003e801ce00b4802a600ba8023e0090801960076801ae00ac8038600728001e00088007600ae8018e00a480066002a801fe00808035600e68016e009c8014600e2803de00f880236001e8014e009480226009a801be00708011600568012e008c8030600528039e00e8803f6008e8010e0084803e6000a8017e0060802d600c6800ee007c800c600c28035e00d8801b600fe800ce0074801a6007a8013e0050800960036800ae006c8028600328031e00c880376006e8008e00648036600ea800fe00408025600a68006e005c8004600a2802de00b88013600de8004e005480126005a800be00308001600168002e004c8020600128029e00a8802f6004e8000e0044802e600ca8007e0020801d60086803ee003c803c600828025e0098800b600be803ce0034800a6003a8003e00108039600f6803ae002c8018600f28021e008880276002e8038e00248026600aa803fe00 (Nat.mul 9 (Nat.mod e 512)))
  let i0 := Nat.add 131072 (Nat.mul w (Nat.add 2 (Nat.mul e w)))
  let i1 := Nat.land 4095 (Nat.shiftRight 0x157b00083800000064341c00000000000079689c00020e00000065800000000007a0000003cb00044e4280000b51070000000000004bd32c0000003350007a500000003d5210000e500000076084500000022700021468000002e5d50005fe000000274000000000aa60006017d9000196000000aae0000007155cf00000094d0000003920008e959900080b00000099a5ed0000002630003313b000099d98600097300000068e1a600000010a0003400000000000170008650000001fc2ff0000009890000e813a0000004b80003f100000055300000000087b0009676530004480cb00000000000010c5570000007e500095890500086276a0005a4000000a210e30000000000001c956300001f9ef0008470000000009800000008f3000a1b4cd0008714e50009cd0000006ac0980000007130001d80000000e2a490004c30000004cca340000000000005f23470000d30ad0000310000000859bc0000001a00000005ea0009520000005860000003dc9ad0000006b90000000fe0006fa97700023e000000a3f02000000007400009d59f00070900000025c0000007337730000008c60001518240000002060000000000009b8827000000a2e0008a45180004392240005e0000000364000000000920000a0c0860008269d100000000000096d0000000004ac0009fd3dd0002954310003b500000011b2d2000000000000985a8b0005eca9400050e0000000006ec00000065f00082c8ab0002a458a000a72000000a8a99e000000902000a390000004c07100005680000009f46fb000000a880007e15360000009b30007ed000000652a6100000057e00036d35600004c000000397000000904a520000000ec000000a04000466071000a9f0000003287dc0000006410005c526600051a6f200044b0000000005840000002f900071e8c90000005e40005d10000000b25930000003170002d75bd0004de74c0009be0000000d00000000000000002f58420008cb4a900000000000077e2c300000069b0000001ee000a519590009820000008d76b000000000000007f7f70003fd37d000a3600000000011f000000470000598a9a00001000000035b00000003a4760000005c900084a0000006af8ff0000000000006bb12e0000000380004a891400093471f0009dc00000046334a00000062300041287e00042a0000001030000006700000000008a80000004dc00098e82d0008b00000005179cb00000045200028c78e000ae779700011200000049f2f000000006500052f1b20000006890006760000004903a40000005060000430000008bc413000a630000005f800000000068c0004e4a310000002ba000000000000256368000000a79000769a4f00014b6c500079300000030a75500000000000045d60800016956c0007a20000000008db000000a3d000ac07610009162f600054a000000000287000000af10003220000003761e80002d40000008aa98f0000004160009d09b90009d91520002c50000001cf5390000000000007f05450004cf00000062b0000004817be000000a970000002ed0006552600003880000001de2b40000001be00047b4fa0008f808000063a00000054481800000096b00029b3a1000000000000a540000005359710000001cd000949329000aab6020000000000002bf0000000007310001ab31a00063702600000000000006774600000002900080e4820005294d60004ff0000000760000000000000005020e00006912330005b3000000000aca00000084e0007871940003ee39b00021100000089bae800000085d00013300000089e28d0003790000001937a000000060500073c0000002c290e00036a0000006f720000000038f0009df7340000000000002f2000000a4e863000000380000000059000844ac10001990000007063590000006e600085930b00066426f0003a60000009224df0000004430007c30680000003f500014e0000000007820000006f50004213ce0007729e00007cf0000004ae00000000001a0006d33bf0006dc54e0000000000008c89350000000000000f71490005ceaa3000a2700000097c4c10000000000000009e600035875b00008b0000000003b30000005ba0009769f50001ff77900073900000094051b00000066e00099400000060a0000007570000002382780000002cc00054d7250004b10080000000000003be7280000004340006a601d00023b0000004e100000085f14c00000042500000058100012d8d20009fa0000004720000000003ad0008fe8d8000097a2b0001b700000001c6ce00000025400048a59000000049a00090a0000002a14ee0000004610002327ac0001a5a8500087400000088c00000000020900043f000000aba2150000000000002fb5fc00000088a0002e63380000008b40006ee00000045456600000000000026e7520005474c7000991000000000458000000ae200025f806000a609680004a50000002291e20000001460003c700000041baee0009460000000000890000007f40000257ca0001783e60000d60000005ad4940000008120000d90c20002e00000008bf0000005cb33b0000000000000002480001d23aa00042d0000002830c500000059c0000006e900085345e0007840000007d8aac000000ab50006792fc00000087800033d000000346a16000000272000a9399b000a0600000015d0000009310000000009c500025012b0001b4404000000000000ab702f00000092f000aa271600033a6200008dd0000002659440000000000003131850009252d80006fd0000000000000000007a90003042de00049362f0002b60000004183d1000000a4c00008e0000009e809e00060d000000a998ea00000056000092b0b30006a048b00017b00000098b2a5000000a0100093a0000006be000000964000000af30020000001910000004370000001bb0000f400000085016a00000097a00066a455000a421ca00059500000020b05c0000004e8000a5710d000000a670000a90000007246dd00000083f0004c66620008177f100034c0000000000000000003f800081d1d00009707e20000000000001b18900000002180004d57bb0003df0530001c6000000ac603e0000000000006f19410009ca8a50001300000000001c40000009980000000ef00015a0620008830000000df7af0000007b800027d0000007f947c00004000000004931d0000003710006972a200040c000000559000000a308720000006c800074b9230008ad0000000000000007ba52a000000236000000815000a33a1c0002e3000000661548000000a1f00070f97d00032bad0000301000000a6c0000000001af0000076da00000072e0009af0000009138cc00000065000018d0950002ef89600001300000069d00000000016400062e5ae0003a388700000000000058f6a10000004070002410000007bd80f00026b0000004f97fa0000000000008e003b0000006b60008ec0000000002690000002810000709500003498c30006940000006078540000001eb00065b00000056566b0008a1000000427ad900000093e0000caa5e00021d1f70007480000000006830000000fb0002239c80005740000006d00000009a92960000006140000008ba000ad844f0006c10000003cd737000000000000aed6440003d05a800082900000087d8bd00000039e0000004eb0000001610004870000005da1b50000003bc00037c8f600010017f00053b000000742000000000a6a00039a79d00010f0000000000000006341790000000ce0000525270009ac9fe0000000000001c022d0000000000005a7419000736422000adb0000000006470000003260001153830007276d40004000000003730000000009a7000700000000a8d3320006b20000006161d300000074f0008864910007ea29c00040f00000079c3ef00000095c0000342b1000a9c0000007750000002920a70000008030000000000003c11160007660000008f53fe00000078b0001e78330000003b90004f000000035596200000077c0008682570000009c200029800000000d25a0000008e400075a70700096136e0002a700000002b0000000005420008c2464000a155f3000000000000000a7f0000005f600061f5cc0006732e7000acc0000003afa8e000000000000acf4be0007db94a0003c40000000008360000000000004f304a0007cc1ac0009280000001845c00000000a100000000000075485a00018a0000002dd5b10000004bb000a751fd0005fb67a00093700000084191700000076d0008954a000080800000005e0000003376740000004ca0000006260005b03050000000000005bc9260000008300009a311c00013c1250006df00000016624b00000082100090d77f0000007d300000400000086e0000000005ab0007ff1df0003940350000b800000021a00000000035300058998c0004ed6980000000000003a07eb0000003620004309aa0000a638c00007c00000078d89f00000000000083b0000000c46110004690000000004fd0000000920006e2239000000ab20005ef00000075166500000047f00046c0000009435c6000a900000008056560000009e300035e00e0003678690006a300000012a5de0000002450002c816700061900000024d0000000004850000009f20000006cb0002776e30004d20000007ab6920000001190003d61c10001e164d000abd0000009c743a0000000000001f64460000002ab00052c00000067fabb00000079a000000ae500005b55d0006850000009d60000000000bf0007786f80002fea7600000000000044521e00000017300019c0a400090700000045a00000083237700000000000064c22a0002b3800000000000000000a250000001370003a961700053881e0007de000000562a4300000052400051100000022c3d70007fc0000005710000000006aa0004035db00088f5300004b40000003197cd000000056000a8468f0000f1000000a090000000a31f100000075e000000aa900079f7880005770000000944a30000003080001420000005bf31400006d0000003fa10100000058d0003e56350000000bc0001f300000015706b00000008300056b85100024a2c90004960000004090000000005e700006150900006a1700000000000008239da0000007400006c48600007180f80006490000000001880000000000001242cf000a6f0e90001d50000000007910000005150008d16bc0005dd2510000c70000002ce13d0000000000008ef0000002d19a400022f0000003823c20000008990000003ec000556a58000a81000000ad50b60000008b700017e3fb0009f700000043c00000014871900000056f0000001a300050b000000955000000139a70000000ac4000a48a220007ae5030000000000000c16290000006320000aca1300000091d0003e2000000a5d4490000001280006102840006280da0002020000001750000000002ae000106ad600059292c000000000000a120d400000055100038b2930001f019d00031000000059e9e9000000000000a2a6ad0004a218e00027a0000000005a200000070400063d0000009bba0d00016c0000007f68f9000000290000ade0000000007b50009eb00000094f46700000018200016f1580007457c400089200000050815b0000002ea00055c20c0007630000001a80000005263e000000004700000095f00031c4f400004f0000000008810000004f7000520ac70004758e10008ce0000002b0395000000a100005d4ab80000003500007c00000007c96380000000000009eea400006cd6a700072a000000a7b00000000049d0000008e700025935f0000000000006d94b20000002bd00057aaf4000 (Nat.mul 12 (Nat.mod e 2805)))
  let i2 := Nat.land 511 (Nat.shiftRight 0x140959826715a4dc2c85a2ed2cb2651e1e27932398b4316f2f896482cbb8cac31e31df2945ebac648439a445aa34c818de282fabd4c15121f95a613bbcd66f8710f43c3b72199fa57253a9be957b2d432a92106174f764bd12ea5691819a7f01905701a0a34560986c0b8a63545a1c241c1f815aea458bd578e07d0b1b4743e098e2864f8d81e114f230e4dc19955fe02563384a8f3a98de0f265988f6906da151a276a81c424506140ba2a7e309caef3d1d998ae698a4d251183b5ce49603f90434508bcb86a068e0144774afcb0e82602cd8220badd54044d8758ce36207c124e07229405441b75d85b29289b2927d9a0bcd438238facf0b110da081d3147c9c09aa172b62188da0a70da751010448dc9e6b23134722037359344055a020000 (Nat.mul 9 (Nat.mod e 257)))
  let i3 := Nat.land 511 (Nat.shiftRight 0x54cdd29c26288e67ae2552d450cc8f358689cb87a4ac327848228d57f1a64a26812b9650572e3172a87a11783690c4d4f19c48a2644c1800d828651b458525dd4655009a77364b44e8c54810622e0e0bc1caa80620ad5c583c178da0421929989c27b51b32309348a2df32445306b300ed582d942e964637614a90a742c89e2d53a9d1b0f2283b826b7a1a3d36f525a225f1b519c054ff408741919988d80e7d58b8a534268050803931385767e2bbf458e51e4985e846e524046f63c704b0f3347c9cf466a40d4e98942e6e7b04888d29a675122a1a194fe5cca26485b6a81807187002b2c178084a4e0bafb2c9cdaed63b16852c65200df25f7426522238f27e20eb702cc74e7363e8f339141c8eefc579fe0308a3b79dad379a76408765bd889349e8d266497b81470b50a8424aab731856841032fa64469f22c368354c9dc8ad7f314e25b9d439431d34248141f1002d848218a322d068183c7eb668bbe483e0b41230c10f085267c5e8dc84f8372969400 (Nat.mul 9 (Nat.mod e 331)))
  let x := Nat.mod e 65539
  let a := Nat.mod (Nat.pow x 32) 65539
  let b := Nat.mod (Nat.pow a 32) 65539
  let i4 := Nat.sub 65539 (Nat.mod (Nat.mul x (Nat.pow b 64)) 65539)
  let v := Nat.mod (Nat.add (Nat.add (Nat.mul 3587038913678802945 i0) (Nat.mul 274763284281819136 i1)) (Nat.add (Nat.mul 765670349277757440 i2) (Nat.add (Nat.mul 3059163400163819520 i3) (Nat.mul 512417376113786880 i4)))) 4099526661757992960
  Nat.div (Nat.add 2049763330878996481 (Nat.mul e v)) 4099526661757992960

end Zed12.Half
end

section
namespace Zed12.Fermat

def loc4096 := Mask.lookup 12 4099 0x80180200c803e7d00d294804819e7e35f00eedd295688805fcb81a655e7faa136047300f4f7ede024296dd8689728806b6cfcc91081b3fc6566e8e80b09aa25c6361e9547489b010d294f87d6edfa280259db297e62dd961868a55d7292ac807557b6dab3fcdc8091107d81c0c83fdd04657df46e913be81831b0aadfaa36455c75e3362a09e96970475f3589ccd1011a57d2a3774f979a7d7422ee011ba295160267719dcc09298f0fe63aefddaef5619a5e68bebf55e31472ab732ad10a808dd3558f30b6e0e8ab46a0fce4d7c811f59120a607ea3b81d4520c95343fe633d0533c658fe3df5da46ea0ed13c233e82f08832b1ab0b1e6ae0961aa45b764666d5c82185e4f8c363e25a0aba8e97b95971d6a476a78f36b2989dab9cd28c30129d5a58d64d2b3b6378be14fa2be79b86b7d818342348bee11b311c841a2a88a517c420271bb7728d59dd6a5c0ae2d29950ff106c3e6445aaf05ffddbcb8ef6f1761a948a5f85268c839ec003c55f3a3315d3172b2eab742da2aefd310be52809ed9dd4e91559df0f3176db6f0a20e9214ab517f6a1944fcf17b4d8055c824101f6740913f530a724207f4dca3c59c81e7934532620ca578535c943ffb84634b4fd0605933dfa7659bd9fe414bdf6c2fda53bc6eb7ae0ee92813dc86234936e83d23f09e1f833bd3b1bf7eb0c32e1e70fcae141496212daa59cd5b871a64728666e7bc5c92fa219d4a5e51faf8d700364ccae266f9a0b269ba99a6e984a9b966ca972744d6b3ca477b21a794bbf37ca5b2a37e89e4b2abadb3cd39178c430301346e9d65dea59337d65c3dd2c73b3b77b7379f57be28f54fbb8d2bfe0479cead86cf5c7d999d184ce44240ab48c159ee2a021b42f311d58c8428b3a2bcc188bff2518246c431c4028f841bcc5f7732c78d6be79ded416a6a81c0b083e2ee4029a5c0510667f11b496c4fece6527d45b7eeaf14e0600fb5ddc5afcb9ec8ef7546f188fa61b12494934ba60a40853a1268dad883a713ec10d103d0675603253a4e6b3165a0d329f372cb122ebd14b7516c2db5002afe16fd4dc410c822e53b5d80ae7aedaa9edd53f9e92a2555ac7ddf1642f3279776eef2b700e50a36300ea1e3215b92ab63b31808876a24579453a0fd0ded17c40d4d9575056c2cc83bd04112831f7266741ca2914334f54eaa0a85892432c4080b464dd543a3d0ce59d16981f3f67941e04545722635860cb56f5793e953657cc95bc340044ab850d86353ecb50e09d0759305aacb33e539fa827065a076bdaf77fe557f14c990df7f4ac30461da6c983bd49c6ec1ed7af9c00efbc69297a113e04cc87786235403937095e84fc6d2482cf0a44de201ae834176bd49c8b1cb88f7f5aab0d0e032f4451e80db0fdeb2ae2764415a4a96363812e0bbaa65509ced1c5b93ef71b4ea648ed02877f466fb537bdc675ca1022fb08d21ae0cd4b8715e62d11fb4c3f8ed0a701250365722ccb22de275966fa153a0c39a26a0b5baa05d9a7434e99eb74aa044b97ace6cbf61973849745d90d6c3413cbbb0478611b22921a7a53c4bc198f38cafca6af7b2bfab37f74e89fae74b39b8abb273db47decd46ba9182048c565d304cf401429046f6e49d70795df41ea5a69c33895dd66bddc3e5fbd2d76973cc903b8f7a7b89a237ac39f588afbe3fe88f60634fca21b8ec282c0582e0598c79d1aaeae4e686d14ff5d1947da41a99e988185993ce51894258620ac19f48ddfa15ac1dee34f1a03fdd1b5f4d2f499711e3ad58d75e843c338b4952a2ca4fcc206e88c464ff3ce95198ba2476afc44da91c59ad029894f85fa01bdc9bc6018d774a6f2c86068d73c0be8d859df968d42ac36a749fa82429c0cb9f08438fe2f6efe4122229b35a5c1cff5111f0668866f1220fb4a0f76c57b2fed7e9e6663d27e3e445c9c37ef0b0af29584e17596010f2fb643adddb025b0b7dcbabc9ec91a3ef8eff547fbbf1992c8fb77b61c133125bbb94a7a434c491a61d9ba41f3f854141a13f6c68e64fad952e83b04f714dfeec262a0d243f03ec8a0683de5610c03265673a5789e6c15e317a325a1b3bd332389f4e9f72d909b1325b2ec406d15c21b764ce16dde22dc93a50187c2b0aabe171d8fd5098dc5ee710df27823c72e54e87b5ea9380b7ffe7b817edbfc9a9f4f5dd6b6a3fab07e93d27a26e6055b555c7e0c6df282f643a07f33a5579811976ff0def3ebdb71dd10e64d50a4450631fe10ebf061e45b5216e23b93a76ab79d33b42bc1811b18881b96a350d458cb69468373a12e8fd1ed7dee0a017d17940ef514da791576b82057bd7c2d7acc84d21bd132c4129cb2842f81f8cc82674a7742b1fca34b091546c335739f55b8beab99b0a9a0058acbf244f822c5d3f0815beb4727b4de5ad544122a3ead60cf32359eb1016ae14820e783f7c7b7950e31e13b1455deb573bce264332587b440cc3f457056d57a4483ea59153707457df48c961ebbc404a401fc444b174b860de0d976263654e3edeceb51100e0a2cfd0872059439805beb5acc84733f60f53acadfa9ae52716b865b28e07769abdb767f78c37fe6a1f5801a814d418991860df84eff4b3abc31a4d4628b8da7892c99a6d3be96649db9d6ed3581ee20d7b063b9c19560f0b00bc7efd92a1317a2d9913f64d04d628c880be787a302369074044cc938aa9096f25e857fdfc7b68d2555382da53f0bdcf44ef04e219d11af50b835ed517778fbd5d1f9c9cc6b1d46ab899fef805bc5abad4b0ee760e1de93303f24460721e9fc20dc54c0fe71eeb360dae328c765a1d4164eda4b890964356639afe12f64b0bc905aa77fb551dcd9cfed3d1d4685bae743f0fc071c28a4eb3546497f9ed1e722887f77f5ff7670ff9b54a8a7be672c686d15cbffb103e4b2fcb5608eced21ba8ce0df1ed4c7c0872bf25e76742d2dbc1fcc6a4c451df8f6d3d0b1cf7025cd251d53366ffd7232a7ccc10522e8bee28e4d5979316fb2fe154e3ba0db5839b16426b0900b624bbabcef05ec189a821d435f67e9aa8eeb82e34abe0f0456b3b98f20acf9006ccd4ef628de9747c284a9eb746874d91c48d6dbf4342b323cc5e9bb18e347967661230eb232d4922dada7bdbe53d7804bd1fe199389f39c6ccb031dca74c6af81c9b2c51ffac3d5380f9174f9798a06d5ae80354b4d0d9b99b1abc1d1274621db57047dfc50cd55cf6bb70b91925320502d8c6d5565e525305368cf57c7015fff2916854707256e58989d82a907a1385e0cce41fc06a5b10769da3833923095ef89d678c0bde488c3fe2a5fc84fd2ee4f76a94173d599c91fa43b9933f7b12a7b96fd9a33c737b300c3a8f2f591568b01c1be4e3dfe9fb28f7a0f0649f04fdb5aa22eefb8f39dc29c9f2c1166583bc0e0626d98d49979e0921ab5a7eaf0b84e7c6486e24d150431f5ebad19574b7dbcf141b5f899f060989191186c1a99494fce69aa18ad8242621f8637e60ad4371a077848ef69dfb3db15be9cc1e879ee4a904f2e5da04ebafdea731b62e5f4e7a92f54ad998d3c11fe113aeb4158e04775f2cc8446b5c3485d8b5b9a953d96a2df22a50508cc3ad106f60a88d902465351ff46ceceabef51ad508bbe38248f646b08dbc458e0daa3861c69769aec4d02a7c4895c03f8684cfa13c41be9edc9c496c6174818ed7f775876a70d392c9d93607bec8d8c4a3c1d7cbe9d6fd86d729e0bf69698ced43344ac4d896a8b344a0a66a833ce42ad75c0d5ebba0c57085bb33909e3e308e56f0f97e4247b223bf929c67835b0205c2614d0096c5123101f1da0669b258678d1f132d621023eb4b9240f8d466c6daf7b3ce0feea7d7ea347e67dc063e88327f53f3e5ac745d7829c4a467f04bf0b1d8caf32009598ab4e219b75a6ab60238b0f3755fb7f3b43bb37ddec6eb031155b1cb2b7e4a3cbb31fbcaf44ecaca91a4a69ef94c8f009fa548afafbca86f1a1cb92dc148fcb2e77c3d161d521134484126faebbc42d94b3d77a585934d382492d78a62f93d9ccdca42751f40c1085597b14297fa148a2f6d5ee68f6d76507d1adaaea52fba383c0370501467154b6dffc5aec3d0f62bea50d39bb44008803f9b3c8b983069abe3dfbb65621d30c12b73272765683933a662378aa18e6ddb715f9e6318706a338ed5a27e1b3ce33d34c522398a69f5cd7ea08e872e5d190a371b146bd25c6f32ed70d407f71d1691bc22f9ab772554cf73316e207de3e452dd02f93b5f25028c887d47e2b1d57aacd5de186601d9226fd6527099693dc6307ee8bfc10e36af285d6824cf7c7329fe557c9e886dbb5f017a9467b80c00080000be7c29381835eedc687fca654aa04724f6023dd7727b6b90f3fb6e7b085c5e9489ad287d5a279dae6161755c2ab556ab2c7f07c0c7d03df313a830ade6445e2a0896ff34cd0a5637679942111a515770c08f0eaeeef4a5debe313b72109dd2f2f0e769f4d61f40a5a3a45153363233bfe2da30ec232f07b191e59605b666c217f8be24ba7b94d69a77b28ab88c29d4d633b5be02bd86a18248a1b2840889c411ba8d46a4e2c50e6c24595fecb7f1694785183803b3a2d302e92d9fd2e51ed8e90def76c0a121317e94317a05440f73ff522414db59b792261577c93b83b4e058fa6bd814ac2e3bb7ad927c85935d22e1ebd2f7d32d0fb41312c9cc7192857bb2f9d491f96ffcc96f82689a54a86c97433c9b204baca437d4b1db291630246d5dd336c3c73a7b6f568f4b8ce03eacf5b99cce30aa158a012f258b8b2cc0ff12451c3f83c5e2c6be6d40a80082e3f5bf666b48feb27c7ed4dffb45aeec75458f912334aa3fa11ad77120d0066324e6a59f9f2b11d1316b4ffe15dc3821b5ce79a9d3f8a24c7c641796ef10e462f1e2b913b288645639fdec40c574c2bbcf282265ca1333ea95882c3b455420cd1683f51df57158556e3e857bbc24490d73ebe08592aca53826f075f7657e98ff49460c9749b1ec9bfbc57a004b785402094fc582b44c1ad1759c7b875a90df4440daeb1763a496370ba54fd1b3ee4e9ecf7f3b52c6610108ce0b8702d04c2d0924f72122c5951523990b405c433eb6043acdf60848d8f340baf61092053b197caeaf6faa74dae69b72727dd6b920365ccf328f6e307841d69b95cbdc5fa768c8ff799a1c388aefe7062a20c2758198b1a94e514e19341998799218886119edf9c1c4f0fdcf4c9963ac75dc32951a4e06d463ce88b96aeda89ac893f9fc9a18ca6e6053bfd84967ac249e428b9e38e6ee221359cfe1ef86520e0f67b17e863c3e39c20af9577580f1439b01b7cbc81a2efefba92b77a132bba7a3490d9af3e140f6b64e52d04edfd62943ec893dd0bf56678815da31b3a237e9e90825a405c204cdde193987baaa1d7097ee6f26c71e86a927fe816fc84f4b69b06d26e5f5540c582ea06a54118f0cebcdd04d444ffe0f055b4e22a759d22bb1b01b850ccb58362e7ed609f178f50790b81bd67abd2032b9ca2f7cc74a6b1e4af46b738b8a99a9ffcbef81d3e5bd27a5ac121ad5322b0fe13e77c7a0e23b0deabcd331b433f356c447590073f471ea049fc31730dd76154decd0ff2ce71f397eb484660ecacae46b728d699766c36a1e1a741785f4ee3aaa4c8b7891a6c965b9c35720c63a955affefc130d9864c6270bda2f9064cbaa8f247fcb67552a52dcef039d050aed478ed1ecc54699fd5bbad3e75de83f1071fc154b71d60c28ba1c4ec88f355afd64a9047fadcced2467e73fbf2893537f8e717f6ff6ff8a896716d0ffae4ab55ceca8bf1d7bfbf1673dbbc6951c6d21ce5ccd52ffc2a61048bde4c9302fde3ab5716308f24aceec1721cf66a8d2e2e0e6b2f1f8ffd4d8dd7c19ea873c47bf3b315e88e267530d2d3dacdbd77f1fd388c6b31c4c51c851e3d4f909786d4034d0c9b01d0620703c4f5ce70a25202cd545243677c6ffe6847248972a8137ccdc05106a3722ff888bf487e2984ee4e940598fa39321296fc3c62ff8f11551c0e3cfb1a0e9efb59eee39cc9e165bbf26c4980915a60b7c6324c430bac74acf05f705f190c1994e9a9d8121e7e5436777f683dae9b878a8fe5ceb9a722e47a84acd3be10b400462cb6b485cb99d95f21507ad06099013506cdbeed4fe37f638da8df385975c4c7c3c0284b3c39ec495747d7e875d38d92bebc49d7bd6ed71bf58cd343d88b33a653cdd745eac56bb29e28e4f9647abf867701f61396b30fd9fb248d02d523d923d45daecdfa7c346dbf88253eac6781a454bed8b1ff8aa19a6aa38a754f3ab36c6d114cb14a231ef43ca8a684c79f9af9a851cac13b2d3d0520483fad42c3d6858381d77f92cdb750c0f97a97e8a15ed6d67d0ae9ba20361454b5c59d0eea49ba0879b2982abdbb51d22b6275392622a17db69e57058ec7e0e32c518a5cd68e75d03706bc6f270cf7091af99254732206e4402e5f18c747dd56d5c65f225526692306bfb3695d5cf629e7c86da01667a00000a29235d68665347102272690e6e65c48997d49d96162aaab107bd02139add5e196eccf375420514c07aeda5c312108f2e69e1f3a3953233ada2231b1895f66bf8aba6d68b278c1d62bdf86948983fc408d3e2b6c15fdf1585003ad2f2d8e50e8f76b21294205373e24059a260c92b4dfa51493ba926934e1df7c0fa12b7187bad486fe6f79a46c83c84b937cdb13015dcc3b7b58f3e02f5ace21572f18b1ff01c2c5dbe5a7fe3e665fea7ecfb3ec68f8349a10711065e699f1d124fedc2b5ba9ca23640ef062eb9088539e40bc2a281ca0ea82c25411671de5843e7bc10d6e07ac926ef7598e45f49a9be79f78409382a1ac9c65a8443eb0a480b9d1a4e87f2c6508b86f4c124e22b1510b3432042f5fd8ebae91f196af574c9b67dc202cf26e241c95b5f9c8e9a08ad061c2698a4e419298618719dc1bfdb99575c95006cce76ad9abf9e18b604d83ac142738d220cfd8640f57e73e20ae757438b7b1a1fb9779bb948ff3df6a52cdfc43d3dc56515cb39e9d259c1fde087a1d6ee5c70a918154f3b05e5e0c4a05117ebb4d3fdf5b3a742ba1b7cb42e609ef4fb807aa32a2f64a54ae737999cbdd3d279120321e12c793afbccb4256b58ff46048172760ecc2cd396845cab6b6698c351a685e3a98b6a6bb9b20b954efbd97626a2e4caf23b66a51f0250978dcc49fcad2de707054a60ba1b88eafc903dcb466fbe352e70ff5a886cfe49cebf1cbf0dba51b1cdd512a58bc92fe39162249c16f652e16b18fe8dc9e9c46b308e130cdab77e38731b1c73d39770339af61fc4e70902b5237c5683896136c04a36f8748684d93ffa21283c58f01bffb09eeeedc9dbbe4975a5c6242f7495f618f94dd807e47763d9877e5ba717a7d3ab3f2ca85bd9450660834fbede368d9384c4bc013c2494d7dd37bead7ad708ccd87a64d73c559e1f95bf701e96ad9e8cf23cd44cde345881ac5a44d8a8a96a9753b351134a1f42a679f8a84c123cf48242b857d76cdac0e97d5ec7cfba1144c58ea3086981bb42b5391a169e48ebe318a48e636f6f1f6ff98731e435f047cd5b224691bfa5d429d6d967900935c65202190d5c37d3615ab0d01adc96d374513aec311f2d1f2531da1b1766aba5b26d6186883e8d26c0f140392d7e8e21105223f25fb4c148925e1c0f9717d476f66c74b8db05db7b4e01ce12f0fefc5ca7e6647ebec5348710e68d11dc1a9b63f62d88440a280ea75401dd3e60d5ac8f7445e9bd7838299c5442a47d197f108a4c022a0b2041d8d91eaf49b52016e195ac8d8acc254e398519cfda75b06b6acf9d603ac038ccfc0f43e1756b7afb8bb8f3c52b43c564b38258ddf1d5c6f814b040c31164d25b22b9cb309db7f3294a4736cbc278320c78bcb56af45171ecb395caa6971a53a8a6a20aefa6254c9b65f0178c9fbde6549a1aafbdcafbde6fa87e48f1bdb91cc2a492e161c152e08fd9e8b2f30b77d31a3d203261e708522682135a3548593e1278effafeecbbd5a442e5f594c7e33d8e5a7a6b3e85a50534ee35383c00493d36d798cba63c54f9401dd9d23bcdd880a438a8752112f419f7c11481856cd997c7ce143ea29802b4a158ea8a336ef6e7305efd5a6905d36d800865190c7d2aafadb373aebf2c530b16ba4d6083d6bf038e8d05125e147e1b7166f54b75dae002efc5b663ec470fd10a9a62c409ea61dc0d4f739bc828441d1808922904091d9b46e0c8cc24984fd906af9cabfcfb3e0b79bb752a5632571d48130c24d12b809c328735277c775691703946963a7209624b6478bde5a19dc9e6ee47db82a31602df9e730a319031707681a3493d8eeeeb5a35f47e2e59b3d504e34bffd358cac5301c23a87f8a71119f6480cd87cdea12b38e936d72fd595d200790baae372f2bb15d5f6bee8c25de1a6f45d92ee66270ea994081dbf72827d1722891c6dfc23fd8f9bcfab785292568124d009b734c7616f695208b63de4dc8e462a22de30903068093ceea5f3e58503bfe8c901b87e11047f7cc2b236cd58006aadf2ad5ee8be195d8661a981da8262276defd7cf952881109ac75694b62dc72a130867fee9e57bfd01a10f7cb36b005f29e8a5d7a978256ddcf8810c74b612a067ee560197ca004e89a966dc80fb6067d018003a9580e67c00280d001000000

end Zed12.Fermat
end

section
namespace Zed12.Half
open Periodic
noncomputable section

def Window (a b q base stride : ℕ) (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {y z w n e x j}, Frame a b q y z w → y = base+stride*e → e % 2 = 1 →
    j < n → z+w = 2*(x+e*j) → (f n e x).testBit j = true

def move (p t b : ℕ) :=
  every (fun i =>
    every (fun v =>
      every (fun k =>
        Bool.or (!mark t (Nat.add (Nat.mul p i)
          (Nat.mod (Nat.add v (Nat.mul (oddRep i) k)) p)))
          (mark b (Nat.add (Nat.mul p (Nat.add (Nat.mul p i) v)) k))) p) p) p

def band (p b n e x : ℕ) :=
  spread b p (Nat.add (Nat.mul p (Nat.mod (Nat.div e 2) p)) (Nat.mod x p)) n

theorem band_spec {a b q base stride p t r : ℕ} (hp : 1 < p) (hq : 2*p ≤ q)
    (hc : sums (A5 a b q) (C5 a b q) base stride p t = true)
    (hr : move p t r = true) :
    Window a b q base stride (band p r) := by
  intro y z w n e x j h hy ho hj hs
  have h₀ : 0 < p := by omega
  let i := e/2 % p
  have hi : i < p := Nat.mod_lt _ h₀
  have he : e % (2*p) = oddRep i := by
    have hx : e = 2*(e/2)+1 := by omega
    have hu : 2*i+1 ≡ 2*(e/2)+1 [MOD 2*p] :=
      ((Nat.mod_modEq (e/2) p).mul_left' 2).add_right 1
    rw [← hx] at hu
    exact (show 2*i+1 = e % (2*p) from (Nat.mod_eq_of_lt (by omega)).symm.trans hu).symm
  have hd := local_sum hp hq hc h hy hs hi he
  have hi' : oddRep i ≡ e [MOD p] := by
    rw [← he]
    exact (Nat.mod_modEq _ _).of_dvd (dvd_mul_left p 2)
  have hf : (x % p + oddRep i * (j % p)) % p = (x+e*j) % p :=
    (Nat.mod_modEq _ _).add (hi'.mul (Nat.mod_modEq _ _))
  unfold move at hr
  have hᵢ := every_spec hr hi
  have hᵥ := every_spec hᵢ (Nat.mod_lt x h₀)
  have h₁ := every_spec hᵥ (Nat.mod_lt j h₀)
  change (!mark t (p*i+(x % p + oddRep i*(j % p)) % p) ||
    mark r (p*(p*i+x % p)+j % p)) = true at h₁
  rw [hf,hd,Bool.not_true,Bool.false_or,mark_iff] at h₁
  exact raised (r := p*i+x % p) h₀ (by omega) h₁

theorem Window.join {a b q base stride : ℕ} {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : Window a b q base stride f) (hg : Window a b q base stride g) :
    Window a b q base stride (Mask.both f g) :=
  fun h hy ho hj hs => meet (hf h hy ho hj hs) (hg h hy ho hj hs)

def sieve (f : ℕ → ℕ → ℕ → ℕ) (loc : ℕ → ℕ) (base stride n k d T y e x t : ℕ) :=
  Bool.and (Nat.beq (Nat.mod e 2) 1)
    (Bool.and (Nat.beq y (Nat.add base (Nat.mul stride e)))
      (Bool.and (Nat.ble (Nat.add t 1) (Nat.add x (Nat.mul e n)))
        (Newton.visit 1 0 loc (fun j => check k d T y (Nat.add x (Nat.mul e j))) 600
          (Nat.land (clip n) (f n e x)))))

theorem sieve_spec {a b q base stride : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hf : Window a b q base stride f) (loc : ℕ → ℕ) (n k : ℕ) :
    Intervals a b q (sieve f loc base stride n k) := by
  intro y z w s e d T x t j h hp _ _ _ hx ht hc
  unfold sieve at hc
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hc
  obtain ⟨ho,hy,hu,hc⟩ := hc
  have hj : j < n := by
    change t+1 ≤ x+e*n at hu
    by_contra! hh
    have := Nat.mul_le_mul_left e hh
    omega
  have hs := hp.half
  rw [hx] at hs
  have hm := meet (clip_spec hj) (hf h hy ho hj hs)
  rw [show j = 1*j+0 by omega] at hm
  have hv : check k d T y (x+e*j) = true :=
    Newton.visit_spec (i := j) (by decide) hc hm
  rw [← hx,check_false hp k h.yz h.sixth.prime h.lastPair.pz h.lastPair.pw] at hv
  contradiction

def branch (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (d T y e x t : ℕ) :=
  cond (Nat.beq d e) (f d T y e x t) (g d T y e x t)

theorem Intervals.branch {a b q : ℕ} {f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
    (hf : Intervals a b q f) (hg : Intervals a b q g) :
    Intervals a b q (Half.branch f g) := by
  intro y z w s e d T x t j h hp hd hT he hx ht hc
  unfold Half.branch at hc
  cases h' : Nat.beq d e <;> rw [h'] at hc
  · exact hg h hp hd hT he hx ht hc
  · exact hf h hp hd hT he hx ht hc

end
end Zed12.Half
end

section
namespace Zed12.Quads
open Half Periodic
noncomputable section

/-- Store all j for which (a*j+b)^2-F can be a square modulo p. The
    check only needs to ensure that every actual square is retained. -/
def badge (p m a : ℕ) :=
  every (fun b => every (fun j =>
    let u := Nat.add (Nat.mul a j) b
    every (fun r =>
      let f := Nat.mod (Nat.add (Nat.mul u u) (Nat.mul (Nat.sub p 1) (Nat.mul r r))) p
      mark m (Nat.add (Nat.mul p (Nat.add (Nat.mul p (Nat.add (Nat.mul p a) b)) f)) j)) p) p) p

def rows (p m : ℕ) : ℕ → Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun i h => h ∧ badge p m i = true)

theorem get {p m n a : ℕ} (h : rows p m n) (ha : a < n) : badge p m a = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change rows p m n ∧ badge p m n = true at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with h'|rfl
    · exact ih h.1 h'
    · exact h.2

def hits (g : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {a b F j u r : ℕ}, j < 4352 → a*j+b = u+5354228880*r →
    (∃ h, u*u = F+h*h) → (g a b F).testBit j = true

def lookup (p m a b F : ℕ) :=
  spread m p (Nat.add (Nat.mul p (Nat.add (Nat.mul p (Nat.mod a p)) (Nat.mod b p)))
    (Nat.mod F p)) 4352

theorem contains {p m : ℕ} (hp : 0 < p) (hd : p ∣ 5354228880)
    (hc : rows p m p) : hits (lookup p m) := by
  intro a b F j u r hj he hq
  obtain ⟨h,hh⟩ := hq
  let v := a % p * (j % p) + b % p
  have h₁ : v ≡ u [MOD p] := by
    have ha := ((Nat.mod_modEq a p).mul (Nat.mod_modEq j p)).add (Nat.mod_modEq b p)
    rw [he] at ha
    obtain ⟨w,hw⟩ := hd
    apply ha.trans
    change (u+5354228880*r) % p = u % p
    rw [hw,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  have h₂ : (v*v+(p-1)*(h % p*(h % p))) % p = F % p := by
    have hn := (h₁.mul h₁).add (((Nat.mod_modEq h p).mul (Nat.mod_modEq h p)).mul_left (p-1))
    rw [hh,Nat.add_assoc,Nat.add_comm (h*h),← Nat.succ_mul,show (p-1).succ = p by omega] at hn
    exact (show _ = (F+p*(h*h)) % p from hn).trans (Nat.add_mul_mod_self_left _ _ _)
  have hs := get hc (Nat.mod_lt a hp)
  unfold badge at hs
  have hx := every_spec hs (Nat.mod_lt b hp)
  have hv := every_spec hx (Nat.mod_lt j hp)
  dsimp only at hv
  have hs' := every_spec hv (Nat.mod_lt h hp)
  change mark m (p*(p*(p*(a % p)+b % p)+(v*v+(p-1)*(h % p*(h % p))) % p)+j % p) = true at hs'
  rw [h₂, mark_iff] at hs'
  exact raised (r := p*(p*(a % p)+b % p)+F % p) hp (by omega) hs'

def both (f g : ℕ → ℕ → ℕ → ℕ) (a b F : ℕ) := Nat.land (f a b F) (g a b F)

theorem join {f g : ℕ → ℕ → ℕ → ℕ} (hf : hits f) (hg : hits g) : hits (both f g) :=
  fun hj he hq => meet (hf hj he hq) (hg hj he hq)

theorem exactSquare {a b q d T y z w s e x j : ℕ} (h : Frame a b q y z w)
    (hp : Pair d T (A5 a b q*y) (rad8 a b q y z w) z w s)
    (hd : d = gap (A5 a b q) (C5 a b q) y) (hT : T = C5 a b q*(y-1))
    (hx : s = x+e*j) :
    d*e*j+(d*x+5354228879*T) = d*s-T+5354228880*T ∧
      ∃ r, (d*s-T)*(d*s-T) = (T-d)*T-3*d+r*r := by
  have hz := hp.sides.large
  have h₀ := hp.half
  have h₁ := hp.sides.order
  have h₂ := Nat.mul_le_mul_left d (show z ≤ s by omega)
  constructor
  · have hu : d*s = d*x+d*e*j := by rw [hx,Nat.mul_add,Nat.mul_assoc]
    omega
  let u := d*z-T
  let r := d*s-d*z
  have hs : d*z+d*w = 2*(d*s) := by rw [← Nat.mul_add,h₀];ring
  have hp' : T-d = A5 a b q*y := by
    rw [hd,hT]
    unfold gap
    have := h.below
    omega
  have he : (T-d)*T-3*d = (d*z-T)*(d*w-T) := by
    rw [hp',hd,hT]
    exact h.lastPair.eqn
  refine ⟨r,?_⟩
  rw [he,show d*s-T=u+r by unfold u r; omega,show d*w-T=u+2*r by unfold u r;omega]
  change (u+r)*(u+r) = u*(u+2*r)+r*r
  ring

end
end Zed12.Quads
end

section
namespace Zed12.JointSum
noncomputable section

/-- The six residues about the centre x+18 occur in opposite pairs.
    Multiply their gaps by taking three differences of squares. -/
def triad (G B x : ℕ) :=
  let a := Nat.sub (Nat.mul G (Nat.add x 18)) B
  let A := Nat.mul a a
  let H := Nat.mul G G
  Nat.mul (Nat.sub A H)
     (Nat.mul (Nat.sub A (Nat.mul 25 H)) (Nat.sub A (Nat.mul 121 H)))

def product (G B : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (triad G B) (fun b g i =>
    Nat.mul (g i) (g (Nat.add i (Nat.shiftLeft 30 b))))

def remove (N V : ℕ) :=
  Nat.div N (Nat.gcd N (Nat.pow V 128))

/-- An untrusted common choice for the half-sum. Multiplying its linear
    congruence by C-A gives an equation with constant coefficients.
    Taking the product of many gaps makes a single choice useful throughout
    a block. Each use is checked independently by Half.shift. -/
def proposal (A C x : ℕ) :=
  let m := Nat.gcd C 3
  let B := Nat.div C m
  let G := Nat.div (Nat.sub C A) m
  let U := Nat.mul (Nat.div A 3) B
  let V := Nat.add U U
  let u := Nat.add U G
  let D := remove (product G B 6 x) V
  let a := Direct.candidate 128 D V
  Nat.div (Nat.add u (Nat.mul D (Nat.sub V (Nat.mod (Nat.mul u a) V)))) V

def test (A C l r common : ℕ) :=
  Half.shift (fun _ _ e => Nat.mod common e) (Half.quick 3 20160 Half.qr20160) A C l r

theorem test_spec {a b q y z w l r common : ℕ} (h : Frame a b q y z w)
    (hx : l ≤ rad8 a b q y z w) (hX : rad8 a b q y z w ≤ r)
    (hc : test (A5 a b q) (C5 a b q) l r common y = true) : False :=
  Half.shift_spec rfl rfl
    (Half.quick_spec a b q 3 (by decide : 0 < 20160) Half.qr20160_spec) h hx hX hc

end
end Zed12.JointSum
end

section
namespace Zed12.Half
noncomputable section

theorem residue_sum {a b q base stride p t y z w e i s : ℕ}
    (hp : 1 < p) (hq : 2*p ≤ q)
    (hc : sums (A5 a b q) (C5 a b q) base stride p t = true)
    (h : Frame a b q y z w) (hy : base+stride*e ≡ y [MOD 2*p]) (hs : z+w = 2*s)
    (hi : i < p) (he : e % (2*p) = oddRep i) :
    mark t (p*i+s % p) = true := by
  have h₀ : 0 < p := by omega
  have hy' := hq.trans_lt h.sixth.grow
  have hz := hy'.trans h.yz
  have hw := hz.trans h.zw
  have nonzero {x : ℕ} (hx : x.Prime) (hx' : 2*p < x) :
      Nat.beq (x % (2*p) % p) 0 = false := by
    rw [Nat.mod_mod_of_dvd x (dvd_mul_left p 2)]
    exact Bool.eq_false_iff.mpr (fun ha => prime_remainder hx p hp (by omega) (Nat.beq_eq.mp ha))
  have hpos {x : ℕ} (hx : x.Prime) (hx' : 2*p < x) : 1 ≤ x % (2*p) :=
    Nat.pos_of_ne_zero (prime_remainder hx _ (by omega) hx')
  have ho {x : ℕ} (hx : x.Prime) (hx' : 2*p < x) : x % 2 = 1 :=
    Nat.odd_iff.mp (hx.odd_of_ne_two (by omega))
  obtain ⟨j,hj,ej⟩ := remainder h₀ (ho h.lastPair.pz hz)
  obtain ⟨k,hk,ek⟩ := remainder h₀ (ho h.lastPair.pw hw)
  have ey : (base+stride*oddRep i) % (2*p) = y % (2*p) := by
    rw [← he]
    exact ((Nat.ModEq.refl _).add ((Nat.ModEq.refl _).mul (Nat.mod_modEq _ _))).trans hy
  have es : (j+k+1) % p = s % p := by
    have h₁ := (Nat.mod_modEq z (2*p)).add (Nat.mod_modEq w (2*p))
    rw [ej,ek,hs,show oddRep j + oddRep k = 2*(j+k+1) by
      change 2*j+1+(2*k+1) = _
      omega] at h₁
    exact Nat.ModEq.mul_left_cancel' (by decide) h₁
  have hu := h.residue_eq _ (hpos h.sixth.prime hy') (hpos h.lastPair.pz hz) (hpos h.lastPair.pw hw)
  have mod (a b : ℕ) : Nat.mod a b = a % b := rfl
  have mul (a b : ℕ) : Nat.mul a b = a*b := rfl
  have plus (a b : ℕ) : Nat.add a b = a+b := rfl
  unfold sums at hc
  have h₁ := every_spec hc hi
  dsimp only at h₁
  change (Nat.beq ((base+stride*oddRep i) % (2*p) % p) 0 || _) = true at h₁
  simp only [plus,mul,mod,ey,nonzero h.sixth.prime hy',Bool.false_or] at h₁
  have h₂ := every_spec h₁ hj
  simp only [← ej,nonzero h.lastPair.pz hz,Bool.false_or] at h₂
  have h₃ := every_spec h₂ hk
  simp only [← ek,nonzero h.lastPair.pw hw,Bool.false_or,
    hu,Bool.not_true,es] at h₃
  exact h₃

end
end Zed12.Half
end

section
namespace Zed12.Half
open Periodic
noncomputable section

def invByte (b i : ℕ) :=
  Nat.land 255 (Nat.shiftRight b (Nat.mul 8 i))

def turned (p t b r : ℕ) :=
  every (fun i =>
    let u := invByte b i
    let ok := Nat.beq (Nat.mod (Nat.mul (oddRep i) u) p) 1
    every (fun k =>
      Bool.or (mark r (Nat.add (Nat.mul p i) k))
        (Bool.and ok
          (!mark t (Nat.add (Nat.mul p i) (Nat.mod (Nat.mul (oddRep i) k) p))))) p) p

def rolling (p b r n e x : ℕ) :=
  let i := Nat.mod (Nat.div e 2) p
  Nat.shiftRight (spread r p i n) (Nat.mod (Nat.mul x (invByte b i)) p)

theorem rolling_hit {p t b r n e x i j : ℕ} (hp : 1 < p) (hi : i < p)
    (he : e % (2*p) = oddRep i)
    (hu : turned p t b r = true) (hj : j < n)
    (hs : mark t (p*i+(x+e*j) % p) = true) :
    (rolling p b r n e x).testBit j = true := by
  have hp₀ : 0 < p := by omega
  let u := invByte b i
  let v := (x*u) % p
  have he' : e/2 % p = i := by
    have hv : e % (2*p)/2 = i := by
      change e % (2*p) = 2*i+1 at he
      omega
    have h := Nat.div_add_mod e (2*p)
    have he₁ : e/2 = p*(e/(2*p)) + i := by
      rw [Nat.mul_assoc] at h
      omega
    rw [he₁,Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  change (spread r p (e/2 % p) n >>> ((x*invByte b (e/2 % p)) % p)).testBit j = true
  rw [he',Nat.testBit_shiftRight]
  change (spread r p i n).testBit (v+j) = true
  apply raised hp₀ (Nat.add_lt_add (Nat.mod_lt _ hp₀) hj)
  rw [← mark_iff]
  unfold turned at hu
  have h₁ := every_spec hu hi
  have h₂ := every_spec h₁ (Nat.mod_lt (v+j) hp₀)
  change (mark r (p*i+(v+j) % p) ||
    (Nat.beq (oddRep i * u % p) 1 &&
      !mark t (p*i+oddRep i * ((v+j) % p) % p))) = true at h₂
  rw [Bool.or_eq_true] at h₂
  rcases h₂ with h₂|h₂
  · exact h₂
  rw [Bool.and_eq_true,Nat.beq_eq] at h₂
  have hd : oddRep i ≡ e [MOD p] := by
    rw [← he]
    exact (Nat.mod_modEq _ _).of_dvd (dvd_mul_left p 2)
  have hiu : oddRep i * u ≡ 1 [MOD p] := h₂.1.trans (Nat.mod_eq_of_lt hp).symm
  have hx : oddRep i * v ≡ x [MOD p] := by
    apply (((Nat.ModEq.refl (oddRep i)).mul (Nat.mod_modEq (x*u) p))).trans
    rw [show oddRep i * (x*u) = x*(oddRep i * u) by ring]
    exact (hiu.mul_left x).trans (by rw [Nat.mul_one])
  have heq : oddRep i * ((v+j) % p) % p = (x+e*j) % p := by
    refine Nat.ModEq.trans ((Nat.ModEq.refl _).mul (Nat.mod_modEq _ _)) ?_
    rw [Nat.left_distrib]
    exact hx.add (hd.mul_right j)
  rw [heq,hs] at h₂
  exact False.elim (Bool.false_ne_true h₂.2)

end
end Zed12.Half
end

section
namespace Zed12.Half

noncomputable section

def Linear (a b q C g h : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :=
  ∀ {y z w n e x j}, Frame a b q y z w → C+h*e = g*y → e % 2 = 1 →
    j < n → z+w = 2*(x+e*j) → (f n e x).testBit j = true

theorem linear_spec {a b q C g h p t B r base stride : ℕ}
    (hp : 1 < p) (hq : 2*p ≤ q) (hg : (2*p).gcd g = 1)
    (hC : g*base % (2*p) = C % (2*p)) (hh : g*stride % (2*p) = h % (2*p))
    (hc : sums (A5 a b q) (C5 a b q) base stride p t = true)
    (hr : turned p t B r = true) :
    Linear a b q C g h (rolling p B r) := by
  intro y z w n e x j f hy ho hj hs
  obtain ⟨i,hi,he⟩ := remainder (show 0 < p by omega) ho
  have hy' : base+stride*e ≡ y [MOD 2*p] := by
    apply Nat.ModEq.cancel_left_of_coprime hg
    rw [Nat.left_distrib,← Nat.mul_assoc,← hy]
    exact (show g*base ≡ C [MOD 2*p] from hC).add
      ((show g*stride ≡ h [MOD 2*p] from hh).mul_right e)
  have hv := residue_sum hp hq hc f hy' hs hi he
  exact rolling_hit hp hi he hr hj hv

theorem Linear.join {a b q C g h : ℕ} {f u : ℕ → ℕ → ℕ → ℕ}
    (hf : Linear a b q C g h f) (hu : Linear a b q C g h u) :
    Linear a b q C g h (Mask.both f u) :=
  fun fr hy ho hj hs => Periodic.meet (hf fr hy ho hj hs) (hu fr hy ho hj hs)

def screen (f : ℕ → ℕ → ℕ → ℕ) (loc : ℕ → ℕ) (C g h n k d T y e x t : ℕ) :=
  Bool.and (Nat.beq (Nat.mod e 2) 1)
    (Bool.and (Nat.beq (Nat.add C (Nat.mul h e)) (Nat.mul g y))
      (Bool.and (Nat.ble (Nat.add t 1) (Nat.add x (Nat.mul e n)))
        (Newton.visit 1 0 loc (fun j => check k d T y (Nat.add x (Nat.mul e j))) 600
          (Nat.land (Periodic.clip n) (f n e x)))))

theorem screen_spec {a b q C g u : ℕ} {f : ℕ → ℕ → ℕ → ℕ}
    (hf : Linear a b q C g u f) (loc : ℕ → ℕ) (n k : ℕ) :
    Intervals a b q (screen f loc C g u n k) := by
  intro y z w s e d T x t j h hp _ _ _ hx ht hc
  unfold screen at hc
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at hc
  obtain ⟨ho,hy,hu,hc⟩ := hc
  have hj : j < n := by
    change t+1 ≤ x+e*n at hu
    by_contra! hh
    have := Nat.mul_le_mul_left e hh
    omega
  have hs := hp.half
  rw [hx] at hs
  have hm := Periodic.meet (Periodic.clip_spec hj) (hf h hy ho hj hs)
  rw [show j = 1*j+0 by omega] at hm
  have hv : check k d T y (x+e*j) = true :=
    Newton.visit_spec (i := j) (by decide) hc hm
  rw [← hx,check_false hp k h.yz h.sixth.prime h.lastPair.pz h.lastPair.pw] at hv
  contradiction

end
end Zed12.Half
end

namespace Zed12.Roll

def c269_8999 : ℕ := 0x690c9a8a000196b000063a51600000000000233f0000635516690c9a8a0001970800063b9150000000000023440000634115690c9a8a0001973800063c5140000000000023470000633514690c9a8a0001977800063d51300000000000234b0000632513690c9a8a0001987800064131200000000000235a800062e912690c9a8a000198a8000641f1100000000000235d800062dd11690c9a8a000198e0000642b10000000000002360800062d110690c9a8a00019930000643f0f000000000002365800062bd0f690c9a8a000199c800064650e00000000000236f000062990e690c9a8a00019a0000064710d0000000000023720000628d0d690c9a8a00019ad000064a30c00000000000237e800062910c690c9a8a00019b0000064af0b0000000000023818000629d0b690c9a8a00019b3800064bb0a000000000002384800062a90a690c9a8a00019b7800064cd09000000000002389000062b909690c9a8a00019c0800064ef08000000000002391800062db08690c9a8a00019c80000650b07000000000002398800062f707690c9a8a00019ce800065250600000000000239f0000630f06690c9a8a00019d40000653b050000000000023a48000632305690c9a8a00019db80006557040000000000023ac0000634104690c9a8a00019df00006565030000000000023af0000634d03690c9a8a00019e48000657b020000000000023b48000636102690c9a8a00019ec00006599010000000000023bc0000617501690c9a8a00019f5000065bb000000000000023c48000615500690c9a8a0001a00800065e4ff0000000000023cf8000612cff690c9a8a0001a02800065eefe0000000000023d180006124fe690c9a8a0001a0e00006618fd0000000000023dc800060fcfd690c9a8a0001a1000006622fc0000000000023de800060f4fc690c9a8a0001a2100006664fb0000000000023ef000060b8fb690c9a8a0001a2480006670fa0000000000023f2800060acfa690c9a8a0001a33800066aaf900000000000240100006078f9690c9a8a0001a3e000066d2f800000000000240b00006054f8690c9a8a0001a41800066e0f700000000000240e80006048f7690c9a8a0001a550000672cf600000000000242180006004f6690c9a8a0001a5c00006748f500000000000242880005fecf5603a0494000253100008c1cf4690c9a8a0001b758000675af400000000000242d00005fdcf4603a0494000253680008c32f3690c9a8a0001b7980006768f300000000000243000005fd0f3603a0494000254080008c56f2690c9a8a0001b7f8000677ef200000000000243600005fbcf2603a0494000254e80008c8af1690c9a8a0001b888000679ef100000000000243e00005fa0f1603a0494000255a80008cb6f0690c9a8a0001b90000067baf000000000000244500005f88f0603a0494000257280008d0eef690c9a8a0001b9f800067f2ef00000000000245300005f58ef603a0494000257880008d24ee690c9a8a0001ba380006800ee00000000000245680005f4cee603a0494000259a80008da2ed690c9a8a0001bb98000684eed00000000000246a00005f08ed603a049400025a100008db8ec690c9a8a0001bbd0000685cec00000000000246d80005efcec603a049400025a900008dd6eb690c9a8a0001bc280006870eb00000000000247280005eeceb603a049400025af00008deeea690c9a8a0001bc60000687eea00000000000247600005ee0ea603a049400025c780008e48e9690c9a8a0001bd6000068b6e900000000000248400005eb0e9603a049400025ce00008e5ee8690c9a8a0001bda000068c4e800000000000248780005ea4e8603a049400025d200008e6ee7690c9a8a0001bdc800068cee700000000000248a00005e9ce7603a049400025d400008e76e6690c9a8a0001bde000068d4e600000000000248b80005e98e6603a049400025de80008e9ce5690c9a8a0001be4800068eae500000000000249180005e84e5603a049400025f780008ef6e4690c9a8a0001bf480006924e400000000000249f80005e54e4603a0494000261080008f54e3690c9a8a0001c048000695ee30000000000024ae00005e34e3603a0494000261680008f6ae2690c9a8a0001c088000696ee20000000000024b200005e40e2603a0494000263c80008ff6e1690c9a8a0001c20800069c6e10000000000024c800005e8ae1603a0494000265200009044e0690c9a8a0001c2e000069f6e00000000000024d400005eb2e0603a04940002670000090b4df690c9a8a0001c4180006a3cdf0000000000024e580005eecdf603a04940002676800090ccde690c9a8a0001c4580006a4ade0000000000024e980005ef8de603a0494000268580009102dd690c9a8a0001c4f00006a6edd0000000000024f200005f14dd603a0494000268c0000911adc690c9a8a0001c5380006a7cdc0000000000024f600005f22dc603a0494000269280009132db690c9a8a0001c5780006a8cdb0000000000024f980005d30db603a0494000269700009142da690c9a8a0001c5a80006a96da0000000000024fc00005d28da603a049400026a68000917ad9690c9a8a0001c6400006abad900000000000250500005d0cd9603a049400026ad00009194d8690c9a8a0001c6800006ac8d800000000000250900005d00d8603a049400026b3800091acd7690c9a8a0001c6c80006ad8d700000000000250c80005cf4d7603a049400026be800091d4d6690c9a8a0001c7380006af0d600000000000251300005ce0d6603a049400026d900009236d5690c9a8a0001c8480006b2ed500000000000252280005cb0d5603a049400026f400009298d4690c9a8a0001c9580006b6cd400000000000253200005c80d4603a04940002701000092cad3690c9a8a0001c9e00006b8cd300000000000253980005c68d3603a0494000271100009302d2690c9a8a0001ca800006bb0d200000000000254280005c4cd2603a049400025ef80008e7ad1690c9a8a0001cac80006bc0d100000000000254680005c40d1603a0494000260300008ec2d0690c9a8a0001cb980006beed000000000000255280005c1cd0603a0494000260980008edacf690c9a8a0001cbd80006bfecf00000000000255680005c10cf603a0494000260e00008eeace690c9a8a0001cc080006c08ce00000000000255900005c08ce603a0494000261000008ef2cd690c9a8a0001cc200006c0ecd00000000000255a80005c04cd603a0494000263580008f7acc690c9a8a0001cdb00006c68cc00000000000257100005bc0cc603a0494000265000008fdccb690c9a8a0001cec80006ca8cb00000000000258100005b90cb603a0494000265200008fe4ca690c9a8a0001cee00006caeca00000000000258200005b8cca603a049400026668000902ec9690c9a8a0001cfb80006cdec900000000000258e80005b68c9603a0494000267180009058c8690c9a8a0001d0300006cf8c800000000000259500005b54c8603a0494000267f00009088c7690c9a8a0001d0c00006d18c700000000000259d80005b3cc7603a04940002695800090dcc6690c9a8a0001d1b00006d50c60000000000025ab00005b14c6603a049400026b100009140c5690c9a8a0001d2d00006d92c50000000000025bb80005ae4c5603a049400026c380009184c4690c9a8a0001d3900006dbec40000000000025c680005ac4c4603a049400026da800091d8c3690c9a8a0001d4880006df4c30000000000025d480005a9cc3603a049400026df000091e8c2690c9a8a0001d4b80006e00c20000000000025d700005a94c2603a049400026e600009202c1690c9a8a0001d5080006e10c10000000000025db80005a88c1603a049400026ef00008fbec0690c9a8a000218980006e28c00000000000025e100005a78c0603a049400027128000903cbf690c9a8a00021a580006e7cbf0000000000025f600005a3cbf603a04940002735800090babe690c9a8a00021c280006ed0be00000000000260b80005a00be603a04940002748800090febd690c9a8a00021d200006efebd000000000002617000059e0bd603a0494000275000009118bc690c9a8a00021d780006f10bc00000000000261b000059d4bc603a049400027598000913abb690c9a8a00021df80006f26bb000000000002621000059c4bb603a0494000276080009154ba690c9a8a00021e580006f38ba000000000002625800059b8ba603a0494000277400009198b9690c9a8a00021f500006f66b900000000000263100005998b9603a0494000278c000091f0b8690c9a8a000220880006fa0b800000000000263f80005992b8603a0494000279100009200b7690c9a8a000220c80006facb70000000000026428000599ab7603a049400027980000921ab6690c9a8a000221280006fbeb6000000000002647000059a6b6603a049400027a980009258b5690c9a8a000222000006fe6b5000000000002651000059c2b5603a049400027c6800092c2b4690c9a8a00022380000702eb4000000000002663000059f4b4603a049400027ce000092dcb3690c9a8a000223e00007040b300000000000266780005a00b3603a049400027da80009308b2690c9a8a00022480000705eb200000000000266f00005a14b2603a049400027ec00009346b1690c9a8a000225680007088b100000000000267980005a30b1603a049400028000000938eb0690c9a8a0002266800070b8b000000000000268580005a52b0603a0494000281e000093faaf690c9a8a000227f00007100af00000000000269780005884af603a0494000282d000091b0ae690c148a000282d00007124ae0000000000026a08000586cae603a0494000285380009234ad690c148a000285380007180ad0000000000026b780005830ad603a0494000285d80009258ac690c148a000285d8000719aac0000000000026be00005820ac603a0494000286580009274ab690c148a0002865800071acab0000000000026c280005814ab603a0494000287a000092bcaa690c148a000287a000071deaa0000000000026cf000057f4aa603a0494000288c000092fca9690c148a000288c00007208a90000000000026da000057d8a9603a049400028910000930ea8690c148a000289100007216a80000000000026dd000057d0a8603a049400028b300009384a7690c148a00028b300007268a70000000000026f18000579ca7603a049400028c8000093cea6690c148a00028c80000729aa60000000000026fe0000577ca6603a049400028e28000942aa5690c148a00028e2800072daa500000000000270e00005754a5603a049400028e80000943ca4690c148a00028e8000072e6a40000000000027118000574ca4603a049400028fa8000947ea3690c148a00028fa80007314a300000000000271c80005730a3603a04940002908000094aca2690c148a000290800007334a20000000000027248000571ca2603a0494000293300009544a1690c148a00029330000739aa100000000000273e800056dca1603a0494000293880009556a0690c148a0002938800073a8a0000000000002742000056d4a0603a04940002953800095b69f690c148a0002953800073ea9f000000000002752800056ac9f603a0494000295c000095d29e690c148a000295c000073fe9e000000000002757000056a09e603a849400028140000934a9d00000000000275a800056989d603a849400028268000938c9c000000000002766000056a29c603a84940002833800093bc9b00000000000276e800056b69b603a84940002836800093c49a000000000002770000056ba9a603a84940002843800093f499000000000002778800056ce99603a8494000285e0000945498000000000002789000056f898603a8494000287e800094c69700000000000279d8000572897603a8494000288c000094f6960000000000027a60000573c96603a8494000289400009514950000000000027ab0000574a95603a8494000289f0000953a940000000000027b20000575a94603a849400028a700009556930000000000027b70000576693603a849400028bd000095a4920000000000027c50000578892603a849400028d6000095fe910000000000027d48000557891603a849400028d880009608900000000000027d60000557490603a849400028ff800096928f0000000000027ee8000553c8f603a84940002908000096b08e0000000000027f4000055308e603a8494000291b800096f68d000000000002800800055148d603a84940002924000097148c000000000002805800055088c603b0494000293a800091fa8b0000000000028140000551e8b603b04940002946000092228a00000000000281b0000552e8a603b0494000294e8000923e890000000000028208000553a89603b049400029650000928c8800000000000282f0000555a88603b0494000299c0000934687000000000002851000055a887603b049400029aa800093768600000000000285a800055be86603b049400029df8000942a8500000000000287b8000560885603b049400029f400009470840000000000028888000562684603b049400029fd0000948e8300000000000288e0000563283603b04940002a03000094a2820000000000028920000563a82603b04940002a0c000094c0810000000000028978000564881603b04940002a2100009506800000000000028a50000566480603b04940002a42000095787f0000000000028b9800056947f603b04940002a60000095de7e0000000000028cc800056c07e603b04940002a66800095f27d0000000000028d0800056c87d603b04940002a6f800096127c0000000000028d6800056d47c603b04940002a8b000096707b0000000000028e7800056fc7b603b04940002a9d800093da7a0000000000028f3800057167a603b04940002ab380009422790000000000029010000573479603b04940002abc80009440780000000000029070000574278603b04940002acc80009474770000000000029108000575877603b04940002ad90000949e760000000000029188000576a76603b04940002afb800095107500000000000292e8000579c75603b04940002b080000953a74000000000002936800057ae74603b04940002b38000095d873000000000002954800057f273603b04940002b518000962c720000000000029648000581672603b04940002b6880009678710000000000029730000583671603b04940002b7c000096b87000000000000297f8000585270603b04940002b8c000096ee6f000000000002989800058686f603b04940002ba30000973a6e0000000000029980000588a6e603b04940002baa000097506d00000000000299c000058926d603b04940002bad0000975a6c00000000000299e000058986c603b04940002bb3800097706b0000000000029a2800058a06b603b04940002bd5000097de6a0000000000029b7800058d06a603b04940002bdb800097f4690000000000029bb800058da69603b869400029ab00009220680000000000029bd800058de68603b869400029d7000092b2670000000000029db0000592067603b86940002a0680009352660000000000029fb0000596866603b86940002a1a0000939265000000000002a080000598665603b86940002a30800093dc64000000000002a17000059a864603b86940002a408000941263000000000002a22000059c063603b86940002a610000948062000000000002a38000059f262603b86940002a880000950261000000000002a5280005a2e61603b86940002aa28000955c60000000000002a6480005a5660603b86940002aac8000957c5f000000000002a6b00005a665f603b86940002aba000095a85e000000000002a7400005a7a5e603b86940002ac4000095ca5d000000000002a7a80005a885d603b86940002ace000095ec5c000000000002a8180005a985c603b86940002ad4800096025b000000000002a8600005aa25b603b86940002b298000971e5a000000000002abf00005b225a603b86940002b450000977a59000000000002ad180005b4c59603b86940002b52800097a858000000000002adb00005b6258603b86940002844800094b257000000000002ae200005b7257603b8694000284b000094c856000000000002ae680005b7c56603b8694000286a8000953a55000000000002afe00005bb055603b869400028a40000960854000000000002b2880005c1054603b869400028b40000964253000000000002b3480005c2c53603b869400028cb0000969452000000000002b4580005c5252603b869400028db000096ce51000000000002b5180005c6e51603b869400028de800096da50000000000002b5400005c7250603b8694000290c8000977e4f000000000002b7600005cc04f603b869400029100000978a4e000000000002b7880005cc64e603b8694000293e800098324d000000000002b9b80005d144d603b869400029418000983e4c000000000002b9e00005d184c603b8694000297b0000990c4b000000000002bc880005d7a4b603b86940002985800099304a000000000002bd000005d8a4a603b869400029a40000999e49000000000002be700005dbe49603b869400029d100009a4048000000000002c0880005e0a48603b869400029ed00009aa447000000000002c1d00005e3847603b86940002a1000009b2246000000000002c3700005e7246000000000002c3c80005e7e45000000000002c5c00005ec644000000000002c5e80005ecc43000000000002c7680005f0242000000000002c7e80005f1441000000000002c8400005f2040000000000002c9400005f443f000000000002ca700005d7c3e000000000002cbd00005bb83d000000000002cd600005bea3c000000000002cd880005bf03b000000000002cf180005c243a000000000002cfa00005c3639000000000002cff80005c4238000000000002d0800005c5437000000000002d1b80005c7c36000000000002d3b00005cbe35763bf68000043e9000103a034000000000002d4600005cd634763bf68000043fe8001042033000000000002d5480005cf433763bf68000044030001043a32000000000002d5780005cfa32763bf6800004440000105a031000000000002d8000005d4e31763bf680000444d000105ee30000000000002d8900005d6230763bf680000446c000106a42f000000000002d9d80005d8c2f763bf6800004482000107262e000000000002dac00005dac2e763bf680000448f000107742d000000000002db500005dbe2d763bf68000044c9800108cc2c000000000002ddb80005e0e2c763bf680000452400010ae42b000000000002e1800005e8e2b763bf680000453680010b502a000000000002e2480005ea82a763bf680000454480010ba229000000000002e2d80005eba29655bf680000452f00010d9028000000000002e6580005f3028655bf680000456f80010e8c27000000000002e8200005f6a27655bf680000458500010ee026000000000002e8b00005f7e26655bf680000459b00010f3425000000000002e9480005f9225655bf68000045a980010f6c24000000000002e9b00005fa024655bf6800004601000110c023000000000002ec180005ff0237bdbf68000046088001025222000000000002ec480005ff6227bdbf68000046170001028821000000000002ecb00006004217bdbf68000046610001039420000000000002eeb80006048207bdbf68000046798001041c1f000000000002efc0000606a1f7bdbf68000046888001046e1e000000000002f058000607e1e7bdbf68000046ba000105801d000000000002f26800060c41d7bdbf6800004700000107041c000000000002f55800061261c7bdbf680000470f000107581b000000000002f5f8000613a1b7bdbf680000471e800107ac1a000000000002f69800061501a7bdbf68000047420001087019000000000002f8180006182197bdbf680000474c000108a818000000000002f8800006190187bdbf680000478f00010a1c17000000000002fb5000061ec177bdbf68000047b880010b0216000000000002fd080006226167bdbf68000047ed00010c2415000000000002ff380006270157bdbf680000481d00010d2c14000000000003013800062b2147bdbf680000483d00010dde13000000000003028800062e0137bdbf680000486d80010eea12000000000003049000063221240b5fa82000487d8001078e110000000000030540000633a1140b5fa820004888800107ca1000000000000305b000063481040b5fa8200048a9000108780f000000000003071000063760f40b5fa8200048cf800109460e00000000000308a800063ac0e40b5fa8200048fb80010a320d0000000000030a8000063ea0d40b5fa8200048b780010b5c0c0000000000030cd000064380c40b5fa8200048c800010b980b0000000000030d4800064480b40b5fa8200048e100010bf20a0000000000030e00000645e0a40b5fa82000492c00010d0409000000000003102000064a60940b5fa82000494580010d5e0800000000000310d000064be0840b5fa8200049de80010f8a070000000000031528000654e0740b5fa820004a0100011006060000000000031620000656e0640b5fa820004a2c000110a205000000000003175800065980540b5fa820004a418001110204000000000003181000065b00440b5fa820004a6b000111de0300000000000319d000065ea0340b5fa820004a9b000112de020000000000031bc8000662c0240b5fa820004aad0001133e010000000000031c8800066460140b5fa820004ac5000113be000000000000031d88000666800
def c257_149417 : ℕ := 0x1ba09800635417f00000000001ba0f0006355f7e00000000001ba13000635777d00000000001ba168006358b7c00000000001ba18800635977b00000000001ba26000635e57a00000000001ba29800635f97900000000001ba39000636557800000000001ba428006368b7700000000001ba48000636ab7600000000001ba4b000636bd7500000000001ba52800636e77400000000001ba58000637077300000000001ba5e0006372b7200000000001ba68000637637100000000001ba69000637697000000000001ba77800637bf6f00000000001ba8b0006382d6e00000000001ba958006386b6d00000000001ba9a800638896c00000000001baa5800638c76b00000000001baaa800638e56a00000000001bab2000639116900000000001bab8800639356800000000001baba800639416700000000001babe000639556600000000001bad5800639dd6500000000001bad8800639ef6400000000001bade00063a0d6300000000001ba0380063a396200000000001ba0780063a456100000000001ba2200063aa16000000000001ba4f00063b3d5f00000000001ba5800063b5b5e00000000001ba5d80063b6d5d00000000001ba7d80063bdd5c00000000001ba8a00063c095b00000000001ba9880063c395a00000000001baa900063c715900000000001bac580063cd55800000000001bac900063ce15700000000001bad600063d0d5600000000001bae980063d515500000000001bafb80063d8f5400000000001bb0480063daf5300000000001bb0c00063dc75200000000001bb1100063dd95100000000001bb4780063e955000000000001bb4d00063ea74f00000000001bb5080063eb34e00000000001bb5600063ec54d00000000001bb7100063f234c00000000001bb7d80063f4f4b00000000001bb8300063f614a00000000001bb8680063f6f4900000000001bb9c80063fb94800000000001bbb4000640094700000000001bbc28006403b4600000000001bbc9800640554500000000001bbd2800640754400000000001bbd48006407b4300000000001bbf3000640e54200000000001bbf8800640f74100000000001bc05800641234000000000001bc0b000641353f00000000001bc0e800641433e00000000001bc240006418d3d00000000001bc39800641eb3c00000000001bc478006423d3b00000000001bc54800642873a00000000001bc580006429b3900000000001bc65000642e53800000000001bc6a800643053700000000001bc6d800643193600000000001bc7e000643773500000000001bc88800643b53400000000001bc99000644133300000000001bc9c000644273200000000001bcab8006447f3100000000001bcb6000644bd3000000000001bcbf000644ef2f00000000001bcc2000645032e00000000001bcc68006451b2d00000000001bcd2800645612c00000000001bcda0006458d2b00000000001bcdc800645992a00000000001bcec800645f92900000000001bcf00006460b2800000000001bcfb0006464b2700000000001bd00000646692600000000001bd0d800646b52500000000001bd0e800646bb2400000000001bd14000646db2300000000001bd1f0006471b2200000000001bd21000647272100000000001bd28800647532000000000001bd31800647851f00000000001bd41800647e51e00000000001bd4f000648311d00000000001bd52000648431c00000000001bd60800648971b00000000001bd71000648f51a00000000001bd76800649151900000000001bd7a8006492f1800000000001bd7e000649411700000000001bd81000649551600000000001bd86800649751500000000001bd8e800649a11400000000001bd97000649d31300000000001bda780064a331200000000001bdc200064acb1100000000001bdc300064ad11000000000001bdcd00064b0b0f00000000001bdd600064b3d0e00000000001bde300064b8b0d00000000001bde400064b910c00000000001bde980064bb10b00000000001be2880064d1d0a00000000001be2b80064d2f0900000000001be3380064d5d0800000000001be3580064d690700000000001be3900064d7d0600000000001be4080064da90500000000001be5100064e090400000000001be6780064e890300000000001be7580064edd0200000000001be7e80064f0f0100000000001be8880064f490000000000001be9700064f9cff00000000001be9a80064fb0fe00000000001bea780064ffcfd00000000001beaa0006500afc00000000001bead0006501cfb00000000001beb50006504afa00000000001beba8006506af900000000001bec100065090f800000000001becb000650caf700000000001bed2000650f0f600000000001bed68006510af500000000001bedd00065130f400000000001bee280065152f300000000001beed80065192f200000000001befd000651ecf100000000001bf088006522cf000000000001bf0b80065240ef00000000001bf1100065260ee00000000001bf1480065274ed00000000001bf1e800652aeec00000000001bf22000652c0eb00000000001bf3080065314ea00000000001bf3600065334e900000000001bf3a8006534ee800000000001bf400006536ee700000000001bf4700065396e600000000001bf8680065506e500000000001bf9180065548e400000000001bf950006555ce300000000001bf9f00065596e200000000001bfa6000655bce100000000001bfa8000655cae000000000001bfab800655dcdf00000000001bfb0000655f6de00000000001bfd5000656cedd00000000001bfd7000656dadc00000000001bfe80006573cdb00000000001bfeb80065750da00000000001bfef00065762d900000000001bff38006577cd800000000001c004000657ded700000000001c00b00065806d600000000001c01500065840d500000000001c02180065888d400000000001c029800658b6d300000000001c02b800658c2d200000000001c02c800658cad100000000001c02f000658d6d000000000001c03700065904cf00000000001c03c80065924ce00000000001c04b0006597acd00000000001c04e8006598ecc00000000001c054000659aecb00000000001c05c000659dcca00000000001c06d00065a3ec900000000001c07080065a52c800000000001c09280065b16c700000000001c09c80065b50c600000000001c0a200065b72c500000000001c0a580065b86c400000000001c0a900065b9ac300000000001c0b300065bd4c200000000001c0b480065bdac100000000001c0c580065c3ec000000000001c0c7800642acbf00000000001c0d5000642fabe00000000001c0d88006430cbd00000000001c0e08006433abc00000000001c102800643fabb00000000001c10c0006442eba00000000001c1138006445cb900000000001c1198006447cb800000000001c11a80064482b700000000001c120000644a2b600000000001c128000644ceb500000000001c13180064502b400000000001c13980064530b300000000001c15f00064604b200000000001c16100064612b100000000001c17000064666b000000000001c17a800646a0af00000000001c180000646c0ae00000000001c18f00064714ad00000000001c19480064734ac00000000001c19800064748ab00000000001c19c80064762aa00000000001c1a000064776a900000000001c1b4800647eaa800000000001c1c280064838a700000000001c1d380064898a600000000001c1dd000648cca500000000001c1e5000648faa400000000001c1f280064948a300000000001c1f880064968a200000000001c1f98006496ea100000000001c1ff00064990a000000000001c207000649bc9f00000000001c21b00064a2c9e00000000001c21c00064a329d00000000001c22c00064a8c9c00000000001c22d00064a949b00000000001c23d80064aee9a00000000001c24100064b029900000000001c24400064b169800000000001c24c80064b449700000000001c26000064bb29600000000001c26100064bb89500000000001c27280064c1a9400000000001c27480064c289300000000001c27c80064c569200000000001c28380064c7c9100000000001c28600064c8a9000000000001c28e00064cb88f00000000001c2a300064d2e8e00000000001c2a500064d3a8d00000000001c2ac00064d628c00000000001c2b400064d908b00000000001c2ba00064db08a00000000001c2bd80064dc48900000000001c2c580064df28800000000001c2c900064e068700000000001c2d700064e548600000000001c2da80064e688500000000001c2ea80064ec48400000000001c2ee00064ed68300000000001c2f180064eea8200000000001c2fc00064f268100000000001c30b00064f7a8000000000001c30d80064f887f00000000001c31480064fb07e00000000001c31c80064fde7d00000000001c32000064ff27c00000000001c326000650127b00000000001c32a8006502c7a00000000001c334000650627900000000001c337800650747800000000001c351000651067700000000001c353000651127600000000001c356800651267500000000001c3660006517c7400000000001c370800651b87300000000001c37d000652007200000000001c3858006522e7100000000001c3878006523c7000000000001c389000652426f00000000001c39c800652b26e00000000001c3a5000652e06d00000000001c3aa800653026c00000000001c3ae000653166b00000000001c3ba000653586a00000000001c3bd8006536c6900000000001c3bf800653786800000000001c3c30006538c6700000000001c3d1000653dc6600000000001c3df8006542c6500000000001c3eb0006546e6400000000001c3ee800654826300000000001c3f2000654966200000000001c3f4800654a26100000000001c42c800655e26000000000001c431800655fc5f00000000001c43e800656465e00000000001c446800656745d00000000001c449000656805c00000000001c44a000656885b00000000001c454800656c45a00000000001c45a800656e45900000000001c4618006570c5800000000001c466800657285700000000001c4780006578c5600000000001c47e000657ac5500000000001c485000657d45400000000001c48f800658105300000000001c493000658245200000000001c49b800658545100000000001c4a88006589c5000000000001c4b0800658cc4f00000000001c4b4000658e04e00000000001c4c6000659444d00000000001c4d0800659804c00000000001c4d6800659a24b00000000001c4d7800659a84a00000000001c4e6000659f84900000000001c4fb00065a704800000000001c50100065a924700000000001c51780065b124600000000001c51d80065b344500000000001c53080065b9e4400000000001c53680065bc04300000000001c54100065bfc4200000000001c54480065c104100000000001c55300065c624000000000001c56280065cb83f00000000001c56800065cda3e00000000001c56c00065cee3d00000000001c57400065d1e3c00000000001c57780065d323b00000000001c58600065d823a00000000001c59a00065df63900000000001c5a180065e1e3800000000001c5a980065e4e3700000000001c5ad80065e623600000000001c5be00065ec03500000000001c5bf00065ec63400000000001c5c180065ed43300000000001c5d380065f3a3200000000001c5dc00065f683100000000001c5df80065f7e3000000000001c5ee00065fce2f00000000001c5f500065ff62e00000000001c6118006609a2d00000000001c61b800660d02c00000000001c61f000660e42b00000000001c623800660fe2a00000000001c627000661142900000000001c62b000661282800000000001c62d000661362700000000001c63b800661862600000000001c661000662582500000000001c6670006627a2400000000001c66f000662aa2300000000001c679000662e02200000000001c681800663102100000000001c6a5800663dc2000000000001c6b40006642e1f00000000001c6bd800664661e00000000001c6c6000664941d00000000001c6d8000664fc1c00000000001c6de0006651e1b00000000001c6e1800665321a00000000001c6f18006658a1900000000001c703800665f21800000000001c709800666141700000000001c718000666661600000000001c72e000666e01500000000001c732800666fc1400000000001c7388006671e1300000000001c745000667621200000000001c74c0006678c1100000000001c74e8006679a1000000000001c75d000667ec0f00000000001c781800668ba0e00000000001c782800668c20d00000000001c785000668ce0c00000000001c791800669140b00000000001c7a0000669660a00000000001c7a98006699e0900000000001c7b6000669e20800000000001c7c480066a340700000000001c7ce00066a6c0600000000001c7d200066a800500000000001c7d680066a9c0400000000001c7e900066b040300000000001c7ff00066b800200000000001c80180066b8e0100000000001c80280066b9400
def c283_3989 : ℕ := 0x720b488a00015d3000050c86e00000000000151000002f346e720b488a00015dc800050ec6d00000000000151680002f446d720b488a00015fa000051566c00000000000152900002f726c720b488a00016040000517a6b00000000000152f80002f826b720b488a00016470000526c6a00000000000155a80002fec6a720b488a0001651800052906900000000000156100002ffe69720b488a000167080005300680000000000015750000302e68720b488a00016858000534c670000000000015828000305067720b488a00016938000537e6600000000000158b8000306666720b488a00016a5000053be650000000000015968000308265720b488a00016ba8000540c640000000000015a4800030a464720b488a00016d400005468630000000000015b4800030cc63720b488a00016df00005490620000000000015bb800030de62720b488a000167d8000509e610000000000015dc8000313061720b488a0001688000050c4600000000000015e40000314260720b488a0001693000050ea5f0000000000015eb000031545f720b488a00016a18000511c5e0000000000015f48000316c5e720b488a00016b80000516a5d000000000001603800031905d720b488a00016ca800051aa5c00000000000160f800031ae5c720b488a00016ec800052205b000000000001626000031e65b720b488a0001713000052a45a00000000000163f800032245a720b488a000173200005310590000000000016540000325859720b488a000174d8000536e580000000000016668000328458720b488a0001759800053985700000000000166e0000329857720b488a000176d800053de5600000000000167b800032b856720b488a00017798000540655000000000001683800032cc55720b488a00017960000546a54000000000001696000032fc54720be08a00016ff000054865300000000000169b8000330853720be08a0001703000054945200000000000169e8000331052720be08a0001717000054dc510000000000016ac0000333251720be08a000173300005540500000000000016bf8000336250720be08a000173f8000556c4f0000000000016c7800033764f720be08a00017478000558a4e0000000000016cd000033844e720be08a0001764800055f04d0000000000016e1000033b44d4d09008c0001779000058c84c720be08a0001779000053ae4c0000000000016ef000033d84c4d09008c0001785800058f84b720be08a0001785800053d84b0000000000016f8000033ee4b4d09008c00017a3800059664a720be08a00017a38000543e4a00000000000170c000034204a4d09008c00017bd000059c649720be08a00017bd000054964900000000000171d8000344c494d09008c000184180005bb248720be08a0001841800056604800000000000177880003136484d09008c000184a80005bd447720be08a000184a8000567e4700000000000177e80003142474d09008c000186b00005c4c46720be08a000186b000056ee4600000000000179480003172464d09008c00017cc80005c8045720c788a00018790000571c4500000000000179e00003188454d09008c00017d580005ca244720c788a00018820000573e440000000000017a480003196444d09008c00017da00005cb443720c788a00018870000574e430000000000017a80000319c434d09008c00017e300005cd842720c788a00018900000576e420000000000017ae000031aa424d09008c000181a00005dac41720c788a00018c900005832410000000000017d5000031fe414d09008c000185700005e9640720c788a00019088000590a400000000000018008000325c404d09008c000186080005eba3f720c788a00019128000592c3f0000000000018070000326c3f720d108a0001921000059603e000000000001811800032823e720d108a000195380005a0c3d000000000001834000032cc3d720d108a000199100005ae03c00000000000185e000033283c720d108a00019a080005b163b000000000001868800033403b720d108a00019bb00005b703a00000000000187a800033663a720d108a00019ca80005ba8390000000000018858000337e39720d108a00019e000005bf0380000000000018940000339e38720da88a000193680005c283700000000000189f000033b637720da88a000194100005c4e360000000000018a6800033c636720da88a000194680005c60350000000000018aa000033ce35720da88a00019a080005da2340000000000018ea8000345a34720da88a00019b100005ddc330000000000018f60000347233720da88a00019d780005e6632000000000001911000034ae32720da88a0001a0400005f0431000000000001931000034f231720da88a000197480005fba300000000000019550000354230720da88a000197a00005fd02f0000000000019590000354a2f720da88a00019c8800060f22e000000000001993000035c82e720da88a00019ce800061082d000000000001997000035d22d720da88a00019d9800061322c00000000000199f800035e42c720da88a00019eb000061722b0000000000019ac800036002b720da88a0001a14000062082a0000000000019ca800036402a664c567a000196780006276290000000000019e00000367029664c567a00019a10000635428000000000001a0c000036d028664c567a00019b28000639827000000000001a19800036ec27664c567a00019d00000640826000000000001a300000371e26664c567a0001a188000651e25000000000001a678000379625664c567a0001a43800065c424000000000001a88800037de24664c567a0001a690000665423000000000001aa50000381c23580a8e7a000231c00007f0022000000000001adf8000389c22580a8e7a000234900007fa021000000000001af8800038d221580a8e7a00023648000800220000000000001b07800038f220580a8e7a0002389800080841f000000000001b1c0000391e1f580a8e7a00023b80000812a1e000000000001b35800039561e580a8e7a00023c18000814c1d000000000001b3b000039621d580a8e7a00023f0800081f41c000000000001b548000399a1c580a1c7a0002725000072621b000000000001ba480003a481b580a1c7a0002750000072d81a000000000001bba80003a761a580a1c7a00027710000733219000000000001bcb00003a9a19580a1c7a00027a7800073c818000000000001be680003ad818580a1c7a00027f5800074a017000000000001c0e00003b2c17580a1c7a0002817000074fc16000000000001c1f80003b5216580a1c7a00028500000759a15000000000001c3c00003b90155809aa7a0002a768000a28414000000000001c6500003bea145809aa7a0002ab48000a36e13000000000001c8300003c2a135809aa7a0002b860000a76a12000000000001c9000003d44125809aa7a0002bdc8000a93011000000000001cd880003dc0115809aa7a0002be60000a96410000000000001ce080003dce105809aa7a0002bf98000a9ca0f000000000001cf100003dec0f5809aa7a0002c3f0000ab360e720da88a000175300005b580e000000000001d2b00003e500e70fb007a0002c5d00009c300d604b32900001e3e8000731c0d720da88a00016e9000057ba0d000000000001d4400003e7c0d70fb007a0002c7100009c8e0c604b32900001e500000735e0c720da88a00016f5000057e80c000000000001d5500003e980c70fb007a0002c7b80009cbe0b604b32900001e59000073800b720da88a00016fb800058000b000000000001d5d80003ea80b70fb007a0002d0c80009f6a0a604b32900001ed78000755c0a720da88a0001755000059520a000000000001dd700003f7a0a70fb007a0002d2c0000a00009604b32900001ef3000075c409720da88a00017688000599c09000000000001df180003fa80970fb007a0002d778000a16208604b32900001f34800076ba08720da88a000179680005a4c08000000000001e30800040140870fb007a0002d980000a1fc07604b32900001f510000772607720da88a00017ab00005a9807000000000001e4c0000404407781be47a0002df080007a5a06604ac8900001f9e8000742806603b8694000175d80005b6606000000000001e96800040c406781be47a0002e1d80007af005604ac8900001fc5800074b605603b8694000177880005bce05000000000001ebc0000410605781be47a0002e9c80007c9a04604ac89000020340000764604603b869400017c480005cf604000000000001f13000041be04781be47a0002ecb80007d3603604ac890000205d800076da03603b869400017e080005d6403000000000001f328000420203781be47a0002f1380007e2802604ac890000209c000077bc02603b8694000180b80005e0a02000000000001f628000426a02781be47a0002f2b80007e7801604ac89000020b10000780801603b8694000181a00005e4201000000000001f728000428c01781be47a0002f1700007f9800604ac89000020fc0000791600603b8694000184d80005f0a00000000000001fab8000430800
def c293_3583 : ℕ := 0xd090000289885000000000000d0b800028a484000000000000d0e800028b083000000000000d11800028c282000000000000d17000028da81000000000000d1b800028f080000000000000d23000029167f000000000000d2c000029407e000000000000d33800027407d000000000000d39800027247c000000000000d3c800027187b000000000000d41000027047a000000000000d43800026f879000000000000d4a800026dc78000000000000d4c000026d477000000000000d4d000026d076000000000000d52000026bc75000000000000d58800026a074000000000000d5b8000269473000000000000d5d0000268c72000000000000d640000267071000000000000d690000265c70000000000000d6c000026506f000000000000d72800026346e000000000000d788000261c6d000000000000d97800025a46c000000000000d998000259c6b000000000000da1000025806a000000000000da40000258269000000000000da60000258a68000000000000da70000258e67000000000000da98000259666000000000000db6000025c665000000000000dc4800025fc64000000000000dc68000260463000000000000dca0000261262000000000000dd58000263c61000000000000de30000267060000000000000de6800024845f000000000000dec800024705e000000000000df0000024645d000000000000df4800024545c000000000000df8000024485b000000000000dfa800024405a000000000000dfb8000243c59000000000000e10000023f858000000000000e14000023ec57000000000000e1c800023d056000000000000e26800023b055000000000000e320000238c54000000000000e330000238853000000000000e458000235052000000000000e468000234c51000000000000e490000234450000000000000e4d000023384f000000000000e56800023204e000000000000e5d000023344d000000000000e6a8000235c4c000000000000e6f0000236a4b000000000000e760000237e4a000000000000e86800023b049000000000000e90800023ce48000000000000e99000023e847000000000000eaa8000241c46000000000000eb20000221845000000000000eb68000220c44000000000000ebc800021fc43000000000000ec4000021e842000000000000ec5800021e441000000000000ecd000021d440000000000000ee4800022123f000000000000eeb000022223e000000000000eef8000222e3d000000000000ef7800022423c000000000000f03000022603b000000000000f080000226e3a000000000000f100000228239000000000000f1b800022a238000000000000f24000022b837000000000000f480000231636000000000000ee10000233e35654bd8840000f6080003b8e34000000000000ee38000234434654bd8840000f6600003ba433000000000000ee90000234c33654bd8840000ff700003bee32000000000000efb8000236e32654bd8840000fff80003c0e31000000000000f038000237c31654bd884000100580003c2430000000000000f090000238630654bd884000100880003c2e2f000000000000f0b8000238a2f654bd884000103200003cc62e000000000000f31800023ce2e654bd884000103b00003ce82d000000000000f3a000023de2d654bd884000105080003d362c000000000000f4d800024002c654bd884000105a00003d582b000000000000f56000024102b654bd8840000ff000003db42a000000000000f6d000024382a654bd8840000ffc00003de229000000000000f788000244e29654bd884000101e00003e6428000000000000f990000248628654bd884000102a80003e9427000000000000fa50000249c27654bd884000103d00003edc26000000000000fb7000024bc26654bd884000104380003ef425000000000000fbd000024c625654bd884000105a00003f4a24000000000000fd2800024ee24654bd884000107e00003fd423000000000000ff50000252a23654bd884000109f0000405422000000000001015000025642200000000000101b8000256e21000000000001032000025982000000000000103c000025a81f000000000001042800025b41e000000000001046000025ba1d000000000001057000025d81c00000000000106c0000260e1b00000000000108a800026601a0000000000010968000267e1900000000000109e00002692180000000000010af000026be170000000000010bb800026e0160000000000010d500002722150000000000010dd00002736140000000000010e200002744130000000000010f4800027741200000000000110180002796110000000000011048000279c1000000000000112a800028000f000000000001132800028160e00000000000113b0000282c0d0000000000011468000284a0c0000000000011548000286e0b0000000000011660000289c0a000000000001183000028e80900000000000119e0000292e080000000000011b68000296e070000000000011c000002988060000000000011d6000029c0050000000000011df800029da040000000000011e6000029ea030000000000011f00000261c020000000000012068000264e010000000000012178000267400
def c277_4003 : ℕ := 0x2fd50000bb2635000000000002b388000626c35000000000002fe30000bb6634000000000002b4700006288340000000000030d70000bfd233000000000002c4900006484330000000000031038000c0a032000000000002c78000064e03200000000000316d0000c28a31000000000002ce7800065bc310000000000031e88000c4c630000000000002d6a000066be300000000000032778000bd222f000000000002e01800067e62f0000000000032880000bd6a2e000000000002e12800068082e0000000000032f78000c15e2d000000000002f07800069ea2d00000000000330b0000c1a82c000000000002f1980006a0e2c0000000000033328000c23e2b000000000002f3d80006a562b00000000000336e8000c3202a000000000002f7480006ac22a0000000000033fd0000c53829000000000002ff680006bc0290000000000034650000c6be2800000000000305500006c7c2800000000000353b0000c9e22700000000000311780006dfa2700000000000357c8000cada2600000000000315380006e70260000000000035eb80006f36250000000000036e900007124240000000000037788000724e230000000000037f680007354224b38ca9a00036638000c488210000000000038fb00007572214b38ca9a00036de8000c63c2000000000000396b8000765c204b38ca9a00037290000c7461f0000000000039b0000076ea1f4b38ca9a000378e0000c8ae1e000000000003a0d000077ac1e4b38ca9a000380f0000ca781d000000000003a83000078a01d4b38ca9a00038290000cad41c000000000003a9a800078d21c4b38ca9a00038ac8000ccaa1b000000000003b13800079ce1b4397bc820004c28000116a21a000000000003c8e0000efa61a0000000000038a980007ce01a4397bc820004cc2800118d219000000000003cf70000f17e1900000000000391880007dba194397bc820004d3780011a7c18000000000003d470000f2e61800000000000396d00007e60184397bc820004dff00011d4e170000000000039fc80007f7c174397bc820004f1d0001215c16000000000003aca80008110164397bc820004f9a8001232215000000000003b24800081c215000000000003f30800082f01400000000000401b800084a2130000000000040c8000085e01200000000000400f80008b701100000000000415d00008e001000000000000418300008e4c0f0000000000041cf80008ee20e0000000000042e1800090fe0d00000000000435a000091ea0c0000000000043ab8000928a0b720c788a00032258000c16c0a0000000000043d4800092dc0a720c788a00033ce8000c7ca0900000000000462a8000977409720c788a000342e0000c938080000000000046b08000987c08720c788a00035130000cca6070000000000047f280009af607720be08a00035778000ce280600000000000488000009c0c06720be08a000368d0000b6b605000000000004a0600009d1405720be08a000371c8000b88a04000000000004ad000009e9a04654bd8840005f5f800158e603720b488a0003ac90000bfda03000000000004d140000a30003654bd884000607500015ccc02720b488a0003b6c8000c1e002000000000004df08000a4ac02654bd8840006223000162d201720b488a0003c690000c50201000000000004f460000a74001654bd88400062b6000164e000720b488a0003cbf8000c61400000000000004fba8000a82400
def c257_65647 : ℕ := 0x7d1f78ec21f826c8857dcd6017d1f78ec215f73588518006017d1f64ec2146001883e6998017d1f64ec20f9a660811dfec017d1f4eec20477fb080b831e017d1f4eec202e0c78805264e017d1f4eec201499387f20fe0017bcf4eec1fc83f807ebb31001412814ea1930325864858ba0165fc5af6179181a05ca755c0168ccf8e614d20388532a6f20168ccf8e614ca9bc8523d77e0168ccdae6148f5df8521fd900168ccdae61487f64051a95d60168ccdae6146a57585132e1c0168ccbae6144cb870511542c0168ccbae6144550b0509ec7201000000001263fa7048f4676017c7f1b08123ef3c848b929a010000000011821ec04586e3c0146a8aee41133e72044cdc28014898aee4113370a044cbe8a014a28bce41132fa2844c834c014a28d4e411320d3044c480e014a28ece41131203844bef32014a2906e4112fbcc844bb3f4014a291ee4112ecfd044b78b6014a292ae4112de2d844b3d780165fcacf6112517a8449284c0165fc9cf61124a1304490aac0167ccbae611242ab0448ed0e0168ccbae61123b438448cf6e0168ccdae611233db8448b1d00165fc5af611242ab0448a3000165fc8cf611228c0044894320168ccf8e61122c74044885620165fc9cf6112250c8448856201000000001119859844580120165fc5af611005e4043ffbcc0165fcacf610ffef3043ff3dc010000000010f6153043d42a601656c5af61a925ea06a08e660065fc6af61a82399869c85240065fc7af61a7214906987be20065fc8cf61a61ef8869472a20065fc8cf61a51ca8868856dc0068ccf8e614cd22a852c38760068ccf8e614b0e1d852323a20068ccdae6148c8e8852221520068ccdae61488854851d15c00068ccdae6147457005180a2e0068ccdae6146028b8512fe9c0068ccbae6144bfa70511fc4a0068ccbae61447f12850ef55a0067ccbae6143bd568509e9c800000000001433c2e0504de360079cec50814178218504de36007c7ee108141378d84fccbb2000000000013214d704c4cb42004a292ae412c57ad84b11e22004a2936e412c478884b0fdd60065fcacf612b9e0384ae57c40065fc9cf612b95f104ae377a0065fc8cf612b8dde84ae17300065fc5af612b85cc04adb6520065fc7af612b6d9484ad96080065fc9cf612b658204ad75be000000000012a6f4d04a8aac00065fc5af61288e6c04a20e720000000000127c8a6849ed9f400
def m97_25943 : ℕ := 0x32c656ca994b2864ec9992b24646c8990b2063ec798eb1c636c698cb1862ec598ab14626c4988b1061ec3986b0c616c2984b0860ec1982b04606c0980b005febf97eafc5f6be97caf85eebd97aaf45e6bc978af05debb976aec5d6ba974ae85ceb9972ae45c6b8970ae05beb796eadc5b6b696cad85aeb596aad45a6b4968ad059eb3966acc596b2964ac858eb1962ac4586b0960ac057eaf95eabc576ae95cab856eadd5bab756eadd5bab756eadd5bab756cad55a2b3564ac5582af55cab5562ab554aa5542a754ca95522a3544a855029f53ca754e29b534a654c29752ca554a293524a454828f51ca354628b514a254428750ca1542283504a054027f4fc9f53e27b4f49e53c2774ec9d53a2734e49c53826f4dc9b53626b4d49a5342674cc995322634c49853025f4bc9752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f47c8f51e23b4748e51c23746c8d51a2334648c51822f45c8b51622b4548a51422744c895122234448851021f43c8750e21b4348650c21742c8550a2134248450820f41c8350620b4148250420740c81502203404805001ff3fc7f4fe1fb3f47e4fc1f73ec7d4fa1f33e47c4f81ef3dc7b4f61eb3d47a4f41e73cc794f21e33c4784f01df3bc774ee1db3b4764ec1d73ac754ea1d33a4744e81cf39c734e61cb394724e41c6388708e01be3786e8dc1b63686c8d81ae3586a8d41a6346680ce99a32e650c898e316620c29822fe5f0bc9762e65c0b696a2ce590b095e2b6560aa150298520a21402784e09a1302584a0921202384608a110218420821001f83e07a0f01d83a0720e01b83606a0d0198320620c017a2e85b8b41622b8558a814a2884f89c1322584989011a228438841021f83d8780ea1c83786c0d2198318600ba1682b8540a21382584808a1081f83c0720d81983005a0a8138240420780d81802a0480780c01201801800
def c317_1493 : ℕ := 0x4967167800026e580008652110000000000019ee80003784114967167800028e600008e4a10000000000001b4400003a6c10501856780002a0000008f560f4ee95e7e0001d2700006a940f000000000001c0000003c060f501856780002aef800092f80e4ee95e7e0001de080006d360e000000000001c9f80003d600e501996780002ab6800095d40d4ee95e7e0001e7280006f480d000000000001d1d00003e720d501996780002b48000097cc0c4ee95e7e0001ed7800070b40c000000000001d7400003f2e0c501996780002b920000a7200b4ee95e7e0001e26000071700b000000000001da000003f8e0b000000000001e87000041860a000000000001fe900004486094ee8e27e00018c080005f080800000000000205500004572084ee8e27e00019db00006340070000000000021af80004670074ee8e27e0001b320000664e060000000000022aa00004880064ee8e27e0001bd8800068bc0500000000000237200004a26054af8e27e0001cdd00006cb0040000000000023fd00004b4a044af8e27e0001d9700006f68030000000000024d700004d1603781e1e7a00031918000bc100200000000000280e800053de0272dddc7c000352f0000ceec015f4ace7c00038178000c34a01603a0494000298d80008ef2014398208200022480000863801000000000002ce680005e140172dddc7c00037010000d5fc005f4ace7c0003a040000c9f000603a04940002af4000093b60043982082000236c00008aac00000000000002e540000611600
def m257_123503 : ℕ := 0x612c1d82b03602bfd7eafb5f2bdd7aaf35e2bbd76aeb5d2b9d72ae35c2b7d6eadb5b2b5d6aad35a2b3d66aca58db0b5fabbd71ad95a2b2560ab9562aa550a99522a2540a794e29a530a594a292520a394628a510a19422825009f93e27a4f09d93a2724e09b93626a4d0999322624c09792e25a4b09592a2524a09392624a490919222424808f91e23a4708d91a2324608b91622a450899122224408790e21a4308590a2124208390620a410819022024007f8fe1fa3f07d8fa1f23e07b8f61ea3d0798f21e23c0778ee1da3b0758ea1d23a0738e61ca390718e21c23806f8de1ba3706d8da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618c21823005f8be17a2f05d8ba1722e05b8b616a2d0598b21622c0578ae15a2b0558aa1522a0538a614a290518a21422804f89e13a2704d89a1322604b89612a250498921222404788e11a2304588a1122204388610a210418821022003f87e0fa1f03d87a0f21e03b8760ea1d0398720e21c03786e0da1b03586a0d21a0338660ca190318620c21802f85e0ba1702d85a0b21602b8560aa150298520a21402784e09a1302584a0921202384608a110218420821001f83e07a0f01d83a0720e01b83606a0d0198320620c01782e05a0b01582a0520a01382604a090118220420800f81e03a0700d81a0320600b81602a050098120220400780e01a0300580a0120200380600a01001802002000
def c97_9227 : ℕ := 0x55899ad607685ef81d4a91c0055899ad60752a4701c45d320055899ad6071174c81b97fee0055896ad606e5ffb81b4114a0055896ad606d045281a934040055896ad606a4d0101a3c5620055896ad6068f158819e56be0055893cd606795af818e0ad60052896cba04c00fc012c9f1000561a16ba04b27c4012aeca00059aa50ba04abb28012787c00000000000075f22f0107497000558a82d603fe99d80fe60a200558a52d603f982880fd876a00558a24d603f61da80fcae32005589f6d603f2b8c80fc4196000000000004165bf80fbd4fa005589c8d603f106580fbd4fa005ddb02f003f106580fb685e0055899ad603ef53e80fb685e0055896ad603eda1780fa8f26005589c8d603ea3c980fa228a00558a24d603e88a280f9ec3c00558a52d603e7b0f00f9b5ee00558a82d603e6d7b80f97fa0005ddb3ef003eda1780f18b34000000000003bfcfa80efbd9c005ddb3ef003c62cd00eed6d00055896ad603b905e80edd4de00558a82d603b753780edb9b8005ddb3ef003bb5b400edac24005ddb3ef003b6b0900ed2b2a005ddb3ef003b4aca80ecd2ec005ddb3ef003b34bb00eca6cc004a281ae403b272780ec69b4005ddb3ef003b29b300ec58bc000000000003b162f00ebec2000
def c337_1187 : ℕ := 0x720be08a00016ee8000540e0e00000000000161b80002fee0e720be08a0001747000055500d000000000001667800030960d720be08a00017d1800057480c0000000000016df0000319e0c720d108a00017e50000574e0b000000000001787800033120b720d108a000187d000059720a00000000000180e8000343c0a720d108a00018e680005af20900000000000186c0000350a09720d108a000191d00005bb60800000000000189c80003574084cb6ac78000291f0000865807000000000001bac80003c38074cb6ac780002bcc80008efa06000000000001d4980003dc0065018c2780002dbc000091ae05000000000001e7d80004050055018c2780002f35000096cc04000000000001f788000426604000000000002087800044a6030000000000021478000463e020000000000025b980004fb2010000000000027560000531e00
def c337_1319 : ℕ := 0xcd700001cee16000000000000d0080001d4415000000000000d1c80001d8414000000000000d2f00001db213000000000000d4c00001df612000000000000db180001ee611000000000000e380000202410000000000000e5b800020780f000000000000e74000020b20e000000000000e80800020d00d000000000000e9a0000210c0c000000000000f3b8000228a0b000000000000f67000022f20a000000000000f940000235c09000000000000fd2000023f0080000000000010028000246207000000000001034000024d80600000000000105680002332050000000000010d400002448040000000000011348000251c0300000000000124c0000278602000000000001293000028220100000000000154480002e1400
def c349_2357 : ℕ := 0x59380001428130000000000005a0800013fc120000000000005a5800013ec110000000000005a9000013e0100000000000005ab800013d80f0000000000005c2000013900e0000000000005d3800013a00d0000000000005d6000013a80c0000000000005da000013b40b0000000000005df800013c60a0000000000005e7800013de090000000000005ee800013f4080000000000005f880001412070000000000005fd000014200600000000000060a000014480500000000000060e800014560400000000000061180001460030000000000006160000146c0200000000000061a8000147a0100000000000062a0000126c00
def c389_769 : ℕ := 0x4397bc8200031cc0000b41602603984940003a8d8000a0fc02724c96940002c398000a0fc02000000000002f69000077e8025669a2840005b8980015a9a01439816820004ce0000124d601603b869400044528000cfb2016039849400033690000c984010000000000039538000b2de01000000000002c338000aec001603b8694000590980011eec006039849400047bb0000ecd2000000000000043678000d216000000000000033e98000cd3800
def m317_2683 : ℕ := 0xc4188310620c4188310620c4188310620c4188310620c4188310620c21802f85e0ba1702d85a0b21602b8570ae1582a8540a61482885009e1382684c0961282484808e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def c269_5279 : ℕ := 0x57dac0da0bdb8fc02f3f1640057dac0da0bcfc5902ee0c4a00000000000ab4d0c82a169fe005259d6da093f399824f9f3e0057d9d6da093e7cf824f70160057da10da093dc05824f11c40057da4ada093c471024eb3720057da86da093acdc824e55200057dac0da0939548024dc7a60065fbb2f60919d4402465a8a000000000009182bd0245c438000000000009169b08245a3d000
def m397_1597 : ℕ := 0x4a0941282504a0941282504a0941282504a0941282504a0941282504a0941282504a0941282504a0941282504a0941282504a0941282504a0941282504a094128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def c367_853 : ℕ := 0x720da88a000a00200025580025b5ae6a40006bc40001aaba020000000000072d00001a88e020000000000065cd80017f5c02758dcea2000809c8001faee01447846a80007af98001e6e401000000000007f5c0001b9d00100000000000b7e880027d9600
def m283_3329 : ℕ := 0x2043e8790ea1c4368690ca1882f85c0b41602b0540a41402704c094120230440841001f03b0700d41902f0580a4130230400740d81902e0540981101e0380680c0160280480800e0180280400600800800
def c379_797 : ℕ := 0x603b8694000f49280039d380000000000000edf080039d38005219beaa000844b00020e560060398494000da09800205d2000000000000091100001e3c400
def tickets293_2063 : ℕ := 0x28001a4fe00c020001e02e006018001ee1e0000100020ca20100080029e9a060000002fbe200c000002fb12000
def tickets349_1129 : ℕ := 0x700001d1e0000680001d860000580001df200004800021260000080002c36000000000315a000
def m257_116849 : ℕ := 0x1081f83c0720d81983005a0a8138240420780d81802a0480780c01201801800
def tickets337_1087 : ℕ := 0x20000c36a014018000dea6026010001038e01800800123b2056
def m293_2207 : ℕ := 0x660c01682a04e0941182103c06c0b81302203c0680b01201801800
def tickets389_769 : ℕ := 0x10000724600c008000ac2a002000000ca22010
def tickets379_1033 : ℕ := 0x80000117a0000580001442000
def tickets349_977 : ℕ := 0x800125560200000017f26060
def tickets353_1009 : ℕ := 0x280003f6a000
def m263_9613 : ℕ := 0x1802203402800
def m353_967 : ℕ := 0xc01001401800
def m257_65579 : ℕ := 0x1b800
def m97_9239 : ℕ := 0x6408000

end Zed12.Roll

