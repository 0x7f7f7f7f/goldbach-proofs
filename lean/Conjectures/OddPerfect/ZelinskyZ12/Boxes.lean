import Conjectures.OddPerfect.ZelinskyZ12.Bounds
import Conjectures.OddPerfect.ZelinskyZ12.Indices

-- SPDX-License-Identifier: Apache-2.0

section
namespace Zed12.Axes

def lead (a b r : ℕ) := C5 a b r - A5 a b r

/-- As the fifth prime increases, (C+d)/(C-A) decreases. -/
theorem cross {a b i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j)
    (hg : 0 < lead a b i) (d : ℕ) :
    lead a b i ≤ lead a b j ∧
      lead a b i * (C5 a b j+d) ≤ lead a b j * (C5 a b i+d) := by
  let L := A4 a b
  let U := C4 a b
  have hp : L*i < U*(i-1) := Nat.lt_of_sub_pos hg
  have hL : L < U := by
    by_contra! hn
    exact hp.not_ge (Nat.mul_le_mul hn (Nat.sub_le i 1))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hc : C5 a b (i+k) = C5 a b i + U*k := by
    change U*(i+k-1) = U*(i-1)+U*k
    rw [show i+k-1 = i-1+k by omega, Nat.left_distrib]
  have ha : A5 a b (i+k) = A5 a b i + L*k := Nat.left_distrib _ _ _
  have h₀ : C5 a b i = lead a b i + A5 a b i := (Nat.sub_add_cancel hp.le).symm
  have h₁ : lead a b (i+k) = lead a b i + (U-L)*k := by
    unfold lead at hg ⊢
    rw [hc, ha, Nat.sub_mul]
    have := Nat.mul_le_mul_right k hL.le
    omega
  rw [h₁,hc]
  refine ⟨Nat.le_add_right _ _,?_⟩
  have hu : lead a b i * U ≤ (U-L) * C5 a b i := by
    apply Nat.le_of_add_le_add_right (b := L*C5 a b i)
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (C5 a b i) hL.le
    rw [Nat.sub_add_cancel this,Nat.mul_comm U, h₀]
    have hh : L*C5 a b i ≤ A5 a b i * U := by
      change L*(U*(i-1)) ≤ L*i*U
      rw [Nat.mul_assoc, Nat.mul_comm i U]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    rw [h₀] at hh
    nlinarith only [hh]
  nlinarith only [Nat.mul_le_mul_right k hu,Nat.zero_le ((U-L)*k*d)]

def low (a b i j u : ℕ) :=
  higher (i+1) ((C5 a b j+u)/lead a b j)

def high (a b i v : ℕ) := (C5 a b i+v)/lead a b i

def bottom (a b i j v : ℕ) :=
  (A5 a b i * (C5 a b j+v)) / (lead a b j * v) + 1

def top (a b i j u : ℕ) :=
  (A5 a b j * (C5 a b i+u)) / (lead a b i * u) + 2

end Zed12.Axes

namespace Zed12.Frame
open Axes

variable {a b q y z w i j : ℕ} (h : Frame a b q y z w)
include h

theorem sloping (hi : 1 < i) (h₀ : 0 < lead a b i)
    (hl : i ≤ q) (hr : q ≤ j) :
    let d := gap (A5 a b q) (C5 a b q) y
    C5 a b j+d ≤ lead a b j*y ∧ lead a b i*y ≤ C5 a b i+d := by
  let d := gap (A5 a b q) (C5 a b q) y
  have he : C5 a b q + d = lead a b q*y := (Nat.add_comm _ _).trans h.gap_formula
  have hg : 0 < lead a b q := h.gpos
  have hx := (cross (hi.le.trans hl) hr hg d).2
  have hw := (cross hi.le hl h₀ d).2
  change C5 a b j+d ≤ lead a b j*y ∧ lead a b i*y ≤ C5 a b i+d
  rw [he, Nat.mul_left_comm (lead a b j)] at hx
  rw [he, Nat.mul_left_comm (lead a b i)] at hw
  exact ⟨Nat.le_of_mul_le_mul_left hx hg, Nat.le_of_mul_le_mul_left hw hg⟩

end Zed12.Frame
end

section
namespace Zed12.Axes

theorem under {A P K g d v y : ℕ} (hv : 0 < v) (hg : 0 < g)
    (hd : d ≤ v) (hy : K+d ≤ g*y) (ha : A ≤ P) :
    d * (A*(K+v)/(g*v)+1) ≤ P*y+d := by
  rw [Nat.mul_add,Nat.mul_one]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hg hv)
  calc
    _ = d*((g*v)*(A*(K+v)/(g*v))) := by ring
    _ ≤ d*(A*(K+v)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = A*(d*(K+v)) := by ring
    _ ≤ A*(v*(K+d)) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.mul_le_mul_right K hd])
    _ ≤ P*(v*(g*y)) := Nat.mul_le_mul ha (Nat.mul_le_mul_left _ hy)
    _ = g*v*(P*y) := by ring

theorem upper_cross {B P K g d u y : ℕ} (hu : 0 < u) (hg : 0 < g)
    (hd : u ≤ d) (hy : g*y ≤ K+d) (ha : P ≤ B) :
    P*y+d ≤ d * (B*(K+u)/(g*u)+2) := by
  rw [show B*(K+u)/(g*u)+2 = B*(K+u)/(g*u)+1+1 by omega, Nat.mul_add _ _ 1, Nat.mul_one]
  apply Nat.add_le_add_right
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hg hu)
  calc
    _ = P*(u*(g*y)) := by ring
    _ ≤ B*(u*(K+d)) := Nat.mul_le_mul ha (Nat.mul_le_mul_left _ hy)
    _ ≤ B*(d*(K+u)) := Nat.mul_le_mul_left _ (by nlinarith only [Nat.mul_le_mul_right K hd])
    _ = d*(B*(K+u)) := by ring
    _ ≤ d*((g*u)*(B*(K+u)/(g*u)+1)) :=
      Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (Nat.mul_pos hg hu)).le
    _ = g*u*(d*(B*(K+u)/(g*u)+1)) := by ring

end Zed12.Axes

namespace Zed12.Frame
open Axes

variable {a b q y z w i j u v : ℕ} (h : Frame a b q y z w)
include h

theorem sector (hi : 1 < i) (h₀ : 0 < lead a b i)
    (hl : i ≤ q) (hr : q ≤ j) (hu : 0 < u)
    (hx : u ≤ gap (A5 a b q) (C5 a b q) y)
    (ht : gap (A5 a b q) (C5 a b q) y ≤ v) :
    let d := gap (A5 a b q) (C5 a b q) y
    let T := C5 a b q*(y-1)
    let p := A5 a b i * low a b i j u
    let B := A5 a b j * high a b i v
    (1 < low a b i j u ∧ low a b i j u ≤ y ∧ y ≤ high a b i v) ∧
    (1 ≤ p ∧ p ≤ A5 a b q*y ∧ A5 a b q*y ≤ B) ∧
    d*bottom a b i j v ≤ T ∧ T ≤ d*top a b i j u := by
  obtain ⟨hs,hS⟩ := h.sloping hi h₀ hl hr
  have hg := lt_of_lt_of_le h₀ (cross hi.le (hl.trans hr) h₀ u).1
  have hL : 1 < low a b i j u ∧ low a b i j u ≤ y := by
    rw [low,higher_eq]
    have h₁ := h.sixth.grow
    refine ⟨lt_of_lt_of_le (by omega) (le_max_left _ _),max_le (by omega) ?_⟩
    exact (Nat.div_le_div_right ((Nat.add_le_add_left hx _).trans hs)).trans
      (Nat.mul_div_cancel_left y hg).le
  have hU : y ≤ high a b i v := by
    rw [high,Nat.le_div_iff_mul_le h₀,Nat.mul_comm]
    exact hS.trans (Nat.add_le_add_left ht _)
  have ha : A5 a b i ≤ A5 a b q := Nat.mul_le_mul_left _ hl
  have hb : A5 a b q ≤ A5 a b j := Nat.mul_le_mul_left _ hr
  have hp : 0 < A5 a b i := Nat.mul_pos (Nat.pos_of_mul_pos_right h.Apos) (by omega)
  refine ⟨⟨hL.1,hL.2,hU⟩,⟨Nat.mul_pos hp (lt_trans (by decide) hL.1),
    Nat.mul_le_mul ha hL.2, Nat.mul_le_mul hb hU⟩,?_⟩
  have he : C5 a b q*(y-1) = A5 a b q*y+gap (A5 a b q) (C5 a b q) y :=
    (Nat.add_sub_of_le h.below.le).symm
  rw [he]
  exact ⟨under (hu.trans_le (hx.trans ht)) hg ht hs ha,upper_cross hu h₀ hx hS hb⟩

end Zed12.Frame
end

section
namespace Zed12

def alpha (a b q y z : ℕ) := gap (A5 a b q) (C5 a b q) y * z - C5 a b q * (y-1)

namespace Alpha

def allowance (A C lo u v : ℕ) : ℕ :=
  let Y := (C+v)/(C-A)
  top u (C*Y) (A*Y) lo

theorem improve {d T P R z w u U B X lo : ℕ} (h : Sides d T P R z w)
    (hl : 0 < lo) (hr : lo ≤ R) (hu : 0 < u) (hd : u ≤ d)
    (ht : T ≤ U) (hp : P ≤ B) (hx : d*z-T ≤ X) :
    d*z-T ≤ Alpha.next u U B lo X := by
  apply (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hu hu) hl)).mpr
  rw [Nat.mul_comm]
  have hz := Nat.add_le_add ht hx
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hd hd) hr)).trans
    (h.scaled_high.le.trans (Nat.mul_le_mul (Nat.mul_le_mul hp ht) (Nat.mul_le_mul hz hz)))

end Alpha

namespace Frame

theorem allowance {a b q y z w lo u v : ℕ} (h : Frame a b q y z w)
    (hl : 0 < lo) (hr : lo ≤ rad8 a b q y z w) (hu : 0 < u)
    (hd : u ≤ gap (A5 a b q) (C5 a b q) y)
    (hv : gap (A5 a b q) (C5 a b q) y ≤ v) :
    alpha a b q y z ≤ Alpha.allowance (A5 a b q) (C5 a b q) lo u v := by
  have hy := (h.yRange hd hv).2.2
  have ht := Nat.mul_le_mul_left (C5 a b q) ((Nat.sub_le y 1).trans hy)
  have hp := Nat.mul_le_mul_left (A5 a b q) hy
  exact Alpha.improve h.sides hl hr hu hd ht hp
    (Alpha.improve h.sides hl hr hu hd ht hp (h.sides.alpha_small.le.trans ht))

theorem alpha_odd {a b q y z w : ℕ} (h : Frame a b q y z w) :
    Odd (alpha a b q y z) := by
  have he := h.pair.even
  have ho := h.pair.odd
  have hc := h.below
  have hx : Odd (gap (A5 a b q) (C5 a b q) y) := by
    unfold gap
    rw [Nat.odd_iff] at ho ⊢
    rw [Nat.even_iff] at he
    omega
  have hz := hx.mul h.pair.step.1.odd
  have hh := h.lastPair.gt
  unfold alpha
  rw [Nat.odd_iff] at hz ⊢
  rw [Nat.even_iff] at he
  omega

theorem d_divides {a b q y z w : ℕ} (h : Frame a b q y z w) :
    gap (A5 a b q) (C5 a b q) y ∣
    A5 a b q * C5 a b q + (C5 a b q-A5 a b q) * alpha a b q y z := by
  let A := A5 a b q
  let C := C5 a b q
  let d := gap A C y
  let T := C*(y-1)
  let g := C-A
  have he : g*T = C*(A+d) := h.Tidentity
  have hg : 0 < g := h.gpos
  have hs : T < d*z := h.lastPair.gt
  have hz : C < g*z := by
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    calc
      d*C ≤ C*(A+d) := by rw [Nat.mul_comm d]; exact Nat.mul_le_mul_left _ (by omega)
      _ = g*T := he.symm
      _ < g*(d*z) := Nat.mul_lt_mul_of_pos_left hs hg
      _ = d*(g*z) := Nat.mul_left_comm _ _ _
  refine ⟨g*z-C, ?_⟩
  change A*C+g*(d*z-T) = d*(g*z-C)
  have hh := Nat.mul_le_mul_left g hs.le
  have hh' := Nat.mul_le_mul_left d hz.le
  rw [Nat.mul_sub, Nat.mul_sub, he, Nat.mul_add, Nat.mul_comm C d, Nat.mul_comm C A,
    Nat.mul_left_comm g d]
  rw [he, Nat.mul_add, Nat.mul_comm C d, Nat.mul_comm C A, Nat.mul_left_comm g d] at hh
  omega

end Frame
end Zed12
end

section
namespace Zed12
open Axes

def radiusQ (B M : ℕ) :=
  Nat.mul (Nat.mul B (Nat.mul 2 M)) (Nat.mul (Nat.add B 1) M)

theorem Frame.size_bound {a b q y z w B M : ℕ} (h : Frame a b q y z w)
    (hp : A5 a b q*y ≤ B)
    (hm : C5 a b q*(y-1) ≤ gap (A5 a b q) (C5 a b q) y * M) :
    rad8 a b q y z w ≤ radiusQ B M := by
  let T := C5 a b q*(y-1)
  let d := gap (A5 a b q) (C5 a b q) y
  let P := A5 a b q*y
  have hd : 0 < d := h.lastPair.pd
  have hz := (h.sides.caps (m := 0) (by simp) hm).2
  have he : P*T-3*d = (d*z-T)*(d*w-T) := h.lastPair.eqn
  have ha : 0 < d*z-T := Nat.sub_pos_of_lt h.lastPair.gt
  have hb := Nat.le_mul_of_pos_left (d*w-T) ha
  have hw : w ≤ (B+1)*M := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*w ≤ T+P*T := by omega
      _ ≤ d*M+B*(d*M) := Nat.add_le_add hm (Nat.mul_le_mul hp hm)
      _ = d*((B+1)*M) := by ring
  exact Nat.mul_le_mul (Nat.mul_le_mul hp hz.le) hw

namespace Axes

/-- Simultaneous test for a range of fifth primes, a radical interval and
    an interval of positive gaps. -/
noncomputable def prism (n a b i j l r u v : ℕ) :=
  let L := low a b i j u
  let H := high a b i v
  let p := Nat.mul (A5 a b i) L
  let B := Nat.mul (A5 a b j) H
  let m := bottom a b i j v
  let M := top a b i j u
  Bool.or (Nat.ble (Nat.add H 1) L)
    (Bool.or (Nat.ble (Nat.add (radiusQ B M) 1) l)
      (Arc.close n a b l r i j L H p B m M))

def Shut (a b i j l r u v : ℕ) :=
  ∀ q, i ≤ q → q ≤ j → Closed a b q l r u v

theorem prism_spec {n a b i j l r u v : ℕ} (hi : 1 < i)
    (hg : 0 < lead a b i) (hu : 0 < u)
    (hc : prism n a b i j l r u v = true) : Shut a b i j l r u v := by
  intro q h₀ h₁ y z w h hl hr hx ht
  obtain ⟨hy,hp,hm,hM⟩ := h.sector hi hg h₀ h₁ hu hx ht
  unfold prism at hc
  simp only [Bool.or_eq_true,Nat.ble_eq] at hc
  rcases hc with hh|hh|hh
  · exact (hy.2.1.trans hy.2.2).not_gt hh
  · exact (hl.trans (h.size_bound hp.2.2 hM)).not_gt hh
  · exact h.arc hl hr ⟨hi,h₀,h₁⟩ hy hp hm hM hh

end Axes
end Zed12
end

section
namespace Zed12.Grid
noncomputable section

theorem prime_gcd6 {p : ℕ} (hp : p.Prime) (h : 64 < p) : p.gcd bulk6 = 1 :=
  inProduct (k := 6) hp h (by decide +kernel)

def primeScreen (p : ℕ) : Bool :=
  Bool.not (Nat.beq (Nat.gcd p (cond (Nat.ble p 1024) bulk6 bulk10)) 1)

theorem screen_false {p : ℕ} (hp : p.Prime) (h : 64 < p) : primeScreen p = false := by
  unfold primeScreen
  simp only [Bool.cond_eq_ite, Nat.ble_eq]
  split
  · rw [prime_gcd6 hp h]; rfl
  · rw [prime_gcd10 hp (by omega)]; rfl

def blocked (a b q : ℕ) :=
  Bool.or (primeScreen q)
    (Bool.or (Nat.beq (Nat.mod q 5) 1)
      (Bool.or (Nat.beq (Nat.mod q a) 1)
        (Bool.or (Nat.beq (Nat.mod q b) 1)
          (Nat.ble (Nat.mul 3 (C5 a b q)) (Nat.mul (Axes.lead a b q) (Nat.add q 1))))))

theorem unblocked {a b q y z w : ℕ} (h : Frame a b q y z w) (h₀ : 64 < q) :
    blocked a b q = false := by
  obtain ⟨ha,hb,hc⟩ := h.avoidsQ
  have hd : Axes.lead a b q * (q+1) < 3*C5 a b q :=
    (Nat.mul_le_mul_left _ h.sixth.grow).trans_lt h.sixth.hi
  refine Bool.eq_false_iff.mpr ?_
  intro he
  simp only [blocked,screen_false h.fifth.prime h₀,Bool.false_or,Bool.or_eq_true,Nat.beq_eq,Nat.ble_eq] at he
  exact he.elim ha (fun e => e.elim hb (fun f => f.elim hc hd.not_ge))

def skip (a b l r : ℕ) := every (fun j => blocked a b (Nat.add l j)) (Nat.sub r l)

theorem skip_spec {a b q y z w l r : ℕ} (h : Frame a b q y z w)
    (h₀ : 64 < q) (hl : l ≤ q) (hc : skip a b l r = true) : r ≤ q := by
  by_contra! hn
  unfold skip at hc
  have he := every_spec hc (show q-l < r-l by omega)
  change blocked a b (l+(q-l)) = true at he
  rw [Nat.add_sub_of_le hl,unblocked h h₀] at he
  contradiction

/-- Enumerated fifth primes with checked intervening intervals.
    Both endpoints of the index range are included. -/
def check (a b : ℕ) (f : ℕ → ℕ) (n x t : ℕ) :=
  Bool.and (skip a b x (f 0))
    (Bool.and (skip a b (Nat.add (f n) 1) t)
      (every (fun i =>
        Bool.and (Nat.ble (f i) (f (Nat.add i 1)))
          (skip a b (Nat.add (f i) 1) (f (Nat.add i 1)))) n))

def Sorted (f : ℕ → ℕ) (n : ℕ) : Prop := ∀ i j, i ≤ j → j ≤ n → f i ≤ f j

theorem sorted_of_check {a b n x t : ℕ} {f : ℕ → ℕ} (hc : check a b f n x t = true) :
    Sorted f n := by
  intro i j hij hj
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have he := every_spec hc.2.2 (show j < n by omega)
    rw [Bool.and_eq_true] at he
    exact (ih (by omega)).trans (Nat.ble_eq.mp he.1)

theorem locate {a b q y z w n x t : ℕ} {f : ℕ → ℕ} (h : Frame a b q y z w)
    (hx : 64 < x) (hl : x ≤ q) (hr : q < t) (hc : check a b f n x t = true) :
    ∃ i ≤ n, q = f i := by
  have h₀ := hx.trans_le hl
  rw [check,Bool.and_eq_true,Bool.and_eq_true] at hc
  suffices hh : ∀ k ≤ n, f k ≤ q ∨ ∃ i ≤ k, q = f i by
    rcases hh n le_rfl with he | he
    · rcases lt_or_eq_of_le he with he'|he'
      · exact False.elim (hr.not_ge (skip_spec h h₀ he' hc.2.1))
      · exact ⟨n,le_rfl,he'.symm⟩
    · exact he
  intro k hk
  induction k with
  | zero => exact Or.inl (skip_spec h h₀ hl hc.1)
  | succ k ih =>
    rcases ih (by omega) with hle | ⟨i,hi,he⟩
    · rcases lt_or_eq_of_le hle with hh|hh
      · have he := every_spec hc.2.2 (show k < n by omega)
        rw [Bool.and_eq_true] at he
        exact Or.inl (skip_spec h h₀ hh he.2)
      · exact Or.inr ⟨k,by omega,hh.symm⟩
    · exact Or.inr ⟨i,by omega,he⟩

def Void (a b x t : ℕ) := ∀ q y z w, Frame a b q y z w → x ≤ q → q < t → False

theorem Void.join {a b x t v : ℕ} (h₀ : Void a b x t) (h₁ : Void a b t v) :
    Void a b x v := by
  intro q y z w h hx hv
  rcases lt_or_ge q t with hh|hh
  · exact h₀ q y z w h hx hh
  · exact h₁ q y z w h hh hv

end
end Zed12.Grid
end

section
namespace Zed12.Grid
open Axes
noncomputable section

abbrev Test := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def Witness (a b : ℕ) (f : ℕ → ℕ) (n : ℕ) (test : Test) : Prop :=
  ∀ k y z w, Frame a b (f k) y z w → k ≤ n →
    ∀ l r i j u v, i ≤ k → k ≤ j → j ≤ n → 0 < l → 0 < u →
    l ≤ rad8 a b (f k) y z w → rad8 a b (f k) y z w ≤ r →
    u ≤ gap (A5 a b (f k)) (C5 a b (f k)) y →
    gap (A5 a b (f k)) (C5 a b (f k)) y ≤ v →
    test l r i j u v = true → False

def middle (x y : ℕ) := Nat.shiftRight (Nat.add x y) 1

theorem middle_between {x y : ℕ} (h : x ≤ y) : x ≤ middle x y ∧ middle x y ≤ y := by
  change x ≤ (x+y) >>> 1 ∧ (x+y) >>> 1 ≤ y
  rw [Nat.shiftRight_eq_div_pow]
  omega

def midgap (u v : ℕ) :=
  cond (Nat.ble v (Nat.mul 16 u)) (middle u v)
    (cond (Nat.ble v (Nat.mul 256 u)) (Nat.mul 8 u)
      (cond (Nat.ble v (Nat.mul 65536 u)) (Nat.mul 64 u)
        (cond (Nat.ble v (Nat.mul 16777216 u)) (Nat.mul 1024 u) (Nat.mul 32768 u))))

def fork (g : ℕ → ℕ) (child : Test) : Test := fun l r i j u v =>
  let a := g i
  let b := g j
  cond (Bool.and (Nat.ble (Nat.add i 1) j)
    (Bool.and (Nat.ble (Nat.mul v a) (Nat.mul b u))
      (Nat.ble (Nat.mul r a) (Nat.mul b l))))
    (let t := middle i j
     Bool.and (child l r i t u v) (child l r (Nat.add t 1) j u v))
    (cond (Bool.and (Nat.ble (Nat.mul r u) (Nat.mul v l)) (Nat.ble (Nat.add u 1) v))
      (let t := midgap u v
       Bool.and (child l r i j u t) (child l r i j (Nat.add t 1) v))
      (let t := middle l r
       Bool.and (child l t i j u v) (child (Nat.add t 1) r i j u v)))

theorem fork_spec {a b n : ℕ} {f g : ℕ → ℕ} {c : Test} (h : Witness a b f n c) :
    Witness a b f n (fork g c) := by
  intro k y z w hf hk l r i j u v hi hj hn hl hu h₁ h₂ h₃ h₄ hc
  simp only [fork,Bool.cond_eq_ite] at hc
  have ih := h k y z w hf hk
  split at hc
  · rw [Bool.and_eq_true] at hc
    have hmid := middle_between (hi.trans hj)
    by_cases h₀ : k ≤ middle i j
    · exact ih l r i _ u v hi h₀ (hmid.2.trans hn) hl hu h₁ h₂ h₃ h₄ hc.1
    · exact ih l r (middle i j+1) j u v (by omega) hj hn hl hu h₁ h₂ h₃ h₄ hc.2
  · split at hc
    · rw [Bool.and_eq_true] at hc
      by_cases h₀ : gap (A5 a b (f k)) (C5 a b (f k)) y ≤ midgap u v
      · exact ih l r i j u _ hi hj hn hl hu h₁ h₂ h₃ h₀ hc.1
      · exact ih l r i j (midgap u v+1) v hi hj hn hl (by omega) h₁ h₂ (by omega) h₄ hc.2
    · rw [Bool.and_eq_true] at hc
      by_cases h₀ : rad8 a b (f k) y z w ≤ middle l r
      · exact ih l _ i j u v hi hj hn hl hu h₁ h₀ h₃ h₄ hc.1
      · exact ih (middle l r+1) r i j u v hi hj hn (by omega) hu (by omega) h₂ h₃ h₄ hc.2

def descend (g : ℕ → ℕ) (test : Test) : ℕ → Test :=
  Nat.rec (motive := fun _ => Test) test
    (fun _ recursor l r i j u v =>
      Bool.or (test l r i j u v) (fork g recursor l r i j u v))

theorem descend_spec {a b n : ℕ} {f g : ℕ → ℕ} {c : Test} (h : Witness a b f n c)
    (depth : ℕ) : Witness a b f n (descend g c depth) := by
  induction depth with
  | zero => exact h
  | succ depth ih =>
    intro k y z w hf hk l r i j u v hi hj hn hl hu h₁ h₂ h₃ h₄ hc
    change (c l r i j u v || fork g (descend g c depth) l r i j u v) = true at hc
    rw [Bool.or_eq_true] at hc
    rcases hc with he|he
    · exact h k y z w hf hk l r i j u v hi hj hn hl hu h₁ h₂ h₃ h₄ he
    · exact fork_spec ih k y z w hf hk l r i j u v hi hj hn hl hu h₁ h₂ h₃ h₄ he

end
end Zed12.Grid
end

section
namespace Zed12.Grid
open Axes
noncomputable section

def limit (p n x : ℕ) :=
  Nat.shiftRight (Nat.pow p (Nat.add (Cost.search p (Nat.mul 2 x) n 0) 1)) 1

def threshold (a b l : ℕ) :=
  Cost.lower (Cost.lower (limit 3 8 l) (limit 5 7 l)) (Cost.lower (limit a 7 l) (limit b 6 l))

/-- Cut the radical interval at prime-power thresholds. A poor choice of threshold
    can make this check inconclusive, but it cannot bypass an interval. -/
def slabs (a b : ℕ) (check : ℕ → ℕ → Bool) (r : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun l => Nat.ble (Nat.add r 1) l)
    (fun _ rest l => Bool.or (Nat.ble (Nat.add r 1) l)
      (let t := Cost.lower r (threshold a b l)
       Bool.and (check l t) (rest (Nat.add t 1))))

theorem slabs_spec {a b l r n R : ℕ} {check : ℕ → ℕ → Bool}
    (hc : slabs a b check r n l = true) (hl : 0 < l) (hx : l ≤ R) (hr : R ≤ r) :
    ∃ L H, 0 < L ∧ L ≤ R ∧ R ≤ H ∧ check L H = true := by
  induction n generalizing l with
  | zero =>
    have he : r+1 ≤ l := Nat.ble_eq.mp hc
    omega
  | succ n ih =>
    let t := Cost.lower r (threshold a b l)
    change (Nat.ble (r+1) l || (check l t && slabs a b check r n (t+1))) = true at hc
    rw [Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at hc
    rcases hc with hh | ⟨h₁,h₂⟩
    · omega
    rcases le_or_gt R t with he|he
    · exact ⟨l,t,hl,hx,he,h₁⟩
    · exact ih h₂ (by omega) he

def atleast (a b i j : ℕ) :=
  let x := low a b i j 1
  Nat.mul (Nat.mul (Nat.mul (A5 a b i) x) x) x

def atmost (a b i j : ℕ) :=
  let B := Nat.mul (A5 a b j) (high a b i (Nat.mul 2 (C5 a b j)))
  radiusQ B (top a b i j 1)

theorem surround {a b q y z w i j : ℕ} (h : Frame a b q y z w)
    (hi : 1 < i) (hg : 0 < lead a b i) (hx : i ≤ q) (ht : q ≤ j) :
    0 < atleast a b i j ∧ atleast a b i j ≤ rad8 a b q y z w ∧
    rad8 a b q y z w ≤ atmost a b i j ∧
    gap (A5 a b q) (C5 a b q) y ≤ 2*C5 a b j := by
  have hv := h.gap_lt.le.trans (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left (C4 a b) (Nat.sub_le_sub_right ht 1)))
  obtain ⟨h₀,h₁,_,h₃⟩ := h.sector hi hg hx ht (by decide : 0 < 1) h.lastPair.pd hv
  have hu : 0 < low a b i j 1 := Nat.zero_lt_of_lt h₀.1
  have hz := h₀.2.1.trans h.yz.le
  exact ⟨Nat.mul_pos (Nat.mul_pos h₁.1 hu) hu,
    Nat.mul_le_mul (Nat.mul_le_mul h₁.2.1 hz) (hz.trans h.zw.le),
    h.size_bound h₁.2.2 h₃,hv⟩

def run (a b : ℕ) (f : ℕ → ℕ) (n m d : ℕ) (test : Test) :=
  slabs a b
    (fun l r => descend (fun i => lead a b (f i)) test d l r 0 n 1
      (Nat.mul 2 (C5 a b (f n))))
    (atmost a b (f 0) (f n)) m (atleast a b (f 0) (f n))

def Panel (a b : ℕ) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ k y z w, Frame a b (f k) y z w → k ≤ n → False

theorem run_spec {a b n m d : ℕ} {f : ℕ → ℕ} {test : Test}
    (hs : Sorted f n) (hi : 1 < f 0) (hg : 0 < lead a b (f 0))
    (hw : Witness a b f n test) (hc : run a b f n m d test = true) :
    Panel a b f n := by
  intro k y z w hf hk
  obtain ⟨hp,hl,hr,hv⟩ := surround hf hi hg (hs 0 k (Nat.zero_le _) hk) (hs k n hk le_rfl)
  unfold run at hc
  obtain ⟨l,r,h₀,h₁,h₂,he⟩ := slabs_spec hc hp hl hr
  exact descend_spec hw d k y z w hf hk l r 0 n 1 _ (Nat.zero_le _) hk le_rfl h₀
    (by decide) h₁ h₂ hf.lastPair.pd hv he

theorem wall {a b x t n m d : ℕ} {f : ℕ → ℕ} {test : Test}
    (hx : 64 < x) (hi : 1 < f 0) (hg : 0 < lead a b (f 0))
    (ht : check a b f n x t = true)
    (hw : Sorted f n → Witness a b f n test) (hc : run a b f n m d test = true) :
    Void a b x t := by
  intro q y z w h hl hr
  obtain ⟨i,hj,rfl⟩ := locate h hx hl hr ht
  have hs := sorted_of_check ht
  exact run_spec hs hi hg (hw hs) hc i y z w h hj

end
end Zed12.Grid
end

section
namespace Zed12.Grid
open Axes
noncomputable section

def cap (a b i j l u v : ℕ) :=
  let B := Nat.mul (A5 a b j) (high a b i v)
  Alpha.top u (Nat.add B v) B l

theorem cap_spec {a b q y z w i j l u v : ℕ}
    (h : Frame a b q y z w) (h₀ : 1 < i) (hg : 0 < lead a b i)
    (hi : i ≤ q) (hj : q ≤ j) (hl : 0 < l) (hu : 0 < u)
    (hr : l ≤ rad8 a b q y z w) (hx : u ≤ gap (A5 a b q) (C5 a b q) y)
    (ht : gap (A5 a b q) (C5 a b q) y ≤ v) :
    alpha a b q y z ≤ cap a b i j l u v := by
  obtain ⟨_,hb,_⟩ := h.sector h₀ hg hi hj hu hx ht
  have hp := hb.2.2
  have hh : C5 a b q*(y-1) ≤ A5 a b j * high a b i v + v := by
    have := h.below
    unfold gap at ht
    omega
  exact Alpha.improve h.sides hl hr hu hx hh hp
    (Alpha.improve h.sides hl hr hu hx hh hp (h.sides.alpha_small.le.trans hh))

abbrev Probe := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def Legit (a b : ℕ) (f : ℕ → ℕ) (n : ℕ) (probe : Probe) : Prop :=
  ∀ k y z w, Frame a b (f k) y z w → k ≤ n →
    ∀ l r i j u v c, i ≤ k → k ≤ j → j ≤ n → 0 < l → 0 < u →
    l ≤ rad8 a b (f k) y z w → rad8 a b (f k) y z w ≤ r →
    u ≤ gap (A5 a b (f k)) (C5 a b (f k)) y →
    gap (A5 a b (f k)) (C5 a b (f k)) y ≤ v →
    alpha a b (f k) y z ≤ c → probe l r i j u v c = true → False

def boxes (a b steps : ℕ) (f : ℕ → ℕ) (probe : Probe) : Test := fun l r i j u v =>
  let x := f i
  let t := f j
  let c := cap a b x t l u v
  Bool.or (prism steps a b x t l r u v)
    (Bool.or (Nat.beq c 0) (probe l r i j u v c))

theorem boxes_spec {a b n steps : ℕ} {f : ℕ → ℕ} {probe : Probe}
    (hs : Sorted f n) (hb : 1 < f 0) (hg : 0 < lead a b (f 0))
    (hp : Legit a b f n probe) : Witness a b f n (boxes a b steps f probe) := by
  intro k y z w h hk l r i j u v hi hj hn hl hu h₁ h₂ h₃ h₄ hc
  have h₅ := hs 0 i (Nat.zero_le _) (hi.trans hk)
  have h₆ := hb.trans_le h₅
  have h₇ := hg.trans_le (cross hb.le h₅ hg 0).1
  have h₈ := hs i k hi hk
  have h₉ := hs k j hj hn
  simp only [boxes,Bool.or_eq_true,Nat.beq_eq] at hc
  have he := cap_spec h h₆ h₇ h₈ h₉ hl hu h₁ h₃ h₄
  rcases hc with he'|he'|he'
  · exact prism_spec h₆ h₇ hu he' _ h₈ h₉ y z w h h₁ h₂ h₃ h₄
  · have hpos : 0 < alpha a b (f k) y z := Nat.sub_pos_of_lt h.lastPair.gt
    omega
  · exact hp k y z w h hk l r i j u v _ hi hj hn hl hu h₁ h₂ h₃ h₄ he he'

def ready (a b eta scale : ℕ) (f : ℕ → ℕ) : Probe := fun l r i j u v c =>
  let A := lead a b (f i)
  let B := lead a b (f j)
  let close := Nat.ble (Nat.mul r 100) (Nat.mul l eta)
  Bool.or (Bool.and (Nat.ble (Nat.mul c 256) u)
    (Bool.and (Nat.ble (Nat.mul B 10) (Nat.mul A 16)) (Nat.ble v (Nat.mul u 2))))
    (Bool.or (Bool.and (Nat.ble (Nat.mul B 100) (Nat.mul A eta))
      (Bool.and (Nat.ble (Nat.mul v 100) (Nat.mul u eta)) close))
      (Bool.or (Bool.and
        (Nat.ble (Nat.div (Nat.mul (Nat.add (Nat.sub j i) 1)
          (Nat.add (Nat.sub v u) A)) A) scale)
        (Bool.or (Nat.ble r (Nat.mul l 2)) (Nat.ble (Nat.add c 1) u)))
        (Bool.and (Nat.beq i j) (Bool.and close
          (Nat.ble (high a b (f i) v) (low a b (f i) (f j) u))))))

end
end Zed12.Grid
end

section
namespace Zed12.Newton.Strip

/-- Allow the input numerator to range over the entire interval [U,U+J]. -/
theorem envelope {a D U Y k n E J j v : ℕ} (hh : 0 < k) (hk : k ≤ n)
    (hy : Y ≤ D*(U/a)) (hd : D*n < a)
    (h : U+J ≤ Y*n + (a-D*n)*(poly (coeff a D U Y) n k + E))
    (hj : j ≤ n) (he : U ≤ Y*j + (a-D*j)*v ∧ Y*j+(a-D*j)*v ≤ U+J) :
    poly (coeff a D U Y) j k ≤ v ∧ v ≤ poly (coeff a D U Y) j k + E := by
  obtain ⟨r,hr,hu⟩ := monotone_loss hh hy ((Nat.mul_le_mul_left _ hk).trans hd.le)
  have h₁ := hu n hd.le
  have hdj := lt_of_le_of_lt (Nat.mul_le_mul_left D hj) hd
  have h₂ := hu j hdj.le
  have hl : r n+J ≤ (a-D*n)*E := by
    rw [Nat.mul_add (a-D*n)] at h
    omega
  have hm : r j+J ≤ (a-D*j)*E := (Nat.add_le_add_right (hr hj) J).trans (hl.trans
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj) _)))
  have hp : 0 < a-D*j := Nat.sub_pos_of_lt hdj
  constructor
  · exact Nat.le_of_mul_le_mul_left (by omega) hp
  · apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_add]
    omega

theorem packed_hit {a D U Y k n E J j d M w : ℕ} (hh : 0 < k) (hk : 2*k ≤ n)
    (hy : Y ≤ D*(U/a)) (hd : D*n < a)
    (h : U+J ≤ Y*n + (a-D*n)*(poly (coeff a D U Y) n k + E))
    (hb : 2 ≤ d) (hfit : 2*(poly (coeff a D U Y) n k + E) < d)
    (hj : j < n) (he : U ≤ Y*j + (a-D*j)*(M*w) ∧ Y*j+(a-D*j)*(M*w) ≤ U+J) :
    packed (shift (coeff a D U Y) E) d n k / (d+1)^(n-(j+1)) % (d+1) % M ≤ E := by
  rw [extract _ hb hk (by rw [poly_shift]; exact hfit) hj, poly_shift]
  exact (envelope hh (by omega) hy hd h hj.le he).elim near_multiple

def stage (b s n k E a D U Y J : ℕ) (g : ℕ → Bool) (v p : ℕ) : Bool :=
  let d := Nat.sub (bit b) 1
  Bool.and (Nat.ble (Nat.add U J) (Nat.add (Nat.mul Y n) (Nat.mul (Nat.sub a (Nat.mul D n)) v)))
    (Bool.and (Nat.ble (Nat.add (Nat.mul 2 v) 1) d)
      (g (mask b s n E (usingCache b n k p))))

noncomputable def screen (b s n k E a D U Y J : ℕ) (g : ℕ → Bool) : Bool :=
  Bool.and (Nat.ble Y (Nat.mul D (Nat.div U a)))
    (Bool.and (Nat.ble (Nat.add (Nat.mul D n) 1) a)
      (evaluate n (Nat.sub (bit b) 1) k a D U Y E (stage b s n k E a D U Y J g)))

theorem screen_spec {b s n k E a D U Y J : ℕ} {g : ℕ → Bool}
    (hv : Valid b s n k E) (h : screen b s n k E a D U Y J g = true) :
    ∃ z, g z = true ∧ ∀ j w, j < n →
      U ≤ Y*j + (a-D*j)*(bit s*w) ∧ Y*j + (a-D*j)*(bit s*w) ≤ U+J →
      z.testBit (b*(n-(j+1))+s) = true := by
  let d := 2^b - 1
  have hb := hv.base
  rw [bit_eq] at hb
  have hd : 2 ≤ d := by unfold d; omega
  have hd' : d + 1 = 2^b := Nat.sub_add_cancel (by omega)
  let c := shift (coeff a D U Y) E
  rw [screen, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq,
    evaluate_eq, stage, usingCache_eq, bit_eq] at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hy, ht, hl, hf, hg⟩ := h
  have hp : Nat.div (Nat.shiftLeft (numer c d 0 (k+1)) (Nat.mul b n))
        (Nat.pow d (Nat.add k 2)) = packed c d n (k+1) := by
    change (numer c d 0 (k+1) <<< (b*n)) / d^(k+1+1) = _
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm, packed, hd']
  refine ⟨markers b s n E (packed c d n (k+1)), ?_, ?_⟩
  · rw [← hp, ← mask_eq (by omega : 1 < 2^b)]
    exact hg
  · intro j w hj he
    have he' := hv.scale
    simp only [bit_eq] at he he'
    apply markers_spec hv.width he' (by omega)
    rw [poly_shift] at hl hf
    have hh := packed_hit (k := k+1) (d := d) (by omega) hv.degree hy ht hl hd hf hj he
    rw [hd'] at hh
    exact hh

noncomputable def batch (b s n k E a D U Y J : ℕ) (test : ℕ → Bool) : Bool :=
  screen b s n k E a D U Y J
    (visit b s (locate b s) (fun i => test (Nat.sub n (Nat.add i 1))) 256)

theorem batch_spec {b s n k E a D U Y J : ℕ} {test : ℕ → Bool}
    (hv : Valid b s n k E) (h : batch b s n k E a D U Y J test = true)
    {j w : ℕ} (hj : j < n) 
    (hw : U ≤ Y*j + (a-D*j)*(bit s*w) ∧ Y*j + (a-D*j)*(bit s*w) ≤ U+J) :
    test j = true := by
  obtain ⟨v,hv',hm⟩ := screen_spec hv h
  have hu := visit_spec (by have := hv.width; omega) hv' (hm j w hj hw)
  change test (n-(n-(j+1)+1)) = true at hu
  rwa [show n-(n-(j+1)+1) = j by omega] at hu

end Zed12.Newton.Strip
end

section
namespace Zed12

namespace Thin

def left (A C hi u v : ℕ) :=
  let g := Nat.sub C A
  let y := Nat.div (Nat.add C u) g
  let t := Nat.mul C (Nat.sub y 1)
  Alpha.bot v t (Nat.mul A y) hi

def right (A C lo u v : ℕ) :=
  let g := Nat.sub C A
  let y := Nat.div (Nat.add C v) g
  let t := Nat.mul C (Nat.sub y 1)
  Alpha.top u t (Nat.mul A y) lo

def remainder (d T b : ℕ) :=
  let m := Nat.add d d
  Nat.add b (Nat.sub m (Nat.mod (Nat.add (Nat.add T d) b) m))

theorem remaining {d T b x k : ℕ} (hd : 0 < d) (hl : b < x) (hr : x ≤ b+(d+d))
    (he : T+d+x = (d+d)*k) : remainder d T b = x := by
  let m := d+d
  have hm : 0 < m := by unfold m; omega
  have hp : 0 < k := by
    by_contra! hc
    rw [show k = 0 by omega, Nat.mul_zero] at he
    omega
  have hr' : T+d+b = (m-(x-b)) + m*(k-1) := by
    change T+d+x = m*k at he
    have hx : x ≤ b+m := hr
    have hmk : m ≤ m*k := Nat.le_mul_of_pos_right m hp
    rw [Nat.mul_sub_one]
    omega
  have ht : m-(x-b) < m := by omega
  change b+(m-(T+d+b) % m) = x
  rw [hr',Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  unfold m
  omega

def test (A C b y : ℕ) : Bool :=
  let T := Nat.mul C (Nat.sub y 1)
  let P := Nat.mul A y
  let d := Nat.sub T P
  let F := Nat.sub (Nat.mul P T) (Nat.mul 3 d)
  let a := remainder d T b
  Bool.or (Bool.not (Nat.beq (Nat.mod F a) 0))
    (Bool.or (composite y) (pass d T F y a))

end Thin

namespace Frame

variable {a b q y z w : ℕ} (h : Frame a b q y z w)
include h

theorem thin_bds {u v lo hi : ℕ} (hu : 0 < u) (hl : 0 < lo)
    (hd : u ≤ gap (A5 a b q) (C5 a b q) y)
    (hv : gap (A5 a b q) (C5 a b q) y ≤ v)
    (hr : lo ≤ rad8 a b q y z w) (hh : rad8 a b q y z w ≤ hi) :
    Thin.left (A5 a b q) (C5 a b q) hi u v ≤ alpha a b q y z ∧
      alpha a b q y z ≤ Thin.right (A5 a b q) (C5 a b q) lo u v := by
  obtain ⟨_,h₁,h₂⟩ := h.yRange hd hv
  rw [higher_eq] at h₁
  have h₃ := (le_max_right _ _).trans h₁
  constructor
  · have ht := Nat.mul_le_mul_left (C5 a b q) (Nat.sub_le_sub_right h₃ 1)
    have hp := Nat.mul_le_mul_left (A5 a b q) h₃
    have he := Nat.mul_le_mul (Nat.mul_le_mul hp
      ((Nat.sub_le_sub_right ht _).trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hv) _))) (Nat.mul_le_mul ht ht)
    have hg := h.sides.scaled_low
    have hk := Nat.mul_le_mul (Nat.mul_le_mul hv hv) hh
    have hm := Nat.mul_le_mul_right (alpha a b q y z) hk
    have hv' := hu.trans_le (hd.trans hv)
    have ht' := Nat.mul_pos (Nat.mul_pos hv' hv') (hl.trans_le (hr.trans hh))
    exact (Nat.div_le_div_right (he.trans (hg.trans hm))).trans
      (Nat.mul_div_cancel_left _ ht').le
  · have ht := Nat.mul_le_mul_left (C5 a b q) (Nat.sub_le_sub_right h₂ 1)
    have hp := Nat.mul_le_mul_left (A5 a b q) h₂
    exact Alpha.improve h.sides hl hr hu hd ht hp
      (Alpha.improve h.sides hl hr hu hd ht hp (h.sides.alpha_small.le.trans ht))

theorem transformed :
    ∃ k, C5 a b q * (y-1) + gap (A5 a b q) (C5 a b q) y + alpha a b q y z =
      (gap (A5 a b q) (C5 a b q) y + gap (A5 a b q) (C5 a b q) y)*k := by
  obtain ⟨j,hj⟩ := h.pair.step.1.odd
  refine ⟨j+1, ?_⟩
  let d := gap (A5 a b q) (C5 a b q) y
  let T := C5 a b q * (y-1)
  have he : T < d*z := h.lastPair.gt
  change T+d+(d*z-T) = (d+d)*(j+1)
  rw [show T+d+(d*z-T) = d*z+d by omega,hj]
  ring

theorem thin_fail {c : ℕ} (hl : c < alpha a b q y z)
    (hu : alpha a b q y z ≤ c+(gap (A5 a b q) (C5 a b q) y + gap (A5 a b q) (C5 a b q) y)) :
    Thin.test (A5 a b q) (C5 a b q) c y = false := by
  obtain ⟨_,he⟩ := h.transformed
  have hx := Thin.remaining h.lastPair.pd hl hu he
  let d := gap (A5 a b q) (C5 a b q) y
  let T := C5 a b q * (y-1)
  let F := target (A5 a b q) (C5 a b q) y
  change (!Nat.beq (F % Thin.remainder d T c) 0 ||
      (composite y || pass d T F y (Thin.remainder d T c))) = false
  rw [hx,not_composite h.sixth.prime]
  change (!Nat.beq (F % (d*z-T)) 0 || (false || pass d T F y (d*z-T))) = false
  rw [pass_false h.lastPair h.yz,Nat.mod_eq_zero_of_dvd h.lastPair.dvd]
  rfl

end Frame
end Zed12
end

section
namespace Zed12.Thin
open Newton

noncomputable section

def slack (s E l r u : ℕ) :=
  Nat.add E (Nat.add 1 (Nat.div (Nat.shiftLeft (Nat.sub r l) s) (Nat.add u u)))

def probe (p : Size) (C g H x d u l r : ℕ) (f : ℕ → Bool) :=
  let E := slack p.s p.E l r u
  let T := Nat.mul C (Nat.sub x 1)
  let U := Nat.shiftLeft (Nat.add (Nat.add T d) l) p.s
  let Y := Nat.shiftLeft (Nat.mul (Nat.add C g) H) p.s
  let J := Nat.shiftLeft (Nat.sub r l) p.s
  Bool.and (Nat.ble (Nat.add E 1) (bit p.s))
    (Strip.batch p.b p.s p.n p.k E (Nat.add d d) (Nat.mul (Nat.add g g) H)
        U Y J (fun j => f (Nat.sub x (Nat.mul H j))))

theorem identity {C g H x d y u i k j : ℕ}
    (hy : 1 ≤ y)
    (hx : x = y + H*j) (hd : d = u+g*(H*j))
    (he : C*(y-1) + u + i = (u+u)*k) :
    C*(x-1)+d+i = (C+g)*H*j + (d+d-(g+g)*H*j)*k := by
  have hf : d+d-(g+g)*H*j = u+u := by
    rw [hd, Nat.add_mul, Nat.add_mul, Nat.mul_assoc g H]
    omega
  rw [hf, ← he, hd, show x-1 = y-1+H*j by omega]
  ring

theorem scaled {T i l r Y j c k : ℕ} (hl : l ≤ i) (hr : i ≤ r)
    (he : T+i = Y*j+c*k) (s : ℕ) :
    ((T+l) <<< s) ≤ (Y <<< s)*j + c*(bit s*k) ∧
      (Y <<< s)*j + c*(bit s*k) ≤ ((T+l) <<< s) + ((r-l) <<< s) := by
  simp only [Nat.shiftLeft_eq,bit_eq]
  rw [show Y*2^s*j+c*(2^s*k)=(Y*j+c*k)*2^s by ring, ← he, ← Nat.add_mul]
  exact ⟨Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_right _ (by omega)⟩

theorem probe_spec {p : Size} {C g H x d u l r y i v j k : ℕ} {f : ℕ → Bool}
    (h : probe p C g H x d u l r f = true) (hy : 1 ≤ y)
    (hx : x = y+H*j) (hj : j < p.n) (hd : d = v+g*(H*j))
    (hl : l ≤ i) (hr : i ≤ r) (he : C*(y-1)+v+i = (v+v)*k) : f y = true := by
  rw [probe,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨hs,h⟩ := h
  have hv : Valid p.b p.s p.n p.k (slack p.s p.E l r u) :=
    ⟨p.valid.width,hs,p.valid.degree,p.valid.base⟩
  have hw := scaled hl hr (identity hy hx hd he) p.s
  have ht := Strip.batch_spec hv h hj hw
  change f (x-H*j) = true at ht
  rwa [show x-H*j=y by omega] at ht

def delta (C g y : ℕ) := Nat.sub (Nat.mul g y) C

def segment (p : Size) (A C lo hi H x : ℕ) : Bool :=
  let g := Nat.sub C A
  let v := delta C g x
  let u := delta C g (Nat.sub x (Nat.mul H p.n))
  let l := left A C hi u v
  let r := right A C lo u v
  let c := Nat.sub l 1
  Bool.and (Nat.ble 1 u)
    (Bool.and (Nat.ble r (Nat.add c (Nat.add u u)))
      (probe p C g H x v u l r (test A C c)))

theorem segment_spec {p : Size} {a b q y z w lo hi H x j : ℕ}
    (h : Frame a b q y z w) (hl : 0 < lo)
    (hr : lo ≤ rad8 a b q y z w) (hh : rad8 a b q y z w ≤ hi)
    (hx : x = y+H*j) (hj : j < p.n)
    (hc : segment p (A5 a b q) (C5 a b q) lo hi H x = true) : False := by
  let C := C5 a b q
  let A := A5 a b q
  let d := gap A C y
  let g := C-A
  let v := delta C g x
  let u := delta C g (x-H*p.n)
  let l := left A C hi u v
  let r := right A C lo u v
  let i := alpha a b q y z
  have hf : d+C = g*y := h.gap_formula
  have hd : v = d+g*(H*j) := by
    change g*x-C = d+g*(H*j)
    rw [hx,Nat.mul_add]
    omega
  have hdu : u ≤ d := by
    change g*(x-H*p.n)-C ≤ d
    have hg := Nat.mul_le_mul_left H hj.le
    have := Nat.mul_le_mul_left g (show x-H*p.n ≤ y by omega)
    omega
  have hdv : d ≤ v := by omega
  simp only [segment,Bool.and_eq_true,Nat.ble_eq] at hc
  obtain ⟨hu,hR,hp⟩ := hc
  change 1 ≤ u at hu
  change r ≤ l-1+(u+u) at hR
  obtain ⟨h₁,h₂⟩ : l ≤ i ∧ i ≤ r := h.thin_bds hu hl hdu hdv hr hh
  obtain ⟨k,he⟩ := h.transformed
  have ht : test A C (l-1) y = true :=
    probe_spec hp h.sixth.prime.one_lt.le hx hj hd h₁ h₂ he
  have hi' : 0 < i := Nat.sub_pos_of_lt h.lastPair.gt
  have ha : l-1 < i := by omega
  have hb : i ≤ l-1+(d+d) := by omega
  exact Bool.false_ne_true ((h.thin_fail ha hb).symm.trans ht)

end
end Zed12.Thin
end

section
namespace Zed12.Thin
open Newton

noncomputable section

def blocks (p : Size) (A C lo hi : ℕ) :=
  Slice.scan (Nat.mul 30 p.n) (Slice.six (fun y =>
    segment p A C lo hi 30 (Nat.add y (Nat.mul 30 (Nat.sub p.n 1)))))

theorem blocks_spec {p : Size} {a b q lo hi m k x : ℕ} (hn : p.n = 2^m)
    (hl : 0 < lo) (hx : x % 30 = 0)
    (hc : blocks p (A5 a b q) (C5 a b q) lo hi k x = true) :
    Slice a b q lo hi x (x+30*p.n*2^k) := by
  intro y z w h hr hh hy ht
  let A := A5 a b q
  let C := C5 a b q
  let P := fun y => ∃ t j, t = y + 30*j ∧ j < p.n ∧ segment p A C lo hi 30 t = true
  have hab : ∀ i, i < 2^(m+k) → Six P (x+30*i) := by
    intro i hi'
    have hn' : 0 < p.n := hn.symm ▸ pow_pos (by decide) _
    have hd : i/p.n < 2^k := by
      rw [Nat.div_lt_iff_lt_mul hn',Nat.mul_comm,hn,← pow_add]
      exact hi'
    unfold blocks at hc
    have hs := Slice.scan_spec hc hd
    simp only [Slice.six,Bool.and_eq_true] at hs
    have key (r : ℕ) (he :
        segment p A C lo hi 30 (x+30*p.n*(i/p.n)+r+30*(p.n-1)) = true) :
        P (x+30*i+r) := by
      have hm := Nat.mod_lt i hn'
      have hd' := Nat.div_add_mod i p.n
      refine ⟨x+30*p.n*(i/p.n)+r+30*(p.n-1),p.n-1-i % p.n,?_,by omega,he⟩
      rw [Nat.mul_assoc 30]
      omega
    exact ⟨⟨key 7 hs.1.1,key 13 hs.1.2⟩,⟨key 17 hs.2.1.1,key 19 hs.2.1.2⟩,
      key 23 hs.2.2.1,key 29 hs.2.2.2⟩
  have ht' : y < x+30*2^(m+k) := by rw [pow_add,← hn,← Nat.mul_assoc]; exact ht
  have ha := h.fst.grow
  have hb := h.snd.grow
  have hq := h.fifth.grow
  have hy' := h.sixth.grow
  have h5 := h.sixth.avoid (p := 5)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 5 ∣ 15) _) _) _) (by decide)
  obtain ⟨t,j,he,hj,hc'⟩ := apply_six hab hx hy ht' h.sixth.prime (by omega) h5
  exact segment_spec h hl hr hh he hj hc'

end
end Zed12.Thin
end

section
namespace Zed12
open Axes

theorem Frame.early {a b q y z w : ℕ} (h : Frame a b q y z w)
    (ha : alpha a b q y z ≤ 2*gap (A5 a b q) (C5 a b q) y) :
    lead a b q * y < 2*C5 a b q := by
  let d := gap (A5 a b q) (C5 a b q) y
  let T := C5 a b q*(y-1)
  have hy := h.sixth.grow
  have hz := h.yz
  have h₀ := Nat.odd_iff.mp h.sixth.odd
  have h₁ := Nat.odd_iff.mp h.pair.step.1.odd
  have he : d*(y+2) ≤ d*z := Nat.mul_le_mul_left d (by omega)
  have ht : d*z-T ≤ 2*d := ha
  have h₂ : d*y ≤ T := by rw [Nat.mul_add,Nat.mul_two] at he; omega
  have hd : d < C5 a b q :=
    Nat.lt_of_mul_lt_mul_right (h₂.trans_lt
      (Nat.mul_lt_mul_of_pos_left (show y-1 < y by omega) (Nat.pos_of_mul_pos_right ((by decide : 0 < 3).trans_le h.sides.tpos))))
  unfold lead
  rw [← h.gap_formula]
  change d + C5 a b q < _
  omega

namespace Skim
open Newton

noncomputable section

def Fringe (a b q K x t : ℕ) := ∀ y z w, Frame a b q y z w →
  K * alpha a b q y z ≤ gap (A5 a b q) (C5 a b q) y → x ≤ y → y < t → False

theorem Fringe.join {a b q K x t v : ℕ}
    (hh : Fringe a b q K x t) (hu : Fringe a b q K t v) : Fringe a b q K x v := by
  intro y z w h h₀ hx hv
  rcases lt_or_ge y t with hh'|hh'
  · exact hh y z w h h₀ hx hh'
  · exact hu y z w h h₀ hh' hv

def row (p : Size) (A C K x : ℕ) :=
  let g := Nat.sub C A
  let v := Thin.delta C g x
  let u := Thin.delta C g (Nat.sub x (Nat.mul 30 p.n))
  Thin.probe p C g 30 x v u 0 (Nat.div v K) (Thin.test A C 0)

theorem narrow {a b q y z w K : ℕ} (_h : Frame a b q y z w)
    (hk : 0 < K) (ha : K * alpha a b q y z ≤ gap (A5 a b q) (C5 a b q) y) :
    alpha a b q y z ≤ 2*gap (A5 a b q) (C5 a b q) y :=
  (Nat.le_mul_of_pos_left _ hk).trans (ha.trans (Nat.le_mul_of_pos_left _ (by decide)))

theorem row_spec {a b q y z w K x j : ℕ} {p : Size}
    (h : Frame a b q y z w) (hk : 0 < K)
    (ha : K * alpha a b q y z ≤ gap (A5 a b q) (C5 a b q) y)
    (hx : x = y + 30*j) (hj : j < p.n)
    (hc : row p (A5 a b q) (C5 a b q) K x = true) : False := by
  let C := C5 a b q
  let A := A5 a b q
  let d := gap A C y
  let g := C-A
  let v := Thin.delta C g x
  let i := alpha a b q y z
  have hf : d+C = g*y := h.gap_formula
  have hv : v = d+g*(30*j) := by
    change g*x-C = d+g*(30*j)
    rw [hx,Nat.mul_add]
    omega
  have hr : i ≤ v/K := by
    rw [Nat.le_div_iff_mul_le hk,Nat.mul_comm,hv]
    exact ha.trans (Nat.le_add_right _ _)
  obtain ⟨k,he⟩ := h.transformed
  have ht := Thin.probe_spec hc h.sixth.prime.pos hx hj hv (Nat.zero_le i) hr he
  have hh := narrow h hk ha
  have hh' : i ≤ 0+(d+d) := by change i ≤ 2*d at hh; omega
  exact Bool.false_ne_true ((h.thin_fail (Nat.sub_pos_of_lt h.lastPair.gt) hh').symm.trans ht)

def block (p : Size) (A C K x : ℕ) :=
  Slice.six (fun y => row p A C K (Nat.add y (Nat.mul 30 (Nat.sub p.n 1)))) x

theorem apply_any {P : ℕ → Prop} {x b y : ℕ}
    (h : ∀ i, i < b → Six P (x+30*i))
    (hx : x % 30 = 0) (hlo : x ≤ y) (hhi : y < x+30*b)
    (hy : y.Prime) (hm : 5 < y) (h5 : y % 5 ≠ 1) : P y := by
  let i := (y-x)/30
  have hi : i < b := by unfold i; omega
  have hr : x + 30*i ≤ y ∧ y < x + 30*i + 30 := by unfold i; omega
  have h2 := prime_remainder hy 2 (by decide) (by omega)
  have h3 := prime_remainder hy 3 (by decide) (by omega)
  have h0 := prime_remainder hy 5 (by decide) hm
  have hu := six_residue (y % 30) (Nat.mod_lt _ (by decide))
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 30)])
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 30)])
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)])
    (by rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 30)])
  have he : y = x + 30*i + y % 30 := by omega
  obtain ⟨⟨a,b'⟩,⟨c,d⟩,e,f⟩ := h i hi
  rw [he]
  rcases hu with h'|h'|h'|h'|h'|h' <;> rw [h'] <;> assumption

theorem block_spec {a b q K x : ℕ} {p : Size} (hk : 0 < K) (hx : x % 30 = 0)
    (hc : block p (A5 a b q) (C5 a b q) K x = true) :
    Fringe a b q K x (x+30*p.n) := by
  intro y z w h ha hy ht
  let A := A5 a b q
  let C := C5 a b q
  let P := fun y => ∃ t j, t = y + 30*j ∧ j < p.n ∧ row p A C K t = true
  have hab : ∀ i, i < p.n → Six P (x+30*i) := by
    intro i hi
    simp only [block,Slice.six,Bool.and_eq_true] at hc
    have key (r : ℕ) (he : row p A C K (x+r+30*(p.n-1)) = true) : P (x+30*i+r) :=
      ⟨_,p.n-1-i,by show x+r+30*(p.n-1) = _; omega,by omega,he⟩
    exact ⟨⟨key 7 hc.1.1,key 13 hc.1.2⟩,⟨key 17 hc.2.1.1,key 19 hc.2.1.2⟩,
      key 23 hc.2.2.1,key 29 hc.2.2.2⟩
  have h5 := h.sixth.avoid (p := 5)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 5 ∣ 15) _) _) _) (by decide)
  have hy' := h.sixth.grow
  have hq := h.fifth.grow
  have hb := h.snd.grow
  have hf := h.fst.grow
  obtain ⟨t,j,he,hj,hc'⟩ := apply_any hab hx hy ht h.sixth.prime (by omega) h5
  exact row_spec h hk ha he hj hc'

end
end Skim
end Zed12
end

section
namespace Zed12.Skim
open Newton
noncomputable section

/-- The stride of each run is chosen purely for performance. The batch test itself
    verifies its error bound and each of the surviving divisibility candidates. -/
def lanes (choose : ℕ → Size) (A C K t : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun x => Nat.ble t x)
    (fun _ more x => Bool.or (Nat.ble t x)
      (let p := choose x
       Bool.and (block p A C K x) (more (Nat.add x (Nat.mul 30 p.n)))))

theorem lanes_spec {a b q K x t n : ℕ} {choose : ℕ → Size}
    (hk : 0 < K) (hx : x % 30 = 0)
    (hc : lanes choose (A5 a b q) (C5 a b q) K t n x = true) :
    Fringe a b q K x t := by
  induction n generalizing x with
  | zero =>
    have hv : t ≤ x := Nat.ble_eq.mp hc
    intro y z w _ _ hl hr
    omega
  | succ n ih =>
    let m := x+30*(choose x).n
    change (Nat.ble t x || (block (choose x) (A5 a b q) (C5 a b q) K x &&
      lanes choose (A5 a b q) (C5 a b q) K t n m)) = true at hc
    rw [Bool.or_eq_true,Nat.ble_eq,Bool.and_eq_true] at hc
    rcases hc with h | ⟨h₁,h₂⟩
    · intro y z w _ _ hl hr
      omega
    · exact Fringe.join (block_spec hk hx h₁) (ih (by omega) h₂)

def bottom (A C q : ℕ) :=
  Nat.mul 30 (Nat.div (higher (Nat.add q 1) (Nat.add (Nat.div C (Nat.sub C A)) 8192)) 30)

def top (A C : ℕ) := Nat.add (Nat.div (Nat.add C C) (Nat.sub C A)) 1

def Ahead (a b q K : ℕ) :=
  Fringe a b q K (bottom (A5 a b q) (C5 a b q) q) (top (A5 a b q) (C5 a b q))

theorem Ahead.exclude {a b q y z w K : ℕ} (h : Frame a b q y z w) (hh : Ahead a b q K)
    (hk : 0 < K) (hx : 8192 * Axes.lead a b q ≤ gap (A5 a b q) (C5 a b q) y)
    (ha : K * alpha a b q y z ≤ gap (A5 a b q) (C5 a b q) y) : False := by
  let A := A5 a b q
  let C := C5 a b q
  let g := C-A
  have hg : 0 < g := h.gpos
  have he : g*y = C+gap A C y := h.gap_formula.symm.trans (Nat.add_comm _ _)
  have hu : C/g+8192 ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hg
    rw [he,Nat.mul_add,Nat.mul_comm g 8192]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hx
  have hv := h.early (narrow h hk ha)
  apply hh y z w h ha
  · unfold bottom
    rw [higher_eq]
    exact (Nat.mul_div_le _ _).trans (max_le h.sixth.grow hu)
  · change y < (C+C)/g+1
    apply Nat.lt_add_one_of_le
    rw [Nat.le_div_iff_mul_le hg,Nat.mul_comm,← Nat.two_mul]
    exact hv.le

def Panel (a b : ℕ) (f : ℕ → ℕ) (n K : ℕ) := ∀ i ≤ n, Ahead a b (f i) K

def small (a b K : ℕ) (f : ℕ → ℕ) (more : Grid.Probe) : Grid.Probe :=
  fun l r i j u v c => Bool.or
    (Bool.and (Nat.ble (Nat.mul K c) u) (Nat.ble (Nat.mul 8192 (Axes.lead a b (f j))) u))
    (more l r i j u v c)

theorem small_spec {a b n K : ℕ} {f : ℕ → ℕ} {more : Grid.Probe}
    (hk : 0 < K) (hs : Grid.Sorted f n) (hh : Panel a b f n K)
    (hm : Grid.Legit a b f n more) : Grid.Legit a b f n (small a b K f more) := by
  intro k y z w h h₀ l r i j u v c hi hj hn hl hu h₁ h₂ h₃ h₄ he hc
  simp only [small,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at hc
  rcases hc with ⟨hx,ht⟩|hc
  · have hg := (Axes.cross h.fifth.prime.one_lt.le (hs k j hj hn) h.gpos 0).1
    exact Ahead.exclude h (hh k h₀) hk ((Nat.mul_le_mul_left 8192 hg).trans (ht.trans h₃))
      ((Nat.mul_le_mul_left K he).trans (hx.trans h₃))
  · exact hm k y z w h h₀ l r i j u v c hi hj hn hl hu h₁ h₂ h₃ h₄ he hc

end
end Zed12.Skim
end

section
namespace Zed12.Skim
open Newton
noncomputable section

def tileB13 : Size := ⟨125,78,64,30,147573952589676412928,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB14 : Size := ⟨107,63,64,16,4503599627370496,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB15 : Size := ⟨99,56,64,12,35184372088832,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB16 : Size := ⟨109,67,128,11,72057594037927936,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB17 : Size := ⟨120,79,256,11,295147905179352825856,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB18 : Size := ⟨131,91,512,11,1208925819614629174706176,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB19 : Size := ⟨143,104,1024,11,9903520314283042199192993792,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB20 : Size := ⟨122,84,1024,8,9444732965739290427392,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB21 : Size := ⟨107,70,1024,6,576460752303423488,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB22 : Size := ⟨99,63,1024,5,4503599627370496,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB23 : Size := ⟨91,56,1024,4,35184372088832,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB24 : Size := ⟨82,48,1024,3,137438953472,⟨by decide,by decide,by decide,by decide⟩⟩
def tileB26 : Size := ⟨72,40,1024,2,536870912,⟨by decide,by decide,by decide,by decide⟩⟩

def laneB (d : ℕ) : Size :=
  cond (Nat.ble d 524287)
    (cond (Nat.ble d 65535)
      (cond (Nat.ble d 16383)
        (tileB13)
        (cond (Nat.ble d 32767)
          (tileB14)
          (tileB15)))
      (cond (Nat.ble d 131071)
        (tileB16)
        (cond (Nat.ble d 262143)
          (tileB17)
          (tileB18))))
    (cond (Nat.ble d 4194303)
      (cond (Nat.ble d 1048575)
        (tileB19)
        (cond (Nat.ble d 2097151)
          (tileB20)
          (tileB21)))
      (cond (Nat.ble d 16777215)
        (cond (Nat.ble d 8388607)
          (tileB22)
          (tileB23))
        (cond (Nat.ble d 67108863)
          (tileB24)
          (tileB26))))

def tileM13 : Size := ⟨97,67,64,19,72057594037927936,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM14 : Size := ⟨85,56,64,12,35184372088832,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM15 : Size := ⟨75,47,64,8,68719476736,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM16 : Size := ⟨84,57,128,8,70368744177664,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM17 : Size := ⟨92,66,256,8,36028797018963968,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM18 : Size := ⟨94,69,512,7,288230376151711744,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM19 : Size := ⟨102,77,1024,7,73786976294838206464,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM20 : Size := ⟨87,63,1024,5,4503599627370496,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM21 : Size := ⟨80,56,1024,4,35184372088832,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM22 : Size := ⟨71,48,1024,3,137438953472,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM23 : Size := ⟨71,48,1024,3,137438953472,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM24 : Size := ⟨63,40,1024,2,536870912,⟨by decide,by decide,by decide,by decide⟩⟩
def tileM26 : Size := ⟨63,40,1024,2,536870912,⟨by decide,by decide,by decide,by decide⟩⟩

def laneM (d : ℕ) : Size :=
  cond (Nat.ble d 524287)
    (cond (Nat.ble d 65535)
      (cond (Nat.ble d 16383)
        (tileM13)
        (cond (Nat.ble d 32767)
          (tileM14)
          (tileM15)))
      (cond (Nat.ble d 131071)
        (tileM16)
        (cond (Nat.ble d 262143)
          (tileM17)
          (tileM18))))
    (cond (Nat.ble d 4194303)
      (cond (Nat.ble d 1048575)
        (tileM19)
        (cond (Nat.ble d 2097151)
          (tileM20)
          (tileM21)))
      (cond (Nat.ble d 16777215)
        (cond (Nat.ble d 8388607)
          (tileM22)
          (tileM23))
        (cond (Nat.ble d 67108863)
          (tileM24)
          (tileM26))))

def scheme (base x : ℕ) :=
  cond (Nat.ble base 1250000) (laneM (Nat.sub x base)) (laneB (Nat.sub x base))

def span : ℕ := 3932160

def partialRun (A C K x : ℕ) :=
  lanes (scheme (Nat.div C (Nat.sub C A))) A C K (Cost.lower (top A C) (Nat.add x span)) 208 x

theorem scan_of_group {m n x : ℕ} {f : ℕ → Bool} (h : Slice.Group f n m x) :
    Slice.scan n f m x = true := by
  induction m generalizing x with
  | zero => exact h
  | succ m ih =>
    change Slice.Group f n m x ∧ Slice.Group f n m (x+(n <<< m)) at h
    change (Slice.scan n f m x && Slice.scan n f m (x+(n <<< m))) = true
    rw [ih h.1, ih h.2]
    rfl

theorem full {a b q K m : ℕ} (hk : 0 < K)
    (hlen : top (A5 a b q) (C5 a b q) ≤ bottom (A5 a b q) (C5 a b q) q+span*2^m)
    (h : Slice.Group (partialRun (A5 a b q) (C5 a b q) K) span m
      (bottom (A5 a b q) (C5 a b q) q)) : Ahead a b q K := by
  let A := A5 a b q
  let C := C5 a b q
  let x := bottom A C q
  intro y z w hf ha hy ht
  let i := (y-x)/span
  have hi : i < 2^m := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < span)).mpr
    rw [Nat.mul_comm]
    change top A C ≤ x+span*2^m at hlen
    change x ≤ y at hy
    change y < top A C at ht
    omega
  have hs : Slice.scan span (partialRun A C K) m x = true :=
    scan_of_group h
  have he := Slice.scan_spec hs hi
  have hx : x % 30 = 0 := Nat.mul_mod_right _ _
  have hx' : (x+span*i) % 30 = 0 := by unfold span; omega
  have hl := Nat.mul_div_le (y-x) span
  have hh := Nat.lt_mul_div_succ (y-x) (by decide : 0 < span)
  change span*i ≤ y-x at hl
  change y-x < span*(i+1) at hh
  rw [Nat.mul_add,Nat.mul_one] at hh
  change x ≤ y at hy
  apply lanes_spec hk hx' he y z w hf ha (by omega)
  rw [Cost.lower_eq]
  exact lt_min ht (by change y < x+span*i+span; omega)

end
end Zed12.Skim
end

section
namespace Zed12.Skim
noncomputable section

/-- Split the product of the two index ranges into independent kernel checks. -/
def sliceTest (a b K : ℕ) (f : ℕ → ℕ) (n m len j : ℕ) :=
  let pos := Nat.mul len j
  every (fun u =>
    let i := Nat.div (Nat.add pos u) (Nat.shiftLeft 1 m)
    let q := f i
    let A := A5 a b q
    let C := C5 a b q
    let x := bottom A C q
    Bool.or (Nat.ble (Nat.add n 1) i)
      (Bool.and (Nat.ble (top A C) (Nat.add x (Nat.shiftLeft span m)))
        (partialRun A C K
          (Nat.add x (Nat.mul span (Nat.mod (Nat.add pos u) (Nat.shiftLeft 1 m))))))) len

def Work (a b K : ℕ) (f : ℕ → ℕ) (n m len k : ℕ) :=
  Slice.Group (sliceTest a b K f n m len) 1 k 0

theorem merge {f : ℕ → Bool} {x m v : ℕ} (h : ∀ i < 2^m, f (x+v*i) = true) :
    Slice.Group f v m x := by
  induction m generalizing x with
  | zero =>
    change f x = true
    simpa only [Nat.mul_zero,Nat.add_zero] using h 0 (by decide)
  | succ m ih =>
    change Slice.Group f v m x ∧ Slice.Group f v m (x+(v <<< m))
    constructor
    · apply ih
      intro i hi
      exact h i (by rw [pow_succ]; omega)
    · apply ih
      intro i hi
      rw [Nat.shiftLeft_eq,Nat.add_assoc,← Nat.left_distrib]
      exact h _ (by rw [pow_succ]; omega)

theorem extract {a b K n m len k : ℕ} {f : ℕ → ℕ}
    (hk : 0 < K) (he : (n+1)*2^m ≤ len*2^k)
    (hc : Work a b K f n m len k) : Panel a b f n K := by
  intro i hi
  let q := f i
  let A := A5 a b q
  let C := C5 a b q
  let x := bottom A C q
  have hl : 0 < len := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos (by omega) (pow_pos (by decide : 0 < 2) _)).trans_le he)
  have all (j : ℕ) (hj : j < 2^m) :
      top A C ≤ x+span*2^m ∧ partialRun A C K (x+span*j) = true := by
    let t := 2^m*i+j
    have ht : t < len*2^k := by
      have hu := (Nat.mul_le_mul_right (2^m) (Nat.succ_le_succ hi)).trans he
      rw [Nat.succ_mul, Nat.mul_comm i] at hu
      unfold t
      omega
    have hv : t/len < 2^k := by rwa [Nat.div_lt_iff_lt_mul hl,Nat.mul_comm]
    have hd := Slice.scan_spec (scan_of_group hc) hv
    rw [Nat.one_mul,Nat.zero_add] at hd
    unfold sliceTest at hd
    have hf := every_spec hd (Nat.mod_lt t hl)
    have hadd (x y : ℕ) : Nat.add x y = x+y := rfl
    have hmul (x y : ℕ) : Nat.mul x y = x*y := rfl
    have hshift (x y : ℕ) : Nat.shiftLeft x y = x*2^y := Nat.shiftLeft_eq x y
    have hdiv (x y : ℕ) : Nat.div x y = x/y := rfl
    have hmod (x y : ℕ) : Nat.mod x y = x % y := rfl
    have ht₁ : t / 2^m = i := by
      unfold t
      rw [Nat.mul_add_div (pow_pos (by decide : 0 < (2:ℕ)) _),
        Nat.div_eq_of_lt hj,Nat.add_zero]
    have ht₂ : t % 2^m = j := by
      unfold t
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj]
    simp only [hadd,hmul,hshift,hdiv,hmod,Nat.one_mul,Nat.div_add_mod,ht₁,ht₂,
      Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq] at hf
    exact hf.resolve_left (Nat.lt_succ_of_le hi).not_ge
  exact full hk (all 0 (pow_pos (by decide) _)).1 (merge (fun j hj => (all j hj).2))

end
end Zed12.Skim
end

section
namespace Zed12

theorem Frame.before {a b q y z w : ℕ} (h : Frame a b q y z w) :
    5 < y ∧ y % 5 ≠ 1 ∧ y % a ≠ 1 ∧ y % b ≠ 1 ∧ y % q ≠ 1 := by
  have ha := h.fst.grow
  have hb := h.snd.grow
  have hq := h.fifth.grow
  have hy := h.sixth.grow
  refine ⟨by omega, h.sixth.avoid ?_ (by decide), h.sixth.avoid ?_ (by omega),
    h.sixth.avoid ?_ (by omega), h.sixth.avoid (dvd_mul_left _ _) h.fifth_large⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (by decide : 5 ∣ 15) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

namespace Bank
noncomputable section

def No (a b q y : ℕ) : Prop := ∀ z w, Frame a b q y z w → False

def discard (a b q y : ℕ) :=
  Bool.or (Bool.and (Nat.ble 1025 y) (Bool.not (Nat.beq (Nat.gcd y bulk10) 1)))
    (Bool.or (Nat.beq (Nat.mod y a) 1)
      (Bool.or (Bool.and (Nat.ble 65537 y) (Bool.not (Nat.beq (Nat.gcd y bulk16) 1)))
        (Bool.or (Nat.beq (Nat.mod y b) 1) (Nat.beq (Nat.mod y q) 1))))

theorem keep_frame {a b q y z w : ℕ} (h : Frame a b q y z w) : discard a b q y = false := by
  obtain ⟨_,_,ha,hb,hq⟩ := h.before
  refine Bool.eq_false_iff.mpr ?_
  intro he
  simp only [discard,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at he
  rcases he with ⟨h₁,h₂⟩|h'|⟨h₁,h₂⟩|h'|h'
  · rw [prime_gcd10 h.sixth.prime h₁] at h₂
    contradiction
  · exact ha h'
  · rw [prime_gcd16 h.sixth.prime h₁] at h₂
    contradiction
  · exact hb h'
  · exact hq h'

theorem done_spec {P : Prop} (hp : P) : TestSpec done P :=
  fun _ c h => ⟨hp,c,h⟩

def one (a b q A C x t y : ℕ) : StreamTest :=
  cond (Bool.or (Nat.ble (Nat.add y 1) x)
    (Bool.or (Nat.ble t y) (discard a b q y))) done
      (let T := Nat.mul C (Nat.sub y 1)
       let P := Nat.mul A y
       let d := Nat.sub T P
       noPair d T (Nat.sub (Nat.mul P T) (Nat.mul 3 d)) y)

theorem one_spec (a b q x t y : ℕ) :
    TestSpec (one a b q (A5 a b q) (C5 a b q) x t y)
      (x ≤ y → y < t → No a b q y) := by
  unfold one
  simp only [Bool.cond_eq_ite]
  split
  · rename_i hc
    apply done_spec
    intro hl hr z w h
    simp only [Bool.or_eq_true,Nat.ble_eq,keep_frame h,Bool.false_eq_true] at hc
    exact hc.elim hl.not_gt (fun e => e.elim hr.not_ge id)
  · intro k c h
    obtain ⟨hm,hc⟩ := noPair_spec h
    exact ⟨fun _ _ z w hf => hm z w hf.yz hf.lastPair,hc⟩

def sequence (f : ℕ → StreamTest) : ℕ → StreamTest :=
  Nat.rec (motive := fun _ => StreamTest) done (fun i g => thenCheck g (f i))

theorem sequence_spec {P : ℕ → Prop} {f : ℕ → StreamTest}
    (hf : ∀ i, TestSpec (f i) (P i)) (n : ℕ) :
    TestSpec (sequence f n) (∀ i < n, P i) := by
  induction n with
  | zero => exact done_spec (by simp)
  | succ n ih =>
    intro k c h
    obtain ⟨⟨hm,hn⟩,ht⟩ := then_spec ih (hf n) k c h
    refine ⟨?_,ht⟩
    intro i hi
    rcases lt_or_eq_of_le (show i ≤ n by omega) with h'|rfl
    · exact hm i h'
    · exact hn

def range (a b q x t : ℕ) : StreamTest :=
  let X := Nat.mul 30 (Nat.div x 30)
  sequence (fun i => six (one a b q (A5 a b q) (C5 a b q) x t)
    (Nat.add X (Nat.mul 30 i)))
    (Nat.div (Nat.add (Nat.sub t X) 29) 30)

def Clear (a b q x t : ℕ) := ∀ y, x ≤ y → y < t → No a b q y

theorem range_spec (a b q x t : ℕ) : TestSpec (range a b q x t) (Clear a b q x t) := by
  let X := 30*(x/30)
  let n := (t-X+29)/30
  intro k c h
  obtain ⟨hu,he⟩ := sequence_spec (fun i => six_spec (one_spec a b q x t) (X+30*i)) n k c h
  refine ⟨?_,he⟩
  intro y hl hr z w hf
  have h₀ : X % 30 = 0 := Nat.mul_mod_right _ _
  have hy : X ≤ y := (Nat.mul_div_le _ _).trans hl
  have ht : y < X+30*n := by unfold n; omega
  exact Skim.apply_any hu h₀ hy ht hf.sixth.prime hf.before.1 hf.before.2.1 hl hr z w hf

end
end Bank
end Zed12
end

section
namespace Zed12.Bank
noncomputable section

/-- A table of ranges of the sixth prime, indexed by the position of the fifth prime
    within the current list. The fields are the index, lower endpoint and span minus one. -/
def record (data i : ℕ) :=
  Nat.land 4503599627370495 (Nat.shiftRight data (Nat.mul i 52))

def ix (e : ℕ) := Nat.shiftRight e 43

def beginAt (e : ℕ) := Nat.land 1073741823 (Nat.shiftRight e 13)

def endAt (e : ℕ) := Nat.add (Nat.add (beginAt e) 1) (Nat.land 8191 e)

def check (a b : ℕ) (f : ℕ → ℕ) (data start len : ℕ) : StreamTest :=
  sequence (fun i =>
    let e := record data (Nat.add start i)
    range a b (f (ix e)) (beginAt e) (endAt e)) len

def Certified (a b : ℕ) (f : ℕ → ℕ) (data s t : ℕ) : Prop :=
  ∀ i, s ≤ i → i < t →
    let e := record data i
    Clear a b (f (ix e)) (beginAt e) (endAt e)

theorem certify {a b : ℕ} {f : ℕ → ℕ} {data s t c : ℕ}
    (hc : withCode (check a b f data s (t-s)) c = true) : Certified a b f data s t := by
  have h := testResult (sequence_spec
    (fun i => range_spec a b (f (ix (record data (s+i))))
      (beginAt (record data (s+i))) (endAt (record data (s+i)))) (t-s)) hc
  intro i hl hr
  have hh := h (i-s) (by omega)
  rw [Nat.add_sub_of_le hl] at hh
  exact hh

theorem Certified.join {a b : ℕ} {f : ℕ → ℕ} {data s t u : ℕ}
    (hl : Certified a b f data s t) (hr : Certified a b f data t u) :
    Certified a b f data s u := by
  intro i hi hu
  rcases lt_or_ge i t with he|he
  · exact hl i hi he
  · exact hr i he hu

theorem empty (a b : ℕ) (f : ℕ → ℕ) : Certified a b f 0 0 0 := by
  intro i _ hi
  omega

/-- Use binary search as an untrusted suggestion. The index and both endpoints are
    checked independently. No ordering condition is needed for correctness. -/
def search (data n key : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun i => i)
    (fun j next i =>
      let k := Nat.add i (Nat.shiftLeft 1 j)
      next (cond (Bool.and (Nat.ble (Nat.add k 1) n)
        (Nat.ble (Nat.shiftRight (record data k) 13) key)) k i))

def inTable (data n depth i y : ℕ) :=
  let key := Nat.add (Nat.shiftLeft i 30) y
  let u := search data n key depth 0
  let e := record data u
  Bool.and (Nat.ble (Nat.add u 1) n)
    (Bool.and (Nat.beq i (ix e))
      (Bool.and (Nat.ble (beginAt e) y) (Nat.ble (Nat.add y 1) (endAt e))))

theorem inTable_spec {a b : ℕ} {f : ℕ → ℕ} {data n depth i y : ℕ}
    (hb : Certified a b f data 0 n) (hc : inTable data n depth i y = true) :
    No a b (f i) y := by
  let u := search data n ((i <<< 30)+y) depth 0
  simp only [inTable,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
  have h₀ : i = ix (record data u) := hc.2.1
  rw [h₀]
  exact hb u (Nat.zero_le _) hc.1 y hc.2.2.1 hc.2.2.2

end
end Zed12.Bank
end

section
namespace Zed12

noncomputable section

/-- Reverse the roles of the gap d and the small divisor α. -/
def dCheck (A C u v x d : ℕ) : Bool :=
  let y := Nat.div (Nat.add C d) (Nat.sub C A)
  let T := Nat.mul C (Nat.sub y 1)
  let F := Nat.sub (Nat.mul (Nat.mul A y) T) (Nat.mul 3 d)
  Bool.or (Nat.ble (Nat.add d 1) u)
    (Bool.or (Nat.ble (Nat.add v 1) d)
      (Bool.or (Bool.not (Nat.beq (Nat.mod F x) 0))
        (Bool.or (composite y) (pass d T F y x))))

theorem Frame.dCheck_false {a b q y z w u v : ℕ}
    (h : Frame a b q y z w)
    (hl : u ≤ gap (A5 a b q) (C5 a b q) y) (hr : gap (A5 a b q) (C5 a b q) y ≤ v) :
    dCheck (A5 a b q) (C5 a b q) u v (alpha a b q y z) (gap (A5 a b q) (C5 a b q) y)
      = false := by
  let A := A5 a b q
  let C := C5 a b q
  let d := gap A C y
  let T := C*(y-1)
  let F := target A C y
  have h₁ : Nat.ble (d+1) u = false :=
    Bool.eq_false_iff.mpr (fun he => hl.not_gt (Nat.ble_eq.mp he))
  have h₂ : Nat.ble (v+1) d = false :=
    Bool.eq_false_iff.mpr (fun he => hr.not_gt (Nat.ble_eq.mp he))
  have h₃ : Nat.div (Nat.add C d) (Nat.sub C A) = y := by
    change (C+d)/(C-A)=y
    rw [Nat.add_comm C, h.gap_formula, Nat.mul_div_cancel_left _ h.gpos]
  change dCheck A C u v (d*z-T) d = false
  simp only [dCheck,h₃]
  change (Nat.ble (d+1) u || (Nat.ble (v+1) d || (!Nat.beq (F % (d*z-T)) 0 ||
    (composite y || pass d T F y (d*z-T))))) = false
  rw [h₁,h₂,Nat.mod_eq_zero_of_dvd h.lastPair.dvd,not_composite h.sixth.prime,
    pass_false h.lastPair h.yz]
  rfl

def noAlpha (a b q u v x : ℕ) : Prop :=
  ∀ y z w, Frame a b q y z w → u ≤ gap (A5 a b q) (C5 a b q) y →
    gap (A5 a b q) (C5 a b q) y ≤ v → alpha a b q y z ≠ x

def reverseD (A C u v x : ℕ) : StreamTest :=
  allDivisors (Nat.add (Nat.mul A C) (Nat.mul (Nat.sub C A) x)) (dCheck A C u v x)

theorem reverseD_spec (a b q u v x : ℕ) :
    TestSpec (reverseD (A5 a b q) (C5 a b q) u v x) (noAlpha a b q u v x) := by
  intro k c hc
  unfold reverseD at hc
  obtain ⟨h₁,h₂⟩ := allDivisors_spec hc
  refine ⟨?_,h₂⟩
  intro y z w h hl hr he
  subst x
  have h' := h₁ _ h.d_divides
  exact Bool.false_ne_true ((h.dCheck_false hl hr).symm.trans h')

def LeftOut (a b q u v l r : ℕ) :=
  ∀ i, l ≤ i → i < r → noAlpha a b q u v (1+2*i)

theorem LeftOut.join {a b q u v l t r : ℕ}
    (h : LeftOut a b q u v l t) (h' : LeftOut a b q u v t r) :
    LeftOut a b q u v l r := by
  intro i hl hr
  rcases lt_or_ge i t with hi|hi
  · exact h _ hl hi
  · exact h' _ hi hr

def inspectD (A C u v l k c : ℕ) :=
  withCode (traverse (reverseD A C u v) 2 k (1+2*l)) c

theorem inspectD_spec {a b q u v l k c : ℕ}
    (hc : inspectD (A5 a b q) (C5 a b q) u v l k c = true) :
    LeftOut a b q u v l (l+2^k) := by
  have h' := testResult (traverse_spec (len := 2) (reverseD_spec a b q u v) k (1+2*l)) hc
  intro i hl hr
  have ht := h' (i-l) (by omega)
  rwa [show 1+2*l+2*(i-l) = 1+2*i by omega] at ht

theorem LeftOut.close {a b q u v r lo hi u₁ v₁ : ℕ}
    (h : LeftOut a b q u v 0 r) (h₀ : 0 < lo) (h₁ : 0 < u₁)
    (hu : u ≤ u₁) (hv : v₁ ≤ v)
    (hs : Alpha.allowance (A5 a b q) (C5 a b q) lo u₁ v₁ ≤ 2*r) :
    Closed a b q lo hi u₁ v₁ := by
  intro y z w hf hr _ hl hh
  have ht := (hf.allowance h₀ hr h₁ hl hh).trans hs
  obtain ⟨i,he⟩ := hf.alpha_odd
  exact h i (Nat.zero_le _) (by omega) y z w hf (hu.trans hl) (hh.trans hv) (by omega)

end
end Zed12
end

section
namespace Zed12.Roll

theorem below {a b q y z w : ℕ} (h : Frame a b q y z w)
    {x t : ℕ} (he : Grid.Void a b x t)
    (hx : max b (C4 a b/(C4 a b-A4 a b))+1 = x)
    (ht : (4*C4 a b-1)/(C4 a b-A4 a b)+1 = t) : False := by
  have hd : 0 < C4 a b-A4 a b :=
    Nat.pos_of_mul_pos_right ((Nat.zero_le _).trans_lt h.fifth.lo)
  apply he q y z w h
  · rw [← hx]
    apply Nat.add_one_le_iff.mpr
    exact max_lt h.fifth.grow
      ((Nat.div_lt_iff_lt_mul hd).mpr ((h.fifth.lo).trans_eq (Nat.mul_comm _ _)))
  · rw [← ht,Nat.lt_add_one_iff,Nat.le_div_iff_mul_le hd,Nat.mul_comm q]
    exact Nat.le_sub_one_of_lt h.fifth.hi

def Special (q : ℕ) := ∀ y z w, Frame 17 257 q y z w → False

theorem start (p : Special 65537) (r : Special 65539) (s : Special 65543)
    (d : Grid.Void 17 257 65544 262144) : Grid.Void 17 257 65537 262144 := by
  intro q y z w h hx ht
  by_cases he : 65544 ≤ q
  · exact d q y z w h he ht
  have ho := Nat.odd_iff.mp h.fifth.odd
  have hn := h.avoidsQ.1
  have hq : q = 65537 ∨ q = 65539 ∨ q = 65543 := by omega
  rcases hq with rfl|rfl|rfl
  · exact p _ _ _ h
  · exact r _ _ _ h
  · exact s _ _ _ h

set_option maxHeartbeats 1200000 in
theorem empty (p : Special 65537) (r : Special 65539) (s : Special 65543)
    (d257 : Grid.Void 17 257 65544 262144)
    (d263 : Grid.Void 17 263 9582 38327)
    (d269 : Grid.Void 17 269 5278 21111)
    (d277 : Grid.Void 17 277 3365 13459)
    (d283 : Grid.Void 17 283 2674 10696)
    (d293 : Grid.Void 17 293 2021 8082)
    (d313 : Grid.Void 17 313 1402 5606)
    (d317 : Grid.Void 17 317 1327 5305)
    (d337 : Grid.Void 17 337 1062 4248)
    (d347 : Grid.Void 17 347 974 3894)
    (d349 : Grid.Void 17 349 958 3832)
    (d353 : Grid.Void 17 353 929 3716)
    (d359 : Grid.Void 17 359 890 3560)
    (d367 : Grid.Void 17 367 845 3377)
    (d373 : Grid.Void 17 373 814 3256)
    (d379 : Grid.Void 17 379 787 3147)
    (d383 : Grid.Void 17 383 771 3081)
    (d389 : Grid.Void 17 389 747 2988)
    (d397 : Grid.Void 17 397 719 2876)
    (d97 : Grid.Void 19 97 9217 36864)
    (d103 : Grid.Void 19 103 1399 5596)
    : ∀ a b q y z w, ¬ Frame a b q y z w := by
  intro a b q y z w h
  rcases h.permit.2 with ⟨rfl,he⟩ | ⟨rfl,rfl|rfl⟩
  · simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact below h (start p r s d257) (by decide) (by decide)
    · exact below h d263 (by decide) (by decide)
    · exact below h d269 (by decide) (by decide)
    · exact below h d277 (by decide) (by decide)
    · exact below h d283 (by decide) (by decide)
    · exact below h d293 (by decide) (by decide)
    · exact below h d313 (by decide) (by decide)
    · exact below h d317 (by decide) (by decide)
    · exact below h d337 (by decide) (by decide)
    · exact below h d347 (by decide) (by decide)
    · exact below h d349 (by decide) (by decide)
    · exact below h d353 (by decide) (by decide)
    · exact below h d359 (by decide) (by decide)
    · exact below h d367 (by decide) (by decide)
    · exact below h d373 (by decide) (by decide)
    · exact below h d379 (by decide) (by decide)
    · exact below h d383 (by decide) (by decide)
    · exact below h d389 (by decide) (by decide)
    · exact below h d397 (by decide) (by decide)
  · exact below h d97 (by decide) (by decide)
  · exact below h d103 (by decide) (by decide)

end Zed12.Roll
end

namespace Zed12.Roll

def c257_181927 : ℕ := 0x188988005e0457f59aa82ba0017dab0005bf917f0000000000188a00005e07b7e59aa82ba0017db88005bf5d7e0000000000188a28005e08f7d59aa82ba0017dbe0005bf497d0000000000188a48005e09d7c59aa82ba0017dc10005bf3d7c0000000000188a88005e0b97b59aa82ba0017dc88005bf217b0000000000188a98005e0c17a59aa82ba0017dca8005bf197a0000000000188b10005e0f77959aa82ba0017dd88005bee5790000000000188b80005e1297859aa82ba0017de50005beb5780000000000188c68005e1957759aa82ba0017e008005be4d770000000000188c90005e1a57659aa82ba0017e050005be3d760000000000188cc0005e1b97559aa82ba0017e0a0005be29750000000000188d18005e1e37459aa82ba0017e148005be01740000000000188d50005e1fd7359aa82ba0017e1b0005bde9730000000000188d60005e2057259aa82ba0017e1d0005bde1720000000000188d80005e2117159aa82ba0017e208005bdd5710000000000188e08005e24f7059aa82ba0017e308005bd99700000000000188f68005e2f16f59aa82ba0017e5a0005bcfd6f0000000000188fa0005e30b6e59aa82ba0017e600005bce56e0000000000189068005e3656d59aa82ba0017e778005bc8d6d0000000000189098005e37b6c59aa82ba0017e7d0005bc796c0000000000189140005e3c56b59aa82ba0017e900005bc316b0000000000189190005e3eb6a59aa82ba0017e998005bc0d6a0000000000189198005e3ef6959aa82ba0017e9a8005bc096900000000001891c8005e4056859aa82ba0017ea00005bbf5680000000000189208005e4216759aa82ba0017ea78005bbd9670000000000189220005e42d6659aa82ba0017eaa8005bbcd6600000000001892c0005e4756559aa82ba0017ebd0005bb89650000000000189318005e49f6459aa82ba0017ec78005bb616400000000001893a8005e4dd6359aa82ba0017ed78005bb256300000000001893c0005e4e96259aa82ba0017eda8005bb19620000000000189430005e51b6159aa82ba0017ee78005bae9610000000000189558005e5a16059aa82ba0017f098005ba69600000000000189590005e5bb5f59aa82ba0017f100005ba515f00000000001895e0005e5e15e59aa82ba0017f198005ba2d5e0000000000189668005e61f5d59aa82ba0017f298005b9f15d0000000000189670005e6235c59aa82ba0017f2b0005b9ed5c0000000000189688005e62b5b59aa82ba0017f2d0005b9e55b0000000000189730005e6775a59aa82ba0017f400005b99d5a0000000000189798005e6a95959aa82ba0017f4d0005b9915900000000001897d8005e6c75859aa82ba0017f548005b9ad580000000000189810005e6df5759aa82ba0017f5b0005b9c55700000000001898b0005e7275659aa82ba0017f6d0005ba095600000000001898c8005e7335559aa82ba0017f708005ba15550000000000189978005e7835459aa82ba0017f850005ba61540000000000189998005e78f5359aa82ba0017f880005ba6d530000000000189a20005e7cf5259aa82ba0017f980005baa9520000000000189a50005e7e35159aa82ba0017f9d8005babd510000000000189a68005e7f15059aa82ba0017fa08005bac9500000000000189ad8005e8234f59aa82ba0017fad8005baf94f0000000000189af8005e82f4e59aa82ba0017fb10005bb054e0000000000189b18005e8414d59aa82ba0017fb50005bb154d0000000000189b38005e84d4c59aa82ba0017fb88005bb214c0000000000189b50005e8594b59aa82ba0017fbb8005bb2d4b0000000000189ba8005e87f4a59aa82ba0017fc50005b7ad4a0000000000189bd8005e8954959aa82ba0017fca8005b799490000000000189be0005e8994859aa82ba0017fcb8005b795480000000000189c78005e8e14759aa82ba0017fde0005b751470000000000189cf8005e9174659aa82ba0017fec0005b71d460000000000189db0005e96b4559aa82ba00180018005b6cd450000000000189df0005e9894459aa82ba00180090005b6b1440000000000189e00005e9914359aa82ba001800b0005b6a9430000000000189e08005e9954259aa82ba001800c8005b6a5420000000000189e78005e9c74159aa82ba00180190005b675410000000000189e90005e9d14059aa82ba001801b8005b66d400000000000189ec8005e9e93f59aa82ba00180220005b6553f0000000000189f08005ea073e59aa82ba00180298005b6393e0000000000189f78005ea393d59aa82ba00180368005b6093d0000000000189f90005ea473c59aa82ba00180398005b5fd3c0000000000189fa0005ea4f3b59aa82ba001803b8005b5f53b0000000000189fb0005ea533a59aa82ba001803d0005b5f13a0000000000189fc0005ea5b3959aa82ba001803f0005b5e939000000000018a0a8005eac53859aa82ba001805a0005b58538000000000018a0c0005ead13759aa82ba001805d0005b57937000000000018a118005eaf73659aa82ba00180670005b55536000000000018a130005eb053559aa82ba001806a0005b54935000000000018a180005eb273459aa82ba00180730005b52934000000000018a1d0005eb4d3359aa82ba001807c8005b50533000000000018a1f0005eb593259aa82ba00180800005b4f932000000000018a2b8005ebb53159aa82ba00180978005b4a131000000000018a2f0005ebcf3059aa82ba001809e0005b48930000000000018a380005ec0f2f59aa82ba00180ae8005b44d2f000000000018a400005ec4b2e59aa82ba00180bd8005b4152e000000000018a420005ec572d59aa82ba00180c08005b4092d000000000018a438005ec632c59aa82ba00180c40005b3fd2c000000000018a460005ec752b59aa82ba00180c88005b3ed2b000000000018a490005ec892a59aa82ba00180cd8005b3d92a000000000018a5a8005ed092959aa82ba00180ee0005b36129000000000018a5c0005ed152859aa82ba00180f18005b35528000000000018a620005ed412759aa82ba00180fc8005b32d27000000000018a668005ed632659aa82ba00181050005b30d26000000000018a6a8005ed7f2559aa82ba001810c8005b2f125000000000018a6d8005ed952459aa82ba00181120005b2dd24000000000018a6f8005eda12359aa82ba00181158005b2d123000000000018a748005edc92259aa82ba001811f0005b2ad22000000000018a750005edcd2159aa82ba00181200005b2a921000000000018a7a8005edf32059aa82ba001812a0005b28520000000000018a7d8005ee071f59aa82ba001812f8005b2711f000000000018a850005ee3f1e59aa82ba001813d8005b23d1e000000000018a860005ee471d59aa82ba001813f8005b2351d000000000018a870005ee4b1c59aa82ba00181410005b2311c000000000018a8c0005ee731b59aa82ba001814a8005b20d1b000000000018a8f0005ee871a59aa82ba00181500005b1f91a000000000018a988005eecb1959aa82ba00181618005b1b919000000000018a9d8005eef11859aa82ba001816b0005b19518000000000018ab80005efb11759aa82ba001819c0005b0e117000000000018abb0005efc71659aa82ba00181a18005b0cd16000000000018ac48005f00b1559aa82ba00181b30005b08d15000000000018ac98005f0311459aa82ba00181bd0005b06914000000000018ad00005f0611359aa82ba00181c90005b03d13000000000018ad58005f0871259aa82ba00181d30005b01912000000000018ad60005f08b1159aa82ba00181d40005b01511000000000018ae00005f0d51059aa82ba00181e68005afd110000000000018ae78005f10b0f59aa82ba00181f48005af9d0f000000000018aed0005f1330e59aa82ba00181fe8005af790e000000000018af18005f1550d59aa82ba00182078005af590d000000000018af88005f1870c59aa82ba00182148005af290c000000000018afc8005f1a10b59aa82ba001821b0005af110b000000000018afe8005f1b30a59aa82ba001821f8005af010a000000000018b018005f1c90959aa82ba00182250005aeed09000000000018b020005f1cd0859aa82ba00182260005aee908000000000018b0e0005f2230759aa82ba001823c0005ae9907000000000018b150005f2550659aa82ba00182490005ae6906000000000018b170005f2630559aa82ba001824c8005ae5d05000000000018b190005f2730459aa82ba00182508005ae4d04000000000018b220005f2b30359aa82ba00182610005ae3f03000000000018b240005f2c10259aa82ba00182648005ae4b02000000000018b258005f2cd0159aa82ba00182678005ae5701000000000018b270005f2d70059aa82ba001826a0005ae5f00000000000018b288005f2e2ff59aa82ba001826d0005ae6aff000000000018b3a8005f362fe59aa82ba001828e0005aee2fe000000000018b3e8005f382fd59aa82ba00182960005aefefd000000000018b3f8005f38afc59aa82ba00182980005af06fc000000000018b418005f396fb59aa82ba001829b8005af12fb000000000018b430005f3a4fa59aa82ba001829e8005af1efa000000000018b478005f3c2f959aa82ba00182a68005af3af9000000000018b490005f3cef859aa82ba00182a98005af46f8000000000018b518005f40af759aa82ba00182b90005af7ef7000000000018b520005f40ef659aa82ba00182ba0005af82f6000000000018b5c0005f458f559aa82ba00182cd0005afc6f5000000000018b5e0005f466f459aa82ba00182d00005afd2f4000000000018b620005f484f359aa82ba00182d80005afeef3000000000018b640005f490f259aa82ba00182db0005ac54f2000000000018b650005f498f159aa82ba00182dd8005ac4cf1000000000018b6b0005f4c4f059aa82ba00182e88005ac24f0000000000018b6c0005f4ccef59aa82ba00182ea8005ac1cef000000000018b720005f4f8ee59aa82ba00182f58005abf4ee000000000018b768005f51aed59aa82ba00182fe8005abd4ed000000000018b7b0005f538ec59aa82ba00183060005abb8ec000000000018b7c8005f546eb59aa82ba00183098005abaceb000000000018b818005f568ea59aa82ba00183120005ab8cea000000000018b840005f578e959aa82ba00183168005ab7ce9000000000018b8a8005f5a8e859aa82ba00183230005ab50e8000000000018b8e8005f5c6e759aa82ba001832a8005ab34e7000000000018b8f8005f5d0e659aa82ba001832c8005ab2ce6000000000018b908005f5d4e559aa82ba001832e0005ab28e5000000000018b930005f5eae459aa82ba00183338005ab14e4000000000018b978005f608e359aa82ba001833b0005aaf8e3000000000018b9c0005f62ae259aa82ba00183440005aad8e2000000000018b9e8005f63ce159aa82ba00183488005aac8e1000000000018ba08005f648e059aa82ba001834b8005aabce0000000000018ba38005f65edf59aa82ba00183510005aaa8df000000000018ba50005f66ade59aa82ba00183548005aa9cde000000000018bbc8005f714dd59aa82ba001837f8005aa00dd000000000018bbe0005f720dc59aa82ba00183830005a9f4dc000000000018bc58005f754db59aa82ba00183900005a9c4db000000000018bc60005f758da59aa82ba00183918005a9c0da000000000018bc90005f76ed959aa82ba00183970005a9acd9000000000018bcd0005f78cd859aa82ba001839e8005a990d8000000000018bd00005f7a2d759aa82ba00183a40005a97cd7000000000018bd20005f7b0d659aa82ba00183a78005a970d6000000000018bd40005f7c0d559aa82ba00183ac0005a960d5000000000018bdf0005f80ed459aa82ba00183c00005a918d4000000000018be08005f81cd359aa82ba00183c30005a90cd3000000000018be38005f832d259aa82ba00183c88005a8f8d2000000000018bef0005f884d159aa82ba00183de0005a8acd1000000000018c030005f914d059aa82ba00184028005a828d0000000000018c040005f91ccf59aa82ba00184048005a820cf000000000018c0d8005f962ce59aa82ba00184168005a7e0ce000000000018c0e8005f96acd59aa82ba00184188005a7d8cd000000000018c130005f988cc59aa82ba00184208005a7bccc000000000018c148005f996cb59aa82ba00184240005a7b0cb000000000018c160005f99eca59aa82ba00184260005a7a8ca000000000018c268005fa18c959aa82ba00184450005a738c9000000000018c370005fa8ec859aa82ba00184630005a6ccc8000000000018c388005fa9cc759aa82ba00184668005a6c0c7000000000018c3a8005faa8c659aa82ba001846a0005a6b4c6000000000018c3d8005fabec559aa82ba001846f8005a6a0c5000000000018c418005fadcc459aa82ba00184778005a684c4000000000018c430005fae6c359aa82ba00184798005a67cc3000000000018c468005fb00c259aa82ba00184800005a664c2000000000018c4a8005fb1ec159aa82ba00184880005a648c1000000000018c520005fb52c059aa82ba00184958005a618c0000000000018c550005fb68bf59aa82ba001849b0005a604bf000000000018c588005fb82be59aa82ba00184a18005a5ecbe000000000018c5b0005fb94bd59aa82ba00184a60005a5dcbd000000000018c5e8005fbaebc59aa82ba00184ad0005a5c4bc000000000018c678005fbf0bb59aa82ba00184bd8005a588bb000000000018c700005fc2cba59aa82ba00184cd8005a550ba000000000018c708005fc32b959aa82ba00184ce8005a54cb9000000000018c720005fc3ab859aa82ba00184d08005a544b8000000000018c790005fc6eb759aa82ba00184de0005a514b7000000000018c798005fc72b659aa82ba00184df0005a510b6000000000018c7c8005fc88b559aa82ba00184e48005a4fcb5000000000018c7f0005fc9ab459aa82ba00184e90005a4ecb4000000000018c8a0005fce8b359aa82ba00184fd8005a4a4b3000000000018c8d0005fcfeb259aa82ba00185030005a490b2000000000018c940005fd34b159aa82ba00185108005a460b1000000000018c9f0005fd82b059aa82ba00185248005a418b0000000000018ca10005fd90af59aa82ba00185280005a40caf000000000018ca30005fda0ae59aa82ba001852c8005a3fcae000000000018ca50005fdaead59aa82ba00185300005a3f0ad000000000018cb30005fe12ac59aa82ba00185498005a394ac000000000018cba0005fe48ab59aa82ba00185570005a364ab000000000018cc00005fe74aa59aa82ba00185628005a33caa000000000018cc20005fe80a959aa82ba00185658005a330a9000000000018cc98005feb6a859aa82ba00185730005a300a8000000000018ccc8005fecca759aa82ba00185788005a2eca7000000000018cce0005fed8a659aa82ba001857c0005a2e0a6000000000018cd38005ff00a559aa82ba00185860005a2bca5000000000018cd98005ff2ca459aa82ba00185918005a2c6a4000000000018cde8005ff50a359aa82ba001859a8005a2e6a3000000000018ce08005ff5ca259aa82ba001859e0005a2f2a2000000000018ce58005ff84a159aa82ba00185a80005a316a1000000000018ce68005ff88a059aa82ba00185a90005a31aa0000000000018cef8005ffca9f59aa82ba00185ba0005a3569f000000000018cf28005ffe09e59aa82ba00185bf8005a36a9e000000000018cf50005fff29d59aa82ba00185c40005a37a9d000000000018d00000600429c59aa82ba00185d88005a3c29c000000000018d018006004e9b59aa82ba00185db8005a3ce9b000000000018d0a0006008c9a59aa82ba00185eb8005a4069a000000000018d0a800600909959aa82ba00185ec8005a40a99000000000018d0e000600a69859aa82ba00185f28005a41e98000000000018d12000600c69759aa82ba00185fa0005a43a97000000000018d17000600e89659aa82ba00186030005a45a96000000000018d228006013c9559aa82ba00186188005a4a695000000000018d2e800601969459aa82ba001862f0005a4f694000000000018d38800601dc9359aa82ba00186418005a53693000000000018d39800601e49259aa82ba00186438005a53e92000000000018d410006021a9159aa82ba00186510005a57091000000000018d4a0006025c9059aa82ba00186620005a5ac90000000000018d4c0006026a8f59aa82ba00186658005a5b88f000000000018d50000602888e59aa82ba001866d8005a5d48e000000000018d628006030e8d59aa82ba001868f8005a64c8d000000000018d65800603248c59aa82ba00186950005a6608c000000000018d66000603288b59aa82ba00186960005a6648b000000000018d6f0006036a8a59aa82ba00186a70005a6a28a000000000018d70800603748959aa82ba00186a98005a6aa89000000000018d76800603a08859aa82ba00186b50005a6d288000000000018d7b800603c48759aa82ba00186be0005a6f287000000000018d84800604068659aa82ba00186cf0005a72e86000000000018ca4800604248559aa82ba00186d70005a74a85000000000018cad800604488459aa82ba00186e00005a76c84000000000018cb8000604708359aa82ba00186ea0005a79083000000000018ccb000604b88259aa82ba00186fc8005a7d082000000000018ccd000604c08159aa82ba00186fe8005a7d881000000000018cdb000604f68059aa82ba001870c0005a80880000000000018cde800605047f59aa82ba001870f8005a8167f000000000018ce6800605227e59aa82ba00187178005a8327e000000000018cec800605387d59aa82ba001871d8005a8467d000000000018cf0000605467c59aa82ba00187208005a8527c000000000018cfe0006057c7b59aa82ba001872e8005a8827b000000000018cff000605807a59aa82ba001872f8005a8867a000000000018d16800605d87959aa82ba00187468005a8d879000000000018d32800606447859aa82ba00187618005a93878000000000018d36000606527759aa82ba00187650005a94477000000000018d3e000606707659aa82ba001876d0005a96276000000000018d450006068c7559aa82ba00187740005a97a75000000000018d59000606d67459aa82ba00187878005a9be74000000000018d76000607467359aa82ba00187a40005aa2473000000000018d78800607507259aa82ba00187a60005aa2c72000000000018d79800607547159aa82ba00187a70005aa3071000000000018d7f8006076a7059aa82ba00187ad0005aa4470000000000018d878006078a6f59aa82ba00187b50005aa626f000000000018da2800607f06e59aa82ba00187cf0005aabe6e000000000018dbc000608526d59aa82ba00187e88005ab186d000000000018dbf800608606c59aa82ba00187ec0005ab246c000000000018dc5800608766b59aa82ba00187f18005ab386b000000000018dca000608886a59aa82ba00187f60005ab4a6a000000000018de2800608e66959aa82ba001880e0005ab9e69000000000018de5000608f06859aa82ba00188108005aba868000000000018ded000609106759aa82ba00188188005abc467000000000018df08006091c6659aa82ba001881c0005abd066000000000018df48006092a6559aa82ba001881f8005abdc65000000000018dfa000609406459aa82ba00188250005abf064000000000018dff000609526359aa82ba00188298005ac0063000000000018e02800609606259aa82ba001882d0005ac0e62000000000018e16800609ac6159aa82ba00188408005ac5261000000000018e17800609b06059aa82ba00188420005ac5660000000000018e3380060a1c5f59aa82ba001885d8005acb85f000000000018e3700060a2a5e59aa82ba00188610005acc45e000000000018e3a80060a385d59aa82ba00188640005acd25d000000000018e3d00060a405c59aa82ba00188668005acda5c000000000018e4b00060a765b59aa82ba00188748005ad0a5b000000000018e4e80060a845a59aa82ba00188780005ad165a000000000018e5c80060aba5959aa82ba00188858005ad4859000000000018e5e00060abe5859aa82ba00188868005ad4c58000000000018e6380060ad45759aa82ba001888c8005ad6057000000000018e6880060ae65659aa82ba00188910005ad7056000000000018e6e80060afe5559aa82ba00188970005ad8655000000000018e7200060b0a5459aa82ba001889a8005ad9254000000000018e7d80060b385359aa82ba00188a60005adba53000000000018e8000060b405259aa82ba00188a80005adc252000000000018e8700060b5c5159aa82ba00188af0005addc51000000000018e9480060bbe5059aa82ba00188c88005ae3650000000000018ea000060c104f59aa82ba00188dd0005ae804f000000000018eaf00060c7c4e59aa82ba00188f88005aee24e000000000018eb800060cc04d59aa82ba001890a0005af204d000000000018ebf00060cf24c59aa82ba00189170005af4c4c000000000018ec180060d044b59aa82ba001891b8005af5c4b000000000018ec500060d1e4a59aa82ba00189228005af764a000000000018ec880060d364959aa82ba00189280005af8a49000000000018ed400060d8c4859aa82ba001893e0005afd848000000000018edd80060dd04759aa82ba001894f8005b01647000000000018ee100060dea4659aa82ba00189568005b02e46000000000018ee280060df44559aa82ba00189588005b03645000000000018ee880060e204459aa82ba00189640005b06044000000000018eea00060e2a4359aa82ba00189668005b06843000000000018eea80060e2e4259aa82ba00189678005b06c42000000000018ef380060e6e4159aa82ba00189780005b0a641000000000018ef500060e7c4059aa82ba001897b8005b0b240000000000018efd80060eb63f59aa82ba001898a8005b0e83f000000000018f0080060ecc3e59aa82ba00189900005b0fc3e000000000018f0600060ef63d59aa82ba001899a8005b1223d000000000018f0e00060f303c59aa82ba00189a98005b1583c000000000018f1100060f483b59aa82ba00189af8005b16c3b000000000018f1580060f683a59aa82ba00189b78005b1883a000000000018f1880060f7e3959aa82ba00189bd8005b19e39000000000018f1a80060f8c3859aa82ba00189c10005b1aa38000000000018f2280060fc63759aa82ba00189d00005b1e037000000000018f2d800610143659aa82ba00189e40005b22636000000000018f358006104e3559aa82ba00189f30005b25c35000000000018f3e8006108e3459aa82ba0018a030005b29634000000000018f3f000610923359aa82ba0018a048005b29a33000000000018f400006109c3259aa82ba0018a068005b2a232000000000018f44800610bc3159aa82ba0018a0f0005b2be31000000000018f48800610d83059aa82ba0018a160005b2d830000000000018f4b800610ee2f59aa82ba0018a1b8005b2ec2f000000000018f500006110e2e59aa82ba0018a238005b30a2e000000000018f51000611162d59aa82ba0018a260005b3122d000000000018f53000611242c59aa82ba0018a298005b31e2c000000000018f55000611322b59aa82ba0018a2d0005b32a2b000000000018f57800611442a59aa82ba0018a318005b33c2a000000000018f60800611882959aa82ba0018a430005b37a29000000000018f64800611a42859aa82ba0018a4a0005b39228000000000018f6a000611ce2759aa82ba0018a548005b3b827000000000018f6d800611e42659aa82ba0018a5a8005b3cc26000000000018f6f000611f22559aa82ba0018a5e0005b3d825000000000018f73800612122459aa82ba0018a660005b3f624000000000018f78800612362359aa82ba0018a6f8005b41623000000000018f7a800612442259aa82ba0018a730005b42422000000000018f7f000612642159aa82ba0018a7b0005b44021000000000018f820006127a2059aa82ba0018a810005b45620000000000018f88800612a81f59aa82ba0018a8c8005b47e1f000000000018f8a000612b61e59aa82ba0018a900005b48c1e000000000018f93000612f61d59aa82ba0018aa08005b4c61d000000000018f93800612fa1c59aa82ba0018aa18005b4ca1c000000000018f9e800613481b59aa82ba0018ab58005b5101b000000000018fa2800613681a59aa82ba0018abd8005b52e1a000000000018fa4800613761959aa82ba0018ac10005b53a19000000000018fb0000613c81859aa82ba0018ad68005b58418000000000018fb5800613f21759aa82ba0018ae10005b5aa17000000000018fc1000614441659aa82ba0018af60005b5f616000000000018fc20006144e1559aa82ba0018af80005b5fe15000000000018fc40006145a1459aa82ba0018afc0005b60a14000000000018fcb800614921359aa82ba0018b0a0005b63c13000000000018fd5000614d61259aa82ba0018b1b8005b67a12000000000018fd6000614dc1159aa82ba0018b1c8005b67e11000000000018fd9000614f21059aa82ba0018b228005b69410000000000018fdb800615040f59aa82ba0018b270005b6a40f000000000018fe50006154a0e59aa82ba0018b388005b6e40e000000000018fe7000615580d59aa82ba0018b3c0005b6f00d000000000018fec0006157c0c59aa82ba0018b458005b7120c000000000018fee8006158e0b59aa82ba0018b4a8005b7220b000000000018ff1800615a60a59aa82ba0018b500005b7360a000000000018ffb000615ea0959aa82ba0018b620005b77609000000000018ffb800615ee0859aa82ba0018b630005b77a08000000000018fff000616060759aa82ba0018b690005b78e07000000000019004800616300659aa82ba0018b738005b7b406000000000019005000616340559aa82ba0018b748005b7b80500000000001900b0006165e0459aa82ba0018b7f0005b7de0400000000001900e800616780359aa82ba0018b868005b7f603000000000019018000616be0259aa82ba0018b980005b83602000000000019020000616f40159aa82ba0018ba60005b868010000000000190250006171a0059aa82ba0018baf8005b88a00
def c269_7127 : ℕ := 0x4226dc820004b2000011630930000000000029a9000066e6934226dc820004b3280011694920000000000029b600006700924226dc820004b8f80011886910000000000029f800006782914226dc820004b9c000118ca90000000000002a0100006794904226dc820004baf0001192e8f000000000002a0e800067ae8f4226dc820004c0e00011b2c8e000000000002a51800068328e4226dc820004c2100011b928d000000000002a5f8000684e8d4226dc820004c6180011cec8c000000000002a8d000068a88c4226dc820004c6e80011d328b000000000002a96800068ba8b439736820004c9c000118648a0000000000032a40000c7ae8a000000000002ab6800068fa8a439736820004cbd00011910890000000000032c10000c82089000000000002ace0000692689439736820004cc380011932880000000000032c68000c83688000000000002ad28000693088439736820004cff80011a6a870000000000032fb8000c90687000000000002afd0000698487439736820004d3500011b828600000000000332a8000c9c086000000000002b23000069ce86439736820004d1880011ce4850000000000033668000caaa85000000000002b5300006a2c85439736820004d2c00011d2c840000000000033728000cad884000000000002b5c80006a4084439736820004dac00011efe830000000000033c10000cc0e83000000000002b9c00006abc83439736820004dca00011f6c820000000000033d38000cc5682000000000002baa80006ad8824397bc820004dfc00011d28814a08f09a00033f20000ccce810000000000033f20000ccce81000000000002bc300006b0a814397bc820004e5600011e6e804a08f09a000342a0000cdaa8000000000000342a0000cdaa80000000000002bf000006b62804397bc820004e6b00011edc7f4a08f09a000343c8000cdf47f00000000000343c8000cdf47f000000000002bff00006b7e7f4397bc820004e8080011f4a7e4a08f09a000344f8000ce3e7e00000000000344f8000ce3e7e000000000002c0e00006b9c7e4397bc820004e9d00011fde7d4a08f09a00034688000cea07d0000000000034688000cea07d000000000002c2280006bc47d4397bc820004eb28001204c7c4a08f09a000347b8000ceea7c0000000000034770000ceea7c000000000002c3180006be27c4397bc820004ec1000120967b4a08f09a00034880000cf1c7b0000000000034808000cf1c7b000000000002c3b80006bf67b4397bc820004eec000121767a4a08f09a00034ae8000cfb27a00000000000349d8000cfb27a000000000002c5a80006c327a4397bc820004f090001220c794a08f09a00034c80000d016790000000000034b08000d01679000000000002c6f00006c5c794397ea820004f1f0001227c784a09189a00034db0000d062780000000000034bf8000d06278000000000002c7e80006c7a784397ea820004f59800123ac774a09189a000350f0000d12e770000000000034e68000d12e77000000000002ca800006ccc774397ea820004f9c00012504764a09189a00035498000d214760000000000035128000d21476000000000002cd700006d28764397ea820004fa38001252a754a09189a00035500000d22e750000000000035178000d22e75000000000002cdc80006d32754397ea820004fb280012578744a09189a000355d8000d262740000000000035218000d26274000000000002ce700006d487443984482000500c80012116734b39409a00035ad0000d39a73000000000002d2700006dc6734398448200050140001213e724b39409a00035b38000d3b672000000000002d2c80006dd0724398448200050700001230c714b39409a00036048000d4f271000000000002d6d80006e5071439844820005096800123ce704b39409a00036268000d57870000000000002d8900006e867043984482000506d800125586f4b39409a000366b8000d6866f000000000002dc000006ef26f000000000002dcb00006f086e000000000002dd080006f126d000000000002dec80006f4a6c000000000002e1400006f986b000000000002ed30000710e6a000000000002ede8000712669000000000002f080000717868000000000002f1a0000719a67000000000002f26000071b266000000000002f810000726665000000000002f870000727264000000000002fa6000072ae63000000000002fbe800072de62000000000002fd18000730461000000000002ff0800073406000000000000303c800073d65f000000000003062800074225e0000000000030b0000074ba5d0000000000030c4000074e05c0000000000030f20000753a5b0000000000030ff000075545a000000000003156000076005900000000000316a000076285800000000000317780007642570000000000031a7800076a0560000000000031ca000076e455000000000003232800077b05400000000000325c80007804530000000000032a400007890520000000000032fb0000793c51000000000003311000079685000000000000337900007a344f00000000000338080007a424e0000000000033c480007ac84d00000000000340200007b404c00000000000343800007bac4b00000000000348e00007c544a0000000000034ae0000b4904900000000000295f80007c92490000000000034ed8000b5624800000000000298e00007d10480000000000035678000b6f4470000000000029e780007e00470000000000035a18000b7b246000000000002a1200007e72460000000000035d38000b85645000000000002a3680007ed4450000000000035e40000b88e44000000000002a4300007ef6440000000000035fd8000b8e043000000000002a5580007f2843000000000003cf18000f1d242000000000003bf80000edec42000000000003a820000e814420000000000039888000e42e4200000000000388f0000e04842654c408400037190000da70420000000000037190000da7042654c4084000361f8000d68a42654c748400035260000d2a44200000000000361f8000b95042000000000002a6e80007f6a42654c4084000374d0000d36a41000000000003daa0000b9f841000000000002a9400007fce41654c0c8400039b10000d4fc40000000000003e230000bb4e40000000000002ae00000809a40654c0c8400039c38000d5403f000000000003e378000bb863f000000000002aec800080be3f654c0c8400039cd0000d5623e000000000003e418000bba43e000000000002af3000080ce3e654c0c8400039df8000d5a63d000000000003e560000bbde3d000000000002b00000080f03d654c0c8400039fc0000d60c3c000000000003e750000bc343c000000000002b13800081243c654c0c840003a3e8000d6fc3b000000000003ebd8000bd023b000000000002b41000081a03b654c0c840003ab18000d89e3a000000000003f3b8000be643a000000000002b90800082743a654c0c840003acf0000d90839000000000003f598000bebe39000000000002ba4800082aa39654c0c840003aec0000d97238000000000003efa0000bf1a38000000000002bb8800082e038000000000003f7a8000f5bc370000000000038510000c08837000000000002c0a000083ba37000000000003f908000f60e360000000000038640000c0c636000000000002c18000083e0360000000000040350000f888350000000000038f28000c29a35000000000002c80800084f8350000000000040408000f8b4340000000000038fc0000c2ba34000000000002c878000850c340000000000040e98000f70a3300000000000398e8000c49a33000000000002cf30000862c330000000000041008000f760320000000000039a28000c4dc32000000000002d0180008652320000000000041228000f7e2310000000000039c00000c53e31000000000002d170000868c310000000000041738000f91430000000000003a068000c62430000000000002d4a800087163000000000000418a0000f96c2f000000000003a1a8000c6662f000000000002d598000873e2f0000000000041490000f62e2e000000000003a578000c7302e000000000002d86000087b62e00000000000419b0000f7622d000000000003a9f0000c81c2d000000000002dba800088442d0000000000041b28000f7ba2c000000000003ab40000c8602c000000000002dca0000886c2c00000000000422a8000f9782b000000000003b1c8000c9b82b000000000002e168000893a2b00000000000424e8000f9fe2a000000000003b3c0000ca202a000000000002e2d800089782a49a9008400056908001518a290000000000042670000f5fe29000000000003b518000ca6629000000000002e3d800089a22949a90084000579c8001559c2800000000000432c0000f8ce28000000000003bfd8000cc9c28000000000002ebb80008af42849a9008400057be80015620270000000000043450000f92827000000000003c138000cce427000000000002ecb80008b202749a900840005836800157f22600000000000439d8000fa6c26000000000003c608000cde226000000000002f0480008bb82649a90084000589e80015986250000000000043ea0000fb8225000000000003ca38000cebe25000000000002f3580008c3c254ce9008400057a280015116240000000000044010000f76424000000000003cba0000cf0824000000000002f4600008c68244ce90084000581c000152e62300000000000444b8000f8a823000000000003d098000d00c23000000000002f8000008d04234ce9008400058858001547a2200000000000441c0000f9c022000000000003d4e0000d0ee22000000000002fb200008d8a224ce9008400058de000155cc2100000000000445d8000faae21000000000003d878000d1ac21000000000002fdc80008c08214e88cc8400059258001524c200000000000044920000f92220000000000003db68000d24420000000000002ffe80008c62204e88cc84000595b800153181f0000000000044ba0000f9b01f000000000003dd98000d2b81f00000000000301880008ca61f4e88cc840005991800153e41e0000000000044e20000fa401e000000000003dfd0000d32c1e00000000000303280008cea1e4e88cc8400059ec8001553a1d0000000000045258000fb301d000000000003e380000d3f01d00000000000305e00008d5c1d4e88cc840005a360001564e1c00000000000455b8000fbf21c000000000003e680000d48e1c00000000000308100008db81c4b4900840005968800153041b0000000000043e10000fce61b797ea89c0003fce0000f83e1b000000000003ea48000d5541b0000000000030ad00008e2c1b4b490084000597b000153481a0000000000043ee8000fd161a797ea89c0003fda8000f86e1a000000000003eb08000d57c1a0000000000030b600008e441a4b49008400059d7000154a4190000000000044318000fe0c19797ea89c00040190000f95e19000000000003eed8000d644190000000000030e300008eba194b4900840005a7f0001571c180000000000044ab8000ffce18797ea89c000408a8000fb1618000000000003f5c8000d7b21800000000000313480008f901800000000000425d0001025e17797ea89c00040978000f8ea17000000000003f690000d7da1700000000000313d80008fa8170000000000042fc800104c816797ea89c00041320000fb3a160000000000040008000d9cc160000000000031ac800090cc16797ea89c00042350000f7fe150000000000040670000db1e150000000000031f78000919215797ea89c00042d78000fa56140000000000041048000dd221400000000000326b000092c214797ea89c000437d8000fcbc130000000000041a50000df34130000000000032e1000093f813620c0c840005b070001672412797eec9c00040ef8000f7521200000000000422e0000e0f6120000000000033450000950012620c0c840005ba80001699e11797eec9c000415c8000f8ec1100000000000429d0000e26411000000000003396800095d611620c0c840005c9e00016d6610797eec9c00042030000fb62100000000000043478000e494100000000000034138000971e10620c0c840005cb280016db80f797eec9c00042110000fb960f0000000000043560000e4c20f00000000000341e0000973a0f63ac0c840005d1b00016a3a0e00000000000439e0000e5b00e000000000003453000097c60e63ac0c840005daf00016c780d0000000000044048000e7000d00000000000349e0000988c0d654c0c840005ef300016c2a0c0000000000044e50000e9e20c00000000000354280009a3c0c654c0c840005f3500016d260b0000000000045128000ea780b00000000000356400009a940b654c0c840005fa400016ece0a00000000000455f8000eb760a00000000000359c80009b280a654c40840005ffd80016adc0900000000000459d8000ec42090000000000035ca00009ba009654c4084000606e80016c84080000000000045eb8000ed420800000000000360300009c3608654c408400060b300016d860700000000000461b0000edde0700000000000362600009c9207654c408400060f800016e880600000000000464a8000ee7a0600000000000364900009cee06654c4084000619a000170e8050000000000046ba8000efec0500000000000369b00009dc6050000000000046eb0000f08c040000000000036be80009e240400000000000473d0000f198030000000000036fa80009ec2030000000000047d20000f3820200000000000376800009fe2020000000000048d18000f6ca010000000000038230000a1ce010000000000048e28000f7020000000000000382f8000a1ee00
def c263_10709 : ℕ := 0xc5050003032853000000000008ca08002246853603a0494000a32f0002219653587a0caa0008b37800208365300000000000734000018ef85300000000000c6238003078852000000000008d640002276052603a0494000a4170002248a52587a0caa0008bf900020b02520000000000073db000191005200000000000c6930003096a51000000000008db9000228aa51603a0494000a47b800225d251587a0caa0008c4c80020c365100000000000741e000191e25100000000000c7e380030f2650000000000008eb980022c9050603a0494000a5ab800229b050587a0caa0008d4a80020fe0500000000000074e98001948c5000000000000c854800311144f000000000008f1000022de04f603a0494000a61200022afe4f587a0caa0008da00002111c4f00000000000752e000195724f00000000000c8a0800306d84e603a0494000a938800234844e0000000000090bb000231a24e587a0caa0008dd980020c2e4e00000000000755b8001960c4e00000000000c8c68003077c4d603a0494000a95b800234f64d0000000000090d8800232144d587a0caa0008df600020c964d0000000000075728001965a4d00000000000cb58800312824c603a0494000abba80023cac4c0000000000092d4000239be4c587a0caa0008fe6800213aa4c00000000000770080019b924c00000000000cd3580031a7e4b603a0494000ad72000242424b00000000000944480023f4c4b587a0caa000914e000218ca4b00000000000782080019f5a4b00000000000cd5d80031b2c4a603a0494000ad97000242bc4a00000000000946380023fc44a587a0caa000916c800219384a00000000000783900019faa4a603a4494000aee8800261ee4900000000000957e00024a0249587a72aa00090420002291e490000000000079160001a29049603a4494000afa6000264784800000000000961c80024c6e48587a72aa00090da80022b62480000000000079920001a43248603a4494000b39180026d964700000000000986000024f6047587aa6aa00093168002312847000000000007a290001a43847603a4494000b51e800272dc460000000000099aa0002545a46587aa6aa0009453000235d846000000000007b280001a78c46603a4494000b7050002795045000000000009b3e00025a7445587aa6aa00095d780023b9645000000000007c610001aba045603ac494000b84f8002969644000000000009d18000264d244000000000007d358001ae6644603ac494000b9f480029c6c43000000000009e7780026a2843000000000007e440001b1ee43603ac494000ba4980029d9a42000000000009ebe80026b3e42000000000007e7b0001b2a442603b0494000bc5e0002b2544100000000000a0be0002700641000000000007ecd8001b3b841603b0494000bd0c0002b4ca4000000000000a14f8002723a40000000000007f3c8001b52a40603b0494000bfa50002be363f00000000000a37c00027aa23f0000000000080e40001bab03f603bc694000c3f48003094a3e00000000000a82d800289d63e0000000000082990001c0623e603bc694000c56e80030f223d00000000000a96c00028ea03d0000000000083878001c37e3d603bc694000c5fe0003115a3c00000000000a9e5000290723c0000000000083e20001c4ac3c603bc694000c6be800314563b00000000000aa87800292e23b00000000000845b8001c6423b603bc694000c750000316963a00000000000ab02000294ba3a0000000000084b70001c7743a00000000000adfb0002a06a390000000000085af0001cab03900000000000afa50002a6d2380000000000086ea8001cece3800000000000affb8002a81e3700000000000872a8001cfa23700000000000b07d8002aa143600000000000878a8001d0e43600000000000b1b08002aeb23500000000000886e0001d3dc3500000000000eac0800399363400000000000b7460002bdbe340000000000089fc0001d90c3400000000000eb6800039c043300000000000b7d18002bfd033000000000008a610001da5e3300000000000ec818003a0bc3200000000000b8bc0002c34e32000000000008b0b8001dc963200000000000ee108003a76c3100000000000ba090002c84231000000000008bfc8001dfbc3100000000000efe08003af323000000000000bb8c0002ce0430000000000008d150001e3643000000000000f2678003a5622f00000000000bfad8002e1ba2f000000000008ec38001e9002f00000000000f3f38003ab522e00000000000c0df8002e64e2e000000000008f9f0001ebde2e00000000000f63e0003b4622d00000000000c2b30002ed4e2d0000000000090ee0001f03c2d00000000000f7b68003ba862c00000000000c5cb0002f97a2c0000000000091d18001f3342c00000000000f8b40003beac2b00000000000c6a30002fcb62b00000000000926b0001f5342b00000000000f9740003c1ce2a00000000000c7468002ff282a0000000000092df0001f6b62a00000000000c90000030d54290000000000094180001facc2900000000000ca89800313482800000000000952f0001fe7028562a04940010bec000411202700000000000cecd00031500270000000000095800001ff7e27562a04940010fe4800420862600000000000d1cc80032062260000000000097958002067426562a0494001126680042a402500000000000d3b100032792250000000000098e680020ad8255c3a049400111a3800426ce2400000000000d818000340a224000000000009a9500021076245c3a049400112478004294a2300000000000d8970003428823000000000009aec8002119a23603a4494001188f800419fe2200000000000de5c800349462200000000000c5460003050a22000000000009c22000215a422603a44940011a3b800420382100000000000dfa900034e2a2100000000000c66a0003098021000000000009d028002189021603a44940011fb9800434ac2000000000000e3ee80035e3e2000000000000ca288003182420000000000009fe48002223020603ac494001248f80041e7c1f00000000000e89d000370d61f00000000000cdbd000322481f00000000000a0428002236c1f603ac494001282f80042b721e00000000000eb7180037b801e00000000000d03700032bea1e00000000000a222800229ac1e603ac494001294a80042f681d00000000000ec4e80037ec21d00000000000d0f800032eda1d00000000000a2b480022b941d603ac4940012a088004320e1c00000000000ece3000380f21c00000000000d17a000330d21c00000000000a31700022cdc1c603ac4940012ca980043b761b00000000000eef1000388ae1b00000000000d345800337ce1b00000000000a472800231661b603b04940012a49000431261a00000000000f29300039f701a00000000000d6b8000345721a00000000000a56f800234b21a603b04940012aaa000432801900000000000f2e08003a0981900000000000d6fc0003467a1900000000000a5a20002355c19603b0494001307a000447401800000000000f7880003b2521800000000000db0f000356541800000000000a8af00023f8a18603b8694001354d00043dc21700000000000ffd98003d2da1700000000000e0ab000370da1700000000000ab37000247fe17603b8694001375c000444ec160000000000101878003d9421600000000000e220800376901600000000000ac4c00024b9a16603b8694001389c000449441500000000001028c8003dd241500000000000e30380037a081500000000000acf380024dca15603bc69400135c30004b2cc14603b86940012a6f0004460e140000000000106300003eb701400000000000e678800387c21400000000000add5800250bc14603bc69400137040004b7aa13603b86940012ba400044a741300000000001073c8003ef721300000000000e76280038b561300000000000ae81000252f813603bc6940011ecc00043abe12000000000010eaf800403801200000000000ec29000395061200000000000b0510002590612603bc694001225a0004481c11000000000011207000410221100000000000ef0b0003a0301100000000000b2680002600011603bc69400122c10004499e10000000000011267800411901000000000000ef5e8003a1721000000000000b2a4800260ca10000000000011c91000442920f00000000000f6688003c68e0f00000000000b60400026c0c0f000000000011dc68004472e0e00000000000f7718003ca9a0e00000000000b6c200026e860e00000000001257a0004521c0d00000000000febc0003d4320d00000000000b883800274640d0000000000126be800456de0c00000000000ffd28003d8600c00000000000b947800276f20c000000000012a2e000463c40b0000000000102c68003e3b20b00000000000bb5a00027dde0b000000000012e6880047e280a0000000000104478003f3600a00000000000bc68800281640a000000000012fbf8004833c0900000000001056b0003f7cc0900000000000bd3580028410090000000000135e70004a52e08000000000010b0880040de00800000000000bf6200028b52084587b498001566580052ffa07000000000014bfe800510c6070000000000117fc800440be0700000000000c4c600029d50074587b498001591400053a5c06000000000014e7400051ae606000000000011a26800449240600000000000c63f8002a23e06482886980016883800540c4050000000000157950005158605000000000012a5b00047e2e0500000000000cbc40002b4aa05482886980016ca60005502004000000000015b490005245c04000000000012dbd00048b300400000000000ce010002bc2204482886980016e73800556d203000000000015ce680052ad403000000000012f36800490dc0300000000000cefb0002bf66034828da9800167630005454202000000000015dfc8005191c020000000000135b900049fb60200000000000cfa30002c196024828da98001692d80054bf401000000000015fa180051f94010000000000137408004a58a0100000000000d0a10002c4e6014828da980016d6e00055bde0000000000001638800052ef000000000000013ae30004b3620000000000000d2fd0002ccc600
def c283_3329 : ℕ := 0x4318187c000300c0000ba0e39781d3a7a000300c00008f2439604b9e900001ff40000769e39000000000002008000043d2394318187c000308e0000bca638781d3a7a000308e0000911038604b9e90000205f800078283800000000000205f0000448e384318187c00030a88000bd2e37781d3a7a00030a88000917437604b9e9000020758000787837000000000002070800044b4374318187c00031070000bf0e36781d3a7a0003107000092d836604b9e9000020c380007994360000000000020af8000453e364318187c00031300000bfe035781d3a7a00031300000937235604b9e9000020e500007a10350000000000020ca80004578354318187c000314b8000c06c34781d3a7a000314b800093da34604b9e9000020fc00007a62340000000000020dd000045a0344318187c00031598000c0b433781d3a7a00031598000941033604b9e90000210780007a8c330000000000020e6800045b4334a38187c000319f8000bbaa32781e1e7a000319f8000a1f2320000000000021150000461a324a38187c00032200000be2231781e1e7a00032200000a40a3100000000000216b000046d4314a38187c00032e10000c1d630781e1e7a00032e10000a72a300000000000021eb800047ec304ee8187c000332d8000bc942f00000000000221e8000485c2f4ee8187c000335c0000bd702e00000000000223d8000489e2e4ee8187c00033ca0000bf782d0000000000022870000493e2d4ee8187c00033b00000c0f42c0000000000022bc800049b22c4ee8627c00034830000b5f62b00000000000232a80004aa22b4ee8627c00034c38000b6d22a00000000000234c80004aec2a4ee8627c00034ef0000b7662900000000000236300004b1e294ee8627c00035898000b976280000000000023b400004bce284ee8627c00035e68000baf6270000000000023ef00004c4e274ee8627c00035f88000bb44260000000000023fb00004c68264ee8627c00036fa0000bfa4250000000000024a700004bde254ee9467c00035c40000c09a240000000000024cd00004c2e244ee9467c000360a8000c196230000000000024f380004c7e234ee9467c000366a0000c2e82200000000000252700004cec224ee9467c00036e40000c4962100000000000256980004d76215f4ae27c00035890000bee6205c3a0494000260a00008c88200000000000025ba80004e20205f4ae27c000367f8000c24a1f5c3a049400026b180008eea1f00000000000264580004f441f5f4ae27c00037660000c5741e5c3a0494000274e000091261e0000000000026c7800050561e5f4ae27c000383a0000c85e1d5c3a049400027de000093321d00000000000273f800051501d5f4b667c000367c8000c97c1c603a8494000291c80008fde1c000000000002606800051b01c5f4b667c00037368000cc261b603a849400029a4000091ae1b000000000002682800052961b5f4b667c00037880000cd501a603a849400029df8000927a1a0000000000026b8800052fa1a5f4b667c00037bf0000ce1a19603a84940002a0780009304190000000000026dd0000533e195f4b667c00038120000cf4a18603a84940002a44000093d218000000000002714800053a6185f4b667c00038d88000d22217603a84940002ad4800095c2170000000000027988000549a175f4b667c00039698000d43616603a84940002b3e8000972c160000000000027f90000554e16603b86940002a090000963a150000000000028ea8000570c15603b86940002a1e80009686140000000000028ff0000573214603b86940002a8a8000980213000000000002968000057f613603b86940002ae300009938120000000000029bd8000589412603b86940002b2600009a24110000000000029ff0000590c11603b86940002b5380009ac410000000000002a2b0000595e10603b86940002b6a80009b140f000000000002a41000059880f000000000002b8d00005a580e000000000002c4600005bdc0d000000000002da380005eb80c000000000002dd100005f180b000000000002e1680005faa0a000000000002dfb0000607009000000000002ed68000620608000000000002ff70000641e07000000000003050800064c406000000000003166000066c60500000000000325e800068a60400000000000332f80006a5c030000000000033e980006be20200000000000342880006c660100000000000350d00006e4600
def c269_6197 : ℕ := 0x500280013c3047000000000003ba40000a31e4700000000000503480013d1846000000000003bcd8000a38646000000000005100000140c445000000000003c768000a526450000000000051560001425444000000000003cbe0000a5d844000000000003d150000a6ae43000000000003d7c8000a7ae42000000000003df40000a8d641000000000003e310000a96c40000000000003e5e8000a9dc3f000000000003edb0000ab103e000000000003f490000ac203d000000000003f790000ac963c000000000003fc98000ad5e3b00000000000400b0000adfe3a00000000000405d0000aeca3900000000000406d8000aef23800000000000416b0000b164370000000000041c18000b23a360000000000042080000b2e8350000000000042960000b4463400000000000434b8000b608330000000000043830000b690320000000000044650000b8c03100000000000448b8000b91e3000000000000449e8000b94e2f0000000000044c58000b9ac2e0000000000045898000bb922d0000000000045ed8000bc882c00000000000467c0000bde82b0000000000047220000bf822a0000000000048370000c230290000000000048fd0000c4182800000000000496d0000c52e270000000000049b10000c5d626000000000004a520000c76425000000000004ac70000c88424000000000004b0e0000c93423000000000004bb60000cad222000000000004bff0000cb8621000000000004cc50000cd7020000000000004da90000cfa41f000000000004e450000d1241e000000000004eae0000d2281d000000000004fd68000d5041c0000000000050450000d6161b0000000000051258000d8401a00000000000517b0000d914190000000000055e30000e3f6180000000000056240000e498170000000000071790001c2de1600000000000576f8000e7ca160000000000075798001c7ca15000000000005b048000eeac1500000000000763f0001c3aa14000000000005b990000f0181400000000000773a0001c76413000000000005c560000f1e6130000000000077d28001c9aa12000000000005cc90000f2fe12562a828a000851c80020d34110000000000075b50001cbf411000000000005d3d8000f41c11562a828a00086b6000213801000000000000771b0001d16810000000000005e520000f6c010562a828a00087e10002181a0f0000000000078208001d5620f000000000005f1b8000f8ae0f562a828a000889700021ae80e0000000000078bf8001d7d00e000000000005f968000f9da0e584a828a000898d0002172e0d00000000000603c8000fb700d584a828a0008a4800021a040c0000000000060bb0000fca60c64da828a0008ceb00020db00b00000000000613a8000fdde0b64da828a0008f38800216380a0000000000062c30001019c0a64da828a00090cd00021c14090000000000063d00001043009690b088a000902b8002192c080000000000064b50001066008690b088a000914000021d2c070000000000065700001082807690b4a8a000921280021834060000000000065fe0001098406690b4a8a00094500002205e0500000000000678180010d3805690bd08a00096ec80022196040000000000086f1800210fc040000000000069448001118804690bd08a00098b880022808030000000000088678002173803000000000006a7b0001148003690c148a0009ae00002273a020000000000089ce8002162802000000000006bef8001180e02690c148a0009b808002297001000000000008a5c0002184c01000000000006c5c0001191801690c148a0009bd180022a8e00000000000008aa38002196000000000000006c930001199e00
def c359_1609 : ℕ := 0x5960000127c4200000000000059e00001294410000000000005a10000129e400000000000005a5800012aa3f0000000000005af800012c83e0000000000005b2800012d23d0000000000005b4000012d63c0000000000005c28000130c3b0000000000005c4000013143a0000000000005c50000131a390000000000005cf8000114c380000000000005d280001140370000000000005d400001138360000000000005df80001108350000000000005ec000010d4340000000000005f4000010b4330000000000005f8000010a432000000000000600800010b031000000000000608000010cc3000000000000060d800010e22f00000000000060e800010e62e000000000000611000010ee2d0000000000006188000110e2c00000000000061c0000111a2b000000000000622000011302a00000000000062a000011502900000000000063000001168280000000000006318000116c27000000000000637800011842600000000000064080000fa82500000000000064300000fae2400000000000064480000fb22300000000000064700000fba2200000000000064b00000fc62100000000000065000000fd820000000000000664800010181f0000000000006700000103c1e00000000000067f0000106a1d000000000000683800010781c000000000000691800010a41b000000000000699800010be1a00000000000069b000010c21900000000000069e800010cc180000000000006a3800010dc170000000000006b400001110160000000000006c980001154150000000000006e9800011b8140000000000006eb800011be130000000000006ef800011ca120000000000006f5800011de11000000000000708000012161000000000000070e0000122a0f0000000000007148000123e0e0000000000007240000126e0d00000000000072f000012920c00000000000073f800012c40b00000000000074b800012ea0a00000000000074d800012f20900000000000075280001302080000000000006fd000013600700000000000070700001378060000000000007120000139205000000000000736800013e80400000000000074980001416030000000000007590000143a02000000000000765000014560100000000000076d0000146a00
def m257_91367 : ℕ := 0x5b7b6d6d6da5b3b656c6d85afb5d6b6d65abb556a6d45a7b4d696d25a3b45686d059fb3d676ce59bb35666cc597b2d656ca593b25646c858fb1d636c658bb15626c4587b0d616c2583b05606c057fafd5f6be57baf55e6bc577aeb5ceb8d6fadb5aeb4d67acb58eb0d5fabb56eacd57aab54ea8d4fa9b52ea4d47a8b50ea0d3fa7b4ee9cd37a6b4ce98d2fa5b4ae94d27a4b48e90d1fa3b46e8cd17a2b44e88d0fa1b42e84d07a0b40e80cff9fb3ee7ccf79eb3ce78cef9db3ae734e19b93626a4d0999322624c09792e25a4b09592a2524a09392624a490919222424808f91e23a4708d91a2324608b91622a450899122224408790e21a4308590a2124208390620a410819022024007f8fe1fa3f07d8fa1f23e07b8f61ea3d0798f21e23c0778ee1da3b0758ea1d23a0738e61ca390718e21c23806f8de1ba3706d8da1b23606b8d61aa350698d21a2340678ce19a330658ca192320638c618a310618c21823005fabe97baf45e2bb975ae85cab896fadc5b2b5969ad059ab2963ac4582af95dab856aac957aac552a9951aa053aa694ba94522a3945a8850aa093fa7c4f29d939a704da9a933a644c29792da584aa94927a4c49291921a4047a8e91ba344628b915a2844a8890fa1c43285909a1041a82903a044027f8fd9f83ea7c8f79ec3d2798f19e03ba768eb9d43a2738e59c838a708df9bc3726d8d99b035a6a8d39a4342678cd99832a648c798c312618c19802fa5e8bb9742e25b8b59682ca588af95c2b2558a995029a528a39442824f89d93826a4c89792c2524989192023a4688b9142224388590820a4087f8fc1f23d8798f01da3a8738e41c23786d8d81aa348678cc192318618c017a2e85b8b41622b8558a814a2884f89c1322584989011a228438841021f83d8780ea1c83786c0d2198318600ba1682b8540a21382584808a1081f83c0720d81983005a0a8138240420780d81802a0480780c01201801800
def tickets103_1399 : ℕ := 0x1a8ec1a3580001a8ea2e0ac0001a8e7121340001a8e3621860001a8e2ae0100001a8dec61a60001a8db1e1800001a8d81210e0001a8d29627c0001a8cee218c0001a8cdd20420001a72ede1fa0001a72e0a0240001a722ae56a0001a71cca2b00001a71a360ee0001a719960000001a717c609c0001a714c61140001a711721500001a7036e6be0001a6fda629a0001a6fcc202c0001a6f7c223e0001a6f3561ee0001a6f28e0220001a6eaaa39e0001a6dfa65400001a6ddfa0940001a6da121940001a6d63e1a80001a6d4220b80001a6c97e5100001a6c2963120001a6bca629e0001a6bb320780001a6ba7e00c0001a6b83e0cc0001a6b0ba3800001a6ada61440001a6ace60000001a6ab320960001a6a65622c0001a6a5560360001a6a0522360001a69faa00e0001a69c921380001a6990616e0001a698220180001a68e7a4840001a68c2a0e60001a688ce1380001a6851a1960001a683060b60001a680a60ea0001a678663de0001a6775a03c0001a66ae25e20001a65f8e5500001a65bfa17c0001a657e61c40001a6532e1f80001a3fd3e02a0001a3fc6201e0001a3faaa0840001a3fa020000001a3f5661f80001a3ee2231a0001a3ebd60c80001a3eada0320001a3e35a3560001a3e2a600e0001a3d6fa58a0001a3d42a1080001a3cfc61ec0001a3cd4a0e40001a3c32a4c80001a3bd422a40001a3bc7e0000001a3717e0180001a36e661460001a36d6a02a0001a367f21e00001a365a60cc0001a362f61160001a35fa21640001a35f160000001a24d6a1640001a24ace0f40001a242ea3b00001a241820680001a23b5e2cc0001a1ff560400001a1fd9a096
def tickets257_65699 : ℕ := 0x8304b00a1f8008304adce0cc008304aac2130008304a94e0780083049efe4d8008304948a4ea0083048f2e26600830487ca36c008304859e06e00830483e6096008304813a0fc0083047faa06e0083047dc209a0083047b5e0e800830479ce07e008304769213a008301eae2178008301e74e186008301e5060de008301e236114008301dd5621c008301da8e114008300c59e15e008300bfa2286008300b9422ee0083008bde20000830082420060083007e0200400032b032200000032b029200000032b014205a00032b007601e00032aff0e00600032afc7a0d200032afb6603600032af9860a800032af8c600600032af4ca18000032af1a213400032aeb8a2ca00032aea6e04800032ae61a1dc00032add1243000032adbbe03800032ad9420bc00032ac8ae80200032ac14e36c00032ac0c200000032abd0a18200032abb7e04400032ab7761c200032ab53a0be00032ab35a05a00032ab2a600000032ab0de01e000327b26a000000327b10e018000327afca05a000327ad72084000327acd6000000327ab56042000327a89e0e4000327a7ae036000327a5020f0000327a45a000000327a3d6000000327a15a090000327a0ca006000327a0160000003279f3e0000003279e7e0060003266e4e048000326676e32a000326660606a000326610a2300003265e761080003262fa609c0003262e2e0680003262c7609400032620be0280003261c4a01c
def m97_13397 : ℕ := 0x18fb1c632c5989b1061ac2983b04602bf97daf85eabc977aec5d2b9971ae05bab696bad45a2b3965ac858ab095fabc572ad959ab055cab1552a854ca91512a053ca714d29852ca514929051ca314528850ca11412804fc9f13d2784ec9d1392704dc9b1352684cc991312604bc9712d2584ac9512925049c9312524848c9112124047c8f11d23846c8d11923045c8b11522844c8911122043c8710d21842c8510921041c8310520840c811012003fc7f0fd1f83ec7d0f91f03dc7b0f51e83cc790f11e03bc770ed1d83ac750e91d039c730e51c838c710e11c037c6f0dd1b836c6d0d91b035c6acd41a534467cce19932c64cc818d31461cc21812fc5ecbc1752e25b4b49652c2574ac9552a2534a49452824f49c9352624b4949252424748c915222434849052023f47c8f51e23b4748e51c23786d8d81aa348678cc192318618c017a2e85b8b41622b8558a814a2884f89c1322584989011a228438841021f83d8780ea1c83786c0d2198318600ba1682b8540a21382584808a1081f83c0720d81983005a0a8138240420780d81802a0480780c01201801800
def c103_1657 : ℕ := 0x145280002cd21800000000000147f00002d381700000000000150c80002e7a1600000000000155f80002f381500000000000157080002f5e1400000000000159300002fae130000000000015c80000302612000000000001682800031d011000000000001779800034021000000000000190b000037960f0000000000019598000384a0e0000000000019aa000039020d000000000001aac80003b4e0c000000000001b0880003c200b000000000001b680000390e0a000000000001c5300003afc09000000000001d0780003c7808000000000001e1800003eb407000000000001eea0000406e06000000000001f15800040ca05000000000001f6f00004186045018f678000271880009428030000000000021bd8000465e035018f678000275e0000952e020000000000021f3800046d0025019627800028728000931201000000000002262000047b8015019627800029530000963c0000000000000230e0000492200
def m277_5923 : ℕ := 0x10b21342083505207408804ff1fb3f07d4f91ef3d87a4f31e33c0774ed1d73a8744e71cb390714e11bf3786e4db1b33606b4d51a7348684cf19b330654c918f318624c31833005f4bd1772e85c4b716b2d0594b115f2b8564ab1532a0534a51472885049f13b2704d49912f2584a4931232404748d1172284448710b210414810ff1f83e47b0f31e03b4750e71c83846f0db1b0354690cf198324630c31802f45d0b71682c4570ab150298520a21402784e09a1302584a0921202384608a110218420821001f83e07a0f01d83a0720e01b83606a0ce1903085e0b61602a85209e130248460861001e83a06e0d01882e0560a01282203e0700c8160260400680c0160280480800e0180280400600800800
def c293_2113 : ℕ := 0x654bd8840006b7b0001677e05797d129c00045620000f7d6050000000000045620000c0b005797ea69c000508080013d1e04000000000004f478000db7204720be08a0007f1a8001a6e603000000000005e0b0001035a034807c08c000958180023ff802720d108a0009843800229ea02000000000008ffe000229ea02000000000005d1d800124c20263fc048c000a0388002750c014d08b08c000a0388002518801000000000009a4d8002518801720da88a000975780022b98010000000000063ad80013924016b9cf88c000bb33800278100000000000000743480016a6400
def c373_839 : ℕ := 0x4397bc820002fc20000b27c045639829400039298000af5a04563a5a94000297c80009fac04000000000002e308000729c0400000000000322600007c3803629b5a8200037fa0000d19e02654bfe8400031ba0000bfc2020000000000029b0000092c602000000000002345000087620240b708820004b5500011d9201654bfe840003a980000daa00148285c980002ec78000b5360100000000000399c0000917601654bfe840006097000169ce005639829400042a98000fefe000000000000058ea8000da5000
def tickets263_10139 : ℕ := 0x158002d3be000150002dfb2000148002e22601e130002f92a000120003065e0001180030d460000d80036c020000d000378aa00a0c00037e520000a800399620000a00039b5a000098003b86a028090003d9ee01e088003e7fa02407800405820060700041f9e0000680044102024060004588601e0500046de6000048004775600c04000480fe000038004879a000030004a962000028004e046000
def c397_727 : ℕ := 0x720da88a00096d900022a9e0100000000000929f8001b8d401603b869400096d900019c62016039849400066140001590c010000000000059e300013c0a01000000000004c4a80012d8a014027849400106a18003e1b00000000000000fe328003a8dc0060398494000f86c00022a92007cccc4a6000929100022a92000000000000082b88002048c00
def c379_839 : ℕ := 0x1b28000039f807000000000001c2800003c2006000000000001dd300003fb6050000000000022bc00004a460400000000000247c80004e0c0300000000000257000005018020000000000027830000548e01603804940002baf80008e6e0043970882000274780008e6e000000000000031458000651800
def c373_877 : ℕ := 0x182f80003380050000000000019a5800036a404000000000001ef58000420e03000000000002690000052660200000000000289d000056ce0148b8a894000248d00008f880043981682000208b00007f8000000000000002c2d00005e7600
def tickets263_9857 : ℕ := 0x680061156000050006d95a00004000774b200004000773f2000038007904e000030007eba2000020008e7d2052018009781607201000997ea00200800a666600600800a655202600000a78e202e00000a785e000
def m97_9733 : ℕ := 0x7f0fa1ec3b8730de1b0348660c61802e85a0ae1502884e0961202284207e0f01c8360660bc1582704607c0e81b0300500800c01201801800
def m293_2399 : ℕ := 0x450861041f83d0780ec1d0390700dc1b0350680c41702b0500941101f0380640c01702c0540981001a0280380600a01001000
def tickets317_1493 : ℕ := 0x500003d12000038000436a00001800049b2004010000502600000800059d20000000005cae000
def tickets103_1453 : ℕ := 0x28000a382000018000b476000010000b85200a008001090600e000001251a020
def tickets373_877 : ℕ := 0x28000306a00002000033520000180003dee006008000513e000
def m353_1093 : ℕ := 0x1a0320600b81602a050098120200380580800c01001000
def tickets293_3583 : ℕ := 0x80000220a000060000228e0000480002306000
def tickets103_1409 : ℕ := 0x5f22e05e000005ef5e0f4000005ed2a006
def m367_929 : ℕ := 0x600a0100180280400600800800
def m103_1453 : ℕ := 0x380580900c01001000
def m313_1423 : ℕ := 0xe01602002000
def m347_997 : ℕ := 0x900e01400800
def m257_65563 : ℕ := 0x1c000
def m397_727 : ℕ := 0x2c02800

end Zed12.Roll

