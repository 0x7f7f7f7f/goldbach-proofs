import Conjectures.OddPerfect.ZelinskyZ12.Factors
import Conjectures.OddPerfect.ZelinskyZ12.ProductsB
import Conjectures.OddPerfect.ZelinskyZ12.ProductsC

-- SPDX-License-Identifier: Apache-2.0

section
namespace Zed12.Cost
open Finset

def scale : ℕ := 2^224

theorem scale_pos : 0 < scale := by unfold scale; positivity

def lower (x y : ℕ) := cond (Nat.ble x y) x y

theorem lower_eq (x y : ℕ) : lower x y = min x y := by
  simp only [lower, Bool.cond_eq_ite, Nat.ble_eq, Nat.min_def]

/-- Simultaneous upper bounds, in units of 1/scale, on the sum over
    an initial product and on the smallest admissible increment. -/
structure Bound (R P sum extra : ℕ) : Prop where
  nz : P ≠ 0
  total : (scale : ℚ) * ∑ p ∈ P.primeFactors, weight R p ≤ sum
  inc : ∃ p ∈ P.primeFactors, (scale : ℚ) * ((p:ℚ)-1) * weight R p ≤ extra

theorem unit {R p b v : ℕ} (hp : p.Prime) (hb : p ≤ b)
    (h : (scale : ℚ)*weight R p ≤ v) : Bound R p v ((b-1)*v) := by
  refine ⟨hp.ne_zero, by simpa only [hp.primeFactors, sum_singleton] using h, p,
    by rw [hp.primeFactors]; exact mem_singleton_self _, ?_⟩
  have h₀ : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  rw [Nat.cast_mul, Nat.cast_sub (hp.one_lt.le.trans hb), Nat.cast_one, mul_comm (scale:ℚ),
    mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by linarith only [h₀])).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub (by exact_mod_cast hb) le_rfl) (by positivity))

theorem Bound.join {R P Q s t u v : ℕ} (hx : Bound R P s u) (hy : Bound R Q t v) :
    Bound R (P*Q) (s+t) (lower u v) := by
  refine ⟨mul_ne_zero hx.nz hy.nz, ?_, ?_⟩
  · have hi : 0 ≤ ∑ p ∈ P.primeFactors ∩ Q.primeFactors, weight R p := by
      apply sum_nonneg
      intro p _
      unfold weight
      positivity
    rw [Nat.primeFactors_mul hx.nz hy.nz, Nat.cast_add]
    refine le_trans ?_ (add_le_add hx.total hy.total)
    rw [← mul_add, ← sum_union_inter]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hi) (by positivity)
  · rw [Nat.primeFactors_mul hx.nz hy.nz, lower_eq]
    rcases le_total u v with h | h
    · obtain ⟨p,hp,he⟩ := hx.inc
      exact ⟨p,mem_union_left _ hp,by rwa [min_eq_left h]⟩
    · obtain ⟨p,hp,he⟩ := hy.inc
      exact ⟨p,mem_union_right _ hp,by rwa [min_eq_right h]⟩

theorem Bound.excess {R s u : ℕ} (hx : Bound R R s u) (ht : tight R) :
    3*scale < s+u := by
  obtain ⟨p,hp,he⟩ := hx.inc
  have h := mul_lt_mul_of_pos_left (ht p hp)
    (by exact_mod_cast scale_pos : (0:ℚ) < scale)
  rw [mul_add, ← mul_assoc, mul_comm _ (3:ℚ)] at h
  exact_mod_cast h.trans_le (add_le_add hx.total he)

/-- A binary search for a safe exponent. Its precision only affects the strength of
    the resulting upper bound. -/
noncomputable def search (p t : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun i => i)
    (fun m f i =>
      let j := Nat.add i (Nat.shiftLeft 1 m)
      f (cond (Nat.ble (Nat.add (Nat.pow p j) 1) t) j i))

theorem search_le {p b t R : ℕ} (hb : p ≤ b) (ht : t ≤ 2*R)
    (n i : ℕ) (hi : p^i < 2*R) : p^(search b t n i) < 2*R := by
  induction n generalizing i with
  | zero => exact hi
  | succ n ih =>
    let j := i + (1 <<< n)
    change p^(search b t n (cond (Nat.ble (b^j+1) t) j i)) < 2*R
    apply ih
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    split
    · rename_i h
      exact lt_of_le_of_lt (Nat.pow_le_pow_left hb j) (h.trans ht)
    · exact hi

noncomputable def value (lo hi a b n : ℕ) : ℕ :=
  let e := Nat.add (search b (Nat.mul 2 lo) n 0) 1
  lower (Nat.div scale 2)
    (Nat.add (Nat.div (Nat.mul scale hi) (Nat.pow a e)) 1)

theorem value_spec {lo hi a b p R : ℕ} (n : ℕ)
    (hp : p.Prime) (hR : 0 < R) (hl : lo ≤ R) (hu : R ≤ hi)
    (ha : 1 < a) (hs : a ≤ p) (hb : p ≤ b) :
    Bound R p (value lo hi a b n) ((b-1)*value lo hi a b n) := by
  let e := search b (2*lo) n 0 + 1
  have he : a^e ≤ nextPower R p := by
    have hq := search_le hb (Nat.mul_le_mul_left 2 hl) n 0 (by simp; omega)
    have hle := Nat.le_log_of_pow_le hp.one_lt (show p^(search b (2*lo) n 0) ≤ 2*R-1 by omega)
    exact (Nat.pow_le_pow_left hs e).trans
      (Nat.pow_le_pow_right hp.pos (Nat.succ_le_succ hle))
  have hd : 2*R ≤ nextPower R p := by
    have := Nat.lt_pow_succ_log_self hp.one_lt (2*R-1)
    rw [Nat.succ_eq_add_one] at this
    unfold nextPower
    omega
  have hpos : (0:ℚ) < nextPower R p := by exact_mod_cast (show 0 < nextPower R p by omega)
  apply unit hp hb
  unfold weight
  rw [← mul_div_assoc, div_le_iff₀ hpos]
  suffices scale*R ≤ value lo hi a b n * nextPower R p by exact_mod_cast this
  change scale*R ≤ lower (scale/2) (scale*hi/a^e + 1) * nextPower R p
  rw [lower_eq, ← min_mul_mul_right]
  refine le_min ?_ ?_
  · have hf : scale/2 * 2 = scale := by decide
    exact le_trans (by rw [← Nat.mul_assoc, hf]) (Nat.mul_le_mul_left (scale/2) hd)
  · refine (Nat.mul_le_mul_left scale hu).trans ?_
    have h := Nat.lt_mul_div_succ (scale*hi) (by positivity : 0 < a^e)
    rw [Nat.mul_comm (a^e)] at h
    exact h.le.trans (Nat.mul_le_mul_left _ he)

end Zed12.Cost
end

section
namespace Zed12
namespace Cost

noncomputable def closed (a b lo hi q₀ q₁ y₀ y₁ z₀ z₁ w₀ w₁ : ℕ) : Bool :=
  let v0 := value lo hi 3 3 8
  let v1 := value lo hi 5 5 7
  let v2 := value lo hi a a 7
  let v3 := value lo hi b b 6
  let v4 := value lo hi q₀ q₁ 5
  let v5 := value lo hi y₀ y₁ 5
  let v6 := value lo hi z₀ z₁ 4
  let v7 := value lo hi w₀ w₁ 4
  Nat.ble (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add v0 v1) v2) v3) v4) v5) v6) v7)
    (lower (lower (lower (lower (lower (lower (lower (Nat.mul (Nat.sub 3 1) v0)
    (Nat.mul (Nat.sub 5 1) v1))
    (Nat.mul (Nat.sub a 1) v2))
    (Nat.mul (Nat.sub b 1) v3))
    (Nat.mul (Nat.sub q₁ 1) v4))
    (Nat.mul (Nat.sub y₁ 1) v5))
    (Nat.mul (Nat.sub z₁ 1) v6))
    (Nat.mul (Nat.sub w₁ 1) v7))) (Nat.mul 3 scale)

end Cost

def rad8 (a b q y z w : ℕ) := A5 a b q * y * z * w

namespace Frame

variable {a b q y z w : ℕ} (h : Frame a b q y z w)
include h

theorem rad_pos : 0 < rad8 a b q y z w := by
  have ha := h.fst.prime.pos
  have hb := h.snd.prime.pos
  have hq := h.fifth.prime.pos
  have hy := h.sixth.prime.pos
  have hz := h.lastPair.pz.pos
  have hw := h.lastPair.pw.pos
  unfold rad8 A5 A4
  positivity

open Cost

theorem costly {lo hi q₀ q₁ y₀ y₁ z₀ z₁ w₀ w₁ : ℕ}
    (hl : lo ≤ rad8 a b q y z w) (hu : rad8 a b q y z w ≤ hi)
    (hq : 1 < q₀ ∧ q₀ ≤ q ∧ q ≤ q₁) (hy : 1 < y₀ ∧ y₀ ≤ y ∧ y ≤ y₁)
    (hz : 1 < z₀ ∧ z₀ ≤ z ∧ z ≤ z₁) (hw : 1 < w₀ ∧ w₀ ≤ w ∧ w ≤ w₁)
    (hc : closed a b lo hi q₀ q₁ y₀ y₁ z₀ z₁ w₀ w₁ = true) : False := by
  have pr := h.rad_pos
  have v₀ := (value_spec 8 Nat.prime_three pr hl hu Nat.prime_three.one_lt le_rfl le_rfl)
  have v₁ := v₀.join (value_spec 7 (by decide : Nat.Prime 5) pr hl hu (by decide : 1 < 5)
    le_rfl le_rfl)
  have v₂ := v₁.join (value_spec 7 h.fst.prime pr hl hu h.fst.prime.one_lt le_rfl le_rfl)
  have v₃ := v₂.join (value_spec 6 h.snd.prime pr hl hu h.snd.prime.one_lt le_rfl le_rfl)
  have v₄ := v₃.join (value_spec 5 h.fifth.prime pr hl hu hq.1 hq.2.1 hq.2.2)
  have v₅ := v₄.join (value_spec 5 h.sixth.prime pr hl hu hy.1 hy.2.1 hy.2.2)
  have v₆ := v₅.join (value_spec 4 h.lastPair.pz pr hl hu hz.1 hz.2.1 hz.2.2)
  have v₇ := v₆.join (value_spec 4 h.lastPair.pw pr hl hu hw.1 hw.2.1 hw.2.2)
  exact (v₇.excess h.bound).not_ge (Nat.ble_eq.mp hc)

end Frame
end Zed12
end

section
namespace Zed12

theorem LastPair.identity {d T F z w : ℕ} (h : LastPair d T F z w)
    (he : T * (z+w) = d * (z*w) + T + 3) :
    T*(z-1) = (d*z-T)*w + 3 := by
  have hx := Nat.mul_le_mul_right w h.gt.le
  rw [Nat.mul_add, ← Nat.mul_assoc] at he
  rw [Nat.sub_mul, Nat.mul_sub_one]
  omega

namespace Newton

def trial (d T F y a D j : ℕ) : Bool :=
  let u := Nat.sub a (Nat.mul D j)
  Bool.or (Bool.not (Nat.beq (Nat.mod F u) 0)) (pass d T F y u)

noncomputable def run (b s n k E d T F y H x : ℕ) : Bool :=
  let a := Nat.sub (Nat.mul d x) T
  let D := Nat.mul d H
  let U := Nat.shiftLeft (Nat.sub (Nat.mul T (Nat.sub x 1)) 3) s
  let Y := Nat.shiftLeft (Nat.mul T H) s
  batch b s n k E a D U Y (trial d T F y a D)

theorem run_spec {b s n k E d T F y H x z w : ℕ}
    (hv : Valid b s n k E) (hr : run b s n k E d T F y H x = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) {j : ℕ} (hj : j < n) (hx : x = z + H*j) : False := by
  have hz := h.pz.one_lt
  have h₁ : d*x-T-d*H*j = d*z-T := by
    rw [hx, Nat.mul_add, Nat.mul_assoc]; omega
  have h₂ : T*(x-1)-3 = T*H*j + (d*z-T)*w := by
    rw [show x-1 = (z-1)+H*j by omega, Nat.mul_add, ← Nat.mul_assoc T H,
      h.identity he]
    omega
  unfold run at hr
  have hl := batch_spec (w := w) hv hr hj (by
    change ((T*(x-1)-3) <<< s) = ((T*H) <<< s)*j + (d*x-T-d*H*j)*(bit s*w)
    rw [h₂,h₁,Nat.shiftLeft_eq,Nat.shiftLeft_eq,bit_eq]
    ring)
  change (!Nat.beq (F % (d*x-T-d*H*j)) 0 || pass d T F y (d*x-T-d*H*j)) = true at hl
  rw [h₁, Nat.mod_eq_zero_of_dvd h.dvd, pass_false h hy] at hl
  contradiction

end Newton
end Zed12
end

section
namespace Zed12

/-- Geometry for the two largest primes. -/
structure Sides (d T P R z w : ℕ) : Prop where
  positive : 0 < d
  tpos : 3 ≤ T
  ppos : 0 < P
  prod : R = P*z*w
  order : z < w
  large : T < d*z
  pair : T*(z-1) = (d*z-T)*w + 3

theorem Frame.sides {a b q y z w : ℕ} (h : Frame a b q y z w) :
    Sides (gap (A5 a b q) (C5 a b q) y) (C5 a b q * (y-1))
      (A5 a b q * y) (rad8 a b q y z w) z w := by
  exact ⟨h.lastPair.pd, le_trans (by decide) h.pair.size,
    by have := h.rad_pos; unfold rad8 at this; exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right this), rfl, h.zw, h.lastPair.gt,
    h.lastPair.identity h.sum⟩

namespace Sides

variable {d T P R z w : ℕ} (h : Sides d T P R z w)
include h

theorem zpos : 0 < z := Nat.pos_of_mul_pos_left (Nat.zero_le T |>.trans_lt h.large)

theorem alpha_small : d*z-T < T := by
  have hp := Nat.mul_lt_mul_of_pos_left h.order (by have := h.tpos; omega : 0 < T)
  have he := h.pair
  rw [Nat.mul_sub_one] at he
  exact Nat.lt_of_mul_lt_mul_right (show (d*z-T)*w < T*w by omega)

theorem twice : d*z < 2*T := by
  have := h.alpha_small
  have := h.tpos
  omega

theorem upper {M : ℕ} (hh : T ≤ d*M) : R*(z-M) < P*M*(z*z) := by
  have hv : (d*z-T)*w < T*z := by
    have := h.pair
    rw [Nat.mul_sub_one] at this
    omega
  have hn := Nat.mul_le_mul_right w
    (Nat.sub_le_sub_left hh (d*z))
  rw [← Nat.mul_sub] at hn
  have h₁ : d*((z-M)*w) < d*(M*z) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact hn.trans_lt (hv.trans_le (Nat.mul_le_mul_right z hh))
  have h₂ := Nat.lt_of_mul_lt_mul_left h₁
  rw [h.prod]
  calc
    _ = P*z*((z-M)*w) := by ring
    _ < P*z*(M*z) := Nat.mul_lt_mul_of_pos_left h₂ (Nat.mul_pos h.ppos h.zpos)
    _ = _ := by ring

theorem lower {m : ℕ} (hh : d*m ≤ T) : P*(m-2)*(z*z) ≤ R*(z-m) := by
  have ht := h.tpos
  have hd := h.large
  have hv : (T-2*d)*z ≤ (d*z-T)*w := by
    have := h.pair
    rw [Nat.mul_sub_one] at this
    rw [Nat.sub_mul, Nat.mul_assoc]
    omega
  have hn := Nat.mul_le_mul_right w
    (Nat.sub_le_sub_left hh (d*z))
  rw [← Nat.mul_sub] at hn
  have h₂ : d*((m-2)*z) ≤ d*((z-m)*w) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_sub, Nat.mul_comm d 2]
    exact (Nat.mul_le_mul_right z (Nat.sub_le_sub_right hh _)).trans (hv.trans hn)
  have h₃ := Nat.le_of_mul_le_mul_left h₂ h.positive
  rw [h.prod]
  calc
    _ = P*z*((m-2)*z) := by ring
    _ ≤ P*z*((z-m)*w) := Nat.mul_le_mul_left _ h₃
    _ = _ := by ring

theorem caps {m M : ℕ} (hm : d*m ≤ T) (hM : T ≤ d*M) : m < z ∧ z < 2*M := by
  refine ⟨Nat.lt_of_mul_lt_mul_left (hm.trans_lt h.large),Nat.lt_of_mul_lt_mul_left (a := d) ?_⟩
  exact h.twice.trans_le (by rw [Nat.mul_left_comm d 2]; exact Nat.mul_le_mul_left 2 hM)

end Sides

end Zed12
end

section
namespace Zed12

namespace Arc

/-- The function (x-m)/x² is increasing from m to 2m. -/
theorem increasing {m x y : ℕ} (hm : m ≤ x) (h : x ≤ y) (hy : y ≤ 2*m) :
    (x-m)*(y*y) ≤ (y-m)*(x*x) := by
  have h₁ : x*y ≤ m*(x+y) := by
    calc
      _ ≤ x*(2*m) := Nat.mul_le_mul_left _ hy
      _ = m*(x+x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_left h x)
  have he : (y-x)*(m*(x+y)) + (x-m)*(y*y) =
      (y-x)*(x*y) + (y-m)*(x*x) := by
    zify [hm, hm.trans h, h]
    ring
  have h₃ := Nat.mul_le_mul_left (y-x) h₁
  omega

noncomputable def root (L B m : ℕ) (up : Bool) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun l r => cond up r l)
    (fun _ f l r =>
      let u := Nat.shiftRight (Nat.add l r) 1
      cond (Nat.ble (Nat.mul B (Nat.mul u u)) (Nat.mul L (Nat.sub u m)))
        (f l u) (f u r))

theorem below {L B m z : ℕ} (hz : m ≤ z) (hp : 0 < z)
    (he : B*(z*z) ≤ L*(z-m)) {n l r : ℕ} (hl : l ≤ z) (hr : r ≤ 2*m) (hlr : l ≤ r) :
    root L B m false n l r ≤ z := by
  induction n generalizing l r with
  | zero => exact hl
  | succ n ih =>
    let u := (l+r) >>> 1
    have hu : l ≤ u ∧ u ≤ r := by
      rw [show u = (l+r)/2 by dsimp [u]; rw [Nat.shiftRight_eq_div_pow]]
      omega
    change cond (Nat.ble (B*(u*u)) (L*(u-m)))
      (root L B m false n l u) (root L B m false n u r) ≤ z
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    split
    · exact ih hl (hu.2.trans hr) hu.1
    · rename_i h
      apply ih _ hr hu.2
      by_contra! hx
      apply h
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hp)
      calc
        _ = B*(z*z)*(u*u) := by ring
        _ ≤ L*(z-m)*(u*u) := Nat.mul_le_mul_right _ he
        _ ≤ L*(u-m)*(z*z) := by
          rw [Nat.mul_assoc L, Nat.mul_assoc L]
          exact Nat.mul_le_mul_left _ (increasing hz hx.le (hu.2.trans hr))

theorem above {L B m z : ℕ} (hz : z ≤ 2*m) (hm : 0 < m)
    (he : L*(z-m) < B*(z*z)) {n l r : ℕ} (hl : m ≤ l) (hr : z ≤ r) (hlr : l ≤ r) :
    z ≤ root L B m true n l r := by
  induction n generalizing l r with
  | zero => exact hr
  | succ n ih =>
    let u := (l+r) >>> 1
    have hu : l ≤ u ∧ u ≤ r := by
      rw [show u = (l+r)/2 by dsimp [u]; rw [Nat.shiftRight_eq_div_pow]]
      omega
    change z ≤ cond (Nat.ble (B*(u*u)) (L*(u-m)))
      (root L B m true n l u) (root L B m true n u r)
    simp only [Bool.cond_eq_ite, Nat.ble_eq]
    split
    · rename_i h
      apply ih hl _ hu.1
      by_contra! hx
      have hp := hm.trans_le (hl.trans hu.1)
      apply (Nat.mul_lt_mul_of_pos_right he (Nat.mul_pos hp hp)).not_ge
      calc
        _ = B*(u*u)*(z*z) := by ring
        _ ≤ L*(u-m)*(z*z) := Nat.mul_le_mul_right _ h
        _ ≤ L*(z-m)*(u*u) := by
          rw [Nat.mul_assoc L, Nat.mul_assoc L]
          exact Nat.mul_le_mul_left _ (increasing (hl.trans hu.1) hx.le hz)
    · exact ih (hl.trans hu.1) hr hu.2

end Arc
end Zed12
end

section
namespace Zed12

def higher (x y : ℕ) := cond (Nat.ble x y) y x

theorem higher_eq (x y : ℕ) : higher x y = max x y := by
  simp only [higher, Bool.cond_eq_ite, Nat.ble_eq, Nat.max_def]

namespace Arc

noncomputable def zLow (n hi p m y₀ : ℕ) : ℕ :=
  higher y₀ (root hi (Nat.mul p (Nat.sub m 2)) m false n m (Nat.mul 2 m))

noncomputable def zHigh (n lo B M : ℕ) : ℕ :=
  root lo (Nat.mul B M) M true n M (Nat.mul 2 M)

def wLow (lo B x X : ℕ) : ℕ :=
  higher x (Nat.div lo (Nat.mul B X))

def wHigh (hi p x : ℕ) : ℕ :=
  Nat.div hi (Nat.mul p x)

/-- Any radical in these intervals is too small for the required sum of weights. -/
noncomputable def close (n a b lo hi q₀ q₁ y₀ y₁ p B m M : ℕ) : Bool :=
  let x := zLow n hi p m y₀
  let X := zHigh n lo B M
  let u := wLow lo B x X
  let U := wHigh hi p x
  Bool.or (Nat.ble (Nat.add hi 1) (Nat.mul (Nat.mul 4 (Nat.mul p (Nat.sub m 2))) m))
    (Bool.or (Nat.ble (Nat.add X 1) x)
      (Bool.or (Nat.ble (Nat.add U 1) u)
        (Cost.closed a b lo hi q₀ q₁ y₀ y₁ x X u U)))

end Arc

namespace Sides
open Arc

variable {d T P R z w : ℕ} (h : Sides d T P R z w)
include h

theorem ranges {lo hi p B m M y₀ : ℕ} (n : ℕ)
    (hl : lo ≤ R) (hu : R ≤ hi)
    (hp : 1 ≤ p ∧ p ≤ P ∧ P ≤ B) (hy : 1 < y₀ ∧ y₀ ≤ z)
    (hm : d*m ≤ T) (hM : T ≤ d*M) :
    let x := zLow n hi p m y₀
    let X := zHigh n lo B M
    4*(p*(m-2))*m ≤ hi ∧ (1 < x ∧ x ≤ z ∧ z ≤ X) ∧
      (1 < wLow lo B x X ∧ wLow lo B x X ≤ w ∧ w ≤ wHigh hi p x) := by
  obtain ⟨hz,h₂⟩ := h.caps hm hM
  have he : p*(m-2)*(z*z) ≤ hi*(z-m) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp.2.1)).trans
      ((h.lower hm).trans (Nat.mul_le_mul_right _ hu))
  have ht : 4*(p*(m-2))*m ≤ hi := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt hz)
    calc
      _ = p*(m-2)*(4*m*(z-m)) := by ring
      _ ≤ p*(m-2)*(z*z) := by
        apply Nat.mul_le_mul_left
        rw [Nat.mul_sub]
        have e : 4*m*z ≤ z*z + 4*m*m := by nlinarith [sq_nonneg ((z:ℤ)-2*m)]
        omega
      _ ≤ _ := he
  have hx : 1 < zLow n hi p m y₀ ∧ zLow n hi p m y₀ ≤ z := by
    rw [zLow, higher_eq]
    exact ⟨hy.1.trans_le (le_max_left _ _), max_le hy.2
      (below hz.le h.zpos he hz.le le_rfl (show m ≤ 2*m by omega))⟩
  have hX : z ≤ zHigh n lo B M := by
    apply above h₂.le (by omega) _ le_rfl h₂.le (by omega)
    exact (Nat.mul_le_mul_right _ hl).trans_lt
      ((h.upper hM).trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp.2.2)))
  let x := zLow n hi p m y₀
  let X := zHigh n lo B M
  have hw := h.order
  have hxw := hx.2.trans hw.le
  rw [h.prod] at hl hu
  refine ⟨ht, ⟨hx.1,hx.2,hX⟩, ?_, ?_, ?_⟩
  · rw [wLow,higher_eq]
    exact hx.1.trans_le (le_max_left _ _)
  · rw [wLow,higher_eq]
    refine max_le hxw ?_
    have hp' : 0 < B := lt_of_lt_of_le h.ppos hp.2.2
    apply Nat.le_trans (Nat.div_le_div_right (hl.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.2.2 hX))))
    exact le_of_eq (Nat.mul_div_cancel_left _ (Nat.mul_pos hp' (h.zpos.trans_le hX)))
  · change w ≤ hi / (p * zLow n hi p m y₀)
    rw [Nat.le_div_iff_mul_le (Nat.mul_pos hp.1 (lt_trans (by decide) hx.1)),
      Nat.mul_comm w]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.2.1 hx.2)).trans hu

end Sides

namespace Frame

open Arc

theorem arc {a b q y z w lo hi p B m M n q₀ q₁ y₀ y₁ : ℕ}
    (h : Frame a b q y z w) (hl : lo ≤ rad8 a b q y z w) (hu : rad8 a b q y z w ≤ hi)
    (hq : 1 < q₀ ∧ q₀ ≤ q ∧ q ≤ q₁) (hy : 1 < y₀ ∧ y₀ ≤ y ∧ y ≤ y₁)
    (hp : 1 ≤ p ∧ p ≤ A5 a b q * y ∧ A5 a b q * y ≤ B)
    (hm : gap (A5 a b q) (C5 a b q) y * m ≤ C5 a b q * (y-1))
    (hM : C5 a b q * (y-1) ≤ gap (A5 a b q) (C5 a b q) y * M)
    (hc : close n a b lo hi q₀ q₁ y₀ y₁ p B m M = true) : False := by
  obtain ⟨ht,hz,hw⟩ := h.sides.ranges n hl hu hp
    ⟨hy.1,hy.2.1.trans h.yz.le⟩ hm hM
  simp only [close, Bool.or_eq_true, Nat.ble_eq] at hc
  rcases hc with h' | h' | h' | h'
  · exact (Nat.not_succ_le_self _ (h'.trans ht))
  · exact (Nat.not_succ_le_self _ (h'.trans (hz.2.1.trans hz.2.2)))
  · exact (Nat.not_succ_le_self _ (h'.trans (hw.2.1.trans hw.2.2)))
  · exact h.costly hl hu hq hy hz hw h'

end Frame
end Zed12
end

section
namespace Zed12

namespace Arc

def minH (A C g v : ℕ) := C*(A+v)/(g*v)
def maxH (A C g u : ℕ) := C*(A+u)/(g*u)+1

theorem interval {A C g T d u v : ℕ} (hg : 0 < g)
    (he : g*T = C*(A+d)) (hu : 0 < u) (hl : u ≤ d) (hr : d ≤ v) :
    d*minH A C g v ≤ T ∧ T ≤ d*maxH A C g u := by
  have hd := hu.trans_le hl
  have hv := hd.trans_le hr
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hv hg)
    rw [Nat.mul_assoc v g T, he]
    calc
      _ = d*((g*v)*(C*(A+v)/(g*v))) := by unfold minH; ring
      _ ≤ d*(C*(A+v)) := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
      _ ≤ v*(C*(A+d)) := by nlinarith only [Nat.mul_le_mul_right (C*A) hr]
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hu hg)
    rw [Nat.mul_assoc u g T, he]
    calc
      _ ≤ d*(C*(A+u)) := by nlinarith only [Nat.mul_le_mul_right (C*A) hl]
      _ ≤ d*((g*u)*(C*(A+u)/(g*u)+1)) :=
        Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ _ (Nat.mul_pos hg hu)).le
      _ = _ := by unfold maxH; ring

noncomputable def fixed (n a b q lo hi u v : ℕ) :=
  let A := A5 a b q
  let C := C5 a b q
  let g := Nat.sub C A
  let y₀ := higher 2 (Nat.div (Nat.add C u) g)
  let y₁ := Nat.div (Nat.add C v) g
  close n a b lo hi q q y₀ y₁ (Nat.mul A y₀) (Nat.mul A y₁)
    (minH A C g v) (maxH A C g u)

def radius (A C v : ℕ) :=
  let Y := (C+v)/(C-A)
  let T := C * Y
  let P := A * Y
  P * (2*T) * (T+P*T)

end Arc

namespace Frame
open Arc

variable {a b q y z w : ℕ} (h : Frame a b q y z w)
include h

theorem Apos : 0 < A5 a b q := Nat.pos_of_mul_pos_right h.sides.ppos

theorem gpos : 0 < C5 a b q-A5 a b q := Nat.sub_pos_of_lt h.pre.sep

theorem Tidentity :
    (C5 a b q-A5 a b q)*(C5 a b q * (y-1)) =
      C5 a b q * (A5 a b q + gap (A5 a b q) (C5 a b q) y) := by
  rw [Nat.mul_left_comm, Nat.mul_sub_one, ← h.gap_formula]
  have := h.pre.sep
  congr 1
  omega

theorem yRange {u v : ℕ} (hl : u ≤ gap (A5 a b q) (C5 a b q) y)
    (hr : gap (A5 a b q) (C5 a b q) y ≤ v) :
    1 < higher 2 ((C5 a b q+u)/(C5 a b q-A5 a b q)) ∧
    higher 2 ((C5 a b q+u)/(C5 a b q-A5 a b q)) ≤ y ∧ y ≤
    (C5 a b q+v)/(C5 a b q-A5 a b q) := by
  have hg := h.gpos
  have hf := h.gap_formula
  rw [higher_eq]
  refine ⟨lt_of_lt_of_le (by decide) (le_max_left 2 _),max_le h.sixth.prime.two_le ?_, ?_⟩
  · exact (Nat.div_le_div_right (show C5 a b q+u ≤ (C5 a b q-A5 a b q)*y by omega)).trans
      (Nat.mul_div_cancel_left y hg).le
  · rw [Nat.le_div_iff_mul_le hg, Nat.mul_comm y]
    omega

theorem fixed {lo hi u v n : ℕ} (hu : 0 < u)
    (hl : u ≤ gap (A5 a b q) (C5 a b q) y)
    (hr : gap (A5 a b q) (C5 a b q) y ≤ v)
    (h₁ : lo ≤ rad8 a b q y z w) (h₂ : rad8 a b q y z w ≤ hi)
    (hc : Arc.fixed n a b q lo hi u v = true) : False := by
  obtain ⟨hm,hM⟩ := interval h.gpos h.Tidentity hu hl hr
  have hy := h.yRange hl hr
  exact h.arc h₁ h₂ ⟨h.fifth.prime.one_lt,le_rfl,le_rfl⟩ hy
    ⟨Nat.mul_pos h.Apos (lt_trans (by decide) hy.1),
      Nat.mul_le_mul_left _ hy.2.1,Nat.mul_le_mul_left _ hy.2.2⟩ hm hM hc

theorem rad_le {v : ℕ} (hr : gap (A5 a b q) (C5 a b q) y ≤ v) :
    rad8 a b q y z w ≤ radius (A5 a b q) (C5 a b q) v := by
  let A := A5 a b q
  let C := C5 a b q
  let T := C*(y-1)
  let d := gap A C y
  let P := A*y
  let Y := (C+v)/(C-A)
  have hy : y ≤ Y := (h.yRange (Nat.zero_le _) hr).2.2
  have hp : P ≤ A*Y := Nat.mul_le_mul_left _ hy
  have ht : T ≤ C*Y := Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hy)
  have hd : 0 < d := h.lastPair.pd
  have hz : z ≤ 2*(C*Y) := (Nat.le_mul_of_pos_left z hd).trans
    (h.sides.twice.le.trans (Nat.mul_le_mul_left _ ht))
  have he : P*T-3*d = (d*z-T)*(d*w-T) := h.lastPair.eqn
  have ha : 0 < d*z-T := Nat.sub_pos_of_lt h.lastPair.gt
  have hb := Nat.le_mul_of_pos_left (d*w-T) ha
  have hw : w ≤ T+P*T := (Nat.le_mul_of_pos_left w hd).trans (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul hp hz)
    (hw.trans (Nat.add_le_add ht (Nat.mul_le_mul hp ht)))

end Frame
end Zed12
end

section
namespace Zed12

noncomputable section

/-- Bisect the side with the larger multiplicative width. -/
def divide (test : ℕ → ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    test
    (fun _ f l r u v => Bool.or (test l r u v)
      (cond (Nat.ble (Nat.mul r u) (Nat.mul v l))
        (let x := Nat.shiftRight (Nat.add u v) 1
         Bool.and (f l r u x) (f l r (Nat.add x 1) v))
        (let x := Nat.shiftRight (Nat.add l r) 1
         Bool.and (f l x u v) (f (Nat.add x 1) r u v))))

theorem divide_spec {test : ℕ → ℕ → ℕ → ℕ → Bool} {n l r u v R d : ℕ}
    (h : divide test n l r u v = true)
    (hl : l ≤ R) (hr : R ≤ r) (hu : u ≤ d) (hv : d ≤ v) :
    ∃ L H U V, l ≤ L ∧ L ≤ R ∧ R ≤ H ∧ U ≤ d ∧ u ≤ U ∧ d ≤ V ∧ test L H U V = true := by
  induction n generalizing l r u v with
  | zero => exact ⟨l,r,u,v,le_rfl,hl,hr,hu,le_rfl,hv,h⟩
  | succ n ih =>
    let x := (u+v) >>> 1
    let y := (l+r) >>> 1
    change (test l r u v || cond (Nat.ble (r*u) (v*l))
      (divide test n l r u x && divide test n l r (x+1) v)
      (divide test n l y u v && divide test n (y+1) r u v)) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with ht | ht
    · exact ⟨l,r,u,v,le_rfl,hl,hr,hu,le_rfl,hv,ht⟩
    rw [Bool.cond_eq_ite] at ht
    split at ht
    · rw [Bool.and_eq_true] at ht
      obtain ⟨ha,hb⟩ := ht
      by_cases hd : d ≤ x
      · exact ih ha hl hr hu hd
      · obtain ⟨L,H,U,V,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := ih hb hl hr (by omega) hv
        have hx : u ≤ x := by unfold x; rw [Nat.shiftRight_eq_div_pow]; omega
        exact ⟨L,H,U,V,h₁,h₂,h₃,h₄,by omega,h₆,he⟩
    · rw [Bool.and_eq_true] at ht
      obtain ⟨ha,hb⟩ := ht
      by_cases hd : R ≤ y
      · exact ih ha hl hd hu hv
      · obtain ⟨L,H,U,V,h₁,h₂,h₃,h₄,h₅,h₆,he⟩ := ih hb (by omega) hr hu hv
        have hy : l ≤ y := by unfold y; rw [Nat.shiftRight_eq_div_pow]; omega
        exact ⟨L,H,U,V,by omega,h₂,h₃,h₄,h₅,h₆,he⟩

def Closed (a b q lo hi u v : ℕ) : Prop :=
  ∀ y z w, Frame a b q y z w →
    lo ≤ rad8 a b q y z w → rad8 a b q y z w ≤ hi →
    u ≤ gap (A5 a b q) (C5 a b q) y → gap (A5 a b q) (C5 a b q) y ≤ v → False

theorem byWeight {a b q lo hi u v : ℕ} (k n : ℕ)
    (hu : 0 < u) (hc : divide (Arc.fixed k a b q) n lo hi u v = true) :
    Closed a b q lo hi u v := by
  intro y z w h hl hr hu' hv
  obtain ⟨L,H,U,V,_,h₂,h₃,h₄,h₅,h₆,he⟩ := divide_spec hc hl hr hu' hv
  exact h.fixed (hu.trans_le h₅) h₄ h₆ h₂ h₃ he

theorem across {a b q lo hi r u v : ℕ}
    (h₁ : Closed a b q lo r u v) (h₂ : Closed a b q (r+1) hi u v) :
    Closed a b q lo hi u v := by
  intro y z w h hl hr hu hv
  by_cases hc : rad8 a b q y z w ≤ r
  · exact h₁ y z w h hl hc hu hv
  · exact h₂ y z w h (by omega) hr hu hv

theorem along {a b q lo hi u d v : ℕ}
    (h₁ : Closed a b q lo hi u d) (h₂ : Closed a b q lo hi (d+1) v) :
    Closed a b q lo hi u v := by
  intro y z w h hl hr hu hv
  by_cases hc : gap (A5 a b q) (C5 a b q) y ≤ d
  · exact h₁ y z w h hl hr hu hc
  · exact h₂ y z w h hl hr (by omega) hv

theorem Closed.inside {a b q l r u v L H U V : ℕ} (he : Closed a b q L H U V)
    (hl : L ≤ l) (hr : r ≤ H) (hu : U ≤ u) (hv : v ≤ V) :
    Closed a b q l r u v := by
  intro y z w h h₁ h₂ h₃ h₄
  exact he y z w h (hl.trans h₁) (h₂.trans hr) (hu.trans h₃) (h₄.trans hv)

end
end Zed12
end

section
namespace Zed12

namespace Alpha

def num (P T : ℕ) := Nat.mul P T

def bot (d T P hi : ℕ) :=
  Nat.div (Nat.mul (Nat.mul P (Nat.sub T (Nat.mul 2 d))) (Nat.mul T T))
    (Nat.mul (Nat.mul d d) hi)

def next (d T P lo X : ℕ) :=
  Nat.div (Nat.mul (Nat.mul P T) (Nat.mul (Nat.add T X) (Nat.add T X)))
    (Nat.mul (Nat.mul d d) lo)

def top (d T P lo : ℕ) :=
  next d T P lo (next d T P lo T)

def first (d T P hi : ℕ) :=
  Nat.div (Nat.add (Nat.add T (bot d T P hi)) (Nat.sub d 1)) d

def last (d T P lo : ℕ) :=
  Nat.div (Nat.add T (top d T P lo)) d

end Alpha

namespace Sides
open Alpha
variable {d T P R z w : ℕ} (h : Sides d T P R z w)
include h

theorem scaled_low :
    P*(T-2*d)*(T*T) ≤ (d*d*R)*(d*z-T) := by
  have he : (T-2*d)*z ≤ (d*z-T)*w := by
    have hp := h.pair
    rw [Nat.mul_sub_one] at hp
    have := h.tpos
    have := h.large
    rw [Nat.sub_mul,Nat.mul_assoc]
    omega
  calc
    _ ≤ P*(T-2*d)*(d*z*(d*z)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h.large.le h.large.le)
    _ = d*d*(P*z)*((T-2*d)*z) := by ring
    _ ≤ d*d*(P*z)*((d*z-T)*w) := Nat.mul_le_mul_left _ he
    _ = _ := by rw [h.prod]; ring

theorem scaled_high : d*d*R*(d*z-T) < P*T*((T+(d*z-T))*(T+(d*z-T))) := by
  have hp := h.pair
  rw [Nat.mul_sub_one] at hp
  have he : (d*z-T)*w < T*z := by omega
  rw [Nat.add_sub_of_le h.large.le]
  calc
    _ = d*d*(P*z)*((d*z-T)*w) := by rw [h.prod]; ring
    _ < d*d*(P*z)*(T*z) := Nat.mul_lt_mul_of_pos_left he
        (Nat.mul_pos (Nat.mul_pos h.positive h.positive) (Nat.mul_pos h.ppos h.zpos))
    _ = _ := by ring

theorem floor {hi : ℕ} (hh : R ≤ hi) : bot d T P hi ≤ d*z-T := by
  have hr : 0 < R := h.prod.symm ▸
    Nat.mul_pos (Nat.mul_pos h.ppos h.zpos) (h.zpos.trans h.order)
  have ht := h.scaled_low.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))
  exact (Nat.div_le_div_right ht).trans
    (Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.mul_pos h.positive h.positive)
      (hr.trans_le hh))).le

theorem ceil {lo X : ℕ} (hl : 0 < lo) (hh : lo ≤ R) (hx : d*z-T ≤ X) :
    d*z-T ≤ Alpha.next d T P lo X := by
  apply (Nat.le_div_iff_mul_le
    (Nat.mul_pos (Nat.mul_pos h.positive h.positive) hl)).mpr
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)).trans
    (h.scaled_high.le.trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul (Nat.add_le_add_left hx _) (Nat.add_le_add_left hx _))))

theorem z_interval {lo hi : ℕ} (hl : 0 < lo) (hr : lo ≤ R) (hh : R ≤ hi) :
    first d T P hi ≤ z ∧ z ≤ last d T P lo := by
  have he := h.floor hh
  have hu : d*z-T ≤ top d T P lo := h.ceil hl hr (h.ceil hl hr h.alpha_small.le)
  have hd := h.positive
  have hz := h.large
  constructor
  · change (T+bot d T P hi+(d-1))/d ≤ z
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm z]
    omega
  · change z ≤ (T+top d T P lo)/d
    rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
    omega

end Sides

end Zed12
end

section
namespace Zed12

noncomputable def every (test : ℕ → Bool) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i b => Bool.and (test i) b)

theorem every_spec {test : ℕ → Bool} {n i : ℕ}
    (h : every test n = true) (hi : i < n) : test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (test n && every test n) = true at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (show i ≤ n by omega) with rfl|hh
    · exact h.1
    · exact ih h.2 hh

namespace Residues

def equation (A C m y z w : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.mul (Nat.mul A y) (Nat.mul z w)) m)
    (Nat.mod (Nat.add (Nat.mul (Nat.mul C (Nat.sub y 1))
      (Nat.mul (Nat.sub z 1) (Nat.sub w 1))) 3) m)

def admissible (i : ℕ) : Bool :=
  Bool.and (Bool.not (Nat.beq (Nat.mod i 2) 0))
    (Bool.and (Bool.not (Nat.beq (Nat.mod i 3) 0))
      (Bool.not (Nat.beq (Nat.mod i 5) 0)))

theorem adm {p : ℕ} (hp : p.Prime) (hh : 5 < p) : admissible (p % 90) = true := by
  change (!Nat.beq (p % 90 % 2) 0 && (!Nat.beq (p % 90 % 3) 0 &&
    !Nat.beq (p % 90 % 5) 0)) = true
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 90),
    Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 90),Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 90)]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  have hn (d : ℕ) (hd : 1 < d) (ht : d < p) : Nat.beq (p % d) 0 ≠ true :=
    fun he => prime_remainder hp d hd ht (Nat.beq_eq.mp he)
  exact ⟨hn 2 (by decide) (by omega),
    hn 3 (by decide) (by omega), hn 5 (by decide) hh⟩

theorem adm_pos {p : ℕ} (h : admissible p = true) : 1 ≤ p := by
  cases p with
  | zero => contradiction
  | succ => omega

end Residues

namespace Frame

theorem product {a b q y z w : ℕ} (h : Frame a b q y z w) :
    A5 a b q * y * (z*w) = C5 a b q * (y-1) * ((z-1)*(w-1)) + 3 := by
  have he := h.pair.tail.2.2.2
  simp only [List.prod_cons, List.prod_nil, Zed08.mProd_cons, show Zed08.mProd [] = 1 by rfl,
    mul_one] at he
  exact he

theorem residue_eq {a b q y z w : ℕ} (h : Frame a b q y z w)
    (m : ℕ) (hy : 1 ≤ y % m) (hz : 1 ≤ z % m) (hw : 1 ≤ w % m) :
    Residues.equation (A5 a b q) (C5 a b q) m (y % m) (z % m) (w % m) = true := by
  have ey := Nat.mod_modEq y m
  have ez := Nat.mod_modEq z m
  have ew := Nat.mod_modEq w m
  have hl := ((Nat.ModEq.refl (A5 a b q)).mul ey).mul (ez.mul ew)
  have hr := (((Nat.ModEq.refl (C5 a b q)).mul
    (Nat.ModEq.sub hy h.sixth.prime.one_lt.le ey (Nat.ModEq.refl 1))).mul
    ((Nat.ModEq.sub hz h.lastPair.pz.one_lt.le ez (Nat.ModEq.refl 1)).mul
      (Nat.ModEq.sub hw h.lastPair.pw.one_lt.le ew (Nat.ModEq.refl 1)))).add (Nat.ModEq.refl 3)
  rw [h.product] at hl
  exact Nat.beq_eq.mpr (hl.trans hr.symm)

end Frame
end Zed12
end

section
namespace Zed12.Wheel
open Residues

noncomputable section

def table : ℕ := 0x4913777100000000000000000000000000000000000000000000000000000000000049251377716b000000000000000000000000000000000000000000006d6700000000000000004925716b00000000000000000000000000000000000077716d6b676100000000000000000000000000000000000000000000000000000000000000000000676100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004913777100000000000000000000000000000000000000000000000000000000000049251377716b000000000000000000000000000000000000000000006d6700000000000000004925716b0000000000000000000000000000000000000000006d67610000000000000000000000000000000000000000000000000000000000000000716b676100000000000000000000000000000000000000000000000000000000000000000000000000000000000000004913777100000000000000000000000000000000000000000000000000000000000049251377716b000000000000000000000000000000000000000077716d6700000000000000004925716b0000000000000000000000000000000000000000006d6761000000000000000000000000000000000000000000000000000000000000000000006761000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def row (y : ℕ) := Nat.land 281474976710655 (Nat.shiftRight table (Nat.mul 48 y))

def step (f : ℕ → ℕ → Bool) (c : ℕ) :=
  cond (Nat.ble 90 c) (f 30 (Nat.sub c 90)) (f 90 c)

def allRows (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun _ => true)
    (fun _ g x => Bool.or (Nat.beq x 0)
      (Bool.and (step f (Nat.land x 255)) (g (Nat.shiftRight x 8))))

def misses (z H r : ℕ) : Bool := Bool.not (Nat.beq (Nat.mod z H) r)

theorem step_spec {f : ℕ → ℕ → Bool} {c z : ℕ}
    (hf : step f c = true) (hz : step (misses z) c = false) :
    ∃ H, (H = 30 ∨ H = 90) ∧ f H (z % H) = true := by
  simp only [step, Bool.cond_eq_ite] at hf hz
  split_ifs at hf hz
  · have he : z % 30 = Nat.sub c 90 :=
      by rw [misses, Bool.not_eq_false', Nat.beq_eq] at hz; exact hz
    exact ⟨30, Or.inl rfl, by rwa [he]⟩
  · have he : z % 90 = c := by rw [misses, Bool.not_eq_false', Nat.beq_eq] at hz; exact hz
    exact ⟨90, Or.inr rfl, by rwa [he]⟩

theorem allRows_spec {f : ℕ → ℕ → Bool} {n x z : ℕ}
    (hf : allRows f n x = true) (hz : allRows (misses z) n x = false) :
    ∃ H, (H = 30 ∨ H = 90) ∧ f H (z % H) = true := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    change (Nat.beq x 0 || (step f (x &&& 255) && allRows f n (x >>> 8))) = true at hf
    change (Nat.beq x 0 || (step (misses z) (x &&& 255) &&
      allRows (misses z) n (x >>> 8))) = false at hz
    rw [Bool.or_eq_false_iff, Bool.and_eq_false_imp] at hz
    rw [hz.1, Bool.false_or, Bool.and_eq_true] at hf
    cases he : step (misses z) (x &&& 255) with
    | false => exact step_spec hf.1 he
    | true => exact ih hf.2 (hz.2 he)

def verify (y z : ℕ) : Bool :=
  Bool.or (!admissible z) (Bool.or (!allRows (misses z) 6 (row y))
    (every (fun w => Bool.or (!admissible w) (!equation 4294967295 4294967296 90 y z w)) 90))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem checked : every (fun y => !admissible y || every (verify y) 90) 90 = true := by
  decide +kernel

def run (y : ℕ) (f : ℕ → ℕ → Bool) :=
  allRows f 6 (row (Nat.mod y 90))

theorem run_spec {y z w : ℕ} (h : Frame 17 257 65537 y z w)
    {f : ℕ → ℕ → Bool} (hr : run y f = true) :
    ∃ H, (H = 30 ∨ H = 90) ∧ f H (z % H) = true := by
  have gy := h.sixth.grow
  have gz := h.yz
  have gw := h.zw
  have hy := adm h.sixth.prime (by omega)
  have hz := adm h.lastPair.pz (by omega)
  have hw := adm h.lastPair.pw (by omega)
  have he : equation 4294967295 4294967296 90 (y % 90) (z % 90) (w % 90) = true :=
    h.residue_eq _ (adm_pos hy) (adm_pos hz) (adm_pos hw)
  have h₁ := every_spec checked (Nat.mod_lt y (by decide : 0 < 90))
  simp only [hy,Bool.not_true,Bool.false_or] at h₁
  have h₂ := every_spec h₁ (Nat.mod_lt z (by decide : 0 < 90))
  rw [verify, hz, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h₂
  have hm : allRows (misses (z % 90)) 6 (row (y % 90)) = false := by
    rcases h₂ with h₂ | h₂
    · rwa [Bool.not_eq_true'] at h₂
    · have h₃ := every_spec h₂ (Nat.mod_lt w (by decide : 0 < 90))
      simp only [hw,he,Bool.not_true,Bool.false_or] at h₃
      contradiction
  obtain ⟨H,hH,hf⟩ := allRows_spec hr hm
  have hd : H ∣ 90 := by rcases hH with rfl|rfl <;> decide
  rw [Nat.mod_mod_of_dvd _ hd] at hf
  exact ⟨H,hH,hf⟩

end
end Zed12.Wheel
end

section
namespace Zed12.Newton

noncomputable section

/-- Split one descending progression into blocks of the indicated size. -/
def chunks (b s n k E d T F y H l : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun x => Nat.ble (Nat.add x 1) l)
    (fun _ g x => Bool.or (Nat.ble (Nat.add x 1) l)
      (Bool.and (run b s n k E d T F y H x) (g (Nat.sub x (Nat.mul H n)))))

theorem chunks_spec {b s n k E d T F y H l N x z w : ℕ}
    (hv : Valid b s n k E)
    (hr : chunks b s n k E d T F y H l N x = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) (hl : l ≤ z) {j : ℕ} (hx : x = z + H*j) : False := by
  induction N generalizing x j with
  | zero =>
    change Nat.ble (x+1) l = true at hr
    rw [Nat.ble_eq] at hr
    omega
  | succ N ih =>
    change (Nat.ble (x+1) l || (run b s n k E d T F y H x &&
      chunks b s n k E d T F y H l N (x-H*n))) = true at hr
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at hr
    rcases hr with h₁ | ⟨h₁,h₂⟩
    · omega
    rcases lt_or_ge j n with hj|hj
    · exact run_spec hv h₁ h he hy hj hx
    · apply ih (j := j-n) h₂
      have := Nat.mul_le_mul_left H hj
      rw [Nat.mul_sub]
      omega

def line (b s n k E d T F y H l r i : ℕ) :=
  let x := Nat.add (Nat.mul H (Nat.div r H)) i
  chunks b s n k E d T F y H l 40 x

theorem line_spec {b s n k E d T F y H l r z w : ℕ} (hv : Valid b s n k E)
    (hr : line b s n k E d T F y H l r (z % H) = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) (hl : l ≤ z) (hu : z ≤ r) : False := by
  unfold line at hr
  apply chunks_spec hv hr h he hy hl (j := r/H-z/H)
  change H*(r/H)+z % H = z + H*(r/H-z/H)
  rw [Nat.mul_sub]
  have := Nat.div_add_mod z H
  have := Nat.mul_le_mul_left H (show z/H ≤ r/H from Nat.div_le_div_right hu)
  omega

structure Size where
  b : ℕ
  s : ℕ
  n : ℕ
  k : ℕ
  E : ℕ
  valid : Valid b s n k E

def writeLine (p : Size) (d T F y l r H i : ℕ) :=
  line p.b p.s p.n p.k p.E d T F y H l r i

def row (p p' : Size) (lo hi y : ℕ) :=
  let P := Nat.mul 4294967295 y
  let T := Nat.mul 4294967296 (Nat.sub y 1)
  let d := Nat.sub T P
  let F := Nat.sub (Nat.mul P T) (Nat.mul 3 d)
  let l := Alpha.first d T P hi
  let r := Alpha.last d T P lo
  Wheel.run y (fun H => cond (Nat.beq H 30)
    (writeLine p d T F y l r H) (writeLine p' d T F y l r H))

theorem row_spec {p p' : Size} {lo hi y z w : ℕ} (h : Frame 17 257 65537 y z w)
    (hl : 0 < lo) (hr : lo ≤ rad8 17 257 65537 y z w) (hh : rad8 17 257 65537 y z w ≤ hi)
    (hc : row p p' lo hi y = true) : False := by
  obtain ⟨h₁,h₂⟩ := h.sides.z_interval hl hr hh
  obtain ⟨H,hH,hc⟩ := Wheel.run_spec h hc
  simp only [Bool.cond_eq_ite] at hc
  split at hc
  · exact line_spec p.valid hc h.lastPair h.sum h.yz h₁ h₂
  · exact line_spec p'.valid hc h.lastPair h.sum h.yz h₁ h₂

end
end Zed12.Newton
end

section
namespace Zed12

def Slice (a b q lo hi x t : ℕ) : Prop :=
  ∀ y z w, Frame a b q y z w → lo ≤ rad8 a b q y z w →
    rad8 a b q y z w ≤ hi → x ≤ y → y < t → False

theorem Slice.join {a b q lo hi x t u : ℕ}
    (h₁ : Slice a b q lo hi x t) (h₂ : Slice a b q lo hi t u) : Slice a b q lo hi x u := by
  intro y z w h hl hr hx hu
  rcases lt_or_ge y t with hy|hy
  · exact h₁ y z w h hl hr hx hy
  · exact h₂ y z w h hl hr hy hu

theorem Slice.close {a b q lo hi x t u v : ℕ}
    (h : Slice a b q lo hi x t)
    (hx : x ≤ (C5 a b q+u)/(C5 a b q-A5 a b q))
    (ht : (C5 a b q+v)/(C5 a b q-A5 a b q) < t) :
    Closed a b q lo hi u v := by
  intro y z w hf hl hr hu hv
  obtain ⟨_,hy,hy'⟩ := hf.yRange hu hv
  rw [higher_eq] at hy
  exact h y z w hf hl hr (hx.trans ((le_max_right _ _).trans hy)) (hy'.trans_lt ht)

namespace Slice

noncomputable section

def scan (len : ℕ) (f : ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) f (fun b g i =>
    Bool.and (g i) (g (Nat.add i (Nat.shiftLeft len b))))

theorem scan_spec {len : ℕ} {f : ℕ → Bool} {b x i : ℕ}
    (h : scan len f b x = true) (hi : i < 2^b) : f (x+len*i) = true := by
  induction b generalizing x i with
  | zero =>
    rw [pow_zero] at hi
    rw [show i = 0 by omega,Nat.mul_zero,Nat.add_zero]
    exact h
  | succ b ih =>
    change (scan len f b x && scan len f b (x+(len <<< b))) = true at h
    rw [Bool.and_eq_true] at h
    by_cases h' : i < 2^b
    · exact ih h.1 h'
    rw [pow_succ] at hi
    have he := ih h.2 (i := i-2^b) (by omega)
    rwa [Nat.shiftLeft_eq,Nat.add_assoc,← Nat.left_distrib,Nat.add_sub_of_le (by omega)] at he

def six (f : ℕ → Bool) (x : ℕ) :=
  (f (Nat.add x 7) && f (Nat.add x 13)) &&
    ((f (Nat.add x 17) && f (Nat.add x 19)) && (f (Nat.add x 23) && f (Nat.add x 29)))

theorem six_spec {f : ℕ → Bool} {b x y : ℕ} (hx : x % 30 = 0)
    (hl : x ≤ y) (hr : y < x+30*2^b) (hp : y.Prime) (hy : 5 < y) (h₅ : y % 5 ≠ 1)
    (h : scan 30 (six f) b x = true) : f y = true := by
  apply apply_six (P := fun i => f i = true) _ hx hl hr hp hy h₅
  intro i hi
  have he := scan_spec h hi
  simp only [six,Bool.and_eq_true] at he
  exact he

def reject (a b q y : ℕ) :=
  Bool.or (Bool.not (Nat.beq (Nat.gcd y bulk10) 1))
    (Bool.or (Nat.beq (Nat.mod y a) 1)
      (Bool.or (Bool.not (Nat.beq (Nat.gcd y bulk17) 1))
        (Bool.or (Nat.beq (Nat.mod y b) 1) (Nat.beq (Nat.mod y q) 1))))

theorem reject_false {a b q y : ℕ} (h : Eligible a b q y) :
    reject a b q y = false := by
  obtain ⟨hy,hp,_,ha,hb,hq⟩ := h
  have h' := prime_gcd10 hp (by omega)
  have ne {n : ℕ} (hn : y % n ≠ 1) : Nat.beq (Nat.mod y n) 1 = false :=
    Bool.eq_false_iff.mpr (fun e => hn (Nat.beq_eq.mp e))
  rw [reject,h',prime_gcd17 hp hy,ne ha,ne hb,ne hq]
  rfl

def screen (a b q : ℕ) (f : ℕ → Bool) :=
  scan 30 (six (fun y => Bool.or (reject a b q y) (f y)))

theorem certify {a b q lo hi x k : ℕ} {f : ℕ → Bool}
    (he : ∀ y z w, Frame a b q y z w → lo ≤ rad8 a b q y z w →
      rad8 a b q y z w ≤ hi → f y = true → False)
    (h₀ : 131072 < x) (hx : x % 30 = 0) (hc : screen a b q f k x = true) :
    Slice a b q lo hi x (x+30*2^k) := by
  intro y z w h hl hr hy ht
  have hp := h.eligible (h₀.trans_le hy)
  have hw := six_spec hx hy ht hp.2.1 (by omega) hp.2.2.1 hc
  rw [reject_false hp,Bool.false_or] at hw
  exact he y z w h hl hr hw

theorem packed {lo hi x k : ℕ} {p p' : Newton.Size}
    (hl : 0 < lo) (h₀ : 131072 < x) (hx : x % 30 = 0)
    (hc : screen 17 257 65537 (Newton.row p p' lo hi) k x = true) :
    Slice 17 257 65537 lo hi x (x+30*2^k) :=
  certify (fun _ _ _ h => Newton.row_spec h hl) h₀ hx hc

end
end Slice
end Zed12
end

section
namespace Zed12.Slice

noncomputable section

def omit16 (a b q y : ℕ) :=
  Bool.or (Bool.not (Nat.beq (Nat.gcd y bulk10) 1))
    (Bool.or (Nat.beq (Nat.mod y a) 1)
      (Bool.or (Bool.not (Nat.beq (Nat.gcd y bulk16) 1))
        (Bool.or (Nat.beq (Nat.mod y b) 1) (Nat.beq (Nat.mod y q) 1))))

theorem omit16_false {a b q y : ℕ} (h : Eligible a b q y) :
    omit16 a b q y = false := by
  obtain ⟨hy,hp,_,ha,hb,hq⟩ := h
  have h' := prime_gcd10 hp (by omega)
  have ne {n : ℕ} (hn : y % n ≠ 1) : Nat.beq (Nat.mod y n) 1 = false :=
    Bool.eq_false_iff.mpr (fun e => hn (Nat.beq_eq.mp e))
  rw [omit16,h',prime_gcd16 hp (by omega),ne ha,ne hb,ne hq]
  rfl

def check16 (a b q : ℕ) (f : ℕ → Bool) :=
  scan 30 (six (fun y => Bool.or (omit16 a b q y) (f y)))

def Group (g : ℕ → Bool) (m : ℕ) : ℕ → ℕ → Prop :=
  Nat.rec (motive := fun _ => ℕ → Prop)
    (fun x => g x = true)
    (fun b u x => u x ∧ u (Nat.add x (Nat.shiftLeft m b)))

theorem whole {len : ℕ} {f : ℕ → Bool} {b x k : ℕ}
    (h : Group (scan len f k) (len*2^k) b x) :
    scan len f (k+b) x = true := by
  induction b generalizing x with
  | zero => exact h
  | succ b ih =>
    change (Group (scan len f k) (len*2^k) b x ∧
      Group (scan len f k) (len*2^k) b (x+((len*2^k) <<< b))) at h
    change (scan len f (k+b) x && scan len f (k+b) (x+(len <<< (k+b)))) = true
    rw [Bool.and_eq_true]
    refine ⟨ih h.1,?_⟩
    rw [Nat.shiftLeft_eq,pow_add,← Nat.mul_assoc,← Nat.shiftLeft_eq]
    exact ih h.2

theorem certify16 {a b q lo hi x k : ℕ} {f : ℕ → Bool}
    (he : ∀ y z w, Frame a b q y z w → lo ≤ rad8 a b q y z w →
      rad8 a b q y z w ≤ hi → f y = true → False)
    (h₀ : 131072 < x) (hx : x % 30 = 0) (hc : check16 a b q f k x = true) :
    Slice a b q lo hi x (x+30*2^k) := by
  intro y z w h hl hr hy ht
  have hp := h.eligible (h₀.trans_le hy)
  have hw := six_spec hx hy ht hp.2.1 (by omega) hp.2.2.1 hc
  rw [omit16_false hp,Bool.false_or] at hw
  exact he y z w h hl hr hw

theorem group16 {a b q lo hi x k j : ℕ} {f : ℕ → Bool}
    (he : ∀ y z w, Frame a b q y z w → lo ≤ rad8 a b q y z w →
      rad8 a b q y z w ≤ hi → f y = true → False)
    (h₀ : 131072 < x) (hx : x % 30 = 0)
    (hc : Group (check16 a b q f k) (30*2^k) j x) :
    Slice a b q lo hi x (x+30*2^(k+j)) :=
  certify16 he h₀ hx (whole hc)

end
end Zed12.Slice
end

section
namespace Zed12.Guarded
open Newton
noncomputable section

def stage (b s n k E a D U Y : ℕ) (g : ℕ → Bool) (v p : ℕ) : Bool :=
  let d := Nat.sub (bit b) 1
  Bool.and (Nat.ble U (Nat.add (Nat.mul Y n) (Nat.mul (Nat.sub a (Nat.mul D n)) v)))
    (Bool.and (Nat.ble (Nat.add (Nat.mul 2 v) 1) (Nat.mul d (Nat.add E 1)))
      (Bool.and (Nat.ble (Nat.add (Nat.add E E) 1) (bit s))
        (g (mask b s n (Nat.add E E) (usingCache b n k p)))))

noncomputable def screen (b s n k E a D U Y : ℕ) (g : ℕ → Bool) : Bool :=
  Bool.and (Nat.ble Y (Nat.mul D (Nat.div U a)))
    (Bool.and (Nat.ble (Nat.add (Nat.mul D n) 1) a)
      (evaluate n (Nat.sub (bit b) 1) k a D U Y E (stage b s n k E a D U Y g)))

theorem screen_spec {b s n k E a D U Y : ℕ} {g : ℕ → Bool}
    (hv : Valid b s n k E) (h : screen b s n k E a D U Y g = true) :
    ∃ z, g z = true ∧ ∀ j w, j < n → U = Y*j + (a-D*j)*(bit s*w) →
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
  obtain ⟨hy, ht, hl, hf, hh, hg⟩ := h
  have hp : Nat.div (Nat.shiftLeft (numer c d 0 (k+1)) (Nat.mul b n))
        (Nat.pow d (Nat.add k 2)) = packed c d n (k+1) := by
    change (numer c d 0 (k+1) <<< (b*n)) / d^(k+1+1) = _
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm, packed, hd']
  refine ⟨markers b s n (E+E) (packed c d n (k+1)), ?_, ?_⟩
  · rw [← hp, ← mask_eq (by omega : 1 < 2^b)]
    exact hg
  · intro j w hj he
    rw [bit_eq] at hh he
    apply markers_spec hv.width hh (by omega)
    rw [poly_shift] at hl hf
    have hm : 2^s ∣ d+1 := by rw [hd']; exact Nat.pow_dvd_pow 2 hv.width.le
    have hu := carry_hit (k := k+1) (d := d) (by omega) hv.degree hy ht hl hd hf hm hj he
    rw [hd'] at hu
    exact hu

def batch (b s n k E a D U Y : ℕ) (test : ℕ → Bool) : Bool :=
  screen b s n k E a D U Y
    (visit b s (locate b s) (fun i => test (Nat.sub n (Nat.add i 1))) 256)

theorem batch_spec {b s n k E a D U Y : ℕ} {test : ℕ → Bool}
    (hv : Valid b s n k E) (h : batch b s n k E a D U Y test = true)
    {j w : ℕ} (hj : j < n) (hw : U = Y*j + (a-D*j)*(bit s*w)) :
    test j = true := by
  obtain ⟨v,hv',hm⟩ := screen_spec hv h
  have hu := visit_spec (by have := hv.width; omega) hv' (hm j w hj hw)
  change test (n-(n-(j+1)+1)) = true at hu
  rwa [show n-(n-(j+1)+1) = j by omega] at hu

noncomputable def run (b s n k E d T F y H x : ℕ) : Bool :=
  let a := Nat.sub (Nat.mul d x) T
  let D := Nat.mul d H
  let U := Nat.shiftLeft (Nat.sub (Nat.mul T (Nat.sub x 1)) 3) s
  let Y := Nat.shiftLeft (Nat.mul T H) s
  batch b s n k E a D U Y (trial d T F y a D)

theorem run_spec {b s n k E d T F y H x z w : ℕ}
    (hv : Valid b s n k E) (hr : run b s n k E d T F y H x = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) {j : ℕ} (hj : j < n) (hx : x = z + H*j) : False := by
  have hz := h.pz.one_lt
  have h₁ : d*x-T-d*H*j = d*z-T := by
    rw [hx, Nat.mul_add, Nat.mul_assoc]; omega
  have h₂ : T*(x-1)-3 = T*H*j + (d*z-T)*w := by
    rw [show x-1 = (z-1)+H*j by omega, Nat.mul_add, ← Nat.mul_assoc T H,
      h.identity he]
    omega
  unfold run at hr
  have hl := batch_spec (w := w) hv hr hj (by
    change ((T*(x-1)-3) <<< s) = ((T*H) <<< s)*j + (d*x-T-d*H*j)*(bit s*w)
    rw [h₂,h₁,Nat.shiftLeft_eq,Nat.shiftLeft_eq,bit_eq]
    ring)
  change (!Nat.beq (F % (d*x-T-d*H*j)) 0 || pass d T F y (d*x-T-d*H*j)) = true at hl
  rw [h₁, Nat.mod_eq_zero_of_dvd h.dvd, pass_false h hy] at hl
  contradiction

/-- Split one descending progression into blocks of the indicated size. -/
def chunks (b s n k E d T F y H l : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool)
    (fun x => Nat.ble (Nat.add x 1) l)
    (fun _ g x => Bool.or (Nat.ble (Nat.add x 1) l)
      (Bool.and (run b s n k E d T F y H x) (g (Nat.sub x (Nat.mul H n)))))

theorem chunks_spec {b s n k E d T F y H l N x z w : ℕ}
    (hv : Valid b s n k E)
    (hr : chunks b s n k E d T F y H l N x = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) (hl : l ≤ z) {j : ℕ} (hx : x = z + H*j) : False := by
  induction N generalizing x j with
  | zero =>
    change Nat.ble (x+1) l = true at hr
    rw [Nat.ble_eq] at hr
    omega
  | succ N ih =>
    change (Nat.ble (x+1) l || (run b s n k E d T F y H x &&
      chunks b s n k E d T F y H l N (x-H*n))) = true at hr
    rw [Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at hr
    rcases hr with h₁ | ⟨h₁,h₂⟩
    · omega
    rcases lt_or_ge j n with hj|hj
    · exact run_spec hv h₁ h he hy hj hx
    · apply ih (j := j-n) h₂
      have := Nat.mul_le_mul_left H hj
      rw [Nat.mul_sub]
      omega

def line (b s n k E d T F y H l r i : ℕ) :=
  let x := Nat.add (Nat.mul H (Nat.div r H)) i
  chunks b s n k E d T F y H l 40 x

theorem line_spec {b s n k E d T F y H l r z w : ℕ} (hv : Valid b s n k E)
    (hr : line b s n k E d T F y H l r (z % H) = true)
    (h : LastPair d T F z w) (he : T*(z+w) = d*(z*w) + T + 3)
    (hy : y < z) (hl : l ≤ z) (hu : z ≤ r) : False := by
  unfold line at hr
  apply chunks_spec hv hr h he hy hl (j := r/H-z/H)
  change H*(r/H)+z % H = z + H*(r/H-z/H)
  rw [Nat.mul_sub]
  have := Nat.div_add_mod z H
  have := Nat.mul_le_mul_left H (show z/H ≤ r/H from Nat.div_le_div_right hu)
  omega

def writeLine (p : Size) (d T F y l r H i : ℕ) :=
  line p.b p.s p.n p.k p.E d T F y H l r i

def row (p p' : Size) (lo hi y : ℕ) :=
  let P := Nat.mul 4294967295 y
  let T := Nat.mul 4294967296 (Nat.sub y 1)
  let d := Nat.sub T P
  let F := Nat.sub (Nat.mul P T) (Nat.mul 3 d)
  let l := Alpha.first d T P hi
  let r := Alpha.last d T P lo
  Wheel.run y (fun H => cond (Nat.beq H 30)
    (writeLine p d T F y l r H) (writeLine p' d T F y l r H))

theorem row_spec {p p' : Size} {lo hi y z w : ℕ} (h : Frame 17 257 65537 y z w)
    (hl : 0 < lo) (hr : lo ≤ rad8 17 257 65537 y z w) (hh : rad8 17 257 65537 y z w ≤ hi)
    (hc : row p p' lo hi y = true) : False := by
  obtain ⟨h₁,h₂⟩ := h.sides.z_interval hl hr hh
  obtain ⟨H,hH,hc⟩ := Wheel.run_spec h hc
  simp only [Bool.cond_eq_ite] at hc
  split at hc
  · exact line_spec p.valid hc h.lastPair h.sum h.yz h₁ h₂
  · exact line_spec p'.valid hc h.lastPair h.sum h.yz h₁ h₂

theorem lump {l h x k j : ℕ} (p p' : Size)
    (ht : 0 < l ∧ 131072 < x ∧ x % 30 = 0)
    (hc : Slice.Group (Slice.check16 17 257 65537 (row p p' l h) k) (30*2^k) j x) :
    Slice 17 257 65537 l h x (x+30*2^(k+j)) :=
  Slice.group16 (fun _ _ _ hf => row_spec hf ht.1) ht.2.1 ht.2.2 hc
end

end Zed12.Guarded
end

section
namespace Zed12.Guarded
open Newton
noncomputable section

def listTest (f : ℕ → Bool) (x step : ℕ) : ℕ → Prop :=
  Nat.rec (motive := fun _ => Prop) True (fun j prev => prev ∧ f (x+step*j) = true)

theorem series {l h x k n : ℕ} (p p' : Size)
    (ht : 0 < l ∧ 131072 < x ∧ x % 30 = 0)
    (hc : listTest (Slice.check16 17 257 65537 (row p p' l h) k) x (30*2^k) n) :
    Slice 17 257 65537 l h x (x+(30*2^k)*n) := by
  induction n with
  | zero =>
    intro y z w _ _ _ h₁ h₂
    omega
  | succ n ih =>
    change listTest _ _ _ n ∧
      Slice.check16 17 257 65537 (row p p' l h) k (x+30*2^k*n) = true at hc
    have hu : (x+30*2^k*n) % 30 = 0 := by rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,ht.2.2]
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Slice.join (ih hc.1) (Slice.certify16 (fun _ _ _ hf => row_spec hf ht.1)
      (ht.2.1.trans_le (Nat.le_add_right _ _)) hu hc.2)

end
end Zed12.Guarded
end

section
namespace Zed12.Guarded

open Newton
noncomputable section

def quickRow (stride : ℕ) (p : Size) (lo hi y : ℕ) :=
  let P := Nat.mul 4294967295 y
  let T := Nat.mul 4294967296 (Nat.sub y 1)
  let d := Nat.sub T P
  let F := Nat.sub (Nat.mul P T) (Nat.mul 3 d)
  let l := Alpha.first d T P hi
  let r := Alpha.last d T P lo

  let f := writeLine p d T F y l r
  cond (Nat.beq stride 2) (f 2 1) (Bool.and (f 6 1) (f 6 5))

theorem quickRow_spec {p : Size} {stride lo hi y z w : ℕ} (h : Frame 17 257 65537 y z w)
    (hl : 0 < lo) (hr : lo ≤ rad8 17 257 65537 y z w) (hh : rad8 17 257 65537 y z w ≤ hi)
    (hc : quickRow stride p lo hi y = true) : False := by
  obtain ⟨h₁,h₂⟩ := h.sides.z_interval hl hr hh
  have hy := h.sixth.grow
  have hz := h.yz
  have h₃ : z % 2 ≠ 0 := prime_remainder h.lastPair.pz 2 (by decide) (by omega)
  have h₄ : z % 3 ≠ 0 := prime_remainder h.lastPair.pz 3 (by decide) (by omega)
  simp only [quickRow, Bool.cond_eq_ite] at hc
  split at hc
  · conv at hc => lhs; arg 9; rw [show 1 = z % 2 by omega]
    exact line_spec p.valid hc h.lastPair h.sum h.yz h₁ h₂
  · rw [Bool.and_eq_true] at hc
    rcases (show z % 6 = 1 ∨ z % 6 = 5 by omega) with hu|hu
    · have hj := hc.1
      conv at hj => lhs; arg 9; rw [← hu]
      exact line_spec p.valid hj h.lastPair h.sum h.yz h₁ h₂
    · have hj := hc.2
      conv at hj => lhs; arg 9; rw [← hu]
      exact line_spec p.valid hj h.lastPair h.sum h.yz h₁ h₂

theorem swift {l h x k n : ℕ} (stride : ℕ) (p : Size)
    (ht : 0 < l ∧ 131072 < x ∧ x % 30 = 0)
    (hc : listTest (Slice.check16 17 257 65537 (quickRow stride p l h) k) x (30*2^k) n) :
    Slice 17 257 65537 l h x (x+(30*2^k)*n) := by
  induction n with
  | zero =>
    intro y z w _ _ _ h₁ h₂
    omega
  | succ n ih =>
    change listTest _ _ _ n ∧
      Slice.check16 17 257 65537 (quickRow stride p l h) k (x+30*2^k*n) = true at hc
    have hu : (x+30*2^k*n) % 30 = 0 := by rw [Nat.mul_assoc,Nat.add_mul_mod_self_left,ht.2.2]
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact Slice.join (ih hc.1) (Slice.certify16 (fun _ _ _ hf => quickRow_spec hf ht.1)
      (ht.2.1.trans_le (Nat.le_add_right _ _)) hu hc.2)

end

end Zed12.Guarded
end

namespace Zed12.Roll

def c263_14107 : ℕ := 0x7b4c008600073ad0001927b4700000000000377400009e63477b4c008600073d58001935b4600000000000378d00009e9b467b4c008600073e0000193934500000000000379300009cb7457b4c008600073e6800193b94400000000000379780009eb3447b4c00860007419800194d3430000000000037b700009d07437b4c0086000743180019557420000000000037c580009d27427b4c0086000744d000195ed410000000000037d680009d4d417b4c0086000745780019627400000000000037dd00009d5b407b4c00860007470000196ab3f0000000000037ec00009d7d3f7b4c008600074810001970b3e0000000000037f680009d933e7b4c008600074c0000198633d00000000000381d80009de93d7b4c008600074d8800198eb3c00000000000382c80009e0b3c7b4c008600074df800199113b00000000000383100009e153b7b4c008600074ea0001994b3a00000000000383780009e233a7b4c008600074f4800199853900000000000383e00009e31397b4c0086000750d00019a0d3800000000000384d00009e53387b4c0086000752980019aa93700000000000385e80009e7b377b4c0086000754980019b593600000000000387200009ea7367b4c0086000755e80019bcf3500000000000387f80009ec3357b4c0086000757780019c593400000000000388f00009ee5347b4c008600075a300019d45330000000000038a980009f21337b4c008600075bf80019de5320000000000038bb80009f49327b4c008600075ca80019e1f310000000000038c200009f57317b4c008600075eb00019ed3300000000000038d600009f85307b4c008600075ee80019ee72f0000000000038d880009f892f7b4c0086000760f80019f9b2e0000000000038ec80009fb52e7b4c008600076258001a0152d0000000000038fa00009fd52d7b4c0086000762d0001a03d2c0000000000038fe80009fdf2c7b4c008600076518001a1072b0000000000039158000a0112b7b4c008600076590001a12f2a00000000000391a0000a01b2a7b4c008600076640001a16b290000000000039208000a029297b4c0086000766f0001a1a9280000000000039278000a039287b4c008600076908001a2612700000000000393c0000a067277b4c008600076c80001a3932600000000000395e8000a0b3267b4c008600076ed8001a461250000000000039758000a0e7257b4c008600076f90001a49f2400000000000397c8000a0f5247b4c0086000770b8001a507230000000000039880000a10f237b4c008600077170001a5452200000000000398f0000a11f227b4c008600077260001a599210000000000039988000a133217b4c0086000774f8001a67d200000000000039b20000a16d207b4c008600077760001a74f1f0000000000039c98000a1a11f7b4d2286000779800019ee11e604b9e9000031d90000c5191e0000000000039df0000a1d11e7b4d228600077ab80019f471d604b9e9000031e28000c53f1d0000000000039ea8000a1eb1d7b4d228600077af00019f5d1c604b9e9000031e40000c5451c0000000000039ed0000a1ef1c7b4d228600077b700019f851b604b9e9000031e80000c5551b0000000000039f20000a1fb1b7b4d228600077f10001a0bb1a604b9e9000032048000c5c51a000000000003a158000a2491a7b4d2286000781f8001a1b519604b9e90000321b0000c61f19000000000003a328000a289197b4d228600078370001a23318604b9e9000032268000c64b18000000000003a410000a2a9187b4d2286000785a0001a2f117604b9e9000032380000c68f17000000000003a568000a2d9177b4d2286000785e0001a30516604b9e90000323a0000c69716000000000003a590000a2df167b4d228600078818001a3c315604b9e90000324b8000c6db15000000000003a6f0000a30f157b4d228600078950001a42d14604b9e9000032550000c70114000000000003a7b0000a32b147b4d228600078a10001a46d13604b9e90000325b0000c71713000000000003a828000a33b137b4d228600078bd0001a50112604b9e9000032688000c74d12000000000003a938000a361127b4d228600078c88001a54111604b9e90000326e8000c76511000000000003a9b0000a371117b4d228600079188001a6ed10604b9e9000032958000c7ff10000000000003acc0000a3df107b4d228600079490001a7f10f604b9e9000032ad0000c85b0f000000000003aea0000a4210f7b4d2286000794d0001a8050e604b9e9000032af0000c8630e000000000003aec8000a4270e7b4d228600079610001a8730d604b9e9000032b90000c88b0d000000000003af90000a4430d7b4d2286000798a0001a94b0c604b9e9000032cd0000c8d90c000000000003b120000a4790c7b4d228600079ae8001aa110b604b9e9000032df0000c91f0b000000000003b288000a4ad0b7b4db486000793f0001a2590a604b9e9000033a18000c9c50a603b869400030578000bf5d0a000000000003b5e0000a5230a7b4db486000795f8001a2c509604b9e9000033ac0000c9ed09603b869400030610000bf8109000000000003b6a8000a53f097b4db48600079790001a31d08604b9e9000033b48000ca0d08603b869400030680000bf9f08000000000003b750000a555087b4db48600079ad0001a3c907604b9e9000033c50000ca4d07603b869400030770000bfd907000000000003b898000a583077b4db48600079c08001a40b06604b9e9000033cb0000ca6506603b8694000307d0000bff106000000000003b910000a595067b4db4860007a0e8001a51105604b9e9000033e48000cac505603b869400030938000c04905000000000003bb00000a5d9057b4db4860007a3c8001a5a904604b9e9000033f30000caff04603b869400030a08000c07d04000000000003bc20000a601047b4db4860007a5d0001a61703604b9e9000033fd8000cb2703603b869400030aa0000c0a303000000000003bcf8000a61f037b4db4860007a638001a62d02604b9e9000033ff8000cb2f02603b869400030ac0000c0a902000000000003bd20000a625027b4db4860007ac68001a77901604b9e90000341f8000cba901603b869400030c88000c11b01000000000003bf90000a67b017b4db4860007ad40001a7a500604b9e9000034238000cbbb00603b869400030cc8000c12900000000000003bfe8000a687007b4db4860007b028001a840ff604b9e9000034328000cbf2ff603b869400030da0000c15cff000000000003c110000a6aeff7b4db4860007b238001a8b0fe604b9e90000343d8000cc1cfe603b869400030e38000c182fe000000000003c1e0000a6ccfe7b4db4860007b2a8001a8c6fd604b9e90000343f8000cc24fd603b869400030e58000c18afd000000000003c208000a6d2fd7b4db4860007b740001a9d4fc604b9e9000034590000cc88fc603b869400030fc8000c1e6fc000000000003c408000a718fc7b4db4860007b7c8001aa00fb604b9e90000345d8000cc98fb603b869400031008000c1f4fb000000000003c460000a724fb7b4db4860007bbd8001ab54fa604b9e90000347e0000cd16fa603b8694000311d8000c268fa000000000003c6e0000a77efa7b4db4860007be98001ac36f9604b9e9000034940000cd6af9603b869400031318000c2b4f9000000000003c890000a7baf97b4db4860007bff0001aca8f8604b9e90000349e8000cd94f8603b8694000313b0000c2dcf8000000000003c968000a7d8f87b4db4860007c198001ad32f7604b9e9000034ac0000cdc6f7603b869400031470000c30af7000000000003ca68000a7fcf77b4db4860007c2b0001ad8ef6604b9e9000034b48000cde8f6603b8694000314f0000c32af6000000000003cb18000a814f67b4e448600077c10001a3fcf5604b9e9000034bb8000ce02f5603b869400031550000c340f5000000000003cb98000a826f57b4e448600077f58001a4b0f4604b9e9000034cd0000ce46f4603b869400031650000c380f4000000000003ccf8000a856f47b4e448600078308001a57af3604b9e9000034e10000ce92f3603b869400031770000c3c6f3000000000003ce80000a88cf37b4e448600078940001a6cef2604b9e9000035028000cf14f2603b869400031950000c43cf2000000000003d118000a8e8f27b4e4486000789b0001a6e4f1604b9e9000035048000cf1cf1603b869400031970000c444f1000000000003d140000a8eef17b4e448600078eb0001a7f6f0604b9e90000351f8000cf84f0603b869400031af0000c4a4f0000000000003d358000a938f07b4e448600078f88001a824ef604b9e9000035240000cf96ef603b869400031b38000c4b4ef000000000003d3b0000a946ef7b4e448600078ff0001a83cee604b9e9000035268000cf9eee603b869400031b58000c4bcee000000000003d3e0000a94cee7b4e4486000790c8001a868ed604b9e90000352b0000cfb0ed603b869400031b98000c4cced000000000003d438000a958ed7b4e448600079208001a8aeec604b9e9000035318000cfcaec603b869400031bf8000c4e4ec000000000003d4c0000a96aec7b4e448600079b58001aaaaeb604b9e9000035640000d08ceb603b869400031ec8000c596eb000000000003d898000a9f4eb7b4e448600079ca0001aaf0ea604b9e90000356a8000d0a6ea603b869400031f30000c5aeea000000000003d920000aa06ea7b4e448600079ec0001ab64e9604b9e9000035760000d0d2e9603b869400031fd0000c5d6e9000000000003da08000aa26e97b4e44860007a298001ac36e8604b9e90000358b0000d122e8603b869400032100000c620e8000000000003dba0000aa60e87b4e44860007a3e0001ac7ee7604b9e9000035920000d13ce7603b869400032160000c638e7000000000003dc28000aa72e77b4e44860007aba8001ae26e6604b9e9000035bb8000d1dee6603b8694000323b8000c6cce6000000000003df68000aae4e67b4e44860007b620001b062e5604b9e9000035f40000d2b8e5603b8694000326e8000c794e5000000000003e3c0000ab80e57b4e44860007b690001b07ae4604b9e9000035f68000d2c0e4603b869400032708000c79ce4000000000003e3f0000ab86e47b4e44860007b770001b0aae3604b9e9000035fb0000d2d4e3603b869400032750000c7aee3000000000003e448000ab94e37b4e44860007ba88001b152e2604b9e90000360c0000d314e2603b869400032840000c7e8e2000000000003e590000abc0e27b4ed6860007bbe0001da84e100000000000549b00014b58e1604b329000036b68000d32ee1603b8694000328a0000c802e1000000000003e620000abd4e17b4ed6860007bf68001db5ae00000000000054b480014be2e0604b329000036ca0000d378e0603b8694000329b8000c844e0000000000003e798000ac08e07b4ed6860007c130001dbc8df0000000000054c100014c28df604b329000036d40000d39edf603b869400032a40000c866df000000000003e858000ac22df7b4ed6860007c938001ddb2de0000000000054fb00014d62de604b329000037000000d444de603b869400032cb0000c900de000000000003ebb0000ac9ade7b4ed6860007ca98001de04dd00000000000550480014d96dd604b329000037078000d460dd603b869400032d18000c91add000000000003ec40000acaedd7b4ed6860007ccd8001de8cdc00000000000551500014deedc604b329000037138000d490dc603b869400032dc8000c944dc000000000003ed30000accedc7b4ed6860007cea0001defadb00000000000552200014e36db604b3290000371d8000d4b4db603b869400032e58000c968db000000000003edf0000aceadb7b4ed6860007d000001df4eda00000000000552b80014e6ada604b329000037250000d4d0da603b869400032ec0000c980da000000000003ee80000acfeda7b4ed6860007d3a0001e02ad900000000000554580014ef8d9604b329000037390000d51cd9603b869400032fd8000c9c6d9000000000003f000000ad34d97b4ed6860007d918001e178d800000000000556d00014fced8604b329000037570000d58ed8603b869400033180000ca2ed8000000000003f248000ad84d87b4ed6860007da78001e1ccd700000000000557700015004d7604b3290000375e8000d5aad7603b8694000331e8000ca48d7000000000003f2d8000ad98d77b4ed6860007ddb0001e28ed600000000000558e00015082d6604b329000037700000d5eed6603b8694000332e0000ca86d6000000000003f430000adc8d67b4ed6860007de98001e2c6d5000000000005594800150a6d5604b329000037750000d600d5603b869400033328000ca98d5000000000003f490000add6d57b4ed6860007df10001e2e2d4000000000005598000150b8d4604b329000037778000d60ad4603b869400033350000caa0d4000000000003f4c8000addcd47b4ed6860007e6f0001e4c2d30000000000055d0800151ecd3604b329000037a30000d6aed3603b8694000335b0000cb36d3000000000003f808000ae50d37b4ed6860007e858001e518d20000000000055da80015222d2604b329000037aa8000d6cad2603b869400033620000cb52d2000000000003f8a0000ae66d27b4ed6860007ea30001e588d10000000000055e80001526ad1604b329000037b48000d6f2d1603b8694000336b0000cb74d1000000000003f968000ae80d17b4ed6860007edf0001e66cd0000000000005603000152fcd0604b329000037c90000d73ed0603b8694000337d0000cbbcd0000000000003faf0000aeb8d07b4ed6860007f2a8001e78acf000000000005624800153b4cf604b329000037e30000d7a0cf603b869400033940000cc16cf000000000003fce8000aefecf7b4ed6860007f410001e7e0ce00000000000562e800153ecce604b329000037eb0000d7bece603b8694000339a8000cc30ce000000000003fd80000af12ce7b4ed6860007f670001e870cd00000000000563f80015448cd604b329000037f78000d7f0cd603b869400033a60000cc5ecd000000000003fe78000af36cd00000000000566880014a88cc604b329000038170000d5becc603b869400033c20000cccacc00000000000400d8000af8acc00000000000568080014b06cb604b329000038298000d602cb603b869400033d20000cd0acb0000000000040240000afbacb00000000000568b00014b3cca604b329000038310000d620ca603b869400033d90000cd26ca00000000000402d8000afd0ca00000000000569200014b60c9604b329000038368000d632c9603b869400033dd8000cd38c90000000000040338000afdec90000000000056d080014ca6c8604b329000038660000d6e4c8603b869400034078000cddec800000000000406d8000b05ec80000000000056e880014d26c7604b329000038788000d728c7603b869400034180000ce1ec70000000000040840000b090c70000000000056f300014d5cc6604b329000038808000d746c6603b8694000341f8000ce3ac600000000000408e0000b0a6c600000000000573280014ea6c5604b329000038b10000d7fac5603b8694000344a0000cee2c50000000000040c88000b128c500000000000576480014faac4604b329000038d70000d888c4603b8694000346b8000cf66c40000000000040f68000b18ec40000000000057798001501ac3604b329000038e78000d8c4c3603b8694000347a0000cf9ec300000000000410a8000b1bac30000000000057c9000151b8c2604b329000039238000d9a4c2603b869400034af8000d070c20000000000041538000b25ec20000000000057d0000151dcc1604b329000039290000d9bac1603b869400034b48000d084c100000000000415a0000b26cc10000000000057db00015216c0604b329000039318000d9d8c0603b869400034bb8000d0a0c00000000000041648000b282c00000000000057ff800152d4bf604b3290000394d8000da40bf603b869400034d40000d102bf0000000000041860000b2cebf00000000000581c8001536cbe604b329000039638000da92be603b869400034e80000d14ebe0000000000041a10000b30abe00000000000582b800153babd604b3290000396f0000dabcbd603b869400034f20000d176bd0000000000041ae8000b328bd0000000000057d680015454bc604b329000039858000db10bc603b869400035058000d1c4bc0000000000041ca0000b364bc0000000000057f9800154dabb604b329000039990000db58bb603b869400035170000d208bb0000000000041e20000b39abb0000000000058180001554eba604b329000039aa0000db98ba603b869400035260000d244ba0000000000041f68000b3c8ba00000000000582200015576b9604b329000039b00000dbaeb9603b8694000352b0000d258b90000000000041fd8000b3d6b900000000000586e0001510cb8604ac8900003a8c8000dc4cb80000000000042318000b44ab800000000000587d80015144b7604ac8900003a958000dc6cb700000000000423c0000b462b70000000000058a1800151ccb6604ac8900003aaa0000dcb6b60000000000042548000b498b60000000000058b100015206b5604ac8900003ab28000dcd8b500000000000425f0000b4aeb50000000000058df000152b4b4604ac8900003acd0000dd38b400000000000427e8000b4f6b40000000000058f900015316b3604ac8900003adc0000dd6eb30000000000042900000b51cb300000000000593c80015414b2604ac8900003b028000ddfcb20000000000042be0000b582b200000000000594c80015450b1604ac8900003b0b8000de1cb10000000000042c90000b59ab1000000000005966800154b2b0604ac8900003b1a8000de52b00000000000042da8000b5c2b000000000000599e000155a0af604ac8900003b3e8000ded6af0000000000043058000b622af0000000000059a9800155daae604ac8900003b478000def8ae0000000000043108000b63aae0000000000059c500015666ad604ac8900003b5d0000df44ad00000000000432a0000b672ad0000000000059d0800156a2ac604ac8900003b660000df66ac0000000000043348000b68aac0000000000059e400015706ab604ac8900003b758000df9eab0000000000043470000b6b2ab000000000005a43000158ecaa604ac8900003bbf0000e0acaa00000000000439e8000b776aa000000000005a4f0001592aa9604ac8900003bc88000e0cea90000000000043aa0000b78ea9000000000005a6b000159b8a8604ac8900003bde0000e11ca80000000000043c38000b7c8a8000000000005a7f80015a20a7604ac8900003bed8000e156a70000000000043d68000b7f0a7000000000005a8b80015a5ea6604ac8900003bf70000e178a60000000000043e18000b80aa6000000000005aa780015aeea5604ac8900003c0d0000e1c8a50000000000043fb8000b844a5000000000005b0580015ccca4604ac8900003c558000e2d2a40000000000044528000b904a4000000000005b11800162dca3604ac8900003c5f8000e2f4a3000000000003e8d8000b91ea3000000000005b368001639ea2604ac8900003c7c0000e35ea2000000000003eab8000b96aa2000000000005b6000016476a1604ac8900003c9c0000e3d2a1000000000003ecd8000b9bea1000000000005b6c800164b6a0604ac8900003ca60000e3f6a0000000000003ed80000b9d8a0000000000005b79000164f89f604ac8900003caf8000e41a9f000000000003ee20000b9f29f000000000005bab800165fe9e604ac8900003cd68000e4a89e000000000003f0b0000ba5a9e000000000005bb38001662a9d604ac8900003cdd0000e4c09d000000000003f120000ba6a9d000000000005bb8000166409c604ac8900003ce08000e4cc9c000000000003f158000ba749c000000000005bc08001666c9b604ac8900003ce70000e4e49b000000000003f1c0000ba849b000000000005c1d800168529a604ac8900003d2f8000e5ec9a000000000003f688000bb449a000000000005c37800168d899604ac8900003d438000e63699000000000003f7d8000bb7a99000000000005c6b000169e698604ac8900003d6b8000e6c898000000000003fa78000bbe498000000000005c7800016a2a97604ac8900003d758000e6ec97000000000003fb20000bbfe97000000000005c8d80016a9a96604ac8900003d868000e72a96000000000003fc40000bc2a96000000000005cac00016b3a95604ac8900003d9e0000e78095000000000003fdd0000bc6a95000000000005cb480016b6894604ac8900003da50000e79894000000000003fe40000bc7a94000000000005cb900016b7e93604ac8900003da80000e7a693000000000003fe78000bc8493000000000005cc200016bac92604ac8900003daf0000e7be92000000000003fee8000bc9692000000000005ccf00016bf091604ac8900003db90000e7e491000000000003ff98000bcb091000000000005d0380016d0490604ac8900003de20000e878900000000000040248000bd1e90000000000005d3d000168248f604a5c900003ed08000e91c8f0000000000040538000bd948f000000000005d89000169a88e604a5c900003f0c8000e9f48e0000000000040918000be308e000000000005da900016a4a8d604a5c900003f258000ea4c8d0000000000040ab8000be708d000000000005dda80016b488c604a5c900003f4c8000eada8c0000000000040d40000bed88c000000000005dfa80016bea8b604a5c900003f660000eb348b0000000000040ee0000bf188b000000000005e0380016c1a8a604a5c900003f6d0000eb4e8a0000000000040f58000bf2c8a000000000005e1f00016ca689604a5c900003f830000eb9c8900000000000410c0000bf6489000000000005e4880016d7a88604a5c900003fa38000ec128800000000000412e0000bfba88000000000005e4d00016d9287604a5c900003fa70000ec1e870000000000041318000bfc287000000000005e6480016e0886604a5c900003fb98000ec60860000000000041448000bff286000000000005e8e00016ede85604a5c900003fda8000ecd8850000000000041670000c04885000000000005ee28001708c84604a5c90000401d0000edc6840000000000041ac0000c0f684000000000005ef0800170d483604a5c9000040288000edee830000000000041b78000c11283000000000005f038001713682604a5c9000040378000ee24820000000000041c70000c13a82000000000005f118001717e81604a5c9000040428000ee4c810000000000041d28000c15681000000000005f20000171c880604a5c90000404e0000ee74800000000000041de0000c17480000000000005f37800172407f604a5c9000040608000eeb87f0000000000041f18000c1a47f000000000005f59000172ec7e604a5c90000407b0000ef167e00000000000420d0000c1ea7e000000000005f67800173367d604a5c9000040868000ef407d0000000000042188000c2087d000000000005f93000174127c604a5c9000040a88000efba7c00000000000423c0000c2607c000000000005fab0001748e7b604a5c9000040bc0000f0007b00000000000424f8000c2927b000000000005fb0000168067a604a5c9000040bf8000f3367a0000000000042538000c29c7a000000000005fb98001683679604a5c9000040c70000f3527900000000000425b8000c2b079000000000005fc80001687c78604a5c9000040d30000f37c780000000000042678000c2ce7800000000000603400016a8c77604a5c9000041280000f4b2770000000000042bf8000c3ac7700000000000603e00016abc76604a5c90000412f8000f4d0760000000000042c78000c3c07600000000000605b80016b4e75604a5c9000041470000f524750000000000042e00000c3fc7500000000000608800016c2874604a5c90000416a8000f5a6740000000000043048000c4587400000000000608d00016c4273604a5c90000416e8000f5b4730000000000043088000c4627300000000000609700016c7272604a5c9000041768000f5d2720000000000043108000c478720000000000060ba80016d1e71604a5c9000041920000f6367100000000000432d8000c4c0710000000000060d380016d9870604a5c9000041a60000f680700000000000043420000c4f27000000000000612e80016f586f604a5c9000041ee0000f7886f00000000000438c8000c5ae6f0000000000060e0000170066e604a5c90000420a0000f7ee6e0000000000043a98000c5f86e000000000006101800170846d604a5c90000421e8000f8386d0000000000043be8000c62c6d00000000000616d800172186c604a5c9000042600000f9286c0000000000044020000c6d66c0000000000061d3800173986b604a5c90000429d8000fa0a6b0000000000044420000c7786b0000000000061e1000173cc6a604a5c9000042a60000fa286a00000000000444b0000c78e6a000000000006226000174ce69604a5c9000042cf8000fac0690000000000044760000c7fa6900000000000623b0001751c68604a5c9000042dc0000faee680000000000044830000c81a6800000000000628e0001765467604a5c90000430e8000fba6670000000000044b70000c89e6700000000000629c00016fe6665cf9f29000043eb80010268660000000000044c00000c8b4660000000000062c600017080655cf9f2900004405800102c8650000000000044da0000c8f6650000000000062ec80017134645cf9f29000044238001033a640000000000044f90000c9446400000000000633e000172ba635cf9f29000044650001042e6300000000000453b8000c9ea6300000000000634e80017308625cf9f290000447200010460620000000000045490000ca0c620000000000063598001733c615cf9f290000447b00010480610000000000045520000ca226100000000000637f800173f4605cf9f290000449a000104f4600000000000045710000ca726000000000000639b800174785f5cf9f29000044b0000105465f0000000000045878000caaa5f0000000000063d2800175825e5cf9f29000044dc800105ec5e0000000000045b50000cb1c5e0000000000063ee800176065d5cf9f29000044f3000106405d0000000000045cb8000cb565d0000000000063ff800176565c5cf9f2900004500800106725c0000000000045d98000cb785c000000000006410000176a65b5cf9f290000450e000106a45b0000000000045e70000cb9a5b000000000006426800177125a5cf9f2900004520000106e85a0000000000045f98000cbc85a0000000000064428001779a595cf9f29000045368001073c590000000000046108000cc0259000000000006448000177b4585cf9f290000453b0001074c580000000000046150000cc0e580000000000064648001783c575cf9f2900004552000107a25700000000000462c0000cc485700000000000647b000178a8565cf9f2900004564000107e65600000000000463e8000cc765600000000000648c000178fa555cf9f2900004571800108185500000000000464c8000cc9a5500000000000649780017930545cf9f290000457b0001083a540000000000046560000ccb0540000000000064f380017ae6535cf9f29000045c48001094e530000000000046a10000cd6e5300000000000651000017b70525cf9f29000045db800109a4520000000000046b88000cda852000000000006556000175d0510000000000054cc0001377a5152e9f29000046f18001184e510000000000046f18000ce385100000000000656780017622500000000000054de000137bc5052e9f29000046ff80011888500000000000046ff8000ce5c50000000000006590800176e24f000000000005508800138524f52e9f29000047210001190a4f0000000000047210000ceb04f0000000000065d70001782e4e000000000005551800139584e52e9f290000475b000119ee4e00000000000475b0000cf424e0000000000065f5000178b84d000000000005570000139c64d52e9f290000477380011a4e4d0000000000047738000cf7e4d0000000000065fa800178d44c000000000005576800139dc4c52e9f290000477800011a624c0000000000047780000cf8a4c00000000000665480017a784b0000000000055d300013b2a4b52e9f29000047c180011b824b0000000000047c18000d0444b00000000000669d00017bcc4a00000000000561e00013c364a52e9f29000047fc80011c6a4a0000000000047fc8000d0d84a0000000000066af00017c204900000000000563100013c784952e9f290000480b80011ca64900000000000480b8000d0fe490000000000066bb80017c5a4800000000000563d80013ca64852e9f290000481580011ccc480000000000048158000d116480000000000066f880017d784700000000000567c80013d884752e9f290000484780011d90470000000000048478000d1944700000000000670680017f80460000000000056ef80013f244652e9f29000048a280011ef6460000000000048a28000d2784600000000000671680017fba450000000000056fc80013f524552e9f29000048ac80011f1e450000000000048ac8000d2924500000000000678e800181704400000000000575d800140ae4452e9f29000048f90001204c440000000000048f90000d354440000000000067c6800182404300000000000578b000141504352e9f290000491d800120da4300000000000491d8000d3ae430000000000067f7800182f2420000000000057b2800141de4252e9f290000493c800121544200000000000493c8000d3fc4200000000000682000018386410000000000057d3800142544152e9f2900004956800121ba410000000000049568000d43e41000000000006840800183fe400000000000057ee000142b24052e9f290000496b8001220c4000000000000496b8000d47240000000000006869800184943f00000000000580f000143283f52e9f2900004985800122743f0000000000049858000d4b43f000000000006882800184ee3e000000000005823000143703e52e9f2900004995000122b23e0000000000049950000d4dc3e50f9668a00088018001f4263d00000000000587a00014bf83d0000000000049da0000d5883d50f9668a000883a0001f4f43c00000000000589b80014c743c0000000000049f48000d5cc3c50f9668a00088678001f5983b0000000000058b680014cd83b000000000004a0a0000d6023b50f9668a00088a08001f6663a0000000000058d880014d543a000000000004a248000d6443a50f9668a00088ac0001f690390000000000058df00014d6e39000000000004a2a0000d6523950f9668a00089358001f8843800000000000593100014e9a38000000000004a6b0000d6f43850f9668a00089920001f9d43700000000000596800014f6637000000000004a968000d7623750f9668a00089e38001fafa360000000000059988001501836000000000004abc8000d7c23650f9668a0008a410001fc4e350000000000059d0000150e635000000000004ae88000d8323550f9668a0008a938001fd7834000000000005a010001519a34000000000004b0f8000d8923450f9668a0008aab0001fdce33000000000005a0f800151ce33000000000004b1a8000d8ae3350f9668a0008af20001fed032000000000005a398001526a32000000000004b3c0000d9023250f9668a0008b220001ff7c31000000000005a56000152d231000000000004b520000d93a3150f9668a0008b458001fffe30000000000005a6b0001532030000000000004b630000d9643050f9668a0008b69800200802f000000000005a808001536e2f000000000004b740000d9902f50f9668a0008ba58002015a2e000000000005aa4000153f22e000000000004b900000d9d62e50f9668a0008c1e0002030e2d000000000005aec000154fa2d000000000004bc88000da642d50f9668a0008c36000203662c000000000005afa000155302c000000000004bd40000da822c50f9668a0008c8b0002049a2b000000000005b2d000155ea2b000000000004bfc0000dae62b50f9668a0008ced000205fe2a000000000005b67000156c02a000000000004c2a0000db5a2a50f9668a0008d430002073629000000000005b9a0001577e29000000000004c528000dbc02953d90a8a00089b90001e9a028000000000006c158001a4b428000000000005db08001582028000000000004c758000dc182853d90a8a00089d10001e9f427000000000006c240001a4fa27000000000005dbf8001585627000000000004c810000dc342753d90a8a0008a258001eb1a26000000000006c560001a5f026000000000005df48001591626000000000004caa0000dc9c2653d90a8a0008a4a0001eb9a25000000000006c6b8001a65a25000000000005e0b8001596825000000000004cbb8000dcc82553d90a8a0008a620001ebee24000000000006c7a0001a6a024000000000005e1b0001599e24000000000004cc78000dce62453d90a8a0008a6e8001ec1823000000000006c810001a6c223000000000005e22800159ba23000000000004ccd8000dcf42353d90a8a0008b3e0001eeec22000000000006cfc8001a92022000000000005ea580015b9022000000000004d320000ddf22253d90a8a0008bf80001f17421000000000006d6b0001ab3c21000000000005f1a80015d3421000000000004d8c8000ded42153d90a8a0008c1d8001f1f620000000000006d810001aba820000000000005f3200015d8a20000000000004d9e8000df022053d90a8a0008c4f8001f2a61f000000000006d9f0001ac3a1f000000000005f5180015dfa1f000000000004db70000df401f53d90a8a0008c750001f3281e000000000006db50001aca61e000000000005f6980015e501e000000000004dc90000df6e1e53d90a8a0008c9b0001f3ac1d000000000006dcb8001ad141d000000000005f8100015ea61d000000000004ddb8000df9c1d53d90a8a0008cb40001f4041c000000000006dda8001ad5e1c000000000005f9100015ede1c000000000004de78000dfba1c53d90a8a0008d728001f69c1b000000000006ddb0001af881b0000000000060090001608c1b000000000004e440000e0a21b53d90a8a0008dcc0001f7d41a000000000006e1e0001b08c1a000000000006041800161581a000000000004e6f8000e1101a53d90a8a0008e0c8001f8b419000000000006e4d8001b1461900000000000606a000161ea19000000000004e8e8000e15e1953d90a8a0008ecf0001fb5a18000000000006ede0001b37c180000000000060e4800163a218000000000004eed0000e24c1853d90a8a0008edc0001fb8817000000000006ee80001b3a2170000000000060ed000163c017000000000004ef38000e25c1753d90a8a0008f1d8001fc6c16000000000006f188001b460160000000000061160001645416000000000004f130000e2ac1653d90a8a0008f798001fdac15000000000006f5d0001b56c150000000000061500001652415000000000004f400000e31c1553d90a8a0008f940001edf814000000000006f7080019d9e1400000000000656500015d5614000000000004f4c8000e33c1453d90a8a0008fe38001ef0213000000000006fab80019e761300000000000659a00015e0613000000000004f738000e39e1353d90a8a000905b8001f0941200000000000700480019fbc120000000000065e980015f0c12000000000004fad8000e4301253d90a8a00090690001f0c21100000000000700e00019fe0110000000000065f200015f2a11000000000004fb40000e4401153d90a8a00090e20001f258100000000000070558001a128100000000000066428001603410000000000004fee8000e4d41053d90a8a00091770001f44c0f0000000000070ae0001a2bc0f0000000000066a50001617c0f0000000000050370000e58a0f53d90a8a00092000001f6180e0000000000070ff8001a4300e0000000000066ff800162a80e0000000000050798000e6300e53d90a8a000921b8001f6740d00000000000710f8001a47a0d000000000006712000162e60d0000000000050868000e6520d53d90a8a00092a58001f8440c0000000000071618001a5f00c00000000000676d800164140c0000000000050ca0000e6fa0c53d90a8a00092eb0001f92c0b00000000000718b0001a6ae0b00000000000679b800164ae0b0000000000050eb8000e7500b53d90a8a00094208001fd3a0a0000000000072428001a9f40a000000000006868000167560a0000000000051818000e8ca0a53d90a8a000944b0001fdca0900000000000725c0001aa6809000000000006884800167b4090000000000051968000e8fe0953d90a8a000954d0002012c080000000000072f58001ad240800000000000692f800169ec080000000000052138000ea380853d90a8a000959580020220070000000000073208001adea0700000000000695f80016a8a070000000000052368000ea900753d90a8a00096278002040a060000000000073770001af74060000000000069c000016bca0600000000000527d8000eb420653d90a8a00096448002046c050000000000073888001afc4050000000000069d380016c0c0500000000000528b8000eb660553d90a8a00096ab800205c6040000000000073c58001b0dc04000000000006a1780016cee040000000000052bd8000ebe40453d90a8a00096d80002065a030000000000073e00001b15403000000000006a3500016d50030000000000052d30000ec1a0353d90a8a00096f5800206be020000000000073f18001b1a402000000000006a4880016d90020000000000052e18000ec3e0253d90a8a0009722000207540100000000000740c0001b21e01000000000006a6600016df2010000000000052f70000ec740153d90a8a000983000020adc000000000000074ac0001b4f800000000000006b18800170440000000000000537a0000edbe00
def tickets257_65557 : ℕ := 0x1888098e17200188806ca0ea00188804c20c20018880376064001887fdde25e001887fbae0c4001887fb1a000001887f5ea23e001887f21e19e001887f0d605a001887ed3a186001887ecae000001887e5ee30c001887e36e0ec001887e27e032001887e0da08c001887df52078001887daf61ea001887d8920dc001887d79603c001887d3c618e001887d24a05a001887ce62162001887cd36030001887c74229a001887c62e018001887c03e28e001887bf9e000001887bc36112001887bafe02e001887b8b20c4001887b3f620a001887b116122001887af82082001887ae9200c001887ac960b4001887abda018001887aaa2042001887a976040001887a81a054001887a00a3ac0018879f560100018879a4224600188798aa086001887971208a00188796220260018878ff62d40018878cfe0fe0018878b6a08400188789c608200188788ee01e00188782ae2d0001887816a0500018877dd21860018877c0a07c0018877b8600000188773d63960018876eea210001887693227c0018875bf66500018875a020b8001887582e0a000188756420ae001887546a09200188751b2116001887492e3b4001887420e340001887401e0ae0018873f2e0320018873c7a100001887393e15400188735ea13600188734b204c00188732360f0001887315a0000018872ec60e40018872c320da00188727ee16e0018872726022001887249e0ee00188722fa05a001887226a0000018871c6a29400188718be17a001887174a07400188715da076001887155600000188713060de0018870ece1ce0018870df60260018870b920e000188708b612c00188707de01200188706ee03600188702661f8001887004a0a8001886ff5a01c001886fe72032001886fd7a036001886fbfa078001886fafa032001886f8de0c2001886f6b60d2001886f546072001886f3da074001886f2ae038001886ef7e144001886ed120d0001886eba606e001886e97607e001886e142394001886e0a6004001886d75a3de001886d61605a001886d21a1b8001886d0ee042001886cf72070001886cca2100001886cb82042001886c7161ec001886c4b60d8001886c34e06a001886c006162001886bf52006001886bb56168001886b9e2070001886b8d6032001886b2ca27e001886ab0e398001886a6ca1e0001886a622000001886a1d61cc001886a152000001886a0ce0000018869ace276001886986a0d800188696260ce0018868d3e4100018868bfe0420018868af2044001886877e172001886843615a00188682260ba0018867dbe1c20018867a8a14a00188678da096001886780601600188676aa03c00188674de09c00188671c612c00188670860480018866d6a14a0018866bc609000188665a22c0001886633e0de00188659164ce00188656ca0e2001886559e0460018864e663460018864da60060018864c4604800188645863060018863dd6378001886382229800188632062960018862d921e6001886261e366001886235a10400188621d205e00188620e20280018861f7a0720018861ed200a0018861d7e0360018861bda08a0018861aa203800188614ee27a001886114e18e0018860f420ba0018860a6e216001886092a024001886087600600188607ce010001886067a05a00188602221d2001885fb2e30c001885fa6600c001885f95a032001885f42621e001885f1aa0ea001885ec4624c001885eafa05e001885e8720d6001885e59610e001885e27e14a001885deae194001885d77a34e001885d62a058001885ce56376001885caae12c001885c8f209c001885bd8e514001885b6e630c001885b56e04e001885b4ca000001885aad6488001885a97a04e001885a5d6186001885a4b2048001885a362030001885a0561400018859dd20d20018859c6a0700018859762240001885944a1040018859262096001885912a048001885896e394001885886e03600188586f2058001885820e22200188580fe0340018857d0e19600188578de19a0018857752078001885759a09600188573720d200188572460460018856eb61740018856cd608e001885689e1d200188566460d8001885650a050001885599e55000188554c61ec00188552a20cc00188550860ba0018854936340001885446a222001885422e096001885410e0400018853d1e1ae0018853c2203c00188539de0d200188537f20b0001885351a10e001885342a02e001885330603c0018852f3e19e0018852a721f400188526ce19000188525a205400188523860c4001885215e0a60018851cf61e60018851b82042001885181616c00188516de010001885163200c001885157e0000018851206162001885117a0000018850efa0ec0018850ace198001885091209800188507c206200188504b613e00188503ee000001885033a018001884fcb22ea001884fb4a060001884f8c20f8001884f56216e001884f2da0f0001884f1de020001884f12a00c001884eed60dc001884eac21aa001884e6c6192001884e4fe0a0001884e22e120001884e04a084001884de260ba001884dc8a07e001884dbda000001884d62228c001884ca7e57e001884c95e042001884c56e17a001884c436054001884c2ba072001884c0920d2001884bf0e050001884bd9e030001884bafe0fa001884b82e118001884b56a0f0001884afd2254001884ad860e4001884abb608e001884a96a0d8001884a0de3e6001884999a33e0018849856060001884972a03e001884965201e00188495ae00c001884946602c00188493a6000001884891a4f80018848822036001884842e1aa00188482de0540018848246000001884819a014001884803e0680018847a9625c00188479d6000001884750a21c001884740603600188471b60d8001884712a0000018846d6a18a0018846bd203c001884681a19a001884654a11c0018846296114001884620200000188460d60180018845f6207800188459ce27c00188458ca040001884581601000188455d20c8001884535a0fa001884511a0d00018844e3e0d80018844a261ca00188448be054001884423e2fe0018843ee613e0018843b26198001884394606e001884383604200188431ea2d200188430fa0000018842df2120001884231252e001884221203c0018841f8e0e80018841eda0160018841dc203e0018841d1a00e0018841a860b000188417aa10e00188414de12000188413ea03200188410f61340018840cb21860018840c1a00000188408ae172001884078a03800188404e20dc00188403b6054001884024e05a00188400fa060001883fc2a21c001883f932138001883f63211c001883f512032001883f2d60dc001883eda2258001883ecbe024001883ebce02e001883e4ba33a001883dcd63ae001883db32084001883da96000001883d9ca020001883d77e0e0001883d5e6078001883d532018001883d3e6064001883d33a014001883d1ae06e001883cf420f0001883ce3a000001883cc320ba001883ca3e0a2001883c8c6078001883c842000001883c692092001883c2661a4001883bf8a122001883bb921ae001883ba4e02e001883b86e084001883b59e0dc001883b4ea00c001883b40e01a001883b2fa03c001883b0fa0ae001883ac521fe001883a3b23fc001883a0da1200018839d16186001883982222200188396da03000188394fa0a800188393ea0460018838fbe1d40018838e920460018838dda0060018838b3e100001883892e0a800188387260bc0018838652028001883853a038001883840604e001883810213a0018837db215c0018837cf201e0018837c320100018837b2602c001883762e1f400188371961fe0018836daa1b00018836b420a800188369ae088001883676e0dc001883663605a0018835f7230c0018835ec2004001883568a3cc001883559a01400188352ca1040018834ed21a80018834bce1280018834a660420018834836090001883472a026001883462603a0018834586000001883447604200188342120e2001883406e08e0018833f7e0340018833c4e14a001883349235200188330321da0018832f420080018832c1e14a00188329c60e6001883282e086001883270204a001883245a11200188323d6000001883232200a00188321960640018831f8e0b40018831e8603e0018831566424001883127e0f6001883118e02a0018830ff607e0018830e9606e0018830e0a0000018830a2216400188304f224a001883036e06e001882ffd215e001882fe2e07e001882fbfe0c4001882f73e21c001882f6a600a001882f36a144001882f2ca000001882f05e0ee001882ef2605a001882ee7e000001882ec5e092001882e8b618e001882e48e1c8001882e2ae0a2001882e0da09a001882dcea1a2001882db8a05a001882d656240001882d3ba0dc001882d246046001882c9ee3e8001882c6061ac001882c38e0fa001882c26a048001882bede172001882b72e38e001882a60e84e001882a4ce03c0018829f5a27600188298fa2b2001882974a0920018829672026001882911e2040018828e7a1080018828ae215400188288920d800188287820460018828392186001882827a03c0018828142056001882807a0160018827f9602e0018827c4e1620018827a3a0c8001882792601e001882758a186001882743a01200188271b60f6001882703205a0018826f6a0100018826d920aa0018826ca20140018826a360f0001882677211e001882661e05a00188265560100018825a0a51a001882595600000188251c637e001882507a0600018824fce0020018824aaa24c00188246d21a4001882436216a00188241d60780018823e3e186001882389a272001882325e2c60018822fda0fc0018822e1a0900018822d660140018822b2a0ac00188229d605a00188228de01000188226fe090001882256608a00188222e60e0001882216a0580018821ed60ee0018821cf2084001882180a22e00188216da038001882157e06800188211621a40018820f5e0be0018820c1e15e00188208ce16200188206e20b400188200ca2bc001881ff76042001881fea2016001881fe06000001881f9a61ee001881f01a462001881ebc61dc001881e89a150001881e53614a001881e2d20ec001881e1e2000001881dfd20ba001881dea6038001881dcfa090001881dc6a000001881db92028001881d9ea056001881d78a0e2001881d5e6088001881d1921d6001881d066036001881cd4214a001881cab20d6001881c6fa18c001881c5fe006001881c3fa0bc001881c21a0ae001881bf7a108001881be5a04a001881bd5e03c001881bb4e0c6001881b9420c4001881b852024001881b6f606a001881b64e000001881b546042001881aef22e6001881ac4e10e001881abca000001881a48633e0018819e5a2d00018819be60e4001881988a16c00188197d2014001881965606a00188194660b4001881933a05000188192b600000188191ba0200018818caa2240018818bf60000018818a1608c001881898a00000188187a60a2001881854e0e6001881848601e00188182820b8001881814a04c0018817fe20720018817e220900018817c160be0018817b4601e00188178e20de001881774a032001881760a0400018817556006001881725612c0018816d222220018816a221260018815f5a5080018815c561280018815b8e022001881597a0a200188157a60960018814b625c2001881490a05a001881460a12a00188144d205400188141d21300018813b922ca00188133163ec0018812ede1da0018812e5200000188128e226400188126660f400188124f205e0018811a364e000188115f21860018810bae4ae00188107761a400188106ca000001881060e00a001880fede356001880fd6a060001880fc72036001880fa3e0d8001880f7d60c8001880f3c216e001880ea4e474001880e92e04c001880e53a19a001880e39a08a001880e20a086001880def2146001880dd2e088001880da9a106001880d9d601e001880d952000001880cd8654c001880ccda00c001880c7da204001880c6c6000001880c0c22ba001880be2e0fe001880bcf603c001880b4f23a2001880b08a1e0001880af02048001880acb60e2001880a58634e001880a42a050001880a32e0360018809fd216c001880968643800188093f20f6001880931e02800188091c205a001880910e0100018808e8e0c20018808a7e1a4001880895e046001880870e086001880840e1200018807e9e2760018807de20120018807bce0ae0018807a9605a0018807796126001880721e2440018806faa0bc0018806b721d60018806a820300018805ebe56a001876b68219a001876b45e0cc001876b2ea078001876b206010001876ab82300001876aa9a032001876a7b6114001876a7220000018769c465280018769b52024001876974e1aa001876968e01e00187691a2232001876908e0460018768fa60240018768e1e0780018768a6a18a001876886e086001876867a0b80018767fd22fa0018767ee20340018767df200000187677462fc001876764a01e00187673921080018766fc61a00018766e2206e0018766be60ba00187667861c2001876642a15a001876630a04c0018765d6a280001876524a52800187650e20720018764e6a0f40018764cd20780018764ba2048001876463622200187643d20de0018763c723600018763b3e05800187639ea054001876395200600187638ce00000187633e2232001876334e000001876300615e00187629ee2a800187627be0cc00187626d60320018761dda4080018761cc60280018761a9209c001876194205e001876174a0b4001876165a02a001876159600000187611fe17200187610ba04c0018760c1e1fa0018760b7600000187605e2276001876031210800187601e604a0018760112028001875ff6208e001875fd360cc001875f6c22da001875f5aa038001875f4d6028001875f41200e001875f2aa062001875edbe22a001875ec2a07e001875e6f2252001875e4820d8001875e3ba016001875e0ce114001875e026012001875dece06a001875dd2a084001875d98a168001875d6a611e001875d45a0dc001875cd3a31c001875cbde05e001875c99a0ce001875c24e334001875bdb21e0001875bb420f2001875b7b616c001875b55e0d2001875b40a000001875af46220001875ac8a0d8001875a95e14a001875a6f60ea001875a49e0d20018759ed22a40018759bc6132001875988a1320018759716070001875959206800187594ae02c001875937603c001875927e01e001875918a0320018758e0a16c0018758d3e01e0018758b420ae00187587021ae00187584be0da00187581da10c00187580720640018757e2e0960018757a561a400187571724240018756dc61800018756a5e14a00187567a210800187565de07800187564b2042001875625a0e200187561be00a0018755a6235e0018754c426c600187547fe1dc00187546d2042001875438214e001875375a5c4001875352a0b800187531ea14a0018752e2e1860018752daa0000018752cda0140018752b8e05a00187529420ae00187525f614a00187522061b20018751d4e21a001875191e1d6001875137629200187511320ae0018750fb207e0018750b861bc0018750a1605e00187508fe044001875066a0e4001875056202a001875038609a001874fa5e452001874f92a054001874f576190001874f1161ee001874efd605a001874ebc21ba001874e73e1fe001874e50a0ce001874e2620fc001874e142040001874dc9e210001874db5a042001874d85a114001874d302262001874cfea144001874cd5e0e6001874cb3a096001874c9020c8001874c4be150001874c32608a001874bc8a308001874bab6096001874ba02000001874b3de2b8001874b322004001874ae32230001874ac560a0001874a95e10e001874a7660ba001874a3da1800018749d22312001874981620e00187496ae070001874949e0b400187490aa16a0018748e220f00018748d0204e0018748a6e10800187489d600000187484ba24400187482c2084001874802e0f60018747e3e0780018747b5a10c00187479ca08000187478ea024001874784200000187476aa08a00187471a62320018746d7a1cc0018746aee0ec00187469f6010001874665615c00187463b610e00187461f20840018745f9a0e80018745eaa0340018745cea0960018745bbe0500018745a36070001874519640c0018744d2a1e20018744a5210e001874499e00600187445fe17a001874456e00000187444060380018743f321e00018743c7210000187436362b600187431e61ba00187431320060018742f5e0960018742ade1e000187427de13c001874255e0f600187423a606a00187421920b60018741f020dc0018741d4602e0018741c5602400187418f216400187415f213400187413520fe0018740ff61120018740bd21d00018740a9204000187408ba0aa00187407b603400187405220e8001874019e178001873ff0a0e8001873fe46000001873fd0e05a001873fb86078001873fa0e06e001873f7d20d8001873f5ca0b4001873f4ce03c001873f232108001873f09a076001873edd2122001873eae2124001873e82a112001873e72e000001873e57e046001873e1361b2001873dcfe1da001873db7e066001873da0e042001873d8ea03e001873d7f2036001873d74a000001873d5ca078001873d3420f0001873d16a0a2001873ccee1e6001873caf20a8001873c9f6032001873c8e6046001873c79203e001873c65e054001873be66384001873bdd2008001873bb1e10e001873b8d20b2001873b77e062001873b682036001873b37613a001873b21a068001873b18e000001873ae12168001873ad8e000001873a7be270001873a0ea3160018739fbe0400018739d6e0600018739b7a0b40018739a9202400187392da37e0018738f6a15c0018738e5a0360018738aba17a00187389f200000187386fa12600187383d614c00187381c60b4001873806a06c0018737fb60000018737d860cc0018737b160f00018737a7a000001873792606800187376a20f00018736e0a3cc0018736c8e0700018649c3a0220018649ada068001864942a31600186493660000018648496726001864828606e00186481ee00000186480020880018647f5a00a0018647c9e0ea0018637c6a0220018637ac207e00186378820d200186372220540018636de2054
def c257_175327 : ℕ := 0x19027800616eb7f000000000019029800616f77e00000000001902c8006170f7d0000000000190310006172f7c000000000019036000617557b000000000019041800617a77a000000000019049000617df7900000000001905080061815780000000000190518006181b770000000000190548006183176000000000019059000618517500000000001905a0006185b7400000000001905b0006185f730000000000190608006188972000000000019064000618a171000000000019067800618bd7000000000001906f000618f36f0000000000190770006192b6e0000000000190778006192f6d000000000019080800619716c0000000000190870006199f6b00000000001908a000619b56a00000000001908a800619bb6900000000001908c000619c36800000000001909c00061a376700000000001909d00061a41660000000000190a100061a5d650000000000190a580061a7d640000000000190a880061a95630000000000190ad00061ab5620000000000190ba80061b17610000000000190c080061b3f600000000000190ca00061b855f0000000000190cd00061b9d5e0000000000190cd80061ba15d0000000000190d100061bb95c0000000000190ec00061c7d5b0000000000190ed80061c8b5a0000000000190f200061cab590000000000190f400061cb9580000000000190f580061cc1570000000000190fc00061cf1560000000000190ff00061d075500000000001910680061d3f5400000000001910880061d4d5300000000001910d00061d6f5200000000001910f00061d7d5100000000001911280061d935000000000001911a80061dd14f00000000001912580061e1f4e00000000001913100061e734d00000000001913900061eab4c00000000001914080061ee34b00000000001914700061f134a00000000001914c00061f394900000000001915a80061f9f4800000000001916b0006201947000000000019173000620514600000000001918e000621174500000000001918e8006211b440000000000191900006212543000000000019196800621534200000000001919e0006218b410000000000191b500062231400000000000191b88006224d3f0000000000191bf0006227b3e0000000000191c5000622a53d0000000000191c7000622b53c0000000000191c9000622c33b0000000000191d8800623333a0000000000191da80062341390000000000191df80062367380000000000191e20006237b370000000000191e400062389360000000000191ee000623cf350000000000191f0000623dd340000000000191fb0006242d330000000000192038006246b32000000000019209800624953100000000001920b000624a330000000000019216800624f32f0000000000192208006253f2e00000000001922a800625872d00000000001922d8006259f2c000000000019233800625c92b000000000019234800625cd2a00000000001923c000626072900000000001923d80062611280000000000192418006262d270000000000192440006263f260000000000192460006264d25000000000019257800626cd2400000000001926580062731230000000000192728006279122000000000019279000627c12100000000001927a000627c920000000000019280800627f91f000000000019284000628111e00000000001928a800628411d000000000019290000628671c000000000019292800628791b000000000019295800628911a00000000001929c800628c1190000000000192a0000628dd180000000000192a1800628e7170000000000192a3800628f5160000000000192a600062909150000000000192ab8006292f140000000000192ad8006293d130000000000192b000062951120000000000192b20006295f110000000000192b300062967100000000000192b40006296d0f0000000000192c3800629df0e0000000000192c900062a050d0000000000192cd80062a270c0000000000192cf80062a350b0000000000192d180062a430a0000000000192da80062a87090000000000192e480062acf080000000000192e680062add070000000000192e880062aeb060000000000192ee80062b15050000000000192ef00062b1b040000000000192f700062b55030000000000192f880062b5d020000000000192f900062b630100000000001930200062ba50000000000001930b00062be2ff00000000001931480062c2afe00000000001931800062c42fd00000000001931c80062c64fc00000000001931e80062c72fb00000000001932200062c8afa00000000001932680062cacf900000000001932c00062cd2f800000000001932e00062ce0f700000000001933080062cf4f600000000001933780062d2af500000000001933c80062d4af400000000001933d80062d54f300000000001934b80062dbaf200000000001934e00062dccf100000000001935580062e02f000000000001935a00062e24ef00000000001935d80062e3cee00000000001936200062e5ced00000000001936600062e7aec00000000001937000062ec2eb00000000001937d80062f22ea00000000001938380062f4ee900000000001938c00062f8ce800000000001938f00062fa4e700000000001939600062fd4e600000000001939700062fdee500000000001939900062fece40000000000193a300063036e30000000000193a500063044e20000000000193ad0006307ee10000000000193b5000630b8e00000000000193b9000630d4df0000000000193bc000630e8de0000000000193bf00063100dd0000000000193c10006310edc0000000000193ca0006314edb0000000000193d200063188da0000000000193d300063192d90000000000193e1000631f8d80000000000193e60006321ad70000000000193f10006326cd60000000000193f30006327ad50000000000193fc000632bad40000000000193fd000632c4d30000000000193ff000632d2d2000000000019402000632e6d100000000001940600063302d000000000001940c0006332ecf00000000001940e0006333cce00000000001941980063390cd00000000001941a00063394cc00000000001941b8006339ecb000000000019420000633c0ca000000000019422000633cec900000000001942e00063426c800000000001942f80063430c7000000000019442000634b8c6000000000019443800634c2c50000000000194548006353cc400000000001945580063546c300000000001945980063562c200000000001945e80063584c100000000001945f8006358ec000000000001946380061e3ebf00000000001946e00061e86be00000000001947080061e9abd00000000001947800061ecebc00000000001948000061f08bb00000000001948800061f40ba00000000001948880061f46b900000000001948f00061f70b800000000001949600061fa6b700000000001949900061fb8b60000000000194a080061feeb50000000000193bf8006200eb40000000000193c30006201eb30000000000193c580062026b20000000000193e100062090b10000000000193eb000620b6b00000000000193ef000620c4af0000000000193fb800620f4ae00000000001940680062120ad00000000001941980062168ac00000000001942000062180ab00000000001942100062184aa000000000019430000621bea900000000001943a000621e4a800000000001944680062216a70000000000194490006221ea600000000001945200062240a5000000000019472800622bea400000000001947b800622e0a300000000001949100062332a200000000001949200062336a10000000000194a38006237aa00000000000194a50006237e9f0000000000194c98006240a9e0000000000194d1000624289d0000000000194da000624489c0000000000194dc800624529b0000000000194e0000624629a0000000000194e900062482990000000000194f0800624a0980000000000194f3000624aa970000000000194f7000624b8960000000000194ff800624da95000000000019503800624e894000000000019506000624f2930000000000195220006255c9200000000001952c000625849100000000001953c800625c290000000000019552000626148f00000000001955e800626448e0000000000195610006264e8d000000000019587000626e08c000000000019588800626e48b00000000001959b8006272e8a0000000000195aa80062768890000000000195b9800627ba880000000000195c600062812870000000000195ca80062834860000000000195cc80062842850000000000195da800628a4840000000000195dc800628b2830000000000195e1000628d4820000000000195e3000628e4810000000000195ef00062936800000000000195f1000629447f0000000000195f7000629707e000000000019600000629b07d00000000001960c80062a087c00000000001961000062a207b00000000001961480062a427a00000000001961600062a4c7900000000001962280062aa47800000000001962700062ac67700000000001962b80062ae47600000000001963180062b107500000000001963700062b367400000000001963900062b467300000000001964880062bb27200000000001964a80062bc07100000000001965800062c227000000000001965d00062c446f00000000001965e80062c4e6e00000000001967500062cf06d00000000001967d80062d2a6c00000000001967f80062d3a6b00000000001968180062d486a00000000001968800062d746900000000001968a00062d846800000000001968c00062d926700000000001969b00062dfe6600000000001969d00062e0c6500000000001969e80062e16640000000000196a700062e52630000000000196ab00062e70620000000000196b580062eba610000000000196b880062ecc600000000000196c280062f165f0000000000196c600062f305e0000000000196c700062f345d0000000000196ca80062f4e5c0000000000196cd00062f605b0000000000196d080062f7a5a0000000000196d100062f7e590000000000196d980062fba580000000000196db80062fc8570000000000196e78006301c560000000000196f40006307655000000000019704800630ec5400000000001970b8006311e5300000000001970f0006313652000000000019718000631765100000000001971d8006319e50000000000019720800631b24f000000000019724800631d04e00000000001972e800632144d00000000001972f0006321a4c000000000019730800632244b000000000019732800632324a000000000019735800632464900000000001973d0006327c48000000000019740000632904700000000001974e000632f44600000000001974e800632f84500000000001975000063302440000000000197588006333e4300000000001975a8006334e4200000000001975f80063370410000000000197638006338e40000000000019765000633983f000000000019767000633a63e00000000001976c000633ca3d00000000001976d800633d43c00000000001976e000633d83b000000000019771800633f23a0000000000197780006341e3900000000001978b800634aa3800000000001978d800634b837000000000019791000634d236000000000019796000634f43500000000001979800063504340000000000197a200063548330000000000197a90006357a320000000000197ab0006358a310000000000197b3800635c6300000000000197b5800635d42f0000000000197c18006362a2e0000000000197ca8006366a2d0000000000197d0800636922c0000000000197d8800636ce2b0000000000197db000636de2a0000000000197e38006371a290000000000197e80006373c280000000000197ee00063764270000000000197f300063788260000000000197f6800637a0250000000000197f7000637a6240000000000197fd800637d223000000000019801000637ec220000000000198050006380a2100000000001980d8006384620000000000019812800638681f000000000019814800638781e000000000019818000638901d00000000001981a800638a01c00000000001981d000638b41b00000000001982d800639281a000000000019836000639641900000000001983680063968180000000000198380006397217000000000019841000639b416000000000019842800639be15000000000019847800639e21400000000001984b000639fa1300000000001984f80063a181200000000001985400063a3c1100000000001985800063a561000000000001985c80063a780f00000000001986280063aa00e00000000001987780063b380d00000000001988980063bb60c00000000001988b00063bc00b00000000001989200063bf20a00000000001989400063c020900000000001989e80063c4e080000000000198a280063c66070000000000198a480063c76060000000000198a980063c98050000000000198b400063ce4040000000000198b780063cfe030000000000198c780063d6e020000000000198cd00063d96010000000000198cf00063da600
def c263_9719 : ℕ := 0x59aafcba0044e348010e8780c59aac2ba0043a1e001033ac0c59aa50ba0040ceb000ede2e0c59aa50ba0037642800da6d20c59aac2ba00369b4800d749a0c7cfe16bc0034f38800d34ec0c46173cbe0034d3b000d05280c46179ebe003414a000c6dea0c461860be0031b7a800c5dfe0c00000000002ddc9000b47620c00000000002cfdb000b337c0c59aac2ba00516e600126dfa0b59aa50ba0049b7e800f9e1e0b59aa50ba0039542000e0d0c0b59aac2ba0038343000dd9a20b76de16bc0036d30800da4760b4306dabe003691d800d94280b46170abe003650a000d5b1c0b46176cbe00356c7000cf94e0b46179ebe0033e53800cd08e0b461830be0033423800cb81a0b00000000002eedc000b8a8a0b00000000002e099000b762a0b59aac2ba0052bac0012657a0a59aa50ba004995e800fdd940a59aa50ba003a3cb000e46060a59aac2ba0039181800e11c60a76de16bc0037b13800ddbbe0a4306dabe00376ef800dcb2e0a46170abe00372cb800d91340a46176cbe003644d000d2dd00a46179ebe0034b74000d04680a461830be003411a000ceb900a00000000002fab4000bb91e0a00000000002ec35800ba46a0a59aa8aba00628f00017f4060959aa50ba005fd0180124a420959aa50ba003dd58000f337a0959aac2ba003ccde800efc90096dbd54bc003b169800ebaaa094186aabe003aeaa800e9e46094496dabe003a791800e58a40944973cbe0039629000e246a0944976cbe003891a800e0198094497cebe0038066000ddec6090000000000320a6000c4e5c0900000000003116a000c389a0959aafcba006742a8019733e08561a50ba0042c45001099ba0859aa50ba004266e80106b040859aac2ba0041ac1001024f20876dcc2bc003faa3800fc78608449678be003f1e1800f98d0084496dabe003e634000f73ca0844970abe003dcf2800f4ec40844976cbe003d3b1000f29c0084497febe003ca70000f04ba085c8afeca0037e14800de1300800000000003521e000d10f0080000000000341ec000cf9ce08561a50ba004973f801243d20759aa50ba00490f480122aa40759aa8aba0048aa90011df1e0759aafcba00477c78011acc20776ddb6bc004584f0011480e0743070abe004520380112ee20743073cbe0044bb88011091e0743079ebe00442478010e35a074307febe00438d68010b638074477daa80041e9700102a8c070000000000392eb000e0fd007000000000038175800df6de0700000000006cdbc001a915e0659aa50ba00528e600146c660659aa8aba0051b19801435360659aac2ba0050d4d8013fe040659aafcba004ff810013c6d2064187cebe00514338013ab3a0600000000003e90d000f4486066e0d74b0007cd6e001ec6260500000000006c470801a6a6605561a50ba0053ded8014dbd00559aa50ba00536f40014bfec0559aa8aba0052ffb001488220559aac2ba0052208801450580559aafcba00514160014188e054187cebe0052ffb0013fcaa0500000000003f3a7800f6de6054187cebe006c3778018662c0459aa50ba006025f0017cbb20459aa8aba005f2ec80178de80459aac2ba005e37a001731380459aafcba005cc4e0016f36e044187cebe0058e8400161b2a044187febe00586ca8015dd600451fa0caa004d2cd801332ba04000000000045e7f00110edc044187cebe008f3df00234f4e034187cebe008d3d3801acc4803545a50ba0066af880198bd80357ea50ba00662f600196bcc0359aa50ba0065af300190baa0359aa8aba00642ea8018ab880359aac2ba0062ae200186b700359aafcba0061adc00180b4e034187cebe005e2c800172afe034187febe005cabf8016eae803587a3eaa0050fea8013e6c6030000000000487688011ae86034187cebe0092dae80226742024187cebe00899d0801b78d802545a50ba0069447001a30400257ea50ba0068c10001a0f640259aa50ba00683d90019acd00259aa8aba0066b3400194a3c0259aac2ba006528f001908840259aafcba00642210018a5f0024187cebe00608a00017bfec024187febe005effb00177e3402587a3eaa0053065801466700200000000004a46b00121fbc02561a50ba006eff5001b9daa0159aa50ba006e76a801b59560159aa8aba006d655801b15040159aac2ba006c541001aae860159aafcba006aba1801a480a017fff9ebc0065639801936bc01587adaaa0056b1b801583d20100000000004d2cf0012d4c80100000000008850880217d8c0059aa50ba0080145801f6e800059aa8aba007dba0001f23340059aac2ba007c8cd001e8c9e0059aafcba007a327801e1bae007fff9ebc0073ba0801ca3380072ce0cb00056355801585e200000000000054ed28014b8c000
def c317_2683 : ℕ := 0x7f400001db8630000000000007f580001dac620000000000007f700001da4610000000000007fb00001db8600000000000007fe00001dcc5f0000000000007fe80001dd05e00000000000080700001e0a5d00000000000080880001e185c00000000000080a80001e245b00000000000080d00001e345a00000000000081000001e4a590000000000007ae00001c98560000000000007b700001c78550000000000007ba80001c6c540000000000007c280001c50530000000000007c600001c44520000000000007c800001c3c510000000000007cb80001c30500000000000007d400001c144f0000000000007d980001c004e0000000000007e800001bd04d0000000000007e980001bcc4c0000000000007ef80001bb84b0000000000007f480001ba84a0000000000007f800001b9c490000000000007fa80001b94480000000000007fc00001b904700000000000080280001b7c4600000000000080e00001b584500000000000082280001b184400000000000082580001b104300000000000082980001b044200000000000082e80001af44100000000000083980001ad44000000000000084780001aac3f00000000000084b80001aa03e00000000000085880001a7c3d00000000000086400001a5c3c00000000000086e00001a403b00000000000087700001a283a00000000000087a00001a203900000000000088480001a0438000000000000889000019f83700000000000088c000019f036000000000000890800019ee35000000000000895800019fa340000000000008bb80001a5c330000000000008bc80001a60320000000000008be80001a6a310000000000008ca00001a9e300000000000008d000001ab82f0000000000008d400001aca2e0000000000008d700001ad62d0000000000008df000018e82c0000000000008e8000018c42b0000000000008e9000018c02a0000000000008f9000018842900000000000090280001860280000000000009080000184c27000000000000913800018242600000000000091680001818250000000000009190000181024000000000000920000017f82300000000000092a800017f2220000000000009318000180a2100000000000093a000018282000000000000093c800018301f0000000000009490000185a1e00000000000095c0000189c1d000000000000960000018a81c000000000000964000018b61b000000000000966800018c01a000000000000970000018e019000000000000978000016e01800000000000097f000016cc17000000000000984800016c616000000000000989000016d21500000000000098d000016de14000000000000994800016f21300000000000099a00001702120000000000009b500001750110000000000009b98000175c100000000000009bc800017660f0000000000009c7800017860e0000000000009d4800017aa0d0000000000009d9000017b80c0000000000009e9800017e60b0000000000009f2000017fe0a0000000000009fe0000182009000000000000a018000182a08000000000000a130000185e07000000000000a1c0000187606000000000000a218000188605000000000000a270000189604000000000000a2e800018ac03000000000000a34000018bc02000000000000a38000018c601000000000000a3d800018d600
def c269_5503 : ℕ := 0x5a38449400115318004016e1200000000000d17a0003154a12603bc694000bae78002d34e1266bc10aa000a94b0002899212000000000009fe200021b28126038c494001249c8004158e11603b8694000d779000326ca1100000000000cc738003146c1166bc52aa000b5cb8002bf4a1100000000000a886000237ea11603904940012b108004091010603b8694000f548800331f01000000000000cc7c000309241066bc52aa000bad00002cb161000000000000aa0f80023d0a10603904940012f56800417be0f603b8694000f8c300033d6e0f00000000000cf5b800314080f66bc52aa000bd6c8002d5100f00000000000ac6d000244e80f603a449400139d180041c8c0e603b8694000fb7100039fcc0e66bc94aa000cca8800306de0e6e0d74b0000c8c28003013c0e00000000000b239000258340e603a449400141c6000437100d603b869400101c30003b70a0d66bc94aa000d1c100031a1a0d6e0d74b0000cdc1000314520d00000000000b6a0000266dc0d603b0494001436a80042c700c66bc94aa000d8d680032f820c00000000000b788800269e20c603b049400146c0800437620b66bc94aa000db09800337c20b00000000000b961000270060b603b04940014be40004483e0a66bc94aa000de6d800344760a00000000000bc390002797e0a603b869400117e6000446420900000000000a7c0800289a6094437609800154fa8005309208000000000014f7e80051ee808603b8694001222d00044adc0800000000000af0b0002a5d408458832980017d710005462607603bc6940011de280044e380766bc94aa000e50c800390760700000000000caec0003118e074b39189a001923e00060a24064587de9800187c5800523c006603bc6940011c6e000438200666bc94aa000e9f18003a0340600000000000cd9080031bc6064b39189a0019a7b000629c4054587de980018fca00053e8a05603bc694001223100044df60566bc94aa000eea48003b2d80500000000000d1ab00032ba2050000000000199db80064ac20444378a980016c7680052eca045d59bab0000e6b880038b180400000000000ddd78003383a0456aa28b4000fbb38003e3c00300000000000f747800396640356aa62b400104d700040c820200000000000ff218003b3740256aa9ab4001128b000447c401000000000010bef0003e2d80156aa9ab4001173b00045a7a000000000000110818003f3c200
def m257_99707 : ℕ := 0x5009fb3ea7bcf49e33ba75ce89cb38a6fcdc9b335a69cd099b32a63cc49832fa5dcb896b2ca57cac95329a51ca093b26a4bc9492323a45c8890b20a3fc7c8f31da39c708db1aa33c648c317a2dc588ab14a27c4c89311a21c4087b0ea1bc348630ba15c2884b08a0fc1c83305a09c1081b02a03c04802ff9fdbf87eafc9f7bec7d2f99f1be07baf69ebbd47a2f39e5bc878af09dfbbc772ed9d9bb075aea9d3ba4742e79cdb9872ae49c7b8c712e19c1b806fade9bbb746e2db9b5b686cad89afb5c6b2d59a9b5069ad29a3b44682cf99db3866acc997b2c652c9991b2063ac698bb14622c3985b0860ac097fafc5f2bd979af05daba973ae45c2b796dad85aab4967acc592b1961ac057aae95bab4562ab955aa854aa894fa9c532a5949a9051aa2943a845029f93da784ea9c937a6c4d299931a604ba9692ba544a293925a4848a9091fa3c4728d919a3045a8a913a244428790da1842a84907a0c41281901a003fa7e8fb9f43e27b8f59e83ca788ef9dc3b2758e99d039a728e39c43826f8dd9b836a6c8d79ac352698d19a033a668cb994322638c598830a608bf97c2f25d8b99702da5a8b39642c2578ad9582aa548a794c292518a194027c4f09d13826c4d09913025c4b09512824c4909112023c4708d11822c4508911021c4308510820c410811001fc3f07d0f81ec3d0790f01dc3b0750e81cc390710e01bc3706d0d81ac350690d019c330650c818c310610c017c2f05d0b816c2d0590b015c2b0550a814c290510a013c2704d09812c2504909011c2304508810c210410800fc1f03d0780ec1d0390700dc1b0350680cc190310600bc1702d0580ac1502905009c1302504808c1102104007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def c103_1933 : ℕ := 0xc9e00001c8630000000000000cab80001ca82f000000000000cc080001cdc2e000000000000cd280001d082d000000000000cec80001d462c000000000000cf780001d622b000000000000d1a00001db82a000000000000d2600001dd429000000000000d2e00001de828000000000000d3a00001e0627000000000000d4600001e2426000000000000d8580001ec025000000000000d9700001eea24000000000000da480001f0c23000000000000ddb80001f9422000000000000df880001fda21000000000000e0200001ff220000000000000e11000020161f000000000000e340000206c1e000000000000e3e800020861d000000000000e8e8000214c1c000000000000e940000215a1b000000000000ed9000022021a000000000000eea8000222e19000000000000ef70000224c18000000000000f418000230417000000000000f98000023d816000000000000fbb0000242e15000000000000fd000002462140000000000010290000253e13000000000001060000023d0120000000000010888000242e1100000000000109080002440100000000000010a1800024660f0000000000010dd000024ee0e0000000000010f78000252a0d000000000001165800026260c000000000001196000026940b0000000000011a0000026ac0a0000000000011d28000271e0900000000000121c000027c608000000000001231800027f60700000000000123c000028100600000000000125200002842050000000000012740000288e040000000000012a1800028f6030000000000012c5000029460200000000000135980002a9a010000000000013c400002b8c00
def m257_194963 : ℕ := 0x4e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c1382684c0961282484808e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def c257_65839 : ℕ := 0x66dcbae60a0eb3c02826abe0168ccbae60a09aaf827e09fa0168ccdae609f827e827b1ece0168ccf8e609ec7b38276be0a010000000008197f101f597800165fc5af6078905d81dfb3b0016d7d8ecc0742f9a01d061020168ccf8e60738c2801cdd33c0168ccdae607374cf01cd47220168ccbae607351c881cc8c580168ccdae6073231601cc5da40168ccf8e6073176901cc0040010000000006f5a1781bb37fc010000000006ea52281b8c18e01558a52d606d814501b59054010000000006b496201acf6d40166dcbae60a3fe37828eb26a0068ccbae60a3ac9a828adf0e0068ccdae60a2b7c38287ea040068ccf8e60a1fa8102837a740000000000083aad901f5e73000656c5af607a557101e8f7220065fc6af607a3dc881e6bf5c006d7d8ecc075e5e201d738e60068ccf8e607557f001d4d1ce0068ccdae6075347381d4732c0068ccbae60751ccb01d3869a0068ccdae6074e1a681d357480068ccf8e6074d5d201d327f80000000000070dc8c81c1b0b40000000000070253401bebbaa00558a6ad606ef79201bb8b7a000000000006cb24581b299c600
def tickets257_129959 : ℕ := 0x238004008e006230004009a000228004008e000220004009a036208004010604020000401ba0041f800401ba0001e800401ea0001d0004023a0381c800402da0001c000402da0001b800402f20001b000402da03c1a8004037e0001a800402ee0001a0004037e000198004032a000190004034201218800403520001780040366000158004046e0001500040442000148004044200013800404f600013000404f600612000404ce03811800404ce03e110004053e00610800404f600610000405820060f800405860000f0004053e0360d8004058e0380d0004058e0420c800405aa0000a8004066a00009800406ae000090004066a036088004067603c08000406ee00007000406d60000680040766000060004079e00205000407a203c048004085200004800407b60000400040852000038004087a000030004080e036028004080e0420200040892004020004080e00001800408ce000010004089a03c008004094e0000000040976000
def c389_967 : ℕ := 0x7dc8000159e150000000000008258000168614000000000000846800012fa1300000000000089c800013ce120000000000008cc00001442110000000000008ed0000149410000000000000907000014d20f000000000000921800015140e000000000000934000015420d000000000000950800015880c0000000000009ac000016680b0000000000009cd000016b80a000000000000a1e8000178009000000000000a5d8000181c08000000000000a858000187e07000000000000ae98000197206000000000000b17800019e405000000000000b3780001a3204000000000000b9d80001b2c03000000000000c2180001c7002000000000000c5f00001d0601000000000000ccd00001c1e00
def tickets97_13397 : ℕ := 0x93800097760008980009a1e0008680009b1a0008200009c320007d00009dae0007a00009e92000728000a1aa000720000a1da000710000a24a0006f0000a2e20006a0000a52e000628000a876000610000a8da000608000a8e20005e8000a9be0004e0000b12e0004a0000b3a2000410000b6f2000378000bc4e000370000bd0a000338000beee0002b0000c2aa000298000c476000288000c4be000278000c52a000238000c7de000220000c8ce000168000d2d60000b0000dc76000088000de7a000080000dec2000058000e19e000000000e6c2000
def tickets257_65719 : ℕ := 0x2d1abf60260002d1a88e15a0002d1a4ee18e0002d1a24e1080002d19f221360002d19d9e0780002d196463660002d191f21ca0002d18fb60dc0002d189e227c0002d182663660002d180fe06c0002d17dda13c0002d177fe29a0002cf7b421360002cf79c20660002cf78fe00e0002cf76c20dc0002cf75a20400002cf73aa0a60002cf71f60860002cf70520860002cf6b8e2200002ce7b960680002ce7a620400002ce77021680002ce71be2400002ce6db61a00002ce46d21800002ce3e9a0000002ce3ac6048
def tickets257_65839 : ℕ := 0x81ada8b619c0081ada81a0000081ada1923020081ad9fbe0900081ad614e0980081ad605e02a0081ad5d0e14e0081ad05720ea0081ad043a03c0081ad039a0000081acf29a0340081acf15201a0001b352f61760001b349964560001b307ba05a0001b302ea2040001b2ad9a16e0001b2a84a12c0001b2a78a01a0001b297e203c0001b295a60240001b2943e00a0001b29312000
def tickets97_9733 : ℕ := 0x130002ce0a0000e8003377e0000d000351f20000c800353aa0000b8003702e0000b00038cd20000a80038ee2000090003d14a000088003eaa6008080003f286000078004085200007000424ee0000680042ade000060004500e00005800453160020400048286000030004b272000020004f80e00001000533020000080053cda0000000054b56000
def tickets263_14107 : ℕ := 0xa280009a820009c00009c160009100009ece0008f80009f4a0008b0000a07e000860000a20e0007f8000a436000738000a7de000608000afa60005b8000b18e0003c8000bf7a000278000cb260001d0000d286000140000d832000130000d8b2000120000d8fa0000a8000df06000068000e22a000038000e642000
def m97_25037 : ℕ := 0xf21e03b8760ea1d0398720e21c03786e0da1b0350680cc190310600bc1702d0580ac1502905009c1302504808c1102104007c0f01d03806c0d01903005c0b01502804c0901102003c0700d01802c0500901001c0300500800c01001000
def m277_4003 : ℕ := 0x194318610be1742d8590ae1542985109e1342584908e114220430841041f83d0760e41b8350660c01682a050098120230440841001f03c0740e01b0340600b0140240400700c01201801800
def m103_1933 : ℕ := 0x1883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def tickets379_787 : ℕ := 0x46669a054000046656203c00004661b60ba000046607605a00004657d60720000465752000000046568e000
def tickets337_1319 : ℕ := 0xa80001a020000780001cba0000600001d360000500001ece0000480001f2a0000380002006000
def m379_1033 : ℕ := 0x1802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
def tickets353_967 : ℕ := 0x180006a5a00e010000840e00000800093a6000000000b88e00a
def m359_1069 : ℕ := 0xb81602a050098120220400780e01a0300580900e01401000
def tickets317_1367 : ℕ := 0x10000c6e200c0080012fa60060000015abe006
def m103_1523 : ℕ := 0x881001e0380680c0160280480800c01001800
def tickets353_937 : ℕ := 0x3510a0000000035012004
def m347_1033 : ℕ := 0x2c0500800c01001800
def m397_769 : ℕ := 0x380600a01001800
def m257_65713 : ℕ := 0x19c1c800
def m257_65827 : ℕ := 0x7c07000
def m103_1399 : ℕ := 0xc000

end Zed12.Roll

