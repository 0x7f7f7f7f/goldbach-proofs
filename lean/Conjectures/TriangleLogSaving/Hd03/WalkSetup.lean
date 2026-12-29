import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.ModEq

-- WalkDef
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

def Valid (Y X n p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ X^2 ≤ p ∧ X^2 ≤ q ∧ p ≤ X^2*Y^6 ∧ q ≤ X^2*Y^6 ∧ p ≠ q ∧
    ∃ a b : ℕ, X ≤ Y^7*a ∧ X ≤ Y^7*b ∧ a ≤ 4*X ∧ b ≤ 4*X ∧ a*p+b*q = n

abbrev Quad := (ℕ × ℕ) × (ℕ × ℕ)

def Rectangle (Y X n : ℕ) (w : Quad) : Prop :=
  Valid Y X n w.1.1 w.1.2 ∧ Valid Y X n w.1.1 w.2.2 ∧
  Valid Y X n w.2.1 w.1.2 ∧ Valid Y X n w.2.1 w.2.2

end HD03.Walk
end
end

-- WalkDiv
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

private theorem exponent_bound (p e B : ℕ) (hp : 2 ≤ p) (hB : 0 < B) :
    (e+1)^B ≤ (if p < 2^B then B^B else 1) * p^e := by
  split
  next =>
    have he : e+1 ≤ B * (e / B + 1) := by
      have ht := Nat.mod_lt e hB
      have hu := Nat.mod_add_div e B
      rw [mul_add, mul_one]
      omega
    have hv : e / B + 1 ≤ (2 : ℕ)^(e / B) := Nat.lt_two_pow_self
    calc
      _ ≤ (B * (2^(e/B)))^B := Nat.pow_le_pow_left (he.trans (Nat.mul_le_mul_left B hv)) _
      _ = B^B * (2^((e/B)*B)) := by rw [mul_pow, pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.div_mul_le_self e B)).trans (Nat.pow_le_pow_left hp _))
  next hge =>
    rw [one_mul]
    have he : e+1 ≤ (2 : ℕ)^e := Nat.lt_two_pow_self
    refine (Nat.pow_le_pow_left he B).trans ?_
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (le_of_not_gt hge) e

theorem divisor_power (n B : ℕ) (hB : 0 < B) :
    n.divisors.card ^ B ≤ (B^B)^(2^B) * n := by
  by_cases hn : n = 0
  · simp [hn, zero_pow hB.ne']
  let f (p : ℕ) := if p < 2^B then B^B else 1
  have hp : (∏ p ∈ n.primeFactors, f p) ≤ (B^B)^(2^B) := by
    have hc : (n.primeFactors.filter fun p => p < 2^B).card ≤ 2^B :=
      (card_le_card (show (n.primeFactors.filter fun p => p < 2^B) ⊆ range (2^B)
        from fun p h => mem_range.mpr (mem_filter.mp h).2)).trans (card_range _).le
    simp only [f, ← prod_filter, prod_const]
    exact Nat.pow_le_pow_right (by positivity) hc
  rw [Nat.card_divisors hn, ← prod_pow]
  refine (prod_le_prod (fun p h => exponent_bound p (n.factorization p) B
    (Nat.prime_of_mem_primeFactors h).two_le hB)).trans ?_
  rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
  exact Nat.mul_le_mul_right _ hp

/-- A single threshold for the number of divisors of every integer
in a fixed polynomial range, including zero. -/
theorem divisor_bound (B : ℕ) :
    ∀ᶠ Y : ℕ in atTop, ∀ n ≤ Y^B, n.divisors.card ≤ Y := by
  refine eventually_atTop.mpr ⟨((B+1)^(B+1))^(2^(B+1)), ?_⟩
  intro Y hY n hn
  have h : n.divisors.card^(B+1) ≤ Y^(B+1) := by
    rw [pow_succ' Y]
    exact (divisor_power n (B+1) (by omega)).trans (Nat.mul_le_mul hY hn)
  exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero B)).mp h

end HD03.Walk
end
end

-- WalkFew
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

/-- A finite cover of the values of f allowed by condition P. -/
def Few {α β : Type} (P : α → Prop) (f : α → β) (M : ℕ) : Prop :=
  ∃ s : Finset β, s.card ≤ M ∧ ∀ x, P x → f x ∈ s

variable {α β γ δ : Type} {P Q : α → Prop} {f : α → β} {g : α → γ} {M N : ℕ}

theorem Few.mono (h : Few P f M) (hle : M ≤ N) : Few P f N := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs.trans hle, h⟩

theorem Few.restrict (h : Few P f M) (hp : ∀ x, Q x → P x) : Few Q f M := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun x hx => h x (hp x hx)⟩

theorem Few.precomp (h : Few P f M) {R : γ → Prop} (j : γ → α)
    (hp : ∀ x, R x → P (j x)) : Few R (fun x => f (j x)) M := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, fun x hx => h _ (hp x hx)⟩

theorem Few.postcomp (h : Few P f M) (j : β → γ) : Few P (fun x => j (f x)) M := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s.image j, card_image_le.trans hs, fun x hx => mem_image_of_mem j (h x hx)⟩

theorem Few.pair (h : Few P f M) (k : Few P g N) : Few P (fun x => (f x,g x)) (M*N) := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, k⟩ := k
  exact ⟨s ×ˢ t, by rw [card_product]; exact Nat.mul_le_mul hs ht,
    fun x hx => mem_product.mpr ⟨h _ hx,k _ hx⟩⟩

theorem Few.union (h : Few P f M) (k : Few Q f N) : Few (fun x => P x ∨ Q x) f (M+N) := by
  obtain ⟨s, hs, h⟩ := h
  obtain ⟨t, ht, k⟩ := k
  refine ⟨s ∪ t, (card_union_le s t).trans (Nat.add_le_add hs ht), ?_⟩
  intro x hx
  exact mem_union.mpr (hx.imp (h x) (k x))

theorem Few.single (h : ∀ x, P x → ∀ y, P y → f x = f y) : Few P f 1 := by
  by_cases hp : ∃ x, P x
  · obtain ⟨x, hx⟩ := hp
    exact ⟨{f x}, by simp, fun y hy => mem_singleton.mpr (h y hy x hx)⟩
  exact ⟨∅, by simp, fun x hx => (hp ⟨x,hx⟩).elim⟩

theorem Few.bind (h : Few P f M)
    (k : ∀ x, P x → Few (fun y => P y ∧ f y = f x) g N) : Few P g (M*N) := by
  obtain ⟨s, hs, h⟩ := h
  have fibre (a : β) : Few (fun x => P x ∧ f x = a) g N := by
    by_cases ha : ∃ x, P x ∧ f x = a
    · obtain ⟨x,hx,rfl⟩ := ha
      exact k x hx
    exact ⟨∅, by simp, fun x hx => (ha ⟨x,hx⟩).elim⟩
  unfold Few at fibre
  choose t ht hv using fibre
  refine ⟨s.biUnion t, ?_, fun x hx => mem_biUnion.mpr ⟨f x,h x hx,hv _ x ⟨hx,rfl⟩⟩⟩
  exact card_biUnion_le.trans ((sum_le_card_nsmul s (fun a => (t a).card) N
    (fun a _ => ht a)).trans (Nat.mul_le_mul_right _ hs))

theorem Few.determines (h : Few P f M)
    (k : ∀ x, P x → ∀ y, P y → f x = f y → g x = g y) : Few P g M := by
  rw [← Nat.mul_one M]
  refine h.bind fun _ _ => single ?_
  exact fun x hx y hy => k x hx.1 y hy.1 (hx.2.trans hy.2.symm)

theorem Few.rangePos {u : α → ℕ} (h : ∀ x, P x → 0 < u x ∧ u x ≤ M) : Few P u M := by
  refine ⟨Icc 1 M, by rw [Nat.card_Icc]; omega, fun x hx => ?_⟩
  exact mem_Icc.mpr (h x hx)

theorem Few.rangeZero {u : α → ℕ} (h : ∀ x, P x → u x ≤ M) : Few P u (M+1) :=
  ⟨range (M+1), (card_range _).le, fun x hx => mem_range.mpr (Nat.lt_succ_of_le (h x hx))⟩

theorem Few.cover {R : γ → Prop} {w : γ → β} (h : Few P f M)
    (k : ∀ x, R x → ∃ y, P y ∧ w x = f y) : Few R w M := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, ?_⟩
  intro x hx
  obtain ⟨y, hy, hy'⟩ := k x hx
  rw [hy']
  exact h y hy

end HD03.Walk
end
end

-- WalkFrame
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

/-- Unsigned form of an equality with a prescribed absolute difference. -/
def Apart (u v z : ℕ) : Prop := u + z = v ∨ v + z = u

private theorem gap {p q u v w x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : u*p + v*q = w*p + x*q) (hu : u ≤ w) :
    ∃ k : ℕ, u + k*q = w ∧ x + k*p = v := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hu
  rw [add_mul, add_assoc] at h
  have hv := Nat.add_left_cancel h
  have hd : q ∣ t*p := (Nat.dvd_add_iff_left (dvd_mul_left q x)).mpr
    (by rw [← hv]; exact dvd_mul_left q v)
  have ht : q ∣ t := (hq.dvd_mul.mp hd).resolve_right fun hqp =>
    hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  obtain ⟨k, rfl⟩ := ht
  refine ⟨k, by rw [mul_comm k], Nat.eq_of_mul_eq_mul_right hq.pos ?_⟩
  rw [hv]
  ring

theorem apart_of_sum {p q u v w x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (h : u*p + v*q = w*p + x*q) :
    ∃ k : ℕ, Apart u w (k*q) ∧ Apart v x (k*p) := by
  rcases le_total u w with hu | hu
  · obtain ⟨k, h1, h2⟩ := gap hp hq hpq h hu
    exact ⟨k, Or.inl h1, Or.inr h2⟩
  · obtain ⟨k, h1, h2⟩ := gap hp hq hpq h.symm hu
    exact ⟨k, Or.inr h1, Or.inl h2⟩

structure Large (Y X p : ℕ) : Prop where
  prime : p.Prime
  lo : X^2 ≤ p
  hi : p ≤ X^2*Y^6

structure Small (Y X a : ℕ) : Prop where
  pos : 0 < a
  lo : X ≤ Y^7*a
  hi : a ≤ 4*X

/-- Ordering the two columns ensures a uniformly large coefficient L. -/
structure Frame (Y X : ℕ) where
  n : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  hn : 0 < n ∧ n ≤ 16*X^3
  hp : Large Y X p
  hq : Large Y X q
  hr : Large Y X r
  hs : Large Y X s
  hpq : p ≠ q
  ha : Small Y X a
  hb : Small Y X b
  hc : Small Y X c
  hd : Small Y X d
  he : Small Y X e
  hf : Small Y X f
  hg : Small Y X g
  hh : Small Y X h
  ord : e ≤ g
  ab : a*p + b*q = n
  cd : c*p + d*s = n
  ef : e*r + f*q = n
  gh : g*r + h*s = n

namespace Frame
variable {Y X : ℕ} (z : Frame Y X)

def out : ℕ × Quad := (z.n, (z.p,z.q), (z.r,z.s))

def L := z.d * (z.g - z.e) + z.e*z.h

def E := z.e*z.h*z.c

def G := z.d*z.g*z.f

theorem Lsum : z.L + z.d*z.e = z.d*z.g + z.e*z.h := by
  rw [L, add_right_comm, ← mul_add, Nat.sub_add_cancel z.ord]

theorem Lpos : 0 < z.L :=
  (Nat.mul_pos z.he.pos z.hh.pos).trans_le (Nat.le_add_left _ _)

theorem identity : z.L*z.n = z.E*z.p + z.G*z.q := by
  apply Nat.add_right_cancel (m := z.d*z.e*z.n)
  calc
    _ = (z.d*z.g + z.e*z.h)*z.n := by rw [← z.Lsum, add_mul]
    _ = z.d*z.g*(z.e*z.r + z.f*z.q) + z.e*z.h*(z.c*z.p + z.d*z.s) :=
      by rw [z.ef,z.cd,add_mul]
    _ = z.E*z.p + z.G*z.q + z.d*z.e*(z.g*z.r + z.h*z.s) := by unfold E G; ring
    _ = _ := by rw [z.gh]

theorem exists_k : ∃ k : ℕ, Apart (z.L*z.a) z.E (k*z.q) ∧ Apart (z.L*z.b) z.G (k*z.p) := by
  apply apart_of_sum z.hp.prime z.hq.prime z.hpq
  rw [mul_assoc z.L, mul_assoc z.L, ← mul_add, z.ab, z.identity]

def k := z.exists_k.choose

theorem ka : Apart (z.L*z.a) z.E (z.k*z.q) := z.exists_k.choose_spec.1

theorem kb : Apart (z.L*z.b) z.G (z.k*z.p) := z.exists_k.choose_spec.2

end Frame

end HD03.Walk
end
end

-- WalkSizes
section
open Finset Filter
open scoped Classical
noncomputable section
namespace HD03.Walk

def DivSmall (Y X : ℕ) : Prop := ∀ n ≤ (4*X)^4, n.divisors.card ≤ Y

theorem div_small (B : ℕ) : ∀ᶠ Y : ℕ in atTop, DivSmall Y (Y^B) := by
  filter_upwards [eventually_ge_atTop 4, divisor_bound ((B+1)*4)] with Y hy h
  intro n hn
  apply h
  rw [pow_mul, pow_succ' Y]
  exact hn.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hy) _)

theorem div_range {X : ℕ} (hx : 0 < X) :
    192*X ≤ (4*X)^4 ∧ 16*X^3 ≤ (4*X)^4 ∧ 64*X^3 ≤ (4*X)^4 := by
  have h1 : X ≤ X^4 := Nat.le_self_pow (by decide) _
  have h3 : X^3 ≤ X^4 := Nat.pow_le_pow_right hx (by decide)
  rw [mul_pow]
  omega

namespace Frame
variable {Y X : ℕ} (z : Frame Y X)

theorem hiL : z.L ≤ 32*X^2 := by
  calc
    _ ≤ z.d*z.g + z.e*z.h := z.Lsum ▸ Nat.le_add_right _ (z.d*z.e)
    _ ≤ 4*X*(4*X) + 4*X*(4*X) :=
      Nat.add_le_add (Nat.mul_le_mul z.hd.hi z.hg.hi) (Nat.mul_le_mul z.he.hi z.hh.hi)
    _ = _ := by ring

theorem loL : X^2 ≤ z.L*Y^14 := by
  calc
    _ ≤ Y^7*z.e * (Y^7*z.h) := by rw [pow_two]; exact Nat.mul_le_mul z.he.lo z.hh.lo
    _ = z.e*z.h * Y^14 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem hiE : z.E ≤ 64*X^3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul z.he.hi z.hh.hi) z.hc.hi).trans_eq (by ring)

theorem hiG : z.G ≤ 64*X^3 :=
  (Nat.mul_le_mul (Nat.mul_le_mul z.hd.hi z.hg.hi) z.hf.hi).trans_eq (by ring)

theorem hiK (hx : 0 < X) : z.k ≤ 192*X := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < X^2 by positivity)
  calc
    _ ≤ z.k*z.q := Nat.mul_le_mul_left _ z.hq.lo
    _ ≤ z.L*z.a + z.E := by have := z.ka; unfold Apart at this; omega
    _ ≤ (32*X^2)*(4*X) + 64*X^3 := Nat.add_le_add (Nat.mul_le_mul z.hiL z.ha.hi) z.hiE
    _ = _ := by ring

theorem vertex_bound : X^2*Y^6 ≤ z.L*Y^20 :=
  (Nat.mul_le_mul_right (Y^6) z.loL).trans_eq (by ring)

def common := Nat.gcd z.L z.k

theorem common_pos : 0 < z.common := Nat.gcd_pos_of_pos_left _ z.Lpos

theorem common_dvd : z.common ∣ z.k := Nat.gcd_dvd_right _ _

private theorem common_dvd_aux {a b p : ℕ} (h : Apart (z.L*a) b (z.k*p)) :
    z.common ∣ b := by
  have h1 : z.common ∣ z.L*a := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have h2 : z.common ∣ z.k*p := dvd_mul_of_dvd_left z.common_dvd _
  rcases h with h | h
  · rw [← h]; exact dvd_add h1 h2
  · exact (Nat.dvd_add_iff_left h2).mpr (h.symm ▸ h1)

theorem dvdE : z.common ∣ z.E := z.common_dvd_aux z.ka

theorem dvdG : z.common ∣ z.G := z.common_dvd_aux z.kb

end Frame

end HD03.Walk
end
end
