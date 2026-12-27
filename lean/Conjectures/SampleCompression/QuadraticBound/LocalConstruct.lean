import Conjectures.SampleCompression.QuadraticBound.LocalWalk
import Conjectures.SampleCompression.QuadraticBound.PublicVisits
import Conjectures.SampleCompression.QuadraticBound.ObservedReset

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree
open Finset Real Finish Potential Prefix Compactness Reduction Teaching RecordCount
open Return (Rows source signed old)
open ObservedReset (valOf constant_fiber fiber_gain fiber_mean)
open PublicReset (posterior)
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {sample : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m : ℕ}
    {z : Rows q → Z} {Y : Rows q → Mask N} {C t R : ℝ}

abbrev Symbol (d N : ℕ) (t : ℝ) := Letter (Base d N) (Extra d N t)

private abbrev symDec (A B : Type) : DecidableEq (Letter A B) := inferInstance
local instance (priority := high) : DecidableEq (Symbol d N t) :=
  symDec (Base d N) (Extra d N t)

structure Chart (sample : Sample X) (q : Law ↥H) (z : Rows q → Z)
    (d n m N : ℕ) (C : ℝ) where
  S : Type
  root : S
  Q : S → Law (Rows q)
  E : S → Finset ↥sample
  rate : S → Fin N → ℝ
  ok : S → Prop
  rem : S → ℕ
  last : S → ℝ
  start : ok root
  clock : rem root = 2*N*d^40
  first : Q root = source q
  empty : E root = ∅
  initial : rate root = SurvivorSet.start N (Return.survivors N m n)
  full : ∀ x i, 0 < (Q x).prob i
  valid : ∀ x i, 0 < rate x i ∧ rate x i < 1
  final_slot : ∀ x, last x - last root ≤ 1
  trace : ∀ x, TraceEntropy.cond (Q x) z (old q (E x)) ≤ C*d*logD d
  credit : ∀ x, ((E x).card:ℝ) * (d*logD d) ≤
      2*C*m*TraceEntropy.cond (Q x) z (old q (E x))

namespace Chart
variable (p : Chart sample q z d n m N C)

def time (x : p.S) := 2 - p.rem x * tick d N
def reading (x : p.S) := TraceEntropy.cond (p.Q x) z (old q (p.E x))
def test (x : p.S) := signed (S := sample) (p.Q x)
def price (Y : Rows q → Mask N) (x : p.S) := valOf (p.Q x) z Y (p.E x) (p.valid x)
def fails (x y : p.S) := decide (p.ok x ∧ ¬p.ok y)

omit [Fintype Z] in
theorem first_reading : p.reading p.root = 0 := by
  unfold reading TraceEntropy.cond
  rw [p.empty]
  apply sub_eq_zero.mpr
  apply TraceEntropy.obs_eq
  · intro i j h
    exact (Prod.mk.inj h).1
  · intro i j h
    exact Prod.ext h ((Return.old_iff (∅ : Finset ↥sample) i j).mpr (by simp))

omit [Fintype Z] in
theorem first_time (hd : 0 < (d:ℝ)) (hn : 0 < (N:ℝ)) : p.time p.root = 0 := by
  unfold time tick
  rw [p.clock]
  push_cast
  field_simp
  ring

structure Draw (Y : Rows q → Mask N) (t : ℝ) (x : p.S) where
  Ω : Type
  [fi : Fintype Ω]
  law : Law Ω
  send : Ω → Symbol d N t
  Q : Ω → Law (Rows q)
  next : Symbol d N t → p.S
  add : Symbol d N t → ℕ
  positive : ∀ w i, 0 < (Q w).prob i
  same : ∀ w, push (Q w).prob z = push (p.Q x).prob z
  mean : ∀ a, 0 < push law.prob send a → p.Q (next a) = posterior law send Q a
  more : ∀ a, 0 < push law.prob send a → p.E x ⊆ p.E (next a)
  charge : ∀ a, 0 < push law.prob send a → (p.E (next a)).card ≤ (p.E x).card + add a
  moment : History.Bound law.prob (fun w j => signed (S := sample) (Q w) j - p.test x j)
    (fun w => variance C d (logD d) m / 2 * (p.time (next (send w)) - p.time x))
    (gamma d (logD d))
  drift : (∑ w, law.prob w * (p.price Y x - valOf (Q w) z Y (p.E x)
      (p.valid (next (send w))))) ≤
    ∑ w, law.prob w * (used (send w) * fee C d (logD d) t N)
  failure : (∑ w, if p.fails x (next (send w)) then law.prob w else 0) ≤ 1/(d:ℝ)^6
  check : ∀ a, 0 < push law.prob send a → Slot C d (logD d) (t^290) (t^880) m a
    (p.time (next a) - p.time x) (p.reading (next a) - p.reading x) (add a)
    (p.last (next a) - p.last x)
  stop : 0 < push law.prob send none → p.ok (next none) → p.rem (next none) = 0
  done : ∀ a, 0 < push law.prob send a → p.rem x = 0 → p.ok (next a) → p.rem (next a) = 0
  absorb : ∀ a, 0 < push law.prob send a → p.ok (next a) → p.ok x
  visits : p.ok x → Visits d (p.ok ∘ next ∘ send) (p.rem ∘ next ∘ send)
    (p.rate ∘ next ∘ send) (p.rem x) (p.rate x) law

local instance {a : Chart sample q z d n m N C} {Y : Rows q → Mask N} {t : ℝ} {x : a.S} (u : a.Draw Y t x) : Fintype u.Ω := u.fi
variable {p} {x : p.S} (f : ∀ x, p.Draw Y t x)
variable (hd : 0 < (d:ℝ)) (hn : 0 < (N:ℝ))

def book : Ledger p.S (↥sample × Bool) (Base d N) (Extra d N t) p.root d C (logD d) where
  next x := (f x).next
  clock := p.time
  H := p.reading
  last := p.last
  test := p.test
  potential := p.price Y
  failed x a := p.fails x ((f x).next a)
  added x := (f x).add
  time x := by
    rw [p.first_time hd hn,sub_zero]
    unfold time tick
    exact sub_le_self _ (by positivity)
  trace x := by rw [p.first_reading,sub_zero]; exact p.trace x
  last_le := p.final_slot

private lemma switch {W U : Type} [Fintype W] [h : DecidableEq U] (p : Law W)
    (s : W → U) (u : U) (f : W → ℝ) :
    (∑ w with s w = u, p.prob w * f w) = push p.prob s u * Coupling.avg (Coupling.given p s u) f := by
  have hh : h = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  cases hh
  exact ObservedReset.fiber p s u f

theorem mean (u : p.Draw Y t x) (a : Symbol d N t) (j : ↥sample × Bool) :
    (∑ w with u.send w = a, u.law.prob w * signed (u.Q w) j) =
    ∑ w with u.send w = a, u.law.prob w * p.test (u.next a) j := by
  rw [switch,switch,Coupling.avg_const,test]
  have eq : Coupling.avg (Coupling.given u.law u.send a) (fun w => signed (u.Q w) j) =
      signed (posterior u.law u.send u.Q a) j := by
    simp only [ObservedReset.signed_score,Coupling.avg,mul_sub,sum_sub_distrib,
      ← sum_mul, Law.total,one_mul]
    exact congrArg (fun y => y - PublicReset.score (ObservedReset.test q) (source q) j)
      (PublicReset.linear (Coupling.given u.law u.send a) u.Q (ObservedReset.test q) j)
  rw [eq]
  rcases (Prices.push_nonneg u.law.nonneg u.send a).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  rw [u.mean a h]

theorem gain (u : p.Draw Y t x) (a : Symbol d N t) :
    (∑ w with u.send w = a, u.law.prob w *
      valOf (u.Q w) z Y (p.E x) (p.valid (u.next (u.send w)))) ≤
    ∑ w with u.send w = a, u.law.prob w * p.price Y (u.next a) := by
  rw [switch,switch,Coupling.avg_const,price]
  rcases (Prices.push_nonneg u.law.nonneg u.send a).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul]
  rw [u.mean a h]
  apply mul_le_mul_of_nonneg_left _ h.le
  refine le_trans ?_ (GlobalPotential.merge (PublicReset.positive u.law u.send u.positive a)
    Return.source_pos (GibbsBudget.product_pos (p.valid (u.next a))) z (old q (p.E x))
    (old q (p.E (u.next a))) Y (ObservedReset.old_more (u.more a h))
    (Coupling.given u.law u.send a) u.Q (fun _ => rfl) (fun i _ =>
      (u.same i).trans (PublicReset.marginal u.law u.send z u.same a).symm))
  apply le_of_eq
  refine sum_congr rfl fun w _ => ?_
  by_cases eq : u.send w = a
  · simp only [valOf,eq]
  · have he : (Coupling.given u.law u.send a).prob w = 0 := by
      have hp := Coupling.given_weight u.law u.send a w
      simp [cut,eq] at hp
      apply hp.resolve_left
      have h0 : 0 < @push _ _ _ (fun a b => Classical.propDecidable (a = b)) u.law.prob u.send a := by
        have heq : (fun a b : Symbol d N t => Classical.propDecidable (a = b)) =
            (inferInstance : DecidableEq (Symbol d N t)) := Subsingleton.elim _ _
        rw [heq]
        exact h
      exact h0.ne'
    rw [he,zero_mul,zero_mul]

def trial (x : p.S) : Trial (book f hd hn) t m N x where
  Ω := (f x).Ω
  law := (f x).law
  send := (f x).send
  raw w := signed ((f x).Q w)
  value w := valOf ((f x).Q w) z Y (p.E x) (p.valid ((f x).next ((f x).send w)))
  moment := (f x).moment
  means := mean (f x)
  reset := gain (f x)
  drift := (f x).drift
  failure := (f x).failure
  check _w h := (f x).check _ (push_pos (f x).law.nonneg _ h)

def restart : Trial.Restart (trial f hd hn) (Return.survivors N m n) where
  ok := p.ok
  rem := p.rem
  rate := p.rate
  init := p.start
  clock := p.clock
  rates := p.initial
  good x a _ h hf := by
    change p.fails x ((f x).next a) = false at hf
    simpa [fails,h] using! hf
  idle x := (f x).stop
  stays x a ha h h' := (f x).done a ha (h ((f x).absorb a ha h')) h'
  absorb x a ha := mt ((f x).absorb a ha)
  sampling x := (f x).visits

def evaluated : Evaluated sample q z Y d n m C t where
  S := p.S
  s := p.root
  K := Trial.kernel (trial f hd hn)
  r := Trial.process (trial f hd hn)
  u := (restart f hd hn).stream
  Q := p.Q
  E := p.E
  first := p.first
  empty := p.empty
  full := p.full
  rates := p.valid
  score _ := rfl
  price _ := rfl
  same x a ha := by
    change push (p.Q ((f x).next a)).prob z = _
    rw [(f x).mean a ha]
    exact PublicReset.marginal _ _ z (f x).same a
  charge x := (f x).charge
  credit x := by
    change _ ≤ 2*C*m*(p.reading x - p.reading p.root)
    rw [p.first_reading,sub_zero]
    exact p.credit x

end Chart

end SampleCompression.PublicTree
end
