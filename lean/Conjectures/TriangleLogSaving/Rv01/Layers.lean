import Conjectures.TriangleLogSaving.Am15.Z22Normalize
import Conjectures.TriangleLogSaving.Rv03.WindowDefs

/-! Shared model for a prime transition. All estimates use the base x with
x^2400000 = log K from the verified BR01 and AM15 modules. -/
noncomputable section
namespace TriangleRv01
open MeasureTheory
open PrimeRows (X μ angle smooth)
open Many (Tune correction)
open TriangleRv03 (W D sheet strip good)

structure Case where
  K : ℕ
  Q : ℕ
  p : ℕ
  S : Finset ℕ
  G : ℂ → ℂ
  t : ℝ
  E : ℝ
  L : ℝ
  b : Osc.Base

namespace Case
variable (c : Case)

def H := Real.log c.K
def Z := (Real.log c.H)^3
def Y := (Real.log c.H)^5
def actual := (Real.sqrt c.p)⁻¹

structure Legal : Prop where
  gamma : Rsv.IsLogGamma c.G
  time : Osc.Pane c.K c.t c.E c.L
  cap : c.L ≤ 100 * c.H^2
  scale : c.H = c.b.w 2400000
  lo : 2 ≤ c.Q
  ps : ∀ a ∈ c.S, a.Prime ∧ a ≤ c.Q
  prime : c.p.Prime
  next : c.Q < c.p
  sq : c.p ^ 2 ≤ c.K
  hi : (c.p : ℝ) ≤ c.H ^ 400

def adjacent (q : ℕ) := q = c.p ∨ q = c.p-1
def inside (j : ℕ) := 1 ≤ j ∧ j+1 < c.K
def sheetAt (j : ℕ) := sheet c.K c.t c.E c.L j

def keep (n : ℕ) : Prop :=
  Real.log (smooth (c.p-1) n : ℝ) ≤ c.Z ∧
    (n.factorization c.p : ℝ) * Real.log c.p ≤ c.Z

open scoped Classical in
def scaleAt (a : ℝ) (n : ℕ) : ℝ :=
  if c.keep n then (a * Real.sqrt c.p) ^ n.factorization c.p else 0

def phase (q : ℕ) (d : Tune) (x : X c.K) := angle q x + correction c.S d
def raw (q : ℕ) (d : Tune) (x : X c.K) := Osc.field c.G c.K (c.phase q d x)
def wave (q : ℕ) (d : Tune) (a : ℝ) (x : X c.K) (z : ℂ) :=
  Osc.remTerm c.K z + ∑ n ∈ Finset.Icc 1 c.K,
    (c.scaleAt a n : ℂ) * Osc.term c.G (c.phase q d x) z n

def score (j : ℕ) (f : ℂ → ℂ) :=
  ‖W c.K c.t c.E c.L j f‖^2 - D c.K c.t c.E c.L j f

def read (j : ℕ) (F : X c.K → ℂ → ℂ) :=
  ∫ x, c.score j (F x) ∂μ c.K

def resp (j q : ℕ) (d : Tune) (a : ℝ) := c.read j (c.wave q d a)
def respGap (j : ℕ) (d : Tune) (a : ℝ) :=
  c.resp j c.p d a - c.resp j (c.p-1) d a
def project (z w u v : ℂ) (F : ℂ → ℂ) : ℝ := (u * F z + v * F w).re

def charAt (q : ℕ) (d : Tune) (z w u v : ℂ) (a : ℝ) : ℂ :=
  ∫ x, Complex.exp (Complex.I * (project z w u v (c.wave q d a x) : ℂ)) ∂μ c.K

def charGap (d : Tune) (z w u v : ℂ) (a : ℝ) : ℂ :=
  c.charAt c.p d z w u v a - c.charAt (c.p-1) d z w u v a

def moment (q : ℕ) (d : Tune) (z w : ℂ) (pair : Bool) (a : ℝ) : ℝ :=
  ∫ x, Real.log ‖c.wave q d a x z‖ *
    (if pair then Real.log ‖c.wave q d a x w‖ else 1) ∂μ c.K

def momentGap (d : Tune) (z w : ℂ) (pair : Bool) (a : ℝ) :=
  c.moment c.p d z w pair a - c.moment (c.p-1) d z w pair a

end Case

structure Rule where
  n : ℕ
  atNode : ℕ → ℝ
  coeff : ℕ → ℝ

namespace Rule
variable (r : Rule)
def residual {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) :=
  f a - ∑ i ∈ Finset.range r.n, r.coeff i • f (r.atNode i)
end Rule

namespace Case
variable (c : Case)

def valid (r : Rule) :=
  (∀ i ∈ Finset.range r.n, r.atNode i ∈ Set.Icc (0 : ℝ) (3/5)) ∧
   (∑ i ∈ Finset.range r.n, |r.coeff i|) ≤ c.b.w 30 / c.p

def CharControl (r : Rule) : Prop :=
  ∀ j, c.inside j → ∀ d, ∀ z ∈ c.sheetAt j, ∀ w ∈ c.sheetAt j,
    ∀ u v : ℂ, ‖u‖ ≤ c.H ^ 100000 → ‖v‖ ≤ c.H ^ 100000 →
    ‖r.residual c.actual (c.charGap d z w u v)‖ ≤ (c.H ^ 10000)⁻¹

def MomentControl (r : Rule) : Prop :=
  ∀ j, c.inside j → ∀ d, ∀ z ∈ c.sheetAt j, ∀ w ∈ c.sheetAt j, ∀ pair,
    |r.residual c.actual (c.momentGap d z w pair)| ≤ (c.H ^ 600)⁻¹

def ResponseControl (r : Rule) : Prop :=
  ∀ j, c.inside j → ∀ d, |r.residual c.actual (c.respGap j d)| ≤ (c.H ^ 500)⁻¹

def Coarse : Prop :=
  ∀ j, c.inside j → ∀ q, c.adjacent q → ∀ d, ∀ a ∈ Set.Icc (0 : ℝ) (3/5),
    |c.resp j q d a - c.resp j q 0 a| ≤ c.b.w 2399700

def Boundary : Prop :=
  ∀ j < c.K, ∀ q, c.adjacent q → ∀ d,
    Integrable (fun x => c.score j (c.raw q d x)) (μ c.K) ∧
    |c.read j (c.raw q d)| ≤ c.H ^ 100 ∧
    (c.inside j → |c.read j (c.raw q d) - c.resp j q d c.actual| ≤ (c.H ^ 500)⁻¹)

def Regular : Prop :=
  ∀ j < c.K, ∀ q, c.adjacent q → ∀ d, ∀ a ∈ Set.Icc (0 : ℝ) (3/5),
    ContinuousOn (Function.uncurry (c.wave q d a)) (Set.univ ×ˢ c.sheetAt j) ∧
    (∀ x, good (c.sheetAt j) (c.wave q d a x)) ∧
    (∀ x, (strip c.t c.E c.L (c.wave q d a x)).Finite) ∧
    ∀ z ∈ c.sheetAt j,
      (∀ᵐ x ∂μ c.K, c.wave q d a x z ≠ 0) ∧
      (∫ x, ‖c.wave q d a x z‖ ^ (-(1/12) : ℝ) ∂μ c.K) ≤ c.H ^ 4 ∧
      Integrable (fun x => ‖c.wave q d a x z‖ ^ (-(1/12) : ℝ)) (μ c.K) ∧
      (∫ x, ‖c.wave q d a x z‖ ^ 2 ∂μ c.K) ≤ c.H ^ 4

end Case

/-- All constants may depend on the fixed starting prime cutoff only. -/
def EventuallyFor (P : Case → Prop) : Prop :=
  ∀ Q : ℕ, 2 ≤ Q → ∃ N : ℕ, ∀ c : Case, c.Legal → c.Q = Q → N ≤ c.K → P c

def CharGoal : Prop := EventuallyFor fun c => ∃ r, c.valid r ∧ c.CharControl r
def KernelGoal : Prop := EventuallyFor fun c =>
  c.Regular → ∀ r, c.valid r → c.CharControl r → c.MomentControl r
def TraceGoal : Prop := EventuallyFor fun c =>
  c.Regular → ∀ r, c.valid r → c.MomentControl r → c.ResponseControl r
def CoarseGoal : Prop := EventuallyFor Case.Coarse
def SupportGoal : Prop := EventuallyFor fun c => c.Regular ∧ c.Boundary

end TriangleRv01
