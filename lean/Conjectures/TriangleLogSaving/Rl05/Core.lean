import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z35Fare

noncomputable section
namespace Twist.RL

open Osc Many MeasureTheory Finset
open PrimeRows (X coord)
open scoped Classical ComplexConjugate

variable {K : ℕ} {S : Many.Spec K} {b : Base} {j : ℝ}

def liftSize (b : Base) := b.w (-1200030)
def drive (D : Device) (b : Base) := D.A.tune D.p D.q (liftSize b)

structure Pointwise (S : Many.Spec K) (b : Base) (j : ℝ) : Prop where
  armed : Many.Armed S b
  amp : b.w (-1200035) ≤ S.amp j

lemma Pointwise.ready (h : Pointwise S b j) : Many.Ready S.g b := h.armed.toReady
lemma Pointwise.rich (h : Pointwise S b j) : Rich b := h.armed.toRich
lemma Pointwise.pos (h : Pointwise S b j) : 0 < S.amp j := (b.p _).trans_le h.amp
lemma Pointwise.level (h : Pointwise S b j) : Many.Level S b j 2280000 :=
  Many.Level.full h.ready ((b.le (by decide)).trans h.amp)
lemma Pointwise.peg (h : Pointwise S b j) (r : ℕ) : ‖S.peg b j r‖ ≤ b.w 1200037 := by
  have ht := (S.tag_bound j r).trans h.ready.budget
  have hi := (inv_le_inv₀ h.pos (b.p _)).mpr h.amp
  rw [b.inv,neg_neg] at hi
  rw [Many.Spec.peg,Prod.norm_def,max_le_iff]
  constructor
  · rw [norm_mul,norm_mul,norm_inv,Many.Spec.den_eq h.level,Many.Spec.amp_cast,Complex.norm_ofNat]
    exact b.mul_le (b.mul_le hi ht (norm_nonneg _) le_rfl) b.w2 zero_le_two (by decide)
  simp only [Prod.norm_def,norm_zero,max_self]
  exact b.nn _

def quartic (m : ℝ) := Real.sqrt (Real.sqrt m)
def W (a : ℝ) := Real.exp (-(a^2/2)) * (4/45+a^2/9)
def shape (m u : ℝ) :=
  let v := u / Real.sqrt (u^2 + m)
  (9*v-5*v^3)/45

def numTwo (g : Many.Grid K) (u : ℕ → ℂ) := 2*g.factor*baseSum g u
def numThree (g : Many.Grid K) (u : ℕ → ℂ) (s t : ℝ) := 2*g.factor*sampled g u s t

def pred (R : Ruler b) (z : Trio) :=
  if 0 ≤ Ruler.discr z then R.pred z else 0

def act (R : Ruler b) (j : ℤ) (T : ℝ) (O : Finset Occ) :=
  ∑ p ∈ O.offDiag, if p.1.1.im = 0 ∧ p.2.1.im = 0 then R.entryAt j T p else 0

def expect (R : Ruler b) (j : ℤ) (T : ℝ) (J : ℤ → Trio) :=
  ∑ n ∈ R.nodes, Ruler.frozen j T (R.point j n) * pred R (J n)

def realSign (r : ℝ) := ∫ t in Set.Icc 0 (r^2), signAt t
def pay (R : Ruler b) := (R.L^2)⁻¹ * (-realSign (R.L*R.q))
def fee (R : Ruler b) := R.q * pay R * Ruler.rootD
def rate (R : Ruler b) := R.grip * fee R

def flatWave (j T l a : ℝ) (z : ℂ) := flat j T a z * tone l z
def flatDiag (j T l a : ℝ) (z : ℂ) :=
  localBell j z * (wideBell T z * taper a z)^2 * tone l z * conj (tone l z)

def trueWave (j T l : ℝ) (z : ℂ) := if z.im = 0 then piece j T l z else 0
def trueDiag (j T l : ℝ) (z : ℂ) := if z.im = 0 then Osc.diag j T l z else 0

def waveAt (S : Many.Spec K) (T l : ℝ) (j : ℤ) := S.reader j (trueWave j T l)
def diagAt (S : Many.Spec K) (T l : ℝ) (j : ℤ) := S.reader j (trueDiag j T l)
def rowAt (S : Many.Spec K) (T l : ℝ) (j : ℤ) (x : X K) :=
  ((∑ k ∈ indices T, waveAt S T l j x * conj (waveAt S T l k x)) - diagAt S T l j x).re
def fullAt (S : Many.Spec K) (T l : ℝ) (x : X K) :=
  ∑ j ∈ indices T, rowAt S T l j x

def avgRow (S : Many.Spec K) (T L : ℝ) (j : ℤ) :=
  ∫ v, bump v * (∫ x, rowAt S T (L*v) j x ∂law K)
def total (S : Many.Spec K) (T L v : ℝ) :=
  bump v * (∫ x, ∫ y, fullAt (S.rehold x) T (L*v) y ∂law K ∂law K)

end Twist.RL
end
