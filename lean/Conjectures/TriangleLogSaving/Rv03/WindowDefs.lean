import Mathlib

noncomputable section
namespace TriangleRv03
open MeasureTheory
open scoped Classical

def strip (t E L : ℝ) (f : ℂ → ℂ) :=
  {z : ℂ | t < z.re ∧ z.re < t + E ∧ |L*z.im| ≤ 2 ∧ f z = 0}

def cut (y : ℝ) : ℝ := if |y| ≤ 1 then 1 else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0

def wt (K : ℕ) (t E L : ℝ) (j : ℕ) (z : ℂ) :=
  let lam := E / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)

def W (K : ℕ) (t E L : ℝ) (j : ℕ) (f : ℂ → ℂ) :=
  ∑ᶠ z ∈ strip t E L f, (analyticOrderNatAt f z : ℂ) * wt K t E L j z

def D (K : ℕ) (t E L : ℝ) (j : ℕ) (f : ℂ → ℂ) :=
  ∑ᶠ z ∈ strip t E L f, (analyticOrderNatAt f z : ℝ) * ‖wt K t E L j z‖^2

def sheet (K : ℕ) (t E L : ℝ) (j : ℕ) : Set ℂ :=
  let lam := E / K
  let c := t + ((j:ℝ)+1/2)*lam
  {z | |z.re-c| ≤ 3*lam ∧ |L*z.im| ≤ 5}

def good (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ z ∈ S, AnalyticAt ℂ f z ∧ analyticOrderAt f z ≠ ⊤

structure WindowLaw (K : ℕ) (t E L : ℝ) (j : ℕ) (B : ℝ) : Prop where
  single : ∀ f, good (sheet K t E L j) f → (strip t E L f).Finite →
    ‖W K t E L j f‖ + |D K t E L j f| ≤
      B * (∫ z in sheet K t E L j, |Real.log ‖f z‖|)
  edge : 1 ≤ j → j+1 < K → ∀ f g,
    good (sheet K t E L j) f → good (sheet K t E L j) g →
    (strip t E L f).Finite → (strip t E L g).Finite →
    ‖W K t E L j f - W K t E L j g‖ ≤
      B * (∫ z in sheet K t E L j, |Real.log ‖f z‖ - Real.log ‖g z‖|)
  mixed : 1 ≤ j → j+1 < K → ∀ a b c d,
    good (sheet K t E L j) a → good (sheet K t E L j) b →
    good (sheet K t E L j) c → good (sheet K t E L j) d →
    (strip t E L a).Finite → (strip t E L b).Finite →
    (strip t E L c).Finite → (strip t E L d).Finite →
    let w := W K t E L j
    let v := D K t E L j
    ‖w a + w d - (w b + w c)‖ + |v a + v d - (v b + v c)| ≤
      B * (∫ z in sheet K t E L j, |Real.log ‖a z‖ + Real.log ‖d z‖ -
        (Real.log ‖b z‖ + Real.log ‖c z‖)|)
  meas : ∀ (F : (Fin (K+1) → ℝ) → ℂ → ℂ),
    ContinuousOn (Function.uncurry F) (Set.univ ×ˢ sheet K t E L j) →
    (∀ x, good (sheet K t E L j) (F x)) →
    (∀ x, (strip t E L (F x)).Finite) →
    Measurable (fun x => W K t E L j (F x)) ∧ Measurable (fun x => D K t E L j (F x))

def dome (K : ℕ) (t E L : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  let lam := E / K
  let c := t + ((j:ℝ)+1/2)*lam
  ((cut ((z.re - c)/lam) * cut (L*z.im/2) : ℝ) : ℂ)

def wtSq (K : ℕ) (t E L : ℝ) (j : ℕ) (z : ℂ) : ℂ :=
  (‖wt K t E L j z‖^2 : ℝ)

def diffBound (A : ℝ) (w : ℂ → ℂ) : Prop :=
  Continuous w ∧ ∀ z u : ℂ, ‖u‖ ≤ 1 → ‖w (z+u)+w (z-u)-2*w z‖ ≤ A * ‖u‖^2

open Set in
theorem sheet_compact {K : ℕ} {t E L : ℝ} {j : ℕ} (hL : 0 < L) :
    IsCompact (sheet K t E L j) := by
  let lam := E / K
  let c := t + ((j:ℝ)+1/2)*lam
  let S := Icc (c - 3*lam) (c + 3*lam) ×ˢ Icc (-(5/L)) (5/L)
  have he (z : ℂ) : z ∈ sheet K t E L j ↔ Complex.equivRealProdCLM z ∈ S := by
    change (|z.re-c| ≤ 3*lam ∧ |L*z.im| ≤ 5) ↔
      (c-3*lam ≤ z.re ∧ z.re ≤ c+3*lam) ∧ (-(5/L) ≤ z.im ∧ z.im ≤ 5/L)
    rw [abs_mul, abs_of_pos hL, mul_comm L, ← le_div_iff₀ hL, abs_le, abs_le]
    constructor
    · exact fun h => ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,h.2⟩
    · exact fun h => ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,h.2⟩
  have eq : sheet K t E L j = Complex.equivRealProdCLM.symm '' S := by
    ext z
    rw [he]
    constructor
    · exact fun hz => ⟨_, hz, Complex.equivRealProdCLM.symm_apply_apply z⟩
    · rintro ⟨p,hp,rfl⟩
      rwa [Complex.equivRealProdCLM.apply_symm_apply]
  rw [eq]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

end TriangleRv03
