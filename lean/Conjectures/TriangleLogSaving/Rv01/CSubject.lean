import Conjectures.TriangleLogSaving.Rv01.CWing

noncomputable section
namespace TriangleRv01.Low.Setup
open Finset Osc Complex Rising
open PrimeRows (X coord)
open scoped Classical ComplexConjugate
variable {c : Case} (e : Setup c) (x : Point c) (y : X c.K) {z : ℂ}

def subject (y : X c.K) (z : ℂ) :=
  c.wave e.q e.twist e.α (e.freeze x y) (chart c.H e.center z)

lemma derive (hz : Zone c.K (chart c.H e.center z)) :
    deriv (e.subject x y) z =
      small c.K c.H (chart c.H e.center z) true +
        ∑ n ∈ Icc 1 c.K, (c.scaleAt e.α n:ℂ) *
          probe c.G c.H (c.phase e.q e.twist (e.freeze x y)) (chart c.H e.center z) n true := by
  let a := c.phase e.q e.twist (e.freeze x y)
  let u := chart c.H e.center z
  have ht := (Rsv.theta_analytic c.G e.legal.gamma u hz.thin).differentiableAt.hasDerivAt
  have hd (n : ℕ) (_ : n ∈ Icc 1 c.K) :
      HasDerivAt (fun w => (c.scaleAt e.α n:ℂ)*term c.G a w n)
        ((c.scaleAt e.α n:ℂ)*slopeTerm c.G a u n) u := by
    apply HasDerivAt.const_mul
    have hh := ((ht.add_const (a n:ℂ)).sub ((hasDerivAt_id' u).mul_const (Real.log n:ℂ))).ccos
    simpa only [term,slopeTerm,one_mul,Pi.sub_apply] using
      ((hh.const_mul (2:ℂ)).div_const (Real.sqrt n:ℂ))
  have he := hz.rem_an.differentiableAt.hasDerivAt.add (HasDerivAt.fun_sum hd)
  have h := (he.comp z (chart_der c.H e.center z)).deriv
  simpa only [subject,Case.wave,a,u,Function.comp_def,small,probe,↓reduceIte,add_mul,
    sum_mul,mul_assoc] using! h

lemma see_eq (hz : Zone c.K (chart c.H e.center z)) (k : Bool) :
    see (e.subject x) z k y =
      small c.K c.H (chart c.H e.center z) k +
        ∑ n ∈ Icc 1 c.K, (c.scaleAt e.α n:ℂ) *
          probe c.G c.H (c.phase e.q e.twist (e.freeze x y)) (chart c.H e.center z) n k := by
  cases k
  · rfl
  exact e.derive x y hz

variable {m : ℕ} {i : Index c}
lemma probe_eq (hm : m ∈ Many.roughs e.q c.K) (hi : i ∈ held c m) (ha : e.used m i)
    (w : ℂ) (k : Bool) :
    probe c.G c.H (c.phase e.q e.twist (e.freeze x y)) w (m*Many.part i) k =
      oscillate (shortWave c.G c.H (fun _ => Many.pitch (e.theta x) i) 0 w (m*Many.part i) I k)
        (shortWave c.G c.H (fun _ => Many.pitch (e.theta x) i) 0 w (m*Many.part i) (-I) k)
        (if m=1 then 0 else coord y m) := by
  have h : Rsv.th c.G w + ((c.phase e.q e.twist (e.freeze x y) (m*Many.part i)):ℂ) -
      w*(Real.log (m*Many.part i:ℕ):ℂ) =
      waveArg c.G (fun _ => Many.pitch (e.theta x) i) 0 w (m*Many.part i) +
        ((2*Real.pi*(if m=1 then 0 else coord y m):ℝ):ℂ) := by
    rw [e.phase_row x y hm hi ha.2,waveArg]
    push_cast
    ring
  have he := split_wave (waveArg c.G (fun _ => Many.pitch (e.theta x) i) 0 w (m*Many.part i))
    (if m=1 then 0 else coord y m)
  cases k <;> simp only [probe,slopeTerm,term,Bool.false_eq_true,↓reduceIte,h,
    Complex.cos,Complex.sin,he.1,he.2,oscillate,shortWave,Osc.factor] <;> ring

lemma weight_probe (hm : m ∈ Many.roughs e.q c.K) (hi : i ∈ held c m) (z : ℂ) (k : Bool) :
    ((e.rise m*Real.sqrt m*e.boost i:ℝ):ℂ) *
        probe c.G c.H (c.phase e.q e.twist (e.freeze x y)) (chart c.H e.center z)
          (m*Many.part i) k =
      oscillate (e.rise m * e.exactPart x z m i I k) (e.rise m * e.exactPart x z m i (-I) k)
        (if m=1 then 0 else coord y m) := by
  simp only [oscillate,exactPart]
  by_cases ha : e.used m i
  · rw [e.probe_eq x y hm hi ha,oscillate]
    simp only [ofReal_mul]
    ring
  have he := congrArg (fun a : ℝ => (a:ℂ)) (e.unused ha)
  simp only [rowWeight,ofReal_mul,ofReal_zero] at he
  simp only [ofReal_mul]
  simp only [mul_eq_zero] at he
  rcases he with (hr | hr) | hr <;> simp [hr]

end TriangleRv01.Low.Setup
