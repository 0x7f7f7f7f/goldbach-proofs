import Mathlib
import Conjectures.TriangleLogSaving.SM12.BigPrimes
import Conjectures.TriangleLogSaving.SM12.Characteristic
import Conjectures.TriangleLogSaving.SM12.Ellipse
import Conjectures.TriangleLogSaving.SM12.Gaussian
import Conjectures.TriangleLogSaving.SM12.JTrace
import Conjectures.TriangleLogSaving.SM12.JWindow
import Conjectures.TriangleLogSaving.SM12.Regular
import Conjectures.TriangleLogSaving.SM12.Setup

open MeasureTheory

set_option maxHeartbeats 4000000 in
theorem Conjectures.TriangleLogSaving.Zy04 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let Φ : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, X x j
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let D : ((Fin (K+1) → ℝ) → ℝ) → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun H x p =>
  deriv (fun u : ℝ => H (Function.update x p u)) (x p)
let U : ℕ → (Fin (K+1) → ℝ) → Fin (K+1) → ℝ := fun j => D (fun x => X x j)
let weak : Prop := ∀ j ∈ J,
  MeasureTheory.MemLp (fun x => X x j) 2 (MeasureTheory.volume.restrict B) ∧
  ∀ p : Fin (K+1),
    MeasureTheory.MemLp (fun x => U j x p) 2 (MeasureTheory.volume.restrict B) ∧
    ∀ H : (Fin (K+1) → ℝ) → ℝ, ContDiff ℝ 1 H →
      (∀ x : (Fin (K+1) → ℝ), ∀ q : Fin (K+1), H (Function.update x q (x q+1)) = H x) →
      (∫ x in B, X x j * D H x p) = -(∫ x in B, U j x p * H x)
let A : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ j ∈ J, ∑ p : Fin (K+1), (U j x p)^2
let H : (Fin (K+1) → ℝ) → ℝ := fun x => ∑ p : Fin (K+1), (∑ j ∈ J, U j x p)^2
(∀ j ∈ J, ContinuousOn (fun x => X x j) B) ∧
(weak → ∀ s : ℝ,
  MeasureTheory.IntegrableOn (fun x => Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => Φ x*Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => A x*Real.exp (s*Φ x)) B ∧
  MeasureTheory.IntegrableOn (fun x => H x*Real.exp (s*Φ x)) B)) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Mesh12.setup.and Mesh12.big_primes).and (Filter.eventually_ge_atTop 1000))
  refine ⟨max N 1000, by omega, ?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c h w W X Φ B D U weak A H
  obtain ⟨⟨hs,hP⟩,hk⟩ := hN K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨ha,hL,⟨V,hV,hDV,hd⟩,hcen⟩ := hs t ht hwin G hG
  obtain ⟨b,hb,hel⟩ := Mesh12.ellipses K hk hP G
  have hsmall : Mesh12.Small (Mesh12.box t l) (Mesh12.Y G K) :=
    Mesh12.ellipse_small hb (Mesh12.ellipse_characteristic b hb) (fun z _ => hel z)
  have hc : ∀ j ∈ J, ContinuousOn (fun x => X x j) B := by
    intro j hj
    obtain ⟨hl,hr⟩ := hcen j hj
    obtain ⟨hB,hw,he⟩ := Mesh12.window ha hL hl hr
    have hX := (Mesh12.Jensen.trace_control hB hDV
      (Mesh12.regular K hk G hG V hV hd) hsmall hw).1
    have eq : (fun x => X x j) = (fun x => Mesh12.Jensen.rate (Mesh12.box t l)
        (Mesh12.w a (c j) L) (Mesh12.Y G K x)) := by
      funext x
      exact congrArg (fun z : ℂ => ‖z‖^2) (he (Mesh12.Y G K x))
    rw [eq]
    exact hX.norm.pow 2
  refine ⟨hc, ?_⟩
  intro hu s
  have hcompact : IsCompact B := isCompact_Icc
  have hΦ : ContinuousOn Φ B := continuousOn_finsetSum (f := fun j x => X x j) J hc
  have hw : ContinuousOn (fun x => Real.exp (s * Φ x)) B :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hΦ)
  have hA : IntegrableOn A B := by
    exact integrable_finsetSum (f := fun j x => ∑ p, (U j x p)^2) J fun j hj =>
      integrable_finsetSum (f := fun p x => (U j x p)^2) Finset.univ fun p _ =>
        ((hu j hj).2 p).1.integrable_sq
  have hH : IntegrableOn H B := by
    exact integrable_finsetSum (f := fun p x => (∑ j ∈ J, U j x p)^2) Finset.univ fun p _ =>
      (memLp_finsetSum (f := fun j x => U j x p) J fun j hj =>
        ((hu j hj).2 p).1).integrable_sq
  exact ⟨hw.integrableOn_compact hcompact, (hΦ.mul hw).integrableOn_compact hcompact,
    hA.mul_continuousOn hw hcompact, hH.mul_continuousOn hw hcompact⟩
