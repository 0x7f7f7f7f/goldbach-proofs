import Conjectures.TriangleLogSaving.Zi03.Decomp
import Conjectures.TriangleLogSaving.Zi03.Primes
import Conjectures.TriangleLogSaving.Zi03.Product
import Conjectures.TriangleLogSaving.Zi03.Estimate
import Conjectures.TriangleLogSaving.Zi03.Small
import Conjectures.TriangleLogSaving.Zi03.Phase

theorem Conjectures.TriangleLogSaving.Zi03 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
∀ P : Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
  ∀ (x : Fin (K+1) → ℝ) (z : ℂ) (u r : ℝ), 0 < r →
    let R := fun y : Fin (K+1) → ℝ => (Y (fun p => if p ∈ P then y p else x p) z).re
    MeasureTheory.IntegrableOn (fun y => if |R y-u| ≤ r then (1:ℝ) else 0) B ∧
    (∫ y in B, if |R y-u| ≤ r then (1:ℝ) else 0) ≤ C*r*Real.sqrt (Real.log K)) := by
  -- The prime decomposition, phase and counting arguments use yiffyi's SM12
  -- (58668f9cd6), in particular EllipseBody, BigPrimes, Oscillation and Update.
  obtain ⟨a,ha,N,hN,hpr⟩ := AntiThree.primes
  obtain ⟨c,hc,hd⟩ := AntiThree.damping
  obtain ⟨C,hC,hs⟩ := AntiThree.small
  let D := Real.sqrt (12/(a*c))
  have hD : 0 < D := by unfold D; positivity
  refine ⟨C*D, by positivity, N, hN, ?_⟩
  intro K _t hK _ht _l _hw G _h0 _hG _θ _v _a _R _e _F Y _B top P hp hcard x z u r hr R
  obtain ⟨hm, hmass⟩ := hpr K hK P hp hcard
  have hk : 100 ≤ K := hN.trans hK
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hl : 0 < Real.log (K:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  obtain ⟨b,A,φ,hA,he⟩ := AntiThree.decomp K hk P
    (fun _ h => (Finset.mem_filter.mp (hp h)).2) G x z
  have hR : R = fun y => b + ∑ p ∈ P, A p * Real.cos (2*Real.pi*y p + φ p) :=
    funext he
  have hcont : Continuous R := by
    rw [hR]
    exact continuous_const.add (continuous_finsetSum P fun p _ => by fun_prop)
  rw [show C*D*r*Real.sqrt (Real.log (K:ℝ)) =
      C*r*(D*Real.sqrt (Real.log (K:ℝ))) by ring]
  refine hs (K+1) R (D*Real.sqrt (Real.log (K:ℝ))) hcont (by positivity) ?_ u r hr
  intro t
  rw [hR, AntiThree.factor]
  apply AntiThree.estimate P _ (K:ℝ) _ a c t hK' hl ha hc hm hmass (fun i => norm_nonneg _)
  intro i hi
  have ht : 1+c*t^2/(K:ℝ) ≤ 1+c*(t*A i)^2 := by
    rw [mul_pow]
    exact add_le_add_right ((div_le_iff₀ hK').mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left (hA i hi)
        (show 0 ≤ c*t^2 by positivity)])) _
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans (hd _ _)
