import Mathlib
import Conjectures.TriangleLogSaving.Rv03.Summary
import Conjectures.TriangleLogSaving.Rv03.Upper
import Conjectures.TriangleLogSaving.Rv03.Window
import Conjectures.TriangleLogSaving.Rv03.Couple
import Conjectures.TriangleLogSaving.Rv03.Field
import Conjectures.TriangleLogSaving.Rv03.Tail

open TriangleRv03

theorem Conjectures.TriangleLogSaving.Rv03 : (open MeasureTheory in
open scoped Classical in
let IsLogGamma (G : ℂ → ℂ) : Prop :=
  G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) ∧
  ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w

let th (G : ℂ → ℂ) : ℂ → ℂ :=
  fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2

let Rr (K : ℕ) : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀

∃ G : ℂ → ℂ, IsLogGamma G ∧
∀ Q : ℕ, 2 ≤ Q → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p ∧ p ≤ Q) →
∀ (K : ℕ) (t L : ℝ), N ≤ K → Q^2 ≤ K →
let ell := 2 * Real.sqrt t
2 * Real.pi * (K:ℝ)^2 ≤ t →
t + ell < 2 * Real.pi * ((K:ℝ)+1)^2 →
let h := Real.log (t / (2 * Real.pi)) / 2
let u := L - 2*h
Real.log (2 * Real.pi) - 3/10 ≤ u →
(∀ m : ℕ, 2 ≤ m →
  u ∉ Set.Icc (2*((m:ℝ)-1)*h - 2*(m:ℝ)*Real.log 16)
    (2*((m:ℝ)-1)*h + (m:ℝ)/2)) →
let X := Fin (K+1) → ℝ
let μ : Measure X := volume.restrict (Set.Icc (0:X) (fun _ => 1))
let v := fun n p : ℕ => n.factorization p
let angle := fun (q : ℕ) (x : X) (n : ℕ) =>
  let P := (Finset.range (q+1)).filter Nat.Prime
  let r := n / (∏ p ∈ P, p ^ v n p)
  let b := fun j : ℕ => x (Fin.ofNat (K+1) j)
  2 * Real.pi * ((∑ p ∈ P, (v n p : ℝ) * b p) +
    if r = 1 then 0 else b r)
let twist := fun (d : ℕ → ℕ → ℝ) (n : ℕ) =>
  ∑ p ∈ S, if v n p ≥ 2 then d p (v n p) else 0
let F := fun (a : ℕ → ℝ) (z : ℂ) => Rr K z +
  ∑ n ∈ Finset.Icc 1 K,
    2 * Complex.cos (th G z + (a n : ℂ) - z * (Real.log n : ℂ)) /
      (Real.sqrt n : ℂ)
let roots := fun a => {z : ℂ | t < z.re ∧ z.re < t + ell ∧
  |L * z.im| ≤ 2 ∧ F a z = 0}
let cut := fun y : ℝ => if |y| ≤ 1 then (1:ℝ) else
  if |y| < 2 then Real.cos (Real.pi * (|y|-1)/2)^2 else 0
let w := fun (j : ℕ) (z : ℂ) =>
  let lam := ell / K
  let s := (z.re - (t + ((j:ℝ)+1/2)*lam)) / lam
  let b := if |s| < 1 then Real.cos (Real.pi*s/2)^2 else 0
  ((b * cut (L*z.im) : ℝ) : ℂ) * Complex.exp (Complex.I * L * z)
let off := fun a =>
  ∑ j ∈ Finset.range K,
    let m := fun z => analyticOrderNatAt (F a) z
    let W := ∑ᶠ z ∈ roots a, (m z : ℂ) * w j z
    let D := ∑ᶠ z ∈ roots a, (m z : ℝ) * ‖w j z‖^2
    ‖W‖^2 - D
let n₀ := ell * h / Real.pi
let obs := fun q d (x : X) => off (angle q x + twist d)
let avg := fun q d => ∫ x, obs q d x ∂μ
(∀ a : ℕ → ℝ, (roots a).Finite ∧
  ∀ z ∈ roots a, AnalyticAt ℂ (F a) z ∧ 0 < analyticOrderNatAt (F a) z) ∧
∀ d,
 let D := fun q : ℕ => avg q d - avg q 0
 let b := Nat.sqrt K
 (∀ q ∈ Finset.Icc Q b, Integrable (obs q d) μ ∧ Integrable (obs q 0) μ) ∧
 let primes := (Finset.Ioc Q b).filter fun p => Nat.Prime p ∧ K < p^3
 let middle := fun (p : ℕ) (u : ℕ → ℕ → ℝ) (x : X) =>
   off ((fun n => if v n p = 2 then angle (p-1) x n else angle p x n) + twist u)
 let H := fun p => (∫ x, middle p d x ∂μ) - ∫ x, middle p 0 x ∂μ
 (∀ p ∈ primes, Integrable (middle p d) μ ∧ Integrable (middle p 0) μ) ∧
 (∑ p ∈ primes, |D p - H p|) ≤ ε*n₀) := by
  intro IsLogGamma th Rr
  obtain ⟨G,hG⟩ := Rsv.existG
  obtain ⟨A,hA,hFrame⟩ := start
  obtain ⟨B,hB,hWin⟩ := window_law
  obtain ⟨C,hC,N₀,hInv⟩ := upper_inverse
  obtain ⟨J,hJ,hEnergy⟩ := corner_energy
  refine ⟨G,hG,?_⟩
  intro Q _ ε hε
  have hRate : 0 ≤ 2 * totalRate A B C J :=
    mul_nonneg (by norm_num) (totalRate_nn hA hC hJ)
  obtain ⟨N₁,hTail⟩ := tail _ ε hRate hε
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N₂,hLarge⟩ := Filter.eventually_atTop.mp (htend.eventually (Filter.eventually_ge_atTop 100))
  refine ⟨max (max N₀ N₁) (max N₂ 1000),?_⟩
  intro S _ K t L hk _ ell hlo hhi h u hu ha X μ v angle twist F roots cut w off n₀ obs avg
  have hk' : 1000 ≤ K := by omega
  have hlog : 100 ≤ Real.log K := hLarge K (by omega)
  obtain ⟨hh,hh',hf⟩ := hFrame G hG K t L hk' hlog hlo hhi hu
  have hl : 100 ≤ L := by linarith [hf.freq]
  have q : Package K t ell L (Rsv.th G) (Osc.remTerm K) A B C J := by
    refine ⟨hf,cap_L hlog hh hh' ha,hB,hC,hJ,
      fun _ hj => area hk' hf.left hf.right hl hf.freq hj,
      fun j hj => hWin K t ell L j hk' hf.left hf.right hl hj,replace_mp K,?_,?_⟩
    · intro y τ φ z hy hy'
      obtain ⟨hi,hb⟩ := hInv K (by omega) y τ φ z hy hy'
      exact ⟨hi,hb⟩
    · intro p hp d ψ z hz
      exact hEnergy hp d ψ z hz
  have hb := hTail K ell h (by omega) hf.len hh (upperSet K Q) (by
    intro p hp
    exact ⟨(mem_upper hk' hp).low,(mem_upper hk' hp).high⟩)
  refine ⟨q.regular,?_⟩
  intro d
  exact q.conclusion Q (twist d) (twist 0) (ε*n₀)
    (fun _ hq => valid_usual hk' hq)
    (fun p hp f => ⟨hp,valid_usual hk' hp.low f,valid_mid hp f,valid_corner hp f,
      corner_rect hp f,corner_mean hp f⟩) hb
