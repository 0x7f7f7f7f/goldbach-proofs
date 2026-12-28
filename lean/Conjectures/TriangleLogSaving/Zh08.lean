import Conjectures.TriangleLogSaving.Zh08.Gather
import Conjectures.TriangleLogSaving.Zh08.Pick
import Conjectures.TriangleLogSaving.Zh08.Osc
import Conjectures.TriangleLogSaving.Zh08.Dir
import Conjectures.TriangleLogSaving.Zh08.Tor
import Conjectures.TriangleLogSaving.Zh08.Joint
import Conjectures.TriangleLogSaving.Zy04

open MeasureTheory

-- Continuity, periodicity and the torus identities are from zhengzangw (Zy04 and Zh02).

theorem Conjectures.TriangleLogSaving.Zh08 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let size := fun k : Fin (K+1) → ℤ => Real.sqrt (∑ p, (k p:ℝ)^2)
let phase := fun (k : Fin (K+1) → ℤ) (x : Fin (K+1) → ℝ) =>
  e (-2*Real.pi*(∑ p, (k p:ℝ)*x p))
let coeff := fun (s : ℝ) (k : Fin (K+1) → ℤ) (j : ℕ) =>
  ∫ x in B, ((Real.exp (s*Φ x/2) * (∑ p, (k p:ℝ)*U j x p) / size k : ℝ) : ℂ) * phase k x
let mass := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ∑ j ∈ J, ‖coeff s k j‖^2
let power := fun (s : ℝ) (k : Fin (K+1) → ℤ) => ‖∑ j ∈ J, coeff s k j‖^2
weak → ∀ s : ℝ, 0 ≤ s → s ≤ 1/Real.log K^2 →
let V := fun (j : ℕ) (x : Fin (K+1) → ℝ) (p : Fin (K+1)) =>
  Real.exp (s*Φ x/2)*U j x p
let inc := fun (p : Fin (K+1)) (u : ℝ) =>
  ∫ x in B, ∑ j ∈ J, ∑ i : Fin (K+1),
    (V j (Function.update x p (x p + u)) i - V j x i)^2
let tail := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < p.val^2)
let cost := ∑ p ∈ tail, ((p.val:ℝ)/2) *
  (∫ u in Set.Icc (0:ℝ) (2/(p.val:ℝ)), inc p u)
∀ E : Finset (Fin (K+1) → ℤ),
  (∀ k ∈ E, ∃ p ∈ tail, (p.val:ℝ) ≤ 2*|(k p:ℝ)|) →
  (∑ k ∈ E, mass s k) ≤ cost ∧
  (∑ k ∈ E, power s k) ≤ ((K-2:ℕ):ℝ)*cost) := by
  obtain ⟨N,hN,h⟩ := Conjectures.TriangleLogSaving.Zy04
  refine ⟨N,hN,?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c hfun w W X Φ B D U weak size phase
    coeff mass power hw s hs _hs' V inc tail cost E hE
  have hcont : ∀ j ∈ J, ContinuousOn (fun x => X x j) B :=
    (h K t hK ht hwin G hg₀ hg).1
  have hcΦ : ContinuousOn Φ B := continuousOn_finsetSum J hcont
  have hcompact : IsCompact B := isCompact_Icc
  obtain ⟨M,hm⟩ := (hcompact.image_of_continuousOn hcΦ).bddAbove
  have hM : ∀ᵐ x ∂(volume.restrict B), Φ x ≤ M := by
    filter_upwards [ae_restrict_mem (show MeasurableSet B from measurableSet_Icc)] with x hx
    exact hm (Set.mem_image_of_mem Φ hx)
  have hΦ : AEStronglyMeasurable Φ (volume.restrict B) :=
    (memLp_finsetSum J (f := fun j x => X x j) (fun j hj => (hw j hj).1)).aestronglyMeasurable
  have per (x : Fin (K+1) → ℝ) (n : Fin (K+1) → ℤ) :
      X (x + fun i => (n i : ℝ)) = X x := by
    have ff : F (x + fun i => (n i : ℝ)) = F x := by
      funext u
      apply Finset.sum_congr rfl
      intro m _
      exact congrArg (fun y : ℂ => y * (m:ℂ)^(-1/2-Complex.I*u))
        (ZH02.periodic (fun p : Fin (K+1) => m.factorization p.val) (fun p => K < p.val^2) x n)
    have yy : Y (x + fun i => (n i : ℝ)) = Y x := by unfold Y; rw [ff]
    unfold X
    rw [yy]
  let f := fun j p x => V j x p
  have hf (j : ℕ) (hj : j ∈ J) (p : Fin (K+1)) : MoveEight.good (f j p) := by
    refine ⟨ZH02.weighted hs hΦ hM ((hw j hj).2 p).1, ?_⟩
    intro x n
    have u : U j (x + fun i => (n i : ℝ)) p = U j x p :=
      ZH02.derivative_period (fun y => X y j) _ (fun y => congrFun (per y n) j) p x
    unfold f V Φ
    rw [u, per]
  have hsT : ∀ p ∈ tail, 0 < p.val :=
    fun _ hp => (Finset.mem_filter.mp hp).2.1.pos
  have hmass : ∑ k ∈ E, mass s k ≤ cost := by
    refine MoveEight.gather J f (coeff s) tail E
      (fun j hj i => MoveEight.joint _ (hf j hj i))
      (fun j hj i p u => (MoveEight.bessel _ (hf j hj i) p u E).1) ?_ ?_
    · exact fun j hj i => MoveEight.pick MoveEight.osc_avg MoveEight.osc_cont (f j i)
        (MoveEight.joint _ (hf j hj i))
        (fun p u Z => (MoveEight.bessel _ (hf j hj i) p u Z).2) tail hsT E hE
    · intro j hj k
      have he (x : Fin (K+1) → ℝ) : Real.exp (s*Φ x/2) * (∑ p, (k p:ℝ)*U j x p)
          = ∑ p, (k p:ℝ)*V j x p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
      unfold coeff
      simp_rw [he]
      exact MoveEight.direct (V j) (hf j hj) k
  refine ⟨hmass, ?_⟩
  have hc : J.card = K - 2 := by unfold J; rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ k ∈ E, ((K-2:ℕ):ℝ) * mass s k := by
      refine Finset.sum_le_sum fun k _ => ?_
      exact hc ▸ MoveEight.power J (coeff s k)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hmass (by positivity)
