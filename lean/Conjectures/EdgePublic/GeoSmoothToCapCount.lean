import Conjectures.EdgePublic.GeoSmoothToCapCount.Doubling

/-!
Spherical cap discrepancy for optimal Riesz configurations.
The local energy estimates below are our own potential range argument
specialized to the scales needed here. The normalization and radial
measure are taken from the verified SphereMeasure module of
GeoLogarithmicCriticalCount. The problem and geometric motivation
come from the EDGE Public C1 paper.

We compare normalized radial averages on successive dyadic scales.
Commutativity reduces their difference on a cap to two boundary
integrals, both supported up to a decaying radial weight. Summing
the resulting bounds gives the three regimes, with a logarithm at
the critical exponent. The proof includes both boundary conventions.
-/
open CapSmooth CapScale GeoLogCrit

theorem Conjectures.EdgePublic.GeoSmoothToCapCount : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → ∀ s : ℝ, -2 < s → s < (d:ℝ) →
let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y

let A := fun r : ℝ => ∫ t in (0:ℝ)..r, t^(d-1)*(1-t^2/4)^(((d:ℝ)-2)/2)
let cnt := fun (N : ℕ) (x : Fin N → X) z r (closed : Bool) =>
 ((Finset.univ.filter (fun i => if closed then chord z (x i) ≤ r else chord z (x i) < r)).card:ℝ)
let expected := fun (N : ℕ) (r : ℝ) => (N:ℝ)*A r/A 2
∃ C : ℝ, 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →

∀ (z : X) (r : ℝ) (closed : Bool), sphere z → 0 ≤ r → r ≤ Real.sqrt 2 →
let t := r/h N
let error := |cnt N x z r closed-expected N r|

error ≤ C*(if s < (d:ℝ)-1 then (1+t)^(d-1)
 else if s = (d:ℝ)-1 then (1+t)^(d-1)*Real.log (2+t) else (1+t)^s))) := by
  classical
  intro d hd s hl hp X sphere chord kernel h admissible cost best A cnt expected
  obtain ⟨C,hC,hh⟩ := finalRaw hd hl hp
  refine ⟨C,hC,?_⟩
  intro N hn x hx
  let lift (z : X) (hz : sphere z) : S d :=
    ⟨toE z,mem_sphere_zero_iff_norm.mpr ((norm_toE_eq_one_iff z).mpr hz)⟩
  let y : Fin N → S d := fun i => lift (x i) (hx.1.1 i)
  have he (v : Fin N → S d) : energy s v = cost N (fun i => coordinates (v i)) := by
    unfold energy cost
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [pair,coords_dist]
    rfl
  have ho : Opt s y := by
    constructor
    · intro hs i j hij
      exact hx.1.2 hs (show x i = x j from congrArg coordinates hij)
    intro v hv
    rw [he,he]
    apply hx.2
    exact ⟨fun i => coords_unit (v i),fun hs => coords_inj.comp (hv hs)⟩
  intro z r cl hz hr hr'
  have hr2 : r ≤ 2 := hr'.trans (Real.sqrt_le_iff.mpr (by norm_num))
  have ht := hh N hn y ho (lift z hz) r cl hr hr2
  have hcnt : (∑ i, flag (lift z hz) r cl (y i)) = cnt N x z r cl := by
    unfold cnt
    let P := fun i => if cl then chord z (x i) ≤ r else chord z (x i) < r
    have heq : ((Finset.univ.filter P).card:ℝ) =
        ∑ i ∈ Finset.univ.filter P, (1:ℝ) := by simp
    change _ = ((Finset.univ.filter P).card:ℝ)
    rw [heq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have ha : y i ∈ region (lift z hz) r cl ↔ P i := by
      change (if cl then dist (y i) (lift z hz) ≤ r else dist (y i) (lift z hz) < r) ↔ _
      rw [dist_comm (y i),coords_dist]
      rfl
    by_cases hP : P i
    · rw [flag,Set.indicator_of_mem (ha.mpr hP),ite_eq_left hP]
    rw [flag,Set.indicator_of_notMem (mt ha.mp hP),ite_eq_right hP]
  rw [raw,hcnt,flagMean hd hr hr2,← mul_div_assoc] at ht
  exact ht
