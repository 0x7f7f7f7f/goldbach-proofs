import Mathlib
import Conjectures.TriangleLogSaving.Zy02

open MeasureTheory Filter Finset Dyadic
open scoped Topology

namespace ZYTotal

variable {α : Type} [MeasurableSpace α] {μ : Measure α}

lemma gram (J : Finset ℕ) (v : ℕ → α → ℝ) (hv : ∀ i ∈ J, MemLp (v i) 2 μ) :
    (∑ i ∈ J, ∑ j ∈ J, ∫ x, v i x * v j x ∂μ) = ∫ x, (∑ i ∈ J, v i x)^2 ∂μ := by
  have h (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
      Integrable (fun x => v i x * v j x) μ := (hv i hi).integrable_mul (hv j hj)
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum J (fun i hi => integrable_finsetSum J (h i hi))]
  exact sum_congr rfl fun i hi => (integral_finsetSum J (h i hi)).symm

lemma cross (v w : α → ℝ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    |2*(∫ x, v x * w x ∂μ)| ≤ (∫ x, v x * v x ∂μ) + (∫ x, w x * w x ∂μ) := by
  have hvv : Integrable (fun x => v x * v x) μ := hv.integrable_mul hv
  have hww : Integrable (fun x => w x * w x) μ := hw.integrable_mul hw
  have hvw : Integrable (fun x => v x * w x) μ := hv.integrable_mul hw
  rw [← integral_const_mul, ← integral_add hvv hww]
  have h := hvw.const_mul (2:ℝ)
  have hs := hvv.add hww
  refine le_trans (abs_integral_le_integral_abs) (integral_mono h.abs hs ?_)
  intro x
  change |2 * (v x * w x)| ≤ v x * v x + w x * w x
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v x + w x)], by nlinarith [sq_nonneg (v x - w x)]⟩

variable {d : ℕ} {J : Finset ℕ} {f : ℕ → Rn d → ℝ} {u : ℕ → Rn d → Fin d → ℝ}

noncomputable def total (J : Finset ℕ) (f : ℕ → Rn d → ℝ) (R : ℕ) :=
  ∑ i ∈ J, ∑ j ∈ J, cut f i j R

lemma totalLim (hw : ∀ j ∈ J, ∀ p, Weak p (f j) (fun x => u j x p)) :
    Tendsto (total J f) atTop (𝓝 (∫ x in B d, ∑ p : Fin d, (∑ j ∈ J, u j x p)^2)) := by
  have ha (p : Fin d) (i : ℕ) (hi : i ∈ J) : MemLp (fun x => u i x p) 2
      (volume.restrict (B d)) := (hw i hi p).2.2.1
  have hs (p : Fin d) (_ : p ∈ univ) :
      Integrable (fun x => (∑ j ∈ J, u j x p)^2) (volume.restrict (B d)) :=
    (memLp_finsetSum J (ha p)).integrable_sq
  have e : (∫ x in B d, ∑ p : Fin d, (∑ j ∈ J, u j x p)^2) =
      ∑ i ∈ J, ∑ j ∈ J, ∫ x in B d, ∑ p, u i x p * u j x p := by
    rw [integral_finsetSum _ hs]
    simp_rw [← gram J _ (ha _)]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j hj => (integral_finsetSum _ (fun p _ =>
      (ha p i hi).integrable_mul (ha p j hj))).symm
  rw [e]
  exact tendsto_finsetSum _ fun i hi => tendsto_finsetSum _ fun j hj =>
    (pairSum (hw i hi) (hw j hj)).tendsto_sum_nat

end ZYTotal
open MeasureTheory Dyadic
namespace ZYMem

lemma dmem {d : ℕ} {f u : Rn d → ℝ} {p : Fin d} (hf : Weak p f u) (r : ℕ) :
    MemLp (Δ f p r) 2 (volume.restrict (B d)) := by
  rw [← (rep_mp (d := d)).map_eq, rep_embed.memLp_map_measure_iff]
  have eq : (Δ f p r) ∘ rep = fun t => RCLike.re (diff (liftF f) p r t) := by
    funext t
    rw [diff_rep hf.1]
    rfl
  rw [eq]
  exact (diff_mem (lift_mem hf.2.1) p r).re

end ZYMem
namespace ZYGraph
open Finset

private theorem edge (i j : ℕ) (Q : ℕ → ℕ → ℝ) (sym : Q i j = Q j i)
    (ht : |2 * Q i j| ≤ Q i i + Q j j) :
    let f := if i+1 < j then Q i j else 0
    let g := if j+1 < i then Q j i else 0
    let u := if i+1 = j ∨ j+1 = i then Q i i else 0
    let v := if j+1 = i ∨ i+1 = j then Q j j else 0
    let d := if i = j then Q i i else 0
    |2*(Q i j - f - g - d)| ≤ u + v := by
  intro f g u v d
  by_cases he : i = j
  · simp [f,g,u,v,d,he]
  by_cases far : i+1 < j
  · simp [f,g,u,v,d,far,he,show ¬ j+1 < i by omega,
      show i+1 ≠ j by omega,show j+1 ≠ i by omega]
  by_cases back : j+1 < i
  · simp [f,g,u,v,d,far,he,back,sym,show i+1 ≠ j by omega,show j+1 ≠ i by omega]
  have near : i+1 = j ∨ j+1 = i := by omega
  simpa only [f,g,u,v,d,ite_eq_right far,ite_eq_right back,ite_eq_right he,
    ite_eq_left near,ite_eq_left near.symm,sub_zero] using ht

theorem bounds (J : Finset ℕ) (Q : ℕ → ℕ → ℝ)
    (hs : ∀ i ∈ J, ∀ j ∈ J, Q i j = Q j i)
    (hn : ∀ i ∈ J, 0 ≤ Q i i)
    (h : ∀ i ∈ J, ∀ j ∈ J, |2 * Q i j| ≤ Q i i + Q j j) :
    |(∑ i ∈ J, ∑ j ∈ J, Q i j) - (∑ i ∈ J, Q i i) -
      2 * (∑ i ∈ J, ∑ j ∈ J.filter (fun j => i+1 < j), Q i j)| ≤ 2 * (∑ i ∈ J, Q i i) := by
  let I := J
  let E := ∑ i ∈ I, Q i i
  let F := ∑ i ∈ I, ∑ j ∈ I.filter (fun j => i+1 < j), Q i j
  let R := Q
  let A := fun i j => if i+1 = j ∨ j+1 = i then Q i i else 0
  let D := fun i j => if i = j then Q i i else 0
  let P := fun i j => if i+1 < j then R i j else 0
  have diagonal : (∑ i ∈ I, ∑ j ∈ I, D i j) = E := by
    apply sum_congr rfl
    intro i hi
    simp [D,hi]
  have pos : (∑ i ∈ I, ∑ j ∈ I, P i j) = F := by
    simp only [F,sum_filter,P,R]
  have rev : (∑ i ∈ I, ∑ j ∈ I, P j i) = F := by rw [sum_comm];exact pos
  have bound : (∑ i ∈ I, ∑ j ∈ I, A i j) ≤ 2 * E := by
    unfold E
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    let B := I.filter fun j => i+1 = j ∨ j+1 = i
    have c : B.card ≤ 2 := by
      have sub : B ⊆ {i+1,i-1} := by
        intro j hj
        have := (mem_filter.mp hj).2
        simp only [mem_insert,mem_singleton]
        omega
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    unfold A
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (hn i hi)
  have bound' : (∑ i ∈ I, ∑ j ∈ I, A j i) ≤ 2 * E := by rw [sum_comm];exact bound
  have h : |∑ i ∈ I, ∑ j ∈ I, 2*(R i j - P i j - P j i - D i j)| ≤
      ∑ i ∈ I, ∑ j ∈ I, (A i j + A j i) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i hi
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    exact edge i j Q (hs i hi j hj) (h i hi j hj)
  simp only [←Finset.mul_sum,sum_sub_distrib,sum_add_distrib,pos,rev,
    diagonal,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  change |(∑ i ∈ I, ∑ j ∈ I, R i j) - E - 2*F| ≤ 2*E
  rw [sub_right_comm,show 2*F = F+F by ring,←sub_sub]
  linarith

end ZYGraph
namespace ZYTotal
variable {d : ℕ} {J : Finset ℕ} {f : ℕ → Rn d → ℝ} {u : ℕ → Rn d → Fin d → ℝ}

lemma totalMono (hw : ∀ j ∈ J, ∀ p, Weak p (f j) (fun x => u j x p)) :
    Monotone (total J f) := by
  have hp (r : ℕ) : 0 ≤ ∑ i ∈ J, ∑ j ∈ J, pairTerm f i j r := by
    unfold pairTerm
    simp only [← mul_sum]
    apply mul_nonneg (by positivity)
    have he : (∑ i ∈ J, ∑ j ∈ J, ∑ p : Fin d,
        ∫ x in B d, Δ (f i) p r x * Δ (f j) p r x) =
        ∑ p : Fin d, ∑ i ∈ J, ∑ j ∈ J,
        ∫ x in B d, Δ (f i) p r x * Δ (f j) p r x := by
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [he]
    refine sum_nonneg fun p _ => ?_
    rw [gram J (fun i => Δ (f i) p r) (fun j hj => ZYMem.dmem (hw j hj p) r)]
    exact integral_nonneg (fun x => sq_nonneg _)
  have he (R : ℕ) : total J f R = ∑ r ∈ range R, ∑ i ∈ J, ∑ j ∈ J, pairTerm f i j r := by
    unfold total cut
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  intro R M h
  rw [he, he]
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun r _ _ => hp r

lemma cutCross (hw : ∀ j ∈ J, ∀ p, Weak p (f j) (fun x => u j x p))
    (R : ℕ) (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) :
    |2 * cut f i j R| ≤ cut f i i R + cut f j j R := by
  unfold cut
  rw [mul_sum, ← sum_add_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun r _ => ?_)
  unfold pairTerm
  rw [mul_left_comm, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^r)]
  rw [← mul_add ((4:ℝ)^r)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum, ← sum_add_distrib]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun p _ =>
    cross _ _ (ZYMem.dmem (hw i hi p) r) (ZYMem.dmem (hw j hj p) r))

lemma gap (hw : ∀ j ∈ J, ∀ p, Weak p (f j) (fun x => u j x p)) (R : ℕ) :
    |total J f R - diagCut J f R - 2 * (∑ i ∈ J, ∑ j ∈ J.filter (fun j => i+1 < j), cut f i j R)| ≤
    2 * diagCut J f R := by
  refine ZYGraph.bounds J (fun i j => cut f i j R) ?_ ?_ (cutCross hw R)
  · intro i _ j _
    unfold cut pairTerm
    simp only [mul_comm (Δ (f i) _ _ _)]
  · exact fun i _ => sum_nonneg fun r _ => diagPos f i r
end ZYTotal
namespace ZYTotal
lemma transfer (b e F : ℕ → ℝ) (H A C : ℝ) (hc : 0 ≤ C)
    (hb : Tendsto b atTop (𝓝 H)) (he : Tendsto e atTop (𝓝 A))
    (mb : Monotone b) (me : Monotone e)
    (_ha : 0 ≤ A)
    (hg : ∀ R, |b R - e R - 2 * F R| ≤ 2 * e R) :
    (H ≤ C*A → ∀ R, ∃ M, R ≤ M ∧ F R ≤ (C+1)*e M) ∧
    ((∀ R, ∃ M, R ≤ M ∧ F R ≤ C*e M) → H ≤ (3+2*C)*A) := by
  have ble (R : ℕ) : b R ≤ H := ge_of_tendsto hb (eventually_atTop.2 ⟨R, fun _ h => mb h⟩)
  have ele (R : ℕ) : e R ≤ A := ge_of_tendsto he (eventually_atTop.2 ⟨R, fun _ h => me h⟩)
  constructor
  · intro h R
    have ht : 2*F R ≤ (C+1)*A := by linarith [(abs_le.mp (hg R)).1, ble R, ele R]
    by_cases hf : F R ≤ 0
    · refine ⟨R, le_rfl, le_trans hf (mul_nonneg (by positivity) ?_)⟩
      linarith [(abs_nonneg _).trans (hg R)]
    have lt : F R < (C+1)*A := by linarith
    obtain ⟨M, hM, hl⟩ := ((eventually_ge_atTop R).and (((he.const_mul (C+1))).eventually (lt_mem_nhds lt))).exists
    exact ⟨M, hM, hl.le⟩
  · intro h
    apply le_of_tendsto hb
    apply Eventually.of_forall
    intro R
    obtain ⟨M, _, hM⟩ := h R
    linarith [(abs_le.mp (hg R)).2, ele R, mul_le_mul_of_nonneg_left (ele M) hc]
end ZYTotal

-- Dyadic energy and periodicity arguments adapted from verified Zy02.

theorem Conjectures.TriangleLogSaving.Zy03 : (∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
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
let τ := fun (p : Fin (K+1)) (a : ℝ) (x : Fin (K+1) → ℝ) => Function.update x p (x p+a)
let Δ := fun (f : (Fin (K+1) → ℝ) → ℝ) (p : Fin (K+1)) (r : ℕ) (x : Fin (K+1) → ℝ) =>
  let u := 1/(2:ℝ)^(r+1)
  f (τ p (2*u) x) - 2*f (τ p u x) + f x
let Q := fun (R j k : ℕ) =>
  ∑ r ∈ Finset.range R, (4:ℝ)^r * ∑ p : Fin (K+1),
    ∫ x in B, Δ (fun y => X y j) p r x * Δ (fun y => X y k) p r x
let E := fun R => ∑ j ∈ J, Q R j j
let Ffar := fun R => ∑ j ∈ J, ∑ k ∈ J.filter (fun k => j+1 < k), Q R j k
let Z := fun c : ℝ => (∫ x in B, H x) ≤ c*(∫ x in B, A x)
let T := fun c : ℝ => ∀ R : ℕ, ∃ M : ℕ, R ≤ M ∧ Ffar R ≤ c*E M
weak → ∀ C : ℝ, 0 ≤ C →
  (Z C → T (C+1)) ∧ (T C → Z (3+2*C))) := by
  refine ⟨100, le_rfl, ?_⟩
  intro K t _ _ l _ G _ _ θ v a R e F Y g L J c h w W X B D U weak A H τ Δ Q E Ffar Z T hw C hc
  have hF (x : Fin (K+1) → ℝ) (q : Fin (K+1)) :
      F (Function.update x q (x q+1)) = F x := by
    funext z
    apply sum_congr rfl
    intro n _
    exact congrArg (fun b : ℂ => b * (n:ℂ)^(-1/2-Complex.I*z)) (Dyadic.primePhase K n x q)
  have hX (j : ℕ) : Dyadic.per (fun x => X x j) := by
    intro x q
    have he : Y (Function.update x q (x q+1)) = Y x := by
      funext z
      dsimp only [Y]
      rw [hF]
    change ‖W (Y (Function.update x q (x q+1))) j‖^2 = ‖W (Y x) j‖^2
    rw [he]
  have hall : ∀ j ∈ J, ∀ p, Dyadic.Weak p (fun x => X x j) (fun x => U j x p) :=
    fun j hj p => ⟨hX j, (hw j hj).1, (hw j hj).2 p⟩
  let f := fun j x => X x j
  have hh : ∀ j ∈ J, ∀ p, Dyadic.Weak p (f j) (fun x => U j x p) := hall
  have ha : 0 ≤ ∫ x in B, A x :=
    integral_nonneg (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  exact ZYTotal.transfer (ZYTotal.total J f) E Ffar _ _ C hc
    (ZYTotal.totalLim (f := f) (u := U) hh) (Dyadic.diagLim (f := f) (u := U) hh)
    (ZYTotal.totalMono (f := f) (u := U) hh) (Dyadic.diagMono J f) ha
    (ZYTotal.gap (f := f) (u := U) hh)
