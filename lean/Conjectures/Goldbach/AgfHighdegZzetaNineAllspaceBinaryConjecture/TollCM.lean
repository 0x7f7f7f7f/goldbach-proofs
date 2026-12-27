import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.EdgeCore

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from EndpointLoss and MarkedBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! The lifted cost for three invertible labels. Centering over the residue
characters does not change either the rating or the observed cost. -/
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Extreme
open Fejer Edge Supply Orders

variable {M E T N : ℕ} [NeZero E] [NeZero N] {z : Triple} {t η τ a δ u r B d : ℝ}

open Beam
abbrev Ticket (E : ℕ) [NeZero E] := Fin 3 → Orders.Label E

def toll (t η δ : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (j : Ticket E) (ξ : Freq N) :=
  if δ^2/4 ≤ Beam.score t η z E T ξ then tripleCost t η z E T j ξ else 0

omit [NeZero N] in
lemma toll_range (j : Ticket E) (ξ : Freq N) :
    toll t η δ z E T j ξ ∈ Set.Icc (0:ℝ) 1 := by
  unfold toll
  split
  · exact triple_range _ _ _ _ _ _
  exact ⟨le_rfl,zero_le_one⟩

def Near (t η τ : ℝ) (z : Triple) (E T : ℕ) [NeZero E] (j : Ticket E) (ξ : Freq N) :=
  ∀ i, 1-τ^2 ≤ ‖value t η (orient z i) E T ξ (j i)‖ ∧
    1/2 ≤ Cell.rms (value t η (orient z i) E T ξ)

omit [NeZero N] in
lemma near_cost (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (j : Ticket E) (ξ : Freq N)
    (hn : Near t η τ z E T j ξ) : 1-τ^2 ≤ toll t η δ z E T j ξ := by
  have hv (i : Fin 3) : δ^2/4 ≤ Cell.rms (value t η (orient z i) E T ξ)^2/4 := by
    have hh := hδ'.trans (hn i).2
    gcongr
  have hg : δ^2/4 ≤ Beam.score t η z E T ξ := by
    unfold Beam.score mean
    linarith only [hv 0,hv 1,hv 2]
  rw [toll,ite_eq_left hg]
  exact (mean_bounds (a:=1-τ^2) (b:=1) (fun i =>
    show singleCost (j i) (value t η (orient z i) E T ξ) ∈ Set.Icc (1-τ^2) 1 from
      ⟨le_min (sub_le_self _ (sq_nonneg _)) ((hn i).1.trans (le_max_right _ _)),
        min_le_left _ _⟩)).1

lemma three_shortfall {x : Fin 3 → ℝ} (hx : ∀ i, x i ≤ 1) {c : ℝ} (i : Fin 3)
    (hi : x i ≤ 1-3*c) : mean x ≤ 1-c := by
  unfold mean
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at hi <;>
    linarith only [hi,hx 0,hx 1,hx 2]

lemma gate_lower {x : Fin 3 → ℝ} {y : Fin 3 → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, min 1 (x i/2) ≤ y i) (_hd : 0 < δ) (hd' : δ ≤ 1/2)
    (h : δ^2/4 ≤ mean (fun i => x i^2/4)) : δ/6 ≤ mean y := by
  by_contra! hh
  unfold mean at *
  have hl (i : Fin 3) : y i < δ/2 := by
    fin_cases i <;> simp only [Fin.zero_eta,Fin.reduceFinMk] <;>
      linarith only [hh,hy 0,hy 1,hy 2]
  have hm (i : Fin 3) : x i^2 < δ^2 := by
    have ho := (hxy i).trans_lt (hl i)
    have he : x i < δ := by
      by_contra! hn
      exact ho.not_ge (le_min (by linarith only [hd']) (by linarith only [hn]))
    exact pow_lt_pow_left₀ he (hx i) (by decide)
  linarith only [h,hm 0,hm 1,hm 2]

lemma lift_gap {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    lift x ≤ (1+x)/2 := by
  have hx' : (1-x)^2 ≤ 1-x := by nlinarith only [hx.1,hx.2]
  rw [lift]
  linarith only [mul_le_mul_of_nonneg_right hx.2 (sq_nonneg (1-x)),hx',hx.2]

def Balanced (t η τ : ℝ) (E T : ℕ) [NeZero E] : Prop :=
  ∀ j : Orders.Label E, |Cell.ratio (poolLabel (labelMap E)) (pool3 t η T) j-1| < τ

namespace Balanced

variable (h : Balanced t η τ E T)
include h

lemma adjust (ξ : Freq N) (j : Orders.Label E) :
    ‖value t η z E T ξ j‖ ≤
      ‖Cell.coeff z (poolLabel (labelMap E)) (pool3 t η T) ξ j‖ + τ := by
  let q := poolLabel (labelMap E)
  let U := pool3 t η T
  have hb : |Cell.ratio q U j| ≤ 1+τ := by
    rcases abs_lt.mp (h j) with ⟨hl,hu⟩
    exact abs_le.mpr ⟨by unfold q U; linarith only [hl],by unfold q U; linarith only [hu]⟩
  have ht : 0 ≤ τ := (abs_nonneg _).trans (h j).le
  rw [value,Cell.adjusted,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hn := Cell.coeff_bound z q U ξ j
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans (by
    change (1+τ) * ‖Cell.coeff z q U ξ j‖ ≤ ‖Cell.coeff z q U ξ j‖ + τ
    linarith only [mul_le_mul_of_nonneg_left hn ht])

lemma energy (hτ : 0 < τ) (ξ : Freq N) :
    Cell.rms (value t η z E T ξ) ≤ 1+τ := by
  have hb : (𝔼 j, ‖value t η z E T ξ j‖^2) ≤ (1+τ)^2 := by
    refine expect_le univ_nonempty fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ _
    exact (h.adjust ξ j).trans (add_le_add_left (Cell.coeff_bound _ _ _ _ _) _)
  exact Real.sqrt_le_iff.mpr ⟨by positivity,hb⟩


lemma probe_low (ht : Tiny a τ) (hη : 0 < η) (j : Ticket E) (ξ : Freq N) (i : Fin 3)
    (hn : ‖value t η (orient z i) E T ξ (j i)‖ ≤ 1-6*τ) :
    probe t η z E T j ξ ≤ 1-τ := by
  let x := fun k => singleCost (j k) (value t η (orient z k) E T ξ)
  have hx : ∀ k, x k ∈ Set.Icc (0:ℝ) 1 := fun _ => single_range _ _
  have hy : x i ≤ 1-3*(2*τ) :=
    (min_le_right _ _).trans (max_le (by
      change Cell.rms (value t η (orient z i) E T ξ) / 2 ≤ _
      have hu := h.energy (z:=orient z i) ht.pos ξ
      linarith only [hu,ht.small]) (by linarith only [hn]))
  have hm := three_shortfall (fun k => (hx k).2) i hy
  exact (mul_le_of_le_one_left (lift_nonneg (mean_bounds hx).1)
    (by linarith only [hη] : 1-5*η ≤ 1)).trans
    ((lift_gap (mean_bounds hx)).trans (by linarith only [hm]))

end Balanced

variable [Fintype (Residue.Ring M)] {hd : M ∣ N}

lemma cost_turn (hd : M ∣ N) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Orders.Label E) (ξ : Freq N) (ψ : AddChar (Residue.Ring M) ℂ) :
    let f := value t η z E T
    let ξ' := Twist.turn (Residue.project hd) ξ ψ
    Cell.rms (f ξ') = Cell.rms (f ξ) ∧ Budget.single j (f ξ') = Budget.single j (f ξ) := by
  have hu (v) (hv : v ∈ pool3 t η T) :
      Residue.project hd (reduce N (prod v z)) =
        Covers.displace he hm z (poolLabel (labelMap E) v) :=
    (Residue.project_reduce hd _).trans (step_label he hm z hv)
  have hr := Cell.rms_turn (Residue.project hd) z _ _ _ hu ξ ψ
  refine ⟨hr,?_⟩
  dsimp only [value,Budget.single]
  unfold Cell.rms at hr
  unfold Cubic81.Cell.rms
  rw [hr]
  simp only [Cell.adjusted,Cell.coeff_turn _ _ _ _ _ hu,norm_mul,AddChar.norm_apply,mul_one]


lemma score_stable (hd : M ∣ N) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1) :
    Stable hd (Beam.score t η z E T) := by
  intro ξ ψ
  have hh (i : Fin 3) := (cost_turn (t:=t) (η:=η) (T:=T) (z:=orient z i) hd he hm 1 ξ ψ).1
  simp only [Beam.score,hh]

lemma triple_stable (hd : M ∣ N) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Ticket E) : Stable hd (tripleCost t η z E T j) := by
  intro ξ ψ
  have hh (i : Fin 3) := (cost_turn (t:=t) (η:=η) (T:=T) (z:=orient z i) hd he hm (j i) ξ ψ).2
  simp only [tripleCost,singleCost,hh]

lemma probe_stable (hd : M ∣ N) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Ticket E) : Stable hd (probe t η z E T j) := by
  intro ξ ψ
  exact congrArg (mark η) (triple_stable hd he hm j ξ ψ)

lemma toll_stable (hd : M ∣ N) (he : 2 ∣ E) (hm : ∀ b : Expo, residueUnit (modulus M) (b ^ E) = 1)
    (j : Ticket E) : Stable hd (toll t η δ z E T j) := by
  intro ξ ψ
  simp only [toll,score_stable (t:=t) (η:=η) (z:=z) (T:=T) hd he hm ξ ψ,
    triple_stable (t:=t) (η:=η) (z:=z) (T:=T) hd he hm j ξ ψ]

variable {n : ℕ} {p : Freq N → ℝ} {J : Index u → Freq N → ℝ}
  {j : Ticket E} {l : Layers u δ}

lemma lifted_raw (ha : 0 < a)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 6000*u ≤ a*δ) (hη : 1000*η ≤ a)
    (hn : 0 < n)
    (h : PolynomialInput r B u (Beam.score t η z E T) p (probe t η z E T j))
    (hJ : ∀ i, Active i d (probe t η z E T j) (J i))
    (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (ξ : Freq N) :
    (1-a/50)*lift (toll t η δ z E T j ξ) ≤
      ∑ i, alpha i * l.raw n (Beam.score t η z E T) p i (J i) ξ := by
  unfold toll
  split
  · rename_i hg
    let b := fun i => value t η (orient z i) E T ξ
    have hv : δ/6 ≤ tripleCost t η z E T j ξ := gate_lower
      (x:=fun i => Cell.rms (b i)) (y:=fun i => singleCost (j i) (b i))
      (fun _ => Cell.rms_nonneg _) (fun _ => (single_range _ _).1)
      (fun _ => min_le_min le_rfl (le_max_left _ _)) hδ hδ' hg
    have hh := triple_range t η z T j ξ
    have he' := l.raw_gain_clipped h hn hJ he ξ hg
    exact (Layers.on_gate ha (show 0 < δ/3 by positivity)
      (by linarith only [hu] : 2000*u ≤ a*(δ/3)) hη
      ((by linarith only [hv] : δ/3/2 ≤ tripleCost t η z E T j ξ).trans (le_lift hh.1))
      (lift_le_one hh.1 hh.2)).trans he'
  rw [show lift 0 = 0 by simp [lift], mul_zero]
  exact l.raw_pos h n hJ ξ

lemma lifted_gain (ha : 0 < a)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hu : 6000*u ≤ a*δ) (hη : 1000*η ≤ a)
    (hn : 0 < n) (hd : M ∣ N)
    (hs : Stable hd (toll t η δ z E T j))
    (h : PolynomialInput r B u (Beam.score t η z E T) p (probe t η z E T j))
    (hJ : ∀ i, Active i d (probe t η z E T j) (J i))
    (he : Fintype.card (Index u) * (l.leakage n + d) ≤ u)
    (ξ : Freq N) :
    (1-a)*lift (toll t η δ z E T j ξ) ≤
      ∑ i, alpha i * l.weight hd n (Beam.score t η z E T) p i (J i) ξ := by
  simp only [Layers.weight,center,mul_expect,← expect_sum_comm]
  refine le_expect univ_nonempty fun ψ _ => ?_
  have hh := lifted_raw ha hδ hδ' hu hη hn h hJ he (l:=l)
    (Twist.turn (Residue.project hd) ξ ψ)
  change (1-a/50)*lift (toll t η δ z E T j _) ≤ _ at hh
  rw [hs ξ ψ] at hh
  exact (mul_le_mul_of_nonneg_right (by linarith only [ha])
    (lift_nonneg (toll_range j ξ).1)).trans hh

end NineCM.Extreme

end
end
