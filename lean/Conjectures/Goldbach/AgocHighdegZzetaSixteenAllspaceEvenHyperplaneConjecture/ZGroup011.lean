import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup007
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup010

-- SPDX-License-Identifier: Apache-2.0

section
-- FiberGrid
/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- FiberGrid
section
open Filter NumberField CMGold
open scoped Classical BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

local instance : IsPrincipalIdealRing O := sixteen_pid

def unitRayGroup (m : ℕ) : Subgroup Oˣ := coneE (frozenLevel m) ⊓ (unitScaleHom m).range


section Projection

variable {D I : Finset ℕ} (hI : I ⊆ D)

def halfProject (hI : I ⊆ D) (i : I) : HalfRing D →+* ZMod i.val :=
  Pi.evalRingHom _ ((⟨i.val, hI i.property⟩ : D), (0:Fin 4))

def selectedPrime (φ : ∀ p : D, O →+* ZMod p.val) (hI : I ⊆ D) (i : I) : O →+* ZMod i.val :=
  φ ⟨i.val,hI i.property⟩

lemma halfProject_apply (φ : ∀ p : D, O →+* ZMod p.val) (i : I) (x : O) :
    halfProject hI i (splitTuple φ x) = selectedPrime φ hI i x := rfl

theorem halfProject_surjective :
    Function.Surjective (coordinateGroupMap (MonoidHom.id (HalfRing D)ˣ) (halfProject hI)) := by
  intro y
  let f : HalfRing D := fun p =>
    if h : p.1.val ∈ I then (y ⟨p.1.val,h⟩ : ZMod p.1.val) else 1
  have hu : IsUnit f := by
    apply Pi.isUnit_iff.mpr
    intro p
    unfold f
    split
    · exact Units.isUnit _
    · exact isUnit_one
  refine ⟨hu.unit, ?_⟩
  funext i
  apply Units.ext
  change ((if h : i.val ∈ I then ↑(y ⟨i.val,h⟩) else 1) : ZMod i.val) = ↑(y i)
  rw [dite_eq_left i.property]

theorem halfProject_stable (φ : ∀ p : D, O →+* ZMod p.val)
    (m : ℕ) (e : Oˣ) (he : e ∈ unitRayGroup m) :
    ∃ g : (coordinateGroupMap (unitScaleHom m) (selectedPrime φ hI)).range,
      ∀ i, halfProject hI i (splitTuple φ e) =
        (coordinateProjection (unitScaleHom m) (selectedPrime φ hI) i g : ZMod i.val) := by
  obtain ⟨v,hv⟩ := he.2
  rw [← hv]
  exact ⟨(coordinateGroupMap (unitScaleHom m) (selectedPrime φ hI)).rangeRestrict v,
    fun _ => rfl⟩

end Projection

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

abbrev modulus := coneLevel (frozenLevel m) q.D

def primary : (HalfRing q.D)ˣ := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
  (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).1.unit

def conjugate : (HalfRing q.D)ˣ := (splitTuple_unit q.φ (fun p => q.D_prime p p.property)
  (z := z) (fun p => (q.hS p (q.hD p.property)).2.2.2.2)).2.unit

def raySet (i : Fin 4) := coneRays q.A (q.hw i).unit q.primary q.conjugate

def hits (i : Fin 4) := q.cell.filter fun x => q.P i x ≠ 0

lemma hits_balanced (i : Fin 4) (x : O) (hx : x ∈ q.hits i) :
    ConeBalanced c C (8 * T) (x + shiftedPosition z q.b₀ i) := by
  refine q.hbal x (Finset.mem_filter.mp hx).1 _ ?_
  rw [add_sub_cancel_left]
  exact q.hpositions i

lemma hits_prime (i : Fin 4) (x : O) (hx : x ∈ q.hits i) :
    Prime (x + shiftedPosition z q.b₀ i) := q.P_prime _ _ (Finset.mem_filter.mp hx).2

theorem hits_on_ray (i : Fin 4) (x : O) (hx : x ∈ q.hits i)
    (hn : nrm q.modulus < nrm (x + shiftedPosition z q.b₀ i)) :
    qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i := by
  let b := shiftedPosition z q.b₀ i
  have hd : IsCoprime (x + b) q.modulus := by
    apply (q.hits_prime i x hx).coprime_iff_not_dvd.mpr
    intro hdiv
    have hpos : 0 < nrm q.modulus := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr q.hd)
    exact (not_le.mpr hn) (Nat.le_of_dvd hpos (by
      obtain ⟨u,hu⟩ := hdiv
      rw [hu,nrm_mul]
      exact dvd_mul_right _ _))
  have hU := (isUnit_qModMk_iff.mpr hd).map q.A.toRingHom
  change IsUnit (q.A _) at hU
  rw [q.hA, Prod.isUnit_iff, Prod.isUnit_iff] at hU
  let t := q.primary⁻¹ * hU.2.1.unit
  have hx' := (Finset.mem_filter.mp hx).2
  rw [P, ite_eq_left (Finset.mem_filter.mp hx).1, latticeWeight_ne_zero] at hx'
  obtain ⟨hh,he⟩ := (coneLattice_mem _ _ _ _).mp hx'.1
  apply (coneRays_mem_iff _ _ _ _ _).mpr
  refine ⟨t,?_⟩
  rw [q.hA]
  apply Prod.ext
  · exact (map_add _ _ _).trans ((congrArg (· + _) hh).trans (zero_add _))
  apply Prod.ext
  · change splitTuple q.φ (x + b) =
      (q.primary : HalfRing q.D) * ((↑q.primary⁻¹ : HalfRing q.D) * (splitTuple q.φ (x + b)))
    rw [← mul_assoc,q.primary.mul_inv,one_mul]
  · change splitTuple q.φ (starO (x+b)) =
      (q.conjugate : HalfRing q.D) * ((↑q.primary⁻¹ : HalfRing q.D) * splitTuple q.φ (x + b))
    apply q.primary.isUnit.mul_left_cancel
    rw [mul_left_comm (q.primary : HalfRing q.D), ← mul_assoc (q.primary : HalfRing q.D),
      q.primary.mul_inv, one_mul]
    change splitTuple q.φ z * splitTuple q.φ (starO (x+b)) =
      splitTuple q.φ (starO z) * splitTuple q.φ (x+b)
    rw [map_add, map_add, map_add]
    unfold b
    linear_combination -he - q.hcross i

variable {n : ℕ} (hl : principalGrid n ≤ spanI q.modulus) (hI : I ⊆ q.D)
    [∀ i : I, Fact i.val.Prime]

def probe (hl : principalGrid n ≤ spanI q.modulus) (hI : I ⊆ q.D) :
    Γ n →+ (∀ i : I, ZMod i.val) where
  toFun x i := halfProject hI i (rayParameter q.A q.primary (Ideal.Quotient.factor hl x))
  map_zero' := by funext i; simp [rayParameter]
  map_add' x y := by funext i; simp [rayParameter,mul_add]

lemma probe_mk (x : O) :
    q.probe hl hI (gridMap n x) = unitResidues (selectedPrime q.φ hI) z x := by
  funext i
  change halfProject hI i (rayParameter q.A q.primary (qModMk q.modulus x)) =
    selectedPrime q.φ hI i x / selectedPrime q.φ hI i z
  rw [rayParameter, q.hA, map_mul]
  let u := Units.map (halfProject hI i).toMonoidHom q.primary
  change (↑u⁻¹ : ZMod i.val) * selectedPrime q.φ hI i x =
    selectedPrime q.φ hI i x / (u : ZMod i.val)
  rw [eq_div_iff u.ne_zero, mul_comm (↑u⁻¹ : ZMod i.val), mul_assoc, u.inv_mul, mul_one]

lemma selectedPrime_ne (i : I) : selectedPrime q.φ hI i z ≠ 0 :=
  (q.primary.isUnit.map (halfProject hI i)).ne_zero

def probeShift (hI : I ⊆ q.D) (i : Fin 4) :=
  unitResidues (selectedPrime q.φ hI) z (shiftedPosition z q.b₀ i)

lemma probe_add (i : Fin 4) (x : O) :
    q.probe hl hI (gridMap n x) + q.probeShift hI i =
      fun j => halfProject hI j (rayParameter q.A q.primary
        (qModMk q.modulus (x + shiftedPosition z q.b₀ i))) := by
  rw [probeShift, ← q.probe_mk hl hI, ← map_add, ← map_add]
  rfl

lemma probe_unit (i : Fin 4) (x : O)
    (hx : qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i) :
    q.probe hl hI (gridMap n x) + q.probeShift hI i ∈ fiberUnits (fun j : I => ZMod j.val) := by
  rw [q.probe_add, fiber_units_mem]
  obtain ⟨r,hr⟩ := hx
  intro j
  rw [← hr, rayParameter_value]
  exact (r.isUnit.map _).ne_zero

lemma F_zero_outside (i : Fin 4) (y : Γ n)
    (hy : y ∉ (q.hits i).image (gridMap n)) : q.F n i y = 0 := by
  unfold F liftWeights
  refine Finset.sum_eq_zero fun x hx => ?_
  split
  · next he =>
    by_contra! hn
    exact hy (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hn⟩,he⟩)
  · rfl

lemma F_at_hit (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 4) (x : O) (hx : x ∈ q.hits i) : q.F n i (gridMap n x) = 1 := by
  obtain ⟨hx',hn⟩ := Finset.mem_filter.mp hx
  rw [F,lift_at _ _ _ (q.P_support i) x (fun t ht he => hi ht hx' he)]
  exact (q.P_indicator i x).resolve_left hn

lemma probe_support (i : Fin 4)
    (hs : ∀ x ∈ q.hits i, qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i)
    (y : Γ n)
    (hy : q.probe hl hI y + q.probeShift hI i ∉ fiberUnits (fun j : I => ZMod j.val)) :
    (q.F n i y : ℂ) = 0 := by
  apply Complex.ofReal_eq_zero.mpr
  apply q.F_zero_outside
  intro h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
  exact hy (q.probe_unit hl hI i x (hs x hx))

lemma probe_mass [Fintype (Γ n)] (hi : Set.InjOn (gridMap n) (↑q.cell : Set O))
    (i : Fin 4)
    (hs : ∀ x ∈ q.hits i, qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i)
    (R : (∀ j : I, ZMod j.val) → ℝ) :
    (∑ y ∈ fiberUnits (fun j : I => ZMod j.val),
      fiberMass (q.probe hl hI) (q.probeShift hI i) (fun a => (q.F n i a : ℂ)) y * R y) =
      ∑ x ∈ q.hits i, R (fun j => halfProject hI j (rayParameter q.A q.primary
        (qModMk q.modulus (x + shiftedPosition z q.b₀ i)))) := by
  simp only [fiberMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  let t := (q.hits i).image (gridMap n)
  have hsub : t ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (by
    intro y _ hy
    simp [fiberPart, q.F_zero_outside i y hy])]
  unfold t
  have hj : Set.InjOn (gridMap n) (↑(q.hits i) : Set O) := hi.mono (Finset.filter_subset _ _)
  rw [Finset.sum_image hj]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [fiberPart,q.F_at_hit hi i x hx,Complex.ofReal_one,apply_ite (‖·‖ : ℂ → ℝ),
    norm_one,norm_zero,ite_pow,one_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq]
  rw [ite_eq_left (q.probe_unit hl hI i x (hs x hx)),q.probe_add]

theorem hits_on_ray_eventually {m : ℕ} {z : O} {ε δ c C : ℝ} (hc : 0 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ h : ℕ, ∀ S, ∀ q : ConeSelection m z ε δ c C T h S,
      ∀ i x, x ∈ q.hits i →
        qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i := by
  filter_upwards [shellBudget_small (show 0 < (8*c)^8 / 2 by positivity),
    eventually_ge_atTop 1] with T hT ht
  intro h S q i x hx
  apply q.hits_on_ray i x hx
  have hs : (nrm q.modulus : ℝ) ≤ (8*c)^8 / 2 * T := by
    rw [modulus,coneLevel_norm]
    exact (Nat.cast_le.mpr (splitCost_mono q.hS q.hD)).trans (q.hbudget.trans hT)
  have hbal := q.hits_balanced i x hx
  have hl := nrm_lower_of_le_emb (by positivity : 0 ≤ c * (8 * (T:ℝ))) (fun v => (hbal.2 v).1)
  rw [deg_eq, cone_degree, show c * (8 * (T:ℝ)) = (8*c) * T by ring, mul_pow] at hl
  apply Nat.cast_lt (α:=ℝ) |>.mp
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp := pow_le_pow_right₀ ht' (by decide : 1 ≤ 8)
  rw [pow_one] at hp
  exact hs.trans_lt (lt_of_lt_of_le (by
    nlinarith only [mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (8*c)^8),
      show 0 < (8*c)^8 * T by positivity]) hl)

end ConeSelection
end
end Sixteen
end

-- FiberMassBound
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section

namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)

def stableBound (n : ℕ) [Fintype (Γ n)] (W : ℝ) : Prop :=
  (∀ i x, x ∈ q.hits i → qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ q.raySet i) ∧
  ∀ [Fintype (QMod q.modulus)ˣ] [Fintype (HalfRing q.D)ˣ] (i : Fin 4)
    (D : Set (QMod q.modulus)), (∀ a ∈ D, IsUnit a) →
    (∀ e ∈ unitRayGroup m, ∀ a, a * qModMk q.modulus e ∈ D ↔ a ∈ D) →
    (((q.hits i).filter (fun x => qModMk q.modulus (x + shiftedPosition z q.b₀ i) ∈ D)).card : ℝ)
      ≤ (W * totalMass (q.F n) / Fintype.card (HalfRing q.D)ˣ) * rayVolume D

lemma ray_cost [Fintype (QMod q.modulus)ˣ] [Fintype (HalfRing q.D)ˣ] :
    (qTotient q.modulus : ℝ) * Real.log (shellX T : ℝ) =
      coneCost (frozenLevel m) q.D (shellX T) * Fintype.card (HalfRing q.D)ˣ := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  let _ : Fintype (O ⧸ frozenLevel m)ˣ := Fintype.ofFinite _
  rw [coneCRT_card q.A q.hd, coneCost, Nat.card_eq_fintype_card,
    ← Nat.cast_pow, ← halfRing_units_card q.D q.D_prime, Nat.card_eq_fintype_card,
    Nat.cast_mul, Nat.cast_pow]
  ring

theorem shell_le_mass (he : 0 < ε) (he' : ε ≤ 1/1000)
    (hd : 0 < δ) (hh : 4*δ*T ≤ h) (n : ℕ) [Fintype (Γ n)] :
    (shellX T : ℝ) ≤ (2/δ)^8 * q.price * totalMass (q.F n) := by
  have hl : 4 * (1 - 2 * ε) * (h:ℝ)^8 ≤ (1 + ε) * q.price * totalMass (q.F n) := by
    rw [F_mass, price, ← mul_assoc]
    exact q.hmass
  have hh₀ : (h:ℝ)^8 ≤ q.price * totalMass (q.F n) := by
    apply le_of_mul_le_mul_left _ (show 0 < 1 + ε by positivity)
    rw [← mul_assoc (1+ε) q.price]
    refine le_trans ?_ hl
    exact mul_le_mul_of_nonneg_right (by linarith only [he']) (by positivity)
  have hm : 8*(T:ℝ) ≤ 2/δ*h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith only [hh]
  rw [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact (pow_le_pow_left₀ (by positivity) hm 8).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hh₀ (by positivity))


end ConeSelection
end
end Sixteen
end

end

section
-- FiberScale
/- Adapted from @zhengjieji, Seven, 13 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- ScaleGrid
section
open NumberField CMGold Filter
open scoped BigOperators Classical
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

def scaleT (t : ℝ) := ⌊Real.exp (t^100)⌋₊

theorem scaleT_atTop : Tendsto scaleT atTop atTop :=
  tendsto_nat_floor_atTop.comp
    (Real.tendsto_exp_atTop.comp (tendsto_pow_atTop (by decide : 100 ≠ 0)))

theorem scaleT_log :
    ∀ᶠ t : ℝ in atTop, 0 < scaleT t ∧
      t ^ 100 / 2 ≤ Real.log (scaleT t : ℝ) ∧ Real.log (scaleT t : ℝ) ≤ t ^ 100 := by
  filter_upwards [scaleT_atTop.eventually (eventually_gt_atTop 0),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (2 * Real.log 2))] with t ht hl
  have hpos : (0 : ℝ) < scaleT t := by exact_mod_cast ht
  have hge : (1 : ℝ) ≤ scaleT t := by exact_mod_cast ht
  have hsmall : (scaleT t : ℝ) ≤ Real.exp (t ^ 100) := Nat.floor_le (Real.exp_pos _).le
  have hbig : Real.exp (t ^ 100) ≤ 2 * (scaleT t : ℝ) :=
    (Nat.lt_floor_add_one _).le.trans (by change (scaleT t : ℝ) + 1 ≤ _; linarith)
  have hlog := Real.log_le_log (Real.exp_pos _) hbig
  rw [Real.log_exp, Real.log_mul (by norm_num) hpos.ne'] at hlog
  exact ⟨ht, by linarith, (Real.log_le_iff_le_exp hpos).mpr hsmall⟩

theorem scaleT_shell_logs :
    ∀ᶠ t : ℝ in atTop,
      3 * t ^ 100 ≤ Real.log (shellX (scaleT t) : ℝ) ∧
      Real.log (shellX (scaleT t) : ℝ) ≤ 12 * t ^ 100 ∧
      Real.sqrt (Real.log t) ≤ Real.sqrt (Real.log (Real.log (shellY (scaleT t) : ℝ))) ∧
      Real.sqrt (Real.log (Real.log (shellY (scaleT t) : ℝ))) ≤ 20 * Real.sqrt (Real.log t) := by
  filter_upwards [scaleT_log, eventually_ge_atTop (12 : ℝ),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop (2 * Real.log 8))] with t ht h₁ h₂
  have ht0 : 0 < t := by linarith
  have hp : (scaleT t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.1.ne'
  have hx : Real.log (shellX (scaleT t) : ℝ) =
      8 * (Real.log 8 + Real.log (scaleT t : ℝ)) := by
    simp only [shellX, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by norm_num : (8:ℝ) ≠ 0) hp]
  have hy : Real.log (shellY (scaleT t) : ℝ) =
      8 * (Real.log 7 + Real.log (scaleT t : ℝ)) := by
    simp only [shellY, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Real.log_pow,
      Real.log_mul (by norm_num : (7:ℝ) ≠ 0) hp]
  obtain ⟨_, h₃, h₄⟩ := ht
  have h₅ : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
  have h₆ : Real.log 7 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  have h₇ : t ≤ t ^ 100 := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 1 ≤ 100)
  have h₈ : t ≤ Real.log (shellY (scaleT t) : ℝ) := by linarith
  have h₉ : Real.log (shellY (scaleT t) : ℝ) ≤ t ^ 101 := by
    rw [show 101 = 100 + 1 by decide, pow_succ]
    have h₁₀ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ t ^ 100)
    linarith
  refine ⟨by linarith, by linarith, Real.sqrt_le_sqrt (Real.log_le_log ht0 h₈), ?_⟩
  have hl := Real.log_le_log (ht0.trans_le h₈) h₉
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hlog : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hlog]
  linarith

theorem scaleT_card {m : ℕ} (hm : 0 < m) :
    ∀ᶠ t : ℝ in atTop,
      t^100 / (2 * unitIndexCost m) ≤ Real.sqrt (unitSquare m (scaleT t)).card ∧
      Real.sqrt (unitSquare m (scaleT t)).card ≤ 2 * t^100 / unitIndexCost m ∧
      ((unitSquare₂ m (scaleT t)).card : ℝ) ≤ 16 * (t^100 / unitIndexCost m)^2 ∧
      ∀ u ∈ unitSquare₂ m (scaleT t), cubicHeight (unitScale m u) ≤ Real.exp (t^100) := by
  filter_upwards [scaleT_log, (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
    (eventually_ge_atTop (unitIndexCost m))] with t ht hlarge
  obtain ⟨_, hl, hu⟩ := ht
  have hc := unitIndexCost_pos hm
  have ha := Real.log_natCast_nonneg (scaleT t)
  obtain ⟨h₁, h₂⟩ := unitSquare_size hm (scaleT t)
  have hle : Real.log (scaleT t : ℝ) / unitIndexCost m + 1 ≤ 2 * t^100 / unitIndexCost m := by
    rw [← div_self hc.ne', ← add_div, div_le_div_iff_of_pos_right hc]
    linarith
  refine ⟨?_, ?_, ?_, fun u hi => (unitSquare₂_height hm hi).trans ?_⟩
  · have hh := Real.sqrt_le_sqrt h₁
    rw [Real.sqrt_sq (by positivity)] at hh
    rw [show t^100 / (2 * unitIndexCost m) = t^100 / 2 / unitIndexCost m by ring]
    exact (div_le_div_of_nonneg_right hl hc.le).trans hh
  · have hh := Real.sqrt_le_sqrt h₂
    rw [Real.sqrt_sq (by positivity)] at hh
    exact hh.trans hle
  · have he : ((unitSquare₂ m (scaleT t)).card : ℝ) ≤ 4 * (unitSquare m (scaleT t)).card :=
      by exact_mod_cast unitSquare₂_card _ _
    exact (he.trans (mul_le_mul_of_nonneg_left
      (h₂.trans (pow_le_pow_left₀ (by positivity) hle 2)) (by norm_num))).trans_eq (by ring)
  · apply Real.exp_le_exp.mpr
    linarith
def frozenDensityFactor (m : ℕ) : ℝ :=
  ((frozenLevel m).absNorm : ℝ) /
    (dedekindZeta_residue K * Nat.card (O ⧸ frozenLevel m)ˣ)

lemma frozenDensityFactor_pos (m : ℕ) : 0 < frozenDensityFactor m := by
  let _ : Finite (O ⧸ frozenLevel m) :=
    (Ideal.absNorm_ne_zero_iff _).mp (absNorm_pos (frozenLevel_ne m)).ne'
  exact div_pos (Nat.cast_pos.mpr (absNorm_pos (frozenLevel_ne m)))
    (mul_pos (dedekindZeta_residue_pos K) (Nat.cast_pos.mpr Nat.card_pos))

theorem ConeSelection.density_eq {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S) :
    q.density = frozenDensityFactor m / (splitEta q.D * Real.log (shellX T : ℝ)) := by
  have hb : (splitB q.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (splitB_pos q.D_prime).ne'
  rw [ConeSelection.density, ConeSelection.price, coneCost_split _ q.D_prime, frozenDensityFactor]
  rw [show dedekindZeta_residue K *
      ((Nat.card (O ⧸ frozenLevel m)ˣ : ℝ) * (splitB q.D * splitEta q.D) *
        Real.log (shellX T : ℝ)) =
      (dedekindZeta_residue K * Nat.card (O ⧸ frozenLevel m)ˣ *
        (splitEta q.D * Real.log (shellX T : ℝ))) * splitB q.D by ring,
    mul_div_mul_right _ _ hb]
  ring

theorem scaleT_density (m : ℕ) {z : O} (_hz : z ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ t : ℝ in atTop,
      ∀ {h : ℕ} {ε δ c C : ℝ}
        (q : ConeSelection m z ε δ c C (scaleT t) h (shellSplit m z (scaleT t))),
      a ≤ q.density * t^100 ∧ q.density * t^100 ≤ b := by
  have hf := frozenDensityFactor_pos m
  refine ⟨frozenDensityFactor m / 12, frozenDensityFactor m / 3, by positivity, by positivity, ?_⟩
  filter_upwards [scaleT_shell_logs, eventually_gt_atTop (0:ℝ)] with t ht hpos h ε δ c C q
  have h₁ := ht.1
  have h₂ := ht.2.1
  have hl : 0 < Real.log (shellX (scaleT t) : ℝ) := lt_of_lt_of_le (by positivity) h₁
  rw [q.density_eq, q.dempty, show splitEta ∅ = 1 by simp [splitEta], one_mul, div_mul_eq_mul_div]
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hl]
    linarith only [mul_le_mul_of_nonneg_left h₂ hf.le]
  · rw [div_le_div_iff₀ hl (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_left h₁ hf.le]

theorem scaleT_unit_grid {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (ha : Admissible z) {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1 / 1000) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      ∃ q : ConeSelection m z ε δ c C (scaleT t) (gridSide δ (scaleT t))
        (shellSplit m z (scaleT t)), Nonempty (UnitGridChoice q) := by
  obtain ⟨δ, c, C, hd, hc, hC, h⟩ := unit_grid_selection hm hz ha he he'
  exact ⟨δ, c, C, hd, hc, hC, scaleT_atTop.eventually h⟩


end
end Sixteen
end

-- FiberUniform
section
open Filter NumberField CMGold
open scoped Classical BigOperators
namespace Sixteen
noncomputable section
namespace ConeSelection

variable {m T h : ℕ} {z : O} {ε δ c C : ℝ} {S I : Finset ℕ}
    (q : ConeSelection m z ε δ c C T h S)
    {n : ℕ} [Fintype (Γ n)]

def tableEvent (n : ℕ) [Fintype (Γ n)] (d : O) (m T : ℕ)
    {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ) (τ : ℝ) : Finset (AddChar (Γ n) ℂ) :=
  Finset.univ.filter fun ξ => ∃ r ∈ s, τ * (unitSquare m T).card ≤
    ‖∑ w ∈ unitSquare m T, u r w * ξ (unitQ (gridMap n) m d w)‖

def direction (i j : Fin 4) := positions root16 j - positions root16 i

/-- All events for a fixed modulus are tested against the actual six functions
on the grid. The constant and lower cutoff are independent of row count and size. -/
def tableBound (n : ℕ) [Fintype (Γ n)] (W K₀ ℓ t : ℝ) (R : ℕ) (A : ℝ) : Prop :=
  ∀ v : ℝ, K₀ ≤ v → v ≤ ℓ^2 * Real.sqrt ℓ →
  ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 4, ∀ {α : Type} (s : Finset α) (u : α → ℤ × ℤ → ℂ),
    s.card ≤ R → (∀ r ∈ s, ∀ w ∈ unitSquare m T, ‖u r w‖ ≤ A) →
    (∀ r ∈ s, ∑ w ∈ unitSquare m T, ‖u r w‖^2 ≤ 3 * (unitSquare m T).card / 2) →
    fiberWeight (fun y => (q.F n k y : ℂ)) (tableEvent n (z*direction i j) m T s u (4*v*t)) ≤
      W * totalMass (q.F n) / (v * Real.sqrt v)

theorem table_singleton (hm : 0 < m) (i j : Fin 4) (τ : ℝ) :
    tableEvent n (z*direction i j) m T ({()} : Finset Unit) (fun _ _ => 1) τ =
      fiberEvent (edgeLabels (gridMap n) z (positions root16) (unitPoolEquiv hm T) i j) τ := by
  let e := unitIndicesEquiv (unitRadius m T)
  have hp : 0 < ((unitSquare m T).card:ℝ) := by rw [unitSquare_card]; positivity
  ext ξ
  simp only [tableEvent,fiberEvent,Finset.mem_filter,Finset.mem_singleton,
    Finset.mem_univ,true_and,exists_const,one_mul,unit_edge_labels, fiberMultiplier,
    Fintype.expect_eq_sum_div_card]
  change _ ↔ τ ≤ ‖(∑ w, ξ (unitQ (gridMap n) m (z * direction i j) (e w))) /
    (Fintype.card (Fin (unitRadius m T + 1) × Fin (unitRadius m T + 1)) : ℂ)‖
  rw [show (∑ w, ξ (unitQ (gridMap n) m (z * direction i j) (e w))) =
      ∑ w ∈ unitSquare m T, ξ (unitQ (gridMap n) m (z * direction i j) w) from
      fiber_sum_reindex (s := unitSquare m T) e (fun w => ξ (unitQ (gridMap n) m (z*direction i j) w))]
  rw [(Fintype.card_congr e).trans (Fintype.card_coe (unitSquare m T)), norm_div,Complex.norm_natCast,
    le_div_iff₀ hp]

variable {W W' K₀ ℓ t A : ℝ} {R : ℕ}

theorem stableBound.mono {q : ConeSelection m z ε δ c C T h S}
    (h : q.stableBound n W) (hS : 0 ≤ totalMass (q.F n)) (hw : W ≤ W') :
    q.stableBound n W' := by
  refine ⟨h.1, ?_⟩
  intro _ _ i D hD he
  exact (h.2 i D hD he).trans (by gcongr)

theorem tableBound.edge {q : ConeSelection m z ε δ c C T h S}
    (h : q.tableBound n W K₀ ℓ t R A) (hm : 0 < m) (hR : 1 ≤ R) (hA : 1 ≤ A)
    {v : ℝ} (hv : K₀ ≤ v) (hv' : v ≤ ℓ^2 * Real.sqrt ℓ)
    (i j : Fin 4) (hij : i ≠ j) (k : Fin 4) :
    fiberWeight (fun y => (q.F n k y : ℂ))
      (fiberEvent (edgeLabels (gridMap n) z (positions root16) (unitPoolEquiv hm T) i j)
        (4*v*t)) ≤ W * totalMass (q.F n) / (v * Real.sqrt v) := by
  rw [← table_singleton hm]
  refine h v hv hv' i j hij k _ _ (by simpa using hR)
    (fun _ _ _ _ => by simpa using hA) (fun _ _ => ?_)
  simp
  linarith only [Nat.cast_nonneg (α:=ℝ) (unitSquare m T).card]

end ConeSelection
end
end Sixteen
end

end

section
-- Moments
/- Adapted from @zhengjieji, Seven, 3 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/
open Seven

-- SmallMoment
section
open scoped BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section

structure Aligned (r : ℚ) (t : ℝ) : Prop where
  lower : t^98 ≤ (r.den:ℝ)
  upper : (r.den:ℝ) ≤ t^99

set_option maxRecDepth 4096 in
/-- Numerical hypotheses on a scale t with log-volume t^100. -/
structure MomentScale (t C A : ℝ) : Prop where
  large : 32 ≤ t
  cover : 3 * C + 1 ≤ t
  width : 2 * t^20 * (t^100)^3 < Real.exp t
  ratios : 3 * unitStripC * (1 + 6*C) ≤ t
  layer : 144 * unitLayerC^2 * C * A^4 ≤ t^2

open Filter

private lemma exp_dominates (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, 2 * t^n < Real.exp t := by
  filter_upwards [(Real.isLittleO_pow_exp_atTop (n := n)).bound
    (by norm_num : (0 : ℝ) < 1/4), eventually_ge_atTop (0:ℝ)] with t h ht
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht n),
    abs_of_pos (Real.exp_pos _)] at h
  linarith [Real.exp_pos t]

set_option maxRecDepth 4096 in
theorem moment_scale_eventually (C A : ℝ) :
    ∀ᶠ t : ℝ in atTop, MomentScale t C A := by
  filter_upwards [eventually_ge_atTop (32:ℝ), eventually_ge_atTop (3*C+1),
    exp_dominates (20 + 100 * 3),
    eventually_ge_atTop (3 * unitStripC * (1+6*C)),
    eventually_ge_atTop (144 * unitLayerC^2 * C * A^4)] with t ht hC hE hR hA
  have ht1 : 1 ≤ t := by linarith
  refine ⟨ht,hC,?_,hR,hA.trans (by nlinarith)⟩
  rwa [pow_add, pow_mul, ← mul_assoc] at hE

namespace MomentScale
variable {t C A : ℝ} (h : MomentScale t C A) {k N : ℕ}
include h

lemma one : 1 ≤ t := by linarith [h.large]

set_option maxRecDepth 4096 in
lemma gap (hk : (k:ℝ) ≤ t^20) :
    2 * (k:ℝ) * Real.exp (-t) < 1 / (t^100)^3 := by
  have ht : 0 < t := zero_lt_one.trans_le h.one
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  calc
    _ ≤ 2 * t^20 * (t^100)^3 := by gcongr
    _ < _ := h.width

lemma small (hk : (k:ℝ) ≤ t^20) :
    4 * (k:ℝ) * (t^52 * Real.sqrt k) ≤ t^100 * Real.sqrt k := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ t * t^20 * t^52 := by gcongr; linarith [h.large]
    _ = t^73 := by ring
    _ ≤ _ := pow_le_pow_right₀ ht (by decide)

lemma big (hk : (k:ℝ) ≤ t^20) (hn : (N:ℝ) ≤ t^101) :
    32 * (N:ℝ) * (k:ℝ)^2 * (t^52 * Real.sqrt k)^3 ≤
      (t^100 * Real.sqrt k)^3 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  rw [mul_pow, mul_pow (t^100), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ t * t^101 * (t^20)^2 * (t^52)^3 := by gcongr; exact h.large
    _ = t^298 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ ht (by decide)

lemma layer_bound (k : ℕ) :
    144 * k * unitLayerC^2 * t^2 * (C * t^100) * A^4 ≤
      (t^52 * Real.sqrt k)^2 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  calc
    _ = 144 * unitLayerC^2 * C * A^4 * (k * t^102) := by ring
    _ ≤ t^2 * (k * t^102) := mul_le_mul_of_nonneg_right h.layer (by positivity)
    _ = _ := by ring

lemma layers_bound (hC : 1 ≤ C) :
    (⌊3 * (C * t^100)⌋₊ : ℝ) + 1 ≤ t^101 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := zero_lt_one.trans_le hC
  calc
    _ ≤ 3 * (C * t^100) + t^100 := add_le_add (Nat.floor_le (by positivity)) (one_le_pow₀ ht)
    _ = (3 * C + 1) * t^100 := by ring
    _ ≤ t * t^100 := mul_le_mul_of_nonneg_right h.cover (by positivity)
    _ = _ := by ring

end MomentScale

variable {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

set_option maxRecDepth 4096 in
theorem near_uniform {r : ℚ} {t : ℝ} (h₀ : 1 ≤ t)
    (hden : Aligned r t)
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) {C : ℝ} (hC : 1 ≤ C)
    (hH : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C * t^100)) :
    ((unitNearRatios m s (1 / (t^100) ^ 3)).card : ℝ) ≤
      3 * unitStripC * (1 + 6 * C) * t^2 := by
  let L := t^100
  have hq : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  have hq₁ : 1 ≤ (r.den : ℝ) := by exact_mod_cast r.pos
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hL : (r.den : ℝ) ≤ L := hden.2.trans (pow_le_pow_right₀ h₀ (by decide))
  have hL₁ := hq₁.trans hL
  have hL₀ := hq.trans_le hL
  have hC₀ : 0 < C := by linarith
  have h₃ : L ≤ L ^ 3 := by simpa using pow_le_pow_right₀ hL₁ (show 1 ≤ 3 by decide)
  have hw : 1 / L ^ 3 ≤ 3 * (C * L) := by
    have hc := mul_le_mul_of_nonneg_right hC hL₀.le
    have hd := (div_le_one (by positivity : 0 < L ^ 3)).mpr (hL₁.trans h₃)
    linarith
  apply le_trans (unitNearRatios_of_height hr hm s (by positivity) hw hH)
  have ha : 1 + r.den * (2 * (1 / L ^ 3)) / m ≤ (3 : ℝ) := by
    have hb : (r.den : ℝ) * (1 / L ^ 3) ≤ 1 := by
      rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
      exact hL.trans h₃
    have ht : (r.den : ℝ) * (2 * (1 / L ^ 3)) / m ≤ 2 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hb : 1 + 6 * (C * L) / (m * r.den) ≤ (1 + 6 * C) * (L / r.den) := by
    have ht : 6 * (C * L) / (m * r.den) ≤ 6 * (C * L) / r.den := by
      apply div_le_div_of_nonneg_left (by positivity) hq
      simpa using mul_le_mul_of_nonneg_right hm₁ hq.le
    have h₁ := (one_le_div hq).mpr hL
    calc
      _ ≤ L / r.den + 6 * (C * L) / r.den := add_le_add h₁ ht
      _ = _ := by ring
  have hratio : L / r.den ≤ t^2 := by
    rw [div_le_iff₀ hq]
    exact le_trans (le_of_eq (show L = t^2*t^98 by rw [← pow_add]))
      (mul_le_mul_of_nonneg_left hden.1 (sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left hratio
    (show 0 ≤ 3 * unitStripC * (1 + 6 * C) by have := unitStripC_pos; positivity))
  rw [unitStripBound, mul_comm 3 unitStripC,
    mul_assoc (unitStripC * 3)]
  have hpos := unitStripC_pos
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpos.le) hb
    (by positivity) (by positivity)


set_option maxRecDepth 4096 in
lemma moment_ratio_bound {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) (s : Finset (ℤ × ℤ)) (hC : 1 ≤ C)
    (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100)) :
    ((unitNearDiffs m s (1 / (t^100)^3)).card : ℝ) ≤ t^3 := by
  classical
  have ht0 : 0 < t := zero_lt_one.trans_le h.one
  have hb := near_uniform h.one ht hr hm s hC hx
  rw [unitNearRatios, Finset.card_image_of_injective _ (unitScale_injective hm)] at hb
  apply hb.trans
  exact (mul_le_mul_of_nonneg_right h.ratios (sq_nonneg _)).trans (le_of_eq (by ring))

set_option maxRecDepth 4096 in
lemma MomentScale.error {t C A : ℝ} (h : MomentScale t C A)
    {k N : ℕ} (hk : (k:ℝ) ≤ t^20) (hn : (N:ℝ) ≤ t^101)
    {J : ℝ} (hj0 : 0 ≤ J) (hj : J ≤ t^3) :
    N * (J * (t^52 * Real.sqrt k)) ≤ (t^100)^2 := by
  have ht := h.one
  have ht0 : 0 < t := by linarith
  have hk' : Real.sqrt k ≤ t^10 :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by rw [← pow_mul]; exact hk⟩)
  calc
    _ ≤ t^101 * (t^3 * (t^52 * t^10)) := by gcongr
    _ = t^166 := by ring
    _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ ht (by decide)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem unit_small_moment (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A) :
    (𝔼 ξ, sparseRe s (unitQ q m z) a ξ ^ (2*k)) ≤
      (48 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2))^k := by
  let N := ⌊3 * (C*t^100)⌋₊ + 1
  have ht1 := h.one
  have ht0 : 0 < t := by linarith
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hGH : t ≤ 3 * (C * t^100) := by
    have hv : t ≤ t^100 := by simpa using pow_le_pow_right₀ ht1 (show 1 ≤ 100 by decide)
    have hm' := mul_le_mul_of_nonneg_right hC (pow_nonneg ht0.le 100)
    linarith
  have hN : (N:ℝ) ≤ t^101 := by simpa [N] using h.layers_bound hC
  have hnG : 3 * (C*t^100) < N * t := by
    have hb : 3 * (C*t^100) < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one (3 * (C*t^100))
    exact hb.trans_le (le_mul_of_one_le_right (by positivity) ht1)
  have hw : 1 / (t^100)^3 ≤ 1 := (div_le_one (by positivity)).mpr
    (one_le_pow₀ (one_le_pow₀ ht1))
  have he := unit_moment q hm hz s hq hk (show 0 < N from Nat.succ_pos _) hp ht1 hGH
    hnG hw (h.gap hkt) hx a hA ha (by positivity) (by positivity) (h.small hkt)
    (h.big hkt hN) (h.layer_bound k)
  have hvar : 0 ≤ ∑ u ∈ s, ‖a u‖^2 := by positivity
  have hj := moment_ratio_bound hr h ht hm s hC hx
  have herr := h.error hkt hN (Nat.cast_nonneg _) hj
  apply he.trans
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_pow (t^100), Real.sq_sqrt (Nat.cast_nonneg k)]
  linarith only [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg k),
    mul_nonneg (Nat.cast_nonneg k) hvar]

lemma complex_moment {Ω : Type*} [Fintype Ω] (f : Ω → ℂ)
    {k : ℕ} (hk : 0 < k) {U : ℝ} (hu : 0 ≤ U)
    (hr : (𝔼 w, (f w).re^(2*k)) ≤ U^k)
    (hi : (𝔼 w, (f w).im^(2*k)) ≤ U^k) :
    (𝔼 w, ‖f w‖^(2*k)) ≤ (8 * U)^k := by
  have he := add_two_moments hk hu (fun w => |(f w).re|) (fun w => |(f w).im|)
    (by simpa only [(even_two_mul k).pow_abs] using hr)
    (by simpa only [(even_two_mul k).pow_abs] using hi)
  exact le_trans (Finset.expect_le_expect fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (Complex.norm_le_abs_re_add_abs_im _) _) he

set_option maxRecDepth 4096 in
theorem unit_complex_moment (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A) :
    (𝔼 ξ : AddChar Γ ℂ, ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖^(2*k)) ≤
      (8 * (48 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2)))^k := by
  apply complex_moment _ hk (by positivity)
  · simp only [Complex.re_sum]
    exact unit_small_moment q hr h ht hm hz s hC hx hq hk hkt hp a hA ha
  let a' (i : ℤ × ℤ) := -Complex.I * a i
  have hh (i) : ‖a' i‖ = ‖a i‖ := by simp [a']
  have hi := unit_small_moment q hr h ht hm hz s hC hx hq hk hkt hp a' hA
    (fun u hu => (hh u).trans_le (ha u hu))
  have he (i) (ξ : AddChar Γ ℂ) :
      (a' i * ξ (unitQ q m z i)).re = (a i * ξ (unitQ q m z i)).im := by
    unfold a'
    rw [mul_assoc]
    simp
  simp only [hh, sparseRe, he] at hi
  simpa only [Complex.im_sum] using hi

open scoped Classical

def chance {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ :=
  𝔼 x, if E x then (1 : ℝ) else 0

lemma moment_chance {Ω : Type*} [Fintype Ω] {f : Ω → ℂ} {k : ℕ} {U T : ℝ}
    (hm : (𝔼 w, ‖f w‖^(2*k)) ≤ U^k) (ht : 0 < T) (hu : 0 ≤ U)
    (hc : 4 * U ≤ T^2) : chance (fun w => T ≤ ‖f w‖) ≤ (1/4 : ℝ)^k := by
  apply le_of_mul_le_mul_right _ (pow_pos ht (2*k))
  unfold chance
  rw [Finset.expect_mul]
  calc
    _ ≤ 𝔼 w, ‖f w‖^(2*k) := by
      refine Finset.expect_le_expect fun w _ => ?_
      split
      · rw [one_mul]
        exact pow_le_pow_left₀ ht.le (by assumption) _
      rw [zero_mul]
      positivity
    _ ≤ U^k := hm
    _ ≤ _ := by
      rw [pow_mul T, ← mul_pow]
      exact pow_le_pow_left₀ hu (by linarith) k

theorem chance_cover {Ω ι : Type*} [Fintype Ω] (E : Ω → Prop)
    (s : Finset ι) (U : ι → Ω → Prop) (h : ∀ x, E x → ∃ i ∈ s, U i x)
    {V : ℝ} (hu : ∀ i ∈ s, chance (U i) ≤ V) :
    chance E ≤ s.card * V := by
  have he (x : Ω) : (if E x then (1:ℝ) else 0) ≤ ∑ i ∈ s, if U i x then (1:ℝ) else 0 := by
    split
    · rename_i hx
      obtain ⟨i,hi,hx'⟩ := h x hx
      have ht := Finset.single_le_sum (f := fun j => if U j x then (1:ℝ) else 0)
        (by intro j _; split <;> norm_num) hi
      rwa [ite_eq_left hx'] at ht
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  unfold chance at *
  apply le_trans (Finset.expect_le_expect fun x _ => he x)
  rw [Finset.expect_sum_comm]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hu

set_option maxRecDepth 4096 in
theorem unit_small_tail (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0) (s : Finset (ℤ × ℤ))
    (hC : 1 ≤ C) (hx : ∀ u ∈ s, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences s (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : (k:ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow s (unitFrequency m z) (2*k+2)))
    (a : ℤ × ℤ → ℂ) (hA : 1 ≤ A) (ha : ∀ u ∈ s, ‖a u‖ ≤ A)
    {T : ℝ} (hT : 0 < T)
    (hsize : 1536 * k * ((t^100)^2 + ∑ u ∈ s, ‖a u‖^2) ≤ T^2) :
    chance (fun ξ : AddChar Γ ℂ => T ≤ ‖∑ i ∈ s, a i * ξ (unitQ q m z i)‖) ≤
      (1/4 : ℝ)^k :=
  moment_chance (unit_complex_moment q hr h ht hm hz s hC hx hq hk hkt hp a hA ha)
    hT (by positivity) (by linarith only [hsize])

end
end Sixteen
end

-- MaskMoment
section
open scoped BigOperators
namespace Sixteen
noncomputable section

variable {ι Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ]

lemma mask_count_single {s T : Finset ι} (hs : s ⊆ T)
    (x : ι → Γ) (k : ℕ) (d : Γ) :
    maskCount s x k d ^ 2 ≤
      𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ T, χ (x i)‖ ^ (2*(2*k)) := by
  have hle : maskCount s x k d ≤ maskCount T x k d :=
    mask_count_move id Function.injective_id (fun _ hi => hs hi) (fun _ _ he => he)
  rw [← mask_count_squares]
  exact (pow_le_pow_left₀ (mask_count_nonneg _ _ _ _) hle _).trans
    (Finset.single_le_sum (f := fun y => maskCount T x k y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ d))

/-- Unnormalised coefficient bounds on the same enlarged box. -/
theorem mask_unit_coefficients (q : O →+ Γ) {r : ℚ}
    (hr : |logBeta / logAlpha - (r : ℝ)| < 1 / (r.den : ℝ)^2)
    {t C A : ℝ} (h : MomentScale t C A) (ht : Aligned r t)
    {m : ℕ} (hm : 0 < m) {z : O} (hz : z ≠ 0)
    {s T U : Finset (ℤ × ℤ)} (hs : s ⊆ T)
    (hU : ∀ a ∈ U, ∀ i ∈ s, i + a ∈ T)
    (hC : 1 ≤ C) (hx : ∀ u ∈ T, cubicHeight (unitScale m u) ≤ Real.exp (C*t^100))
    (hq : Set.InjOn q (sparseDifferences T (unitFrequency m z)))
    {k : ℕ} (hk : 0 < k) (hkt : ((2*k:ℕ):ℝ) ≤ t^20)
    (hp : Set.InjOn q (shortWindow T (unitFrequency m z) (2*(2*k)+2)))
    (hA : 1 ≤ A) :
    let M := (8 * (48 * ((2*k:ℕ):ℝ) * ((t^100)^2 + T.card)))^k
    maskCount s (unitQ q m z) k 0 ≤ M ∧
    ∀ d ≠ 0, Real.sqrt U.card * maskCount s (unitQ q m z) k d ≤ M := by
  let M := (8 * (48 * ((2*k:ℕ):ℝ) * ((t^100)^2 + T.card)))^k
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbound : (𝔼 χ : AddChar Γ ℂ, ‖∑ i ∈ T, χ (unitQ q m z i)‖ ^ (2*(2*k))) ≤
      M ^ 2 := by
    have he := unit_complex_moment q hr h ht hm hz T hC hx hq (by omega) hkt hp
      (fun _ => 1) hA (fun _ _ => by simpa using hA)
    dsimp only [M]
    rw [← pow_mul, mul_comm k 2]
    simpa using he
  have hshort : Set.InjOn q (shortWindow T (unitFrequency m z) (2*k)) := by
    refine hp.mono ?_
    rintro y ⟨p, hi, hd, he⟩
    exact ⟨p, hi, by omega, he⟩
  refine ⟨(sq_le_sq₀ (mask_count_nonneg _ _ _ _) hM).mp
    ((mask_count_single hs _ k 0).trans hbound), ?_⟩
  intro d hd
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (mask_count_nonneg _ _ _ _)) hM).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (mask_unit_gain q hm z hs hU hshort hd).trans hbound


end
end Sixteen
end

end
