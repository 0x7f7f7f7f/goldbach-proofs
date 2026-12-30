import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.TotalVariationMain
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork

/- For the tail take the upper length cutoff equal to the torus index.
For occupation, sum over a fixed box before passage to infinite volume.
The factors involving the volume then vanish, with no loss in the box exponent.
The clock coupling, the slice law and Q5/Q14 come from the imported modules. -/

namespace UshaSlice

lemma enumList {α Y : Type} [Fintype α] {n K : ℕ} (h : Fintype.card α = n) (g : Fin K → α → Y) :
    (List.finRange (K * n)).reverse.map
        (fun i => g i.divNat ((Fintype.equivFinOfCardEq h).symm i.modNat)) =
      (List.finRange (K * Fintype.card α)).reverse.map
        (fun i => g i.divNat ((Fintype.equivFin α).symm i.modNat)) := by
  cases h
  have e : Fintype.equivFinOfCardEq (rfl : Fintype.card α = _) = Fintype.equivFin α := by
    unfold Fintype.equivFinOfCardEq Fintype.equivFin
    exact congrArg Trunc.out (Subsingleton.elim _ _)
  rw [e]

lemma slice_eq {d l K : ℕ} (hd : 0 < d) (β : ℝ) (f : Equiv.Perm (TothDust.X d l) → ℝ) :
    TothDust.sliceAvg d l K β f =
      ∑ b : Fin (TothCapstone.nS d (l+3) K) → Bool,
        TothCapstone.edgeMass d (l+3) K (1 - Real.exp (-β / (K : ℝ))) b *
        f (TothCapstone.torusPerm d (l+3) K hd b) := by
  classical
  let e : Fin (TothCapstone.nS d (l+3) K) ≃ Fin K × TothDust.E d l :=
    finProdFinEquiv.symm.trans ((Equiv.refl (Fin K)).prodCongr
      (Fintype.equivFin (TothDust.E d l)).symm)
  let r : (Fin K → TothDust.E d l → Bool) ≃ (Fin (TothCapstone.nS d (l+3) K) → Bool) :=
    (Equiv.curry _ _ _).symm.trans (e.symm.arrowCongr (Equiv.refl Bool))
  unfold TothDust.sliceAvg
  apply Fintype.sum_equiv r
  intro ξ
  apply congrArg₂ (· * ·)
  · let w (b : Bool) := if b then (1 - Real.exp (-(β / (K : ℝ)))) else Real.exp (-(β / (K : ℝ)))
    have he := e.prod_comp (fun p => w (ξ p.1 p.2))
    rw [Fintype.prod_prod_type] at he
    unfold TothCapstone.edgeMass
    rw [neg_div, sub_sub_cancel]
    exact he.symm
  · apply congrArg f
    unfold TothCapstone.torusPerm TothCapstone.torusPermRange
    rw [List.filter_eq_self.mpr (by intro i _; simp [i.isLt])]
    have he := enumList (TothDust.card_E d l) (fun (s : Fin K) (a : TothDust.E d l) =>
      if ξ s a then TothDust.step d l a else (1 : Equiv.Perm (TothDust.X d l)))
    refine (congrArg List.prod he).trans ?_
    apply congrArg List.prod
    apply List.map_congr_left
    intro i _
    unfold TothCapstone.layerSwap TothDust.step
    rw [TothDust.tip_eq_update]
    rfl

open MeasureTheory TothCapstone Filter Topology
open scoped Classical

lemma event_le {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (l : ℕ) (P : Equiv.Perm (TothDust.X d l) → Prop) :
    (μ {ω | P (contTorusPerm bells β (l+3) hd ω)}).toReal ≤
      TothDust.avg d l β (fun σ => if P σ then (1:ℝ) else 0) := by
  let f := fun σ => if P σ then (1:ℝ) else 0
  let C := ((nE d (l+3) : ℝ) + (nE d (l+3) : ℝ) ^ 2) * β ^ 2
  have ht : Tendsto (fun S : ℕ => ((S + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hlim := (ht.const_div_atTop C).add (TothDust.tendsto_sliceEdgePerm_avg hβ f)
  rw [zero_add] at hlim
  apply ge_of_tendsto' hlim
  intro S
  let K := S + 1
  have hk : 0 < K := Nat.succ_pos S
  let Z (b : Fin (nS d (l+3) K) → Bool) :=
    {ω | discEdgeBits bells β (l+3) K hd ω = b ∧ P (torusPerm d (l+3) K hd b)}
  have hs : {ω | P (contTorusPerm bells β (l+3) hd ω)} ⊆ BadDisc bells β (l+3) K ∪ ⋃ b, Z b := by
    intro ω hω
    by_cases hb : ω ∈ BadDisc bells β (l+3) K
    · exact Or.inl hb
    refine Or.inr (Set.mem_iUnion.mpr ⟨discEdgeBits bells β (l+3) K hd ω, rfl, ?_⟩)
    rw [← contTorusPerm_eq_disc hβ hRange hd hk hb]
    exact hω
  refine (measureReal_mono (μ := μ) hs).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add (measure_BadDisc_le hβ μ bells hMeas hPois (l+3) K hk) ?_
  refine (measureReal_iUnion_fintype_le Z).trans ?_
  change _ ≤ TothDust.sliceAvg d l K β f
  rw [slice_eq hd β f]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : P (torusPerm d (l+3) K hd b)
  · have hz : Z b = {ω | discEdgeBits bells β (l+3) K hd ω = b} := by simp [Z, hb]
    rw [hz, Measure.real, discEdgeBits_law hβ μ bells hMeas hPois (l+3) K hd hk b]
    simp [f, hb]
  · simp [Z, f, hb]

end UshaSlice

namespace UshaBox

open Finset
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.Rank1Det
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion

lemma rev_net (d l n : ℕ) (e : Fin n → E d l) :
    net d l n (fun i => e i.rev) = (net d l n e)⁻¹ := by
  unfold net
  rw [List.prod_inv_reverse]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_map, List.getElem_reverse, List.length_map,
      List.length_finRange, List.getElem_finRange]
    simp [step, Fin.rev, show n - (i + 1) = n - 1 - i by omega]

lemma avg_inv (d l : ℕ) (β : ℝ) (f : Equiv.Perm (X d l) → ℝ) :
    avg d l β (fun σ => f σ⁻¹) = avg d l β f := by
  unfold avg
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  let e : (Fin n → E d l) ≃ (Fin n → E d l) :=
    { toFun := fun a i => a i.rev
      invFun := fun a i => a i.rev
      left_inv := fun a => by ext i <;> simp
      right_inv := fun a => by ext i <;> simp }
  refine Fintype.sum_equiv e _ _ fun a => ?_
  exact congrArg f (rev_net d l n a).symm

lemma wt_nonneg {d l : ℕ} (σ : Equiv.Perm (X d l)) (x y : X d l) {q : ℝ} (hq : q ≤ 1) :
    0 ≤ hitWeightTo σ {x} (1-q) y := by
  unfold hitWeightTo
  split
  · exact pow_nonneg (sub_nonneg.mpr hq) _
  · exact le_rfl

lemma wt_ge {d l J : ℕ} (σ : Equiv.Perm (X d l)) (x y : X d l) {q : ℝ}
    (hq : 0 < q) (hJ : q * ((J:ℝ)+1) ≤ 1/4)
    {j : ℕ} (hj : j ≤ J) (h : (σ : X d l → X d l)^[j] y = x) :
    (1:ℝ) ≤ 2 * hitWeightTo σ {x} (1-q) y := by
  have hx : (σ : X d l → X d l)^[j] y ∈ ({x} : Finset (X d l)) := mem_singleton.mpr h
  have he : ∃ m, (σ : X d l → X d l)^[m] y ∈ ({x} : Finset (X d l)) := ⟨j, hx⟩
  rw [hitWeightTo, ite_eq_left he, hitStepsTo, dite_eq_left he]
  have hqJ : q * (J:ℝ) ≤ 1/4 := by linarith
  have hq1 : q ≤ 1 := by nlinarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) J)]
  have hm : (Nat.find he : ℝ) ≤ J := by exact_mod_cast (Nat.find_min' he hx).trans hj
  have hp := one_add_mul_le_pow (a := -q) (by linarith) (Nat.find he)
  rw [← sub_eq_add_neg] at hp
  nlinarith [mul_le_mul_of_nonneg_left hm hq.le]

lemma two_dir {d l J : ℕ} (σ : Equiv.Perm (X d l)) (x y : X d l) {q : ℝ}
    (hq : 0 < q) (hJ : q * ((J:ℝ)+1) ≤ 1/4) :
    (if ∃ j : ℕ, j ≤ J ∧ ((σ : X d l → X d l)^[j] x = y ∨
      (σ : X d l → X d l)^[j] y = x) then (1:ℝ) else 0) ≤
      2 * hitWeightTo σ {x} (1-q) y + 2 * hitWeightTo σ⁻¹ {x} (1-q) y := by
  have hq1 : q ≤ 1 := by nlinarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) J)]
  have ha := wt_nonneg σ x y hq1
  have hb := wt_nonneg σ⁻¹ x y hq1
  split
  · next ht =>
      obtain ⟨j,hj,hxy|hyx⟩ := ht
      · have hinv : (⇑(σ⁻¹))^[j] y = x := by
          rw [← Equiv.Perm.coe_pow, inv_pow, ← hxy, ← Equiv.Perm.coe_pow]
          exact (σ ^ j).symm_apply_apply x
        linarith [wt_ge σ⁻¹ x y hq hJ hj hinv]
      · linarith [wt_ge σ x y hq hJ hj hyx]
  · linarith

lemma occ_mean {d l J : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x y : X d l) {q : ℝ}
    (hq : 0 < q) (hJ : q * ((J:ℝ)+1) ≤ 1/4) :
    avg d l β (fun σ => if ∃ j : ℕ, j ≤ J ∧ ((σ : X d l → X d l)^[j] x = y ∨
      (σ : X d l → X d l)^[j] y = x) then (1:ℝ) else 0) ≤
    4 * avg d l β (fun σ => hitWeightTo σ {x} (1-q) y) := by
  refine (avg_mono d l β hβ _ _ (fun σ => two_dir σ x y hq hJ)).trans ?_
  rw [avg_add, avg_mul_const, avg_mul_const,
    avg_inv d l β (fun σ => hitWeightTo σ {x} (1-q) y)]
  exact le_of_eq (by ring)

lemma occ_sum {d l J : ℕ} {β : ℝ} (hβ : 0 ≤ β) (x : X d l) (S : Finset (X d l))
    {q : ℝ} (hq : 0 < q) (hJ : q * ((J:ℝ)+1) ≤ 1/4) :
    (∑ y ∈ S, avg d l β (fun σ => if ∃ j : ℕ, j ≤ J ∧ ((σ : X d l → X d l)^[j] x = y ∨
      (σ : X d l → X d l)^[j] y = x) then (1:ℝ) else 0)) ≤
    1 + 4 * ∑ y ∈ S.erase x, avg d l β (fun σ => hitWeightTo σ {x} (1-q) y) := by
  let F := fun y => avg d l β (fun σ => if ∃ j : ℕ, j ≤ J ∧ ((σ : X d l → X d l)^[j] x = y ∨
      (σ : X d l → X d l)^[j] y = x) then (1:ℝ) else 0)
  have h : (∑ y ∈ S, F y) ≤ 1 + ∑ y ∈ S.erase x, F y := by
    by_cases hx : x ∈ S
    · rw [← Finset.add_sum_erase S F hx]
      exact add_le_add_left (avg_le_const d l β 1 hβ _ (fun σ => by split <;> norm_num)) _
    · rw [Finset.erase_eq_of_notMem hx]
      linarith
  refine h.trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => occ_mean hβ x y hq hJ

open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase

lemma occ_disc {d l r J : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hr : 0 < r) {q : ℝ}
    (hq : 0 < q) (hJ : q * ((J:ℝ)+1) ≤ 1/4) (x z : X d l) (C A : ℝ)
    (H : ∀ᶠ N : ℕ in Filter.atTop, (1 / (r:ℝ)^d) *
      ∑ y ∈ (box d l z r).erase x, sHit d l N (β / (N:ℝ)) q y x ≤ C * A) :
    (∑ y ∈ box d l z r, avg d l β (fun σ => if ∃ j : ℕ, j ≤ J ∧
      ((σ : X d l → X d l)^[j] x = y ∨ (σ : X d l → X d l)^[j] y = x)
      then (1:ℝ) else 0)) ≤ 1 + 4 * (r:ℝ)^d * C * A := by
  have hlim : Filter.Tendsto (fun N : ℕ =>
      (1 / (r:ℝ)^d) * ∑ y ∈ (box d l z r).erase x, sHit d l N (β / (N:ℝ)) q y x)
      Filter.atTop (nhds ((1 / (r:ℝ)^d) * ∑ y ∈ (box d l z r).erase x,
        avg d l β (fun σ => hitWeightTo σ {x} (1-q) y))) := by
    apply Filter.Tendsto.const_mul
    apply tendsto_finsetSum
    intro y _
    exact tendsto_discAvg_avg d l β hβ (fun σ => hitWeightTo σ {x} (1-q) y)
  have h := le_of_tendsto hlim H
  have hrp : 0 < (r:ℝ)^d := by positivity
  rw [one_div, inv_mul_le_iff₀ hrp] at h
  refine (occ_sum hβ x (box d l z r) hq hJ).trans ?_
  rw [show 4 * (r:ℝ)^d * C * A = 4 * ((r:ℝ)^d * (C * A)) by ring]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5

lemma occ_fin {d l r J : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l+3) (hlo : 2 * b0_coarse d β ≤ r) (hhi : r ≤ l+3)
    {q : ℝ} (hloq : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q)
    (hq : 0 < q) (hJ : q * ((J:ℝ)+1) ≤ 1/4) (x z : X d l) :
    (∑ y ∈ box d l z r, avg d l β (fun σ => if ∃ j : ℕ, j ≤ J ∧
      ((σ : X d l → X d l)^[j] x = y ∨ (σ : X d l → X d l)^[j] y = x)
      then (1:ℝ) else 0)) ≤ 1 + 4 * (r:ℝ)^d * C_Q5 d β *
      ((r:ℝ)^(2-(d:ℝ)) + (q*(V d l:ℝ))⁻¹) := by
  have hβ0 : 0 ≤ β := by linarith [sixteen_le_β₀_Q5 d]
  have hr : 0 < r := by have := b0_coarse_ge_4 d β; omega
  have hq4 : q ≤ 1/4 := by nlinarith [mul_nonneg hq.le (Nat.cast_nonneg (α := ℝ) J)]
  refine occ_disc hβ0 hr hq hJ x z _ _ ?_
  exact Filter.eventually_atTop.mpr ⟨N_Q5 d l β r q, fun _ hN =>
    box_sHit_avg_Q5 hd hβ hL hlo hhi hloq hq4 hN z x⟩

end UshaBox

namespace UshaBox

open Filter Topology
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel

lemma limoneV {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun l : ℕ => ((l:ℝ)+1) / (V d l : ℝ)) atTop (𝓝 0) := by
  have hu : Tendsto (fun l : ℕ => (1:ℝ)/((l:ℝ)+3)) atTop (𝓝 0) := by
    simp only [one_div]
    apply Tendsto.inv_tendsto_atTop
    exact tendsto_atTop_add_const_right atTop (3:ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun l => by positivity) (fun l => ?_) hu
  have hV : 0 < (V d l : ℝ) := by exact_mod_cast V_pos d l
  rw [div_le_div_iff₀ hV (by positivity), one_mul]
  unfold V
  push_cast
  calc
    _ ≤ ((l:ℝ)+3)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) l]
    _ ≤ ((l:ℝ)+3)^d := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by omega)

lemma limitV {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun l : ℕ => (l : ℝ) / (V d l : ℝ)) atTop (𝓝 0) := by
  exact squeeze_zero (fun l => by positivity)
    (fun l => div_le_div_of_nonneg_right (by linarith) (by positivity)) (limoneV hd)

noncomputable def ql (l : ℕ) : ℝ := 1 / (4*((l:ℝ)+1))

lemma limitqV {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun l : ℕ => (ql l * (V d l : ℝ))⁻¹) atTop (𝓝 0) := by
  have h := (limoneV hd).const_mul (4:ℝ)
  rw [mul_zero] at h
  apply h.congr
  intro l
  simp only [ql, div_eq_mul_inv, mul_inv, inv_inv, mul_assoc, one_mul]

lemma qJ (l : ℕ) : 0 < ql l ∧ ql l * ((l:ℝ)+1) ≤ 1/4 := by
  unfold ql
  constructor
  · positivity
  · exact le_of_eq (by field_simp)

lemma q_event {d : ℕ} (hd : 3 ≤ d) (B : ℝ) :
    ∀ᶠ l : ℕ in atTop, B / (V d l : ℝ) ≤ ql l ∧
      B / (V d l : ℝ) ≤ 1/(4*(l:ℝ)) ∧ l ≤ V d l := by
  have h := (limitqV hd).const_mul B
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with l hl hl1
  have hlp : 0 < (l:ℝ) := by exact_mod_cast hl1
  have hVp : 0 < (V d l : ℝ) := by exact_mod_cast V_pos d l
  have hq := (qJ l).1
  have hB : B / (V d l : ℝ) ≤ ql l := by
    change B * (ql l * (V d l : ℝ))⁻¹ < 1 at hl
    rw [← div_eq_mul_inv, div_lt_iff₀ (mul_pos hq hVp), one_mul] at hl
    exact (div_le_iff₀ hVp).mpr hl.le
  refine ⟨hB, hB.trans ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · exact (show l ≤ l + 3 by omega).trans (Nat.le_self_pow (by omega) _)

end UshaBox

namespace UshaUnif

open Conjectures.EdgePublic.TothIntermediateArcExclusion
open CoarseDirtyTail CoarseGeometry CoarseDetours CoarseCapacity DetourFlowEnergy
open SparsityBootstrapBase SparsityBootstrap BoxVarianceAssign BoxVarianceAvg BoxVarianceQ5
open CycleWindowQ14 IntermediateArcQ30

-- The uniform envelopes are those of IntermediateArcQ30, §15.10.
-- We compare each summand with C_Q5_abs at the same coarse scale.
lemma C_abs_uniform {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M)
    (b : ℕ) : C_Q5_abs d b β ≤ C_Q5_abs_up d b M := by
  have hβ : 0 < β := by linarith
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (3 : ℝ) < 2 * d := by linarith
  have hp : (0 : ℝ) < 2 * d := by linarith
  have hu : 0 < 1 - 3 / (2 * (d : ℝ)) := sub_pos.mpr ((div_lt_one hp).mpr h2)
  have hv : 1 - 3 / (2 * (d : ℝ)) < 1 - 1 / (2 * (d : ℝ)) :=
    sub_lt_sub_left (div_lt_div_of_pos_right (by norm_num) hp) _
  have hw := hu.trans hv
  have h₁ : 0 < 1 - (1 - 1 / (2 * (d : ℝ))) := by
    rw [sub_sub_cancel]
    exact one_div_pos.mpr hp
  have h₂ : 0 < (1 - 1 / (2 * (d : ℝ))) / (1 - 3 / (2 * (d : ℝ))) - 1 :=
    sub_pos.mpr ((one_lt_div hu).mpr hv)
  have hex : C_exc d b β ≤ C_exc_up d b M := by
    have hb := C_blk_pos (d := d) (by omega) b
    unfold C_exc C_exc_up
    gcongr
  have h12 : C_12 d β ≤ C_12 d 16 := by
    unfold C_12
    apply Real.rpow_le_rpow (by positivity) _ (one_div_pos.mpr hu).le
    gcongr
  unfold C_Q5_abs C_Q5_abs_up
  dsimp only
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have he := C_exc_pos (b := b) (d := d) (by omega) hβ
  have h₀ : 0 < C_12 d β := by unfold C_12; positivity
  have hm := momentConst_nonneg (C_7_pos d).le (c_7 d) (γ_7 d) (2 * d ^ 2)
  unfold C_15_4 C_15_4_up
  dsimp only
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) (by norm_num)
  · apply max_le_max le_rfl
    gcongr
  · apply max_le_max le_rfl
    gcongr

lemma C_Q5_uniform {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_Q5 d β ≤ C_Q5_up d M := by
  have hp := p_boot_pos (β := M) (by linarith)
  have hfall : p_boot M ≤ p_boot β :=
    Real.rpow_le_rpow_of_nonpos (by linarith : 0 < β) hβM (by norm_num)
  have hg := polyExpConst_pos (c_b d) (γ_b d) (2 * d - 2)
  have hmem : b0_coarse d β ∈ Finset.Icc 4 (b0_coarse d M) :=
    Finset.mem_Icc.mpr ⟨b0_coarse_ge_4 d β, b0_coarse_mono d hβM⟩
  have hpos (b : ℕ) (hb : b ∈ Finset.Icc 4 (b0_coarse d M)) : 0 ≤ C_Q5_abs_up d b M := by
    have hb4 := (Finset.mem_Icc.mp hb).1
    exact (C_Q5_abs_pos (b := b) hd (by omega) (by linarith : 1 ≤ β)).le.trans
      (C_abs_uniform hd hβ16 hβM b)
  unfold C_Q5_up
  refine le_trans (b := C_Q5_at d (b0_coarse d β) M) ?_ (Finset.single_le_sum (f := fun b => C_Q5_at d b M) ?_ hmem)
  · unfold C_Q5 C_Q5_at
    dsimp only
    refine mul_le_mul (C_abs_uniform hd hβ16 hβM _) ?_ (by positivity) (hpos _ hmem)
    gcongr
  · intro b hb
    unfold C_Q5_at
    dsimp only
    exact mul_nonneg (hpos b hb) (by positivity)

lemma C_win_uniform {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hβ16 : 16 ≤ β) (hβM : β ≤ M) :
    C_win d β ≤ C_win_up d M := by
  have h₁ : C_Q14 d β ≤ C_Q14_up d M :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (C_Q5_uniform hd hβ16 hβM) (by norm_num)))
  have h₂ := b0_coarse_mono d hβM
  have h₃ := c_cal_pos d
  unfold C_win C_win_up
  gcongr

lemma smallPhi {d : ℕ} : ∃ A : ℝ, 0 < A ∧
    ∀ n : ℕ, n < 4 → 1 ≤ A * Φ_fn d (n : ℝ) := by
  let c := fun n : ℕ => (Φ_fn d (n : ℝ))⁻¹
  have hc (n : ℕ) : 0 ≤ c n := (inv_pos.mpr (Φ_fn_pos d (Nat.cast_nonneg n))).le
  let s := ∑ i ∈ Finset.range 4, c i
  have hs : 0 ≤ s := Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨1 + s, by positivity, fun n hn => ?_⟩
  have hl : c n ≤ s := Finset.single_le_sum (fun i _ => hc i) (Finset.mem_range.mpr hn)
  have ht := Φ_fn_pos d (Nat.cast_nonneg n)
  calc
    1 = c n * Φ_fn d (n : ℝ) := (inv_mul_cancel₀ ht.ne').symm
    _ ≤ (1 + s) * Φ_fn d (n : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) ht.le

lemma box_cancel {d r : ℕ} (hr : 1 ≤ r) (C : ℝ) (hC : 0 ≤ C) :
    1 + 4 * (r : ℝ)^d * C * ((r : ℝ)^(2 - (d : ℝ)) + 0) ≤
      (1 + 4 * C) * (r : ℝ)^2 := by
  have h : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hp := zero_lt_one.trans_le h
  have he : (r : ℝ)^d * (r : ℝ)^(2 - (d : ℝ)) = (r : ℝ)^2 := by
    rw [Real.rpow_sub hp, Real.rpow_natCast, Real.rpow_two, mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
  rw [add_zero, add_mul, one_mul]
  refine add_le_add (one_le_pow₀ h) ?_
  calc
    _ = 4 * C * ((r : ℝ)^d * (r : ℝ)^(2 - (d : ℝ))) := by ring
    _ ≤ 4 * C * (r : ℝ)^2 := mul_le_mul_of_nonneg_left he.le (by positivity)

lemma tiny_box {d r : ℕ} (hr : 1 ≤ r) {M β : ℝ} (hβ : 16 ≤ β) (hβM : β ≤ M)
    (h : r < 2 * b0_coarse d β) : (r : ℝ)^d ≤ ((2 * (b0_coarse d M : ℝ))^d) * (r : ℝ)^2 := by
  have _hM := hβ.trans hβM
  have h₁ : (r : ℝ) ≤ 2 * (b0_coarse d M : ℝ) := by
    exact_mod_cast (h.le.trans (Nat.mul_le_mul_left 2 (b0_coarse_mono d hβM)))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg r) h₁ d).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hr)))

end UshaUnif

namespace UshaFinite
open MeasureTheory Filter Topology
open scoped Classical

lemma eventual_sum {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Finset ι) (E : ι → Set Ω) (F : ℕ → ι → Set Ω) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a))
    (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, ω ∈ E i → ∀ᶠ l in atTop, ω ∈ F l i)
    (hf : ∀ᶠ l in atTop, ∑ i ∈ s, μ.real (F l i) ≤ u l) :
    ∑ i ∈ s, μ.real (E i) ≤ a := by
  let G (i : ι) (N : ℕ) := ⋂ l ≥ N, F l i
  have monoG (i : ι) : Monotone (G i) := by
    intro N M hNM ω hω
    exact Set.mem_iInter₂.mpr fun l hl => Set.mem_iInter₂.mp hω l (hNM.trans hl)
  have limG (i : ι) :
      Tendsto (fun N => μ.real (G i N)) atTop (𝓝 (μ.real (⋃ N, G i N))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (monoG i))
  have sub (i : ι) (hi : i ∈ s) : μ.real (E i) ≤ μ.real (⋃ N, G i N) := by
    apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [h i hi] with ω hω
    intro he
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω he)
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iInter₂.mpr hN⟩
  refine (Finset.sum_le_sum sub).trans ?_
  refine le_of_tendsto_of_tendsto (tendsto_finsetSum s (fun i _ => limG i)) hu ?_
  filter_upwards [hf] with l hl
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hl
  exact measureReal_mono fun ω hw => Set.mem_iInter₂.mp hw l le_rfl

lemma eventual_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : Set Ω) (F : ℕ → Set Ω) {u : ℕ → ℝ} {a : ℝ}
    (hu : Tendsto u atTop (𝓝 a))
    (h : ∀ᵐ ω ∂μ, ω ∈ E → ∀ᶠ l in atTop, ω ∈ F l)
    (hf : ∀ᶠ l in atTop, μ.real (F l) ≤ u l) :
    μ.real E ≤ a := by
  simpa only [Finset.sum_singleton] using
    (eventual_sum μ ({0} : Finset ℕ) (fun _ => E) (fun l _ => F l)
      hu (fun _ _ => h) (by simpa only [Finset.sum_singleton] using hf))

lemma prob_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Set Ω) : μ.real A ≤ 1 := by
  simpa [measureReal_def] using (measureReal_mono (μ := μ) (Set.subset_univ A))

end UshaFinite

namespace UshaRed

open TothCapstone Filter
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel

lemma emb_event {d : ℕ} (x : Lat d) : ∀ᶠ l : ℕ in atTop, emb (red (l+3) x) = x := by
  obtain ⟨r, hr⟩ := Finite.exists_le (fun j => (x j).natAbs)
  filter_upwards [eventually_ge_atTop (2*r)] with l hl
  apply emb_red_of_natAbs_lt
  intro j
  have := hr j
  omega

def latBox {d : ℕ} (z : Lat d) (r : ℕ) :=
  Fintype.piFinset (fun i => Finset.Ico (z i) (z i + (r:ℤ)))

lemma card_latBox {d : ℕ} (z : Lat d) (r : ℕ) : (latBox z r).card = r^d := by
  simp [latBox, Fintype.card_piFinset, Int.card_Ico]

lemma sum_box {d l r : ℕ} (z : Lat d) (hr : r ≤ l+3)
    (he : ∀ y ∈ latBox z r, emb (red (l+3) y) = y)
    (f : X d l → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ latBox z r, f (red (l+3) y) ≤ ∑ y ∈ box d l (red (l+3) z) r, f y := by
  have hinj : Set.InjOn (red (l+3)) (↑(latBox z r) : Set (Lat d)) := by
    intro x hx y hy hxy
    exact (he x hx).symm.trans ((congrArg emb hxy).trans (he y hy))
  rw [← Finset.sum_image hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hf y)
  intro v hv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  intro i
  have hi := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hy) i)
  change ((y i : ZMod (l+3)) - (z i : ZMod (l+3))).val < r
  have hh : y i - z i = (((y i - z i).toNat) : ℤ) := by omega
  rw [← Int.cast_sub, hh, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
  omega

lemma iter_red {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d) {Ω : Type}
    {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (j : ℕ) (x : Lat d) :
    ∀ᶠ l : ℕ in atTop,
      ((contTorusPerm bells β (l+3) hd ω : X d l → X d l)^[j]) (red (l+3) x) =
        red (l+3) (((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[j]) x) := by
  obtain ⟨L, hL⟩ := eventually_iterate_fTor_eq_πInf hβ hd hRange hGood j x
  filter_upwards [emb_event x, eventually_ge_atTop L] with l hx hl
  have ht := liftTorPerm_iterate_emb (l+3) (contTorusPerm bells β (l+3) hd ω) j (red (l+3) x)
  rw [hx, ← fTor_eq_lift bells β hd (by omega : 2 ≤ l+3) ω, hL (l+3) (by omega)] at ht
  exact ((congrArg (red (l+3)) ht).trans (red_emb _)).symm

end UshaRed

namespace UshaTail
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

lemma tail_le {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
    (hβ : 0 < β) (hdp : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (ν : Ω → Equiv.Perm (Lat d)) (hν : ∀ᵐ ω ∂μ, ν ω = πInf bells β hβ hdp hRange ω)
    (n : ℕ) (hn : 4 ≤ n) :
    μ.real {ω | ¬ (∀ k : ℕ, 0 < k → ((ν ω : Lat d → Lat d)^[k]) 0 ≠ 0) ∧
        ∀ j : ℕ, 0 < j → j < n → ((ν ω : Lat d → Lat d)^[j]) 0 ≠ 0} ≤
      C_win d β * Φ_fn d n := by
  let P (l : ℕ) (σ : Equiv.Perm (X d l)) :=
    n ≤ len d l σ (red (l+3) 0) ∧ len d l σ (red (l+3) 0) ≤ l
  let F (l : ℕ) := {ω | P l (contTorusPerm bells β (l+3) hdp ω)}
  have hlim : Tendsto (fun l : ℕ => C_win d β * (Φ_fn d n + (l:ℝ) / (V d l:ℝ)))
      atTop (𝓝 (C_win d β * Φ_fn d n)) := by
    simpa only [add_zero] using
      ((limitV hd).const_add (Φ_fn d n)).const_mul (C_win d β)
  refine eventual_one μ _ F hlim ?_ ?_
  · have hg : ∀ᵐ ω ∂μ, ω ∈ GoodInf bells β :=
      ae_iff.mpr (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois)
    filter_upwards [hg, hν] with ω hω hw
    rintro ⟨hret,hshort⟩
    rw [hw] at hret hshort
    push Not at hret
    obtain ⟨j,hj,hj0⟩ := hret
    let w (i : Fin n) := ((πInf bells β hβ hdp hRange ω : Lat d → Lat d)^[i.val]) 0
    have he : ∀ᶠ l : ℕ in atTop, ∀ i : Fin n, emb (red (l+3) (w i)) = w i :=
      eventually_all.mpr fun i => emb_event (w i)
    have hi : ∀ᶠ l : ℕ in atTop, ∀ i : Fin n,
        ((contTorusPerm bells β (l+3) hdp ω : X d l → X d l)^[i.val]) (red (l+3) 0) =
          red (l+3) (w i) :=
      eventually_all.mpr fun i => iter_red hβ hdp hRange hω i.val 0
    filter_upwards [eventually_ge_atTop j, iter_red hβ hdp hRange hω j 0,
      emb_event (0 : Lat d), he, hi] with l hl hjl he0 hel hil
    let σ := contTorusPerm bells β (l+3) hdp ω
    let x := red (l+3) (0 : Lat d)
    obtain ⟨hpos,_,hback,hmin⟩ := len_spec d l σ x
    change n ≤ len d l σ x ∧ len d l σ x ≤ l
    constructor
    · by_contra! hlt
      let i : Fin n := ⟨len d l σ x, hlt⟩
      have hh : red (l+3) (w i) = x := (hil i).symm.trans hback
      exact hshort _ hpos hlt ((hel i).symm.trans ((congrArg emb hh).trans he0))
    · by_contra! hlt
      rw [hj0] at hjl
      exact hmin j hj (hl.trans_lt hlt) hjl
  · filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (L₀_Q5 d β),
      q_event hd (B_boot d β * (k_boot d β : ℝ))] with l hnl hL hq
    refine (UshaSlice.event_le hβ hdp μ bells hRange hMeas hPois l (P l)).trans ?_
    have heq : (fun σ => @ite ℝ (P l σ) (Classical.propDecidable (P l σ)) 1 0) =
        (fun σ => if n ≤ len d l σ (red (l+3) 0) ∧ len d l σ (red (l+3) 0) ≤ l
          then (1:ℝ) else 0) := by
      funext σ
      by_cases h : P l σ
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    refine (congrArg (TothDust.avg d l β) heq).le.trans ?_
    exact prob_cycle_window_le hd hb (show L₀_Q5 d β ≤ l+3 by omega)
      hn hnl hq.2.2 hq.2.1 (red (l+3) 0)

end UshaTail

namespace UshaTail
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

lemma prob_by_avg {d : ℕ} {β : ℝ} (hβ : 0 < β) (hdp : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (l : ℕ) (P : Equiv.Perm (X d l) → Prop) [DecidablePred P] :
    μ.real {ω | P (contTorusPerm bells β (l+3) hdp ω)} ≤
      avg d l β (fun σ => if P σ then (1:ℝ) else 0) := by
  refine (UshaSlice.event_le hβ hdp μ bells hRange hMeas hPois l P).trans ?_
  have e : (fun σ => @ite ℝ (P σ) (Classical.propDecidable (P σ)) 1 0) =
      (fun σ => if P σ then (1:ℝ) else 0) := by
    funext σ
    by_cases h : P σ
    · exact (ite_eq_left h).trans (ite_eq_left h).symm
    · exact (ite_eq_right h).trans (ite_eq_right h).symm
  exact (congrArg (TothDust.avg d l β) e).le

lemma large_box_le {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
    (hβ : 0 < β) (hdp : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (ν : Ω → Equiv.Perm (Lat d)) (hν : ∀ᵐ ω ∂μ, ν ω = πInf bells β hβ hdp hRange ω)
    (x z : Lat d) (r : ℕ) (hr : 1 ≤ r) (hlo : 2*b0_coarse d β ≤ r) :
    (∑ y ∈ latBox z r, μ.real {ω | ∃ j : ℕ,
      ((ν ω : Lat d → Lat d)^[j]) x = y ∨ ((ν ω : Lat d → Lat d)^[j]) y = x}) ≤
    (1 + 4 * C_Q5 d β) * (r:ℝ)^2 := by
  let P (l : ℕ) (y : X d l) (σ : Equiv.Perm (X d l)) := ∃ j : ℕ, j ≤ l ∧
      ((σ : X d l → X d l)^[j] (red (l+3) x) = y ∨ (σ : X d l → X d l)^[j] y = red (l+3) x)
  let F (l : ℕ) (y : Lat d) := {ω | P l (red (l+3) y) (contTorusPerm bells β (l+3) hdp ω)}
  let u (l : ℕ) := 1 + 4 * (r:ℝ)^d * C_Q5 d β *
    ((r:ℝ)^(2-(d:ℝ)) + (ql l * (V d l:ℝ))⁻¹)
  have hlim : Tendsto u atTop (𝓝 (1 + 4 * (r:ℝ)^d * C_Q5 d β * ((r:ℝ)^(2-(d:ℝ)) + 0))) :=
    (((limitqV hd).const_add _).const_mul _).const_add _
  have h16 : 16 ≤ β := (sixteen_le_β₀_Q5 d).trans hb
  have hC : 0 ≤ C_Q5 d β := (C_Q5_pos hd (by linarith)).le
  refine le_trans (eventual_sum μ (latBox z r) _ F hlim ?_ ?_) (box_cancel hr _ hC)
  · intro y _
    have hg : ∀ᵐ ω ∂μ, ω ∈ GoodInf bells β :=
      ae_iff.mpr (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois)
    filter_upwards [hg, hν] with ω hω hw
    rintro ⟨j,hj⟩
    rw [hw] at hj
    filter_upwards [eventually_ge_atTop j, iter_red hβ hdp hRange hω j x,
      iter_red hβ hdp hRange hω j y] with l hl hx hy
    refine ⟨j,hl,?_⟩
    exact hj.imp (fun h => hx.trans (congrArg (red (l+3)) h))
      (fun h => hy.trans (congrArg (red (l+3)) h))
  · have hem : ∀ᶠ l : ℕ in atTop, ∀ y ∈ latBox z r, emb (red (l+3) y) = y :=
      (eventually_all_finite (latBox z r).finite_toSet).mpr fun y _ => emb_event y
    filter_upwards [eventually_ge_atTop r, eventually_ge_atTop (L₀_Q5 d β), hem,
      q_event hd (B_boot d β * (k_boot d β : ℝ))] with l hl hL he hq
    let g (y : X d l) := μ.real {ω | P l y (contTorusPerm bells β (l+3) hdp ω)}
    have hhi : r ≤ l+3 := by omega
    refine (sum_box z hhi he g (fun _ => measureReal_nonneg)).trans ?_
    refine le_trans ?_ (occ_fin hd hb (show L₀_Q5 d β ≤ l+3 by omega) hlo hhi
      hq.1 (qJ l).1 (qJ l).2 (red (l+3) x) (red (l+3) z))
    refine Finset.sum_le_sum fun y _ => ?_
    exact prob_by_avg hβ hdp μ bells hRange hMeas hPois l
      (fun σ => ∃ j : ℕ, j ≤ l ∧ ((σ : X d l → X d l)^[j] (red (l+3) x) = y ∨
        (σ : X d l → X d l)^[j] y = red (l+3) x))

end UshaTail

open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail

theorem Conjectures.EdgePublic.TothFiniteTailAndOccupation : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C : ℝ, 0 < C ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))

(∀ n : ℕ, 1 ≤ n → (μ {ω | ¬ free ω 0 ∧ ∀ j : ℕ, 0 < j → j < n → orbit ω j 0 ≠ 0}).toReal ≤ C*Φ n) ∧
∀ (x z : X) (r : ℕ), 1 ≤ r →
let B := Fintype.piFinset (fun i => Finset.Ico (z i) (z i + (r:ℤ)))
(∑ y ∈ B, (μ {ω | ∃ j : ℕ, orbit ω j x = y ∨ orbit ω j y = x}).toReal) ≤ C*(r:ℝ)^2)) := by
  classical
  intro d hd
  have hd₀ : 0 < d := by omega
  refine ⟨β₀_Q5 d, by linarith [sixteen_le_β₀_Q5 d], ?_⟩
  intro M _hM
  obtain ⟨A, hA, hsmall⟩ := smallPhi (d := d)
  let W := (2 * (b0_coarse d M : ℝ)) ^ d
  let C := max (max A (C_win_up d M)) (max W (1 + 4 * C_Q5_up d M))
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hwC : C_win_up d M ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hWC : W ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hQC : 1 + 4 * C_Q5_up d M ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hA.trans_le hAC, ?_⟩
  intro β hb hβM
  have h16 : 16 ≤ β := (sixteen_le_β₀_Q5 d).trans hb
  have hβ : 0 < β := by linarith
  dsimp only
  intro Ω m μ hp bells hRange hMeas hPois π _hπ hspec
  have hagree : ∀ᵐ ω ∂μ, π β ω = πInf bells β hβ hd₀ hRange ω :=
    ae_iff.mpr (ae_eq_πInf_of_frozen_spec hβ hd₀ μ bells hRange hMeas hPois π
      (hspec β hβ.le le_rfl))
  constructor
  · intro n _hn
    have hφ := (Φ_fn_pos d (Nat.cast_nonneg (α := ℝ) n)).le
    by_cases hn : 4 ≤ n
    · exact (tail_le hd hb hβ hd₀ μ bells hRange hMeas hPois (π β) hagree n hn).trans
        (mul_le_mul_of_nonneg_right ((C_win_uniform hd h16 hβM).trans hwC) hφ)
    · exact (prob_one μ _).trans ((hsmall n (by omega)).trans
        (mul_le_mul_of_nonneg_right hAC hφ))
  · intro x z r hr
    have hs : 0 ≤ (r:ℝ)^2 := sq_nonneg _
    by_cases hlo : 2 * b0_coarse d β ≤ r
    · have hQC' : 1 + 4 * C_Q5 d β ≤ C := by
        have hq := C_Q5_uniform hd h16 hβM
        linarith only [hq,hQC]
      exact (large_box_le hd hb hβ hd₀ μ bells hRange hMeas hPois (π β) hagree
        x z r hr hlo).trans (mul_le_mul_of_nonneg_right hQC' hs)
    · refine le_trans ?_ ((tiny_box (d := d) hr h16 hβM (by omega)).trans
        (mul_le_mul_of_nonneg_right hWC hs))
      calc
        _ ≤ ∑ _y ∈ latBox z r, (1:ℝ) := Finset.sum_le_sum fun _ _ => prob_one μ _
        _ = (r:ℝ)^d := by simp [card_latBox]
