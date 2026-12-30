import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
import Conjectures.EdgePublic.TothFiniteLengthTotalVariation.TotalVariationMain
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork

/- Couple the two times on a common family of clocks. Positive first hits after
   the cutoff are bounded on the torus and transferred by almost sure local
   convergence. For early hits we bound the probability of a changed trajectory.
   The same two estimates work in both directions along the distinguished edge. -/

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

end UshaTail

namespace UshaNear

open TothCapstone MeasureTheory
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open scoped Classical

/- Use the public path and interior-trajectory lemmas of
TothFiniteLengthTotalVariation.InfiniteVolume.  A forbidden chronological
walk of length n from the present site leaves a forbidden walk of length
n-1 after a jump.  This tracks the radius without enumerating jump times. -/

def chain {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (ω : Ω)
    (x : Lat d) (a : ℝ) (n : ℕ) : Prop :=
  ∃ (u : Fin n → Fin d × Bool) (t : Fin n → ℝ),
    StrictMono t ∧ (∀ i, a < t i) ∧ ∀ i, t i ∈ bells (chronWalkEdge x u i) ω

lemma chain_prepend {d n : ℕ} {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    {ω : Ω} {x : Lat d} {a b : ℝ} {e : Fin d × Bool}
    (hab : a < b) (hb : b ∈ bells (latStepEdge x e) ω)
    (hh : chain bells ω (latStep x e) b n) : chain bells ω x a (n+1) := by
  obtain ⟨u,t,ht,hb',hs⟩ := hh
  let v : Fin (n+1) → Fin d × Bool := Fin.cons e u
  have hwalk (j : ℕ) (hj : j ≤ n) : walkPos x v (j+1) = walkPos (latStep x e) u j := by
    induction j with
    | zero => simp [walkPos, v]
    | succ j ih =>
      have hidx : v ⟨j+1, by omega⟩ = u ⟨j, by omega⟩ := by
        exact Fin.cons_succ (α := fun _ : Fin (n+1) => Fin d × Bool) e u ⟨j, by omega⟩
      rw [walkPos, dite_eq_left (by omega), ih (by omega), hidx, walkPos, dite_eq_left (by omega)]
  refine ⟨v, Fin.cons b t, Fin.strictMono_cons.mpr ⟨hb', ht⟩, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa using hab
    | succ i => simpa using hab.trans (hb' i)
  · intro i
    cases i using Fin.cases with
    | zero => simpa [chronWalkEdge, v, walkPos] using hb
    | succ i =>
      simp only [chronWalkEdge, Fin.val_succ, hwalk i.val i.isLt.le, Fin.cons_succ]
      simpa [chronWalkEdge, v] using hs i

lemma advance {d L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) {b : ℝ} (hb : b ∈ allTorTimes bells L ω)
    (v : Tor d L) (hint : ∀ j, (emb v j).natAbs + 1 < L/2) :
    timeSwap bells L ω b v = v ∨
      ∃ e : Fin d × Bool, emb (timeSwap bells L ω b v) = latStep (emb v) e ∧
        b ∈ bells (latStepEdge (emb v) e) ω := by
  obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp hb
  have hu : ∀ f : TorEdge d L, b ∈ bells (embEdge f) ω → f = e := by
    intro f hf
    by_contra hfe
    have hne : embEdge f ≠ embEdge e := fun h => hfe (embEdge_injective h)
    exact Finset.disjoint_left.mp (disjoint_bells_of_not_mem_SimulSet hβ hRange hGood.1 hne) hf he
  rw [timeSwap_eq_of_unique he hu]
  obtain ⟨hl, hr⟩ := interior_torEdge_swap hint (e := e)
  rw [red_emb] at hl hr
  by_cases hp : v = e.1
  · obtain ⟨hp₁, hp₂, _⟩ := hl hp
    exact Or.inr ⟨(e.2,true), by rw [hp, Equiv.swap_apply_left, ← hp, hp₂], hp₁ ▸ he⟩
  by_cases hp' : v = torTip e
  · obtain ⟨hp₁, hp₂, _⟩ := hr hp'
    exact Or.inr ⟨(e.2,false), by rw [hp', Equiv.swap_apply_right, ← hp', hp₂], hp₁ ▸ he⟩
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne hp hp')

lemma inside {d L k R : ℕ} [NeZero L] {β : ℝ} (hβ : 0 < β)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (x : Lat d)
    (hx : ∀ j, (x j).natAbs ≤ R) (hL : 2*(R+k+3) ≤ L)
    (hshort : ω ∉ ⋃ n, FwdPathDyadic bells β x k n) :
    ∀ i ≤ ((allTorTimes bells L ω).sort (· ≤ ·)).length,
      ∀ j, (emb (torTraj bells L ω (red L x) i) j).natAbs ≤ R+k := by
  let ts := (allTorTimes bells L ω).sort (· ≤ ·)
  let v := torTraj bells L ω (red L x)
  have hsort : ts.Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hmem (i : ℕ) (hi : i < ts.length) : ts[i] ∈ allTorTimes bells L ω :=
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hbound (i : ℕ) (hi : i ≤ ts.length) :
      ∃ (a : ℝ) (m : ℕ), (∀ h : i < ts.length, a < ts[i]) ∧
        (∀ j, (emb (v i) j).natAbs + m ≤ R+k) ∧ ¬chain bells ω (emb (v i)) a m := by
    induction i with
    | zero =>
      have hzero : emb (v 0) = x := emb_red_of_natAbs_lt (fun j => by have := hx j; omega)
      rw [hzero]
      refine ⟨0,k,?_,fun j => Nat.add_le_add_right (hx j) k, ?_⟩
      · intro h
        obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp (hmem 0 h)
        exact (hRange _ ω _ he).1
      · rintro ⟨u,t,ht,_,hb⟩
        exact hshort (mem_iUnion_FwdPathDyadic_of_chain hβ hRange u t ht hb)
    | succ i ih =>
      obtain ⟨a,m,ha,hm,hno⟩ := ih (by omega)
      have hii : i < ts.length := hi
      have hlater (h : i+1 < ts.length) : ts[i] < ts[i+1] :=
        List.pairwise_iff_getElem.mp hsort i (i+1) hii h (Nat.lt_succ_self _)
      have hstep : v (i+1) = timeSwap bells L ω ts[i] (v i) := torTraj_succ _ _ _ _ hii
      rw [hstep]
      rcases advance hβ hRange hGood (hmem i hii) (v i) (fun j => by have := hm j; omega)
          with stay | ⟨e,move,hbell⟩
      · rw [stay]
        exact ⟨a,m,fun h => (ha hii).trans (hlater h), hm, hno⟩
      rw [move]
      cases m with
      | zero =>
        exact False.elim <| hno ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ m =>
        refine ⟨ts[i],m,hlater,?_,fun h => hno (chain_prepend (ha hii) hbell h)⟩
        intro j
        have hj := hm j
        by_cases he : j = e.1
        · subst j
          unfold latStep
          rw [Function.update_self]
          split <;> omega
        · unfold latStep
          rw [Function.update_of_ne he]
          omega
  intro i hi j
  obtain ⟨_,_,_,hs,_⟩ := hbound i hi
  exact (Nat.le_add_right _ _).trans (hs j)

lemma oneRound {d L k R : ℕ} [NeZero L] {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β) (x : Lat d)
    (hx : ∀ j, (x j).natAbs ≤ R) (hL : 2*(R+k+3) ≤ L)
    (hshort : ω ∉ ⋃ n, FwdPathDyadic bells β x k n) :
    emb (contTorusPerm bells β L hd ω (red L x)) = πInf bells β hβ hd hRange ω x ∧
      ∀ j, (πInf bells β hβ hd hRange ω x j).natAbs ≤ R+k := by
  have hall := inside hβ hRange hGood x hx hL hshort
  have hx' : emb (red L x) = x := emb_red_of_natAbs_lt (fun j => by have := hx j; omega)
  have ends := endsAt_of_interior_torus_traj hβ hRange (by omega : 2 ≤ L) hGood.1
    (red L x) (fun i hi j => by have := hall i hi j; omega)
  rw [hx'] at ends
  have hres := (πInf_iff_endsAt_of_GoodInf hβ hd hRange hGood x _).mpr ends
  rw [contTorusPerm_eq_sorted_of_not_Simul hβ hRange hd hGood.1, hres]
  refine ⟨rfl, ?_⟩
  rw [← torTraj_end]
  exact hall _ le_rfl

end UshaNear

namespace UshaScale

open Conjectures.EdgePublic.TothIntermediateArcExclusion
open TorusModel CoarseDirtyTail DetourFlowEnergy SparsityBootstrapBase SparsityBootstrap
open BoxVarianceQ5 CycleWindowQ14

lemma scaledPhi {d : ℕ} (hd : 3 ≤ d) (n : ℕ) :
    Φ_fn d n = 1 / (Z_fn n)^(d-2) := by
  have he : 2 - (d : ℝ) = -((d-2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  unfold Φ_fn
  rw [he, Real.rpow_neg (Z_fn_pos (Nat.cast_nonneg n)).le, Real.rpow_natCast, one_div]

lemma ratio {k n a : ℕ} (ha : 1 ≤ a) (hkn : k ≤ n) (hn : n < (k+1)^a) :
    Z_fn n ≤ ((a+1 : ℕ) : ℝ) * Z_fn k := by
  have he := Real.exp_one_gt_two
  have hk : 1 ≤ Real.exp 1 + k := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk' : Real.exp 1 ≤ (Real.exp 1 + k)^a := by
    calc
      _ ≤ (Real.exp 1 + k)^1 := by rw [pow_one]; simp
      _ ≤ _ := pow_le_pow_right₀ hk ha
  have hn' : (n : ℝ) ≤ (Real.exp 1 + k)^a := by
    calc
      _ ≤ ((k : ℝ)+1)^a := by exact_mod_cast hn.le
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) a
  have hnlog : Real.log (Real.exp 1 + n) ≤ ((a+1 : ℕ) : ℝ) * Real.log (Real.exp 1 + k) := by
    rw [← Real.log_pow, pow_succ]
    apply Real.log_le_log (by positivity)
    calc
      _ ≤ (Real.exp 1 + k)^a * 2 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hb (t : ℕ) : 1 < Real.log (Real.exp (Real.exp 1) + t) := by
    have le := Real.log_le_log (Real.exp_pos (Real.exp 1))
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) t))
    rw [Real.log_exp] at le
    linarith
  unfold Z_fn
  rw [← mul_div_assoc]
  have hc := Real.log_pos (hb k)
  have hweak : 0 ≤ Real.log (Real.exp 1 + k) := Real.log_nonneg hk
  refine div_le_div₀ (by positivity) hnlog hc (Real.log_le_log (by linarith [hb k]) ?_)
  exact Real.log_le_log (by positivity) (by gcongr)

lemma zbound {k : ℕ} (hk : 4 ≤ k) : Z_fn k ≤ (k : ℝ)^2 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  refine (Z_fn_le_log (Nat.cast_nonneg k)).trans ((Real.log_le_self (by positivity)).trans ?_)
  nlinarith [Real.exp_one_lt_three]

end UshaScale

namespace UshaCut
open MeasureTheory

lemma close_prob {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Set Ω) {D : ℝ} (h : μ.real {ω | ¬ (ω ∈ A ↔ ω ∈ B)} ≤ D) :
    |μ.real A - μ.real B| ≤ D := by
  let E := {ω | ¬ (ω ∈ A ↔ ω ∈ B)}
  have h₁ : A ⊆ B ∪ E := fun _ ha => or_iff_not_imp_left.mpr fun hb he => hb (he.mp ha)
  have h₂ : B ⊆ A ∪ E := fun _ hb => or_iff_not_imp_left.mpr fun ha he => ha (he.mpr hb)
  have ha := (measureReal_mono (μ := μ) h₁).trans (measureReal_union_le _ _)
  have hb := (measureReal_mono (μ := μ) h₂).trans (measureReal_union_le _ _)
  change μ.real E ≤ D at h
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

end UshaCut

namespace UshaPair

open Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.Rank1Det
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowPrep
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CyclicFourierFejer
open scoped Classical

lemma vertex {d l : ℕ} (σ : Equiv.Perm (X d l)) (q : ℝ) (x : X d l) :
    (∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
      (1-q)^len d l σ x := by
  have h := sum_softWeight_subset_blockedSeam d l σ {x} q
  have hc : (permCycles σ).filter (fun C => ¬ Disjoint C ({x} : Finset (X d l))) =
      {cycleFinset σ x} := by
    simp only [disjoint_singleton_right, not_not]
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨mem_filter.mpr ⟨mem_image.mpr ⟨x,mem_univ _,rfl⟩,mem_cycleFinset_self σ x⟩, ?_⟩
    intro C hC
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_filter.mp hC).1
    exact (cycleFinset_eq_of_mem σ (mem_filter.mp hC).2).symm
  rw [hc, prod_singleton, card_cycleFinset, ← len_eq_cycleLen] at h
  simpa only [singleton_subset_iff] using h

/- For the two-site inclusion-exclusion term it suffices to know its
exponent stays fixed under a change in q. -/
lemma pins {d l : ℕ} (σ : Equiv.Perm (X d l)) (q : ℝ) (x y : X d l) :
    (∑ ξ : SoftCfg d l, softWeight d l q ξ *
      (if x ∉ blockedSeam d l σ ξ ∧ y ∉ blockedSeam d l σ ξ then (1:ℝ) else 0)) =
      1 - (1-q)^len d l σ x - (1-q)^len d l σ y +
        (1-q) ^ (∑ C ∈ (permCycles σ).filter (fun C => ¬ Disjoint C {x,y}), C.card) := by
  rw [← prod_pow_eq_pow_sum, ← sum_softWeight_subset_blockedSeam,
    ← vertex σ q x, ← vertex σ q y]
  conv_rhs => lhs; lhs; lhs; rw [← sum_softWeight_eq_one d l q]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  by_cases hx : x ∈ blockedSeam d l σ ξ <;> by_cases hy : y ∈ blockedSeam d l σ ξ <;>
    simp [insert_subset_iff, hx, hy]

lemma gap {n m j : ℕ} (hn : 4 ≤ n) (hnj : n ≤ j) (hjm : j ≤ m) :
    (1:ℝ)/4 ≤ (1-1/(4*(m:ℝ)))^j - (1-1/(n:ℝ))^j := by
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : 4 ≤ (m:ℝ) := by exact_mod_cast (hn.trans (hnj.trans hjm))
  have pn : 0 < (n:ℝ) := by linarith
  have pm : 0 < (m:ℝ) := by linarith
  have q1 : 1/(n:ℝ) ≤ 1 := (div_le_one pn).mpr (by linarith)
  have q2 : 1/(4*(m:ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₁ : (1-1/(n:ℝ))^j ≤ 1/2 := by
    refine (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-1/(n:ℝ))
      (sub_le_self _ (by positivity)) hnj).trans ?_
    have hmul : 2 * (1-1/(n:ℝ))^n ≤ 1 := by
      have h := one_add_mul_le_pow (a := 1/(n:ℝ)) (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]) n
      rw [mul_one_div, div_self pn.ne', one_add_one_eq_two] at h
      refine (mul_le_mul_of_nonneg_right h (pow_nonneg (by linarith) n)).trans ?_
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by positivity) (by linarith)) (by nlinarith [sq_nonneg (1/(n:ℝ))])
    linarith
  have h₂ : (3:ℝ)/4 ≤ (1-1/(4*(m:ℝ)))^j := by
    refine le_trans ?_ (pow_le_pow_of_le_one (by linarith : 0 ≤ 1-1/(4*(m:ℝ)))
      (sub_le_self _ (by positivity)) hjm)
    rw [sub_eq_add_neg]
    refine le_trans ?_ (one_add_mul_le_pow (by linarith) m)
    apply le_of_eq
    field_simp
    ring
  linarith

lemma hit_cost {d l n m : ℕ} (hn : 4 ≤ n) (hnm : n ≤ m)
    (x y : X d l) (hxy : x ≠ y) (σ : Equiv.Perm (X d l)) :
    (if (∃ j : ℕ, n ≤ j ∧ j ≤ m ∧ ((σ : X d l → X d l)^[j]) x = y ∧
      ∀ i : ℕ, 0 < i → i < j → ((σ : X d l → X d l)^[i]) x ≠ y)
     then (1:ℝ)/4 else 0) ≤
      (F_q d l (1/(n:ℝ)) (σ * Equiv.swap x y) - F_q d l (1/(n:ℝ)) σ) -
        (F_q d l (1/(4*(m:ℝ))) (σ * Equiv.swap x y) - F_q d l (1/(4*(m:ℝ))) σ) +
      ((1-1/(4*(m:ℝ)))^len d l σ x - (1-1/(n:ℝ))^len d l σ x) +
      ((1-1/(4*(m:ℝ)))^len d l σ y - (1-1/(n:ℝ))^len d l σ y) := by
  let q := 1/(n:ℝ)
  let r := 1/(4*(m:ℝ))
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnm' : (n:ℝ) ≤ (m:ℝ) := by exact_mod_cast hnm
  have pn : 0 < (n:ℝ) := by linarith
  have pm : 0 < (m:ℝ) := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have hqr : r ≤ q := one_div_le_one_div_of_le pn (by linarith)
  have hq : q ≤ 1 := (div_le_one pn).mpr (by linarith)
  have hp (j : ℕ) : (1-q)^j ≤ (1-r)^j :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_sub_left hqr _) j
  have hw (u v : X d l) : hitWeightTo σ {v} (1-q) u ≤ hitWeightTo σ {v} (1-r) u := by
    unfold hitWeightTo
    split
    · apply hp
    · exact le_rfl
  refine le_trans (b := hitWeightTo σ {y} (1-r) x - hitWeightTo σ {y} (1-q) x) ?_ ?_
  · split
    · rename_i hj
      obtain ⟨j,hnj,hjm,hj,hearly⟩ := hj
      have hex : ∃ i : ℕ, (σ : X d l → X d l)^[i] x ∈ ({y} : Finset (X d l)) :=
        ⟨j, mem_singleton.mpr hj⟩
      have hsteps : hitStepsTo σ {y} x = j := by
        unfold hitStepsTo
        rw [dite_eq_left hex]
        refine (Nat.find_eq_iff hex).mpr ⟨mem_singleton.mpr hj, ?_⟩
        intro i hi hh
        have hh' := mem_singleton.mp hh
        cases i with
        | zero => exact hxy hh'
        | succ i => exact hearly _ (Nat.succ_pos _) hi hh'
      unfold hitWeightTo
      rw [ite_eq_left hex, ite_eq_left hex, hsteps]
      exact gap hn hnj hjm
    · exact sub_nonneg.mpr (hw x y)
  · have h₁ := (F_q_swap_identity (hr.trans hqr) hq σ hxy).1
    have h₂ := (F_q_swap_identity hr (hqr.trans hq) σ hxy).1
    rw [pins] at h₁ h₂
    have hsum := hp (∑ C ∈ (permCycles σ).filter (fun C => ¬ Disjoint C {x,y}), C.card)
    linarith only [h₁, h₂, hsum, hw y x]

open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
open TothCapstone (Lat red)

lemma b_vertex {d l : ℕ} (β q : ℝ) (x : X d l) :
    avg d l β (fun σ => (1-q)^len d l σ x) = bL_cont d l β q := by
  let f (y : X d l) (σ : Equiv.Perm (X d l)) := (1-q)^len d l σ y
  have he (y : X d l) : avg d l β (f y) = avg d l β (f x) := by
    rw [← avg_conj_shift d l β (y-x) (f y)]
    refine congrArg (avg d l β) (funext fun σ => congrArg ((1-q)^·) ?_)
    simpa using len_conj_shift d l (y-x) σ x
  have hv : (V d l:ℝ) ≠ 0 := (Nat.cast_pos.mpr (V_pos d l) : (0:ℝ) < V d l).ne'
  unfold bL_cont Z_cond
  rw [avg_mul_const, avg_sum d l β univ f, sum_congr rfl (fun y _ => he y),
    sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hv, one_mul]

lemma pair_dir {d l : ℕ} (i : Fin d) (x y : Lat d)
    (he : let e : Lat d := fun j => if j = i then 1 else 0
          (x=0 ∧ y=e) ∨ (x=e ∧ y=0)) :
    red (l+3) x ≠ red (l+3) y ∧ torusDist d (l+3) (red (l+3) x) (red (l+3) y) ≤ 1 := by
  dsimp only at he
  constructor
  · intro hx
    let : Fact (1 < l + 3) := ⟨by omega⟩
    have hi := congrFun hx i
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [red] at hi
  · refine Finset.sup_le fun j _ => ?_
    change zmodDist _ ((x j : ZMod (l+3)) - (y j : ZMod (l+3))) ≤ 1
    rw [← Int.cast_sub]
    refine (zmodDist_intCast_le (l+3) (x j - y j)).trans ?_
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> by_cases h : j = i <;> simp [h]

lemma fin_bound {d l n : ℕ} (hn : 4 ≤ n) (hnl : n ≤ l) {β M : ℝ}
    (hβ : 0 ≤ β) (x y : X d l) (hxy : x ≠ y)
    (hcost :
      let q₁ := 1 / (n:ℝ)
      let q₂ := 1 / (4*(l:ℝ))
      let Δ := fun q => avg d l β (fun σ => F_q d l q (σ * Equiv.swap x y) - F_q d l q σ)
      let R := 6 * C_win_up d M * (Φ_fn d (n:ℝ)+(l:ℝ)/(V d l:ℝ))
      1 ≤ R ∨ 4*(Δ q₁ - Δ q₂ + 2*(bL_cont d l β q₂ - bL_cont d l β q₁)) ≤ R) :
    avg d l β (fun σ => if (∃ j : ℕ, n ≤ j ∧ j ≤ l ∧ ((σ : X d l → X d l)^[j]) x = y ∧
      ∀ i : ℕ, 0 < i → i < j → ((σ : X d l → X d l)^[i]) x ≠ y) then (1:ℝ) else 0) ≤
      6 * C_win_up d M * (Φ_fn d (n:ℝ)+(l:ℝ)/(V d l:ℝ)) := by
  dsimp only at hcost
  rcases hcost with hb | hb
  · refine le_trans (avg_le_const d l β 1 hβ _ ?_) hb
    intro σ
    split <;> norm_num
  let D (q : ℝ) (σ : Equiv.Perm (X d l)) := F_q d l q (σ * Equiv.swap x y) - F_q d l q σ
  let q₁ := 1 / (n:ℝ)
  let q₂ := 1 / (4*(l:ℝ))
  let f (z : X d l) (σ : Equiv.Perm (X d l)) :=
    (1-q₂)^len d l σ z - (1-q₁)^len d l σ z
  have hf (z : X d l) : avg d l β (f z) = bL_cont d l β q₂ - bL_cont d l β q₁ := by
    unfold f
    rw [avg_sub, b_vertex, b_vertex]
  refine le_trans (b := avg d l β (fun σ => 4*(D q₁ σ - D q₂ σ + f x σ + f y σ))) ?_ ?_
  · refine avg_mono d l β hβ _ _ (fun σ => ?_)
    have ht := hit_cost hn hnl x y hxy σ
    unfold D f q₁ q₂
    split at ht
    · rename_i h
      rw [ite_eq_left h]
      linarith only [ht]
    · rename_i h
      rw [ite_eq_right h]
      linarith only [ht]
  · rw [avg_mul_const, avg_add, avg_add, avg_sub d l β (D q₁) (D q₂), hf, hf]
    unfold D q₁ q₂
    linarith only [hb]

end UshaPair

namespace UshaCost

open Filter Topology
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.LatticeNashFlows
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowPrep
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

/- We use the radius calibration of CycleWindowQ14. Its exponential error
can be absorbed directly into the radius power by comparing logarithms. -/
lemma cost_exp {d : ℕ} (hd : 3 ≤ d) {n r : ℝ} (hn : 4 ≤ n)
    (hr : 2 ≤ r) (hcal : r ≤ c_cal d * Z_fn n) {q : ℝ} (hq : q ≤ 1/n) :
    Real.exp (C_ins_Q13 d * r * Real.log (2+r)) * Real.sqrt q ≤ r ^ (2-(d:ℝ)) := by
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := by linarith
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hC := C_ins_Q13_pos d
  have hZ := Z_fn_pos hn0.le
  have hl : 0 ≤ Real.log (2+r) := Real.log_nonneg (by linarith)
  have hcal' : 8 * C_ins_Q13 d * r ≤ Z_fn n := by
    unfold c_cal at hcal
    rw [one_div, le_inv_mul_iff₀ (by positivity)] at hcal
    exact hcal
  have hLL : 2+r ≤ Real.log (Real.exp (Real.exp 1) + n) := by
    have hh := Real.exp_le_exp.mpr (show 1 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9])
    have hlm := (Z_fn_le_log hn0.le).trans (Real.log_le_log (by positivity)
      (add_le_add_left hh n))
    nlinarith [C_ins_Q13_ge_600 hd]
  have hll0 : 0 < Real.log (Real.log (Real.exp (Real.exp 1) + n)) :=
    Real.log_pos (by linarith)
  have hbudget : (8 * C_ins_Q13 d * r) * Real.log (2+r) ≤ Real.log (Real.exp 1+n) := by
    exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hLL)
      (by positivity : 0 ≤ 8 * C_ins_Q13 d * r)).trans ((le_div_iff₀ hll0).mp hcal')
  have hmid : Real.log (Real.exp 1+n) ≤ 2 * Real.log n := by
    have hsq := Real.log_le_log (by positivity : 0 < Real.exp 1+n)
      (show Real.exp 1+n ≤ n^2 by nlinarith [Real.exp_one_lt_d9])
    rw [Real.log_pow] at hsq
    norm_num at hsq
    exact hsq
  have hpow : ((d:ℝ) - 2) * Real.log r ≤ C_ins_Q13 d * r * Real.log (2+r) := by
    have haux : (d:ℝ) - 2 ≤ C_ins_Q13 d := by unfold C_ins_Q13; nlinarith
    exact mul_le_mul (haux.trans (le_mul_of_one_le_right hC.le (by linarith)))
      (Real.log_le_log hr0 (by linarith)) (Real.log_nonneg (by linarith)) (by positivity)
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq) (Real.exp_pos _).le).trans ?_
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_sqrt (by positivity), one_div, Real.log_inv, Real.log_rpow hr0]
  linarith

lemma cost_power {d : ℕ} (hd : 3 ≤ d) {n r A : ℝ} (hn : 0 ≤ n)
    (hr : 0 < r) (h : Z_fn n ≤ A * r) :
    r ^ (2-(d:ℝ)) ≤ A ^ (d-2) * Φ_fn d n := by
  have hz := Z_fn_pos hn
  have he : 2-(d:ℝ) = -((d-2:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    push_cast
    ring
  unfold Φ_fn
  rw [he, Real.rpow_neg hr.le, Real.rpow_neg hz.le,
    Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_comm (r ^ (d-2)), ← mul_pow]
  exact pow_le_pow_left₀ hz.le h _

lemma cost_sq {a b U V s : ℝ} (hb : b ≤ 1/2)
    (h1 : |s - (1-a)^2| ≤ U) (h2 : |s - (1-b)^2| ≤ V) :
    b-a ≤ U+V := by
  by_cases h : b ≤ a
  · linarith [abs_nonneg (s - (1-a)^2), abs_nonneg (s - (1-b)^2)]
  · nlinarith [(abs_le.mp h1).1, (abs_le.mp h2).2, mul_nonneg
      (sub_nonneg.mpr (le_of_not_ge h)) (show 0 ≤ 1-a-b by linarith)]

lemma cost_sum {C r A F v W : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hF : 0 ≤ F) (hA : 0 ≤ A) (hra : r ≤ A*F) (hw : 8*C*A+20*C ≤ W) :
    24 * (C * (r + 4*v) + r) ≤ 6*W*(F+v) := by
  have hc : 0 ≤ C := by linarith
  have hf : 8*C*r ≤ W*F := by
    calc
      _ ≤ 8*C*(A*F) := mul_le_mul_of_nonneg_left hra (by positivity)
      _ = 8*C*A*F := by ring
      _ ≤ W*F := mul_le_mul_of_nonneg_right (by linarith) hF
  have hu : 20*C*v ≤ W*v := mul_le_mul_of_nonneg_right (by nlinarith) hv
  nlinarith [mul_le_mul_of_nonneg_right hC hr, mul_nonneg hc hv]

lemma cost_one {d l r : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l+3) (hlo : 2*b0_coarse d β ≤ r) (hhi : r ≤ l+3)
    {n m : ℝ} (hn : 4 ≤ n) (hm : 0 < m) (hr : (r:ℝ) ≤ c_cal d * Z_fn n)
    {x y : X d l} (hxy : x ≠ y) (hdis : torusDist d (l+3) x y ≤ 1)
    {q : ℝ} (hloq : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q)
    (hq : 1/(4*m) ≤ q) (hhiQ : q ≤ 1/n) :
    let E := (r:ℝ)^(2-(d:ℝ))
    let U := C_Q14 d β * (E + 4 * (m / (V d l:ℝ))) + E
    |avg d l β (fun σ => F_q d l q (σ * Equiv.swap x y) - F_q d l q σ)| ≤ U ∧
    |2 * pLr d l β r - (1-bL_cont d l β q)^2| ≤ U ∧ bL_cont d l β q ≤ 1/2 := by
  intro E U
  have hp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hv : 0 < (V d l : ℝ) := Nat.cast_pos.mpr (V_pos d l)
  have h4 : q ≤ 1/4 := hhiQ.trans (one_div_le_one_div_of_le (by norm_num) hn)
  have hβ : 1 ≤ β := by linarith [(sixteen_le_β₀_Q5 d).trans hb]
  have hr2 : 2 ≤ r := by have := b0_coarse_ge_4 d β; omega
  have hcost := cost_exp hd hn (show (2:ℝ) ≤ r by exact_mod_cast hr2) hr hhiQ
  have hcoef : 4 * (d:ℝ)^2 ≤ C_Q14 d β := by
    unfold C_Q14
    linarith [C_Q5_pos hd hβ]
  have hvinv : (q * (V d l:ℝ))⁻¹ ≤ 4 * (m / (V d l:ℝ)) := by
    calc
      _ ≤ ((1/(4*m)) * (V d l:ℝ))⁻¹ :=
        (inv_le_inv₀ (by positivity) (by positivity)).mpr
          (mul_le_mul_of_nonneg_right hq hv.le)
      _ = 4 * (m / (V d l:ℝ)) := by field_simp
  have hq14 := C_Q14_pos hd hβ
  have he : 0 ≤ E := by unfold E; positivity
  refine ⟨(drift_Fq_le_Q13 hd hβ hp (by linarith) hr2 hxy (hdis.trans (by omega))).trans ?_,
    (two_pLr_sub_sq_Q14 hd hb hL hlo hhi hloq h4).trans ?_, ?_⟩
  · exact add_le_add (mul_le_mul hcoef (le_add_of_nonneg_right (by positivity)) he hq14.le) hcost
  · exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl hvinv) hq14.le) hcost
  · exact bL_cont_le_half hd ((β₀_boot_le_β₀_Q5 d).trans hb)
      ((le_max_left _ _).trans hL) hloq (by linarith)

lemma cost_scale {d : ℕ} (hd : 3 ≤ d) {β M n r v : ℝ}
    (h16 : 16 ≤ β) (hM : β ≤ M) (hn : 0 ≤ n) (hv : 0 ≤ v)
    (hr : 1 ≤ r) (hcal : c_cal d * Z_fn n < r + 1) :
    24 * (C_Q14 d β * (r^(2-(d:ℝ)) + 4*v) + r^(2-(d:ℝ))) ≤
      6 * C_win_up d M * (Φ_fn d n + v) := by
  have hp := c_cal_pos d
  have hh : Z_fn n ≤ 2 / c_cal d * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (Z_fn n)]
    linarith
  have hβ : 1 ≤ β := by linarith
  have hc : 1 ≤ C_Q14 d β := by unfold C_Q14; nlinarith [C_Q5_pos hd hβ]
  refine cost_sum hc (Real.rpow_nonneg (by linarith) _) hv
    (Φ_fn_pos d hn).le (by positivity) (cost_power hd hn (by linarith) hh) ?_
  apply le_trans _ (UshaUnif.C_win_uniform hd h16 hM)
  apply le_trans _ (le_max_right _ _)
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (C_pow_Φ_pos hd).le)

lemma cost_small {d : ℕ} (hd : 3 ≤ d) {β M n r v : ℝ}
    (h16 : 16 ≤ β) (hM : β ≤ M) (hn : 0 ≤ n) (hv : 0 ≤ v)
    (hr : r ≤ 2 * (b0_coarse d β : ℝ)) (hcal : c_cal d * Z_fn n < r + 1) :
    1 ≤ 6 * C_win_up d M * (Φ_fn d n + v) := by
  have hp := c_cal_pos d
  have hh : Z_fn n ≤ (2 * (b0_coarse d β : ℝ) + 1) / c_cal d * 1 := by
    rw [mul_one, le_div_iff₀ hp, mul_comm (Z_fn n)]
    linarith
  have hh' := cost_power hd hn zero_lt_one hh
  rw [Real.one_rpow] at hh'
  have hu := UshaUnif.C_win_uniform hd h16 hM
  have hu' : 0 ≤ C_win_up d M := (C_win_pos hd (show 1 ≤ β by linarith)).le.trans hu
  exact hh'.trans (mul_le_mul (((le_max_left _ _).trans hu).trans (by linarith))
    (le_add_of_nonneg_right hv) (Φ_fn_pos d hn).le (by positivity))

lemma cost {d : ℕ} (hd : 3 ≤ d) {β M : ℝ} (hb : β₀_Q5 d ≤ β) (hM : β ≤ M)
    {n : ℕ} (hn : 4 ≤ n) :
    ∀ᶠ l : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ l → ∀ (x y : X d l), x ≠ y →
      torusDist d (l+3) x y ≤ 1 →
      let q₁ := 1 / (n:ℝ)
      let q₂ := 1 / (4*(m:ℝ))
      let Δ := fun q => avg d l β (fun σ => F_q d l q (σ * Equiv.swap x y) - F_q d l q σ)
      let R := 6 * C_win_up d M * (Φ_fn d (n:ℝ)+(m:ℝ)/(V d l:ℝ))
      1 ≤ R ∨ 4*(Δ q₁ - Δ q₂ + 2*(bL_cont d l β q₂ - bL_cont d l β q₁)) ≤ R := by
  let r := ⌊c_cal d * Z_fn (n:ℝ)⌋₊
  have hn4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h16 := (sixteen_le_β₀_Q5 d).trans hb
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hcal : c_cal d * Z_fn (n:ℝ) < (r:ℝ) + 1 := Nat.lt_floor_add_one _
  have hrr : (r:ℝ) ≤ c_cal d * Z_fn (n:ℝ) := Nat.floor_le
    (mul_nonneg (c_cal_pos d).le (Z_fn_pos hn0).le)
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop (L₀_Q5 d β),
    UshaBox.q_event hd (B_boot d β * (k_boot d β:ℝ))] with l hl hL hq
  intro m hnm hml x y hxy hdis q₁ q₂ Δ R
  have hv : 0 ≤ (m:ℝ) / (V d l:ℝ) := by positivity
  by_cases hlo : 2 * b0_coarse d β ≤ r
  · right
    have hnm' : (n:ℝ) ≤ m := by exact_mod_cast hnm
    have hml' : (m:ℝ) ≤ l := by exact_mod_cast hml
    have hm : (0:ℝ) < m := by linarith
    have h₂ : B_boot d β * (k_boot d β:ℝ) / (V d l:ℝ) ≤ q₂ :=
      hq.2.1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    have h₁₂ : q₂ ≤ q₁ := one_div_le_one_div_of_le (by linarith) (by linarith)
    have hbL : L₀_Q5 d β ≤ l+3 := by omega
    have hrL : r ≤ l+3 := by omega
    obtain ⟨hd1,hs1,_⟩ := cost_one hd hb hbL hlo hrL hn4 hm hrr hxy hdis
      (h₂.trans h₁₂) h₁₂ le_rfl
    obtain ⟨hd2,hs2,hb2⟩ := cost_one hd hb hbL hlo hrL hn4 hm hrr hxy hdis
      h₂ le_rfl h₁₂
    have hh := cost_sq hb2 hs1 hs2
    have hr : (1:ℝ) ≤ r := by
      have := b0_coarse_ge_4 d β
      exact_mod_cast (show 1 ≤ r by omega)
    refine le_trans ?_ (cost_scale hd h16 hM hn0 hv hr hcal)
    dsimp only [Δ]
    linarith only [(abs_le.mp hd1).2, (abs_le.mp hd2).1, hh]
  · left
    exact cost_small hd h16 hM hn0 hv (by exact_mod_cast le_of_not_ge hlo) hcal

end UshaCost

namespace UshaRestrict

open MeasureTheory TothCapstone

noncomputable def cut {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (u : ℝ) (e : LatEdge d) (ω : Ω) :=
  (bells e ω).filter (fun s => s ≤ u)

lemma count_cut {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (u : ℝ) (e : LatEdge d) (s t : ℝ) :
    clockCount (cut bells u) e s t = clockCount bells e s (min t u) := by
  funext ω
  unfold clockCount
  apply congrArg Finset.card
  ext v
  simp only [cut, Finset.mem_filter, le_min_iff]
  tauto

lemma path_mono {d : ℕ} {Ω : Type} {B C : LatEdge d → Ω → Finset ℝ}
    {ω : Ω} {u : ℝ} (he : ∀ e v, v ≤ u → (v ∈ B e ω ↔ v ∈ C e ω))
    {p r : ℝ × Lat d} (hp : Relation.ReflTransGen (frozenStep B ω) p r)
    (hr : r.1 ≤ u) : Relation.ReflTransGen (frozenStep C ω) p r := by
  induction hp with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨hlt,hq,e,he',hj⟩ := h
    refine (ih (hlt.le.trans hr)).tail ⟨hlt, ?_, e, (he _ _ hr).mp he', hj⟩
    intro a ha v hv h₁ h₂
    exact hq a ha v ((he a v (h₂.le.trans hr)).mpr hv) h₁ h₂

lemma restrict {d : ℕ} {β : ℝ}
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hspec : ∀ t : ℝ, 0 ≤ t → t ≤ β →
      μ {ω | ¬ (∀ x y, π t ω x = y ↔
        (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0,x) (a,y) ∧
          ∀ e, frozenTouches e y → ∀ v ∈ bells e ω, v ≤ t → v ≤ a))} = 0)
    {u : ℝ} (hu : 0 < u) (hub : u ≤ β) :
    let B := cut bells u
    (∀ e ω, ∀ v ∈ B e ω, 0 < v ∧ v ≤ u) ∧
    (∀ e s t, Measurable (clockCount B e s t)) ∧
    (∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ u) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount B (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) ∧
    (μ {ω | ¬ (∀ x y, π u ω x = y ↔
      (∃ a : ℝ, a ≤ u ∧ Relation.ReflTransGen (frozenStep B ω) (0,x) (a,y) ∧
        ∀ e, frozenTouches e y → ∀ v ∈ B e ω, v ≤ u → v ≤ a))} = 0) := by
  intro B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e ω v hv
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hv
    exact ⟨(hRange e ω v h).1,h'⟩
  · intro e s t
    rw [show B = cut bells u from rfl, count_cut]
    exact hMeas _ _ _
  · intro n edge a b k ha hd
    have hc (i : Fin n) :
        clockCount B (edge i) (a i) (b i) = clockCount bells (edge i) (a i) (b i) := by
      rw [show B = cut bells u from rfl, count_cut, min_eq_left (ha i).2.2]
    simp_rw [hc]
    exact hPois n edge a b k (fun i =>
      ⟨(ha i).1, (ha i).2.1, (ha i).2.2.trans hub⟩) hd
  · refine measure_mono_null ?_ (hspec u hu.le hub)
    intro ω hn h
    apply hn
    have he (e : LatEdge d) (v : ℝ) (hv : v ≤ u) : v ∈ B e ω ↔ v ∈ bells e ω := by
      simp [B, cut, hv]
    intro x y
    refine (h x y).trans ⟨?_, ?_⟩
    · rintro ⟨a,ha,hp,hq⟩
      exact ⟨a,ha,path_mono (fun e v hv => (he e v hv).symm) hp ha,
        fun e hx v hv hu' => hq e hx v ((he e v hu').mp hv) hu'⟩
    · rintro ⟨a,ha,hp,hq⟩
      exact ⟨a,ha,path_mono he hp ha,
        fun e hx v hv hu' => hq e hx v ((he e v hu').mpr hv) hu'⟩

end UshaRestrict

namespace UshaReplay

open TothCapstone MeasureTheory
open scoped Classical

lemma arrival {d : ℕ} {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    {ω : Ω} {t : ℝ} (ht : 0 < t) {x y : Lat d} {a : ℝ}
    (h : Relation.ReflTransGen (frozenStep bells ω) (0,x) (a,y))
    (hstop : ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t) : a ≤ t := by
  rcases h.cases_tail with hz | ⟨p, _, _, _, e, ha, he⟩
  · exact (congrArg Prod.fst hz).trans_le ht.le
  · apply hstop e _ a ha
    exact he.elim (fun h' => Or.inr h'.2) (fun h' => Or.inl h'.2)

lemma follow {d k : ℕ} {β t : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hg : ω ∈ GoodInf bells β) (ht : 0 < t) (q : Equiv.Perm (Lat d))
    (hq : ∀ x y, q x = y ↔ ∃ a : ℝ, a ≤ t ∧
      Relation.ReflTransGen (frozenStep bells ω) (0,x) (a,y) ∧
      ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a)
    (hsmall : ∀ z : Lat d, (∀ i, (z i).natAbs ≤ k*k + 2) →
      ω ∉ ⋃ n, FwdPathDyadic bells β z k n)
    (hlate : ∀ e : LatEdge d, (∀ i, (e.1 i).natAbs ≤ k*k + 2) → ∀ u ∈ bells e ω, u ≤ t)
    (x : Lat d) (hx : ∀ i, (x i).natAbs ≤ 1) :
    ∀ j : ℕ, j ≤ k → ((q : Lat d → Lat d)^[j]) x =
      ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[j]) x := by
  let p : Lat d → Lat d := πInf bells β hβ hd hRange ω
  have aux (j : ℕ) (hj : j ≤ k) : ((q : Lat d → Lat d)^[j]) x = p^[j] x ∧
      ∀ i, (p^[j] x i).natAbs ≤ j*k+1 := by
    induction j with
    | zero => exact ⟨rfl, by simpa using hx⟩
    | succ j ih =>
      obtain ⟨eq, hloc⟩ := ih (by omega)
      have hsize : j*k + k ≤ k*k := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hj
      have hnext : ∀ i, (p (p^[j] x) i).natAbs ≤ j*k + 1 + k :=
        (UshaNear.oneRound hβ hd hRange hg (p^[j] x) hloc
          (by omega : 2*(j*k+1+k+3) ≤ 2*(j*k+1+k+3)+1)
          (hsmall _ (fun i => by have := hloc i; omega))).2
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', eq, Nat.succ_mul]
      refine ⟨(hq _ _).mpr ?_, fun i => by have := hnext i; omega⟩
      obtain ⟨a, ha, hlast⟩ := (πInf_iff_endsAt_of_GoodInf hβ hd hRange hg (p^[j] x)
        (p (p^[j] x))).mp rfl
      refine ⟨a, arrival ht ha ?_, ha, fun e he u hu _ => hlast e he u hu⟩
      intro e he
      apply hlate e
      intro i
      have hy := hnext i
      rcases he with he|he
      · rw [he] at hy
        omega
      · rw [he] at hy
        unfold frozenTip at hy
        split at hy <;> omega
  exact fun j hj => (aux j hj).1

lemma replay {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (π : ℝ → Ω → Equiv.Perm (Lat d))
    (hspec : ∀ u : ℝ, 0 ≤ u → u ≤ β →
      μ {ω | ¬ (∀ x y, π u ω x = y ↔
        (∃ a : ℝ, a ≤ u ∧ Relation.ReflTransGen (frozenStep bells ω) (0,x) (a,y) ∧
          ∀ e, frozenTouches e y → ∀ v ∈ bells e ω, v ≤ u → v ≤ a))} = 0)
    {t : ℝ} (ht : 0 < t) (htβ : t < β) (k : ℕ) (_hk : 4 ≤ k)
    (x : Lat d) (hx : ∀ i, (x i).natAbs ≤ 1) :
    μ.real {ω | ¬ ∀ j : ℕ, j ≤ k → ((π t ω : Lat d → Lat d)^[j]) x =
      ((π β ω : Lat d → Lat d)^[j]) x} ≤
      (2*(k:ℝ)^2+5)^d * (((2*(d:ℝ)*β)^k/(k.factorial:ℝ)) + d * (β-t)) := by
  let S := UshaRed.latBox (d := d) (fun _ => -((k*k+2:ℕ):ℤ)) (2*(k*k)+5)
  let jumps (z : Lat d) := ⋃ n : ℕ, FwdPathDyadic bells β z k n
  let late (z : Lat d) (i : Fin d) := {ω | 1 ≤ clockCount bells (z,i) t β ω}
  let bad (z : Lat d) := jumps z ∪ ⋃ i ∈ Finset.univ, late z i
  let err := (2*(d:ℝ)*β)^k/(k.factorial:ℝ)
  have hmem (z : Lat d) (hz : ∀ i, (z i).natAbs ≤ k*k + 2) : z ∈ S := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Ico.mpr
    have := hz i
    push_cast
    omega
  have he (z : Lat d) (i : Fin d) : μ.real (late z i) ≤ β-t := by
    have h := clockCount_joint_indicator μ bells hMeas hPois (n := 1) (fun _ => (z,i))
      (fun _ => t) (fun _ => β) (fun _ => true)
      (fun _ => ⟨ht.le, htβ, le_rfl⟩) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    simp only [Fin.forall_fin_one, decide_eq_true_eq, Fin.prod_univ_one, ite_true] at h
    exact h.trans_le (by linarith [Real.add_one_le_exp (-(β-t))])
  have hb (z : Lat d) : μ.real (bad z) ≤ err + d * (β-t) := by
    refine (measureReal_union_le _ _).trans (add_le_add ?_ ?_)
    · exact ENNReal.toReal_le_of_le_ofReal (by unfold err; positivity)
        (measure_iUnion_FwdPathDyadic_le hβ μ bells hMeas hPois z k)
    · refine (measureReal_biUnion_finset_le _ _).trans (le_trans (Finset.sum_le_sum
        (s := Finset.univ) (fun i _ => he z i)) ?_)
      simp [mul_sub]
  have hg : ∀ᵐ ω ∂μ, ω ∈ GoodInf bells β :=
    ae_iff.mpr (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois)
  have heq : ∀ᵐ ω ∂μ, π β ω = πInf bells β hβ hd hRange ω :=
    ae_iff.mpr (ae_eq_πInf_of_frozen_spec hβ hd μ bells hRange hMeas hPois π (hspec β hβ.le le_rfl))
  refine le_trans (b := μ.real (⋃ z ∈ S, bad z)) ?_ ?_
  · apply ENNReal.toReal_mono (measure_ne_top μ _)
    apply measure_mono_ae
    filter_upwards [hg, heq, ae_iff.mpr (hspec t ht.le htβ.le)] with ω hgood hp hq
    intro hdiff
    by_contra hnot
    have hn (z : Lat d) (hz : ∀ i, (z i).natAbs ≤ k*k + 2) : ω ∉ bad z :=
      fun h => hnot (Set.mem_iUnion₂.mpr ⟨z, hmem z hz, h⟩)
    apply hdiff
    rw [hp]
    refine follow hβ hd hRange hgood ht (π t ω) hq
      (fun z hz h => hn z hz (Or.inl h)) ?_ x hx
    intro e he' v hv
    by_contra! hlt
    apply hn e.1 he'
    right
    apply Set.mem_iUnion₂.mpr
    exact ⟨e.2, Finset.mem_univ _, Finset.card_pos.mpr
      ⟨v, Finset.mem_filter.mpr ⟨hv, hlt, (hRange e ω v hv).2⟩⟩⟩
  · refine (measureReal_biUnion_finset_le S bad).trans ?_
    refine le_trans (Finset.sum_le_sum (s := S) (fun z _ => hb z)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    simp [S, UshaRed.card_latBox, pow_two, err]

end UshaReplay

namespace UshaReplay

open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14

lemma floorRatio {x : ℝ} (hx : 0 ≤ x) : Z_fn x ≤ 2 * Z_fn (⌊x⌋₊ : ℝ) := by
  let y := (⌊x⌋₊ : ℝ)
  have hf : x < y + 1 := Nat.lt_floor_add_one _
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have he := Real.exp_one_gt_two
  have hc : 1 < Real.log (Real.exp (Real.exp 1) + y) := by
    have aux := Real.log_le_log (Real.exp_pos (Real.exp 1)) (le_add_of_nonneg_right hy)
    rw [Real.log_exp] at aux
    linarith
  have hn : Real.log (Real.exp 1 + x) ≤ 2 * Real.log (Real.exp 1 + y) := by
    have he' : Real.exp 1 + x ≤ (Real.exp 1 + y)^2 := by
      nlinarith [sq_nonneg (Real.exp 1 + y - 1)]
    have hh := Real.log_le_log (by positivity) he'
    rw [Real.log_pow, Nat.cast_ofNat] at hh
    exact hh
  unfold Z_fn
  rw [← mul_div_assoc]
  have hnn : 0 ≤ Real.log (Real.exp 1 + y) := Real.log_nonneg (by linarith)
  refine div_le_div₀ (mul_nonneg (by norm_num) hnn) hn (Real.log_pos hc)
    (Real.log_le_log (by linarith) (Real.log_le_log (by positivity) ?_))
  exact add_le_add le_rfl (Nat.floor_le hx)

lemma timeTail {d k : ℕ} (hk : 4 ≤ k) {t δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ)
    (hkδ : (k : ℝ)^(5*d) ≤ 1/δ) :
    (2*(k:ℝ)^2+5)^d * (t^k / (k.factorial : ℝ) + d*δ) * (Z_fn k)^(d-2) ≤
      Real.exp (2^(5*d) * t) + d := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hbox : 2 * (k : ℝ)^2 + 5 ≤ (k : ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (k : ℝ))]
  have hz := UshaScale.zbound hk
  have hp := Z_fn_pos (Nat.cast_nonneg k)
  have htotal : (2 * (k : ℝ)^2 + 5)^d * (Z_fn k)^(d-2) ≤ (k : ℝ)^(5*d) := by
    calc
      _ ≤ ((k : ℝ)^3)^d * ((k : ℝ)^2)^(d-2) := by gcongr
      _ ≤ _ := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)
  rw [mul_right_comm, mul_add]
  refine add_le_add ?_ ?_
  · have hc : (k : ℝ)^(5*d) ≤ ((2:ℝ)^(5*d))^k := by
      rw [← pow_mul, Nat.mul_comm (5*d) k, pow_mul (2:ℝ) k (5*d)]
      exact pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) _
    refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (2:ℝ)^(5*d)*t) k)
    rw [mul_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (htotal.trans hc) (by positivity)) (by positivity)
  · rw [mul_left_comm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((le_div_iff₀ hδ).mp (htotal.trans hkδ))

lemma time_scale {d : ℕ} (hd : 3 ≤ d) (M : ℝ) (hM : 16 ≤ M) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ δ : ℝ, 0 < δ →
      (1 ≤ A * Φ_fn d (1/δ)) ∨ (∃ k : ℕ, 4 ≤ k ∧ Φ_fn d k ≤ A * Φ_fn d (1/δ) ∧
        (2*(k:ℝ)^2+5)^d * (((2*(d:ℝ)*M)^k/(k.factorial:ℝ)) + d*δ) ≤ A * Φ_fn d (1/δ)) := by
  let t := 2*(d:ℝ)*M
  have ht : 0 ≤ t := by
    have : 0 ≤ M := by linarith
    unfold t
    positivity
  let D := 2 * ((5*d+1 : ℕ) : ℝ)
  let E := Real.exp (2^(5*d) * t) + d
  let S := (Real.exp 1 + (4 : ℝ)^(5*d))^(d-2)
  let A := 1 + S + D^(d-2) * E
  have hD : 0 < D := by unfold D; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hE : 1 ≤ E := by
    have he := Real.add_one_le_exp (2^(5*d) * t)
    have : 0 ≤ (2:ℝ)^(5*d) * t := by positivity
    unfold E
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hDE : 0 ≤ D^(d-2) * E := mul_nonneg (by positivity) (zero_le_one.trans hE)
  refine ⟨A, by unfold A; linarith, ?_⟩
  intro δ hδ
  have hδ' : 0 ≤ 1 / δ := by positivity
  have hz := Z_fn_pos hδ'
  have norm (u : ℝ) : u ≤ A * Φ_fn d (1/δ) ↔ u * (Z_fn (1/δ))^(d-2) ≤ A := by
    have he : 2 - (d : ℝ) = -((d-2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]
      push_cast
      ring
    unfold Φ_fn
    rw [he, Real.rpow_neg hz.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  let n := ⌊1/δ⌋₊
  let k := Nat.nthRoot (5*d) n
  have ha : 5*d ≠ 0 := by omega
  by_cases hk : 4 ≤ k
  · right
    have hkn : k^(5*d) ≤ n := (Nat.le_nthRoot_iff ha).mp le_rfl
    have hkδ : (k:ℝ)^(5*d) ≤ 1/δ :=
      le_trans (by exact_mod_cast hkn : (k:ℝ)^(5*d) ≤ (n:ℝ)) (Nat.floor_le hδ')
    have hzk := Z_fn_pos (Nat.cast_nonneg k)
    have hratio : Z_fn (1/δ) ≤ D * Z_fn k := by
      have hh := UshaScale.ratio (a := 5*d) (by omega) ((Nat.le_self_pow ha k).trans hkn)
        ((Nat.nthRoot_lt_iff ha).mp (Nat.lt_succ_self k))
      unfold D
      rw [mul_assoc]
      exact (floorRatio hδ').trans (mul_le_mul_of_nonneg_left hh (by norm_num))
    have transfer {u : ℝ} (hu : 0 ≤ u) (huk : u * (Z_fn k)^(d-2) ≤ E) :
        u ≤ A * Φ_fn d (1/δ) := by
      rw [norm]
      calc
        _ ≤ u * (D * Z_fn k)^(d-2) := by gcongr
        _ = D^(d-2) * (u * (Z_fn k)^(d-2)) := by rw [mul_pow, mul_left_comm]
        _ ≤ D^(d-2) * E := mul_le_mul_of_nonneg_left huk (by positivity)
        _ ≤ A := le_add_of_nonneg_left (by positivity)
    refine ⟨k, hk, transfer (Φ_fn_pos d (Nat.cast_nonneg k)).le ?_, ?_⟩
    · rw [UshaScale.scaledPhi hd, div_mul_cancel₀ _ (by positivity)]
      exact hE
    · have : 0 ≤ M := by linarith
      exact transfer (by positivity) (timeTail hk ht hδ hkδ)
  · left
    have hsmall : n < 4^(5*d) := (Nat.nthRoot_lt_iff ha).mp (lt_of_not_ge hk)
    have hm : 1/δ < (4:ℝ)^(5*d) := by exact_mod_cast (Nat.floor_lt hδ').mp hsmall
    have hzs : (Z_fn (1/δ))^(d-2) ≤ S :=
      pow_le_pow_left₀ hz.le ((Z_fn_le_log hδ').trans ((Real.log_le_self
        (by positivity)).trans (add_le_add le_rfl hm.le))) _
    rw [norm, one_mul]
    unfold A
    linarith

end UshaReplay

namespace UshaPair
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30


lemma late_pair {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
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
    (n : ℕ) (hn : 4 ≤ n) {M : ℝ} (hM : β ≤ M) (i : Fin d) (x y : Lat d)
    (he : let e : Lat d := fun j => if j = i then 1 else 0
          (x=0 ∧ y=e) ∨ (x=e ∧ y=0)) :
    μ.real {ω | ¬ (∀ k : ℕ, 0 < k → ((ν ω : Lat d → Lat d)^[k]) x ≠ y) ∧
        ∀ j : ℕ, 0 < j → j < n → ((ν ω : Lat d → Lat d)^[j]) x ≠ y} ≤
      6 * C_win_up d M * Φ_fn d n := by
  let P (l : ℕ) (σ : Equiv.Perm (X d l)) :=
    ∃ j : ℕ, n ≤ j ∧ j ≤ l ∧ ((σ : X d l → X d l)^[j]) (red (l+3) x) = red (l+3) y ∧
      ∀ t : ℕ, 0 < t → t < j → ((σ : X d l → X d l)^[t]) (red (l+3) x) ≠ red (l+3) y
  let F (l : ℕ) := {ω | P l (contTorusPerm bells β (l+3) hdp ω)}
  have hlim : Tendsto (fun l : ℕ => 6 * C_win_up d M * (Φ_fn d n + (l:ℝ) / (V d l:ℝ)))
      atTop (𝓝 (6 * C_win_up d M * Φ_fn d n)) := by
    simpa only [add_zero] using
      ((limitV hd).const_add (Φ_fn d n)).const_mul (6 * C_win_up d M)
  refine eventual_one μ _ F hlim ?_ ?_
  · have hg : ∀ᵐ ω ∂μ, ω ∈ GoodInf bells β :=
      ae_iff.mpr (measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois)
    filter_upwards [hg, hν] with ω hω hw
    rintro ⟨hhit,hshort⟩
    push Not at hhit
    let p := Nat.find hhit
    have hp : 0 < p ∧ ((ν ω : Lat d → Lat d)^[p]) x = y := Nat.find_spec hhit
    have hnp : n ≤ p := le_of_not_gt (fun h => hshort p hp.1 h hp.2)
    let atTime (l t : ℕ) :=
      ((contTorusPerm bells β (l+3) hdp ω : X d l → X d l)^[t]) (red (l+3) x) = red (l+3) y
    have stable (t : ℕ) : ∀ᶠ l : ℕ in atTop,
        atTime l t ↔ ((ν ω : Lat d → Lat d)^[t]) x = y := by
      rw [hw]
      filter_upwards [iter_red hβ hdp hRange hω t x, emb_event y,
        emb_event (((πInf bells β hβ hdp hRange ω : Lat d → Lat d)^[t]) x)] with l ht hy hx
      unfold atTime
      rw [ht]
      exact ⟨fun h => hx.symm.trans ((congrArg emb h).trans hy), congrArg (red (l+3))⟩
    have early : ∀ᶠ l : ℕ in atTop, ∀ t : Fin p, 0 < t.val → ¬atTime l t.val := by
      refine eventually_all.mpr fun t => ?_
      filter_upwards [stable t.val] with l hl
      exact fun ht hh => Nat.find_min hhit t.isLt ⟨ht,hl.mp hh⟩
    filter_upwards [eventually_ge_atTop p, stable p, early] with l hl heq hmin
    exact ⟨p,hnp,hl,heq.mpr hp.2,fun t ht ht' => hmin ⟨t,ht'⟩ ht⟩
  · filter_upwards [UshaCost.cost hd hb hM hn, eventually_ge_atTop n] with l hc hnl
    obtain ⟨hxy,hdis⟩ := pair_dir (l := l) i x y he
    refine (UshaTail.prob_by_avg hβ hdp μ bells hRange hMeas hPois l (P l)).trans ?_
    exact fin_bound hn hnl hβ.le _ _ hxy (hc l hnl le_rfl _ _ hxy hdis)

end UshaPair

namespace UshaPair
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

lemma late_same {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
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
    (n : ℕ) (hn : 4 ≤ n) {M : ℝ} (hM : β ≤ M) (x : Lat d) :
    μ.real {ω | ¬ (∀ k : ℕ, 0 < k → ((ν ω : Lat d → Lat d)^[k]) x ≠ x) ∧
        ∀ j : ℕ, 0 < j → j < n → ((ν ω : Lat d → Lat d)^[j]) x ≠ x} ≤
      6 * C_win_up d M * Φ_fn d n := by
  have h16 := (sixteen_le_β₀_Q5 d).trans hb
  have hpos := C_win_pos hd (show 1 ≤ β by linarith)
  have hco := C_win_uniform hd h16 hM
  refine le_trans (b := C_win d β * Φ_fn d n) ?_
    (mul_le_mul_of_nonneg_right (by linarith) (Φ_fn_pos d (Nat.cast_nonneg n)).le)
  let P (l : ℕ) (σ : Equiv.Perm (X d l)) :=
    n ≤ len d l σ (red (l+3) x) ∧ len d l σ (red (l+3) x) ≤ l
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
    let w (i : Fin n) := ((πInf bells β hβ hdp hRange ω : Lat d → Lat d)^[i.val]) x
    have he : ∀ᶠ l : ℕ in atTop, ∀ i : Fin n, emb (red (l+3) (w i)) = w i :=
      eventually_all.mpr fun i => emb_event (w i)
    have hi : ∀ᶠ l : ℕ in atTop, ∀ i : Fin n,
        ((contTorusPerm bells β (l+3) hdp ω : X d l → X d l)^[i.val]) (red (l+3) x) =
          red (l+3) (w i) :=
      eventually_all.mpr fun i => iter_red hβ hdp hRange hω i.val x
    filter_upwards [eventually_ge_atTop j, iter_red hβ hdp hRange hω j x,
      emb_event x, he, hi] with l hl hjl he0 hel hil
    let σ := contTorusPerm bells β (l+3) hdp ω
    let v := red (l+3) x
    obtain ⟨hpos,_,hback,hmin⟩ := len_spec d l σ v
    change n ≤ len d l σ v ∧ len d l σ v ≤ l
    constructor
    · by_contra! hlt
      let i : Fin n := ⟨len d l σ v, hlt⟩
      have hh : red (l+3) (w i) = v := (hil i).symm.trans hback
      exact hshort _ hpos hlt ((hel i).symm.trans ((congrArg emb hh).trans he0))
    · by_contra! hlt
      rw [hj0] at hjl
      exact hmin j hj (hl.trans_lt hlt) hjl
  · filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (L₀_Q5 d β),
      q_event hd (B_boot d β * (k_boot d β : ℝ))] with l hnl hL hq
    refine (UshaSlice.event_le hβ hdp μ bells hRange hMeas hPois l (P l)).trans ?_
    have heq : (fun σ => @ite ℝ (P l σ) (Classical.propDecidable (P l σ)) 1 0) =
        (fun σ => if n ≤ len d l σ (red (l+3) x) ∧ len d l σ (red (l+3) x) ≤ l
          then (1:ℝ) else 0) := by
      funext σ
      by_cases h : P l σ
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    refine (congrArg (TothDust.avg d l β) heq).le.trans ?_
    exact prob_cycle_window_le hd hb (show L₀_Q5 d β ≤ l+3 by omega)
      hn hnl hq.2.2 hq.2.1 (red (l+3) x)


end UshaPair

namespace UshaChange

open MeasureTheory TothCapstone

lemma change {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p q : Ω → Equiv.Perm (Lat d)) (y : Lat d) (hy : y ≠ 0) (n : ℕ) (L R : ℝ)
    (hl : ∀ r : Ω → Equiv.Perm (Lat d), r = p ∨ r = q →
      ∀ x z : Lat d, (x = 0 ∨ x = y) → (z = 0 ∨ z = y) →
        μ.real {ω | ¬ (∀ k : ℕ, 0 < k → ((r ω : Lat d → Lat d)^[k]) x ≠ z) ∧
          ∀ j : ℕ, 0 < j → j < n → ((r ω : Lat d → Lat d)^[j]) x ≠ z} ≤ L)
    (hr : ∀ x : Lat d, (x = 0 ∨ x = y) →
      μ.real {ω | ¬ ∀ j : ℕ, j ≤ n → ((p ω : Lat d → Lat d)^[j]) x =
        ((q ω : Lat d → Lat d)^[j]) x} ≤ R) :
    let it := fun (r : Ω → Equiv.Perm (Lat d)) ω j x => ((r ω : Lat d → Lat d)^[j]) x
    let inf := fun r ω x => ∀ j : ℕ, 0 < j → it r ω j x ≠ x
    let den := fun r => (μ {ω | inf r ω 0}).toReal
    let rate := fun r => (μ {ω | inf r ω 0 ∧ inf r ω y ∧
      (∀ j : ℕ, it r ω j 0 ≠ y ∧ it r ω j y ≠ 0)}).toReal
    |den p-den q| + |rate p-rate q| ≤ 5*(L+L+R) := by
  intro it inf den rate
  let P := fun r x z ω => ∀ j : ℕ, 0 < j → it r ω j x ≠ z
  let B := fun r x z => {ω | ¬ P r x z ω ∧ ∀ j : ℕ, 0 < j → j < n → it r ω j x ≠ z}
  let E := fun x z => {ω | ¬ (P p x z ω ↔ P q x z ω)}
  let D := fun x => {ω | ¬ ∀ j : ℕ, j ≤ n → it p ω j x = it q ω j x}
  have single (x z : Lat d) (hx : x = 0 ∨ x = y) (hz : z = 0 ∨ z = y) :
      μ.real (E x z) ≤ L + L + R := by
    refine le_trans (b := μ.real (B p x z ∪ B q x z ∪ D x)) (measureReal_mono ?_)
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (hl p (.inl rfl) x z hx hz) (hl q (.inr rfl) x z hx hz))) (hr x hx)))
    intro ω hω
    by_contra hn
    have hs : ∀ j : ℕ, j ≤ n → it p ω j x = it q ω j x := by
      by_contra hh
      exact hn (Or.inr hh)
    apply hω
    constructor
    · intro hp
      by_contra hq
      refine hn (.inl (.inr ⟨hq, ?_⟩))
      intro j hj hjn
      rw [← hs j hjn.le]
      exact hp j hj
    · intro hq
      by_contra hp
      refine hn (.inl (.inl ⟨hp, ?_⟩))
      intro j hj hjn
      rw [hs j hjn.le]
      exact hq j hj
  have h00 := single 0 0 (.inl rfl) (.inl rfl)
  have hyy := single y y (.inr rfl) (.inr rfl)
  have h0y := single 0 y (.inl rfl) (.inr rfl)
  have hy0 := single y 0 (.inr rfl) (.inl rfl)
  have hden : |den p - den q| ≤ L+L+R :=
    UshaCut.close_prob μ {ω | inf p ω 0} {ω | inf q ω 0} h00
  have cross (r : Ω → Equiv.Perm (Lat d)) (ω : Ω) :
      (∀ j : ℕ, it r ω j 0 ≠ y ∧ it r ω j y ≠ 0) ↔ P r 0 y ω ∧ P r y 0 ω := by
    constructor
    · exact fun h => ⟨fun j _ => (h j).1, fun j _ => (h j).2⟩
    · rintro ⟨h₁,h₂⟩ (_|j)
      · exact ⟨Ne.symm hy, hy⟩
      · exact ⟨h₁ _ (Nat.succ_pos j), h₂ _ (Nat.succ_pos j)⟩
  let G := fun r => {ω | inf r ω 0 ∧ inf r ω y ∧
      (∀ j : ℕ, it r ω j 0 ≠ y ∧ it r ω j y ≠ 0)}
  have sub : {ω | ¬ (ω ∈ G p ↔ ω ∈ G q)} ⊆ E 0 0 ∪ E y y ∪ (E 0 y ∪ E y 0) := by
    intro ω hω
    by_contra hn
    have agree (x z : Lat d) (h : ω ∈ E x z → ω ∈ E 0 0 ∪ E y y ∪ (E 0 y ∪ E y 0)) :
        P p x z ω ↔ P q x z ω := by
      by_contra hbad
      exact hn (h hbad)
    apply hω
    simp only [G, Set.mem_ofPred_eq, cross]
    exact and_congr (agree 0 0 (fun h => .inl (.inl h)))
      (and_congr (agree y y (fun h => .inl (.inr h)))
        (and_congr (agree 0 y (fun h => .inr (.inl h))) (agree y 0 (fun h => .inr (.inr h)))))
  have hrate : |rate p - rate q| ≤ 4*(L+L+R) := by
    apply UshaCut.close_prob μ (G p) (G q)
    refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
    have hp := (measureReal_union_le (μ := μ) _ _).trans (add_le_add h00 hyy)
    have hq := (measureReal_union_le (μ := μ) _ _).trans (add_le_add h0y hy0)
    linarith
  linarith

end UshaChange

open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

open UshaPair UshaReplay UshaChange UshaFinite UshaCut

theorem Conjectures.EdgePublic.TothParameterContinuityModuli : (by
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

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))

∀ (t : ℝ) (i : Fin d), b ≤ t → t < β →
let y : X := fun j => if j = i then 1 else 0
let it := fun u ω j x => Nat.iterate (π u ω : X → X) j x
let inf := fun u ω x => ∀ j : ℕ, 0 < j → it u ω j x ≠ x
let den := fun u => (μ {ω | inf u ω 0}).toReal
let rate := fun u => (μ {ω | inf u ω 0 ∧ inf u ω y ∧
 (∀ j : ℕ, it u ω j 0 ≠ y ∧ it u ω j y ≠ 0)}).toReal
|den t-den β|+|rate t-rate β| ≤ C*Φ (1/(β-t)))) := by
  classical
  intro d hd
  have hd₀ : 0 < d := by omega
  refine ⟨β₀_Q5 d, by linarith [sixteen_le_β₀_Q5 d], ?_⟩
  intro M hM
  have hM16 := (sixteen_le_β₀_Q5 d).trans hM.le
  obtain ⟨A,hA,hs⟩ := time_scale hd M hM16
  let W := C_win_up d M
  have hW : 0 < W := (C_win_pos hd (by linarith : 1 ≤ M)).trans_le
    (C_win_uniform hd hM16 le_rfl)
  have hA₀ : 0 < A := by linarith
  refine ⟨5*(6*W+6*W+1)*A, by positivity, ?_⟩
  intro β hb hβM
  have h16 := (sixteen_le_β₀_Q5 d).trans hb
  have hβ : 0 < β := by linarith
  dsimp only
  intro Ω m μ hp bells hRange hMeas hPois π _hπ hspec t i ht₀ htβ
  have ht : 0 < t := by linarith [sixteen_le_β₀_Q5 d]
  let y : Lat d := fun j => if j = i then 1 else 0
  have hy : y ≠ 0 := by
    intro he
    simpa [y] using congrFun he i
  let D := A * Φ_fn d (1/(β-t))
  rcases hs (β-t) (sub_pos.mpr htβ) with hm | ⟨k,hk,hφ,hR⟩
  · have hu : ∀ S T : Set Ω, |μ.real S - μ.real T| ≤ 1 :=
      fun S T => close_prob μ S T (prob_one μ _)
    refine (add_le_add (hu _ _) (hu _ _)).trans ?_
    change (1:ℝ)+1 ≤ 5*(6*W+6*W+1)*A * Φ_fn d (1/(β-t))
    rw [mul_assoc]
    exact le_trans (by norm_num : (1:ℝ)+1 ≤ 5*1*1)
      (mul_le_mul (by linarith) hm (by norm_num) (by positivity))
  have hL : ∀ u, β₀_Q5 d ≤ u → u ≤ β →
      ∀ x z : Lat d, (x = 0 ∨ x = y) → (z = 0 ∨ z = y) →
        μ.real {ω | ¬ (∀ j : ℕ, 0 < j → ((π u ω : Lat d → Lat d)^[j]) x ≠ z) ∧
          ∀ j : ℕ, 0 < j → j < k → ((π u ω : Lat d → Lat d)^[j]) x ≠ z} ≤ 6*W*D := by
    intro u hbu hub x z hx hz
    have hu : 0 < u := by linarith [sixteen_le_β₀_Q5 d]
    obtain ⟨hr,hm,hp',hs'⟩ := UshaRestrict.restrict μ bells hRange hMeas hPois π hspec hu hub
    let B := UshaRestrict.cut bells u
    have ha : ∀ᵐ ω ∂μ, π u ω = πInf B u hu hd₀ hr ω :=
      ae_iff.mpr (ae_eq_πInf_of_frozen_spec hu hd₀ μ B hr hm hp' π hs')
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ 6*W))
    by_cases he : x = z
    · subst z
      exact late_same hd hbu hu hd₀ μ B hr hm hp' (π u) ha k hk (hub.trans hβM) x
    · apply late_pair hd hbu hu hd₀ μ B hr hm hp' (π u) ha k hk (hub.trans hβM) i x z
      change (x = 0 ∧ z = y) ∨ (x = y ∧ z = 0)
      rcases hx with hx|hx <;> rcases hz with hz|hz
      · exact (he (hx.trans hz.symm)).elim
      · exact Or.inl ⟨hx,hz⟩
      · exact Or.inr ⟨hx,hz⟩
      · exact (he (hx.trans hz.symm)).elim
  refine le_trans (UshaChange.change μ (π t) (π β) y hy k (6*W*D) D ?_ ?_) ?_
  · rintro r (rfl|rfl)
    · exact hL t ht₀ htβ.le
    · exact hL β hb le_rfl
  · intro x hx
    have hloc : ∀ j, (x j).natAbs ≤ 1 := by
      intro j
      rcases hx with rfl|rfl
      · simp
      · simp only [y]; split <;> norm_num
    refine (replay hβ hd₀ μ bells hRange hMeas hPois π hspec ht htβ k hk x hloc).trans ?_
    refine le_trans ?_ hR
    gcongr
  · change 5*(6*W*D+6*W*D+D) ≤ 5*(6*W+6*W+1)*A * Φ_fn d (1/(β-t))
    dsimp only [D]
    exact le_of_eq (by ring)
