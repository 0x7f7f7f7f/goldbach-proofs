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

lemma matched {d l k : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} {bells : LatEdge d → Ω → Finset ℝ}
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    {ω : Ω} (hGood : ω ∈ GoodInf bells β)
    (hL : 2*(k*k+3) ≤ l+3)
    (hshort : ∀ x : Lat d, (∀ i, (x i).natAbs ≤ k*k) →
      ω ∉ ⋃ n, FwdPathDyadic bells β x k n) :
    (∀ j : ℕ, 0 < j → j ≤ k → ((contTorusPerm bells β (l+3) hd ω : X d l → X d l)^[j]) 0 ≠ 0) ↔
    (∀ j : ℕ, 0 < j → j ≤ k → ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[j]) 0 ≠ 0) := by
  let p : X d l → X d l := contTorusPerm bells β (l+3) hd ω
  let q : Lat d → Lat d := πInf bells β hβ hd hRange ω
  have hred : red (l+3) (0 : Lat d) = 0 := by ext; simp [red]
  have hzero : emb (0 : X d l) = (0 : Lat d) := by
    rw [← hred]
    exact emb_red_of_natAbs_lt (fun i => by simp)
  have hpath (j : ℕ) (hj : j ≤ k) :
      emb (p^[j] 0) = q^[j] 0 ∧ ∀ i, (q^[j] 0 i).natAbs ≤ j*k := by
    induction j with
    | zero => exact ⟨hzero,by simp⟩
    | succ j ih =>
      obtain ⟨he,hr⟩ := ih (by omega)
      have hb : j*k + k ≤ k*k := by simpa [Nat.succ_mul] using Nat.mul_le_mul_right k hj
      have hx : red (l+3) (q^[j] 0) = p^[j] 0 := by rw [← he, red_emb]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.succ_mul, ← hx]
      exact oneRound hβ hd hRange hGood (q^[j] 0) hr (by omega : 2*(j*k+k+3) ≤ l+3)
        (hshort _ (fun i => by have := hr i; omega))
  constructor
  · intro hn j hj hj' he
    apply hn j hj hj'
    have h := (hpath j hj').1.trans he
    exact (red_emb _).symm.trans ((congrArg (red (l+3)) h).trans hred)
  · intro hn j hj hj' he
    apply hn j hj hj'
    exact ((hpath j hj').1).symm.trans ((congrArg emb he).trans hzero)

lemma compare {d : ℕ} {β : ℝ} (hβ : 0 < β) (hd : 0 < d)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (bells : LatEdge d → Ω → Finset ℝ)
    (hRange : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hMeas : ∀ e s t, Measurable (clockCount bells e s t))
    (hPois : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)))
    (l k : ℕ) (_hk : 1 ≤ k) (hL : 2*(k*k+3) ≤ l+3) :
    μ.real {ω | ¬ ((∀ j : ℕ, 0 < j → j ≤ k →
        ((contTorusPerm bells β (l+3) hd ω : X d l → X d l)^[j]) 0 ≠ 0) ↔
      (∀ j : ℕ, 0 < j → j ≤ k →
        ((πInf bells β hβ hd hRange ω : Lat d → Lat d)^[j]) 0 ≠ 0))} ≤
      (2*(k:ℝ)^2+1)^d * ((2*(d:ℝ)*β)^k/(k.factorial:ℝ)) := by
  let S := UshaRed.latBox (d := d) (fun _ => -((k*k:ℕ):ℤ)) (2*(k*k)+1)
  let T (x : Lat d) := ⋃ n, FwdPathDyadic bells β x k n
  let c := (2*(d:ℝ)*β)^k/(k.factorial:ℝ)
  have hsum : μ.real (⋃ x ∈ S, T x) ≤ (2*(k:ℝ)^2+1)^d * c := by
    refine (measureReal_biUnion_finset_le S T).trans ?_
    calc
      ∑ x ∈ S, μ.real (T x) ≤ ∑ _x ∈ S, c := by
        refine Finset.sum_le_sum fun x _ => ?_
        exact ENNReal.toReal_le_of_le_ofReal (by unfold c; positivity)
          (measure_iUnion_FwdPathDyadic_le hβ μ bells hMeas hPois x k)
      _ = (2*(k:ℝ)^2+1)^d * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp [S, UshaRed.card_latBox, pow_two]
  have hgood : μ.real (GoodInf bells β)ᶜ = 0 := by
    rw [Measure.real, measure_GoodInf_compl_eq_zero hβ μ bells hMeas hPois, ENNReal.toReal_zero]
  refine le_trans (b := μ.real ((GoodInf bells β)ᶜ ∪ ⋃ x ∈ S, T x)) (measureReal_mono ?_) ?_
  · intro ω hω
    by_cases hg : ω ∈ GoodInf bells β
    · by_contra hn
      apply hω (matched hβ hd hRange hg hL ?_)
      intro x hx hmem
      refine hn (Or.inr (Set.mem_iUnion₂.mpr ⟨x, ?_, hmem⟩))
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_Ico.mpr
      have := hx i
      push_cast
      omega
    · exact Or.inl hg
  · refine (measureReal_union_le _ _).trans ?_
    rw [hgood, zero_add]
    exact hsum

end UshaNear

namespace UshaSoft

open Filter Topology Finset
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CyclicFourierFejer
open Conjectures.EdgePublic.TothIntermediateArcExclusion.DiscreteExposureBase
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowPrep

/- The marking model and Q5 variance bound are from TothIntermediateArcExclusion.
The conditional average in CycleWindowQ14 motivates conditioning on the seam.
Here we apply Jensen twice at finite mesh and take a limit of first moments. -/

lemma mean_len {d l : ℕ} (β q : ℝ) (z : X d l) :
    avg d l β (fun σ => (1-q)^len d l σ z) = bL_cont d l β q := by
  have ht (x : X d l) : avg d l β (fun σ => (1-q)^len d l σ x) =
      avg d l β (fun σ => (1-q)^len d l σ z) := by
    rw [← avg_conj_shift d l β (x-z) (fun σ => (1-q)^len d l σ x)]
    apply congrArg (avg d l β)
    funext σ
    have he := len_conj_shift d l (x-z) σ z
    rw [show z + (x-z) = x by abel] at he
    rw [he]
  have hv : (V d l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (V_pos d l).ne'
  unfold bL_cont Z_cond
  rw [avg_mul_const, avg_sum]
  conv_rhs => arg 2; arg 2; ext x; rw [ht x]
  rw [sum_const, card_univ, card_X, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hv, one_mul]

lemma soft_marginal {d l : ℕ} (q : ℝ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    (∑ ξ : SoftCfg d l, if x ∈ blockedSeam d l σ ξ then softWeight d l q ξ else 0) =
      (1-q)^len d l σ x := by
  have hh := sum_softWeight_subset_blockedSeam d l σ {x} q
  simp only [singleton_subset_iff] at hh
  rw [hh, len_eq_cycleLen, ← card_cycleFinset]
  let C := cycleFinset σ x
  have hm : C ∈ permCycles σ := mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have hg : C ∈ (permCycles σ).filter (fun D => ¬Disjoint D {x}) :=
    mem_filter.mpr ⟨hm, not_disjoint_iff.mpr ⟨x, mem_cycleFinset_self _ _, mem_singleton_self _⟩⟩
  apply prod_eq_single_of_mem C hg
  intro D hD hne
  obtain ⟨hDmem,hDmeet⟩ := mem_filter.mp hD
  obtain ⟨y,hy,hyx⟩ := not_disjoint_iff.mp hDmeet
  rw [mem_singleton.mp hyx] at hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hDmem
  exact (hne (cycleFinset_eq_of_mem σ hy).symm).elim

lemma soft_box {d l : ℕ} (q : ℝ) (σ : Equiv.Perm (X d l)) (B : Finset (X d l)) :
    (∑ x ∈ B, (1-q)^len d l σ x) / (B.card:ℝ) =
    ∑ ξ : SoftCfg d l, softWeight d l q ξ *
      (((blockedSeam d l σ ξ ∩ B).card:ℝ) / (B.card:ℝ)) := by
  simp_rw [← soft_marginal q σ]
  rw [sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have he : (B.filter fun x => x ∈ blockedSeam d l σ ξ) = blockedSeam d l σ ξ ∩ B := by
    ext x
    simp [and_comm]
  rw [he]
  ring

lemma conditional_bound {d l N : ℕ} {β q : ℝ} (hp : 0 ≤ β/(N:ℝ))
    (hp' : β/(N:ℝ) ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (B : Finset (X d l)) (b : ℝ) :
    discAvg d l N β (fun σ => |(∑ x ∈ B, (1-q)^len d l σ x) / (B.card:ℝ) - b|) ^ 2 ≤
      ∑ a : SwitchCfg d l N × SoftCfg d l, jointWeight d l N (β/(N:ℝ)) q a *
      (((blockedSeam d l (permOf d l N a.1) a.2 ∩ B).card:ℝ) / (B.card:ℝ) - b)^2 := by
  let Xs := fun ω => (∑ x ∈ B, (1-q)^len d l (permOf d l N ω) x) / (B.card:ℝ)
  let Y := fun ω ξ => ((blockedSeam d l (permOf d l N ω) ξ ∩ B).card:ℝ) / (B.card:ℝ)
  have hw := bernWeight_nonneg d l N (β/(N:ℝ)) hp hp'
  have hv := softWeight_nonneg d l hq hq'
  rw [Fintype.sum_prod_type]
  refine (Real.pow_arith_mean_le_arith_mean_pow_of_even univ
    (bernWeight d l N (β/(N:ℝ))) (fun ω => |Xs ω - b|)
    (fun ω _ => hw ω) (sum_bernWeight_eq_one d l N _) even_two).trans ?_
  refine sum_le_sum fun ω _ => ?_
  rw [sq_abs]
  have he : Xs ω - b = ∑ ξ, softWeight d l q ξ * (Y ω ξ - b) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_softWeight_eq_one, one_mul]
    exact congrArg (fun c => c - b) (soft_box q (permOf d l N ω) B)
  rw [he]
  have hj := Real.pow_arith_mean_le_arith_mean_pow_of_even univ (softWeight d l q)
    (fun ξ => Y ω ξ - b) (fun ξ _ => hv ξ) (sum_softWeight_eq_one d l q) even_two
  refine (mul_le_mul_of_nonneg_left hj (hw ω)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl (fun ξ _ => (mul_assoc _ _ _).symm)

lemma compare_centers {d l N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hN : β ≤ (N:ℝ))
    (f : Equiv.Perm (X d l) → ℝ) (b c : ℝ) :
    discAvg d l N β (fun σ => |f σ - c|) ≤
      discAvg d l N β (fun σ => |f σ - b|) + |b-c| := by
  refine (discAvg_mono d l N β hβ hN _ (fun σ => |f σ - b| + |b-c|)
    (fun σ => abs_sub_le (f σ) b c)).trans_eq ?_
  unfold discAvg
  simp only [mul_add, sum_add_distrib, ← sum_mul, sum_bernWeight_eq_one, one_mul]

lemma sqrt_bound {r C t : ℝ} (d : ℕ) (hr : 0 ≤ r) (hC : 0 ≤ C) (ht : 0 ≤ t) :
    Real.sqrt (C * (r ^ (2 - (d:ℝ)) + t)) ≤
      Real.sqrt C * (r ^ (1 - (d:ℝ)/2) + Real.sqrt t) := by
  rw [Real.sqrt_mul hC]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ht, ← Real.rpow_mul_natCast hr,
    show (1 - (d:ℝ)/2) * ((2:ℕ):ℝ) = 2 - (d:ℝ) by push_cast; ring]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

lemma soft_fluct {d l r : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l+3) (hlo : 2*b0_coarse d β ≤ r) (hhi : r ≤ l+3)
    {q : ℝ} (hloq : B_boot d β * (k_boot d β : ℝ) / (V d l : ℝ) ≤ q)
    (hq : 0 < q) (hhiQ : q ≤ 1/4) (z : X d l) :
    avg d l β (fun σ => |(∑ x ∈ box d l z r, (1-q)^len d l σ x) / (r:ℝ)^d -
      avg d l β (fun τ => (1-q)^len d l τ z)|) ≤
      Real.sqrt (2+3*C_Q5 d β) *
        ((r:ℝ)^(1-(d:ℝ)/2) + Real.sqrt ((q*(V d l:ℝ))⁻¹)) := by
  have h16 := (sixteen_le_β₀_Q5 d).trans hb
  have hβ : 0 ≤ β := by linarith
  have hC : 0 ≤ 2+3*C_Q5 d β := by linarith [C_Q5_pos hd (show 1 ≤ β by linarith)]
  let B := box d l z r
  let f := fun σ => (∑ x ∈ B, (1-q)^len d l σ x) / (B.card:ℝ)
  let c := bL_cont d l β q
  let b := fun N : ℕ => bL d l N (β/(N:ℝ)) q
  let D := Real.sqrt ((2+3*C_Q5 d β) * ((r:ℝ)^(2-(d:ℝ)) + (q*(V d l:ℝ))⁻¹))
  have hcard : (B.card:ℝ) = (r:ℝ)^d := by exact_mod_cast card_box d l z r hhi
  rw [mean_len β q z, ← hcard]
  refine le_trans (b := D) ?_ (sqrt_bound d (by positivity) hC (by positivity))
  have hlim : Tendsto (fun N => D + |b N - c|) atTop (𝓝 D) := by
    simpa only [sub_self, abs_zero, add_zero] using
      (((tendsto_bL_cont d l hβ q).sub_const (bL_cont d l β q)).abs.const_add D)
  apply le_of_tendsto_of_tendsto (tendsto_discAvg_avg d l β hβ (fun σ => |f σ - c|)) hlim
  filter_upwards [eventually_ge_atTop (N_Q5 d l β r q), eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop β)] with N hN hN1 hNβ
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN1
  have hp : β/(N:ℝ) ≤ 1 := (div_le_one hn).mpr hNβ
  have h2 := conditional_bound (d := d) (l := l) (div_nonneg hβ hn.le) hp hq.le
    (by linarith) B (b N)
  exact (compare_centers hβ hNβ f (b N) c).trans (add_le_add
    (Real.le_sqrt_of_sq_le (h2.trans
      (box_var_blockedFrac_Q5 hd hb hL hlo hhi hloq hhiQ hN z))) le_rfl)

end UshaSoft

namespace UshaScale

open Conjectures.EdgePublic.TothIntermediateArcExclusion
open TorusModel CoarseDirtyTail DetourFlowEnergy SparsityBootstrapBase SparsityBootstrap
open BoxVarianceQ5 CycleWindowQ14

lemma boot_uniform (d : ℕ) {β M : ℝ} (hβ : 1 ≤ β) (hβM : β ≤ M) :
    B_boot d β ≤ B_boot d M ∧ k_boot d β ≤ k_boot d M := by
  have h₁ := p_boot_pos (zero_lt_one.trans_le hβ)
  have h₂ := p_boot_pos (zero_lt_one.trans_le (hβ.trans hβM))
  have h₃ : p_boot M ≤ p_boot β :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hβ) hβM (by norm_num)
  constructor
  · exact div_le_div_of_nonneg_left (zero_le_one.trans (C0_boot_ge_one d)) h₂ h₃
  · have hl := Real.log_le_log (one_div_pos.mpr h₁) (one_div_le_one_div_of_le h₂ h₃)
    unfold k_boot
    gcongr

lemma Bk_uniform (d : ℕ) {β M : ℝ} (hβ : 1 ≤ β) (hβM : β ≤ M) :
    B_boot d β * (k_boot d β : ℝ) ≤ B_boot d M * (k_boot d M : ℝ) := by
  obtain ⟨h,h'⟩ := boot_uniform d hβ hβM
  exact mul_le_mul h (Nat.cast_le.mpr h') (Nat.cast_nonneg _)
    (div_nonneg (zero_le_one.trans (C0_boot_ge_one d))
      (p_boot_pos (zero_lt_one.trans_le (hβ.trans hβM))).le)

lemma L₀_Q5_uniform (d : ℕ) {β M : ℝ} (hβ : 1 ≤ β) (hβM : β ≤ M) :
    L₀_Q5 d β ≤ L₀_Q5 d M := by
  obtain ⟨hB,hk⟩ := boot_uniform d hβ hβM
  have h₀ := p_boot_pos (zero_lt_one.trans_le (hβ.trans hβM))
  have h₁ : p_boot M ≤ p_boot β :=
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hβ) hβM (by norm_num)
  have hden : (p_boot M) ^ k_boot d M ≤ (p_boot β) ^ k_boot d β :=
    (pow_le_pow_of_le_one h₀.le (p_boot_le_one (hβ.trans hβM)) hk).trans
      (pow_le_pow_left₀ h₀.le h₁ _)
  have hM0 : 1 ≤ M0_sp d := le_max_right _ _
  have hA : A_boot d β ≤ A_boot d M := by unfold A_boot; gcongr
  have hb := b0_coarse_mono d hβM
  unfold L₀_Q5 L₀_boot
  gcongr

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

lemma tailBound {d k : ℕ} (hk : 4 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (2*(k:ℝ)^2+1)^d * (t^k / (k.factorial : ℝ)) * (Z_fn k)^(d-2) ≤
      Real.exp (2^(5*d) * t) := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hbox : 2 * (k : ℝ)^2 + 1 ≤ (k : ℝ)^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg (k : ℝ))]
  have hpower : (2 * (k : ℝ)^2 + 1)^d * (Z_fn k)^(d-2) ≤ ((2:ℝ)^(5*d))^k := by
    have hpos := Z_fn_pos (Nat.cast_nonneg k)
    calc
      _ ≤ ((k : ℝ)^3)^d * ((k : ℝ)^2)^(d-2) := by
        have := zbound hk
        gcongr
      _ ≤ (k : ℝ)^(5*d) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ ((2 : ℝ)^k)^(5*d) :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le) _
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]
  refine le_trans ?_ (Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ (2:ℝ)^(5*d)*t) k)
  rw [mul_pow, ← mul_div_assoc, div_mul_eq_mul_div, mul_right_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpower (by positivity)) (by positivity)

lemma scale {d : ℕ} (hd : 3 ≤ d) (M : ℝ) (hM : 16 ≤ M) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (l n : ℕ), 1 ≤ n → n ≤ V d l →
      (1 ≤ A * Φ_fn d n) ∨ (∃ k : ℕ, 4 ≤ k ∧ k ≤ n ∧ 2*(k*k+3) ≤ l+3 ∧
        Φ_fn d k ≤ A * Φ_fn d n ∧ (k:ℝ)/n ≤ A * Φ_fn d n ∧
        (2*(k:ℝ)^2+1)^d * ((2*(d:ℝ)*M)^k/(k.factorial:ℝ)) ≤ A * Φ_fn d n) := by
  let t := 2*(d:ℝ)*M
  let S := (Real.exp 1 + (4 : ℝ)^(3*d))^(d-2)
  let D := ((3*d+1 : ℕ) : ℝ)
  let E := 1 + Real.exp (2^(5*d) * t)
  let A := 1 + S + D^(d-2) * E
  have hS : 0 ≤ S := by unfold S; positivity
  have hD : 0 < D := by unfold D; positivity
  have hE : 1 ≤ E := le_add_of_nonneg_right (Real.exp_pos _).le
  have hDE : 0 ≤ D^(d-2) * E := mul_nonneg (by positivity) (zero_le_one.trans hE)
  refine ⟨A, by unfold A; linarith, ?_⟩
  intro l n hn hV
  let k := Nat.nthRoot (3*d) n
  have ha : 3*d ≠ 0 := by omega
  have hkn : k^(3*d) ≤ n := (Nat.le_nthRoot_iff ha).mp le_rfl
  have hk' := (Nat.le_self_pow ha k).trans hkn
  have hzn := Z_fn_pos (Nat.cast_nonneg n)
  by_cases hk : 4 ≤ k
  · right
    have hsize : k^3 ≤ l+3 := by
      apply (Nat.pow_le_pow_iff_left (by omega : d ≠ 0)).mp
      rw [← pow_mul]
      exact hkn.trans hV
    have hbox : 2*(k*k+3) ≤ k^3 := by nlinarith [Nat.mul_le_mul_right (k*k) hk]
    refine ⟨k, hk, hk', hbox.trans hsize, ?_⟩
    have hzk := Z_fn_pos (Nat.cast_nonneg k)
    have hratio : Z_fn n ≤ D * Z_fn k :=
      ratio (a := 3*d) (by omega) hk' ((Nat.nthRoot_lt_iff ha).mp (Nat.lt_succ_self k))
    have transfer {x : ℝ} (hx : 0 ≤ x) (hxk : x * (Z_fn k)^(d-2) ≤ E) :
        x ≤ A * Φ_fn d n := by
      rw [scaledPhi hd, mul_one_div, le_div_iff₀ (by positivity)]
      calc
        _ ≤ x * (D * Z_fn k)^(d-2) := by gcongr
        _ = D^(d-2) * (x * (Z_fn k)^(d-2)) := by rw [mul_pow, mul_left_comm]
        _ ≤ D^(d-2) * E := mul_le_mul_of_nonneg_left hxk (by positivity)
        _ ≤ A := le_add_of_nonneg_left (by positivity)
    refine ⟨transfer (Φ_fn_pos d (Nat.cast_nonneg k)).le ?_, transfer (by positivity) ?_, ?_⟩
    · rw [scaledPhi hd, div_mul_cancel₀ _ (by positivity)]
      exact hE
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc
        _ ≤ (k : ℝ) * ((k : ℝ)^2)^(d-2) := by
          have := zbound hk
          gcongr
        _ ≤ (k : ℝ)^(3*d) := by
          rw [← pow_mul, ← pow_succ']
          exact pow_le_pow_right₀ hk1 (by omega)
        _ ≤ (n : ℝ) := by exact_mod_cast hkn
        _ ≤ E * n := le_mul_of_one_le_left (by positivity) hE
    · have ht : 0 ≤ t := by
        unfold t
        have : 0 ≤ M := by linarith
        positivity
      apply transfer
      · have : 0 ≤ M := by linarith
        positivity
      exact (tailBound hk ht).trans (le_add_of_nonneg_left zero_le_one)
  · left
    have hsmall : n < 4^(3*d) := (Nat.nthRoot_lt_iff ha).mp (by exact lt_of_not_ge hk)
    have hz : Z_fn n ≤ Real.exp 1 + (4 : ℝ)^(3*d) :=
      (Z_fn_le_log (Nat.cast_nonneg n)).trans ((Real.log_le_self (by positivity)).trans
        (add_le_add le_rfl (by exact_mod_cast hsmall.le)))
    rw [scaledPhi hd, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    have hzs : (Z_fn n)^(d-2) ≤ S := pow_le_pow_left₀ hzn.le hz _
    unfold A
    linarith

end UshaScale

namespace UshaCut
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail UshaNear UshaScale UshaSoft
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion

lemma law_exact {d : ℕ} {β : ℝ} (hβ : 0 < β) (hdp : 0 < d)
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
    μ.real {ω | P (contTorusPerm bells β (l+3) hdp ω)} =
      avg d l β (fun σ => if P σ then (1:ℝ) else 0) := by
  refine le_antisymm (prob_by_avg hβ hdp μ bells hRange hMeas hPois l P) ?_
  let U := {ω | P (contTorusPerm bells β (l+3) hdp ω)}
  have h₁ : 1 ≤ μ.real U + μ.real Uᶜ := by
    simpa [measureReal_def] using (measureReal_union_le (μ := μ) U Uᶜ)
  have h₂ : μ.real Uᶜ ≤ 1 - avg d l β (fun σ => if P σ then (1:ℝ) else 0) := by
    refine (prob_by_avg hβ hdp μ bells hRange hMeas hPois l (fun σ => ¬ P σ)).trans ?_
    rw [← avg_const d l β 1, ← avg_sub]
    refine avg_mono _ _ _ hβ.le _ _ ?_
    intro σ
    by_cases h : P σ <;> simp [h,avg_const]
  change _ ≤ μ.real U
  linarith

lemma no_return {d l k : ℕ} (σ : Equiv.Perm (X d l)) :
    k < len d l σ 0 ↔ ∀ j : ℕ, 0 < j → j ≤ k → ((σ : X d l → X d l)^[j]) 0 ≠ 0 := by
  obtain ⟨hpos,_,hret,hmin⟩ := len_spec d l σ 0
  exact ⟨fun h j hj hjk => hmin j hj (hjk.trans_lt h),
    fun h => lt_of_not_ge fun hle => h _ hpos hle hret⟩

lemma avg_shift_len {d l : ℕ} (β : ℝ) (g : ℕ → ℝ) (z : X d l) :
    avg d l β (fun σ => g (len d l σ z)) = avg d l β (fun σ => g (len d l σ 0)) := by
  rw [← avg_conj_shift d l β z (fun σ => g (len d l σ z))]
  apply congrArg (avg d l β)
  funext σ
  simpa only [zero_add] using congrArg g (len_conj_shift d l z σ 0)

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

namespace UshaSoft

open Finset
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion

lemma complement_error {α : Type} (B : Finset α) (R : ℝ) (hc : (B.card:ℝ) = R)
    (hr : 0 < R) (u v : α → ℝ) (η c : ℝ) :
    |(∑ x ∈ B, u x) / R - η| ≤
      (1 / R) * (∑ x ∈ B, |u x - (1 - v x)|) +
        |(∑ x ∈ B, v x) / R - c| + |(1-c)-η| := by
  have he : (∑ x ∈ B, u x) / R - (1 - (∑ x ∈ B, v x) / R) =
      (1 / R) * ∑ x ∈ B, (u x - (1 - v x)) := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, hc]
    field_simp
  have ha : |(∑ x ∈ B, u x) / R - (1 - (∑ x ∈ B, v x) / R)| ≤
      (1 / R) * ∑ x ∈ B, |u x - (1 - v x)| := by
    rw [he, abs_mul, abs_of_pos (one_div_pos.mpr hr)]
    exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
  refine (abs_sub_le _ (1-c) _).trans (add_le_add ?_ le_rfl)
  refine (abs_sub_le _ (1 - (∑ x ∈ B, v x) / R) _).trans (add_le_add ha ?_)
  rw [sub_sub_sub_cancel_left, abs_sub_comm]

lemma transfer_box {d l r : ℕ} {β D H η P : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r)
    (hhi : r ≤ l+3) (z : X d l) (f g : Equiv.Perm (X d l) → X d l → ℝ)
    (hp : |avg d l β (fun σ => f σ z)-η| ≤ P)
    (hdiff : ∀ x, avg d l β (fun σ => |f σ x - (1 - g σ x)|) ≤ D)
    (hfl : avg d l β (fun σ => |(∑ x ∈ box d l z r, g σ x) / (r:ℝ)^d -
      avg d l β (fun τ => g τ z)|) ≤ H) :
    avg d l β (fun σ => |(∑ x ∈ box d l z r, f σ x) / (r:ℝ)^d - η|) ≤ P + 2*D + H := by
  let c := avg d l β (fun τ => g τ z)
  have hc : |(1-c)-η| ≤ D + P := by
    have hz := (avg_abs_le d l hβ (fun σ => f σ z - (1 - g σ z))).trans (hdiff z)
    rw [avg_sub, avg_sub, avg_const, abs_sub_comm] at hz
    exact (abs_sub_le _ (avg d l β (fun σ => f σ z)) _).trans (add_le_add hz hp)
  have hcard : ((box d l z r).card:ℝ) = (r:ℝ)^d := by exact_mod_cast card_box d l z r hhi
  have hrp : 0 < (r:ℝ)^d := by positivity
  refine (avg_mono d l β hβ _ _ (fun σ =>
    complement_error (box d l z r) _ hcard hrp (f σ) (g σ) η c)).trans ?_
  rw [avg_add, avg_add, avg_const, avg_mul_const, avg_sum]
  have hs : (1 / (r:ℝ)^d) * (∑ x ∈ box d l z r, avg d l β
      (fun σ => |f σ x - (1-g σ x)|)) ≤ D := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := box d l z r)
      (fun x _ => hdiff x)) (one_div_pos.mpr hrp).le).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, hcard, ← mul_assoc, one_div_mul_cancel hrp.ne', one_mul]
  exact (add_le_add (add_le_add hs hfl) hc).trans_eq (by ring)

lemma trivial_box {d l r : ℕ} {β η : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r)
    (hhi : r ≤ l+3) (z : X d l) (f : Equiv.Perm (X d l) → X d l → ℝ)
    (hf : ∀ σ x, 0 ≤ f σ x ∧ f σ x ≤ 1) (hη : 0 ≤ η ∧ η ≤ 1) :
    avg d l β (fun σ => |(∑ x ∈ box d l z r, f σ x) / (r:ℝ)^d - η|) ≤ 1 := by
  apply avg_le_const d l β 1 hβ
  intro σ
  have h0 : 0 ≤ (∑ x ∈ box d l z r, f σ x) / (r:ℝ)^d :=
    div_nonneg (sum_nonneg fun x _ => (hf σ x).1) (by positivity)
  have h1 : (∑ x ∈ box d l z r, f σ x) / (r:ℝ)^d ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (r:ℝ)^d)).mpr
    refine (sum_le_sum (s := box d l z r) (fun x _ => (hf σ x).2)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, mul_one, card_box d l z r hhi, Nat.cast_pow]
  rw [abs_sub_le_iff]
  constructor <;> linarith [hη.1,hη.2]

end UshaSoft

namespace UshaThreshold

open Conjectures.EdgePublic.TothIntermediateArcExclusion
open TorusModel PoissonInsertion SparsityBootstrap BoxVarianceQ5 CycleWindowQ14

lemma window {d l k : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
    (hL : L₀_Q5 d β ≤ l+3) (hk : 4 ≤ k) {W : ℝ} (hw : C_win d β ≤ W)
    (hbw : 4 * (B_boot d β * (k_boot d β : ℝ)) ≤ W) (x : X d l) :
    ∀ m : ℕ, k ≤ m → m ≤ V d l →
      avg d l β (fun σ => if k ≤ len d l σ x ∧ len d l σ x ≤ m then (1:ℝ) else 0) ≤
        W * (Φ_fn d k + (m:ℝ)/(V d l:ℝ)) := by
  intro m hm hmV
  have hβ := (sixteen_le_β₀_Q5 d).trans hb
  have hp := Φ_fn_pos d (Nat.cast_nonneg k)
  have hW := (C_win_pos hd (by linarith : 1 ≤ β)).le.trans hw
  have hv : (0 : ℝ) < V d l := Nat.cast_pos.mpr (V_pos _ _)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  by_cases he : B_boot d β * (k_boot d β : ℝ) / V d l ≤ 1 / (4 * (m : ℝ))
  · exact (prob_cycle_window_le hd hb hL hk hm hmV he x).trans
      (mul_le_mul_of_nonneg_right hw (by positivity))
  · rw [div_le_div_iff₀ hv (by positivity), one_mul, not_le] at he
    refine (avg_le_const d l β 1 (by linarith) _ (by intro σ; split <;> norm_num)).trans ?_
    refine le_trans (b := W * ((m : ℝ)/V d l)) ?_
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp.le) hW)
    rw [← mul_div_assoc, le_div_iff₀ hv, one_mul]
    exact he.le.trans (by rw [← mul_assoc, mul_comm _ 4]; gcongr)

lemma point {k n m j : ℕ} {a : ℝ} (hk : 4 ≤ k) (hkn : k ≤ n) (hnm : n ≤ m)
    (ha : 0 ≤ a) (ht : m < j → (n:ℝ) ≤ a*j) :
    |(if n < j then (1:ℝ) else 0) - (1 - (1-1/(n:ℝ))^j)| ≤
      (k:ℝ)/n + a + (if k ≤ j ∧ j ≤ m then 1 else 0) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn' := zero_lt_one.trans_le hn
  have hq : 0 ≤ 1/(n:ℝ) := by positivity
  have hu : 1/(n:ℝ) ≤ 1 := (div_le_one hn').mpr hn
  have hu' := sub_nonneg.mpr hu
  have hz : 0 ≤ (1-1/(n:ℝ))^j := pow_nonneg hu' _
  have hl : (1-1/(n:ℝ))^j ≤ 1 := pow_le_one₀ hu' (by linarith)
  have hk' : 0 ≤ (k:ℝ) / n := by positivity
  rcases lt_or_ge j k with hj | hj
  · have hsub := one_add_mul_le_pow (by linarith : -2 ≤ -(1/(n:ℝ))) j
    rw [← sub_eq_add_neg, mul_neg, mul_one_div] at hsub
    have hjk : (j:ℝ)/n ≤ (k:ℝ)/n := by gcongr
    rw [ite_eq_right (by omega : ¬ n < j), ite_eq_right (by omega : ¬ (k ≤ j ∧ j ≤ m)),
      zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · rcases le_or_gt j m with hm | hm
    · rw [ite_eq_left (And.intro hj hm), abs_le]
      split <;> constructor <;> linarith
    have hpow : (1-1/(n:ℝ))^j * ((j:ℝ)/n) ≤ 1 := by
      have hsub := one_add_mul_le_pow (by linarith : -2 ≤ 1/(n:ℝ)) j
      rw [mul_one_div] at hsub
      calc
        _ ≤ (1-1/(n:ℝ))^j * (1+1/(n:ℝ))^j :=
          mul_le_mul_of_nonneg_left (by linarith) hz
        _ ≤ 1 := by
          rw [← mul_pow]
          exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (1/(n:ℝ))])
    rw [← mul_div_assoc, div_le_one hn'] at hpow
    have hjp : (0:ℝ) < j := Nat.cast_pos.mpr (by omega)
    have := (mul_le_mul_iff_left₀ hjp).mp (hpow.trans (ht hm))
    rw [ite_eq_left (by omega : n < j), ite_eq_right (by omega : ¬ (k ≤ j ∧ j ≤ m)),
      sub_sub_cancel, abs_of_nonneg hz]
    linarith

lemma threshold {d l n k : ℕ} {β W : ℝ} (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hkn : k ≤ n) (hn : n ≤ V d l) (hW : 0 ≤ W) (x : X d l)
    (hwin : ∀ m : ℕ, k ≤ m → m ≤ V d l →
      avg d l β (fun σ => if k ≤ len d l σ x ∧ len d l σ x ≤ m then (1:ℝ) else 0) ≤
        W * (Φ_fn d k + (m:ℝ)/(V d l:ℝ))) :
    avg d l β (fun σ => |(if n < len d l σ x then (1:ℝ) else 0) -
        (1 - (1-1/(n:ℝ))^len d l σ x)|) ≤
      (k:ℝ)/n + Real.sqrt ((n:ℝ)/(V d l:ℝ)) +
        W * (Φ_fn d k + Real.sqrt ((n:ℝ)/(V d l:ℝ))) := by
  let a := Real.sqrt ((n:ℝ)/(V d l:ℝ))
  let m := ⌊a * (V d l : ℝ)⌋₊
  have hv : (0 : ℝ) < V d l := Nat.cast_pos.mpr (V_pos _ _)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha' : a ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hv).mpr (Nat.cast_le.mpr hn))
  have he : (n:ℝ) = a * (a * V d l) := by
    rw [← mul_assoc, ← sq]
    unfold a
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  have hm : n ≤ m := Nat.le_floor (he.trans_le (mul_le_of_le_one_left (by positivity) ha'))
  have hmV : m ≤ V d l :=
    Nat.floor_le_of_le (mul_le_of_le_one_left hv.le ha')
  have hm' : (m:ℝ)/V d l ≤ a := (div_le_iff₀ hv).mpr (Nat.floor_le (by positivity))
  have ht (j : ℕ) (hj : m < j) : (n:ℝ) ≤ a * j :=
    he.trans_le (mul_le_mul_of_nonneg_left ((Nat.floor_lt (by positivity)).mp hj).le ha)
  refine le_trans (avg_mono d l β hβ _
    (fun σ => (k:ℝ)/n + a + (if k ≤ len d l σ x ∧ len d l σ x ≤ m then 1 else 0))
      (fun σ => point hk hkn hm ha (ht _))) ?_
  rw [avg_add, avg_const]
  exact add_le_add le_rfl ((hwin m (hkn.trans hm) hmV).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hm') hW))

end UshaThreshold

namespace UshaCut
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail UshaNear UshaScale UshaSoft
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open UshaThreshold

def hard {d l : ℕ} (n : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) : ℝ :=
  if n < len d l σ x then 1 else 0

lemma hard_bounds {d l : ℕ} (n : ℕ) (σ : Equiv.Perm (X d l)) (x : X d l) :
    0 ≤ hard n σ x ∧ hard n σ x ≤ 1 := by
  unfold hard
  split <;> norm_num

noncomputable def density {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Ω → Equiv.Perm (Lat d)) : ℝ :=
  μ.real {ω | ∀ j : ℕ, 0 < j → ((ν ω : Lat d → Lat d)^[j]) 0 ≠ 0}

lemma compare_k {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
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
    (l k : ℕ) (hk : 4 ≤ k) (hL : 2*(k*k+3) ≤ l+3) (z : X d l) :
    |avg d l β (fun σ => hard k σ z) - density μ (πInf bells β hβ hdp hRange)| ≤
    (2*(k:ℝ)^2+1)^d * ((2*(d:ℝ)*β)^k/(k.factorial:ℝ)) + C_win d β * Φ_fn d k := by
  let ν := πInf bells β hβ hdp hRange
  let U := {ω | ∀ j : ℕ, 0 < j → j ≤ k →
    ((contTorusPerm bells β (l+3) hdp ω : X d l → X d l)^[j]) 0 ≠ 0}
  let A := {ω | ∀ j : ℕ, 0 < j → j ≤ k → ((ν ω : Lat d → Lat d)^[j]) 0 ≠ 0}
  let B := {ω | ∀ j : ℕ, 0 < j → ((ν ω : Lat d → Lat d)^[j]) 0 ≠ 0}
  let D := {ω | ω ∉ B ∧ ∀ j : ℕ, 0 < j → j < k → ((ν ω : Lat d → Lat d)^[j]) 0 ≠ 0}
  have hu : avg d l β (fun σ => hard k σ z) = μ.real U := by
    have hu' : U = {ω | k < len d l (contTorusPerm bells β (l+3) hdp ω) 0} :=
      Set.ext fun _ => (no_return _).symm
    rw [hu',law_exact hβ hdp μ bells hRange hMeas hPois l (fun σ => k < len d l σ 0)]
    exact avg_shift_len β (fun j => if k < j then 1 else 0) z
  have huA := close_prob μ U A (UshaNear.compare hβ hdp μ bells hRange hMeas hPois l k
    (by omega) hL)
  have hd' : μ.real D ≤ C_win d β * Φ_fn d k :=
    tail_le hd hb hβ hdp μ bells hRange hMeas hPois ν (Eventually.of_forall fun _ => rfl) k hk
  have hAB : |μ.real A - μ.real B| ≤ C_win d β * Φ_fn d k := by
    apply close_prob μ A B
    refine le_trans (measureReal_mono ?_) hd'
    intro ω hw
    have hsub : ω ∈ B → ω ∈ A := fun h j hj _ => h j hj
    have hA : ω ∈ A := by
      by_contra h
      exact hw ⟨fun ht => (h ht).elim,hsub⟩
    exact ⟨fun hh => hw ⟨fun _ => hh,hsub⟩,fun j hj hjk => hA j hj hjk.le⟩
  rw [hu]
  exact (abs_sub_le (μ.real U) (μ.real A) (μ.real B)).trans (add_le_add huA hAB)

lemma window_shift {d l k n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (hkn : k ≤ n) (z : X d l) :
    |avg d l β (fun σ => hard n σ z) - avg d l β (fun σ => hard k σ z)| ≤
      avg d l β (fun σ => if k ≤ len d l σ z ∧ len d l σ z ≤ n then (1:ℝ) else 0) := by
  rw [← avg_sub]
  refine (avg_abs_le d l hβ _).trans (avg_mono d l β hβ _ _ ?_)
  intro σ
  unfold hard
  split_ifs <;> first | omega | norm_num

end UshaCut

namespace UshaCut
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail UshaNear UshaScale UshaSoft
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open UshaThreshold

lemma point_cost {W a b c v H : ℝ} (hW : 1 ≤ W) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hb : b ≤ W*a) (hc : c ≤ W*a) (hH : H ≤ W) (hb0 : 0 ≤ b) :
    W * (b + v) + (c + H*b) ≤ 4*W^2 * (a + v) := by
  have hW0 : 0 ≤ W := by linarith
  have hW2 : W ≤ W^2 := by nlinarith
  have h₁ := mul_le_mul_of_nonneg_left hb hW0
  have h₂ := mul_le_mul_of_nonneg_right hH hb0
  have h₃ := mul_le_mul_of_nonneg_right hW2 ha
  have h₄ := mul_le_mul_of_nonneg_right hW2 hv
  linarith only [h₁,h₂,h₃,h₄,hc,mul_nonneg (sq_nonneg W) ha,mul_nonneg (sq_nonneg W) hv]

lemma space_cost {W a b c v H R : ℝ} (hW : 1 ≤ W) (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hv1 : v ≤ 1) (hb : b ≤ W*a) (hc : c ≤ W*a) (hH : H ≤ W) (hR : 0 ≤ R) :
    4*W^2*(a+v) + 2*(c + Real.sqrt v + W*(b + Real.sqrt v)) +
      H * (R + Real.sqrt v) ≤ 12*W^2 * (a+R+Real.sqrt v) := by
  have hW0 : 0 ≤ W := by linarith
  have hW2 : W ≤ W^2 := by nlinarith
  have hv' := Real.le_sqrt_of_sq_le (show v^2 ≤ v by nlinarith)
  have hs := Real.sqrt_nonneg v
  have h₁ := mul_le_mul_of_nonneg_left hb hW0
  have h₂ := mul_le_mul_of_nonneg_right hH (add_nonneg hR hs)
  have h₃ := mul_le_mul_of_nonneg_right hW2 ha
  have h₄ := mul_le_mul_of_nonneg_right hW2 hs
  have h₅ := mul_le_mul_of_nonneg_right hW2 hR
  have h₆ := mul_le_mul_of_nonneg_right hW hs
  have h₇ := mul_le_mul_of_nonneg_left hv' (sq_nonneg W)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hc,mul_nonneg (sq_nonneg W) ha,
    mul_nonneg (sq_nonneg W) hs,mul_nonneg (sq_nonneg W) hR]

lemma small_side {d r m : ℕ} (hr : 1 ≤ r) (hlt : r < 2*m) :
    1 ≤ (2*(m:ℝ))^d * (r:ℝ)^(1-(d:ℝ)/2) := by
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ : (r:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hlt.le
  have hp : 0 < (r:ℝ) := by linarith
  calc
    1 = (r:ℝ)^d * (r:ℝ)^(-(d:ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hp.le h₂ d)
      (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [(Nat.cast_nonneg (α := ℝ) d)]))
      (by positivity) (by positivity)

end UshaCut

namespace UshaCut
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail UshaNear UshaScale UshaSoft
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open UshaThreshold

lemma regular {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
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
    {W : ℝ} (hW : 1 ≤ W) (hw : C_win d β ≤ W)
    (hbw : 4 * (B_boot d β * (k_boot d β : ℝ)) ≤ W)
    (hqW : Real.sqrt (2+3*C_Q5 d β) ≤ W)
    (hrW : (2 * (b0_coarse d β : ℝ))^d ≤ W)
    {l n r : ℕ} (z : X d l) (hn : 1 ≤ n) (hV : n ≤ V d l)
    (hr : 1 ≤ r) (hhi : r ≤ l+3)
    (hL : L₀_Q5 d β ≤ l+3) {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n)
    (hinter : 2*(k*k+3) ≤ l+3) (hφ : Φ_fn d k ≤ W * Φ_fn d n)
    (hkn' : (k:ℝ)/n ≤ W * Φ_fn d n)
    (hc : (2*(k:ℝ)^2+1)^d * ((2*(d:ℝ)*β)^k/(k.factorial:ℝ)) ≤ W * Φ_fn d n) :
    let η := density μ (πInf bells β hβ hdp hRange)
    |avg d l β (fun σ => hard n σ z) - η| ≤ 12 * W^2 * (Φ_fn d n + (n:ℝ)/V d l) ∧
    avg d l β (fun σ => |(∑ x ∈ box d l z r, hard n σ x)/(r:ℝ)^d - η|) ≤
      12 * W^2 * (Φ_fn d n + (r:ℝ)^(1-(d:ℝ)/2) + Real.sqrt ((n:ℝ)/V d l)) := by
  intro η
  have hW0 : 0 ≤ W := by linarith
  have hw2 : W ≤ 12 * W^2 := by nlinarith
  have hV0 : (0:ℝ) < V d l := Nat.cast_pos.mpr (V_pos _ _)
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hu : (0:ℝ) ≤ (n:ℝ)/V d l := by positivity
  have hu1 : (n:ℝ)/V d l ≤ 1 := (div_le_one hV0).mpr (by exact_mod_cast hV)
  have hfn := (Φ_fn_pos d (Nat.cast_nonneg n)).le
  have hfk := (Φ_fn_pos d (Nat.cast_nonneg k)).le
  have win := window hd hb hL hk hw hbw
  have hp : |avg d l β (fun σ => hard n σ z) - η| ≤ 4 * W^2 * (Φ_fn d n + (n:ℝ)/V d l) := by
    have h₁ := (window_shift hβ.le hkn z).trans (win z n hkn hV)
    have h₂ := compare_k hd hb hβ hdp μ bells hRange hMeas hPois l k hk hinter z
    exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans
      (point_cost hW hfn hu hφ hc hw hfk))
  refine ⟨hp.trans (mul_le_mul_of_nonneg_right (by nlinarith) (add_nonneg hfn hu)), ?_⟩
  have hR : 0 ≤ (r:ℝ)^(1-(d:ℝ)/2) := by positivity
  have hsmall := trivial_box hβ.le hr hhi z (hard n) (hard_bounds n)
    (show 0 ≤ η ∧ η ≤ 1 from ⟨measureReal_nonneg, prob_one μ _⟩)
  by_cases hlo : 2*b0_coarse d β ≤ r
  · by_cases hloq : B_boot d β * (k_boot d β : ℝ) / (V d l:ℝ) ≤ 1/(n:ℝ)
    · have hq4 : (1:ℝ)/n ≤ 1/4 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 4 ≤ n by omega))
      have hfl := soft_fluct hd hb hL hlo hhi hloq (by positivity) hq4 z
      rw [show ((1/(n:ℝ))*(V d l:ℝ))⁻¹ = (n:ℝ)/V d l by field_simp] at hfl
      have hdiff := fun x => threshold hβ.le hk hkn hV hW0 x (win x)
      refine (transfer_box hβ.le hr hhi z (hard n)
        (fun σ x => (1 - 1/(n:ℝ)) ^ len d l σ x) hp hdiff hfl).trans ?_
      exact space_cost hW hfn hu hu1 hφ hkn' hqW hR
    · have ht : 1 ≤ W * ((n:ℝ)/V d l) := by
        rw [div_le_div_iff₀ hV0 hn0, one_mul, not_le] at hloq
        rw [← mul_div_assoc,le_div_iff₀ hV0,one_mul]
        nlinarith [mul_le_mul_of_nonneg_right hbw hn0.le]
      have hsr := Real.le_sqrt_of_sq_le (show ((n:ℝ)/V d l)^2 ≤ (n:ℝ)/V d l by nlinarith)
      exact hsmall.trans (ht.trans (mul_le_mul hw2
        (hsr.trans (le_add_of_nonneg_left (add_nonneg hfn hR))) hu (by positivity)))
  · have hs := small_side (d := d) hr (lt_of_not_ge hlo)
    refine hsmall.trans (hs.trans (mul_le_mul (hrW.trans hw2) ?_ hR (by positivity)))
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left hfn) (Real.sqrt_nonneg _)

end UshaCut

namespace UshaCut
open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail UshaNear UshaScale UshaSoft
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open UshaThreshold

lemma coarse_small {d l n r : ℕ} {β η W : ℝ}
    (hW : 1 ≤ W) (hβ : 0 ≤ β) (z : X d l) (hV : n ≤ V d l)
    (hr : 1 ≤ r) (hhi : r ≤ l+3) (hη : 0 ≤ η ∧ η ≤ 1)
    (hsmall : 1 ≤ W * (Φ_fn d n + (n:ℝ)/V d l)) :
    |avg d l β (fun σ => hard n σ z) - η| ≤ 12 * W^2 * (Φ_fn d n + (n:ℝ)/V d l) ∧
    avg d l β (fun σ => |(∑ x ∈ box d l z r, hard n σ x)/(r:ℝ)^d - η|) ≤
      12 * W^2 * (Φ_fn d n + (r:ℝ)^(1-(d:ℝ)/2) + Real.sqrt ((n:ℝ)/V d l)) := by
  have hf := (Φ_fn_pos d (Nat.cast_nonneg n)).le
  have hV0 : (0:ℝ) < V d l := Nat.cast_pos.mpr (V_pos _ _)
  have hv : 0 ≤ (n:ℝ)/V d l := by positivity
  have hv1 : (n:ℝ)/V d l ≤ 1 := (div_le_one hV0).mpr (by exact_mod_cast hV)
  have hv' := Real.le_sqrt_of_sq_le (show ((n:ℝ)/V d l)^2 ≤ (n:ℝ)/V d l by nlinarith)
  have hc := hsmall.trans (mul_le_mul_of_nonneg_right
    (show W ≤ 12*W^2 by nlinarith) (add_nonneg hf hv))
  constructor
  · have ha : 0 ≤ avg d l β (fun σ => hard n σ z) :=
      avg_nonneg d l hβ fun σ => (hard_bounds n σ z).1
    have hb := avg_le_const d l β 1 hβ (fun σ => hard n σ z) fun σ => (hard_bounds n σ z).2
    exact le_trans (abs_sub_le_iff.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩) hc
  · refine (trivial_box hβ hr hhi z (hard n) (hard_bounds n) hη).trans (hc.trans ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (by positivity)) hv')
      (by positivity)

lemma combine {d : ℕ} (hd : 3 ≤ d) {β : ℝ} (hb : β₀_Q5 d ≤ β)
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
    {W : ℝ} (hW : 1 ≤ W) (hw : C_win d β ≤ W)
    (hbw : 4 * (B_boot d β * (k_boot d β : ℝ)) ≤ W)
    (hqW : Real.sqrt (2+3*C_Q5 d β) ≤ W)
    (hrW : (2 * (b0_coarse d β : ℝ))^d ≤ W)
    {l n r : ℕ} (z : X d l) (hn : 1 ≤ n) (hV : n ≤ V d l)
    (hr : 1 ≤ r) (hhi : r ≤ l+3)
    (hLW : (L₀_Q5 d β:ℝ)^d ≤ W)
    (hs : (1 ≤ W * Φ_fn d n) ∨
       (∃ k : ℕ, 4 ≤ k ∧ k ≤ n ∧ 2*(k*k+3) ≤ l+3 ∧
          Φ_fn d k ≤ W * Φ_fn d n ∧ (k:ℝ)/n ≤ W * Φ_fn d n ∧
          (2*(k:ℝ)^2+1)^d * ((2*(d:ℝ)*β)^k/(k.factorial:ℝ)) ≤ W * Φ_fn d n)) :
    let η := density μ (πInf bells β hβ hdp hRange)
    |avg d l β (fun σ => hard n σ z) - η| ≤ 12 * W^2 * (Φ_fn d n + (n:ℝ)/V d l) ∧
    avg d l β (fun σ => |(∑ x ∈ box d l z r, hard n σ x)/(r:ℝ)^d - η|) ≤
      12 * W^2 * (Φ_fn d n + (r:ℝ)^(1-(d:ℝ)/2) + Real.sqrt ((n:ℝ)/V d l)) := by
  intro η
  have ht := coarse_small (n := n) hW hβ.le z hV hr hhi
    (show 0 ≤ η ∧ η ≤ 1 from ⟨measureReal_nonneg,prob_one μ _⟩)
  have hW0 : 0 ≤ W := by linarith
  rcases hs with ha|⟨k,hk,hkn,hinter,hφ,hkn',hc⟩
  · exact ht (ha.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hW0))
  by_cases hL : L₀_Q5 d β ≤ l+3
  · exact regular hd hb hβ hdp μ bells hRange hMeas hPois hW hw hbw hqW hrW
      z hn hV hr hhi hL hk hkn hinter hφ hkn' hc
  · apply ht
    have hv : (V d l:ℝ) ≤ W := by
      refine le_trans ?_ hLW
      exact_mod_cast (Nat.pow_le_pow_left (lt_of_not_ge hL).le d)
    have hv0 : 0 < (V d l:ℝ) := Nat.cast_pos.mpr (V_pos d l)
    have hf := (Φ_fn_pos d (Nat.cast_nonneg n)).le
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hf) hW0)
    rw [← mul_div_assoc,le_div_iff₀ hv0,one_mul]
    exact hv.trans (le_mul_of_one_le_right hW0 (by exact_mod_cast hn))

end UshaCut

open MeasureTheory Filter Topology TothCapstone UshaFinite UshaBox UshaRed UshaUnif
open scoped Classical
open Conjectures.EdgePublic.TothIntermediateArcExclusion.TorusModel
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CoarseDirtyTail
open Conjectures.EdgePublic.TothIntermediateArcExclusion.SparsityBootstrap
open Conjectures.EdgePublic.TothIntermediateArcExclusion.BoxVarianceQ5
open Conjectures.EdgePublic.TothIntermediateArcExclusion.CycleWindowQ14
open Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30
open UshaTail UshaNear UshaScale UshaSoft
open Conjectures.EdgePublic.TothIntermediateArcExclusion.PoissonInsertion
open UshaCut

theorem Conjectures.EdgePublic.TothTorusCutoffError : (by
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

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

let box := fun (l : ℕ) (z : X l) (r : ℕ) =>
 Finset.univ.filter (fun x : X l => ∀ i, (x i-z i).val < r)
let arc := fun (l : ℕ) (σ : Equiv.Perm (X l)) x (n : ℕ) =>
 (Finset.range n).image (fun k => Nat.iterate (σ : X l → X l) k x)

∀ (l n r : ℕ) (z : X l), 1 ≤ n → n ≤ V l → 1 ≤ r → r ≤ l+3 →
let f := fun (σ : Equiv.Perm (X l)) (x : X l) => if n < len l σ x then (1:ℝ) else 0
|avg l β (fun σ => f σ z)-η| ≤ C*(Φ n+(n:ℝ)/V l) ∧
avg l β (fun σ => |(∑ x ∈ box l z r, f σ x)/(r:ℝ)^d-η|) ≤
 C*(Φ n+(r:ℝ)^(1-(d:ℝ)/2)+Real.sqrt ((n:ℝ)/V l)))) := by
  classical
  intro d hd
  have hd₀ : 0 < d := by omega
  refine ⟨β₀_Q5 d, by linarith [sixteen_le_β₀_Q5 d], ?_⟩
  intro M hM
  have hM16 := (sixteen_le_β₀_Q5 d).trans hM.le
  obtain ⟨A,hA,hs⟩ := scale hd M hM16
  let S : Finset ℝ :=
    {A, C_win_up d M, 4 * (B_boot d M * (k_boot d M:ℝ)),
     Real.sqrt (2+3*C_Q5_up d M), (2 * (b0_coarse d M:ℝ))^d, (L₀_Q5 d M:ℝ)^d}
  obtain ⟨W,hu⟩ := S.finite_toSet.bddAbove
  have hAW : A ≤ W := hu (by simp [S])
  have hW := hA.trans hAW
  have hW0 : 0 < W := by linarith
  refine ⟨12*W^2, by positivity, ?_⟩
  intro β hb hβM
  have h16 : 16 ≤ β := (sixteen_le_β₀_Q5 d).trans hb
  have hβ : 0 < β := by linarith
  have hβ₁ : 1 ≤ β := by linarith
  have hw : C_win d β ≤ W := (C_win_uniform hd h16 hβM).trans (hu (by simp [S]))
  have hbw : 4 * (B_boot d β * (k_boot d β : ℝ)) ≤ W :=
    (mul_le_mul_of_nonneg_left (Bk_uniform d hβ₁ hβM) (by norm_num : (0:ℝ) ≤ 4)).trans
      (hu (by simp [S]))
  have hqW : Real.sqrt (2+3*C_Q5 d β) ≤ W := by
    refine le_trans (b := Real.sqrt (2+3*C_Q5_up d M)) ?_ (hu (by simp [S]))
    exact Real.sqrt_le_sqrt (by linarith [C_Q5_uniform hd h16 hβM])
  have hrW : (2 * (b0_coarse d β : ℝ))^d ≤ W := by
    refine le_trans (b := (2 * (b0_coarse d M : ℝ))^d) ?_ (hu (by simp [S]))
    have := b0_coarse_mono d hβM
    gcongr
  have hLW : (L₀_Q5 d β:ℝ)^d ≤ W := by
    refine le_trans (b := (L₀_Q5 d M:ℝ)^d) ?_ (hu (by simp [S]))
    have := L₀_Q5_uniform d hβ₁ hβM
    gcongr
  dsimp only
  intro Ω m μ hp bells hRange hMeas hPois π _hπ hspec l n r z hn hV hr hhi
  have hagree : ∀ᵐ ω ∂μ, π β ω = πInf bells β hβ hd₀ hRange ω :=
    ae_iff.mpr (ae_eq_πInf_of_frozen_spec hβ hd₀ μ bells hRange hMeas hPois π
      (hspec β hβ.le le_rfl))
  have heq : density μ (π β) = density μ (πInf bells β hβ hd₀ hRange) := by
    unfold density Measure.real
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [hagree] with ω hω
    simp only [hω]
  have res := combine hd hb hβ hd₀ μ bells hRange hMeas hPois hW hw hbw hqW hrW z hn hV hr hhi hLW
  have hφ := mul_le_mul_of_nonneg_right hAW (Φ_fn_pos d (Nat.cast_nonneg n)).le
  have hh : 1 ≤ W * Φ_fn d n ∨
       ∃ k : ℕ, 4 ≤ k ∧ k ≤ n ∧ 2*(k*k+3) ≤ l+3 ∧
          Φ_fn d k ≤ W * Φ_fn d n ∧ (k:ℝ)/n ≤ W * Φ_fn d n ∧
          (2*(k:ℝ)^2+1)^d * ((2*(d:ℝ)*β)^k/(k.factorial:ℝ)) ≤ W * Φ_fn d n := by
    rcases hs l n hn hV with h|⟨k,hk,hkn,hL,h1,h2,h3⟩
    · exact Or.inl (h.trans hφ)
    · refine Or.inr ⟨k,hk,hkn,hL,h1.trans hφ,h2.trans hφ,?_⟩
      refine le_trans ?_ (h3.trans hφ)
      gcongr
  specialize res hh
  dsimp only at res
  rw [← heq] at res
  exact res
