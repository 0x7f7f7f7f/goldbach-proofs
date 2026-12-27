import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowCells
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowEstimates

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture.SupplyLaw, revision 2e79e8c715 (Apache-2.0).

section

/-! Partition by the coefficient lattice. -/
open MeasureTheory Finset Quartic3.LogGrid
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Semi

variable {t : ℝ}

def tile (v : Quad) : Set Space := rect (coeff v) 1

def roundDown (z : Space) : Quad := (⌊z 0⌋,⌊z 1⌋,⌊z 2⌋,⌊z 3⌋)

lemma roundDown_mem (z : Space) : z ∈ tile (roundDown z) := by
  refine mem_rect.mpr fun i => ?_
  have h : coeff (roundDown z) i = (⌊z i⌋ : ℝ) := by fin_cases i <;> rfl
  rw [h]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

lemma roundDown_eq {v : Quad} {z : Space} (h : z ∈ tile v) : roundDown z = v :=
  Prod.ext (Int.floor_eq_iff.mpr (mem_rect.mp h 0)) (Prod.ext
    (Int.floor_eq_iff.mpr (mem_rect.mp h 1)) (Prod.ext
      (Int.floor_eq_iff.mpr (mem_rect.mp h 2)) (Int.floor_eq_iff.mpr (mem_rect.mp h 3))))

def cluster (t : ℝ) (s : Finset Quad) : Set Space :=
  realMap t '' (⋃ v ∈ s, tile v)

theorem vol_cluster (ht : t^4 = 3) (s : Finset Quad) :
    vol (cluster t s) = s.card := by
  have hd : (s : Set Quad).PairwiseDisjoint tile := fun _ _ _ _ huv =>
    Set.disjoint_left.mpr (fun _ h k => huv ((roundDown_eq h).symm.trans (roundDown_eq k)))
  have hm (v : Quad) (_ : v ∈ s) : MeasurableSet (tile v) := rect_measurable _ _
  have hf (v : Quad) (_ : v ∈ s) : volume (tile v) ≠ ⊤ :=
    (rect_bounded _ _).measure_lt_top.ne
  rw [cluster,vol_image ht,measureReal_biUnion_finset hd hm hf]
  simp [tile,rect_volume _ zero_le_one]

def radius {t : ℝ} (ht : t^4 = 3) : ℝ :=
  ‖(equiv ht).toContinuousLinearMap‖ + 1

theorem radius_pos (ht : t^4 = 3) : 0 < radius ht := by
  unfold radius
  positivity

theorem tile_dist (ht : t^4 = 3) {z : Space} {v : Quad} (hz : z ∈ tile v) :
    ‖realMap t z - emb t v‖ < radius ht := by
  have ha : ‖z - coeff v‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have h := mem_rect.mp hz i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← realMap_coeff, ← map_sub]
  have hb := (equiv ht).toContinuousLinearMap.le_opNorm (z - coeff v)
  refine hb.trans_lt ?_
  refine (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans_lt ?_
  rw [mul_one]
  exact lt_add_one _

theorem cluster_upper (ht : t^4 = 3) {s : Finset Quad} {z : Space}
    (hz : z ∈ cluster t s) :
    ∃ v ∈ s, ‖z - emb t v‖ < radius ht := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,hvu⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨v,hv,tile_dist ht hvu⟩


theorem cluster_lower (ht : t^4 = 3) {s : Finset Quad} {z : Space}
    (hs : ∀ v, ‖z - emb t v‖ < radius ht → v ∈ s) :
    z ∈ cluster t s := by
  obtain ⟨u,rfl⟩ := (realMap_bijective ht).surjective z
  have hu := roundDown_mem u
  exact ⟨u,Set.mem_iUnion₂.mpr ⟨_, hs _ (tile_dist ht hu), hu⟩,rfl⟩

end Quartic3.Semi

end
end

section

/-! Approximating a bounded Jordan region by scaled integral points. -/

open MeasureTheory Finset Metric Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
namespace Quartic3.Semi

variable {t A r : ℝ} {Ω U : Set Space}

def dilate (Ω : Set Space) (A : ℝ) := (fun x : Space => A⁻¹ • x) ⁻¹' Ω

theorem dilate_bounded (hb : Bornology.IsBounded Ω) (hA : 0 < A) :
    Bornology.IsBounded (dilate Ω A) := by
  rw [dilate,Set.preimage_smul_inv₀ hA.ne']
  exact hb.smul₀ _

theorem vol_dilate (hA : 0 < A) (Ω : Set Space) :
    vol (dilate Ω A) = vol Ω * A^4 := by
  rw [vol,dilate,Set.preimage_smul_inv₀ hA.ne',measureReal_def,
    Measure.addHaar_smul_of_nonneg _ hA.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),vol,measureReal_def]
  simp only [Space, Module.finrank_pi, Fintype.card_fin]
  ring

theorem vol_mono (hb : Bornology.IsBounded U) (hs : Ω ⊆ U) :
    vol Ω ≤ vol U :=
  div_le_div_of_nonneg_right (measureReal_mono hs hb.measure_lt_top.ne) covol_pos.le

def lattice (t : ℝ) (Ω : Set Space) (A : ℝ) := points t (dilate Ω A)

theorem mem_lattice {v : Quad} (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) : v ∈ lattice t Ω A ↔ A⁻¹ • emb t v ∈ Ω :=
  mem_points ht (dilate_bounded hb hA)

theorem dist_small {x y : Space} (hA : 0 < A) (h : ‖x-y‖ < r*A) :
    dist (A⁻¹ • x) (A⁻¹ • y) < r := by
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hA.le),
    inv_mul_lt_iff₀ hA, mul_comm]
  exact h

theorem lattice_bounds (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) (h : radius ht ≤ r*A) :
    ((lattice t Ω A).card:ℝ) ≤ vol (thickening r Ω) * A^4 ∧
    ∀ K : Set Space, thickening r K ⊆ Ω → vol K * A^4 ≤ (lattice t Ω A).card := by
  let s := lattice t Ω A

  have hvol : vol (cluster t s) = s.card := vol_cluster ht s
  have ho : cluster t s ⊆ dilate (thickening r Ω) A := by
    intro z hz
    obtain ⟨v,hv,hd⟩ := cluster_upper ht hz
    change A⁻¹ • z ∈ thickening r Ω
    exact mem_thickening_iff.mpr
      ⟨A⁻¹ • emb t v,(mem_lattice ht hb hA).mp hv, dist_small hA (hd.trans_le h)⟩
  have hb' := dilate_bounded (Ω:=thickening r Ω) hb.thickening hA
  constructor
  · rw [← vol_dilate hA,← show vol _ = ((lattice t Ω A).card:ℝ) from hvol]
    exact vol_mono hb' ho
  intro K hK
  rw [← vol_dilate hA,← show vol _ = ((lattice t Ω A).card:ℝ) from hvol]
  apply vol_mono (hb'.subset ho)
  intro z hz
  change A⁻¹ • z ∈ K at hz
  apply cluster_lower ht
  intro v hd
  exact (mem_lattice ht hb hA).mpr (hK (mem_thickening_iff.mpr
    ⟨A⁻¹ • z,hz, by rw [dist_comm]; exact dist_small hA (hd.trans_le h)⟩))

theorem jordan_outer (hb : Bornology.IsBounded Ω) (hf : volume (frontier Ω) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, vol (thickening (r+r) Ω) < vol Ω + δ := by
  have ht := tendsto_measure_thickening (μ:=volume) (s:=Ω)
    ⟨1,zero_lt_one,hb.thickening.measure_lt_top.ne⟩
  rw [measure_closure_of_null_frontier hf] at ht
  have h : Tendsto (fun s => vol (thickening s Ω)) (𝓝[>] 0) (𝓝 (vol Ω)) :=
    ((ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp ht).div_const _
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hv⟩ := (hp.and ((tendsto_order.mp h).2 _ (lt_add_of_pos_right _ hδ))).exists
  exact ⟨s/2, by positivity, by rwa [add_halves]⟩

theorem jordan_inner (hb : Bornology.IsBounded Ω) (hf : volume (frontier Ω) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : Set Space, IsCompact K ∧
      vol Ω - δ < vol K ∧ ∃ r > 0, thickening (r+r) K ⊆ Ω := by
  have hi : volume (interior Ω) ≠ ⊤ := (hb.subset interior_subset).measure_lt_top.ne
  have hcovol := covol_pos
  obtain ⟨K,hK,hc,hm⟩ := measurableSet_interior.exists_isCompact_lt_add hi
    (ENNReal.ofReal_pos.mpr (show 0 < covol*δ by positivity)).ne'
  have hv := (ENNReal.toReal_lt_toReal hi
    (ENNReal.add_ne_top.mpr ⟨hc.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩)).mpr hm
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), measure_interior_of_null_frontier hf] at hv
  obtain ⟨s,hs,hsub⟩ := hc.exists_thickening_subset_open isOpen_interior hK
  refine ⟨K,hc,?_,s/2,by positivity,by rw [add_halves]; exact hsub.trans interior_subset⟩
  unfold vol
  simp only [measureReal_def]
  rw [sub_lt_iff_lt_add,div_lt_iff₀ covol_pos,add_mul,div_mul_cancel₀ _ covol_pos.ne']
  linarith

end Quartic3.Semi

end
end

section

/-! Prime counts in bounded Jordan regions at the archimedean places. -/

open Filter Real Finset Metric
open scoped Classical Topology
noncomputable section

namespace Quartic3.Semi
open Supply

variable {t A H C ε r : ℝ} {m : Level} {Ω U : Set Space} {w : Residue.Ring m}

theorem mem_primes {v : Quad} (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) :
    v ∈ primes t Ω A m w ↔ A⁻¹ • emb t v ∈ Ω ∧ good v ∧ Residue.res m v = w := by
  change v ∈ (lattice t Ω A).filter _ ↔ _
  rw [mem_filter, mem_lattice ht hb hA]

theorem primes_select (t : ℝ) (Ω : Set Space) (A : ℝ) (m : Level) (a : Quad) :
    primes t Ω A m (Residue.res m a) = select m a (lattice t Ω A) := by
  simp only [primes,select,lattice,dilate,Residue.res_eq]

theorem lattice_bound (ht : t^4 = 3) (hb : Bornology.IsBounded Ω) :
    ∃ H : ℝ, 0 < H ∧ ∀ A : ℝ, 0 < A → ∀ v ∈ lattice t Ω A, ‖v‖ ≤ H*A := by
  obtain ⟨L,hL⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨‖(equiv ht).symm.toContinuousLinearMap‖ * |L|+1, by positivity, ?_⟩
  intro A hA v hv
  have h := hL _ ((mem_lattice ht hb hA).mp hv)
  rw [norm_smul_of_nonneg (inv_nonneg.mpr hA.le),inv_mul_le_iff₀ hA] at h
  calc
    _ ≤ _ := norm_le_emb ht v
    _ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * (A*|L|) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hA.le))
        (norm_nonneg _)
    _ ≤ _ := by linarith

private theorem padding (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hu : Bornology.IsBounded U) (hr : 0 < r) (hs : thickening r Ω ⊆ U) :
    ∃ H > 0, ∃ ε > 0, ∀ A : ℝ, 1 ≤ A →
      lattice t U A ⊆ box4 (extent H A) ∧
      ∀ v, ∀ u ∈ lattice t Ω A, ‖v-u‖ ≤ ε*extent H A → v ∈ lattice t U A := by
  obtain ⟨H,hH,h⟩ := lattice_bound ht hu
  let c := ‖(equiv ht).toContinuousLinearMap‖+1
  have hc : 0 < c := by unfold c; positivity
  let ε := r/(2*c*(H+1))
  have he : 0 < ε := by unfold ε; positivity
  refine ⟨H,hH,ε,he,?_⟩
  intro A hA
  have hA' := zero_lt_one.trans_le hA
  refine ⟨fun v hv => box_mem.mpr ((h A hA' v hv).trans (Nat.le_ceil _)),?_⟩
  intro v u hu' hv
  have hext : (extent H A:ℝ) ≤ (H+1)*A :=
    (Nat.ceil_lt_add_one (mul_pos hH hA').le).le.trans (by linarith)
  have h₀ : ‖emb t v - emb t u‖ < r*A := by
    rw [← emb_sub]
    calc
      _ ≤ _ := emb_le_norm ht (v-u)
      _ ≤ c * (ε*((H+1)*A)) := mul_le_mul (le_add_of_nonneg_right zero_le_one)
        (hv.trans (mul_le_mul_of_nonneg_left hext he.le)) (norm_nonneg _) hc.le
      _ = r*A/2 := by unfold ε; field_simp
      _ < _ := by linarith [mul_pos hr hA']
  exact (mem_lattice ht hu hA').mpr (hs (mem_thickening_iff.mpr
    ⟨_,(mem_lattice ht hb hA').mp hu',dist_small hA' h₀⟩))

private theorem region_bounds (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hu : Bornology.IsBounded U) (hr : 0 < r) (hs : thickening r Ω ⊆ U)
    (hm : 0 < m) (hw : IsUnit w) :
    ∃ C > 0, ∃ H > 0, ∃ ε > 0, ∀ᶠ A : ℝ in atTop,
      (∀ V, V*A^4 ≤ (lattice t Ω A).card →
        lowerGuess m C ε H V A ≤ (primes t U A m w).card * log (A^4)/A^4) ∧
      (∀ V, ((lattice t U A).card:ℝ) ≤ V*A^4 →
        (primes t Ω A m w).card * log (A^4)/A^4 ≤ upperGuess m C ε H V A) := by
  obtain ⟨a,rfl⟩ := Residue.res_onto m w
  obtain ⟨H,hH,ε,he,hpad⟩ := padding ht hb hu hr hs
  obtain ⟨C,hc⟩ := geometry_exists
  refine ⟨C,zero_lt_one.trans_le hc.ge,H,hH,ε,he,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (extent_tendsto hH).eventually (ready_eventually hc he hm)] with A hA hB
  obtain ⟨hq,hnear⟩ := hpad A hA.le
  obtain ⟨hl,hu'⟩ := global_bounds hc he hm hB hw hq hnear
  have ha := zero_lt_one.trans hA
  have hg : 0 ≤ log (A^4) := log_nonneg (one_le_pow₀ hA.le)
  have hp := weightConstant_pos hm
  have hp' : 0 < log (upperCut C (extent H A)) :=
    log_pos (one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hB.large) (by decide))
  have hp'' : 0 < log (lowerCut (extent H A)) := log_pos (hB.large.trans_le hB.edge)
  constructor
  · intro V hv
    rw [primes_select,lowerGuess]
    gcongr
    refine le_trans ?_ hl
    gcongr
  intro V hv
  rw [primes_select,upperGuess]
  gcongr
  refine hu'.trans ?_
  gcongr

theorem prime_jordan (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant m * vol Ω)) := by
  have hp := weightConstant_pos hm
  apply tendsto_order.mpr
  constructor
  · intro b h
    let δ := vol Ω - b/weightConstant m
    have hδ : 0 < δ := sub_pos.mpr ((div_lt_iff₀' hp).mpr h)
    obtain ⟨K,hK,hv,r,hr,hsub⟩ := jordan_inner hb hf hδ
    let U := thickening r K
    have hu : Bornology.IsBounded U := hK.isBounded.thickening
    have hn : thickening r U ⊆ Ω :=
      (thickening_thickening_subset r r K).trans hsub
    obtain ⟨C,hc,H,hH,ε,_,hreg⟩ := region_bounds ht hu hb hr hn hm hw
    have h₀ : b < weightConstant m * vol K := by
      rw [← div_lt_iff₀' hp]
      dsimp [δ] at hv
      linarith
    have h₁ := (tendsto_order.mp (lowerGuess_limit m hc hH ε (vol K))).1 _ h₀
    have h₂ : ∀ᶠ A : ℝ in atTop, radius ht ≤ r*A :=
      (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
    filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
    exact hl.trans_le (hg.1 _ ((lattice_bounds ht hu hA hr').2 K (Set.Subset.refl _)))
  intro b h
  let δ := b/weightConstant m - vol Ω
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀' hp).mpr h)
  obtain ⟨r,hr,hv⟩ := jordan_outer hb hf hδ
  let U := thickening r Ω
  have hu : Bornology.IsBounded U := hb.thickening
  obtain ⟨C,_,H,hH,ε,_,hreg⟩ := region_bounds ht hb hu hr (Set.Subset.refl _) hm hw
  have h₀ : weightConstant m * vol (thickening (r+r) Ω) < b := by
    rw [← lt_div_iff₀' hp]
    dsimp [δ] at hv
    linarith
  have h₁ := (tendsto_order.mp (upperGuess_limit m hH C ε _)).2 _ h₀
  have h₂ : ∀ᶠ A : ℝ in atTop, radius ht ≤ r*A :=
    (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
  filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
  refine lt_of_le_of_lt (hg.2 _ ?_) hl
  exact (lattice_bounds ht hu hA hr').1.trans (mul_le_mul_of_nonneg_right
    (vol_mono hb.thickening (thickening_thickening_subset r r Ω)) (by positivity))

theorem primes_limit (ht : t^4 = 3) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0)
    (_h₀ : ∀ s ∈ closure Ω, solid s) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant m * vol Ω)) := prime_jordan ht hb hf hm hw

end Quartic3.Semi

end
end

