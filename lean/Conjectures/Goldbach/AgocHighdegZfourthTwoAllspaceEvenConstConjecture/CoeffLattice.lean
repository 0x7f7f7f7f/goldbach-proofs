import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.GridFour
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.DualTorus

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from SupplyLaw in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/-! Prime counts for arbitrary bounded Jordan regions in the coefficient lattice.
The sampling parameter t identifies the unit process. Unlike the real cubic
convention, no extra determinant is required in the coefficient coordinates. -/
section
noncomputable section
open MeasureTheory Finset
open scoped Classical BigOperators
namespace Qrt2.Semi

open Fejer (entries)
abbrev Space := Fin 4 → ℝ
def coeff (x : Triple) : Space := fun i => entries x i

lemma coeff_sub (x y : Triple) : coeff (x-y) = coeff x - coeff y := by
  funext i
  fin_cases i <;> simp [coeff,entries]

lemma coeff_add (x y : Triple) : coeff (x+y) = coeff x + coeff y := by
  funext i
  fin_cases i <;> simp [coeff,entries]

lemma norm_coeff (x : Triple) : ‖coeff x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    have h := (@Supply.height_iff x ‖x‖).mp le_rfl
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have h (i : Fin 4) : |(entries x i : ℝ)| ≤ ‖coeff x‖ := norm_le_pi_norm (coeff x) i
  exact Supply.height_iff.mpr ⟨h 0,h 1,h 2,h 3⟩

lemma coeff_onto (x : Fin 4 → ℤ) : ∃ v : Triple, entries v = x := by
  refine ⟨(x 0,x 1,x 2,x 3),?_⟩
  funext i
  fin_cases i <;> rfl

def vol (Ω : Set Space) : ℝ := MeasureTheory.volume.real Ω
def emb (_t : ℝ) := coeff
def body (_t : ℝ) : Set Space := Set.Icc (-1) 1
def realMap (_t : ℝ) : Space →ₗ[ℝ] Space := LinearMap.id
def equiv {t : ℝ} (_ht : Fejer.Root t) : Space ≃L[ℝ] Space := ContinuousLinearEquiv.refl ℝ _

theorem realMap_bijective {t : ℝ} (_ht : Fejer.Root t) : Function.Bijective (realMap t) :=
  Function.bijective_id

theorem realMap_coeff (t : ℝ) (x : Triple) : realMap t (coeff x) = emb t x := rfl

theorem emb_sub (t : ℝ) (x y : Triple) : emb t (x-y) = emb t x - emb t y := coeff_sub _ _

theorem norm_le_emb {t : ℝ} (ht : Fejer.Root t) (v : Triple) :
    ‖v‖ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * ‖emb t v‖ := by
  rw [← norm_coeff]
  exact (equiv ht).symm.toContinuousLinearMap.le_opNorm (coeff v)

theorem emb_le_norm {t : ℝ} (ht : Fejer.Root t) (v : Triple) :
    ‖emb t v‖ ≤ ‖(equiv ht).toContinuousLinearMap‖ * ‖v‖ := by
  rw [← norm_coeff]
  exact (equiv ht).toContinuousLinearMap.le_opNorm (coeff v)

def box (pos : Fin 4 → Prop) (a b : Space) : Set Space :=
  Set.pi Set.univ fun i => if pos i then Set.Ico (a i) (b i) else Set.Ioc (a i) (b i)
def points (t : ℝ) (Ω : Set Space) : Finset Triple :=
  if h : (emb t ⁻¹' Ω).Finite then h.toFinset else ∅
theorem mem_box {pos : Fin 4 → Prop} {a b x : Space} :
    x ∈ box pos a b ↔ ∀ i, if pos i then a i ≤ x i ∧ x i < b i else a i < x i ∧ x i ≤ b i := by
  rw [box, Set.mem_univ_pi]
  apply forall_congr'
  intro i
  split <;> rfl

theorem box_sub (pos : Fin 4 → Prop) (a b : Space) : box pos a b ⊆ Set.Icc a b := by
  intro x hx
  have h := mem_box.mp hx
  constructor
  · intro i
    specialize h i
    split at h
    · exact h.1
    · exact h.1.le
  · intro i
    specialize h i
    split at h
    · exact h.2.le
    · exact h.2

theorem box_bounded (pos : Fin 4 → Prop) (a b : Space) :
    Bornology.IsBounded (box pos a b) :=
  isCompact_Icc.isBounded.subset (box_sub _ _ _)

theorem mem_points {t : ℝ} {Ω : Set Space} {v : Triple}
    (ht : Fejer.Root t) (hΩ : Bornology.IsBounded Ω) :
    v ∈ points t Ω ↔ emb t v ∈ Ω := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hΩ
  have h : (emb t ⁻¹' Ω).Finite := by
    refine (Supply.box3 (‖(equiv ht).symm.toContinuousLinearMap‖ * C)).finite_toSet.subset ?_
    intro x hx
    exact Supply.box_mem.mpr ((norm_le_emb ht x).trans
      (mul_le_mul_of_nonneg_left (hC (emb t x) hx) (norm_nonneg _)))
  simp only [points, dite_eq_left h, Set.Finite.mem_toFinset, Set.mem_preimage]


theorem vol_image {t : ℝ} (_ht : Fejer.Root t) (s : Set Space) :
    vol (realMap t '' s) = volume.real s := by
  change volume.real (id '' s) = volume.real s
  rw [Set.image_id]

theorem volume_real_Icc (a b : Space) :
    volume.real (Set.Icc a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_prod]
  simp only [ENNReal.toReal_ofReal']

theorem volume_real_box (pos : Fin 4 → Prop) (a b : Space) :
    volume.real (box pos a b) = ∏ i, max (b i - a i) 0 := by
  rw [measureReal_def,box,volume_pi_pi,ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  split
  · exact Real.volume_real_Ico
  · exact Real.volume_real_Ioc


theorem vol_body (t : ℝ) : vol (body t) = 16 := by
  norm_num [vol,body,volume_real_Icc,Space]
end Qrt2.Semi
end
end
section

/-! Partition of the coefficient space into half-open cubes in any fixed residue. -/

open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.Semi
open GridResidue

variable {t : ℝ} {M : ℕ}

def tile (M : ℕ) (v : Triple) : Set Space :=
  box (fun _ => True) (coeff v) (fun i => coeff v i + (M : ℝ))

theorem mem_tile {v : Triple} {x : Space} :
    x ∈ tile M v ↔ ∀ i, coeff v i ≤ x i ∧ x i < coeff v i + M := by
  simp only [tile, mem_box, ite_true]

theorem volume_tile (M : ℕ) (v : Triple) :
    volume.real (tile M v) = (M:ℝ)^4 := by
  simp [tile,volume_real_box]

private lemma same_coord {u v : ℤ} {z : ℝ}
    (hd : (M:ℤ) ∣ u-v) (hu : (u:ℝ) ≤ z ∧ z < u+M)
    (hv : (v:ℝ) ≤ z ∧ z < v+M) : u = v := by
  have h : |(u:ℝ)-v| < M := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h' : (u-v).natAbs < M := by
    rw [← Int.cast_sub] at h
    rw [← Nat.cast_lt (α := ℤ),Int.natCast_natAbs]
    exact_mod_cast h
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h'))

theorem tile_disjoint {u v : Triple} (hc : res M u = res M v) (hne : u ≠ v) :
    Disjoint (tile M u) (tile M v) := by
  rw [Set.disjoint_left]
  intro z h₁ h₂
  have he := (res_eq _ _ _).mp hc
  rw [mem_tile] at h₁ h₂
  exact hne (Prod.ext (same_coord he.1 (h₁ 0) (h₂ 0))
    (Prod.ext (same_coord he.2.1 (h₁ 1) (h₂ 1))
      (Prod.ext (same_coord he.2.2.1 (h₁ 2) (h₂ 2)) (same_coord he.2.2.2 (h₁ 3) (h₂ 3)))))

private lemma find_coord (hM : 0 < M) (a : ℤ) (z : ℝ) :
    ∃ u : ℤ, (M:ℤ) ∣ u-a ∧ (u:ℝ) ≤ z ∧ z < u+M := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  let k := ⌊(z-a)/M⌋
  have hk : (k:ℝ)*M ≤ z-a := (le_div_iff₀ hm).mp (Int.floor_le _)
  have hk' : z-a < ((k:ℝ)+1)*M := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one _)
  refine ⟨a+M*k, by simp, ?_⟩
  push_cast
  constructor <;> linarith

theorem find_tile (hM : 0 < M) (x : GridResidue.Ring M) (z : Space) :
    ∃ v, res M v = x ∧ z ∈ tile M v := by
  obtain ⟨a,rfl⟩ := res_onto M x
  choose u hu hv using fun i => find_coord hM (Fejer.entries a i) (z i)
  obtain ⟨v,rfl⟩ := coeff_onto u
  exact ⟨v,(res_eq _ _ _).mpr ⟨hu 0,hu 1,hu 2,hu 3⟩,mem_tile.mpr hv⟩

def cluster (t : ℝ) (M : ℕ) (s : Finset Triple) : Set Space :=
  realMap t '' (⋃ v ∈ s, tile M v)

theorem vol_cluster (ht : Fejer.Root t) {x : GridResidue.Ring M} {s : Finset Triple}
    (hx : ∀ v ∈ s, res M v = x) :
    vol (cluster t M s) = s.card * (M : ℝ)^4 := by
  have hd : (s : Set Triple).PairwiseDisjoint (tile M) := fun u hu v hv huv =>
    tile_disjoint ((hx u hu).trans (hx v hv).symm) huv
  have hm (v : Triple) (_ : v ∈ s) : MeasurableSet (tile M v) := by
    simp only [tile, box, ite_true]
    exact (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)
  have hf (v : Triple) (_ : v ∈ s) : volume (tile M v) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (box_bounded _ _ _)).ne
  rw [cluster,vol_image ht,measureReal_biUnion_finset hd hm hf]
  simp [volume_tile]

def radius {t : ℝ} (ht : Fejer.Root t) (M : ℕ) : ℝ :=
  ‖(equiv ht).toContinuousLinearMap‖ * M + 1

theorem radius_pos (ht : Fejer.Root t) (M : ℕ) : 0 < radius ht M := by
  unfold radius
  positivity

theorem tile_dist (ht : Fejer.Root t) {z : Space} {v : Triple} (hz : z ∈ tile M v) :
    ‖realMap t z - emb t v‖ < radius ht M := by
  have ha : ‖z - coeff v‖ ≤ M := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have h := mem_tile.mp hz i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [← realMap_coeff, ← map_sub]
  have hb := (equiv ht).toContinuousLinearMap.le_opNorm (z - coeff v)
  exact lt_of_le_of_lt (hb.trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _)))
    (lt_add_one _)

theorem cluster_upper (ht : Fejer.Root t) {s : Finset Triple} {z : Space}
    (hz : z ∈ cluster t M s) :
    ∃ v ∈ s, ‖z - emb t v‖ < radius ht M := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,hvu⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨v,hv,tile_dist ht hvu⟩

theorem cluster_lower (ht : Fejer.Root t) (hM : 0 < M) (x : GridResidue.Ring M)
    {s : Finset Triple} {z : Space}
    (hs : ∀ v, res M v = x → ‖z - emb t v‖ < radius ht M → v ∈ s) :
    z ∈ cluster t M s := by
  obtain ⟨u,rfl⟩ := (realMap_bijective ht).surjective z
  obtain ⟨v,hv,hu⟩ := find_tile hM x u
  exact ⟨u,Set.mem_iUnion₂.mpr ⟨v, hs v hv (tile_dist ht hu), hu⟩,rfl⟩

end Qrt2.Semi

end
end

section

/-! Approximating a bounded Jordan region by scaled integral points. -/

open MeasureTheory Finset Metric Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
namespace Qrt2.Semi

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
  measureReal_mono hs hb.measure_lt_top.ne

def lattice (t : ℝ) (Ω : Set Space) (A : ℝ) := points t (dilate Ω A)

theorem mem_lattice {v : Triple} (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) : v ∈ lattice t Ω A ↔ A⁻¹ • emb t v ∈ Ω :=
  mem_points ht (dilate_bounded hb hA)

theorem dist_small {x y : Space} (hA : 0 < A) (h : ‖x-y‖ < r*A) :
    dist (A⁻¹ • x) (A⁻¹ • y) < r := by
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hA.le),
    inv_mul_lt_iff₀ hA, mul_comm]
  exact h

theorem lattice_bounds (ht : Fejer.Root t) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) (h : radius ht 1 ≤ r*A) :
    ((lattice t Ω A).card:ℝ) ≤ vol (thickening r Ω) * A^4 ∧
    ∀ K : Set Space, thickening r K ⊆ Ω → vol K * A^4 ≤ (lattice t Ω A).card := by
  let s := lattice t Ω A
  have hr (y) (_ : y ∈ s) : GridResidue.res 1 y = GridResidue.res 1 0 := by
    rw [GridResidue.res_eq]
    simp [Supply.scalarCongruent]
  have hvol : vol (cluster t 1 s) = s.card := by simpa using vol_cluster ht hr
  have ho : cluster t 1 s ⊆ dilate (thickening r Ω) A := by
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
  apply cluster_lower ht (M:=1) (by decide) (GridResidue.res 1 0)
  intro v _ hd
  exact (mem_lattice ht hb hA).mpr (hK (mem_thickening_iff.mpr
    ⟨A⁻¹ • z,hz, by rw [dist_comm]; exact dist_small hA (hd.trans_le h)⟩))

theorem jordan_outer (hb : Bornology.IsBounded Ω) (hf : volume (frontier Ω) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ r > 0, vol (thickening (r+r) Ω) < vol Ω + δ := by
  have ht := tendsto_measure_thickening (μ:=volume) (s:=Ω)
    ⟨1,zero_lt_one,hb.thickening.measure_lt_top.ne⟩
  rw [measure_closure_of_null_frontier hf] at ht
  have h : Tendsto (fun s => vol (thickening s Ω)) (𝓝[>] 0) (𝓝 (vol Ω)) :=
    (ENNReal.tendsto_toReal hb.measure_lt_top.ne).comp ht
  have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hs,hv⟩ := (hp.and ((tendsto_order.mp h).2 _ (lt_add_of_pos_right _ hδ))).exists
  exact ⟨s/2, by positivity, by rwa [add_halves]⟩

theorem jordan_inner (hb : Bornology.IsBounded Ω) (hf : volume (frontier Ω) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ K : Set Space, IsCompact K ∧
      vol Ω - δ < vol K ∧ ∃ r > 0, thickening (r+r) K ⊆ Ω := by
  have hi : volume (interior Ω) ≠ ⊤ := (hb.subset interior_subset).measure_lt_top.ne
  obtain ⟨K,hK,hc,hm⟩ := measurableSet_interior.exists_isCompact_lt_add hi
    (ENNReal.ofReal_pos.mpr (show 0 < δ by positivity)).ne'
  have hv := (ENNReal.toReal_lt_toReal hi
    (ENNReal.add_ne_top.mpr ⟨hc.measure_lt_top.ne,ENNReal.ofReal_ne_top⟩)).mpr hm
  rw [ENNReal.toReal_add hc.measure_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), measure_interior_of_null_frontier hf] at hv
  obtain ⟨s,hs,hsub⟩ := hc.exists_thickening_subset_open isOpen_interior hK
  refine ⟨K,hc,?_,s/2,by positivity,by rw [add_halves]; exact hsub.trans interior_subset⟩
  unfold vol
  simp only [measureReal_def]
  linarith

end Qrt2.Semi

end
end
