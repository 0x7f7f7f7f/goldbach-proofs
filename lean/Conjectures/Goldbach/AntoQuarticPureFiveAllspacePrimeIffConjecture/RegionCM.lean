import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ArchCM
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ShellLaw
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/- Adapted to the pure quartic ring from SupplyLaw in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


/-! Prime counts for arbitrary bounded Jordan regions in the coefficient lattice.
The sampling parameter t identifies the unit process. Unlike the real cubic
convention, no extra determinant is required in the coefficient coordinates. -/
section
noncomputable section
open MeasureTheory Finset
open scoped Classical BigOperators
namespace Quartic5.Semi

def vol (Ω : Set Space) : ℝ := MeasureTheory.volume.real Ω
def emb (_t : ℝ) := coeff
def body (_t : ℝ) : Set Space := Set.Icc (-1) 1
def realMap (_t : ℝ) : Space →ₗ[ℝ] Space := LinearMap.id
def equiv {t : ℝ} (_ht : t^4 = 5) : Space ≃L[ℝ] Space := ContinuousLinearEquiv.refl ℝ _

theorem realMap_bijective {t : ℝ} (_ht : t^4 = 5) : Function.Bijective (realMap t) :=
  Function.bijective_id

theorem realMap_coeff (t : ℝ) (x : Quad) : realMap t (coeff x) = emb t x := rfl

theorem emb_sub (t : ℝ) (x y : Quad) : emb t (x-y) = emb t x - emb t y := coeff_sub _ _

theorem norm_le_emb {t : ℝ} (ht : t^4 = 5) (v : Quad) :
    ‖v‖ ≤ ‖(equiv ht).symm.toContinuousLinearMap‖ * ‖emb t v‖ := by
  rw [← norm_coeff]
  exact (equiv ht).symm.toContinuousLinearMap.le_opNorm (coeff v)

theorem emb_le_norm {t : ℝ} (ht : t^4 = 5) (v : Quad) :
    ‖emb t v‖ ≤ ‖(equiv ht).toContinuousLinearMap‖ * ‖v‖ := by
  rw [← norm_coeff]
  exact (equiv ht).toContinuousLinearMap.le_opNorm (coeff v)

def box (pos : Fin 4 → Prop) (a b : Space) : Set Space :=
  Set.pi Set.univ fun i => if pos i then Set.Ico (a i) (b i) else Set.Ioc (a i) (b i)
def points (t : ℝ) (Ω : Set Space) : Finset Quad :=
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

theorem mem_points {t : ℝ} {Ω : Set Space} {v : Quad}
    (ht : t^4 = 5) (hΩ : Bornology.IsBounded Ω) :
    v ∈ points t Ω ↔ emb t v ∈ Ω := by
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp hΩ
  have h : (emb t ⁻¹' Ω).Finite := by
    refine (Supply.box4 (‖(equiv ht).symm.toContinuousLinearMap‖ * C)).finite_toSet.subset ?_
    intro x hx
    exact Supply.box_mem.mpr ((norm_le_emb ht x).trans
      (mul_le_mul_of_nonneg_left (hC (emb t x) hx) (norm_nonneg _)))
  simp only [points, dite_eq_left h, Set.Finite.mem_toFinset, Set.mem_preimage]


theorem vol_image {t : ℝ} (_ht : t^4 = 5) (s : Set Space) :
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
end Quartic5.Semi
end
end

section

/-! Independent sampling of two prime elements in specified real windows. -/

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Quartic5.Semi
open Edge

def primes (t : ℝ) (Ω : Set Space) (A : ℝ) (M : Level) (w : Residue.Ring M) : Finset Quad :=
  (points t ((fun s : Space => A⁻¹ • s) ⁻¹' Ω)).filter fun x => good x ∧ Residue.res M x = w

def measure (N : ℕ) (A B : Finset Quad) (y : Grid N) : ℂ :=
  𝔼 a ∈ A, 𝔼 b ∈ B, if reduce N (prod a b) = y then (1:ℂ) else 0

def sample {α : Type*} (N : ℕ) (J : Finset α) (A B : α → Finset Quad)
    (y : Grid N) : ℂ := 𝔼 i ∈ J, measure N (A i) (B i) y

variable {N : ℕ} [NeZero N] {α : Type*}

theorem measure_sum (A B : Finset Quad) (f : Grid N → ℂ) :
    (∑ y, measure N A B y * f y) = 𝔼 a ∈ A, 𝔼 b ∈ B, f (reduce N (prod a b)) := by
  simp only [measure, expect_mul]
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro a _
  rw [← expect_sum_comm]
  simp [ite_mul]

theorem wave_measure (A B : Finset Quad) (ξ : Freq N) :
    Quartic5.Fejer.wave (measure N A B) ξ = 𝔼 a ∈ A, 𝔼 b ∈ B, ξ (reduce N (prod a b)) :=
  measure_sum A B ξ

theorem sample_sum (J : Finset α) (A B : α → Finset Quad) (f : Grid N → ℂ) :
    (∑ y, sample N J A B y * f y) =
      𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i, f (reduce N (prod a b)) := by
  simp only [sample,expect_mul]
  rw [← expect_sum_comm]
  exact expect_congr rfl fun i _ => measure_sum _ _ f

theorem wave_sample (J : Finset α) (A B : α → Finset Quad) (ξ : Freq N) :
    Quartic5.Fejer.wave (sample N J A B) ξ = 𝔼 i ∈ J, Quartic5.Fejer.wave (measure N (A i) (B i)) ξ := by
  simp only [sample,Quartic5.Fejer.wave,expect_mul]
  rw [expect_sum_comm]

end Quartic5.Semi

end
end

section

/-! Convexity for the restricted Fourier norm under independent sampling. -/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Semi
open Edge

variable {N : ℕ} [NeZero N] {α : Type*} {J : Finset α}

theorem jensen (hJ : J.Nonempty) (f : α → ℂ) :
    ‖𝔼 i ∈ J, f i‖^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
  let m := 𝔼 i ∈ J, ‖f i‖
  have h : m^2 ≤ 𝔼 i ∈ J, ‖f i‖^2 := by
    have h₁ := expect_le_expect (s:=J) (fun i _ =>
      show 2*m*‖f i‖-m^2 ≤ ‖f i‖^2 by nlinarith [sq_nonneg (‖f i‖-m)])
    rw [expect_sub_distrib, ← mul_expect, expect_const hJ] at h₁
    change 2*m*m-m^2 ≤ _ at h₁
    linarith only [h₁]
  exact (pow_le_pow_left₀ (norm_nonneg _) (Quartic5.Fejer.norm_expect_le_avg J f) 2).trans h

theorem wave_sample_sub (hJ : J.Nonempty) (A B : α → Finset Quad) (ξ : Freq N) (z : ℂ) :
    ‖Quartic5.Fejer.wave (sample N J A B) ξ - z‖^2 ≤
      𝔼 i ∈ J, ‖Quartic5.Fejer.wave (measure N (A i) (B i)) ξ - z‖^2 := by
  rw [wave_sample]
  simpa only [expect_sub_distrib,expect_const hJ] using
    jensen hJ (fun i => Quartic5.Fejer.wave (measure N (A i) (B i)) ξ - z)

theorem wave_sample_bound (hJ : J.Nonempty) (A B : α → Finset Quad)
    (W : Finset (Freq N)) (f : Freq N → ℂ) {C : ℝ}
    (h : ∀ i ∈ J,
      (𝔼 ξ : Freq N, if ξ ∈ W then ‖Quartic5.Fejer.wave (measure N (A i) (B i)) ξ - f ξ‖^2
        else 0) ≤ C) :
    (𝔼 ξ : Freq N, if ξ ∈ W then ‖Quartic5.Fejer.wave (sample N J A B) ξ - f ξ‖^2
      else 0) ≤ C := by
  have hh := expect_le_expect h
  rw [expect_const hJ, expect_comm] at hh
  refine le_trans (expect_le_expect ?_) hh
  intro ξ _
  by_cases hξ : ξ ∈ W
  · simp only [ite_eq_left hξ]
    exact wave_sample_sub hJ A B ξ _
  simp only [ite_eq_right hξ,expect_const hJ, le_refl]

end Quartic5.Semi

end
end

section

/-! Counting mass and atom size for a product law with unique factor labels. -/

open Finset
open scoped Classical BigOperators
noncomputable section

namespace Quartic5.Semi
open Edge

variable {N : ℕ} {α : Type*} {J : Finset α} {A B : α → Finset Quad}
    {i : α} {a b : Quad} {y : Grid N}

theorem sample_hit (hy : sample N J A B y ≠ 0) :
    ∃ i ∈ J, ∃ a ∈ A i, ∃ b ∈ B i, reduce N (prod a b) = y := by
  unfold sample measure at hy
  obtain ⟨i,hi,h⟩ := exists_ne_zero_of_expect_ne_zero hy
  obtain ⟨a,ha,h⟩ := exists_ne_zero_of_expect_ne_zero h
  obtain ⟨b,hb,h⟩ := exists_ne_zero_of_expect_ne_zero h
  exact ⟨i,hi,a,ha,b,hb,by simpa using h⟩

theorem sample_atom (hi : i ∈ J) (ha : a ∈ A i) (hb : b ∈ B i)
    (hy : reduce N (prod a b) = y)
    (hu : ∀ j ∈ J, ∀ c ∈ A j, ∀ e ∈ B j,
      reduce N (prod c e) = y → i = j ∧ a = c ∧ b = e) :
    sample N J A B y = (((J.card : ℝ) * (A i).card * (B i).card)⁻¹ : ℝ) := by
  simp only [sample, measure, expect_eq_sum_div_card]
  rw [sum_eq_single_of_mem i hi]
  · rw [sum_eq_single_of_mem a ha]
    · rw [sum_eq_single_of_mem b hb]
      · simp only [hy,ite_true,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_natCast]
        simp only [div_eq_mul_inv,mul_inv_rev]
        ring
      intro e he hne
      exact ite_eq_right (fun h => hne (hu i hi a ha e he h).2.2.symm)
    intro c hc hne
    rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu i hi c hc e he h).2.1.symm))]
    exact zero_div _
  intro j hj hne
  refine div_eq_zero_iff.mpr (.inl (sum_eq_zero fun c hc => ?_))
  rw [sum_eq_zero (fun e he => ite_eq_right (fun h => hne (hu j hj c hc e he h).1.symm))]
  exact zero_div _

theorem sample_re_norm (y : Grid N) :
    (sample N J A B y).re = ‖sample N J A B y‖ := by
  have h : sample N J A B y = ((𝔼 i ∈ J, 𝔼 a ∈ A i, 𝔼 b ∈ B i,
      if reduce N (prod a b) = y then (1:ℝ) else 0 : ℝ) : ℂ) := by
    simp only [sample, measure, expect_eq_sum_div_card,Complex.ofReal_div,
      Complex.ofReal_sum,Complex.ofReal_natCast,apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  rw [h,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_of_nonneg (expect_nonneg (fun _ _ => expect_nonneg
    (fun _ _ => expect_nonneg (fun _ _ => by split <;> norm_num))))).symm

theorem sample_total [NeZero N] (hJ : J.Nonempty) (h : ∀ i ∈ J,
    (A i).Nonempty ∧ (B i).Nonempty) :
    (∑ y, ‖sample N J A B y‖) = 1 ∧ (∑ y, (sample N J A B y).re) = 1 := by
  have h₁ : (∑ y, sample N J A B y) = 1 := by
    have h' := sample_sum (N:=N) J A B (fun _ => 1)
    simp only [mul_one] at h'
    rw [h',← expect_const hJ (1:ℂ)]
    apply expect_congr rfl
    intro i hi
    simp only [expect_const (h i hi).1, expect_const (h i hi).2, expect_const hJ]
  have h₂ : (∑ y, (sample N J A B y).re) = 1 := by
    rw [← Complex.re_sum,h₁,Complex.one_re]
  exact ⟨by simp_rw [← sample_re_norm]; exact h₂,h₂⟩

end Quartic5.Semi

end
end

section

/-! Partition of the coefficient space into half-open cubes in any fixed residue. -/

open MeasureTheory Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic5.Semi
open Residue

variable {t : ℝ} {M : ℕ}

def tile (M : ℕ) (v : Quad) : Set Space :=
  box (fun _ => True) (coeff v) (fun i => coeff v i + (M : ℝ))

theorem mem_tile {v : Quad} {x : Space} :
    x ∈ tile M v ↔ ∀ i, coeff v i ≤ x i ∧ x i < coeff v i + M := by
  simp only [tile, mem_box, ite_true]

theorem volume_tile (M : ℕ) (v : Quad) :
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

theorem tile_disjoint {u v : Quad} (hc : res (Supply.level M) u = res (Supply.level M) v) (hne : u ≠ v) :
    Disjoint (tile M u) (tile M v) := by
  rw [Set.disjoint_left]
  intro z h₁ h₂
  have he := (Supply.congruent_level _ _ _).mp ((res_eq _ _ _).mp hc)
  rw [mem_tile] at h₁ h₂
  exact hne (Prod.ext
    (same_coord he.1 (h₁ 0) (h₂ 0))
    (Prod.ext (same_coord he.2.1 (h₁ 1) (h₂ 1))
      (Prod.ext (same_coord he.2.2.1 (h₁ 2) (h₂ 2))
        (same_coord he.2.2.2 (h₁ 3) (h₂ 3)))))

private lemma find_coord (hM : 0 < M) (a : ℤ) (z : ℝ) :
    ∃ u : ℤ, (M:ℤ) ∣ u-a ∧ (u:ℝ) ≤ z ∧ z < u+M := by
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  let k := ⌊(z-a)/M⌋
  have hk : (k:ℝ)*M ≤ z-a := (le_div_iff₀ hm).mp (Int.floor_le _)
  have hk' : z-a < ((k:ℝ)+1)*M := (div_lt_iff₀ hm).mp (Int.lt_floor_add_one _)
  refine ⟨a+M*k, by simp, ?_⟩
  push_cast
  constructor <;> linarith

theorem find_tile (hM : 0 < M) (x : Residue.Ring (Supply.level M)) (z : Space) :
    ∃ v, res (Supply.level M) v = x ∧ z ∈ tile M v := by
  obtain ⟨a,rfl⟩ := res_onto (Supply.level M) x
  choose u hu hv using fun i => find_coord hM (vals a i) (z i)
  obtain ⟨v,rfl⟩ := coeff_onto u
  exact ⟨v,(res_eq _ _ _).mpr ((Supply.congruent_level M v a).mpr ⟨hu 0,hu 1,hu 2,hu 3⟩),mem_tile.mpr hv⟩

def cluster (t : ℝ) (M : ℕ) (s : Finset Quad) : Set Space :=
  realMap t '' (⋃ v ∈ s, tile M v)

theorem vol_cluster (ht : t^4 = 5) {x : Residue.Ring (Supply.level M)} {s : Finset Quad}
    (hx : ∀ v ∈ s, res (Supply.level M) v = x) :
    vol (cluster t M s) = s.card * (M : ℝ)^4 := by
  have hd : (s : Set Quad).PairwiseDisjoint (tile M) := fun u hu v hv huv =>
    tile_disjoint ((hx u hu).trans (hx v hv).symm) huv
  have hm (v : Quad) (_ : v ∈ s) : MeasurableSet (tile M v) := by
    simp only [tile, box, ite_true]
    exact (measurableSet_pi (Set.countable_univ)).mpr (.inl fun _ _ => measurableSet_Ico)
  have hf (v : Quad) (_ : v ∈ s) : volume (tile M v) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (box_bounded _ _ _)).ne
  rw [cluster,vol_image ht,measureReal_biUnion_finset hd hm hf]
  simp [volume_tile]

def radius {t : ℝ} (ht : t^4 = 5) (M : ℕ) : ℝ :=
  ‖(equiv ht).toContinuousLinearMap‖ * M + 1

theorem radius_pos (ht : t^4 = 5) (M : ℕ) : 0 < radius ht M := by
  unfold radius
  positivity

theorem tile_dist (ht : t^4 = 5) {z : Space} {v : Quad} (hz : z ∈ tile M v) :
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

theorem cluster_upper (ht : t^4 = 5) {s : Finset Quad} {z : Space}
    (hz : z ∈ cluster t M s) :
    ∃ v ∈ s, ‖z - emb t v‖ < radius ht M := by
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v,hv,hvu⟩ := Set.mem_iUnion₂.mp hu
  exact ⟨v,hv,tile_dist ht hvu⟩

theorem cluster_lower (ht : t^4 = 5) (hM : 0 < M) (x : Residue.Ring (Supply.level M))
    {s : Finset Quad} {z : Space}
    (hs : ∀ v, res (Supply.level M) v = x → ‖z - emb t v‖ < radius ht M → v ∈ s) :
    z ∈ cluster t M s := by
  obtain ⟨u,rfl⟩ := (realMap_bijective ht).surjective z
  obtain ⟨v,hv,hu⟩ := find_tile hM x u
  exact ⟨u,Set.mem_iUnion₂.mpr ⟨v, hs v hv (tile_dist ht hu), hu⟩,rfl⟩

end Quartic5.Semi

end
end

section

/-! Approximating a bounded Jordan region by scaled integral points. -/

open MeasureTheory Finset Metric Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
namespace Quartic5.Semi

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

theorem mem_lattice {v : Quad} (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) : v ∈ lattice t Ω A ↔ A⁻¹ • emb t v ∈ Ω :=
  mem_points ht (dilate_bounded hb hA)

theorem dist_small {x y : Space} (hA : 0 < A) (h : ‖x-y‖ < r*A) :
    dist (A⁻¹ • x) (A⁻¹ • y) < r := by
  rw [dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (inv_nonneg.mpr hA.le),
    inv_mul_lt_iff₀ hA, mul_comm]
  exact h

theorem lattice_bounds (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) (h : radius ht 1 ≤ r*A) :
    ((lattice t Ω A).card:ℝ) ≤ vol (thickening r Ω) * A^4 ∧
    ∀ K : Set Space, thickening r K ⊆ Ω → vol K * A^4 ≤ (lattice t Ω A).card := by
  let s := lattice t Ω A
  have hr (y) (_ : y ∈ s) : Residue.res (Supply.level 1) y = Residue.res (Supply.level 1) 0 := by
    rw [Residue.res_eq]
    simp [Supply.congruent_level]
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
  apply cluster_lower ht (M:=1) (by decide) (Residue.res (Supply.level 1) 0)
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

end Quartic5.Semi

end
end

section

/-! Prime counts in bounded Jordan regions at the complex places. -/

open Filter Real Finset Metric
open scoped Classical Topology
noncomputable section

namespace Quartic5.Semi
open Supply

variable {t A H C ε r : ℝ} {m : Level} {Ω U : Set Space} {w : Residue.Ring m}

theorem mem_primes {v : Quad} (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
    (hA : 0 < A) :
    v ∈ primes t Ω A m w ↔ A⁻¹ • emb t v ∈ Ω ∧ good v ∧ Residue.res m v = w := by
  change v ∈ (lattice t Ω A).filter _ ↔ _
  rw [mem_filter, mem_lattice ht hb hA]

theorem primes_select (t : ℝ) (Ω : Set Space) (A : ℝ) (m : Level) (a : Quad) :
    primes t Ω A m (Residue.res m a) = select m a (lattice t Ω A) := by
  simp only [primes,select,lattice,dilate,Residue.res_eq]

theorem lattice_bound (ht : t^4 = 5) (hb : Bornology.IsBounded Ω) :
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

private theorem padding (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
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

private theorem region_bounds (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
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
  obtain ⟨hl,hu'⟩ := global_bounds hc he hm hB (a:=a) hw hq hnear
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

theorem prime_jordan (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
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
    have h₂ : ∀ᶠ A : ℝ in atTop, radius ht 1 ≤ r*A :=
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
  have h₂ : ∀ᶠ A : ℝ in atTop, radius ht 1 ≤ r*A :=
    (tendsto_id.const_mul_atTop hr).eventually_ge_atTop _
  filter_upwards [hreg,h₁,h₂,eventually_gt_atTop (0:ℝ)] with A hg hl hr' hA
  refine lt_of_le_of_lt (hg.2 _ ?_) hl
  exact (lattice_bounds ht hu hA hr').1.trans (mul_le_mul_of_nonneg_right
    (vol_mono hb.thickening (thickening_thickening_subset r r Ω)) (by positivity))

theorem primes_limit (ht : t^4 = 5) (hb : Bornology.IsBounded Ω)
    (hf : MeasureTheory.volume (frontier Ω) = 0)
    (_h₀ : ∀ s ∈ closure Ω, size s ≠ 0) (hm : 0 < m) (hw : IsUnit w) :
    Tendsto (fun A : ℝ => ((primes t Ω A m w).card:ℝ)*log (A^4)/A^4) atTop
      (𝓝 (weightConstant m * vol Ω)) := prime_jordan ht hb hf hm hw

end Quartic5.Semi

end
end
