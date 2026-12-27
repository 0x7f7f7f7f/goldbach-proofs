import Conjectures.Goldbach.JointshiftUniformThirteen.Band
import Conjectures.Goldbach.RoughShiftUniformCost.Part033

/-!
SPDX-License-Identifier: Apache-2.0

A fixed finite grid converts bandwise asymptotic bounds to a uniform bound
for every moving window. The endpoint estimate and sampling argument adapt
RoughShiftUniformCost, Parts 025 and 026, by fchvvjchvccj-cmyk and the
Goldbach-Proofs contributors, revision 0487b37fc9d8e18bc1b8d7e0cb72875ecf33197a.
-/

noncomputable section
open Finset Filter UniformCostResearch.RoughShift
open scoped Classical

namespace J13

private def slab (u : Band) (N : ℕ) : Finset ℕ :=
  (reflected N).filter fun (m : ℕ) => u.A * (N:ℝ) ≤ m ∧ (m:ℝ) ≤ u.B * N

private def interior (N : ℕ) : Finset ℕ :=
  (bad N).filter fun (m : ℕ) => 0.0011 * (N:ℝ) ≤ m ∧ (m:ℝ) ≤ 0.99898 * N

private theorem interior_sub {N : ℕ} : interior N ⊆ bad N := filter_subset _ _

private def fullBand : Band := ⟨0.0011, 0.99898, le_rfl, le_rfl, by norm_num⟩

private def anchor (i : ℕ) : ℝ := min 0.99892998 (max 0.0011 ((i:ℝ) / 100000000))

private def panel (i : ℕ) : Band where
  A := anchor i
  B := anchor i + 0.00005002
  left := le_min (by norm_num) (le_max_left _ _)
  right := by
    have h : anchor i ≤ 0.99892998 := min_le_left _ _
    linarith only [h]
  wide := by linarith

private theorem cover {N : ℕ} (hN : 0 < N) (j : ℕ) :
    ∃ i ∈ range 100000001, window (interior N) (width N) j ⊆ slab (panel i) N := by
  let a := min (j + 1 - (N/20000 + 1)) N
  let i := ⌊100000000 * (a:ℝ) / N⌋₊
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have ha : (a:ℝ) ≤ N := Nat.cast_le.mpr (min_le_right _ _)
  have hi : (i:ℝ) * N ≤ 100000000 * (a:ℝ) :=
    (le_div_iff₀ hn).mp (Nat.floor_le (by positivity))
  have hi' : 100000000 * (a:ℝ) < ((i:ℝ)+1) * N :=
    (div_lt_iff₀ hn).mp (Nat.lt_floor_add_one _)
  have hcap : (i:ℝ) ≤ 100000000 := le_of_mul_le_mul_right (by linarith only [hi,ha]) hn
  have hi₀ : i ≤ 100000000 := by exact_mod_cast hcap
  refine ⟨i,mem_range.mpr (by omega),?_⟩
  intro m hm
  obtain ⟨hm,hw⟩ := mem_filter.mp hm
  obtain ⟨hm,hl,hr⟩ := mem_filter.mp hm
  have hmn : m < N := bad_lt hm
  unfold width at hw
  have h₁ : (a:ℝ) ≤ m := by exact_mod_cast (show a ≤ m by unfold a; omega)
  have h₂ : 20000 * (m:ℝ) ≤ 20000 * (a:ℝ) + N := by
    exact_mod_cast (show 20000 * m ≤ 20000 * a + N by unfold a; omega)
  refine mem_filter.mpr ⟨bad_subset N hm,?_,?_⟩
  · change anchor i * (N:ℝ) ≤ m
    apply (le_div_iff₀ hn).mp
    exact (min_le_right ..).trans (max_le ((le_div_iff₀ hn).mpr hl)
      ((le_div_iff₀ hn).mpr (by linarith only [hi,h₁])))
  · change (m:ℝ) ≤ (anchor i + 0.00005002) * N
    apply (div_le_iff₀ hn).mp
    rw [← sub_le_iff_le_add]
    apply le_min
    · rw [sub_le_iff_le_add]
      exact (div_le_iff₀ hn).mpr (by linarith only [hr])
    · apply le_trans _ (le_max_right _ _)
      rw [sub_le_iff_le_add]
      exact (div_le_iff₀ hn).mpr (by linarith only [hi',h₂,hn])

private def priced (u : Band) (N : ℕ) : Prop :=
  ((slab u N).card:ℝ) ≤ 3.599 * (u.B-u.A) * scale N

private theorem windows {N : ℕ} (hn : 0 < N) (hy : 0 ≤ scale N)
    (h : ∀ i ∈ range 100000001, priced (panel i) N) (j : ℕ) :
    (N:ℝ) * (window (interior N) (width N) j).card ≤ 3.604 * (width N:ℝ) * scale N := by
  obtain ⟨i,hi,hs⟩ := cover hn j
  have hw : (N:ℝ) ≤ 20000 * (width N:ℝ) := by
    exact_mod_cast (show N ≤ 20000 * width N by unfold width; omega)
  have hc : (N:ℝ) * (3.599 * ((panel i).B - (panel i).A)) ≤ 3.604 * (width N:ℝ) := by
    have he : (panel i).B - (panel i).A = 0.00005002 := by
      change anchor i + 0.00005002 - anchor i = _
      ring
    rw [he]
    linarith only [hw,Nat.cast_nonneg (α:=ℝ) N]
  apply (mul_le_mul_of_nonneg_left
    ((Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans (h i hi)) (Nat.cast_nonneg (α:=ℝ) N)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc hy

private theorem mass {N : ℕ} (hy : 0 ≤ scale N) (hp : priced fullBand N) :
    ((interior N).card:ℝ) ≤ 3.6 * scale N := by
  have hs : interior N ⊆ slab fullBand N := by
    intro m hm
    obtain ⟨hm,hw⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨bad_subset N hm,hw⟩
  refine (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs)).trans (le_trans hp ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num [fullBand]) hy

private theorem ends_mass {N : ℕ} (hN : 100000 ≤ N) (h : LocalBound N) :
    ((bad N \ interior N).card:ℝ) ≤ 0.0086 * scale N := by
  let x := 11*N/10000+1
  let y := 99898*N/100000
  have hs : bad N \ interior N ⊆ slice (bad N) 0 x ∪ slice (bad N) y N := by
    intro m hm
    obtain ⟨hm,hd⟩ := mem_sdiff.mp hm
    rcases lt_or_ge m x with h₁|h₁
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,Nat.zero_le _,h₁⟩)
    rcases le_or_gt y m with h₂|h₂
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,h₂,bad_lt hm⟩)
    have ha : 11*(N:ℝ) ≤ 10000*m := by
      exact_mod_cast (show 11*N ≤ 10000*m by unfold x at h₁; omega)
    have hb : 100000*(m:ℝ) ≤ 99898*N := by
      exact_mod_cast (show 100000*m ≤ 99898*N by unfold y at h₂; omega)
    exact False.elim (hd (mem_filter.mpr ⟨hm,by linarith only [ha],by linarith only [hb]⟩))
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hy : 0 ≤ scale N := by linarith only [h.scale_large]
  have hw : 100000 * (((x-0:ℕ):ℝ) + ((N-y:ℕ):ℝ)) ≤ 214 * (N:ℝ) := by
    exact_mod_cast (show 100000 * ((x-0) + (N-y)) ≤ 214 * N by unfold x y; omega)
  have hc : (rawConst*((x-0:ℕ):ℝ) + allowance*N) +
      (rawConst*((N-y:ℕ):ℝ) + allowance*N) ≤ 0.0086 * (N:ℝ) := by
    unfold rawConst allowance
    linarith only [hw,hn]
  have hsize := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hsize
  apply le_of_mul_le_mul_left _ hn
  linarith only [mul_le_mul_of_nonneg_left hsize hn.le,
    h.intervals _ (bad_subset N) 0 x,h.intervals _ (bad_subset N) y N,
    mul_le_mul_of_nonneg_right hc hy]

private theorem assemble {N : ℕ} (hN : 100000 ≤ N) (h : Prepared N)
    (hp : priced fullBand N) (hh : ∀ i ∈ range 100000001, priced (panel i) N) :
    Built N (bad N) 13 := by
  have hn : 0 < N := by omega
  have hy : 0 < scale N := by linarith only [h.big]
  have hw : 0 ≤ windowConst := by norm_num [windowConst]
  have hs : ∀ m ∈ bad N, m < N := fun _ hm => bad_lt hm
  have hd : ∀ m ∈ interior N, m < N := fun _ hm => bad_lt (interior_sub hm)
  have hdrop := cost_drop hs (bands_subset h.large) interior_sub (h.hits_bands (bad_subset N))
  have htail := mul_le_mul_of_nonneg_left (ends_mass hN h.toHighLocal.toLocalBound)
    (show 0 ≤ 2*(windowConst*(bands N).card*scale N)*(bands N).card by positivity)
  have h₁ := bands_cost h.large hy.le (by norm_num : (0:ℝ) ≤ 3.604) hd (windows hn hy.le hh)
  have h₂ := mul_le_mul_of_nonneg_left (mass hy.le hp)
    (show 0 ≤ 201/202*(3.604:ℝ)*((bands N).card:ℝ)^2*scale N by positivity)
  have hc : 201/202*(3.604:ℝ)*3.6 + 2*windowConst*0.0086 ≤ 13 := by
    norm_num [windowConst]
  have hfull : (N:ℝ)*cost (bad N) (bands N) ≤ ((bands N).card:ℝ)^2 * (13*(scale N)^2) := by
    linarith only [hdrop,htail,h₁,h₂,mul_le_mul_of_nonneg_right hc
      (sq_nonneg (((bands N).card:ℝ)*scale N))]
  obtain ⟨A,ha,he,hq,hp,hw,hc⟩ := sparse_bound priced_sparse hn hy (bands_subset h.large) h.enough hfull
  exact ⟨A,ha,he,hq,hp,hw,by linarith only [hc]⟩

theorem finish (bounds : ∀ u : Band, ∀ᶠ N : ℕ in atTop, Even N →
    (((reflected N).filter fun (m : ℕ) => u.A * (N:ℝ) ≤ m ∧ (m:ℝ) ≤ u.B*N).card:ℝ)
      ≤ 3.599 * (u.B-u.A) * scale N) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N → Built N (bad N) 13 := by
  have hp : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range 100000001, Even N → priced (panel i) N :=
    (eventually_all_finset _).mpr fun i _ => bounds (panel i)
  have hh : ∀ᶠ N : ℕ in atTop, Even N → Built N (bad N) 13 := by
    filter_upwards [eventually_ge_atTop 100000,prepared,bounds fullBand,hp] with N hn h hb hc he
    exact assemble hn (h he) (hb he) (fun i hi => hc i hi he)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  exact ⟨max M 4,le_max_right _ _,fun N hN => hM N ((le_max_left _ _).trans hN)⟩

end J13
end
