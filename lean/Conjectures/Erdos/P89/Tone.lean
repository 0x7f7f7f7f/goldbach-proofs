import Mathlib
import Conjectures.Erdos.P89.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- TwoCheap -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def disk (P : Finset ℂ) (x : ℂ) (u : ℝ) := P.filter fun y => ‖y-x‖ ≤ u
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Spread (P : Finset ℂ) (H v s : ℝ) : Prop :=
  ∀ x : ℂ, ∀ u : ℝ, v ≤ u → ((disk P x u).card:ℝ) ≤ H*u^s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spread.mono (h : Spread P H v s) (he : E ⊆ P) :
    Spread E H v s := fun x u hu =>
  le_trans (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ he))) (h x u hu)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Label := Bool → ℤ

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def label (u : ℝ) (x : ℂ) := Axes.plane.cell (u⁻¹ • x)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def labels (P : Finset ℂ) (u : ℝ) := P.image (label u)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def patch (P : Finset ℂ) (u : ℝ) (j : Label) :=
  P.filter fun x => ∃ y ∈ P, label u y = j ∧ ‖x-y‖ ≤ u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem label_diam (hu : 0 < u) (he : label u x = label u y) : ‖x-y‖ ≤ 2*u := by
  have h := Axes.plane.near he
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,inv_mul_le_iff₀ hu] at h
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_le (hu : 0 < u) (P : Finset ℂ) (y : ℂ) :
    patch P u (label u y) ⊆ disk P y (3*u) := by
  intro x hx
  obtain ⟨hx,z,hz,he,ht⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,by linarith [norm_sub_le_norm_sub_add_norm_sub x z y, label_diam hu he]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_load (P : Finset ℂ) (hu : 0 < u) (x : ℂ) :
    ((labels P u).filter (fun j => x ∈ patch P u j)).card ≤ 49 := by
  suffices h : (((labels P u).filter (fun j => x ∈ patch P u j)).card:ℝ) ≤ gridCount Bool 3 by
    norm_num [gridCount] at h
    exact_mod_cast h
  apply grid_card
  intro j hj k hk i
  obtain ⟨y,_,rfl,hy⟩ := (mem_filter.mp (mem_filter.mp hj).2).2
  obtain ⟨z,_,rfl,hz⟩ := (mem_filter.mp (mem_filter.mp hk).2).2
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu]
  have hm : u⁻¹ * ‖y-z‖ ≤ 2 := by
    rw [inv_mul_le_iff₀ hu]
    linarith [norm_sub_le_norm_sub_add_norm_sub y x z,norm_sub_rev x y]
  norm_num; linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem patch_total (P : Finset ℂ) (hu : 0 < u) :
    (∑ j ∈ labels P u, ((patch P u j).card:ℝ)) ≤ 49*P.card := by
  have e : (∑ j ∈ labels P u, (patch P u j).card) =
      ∑ x ∈ P, ((labels P u).filter (fun j => x ∈ patch P u j)).card := by
    unfold patch
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x hx => sum_congr rfl fun j _ => by simp [hx]
  have h := sum_le_sum (s := P) (fun x _ => patch_load P hu x)
  rw [← e,sum_const,smul_eq_mul,mul_comm] at h
  exact_mod_cast h

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def short (P : Finset ℂ) (u : ℝ) := (Spin.All P).filter (fun r => lengthOf r.1 ≤ u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_cover (P : Finset ℂ) (hu : 0 < u) :
    ((short P u).card:ℝ) ≤
    ∑ i ∈ labels P u, ∑ j ∈ labels P u, ((Motion.cross (patch P u i) (patch P u j)).card:ℝ) := by
  let Q (i j : Label) := Motion.cross (patch P u i) (patch P u j)
  have h {p : Segment} (hp : p ∈ P.offDiag) (hl : lengthOf p ≤ u) :
      ∃ i ∈ labels P u, p ∈ (patch P u i).offDiag := by
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    refine ⟨label u p.1,mem_image_of_mem _ hx,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨hx,p.1,hx,rfl,by simpa using hu.le⟩,
        mem_filter.mpr ⟨hy,p.1,hx,rfl,?_⟩,hn⟩⟩
    rwa [norm_sub_rev,← dist_eq_norm]
  have ht : short P u ⊆ (labels P u).biUnion fun i => (labels P u).biUnion (Q i) := by
    intro r hr
    obtain ⟨hr,hl⟩ := mem_filter.mp hr
    obtain ⟨hx,hy,e⟩ := mem_comparisons.mp hr
    obtain ⟨i,hi,ha⟩ := h hx hl
    obtain ⟨j,hj,hb⟩ := h hy (e ▸ hl)
    exact mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨j,hj,mem_cross.mpr ⟨ha,hb,e⟩⟩⟩
  have hc : (short P u).card ≤ ∑ i ∈ labels P u, ∑ j ∈ labels P u, (Q i j).card :=
    (card_le_card ht).trans (card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le))
  exact_mod_cast hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spread.short_count (h : Spread P H v s) (hs : s ≤ 2) (hH : 0 ≤ H)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hu : 0 < u) (hv : v ≤ u) :
    ((short P u).card:ℝ) ≤ 400000*C*L P.card*(P.card:ℝ)^2*H*u^s := by
  let N (i : Label) : ℝ := (patch P u i).card
  have hN (i) (hi : i ∈ labels P u) : N i ≤ 9*H*u^s := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    apply (Nat.cast_le.mpr (card_le_card (patch_le hu P x))).trans
    apply (h x (3*u) (by linarith)).trans
    rw [mul_rpow (by norm_num) hu.le,← mul_assoc,mul_comm 9]
    have h3 : (3:ℝ)^s ≤ 9 := (rpow_le_rpow_of_exponent_le (by norm_num) hs).trans (by norm_num)
    gcongr
  have hn (i : Label) : 0 ≤ N i := Nat.cast_nonneg _
  have hl := log_scale_nonneg P.card
  apply (short_cover P hu).trans
  calc
    _ ≤ ∑ i ∈ labels P u, ∑ j ∈ labels P u, 16*C*L P.card * (N i*N j) * (9*H*u^s) := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
        (hc.cross_bound (A := patch P u i) (B := patch P u j) (P := P) hc' (filter_subset ..) (filter_subset ..)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [sq]
      exact mul_le_mul (hN i hi) (hN j hj) (hn j) (by positivity)
    _ = 16*C*L P.card * (∑ i ∈ labels P u, N i)^2 * (9*H*u^s) := by
      rw [sq,sum_mul]
      simp only [mul_sum,sum_mul]
    _ ≤ 16*C*L P.card * ((49:ℝ)*P.card)^2 * (9*H*u^s) := by
      have ht : 0 ≤ ∑ i ∈ labels P u, N i := sum_nonneg fun _ _ => hn _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht (patch_total P hu) 2) (by positivity))
        (by positivity)
    _ = ( 345744:ℝ)*C*L P.card*(P.card:ℝ)^2*H*u^s := by ring
    _ ≤ _ := by gcongr; norm_num

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem log2_le (hn : 1 ≤ n) : (Nat.log 2 n:ℝ) ≤ 2*Real.log n := by
  have hk : (2:ℝ) ^ Nat.log 2 n ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have he := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at he
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem many_scales (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) :
    ∃ k : ℕ, (k:ℝ)+1 ≤ 8*L n ∧ 2 ≤ v*2^k := by
  refine ⟨Nat.log 2 n + 2,?_,?_⟩
  · push_cast
    linarith [log2_le hn,log_le_L hn,log_scale (n:=n) (by exact_mod_cast hn)]
  · have hh : (n:ℝ) < 2 ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    rw [show Nat.log 2 n + 2 = Nat.log 2 n + 1 + 1 from rfl,pow_succ]
    nlinarith [mul_lt_mul_of_pos_left hh hv]

variable {α : Type*} {A : Finset α} {f wgt : α → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ring_sum {M : ℝ} (hv : 0 < v) (_hM : 0 ≤ M)
    (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i => f i ≤ v), wgt i ≤ M)
    (h : ∀ r : ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i => r < f i ∧ f i ≤ r*2), wgt i ≤ M) (k : ℕ) :
    ∑ i ∈ A.filter (fun i => f i ≤ v*2^k), wgt i ≤ (k+1:ℝ)*M := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [pow_succ,← mul_assoc,← sum_filter_add_sum_filter_not _ (fun i => f i ≤ v*2^k)]
    have hle : v ≤ v*2^k := le_mul_of_one_le_right hv.le (one_le_pow₀ (by norm_num))
    push_cast
    rw [add_mul,one_mul]
    apply add_le_add
    · exact (sum_le_sum_of_subset_of_nonneg (fun i hi => by
        obtain ⟨hi,hf⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hf⟩)
        (fun i hi _ => hw i (mem_filter.mp hi).1)).trans ih
    · rw [filter_filter]
      simpa only [not_le,and_comm] using h _ hle

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem whole_sum {M : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) (hM : 0 ≤ M)
    (hb : ∀ i ∈ A, f i ≤ 2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (h₀ : ∑ i ∈ A.filter (fun i => f i ≤ v), wgt i ≤ M)
    (h : ∀ r : ℝ, v ≤ r →
      ∑ i ∈ A.filter (fun i => r < f i ∧ f i ≤ r*2), wgt i ≤ M) :
    ∑ i ∈ A, wgt i ≤ 8*L n*M := by
  obtain ⟨k,hk,hv'⟩ := many_scales hn hv ht
  have hs := ring_sum hv hM hw h₀ h k
  rw [filter_eq_self.mpr (fun i hi => (hb i hi).trans hv')] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right hk hM)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {α : Type*} {A : Finset α} {f wgt : α → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem decay_sum {M D : ℝ} (hn : 1 ≤ n) (hv : 0 < v) (ht : 1 ≤ v*n) (hM : 0 ≤ M)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hs' : s ≤ 2)
    (hb : ∀ i ∈ A, f i ≤ 2) (hw : ∀ i ∈ A, 0 ≤ wgt i)
    (hd : ∀ i ∈ A, wgt i * (max v (f i))^s ≤ D)
    (h : ∀ r : ℝ, v ≤ r → ((A.filter fun i => f i ≤ r).card:ℝ) ≤ M*r^s) :
    ∑ i ∈ A, wgt i ≤ 32*L n*M*D := by
  have ht' {T : Finset α} (hT : T ⊆ A) (r : ℝ) (hr : v ≤ r)
      (he : ∀ i ∈ T, r ≤ max v (f i) ∧ f i ≤ r*2) :
      ∑ i ∈ T, wgt i ≤ 4*M*D := by
    have hr' := hv.trans_le hr
    have hc : (T.card:ℝ) ≤ M*(r*2)^s :=
      (Nat.cast_le.mpr (card_le_card (fun i hi => mem_filter.mpr
        ⟨hT hi,(he i hi).2⟩))).trans (h _ (by linarith))
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hr' s)
    rw [sum_mul]
    calc
      _ ≤ ∑ _i ∈ T, D := sum_le_sum fun i hi =>
        (mul_le_mul_of_nonneg_left (rpow_le_rpow hr'.le (he i hi).1 hs) (hw i (hT hi))).trans
          (hd i (hT hi))
      _ ≤ M*(r*2)^s*D := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hD
      _ ≤ M*(r^s*4)*D := by
        rw [mul_rpow hr'.le (by norm_num : (0:ℝ) ≤ 2)]
        have hh : (2:ℝ)^s ≤ 4 :=
          (rpow_le_rpow_of_exponent_le (by norm_num) hs').trans (by norm_num)
        gcongr
      _ = _ := by ring
  rw [show 32*L n*M*D = 8*L n*(4*M*D) by ring]
  apply whole_sum hn hv ht (by positivity) hb hw
  · exact ht' (filter_subset ..) v le_rfl fun i hi =>
      ⟨le_max_left ..,by linarith [(mem_filter.mp hi).2]⟩
  intro r hr
  exact ht' (filter_subset ..) r hr fun i hi =>
    ⟨le_max_of_le_right (mem_filter.mp hi).2.1.le,(mem_filter.mp hi).2.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem toll_decay {t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    Shade.toll a t * t^(1.05:ℝ) ≤ a^(0.05:ℝ) := by
  rcases le_total t a with h | h
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    apply le_trans _ (rpow_le_rpow ht.le h (by norm_num : (0:ℝ) ≤ 0.05))
    rw [show (1.05:ℝ) = 1+0.05 by norm_num,rpow_add ht,rpow_one]
    apply le_of_eq; field_simp
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg ht.le (1.05:ℝ))).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have he : (1:ℝ) = 0.05+0.95 := by norm_num
    have ht' : (2:ℝ) = 0.95+1.05 := by norm_num
    calc
      _ = a^(0.05:ℝ)*a^(0.95:ℝ)*t^(1.05:ℝ) := by rw [← rpow_add ha,← he,rpow_one]
      _ ≤ a^(0.05:ℝ)*t^(0.95:ℝ)*t^(1.05:ℝ) := by gcongr
      _ = _ := by rw [mul_assoc,← rpow_add ht,← ht',rpow_two]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem large_log (h : P.card ≤ n) : L P.card ≤ L n := by
  by_cases he : P.card = 0
  · simpa [he,L] using log_scale_nonneg n
  exact L_mono (by omega) h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spread.toll_rate (hn : 1 ≤ n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hv : 0 < v) (ht : 1 ≤ v*n) (h : Spread P (n*F) v 1.05)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hF : 0 < F) (ha : 0 < a) :
    tollSum (All P) v a ≤ 12800000*C*(L n)^2*n^3*F*a^(0.05:ℝ) := by
  have hl := log_scale_nonneg P.card
  have hl' := log_scale_nonneg n
  let M := 400000*C*L P.card*(P.card:ℝ)^2*(n*F)
  apply le_trans (b := 32*L n*M*a^(0.05:ℝ))
  · unfold tollSum
    refine decay_sum (f := fun r : Comparison => lengthOf r.1) (s:=1.05) (M:=M) hn hv ht
      (by unfold M; positivity) (by positivity) (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (mem_comparisons.mp hi).1
      rw [lengthOf,dist_eq_norm]
      linarith [norm_sub_le i.1.1 i.1.2,hp _ hx,hp _ hy]
    · intro i hi
      unfold Shade.toll
      have hm := hv.trans_le (le_max_left v (lengthOf i.1))
      exact le_min (by positivity) (by positivity)
    · exact fun _ _ => toll_decay ha (hv.trans_le (le_max_left ..))
    · exact fun r hr => h.short_count (by norm_num) (by positivity) hc hc' (hv.trans_le hr) hr
  calc
    _ ≤ 32*L n*(400000*C*L n*(n:ℝ)^2*(n*F))*a^(0.05:ℝ) := by
      unfold M
      have hL := large_log hP
      gcongr
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem power_flip {F : ℝ} (hF : 0 < F) : ((F^100)⁻¹)^(0.05:ℝ) = (F^5)⁻¹ := by
  rw [Real.inv_rpow (pow_nonneg hF.le 100), ← Real.rpow_natCast_mul hF.le]
  norm_num

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {K : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem floor_twice (ht : 2 ≤ u) : u ≤ 2*⌊u⌋₊ := by
  linarith [Nat.lt_floor_add_one u]

structure LowScale (K F : ℝ) (n : ℕ) : Prop where
  big : 100 ≤ F
  wide : F^400 ≤ K
  small : K^2 ≤ n
  logs : L n ≤ F

namespace LowScale

variable (h : LowScale K F n)
include h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fpos : 0 < F := by linarith [h.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fp {i : ℕ} (hi : 1 ≤ i) : 100 ≤ F^i :=
  h.big.trans (le_self_pow₀ (by linarith [h.big]) (by omega))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kbig : 100 ≤ K := (h.fp (by decide)).trans h.wide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kpos : 0 < K := by linarith [h.kbig]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kn : K ≤ n := by nlinarith [h.small,h.kbig]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem npos : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith [h.kn,h.kbig])
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kv : 1 ≤ K⁻¹*n := (le_inv_mul_iff₀ h.kpos).mpr (by simpa using h.kn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ulog : (Nat.log 2 ⌊F^400⌋₊:ℝ)+1 ≤ 802*log F := by
  have ht : 1 ≤ ⌊F^400⌋₊ := Nat.le_floor (by simp; linarith [h.fp (i:=400) (by decide)])
  have hf := h.fpos
  have hh := Real.log_le_log (show 0 < (⌊F^400⌋₊:ℝ) by positivity)
    (Nat.floor_le (pow_nonneg hf.le 400))
  rw [Real.log_pow] at hh
  have hhh := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [h.big] : 2 ≤ F)
  push_cast at hh
  linarith [log2_le ht,log_two_gt_d9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem lU : F^200 ≤ ⌊F^400⌋₊ ∧ 4*F^200 ≤ (F^100)⁻¹*⌊F^400⌋₊ := by
  have hf := h.fpos
  have hp := h.fp (i:=400) (by decide)
  have hu := floor_twice (show 2 ≤ F^400 by linarith)
  constructor
  · have ht : 2*F^200 ≤ F^400 := by
      rw [show (400:ℕ) = 200+200 by decide,pow_add]
      exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=200) (by decide)]) (by positivity)
    linarith
  rw [le_inv_mul_iff₀ (by positivity)]
  have ht : 8*F^300 ≤ F^400 := by
    rw [show (400:ℕ) = 100+300 by decide,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=100) (by decide)]) (by positivity)
  rw [show F^100*(4*F^200) = 4*F^300 by ring]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem du : 2 ≤ K/F^50 := by
  have hf := h.fpos
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ h.wide
  rw [show (400:ℕ) = 350+50 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right (by linarith [h.fp (i:=350) (by decide)]) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bd : ⌊K*F^50⌋₊ * ⌊K/F^50⌋₊ ≤ n := by
  have hk := h.kpos
  have hf := h.fpos
  suffices hh : (⌊K*F^50⌋₊:ℝ)*⌊K/F^50⌋₊ ≤ n by exact_mod_cast hh
  apply le_trans _ h.small
  apply (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ K*F^50))
    (Nat.floor_le (by positivity : 0 ≤ K/F^50)) (by positivity) (by positivity)).trans_eq
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ub : ⌊F^400⌋₊ ≤ ⌊K*F^50⌋₊ := by
  apply Nat.floor_mono
  exact h.wide.trans (le_mul_of_one_le_right h.kpos.le (by linarith [h.fp (i:=50) (by decide)]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bv : (⌊K*F^50⌋₊:ℝ)*K⁻¹ ≤ F^200 := by
  have hf := h.fpos
  have hk := h.kpos
  rw [← div_eq_mul_inv,div_le_iff₀ hk,mul_comm _ K]
  exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide : 50 ≤ 200)) hk.le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bd' : (⌊K*F^50⌋₊:ℝ)*(24/⌊K/F^50⌋₊) ≤ F^200 := by
  have hf := h.fpos
  have hk := h.kpos
  have ht := floor_twice h.du
  have hd : 0 < (⌊K/F^50⌋₊:ℝ) := by linarith [h.du]
  rw [← mul_div_assoc,div_le_iff₀ hd]
  calc
    _ ≤ K*F^50*24 := by gcongr; exact Nat.floor_le (by positivity)
    _ ≤ F^100 * (K*F^50) /2 := by
      linarith [show 0 ≤ K*F^50 by positivity,mul_le_mul_of_nonneg_right (h.fp (i:=100) (by decide))
        (show 0 ≤ K*F^50 by positivity)]
    _ = F^200 * (K/F^50) /2 := by field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht (pow_nonneg hf.le 200)]

end LowScale

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {K : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LowScale.bill (h : LowScale K F n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) K⁻¹ 1.05) (hc : SparseCount C) (hc' : 0 ≤ C) :
    2*((All P).card:ℝ)/F^200 + tollSum (All P) K⁻¹ (F^100)⁻¹ ≤ 13000000*C*n^3 := by
  have hf := h.fpos
  have hk := h.kpos
  have hl := log_scale_nonneg n
  have hl' := log_scale_nonneg P.card
  have hn := h.npos
  have ht : (L n)^2 ≤ F^4 := (pow_le_pow_left₀ hl h.logs 2).trans
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide))
  have hu : L P.card ≤ F^200 := (large_log hP).trans (h.logs.trans
    (le_self_pow₀ (by linarith [h.big]) (by decide)))
  have he : ((All P).card:ℝ) ≤ 16*C*n^3*F^200 :=
    (hc.energy_le hc' P).trans (by gcongr)
  have hr := hs.toll_rate hn hP hp (inv_pos.mpr hk) h.kv hc hc' hf
      (by positivity : 0 < (F^100)⁻¹)
  rw [power_flip hf] at hr
  calc
    _ ≤ 2*(16*C*n^3*F^200)/F^200 + (12800000*C*F^4*n^3*F*(F^5)⁻¹) := by
      apply add_le_add
      · gcongr
      · exact hr.trans (by gcongr)
    _ = 12800032*C*n^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def LowCost (M : ℝ) : Prop :=
  ∀ {P : Finset ℂ} {A : Finset Comparison} {B n : ℕ} {K F : ℝ},
    LowScale K F n → P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) → Spread P (n*F) K⁻¹ 1.05 →
    A ⊆ All P → (∀ r ∈ A, LineCap P B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ K*F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem low_cost : ∃ M, 1 ≤ M ∧ LowCost M := by
  obtain ⟨D,hD⟩ := cuts
  obtain ⟨C,hC,hc⟩ := sparse_count
  have hc' : 0 ≤ C := by linarith
  refine ⟨(D:ℝ)*802 + 60000000*13000000*C,by linarith [Nat.cast_nonneg (α:=ℝ) D],?_⟩
  intro P A B n K F h hP hp hs ha hh hf
  have hk := h.kpos
  have hp' := h.fpos
  have hd : 0 < ⌊K/F^50⌋₊ := Nat.le_floor (by push_cast; linarith [h.du])
  have hj : 0 ≤ log F := Real.log_nonneg (by linarith [h.big])
  apply (hD.double (i:=false) ha hP hp (inv_pos.mpr hk) (pow_pos hp' 200)
    (by positivity : 0 < (F^100)⁻¹) h.lU.1 h.lU.2 h.bv h.bd' hd h.bd h.ub hh
    (fun z hz => ⟨Nat.le_floor (hf z hz false),Nat.le_floor (hf z hz true)⟩)).trans
  have hj' := h.ulog
  have hb := h.bill hP hp hs hc hc'
  calc
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 + 60000000*(13000000*C*n^3) := by
      gcongr
      linarith
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 +
        60000000*(13000000*C*n^3)*((B:ℝ)+1)*(1+log F) := by
      apply add_le_add le_rfl
      apply le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ (B:ℝ)+1 by simp))
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end Erdos89.Spatial

end
end


/- RoundTone -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Small (P : Finset ℂ) (b : ℂ → ℂ) : Prop := ∀ z ∈ P, ‖b z‖ ≤ 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Form (P : Finset ℂ) (g : ℂ → ℂ → ℂ) (B : ℝ) : Prop :=
  ∀ b d : ℂ → ℂ, Small P b → Small P d →
    ‖∑ x ∈ P, ∑ y ∈ P, b x * d y * g x y‖ ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Small.times {b d : ℂ → ℂ} (hb : Small P b) (hd : Small P d) (m : ℕ) :
    Small P (fun x => b x * (d x)^m) := by
  intro z hz
  rw [norm_mul,norm_pow]
  exact mul_le_one₀ (hb z hz) (by positivity) (pow_le_one₀ (norm_nonneg _) (hd z hz))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Form.damp {t u : ℂ → ℂ} (hg : Form P g B) (c : ℂ)
    (ht : Small P t) (hu : Small P u) :
    Form P (fun x y => g x y * Complex.exp (c*t x*u y)) (exp ‖c‖ * B) := by
  intro b d hb hd
  have e (x y : ℂ) := (NormedSpace.expSeries_div_hasSum_exp (c*t x*u y)).mul_left
    (b x*d y*g x y)
  have h₁ := hasSum_sum (s:=P) (fun x _ => hasSum_sum (s:=P) (fun y _ => e x y))
  have h₂ := (NormedSpace.expSeries_div_hasSum_exp ‖c‖).mul_right B
  simp only [← Complex.exp_eq_exp_ℂ,mul_assoc] at h₁
  simp only [← Real.exp_eq_exp_ℝ] at h₂
  simp only [mul_assoc]
  apply h₁.norm_le_of_bounded h₂
  intro m
  have he (x y : ℂ) :
      b x * (d y * (g x y * ((c*(t x*u y))^m / (m.factorial:ℂ)))) =
      (c^m / (m.factorial:ℂ)) * ((b x * t x ^ m) * (d y * u y ^ m) * g x y) := by
    simp only [mul_pow]; ring
  simp_rw [he]
  rw [← show ((c^m / (m.factorial:ℂ))) *
          (∑ x ∈ P, ∑ y ∈ P, b x * t x ^ m * (d y * u y ^ m) * g x y) =
          ∑ x ∈ P, ∑ y ∈ P,
            (c^m / (m.factorial:ℂ)) * ((b x * t x ^ m) * (d y * u y ^ m) * g x y) by
          simp only [mul_sum],norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hg _ _ (hb.times ht m) (hd.times hu m)) (by positivity)

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def unit : ℂ := -(2*Real.pi*Complex.I)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tone (r : ℝ) := Complex.exp (unit*r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem norm_tone (r : ℝ) : ‖tone r‖ = 1 := by
  unfold tone unit
  rw [show -(2*(Real.pi:ℂ)*Complex.I)*r = ((-2*Real.pi*r:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem tone_zero : tone 0 = 1 := by simp [tone]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_add (r s : ℝ) : tone (r+s) = tone r * tone s := by
  simp [tone,mul_add,Complex.exp_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_neg (r : ℝ) : tone (-r) = conj (tone r) := by
  unfold tone unit
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_sub (r s : ℝ) : tone (r-s) = tone r * conj (tone s) := by
  rw [sub_eq_add_neg,tone_add,tone_neg]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_nat (k : ℕ) (r : ℝ) : tone (k*r) = tone r ^ k := by
  simp only [tone,Complex.ofReal_mul,Complex.ofReal_natCast,← Complex.exp_nat_mul]
  congr 1; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tone_one (r : ℝ) : tone r = 1 ↔ ∃ m : ℤ, r = m := by
  unfold tone unit
  rw [Complex.exp_eq_one_iff]
  have hp : (2:ℂ) * Real.pi * Complex.I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨m,he⟩
    refine ⟨-m,Complex.ofReal_injective ?_⟩
    apply mul_right_cancel₀ hp
    push_cast
    linear_combination -he
  · rintro ⟨m,rfl⟩
    exact ⟨-m,by push_cast; ring⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ortho1 {a b : ℕ} (ha : a < k) (hb : b < k) :
    ∑ i ∈ range k, tone (i*((a:ℝ)-b)/k) = if a = b then (k:ℂ) else 0 := by
  by_cases h : a = b
  · simp [h]
  let r := ((a:ℝ)-b)/k
  have hk : 0 < (k:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt ha
  have ht : tone r ≠ 1 := by
    intro he
    obtain ⟨m,hm⟩ := (tone_one _).mp he
    have hm₁ : -1 < (m:ℝ) := by
      rw [← hm]
      exact (lt_div_iff₀ hk).mpr (by linarith [show (0:ℝ) ≤ a by positivity,show (b:ℝ) < k by exact_mod_cast hb])
    have hm₂ : (m:ℝ) < 1 := by
      rw [← hm]
      exact (div_lt_iff₀ hk).mpr (by linarith [show (0:ℝ) ≤ b by positivity,show (a:ℝ) < k by exact_mod_cast ha])
    have hm' : m = 0 := by
      have : -1 < m := by exact_mod_cast hm₁
      have : m < 1 := by exact_mod_cast hm₂
      omega
    rw [hm',Int.cast_zero] at hm
    have he' := (div_eq_zero_iff.mp hm).resolve_right hk.ne'
    exact h (Nat.cast_injective (sub_eq_zero.mp he'))
  have hpow : tone r^k = 1 := by
    rw [← tone_nat,tone_one]
    exact ⟨(a:ℤ)-b,by unfold r; push_cast; field_simp⟩
  have he (i : ℕ) : tone (i*((a:ℝ)-b)/k) = tone r ^ i := by
    rw [← tone_nat,mul_div_assoc]
  simp_rw [he]
  rw [geom_sum_eq ht,hpow,if_neg h]
  simp

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

variable {α β : Type*} {A : Finset α} {T : Finset β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem norm_sum_sq (A : Finset α) (f : α → ℂ) :
    ((‖∑ x ∈ A, f x‖^2:ℝ):ℂ) = ∑ x ∈ A, ∑ y ∈ A, f x * conj (f y) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul_sum]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gram_sum (A : Finset α) (T : Finset β) (f : β → α → ℂ) (d : α → ℂ) :
    ((∑ i ∈ T, ‖∑ x ∈ A, d x * f i x‖^2:ℝ):ℂ) =
      ∑ x ∈ A, ∑ y ∈ A, d x * conj (d y) * (∑ i ∈ T, f i x * conj (f i y)) := by
  rw [Complex.ofReal_sum]
  simp_rw [norm_sum_sq]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  exact sum_congr rfl fun y hy => by
    rw [mul_sum]
    exact sum_congr rfl fun i hi => by rw [map_mul]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Addr := ℕ × ℕ
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def table (k : ℕ) := range k ×ˢ range k
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def key (k : ℕ) (i a : Addr) :=
  tone (i.1*(a.1:ℝ)/k + i.2*(a.2:ℝ)/k)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ortho2 {a b : Addr} (ha : a ∈ table k) (hb : b ∈ table k) :
    ∑ i ∈ table k, key k i a * conj (key k i b) = if a = b then (k:ℂ)^2 else 0 := by
  have h (i : Addr) : key k i a * conj (key k i b) =
      tone (i.1*((a.1:ℝ)-b.1)/k) * tone (i.2*((a.2:ℝ)-b.2)/k) := by
    rw [key,key,← tone_sub,← tone_add]
    congr 1; ring
  simp only [table,mem_product,mem_range] at ha hb
  simp_rw [h]
  rw [table,sum_product]
  change (∑ i ∈ range k, ∑ j ∈ range k,
    tone (i*((a.1:ℝ)-b.1)/k)*tone (j*((a.2:ℝ)-b.2)/k)) = _
  rw [← sum_mul_sum,ortho1 ha.1 hb.1,ortho1 ha.2 hb.2]
  simp only [Prod.ext_iff,sq]
  split_ifs <;> simp_all

variable {l : ℂ → Addr}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def Load (P : Finset ℂ) (l : ℂ → Addr) (H : ℝ) :=
  ∀ u, ((P.filter fun x => l x = u).card:ℝ) ≤ H

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem square_load (hl : ∀ x ∈ P, l x ∈ table k) (hp : Load P l H)
    {d : ℂ → ℂ} (hd : Small P d) :
    ∑ i ∈ table k, ‖∑ x ∈ P, d x * key k i (l x)‖^2 ≤ (P.card:ℝ)*H*k^2 := by
  have he := gram_sum P (table k) (fun i x => key k i (l x)) d
  have hm : 0 ≤ ∑ i ∈ table k, ‖∑ x ∈ P, d x * key k i (l x)‖^2 := by positivity
  rw [← abs_of_nonneg hm,← Real.norm_eq_abs,← Complex.norm_real,he]
  rw [mul_assoc (P.card:ℝ)]
  apply (norm_sum_le ..).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  apply (norm_sum_le ..).trans
  have hf : (∑ y ∈ P, if l y = l x then (k:ℝ)^2 else 0) ≤ H*k^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hp _) (by positivity)
  refine le_trans (sum_le_sum fun y hy => ?_) hf
  rw [ortho2 (hl _ hx) (hl _ hy)]
  by_cases h : l y = l x
  · rw [if_pos h.symm,if_pos h,norm_mul,norm_mul,norm_pow,Complex.norm_natCast,
      Complex.norm_conj]
    exact mul_le_of_le_one_left (by positivity)
      (mul_le_one₀ (hd x hx) (norm_nonneg _) (hd y hy))
  simp [h,Ne.symm h]

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

variable {l : ℂ → Addr}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem table_form (hl : ∀ x ∈ P, l x ∈ table k) (hp : Load P l H) (hH : 0 ≤ H) :
    Form P (fun x y => key k (l x) (l y)) ((P.card:ℝ)*H*k) := by
  intro b d hb hd
  let f (i : Addr) := ∑ y ∈ P, d y * key k i (l y)
  have hf : ∑ x ∈ P, ‖f (l x)‖^2 ≤ H*((P.card:ℝ)*H*k^2) := by
    rw [← sum_fiberwise_of_maps_to hl]
    apply le_trans _ (mul_le_mul_of_nonneg_left (square_load hl hp hd) hH)
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    calc
      _ = ∑ _x ∈ P.filter (fun x => l x = i), ‖f i‖^2 := sum_congr rfl fun x hx =>
        by rw [(mem_filter.mp hx).2]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hp _) (sq_nonneg _)
  refine le_trans (b:=∑ x ∈ P, ‖f (l x)‖) ((norm_sum_le ..).trans (sum_le_sum ?_)) ?_
  · intro x hx
    simp_rw [mul_assoc]
    rw [← mul_sum,norm_mul]
    exact mul_le_of_le_one_left (by positivity) (hb x hx)
  apply le_of_sq_le_sq _ (by positivity)
  apply sq_sum_le_card_mul_sum_sq.trans
  apply (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)).trans_eq
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coord (r : ℝ) := (r+1)/4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def addr (k : ℕ) (x : ℂ) : Addr :=
  (⌊k*coord x.re⌋₊,⌊k*coord x.im⌋₊)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coord_bound {r : ℝ} (hr : |r| ≤ 1) : 0 ≤ coord r ∧ coord r ≤ 1/2 := by
  unfold coord
  rw [abs_le] at hr
  constructor <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem addr_mem (hk : 0 < k) (hx : ‖x‖ ≤ 1) : addr k x ∈ table k := by
  have ok (r : ℝ) (hr : |r| ≤ 1) : ⌊k*coord r⌋₊ < k := by
    obtain ⟨h,h'⟩ := coord_bound hr
    have hp : 0 < (k:ℝ) := by positivity
    apply (Nat.floor_lt (by positivity)).mpr
    nlinarith
  exact mem_product.mpr ⟨mem_range.mpr (ok _ ((Complex.abs_re_le_norm _).trans hx)),
    mem_range.mpr (ok _ ((Complex.abs_im_le_norm _).trans hx))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem addr_close (hk : 0 < k) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (he : addr k x = addr k y) : ‖x-y‖ ≤ 8/k := by
  have hp : 0 < (k:ℝ) := by positivity
  have hh {r t : ℝ} (hr : |r| ≤ 1) (ht : |t| ≤ 1)
      (e : ⌊k*coord r⌋₊ = ⌊k*coord t⌋₊) : |r-t| ≤ 4/k := by
    have h₁ := Nat.floor_le (mul_nonneg hp.le (coord_bound hr).1)
    have h₂ := Nat.floor_le (mul_nonneg hp.le (coord_bound ht).1)
    have h₃ := Nat.lt_floor_add_one (k*coord r)
    have h₄ := Nat.lt_floor_add_one (k*coord t)
    rw [e] at h₁ h₃
    rw [abs_le,← neg_div]
    unfold coord at *
    exact ⟨(div_le_iff₀ hp).mpr (by linarith),(le_div_iff₀ hp).mpr (by linarith)⟩
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im]
  have hr := hh ((Complex.abs_re_le_norm _).trans hx) ((Complex.abs_re_le_norm _).trans hy)
    (congrArg Prod.fst he)
  have hi := hh ((Complex.abs_im_le_norm _).trans hx) ((Complex.abs_im_le_norm _).trans hy)
    (congrArg Prod.snd he)
  exact (add_le_add hr hi).trans_eq (by ring)

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Form.restore {q : ℂ → ℝ} {h : ℂ → ℂ → ℝ} (hk : 0 < k)
    (hq : ∀ x ∈ P, 0 ≤ q x ∧ q x ≤ 1/2)
    (hg : Form P (fun x y => tone (h x y + (⌊k*q x⌋₊:ℝ)*⌊k*q y⌋₊/k)) B) :
    Form P (fun x y => tone (h x y + k*q x*q y)) (exp ‖unit‖ * (exp ‖unit‖ * B)) := by
  have hp : 0 < (k:ℝ) := by positivity
  let l (x : ℂ) : ℝ := ⌊k*q x⌋₊
  let r (x : ℂ) := k*q x - l x
  have hq' : Small P (fun x => (q x:ℂ)) := by
    intro x hx
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hq x hx).1]
    exact (hq x hx).2.trans (by norm_num)
  have hl : Small P (fun x => ((l x/k:ℝ):ℂ)) := by
    intro x hx
    obtain ⟨h,h'⟩ := hq x hx
    have hj : l x ≤ k*q x := Nat.floor_le (by positivity)
    have h₀ : 0 ≤ l x := Nat.cast_nonneg _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hp]
    nlinarith
  have hr : Small P (fun x => (r x:ℂ)) := by
    intro x hx
    have ht : l x ≤ k*q x := Nat.floor_le (mul_nonneg hp.le (hq _ hx).1)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht)]
    unfold l
    linarith [Nat.lt_floor_add_one (k*q x)]
  have he := (hg.damp unit hr hq').damp unit hl hr
  convert he using 1
  funext x y
  change tone (h x y + k*q x*q y) = tone (h x y + l x*l y/k) *
      Complex.exp (unit*(r x)*q y) * Complex.exp (unit*((l x/k:ℝ):ℂ)*r y)
  unfold tone
  rw [← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold r
  push_cast
  have h' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def dot2 (x y : ℂ) := coord x.re*coord y.re + coord x.im*coord y.im
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cost := (exp ‖unit‖)^4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cost_pos : 0 < cost := pow_pos (exp_pos _) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dot_form (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hl : Load P (addr k) H)
    (hH : 0 ≤ H) :
    Form P (fun x y => tone (k * dot2 x y)) (cost*P.card*H*k) := by
  have ht := table_form (fun x hx => addr_mem hk (hp x hx)) hl hH
  have hq (x) (hx : x ∈ P) := coord_bound ((Complex.abs_im_le_norm _).trans (hp x hx))
  have hr (x) (hx : x ∈ P) := coord_bound ((Complex.abs_re_le_norm _).trans (hp x hx))
  have h₁ := Form.restore (h:=fun x y => (⌊k*coord x.re⌋₊:ℝ)*⌊k*coord y.re⌋₊/k)
    hk hq ht
  have h₂ := Form.restore (h:=fun x y => k*coord x.im*coord y.im) hk hr
    (B:=exp ‖unit‖*(exp ‖unit‖*((P.card:ℝ)*H*k))) (by
      convert h₁ using 1
      funext x y
      rw [add_comm])
  convert h₂ using 1
  · funext x y
    unfold dot2
    congr 1; ring
  · unfold cost; ring

end Beat

end Erdos89.Spatial

end
end


/- CloseLengths -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def radius (p : ℂ × ℂ) := -(‖p.1-p.2‖^2)/32
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def chirp (k : ℕ) (x : ℂ) := tone (-(k:ℝ)*dot2 x x/2)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def pulse (P : Finset ℂ) (k : ℕ) := ∑ p ∈ P ×ˢ P, tone (k*radius p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem polar (k : ℕ) (x y : ℂ) :
    tone (k*radius (x,y)) = chirp k x * chirp k y * tone (k*dot2 x y) := by
  rw [chirp,chirp,← tone_add,← tone_add]
  congr 1
  simp only [radius,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    dot2,coord]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem addr_load (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hb : ∀ x : ℂ, ((disk P x (8/k)).card:ℝ) ≤ H) (hH : 0 ≤ H) :
    Load P (addr k) H := by
  intro u
  obtain he|⟨y,hy⟩ := (P.filter fun x => addr k x = u).eq_empty_or_nonempty
  · simpa [he] using hH
  obtain ⟨hy',rfl⟩ := mem_filter.mp hy
  apply le_trans _ (hb y)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,addr_close hk (hp _ hx) (hp _ hy') he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pulse_bound (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hb : ∀ x : ℂ, ((disk P x (8/k)).card:ℝ) ≤ H) (hH : 0 ≤ H) :
    ‖pulse P k‖ ≤ cost*P.card*H*k := by
  have hc : Small P (chirp k) := fun x _ => (norm_tone _).le
  unfold pulse
  rw [sum_product]
  simp_rw [polar]
  exact dot_form hk hp (addr_load hk hp hb hH) hH _ _ hc hc

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pulse_spread (hk : 0 < k) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 0 ≤ F) (hZ : 0 < Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75) :
    ‖pulse P k‖ ≤ 64*cost*n^2*F*k*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹) := by
  let t := max (Z^100)⁻¹ (k:ℝ)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hb (x : ℂ) : ((disk P x (8/k)).card:ℝ) ≤ n*F*(8*t)^(1.75:ℝ) := by
    apply le_trans _ (h x (8*t) (by linarith [show (Z^100)⁻¹ ≤ t from le_max_left ..]))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y hy
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h₀,h₁.trans (by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num))⟩
  have h₁ : t^(1.75:ℝ) ≤ (Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹ := by
    rcases le_total (Z^100)⁻¹ (k:ℝ)⁻¹ with hle|hle
    · rw [show t = _ from max_eq_right hle,Real.inv_rpow (by positivity)]
      exact le_add_of_nonneg_left (by positivity)
    rw [show t = _ from max_eq_left hle,Real.inv_rpow (by positivity),
      ← Real.rpow_natCast_mul hZ.le,show (↑(100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,
      Real.rpow_natCast]
    exact le_add_of_nonneg_right (by positivity)
  have h₂ : (8:ℝ)^(1.75:ℝ) ≤ 64 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
      (by norm_num)
  have hc := cost_pos
  apply (pulse_bound hk hp hb (by positivity)).trans
  rw [mul_rpow (by norm_num) ht.le]
  calc
    _ ≤ cost*n*(n*F*(64*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹)))*k := by gcongr
    _ = _ := by ring

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def coef := 2*(64*cost)^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def total := ∑' j : ℕ, ((j:ℝ)^(1.5:ℝ))⁻¹
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def score := 1 + coef*(1+total)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem coef_nonneg : 0 ≤ coef := by unfold coef; positivity
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem total_nonneg : 0 ≤ total := tsum_nonneg (fun _ => by positivity)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem score_pos : 1 ≤ score := by
  have := coef_nonneg
  have := total_nonneg
  unfold score
  exact le_add_of_nonneg_right (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem power_balance (hk : 0 < k) (hZ : 1 ≤ Z) (hk' : (k:ℝ) ≤ Z^115) :
    ((k:ℝ)*((Z^175)⁻¹+((k:ℝ)^(1.75:ℝ))⁻¹))^2 ≤
      2*((Z^115)⁻¹ + ((k:ℝ)^(1.5:ℝ))⁻¹) := by
  have h0 : 0 < Z := by linarith
  have h₁ : ((k:ℝ)*(Z^175)⁻¹)^2 ≤ (Z^115)⁻¹ := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ (Z^175)⁻¹)) 2)
    rw [← div_eq_mul_inv]
    field_simp
    exact one_le_pow₀ hZ
  have h₂ : ((k:ℝ)*((k:ℝ)^(1.75:ℝ))⁻¹)^2 = ((k:ℝ)^(1.5:ℝ))⁻¹ := by
    have hp : 0 < (k:ℝ) := by positivity
    rw [mul_pow,inv_pow,← rpow_mul_natCast hp.le]
    have he : (1.75:ℝ) * (↑(2:ℕ):ℝ) = ↑(2:ℕ)+(1.5:ℝ) := by norm_num
    rw [he,rpow_add hp,rpow_natCast]
    field_simp
  rw [mul_add,← h₂]
  nlinarith [sq_nonneg ((k:ℝ)*(Z^175)⁻¹ - (k:ℝ)*((k:ℝ)^(1.75:ℝ))⁻¹)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pulse_sq (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (hk : (k:ℝ) ≤ Z^115) :
    ‖pulse P k‖^2 ≤ (n:ℝ)^4*F^2*((if k = 0 then 1 else 0) +
      coef*((Z^115)⁻¹+((k:ℝ)^(1.5:ℝ))⁻¹)) := by
  have hc := coef_nonneg
  have h0 := one_pos.trans_le hZ
  have hf := one_pos.trans_le hF
  rcases eq_zero_or_pos k with rfl|hk'
  · simp only [if_true,pulse,Nat.cast_zero,zero_mul,tone_zero,sum_const,card_product,
      nsmul_eq_mul,mul_one,Complex.norm_natCast]
    apply le_trans _ (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (by positivity)))
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hF))
    push_cast
    rw [← sq,← pow_mul]; gcongr
  rw [if_neg hk'.ne',zero_add]
  apply (pow_le_pow_left₀ (norm_nonneg _) (pulse_spread hk' hp hn hf.le h0 h) 2).trans
  rw [mul_assoc _ (k:ℝ),mul_pow]
  apply (mul_le_mul_of_nonneg_left (power_balance hk' hZ hk) (sq_nonneg _)).trans_eq
  unfold coef
  ring

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pulse_sum (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q : ℕ} (hQ : (Q:ℝ) ≤ Z^115) :
    ∑ k ∈ range Q, ‖pulse P k‖^2 ≤ (n:ℝ)^4*F^2*score := by
  apply (sum_le_sum fun k hk => pulse_sq (k:=k) hp hn hF hZ h
    ((Nat.cast_le.mpr (mem_range.mp hk).le).trans hQ)).trans
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,score]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · simp [sum_ite_eq']; split <;> norm_num
  apply mul_le_mul_of_nonneg_left _ coef_nonneg
  apply add_le_add
  · have h0 := one_pos.trans_le hZ
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    simpa using hQ
  · have hs := Real.summable_nat_rpow_inv.mpr (by norm_num : (1:ℝ) < 1.5)
    exact hs.sum_le_tsum _ (fun i _ => by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem gram_swap {α β : Type*} (A : Finset α) (T : Finset β) (f : α → β → ℂ) :
    ∑ p ∈ A ×ˢ A, ‖∑ i ∈ T, f p.1 i * conj (f p.2 i)‖^2 =
    ∑ j ∈ T ×ˢ T, ‖∑ x ∈ A, f x j.1 * conj (f x j.2)‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,norm_sum_sq,← sum_product']
  rw [sum_product_right]
  conv_rhs => rw [sum_product]
  refine sum_congr rfl fun i hi => sum_congr rfl fun x hx => ?_
  simp only [map_mul,starRingEnd_self_apply]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two_lag {Q i : ℕ} (hi : i ∈ range Q) (g : ℕ → ℝ) (hg : ∀ j, 0 ≤ g j) :
    ∑ j ∈ range Q, g (max (i-j) (j-i)) ≤ 2 * ∑ s ∈ range Q, g s := by
  let d (j : ℕ) := max (i-j) (j-i)
  have hd : ∀ j ∈ range Q, d j ∈ range Q := by
    intro j hj
    simp only [mem_range] at hi hj ⊢
    unfold d; omega
  rw [← sum_fiberwise_of_maps_to hd,mul_sum]
  refine sum_le_sum fun s hs => ?_
  have hc : ((range Q).filter fun j => d j = s).card ≤ 2 := by
    have ht : ((range Q).filter fun j => d j = s) ⊆ {i+s,i-s} := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      simp only [mem_insert,mem_singleton]
      unfold d at hh; omega
    exact (card_le_card ht).trans ((card_insert_le ..).trans (by simp))
  apply le_trans (b:=∑ _j ∈ (range Q).filter (fun j => d j = s), g s)
  · exact le_of_eq (sum_congr rfl fun j hj => congrArg g (mem_filter.mp hj).2)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hg s)

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem diff_size (P : Finset ℂ) (i j : ℕ) :
    ‖∑ x ∈ P ×ˢ P, tone (i*radius x) * conj (tone (j*radius x))‖ =
      ‖pulse P (max (i-j) (j-i))‖ := by
  simp_rw [← tone_sub,← sub_mul]
  rcases le_total j i with h|h
  · rw [max_eq_left (by omega)]
    simp [pulse,Nat.cast_sub h]
  rw [max_eq_right (by omega)]
  conv_rhs => rw [← Complex.norm_conj,pulse,map_sum]
  simp_rw [Nat.cast_sub h,← tone_neg,← neg_mul,neg_sub]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def window (Q : ℕ) (p q : Segment) :=
  ‖∑ i ∈ range Q, tone (i*(radius p - radius q))‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_sum (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q : ℕ} (hQ : (Q:ℝ) ≤ Z^115) :
    ∑ p ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), window Q p.1 p.2 ≤
      Q*(2*((n:ℝ)^4*F^2*score)) := by
  unfold window
  simp_rw [mul_sub,tone_sub]
  rw [gram_swap (P ×ˢ P) (range Q) (fun x i => tone (i*radius x)),sum_product]
  simp_rw [diff_size]
  conv_rhs => rw [← card_range Q,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun i hi => (two_lag hi (fun j => ‖pulse P j‖^2)
    (fun _ => by positivity)).trans (mul_le_mul_of_nonneg_left (pulse_sum hp hn hF hZ h hQ)
      (by norm_num))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_lb {Q : ℕ} {p q : Segment} (he : Q*|radius p-radius q| ≤ 1/32) :
    (Q:ℝ)^2/4 ≤ window Q p q := by
  have hunit : ‖unit‖ ≤ 8 := by
    simp [unit,abs_of_pos pi_pos]
    linarith [Real.pi_lt_four]
  have hm (i : ℕ) (hi : i ∈ range Q) :
      (1:ℝ)/2 ≤ (tone (i*(radius p - radius q))).re := by
    let z := unit*((i*(radius p - radius q):ℝ):ℂ)
    have hb : ‖z‖ ≤ 1/4 := by
      have hle : (i:ℝ) ≤ Q := by exact_mod_cast (mem_range.mp hi).le
      rw [show z = _ from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        Nat.abs_cast]
      have ht := (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans he
      exact (mul_le_mul hunit ht (by positivity) (by norm_num)).trans (by norm_num)
    change (1:ℝ)/2 ≤ (Complex.exp z).re
    have hh := (Complex.abs_re_le_norm _).trans
      (Complex.norm_exp_sub_one_le (show ‖z‖ ≤ 1 by linarith))
    rw [Complex.sub_re,Complex.one_re,abs_le] at hh
    linarith
  have hs := (sum_le_sum hm).trans (le_of_eq (Complex.re_sum ..).symm)
  rw [sum_const,nsmul_eq_mul,card_range] at hs
  have ht := hs.trans (Complex.re_le_norm _)
  rw [window,show (Q:ℝ)^2/4 = (Q*(1/2:ℝ))^2 by ring]
  exact pow_le_pow_left₀ (by positivity) ht _

end Beat

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

namespace Beat
variable {k j : ℕ} {c : ℂ} {B : ℝ} {g : ℂ → ℂ → ℂ}
variable {Z : ℝ}

variable {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem window_count (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {Q : ℕ} (hq : 0 < Q) (hQ : (Q:ℝ) ≤ Z^115)
    (hA : A ⊆ (P ×ˢ P) ×ˢ (P ×ˢ P)) (he : ∀ z ∈ A,
      Q*|lengthOf z.1 ^2 - lengthOf z.2 ^2| ≤ 1) :
    (A.card:ℝ)*Q ≤ 8*((n:ℝ)^4*F^2*score) := by
  have hb (z : Comparison) (hz : z ∈ A) : (Q:ℝ)^2/4 ≤ window Q z.1 z.2 := by
    apply window_lb
    rw [radius,radius,← sub_div,neg_sub_neg,abs_div,abs_sub_comm,abs_of_pos (by norm_num :
      (0:ℝ) < 32),← mul_div_assoc]
    have hh := he z hz
    simp only [lengthOf,dist_eq_norm] at hh
    exact div_le_div_of_nonneg_right hh (by norm_num)
  have ht := (sum_le_sum hb).trans ((sum_le_sum_of_subset_of_nonneg hA
    (fun _ _ _ => sq_nonneg _)).trans (window_sum hp hn hF hZ h hQ))
  rw [sum_const,nsmul_eq_mul] at ht
  apply le_of_mul_le_mul_left _ (show 0 < (Q:ℝ) by positivity)
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem proximity (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hF : 1 ≤ F) (hZ : 1 ≤ Z) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {t : ℝ} (ht : (Z^115)⁻¹ ≤ t)
    (hA : A ⊆ (P ×ˢ P) ×ˢ (P ×ˢ P))
    (he : ∀ z ∈ A, |lengthOf z.1 ^2 - lengthOf z.2 ^2| ≤ t) :
    (A.card:ℝ) ≤ 16*score*(n:ℝ)^4*F^2*t := by
  have h0 := one_pos.trans_le hZ
  have ht' := lt_of_lt_of_le (by positivity) ht
  rcases le_total 2 t⁻¹ with hq | hq
  · have hh : (⌊t⁻¹⌋₊:ℝ) ≤ t⁻¹ := Nat.floor_le (by positivity)
    have hb := floor_twice hq
    have hq' : 0 < ⌊t⁻¹⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hw := window_count hp hn hF hZ h hq' (hh.trans ((inv_le_iff_one_le_mul₀ ht').mpr
      ((inv_le_iff_one_le_mul₀ (by positivity)).mp ht |>.trans_eq (mul_comm _ _)))) hA
      (fun z hz => (mul_le_mul hh (he z hz) (abs_nonneg _) (by positivity)).trans_eq
        (inv_mul_cancel₀ ht'.ne'))
    rw [← div_le_iff₀ ht',div_eq_mul_inv]
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) A.card)]
  have ht₂ := (inv_le_iff_one_le_mul₀ ht').mp hq
  have ha : (A.card:ℝ) ≤ (n:ℝ)^4 := by
    have h' := card_le_card hA
    simp only [card_product] at h'
    apply le_trans (Nat.cast_le.mpr h')
    push_cast
    rw [← sq,← sq,← pow_mul]
    gcongr
  have hs := score_pos
  have h₁ : 1 ≤ score * F^2 := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hF)
  apply ha.trans
  rw [show 16*score*(n:ℝ)^4*F^2*t = (n:ℝ)^4*(score*F^2*(16*t)) by ring]
  exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h₁ (by linarith))

end Beat

end Erdos89.Spatial

end
end


/- MotionMean -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

section Image
variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {T : Finset α} {f : α → β} {b c : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem occupancy (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (h : ∀ x ∈ T, ((T.filter fun y => f y = f x).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c := by
  have he := card_eq_sum_card_fiberwise (s:=T) (t:=T.image f) (f:=f)
    (fun x hx => mem_image_of_mem _ hx)
  rw [he,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hf hc)
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun y hy => by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem two_images (f : α → β) (g : α → γ)
    (hf : ((T.image f).card:ℝ) ≤ b) (hc : 0 ≤ c)
    (hin : Set.InjOn (fun x => (f x,g x)) T)
    (h : ∀ S ⊆ T, (∀ x ∈ S, ∀ y ∈ S, f x = f y) → ((S.image g).card:ℝ) ≤ c) :
    (T.card:ℝ) ≤ b*c := by
  refine occupancy hf hc fun x hx => ?_
  let S := T.filter fun y => f y = f x
  have hh : ∀ a ∈ S, ∀ b ∈ S, f a = f b :=
    fun a ha b hb => (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  have hS : S ⊆ T := filter_subset ..
  have hg : Set.InjOn g S := fun a ha b hb e =>
    hin (hS ha) (hS hb) (Prod.ext (hh a ha b hb) e)
  exact (Nat.cast_le.mpr (card_image_iff.mpr hg).symm.le).trans (h S hS hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem index_card {S : Finset ℤ} (hb : 0 ≤ b)
    (h : ∀ x ∈ S, ∀ y ∈ S, |((x-y:ℤ):ℝ)| ≤ b) : (S.card:ℝ) ≤ 2*b+1 := by
  obtain he|⟨y,hy⟩ := S.eq_empty_or_nonempty
  · simp only [he,card_empty,Nat.cast_zero]; positivity
  have hh : S ⊆ Icc (y-⌊b⌋) (y+⌊b⌋) := by
    intro x hx
    have ht : |x-y| ≤ ⌊b⌋ := Int.le_floor.mpr (by rw [Int.cast_abs]; exact h x hx y hy)
    rw [abs_le] at ht
    exact mem_Icc.mpr (by omega)
  have h₀ := Int.floor_nonneg.mpr hb
  have hl : (S.card:ℤ) ≤ 2*⌊b⌋+1 := by
    have := card_le_card hh
    rw [Int.card_Icc] at this
    omega
  have hc' : (S.card:ℝ) ≤ 2*(⌊b⌋:ℝ)+1 := by exact_mod_cast hl
  linarith [Int.floor_le b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cells_few (f : α → ℂ) {m : ℕ} (hu : 0 < u)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ m*u) :
    ((T.image fun x => label u (f x)).card:ℝ) ≤ (2*((m:ℝ)+1)+1)^2 := by
  suffices hh : ((T.image fun x => label u (f x)).card:ℝ) ≤ gridCount Bool (m+1) by
    simpa [gridCount] using hh
  apply grid_card
  intro a ha b hb i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  apply (Axes.plane.gap ..).trans
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hu,Nat.cast_succ]
  gcongr
  rw [inv_mul_le_iff₀ hu,mul_comm]
  exact h x hx y hy

end Image

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
abbrev Arc := ℤ × (Bool × Bool)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def arcIdx (v : ℝ) (x : ℂ) := ⌊(|x.re|-|x.im|)/v⌋
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def arc (v : ℝ) (x : ℂ) : Arc :=
  (arcIdx v x,decide (0 ≤ x.re),decide (0 ≤ x.im))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem abs_same {a b : ℝ} (h : decide (0 ≤ a) = decide (0 ≤ b)) :
    |a-b| = |(|a| - |b|)| := by
  have he : 0 ≤ a ↔ 0 ≤ b := by simpa using congrArg (· = true) h
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha,abs_of_nonneg (he.mp ha)]
  rw [abs_of_neg (lt_of_not_ge ha),abs_of_neg (lt_of_not_ge (mt he.mpr ha)),
    neg_sub_neg,abs_sub_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem arc_diam (hv : 0 < v) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : arc v x = arc v y) : ‖x-y‖ ≤ v := by
  have hi : arcIdx v x = arcIdx v y := congrArg Prod.fst he
  have hs := Int.lt_floor_add_one ((|x.re|-|x.im|)/v)
  have ht := Int.floor_le ((|x.re|-|x.im|)/v)
  unfold arcIdx at hi
  rw [hi] at hs ht
  have h : |(|x.re|-|x.im|)-(|y.re|-|y.im|)| ≤ v := by
    rw [abs_le]
    have hh := Int.lt_floor_add_one ((|y.re|-|y.im|)/v)
    have hu := Int.floor_le ((|y.re|-|y.im|)/v)
    constructor <;> linarith [(div_lt_iff₀ hv).mp hs,(le_div_iff₀ hv).mp ht,
      (div_lt_iff₀ hv).mp hh,(le_div_iff₀ hv).mp hu]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,abs_same (congrArg (fun a : Arc => a.2.1) he),
    abs_same (congrArg (fun a : Arc => a.2.2) he)]
  have hs' (z : ℂ) (hz : ‖z‖ = 1) : |z.re|^2 + |z.im|^2 = 1 := by
    rw [sq_abs,sq_abs,sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz,one_pow]
  rw [abs_le] at h
  rcases le_total |x.re| |y.re| with hle | hle
  · have h' : |y.im| ≤ |x.im| :=
      le_of_sq_le_sq (by linarith [hs' x hx,hs' y hy,pow_le_pow_left₀ (abs_nonneg _) hle 2])
        (abs_nonneg _)
    rw [abs_of_nonpos (sub_nonpos.mpr hle),abs_of_nonneg (sub_nonneg.mpr h')]
    linarith
  have h' : |x.im| ≤ |y.im| :=
    le_of_sq_le_sq (by linarith [hs' x hx,hs' y hy,pow_le_pow_left₀ (abs_nonneg _) hle 2])
      (abs_nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hle),abs_of_nonpos (sub_nonpos.mpr h')]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem arc_gap (hv : 0 < v) (h : ‖x-y‖ ≤ r*v) :
    |((arcIdx v x - arcIdx v y:ℤ):ℝ)| ≤ 2*r+1 := by
  have hr := (abs_sub_abs_le_abs_sub x.re y.re).trans
    ((Complex.sub_re x y ▸ Complex.abs_re_le_norm (x-y)).trans h)
  have hi := (abs_sub_abs_le_abs_sub x.im y.im).trans
    ((Complex.sub_im x y ▸ Complex.abs_im_le_norm (x-y)).trans h)
  have hr' := (abs_sub_abs_le_abs_sub y.re x.re).trans
    ((Complex.sub_re y x ▸ Complex.abs_re_le_norm (y-x)).trans ((norm_sub_rev y x).le.trans h))
  have hi' := (abs_sub_abs_le_abs_sub y.im x.im).trans
    ((Complex.sub_im y x ▸ Complex.abs_im_le_norm (y-x)).trans ((norm_sub_rev y x).le.trans h))
  let f (z : ℂ) := (|z.re|-|z.im|)/v
  have hh : |f x - f y| ≤ 2*r := by
    unfold f
    rw [← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,abs_le]
    constructor <;> linarith
  change |((⌊f x⌋ - ⌊f y⌋:ℤ):ℝ)| ≤ _
  rw [Int.cast_sub,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith [Int.floor_le (f x),Int.lt_floor_add_one (f x),
    Int.floor_le (f y),Int.lt_floor_add_one (f y)]

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem arc_size {α : Type*} {T : Finset α} (f : α → ℂ)
    (hv : 0 < v) (hr : 0 ≤ r)
    (h : ∀ x ∈ T, ∀ y ∈ T, ‖f x - f y‖ ≤ r*v) :
    ((T.image fun x => arc v (f x)).card:ℝ) ≤ 16*r+12 := by
  have he : T.image (fun x => arc v (f x)) ⊆
      (T.image (fun x => arcIdx v (f x))) ×ˢ (univ : Finset (Bool × Bool)) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_image_of_mem (fun x => arcIdx v (f x)) hx,mem_univ _⟩
  have ht : ((T.image (fun x => arcIdx v (f x))).card:ℝ) ≤ 2*(2*r+1)+1 := by
    apply index_card (by positivity)
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact arc_gap hv (h x hx y hy)
  apply (Nat.cast_le.mpr (card_le_card he)).trans
  rw [card_product,Nat.cast_mul,card_univ]
  norm_num
  linarith

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def tag (v : ℝ) (g : Motion) := (arc v g.u,label v g.v)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fuzzy (i : Bool) (v : ℝ) (g : Motion) (x y : ℂ) := ‖send i g x - y‖ ≤ 8*v
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def reach (i : Bool) (P : Finset ℂ) (v : ℝ) (g : Motion) :=
  (P ×ˢ P).filter fun a => fuzzy i v g a.1 a.2

structure Separated (v : ℝ) (G : Finset Motion) : Prop where
  pos : 0 < v
  unit : ∀ g ∈ G, ‖g.u‖ = 1
  sep : Set.InjOn (tag v) G

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separated.mono {T : Finset Motion} (hG : Separated v G) (ht : T ⊆ G) :
    Separated v T := ⟨hG.pos,fun _ hg => hG.unit _ (ht hg),hG.sep.mono ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem send_close (i : Bool) (hx : ‖x‖ ≤ 1) (hu : ‖g.u-h.u‖ ≤ v) :
    ‖send i g x - send i h x‖ ≤ v + ‖g.v-h.v‖ := by
  rw [show send i g x - send i h x = (g.u-h.u)*twist i x+(g.v-h.v) by
      unfold send Motion.act; ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,twist_norm]
  exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hx).trans hu) le_rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tag_near (i : Bool) (hv : 0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (hx : ‖x‖ ≤ 1) (he : tag v g = tag v h) :
    ‖send i g x - send i h x‖ ≤ 3*v := by
  have ha := arc_diam hv hg hh (congrArg Prod.fst he)
  have hb := label_diam hv (congrArg Prod.snd he)
  exact (send_close i hx ha).trans (by linarith)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fuzzy_v (hx : ‖x‖ ≤ 1) (ha : ‖g.u-h.u‖ ≤ v)
    (hg : fuzzy i v g x y) (hh : fuzzy i v h x y) :
    ‖g.v-h.v‖ ≤ 17*v := by
  unfold fuzzy at hg hh
  have hu : ‖(g.u-h.u)*twist i x‖ ≤ v := by
    rw [norm_mul,twist_norm]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans ha
  rw [show g.v-h.v = (send i g x-y)-(send i h x-y)-(g.u-h.u)*twist i x by
    unfold send Motion.act; ring]
  exact (norm_sub_le ..).trans (by linarith [norm_sub_le (send i g x-y) (send i h x-y)])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separated.angles (hG : Separated v G) (hv : v ≤ 1) :
    ((G.image fun g => arc v g.u).card:ℝ) ≤ 44/v := by
  have hp := hG.pos
  apply (arc_size _ hp (by positivity : 0 ≤ 2/v) ?_).trans
  · field_simp; linarith
  intro g hg h hh
  rw [div_mul_cancel₀ _ hp.ne']
  exact (norm_sub_le ..).trans (by rw [hG.unit _ hg,hG.unit _ hh]; norm_num)

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separated.translations (hG : Separated v G) (hx : ‖x‖ ≤ 1)
    (he : ∀ g ∈ G, ∀ h ∈ G, arc v g.u = arc v h.u) (ht : ∀ g ∈ G, fuzzy i v g x y) :
    ((G.image fun g => label v g.v).card:ℝ) ≤ 1369 := by
  apply (cells_few (T:=G) (m:=17) Motion.v hG.pos ?_).trans (by norm_num)
  intro g hg h hh
  norm_num
  exact fuzzy_v hx (arc_diam hG.pos (hG.unit _ hg) (hG.unit _ hh) (he _ hg _ hh))
    (ht _ hg) (ht _ hh)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separated.one (hG : Separated v G) (hv : v ≤ 1) (hx : ‖x‖ ≤ 1)
    (ht : ∀ g ∈ G, fuzzy i v g x y) : (G.card:ℝ) ≤ 61000/v := by
  apply (two_images (T:=G) (fun g : Motion => arc v g.u) (fun g => label v g.v)
    (hG.angles hv) (by norm_num : (0:ℝ) ≤ 1369) hG.sep
    (fun S hS he => (hG.mono hS).translations (i:=i) (y:=y) hx he (fun g hg => ht _ (hS hg)))).trans
  have := hG.pos
  field_simp; norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fits (i : Bool) (v : ℝ) (g : Motion) (z : Comparison) :=
  fuzzy i v g z.1.1 z.2.1 ∧ fuzzy i v g z.1.2 z.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bill (i : Bool) (v : ℝ) (G : Finset Motion) (z : Comparison) : ℝ :=
  (G.filter fun g => fits i v g z).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fit_vec (h : fits i v g z) : ‖g.u * twist i (vec z.1) - vec z.2‖ ≤ 16*v := by
  rw [show g.u * twist i (vec z.1) - vec z.2 =
      (send i g z.1.2-z.2.2)-(send i g z.1.1-z.2.1) by
      unfold send Motion.act vec; rw [twist_sub]; ring]
  exact (norm_sub_le ..).trans ((add_le_add h.2 h.1).trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fit_gap (hg : ‖g.u‖ = 1) (hf : fits i v g z) :
    |lengthOf z.1-lengthOf z.2| ≤ 16*v := by
  have h := (abs_norm_sub_norm_le ..).trans (fit_vec hf)
  rwa [norm_mul,twist_norm,hg,one_mul,norm_vec,norm_vec] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fit_arc (hf : fits i v g z) (hh : fits i v h z) :
    ‖g.u-h.u‖*lengthOf z.1 ≤ 32*v := by
  have he := norm_sub_le_norm_sub_add_norm_sub (g.u*twist i (vec z.1)) (vec z.2)
    (h.u*twist i (vec z.1))
  rw [← sub_mul,norm_mul,twist_norm,norm_vec,norm_sub_rev (vec z.2)] at he
  exact he.trans ((add_le_add (fit_vec hf) (fit_vec hh)).trans_eq (by ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem seg_short (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hz : p ∈ P ×ˢ P) : lengthOf p ≤ 2 := by
  rw [lengthOf,dist_eq_norm]
  exact (norm_sub_le ..).trans (by linarith [hp _ (mem_product.mp hz).1,hp _ (mem_product.mp hz).2])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Separated.two (hG : Separated v G) (hp : ∀ x ∈ P, ‖x‖ ≤ 1)
    (hz : z ∈ (P ×ˢ P) ×ˢ (P ×ˢ P)) (hr : 0 < r) (hd : r ≤ lengthOf z.1) :
    bill i v G z ≤ 800000/r := by
  let T := G.filter fun g => fits i v g z
  have hT := hG.mono (show T ⊆ G from filter_subset ..)
  have hf (g) (hg : g ∈ T) : fits i v g z := (mem_filter.mp hg).2
  have h₁ := (mem_product.mp hz).1
  have ha : ((T.image fun g => arc v g.u).card:ℝ) ≤ 16*(32/r)+12 := by
    apply arc_size _ hG.pos (by positivity)
    intro g hg h hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans (fit_arc (hf _ hg) (hf _ hh))
  apply (two_images (T:=T) (fun g : Motion => arc v g.u) (fun g => label v g.v) ha
    (by norm_num : (0:ℝ) ≤ 1369) hT.sep (fun S hS he => (hT.mono hS).translations (i:=i) (y:=z.2.1)
      (hp z.1.1 (mem_product.mp h₁).1) he (fun g hg => (hf _ (hS hg)).1))).trans
  have h₂ := hd.trans (seg_short hp h₁)
  field_simp
  linarith

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem sq_close {a b : ℝ} (hv : 0 < v) (hr : v ≤ r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |a-b| ≤ 16*v) (ht : a ≤ r*2) :
    |a^2-b^2| ≤ 320*r*v := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg ha hb)]
  have h₁ : a+b ≤ 20*r := by linarith [abs_le.mp hd]
  exact (mul_le_mul h₁ hd (abs_nonneg _) (by linarith)).trans_eq (by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def credit := 5000000000*Beat.score
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem credit_big : 5000000000 ≤ credit := by
  unfold credit
  linarith [Beat.score_pos]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem credit_pos : 0 < credit := lt_of_lt_of_le (by norm_num) credit_big

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem long_fit (hG : Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) (hr : (Z^15)⁻¹ ≤ r) :
    ∑ z ∈ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => r < lengthOf z.1 ∧ lengthOf z.1 ≤ r*2),
      bill i (Z^100)⁻¹ G z ≤ credit*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by
  let T := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => r < lengthOf z.1 ∧ lengthOf z.1 ≤ r*2)
  let S := T.filter fun z => ∃ g ∈ G, fits i (Z^100)⁻¹ g z
  have hS : S ⊆ T := filter_subset ..
  have ha : T ⊆ (P ×ˢ P) ×ˢ (P ×ˢ P) := filter_subset ..
  have hz := one_pos.trans_le hZ
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hv : (Z^100)⁻¹ ≤ r :=
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ (by decide : 15 ≤ 100))).trans hr
  have ht : (Z^115)⁻¹ ≤ 320*r*(Z^100)⁻¹ := by
    rw [show (115:ℕ)=15+100 by decide,pow_add,mul_inv]
    gcongr; linarith
  have he (z) (hz : z ∈ S) : |lengthOf z.1^2-lengthOf z.2^2| ≤ 320*r*(Z^100)⁻¹ := by
    obtain ⟨ht,g,hg,hf⟩ := mem_filter.mp hz
    exact sq_close hG.pos hv dist_nonneg dist_nonneg (fit_gap (hG.unit _ hg) hf)
      (mem_filter.mp ht).2.2
  have hh := Beat.proximity hp hn hF hZ h ht (hS.trans ha) he
  rw [← sum_subset hS (f:=bill i (Z^100)⁻¹ G) (by
    intro z hz hn
    have h₀ : (G.filter fun g => fits i (Z^100)⁻¹ g z) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun g hg => hn (mem_filter.mpr ⟨hz,g,mem_filter.mp hg⟩))
    simp [bill,h₀])]
  apply (sum_le_card_nsmul _ _ (800000/r) (fun z hz =>
    hG.two hp (ha (hS hz)) hr' (mem_filter.mp (hS hz)).2.1.le)).trans
  rw [nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hh (by positivity)).trans
  calc
    _ = 4096000000*Beat.score*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by field_simp; ring
    _ ≤ _ := by have := Beat.score_pos; unfold credit; gcongr; norm_num

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem swap_counts {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → Prop) :
    (∑ x ∈ A, ((B.filter fun y => f x y).card:ℝ)) =
    ∑ y ∈ B, ((A.filter fun x => f x y).card:ℝ) := by
  simp only [card_filter,Nat.cast_sum]
  rw [sum_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bill_sum (i : Bool) (v : ℝ) (G : Finset Motion) (P : Finset ℂ) :
    ∑ z ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), bill i v G z =
    ∑ g ∈ G, ((reach i P v g).card:ℝ)^2 := by
  unfold bill
  rw [swap_counts]
  refine sum_congr rfl fun g hg => ?_
  let swap (z : Comparison) : Comparison := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  rw [sq,← Nat.cast_mul,← card_product]
  apply congrArg Nat.cast
  apply card_bij' (fun z _ => swap z) (fun z _ => swap z)
  · intro z hz
    simp only [swap,reach,mem_filter,mem_product] at hz ⊢
    unfold fits at *
    tauto
  · intro z hz
    simp only [swap,reach,mem_filter,mem_product] at hz ⊢
    unfold fits at *
    tauto
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_first (hG : Separated v G) (hv : v ≤ 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hx : x ∈ P) (hn : P.card ≤ n)
    (hH : 0 ≤ H) (hd : ∀ x, ((disk P x (8*v)).card:ℝ) ≤ H) (y : ℂ) :
    ∑ p ∈ P ×ˢ P, bill i v G ((x,y),p) ≤ n * (61000/v*H) := by
  rw [sum_product]
  apply (sum_le_card_nsmul _ _ (61000/v*H) ?_).trans
  · rw [nsmul_eq_mul]
    have := hG.pos
    gcongr
  intro a ha
  let T := G.filter fun g => fuzzy i v g x a
  have ht : T ⊆ G := filter_subset ..
  have he : (T.card:ℝ) ≤ 61000/v :=
    (hG.mono ht).one hv (hp _ hx) (i:=i) (y:=a) (fun _ h => (mem_filter.mp h).2)
  have hs (b : ℂ) : bill i v G ((x,y),(a,b)) = ((T.filter fun g => fuzzy i v g y b).card:ℝ) :=
    by
      unfold bill
      congr 2
      ext g
      simp only [T,mem_filter]
      unfold fits
      tauto
  simp_rw [hs]
  rw [swap_counts]
  refine (sum_le_card_nsmul T _ H ?_).trans ?_
  · intro g hg
    apply le_trans _ (hd (send i g y))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro b hb
    obtain ⟨hb,he⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,(norm_sub_rev ..).le.trans he⟩
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right he hH

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_bill (hG : Separated v G) (hv : v ≤ 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n)
    (hH : 0 ≤ H) (hd : ∀ x, ((disk P x (8*v)).card:ℝ) ≤ H)
    (hr : 0 ≤ r) (he : ∀ x, ((disk P x u).card:ℝ) ≤ r) :
    ∑ z ∈ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => lengthOf z.1 ≤ u), bill i v G z ≤
      n*(r*(n*(61000/v*H))) := by
  have hp' := hG.pos
  rw [sum_filter,sum_product,sum_product]
  refine (sum_le_card_nsmul _ _ (r*(n*(61000/v*H))) ?_).trans ?_
  · intro x hx
    have hs (y : ℂ) : lengthOf (x,y) ≤ u ↔ ‖y-x‖ ≤ u := by
      rw [lengthOf,dist_comm,dist_eq_norm]
    simp only [hs,← ite_sum_zero]
    rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ (n*(61000/v*H)) (fun y _ =>
      short_first hG hv hp hx hn hH hd y)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he x) (by positivity)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem spread_inv (hZ : 1 ≤ Z) (hF : 0 ≤ F) (h : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (x : ℂ) (a b : ℕ) (ha : a ≤ 100) (hb : (b:ℝ) ≤ a*1.75) :
    ((disk P x (Z^a)⁻¹).card:ℝ) ≤ n*F*(Z^b)⁻¹ := by
  have hz := one_pos.trans_le hZ
  apply (h x _ (inv_anti₀ (by positivity) (pow_le_pow_right₀ hZ ha))).trans
  rw [inv_rpow (by positivity),← rpow_natCast_mul hz.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact inv_anti₀ (by positivity)
    ((rpow_natCast Z b).symm.le.trans (rpow_le_rpow_of_exponent_le hZ hb))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem short_fit (hG : Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) :
    ∑ z ∈ ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter (fun z => lengthOf z.1 ≤ (Z^15)⁻¹),
      bill i (Z^100)⁻¹ G z ≤ credit*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by
  have hz := one_pos.trans_le hZ
  have hf := one_pos.trans_le hF
  have hd (x) : ((disk P x (8*(Z^100)⁻¹)).card:ℝ) ≤ 64*(n*F*(Z^175)⁻¹) := by
    apply (h x _ (by linarith [hG.pos])).trans
    rw [mul_rpow (by norm_num) hG.pos.le,inv_rpow (by positivity),← rpow_natCast_mul hz.le,
      show (↑(100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,rpow_natCast]
    have hh : (8:ℝ)^(1.75:ℝ) ≤ 64 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
        (by norm_num)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by positivity :
      0 ≤ (Z^175)⁻¹)) (by positivity : 0 ≤ (n:ℝ)*F)).trans_eq (by ring)
  have hv := inv_le_one_of_one_le₀ (one_le_pow₀ (n:=100) hZ)
  apply (short_bill hG hv hp hn (by positivity) hd (by positivity)
    (fun x => spread_inv hZ hf.le h x 15 25 (by decide) (by norm_num))).trans
  calc
    _ = 3904000*(n:ℝ)^4*F^2*(Z^100)⁻¹ := by field_simp; ring
    _ ≤ _ := by have := credit_big; gcongr; linarith

end Erdos89.Spatial

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial

open Motion Spin

variable {P E : Finset ℂ} {u r s F w a v C H : ℝ} {x y : ℂ} {n : ℕ}

variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z : ℝ} {p : Segment}
  {z : Comparison} {A : Finset Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reach_mean (hG : Separated (Z^100)⁻¹ G)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hn : P.card ≤ n) (hF : 1 ≤ F) (hZ : 1 ≤ Z)
    (h : Spread P (n*F) (Z^100)⁻¹ 1.75) (hs : Z^15 ≤ n) (i : Bool) :
    ∑ g ∈ G, ((reach i P (Z^100)⁻¹ g).card:ℝ)^2 ≤
      8*L n*(credit*(n:ℝ)^4*F^2*(Z^100)⁻¹) := by
  have hz := one_pos.trans_le hZ
  have hc := credit_pos
  have hn' : 1 ≤ n := by exact_mod_cast (one_le_pow₀ hZ).trans hs
  have ht : 1 ≤ (Z^15)⁻¹*n := (le_inv_mul_iff₀ (by positivity)).mpr (by simpa)
  rw [← bill_sum]
  apply whole_sum (f:=fun z : Comparison => lengthOf z.1) hn' (by positivity) ht (by positivity)
  · exact fun z hz => seg_short hp (mem_product.mp hz).1
  · exact fun _ _ => Nat.cast_nonneg _
  · exact short_fit hG hp hn hF hZ h
  · exact fun r hr => long_fit hG hp hn hF hZ h hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem reach_exact {b : ℂ} (hv : 0 < v) (hg : ‖g.u‖ = 1) (hh : ‖h.u‖ = 1)
    (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (he : tag v g = tag v h)
    (ha : y ∈ P) (hb : b ∈ P)
    (h₁ : label v x = label v y) (h₂ : label v (send i g x) = label v b) :
    (y,b) ∈ reach i P v h := by
  refine mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,?_⟩
  have hc := tag_near i hv hg hh (hp _ ha) he
  have hd := send_dist i hg x y
  rw [dist_eq_norm,dist_eq_norm] at hd
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (send i h y) (send i g y) b
  rw [norm_sub_rev (send i h y) (send i g y)] at h₃
  have h₄ := norm_sub_le_norm_sub_add_norm_sub (send i g y) (send i g x) b
  rw [norm_sub_rev (send i g y) (send i g x),hd] at h₄
  change ‖send i h y - b‖ ≤ 8*v
  linarith [label_diam hv h₁,label_diam hv h₂]

end Erdos89.Spatial

end
end
