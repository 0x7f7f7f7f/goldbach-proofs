import Mathlib

/- SPDX-License-Identifier: Apache-2.0
The two auxiliary lemmas reprL and positiveExt below are adapted from
quietsmile, Conjectures.Goldbach.Ms18DoubleSieveSlotDualityAndFourPointSeparation,
Goldbach-Proofs commit e51d7ef2f30e13bb61b25d780f74d17b700bf035.
We use the positive extension formulation of finite-dimensional separation. -/
namespace SieveMomentDual
open Finset
noncomputable section
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]
lemma reprL (g : (Ω → ℝ) →ₗ[ℝ] ℝ) (v : Ω → ℝ) :
    g v = ∑ i, g (Pi.single i 1) * v i := by
  have e : v = ∑ i, v i • (Pi.single i 1 : Ω → ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv => lhs; rw [e, map_sum]
  simp [mul_comm]

omit [DecidableEq Ω] in
set_option maxHeartbeats 600000 in
lemma positiveExt (S : Submodule ℝ (Ω → ℝ)) (hu : (fun _ => (1:ℝ)) ∈ S)
    (J : (Ω → ℝ) →ₗ[ℝ] ℝ) (hj : ∀ x, 0 ≤ x → 0 ≤ J x)
    (h1 : 0 < J (fun _ => 1)) (H : Ω → ℝ) (b : ℝ)
    (hb : ∀ v ∈ S, v ≤ H → J v ≤ b) :
    ∃ g : (Ω → ℝ) →ₗ[ℝ] ℝ, (∀ v ∈ S, g v = J v) ∧ (∀ v, 0 ≤ v → 0 ≤ g v) ∧ g H ≤ b := by
  let u : Ω → ℝ := (J (fun _ => 1))⁻¹ • (fun _ => (1:ℝ))
  have su : u ∈ S := S.smul_mem _ hu
  have ju : J u = 1 := by simp [u, h1.ne']
  let K := b • u - H
  let C : PointedCone ℝ (Ω → ℝ) :=
    { carrier := {x | ∃ c : ℝ, 0 ≤ c ∧ c • K ≤ x}
      zero_mem' := ⟨0, le_rfl, by simp⟩, add_mem' := by
        rintro x y ⟨a,ha,hx⟩ ⟨d,hd,hy⟩
        exact ⟨a+d, add_nonneg ha hd, by rw [add_smul]; exact add_le_add hx hy⟩
      smul_mem' := by
        rintro ⟨a,ha⟩ x ⟨c,hc,hx⟩
        exact ⟨a*c, mul_nonneg ha hc, by rw [← smul_smul]; exact smul_le_smul_of_nonneg_left hx ha⟩ }
  let F : (Ω → ℝ) →ₗ.[ℝ] ℝ := ⟨S, J.comp S.subtype⟩
  have pos (x : S) (hx : x.val ∈ C) : 0 ≤ J x.val := by
    obtain ⟨c,hc,h⟩ := hx
    rcases hc.eq_or_lt with he|ht
    · rw [← he, zero_smul] at h
      exact hj _ h
    have le : K ≤ c⁻¹ • x.val := by
      simpa [smul_smul,ht.ne'] using smul_le_smul_of_nonneg_left h (inv_pos.mpr ht).le
    have q := hb _ (S.sub_mem (S.smul_mem b su) (S.smul_mem c⁻¹ x.property))
      (sub_le_comm.mp le)
    rw [map_sub, map_smul, ju, map_smul, smul_eq_mul, mul_one, smul_eq_mul] at q
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ c⁻¹ * J x.val) (inv_pos.mpr ht)
  obtain ⟨g,e,hg⟩ := riesz_extension C F pos (by
    intro y
    refine ⟨⟨_, S.smul_mem (∑ i, |y i|) hu⟩, 0, le_rfl, ?_⟩
    rw [zero_smul]
    intro i
    change 0 ≤ (∑ j, |y j|) * 1 + y i
    rw [mul_one]
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans (single_le_sum (f := fun j => |y j|) (fun j _ => abs_nonneg _) (mem_univ i))))
  have eg (v) (hv : v ∈ S) : g v = J v := e ⟨v,hv⟩
  refine ⟨g,eg,fun v hv => hg _ ⟨0,le_rfl,by simpa⟩,?_⟩
  have t := hg K ⟨1,zero_le_one,by simp⟩
  simpa [K,eg _ su,ju] using t


end
end SieveMomentDual

open Finset SieveMomentDual

set_option maxHeartbeats 1000000 in
theorem Conjectures.Goldbach.AiPositiveSieveDual : (by
  classical
  exact ∀ N : ℕ, 4 ≤ N → Even N → ∀ D : Finset ℕ, 1 ∈ D → 0 ∉ D → ∀ b : ℝ, 0 ≤ b →
    let S := Finset.Icc 2 (N - 2)
    let P : ℕ → ℝ := fun y => if Nat.Prime y then 1 else 0
    let H : ℕ → ℝ := fun d => ∑ y ∈ S, if d ∣ y then P (N - y) else 0
    let forced := ∀ w : ℕ → ℝ, (∀ y ∈ S, 0 ≤ w y) →
      (∀ d ∈ D, (∑ y ∈ S, if d ∣ y then w y else 0) = H d) →
      b < ∑ y ∈ S, w y * P y
    (forced ↔ (∃ a : ℕ → ℝ, (∀ y ∈ S, (∑ d ∈ D, if d ∣ y then a d else 0) ≤ P y) ∧
      b < ∑ d ∈ D, a d * H d)) ∧
    (forced → b < ∑ y ∈ S, P (N - y) * P y)) := by
  classical
  intro N hN _ D hD _ b _ S P H forced
  have hp (y : ℕ) : 0 ≤ P y := by unfold P; split <;> norm_num
  have actual (hf : forced) : b < ∑ y ∈ S, P (N - y) * P y :=
    hf (fun y => P (N-y)) (fun y _ => hp _) (fun _ _ => rfl)
  have swap (a w : ℕ → ℝ) :
      (∑ y ∈ S, w y * (∑ d ∈ D, if d ∣ y then a d else 0)) =
      ∑ d ∈ D, a d * ∑ y ∈ S, if d ∣ y then w y else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun y _ => ?_
    split <;> simp [mul_comm]
  refine ⟨⟨?_, ?_⟩, actual⟩
  · intro hf
    let E (d : ℕ) : S → ℝ := fun y => if d ∣ y.val then 1 else 0
    let L : (ℕ → ℝ) →ₗ[ℝ] (S → ℝ) :=
      ∑ d ∈ D, (LinearMap.proj d : (ℕ → ℝ) →ₗ[ℝ] ℝ).smulRight (E d)
    have hl (a : ℕ → ℝ) (y : S) :
        L a y = ∑ d ∈ D, if d ∣ y.val then a d else 0 := by
      simp [L, LinearMap.sum_apply, Finset.sum_apply, E]
    let V := LinearMap.range L
    have hE (d : ℕ) (hd : d ∈ D) : E d ∈ V := by
      refine ⟨fun i => if i = d then 1 else 0, ?_⟩
      ext y
      rw [hl, Finset.sum_eq_single_of_mem d hd]
      · simp [E]
      · intro j _ hj
        simp [hj]
    have hu : (fun _ : S => (1:ℝ)) ∈ V := by simpa [E] using hE 1 hD
    let J : (S → ℝ) →ₗ[ℝ] ℝ :=
      ∑ y : S, P (N-y.val) • (LinearMap.proj y : (S → ℝ) →ₗ[ℝ] ℝ)
    have hj (v : S → ℝ) : J v = ∑ y : S, P (N-y.val) * v y := by
      simp [J, LinearMap.sum_apply]
    have pos (v : S → ℝ) (hv : 0 ≤ v) : 0 ≤ J v := by
      rw [hj]
      exact sum_nonneg (fun y _ => mul_nonneg (hp _) (hv y))
    have total : 0 < J (fun _ => 1) := by
      rw [hj]
      let u : S := ⟨N - 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩⟩
      refine sum_pos' (fun _ _ => mul_nonneg (hp _) zero_le_one) ⟨u, mem_univ _, ?_⟩
      have he : N-u.val = 2 := by dsimp [u]; omega
      simp [P, he, Nat.prime_two]
    let C : S → ℝ := fun y => P y.val
    by_contra hn
    have bd (v : S → ℝ) (hv : v ∈ V) (hle : v ≤ C) : J v ≤ b := by
      obtain ⟨a,rfl⟩ := hv
      by_contra! h
      apply hn
      refine ⟨a, fun y hy => ?_, ?_⟩
      · exact (hl a ⟨y,hy⟩).symm.trans_le (hle ⟨y,hy⟩)
      · rw [hj] at h
        simp_rw [hl] at h
        rw [← swap a (fun y => P (N-y))]
        rwa [← Finset.sum_coe_sort]
    obtain ⟨g, hg, ng, hb⟩ := positiveExt V hu J pos total C b bd
    let w (y : ℕ) := if h : y ∈ S then g (Pi.single ⟨y,h⟩ 1) else 0
    have hw (y : S) : w y.val = g (Pi.single y 1) := by simp [w, y.property]
    have wg (v : S → ℝ) : g v = ∑ i : S, w i.val * v i := by
      rw [reprL]
      simp only [hw]
    have hpos (y : ℕ) (hy : y ∈ S) : 0 ≤ w y := by
      rw [show w y = _ from hw ⟨y,hy⟩]
      apply ng
      intro i
      simp only [Pi.zero_apply, Pi.single_apply]
      split <;> norm_num
    have mom (d : ℕ) (hd : d ∈ D) :
        (∑ y ∈ S, if d ∣ y then w y else 0) = H d := by
      have e := hg (E d) (hE d hd)
      rw [wg, hj] at e
      unfold H
      conv_lhs => rw [← Finset.sum_coe_sort]
      conv_rhs => rw [← Finset.sum_coe_sort]
      simpa [E] using e
    have hh := hf w hpos mom
    rw [← Finset.sum_coe_sort] at hh
    rw [wg] at hb
    exact (not_lt_of_ge hb) hh
  · rintro ⟨a, ha, h⟩ w hw hm
    apply lt_of_lt_of_le h
    calc
      _ = ∑ d ∈ D, a d * ∑ y ∈ S, if d ∣ y then w y else 0 :=
        sum_congr rfl fun d hd => by rw [hm d hd]
      _ = _ := (swap a w).symm
      _ ≤ _ := sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (ha y hy) (hw y hy)
