import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SieveFiber
-- SPDX-License-Identifier: Apache-2.0

/- Pass from the rational point to a neighborhood. The same constants
work for every cut through the scaled prime interval. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High OGPLongProof.Arc
open scoped BigOperators Classical

lemma major_choice {U T : ℕ} {R θ : ℝ} (hR : 0 ≤ R) (h : ¬ Minor U T R θ) :
    ∃ q : ℕ, 0 < q ∧ q ≤ T^2 ∧ ∃ a : ℤ, a.natAbs.Coprime q ∧
      |θ - (a:ℝ)/q| ≤ 4*R*T^2/U := by
  unfold Minor at h
  push Not at h
  obtain ⟨d,hd,hdt,z,hz⟩ := h
  let r := Rat.divInt z d
  have h₁ : r.den ≤ d := by
    have hh : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [show r = _ from rfl,Rat.den_divInt,ite_eq_right hh,Int.natAbs_natCast]
    exact Nat.div_le_self _ _
  refine ⟨r.den,r.den_pos,h₁.trans hdt,r.num,r.reduced,?_⟩
  have he : (r.num:ℝ)/r.den = (z:ℝ)/d := by
    rw [← Rat.cast_def,show r = _ from rfl,Rat.cast_divInt,Int.cast_natCast]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [he,show θ-(z:ℝ)/d = (d*θ-z)/d by field_simp,abs_div,abs_of_pos (by positivity : (0:ℝ)<d)]
  exact (div_le_self (abs_nonneg _) hd').trans hz

def phaseLine (t : ℝ) (n : ℕ) := addPhase (t*n)

lemma phase_variation (t : ℝ) (l h : ℕ) :
    variation (phaseLine t) l h ≤ 1 + h*(16*|t|) := by
  unfold variation phaseLine
  rw [phase_norm]
  refine add_le_add le_rfl ?_
  have hh (i : ℕ) : ‖addPhase (t*i) - addPhase (t*(i+1:ℕ))‖ ≤ 16 * |t| := by
    rw [Nat.cast_succ,mul_add,mul_one,norm_sub_rev]
    exact phase_diff _ _
  refine (sum_le_sum (s:=Ico l h) (fun i _ => hh i)).trans ?_
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)

lemma row_major {q D b l h H U T : ℕ} {a : ℤ} {C W R θ : ℝ}
    (hc : LambdaAP C) (hq : 0 < q) (hd : q ≤ D) (ha : a.natAbs.Coprime q)
    (hb : 0 < b) (hbq : b.Coprime q) (hl : 0 < l) (hh : h ≤ b*H)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) (hr : 0 < R) (hu : 0 < U) (hh' : h ≤ U)
    (ht : |θ - (a:ℝ)/q| ≤ 4*R*T^2/U) :
    ‖∑ n ∈ Icc l h, residue D b n * phaseLine θ n‖ ≤
      (1+64*R*T^2) * (2 * rowError C W D H) := by
  let t := θ - (a:ℝ)/q
  have he (n : ℕ) : residue D b n * phaseLine θ n =
      phaseLine t n * (residue D b n * rphase q a n) := by
    rw [phaseLine,phaseLine,rphase,show θ*n = t*n + a*(n:ℝ)/q by unfold t;ring,phase_add]
    ring
  simp_rw [he]
  have hm := rowError_nonneg hc ((norm_nonneg _).trans (hw 1)) D H
  refine (by_parts_bound (by positivity : 0 ≤ 2 * rowError C W D H) (fun m hmem =>
    row_interval hc hq hd ha hb hbq hl ((mem_Icc.mp hmem).2.trans hh) hw)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (phase_variation t l h).trans
  have hu' : (0:ℝ) < U := by exact_mod_cast hu
  have hh'' : (h:ℝ)*|t| ≤ 4*R*T^2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh') (abs_nonneg t)).trans ((le_div_iff₀' hu').mp ht)
  linarith

lemma clip_interval (f g : ℕ → ℂ) (l h i U : ℕ) :
    (∑ n ∈ Icc i U, clip l h f n * g n) =
    ∑ n ∈ Icc (max i l) (min U h), f n * g n := by
  simp only [clip,ite_mul,zero_mul,← sum_filter]
  have he : (Icc i U).filter (fun n => n ∈ Icc l h) = Icc (max i l) (min U h) := by
    ext n
    simp only [mem_filter,mem_Icc]
    omega
  rw [he]

def row (P H b D : ℕ) := clip (b*P) (b*H) (residue D b)

lemma major_row {D b P H U T : ℕ} {C W R θ : ℝ} (i : ℕ)
    (hc : LambdaAP C) (ht : T^2 ≤ D) (hp : 0 < P) (hb : 0 < b)
    (hbq : ∀ q : ℕ, 0 < q → q ≤ D → b.Coprime q)
    (hw : ∀ d, ‖sieveC D d‖ ≤ W) (hr : 0 < R) (hu : 0 < U)
    (h : ¬ Minor U T R θ) :
    ‖∑ n ∈ Icc i U, row P H b D n * phaseLine θ n‖ ≤
      (1+64*R*T^2) * (2 * rowError C W D H) := by
  obtain ⟨q,hq,hq',a,ha,he⟩ := major_choice hr.le h
  rw [row,clip_interval]
  exact row_major hc hq (hq'.trans ht) ha hb (hbq _ hq (hq'.trans ht))
    ((Nat.mul_pos hb hp).trans_le (le_max_right ..)) (min_le_right ..) hw hr hu (min_le_left ..) he

end Conjectures.Goldbach.Maynard11over21.Single
