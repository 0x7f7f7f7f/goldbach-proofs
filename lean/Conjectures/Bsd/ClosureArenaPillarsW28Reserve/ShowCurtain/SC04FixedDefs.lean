import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowFull
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC02TapeProfile
import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC03OpCrt
import Conjectures.Bsd.ClosureSeedPlace
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureShaInitialV2.W6_ShowTheoryUpstream
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.ShowCurtain.SC00ShowTheoryParts

section OpCrt

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology Function
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.SeedPlace (Arch FinEmb adelicCost psum)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux (cp_norm_p cp_norm_nat_unit finEmb_norm_le_one integral_of_fin psum_finite cofinite_place cofinite_finPlace)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Divisor (arch_fin_ne)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.AdFrame (card_arch)

section OpCrtHelpers

variable {S : Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]

theorem op_small_scalar [NumberField K] [Nonempty S] {n : Hy ℕ} [Fits S n]
    {p : Nat.Primes} (v : FinEmb K p) {d : ℝ} (hd : 0 ≤ d) :
    ∃ B : Op S K G, B ≠ 0 ∧ (∃ x : Hy K, B = Op.scalar x) ∧ B.Good n ∧
      Op.cost n B ≤ VPlaceWeight (VPlace.mk v) * d ∧ Op.DivAt n v d B := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  have hn := Fits.large S (n := n)
  obtain ⟨j, zv, hz⟩ := opCrtAux_hy_single' (Op.qExponent n p d)
  have ⟨_, hql⟩ := opCrtAux_qScalar_arch_germ (K := K) n p d hz
  have hqr : ∀ᶠ k in base j, (0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val := by
    have := opCrtAux_qLog_nonneg' hn p hd
    rw [hql, show (0 : Hy ℝ) = germ j (fun _ => (0 : ℝ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have hpt : ∀ k, ∃ y : K,
      ((0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val →
        y ≠ 0 ∧ IsIntegral ℤ y ∧
        (∀ w : Arch K, ‖w y‖ ≤ Real.exp (adelicCost K + VPlaceWeight (VPlace.mk v) * ((zv k : ℝ) * Real.log p.val))) ∧
        ‖v y‖ ≤ Real.exp (-((zv k : ℝ) * Real.log p.val))) := fun k => by
    by_cases hk : (0 : ℝ) ≤ (zv k : ℝ) * Real.log p.val
    · obtain ⟨y, hy⟩ := small_finite_aux v ((zv k : ℝ) * Real.log p.val) hk
        (fun w => ⟨(p.val : K) ^ (zv k), opCrtAux_vn_qScalar_le n p d w hz k⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hk h).elim⟩
  choose yv hyv using hpt
  let x : Hy K := germ j yv
  have hxne : x ≠ 0 := fun h0 => by
    have h1 : ∀ᶠ k in base j, yv k = 0 := germ_eq.mp (h0.trans (germ_const j (0 : K)).symm)
    obtain ⟨k, hk0, hqk⟩ := (h1.and hqr).exists
    exact (hyv k hqk).1 hk0
  let B : Op S K G := Op.scalar x
  obtain ⟨j1, α1, _, d1, _, hα1, _, hd1, _, _, hD1, _⟩ := opCrtAux_op_stage_aux' (S := S) (K := K) (G := G) 1
  let j2 := j1.joint j
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j1 j)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j1 j)
  let α k := α1 (r1 k); let d0 k := d1 (r1 k); let yv' k := yv (r2 k); let zv' k := zv (r2 k)
  have hα : S.token = g j2 α := hα1.trans (g_reidx r1 α1).symm
  have hd0 : payload (inferInstance : HIdx S).idxDec = g j2 d0 := hd1.trans (g_reidx r1 d1).symm
  have hx' : x = germ j2 yv' := (germEquiv K).injective (by
    rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx r2 yv).symm)
  have hD' := opCrtAux_ev_reidx' (r := r1) hD1
  have hqr' := opCrtAux_ev_reidx' (r := r2) hqr
  have hBm := opCrtAux_scalar_payload_rep' (S := S) (G := G) x hα hd0 hx' hD'
  have hs : B.FiniteSupport := ⟨{1}, Set.finite_singleton 1,
    (opCrtAux_op_supported_iff' B {1} hα hBm).mpr (hD'.mono fun k hdk i i' g hg => by
      rw [dif_pos hdk, dToMat_mk] at hg
      letI := cast hdk (d0 k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq] at hg
        by_contra h1; exact hg (opCrtAux_coeff_single_ne'' (Ne.symm h1) _)
      · rw [Matrix.diagonal_apply_ne _ he] at hg
        exact absurd rfl hg)⟩
  have hi : B.Integral := (opCrtAux_op_integral_iff' B hα hBm).mpr ((hD'.and hqr').mono fun k ⟨hdk, hqk⟩ i i' g => by
    rw [dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = 1
      · subst hg; rw [opCrtAux_coeff_single_same'']; exact (hyv (r2 k) hqk).2.1
      · rw [opCrtAux_coeff_single_ne'' (Ne.symm hg) _]; exact (isIntegral_zero : IsIntegral ℤ (0 : K))
    · rw [Matrix.diagonal_apply_ne _ he]; exact (isIntegral_zero : IsIntegral ℤ (0 : K)))
  let bd : Hy ℝ := std (adelicCost K) + std (VPlaceWeight (VPlace.mk v)) * opCrtAux_qLog_def n p d
  have hbd_eq : bd = germ j2 (fun k => adelicCost K + VPlaceWeight (VPlace.mk v) * ((zv' k : ℝ) * Real.log p.val)) := by
    have hz' : Op.qExponent n p d = germ j2 zv' := hz.trans ((germEquiv ℤ).injective (by
      rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx r2 zv).symm))
    have hql' := (opCrtAux_qScalar_arch_germ (K := K) n p d hz').2
    rw [show bd = std (adelicCost K) + std (VPlaceWeight (VPlace.mk v)) * opCrtAux_qLog_def n p d from rfl,
      hql', ← germ_const j2 (adelicCost K), ← germ_const j2 (VPlaceWeight (VPlace.mk v))]
    change hyMap₂ (· + ·) (germ j2 _) (hyMap₂ (· * ·) (germ j2 _) (germ j2 _)) = _
    simp only [hyMap₂_germ]
  have had_nn : 0 ≤ adelicCost K := by
    unfold adelicCost
    have h1 : (0 : ℝ) ≤ Real.log (Module.finrank ℚ K : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have h2 : 0 ≤ Conjectures.Bsd.SeedPlace.rdLog K := by
      unfold Conjectures.Bsd.SeedPlace.rdLog
      apply div_nonneg _ (by exact_mod_cast Module.finrank_pos.le)
      apply Real.log_nonneg
      have hdne : NumberField.discr K ≠ 0 := NumberField.discr_ne_zero K
      exact_mod_cast Int.one_le_abs hdne
    nlinarith
  have hwt_nn : 0 ≤ VPlaceWeight (VPlace.mk v) := (VPlaceWeight_pos _).le
  have hle : B.logHouse ≤ bd := by
    rw [opCrtAux_op_logHouse_eq_at' B hα hBm, hbd_eq]
    refine (hyPred₂_iff (· ≤ ·)).mpr ((hD'.and hqr').mono fun k ⟨hdk, hqk⟩ => ?_)
    refine csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨by nlinarith, fun i i' g w => ?_⟩
    rw [dif_pos hdk, dToMat_mk]
    letI := cast hdk (d0 k).val
    by_cases he : i = i'
    · subst he; simp only [Matrix.diagonal_apply_eq]
      by_cases hg : g = 1
      · subst hg; rw [opCrtAux_coeff_single_same'']; exact (hyv (r2 k) hqk).2.2.1 w
      · rw [opCrtAux_coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; exact (Real.exp_pos _).le
    · rw [Matrix.diagonal_apply_ne _ he]
      show ‖w ((0 : MonoidAlgebra K G).coeff g)‖ ≤ _
      rw [show (0 : MonoidAlgebra K G).coeff g = 0 from rfl, map_zero, norm_zero]; exact (Real.exp_pos _).le
  have hwd : 0 ≤ VPlaceWeight (VPlace.mk v) * d := mul_nonneg hwt_nn hd
  have hbd_st : HasSt (bd / hnatToReal n) (VPlaceWeight (VPlace.mk v) * d) := by
    rw [show bd / hnatToReal n = std (adelicCost K) / hnatToReal n +
      std (VPlaceWeight (VPlace.mk v)) * (opCrtAux_qLog_def n p d / hnatToReal n) by ring]
    simpa only [zero_add] using opCrtAux_hasSt_add' (opCrtAux_hasSt_std_div' hn (adelicCost K))
      (opCrtAux_hasSt_mul_std_left' (VPlaceWeight (VPlace.mk v)) (opCrtAux_qLog_hasSt' hn p d))
  have h0B : (0 : Hy ℝ) ≤ B.logHouse := by
    rw [opCrtAux_op_logHouse_eq_at' B hα hBm, show (0 : Hy ℝ) = germ j2 (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
    exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ hr => hr.1)
  have hBg : B.Good n := ⟨hs, hi, by
    have hgx : Grow 2 bd (hnatToReal n) := by
      obtain ⟨m, hm⟩ := exists_nat_gt (|VPlaceWeight (VPlace.mk v) * d| + 1)
      refine ⟨m, ?_⟩
      have hpos := cast_pos_of_fits hn
      have h1 := hasSt_iff.mp hbd_st 1 one_pos
      have htri := abs_sub_abs_le_abs_sub (bd / hnatToReal n) (std (VPlaceWeight (VPlace.mk v) * d))
      have habs : |std (VPlaceWeight (VPlace.mk v) * d)| = std |VPlaceWeight (VPlace.mk v) * d| := by
        rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone hwd)), abs_of_nonneg hwd]
      rw [habs] at htri
      have hsum : std 1 + std |VPlaceWeight (VPlace.mk v) * d| = std (|VPlaceWeight (VPlace.mk v) * d| + 1) := by
        rw [← std_add]; congr 1; ring
      have h2 : |bd / hnatToReal n| < std (|VPlaceWeight (VPlace.mk v) * d| + 1) := by linarith
      have hpow := opCrtAux_std_two_pow' m
      have h3 : std (|VPlaceWeight (VPlace.mk v) * d| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
        rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self, ← hpow]
        exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
      have h4 := h2.le.trans h3
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
      rwa [abs_of_pos hpos]
    obtain ⟨m, hm⟩ := hgx
    exact ⟨m, by rw [abs_of_nonneg h0B]; exact hle.trans ((le_abs_self bd).trans hm)⟩⟩
  have hBc : Op.cost n B ≤ VPlaceWeight (VPlace.mk v) * d := by
    have h1 := op_good_hasSt hn hBg
    have hdiv := div_le_div_of_nonneg_right hle (cast_pos_of_fits hn).le
    by_contra hlt; push Not at hlt
    have ha := (abs_lt.mp (hasSt_iff.mp h1 ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) (by linarith))).1
    have hb := (abs_lt.mp (hasSt_iff.mp hbd_st ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) (by linarith))).2
    have h3 : std (Op.cost n B - VPlaceWeight (VPlace.mk v) * d) =
        std (Op.cost n B) - std (VPlaceWeight (VPlace.mk v) * d) := by
      have := std_add (Op.cost n B - VPlaceWeight (VPlace.mk v) * d) (VPlaceWeight (VPlace.mk v) * d)
      simp only [sub_add_cancel] at this; linarith
    have h4 : std ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) +
        std ((Op.cost n B - VPlaceWeight (VPlace.mk v) * d) / 2) =
        std (Op.cost n B - VPlaceWeight (VPlace.mk v) * d) := by
      rw [← std_add]; congr 1; ring
    linarith
  have hBv : Op.DivAt n v d B := by
    unfold Op.DivAt Op.qpow
    rw [show B = Op.scalar x from rfl, ← op_scalar_mul]
    have hz_neg : Op.qExponent n p (-d) = germ j2 (fun k => -(zv' k)) := by
      have hzv' : germ j zv = germ j2 zv' := (germEquiv ℤ).injective (by
        rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx r2 zv).symm)
      rw [map_neg, hz, hzv']
      exact hyMap_germ Neg.neg j2 zv'
    have hqneg_sc : Op.qScalar (K := K) n p (-d) = germ j2 (fun k => (p.val : K) ^ (-(zv' k))) :=
      (opCrtAux_qScalar_arch_germ (K := K) n p (-d) hz_neg).1
    have hprod_eq : Op.qScalar (K := K) n p (-d) * x =
        germ j2 (fun k => (p.val : K) ^ (-(zv' k)) * yv' k) := by
      rw [hqneg_sc, hx']; exact hyMap₂_germ (· * ·) j2 _ _
    refine op_integralAt_scalar v hprod_eq (hqr'.mono fun k hqk => ?_)
    rw [map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, cp_norm_p,
      show ((p.val : ℝ)⁻¹) ^ (-(zv' k)) = (p.val : ℝ) ^ (zv' k) by rw [inv_zpow, zpow_neg, inv_inv]]
    have he := (hyv (r2 k) hqk).2.2.2
    rw [Real.exp_neg, opCrtAux_exp_zpow_log'] at he
    have hp_pos : 0 < (p.val : ℝ) ^ (zv' k) := zpow_pos (by exact_mod_cast p.property.pos) _
    exact (mul_le_mul_of_nonneg_left he hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne')
  exact ⟨B, op_scalar_ne_zero hxne, ⟨x, rfl⟩, hBg, hBc, hBv⟩

theorem op_bezout_scalar [NumberField K] [Nonempty S] {n : Hy ℕ} [Fits S n]
    {p q : Nat.Primes} (hp : p ≠ q) {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ g h : Op S K G, Op.qpow n q e * g + Op.qpow n p d * h = 1 ∧
      g.Good n ∧ (∃ x : Hy K, g = Op.scalar x) ∧
      h.Good n ∧ (∃ y : Hy K, h = Op.scalar y) := by
  -- Use `op_crt_one` at every v : VPlace K p on `qpow n q (-e)`? Even simpler:
  -- For `q^e` vs `p^d`, just use standard integer `Nat.gcdA` / `Nat.gcdB` at every coordinate k!
  have hn := Fits.large S (n := n)
  obtain ⟨j, zv, hz⟩ := opCrtAux_hy_single' (Op.qExponent n q e)
  obtain ⟨j', wv, hw⟩ := opCrtAux_hy_single' (Op.qExponent n p d)
  let j2 := j.joint j'
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j j')
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j j')
  let z k := zv (r1 k); let w k := wv (r2 k)
  have hz2 : Op.qExponent n q e = germ j2 z := hz.trans ((germEquiv ℤ).injective (by
    rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx r1 zv).symm))
  have hw2 : Op.qExponent n p d = germ j2 w := hw.trans ((germEquiv ℤ).injective (by
    rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx r2 wv).symm))
  have hz_nn : ∀ᶠ k in base j2, (0 : ℤ) ≤ z k := by
    have := opCrtAux_qExponent_nonneg' hn q he
    rw [hz2, show (0 : Hy ℤ) = germ j2 (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  have hw_nn : ∀ᶠ k in base j2, (0 : ℤ) ≤ w k := by
    have := opCrtAux_qExponent_nonneg' hn p hd
    rw [hw2, show (0 : Hy ℤ) = germ j2 (fun _ => (0 : ℤ)) from (germ_const _ _).symm] at this
    exact (hyPred₂_iff (· ≤ ·)).mp this
  let aN : Sample → ℕ := fun k => q.val ^ (z k).toNat
  let bN : Sample → ℕ := fun k => p.val ^ (w k).toNat
  have hcop : ∀ k, Nat.Coprime (aN k) (bN k) := fun k =>
    ((Nat.coprime_primes q.property p.property).mpr (fun h => hp (Subtype.ext h.symm))).pow _ _
  -- Reduce gcdA modulo bN so |u k| ≤ bN k, and set v k := (1 - aN k * u k) / bN k so |v k| ≤ aN k!
  let uZ : Sample → ℤ := fun k => (Nat.gcdA (aN k) (bN k)) % (bN k : ℤ)
  let vZ : Sample → ℤ := fun k => (1 - (aN k : ℤ) * uZ k) / (bN k : ℤ)
  have hbez : ∀ k, (aN k : ℤ) * uZ k + (bN k : ℤ) * vZ k = 1 := fun k => by
    have hbg : (aN k : ℤ) * Nat.gcdA (aN k) (bN k) + (bN k : ℤ) * Nat.gcdB (aN k) (bN k) = 1 := by
      have := Nat.gcd_eq_gcd_ab (aN k) (bN k)
      rw [(hcop k).gcd_eq_one] at this
      push_cast at this; linarith
    have hbpos : (bN k : ℤ) ≠ 0 := by exact_mod_cast (pow_pos p.property.pos _).ne'
    have hmod : (aN k : ℤ) * uZ k ≡ 1 [ZMOD (bN k : ℤ)] := by
      change ((aN k : ℤ) * (Nat.gcdA (aN k) (bN k) % (bN k : ℤ))) % (bN k : ℤ) = 1 % (bN k : ℤ)
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      have : (aN k : ℤ) * Nat.gcdA (aN k) (bN k) = 1 + (bN k : ℤ) * (-Nat.gcdB (aN k) (bN k)) := by linarith
      rw [this, Int.add_mul_emod_self_left]
    have hdvd : (bN k : ℤ) ∣ 1 - (aN k : ℤ) * uZ k := by
      exact Int.modEq_iff_dvd.mp hmod
    have hdm := Int.mul_ediv_cancel' hdvd
    linarith
  have hu_bdd : ∀ k, |(uZ k : ℝ)| ≤ (bN k : ℝ) := fun k => by
    have hbpos : (0 : ℤ) < (bN k : ℤ) := by exact_mod_cast pow_pos p.property.pos _
    have h1 : 0 ≤ uZ k := Int.emod_nonneg _ hbpos.ne'
    have h2 : uZ k < (bN k : ℤ) := Int.emod_lt_of_pos _ hbpos
    rw [abs_of_nonneg (by exact_mod_cast h1)]
    exact_mod_cast h2.le
  have hv_bdd : ∀ k, |(vZ k : ℝ)| ≤ (aN k : ℝ) + 1 := fun k => by
    have hbpos : (0 : ℝ) < (bN k : ℝ) := by exact_mod_cast pow_pos p.property.pos _
    have h1 : (bN k : ℝ) * (vZ k : ℝ) = 1 - (aN k : ℝ) * (uZ k : ℝ) := by
      have hb : (aN k : ℝ) * (uZ k : ℝ) + (bN k : ℝ) * (vZ k : ℝ) = 1 := by exact_mod_cast hbez k
      linarith
    have hu := hu_bdd k
    have hapos : (0 : ℝ) ≤ (aN k : ℝ) := by positivity
    rw [show (vZ k : ℝ) = (1 - (aN k : ℝ) * (uZ k : ℝ)) / (bN k : ℝ) by field_simp [hbpos.ne']; linarith,
      abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos]
    calc |1 - (aN k : ℝ) * (uZ k : ℝ)| ≤ |1| + |(aN k : ℝ) * (uZ k : ℝ)| := abs_sub _ _
      _ = 1 + (aN k : ℝ) * |(uZ k : ℝ)| := by rw [abs_one, abs_mul, abs_of_nonneg hapos]
      _ ≤ 1 + (aN k : ℝ) * (bN k : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hu hapos]
      _ ≤ ((aN k : ℝ) + 1) * (bN k : ℝ) := by
          have hb1 : (1 : ℝ) ≤ (bN k : ℝ) := by exact_mod_cast pow_pos p.property.pos _
          linarith
  let x : Hy K := germ j2 (fun k => (uZ k : K))
  let y : Hy K := germ j2 (fun k => (vZ k : K))
  let gO : Op S K G := Op.scalar x
  let hO : Op S K G := Op.scalar y
  have hbeq : Op.qpow n q e * gO + Op.qpow n p d * hO = 1 := by
    obtain ⟨ja, αa, fa, da, _, hαa, hfa, hda, _, hFa, hDa, _⟩ := opCrtAux_op_stage_aux' (S := S) (K := K) (G := G) 1
    let jc := ja.joint j2
    let ra := Reidx.grow (ShelfModel.Stage.le_joint_left ja j2)
    let rb := Reidx.grow (ShelfModel.Stage.le_joint_right ja j2)
    let αc k := αa (ra k); let dac k := da (ra k)
    have hαc : S.token = g jc αc := hαa.trans (g_reidx ra αa).symm
    have hdac : payload (inferInstance : HIdx S).idxDec = g jc dac := hda.trans (g_reidx ra da).symm
    have hDc := opCrtAux_ev_reidx' (r := ra) hDa
    have hz_c : Op.qExponent n q e = germ jc (fun k => z (rb k)) := hz2.trans ((germEquiv ℤ).injective (by
      rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb z).symm))
    have hw_c : Op.qExponent n p d = germ jc (fun k => w (rb k)) := hw2.trans ((germEquiv ℤ).injective (by
      rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb w).symm))
    have hznn_c := opCrtAux_ev_reidx' (r := rb) hz_nn
    have hwnn_c := opCrtAux_ev_reidx' (r := rb) hw_nn
    have hqs_c := (opCrtAux_qScalar_arch_germ (K := K) n q e hz_c).1
    have hps_c := (opCrtAux_qScalar_arch_germ (K := K) n p d hw_c).1
    have hxc : x = germ jc (fun k => (uZ (rb k) : K)) := (germEquiv K).injective (by
      rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb _).symm)
    have hyc : y = germ jc (fun k => (vZ (rb k) : K)) := (germEquiv K).injective (by
      rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb _).symm)
    have hsum_sc : Op.qScalar (K := K) n q e * x + Op.qScalar (K := K) n p d * y = 1 := by
      rw [hqs_c, hps_c, hxc, hyc,
        show (1 : Hy K) = germ jc (fun _ => (1 : K)) from (germ_const _ _).symm]
      change hyMap₂ (· + ·) (hyMap₂ (· * ·) (germ jc _) (germ jc _))
        (hyMap₂ (· * ·) (germ jc _) (germ jc _)) = germ jc _
      simp only [hyMap₂_germ, germ_eq]
      refine (hznn_c.and hwnn_c).mono fun k ⟨hzk, hwk⟩ => ?_
      dsimp only
      have h1 : (q.val : K) ^ (z (rb k)) = (aN (rb k) : K) := by
        dsimp [aN]; rw [← Int.toNat_of_nonneg hzk, zpow_natCast]; push_cast; rfl
      have h2 : (p.val : K) ^ (w (rb k)) = (bN (rb k) : K) := by
        dsimp [bN]; rw [← Int.toNat_of_nonneg hwk, zpow_natCast]; push_cast; rfl
      rw [h1, h2]
      have hb : (aN (rb k) : K) * (uZ (rb k) : K) + (bN (rb k) : K) * (vZ (rb k) : K) = 1 := by exact_mod_cast hbez (rb k)
      exact hb
    rw [show Op.qpow n q e * gO + Op.qpow n p d * hO = Op.scalar (Op.qScalar n q e * x + Op.qScalar n p d * y) from by
      unfold Op.qpow; rw [← op_scalar_mul, ← op_scalar_mul]
      have hsc_add : ∀ u v : Hy K, Op.scalar (S := S) (G := G) u + Op.scalar v = Op.scalar (u + v) := fun u v => by
        obtain ⟨ju, uv, vv, hu, hv⟩ := opCrtAux_hy_pair' u v
        let jd := ja.joint ju
        let ra' := Reidx.grow (ShelfModel.Stage.le_joint_left ja ju)
        let rb' := Reidx.grow (ShelfModel.Stage.le_joint_right ja ju)
        let αd k := αa (ra' k); let dad k := da (ra' k)
        have hαd : S.token = g jd αd := hαa.trans (g_reidx ra' αa).symm
        have hdad : payload (inferInstance : HIdx S).idxDec = g jd dad := hda.trans (g_reidx ra' da).symm
        have hDd := opCrtAux_ev_reidx' (r := ra') hDa
        have hud : u = germ jd (fun k => uv (rb' k)) := hu.trans ((germEquiv K).injective (by
          rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb' uv).symm))
        have hvd : v = germ jd (fun k => vv (rb' k)) := hv.trans ((germEquiv K).injective (by
          rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb' vv).symm))
        have huvd : u + v = germ jd (fun k => uv (rb' k) + vv (rb' k)) := by
          rw [hud, hvd]; exact hyMap₂_germ (· + ·) jd _ _
        apply payload_inj
        have hpadd : payload (Op.scalar (S := S) (G := G) u + Op.scalar v) =
            NSA.G.map₃ (fun (α : Type) (a b : D.{0}) =>
              (⟨Matrix α α (MonoidAlgebra K G), dToMat α (MonoidAlgebra K G) a + dToMat α (MonoidAlgebra K G) b⟩ : D.{0}))
              S.token (payload (Op.scalar u)) (payload (Op.scalar v)) :=
          congrArg Subtype.val ((opObj S K G).store.apply_symm_apply _)
        rw [hpadd, opCrtAux_scalar_payload_rep' u hαd hdad hud hDd, opCrtAux_scalar_payload_rep' v hαd hdad hvd hDd,
          opCrtAux_scalar_payload_rep' (u + v) hαd hdad huvd hDd, hαd, NSA.G.map₃_g]
        refine geq.mpr (hDd.mono fun k hdk => ?_)
        dsimp only
        have hadd_d : ∀ (d : D.{0}) (hd : d.type = DecidableEq (αd k)),
            letI := cast hd d.val
            (⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
              dToMat (αd k) (MonoidAlgebra K G) ⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
                Matrix.diagonal (fun _ : αd k => MonoidAlgebra.single (1 : G) (uv (rb' k)))⟩ +
              dToMat (αd k) (MonoidAlgebra K G) ⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
                Matrix.diagonal (fun _ : αd k => MonoidAlgebra.single (1 : G) (vv (rb' k)))⟩⟩ : D.{0}) =
            ⟨Matrix (αd k) (αd k) (MonoidAlgebra K G),
              Matrix.diagonal (fun _ : αd k => MonoidAlgebra.single (1 : G) (uv (rb' k) + vv (rb' k)))⟩ := by
          intro d hd; letI := cast hd d.val
          rw [dToMat_mk, dToMat_mk]; congr 1; ext i i'
          by_cases he : i = i'
          · subst he; simp [Matrix.diagonal_apply_eq, MonoidAlgebra.single_add]
          · simp [Matrix.diagonal_apply_ne _ he]
        convert hadd_d (dad k) hdk using 1
        · congr 1; exact congrArg₂ (· + ·) (congrArg (dToMat (αd k) (MonoidAlgebra K G)) (dite_eq_left hdk))
            (congrArg (dToMat (αd k) (MonoidAlgebra K G)) (dite_eq_left hdk))
        · exact dite_eq_left hdk
      exact hsc_add ..]
    rw [hsum_sc, op_scalar_one]
  -- Goodness of gO and hO (both have integer scalar entries bounded by q^e and p^d!)
  have hscalar_good : ∀ (z0 : Sample → ℤ) (bd : Hy ℝ),
      (∀ k, ∀ v : Arch K, ‖v (z0 k : K)‖ ≤ Real.exp 0 + |(z0 k : ℝ)|) →
      (∀ᶠ k in base j2, 0 ≤ |(z0 k : ℝ)|) →
      (bd = germ j2 (fun k => Real.log (1 + |(z0 k : ℝ)|))) →
      Grow 2 bd (hnatToReal n) →
      (Op.scalar (S := S) (G := G) (germ j2 (fun k => (z0 k : K)))).Good n := by
    intro z0 bd _ _ hbd hgx
    obtain ⟨ja, αa, _, da, _, hαa, _, hda, _, _, hDa, _⟩ := opCrtAux_op_stage_aux' (S := S) (K := K) (G := G) 1
    let jc := ja.joint j2
    let ra := Reidx.grow (ShelfModel.Stage.le_joint_left ja j2)
    let rb := Reidx.grow (ShelfModel.Stage.le_joint_right ja j2)
    let αc k := αa (ra k); let dac k := da (ra k)
    have hαc : S.token = g jc αc := hαa.trans (g_reidx ra αa).symm
    have hdac : payload (inferInstance : HIdx S).idxDec = g jc dac := hda.trans (g_reidx ra da).symm
    have hDc := opCrtAux_ev_reidx' (r := ra) hDa
    have hsc_c : germ j2 (fun k => (z0 k : K)) = germ jc (fun k => (z0 (rb k) : K)) :=
      (germEquiv K).injective (by rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb _).symm)
    have hm := opCrtAux_scalar_payload_rep' (S := S) (G := G) _ hαc hdac hsc_c hDc
    have hs : (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).FiniteSupport := ⟨{1}, Set.finite_singleton 1,
      (opCrtAux_op_supported_iff' _ {1} hαc hm).mpr (hDc.mono fun k hdk i i' g' hg => by
        rw [dif_pos hdk, dToMat_mk] at hg
        letI := cast hdk (dac k).val
        by_cases he : i = i'
        · subst he; simp only [Matrix.diagonal_apply_eq] at hg
          by_contra h1; exact hg (opCrtAux_coeff_single_ne'' (Ne.symm h1) _)
        · rw [Matrix.diagonal_apply_ne _ he] at hg; exact absurd rfl hg)⟩
    have hi : (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).Integral := (opCrtAux_op_integral_iff' _ hαc hm).mpr (hDc.mono fun k hdk i i' g' => by
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (dac k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g' = 1
        · subst hg; rw [opCrtAux_coeff_single_same'']; exact isIntegral_intCast _
        · rw [opCrtAux_coeff_single_ne'' (Ne.symm hg) _]; exact (isIntegral_zero : IsIntegral ℤ (0 : K))
      · rw [Matrix.diagonal_apply_ne _ he]; exact (isIntegral_zero : IsIntegral ℤ (0 : K)))
    have hbd_c : bd = germ jc (fun k => Real.log (1 + |(z0 (rb k) : ℝ)|)) :=
      hbd.trans ((germEquiv ℝ).injective (by rw [opCrtAux_germEquiv_germ', opCrtAux_germEquiv_germ']; exact (g_reidx rb _).symm))
    have hle : (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).logHouse ≤ bd := by
      rw [opCrtAux_op_logHouse_eq_at' _ hαc hm, hbd_c]
      refine (hyPred₂_iff (· ≤ ·)).mpr (hDc.mono fun k hdk => ?_)
      refine csInf_le ⟨0, fun _ hr => hr.1⟩ ⟨Real.log_nonneg (by linarith [abs_nonneg (z0 (rb k) : ℝ)]),
        fun i i' g' v => ?_⟩
      rw [dif_pos hdk, dToMat_mk]
      letI := cast hdk (dac k).val
      by_cases he : i = i'
      · subst he; simp only [Matrix.diagonal_apply_eq]
        by_cases hg : g' = 1
        · subst hg; rw [opCrtAux_coeff_single_same'', map_intCast, Complex.norm_intCast,
            Real.exp_log (by linarith [abs_nonneg (z0 (rb k) : ℝ)])]
          linarith
        · rw [opCrtAux_coeff_single_ne'' (Ne.symm hg) _, map_zero, norm_zero]; exact (Real.exp_pos _).le
      · rw [Matrix.diagonal_apply_ne _ he]
        show ‖v ((0 : MonoidAlgebra K G).coeff g')‖ ≤ _
        rw [show (0 : MonoidAlgebra K G).coeff g' = 0 from rfl, map_zero, norm_zero]; exact (Real.exp_pos _).le
    have h0' : (0 : Hy ℝ) ≤ (Op.scalar (S := S) (K := K) (G := G) (germ j2 (fun k => (z0 k : K)))).logHouse := by
      rw [opCrtAux_op_logHouse_eq_at' _ hαc hm, show (0 : Hy ℝ) = germ jc (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sInf_nonneg fun _ hr => hr.1)
    obtain ⟨m, hm'⟩ := hgx
    exact ⟨hs, hi, ⟨m, by rw [abs_of_nonneg h0']; exact hle.trans ((le_abs_self bd).trans hm')⟩⟩
  have hlog_grow : ∀ (r : Nat.Primes) (t : ℝ) (ht : 0 ≤ t) (zz : Sample → ℤ)
      (hzz : Op.qExponent n r t = germ j2 zz) (hzn : ∀ᶠ k in base j2, 0 ≤ zz k)
      (bound : Sample → ℤ) (hbdd : ∀ k, |(bound k : ℝ)| ≤ (r.val ^ (zz k).toNat : ℝ) + 1),
      Grow 2 (germ j2 (fun k => Real.log (1 + |(bound k : ℝ)|))) (hnatToReal n) := by
    intro r t ht zz hzz hzn bound hbdd
    have hql := (opCrtAux_qScalar_arch_germ (K := K) n r t hzz).2
    have hle : germ j2 (fun k => Real.log (1 + |(bound k : ℝ)|)) ≤ opCrtAux_qLog_def n r t + std (Real.log 3) := by
      rw [hql, ← germ_const j2 (Real.log 3)]
      change germ j2 _ ≤ hyMap₂ (· + ·) (germ j2 _) (germ j2 _)
      rw [hyMap₂_germ]
      refine (hyPred₂_iff (· ≤ ·)).mpr (hzn.mono fun k hzk => ?_)
      have hpos : (0 : ℝ) < (r.val : ℝ) ^ (zz k) := zpow_pos (by exact_mod_cast r.property.pos) _
      have heq : (r.val : ℝ) ^ (zz k).toNat = (r.val : ℝ) ^ (zz k) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg hzk]
      have hr1 : (1 : ℝ) ≤ (r.val : ℝ) ^ (zz k) := by
        rw [← heq]; exact_mod_cast Nat.one_le_pow _ _ r.property.pos
      have hbk : |(bound k : ℝ)| ≤ (r.val : ℝ) ^ (zz k) + 1 := by
        have := hbdd k; rwa [heq] at this
      have h1 : 1 + |(bound k : ℝ)| ≤ 3 * (r.val : ℝ) ^ (zz k) := by linarith [hbk, hr1]
      calc Real.log (1 + |(bound k : ℝ)|) ≤ Real.log (3 * (r.val : ℝ) ^ (zz k)) :=
            Real.log_le_log (by linarith [abs_nonneg (bound k : ℝ)]) h1
        _ = (zz k : ℝ) * Real.log r.val + Real.log 3 := by
            rw [Real.log_mul (by norm_num) hpos.ne', Real.log_zpow, add_comm]
    have h0' : (0 : Hy ℝ) ≤ germ j2 (fun k => Real.log (1 + |(bound k : ℝ)|)) := by
      rw [show (0 : Hy ℝ) = germ j2 (fun _ => (0 : ℝ)) from (germ_const _ _).symm]
      exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => Real.log_nonneg (by linarith [abs_nonneg (bound k : ℝ)]))
    have hst : HasSt ((opCrtAux_qLog_def n r t + std (Real.log 3)) / hnatToReal n) t := by
      rw [show (opCrtAux_qLog_def n r t + std (Real.log 3)) / hnatToReal n =
        opCrtAux_qLog_def n r t / hnatToReal n + std (Real.log 3) / hnatToReal n by ring]
      simpa only [add_zero] using opCrtAux_hasSt_add' (opCrtAux_qLog_hasSt' hn r t) (opCrtAux_hasSt_std_div' hn (Real.log 3))
    obtain ⟨m, hm⟩ := exists_nat_gt (|t| + 1)
    have hpos := cast_pos_of_fits hn
    have h1 := hasSt_iff.mp hst 1 one_pos
    have htri := abs_sub_abs_le_abs_sub ((opCrtAux_qLog_def n r t + std (Real.log 3)) / hnatToReal n) (std t)
    have habs : |std t| = std |t| := by
      rw [abs_of_nonneg ((show std 0 = (0 : Hy ℝ) from rfl).symm.le.trans (std_strictMono.monotone ht)), abs_of_nonneg ht]
    rw [habs] at htri
    have hsum : std 1 + std |t| = std (|t| + 1) := by rw [← std_add]; congr 1; ring
    have h2 : |(opCrtAux_qLog_def n r t + std (Real.log 3)) / hnatToReal n| < std (|t| + 1) := by linarith
    have hpow := opCrtAux_std_two_pow' m
    have h3 : std (|t| + 1) ≤ max 2 |(2 : Hy ℝ)| ^ m := by
      rw [abs_of_nonneg (by norm_num : (0 : Hy ℝ) ≤ 2), max_self, ← hpow]
      exact std_strictMono.monotone (hm.le.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m))))
    have h4 := h2.le.trans h3
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at h4
    refine ⟨m, ?_⟩
    rw [abs_of_nonneg h0', abs_of_pos hpos]
    exact hle.trans ((le_abs_self _).trans h4)
  have hg_good : gO.Good n := hscalar_good uZ _ (fun _ _ => by simp) (Eventually.of_forall fun _ => abs_nonneg _) rfl
    (hlog_grow p d hd w hw2 hw_nn uZ fun k => by have := hu_bdd k; dsimp [bN] at this; push_cast at this ⊢; linarith)
  have hh_good : hO.Good n := hscalar_good vZ _ (fun _ _ => by simp) (Eventually.of_forall fun _ => abs_nonneg _) rfl
    (hlog_grow q e he z hz2 hz_nn vZ fun k => by have := hv_bdd k; dsimp [aN] at this; exact_mod_cast this)
  exact ⟨gO, hO, hbeq, hg_good, ⟨x, rfl⟩, hh_good, ⟨y, rfl⟩⟩

end OpCrtHelpers

end Conjectures.Bsd.ShowCurtain

end
end OpCrt

section PlaceSplit

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Self-contained port of `OAI/NumberTheory/RankCircuits/Place/{Residue,Inertia,Split}.lean`
on top of `Conjectures.Bsd.ClosureSeedPlace` and `Conjectures.Goldbach.BsdClosurePlaceCompleteApprox`.
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain.PlaceSplit

open NumberField Module Filter Real Topology IntermediateField IsLocalRing
open Conjectures.Bsd.SeedPlace (Cp Arch FinEmb FinPlace Place Unram IsInertia IsFrobenius frobeniusAt psum)
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

abbrev padAV (v : FinEmb K p) : AbsoluteValue K ℝ := FinPlace.av ⟨p, v⟩

abbrev cpRes (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ResidueField (cpInt p)

abbrev cpRed (p : Nat.Primes) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  residue (cpInt p)

lemma cpRed_zero (x : cpInt p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    cpRed p x = 0 ↔ ‖(x : Cp p)‖ < 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [residue_eq_zero_iff, ← not_iff_not, notMem_maximalIdeal, not_lt]
  constructor
  · rintro ⟨u, rfl⟩
    let y : cpInt p := ↑(u⁻¹)
    calc
      (1 : ℝ) = ‖(↑((↑u : cpInt p) * y) : Cp p)‖ := by simp [y]
      _ ≤ _ := by
        change ‖(↑(↑u : cpInt p) : Cp p) * y‖ ≤ _
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) y.2
  · intro hx
    refine isUnit_iff_exists_inv.mpr ⟨⟨(x : Cp p)⁻¹, by
      show ‖(x : Cp p)⁻¹‖ ≤ 1
      rw [norm_inv]; exact inv_le_one_of_one_le₀ hx⟩, Subtype.ext ?_⟩
    exact mul_inv_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans_le hx))

lemma cpRed_eq (x y : cpInt p) :
    letI : Fact p.val.Prime := ⟨p.property⟩
    cpRed p x = cpRed p y ↔ ‖(x : Cp p) - y‖ < 1 := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [← sub_eq_zero, ← map_sub, cpRed_zero]; rfl

lemma cpRes_charP (p : Nat.Primes) : CharP (cpRes p) p.val := by
  haveI : Fact p.val.Prime := ⟨p.property⟩
  rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast (cpRed p), cpRed_zero]
  simpa using cp_p_lt p

private lemma finRad_ne' (s : Finset Nat.Primes) : finRad s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => by exact_mod_cast q.prop.ne_zero

private lemma weak_int' (b : FinEmb K p → K) (hb : ∀ v w, padAV v = padAV w → b v = b w)
    (h : ∀ v : FinEmb K p, letI : Fact p.val.Prime := ⟨p.property⟩; ‖v (b v)‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ v : FinEmb K p, 0 < r v) :
    ∃ x : 𝓞 K, ∀ v : FinEmb K p, letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x - v (b v)‖ < r v := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  let t (v : FinPlace K) := if hv : v.1 = p then b (hv ▸ v.2) else 0
  let s (v : FinPlace K) := if hv : v.1 = p then min (r (hv ▸ v.2)) 1 else 1
  obtain ⟨x, hx, hx'⟩ := weak_finite {p} t (by
    rintro ⟨q, v⟩ ⟨u, w⟩ hq hu he
    simp at hq hu; subst q u; simpa [t] using hb v w he)
    s (by intro v; unfold s; split <;> simp [hr])
  have hv (v : FinEmb K p) : ‖v x - v (b v)‖ < r v ∧ ‖v x - v (b v)‖ < 1 := by
    simpa [FinPlace.av, Place.fin_abs, t, s] using hx ⟨p, v⟩ (by simp)
  refine ⟨⟨x, integral_of_fin fun q w => ?_⟩, fun v => (hv v).1⟩
  haveI : Fact q.val.Prime := ⟨q.property⟩
  by_cases hq : q = p
  · subst q
    rw [← sub_add_cancel (w x) (w (b w))]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hv w).2.le (h w))
  · exact hx' ⟨_, w⟩ (by simpa)

private lemma weak_single' (v : FinEmb K p) (x : K)
    (hx : letI : Fact p.val.Prime := ⟨p.property⟩; ‖v x‖ ≤ 1)
    (r : FinEmb K p → ℝ) (hr : ∀ w, 0 < r w) :
    ∃ y : 𝓞 K,
      (∀ w : FinEmb K p, padAV w = padAV v →
        letI : Fact p.val.Prime := ⟨p.property⟩; ‖w y - w x‖ < r w) ∧
      ∀ w : FinEmb K p, padAV w ≠ padAV v →
        letI : Fact p.val.Prime := ⟨p.property⟩; ‖w y‖ < r w := by
  classical
  haveI : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨y, hy⟩ := weak_int' (fun w => if padAV w = padAV v then x else 0)
    (by intros _ _ h; rw [h]) (by
      intro w; split
      · rename_i h; change padAV w x ≤ 1; rw [h]; exact hx
      · simp) r hr
  exact ⟨y, fun w h => by simpa [h] using hy w, fun w h => by simpa [h] using hy w⟩

def cpIntEmb (v : FinEmb K p) : 𝓞 K →+* cpInt p :=
  (v.comp (algebraMap _ _)).codRestrict _ (finEmb_norm_le_one v)

def cpResEmb (v : FinEmb K p) : 𝓞 K →+* cpRes p := (cpRed p).comp (cpIntEmb v)

def padCenter (v : FinEmb K p) : Ideal (𝓞 K) := RingHom.ker (cpResEmb v)

lemma mem_padCenter (v : FinEmb K p) (x : 𝓞 K) : x ∈ padCenter v ↔ ‖v x‖ < 1 :=
  cpRed_zero (cpIntEmb v x)

lemma cpResEmb_eq (v : FinEmb K p) (x y : 𝓞 K) :
    cpResEmb v x = cpResEmb v y ↔ ‖v x - v y‖ < 1 :=
  cpRed_eq _ _

def padBase (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

lemma padBase_ne (p : Nat.Primes) : padBase p ≠ ⊥ := by simp [padBase, p.prop.ne_zero]

local instance (p : Nat.Primes) : (padBase p).IsMaximal := by
  apply Ideal.IsPrime.isMaximal _ (padBase_ne p)
  have h := Nat.prime_iff_prime_int.mp p.prop
  exact (Ideal.span_singleton_prime h.ne_zero).mpr h

local instance (v : FinEmb K p) : (padCenter v).LiesOver (padBase p) :=
  ⟨by ext x; simp [padBase, Ideal.mem_span_singleton, mem_padCenter, cp_norm_int_lt]⟩

lemma padCenter_ne (v : FinEmb K p) : padCenter v ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (padBase_ne p) _

local instance (v : FinEmb K p) : (padCenter v).IsMaximal :=
  Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)

lemma padCenter_eq {v w : FinEmb K p} : padCenter v = padCenter w ↔ padAV v = padAV w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨y, hy, hy'⟩ := weak_single' w 1 (by simp) (fun _ => 1) (by simp)
    have hm : y ∈ padCenter w := h ▸ (mem_padCenter v y).mpr (hy' v hn)
    have a : cpResEmb w y = cpResEmb w 1 := (cpResEmb_eq ..).mpr (hy w rfl)
    have b : cpResEmb w y = 0 := hm
    simp [a] at b
  · intro h; ext x; rw [mem_padCenter, mem_padCenter]
    exact iff_of_eq (congrArg (fun (u : AbsoluteValue K ℝ) => u x < 1) h)

lemma padCongr_norm {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1) : padAV w = padAV v := by
  rw [← padCenter_eq]; ext x
  have e : cpResEmb w x = cpResEmb v x ^ n := by
    rw [← map_pow, cpResEmb, cpResEmb, RingHom.comp_apply, RingHom.comp_apply, cpRed_eq]
    change ‖w x - v (↑(x ^ n) : K)‖ < 1
    simpa using h x
  change cpResEmb w x = 0 ↔ cpResEmb v x = 0
  simp [e, hn]

lemma padCongr_ext {v w : FinEmb K p} {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : 𝓞 K, ‖w x - v x ^ n‖ < 1)
    (x : K) (hx : ‖v x‖ ≤ 1) :
    ‖w x - v x ^ n‖ < 1 := by
  have e := padCongr_norm hn h
  obtain ⟨y, hy, _⟩ := weak_single' v x hx (fun _ => 1) (by simp)
  let a : cpInt p := ⟨v x, hx⟩
  let b : cpInt p := ⟨w x, show padAV w x ≤ 1 by rw [e]; exact hx⟩
  have h₁ := (cpRed_eq (cpIntEmb v y) a).mpr (hy v rfl)
  have h₂ := (cpRed_eq (cpIntEmb w y) b).mpr (hy w e)
  apply (cpRed_eq b (a ^ n)).mp
  rw [map_pow, ← h₁, ← h₂, ← map_pow, cpRed_eq]
  exact h y

local instance (p : Nat.Primes) : CharP (cpRes p) p.val := cpRes_charP p

abbrev padTwist (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p := v.comp σ

abbrev padInertia (v : FinEmb K p) : Subgroup Gal(K/ℚ) :=
  Ideal.inertia _ (padCenter v)

abbrev padE (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).ramificationIdxIn (𝓞 K)
abbrev padF (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :=
  (padBase p).inertiaDegIn (𝓞 K)

lemma padBase_card (p : Nat.Primes) : Nat.card (ℤ ⧸ padBase p) = p.val := by
  haveI : NeZero p.val := ⟨p.prop.ne_zero⟩
  exact (Nat.card_congr (Int.quotientSpanNatEquivZMod p.val).toEquiv).trans (Nat.card_zmod p.val)

lemma padAV_smul_pow (v : FinEmb K p) (σ : Gal(K/ℚ)) (n : ℕ) (hn : n ≠ 0) :
    (∀ x : 𝓞 K, σ • x - x ^ n ∈ padCenter v) ↔ (∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ n‖ < 1) := by
  simp only [mem_padCenter]
  change (∀ x : 𝓞 K, ‖v (σ x - (x : K) ^ n)‖ < 1) ↔ _
  simp only [map_sub, map_pow]
  constructor
  · intro h; exact padCongr_ext (w := padTwist v σ) hn h
  · intro h x; exact h x (finEmb_norm_le_one ..)

lemma mem_padInertia (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    σ ∈ padInertia v ↔ IsInertia v σ := by
  change (∀ x : 𝓞 K, σ • x - x ∈ padCenter v) ↔ _
  unfold IsInertia
  simpa only [pow_one] using padAV_smul_pow v σ 1 one_ne_zero

lemma pad_isFrob (v : FinEmb K p) (σ : Gal(K/ℚ)) :
    IsFrobenius v σ ↔ IsArithFrobAt ℤ σ (padCenter v) := by
  unfold IsArithFrobAt AlgHom.IsArithFrobAt
  rw [← Ideal.over_def _ (padBase p), padBase_card]
  exact (padAV_smul_pow v σ _ p.prop.ne_zero).symm

scoped instance (v : FinEmb K p) : Finite (𝓞 K ⧸ padCenter v) :=
  Ring.HasFiniteQuotients.finiteQuotient (padCenter_ne v)

variable [IsGalois ℚ K]

lemma card_padInertia (v : FinEmb K p) : Nat.card (padInertia v) = padE K p :=
  Ideal.card_inertia_eq_ramificationIdxIn _ _

lemma unram_iff_padE : Unram K p ↔ padE K p = 1 := by
  rw [Unram, not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp p.prop),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  change (∀ P : Ideal (𝓞 K), ∀ [P.IsPrime], P.LiesOver (padBase p) → _) ↔ _
  constructor
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (FinEmb K p))
    exact (Ideal.ramificationIdxIn_eq_ramificationIdx _ (padCenter v) Gal(K/ℚ)).trans
      (h _ inferInstance)
  · intro h P _ _
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (padBase p) P Gal(K/ℚ)]; exact h

lemma unram_iff_inertia (v : FinEmb K p) :
    Unram K p ↔ ∀ σ, IsInertia v σ → σ = 1 := by
  rw [unram_iff_padE, ← card_padInertia v, Subgroup.card_eq_one, Subgroup.eq_bot_iff_forall]
  simp only [mem_padInertia]

lemma pad_frob_spec (v : FinEmb K p) : IsFrobenius v (frobeniusAt v) := by
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) (padCenter v)
  exact Classical.epsilon_spec ⟨σ, (pad_isFrob ..).mpr hσ⟩

lemma pad_frob_iter (v : FinEmb K p) (n : ℕ) (x : 𝓞 K) :
    Ideal.Quotient.mk (padCenter v) (frobeniusAt v ^ n • x) =
      Ideal.Quotient.mk (padCenter v) x ^ p.val ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (frobeniusAt v), mul_smul, pow_succ, pow_mul, ← ih, ← map_pow,
      Ideal.Quotient.eq]
    exact (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) _

lemma padF_pos : 0 < padF K p := Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K/ℚ))

lemma padCenter_card (v : FinEmb K p) :
    Nat.card (𝓞 K ⧸ padCenter v) = p.val ^ padF K p := by
  unfold padF
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ (padCenter v) Gal(K/ℚ), ← padBase_card p]
  exact (Ideal.cardQuot_pow_inertiaDeg (padBase p) (padCenter v)).symm

open Polynomial in
lemma powFixed_bound {R : Type*} [Field R] (q : ℕ) (hq : 1 < q)
    (h : ∀ x : R, x ^ q = x) : Finite R ∧ Nat.card R ≤ q := by
  classical
  let f : R[X] := X ^ q - X
  have hcover (x : R) : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots (Polynomial.X_pow_sub_X_ne_zero hq)]
    simp [IsRoot.def, h]
  let : Fintype R := ⟨_, hcover⟩
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  exact le_trans (Multiset.toFinset_card_le _) ((card_roots' f).trans
    (Polynomial.natDegree_X_pow_sub_X hq).le)

lemma exists_integral_primitive (K : Type*) [Field K] [NumberField K] :
    ∃ t : 𝓞 K, (t : K) ≠ 0 ∧ ℚ⟮(t : K)⟯ = ⊤ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  by_cases h : a = 0
  · exact ⟨1, by simp, top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
  obtain ⟨n, hn, hi⟩ := integral_multiple a
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  refine ⟨⟨_, hi⟩, mul_ne_zero hn' h, ?_⟩
  change ℚ⟮(n : K) * a⟯ = ⊤
  apply top_unique
  rw [← ha, adjoin_simple_le_iff]
  simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n : K) * a)) (intCast_mem _ n)

lemma center_of_large (x : 𝓞 K) (h : ∀ σ : Arch K, 1 < ‖σ x‖) :
    ∃ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ < 1 := by
  by_contra! hn
  have hz := psum_log (x : K)
  rw [psum_finite ∅] at hz
  · rw [Finset.sum_empty, add_zero] at hz
    exact (div_pos (Finset.sum_pos (fun σ _ => log_pos (h σ)) Finset.univ_nonempty)
      (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K)))).ne' hz
  · intro p _ v
    simp only [Place.fin_abs, (finEmb_norm_le_one v x).antisymm (hn p v), log_one]

lemma center_outside (t : 𝓞 K) (ht : (t : K) ≠ 0) (s : Finset Nat.Primes) :
    ∃ (p : Nat.Primes), p ∉ s ∧ ∃ (v : FinEmb K p) (m : ℤ), cpResEmb v ((m : 𝓞 K) * t) = 1 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ σ : Arch K, 2 < n * ‖σ (finRad s * t)‖ := by
    rw [eventually_all]
    intro σ
    have hp : 0 < ‖σ (finRad s * t)‖ :=
      norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne' s) ht))
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
  obtain ⟨n, hn⟩ := h.exists
  let m := (n : ℤ) * finRad s
  obtain ⟨p, v, hv⟩ := center_of_large ((m : 𝓞 K) * t - 1) (by
    intro σ
    change 1 < ‖σ ((m : K) * t - 1)‖
    rw [map_sub, map_one]
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    simp only [m, Int.cast_mul, Int.cast_natCast, mul_assoc, norm_one]
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    linarith [hn σ])
  have hz : cpResEmb v ((m : 𝓞 K) * t - 1) = 0 := (mem_padCenter ..).mpr hv
  rw [map_sub, map_one, sub_eq_zero] at hz
  refine ⟨p, fun hp => ?_, v, m, hz⟩
  have h : (p.val : ℤ) ∣ m := dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
  have : CharP (cpRes p) p.val := cpRes_charP p
  have : (m : cpRes p) = 0 := (CharP.intCast_eq_zero_iff _ p.val m).mpr h
  simp [this] at hz

lemma cofinite_prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h : ∀ᶠ m in cofinite, n < m := by simp [eventually_cofinite]; exact Set.finite_Iic _
  exact Subtype.val_injective.tendsto_cofinite.eventually h

lemma exists_frob_trivial (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ v : FinEmb K p, frobeniusAt v = 1 := by
  obtain ⟨t, hne, ht⟩ := exists_integral_primitive K
  have h : ∀ᶠ p in cofinite, ∀ (σ : Gal(K/ℚ)) (v : FinEmb K p),
      cpResEmb v (σ • t) = cpResEmb v t → σ = 1 := by
    rw [eventually_all]
    intro σ
    by_cases e : σ t = t
    · have h := (Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
          (t : K) σ.toAlgHom).mp ht (1 : K →ₐ[ℚ] K) e
      have : σ = 1 := by ext x; exact DFunLike.congr_fun h x
      simp [this]
    · have h := cofinite_abs_eq_one (sub_ne_zero.mpr e)
      rw [cofinite_place, cofinite_finPlace] at h
      filter_upwards [h] with p hp v he
      exfalso; apply (cpResEmb_eq _ _ _ |>.mp he).ne
      exact (map_sub v _ _) ▸ hp v
  obtain ⟨s, hs⟩ := out_finset ((cofinite_prime_gt n).and h)
  obtain ⟨p, hp, v, m, hm⟩ := center_outside t hne s
  refine ⟨p, (hs p hp).1, v, (hs p hp).2 _ v ?_⟩
  let x := (m : 𝓞 K) * t
  have he : cpResEmb v (frobeniusAt v • x - x ^ p.val) = 0 :=
    (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) x
  rw [map_sub, sub_eq_zero, map_pow, hm, one_pow] at he
  have em : frobeniusAt v • (m : 𝓞 K) = (m : 𝓞 K) :=
    map_intCast (MulSemiringAction.toAlgHom ℤ _ (frobeniusAt v)) m
  simp only [x, smul_mul', em, map_mul, map_intCast] at he hm
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ one_ne_zero)) (he.trans hm.symm)

lemma exists_split_galois (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  obtain ⟨p, hp, v, hv⟩ := exists_frob_trivial K n
  haveI : (padCenter v).IsMaximal :=
    Ideal.IsPrime.isMaximal (RingHom.ker_isPrime _) (padCenter_ne v)
  haveI : NeZero p.val := ⟨p.prop.ne_zero⟩
  letI : Field (𝓞 K ⧸ padCenter v) := Ideal.Quotient.field _
  letI : Fintype (𝓞 K ⧸ padCenter v) := Fintype.ofFinite _
  let q : 𝓞 K →+* (𝓞 K ⧸ padCenter v) := Ideal.Quotient.mk _
  have : CharP (𝓞 K ⧸ padCenter v) p.val := by
    rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [mem_padCenter] using cp_p_lt p
  have hcard : Nat.card (𝓞 K ⧸ padCenter v) = p.val := by
    apply le_antisymm
    · refine (powFixed_bound _ p.prop.one_lt ?_).2
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      simpa [hv] using (pad_frob_iter v 1 x).symm
    · rw [padCenter_card v]
      exact Nat.le_self_pow padF_pos.ne' _
  let e := ZMod.ringEquiv (𝓞 K ⧸ padCenter v) (n := p.val)
    (by simpa [Nat.card_eq_fintype_card] using hcard)
  let ρ := e.symm.toRingHom.comp q
  refine ⟨p, hp, v, ρ, fun x => ?_⟩
  have he : q x = q (ρ x).val := by
    apply e.symm.injective
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
    rfl
  generalize (ρ x).val = r at he ⊢
  have hr : ((r : 𝓞 K) : K) = r := map_natCast (algebraMap _ _) _
  have h := (mem_padCenter ..).mp (Ideal.Quotient.eq.mp he)
  change ‖v (↑x - ((r : 𝓞 K) : K))‖ < 1 at h
  rwa [hr, map_sub, map_natCast] at h

end Conjectures.Bsd.ShowCurtain.PlaceSplit

end
end PlaceSplit

section FixedDefs

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Corrected `scriptGFixed` (`Module.finrank ℚ D.K`, matching `OAI/.../Fs/Branch.lean:28`)
and corrected `SquareFull.CoreFixed` / `SquareFull.DenseFixed` / `SquareFull.TieFixed` /
`ShowTheoryUpstreamFixed` (replacing the buggy `ClosureShaAvImpossibleV1.scriptG`),
plus an exact equivalence `stampEquiv` between `ShaAvImpossibleV1.Stamp` and
`ShowTheoryParts.Stamp`.
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaInitialV2.W6

/-- Verbatim upstream `Script.g` (`OAI/NumberTheory/ShaFiniteness/Fs/Branch.lean:28`),
fixing the `+ Real.log (1 + Real.exp 1)` bug in `ClosureShaAvImpossibleV1.scriptG`. -/
def scriptGFixed (D : Script) : ℝ :=
  (Module.finrank ℚ D.K : ℝ)

theorem scriptGFixed_pos (D : Script) : 0 < scriptGFixed D :=
  Nat.cast_pos.mpr Module.finrank_pos

theorem card_br_eq_scriptGFixed (D : Script) :
    (Fintype.card D.Br : ℝ) = scriptGFixed D := by
  rw [scriptGFixed, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem one_div_scriptGFixed_le_weight (D : Script) {p : Nat.Primes} (v : VPlace D.K p) :
    1 / scriptGFixed D ≤ VPlaceWeight v := by
  rw [VPlaceWeight]
  have hcard : (Nat.card (FinEmb D.K p) : ℝ) = scriptGFixed D := by
    rw [scriptGFixed]
    have h := NumberField.Embeddings.card D.K (Cp p)
    have h2 : Nat.card (D.K →+* Cp p) = Module.finrank ℚ D.K :=
      (@Nat.card_eq_fintype_card (D.K →+* Cp p) (NumberField.Embeddings.instFintypeRingHom D.K (Cp p))).trans h
    exact_mod_cast h2
  have hne : Nonempty {w : FinEmb D.K p // VPlace.mk w = v} := ⟨⟨VPlaceRep v, Quotient.out_eq v⟩⟩
  rw [hcard]
  refine div_le_div_of_nonneg_right ?_ (scriptGFixed_pos D).le
  exact_mod_cast Nat.card_pos

/-- Exact conversion `ShaAvImpossibleV1.Stamp → ShowTheoryParts.Stamp`. -/
def stampToParts (s : Stamp) : ShowTheoryParts.Stamp where
  a := s.a
  b := s.b
  pos := s.pos
  lt := s.lt
  t := s.t
  t_pos := s.t_pos
  b_le := s.b_le

/-- Exact conversion `ShowTheoryParts.Stamp → ShaAvImpossibleV1.Stamp`. -/
def partsToStamp (s : ShowTheoryParts.Stamp) : Stamp where
  a := s.a
  b := s.b
  pos := s.pos
  lt := s.lt
  t := s.t
  t_pos := s.t_pos
  b_le := s.b_le

/-- Equivalence preserving every band/stamp metric verbatim. -/
def stampEquiv : Stamp ≃ ShowTheoryParts.Stamp where
  toFun := stampToParts
  invFun := partsToStamp
  left_inv s := by cases s with | mk b t ht hb => cases b; rfl
  right_inv s := by cases s with | mk b t ht hb => cases b; rfl

@[simp] theorem stampToParts_a (s : Stamp) : (stampToParts s).a = s.a := rfl
@[simp] theorem stampToParts_b (s : Stamp) : (stampToParts s).b = s.b := rfl
@[simp] theorem stampToParts_t (s : Stamp) : (stampToParts s).t = s.t := rfl
@[simp] theorem stampToParts_ell (s : Stamp) : (stampToParts s).ell = s.toBand.ell := rfl
@[simp] theorem stampToParts_width (s : Stamp) : (stampToParts s).width = s.width := rfl
@[simp] theorem stampToParts_nu (s : Stamp) : (stampToParts s).nu = s.nu := rfl
@[simp] theorem stampToParts_rate (s : Stamp) : (stampToParts s).rate = s.rate := rfl

theorem stamp_width_pos (s : Stamp) : 0 < s.width := mul_pos s.t_pos s.toBand.ell_pos
theorem stamp_nu_pos (s : Stamp) : 0 < s.nu := mul_pos s.t_pos s.toBand.mu_pos
theorem stamp_rate_pos (s : Stamp) : 0 < s.rate := div_pos (stamp_nu_pos s) (stamp_width_pos s)
theorem stamp_rate_mul (s : Stamp) : s.rate * s.width = s.nu :=
  div_mul_cancel₀ _ (stamp_width_pos s).ne'

theorem stamp_rate_le_inv_a (s : Stamp) : s.rate ≤ s.a⁻¹ :=
  (stampToParts s).rate_le_inv_a

theorem stamp_tiles_toParts {t a b : ℝ} {l : List Stamp}
    (h : StampTiles t a b l) :
    ShowTheoryParts.Stamp.Tiles t a b (l.map stampToParts) := by
  induction l generalizing a with
  | nil => exact h
  | cons s l ih => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- Convert a `ShaAvImpossibleV1.Menu` to a `ShowTheoryParts.Menu` when it contains all stamps. -/
def menuToParts (_M : Menu) (_hall : ∀ s : Stamp, s ∈ _M) : ShowTheoryParts.Menu :=
  ⟨Set.univ, fun _ => trivial⟩

theorem menuToParts_all (M : Menu) (hall : ∀ s : Stamp, s ∈ M) :
    ∀ s : ShowTheoryParts.Stamp, s ∈ menuToParts M hall := fun _ => trivial

/-- Corrected `SquareFull.Core` using `scriptGFixed D = Module.finrank ℚ D.K`. -/
structure CoreFixed {D : Script} [TapeTheoryFull] (S : SquareFull D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop where
  adm {X} : Good X → S.tape.Adm X
  bot : Good ⊥
  top : Good ⊤
  grade {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : Op.Good D.n T) :
    Good (X ⊓ (S.tape.act T).comap Y) ∧ Good ((S.tape.act T).map X ⊔ Y)
  show_grade (s) {X Y} (hx : Good X) (hy : Good Y) {T : D.R} (h : Op.Good D.n T) :
    view s (X ⊓ (S.tape.act T).comap Y) =
      view s X ⊓ ((S.slot s).vert T).comap (view s Y) ∧
    view s ((S.tape.act T).map X ⊔ Y) =
      ((S.slot s).vert T).map (view s X) ⊔ view s Y
  split (s) {X} : Good X → (S.slot s).Split (view s X)
  len_branch (s br) {X} : Good X →
    len ((S.slot s).branch br (view s X)) = s.val.width / scriptGFixed D * len X
  cal_branch (s br) {X} : Good X →
    (S.slot s).Cal ((S.slot s).branch br (view s X))

/-- Corrected `SquareFull.Dense` extending `CoreFixed` and `SquareFull.Kernel`. -/
structure DenseFixed {D : Script} [TapeTheoryFull] (S : SquareFull D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends CoreFixed S Good view, S.Kernel Good where
  small {X} : Good X → S.tape.Small X
  hits {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good)
    (w : ℝ) (hw : 0 ≤ w) :
    ∃ X, Good X ∧ S.tape.Opt B w X ∧ ∀ s, (S.ev s w).map (S.tape.sol B w) ≤ view s X

/-- Corrected `SquareFull.Tie` extending `CoreFixed` and `SquareFull.Kernel`. -/
structure TieFixed {D : Script} [TapeTheoryFull] (S : SquareFull D) (Good : S.tape.Cut → Prop)
    (view : ∀ s, S.tape.Cut → (S.slot s).obj.Cut) : Prop
    extends CoreFixed S Good view, S.Kernel Good where
  closed : IsClosed {X | Good X}
  dense {X} : Good X → X ∈ closure {Y | Good Y ∧ S.tape.Small Y}
  good_hn {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (w) :
    Good (S.tape.hn B w)
  ev_le {B : S.tape.Hist} (ha : B.Active) (hb : B.On Good) (s w) :
    (S.ev s w).map (S.tape.sol B w) ≤ view s (S.tape.hn B w)

/-- Corrected `ShowTheoryUpstream` targeting `DenseFixed`. -/
class ShowTheoryUpstreamFixed [TapeTheoryFull] : Prop where
  dense {D : Script} {S : SquareFull D} (h : ShowUpstreamFull S) :
    DenseFixed S (SquareFull.Frugal S S.tape) (fun s X => SquareFull.scene S (S.tape.sat X) s)

end Conjectures.Bsd.ShowCurtain

end
end FixedDefs

section WcBundleCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

WC bundle calculus (`Spec.bar_*`, `trace_*`, `Rebate`, `Neutral`, `Continuity`,
`Substantial`, `detect`, `Quote`, `Quote.gain`, `Quote.gain_primes`) anchored directly
on `Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle`.

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Bundle/WC/{Spec,Neutral,Action,Rebate,Continuity,Quote}.lean
- OAI/NumberTheory/ShaFiniteness/Initial/Fuse/Detect.lean
- OAI/NumberTheory/ShaFiniteness/Initial/Area/Gain.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShowCurtain

open Filter Topology
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.WC
open Conjectures.Bsd.ShaAvImpossibleV1.WC.Bundle
open Conjectures.Bsd.ShaAvImpossibleV1.Stage
open Conjectures.Bsd.ShaAvImpossibleV1.Stage.Obj
open Conjectures.Bsd.ShaAvImpossibleV1.Tower

section WcHelpers

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

/-! ## 1. Basic `Bundle` degree/trace/modify helpers -/

theorem wc_deg_top (A : W.Bundle) : A.deg ⊤ = ↑A.mass :=
  (Bundle.good_top A).price

theorem wc_good_bot (A : W.Bundle) : A.Good ⊥ := by
  rw [Bundle.Good, Bundle.deg_bot]; exact WithBot.coe_ne_bot

theorem wc_neutral_bot (A : W.Bundle) : A.Neutral ⊥ :=
  Bundle.deg_bot A

theorem wc_price_bot (A : W.Bundle) : A.price ⊥ = 0 :=
  Bundle.price_eq A (Bundle.deg_bot A)

theorem wc_price_top (A : W.Bundle) : A.price ⊤ = A.mass := rfl

theorem wc_len_trace (A : W.Bundle) (v : V) {d : ℝ} (hd : 0 ≤ d) (X : A.obj.Cut) :
    len (A.trace v d X) = len X * d := by
  change len ((A.red v X).cut (A.base v) ((A.base v).down d)) = _
  rw [Tower.Sub.len_cut_down _ _ hd, W.unit v, one_mul, A.rank_red v X, mul_comm]

theorem wc_trace_mono (A : W.Bundle) (v : V) (d : ℝ) : Monotone (A.trace v d) :=
  fun _ _ h => Tower.Sub.cut_mono (A.red_mono v h) _ _

theorem wc_trace_top (A : W.Bundle) (v : V) (d : ℝ) : A.trace v d ⊤ = ⊤ := by
  change (A.red v ⊤).cut (A.base v) ((A.base v).down d) = ⊤
  rw [A.red_top v]
  exact top_unique fun z _ => by
    obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ z
    exact Tower.Sub.mem_cut.mpr ⟨x, trivial, rfl⟩

theorem wc_trace_bot (A : W.Bundle) (v : V) (d : ℝ) : A.trace v d ⊥ = ⊥ := by
  change (A.red v ⊥).cut (A.base v) ((A.base v).down d) = ⊥
  rw [A.red_bot v]
  refine le_bot_iff.mp fun z hz => ?_
  obtain ⟨x, hx, rfl⟩ := Tower.Sub.mem_cut.mp hz
  change x.1 = 0 at hx
  exact (Tower.Lat.cls_eq_zero ..).mpr (by rw [hx]; exact zero_mem _)

theorem wc_deg_modify_sum (A : W.Bundle) (L : A.Bases)
    (hl : ∀ᶠ v in cofinite, L v = A.base v)
    (F : Finset V) (hz : ∀ v ∉ F, L v = A.base v) (U : A.obj.Cut) :
    (A.modify L hl).deg U = A.deg U + ↑(∑ v ∈ F, wt v * (A.red v U).idx (L v) (A.base v)) := by
  have hfin : ∀ᶠ v in cofinite, (A.red v U).idx (L v) (A.coat.origin v) =
      (A.red v U).idx (A.base v) (A.coat.origin v) + (A.red v U).idx (L v) (A.base v) :=
    Eventually.of_forall fun v => by rw [add_comm, Tower.Sub.idx_add]
  have hs1 : (Function.support fun v => wt v * (A.red v U).idx (A.base v) (A.coat.origin v)).Finite :=
    (mem_cofinite.mp (A.coat.near.mono fun v hv => by simp [hv, Tower.Sub.idx_self]))
  have hs2 : (Function.support fun v => wt v * (A.red v U).idx (L v) (A.base v)).Finite :=
    (mem_cofinite.mp (hl.mono fun v hv => by simp [hv, Tower.Sub.idx_self]))
  have hsum : (∑ᶠ v, wt v * (A.red v U).idx (L v) (A.coat.origin v)) =
      (∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v)) +
      (∑ᶠ v, wt v * (A.red v U).idx (L v) (A.base v)) := by
    rw [← finsum_add_distrib hs1 hs2]
    exact finsum_congr fun v => by rw [← mul_add, add_comm ((A.red v U).idx (A.base v) _), Tower.Sub.idx_add]
  have hF : (∑ᶠ v, wt v * (A.red v U).idx (L v) (A.base v)) =
      ∑ v ∈ F, wt v * (A.red v U).idx (L v) (A.base v) :=
    finsum_eq_sum_of_support_subset _ fun v hv => by
      by_contra hnot
      exact hv (by simp [hz v hnot, Tower.Sub.idx_self])
  change W.d A.coat.label U + ↑(∑ᶠ v, wt v * (A.red v U).idx (L v) (A.coat.origin v)) =
    (W.d A.coat.label U + ↑(∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v))) + _
  rw [hsum, hF, WithBot.coe_add, add_assoc]

theorem wc_deg_modify (A : W.Bundle) (L : A.Bases)
    (hl : ∀ᶠ v in cofinite, L v = A.base v) (U : A.obj.Cut) :
    (A.modify L hl).deg U = A.deg U + ↑(∑ᶠ v, wt v * (A.red v U).idx (L v) (A.base v)) := by
  have hs1 : Function.HasFiniteSupport (fun v => wt v * (A.red v U).idx (A.base v) (A.coat.origin v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      A.coat.near.mono fun v hv => by rw [hv, Tower.Sub.idx_self, mul_zero]
  have hs2 : Function.HasFiniteSupport (fun v => wt v * (A.red v U).idx (L v) (A.base v)) :=
    show ∀ᶠ v in cofinite, _ = 0 from
      hl.mono fun v hv => by rw [hv, Tower.Sub.idx_self, mul_zero]
  change W.d A.coat.label U + ↑(∑ᶠ v, wt v * (A.red v U).idx (L v) (A.coat.origin v)) =
    (W.d A.coat.label U + ↑(∑ᶠ v, wt v * (A.red v U).idx (A.base v) (A.coat.origin v))) + _
  rw [add_assoc, ← WithBot.coe_add, ← finsum_add_distrib hs1 hs2]
  exact congrArg (_ + ·) (congrArg _ (finsum_congr fun v => by
    rw [← mul_add, add_comm, Tower.Sub.idx_add]))

theorem wc_mass_modify_sum (A : W.Bundle) (L : A.Bases)
    (hl : ∀ᶠ v in cofinite, L v = A.base v)
    (F : Finset V) (hz : ∀ v ∉ F, L v = A.base v) :
    (A.modify L hl).mass = A.mass + ∑ v ∈ F, wt v * (L v).idx (A.base v) := by
  apply Bundle.price_eq
  rw [show (A.modify L hl).deg ⊤ = A.deg ⊤ + ↑(∑ v ∈ F, wt v * (A.red v ⊤).idx (L v) (A.base v))
    from wc_deg_modify_sum A L hl F hz ⊤, wc_deg_top, WithBot.coe_add]
  simp only [A.red_top, Tower.Sub.idx_top]

theorem wc_fee_modify_iff {A B : W.Bundle} {L : A.Bases} {K : B.Bases}
    {hl : ∀ᶠ v in cofinite, L v = A.base v} {hk : ∀ᶠ v in cofinite, K v = B.base v}
    {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (h : ∀ v, (L v = A.base v ∧ K v = B.base v) ∨
      ∃ g, A.Spec B f v g ∧ g.Sends (L v) (K v)) :
    (A.modify L hl).Fee (B.modify K hk) f k ↔ A.Fee B f k := by
  let P : (A.prod B).Bases := fun v => (L v).prod (K v)
  have hp : ∀ᶠ v in cofinite, P v = (A.prod B).base v :=
    (hl.and hk).mono fun _ hv => congrArg₂ Tower.Lat.prod hv.1 hv.2
  have he : ∀ v, ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v) =
      (A.red v ⊤).idx (L v) (A.base v) := fun v => by
    rcases h v with ⟨h1, h2⟩ | ⟨g, hs, hg⟩
    · have hp_eq : P v = (A.prod B).base v := congrArg₂ Tower.Lat.prod h1 h2
      rw [hp_eq, h1, Tower.Sub.idx_self, Tower.Sub.idx_self]
    · have hgraph : (A.prod B).red v f.graph = Tower.Hom.graph g := by
        apply Tower.Sub.ext; rintro ⟨x, y⟩
        exact (hs.sync x y).trans (Tower.Hom.mem_graph g (z := (x, y))).symm
      rw [hgraph, A.red_top, Tower.Sub.idx_top]
      exact Tower.Hom.idx_graph hg hs.sends
  have hL : (A.modify L hl).deg ⊤ = A.deg ⊤ + ↑(∑ᶠ v, wt v * (A.red v ⊤).idx (L v) (A.base v)) :=
    wc_deg_modify A L hl ⊤
  have hR : ((A.modify L hl).prod (B.modify K hk)).deg f.graph =
      (A.prod B).deg f.graph + ↑(∑ᶠ v, wt v * ((A.prod B).red v f.graph).idx (P v) ((A.prod B).base v)) :=
    wc_deg_modify (A.prod B) P hp f.graph
  change (A.modify L hl).deg ⊤ ≤ ((A.modify L hl).prod (B.modify K hk)).deg f.graph + ↑k ↔
    A.deg ⊤ ≤ (A.prod B).deg f.graph + ↑k
  rw [hL, hR]
  simp only [he]
  rw [add_right_comm _ _ (k : WithBot ℝ), WithBot.add_le_add_iff_right WithBot.coe_ne_bot]

theorem wc_fee_modify {A B : W.Bundle} {L : A.Bases} {K : B.Bases}
    {hl : ∀ᶠ v in cofinite, L v = A.base v} {hk : ∀ᶠ v in cofinite, K v = B.base v}
    {f : Obj.Hom A.obj B.obj} {k : ℝ} (hf : A.Fee B f k)
    (q : ∀ v, ∃ g, A.Spec B f v g ∧ g.Sends (L v) (K v)) :
    (A.modify L hl).Fee (B.modify K hk) f k :=
  (wc_fee_modify_iff fun v => Or.inr (q v)).mpr hf

theorem wc_integral_modify_right {A B : W.Bundle} {K : B.Bases}
    {hk : ∀ᶠ v in cofinite, K v = B.base v} {f : Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (q : ∀ v, (A.hot B f v).Sends (A.base v) (K v)) :
    A.Integral (B.modify K hk) f :=
  wc_fee_modify (hl := Eventually.of_forall fun _ => rfl) (hk := hk) hf
    fun v => ⟨_, hf.specialize v, q v⟩

/-! ## 2. Spec & Bar calculus (`Bundle/WC/Spec.lean`, `Action.lean`, `Rebate.lean`) -/

theorem wc_fee_grade {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (hf : A.Fee B f k) (X : A.obj.Cut) (Y : B.obj.Cut) :
    A.deg X + B.deg Y ≤ A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  simpa using hf.rebate X Y ∅ 0 (by simp)

theorem wc_fee_test {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (hf : A.Fee B f k) {v : V} {g : Tower.Hom (A.loc v) (B.loc v)}
    (h : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) :
    A.deg X + B.deg Y + ↑(wt v * h.defect X Y d) ≤
      A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) + ↑k := by
  classical
  simpa using hf.rebate X Y {v} (fun _ => h.defect X Y d)
    (by simpa using (show ∃ g' d', ∃ q : A.Spec B f v g', h.defect X Y d ≤ q.defect X Y d'
      from ⟨g, d, h, le_rfl⟩))

theorem wc_supermod (A : W.Bundle) (X Y : A.obj.Cut) :
    A.deg X + A.deg Y ≤ A.deg (X ⊓ Y) + A.deg (X ⊔ Y) := by
  simpa [Obj.Hom.id_map, Obj.Hom.id_comap] using wc_fee_grade (A.integral_id) X Y

theorem wc_good_inf {A : W.Bundle} {X Y : A.obj.Cut} (hx : A.Good X) (hy : A.Good Y) :
    A.Good (X ⊓ Y) := by
  have h := wc_supermod A X Y
  intro hbot
  rw [hbot, WithBot.bot_add] at h
  have := le_bot_iff.mp h
  rw [WithBot.add_eq_bot] at this
  exact this.elim hx hy

theorem wc_good_sup {A : W.Bundle} {X Y : A.obj.Cut} (hx : A.Good X) (hy : A.Good Y) :
    A.Good (X ⊔ Y) := by
  have h := wc_supermod A X Y
  intro hbot
  rw [hbot, WithBot.add_bot] at h
  have := le_bot_iff.mp h
  rw [WithBot.add_eq_bot] at this
  exact this.elim hx hy

theorem wc_bar_cls {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (r : ℝ) (x) :
    p.bar r ((A.base v).cls _ x) = (B.base v).cls _ ⟨g x, p.sends x.2⟩ :=
  Tower.Hom.win_cls ..

theorem wc_bar_cls_eq_zero {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (r : ℝ) (x) :
    p.bar r ((A.base v).cls _ x) = 0 ↔ g x ∈ (B.base v).down r := by
  rw [wc_bar_cls]
  exact Tower.Lat.cls_eq_zero ..

theorem wc_bar_zero {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) {r : ℝ}
    (h : g.Sends (A.base v) ((B.base v).down r)) : p.bar r = 0 := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ x
  exact (wc_bar_cls_eq_zero p r x).mpr (h x.2)

theorem wc_bar_close {A B : W.Bundle} {f f' : Obj.Hom A.obj B.obj} {v : V}
    {g g' : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (q : A.Spec B f' v g') {r : ℝ}
    (h : (g - g').Sends (A.base v) ((B.base v).down r)) : p.bar r = q.bar r := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ x
  rw [wc_bar_cls, wc_bar_cls]
  exact (Tower.Lat.cls_eq_cls ..).mpr (h x.2)

theorem wc_bar_eq {A B : W.Bundle} {f f' : Obj.Hom A.obj B.obj} {v : V}
    {g g' : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (q : A.Spec B f' v g')
    (e : f = f') (r : ℝ) : p.bar r = q.bar r := by
  subst e; obtain rfl := p.unique q; rfl

theorem wc_bar_comp {A B C : W.Bundle} {f : Obj.Hom A.obj B.obj} {h : Obj.Hom B.obj C.obj}
    {v : V} {g : Tower.Hom (A.loc v) (B.loc v)} {k : Tower.Hom (B.loc v) (C.loc v)}
    (t : B.Spec C h v k) (p : A.Spec B f v g) (r : ℝ) :
    (⟨t.sync.comp p.sync, fun _ hx => t.sends (p.sends hx)⟩ :
      A.Spec C (h.comp f) v (k.comp g)).bar r = (t.bar r).comp (p.bar r) := by
  refine Obj.Hom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ x
  rw [wc_bar_cls]
  change _ = t.bar r (p.bar r ((A.base v).cls _ x))
  rw [wc_bar_cls p r x, wc_bar_cls t r ⟨g x, p.sends x.2⟩]
  rfl

theorem wc_bar_id (A : W.Bundle) (v : V) (d : ℝ) :
    (A.spec_id v).bar d = Obj.id (A.bar v d) := by
  refine Obj.Hom.ext fun z => ?_
  obtain ⟨x, rfl⟩ := (A.base v).cls_surj _ z
  rw [wc_bar_cls]; rfl

theorem wc_bar_map_le {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) {X : A.obj.Cut} {Y : B.obj.Cut}
    (d : ℝ) (h : f.map X ≤ Y) : (p.bar d).map (A.trace v d X) ≤ B.trace v d Y := by
  intro z hz1
  obtain ⟨z, hz2, rfl⟩ := Obj.Hom.mem_map.mp hz1
  obtain ⟨x, hx, rfl⟩ := Tower.Sub.mem_cut.mp hz2
  rw [wc_bar_cls]
  exact Tower.Sub.mem_cut.mpr ⟨⟨g x, p.sends x.2⟩, p.sync.carries h hx, rfl⟩

theorem wc_pass_le {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) :
    (p.bar d).map (A.trace v d X) ⊔ B.trace v d Y ≤ B.trace v d (f.map X ⊔ Y) :=
  sup_le (wc_bar_map_le p d le_sup_left) (wc_trace_mono B v d le_sup_right)

theorem wc_le_stop {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) :
    A.trace v d (X ⊓ f.comap Y) ≤ A.trace v d X ⊓ (p.bar d).comap (B.trace v d Y) :=
  le_inf (wc_trace_mono A v d inf_le_left)
    (((p.bar d).gc _ _).mp (wc_bar_map_le p d ((f.gc _ _).mpr inf_le_right)))

theorem wc_defect_nonneg {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut) (d : ℝ) :
    0 ≤ p.defect X Y d :=
  sub_nonneg.mpr (len_mono (wc_pass_le p X Y d))

theorem wc_defect_eq_gap {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut)
    {d : ℝ} (hd : 0 ≤ d) :
    p.defect X Y d = gap (f.map X) Y * d - gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y) := by
  rw [Bundle.Spec.defect, gap_eq_sup, gap_eq_sup, wc_len_trace B v hd, wc_len_trace B v hd]; ring

theorem wc_defect_eq_stop {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut)
    {d : ℝ} (hd : 0 ≤ d) :
    p.defect X Y d = len (A.trace v d X ⊓ (p.bar d).comap (B.trace v d Y)) -
      len (A.trace v d (X ⊓ f.comap Y)) := by
  rw [wc_defect_eq_gap p X Y hd, Obj.Hom.gap_map, Obj.Hom.gap_map,
    gap_eq, gap_eq, wc_len_trace A v hd, wc_len_trace A v hd]; ring

theorem wc_exact_of_zero {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) (X : A.obj.Cut) (Y : B.obj.Cut)
    {d : ℝ} (hd : 0 ≤ d) (h0 : p.defect X Y d = 0) :
    A.trace v d (X ⊓ f.comap Y) = A.trace v d X ⊓ (p.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X ⊔ Y) = (p.bar d).map (A.trace v d X) ⊔ B.trace v d Y := by
  constructor
  · rw [wc_defect_eq_stop p X Y hd, sub_eq_zero] at h0
    exact eq_of_len_eq (wc_le_stop p X Y d) h0.symm
  · rw [Bundle.Spec.defect, sub_eq_zero] at h0
    exact (eq_of_len_eq (wc_pass_le p X Y d) h0.symm).symm

/-! ## 3. Neutral exactness (`Bundle/WC/Neutral.lean`) -/

private theorem wc_neutral_grade_bundle {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {X : A.obj.Cut} {Y : B.obj.Cut}
    (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := wc_fee_grade hf X Y
  rw [hx, hy, add_zero, WithBot.coe_zero, add_zero] at t
  exact ⟨le_antisymm (ha.le _) (t.trans (add_le_of_nonpos_right (hb.le _))),
         le_antisymm (hb.le _) (t.trans (add_le_of_nonpos_left (ha.le _)))⟩

theorem wc_neutral_defect {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) (d : ℝ) :
    p.defect X Y d = 0 := by
  obtain ⟨hs, hp⟩ := wc_neutral_grade ha hb hf hx hy
  have t := wc_fee_test hf p X Y d
  rw [hx, hy, hs, hp, add_zero, zero_add, zero_add] at t
  have t' : wt v * p.defect X Y d ≤ 0 := by exact_mod_cast t
  exact le_antisymm (nonpos_of_mul_nonpos_right t' (W.pos v)) (wc_defect_nonneg p X Y d)

theorem wc_neutral_trace_grade {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y)
    {d : ℝ} (hd : 0 ≤ d) :
    A.trace v d (X ⊓ f.comap Y) = A.trace v d X ⊓ (p.bar d).comap (B.trace v d Y) ∧
    B.trace v d (f.map X ⊔ Y) = (p.bar d).map (A.trace v d X) ⊔ B.trace v d Y :=
  wc_exact_of_zero p X Y hd (wc_neutral_defect ha hb hf p hx hy d)

theorem wc_neutral_trace_map {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g)
    {X : A.obj.Cut} (hx : A.Neutral X) {d : ℝ} (hd : 0 ≤ d) :
    B.trace v d (f.map X) = (p.bar d).map (A.trace v d X) := by
  simpa [wc_trace_bot] using (wc_neutral_trace_grade ha hb hf p hx (wc_neutral_bot B) hd).2

theorem wc_neutral_trace_comap {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g)
    {Y : B.obj.Cut} (hy : B.Neutral Y) {d : ℝ} (hd : 0 ≤ d) :
    A.trace v d (f.comap Y) = (p.bar d).comap (B.trace v d Y) := by
  simpa [wc_trace_top] using (wc_neutral_trace_grade ha hb hf p ha.top hy hd).1

theorem wc_trace_ker {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) {d : ℝ} (hd : 0 ≤ d) :
    A.trace v d f.ker = (p.bar d).ker := by
  change A.trace v d (f.comap ⊥) = (p.bar d).comap ⊥
  rw [wc_neutral_trace_comap ha hb hf p (wc_neutral_bot B) hd, wc_trace_bot]

theorem wc_trace_range {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable)
    {f : Obj.Hom A.obj B.obj} (hf : A.Integral B f) {v : V}
    {g : Tower.Hom (A.loc v) (B.loc v)} (p : A.Spec B f v g) {d : ℝ} (hd : 0 ≤ d) :
    B.trace v d f.range = (p.bar d).range := by
  change B.trace v d (f.map ⊤) = (p.bar d).map ⊤
  rw [wc_neutral_trace_map ha hb hf p ha.top hd, wc_trace_top]

/-! ## 4. Continuity (`Bundle/WC/Continuity.lean`) -/

theorem wc_dist_cut_red_down (A : W.Bundle) (v : V) (L : (A.loc v).Lat)
    {d : ℝ} (hd : 0 ≤ d) (X Y : A.obj.Cut) :
    dist ((A.red v X).cut L (L.down d)) ((A.red v Y).cut L (L.down d)) ≤ d * dist X Y := by
  let f := fun X => (A.red v X).cut L (L.down d)
  have hmono : Monotone f := fun _ _ h => Tower.Sub.cut_mono (A.red_mono v h) _ _
  have aux : ∀ X Y, gap (f X) (f Y) ≤ d * gap X Y := fun X Y => by
    have h : len (f (X ⊓ Y)) ≤ len (f X ⊓ f Y) :=
      len_mono (le_inf (hmono inf_le_left) (hmono inf_le_right))
    rw [gap_eq, gap_eq]
    apply (sub_le_sub_left h _).trans_eq
    simp only [f, Tower.Sub.len_cut_down _ _ hd, W.unit v, one_mul, A.rank_red v]; ring
  rw [dist_eq_d1, dist_eq_d1, d1, d1, mul_add]
  exact add_le_add (aux X Y) (aux Y X)

theorem wc_continuous_cut_red (A : W.Bundle) (v : V) (L K : (A.loc v).Lat) :
    Continuous (fun X => (A.red v X).cut L K) := by
  obtain ⟨d, hd, h⟩ := ((eventually_ge_atTop 0).and (L.ev_down_le K)).exists
  apply Continuous.congr (f := fun X =>
    (Tower.Lat.trim (le_refl L) h).map ((A.red v X).cut L (L.down d)))
  · apply (Tower.Lat.trim _ h).continuous_map.comp
    apply LipschitzWith.continuous (K := ⟨d, hd⟩)
    exact LipschitzWith.of_dist_le_mul (wc_dist_cut_red_down A v L hd)
  · exact fun X => (A.red v X).rigid.cut_right h

/-! ## 5. Substantial & Detection (`Initial/Fuse/Detect.lean`) -/

def Substantial (A : W.Bundle) (X : A.obj.Cut) : Prop :=
  X ∈ closure {x | A.Good x}

theorem wc_fee_grade_good {A B : W.Bundle} {f : Obj.Hom A.obj B.obj} {k : ℝ}
    (hf : A.Fee B f k) {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Good X) (hy : B.Good Y) :
    A.Good (X ⊓ f.comap Y) ∧ B.Good (f.map X ⊔ Y) := by
  have h := wc_fee_grade hf X Y
  have hne : A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y) ≠ ⊥ := by
    intro hbot
    rw [hbot, WithBot.bot_add] at h
    have h1 := le_bot_iff.mp h
    rw [WithBot.add_eq_bot] at h1
    exact h1.elim hx hy
  rw [ne_eq, WithBot.add_eq_bot, not_or] at hne
  exact hne

theorem wc_rational_map_substantial {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {X : A.obj.Cut} (hx : Substantial A X) :
    Substantial B (f.map X) := by
  obtain ⟨k, hk⟩ := h
  refine Set.MapsTo.closure (fun x hx' => ?_) f.continuous_map hx
  simpa using (wc_fee_grade_good hk hx' (wc_good_bot B)).2

theorem wc_substantial_sup {A : W.Bundle} {X X' : A.obj.Cut}
    (hx : Substantial A X) (hx' : Substantial A X') : Substantial A (X ⊔ X') :=
  map_mem_closure₂ (f := (· ⊔ ·)) (continuous_fst.sup continuous_snd) hx hx'
    (fun _ hi _ hj => wc_good_sup hi hj)

theorem wc_gap_trace_le (A : W.Bundle) (v : V) {d : ℝ} (hd : 0 ≤ d) (X X' : A.obj.Cut) :
    gap (A.trace v d X) (A.trace v d X') ≤ gap X X' * d := by
  rw [gap_eq, gap_eq, sub_mul, wc_len_trace A v hd, ← wc_len_trace A v hd (X ⊓ X')]
  exact sub_le_sub_left (len_mono (le_inf
    (wc_trace_mono A v d inf_le_left) (wc_trace_mono A v d inf_le_right))) _

private theorem wc_detect_good {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {v : V} {g : Tower.Hom (A.loc v) (B.loc v)}
    (p : A.Spec B f v g) {X : A.obj.Cut} {Y : B.obj.Cut}
    (hx : A.Good X) (hy : B.Good Y) {c : ℝ}
    (hb : ∀ d > 0, gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y) ≤ c * d) :
    gap (f.map X) Y ≤ c := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨hK, hI⟩ := wc_fee_grade_good hk hx hy
  by_contra! he
  have hpos := mul_pos (W.pos v) (sub_pos.mpr he)
  obtain ⟨d, hd, hbig⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_id.const_mul_atTop hpos).eventually
      (eventually_gt_atTop (A.price (X ⊓ f.comap Y) + B.price (f.map X ⊔ Y) + k -
        (A.price X + B.price Y))))).exists
  simp only [id_eq] at hbig
  have e := wc_fee_test hk p X Y d
  rw [hx.price, hy.price, hK.price, hI.price,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add,
    WithBot.coe_le_coe, wc_defect_eq_gap p X Y hd.le] at e
  linarith [mul_le_mul_of_nonneg_left (hb d hd) (W.pos v).le]

theorem wc_detect {A B : W.Bundle} {f : Obj.Hom A.obj B.obj}
    (h : A.Rational B f) {v : V} {g : Tower.Hom (A.loc v) (B.loc v)}
    (p : A.Spec B f v g) {X : A.obj.Cut} {Y : B.obj.Cut}
    (hx : Substantial A X) (hy : Substantial B Y) {c : ℝ}
    (hb : ∀ d > 0, gap ((p.bar d).map (A.trace v d X)) (B.trace v d Y) ≤ c * d) :
    gap (f.map X) Y ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨x, hx', hdx⟩ := Metric.mem_closure_iff.mp hx (ε / 4) hε4
  obtain ⟨y, hy', hdy⟩ := Metric.mem_closure_iff.mp hy (ε / 4) hε4
  have hxy : gap (f.map x) y ≤ gap x X + (c + gap Y y) := by
    refine wc_detect_good h p hx' hy' fun d hd => ?_
    rw [add_mul, add_mul]
    exact (gap_triangle ..).trans (add_le_add
      (((p.bar d).gap_map_le_map ..).trans (wc_gap_trace_le A v hd.le x X))
      ((gap_triangle ..).trans (add_le_add (hb d hd) (wc_gap_trace_le B v hd.le Y y))))
  have htri1 : gap (f.map X) Y ≤ gap (f.map X) (f.map x) + gap (f.map x) Y := gap_triangle ..
  have htri2 : gap (f.map x) Y ≤ gap (f.map x) y + gap y Y := gap_triangle ..
  have h1 : gap (f.map X) (f.map x) ≤ ε / 4 :=
    (f.gap_map_le_map X x).trans
      ((show gap X x ≤ dist X x by rw [dist_eq_d1, d1]; exact le_add_of_nonneg_right (gap_nonneg ..)).trans hdx.le)
  have h2 : gap x X ≤ ε / 4 :=
    (show gap x X ≤ dist X x by rw [dist_eq_d1, d1]; exact le_add_of_nonneg_left (gap_nonneg ..)).trans hdx.le
  have h3 : gap Y y ≤ ε / 4 :=
    (show gap Y y ≤ dist Y y by rw [dist_eq_d1, d1]; exact le_add_of_nonneg_right (gap_nonneg ..)).trans hdy.le
  have h4 : gap y Y ≤ ε / 4 :=
    (show gap y Y ≤ dist Y y by rw [dist_eq_d1, d1]; exact le_add_of_nonneg_left (gap_nonneg ..)).trans hdy.le
  linarith

/-! ## 6. Quote calculus (`Bundle/WC/Quote.lean` + `Initial/Area/Gain.lean`) -/

structure Quote (A : W.Bundle) (X : A.obj.Cut) (c : ℝ) (err : ℝ := 0) : Prop where
  good : A.Good X
  le {Y : A.obj.Cut} : Y ≤ X → A.Good Y → c * (len X - len Y) - err ≤ A.price X - A.price Y

theorem wc_semistable_quote_err {A : W.Bundle} (h : A.Semistable) {X : A.obj.Cut} (hx : A.Good X) :
    Quote A X 0 (-A.price X) := by
  refine ⟨hx, fun {Y} _ hy => ?_⟩
  have hY := h.le Y
  rw [hy.price, ← WithBot.coe_zero, WithBot.coe_le_coe] at hY
  linarith

theorem wc_semistable_quote {A : W.Bundle} (h : A.Semistable) {X : A.obj.Cut} (hx : A.Neutral X) :
    Quote A X 0 := by
  have hg : A.Good X := by rw [Bundle.Good, hx]; exact WithBot.coe_ne_bot
  simpa [Bundle.price_eq A hx] using wc_semistable_quote_err h hg

theorem Quote.mono_err {A : W.Bundle} {X : A.obj.Cut} {c e e' : ℝ}
    (h : Quote A X c e) (he : e ≤ e') : Quote A X c e' :=
  ⟨h.good, fun h1 h2 => (sub_le_sub_left he _).trans (h.le h1 h2)⟩

theorem Quote.mono {A : W.Bundle} {X : A.obj.Cut} {c c' e : ℝ}
    (h : Quote A X c e) (hc : c' ≤ c) : Quote A X c' e :=
  ⟨h.good, fun h1 h2 => (sub_le_sub_right (mul_le_mul_of_nonneg_right hc
    (sub_nonneg.mpr (len_mono h1))) _).trans (h.le h1 h2)⟩

theorem Quote.add_le {A : W.Bundle} {X Y : A.obj.Cut} {c e : ℝ}
    (h : Quote A X c e) (hy : A.Good Y) :
    c * (len (Y ⊔ X) - len Y) - e ≤ A.price (Y ⊔ X) - A.price Y := by
  have k := wc_supermod A Y X
  have hi := wc_good_inf hy h.good
  have hs := wc_good_sup hy h.good
  rw [hy.price, h.good.price, hi.price, hs.price,
    ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at k
  rw [show len (Y ⊔ X) - len Y = len X - len (Y ⊓ X) by linarith [len_val Y X]]
  exact (h.le inf_le_right hi).trans (by linarith)

theorem Quote.sup_err {A : W.Bundle} {X Y : A.obj.Cut} {c e e' : ℝ}
    (h : Quote A X c e) (k : Quote A Y c e') : Quote A (X ⊔ Y) c (e + e') := by
  refine ⟨wc_good_sup h.good k.good, fun {Z} hz hg => ?_⟩
  have i := k.add_le (wc_good_sup hg h.good)
  rw [sup_assoc, sup_eq_right.mpr hz] at i
  linarith [h.add_le hg]

theorem Quote.map_fee {A B : W.Bundle} {X : A.obj.Cut} {c e k : ℝ}
    {f : Obj.Hom A.obj B.obj} (h : Quote A X c e) (hf : A.Fee B f k) :
    Quote B (f.map X) c (e + k) := by
  have hg0 : B.Good (f.map X) := by
    have := (wc_fee_grade_good hf h.good (wc_good_bot B)).2
    simpa only [sup_bot_eq] using this
  refine ⟨hg0, fun {U} hu hg => ?_⟩
  obtain ⟨hK, hI⟩ := wc_fee_grade_good hf h.good hg
  have i := wc_fee_grade hf X U
  rw [h.good.price, hg.price, hK.price, hI.price, sup_eq_left.mpr hu,
    ← WithBot.coe_add, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at i
  have r := f.len_grade X U
  rw [sup_eq_left.mpr hu] at r
  rw [show len (f.map X) - len U = len X - len (X ⊓ f.comap U) by linarith]
  linarith [h.le inf_le_left hK]

theorem Quote.map {A B : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    {f : Obj.Hom A.obj B.obj} (h : Quote A X c e) (hf : A.Integral B f) :
    Quote B (f.map X) c e := by
  simpa using h.map_fee hf

theorem Quote.restore {A : W.Bundle} {X : A.obj.Cut} {c e : ℝ}
    {L : A.Bases} {hl : ∀ᶠ v in cofinite, L v = A.base v}
    (h : Quote (A.modify L hl) X c e)
    (F : Finset V) (hz : ∀ v ∉ F, L v = A.base v)
    (d : V → ℝ) (hd : ∀ v ∈ F, L v ≤ (A.base v).down (d v)) :
    Quote A X (c + ∑ v ∈ F, wt v * d v) e := by
  have hx := (Bundle.good_modify A).mp h.good
  refine ⟨hx, fun {Y} hle hy => ?_⟩
  have p : ∀ {U}, A.Good U →
      (A.modify L hl).price U = A.price U +
        ∑ v ∈ F, wt v * (A.red v U).idx (L v) (A.base v) := fun {U} hu => by
    apply Bundle.price_eq
    rw [wc_deg_modify_sum A L hl F hz, hu.price, WithBot.coe_add]
  have i := h.le hle ((Bundle.good_modify A).mpr hy)
  rw [p hx, p hy] at i
  have k : (∑ v ∈ F, wt v * d v) * (len X - len Y) ≤
      (∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) -
      (∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← mul_sub, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (W.pos v).le
    have m := Tower.Sub.idx_mono (A.red_mono v hle) (hd v hv)
    have eU : ∀ U, (A.red v U).idx (L v) (A.base v) =
        -(A.red v U).idx ((A.base v).down (d v)) (L v) - len U * d v := fun U => by
      rw [Tower.Sub.idx_comm, ← (A.red v U).idx_add _ ((A.base v).down (d v)),
        Tower.Sub.idx_down, A.rank_red]; ring
    rw [eU, eU]; linarith
  have hk' : (∑ v ∈ F, wt v * d v) * (len X - len Y) ≤
      (∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) -
      (∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v)) := k
  have hsum := add_le_add i hk'
  have heq_l : (c + ∑ v ∈ F, wt v * d v) * (len X - len Y) - e =
      (c * (len X - len Y) - e) + (∑ v ∈ F, wt v * d v) * (len X - len Y) := by ring
  have heq_r : (A.price X + ∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v) -
        (A.price Y + ∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v))) +
      ((∑ v ∈ F, wt v * (A.red v Y).idx (L v) (A.base v)) -
        (∑ v ∈ F, wt v * (A.red v X).idx (L v) (A.base v))) = A.price X - A.price Y := by ring
  exact heq_l.trans_le (hsum.trans_eq heq_r)

theorem wc_quote_bot (A : W.Bundle) (c : ℝ) : Quote A ⊥ c :=
  ⟨wc_good_bot A, fun h _ => by rw [le_bot_iff.mp h]; simp⟩

theorem wc_quote_top_sub {A : W.Bundle} {X : A.obj.Cut} (h : A.Good X) (c e : ℝ) :
    Quote (A.sub X h) ⊤ c e ↔ Quote A X c e := by
  have htop_eq : X.incl.map ⊤ = X := by rw [Obj.Hom.map_top, X.range_incl]
  constructor
  · intro hx
    exact htop_eq ▸ hx.map (A.integral_incl X h)
  · intro hx
    refine ⟨Bundle.good_top (A.sub X h), fun {Y} _ hy => ?_⟩
    have g : A.Good (X.incl.map Y) := by
      have hd : (A.sub X h).deg Y = A.deg (X.incl.map Y) := A.deg_sub X h Y
      rw [Bundle.Good]; rwa [← hd]
    have k := hx.le (le_trans (X.incl.map_le_range _) X.range_incl.le) g
    have p : (A.sub X h).price Y = A.price (X.incl.map Y) :=
      Bundle.price_eq _ ((A.deg_sub X h Y).trans g.price)
    have ptop : (A.sub X h).price ⊤ = A.price X :=
      Bundle.price_eq _ ((A.deg_sub X h ⊤).trans (by rw [htop_eq, hx.good.price]))
    have hly : len (X.incl.map Y) = len Y := Obj.Hom.len_map_of_injective X.incl_injective Y
    have hlt : len (⊤ : (A.sub X h).obj.Cut) = len X := by
      have h1 : len (X.incl.map ⊤) = len (⊤ : X.sub.Cut) :=
        Obj.Hom.len_map_of_injective X.incl_injective ⊤
      rw [htop_eq] at h1
      exact h1.symm
    rw [p, ptop, hlt, ← hly]
    exact k

end WcHelpers

end Conjectures.Bsd.ShowCurtain

end
end WcBundleCore
