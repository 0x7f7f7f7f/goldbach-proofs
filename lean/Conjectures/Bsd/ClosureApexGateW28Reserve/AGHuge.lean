import Conjectures.Bsd.ClosureApexGateW28Reserve.AGTiles

/- SPDX-License-Identifier: Apache-2.0
   Adapted from OpenAI, openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Each section below identifies its upstream module. -/

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Jump -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

open ACT

namespace Target

variable {e} {Z : Sector (I e)} (T : Target e Z)

def cert : Cert (problem e T.fuel Z) where
  G := T.G
  s := spec e
  Key := T.Key
  B := T.B

private theorem eps_inv_one (e : Dial) : 1 ≤ e.eps⁻¹ := by
  have a : e.eps ≤ 1 := (eps_small e).2.2.1.trans (by norm_num)
  simpa only [inv_one] using inv_anti₀ e.eps_pos a

set_option maxRecDepth 4096 in
theorem block (k : T.Key) : (T.B k).Valid (spec e) (e.eps⁻¹ ^ 100) where
  match_edge _ _ _ := rfl
  t_pos := t_pos e
  t_le := show t e ≤ P e by
    have a := e.eps_s.trans (pow_le_pow_of_le_one e.s_pos.le (e.s_small.trans (by norm_num))
      (by decide : 100 ≤ (1000000 : ℕ)))
    have b := inv_anti₀ e.eps_pos a
    rw [← inv_pow] at b
    exact b.trans (le_self_pow₀ (eps_inv_one e) (by decide : (10:ℕ) ≠ 0))
  w_pos := by
    rintro (_|i)
    · exact (spec_ok e).h_pos
    · exact mul_pos (trim40 e) (T.side_pos i)
  C_none _ := rfl
  D_none := rfl
  w_none := rfl
  Rx_pos := over_pos _
  Ry_pos := over_pos _
  radius_x _ _ hp := xrad hp
  radius_y _ hp := yrad hp
  χ_y p hp := by
    change |(δ e)⁻¹ * p none - 1| ≤ h e / 8
    rw [mul_comm, ← div_eq_mul_inv]
    exact ylevel hp
  vert_y _ hp := (yhigh hp).trans (mul_le_mul_of_nonneg_right
    (show h e / 8 ≤ q e by
      have a : 0 < h e := (spec_ok e).h_pos
      have b : h e ≤ q e := (spec_ok e).h_le
      linarith only [a,b]) (δ_pos e).le)
  cover_x _ _ _ hp := ⟨_,rfl,xcover hp⟩
  cover_y _ _ _ hp := ⟨_,rfl,ycover hp⟩
  cover_z _ _ _ hp := ⟨_,rfl,zcover hp⟩
  cols := by
    change P e ^ 200 * (Nat.card Unit) * _ ≤ (Nat.card (Fin (l e)) : ℝ)
    simp
    unfold P
    rw [← pow_mul, ← inv_pow, ← pow_add]
    exact (pow_le_pow_right₀ (eps_inv_one e)
      (by decide : 10*200+100 ≤ 4000)).trans (l_lower e)
  rows _ := by
    change (1-q e) * (Nat.card (Fin (l e))) * (1+t e)^(spec e).axes.card * (1+T.A k) ≤
      (Nat.card (Fin (T.rows k)) : ℝ)
    simpa [spec] using T.rows_ge k
  fx_cont _ _ := show Continuous (T.fee k) by unfold fee tangent; fun_prop
  fy_cont _ _ := show Continuous (T.dot k) by unfold dot; fun_prop
  fz_cont _ _ := show Continuous (T.fee k) by unfold fee tangent; fun_prop
  score_eq _ _ _ _ _ _ _ _ := T.charge _ _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem valid : T.cert.Valid (e.eps⁻¹ ^ 100) where
  range := T.range_problem
  spec := spec_ok e
  grouping _ _ _ := Iff.rfl
  block _ := T.block _
  chi _ _ _ _ _ _ _ _ _ _ := ⟨rfl,rfl⟩
  select := by
    intro a b c i j r i' r' j' edge p hp p' _ _ h
    change (T.rowMap ⟨b,r⟩, i') = (T.rowMap ⟨c,r'⟩, i) at edge
    have eq := T.rowMap.injective (Prod.mk.inj edge).1
    have ebc : b = c := congrArg Sigma.fst eq
    change T.fee a p + T.dot b p' ≤ T.fee c (p+p') at h
    rw [← ebc, ← T.charge b p p', add_le_add_iff_right] at h
    have eab : a = b := x_select hp b h
    exact ⟨eab.trans ebc,ebc,heq_of_eq (Prod.mk.inj edge).2.symm, (Sigma.mk.inj eq).2, HEq.rfl⟩

theorem claim (k : T.Key) :
    ((1-e.s^30)^2*l e) * (T.tile k).mass ≤ (T.B k).claim := by
  change _ ≤ Nat.card (Fin (l e)) * (Nat.card Unit : ℝ) * dens (I e) (T.Rx k) *
    ∏ i, ((1-e.s^40)*T.side i)
  calc
    _ = l e * ((1-e.s^30) * ((1-e.s^30) * (T.tile k).mass)) := by ring
    _ ≤ l e * ((1-e.s^40)^Fintype.card (I e) * (dens (I e) (T.Rx k) * ∏ i, T.side i)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (trim e (card_lt e)) (T.tile_mass k).2
          (mul_nonneg (trim30 e).le (T.tile k).mass_pos.le) (pow_nonneg (trim40 e).le _))
        (Nat.cast_nonneg _)
    _ = _ := by simp [Finset.prod_mul_distrib]; ring

private theorem losses :
    0 ≤ 1-10^4*q e ∧ 1-e.s^10 ≤ (1-10^4*q e)*(1-e.s^30)^2 := by
  have u : e.s ≤ 1 := e.s_small.trans (by norm_num)
  have v : e.s^10 ≤ e.s := by
    simpa only [pow_one] using pow_le_pow_of_le_one e.s_pos.le u (by decide : 1 ≤ 10)
  have r : e.s^20 ≤ e.s := by
    simpa only [pow_one] using pow_le_pow_of_le_one e.s_pos.le u (by decide : 1 ≤ 20)
  have h : 0 ≤ 1-10^4*q e := by
    unfold q
    linarith only [r,e.s_small]
  refine ⟨h, le_trans ?_ (mul_le_mul_of_nonneg_left
    (show 1-2*e.s^30 ≤ (1-e.s^30)^2 by nlinarith only [sq_nonneg (e.s^30)]) h)⟩
  have a : 2*10^4*q e ≤ e.s^10 := by
    have z : 2*10^4*e.s^10 ≤ 1 := by linarith only [v,e.s_small]
    have m := mul_le_mul_of_nonneg_right z (pow_nonneg e.s_pos.le 10)
    rw [mul_assoc,←pow_add,one_mul] at m
    exact m
  have b : 4*e.s^30 ≤ e.s^10 := by
    have z : 4*e.s^20 ≤ 1 := by linarith only [r,e.s_small]
    have m := mul_le_mul_of_nonneg_right z (pow_nonneg e.s_pos.le 10)
    rw [mul_assoc,←pow_add,one_mul] at m
    exact m
  linarith only [a,b,mul_nonneg (show 0 ≤ q e by unfold q; positivity) (pow_nonneg e.s_pos.le 30)]

set_option maxRecDepth 4096 in
theorem good : Good e T.fuel Z where
  range := T.range_problem
  act := by
    refine ⟨T.cert, T.valid, ?_⟩
    have ln : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      _ ≤ ((1-10^4*q e)*(1-e.s^30)^2) * l e * (source e).mass * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right losses.2 (Nat.cast_nonneg _)) (source e).mass_pos.le) ln
      _ = (1-10^4*q e) * Real.log 2 * (((1-e.s^30)^2*l e) * (source e).mass) := by ring
      _ ≤ _ := by
        change _ ≤ (1-10^4*q e) * Real.log 2 * ∑ᶠ k, (T.B k).claim
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg losses.1 ln)
        refine (mul_le_mul_of_nonneg_left T.tiles_lower (by positivity)).trans ?_
        rw [Finset.mul_sum, finsum_eq_sum_of_fintype]
        exact Finset.sum_le_sum fun k _ => T.claim k

end Target

theorem exists_good (Z) (T : Target e Z) : ∃ Y, Good e Y Z := ⟨_, T.good⟩

end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.Apex.Huge.Cell -/
section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

set_option maxRecDepth 4096 in
def targetCell {x : Housing.Cell e.d} (hx : GoodCell e.toEnv x) :
    Target e (cellSector e.toEnv x) where
  c := x.center
  w := x.width e.toEnv 0
  eq := hx.sector e.valid
  far := hx.center_far e.valid
  bounded := hx.center_bdd e.valid
  range := hx.width_range e.valid

end Huge
end OAI.NumberTheory.EllipticRank.Apex
end
end

/- OAI.NumberTheory.EllipticRank.ANG.Mask.Initial -/
section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof Spectrum
open scoped Classical
open Gate Wind
open Housing (Axis)
open Apex

namespace Mask

variable {t : Theater} {A : t.Item}

theorem initial [WAPI] [PrismAPI] (h : t.House) (A : t.Item) : A.Initial := by
  apply pool h.estate.traffic
  intro p
  let T : Huge.Target t.toDial (site p) := Huge.targetCell _ (t.goodNode _ _)
  let F : Flight t := ⟨_, site p, ⟨_,_,T.eq⟩, t.site_lower _ _, T.good⟩
  exact F.land h A

end Mask
end OAI.NumberTheory.EllipticRank.ANG
end
end
