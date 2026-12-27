import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SpectralCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from SignedBlocks (product_ceiling) in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open scoped Classical BigOperators
open Finset Filter
namespace NineCM
open NineCM.Field Edge Residue Fejer
namespace Mid
open Supply CMGold

lemma product_ceiling : ∃ C : ℝ, 1 ≤ C ∧ ∀ x y : Triple, ‖prod x y‖ ≤ C * ‖x‖ * ‖y‖ := by
  obtain ⟨C,hC,hu,hl,_⟩ := coordinates_bound
  have hc : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C^3,one_le_pow₀ hC,fun x y => ?_⟩
  apply (hl _).trans
  rw [ofTriple_mul,CMGold.emb_mul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc).trans ?_
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (hu x) (hu y) (norm_nonneg _) (by positivity)) hc).trans_eq (by ring)


end Mid

def orient (z : Triple) (i : Fin 3) := coords.symm (ofTriple z * CycloNine.rot i)

lemma of_orient (z : Triple) (i : Fin 3) :
    ofTriple (orient z i) = ofTriple z * CycloNine.rot i := coords.apply_symm_apply _

lemma of_ne {z : Triple} (hz : z ≠ 0) : ofTriple z ≠ 0 :=
  fun e => hz (ofTriple_inj (e.trans (map_zero _).symm))

lemma orient_ne {z : Triple} (hz : z ≠ 0) (i : Fin 3) : orient z i ≠ 0 := by
  intro h
  have he := of_orient z i
  rw [h,map_zero] at he
  exact mul_ne_zero (of_ne hz) (CycloNine.rot_ne i) he.symm

lemma hit_of_orient {z : Triple} {i : Fin 3} (h : Hit (orient z i)) : Hit z := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  let u := (CycloNine.wu.pow i.val).unit
  refine ⟨p * ↑(u⁻¹), q * ↑(u⁻¹), (prime_mul_isUnit (u⁻¹).isUnit).mpr hp,
    (prime_mul_isUnit (u⁻¹).isUnit).mpr hq, ?_⟩
  rw [← add_mul,he,of_orient,mul_assoc]
  change ofTriple z * ((u : O) * ↑(u⁻¹)) = _
  rw [Units.mul_inv,mul_one]

namespace Beam

def point (z : Triple) (v : Cubic81.Triple) := prod (incl v) z

lemma point_val (z : Triple) (i : Fin 3) (v : Cubic81.Triple) :
    ofTriple (point (orient z i) v) = CycloNine.ray (ofTriple z) i v := by
  rw [point,ofTriple_mul,of_incl,of_orient,mul_comm,CycloNine.ray]

lemma paired_inj {z : Triple} (hz : z ≠ 0) {i j : Fin 3} (hij : i ≠ j) :
    Function.Injective (fun v : Triple => point (orient z i) v.1 + point (orient z j) v.2) := by
  intro v w h
  have he := congrArg ofTriple h
  simp only [map_add,point_val] at he
  exact CycloNine.two_rays (of_ne hz) hij he

lemma point_short (z : Triple) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ i v, ‖point (orient z i) v‖ ≤ L * ‖v‖ := by
  obtain ⟨C,hC,h⟩ := Mid.product_ceiling
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨1 + ∑ i, C * ‖orient z i‖, le_add_of_nonneg_right (by positivity), fun i v => ?_⟩
  apply (h (incl v) _).trans
  rw [norm_incl,mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((single_le_sum (f:=fun j => C * ‖orient z j‖)
    (fun _ _ => by positivity) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    (norm_nonneg _)

lemma incl_congr (m : ℕ) {v w : Cubic81.Triple}
    (h : Cubic81.Residue.res m v = Cubic81.Residue.res m w) :
    res m (incl v) = res m (incl w) :=
  (res_eq _ _ _).mpr ⟨(Cubic81.Residue.res_eq _ _ _).mp h,
    (Cubic81.Residue.res_eq _ _ _).mp rfl⟩

lemma point_mod {m : ℕ} {v : Cubic81.Triple} (z : Triple)
    (hv : Cubic81.Residue.res m v = 0) : res m (point z v) = 0 := by
  have h := incl_congr m (hv.trans (map_zero _).symm)
  rw [point,res_mul,h,map_zero,map_zero,zero_mul]

variable {N : ℕ} [NeZero N]

def axis (N : ℕ) [NeZero N] (z : Triple) : Cubic81.Edge.Grid N →+ Grid N :=
  ((equiv N).symm.toAddMonoidHom.comp
    ((AddMonoidHom.mulRight (res N z)).comp (equiv N).toAddMonoidHom)).comp
    (AddMonoidHom.inl _ _)

lemma axis_reduce (z : Triple) (v : Cubic81.Triple) :
    axis N z (Cubic81.Edge.reduce N v) = reduce N (point z v) := by
  apply (equiv N).injective
  have e : (AddMonoidHom.inl (Cubic81.Edge.Grid N) (Cubic81.Edge.Grid N))
      (Cubic81.Edge.reduce N v) = reduce N (incl v) := by
    apply Prod.ext
    · rfl
    · exact (map_zero (Cubic81.Edge.reduce N)).symm
  simp only [axis,AddMonoidHom.comp_apply,e,AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply,equiv_reduce,point,res_mul]
  rfl

def view (z : Triple) (ξ : Freq N) : Cubic81.Edge.Freq N := ξ.compAddMonoidHom (axis N z)

lemma view_reduce (z : Triple) (ξ : Freq N) (v : Cubic81.Triple) :
    view z ξ (Cubic81.Edge.reduce N v) = ξ (reduce N (point z v)) :=
  congrArg ξ (axis_reduce z v)

lemma packet_view {H : Type} [CommGroup H] [Fintype H] [DecidableEq H]
    (q : Expo →* H) (t η : ℝ) (T : ℕ) (z : Triple) (ξ : Freq N) :
    Cell.adjusted z (poolLabel q) (pool3 t η T) ξ =
      Cubic81.Cell.adjusted Cubic81.one (Cubic81.Fejer.poolLabel q)
        (Cubic81.Fejer.pool3 t η T) (view z ξ) := by
  funext j
  rw [Cell.adjusted,Cubic81.Cell.adjusted,Cell.ratio,Cubic81.Cell.ratio,
    packet_card,Cubic81.Fejer.packet_card,pool3_card,Cubic81.Fejer.pool3_card,
    Cell.coeff,Cubic81.Cell.coeff,packet_eq,Cubic81.Fejer.packet_eq,
    expect_eq_sum_div_card,expect_eq_sum_div_card,sum_map,sum_map,card_map,card_map]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  change ξ (reduce N (prod (unitVec u) z)) =
    view z ξ (Cubic81.Edge.reduce N (Cubic81.prod (Cubic81.Fejer.unitVec u) Cubic81.one))
  rw [Cubic81.prod_comm,Cubic81.one_prod,view_reduce]
  rfl

end Beam
end NineCM
end
