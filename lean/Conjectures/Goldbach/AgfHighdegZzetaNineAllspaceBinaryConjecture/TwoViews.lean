import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.RationalCM

-- SPDX-License-Identifier: Apache-2.0
/- A pair of transverse cubic directions determines a frequency up to
a uniformly bounded fibre. Work integrally before passing to any grid. -/

open Finset
open scoped Classical
noncomputable section
namespace NineCM.Sparse
open Edge Beam
variable {z : Triple} {N : ℕ} [NeZero N]

private lemma cover_multiples (f : Triple →+ Triple) (hi : Function.Injective f) :
    ∃ d : ℕ, 0 < d ∧ ∀ y : Triple, ∃ x, f x = d • y := by
  let F := f.toIntLinearMap
  have hn : F.det ≠ 0 := fun h =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hi)
  let b := Module.finBasis ℤ Triple
  let g := (LinearMap.toMatrix b b).symm (LinearMap.toMatrix b b F).adjugate
  have he : F * g = F.det • (1 : Triple →ₗ[ℤ] Triple) := by
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_mul, show LinearMap.toMatrix b b g = _ from
      (LinearMap.toMatrix b b).apply_symm_apply _,Matrix.mul_adjugate,
      LinearMap.det_toMatrix,map_smul,LinearMap.toMatrix_one]
  refine ⟨F.det.natAbs,Int.natAbs_pos.mpr hn,fun y => ?_⟩
  have he' : f (g y) = F.det • y := LinearMap.congr_fun he y
  rcases Int.natAbs_eq F.det with h|h
  · exact ⟨g y,he'.trans (by rw [h,natCast_zsmul]; simp)⟩
  refine ⟨-(g y),?_⟩
  rw [map_neg,he',h,neg_smul,neg_neg,natCast_zsmul]; simp

def cross (z : Triple) : Triple →+ Triple where
  toFun v := point (orient z 0) v.1 + point (orient z 1) v.2
  map_zero' := by apply Field.ofTriple_inj; simp [point,Field.ofTriple_mul]
  map_add' x y := by
    apply Field.ofTriple_inj
    simp only [point,map_add,Prod.fst_add,Prod.snd_add,Field.ofTriple_mul,add_mul]
    abel

def observe (z : Triple) (ξ : Freq N) :=
  (view (orient z 0) ξ,view (orient z 1) ξ)

lemma cross_equal {ξ ρ : Freq N} (h : observe z ξ = observe z ρ) (x : Triple) :
    ξ (reduce N (cross z x)) = ρ (reduce N (cross z x)) := by
  have hu : view (orient z 0) ξ = view (orient z 0) ρ := congrArg Prod.fst h
  have hv : view (orient z 1) ξ = view (orient z 1) ρ := congrArg Prod.snd h
  change ξ (reduce N (point (orient z 0) x.1 + point (orient z 1) x.2)) =
    ρ (reduce N (point (orient z 0) x.1 + point (orient z 1) x.2))
  rw [map_add,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,← view_reduce,← view_reduce,
    hu,hv,view_reduce,view_reduce]

theorem view_bound (hz : z ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ {N : ℕ} [NeZero N] (S : Finset (Freq N)),
      ∀ x, #{ξ ∈ S | observe z ξ = x} ≤ D := by
  have hi : Function.Injective (cross z) := paired_inj hz (by decide : (0:Fin 3) ≠ 1)
  obtain ⟨d,hd,hc⟩ := cover_multiples (cross z) hi
  refine ⟨d.factorial^6,pow_pos (Nat.factorial_pos d) _,?_⟩
  intro N _ S x
  let U := S.filter fun ξ => observe z ξ = x
  by_cases h : U.Nonempty
  · obtain ⟨ρ,hρ⟩ := h
    refine le_trans (b:=#{ξ : Freq N | addOrderOf ξ ≤ d}) ?_ (order_bound d)
    refine card_le_card_of_injOn (fun ξ => ξ-ρ) ?_ (fun _ _ _ _ h => sub_left_injective h)
    intro ξ hξ
    have he := ((mem_filter.mp hξ).2).trans (mem_filter.mp hρ).2.symm
    apply mem_filter.mpr
    refine ⟨mem_univ _,Nat.le_of_dvd hd ((annihilates_iff _ _).mpr ?_)⟩
    intro y
    obtain ⟨v,rfl⟩ := Residue.reduce_onto N y
    obtain ⟨w,hw⟩ := hc v
    rw [← map_nsmul,← hw,AddChar.sub_apply',cross_equal he w]
    exact div_self (ρ.val_isUnit _).ne_zero
  change U.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

end NineCM.Sparse
end
