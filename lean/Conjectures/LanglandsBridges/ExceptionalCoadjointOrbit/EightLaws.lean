import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Basic
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Natural
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Data
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EicConjugate
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightRoot
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.EightBridge

noncomputable section
open scoped Classical Matrix
open Polynomial
namespace ECO

variable {a : Fin 120 → Vec 8} {S : Type} [CommRing S]

private theorem deriv_matrix_quad {J : Type} [DecidableEq J] (G Q : Matrix J J S) :
    (1 + (X : S[X]) • G.map C + (X : S[X]) ^ 2 • Q.map C).map derivative =
      G.map C + (X : S[X]) • ((2 : S[X]) • Q.map C) := by
  apply Matrix.ext
  intro i j
  simp [Matrix.one_apply, Matrix.smul_apply, apply_ite derivative, derivative_mul]
  ring

private theorem eight_not_opp (ha : Good 5 a) (i j : Fin 120) : a j ≠ -(a i) := by
  intro he
  have hh := ht_pos ha j
  have hi := ht_pos ha i
  rw [he, ht_neg] at hh
  omega

private theorem eight_ad_raise {u v : EIC.L} (hu : EIC.Rt u) (hv : EIC.Rt v) (hne : v ≠ -u)
    (h2 : IsUnit (2 : S)) (t : S) :
    EIC.x u t * EIC.rootOp S v =
      (EIC.rootOp S v + t • EIC.ad (EIC.rootOp S u (EIC.rv S v))) * EIC.x u t := by
  have h := EIC.x_ad_of_unit h2 hu t (EIC.rv S v)
  rw [EIC.x_apply, EIC.coord_rv S v (EIC.rt_neg hu), ite_eq_right hne.symm, zero_smul,
    smul_zero, add_zero, EIC.ad_add, EIC.ad_smul, EIC.ad_rv S hv] at h
  exact h

private theorem eight_deriv (ha : Good 5 a) (i : Fin 120) :
    (step a 5 i (X : S[X])).map derivative =
      gen a S[X] 5 i + (X : S[X]) • ((2 : S[X]) • quad_eight S[X] i) := by
  have h := deriv_matrix_quad (gen a S 5 i) (quad_eight S i)
  rw [gen_map, quad_eight_map] at h
  rw [step_eq_eight ha]
  exact h

private theorem eight_gen_sq (ha : Good 5 a) (i : Fin 120) :
    gen a S 5 i * gen a S 5 i = (2 : S) • quad_eight S i := by
  apply Matrix.mulVec_injective
  funext v
  apply eightBridge_injective ha S
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, map_smul, eightBridge_gen,
    eightBridge_gen, eightBridge_quad]
  exact congrArg (fun f : EIC.Op S => f (eightBridge ha S v)) (EIC.rootOp_sq S (rt_eight ha i))

private theorem eight_gen_quad (ha : Good 5 a) (i : Fin 120) :
    gen a S 5 i * quad_eight S i = 0 := by
  apply Matrix.mulVec_injective
  funext v
  apply eightBridge_injective ha S
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec, map_zero, eightBridge_gen, eightBridge_quad]
  exact congrArg (fun f : EIC.Op S => f (eightBridge ha S v)) (EIC.rootOp_quad S (rt_eight ha i))

/-- Differentiating the quadratic step gives the same two terms as multiplication
by its generator, since the generator squares to twice the quadratic coefficient
and annihilates that coefficient. -/
theorem regular8 (ha : Good 5 a) (S : Type) [CommRing S] : Regular a 5 S := by
  intro i _
  rw [eight_deriv ha, gen_map, step_eq_eight ha, mul_add, mul_add, mul_one,
    mul_smul_comm, mul_smul_comm, eight_gen_sq ha, eight_gen_quad ha, smul_zero, add_zero]

private theorem eight_combo_root (ha : Good 5 a) (i j l : Fin 120) (hl : a l = a i + a j) :
    combo a 5 (fun m => (br a 5 i j m : S)) = EIC.sign S (a i) (a j) • gen a S 5 l := by
  rw [combo, Finset.sum_eq_single l]
  · have hstr := string_eight ha (rt_eight ha i) (rt_eight ha j)
      (by rw [add_comm, ← hl]; exact rt_eight ha l)
    have hb : (br a 5 i j l : S) = EIC.sign S (a i) (a j) := by
      simp only [br, ite_eq_left hl, hstr, B_eight, EIC.sign]
      split <;> simp
    rw [hb]
  · intro m _ hm
    have hn : a m ≠ a i + a j := fun h => hm (ha.1 (h.trans hl.symm))
    simp [br, hn]
  · simp

private theorem eight_combo_none (ha : Good 5 a) (i j : Fin 120) (hn : ¬ EIC.Rt (a i + a j)) :
    combo a 5 (fun m => (br a 5 i j m : S)) = 0 := by
  apply Finset.sum_eq_zero
  intro m _
  have hne : a m ≠ a i + a j := fun h => hn (h ▸ rt_eight ha m)
  simp [br, hne]

/-- The bracket sum represents the adjoint action of the bracket of two root vectors.
Only the slot for the sum of the roots can contribute. -/
private theorem eight_combo_bridge (ha : Good 5 a) (i j : Fin 120) (v : Slot 8 120 → S) :
    eightBridge ha S ((combo a 5 (fun m => (br a 5 i j m : S))) *ᵥ v) =
      EIC.ad (EIC.rootOp S (a i) (EIC.rv S (a j))) (eightBridge ha S v) := by
  rw [EIC.rootOp_rv S (rt_eight ha i) (rt_eight ha j), ite_eq_right (eight_not_opp ha i j)]
  by_cases hr : EIC.Rt (a i + a j)
  · have hmem : a i + a j ∈ Set.range a :=
      (mem_eight ha _).mpr ⟨fun b => add_nonneg (pos_nonneg ha i b) (pos_nonneg ha j b), hr⟩
    obtain ⟨l, hl⟩ := hmem
    rw [eight_combo_root ha i j l hl, Matrix.smul_mulVec, map_smul, eightBridge_gen,
      ite_eq_left hr, EIC.ad_smul, EIC.ad_rv S hr, LinearMap.smul_apply, hl]
  · rw [eight_combo_none ha i j hr, Matrix.zero_mulVec, map_zero, ite_eq_right hr,
      EIC.ad_zero, LinearMap.zero_apply]

/-- Both roots are positive, so the quadratic term in the action on the second
root vector vanishes. The resulting adjoint identity transfers to the matrices. -/
theorem raise8 (ha : Good 5 a) {S : Type} [CommRing S] (h2 : IsUnit (2 : S)) :
    Raise a 5 S := by
  intro i j _ t
  apply Matrix.mulVec_injective
  funext v
  apply eightBridge_injective ha S
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    map_add, map_smul, eightBridge_step, eightBridge_gen, eightBridge_gen, eight_combo_bridge,
    eightBridge_step]
  exact congrArg (fun f : EIC.Op S => f (eightBridge ha S v))
    (eight_ad_raise (rt_eight ha i) (rt_eight ha j) (eight_not_opp ha i j) h2 t)

end ECO
