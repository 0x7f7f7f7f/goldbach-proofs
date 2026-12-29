import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ArcSolve
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ArcDegree
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.WordODE
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.CoeffLift

noncomputable section
open scoped Classical Matrix
open Polynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

theorem arc_lift (ha : Good p a) (hh : ∀ i, wt a i < p * (p + 1))
    (hu : ∀ d : ℕ, 0 < d → d < p → IsUnit (d : S))
    (hr : Regular a p S) (hc : Raise a p (Polynomial S))
    {b : Fin n → S} (hb : Supported a (p + 1) b) :
    ∃ c : Fin n → S, (word a p (arc a p c)).map (Polynomial.eval 0) = 1 ∧
      (word a p (arc a p c)).map derivative = (combo a p b).map C * word a p (arc a p c) := by
  obtain ⟨c, he⟩ := arc_solve ha hh hu hb
  refine ⟨c, ?_, ?_⟩
  · change (word a p (arc a p c)).map (evalRingHom 0) = 1
    rw [word_map, show (fun i => evalRingHom 0 (arc a p c i)) = 0 from
      funext (arc_zero ha c), word_zero]
  · rw [word_deriv ha hr hc _ (vel_tall ha c)]
    change combo a p (speed a p (arc a p c) (vel a p c) (order n)) * _ = _
    rw [speed_arc ha c hb he, combo_map]

private theorem phi_coeff_pos (a : Fin n → Vec r) (p : ℕ) (x : Fin n → Polynomial S)
    (j : Slot r n) {d : ℕ} (hd : 0 < d) :
    (phi a p x j).coeff d = (xi a S ᵥ* (word a p x).map (fun f => f.coeff d)) j := by
  rw [phi, finsetSum_coeff, Matrix.vecMul_apply, dotProduct]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : ht (root a l) = 1
  · simp only [hl, xi, ↓reduceIte, one_mul]
    split <;> simp [Polynomial.coeff_one, hd.ne']
  · simp [hl, xi]

variable [Fact p.Prime]

private theorem lift_unit (d : ℕ) (hd : 0 < d) (hlt : d < p) :
    IsUnit (d : ZMod (p * p)) := by
  have h : Nat.Coprime p d :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hlt)
  exact (ZMod.isUnit_iff_coprime _ _).mpr (h.symm.mul_right h.symm)

private theorem coeff_lift_low {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J (Polynomial (ZMod (p * p)))) (N : Matrix J J (ZMod (p * p)))
    (ξ W : J → ZMod (p * p)) (j : J)
    (h0 : M.map (Polynomial.eval 0) = 1)
    (hd : M.map derivative = N.map C * M)
    (hξ : ξ ᵥ* N = (p : ZMod (p * p)) • W)
    (d : ℕ) (hlt : d + 1 < p) :
    ZMod.cast (R := ZMod p) ((ξ ᵥ* M.map (fun f => f.coeff (d + 1))) j) = 0 := by
  have hp : p.Prime := Fact.out
  have hunit : IsUnit (((d + 1).factorial : ℕ) : ZMod p) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    exact not_le.mpr hlt
  have he := congrArg (fun A => (ξ ᵥ* A) j) (coeffLift_eq_pow M N h0 hd (d + 1))
  simp only [Matrix.vecMul_smul, pow_succ', ← Matrix.vecMul_vecMul, hξ, Matrix.smul_vecMul,
    Pi.smul_apply, smul_eq_mul] at he
  apply hunit.mul_left_cancel
  have hdiv : p ∣ p * p := dvd_mul_right p p
  simpa only [ZMod.cast_mul hdiv, ZMod.cast_natCast hdiv, ZMod.natCast_self, zero_mul,
    mul_zero] using congrArg (ZMod.cast (R := ZMod p)) he

variable (ha : Good p a) (hh : ∀ i, wt a i < p * (p + 1))
    (hr : Regular a p (ZMod (p * p))) (hc : Raise a p (Polynomial (ZMod (p * p))))
    {b : Fin n → ZMod (p * p)} (hb : Supported a (p + 1) b)
    {W : Slot r n → ZMod (p * p)} {j : Slot r n}
    (hξ : xi a (ZMod (p * p)) ᵥ* combo a p b = (p : ZMod (p * p)) • W)
    (hw : ZMod.cast (R := ZMod p) ((W ᵥ* (combo a p b) ^ (p - 1)) j) ≠ 0)

include ha hh hr hc hb hξ hw

theorem arc_lift_mod_ode :
    ∃ c : Fin n → ZMod (p * p),
      (word a p (arc a p c)).map (Polynomial.eval 0) = 1 ∧
      (word a p (arc a p c)).map derivative = (combo a p b).map C * word a p (arc a p c) ∧
      (∀ j' d, d < p → ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j').coeff d) = 0) ∧
      ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j).coeff p) ≠ 0 := by
  obtain ⟨c, h0, hd⟩ := arc_lift ha hh lift_unit hr hc hb
  refine ⟨c, h0, hd, ?_, ?_⟩
  · intro j' d hlt
    cases d with
    | zero =>
      rw [coeff_zero_eq_eval_zero]
      change ZMod.cast (R := ZMod p) (evalRingHom 0 (phi a p (arc a p c) j')) = 0
      rw [phi_map, show (fun i => evalRingHom 0 (arc a p c i)) = 0 from
        funext (arc_zero ha c), phi_zero, Pi.zero_apply, ZMod.cast_zero]
    | succ d =>
      rw [phi_coeff_pos a p _ _ (Nat.succ_pos d)]
      exact coeff_lift_low _ _ _ _ j' h0 hd hξ d hlt
  · rw [phi_coeff_pos a p _ _ (Fact.out : p.Prime).pos]
    exact coeffLift _ _ _ _ j h0 hd hξ hw

theorem arc_lift_mod :
    ∃ c : Fin n → ZMod (p * p),
      (∀ j' d, d < p → ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j').coeff d) = 0) ∧
      ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j).coeff p) ≠ 0 := by
  obtain ⟨c, _, _, h⟩ := arc_lift_mod_ode ha hh hr hc hb hξ hw
  exact ⟨c, h⟩

end ECO
