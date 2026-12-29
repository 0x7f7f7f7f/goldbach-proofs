import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Flow
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Natural
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Scaling

noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r}

private theorem expand_arc_coeffs {R : Type} [CommRing R] (a : Fin n → Vec r) (p : ℕ)
    (c : Fin n → R) :
    (fun i => expand R (p + 1) (arc a p c i)) =
      (fun i => X ^ wt a i * C (cvs a p c i)) := by
  funext i
  simp only [arc, cvs]
  split_ifs with hi
  · rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, Nat.mul_div_cancel' hi, mul_comm]
  · simp

private theorem coeff_arc_weight {R : Type} [CommRing R] (ha : Good p a)
    (c : Fin n → R) (j : Slot r n) (d : ℕ) :
    (if p + 1 ∣ d then (phi a p (arc a p c) j).coeff (d / (p + 1)) else 0) =
      if d = ow a j then phi a p (cvs a p c) j else 0 := by
  have hs : expand R (p + 1) (phi a p (arc a p c) j) =
      phi a p (fun i => expand R (p + 1) (arc a p c i)) j :=
    phi_map a p (expand R (p + 1)).toRingHom (arc a p c) j
  have hC := phi_map a p C (cvs a p c) j
  rw [← coeff_expand (Nat.succ_pos p), hs, expand_arc_coeffs,
    phi_scale ha (fun i => C (cvs a p c i)) X j, ← hC, mul_comm, coeff_C_mul_X_pow]

theorem top_of_arc [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {j : Slot r n} (ha : Good p a)
    (h : ∃ c : Fin n → ZMod (p * p),
      (∀ j' d, d < p → ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j').coeff d) = 0) ∧
      ZMod.cast (R := ZMod p) ((phi a p (arc a p c) j).coeff p) ≠ 0) :
    TopOK a p k := by
  obtain ⟨c, hlo, hne⟩ := h
  let g := ZMod.castHom (dvd_refl p) k
  let f := g.comp (ZMod.castHom (Nat.dvd_mul_right p p) (ZMod p))
  have hf (z : ZMod (p * p)) : f z = 0 ↔ ZMod.cast (R := ZMod p) z = 0 := by
    change g (ZMod.cast (R := ZMod p) z) = 0 ↔ _
    exact map_eq_zero_iff g g.injective
  refine ⟨fun i => f (cvs a p c i), ?_, j, ?_⟩
  · intro j' hj
    have he := coeff_arc_weight ha c j' (ow a j')
    rw [ite_eq_left rfl] at he
    rw [← phi_map a p f (cvs a p c) j', ← he]
    split_ifs
    · exact (hf _).mpr (hlo j' _ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos p)).mpr hj))
    · exact map_zero f
  · have he := coeff_arc_weight ha c j (p * (p + 1))
    rw [ite_eq_left (Nat.dvd_mul_left _ _), Nat.mul_div_cancel _ (Nat.succ_pos p)] at he
    rw [← phi_map a p f (cvs a p c) j]
    intro hz
    apply hne
    rw [he]
    split_ifs
    · exact (hf _).mp hz
    · exact ZMod.cast_zero

end ECO
