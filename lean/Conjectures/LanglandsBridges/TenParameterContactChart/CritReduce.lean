import Conjectures.LanglandsBridges.TenParameterContactChart.CritPoly

noncomputable section
open scoped Classical
namespace TC.Crit

variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
variable (W : Submodule S T) (r s : S) (q : Fin 10 → S) (x y z : T)

private theorem bounds :
    ∀ j : Fin 10, 6 * (a j - 1) + 10 * b j < 24 ∧ 6 * a j + 10 * b j < 30 := by
  decide +kernel

-- At a fixed weighted degree, the equation for y cubed introduces a
-- term divisible by x to the fifth. Only the x derivative is needed.
private def score (u v : ℕ) := 2 * (6 * u + 10 * v) + if 4 ≤ u then 0 else 1

private theorem lower_dx (u v : ℕ) (hu : 4 ≤ u) (j : Fin 10) :
    score (a j - 1 + (u-4)) (b j + v) < score u v := by
  have := (bounds j).1
  unfold score
  split_ifs <;> omega

private theorem lower_y (u v : ℕ) (hv : 3 ≤ v) (j : Fin 10) :
    score (a j + u) (b j + (v-3)) < score u v := by
  have := (bounds j).2
  unfold score
  split_ifs <;> omega

private theorem lower_x5 (u v : ℕ) (hu : ¬ 4 ≤ u) (hv : 3 ≤ v) :
    score (5+u) (v-3) < score u v := by
  unfold score
  split_ifs <;> omega

private theorem restore (c : S) (hc : IsUnit c) (p h : T)
    (he : algebraMap S T c * p + h = 0) (hh : h ∈ W) : p ∈ W := by
  apply (W.smul_mem_iff_of_isUnit hc).mp
  rw [Algebra.smul_def,eq_neg_of_add_eq_zero_left he]
  exact W.neg_mem hh

theorem pair_reduce (h5 : IsUnit (5 : S)) (hr : IsUnit r) (hs : IsUnit s)
    (hx : Dx (algebraMap S T r) (fun j => algebraMap S T (q j)) x y = 0)
    (hy : poly (algebraMap S T r) (algebraMap S T s)
      (fun j => algebraMap S T (q j)) x y = 0)
    (hb : ∀ u v : ℕ, u < 4 → v < 3 → x^u * y^v * z ∈ W)
    (u v : ℕ) : x^u * y^v * z ∈ W := by
  induction he : score u v using Nat.strong_induction_on generalizing u v with
  | ind n ih =>
    have step (c d : ℕ) (hlt : score c d < score u v) : x^c * y^d * z ∈ W :=
      ih _ (he ▸ hlt) c d rfl
    by_cases hu : 4 ≤ u
    · let t := x^(u-4) * y^v * z
      have heq := congrArg (fun w => w * t) hx
      dsimp only [Dx] at heq
      rw [add_mul,Finset.sum_mul,zero_mul] at heq
      have hl : algebraMap S T r * (5 * x ^ 4) * t =
          algebraMap S T (5*r) * (x^u * y^v * z) := by
        have hp : x^4 * x^(u-4) = x^u := by rw [← pow_add,Nat.add_sub_of_le hu]
        rw [map_mul,map_ofNat,← hp]
        unfold t
        ring
      rw [hl] at heq
      apply restore W _ (h5.mul hr) _ _ heq
      apply W.sum_mem
      intro j _
      have h := W.smul_mem (q j * (a j : S)) (step _ _ (lower_dx u v hu j))
      rw [Algebra.smul_def,map_mul,map_natCast,pow_add,pow_add] at h
      unfold t
      convert h using 1
      ring
    by_cases hv : 3 ≤ v
    · let t := x^u * y^(v-3) * z
      have heq := congrArg (fun w => w * t) hy
      dsimp only [poly] at heq
      rw [add_comm (algebraMap S T r * x^5),add_assoc,add_mul,add_mul,
        Finset.sum_mul,zero_mul] at heq
      have hl : algebraMap S T s * y ^ 3 * t =
          algebraMap S T s * (x^u * y^v * z) := by
        have hp : y^3 * y^(v-3) = y^v := by rw [← pow_add,Nat.add_sub_of_le hv]
        rw [← hp]
        unfold t
        ring
      rw [hl] at heq
      apply restore W _ hs _ _ heq
      apply W.add_mem
      · have h := W.smul_mem r (step _ _ (lower_x5 u v hu hv))
        rw [Algebra.smul_def,pow_add] at h
        unfold t
        convert h using 1
        ring
      apply W.sum_mem
      intro j _
      have h := W.smul_mem (q j) (step _ _ (lower_y u v hv j))
      rw [Algebra.smul_def,pow_add,pow_add] at h
      unfold t
      convert h using 1
      ring
    exact hb u v (by omega) (by omega)

end TC.Crit
