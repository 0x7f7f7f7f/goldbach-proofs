import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Common
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Moving
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.ProbeLaws

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

private theorem scale_form {R : Type} [CommRing R] (B : Matrix U U R) (a : U → R) (w : R)
    (v : U → R) (t s : R) :
    form B a w (fun i => s * v i) (s * t) = s ^ 2 * form B a w v t := by
  simp only [form, quad, mul_add, Finset.sum_mul, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · ring

variable {f d w t : O K} {B : Matrix U U (O K)} {a : U → O K}

private theorem probe_divided (hf : f = form B a w uvar (chi * t))
    {v : U → K} {c : K} {h : O K} (hh : probe v c f = chi ^ 2 * h) :
    h = form (B.map (probe v c)) (fun i => probe v c (a i)) (probe v c w)
      (fun i => C (v i)) (C c * probe v c t) := by
  apply (mul_cancel_left_mem_nonZeroDivisors ((nonZeroDivisors (O K)).pow_mem
    (show (chi : O K) ∈ nonZeroDivisors (O K) from X_mem_nonZeroDivisors) 2)).mp
  rw [← hh, ← scale_form, hf, ← probeAlg_apply]
  simp only [form, quad, map_add, map_mul, map_sum, map_pow, Matrix.map_apply,
    probeAlg_apply, probe_uvar, probe_chi, mul_assoc]

private theorem probe_at_origin (hf : f = form B a w uvar (chi * t)) (hp : first f d) :
    ∃ q : (J → K) → K, ∀ v : U → K, quad (B.map constantCoeff) v = mixed v + q (right v) := by
  obtain ⟨q, hq⟩ := hp.2
  refine ⟨q, fun v => ?_⟩
  obtain ⟨h, hh, he⟩ := hq v
  rw [probe_divided hf hh] at he
  simpa [form, quad, Matrix.map_apply, cc_probe] using he

private theorem probe_along (hf : f = form B a w uvar (chi * t))
    (ht : onLine t = t) (hp : first f d) (x : J → K) (c : K) :
    (∑ i : J, ∑ j : J, onLine (B (.inl i) (.inl j)) * C (x i) * C (x j)) +
      (∑ i : J, onLine (a (.inl i)) * C (x i)) * (C c * t) +
      onLine w * (C c * t) ^ 2 = d * C c ^ 2 := by
  obtain ⟨h, hh, he⟩ := hp.1 x c
  rw [probe_divided hf hh, ← onLineAlg_apply] at he
  have hc (z : K) : onLine (C z : O K) = C z := by rw [onLine, subst_C]
  simpa only [form, quad, Matrix.map_apply, map_add, map_mul, map_sum, map_pow, onLineAlg_apply,
    onLine_probe, ht, hc, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    map_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero] using he

private theorem probe_left_quad (hf : f = form B a w uvar (chi * t))
    (ht : onLine t = t) (hp : first f d) (x : J → K) :
    (∑ i : J, ∑ j : J, onLine (B (.inl i) (.inl j)) * C (x i) * C (x j)) = 0 := by
  simpa using probe_along hf ht hp x 0

private theorem probe_left_block [CharP K 3] (hs : B.transpose = B)
    (hf : f = form B a w uvar (chi * t)) (ht : onLine t = t) (hp : first f d) (i j : J) :
    onLine (B (.inl i) (.inl j)) = 0 := by
  have htwo : (2 : O K) ≠ 0 := by
    intro h
    have h' := congrArg constantCoeff h
    rw [map_ofNat, map_zero, ← Nat.cast_ofNat, CharP.cast_eq_zero_iff K 3] at h'
    exact (by decide : ¬ 3 ∣ 2) h'
  have hd (k : J) : onLine (B (.inl k) (.inl k)) = 0 := by
    simpa [Pi.single_apply, apply_ite, mul_ite] using probe_left_quad hf ht hp (Pi.single k 1)
  have h := probe_left_quad hf ht hp (Pi.single i 1 + Pi.single j 1)
  have hc (k l : J) : C ((Pi.single k 1 : J → K) l) = (Pi.single k 1 : J → O K) l := by
    simp [Pi.single_apply, apply_ite]
  simp only [Pi.add_apply, map_add, hc] at h
  simp [Pi.single_apply, mul_add, mul_ite, Finset.sum_add_distrib] at h
  rw [Matrix.IsSymm.apply hs (.inl i) (.inl j), hd, hd] at h
  simp only [zero_add, add_zero] at h
  apply mul_left_cancel₀ htwo
  rw [mul_zero, two_mul]
  exact h

theorem probe_data {K : Type} [Field K] [CharP K 3]
    {f d w t : O K} {B : Matrix U U (O K)} {a : U → O K}
    (hs : B.transpose = B) (hf : f = form B a w uvar (chi * t))
    (ht : onLine t = t) (hn : t ≠ 0) (hp : first f d) :
    (∃ q : (J → K) → K, ∀ v : U → K, quad (B.map constantCoeff) v = mixed v + q (right v)) ∧
    (∀ i j : J, onLine (B (.inl i) (.inl j)) = 0) ∧
    (∀ i : J, onLine (a (.inl i)) = 0) ∧
    onLine w * t ^ 2 = d := by
  have hw : onLine w * t ^ 2 = d := by
    simpa using probe_along hf ht hp 0 1
  refine ⟨probe_at_origin hf hp, probe_left_block hs hf ht hp, ?_, hw⟩
  intro i
  have he := probe_along hf ht hp (Pi.single i 1) 1
  rw [probe_left_quad hf ht hp, zero_add, map_one, one_mul, hw,
    one_pow, mul_one, add_eq_right] at he
  have h := (mul_eq_zero.mp he).resolve_right hn
  simpa [Pi.single_apply, apply_ite, mul_ite] using h

end EMF
