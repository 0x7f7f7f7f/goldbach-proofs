import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Chart
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.ArcSolve
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.WordODE

noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {r n p : ℕ} {a : Fin n → Vec r} {k : Type} [Field k]

private theorem direction_mat (ha : Good p a) (hr : Regular a p k)
    (hc : Raise a p (Polynomial k)) (x : Fin n → k) {v : Fin n → k} (hv : Tall a p v) :
    (mat a p k).map (dif x v) = combo a p (speed a p x v (order n)) * word a p x := by
  let z (i : Fin n) : Polynomial k := C (x i) + X * C (v i)
  let f : MvPolynomial (Fin n) k →+* Polynomial k := (MvPolynomial.aeval z).toRingHom
  let g : Polynomial k →+* k := evalRingHom 0
  have hf : (mat a p k).map f = word a p z := by
    rw [mat, word_map]
    congr 1
    funext i
    exact MvPolynomial.aeval_X z i
  have hz (i : Fin n) : derivative (z i) = C (v i) := by simp [z, derivative_mul]
  have ht : Tall a p (fun i => derivative (z i)) := by
    intro i hi
    simp only [hz, hv i hi, map_zero]
  have hx : (fun i => g (z i)) = x := by
    funext i
    change eval 0 (z i) = x i
    simp [z]
  have hd : (fun i => g (derivative (z i))) = v := by
    funext i
    rw [hz]
    exact eval_C
  have hs : (fun i => g (speed a p z (fun l => derivative (z l)) (order n) i)) =
      speed a p x v (order n) := by
    funext i
    rw [speed_map, hx, hd]
  change (((mat a p k).map f).map derivative).map g = _
  rw [hf, word_deriv ha hr hc z ht, Matrix.map_mul, combo_map, word_map, hs, hx]

private theorem direction_pol (a : Fin n → Vec r) (p : ℕ) (x v : Fin n → k) :
    (fun j => dif x v (pol a p k j)) =
      Matrix.vecMul (xi a k) ((mat a p k).map (dif x v)) := by
  funext j
  rw [Matrix.vecMul_apply, dotProduct]
  simp only [pol, phi, dif, map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ht (root a l) = 1
  · simp only [xi, h, ite_true, one_mul, mat]
    split <;> simp [dif]
  · simp [xi, h]

theorem get_direction {q : Fin n} {b : Fin n → k} (ha : Good p a) (hr : Regular a p k)
    (hc : Raise a p (Polynomial k)) (hb : Joint a p q b) (x : Fin n → k) :
    ∃ v : Fin n → k, v q = 1 ∧ (mat a p k).map (dif x v) = combo a p b * word a p x ∧
      ∀ j, dif x v (pol a p k j) = 0 := by
  obtain ⟨hq, hs, hbq, hξ⟩ := hb
  obtain ⟨v, hv, he, hspeed⟩ := speed_solve ha hs x
  have hm := direction_mat ha hr hc x hv
  rw [hspeed] at hm
  refine ⟨v, (he q hq).trans hbq, hm, ?_⟩
  have hd := direction_pol a p x v
  rw [hm, ← Matrix.vecMul_vecMul, hξ, Matrix.zero_vecMul] at hd
  exact fun j => congrFun hd j

end ECO
