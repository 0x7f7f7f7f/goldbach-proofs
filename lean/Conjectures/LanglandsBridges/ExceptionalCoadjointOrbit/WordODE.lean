import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Move
import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Natural

noncomputable section
open scoped Classical
open Polynomial
namespace ECO

variable {p r n : ℕ} {a : Fin n → Vec r} {S : Type} [CommRing S]

theorem combo_map (a : Fin n → Vec r) (p : ℕ) {S T : Type} [CommRing S] [CommRing T]
    (f : S →+* T) (x : Fin n → S) :
    (combo a p x).map f = combo a p (fun i => f (x i)) := by
  apply Matrix.ext
  intro l j
  simp only [combo, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← gen_map a p f i, Matrix.map_apply]

private theorem deriv_mul {J : Type} [Fintype J] (A B : Matrix J J (Polynomial S)) :
    (A * B).map derivative = A.map derivative * B + A * B.map derivative := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, derivative_sum,
    derivative_mul, Finset.sum_add_distrib]

-- For a root of lower weight the scalar derivative vanishes before Regular is needed.
private theorem step_deriv (hr : Regular a p S) (i : Fin n) (t : Polynomial S)
    (ht : wt a i < p + 1 → derivative t = 0) :
    (step a p i t).map derivative = (derivative t • gen a (Polynomial S) p i) * step a p i t := by
  have hs : (step a p i X).map (compRingHom t) = step a p i t := by
    rw [step_map]
    change step a p i (X.comp t) = _
    rw [X_comp]
  have hchain : (step a p i t).map derivative =
      derivative t • ((step a p i X).map derivative).map (compRingHom t) := by
    rw [← hs]
    apply Matrix.ext
    intro j l
    exact derivative_comp (step a p i X j l) t
  rw [hchain]
  rcases lt_or_ge (wt a i) (p + 1) with hi | hi
  · rw [ht hi, zero_smul, zero_smul, zero_mul]
  · rw [hr i hi, Matrix.map_mul, gen_map, gen_map, hs, Matrix.smul_mul]

private theorem combo_single_add (a : Fin n → Vec r) (p : ℕ) (i : Fin n) (t : S)
    (v : Fin n → S) :
    combo a p (Pi.single i t + v) = t • gen a S p i + combo a p v := by
  simp [combo, Pi.single_apply, add_smul, ite_smul, Finset.sum_add_distrib]

-- Interchange the two root sums to express the change of coefficients in move.
private theorem combo_move (a : Fin n → Vec r) (p : ℕ) (i : Fin n) (t : S) (v : Fin n → S) :
    combo a p (move a p i t v) =
      ∑ j, v j • (gen a S p j + t • combo a p (fun l => (br a p i j l : S))) := by
  simp only [combo, move, add_smul, smul_add, Finset.sum_add_distrib, mul_smul,
    Finset.sum_smul, Finset.smul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  exact smul_comm _ _ _

private theorem step_combo (hc : Raise a p S) (i : Fin n) (t : S) {v : Fin n → S}
    (hv : Tall a p v) :
    step a p i t * combo a p v = combo a p (move a p i t v) * step a p i t := by
  rw [combo_move, combo, Matrix.mul_sum, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_smul, Matrix.smul_mul]
  rcases lt_or_ge (wt a j) (p + 1) with hj | hj
  · rw [hv j hj, zero_smul, zero_smul]
  · rw [hc i j hj t]

theorem word_deriv (ha : Good p a) (hr : Regular a p S) (hc : Raise a p (Polynomial S))
    (x : Fin n → Polynomial S) (hv : Tall a p (fun i => derivative (x i))) :
    (word a p x).map derivative =
      combo a p (speed a p x (fun i => derivative (x i)) (order n)) * word a p x := by
  let f (i : Fin n) := step a p i (x i)
  let v (i : Fin n) := derivative (x i)
  suffices h : ∀ L : List (Fin n), (L.map f).prod.map derivative =
      combo a p (speed a p x v L) * (L.map f).prod by
    have he : ((order n).map f).prod = word a p x := by
      rw [order, List.map_ofFn]
      rfl
    rw [← he]
    exact h (order n)
  intro L
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, speed]
    have hzero : combo a p (0 : Fin n → Polynomial S) = 0 := by simp [combo]
    rw [hzero, zero_mul]
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split <;> simp
  | cons i L ih =>
    have hm := step_combo hc i (x i) (speed_tall ha x hv L)
    rw [List.map_cons, List.prod_cons, deriv_mul, ih, speed, combo_single_add]
    dsimp only [f, v]
    rw [step_deriv hr i _ (hv i), Matrix.add_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (step a p i (x i)), hm, Matrix.mul_assoc]

end ECO
