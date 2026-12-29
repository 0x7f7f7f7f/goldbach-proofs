import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Common

noncomputable section
open scoped Classical Matrix
namespace ECO

variable {r n : ℕ} (a : Fin n → Vec r) (p : ℕ)
  {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)

theorem step_map (i : Fin n) (t : S) :
    (step a p i t).map f = step a p i (f t) := by
  ext l j
  cases j <;> cases l <;>
    simp only [step, Matrix.map_apply, Matrix.of_apply, map_add, apply_ite f,
      map_one, map_zero, map_mul, map_neg, map_intCast, map_natCast, map_pow, map_sum]

theorem gen_map (i : Fin n) :
    (gen a S p i).map f = gen a T p i := by
  ext l j
  cases j <;> cases l <;>
    simp only [gen, Matrix.map_apply, Matrix.of_apply, apply_ite f,
      map_one, map_zero, map_mul, map_neg, map_intCast, map_natCast]

theorem word_map (x : Fin n → S) :
    (word a p x).map f = word a p (fun i => f (x i)) := by
  rw [← RingHom.mapMatrix_apply, word, word, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, RingHom.mapMatrix_apply, step_map]

theorem phi_map (x : Fin n → S) (j : Slot r n) :
    f (phi a p x j) = phi a p (fun i => f (x i)) j := by
  rw [phi, phi, ← word_map a p f x]
  simp only [map_sum, apply_ite f, map_sub, map_one, map_zero, Matrix.map_apply]

theorem xi_map (j : Slot r n) : f (xi a S j) = xi a T j := by
  simp only [xi, apply_ite f, map_one, map_zero]

theorem tangent_map (i : Fin n) (j : Slot r n) :
    f (tangent a S p i j) = tangent a T p i j := by
  rw [tangent, tangent, ← gen_map a p f i]
  simp only [map_sum, map_mul, xi_map, Matrix.map_apply]

theorem step_zero (i : Fin n) : step a p i (0 : S) = 1 := by
  ext l j
  simp only [step, Matrix.of_apply, Matrix.one_apply, add_eq_left]
  cases j with
  | inl q => simp
  | inr z =>
    simp only
    split
    · cases l <;> simp
    · apply Finset.sum_eq_zero
      intro d hd
      have hpos : 0 < d := (Finset.mem_Icc.mp hd).1
      simp [zero_pow hpos.ne']

theorem word_zero : word a p (0 : Fin n → S) = 1 := by
  simp only [word, Pi.zero_apply, step_zero, List.ofFn_const, List.prod_replicate, one_pow]

theorem phi_eq (x : Fin n → S) :
    phi a p x = xi a S ᵥ* (word a p x - 1) := by
  funext j
  rw [phi, Matrix.vecMul_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : ht (root a l) = 1 <;> simp [xi, h, Matrix.one_apply]

theorem phi_zero : phi a p (0 : Fin n → S) = 0 := by
  rw [phi_eq, word_zero, sub_self, Matrix.vecMul_zero]

end ECO
