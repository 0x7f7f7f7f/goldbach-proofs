import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Geo

noncomputable section
open scoped Classical
namespace MCV

section Ring

variable {K : Type} [CommRing K]

theorem form_add₁ (c : Cub K) (x y z t : V K) :
    form c (x + y) z t = form c x z t + form c y z t := by
  simp only [form, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem form_add₂ (c : Cub K) (x y z t : V K) :
    form c x (y + z) t = form c x y t + form c x z t := by
  simp only [form, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem form_add₃ (c : Cub K) (x y z t : V K) :
    form c x y (z + t) = form c x y z + form c x y t := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem form_smul₁ (c : Cub K) (r : K) (x y z : V K) :
    form c (r • x) y z = r * form c x y z := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem form_smul₂ (c : Cub K) (r : K) (x y z : V K) :
    form c x (r • y) z = r * form c x y z := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

theorem form_smul₃ (c : Cub K) (r : K) (x y z : V K) :
    form c x y (r • z) = r * form c x y z := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

@[simp] theorem form_zero₁ (c : Cub K) (y z : V K) : form c 0 y z = 0 := by
  simp [form]

@[simp] theorem form_zero₂ (c : Cub K) (x z : V K) : form c x 0 z = 0 := by
  simp [form]

@[simp] theorem form_zero₃ (c : Cub K) (x y : V K) : form c x y 0 = 0 := by
  simp [form]

theorem form_sum₁ {α : Type} (c : Cub K) (s : Finset α) (u : α → V K) (y z : V K) :
    form c (∑ i ∈ s, u i) y z = ∑ i ∈ s, form c (u i) y z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, form_add₁, ih]

theorem form_sum₂ {α : Type} (c : Cub K) (s : Finset α) (u : α → V K) (x z : V K) :
    form c x (∑ i ∈ s, u i) z = ∑ i ∈ s, form c x (u i) z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, form_add₂, ih]

theorem form_sum₃ {α : Type} (c : Cub K) (s : Finset α) (u : α → V K) (x y : V K) :
    form c x y (∑ i ∈ s, u i) = ∑ i ∈ s, form c x y (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, form_add₃, ih]

theorem form_first (c : Cub K) (i : I) (u v : V K) :
    form c (e K i) u v = ∑ j, ∑ k, c ![i,j,k] * u j * v k := by
  unfold form
  rw [Finset.sum_eq_single i]
  · simp [e]
  · intro r _ hr
    simp [e, hr]
  · simp

theorem form_two (c : Cub K) (i j : I) (v : V K) :
    form c (e K i) (e K j) v = ∑ k, c ![i,j,k] * v k := by
  rw [form_first, Finset.sum_eq_single j]
  · simp [e]
  · intro r _ hr
    simp [e, hr]
  · simp

theorem form_last (c : Cub K) (x y : V K) (k : I) :
    form c x y (e K k) = ∑ i, ∑ j, c ![i,j,k] * x i * y j := by
  simp [form, e, Pi.single_apply, mul_ite]

theorem form_basis (c : Cub K) (i j k : I) :
    form c (e K i) (e K j) (e K k) = c ![i,j,k] := by
  rw [form_two]
  simp [e, Pi.single_apply, mul_ite]

variable {c : Cub K}

omit [CommRing K] in
theorem Sym.swap₁₂ (hs : Sym c) (i j k : I) :
    c ![i,j,k] = c ![j,i,k] := by
  have he : ![j,i,k] ∘ Equiv.swap (0 : Fin 3) 1 = ![i,j,k] := by
    funext t
    fin_cases t <;> rfl
  rw [← he]
  exact hs _ _

omit [CommRing K] in
theorem Sym.swap₂₃ (hs : Sym c) (i j k : I) :
    c ![i,j,k] = c ![i,k,j] := by
  have he : ![i,k,j] ∘ Equiv.swap (1 : Fin 3) 2 = ![i,j,k] := by
    funext t
    fin_cases t <;> rfl
  rw [← he]
  exact hs _ _

theorem form_symm₁₂ (hs : Sym c) (x y z : V K) :
    form c x y z = form c y x z := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hs.swap₁₂ i j k]
  ring

theorem form_symm₂₃ (hs : Sym c) (x y z : V K) :
    form c x y z = form c x z y := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hs.swap₂₃ i j k]
  ring

end Ring

theorem cubic_of_symm {K : Type} [Field K] {c : Cub K} (hs : Sym c)
    (ht : ∀ i j k, c ![i,j,k] ≠ 0 ↔ tri i j k) : Cubic c :=
  ⟨ht, form_symm₁₂ hs, form_symm₂₃ hs⟩

end MCV
