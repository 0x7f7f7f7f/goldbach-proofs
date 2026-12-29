import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [CommRing K]

theorem coord_rt (v : Space K) {a : L} (ha : Rt a) : coord v a = v.2 ⟨a,ha⟩ := by
  rw [coord, dite_eq_left ha]

theorem coord_not (v : Space K) {a : L} (ha : ¬ Rt a) : coord v a = 0 := by
  rw [coord, dite_eq_right ha]

@[simp] theorem coord_zero (a : L) : coord (0 : Space K) a = 0 := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_add (x y : Space K) (a : L) :
    coord (x + y) a = coord x a + coord y a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_neg (x : Space K) (a : L) : coord (-x) a = -coord x a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_sub (x y : Space K) (a : L) :
    coord (x - y) a = coord x a - coord y a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_smul (t : K) (x : Space K) (a : L) :
    coord (t • x) a = t * coord x a := by
  by_cases ha : Rt a
  · simp only [coord_rt _ ha]; rfl
  · simp [coord_not _ ha]

@[simp] theorem coord_cart (h : I → K) (a : L) : coord (cart h) a = 0 := by
  by_cases ha : Rt a <;> simp [coord, ha, cart]

theorem coord_rv (K : Type) [CommRing K] (a : L) {b : L} (hb : Rt b) :
    coord (rv K a) b = if b = a then 1 else 0 := by
  rw [coord_rt _ hb]
  rfl

theorem coord_sum {α : Type} (s : Finset α) (f : α → Space K) (a : L) :
    coord (∑ i ∈ s, f i) a = ∑ i ∈ s, coord (f i) a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, coord_add, ih]

theorem space_ext {x y : Space K} (h : ∀ i, x.1 i = y.1 i)
    (g : ∀ a, Rt a → coord x a = coord y a) : x = y := by
  refine Prod.ext (funext h) (funext ?_)
  rintro ⟨a, ha⟩
  have t := g a ha
  rwa [coord_rt _ ha, coord_rt _ ha] at t

@[simp] theorem charge_zero (a : L) : charge a (0 : I → K) = 0 := by
  simp [charge]

@[simp] theorem charge_add (a : L) (h h' : I → K) :
    charge a (h+h') = charge a h + charge a h' := by
  simp [charge, mul_add, Finset.sum_add_distrib]

@[simp] theorem charge_smul (a : L) (t : K) (h : I → K) :
    charge a (t • h) = t * charge a h := by
  simp [charge, Finset.mul_sum, mul_left_comm]

def rootOp (K : Type) [CommRing K] (a : L) : Op K where
  toFun v := ((fun i => -(coord v (-a) * (a i : K))),
    fun b => (if b.val = a then -charge a v.1 else 0) +
      sign K a (b.val - a) * coord v (b.val - a))
  map_add' x y := by
    apply Prod.ext
    · funext i
      simp [add_mul, add_comm]
    · funext b
      by_cases h : b.val = a <;> simp [h, mul_add]
      ring
  map_smul' t x := by
    apply Prod.ext
    · funext i
      simp [mul_assoc]
    · funext b
      by_cases h : b.val = a <;> simp [h] <;> ring

def torOp (h : I → K) : Op K where
  toFun v := (0, fun b => charge b.val h * v.2 b)
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [mul_add]
  map_smul' t x := by
    apply Prod.ext <;> funext i <;> simp [mul_left_comm]

def quad (K : Type) [CommRing K] (a : L) : Op K where
  toFun v := coord v (-a) • rv K a
  map_add' x y := by simp [add_smul]
  map_smul' t x := by simp [smul_smul]

def x (a : L) (z : K) : Op K := 1 + z • rootOp K a + z ^ 2 • quad K a

theorem x_apply (a : L) (z : K) (v : Space K) :
    x a z v = v + z • rootOp K a v + z ^ 2 • (coord v (-a) • rv K a) := rfl

theorem coord_rootOp (a : L) (v : Space K) {b : L} (hb : Rt b) :
    coord (rootOp K a v) b = (if b = a then -charge a v.1 else 0) +
      sign K a (b - a) * coord v (b - a) := by
  rw [coord_rt _ hb]
  rfl

end EFC
