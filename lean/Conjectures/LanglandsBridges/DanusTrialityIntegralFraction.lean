import Mathlib

theorem Conjectures.LanglandsBridges.DanusTrialityIntegralFraction : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (z u h a : R),
      z^2 + z + 1 = 0 → IsUnit (2 : R) → IsUnit (u + z + 1) → IsUnit (u - (z + 1)) →
      let l := z - 1
      let F := fun x => h * (x^3 + 3*l^2*x) - a * (1 - z^2*x^2)
      let T := fun x y => (x + z + 1)*y = (z+1)*x + l^2
      F u = 0 → ∃! v, T u v ∧ F v = 0 ∧ IsUnit (v + z + 1) ∧
        ∃ w, T v w ∧ T w u ∧ F w = 0 ∧ IsUnit (w + z + 1)) := by
  intro R _ z u h a hz h2 hu hm l F T hF
  let c := z+1
  have hl : l^2 = -3*c^2 := by dsimp [c,l]; linear_combination 4*hz
  have hc : c * (-z) = 1 := by dsimp [c]; linear_combination -hz
  have hcu : IsUnit c := isUnit_of_mul_isUnit_left (show IsUnit (c*(-z)) by rw [hc]; exact isUnit_one)
  have hc2 : z^2*c^2 = 1 := by
    calc
      _ = (c * (-z))^2 := by ring
      _ = 1 := by rw [hc, one_pow]
  have hu' : IsUnit (u+c) := by dsimp [c]; rwa [← add_assoc]
  have te (x y : R) : T x y ↔ (x+c)*y = c*x-3*c^2 := by
    dsimp [T]; rw [add_assoc,hl]; change (x+c)*y = c*x + -3*c^2 ↔ _
    rw [neg_mul, sub_eq_add_neg]
  have fe (x : R) : F x = h*(x^3-9*c^2*x)-a*z^2*(c^2-x^2) := by
    dsimp [F]; rw [hl]; linear_combination a*hc2
  have step (x : R) (hx : IsUnit (x+c)) (hx' : IsUnit (x-c)) (hf : F x = 0) :
      ∃ y, T x y ∧ F y = 0 ∧ IsUnit (y+c) ∧ IsUnit (y-c) := by
    obtain ⟨y,hy⟩ := hx.dvd (a := c*x-3*c^2)
    refine ⟨y,(te x y).mpr hy.symm,?_,?_,?_⟩
    · apply (hx.pow 3).mul_left_cancel
      rw [mul_zero]
      calc
        _ = h*(((x+c)*y)^3-9*c^2*(x+c)^2*((x+c)*y)) -
              a*z^2*((x+c)^3*c^2-(x+c)*((x+c)*y)^2) := by rw [fe]; ring
        _ = -8*c^3 * F x := by rw [← hy,fe]; ring
        _ = 0 := by rw [hf,mul_zero]
    · apply isUnit_of_mul_isUnit_right (x := x+c)
      rw [mul_add, ← hy, show c*x-3*c^2 + (x+c)*c = 2*c*(x-c) by ring]
      exact (h2.mul hcu).mul hx'
    · apply isUnit_of_mul_isUnit_right (x := x+c)
      rw [mul_sub, ← hy, show c*x-3*c^2 - (x+c)*c = -((2*c)^2) by ring]
      exact ((h2.mul hcu).pow 2).neg
  obtain ⟨v,ht,hv,hv1,hv2⟩ := step u hu' hm hF
  obtain ⟨w,ht',hw,hw1,_⟩ := step v hv1 hv2 hv
  refine ⟨v,⟨ht,hv,by rwa [add_assoc],w,ht',?_,hw,by rwa [add_assoc]⟩,?_⟩
  · apply (te w u).mpr
    apply (h2.mul hcu).mul_left_cancel
    linear_combination (c-w)*((te u v).mp ht) + (u+c)*((te v w).mp ht')
  · intro y hy
    exact hu'.mul_left_cancel (((te u y).mp hy.1).trans ((te u v).mp ht).symm)
