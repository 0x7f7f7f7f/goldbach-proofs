import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.DanusCubicOddJacobi : (by
  classical
  exact
    ∀ (k W : Type) [Field k] [CharZero k] [AddCommGroup W] [Module k W]
      (B : W →ₗ[k] W →ₗ[k] Module.Dual k W)
      (D : Module.Dual k W →ₗ[k] Module.Dual k W →ₗ[k] W) (c : k),
      c ≠ 0 → (∀ x y, B x y = B y x) → (∀ x y z, B x y z = B x z y) →
      (∀ m n, D m n = D n m) →
      (∀ x, D (B x x) (B x x) = (c * B x x x) • x) →
      let T := fun (x : W) (m : Module.Dual k W) (u : W) =>
        m u • x + (m x / 3) • u - (4/(3*c)) • D m (B x u)
      (∀ x u, (4 : k) • D (B x x) (B x u) =
        c • ((3 * B x x u) • x + B x x x • u)) ∧
        ∀ x y z u, T x (B y z) u + T y (B z x) u + T z (B x y) u = 0) := by
  classical
  intro k W _ _ _ _ B D c hc hb hs hd h T
  let P := fun x u : W => (4 : k) • D (B x x) (B x u) -
    c • ((3 * B x x u) • x + B x x x • u)
  have anti (x u : W) : P x u + P u x = 0 := by
    have hxu : B x u u = B u u x := by rw [hb x u, hs u x u]
    have ha := h (x + u)
    have hb' := h (x - u)
    apply smul_right_injective W (show (2 : k) ≠ 0 by norm_num)
    simp only [P, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hb u x,
      hs x u x, hxu, hd (B x u) (B x x), hd (B x u) (B u u)] at ha hb' ⊢
    linear_combination (norm := module) ha - hb'
  have pol (x u : W) : (4 : k) • D (B x x) (B x u) =
      c • ((3 * B x x u) • x + B x x x • u) := by
    have p1 : P x (u+u) = (2:k) • P x u := by
      simp only [P, map_add]
      module
    have p2 : P (u+u) x = (8:k) • P u x := by
      simp only [P, map_add, LinearMap.add_apply]
      module
    have h1 := anti x u
    have h2 := anti x (u+u)
    rw [p1, p2] at h2
    apply sub_eq_zero.mp
    change P x u = 0
    apply smul_right_injective W (show (6 : k) ≠ 0 by norm_num)
    linear_combination (norm := module) (8:k) • h1 - h2
  refine ⟨pol, ?_⟩
  intro x y z u
  have diag (a : W) : T a (B a a) u = 0 := by
    have h3 : (3:k) * c ≠ 0 := mul_ne_zero (by norm_num) hc
    apply smul_right_injective W h3
    dsimp [T]
    rw [smul_sub, smul_add, smul_smul, smul_smul, smul_smul,
      show 3*c*(4/(3*c)) = (4:k) by field_simp,
      show 3*c*(B a a a / 3) = c*B a a a by ring, pol a u]
    module
  have t1 (a b : W) (m : Module.Dual k W) : T (a+b) m u = T a m u + T b m u := by
    simp only [T, map_add, LinearMap.add_apply, add_div]
    module
  have t2 (a : W) (m n : Module.Dual k W) : T a (m+n) u = T a m u + T a n u := by
    simp only [T, map_add, LinearMap.add_apply, add_div]
    module
  have a := diag (x+y+z)
  have b := diag (x+y)
  have d := diag (x+z)
  have e := diag (y+z)
  simp only [map_add, LinearMap.add_apply, t1, t2, hb y x, hb x z, hb z y] at a b d e
  apply smul_right_injective W (show (2 : k) ≠ 0 by norm_num)
  linear_combination (norm := module) a - b - d - e + diag x + diag y + diag z
