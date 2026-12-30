import Mathlib

theorem Conjectures.LanglandsBridges.DanusStabilizerHeckeTranspose : (by
  classical
  exact
    ∀ (k X I : Type) [Field k] [CharZero k] (m : X → ℕ)
      (K : I → X → X → k) (f : X → k) (c : I → k),
      let T := fun i (h : X → k) x => ∑ᶠ y, K i x y * h y
      let L := fun h : X → k => ∑ᶠ x, h x * f x / (m x : k)
      (∀ x, 0 < m x) →
      (∀ i x, (Function.support (K i x)).Finite) →
      (∀ i x y, (m y : k) * K i x y = (m x : k) * K i y x) →
      (∀ i h, (Function.support h).Finite → L (T i h) = c i * L h) →
      ∀ i, T i f = c i • f) := by
  classical
  intro k X I _ _ m K f c T L hm hf hs he i
  funext x
  let h : X → k := fun y => if y = x then 1 else 0
  have fh : (Function.support h).Finite := (Set.finite_singleton x).subset (by simp [Function.support,h])
  have tt (y : X) : T i h y = K i y x := by
    unfold T
    rw [finsum_eq_single _ x (by intro y hy; simp [h,hy])]
    simp [h]
  have ll : L h = f x / (m x : k) := by
    unfold L
    rw [finsum_eq_single _ x (by intro y hy; simp [h,hy])]
    simp [h]
  have nz (y : X) : (m y : k) ≠ 0 := by exact_mod_cast (hm y).ne'
  have e : L (T i h) = T i f x / (m x : k) := by
    unfold L T
    rw [div_eq_mul_inv, finsum_mul]
    apply finsum_congr
    intro y
    change T i h y * f y / (m y : k) = _
    rw [tt, ←div_eq_mul_inv, div_eq_div_iff (nz _) (nz _)]
    linear_combination -f y * hs i x y
  have s := he i h fh
  rw [ll,e, ← mul_div_assoc] at s
  exact (div_left_inj' (nz x)).mp s
