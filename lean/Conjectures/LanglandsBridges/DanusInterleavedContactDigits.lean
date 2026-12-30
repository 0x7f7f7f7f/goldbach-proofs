import Mathlib
open PowerSeries

theorem Conjectures.LanglandsBridges.DanusInterleavedContactDigits : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (r c x y z w : PowerSeries k)
      (l L : ℕ), 0 < l → L+2 ≤ 8*l →
      let t : PowerSeries k := PowerSeries.X
      t ∣ r → ¬ t^2 ∣ r → t^l ∣ x → t^l ∣ y →
      let H := fun a b : PowerSeries k => b^2 + r*a^2 + c*a^5
      (t^L ∣ H x z - H y w ↔ (t^(L/2) ∣ x-y ∧ t^((L+1)/2) ∣ z-w))) := by
  intro k _ _ r c x y z w l L hl hL t hr hr' hx hy H
  have dv (m : ℕ) (f : PowerSeries k) : t^m ∣ f ↔ (m : ENat) ≤ order f :=
    X_pow_dvd_iff.trans nat_le_order_iff.symm
  have hro : order r = 1 := by
    have lo : (X : PowerSeries k)^1 ∣ r := by rw [pow_one]; exact hr
    rw [← Nat.cast_one (R := ENat), order_eq_nat]
    refine ⟨?_, X_pow_dvd_iff.mp lo⟩
    intro h
    apply hr'
    apply X_pow_dvd_iff.mpr
    intro i hi
    by_cases he : i = 1
    · exact he.symm ▸ h
    · exact X_pow_dvd_iff.mp lo i (by omega)
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  let D := (z-w)^2 + r*(x-y)^2
  let E := c*(x^5-y^5)
  have eq : H x z - H y w = D + E := by
    unfold H D E
    have sq (a b : PowerSeries k) : (a-b)^2 = a^2-b^2 := by
      have hz : (2 : PowerSeries k) = 0 := by
        have hz' := congrArg (PowerSeries.C : k →+* PowerSeries k) (CharP.cast_eq_zero k 2)
        rw [map_natCast, map_zero, Nat.cast_ofNat] at hz'
        exact hz'
      linear_combination (b^2-a*b) * hz
    rw [sq, sq]
    ring
  have eo : order (x-y) + ↑(4*l) ≤ order E := by
    let d := c * (u^4 + u^3*v + u^2*v^2 + u*v^3 + v^4)
    have e : E = (x-y)*t^(4*l)*d := by
      unfold E d
      rw [hu, hv, Nat.mul_comm 4 l, pow_mul]
      ring
    rw [e, PowerSeries.order_mul, PowerSeries.order_mul, show order (t^(4*l)) =
      ↑(4*l) from order_X_pow _]
    exact le_self_add
  have exactD : order D = min (order (z-w) + order (z-w))
      (1 + (order (x-y) + order (x-y))) ∨
      order (z-w) + order (z-w) = 1 + (order (x-y) + order (x-y)) := by
    apply or_iff_not_imp_right.mpr
    intro ne
    unfold D
    rw [order_add_of_order_ne]
    · simp only [PowerSeries.order_mul, PowerSeries.order_pow, hro, two_nsmul]
    · simpa only [PowerSeries.order_mul, PowerSeries.order_pow, hro, two_nsmul] using ne
  have minD := min_order_le_order_add ((z-w)^2) (r*(x-y)^2)
  change _ ≤ order D at minD
  simp only [PowerSeries.order_mul, PowerSeries.order_pow, hro, two_nsmul] at minD
  rw [eq, dv, dv, dv]
  have arith (a b d : ENat) (hd : min (b+b) (1+(a+a)) ≤ d)
      (hex : d = min (b+b) (1+(a+a)) ∨ b+b = 1+(a+a)) :
      ((L : ENat) ≤ d ↔ ↑(L/2) ≤ a ∧ ↑((L+1)/2) ≤ b) ∧
      (¬(L : ENat) ≤ d → d < a + ↑(4*l)) := by
    rw [min_le_iff] at hd
    have hn : (b+b = 1+(a+a)) ∨ d ≤ b+b ∧ d ≤ 1+(a+a) := by
      rcases hex with h|h
      · exact Or.inr (le_min_iff.mp h.le)
      · exact Or.inl h
    clear hex
    enat_to_nat <;> (try simp at hn hd ⊢) <;> omega
  obtain ⟨ha, hb⟩ := arith _ _ _ minD exactD
  rw [← ha]
  constructor
  · intro hh
    by_contra ht
    rw [order_add_of_order_ne D E ((hb ht).trans_le eo).ne] at hh
    exact ht (le_min_iff.mp hh).1
  · intro hd
    apply le_trans _ (min_order_le_order_add D E)
    apply le_min hd
    apply le_trans _ eo
    have h1 := (ha.mp hd).1
    generalize order (x-y) = a at h1 ⊢
    clear minD exactD arith eo ha hb hd
    enat_to_nat <;> omega
