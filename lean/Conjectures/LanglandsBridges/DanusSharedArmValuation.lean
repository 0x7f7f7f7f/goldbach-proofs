import Mathlib

theorem Conjectures.LanglandsBridges.DanusSharedArmValuation : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] (U V : PowerSeries k) (b : ℕ),
      PowerSeries.X^(2*b) ∣ U^2 + U*V + V^2 →
      ¬ PowerSeries.X^b ∣ U + V →
      PowerSeries.order U = PowerSeries.order V ∧
        PowerSeries.order V = PowerSeries.order (U+V) ∧
        PowerSeries.order (U+V) < b) := by
  intro k _ _ U V b h hn
  rw [PowerSeries.X_pow_dvd_iff,← PowerSeries.nat_le_order_iff] at h hn
  have low := lt_of_not_ge hn
  have side (x y : PowerSeries k)
      (e : ((2*b : ℕ) : ENat) ≤ (x^2+x*y+y^2).order) (lt : x.order < y.order) :
      (b : ENat) ≤ x.order := by
    have xf : x ≠ 0 := fun ex => by rw [ex,PowerSeries.order_zero] at lt; exact not_top_lt lt
    have h1 : (x^2).order < (x*y).order := by
      rw [PowerSeries.order_pow,two_smul,PowerSeries.order_mul]
      rw [← PowerSeries.coe_toNat_order xf] at lt ⊢
      by_cases ey : y = 0
      · simp [ey]
      rw [← PowerSeries.coe_toNat_order ey] at lt ⊢
      norm_cast at lt ⊢
      omega
    have h2 : (x^2).order < (y^2).order := by
      rw [PowerSeries.order_pow,PowerSeries.order_pow,two_smul,two_smul]
      rw [← PowerSeries.coe_toNat_order xf] at lt ⊢
      by_cases ey : y = 0
      · simp [ey]
      rw [← PowerSeries.coe_toNat_order ey] at lt ⊢
      norm_cast at lt ⊢
      omega
    have e1 : (x^2+x*y).order = (x^2).order := by
      rw [PowerSeries.order_add_of_order_ne _ _ h1.ne,inf_eq_left.mpr h1.le]
    have e2 : (x^2+x*y).order < (y^2).order := e1.trans_lt h2
    rw [PowerSeries.order_add_of_order_ne _ _ e2.ne,inf_eq_left.mpr e2.le,e1,
      PowerSeries.order_pow,two_smul] at e
    rw [← PowerSeries.coe_toNat_order xf] at e ⊢
    norm_cast at e ⊢
    omega
  have eq (x y : PowerSeries k)
      (e : ((2*b : ℕ) : ENat) ≤ (x^2+x*y+y^2).order)
      (f : min x.order y.order < b) : x.order = y.order := by
    rcases lt_trichotomy x.order y.order with l|l|l
    · rw [min_eq_left l.le] at f
      exact (not_le_of_gt f (side x y e l)).elim
    · exact l
    · rw [min_eq_right l.le] at f
      have h' : ((2*b : ℕ) : ENat) ≤ (y^2+y*x+x^2).order := by
        rw [show y^2+y*x+x^2 = x^2+x*y+y^2 by ring]
        exact e
      exact (not_le_of_gt f (side y x h' l)).elim
  refine ⟨eq U V h ((PowerSeries.min_order_le_order_add U V).trans_lt low),?_,low⟩
  have e : ((2*b : ℕ) : ENat) ≤ ((-V)^2+(-V)*(U+V)+(U+V)^2).order := by
    rw [show (-V)^2+(-V)*(U+V)+(U+V)^2 = U^2+U*V+V^2 by ring]
    exact h
  simpa only [PowerSeries.order_neg] using eq (-V) (U+V) e ((min_le_right _ _).trans_lt low)
