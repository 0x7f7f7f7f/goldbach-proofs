import Mathlib

theorem Conjectures.LanglandsBridges.DanusTripleCurveStableLattice : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharP R 2]
      (t y z w : R) (a b : ℕ), t ≠ 0 →
      let L := fun v : Fin 3 → R => ∃ p q r : R,
        v = ![t^(a+b)*p + y*t^b*q + (w+y*z)*r, t^b*q+z*r, r]
      ((∀ v, L v → L ![0,v 0,v 1]) ↔
        t^a ∣ w+y^2 ∧ t^b ∣ w+y*z+z^2 ∧ t^(a+b) ∣ (y+z)*w+y^2*z)) := by
  intro R _ _ _ t y z w a b ht L
  have htwo : (2 : R) = 0 := by
    simpa using (CharP.cast_eq_zero R 2)
  have test (x u : R) : L ![0, x, u] ↔
      t^b ∣ x + z*u ∧ t^(a+b) ∣ y*x + w*u := by
    constructor
    · rintro ⟨p, q, r, he⟩
      have hr : u = r := congrFun he 2
      subst r
      have h0 : 0 = t^(a+b)*p + y*t^b*q + (w+y*z)*u := congrFun he 0
      have h1 : x = t^b*q + z*u := congrFun he 1
      refine ⟨⟨q, ?_⟩, ⟨-p, ?_⟩⟩
      · linear_combination h1 + z*u*htwo
      · linear_combination y*h1 - h0
    · rintro ⟨⟨q, hq⟩, ⟨p, hp⟩⟩
      have h1 : x = t^b*q + z*u := by
        linear_combination hq - z*u*htwo
      have h0 : 0 = t^(a+b)*(-p) + y*t^b*q + (w+y*z)*u := by
        linear_combination y*h1 - hp
      refine ⟨-p, q, u, ?_⟩
      funext i
      fin_cases i
      · exact h0
      · exact h1
      · rfl
  constructor
  · intro hs
    have hv : L ![y*t^b, t^b, 0] := ⟨0, 1, 0, by simp⟩
    have hu : L ![w+y*z, z, 1] := ⟨0, 0, 1, by simp⟩
    have hv' := (test (y*t^b) (t^b)).mp (hs _ hv)
    have hu' := (test (w+y*z) z).mp (hs _ hu)
    obtain ⟨p, hp⟩ := hv'.2
    refine ⟨⟨p, ?_⟩, ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero b ht)
      rw [pow_add] at hp
      linear_combination hp
    · simpa only [pow_two] using hu'.1
    · rw [show (y+z)*w+y^2*z = y*(w+y*z)+w*z by ring]
      exact hu'.2
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩, ⟨e, he⟩⟩ v ⟨p, q, r, rfl⟩
    apply (test (t^(a+b)*p + y*t^b*q + (w+y*z)*r) (t^b*q+z*r)).mpr
    constructor
    · refine ⟨t^a*p + (y+z)*q + d*r, ?_⟩
      rw [pow_add]
      linear_combination r*hd
    · refine ⟨y*p + c*q + e*r, ?_⟩
      rw [pow_add] at he ⊢
      linear_combination t^b*q*hc + r*he
