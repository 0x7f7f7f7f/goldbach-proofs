import Mathlib

theorem Conjectures.CenterManuscripts.FenugreekLovageBorage : (let R := fun (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ) => ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2); let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a c : ℚ × ℚ × ℚ × ℚ × ℚ) (x y : ℚ), (R a (0) (0) = - a.2.2.2.2 ∧ R a (1) (0) = - 1 - a.2.1 - a.2.2.2.1 - a.2.2.2.2 ∧ R a (- 1) (0) = 1 - a.2.1 + a.2.2.2.1 - a.2.2.2.2 ∧ R a (0) (1) = 1 + a.2.2.1 - a.2.2.2.2 ∧ R a (0) (- 1) = 1 - a.2.2.1 - a.2.2.2.2 ∧ R a (1) (1) = a.1 + a.2.2.1 - a.2.1 - a.2.2.2.1 - a.2.2.2.2 ∧ R a (0) (1) + R a (0) (- 1) = 2 + 2 * R a (0) (0)) ∧ (a.1 = R a (1) (1) - 1 - (R a (0) (1) - R a (0) (- 1)) / 2 - R a (1) (0) ∧ a.2.1 = R a (0) (0) - (R a (1) (0) + R a (- 1) (0)) / 2 ∧ a.2.2.1 = (R a (0) (1) - R a (0) (- 1)) / 2 ∧ a.2.2.2.1 = - 1 - (R a (1) (0) - R a (- 1) (0)) / 2 ∧ a.2.2.2.2 = - R a (0) (0)) ∧ (R a (x) (y) = y ^ 2 - x ^ 3 + (R a (1) (1) - 1 - (R a (0) (1) - R a (0) (- 1)) / 2 - R a (1) (0)) * x * y + ((R a (0) (1) - R a (0) (- 1)) / 2) * y - (R a (0) (0) - (R a (1) (0) + R a (- 1) (0)) / 2) * x ^ 2 - (- 1 - (R a (1) (0) - R a (- 1) (0)) / 2) * x + R a (0) (0) ∧ ((W a).toAffine.Equation (x) (y) ↔ y ^ 2 - x ^ 3 + (R a (1) (1) - 1 - (R a (0) (1) - R a (0) (- 1)) / 2 - R a (1) (0)) * x * y + ((R a (0) (1) - R a (0) (- 1)) / 2) * y - (R a (0) (0) - (R a (1) (0) + R a (- 1) (0)) / 2) * x ^ 2 - (- 1 - (R a (1) (0) - R a (- 1) (0)) / 2) * x + R a (0) (0) = 0) ∧ ((W a).toAffine.Equation (0) (0) ↔ R a (0) (0) = 0) ∧ ((W a).toAffine.Equation (1) (0) ↔ R a (1) (0) = 0) ∧ ((W a).toAffine.Equation (- 1) (0) ↔ R a (- 1) (0) = 0) ∧ ((W a).toAffine.Equation (0) (1) ↔ R a (0) (1) = 0) ∧ ((W a).toAffine.Equation (0) (- 1) ↔ R a (0) (- 1) = 0) ∧ ((W a).toAffine.Equation (1) (1) ↔ R a (1) (1) = 0)) ∧ (((R a (0) (0) = R c (0) (0) ∧ R a (1) (0) = R c (1) (0) ∧ R a (- 1) (0) = R c (- 1) (0) ∧ R a (0) (1) = R c (0) (1) ∧ R a (0) (- 1) = R c (0) (- 1) ∧ R a (1) (1) = R c (1) (1)) ↔ (a.1 = c.1 ∧ a.2.1 = c.2.1 ∧ a.2.2.1 = c.2.2.1 ∧ a.2.2.2.1 = c.2.2.2.1 ∧ a.2.2.2.2 = c.2.2.2.2)) ∧ 2 * |a.1 - c.1| ≤ 2 * |(R a (1) (1) - R c (1) (1))| + |(R a (0) (1) - R c (0) (1))| + |(R a (0) (- 1) - R c (0) (- 1))| + 2 * |(R a (1) (0) - R c (1) (0))| ∧ 2 * |a.2.1 - c.2.1| ≤ 2 * |(R a (0) (0) - R c (0) (0))| + |(R a (1) (0) - R c (1) (0))| + |(R a (- 1) (0) - R c (- 1) (0))| ∧ 2 * |a.2.2.1 - c.2.2.1| ≤ |(R a (0) (1) - R c (0) (1))| + |(R a (0) (- 1) - R c (0) (- 1))| ∧ 2 * |a.2.2.2.1 - c.2.2.2.1| ≤ |(R a (1) (0) - R c (1) (0))| + |(R a (- 1) (0) - R c (- 1) (0))| ∧ |a.2.2.2.2 - c.2.2.2.2| = |(R a (0) (0) - R c (0) (0))|) ∧ (2 * |a.1| ≤ 2 * |R a (1) (1)| + 2 + |R a (0) (1)| + |R a (0) (- 1)| + 2 * |R a (1) (0)| ∧ 2 * |a.2.1| ≤ 2 * |R a (0) (0)| + |R a (1) (0)| + |R a (- 1) (0)| ∧ 2 * |a.2.2.1| ≤ |R a (0) (1)| + |R a (0) (- 1)| ∧ 2 * |a.2.2.2.1| ≤ 2 + |R a (1) (0)| + |R a (- 1) (0)| ∧ |a.2.2.2.2| = |R a (0) (0)|) ∧ ((((W a).toAffine.Equation (0) (0) ∧ (W a).toAffine.Equation (1) (0) ∧ (W a).toAffine.Equation (- 1) (0) ∧ (W a).toAffine.Equation (0) (1) ∧ (W a).toAffine.Equation (1) (1)) ↔ (a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2.1 = - 1 ∧ a.2.2.2.1 = - 1 ∧ a.2.2.2.2 = 0)) ∧ ((a.1 = 0 ∧ a.2.1 = 0 ∧ a.2.2.1 = - 1 ∧ a.2.2.2.1 = - 1 ∧ a.2.2.2.2 = 0) → R a (0) (- 1) = 2 ∧ ¬ (W a).toAffine.Equation (0) (- 1))) ∧ (∀ M : ℚ, (|R a (0) (0)| ≤ M ∧ |R a (1) (0)| ≤ M ∧ |R a (- 1) (0)| ≤ M ∧ |R a (0) (1)| ≤ M ∧ |R a (0) (- 1)| ≤ M ∧ |R a (1) (1)| ≤ M) → 0 ≤ M ∧ |a.1| ≤ 1 + 3 * M ∧ |a.2.1| ≤ 2 * M ∧ |a.2.2.1| ≤ M ∧ |a.2.2.2.1| ≤ 1 + M ∧ |a.2.2.2.2| ≤ M)) := by
  intro R W a c x y
  have hv00 : R a (0) (0) = - a.2.2.2.2 := by
    show ((0) ^ 2 + a.1 * (0) * (0) + a.2.2.1 * (0) - (0) ^ 3 - a.2.1 * (0) ^ 2 - a.2.2.2.1 * (0) - a.2.2.2.2) = - a.2.2.2.2
    ring
  have hc00 : R c (0) (0) = - c.2.2.2.2 := by
    show ((0) ^ 2 + c.1 * (0) * (0) + c.2.2.1 * (0) - (0) ^ 3 - c.2.1 * (0) ^ 2 - c.2.2.2.1 * (0) - c.2.2.2.2) = - c.2.2.2.2
    ring
  have hv10 : R a (1) (0) = - 1 - a.2.1 - a.2.2.2.1 - a.2.2.2.2 := by
    show ((0) ^ 2 + a.1 * (1) * (0) + a.2.2.1 * (0) - (1) ^ 3 - a.2.1 * (1) ^ 2 - a.2.2.2.1 * (1) - a.2.2.2.2) = - 1 - a.2.1 - a.2.2.2.1 - a.2.2.2.2
    ring
  have hc10 : R c (1) (0) = - 1 - c.2.1 - c.2.2.2.1 - c.2.2.2.2 := by
    show ((0) ^ 2 + c.1 * (1) * (0) + c.2.2.1 * (0) - (1) ^ 3 - c.2.1 * (1) ^ 2 - c.2.2.2.1 * (1) - c.2.2.2.2) = - 1 - c.2.1 - c.2.2.2.1 - c.2.2.2.2
    ring
  have hvm10 : R a (- 1) (0) = 1 - a.2.1 + a.2.2.2.1 - a.2.2.2.2 := by
    show ((0) ^ 2 + a.1 * (- 1) * (0) + a.2.2.1 * (0) - (- 1) ^ 3 - a.2.1 * (- 1) ^ 2 - a.2.2.2.1 * (- 1) - a.2.2.2.2) = 1 - a.2.1 + a.2.2.2.1 - a.2.2.2.2
    ring
  have hcm10 : R c (- 1) (0) = 1 - c.2.1 + c.2.2.2.1 - c.2.2.2.2 := by
    show ((0) ^ 2 + c.1 * (- 1) * (0) + c.2.2.1 * (0) - (- 1) ^ 3 - c.2.1 * (- 1) ^ 2 - c.2.2.2.1 * (- 1) - c.2.2.2.2) = 1 - c.2.1 + c.2.2.2.1 - c.2.2.2.2
    ring
  have hv01 : R a (0) (1) = 1 + a.2.2.1 - a.2.2.2.2 := by
    show ((1) ^ 2 + a.1 * (0) * (1) + a.2.2.1 * (1) - (0) ^ 3 - a.2.1 * (0) ^ 2 - a.2.2.2.1 * (0) - a.2.2.2.2) = 1 + a.2.2.1 - a.2.2.2.2
    ring
  have hc01 : R c (0) (1) = 1 + c.2.2.1 - c.2.2.2.2 := by
    show ((1) ^ 2 + c.1 * (0) * (1) + c.2.2.1 * (1) - (0) ^ 3 - c.2.1 * (0) ^ 2 - c.2.2.2.1 * (0) - c.2.2.2.2) = 1 + c.2.2.1 - c.2.2.2.2
    ring
  have hv0m1 : R a (0) (- 1) = 1 - a.2.2.1 - a.2.2.2.2 := by
    show ((- 1) ^ 2 + a.1 * (0) * (- 1) + a.2.2.1 * (- 1) - (0) ^ 3 - a.2.1 * (0) ^ 2 - a.2.2.2.1 * (0) - a.2.2.2.2) = 1 - a.2.2.1 - a.2.2.2.2
    ring
  have hc0m1 : R c (0) (- 1) = 1 - c.2.2.1 - c.2.2.2.2 := by
    show ((- 1) ^ 2 + c.1 * (0) * (- 1) + c.2.2.1 * (- 1) - (0) ^ 3 - c.2.1 * (0) ^ 2 - c.2.2.2.1 * (0) - c.2.2.2.2) = 1 - c.2.2.1 - c.2.2.2.2
    ring
  have hv11 : R a (1) (1) = a.1 + a.2.2.1 - a.2.1 - a.2.2.2.1 - a.2.2.2.2 := by
    show ((1) ^ 2 + a.1 * (1) * (1) + a.2.2.1 * (1) - (1) ^ 3 - a.2.1 * (1) ^ 2 - a.2.2.2.1 * (1) - a.2.2.2.2) = a.1 + a.2.2.1 - a.2.1 - a.2.2.2.1 - a.2.2.2.2
    ring
  have hc11 : R c (1) (1) = c.1 + c.2.2.1 - c.2.1 - c.2.2.2.1 - c.2.2.2.2 := by
    show ((1) ^ 2 + c.1 * (1) * (1) + c.2.2.1 * (1) - (1) ^ 3 - c.2.1 * (1) ^ 2 - c.2.2.2.1 * (1) - c.2.2.2.2) = c.1 + c.2.2.1 - c.2.1 - c.2.2.2.1 - c.2.2.2.2
    ring
  have heq : ∀ X Y : ℚ, ((W a).toAffine.Equation X Y ↔ R a X Y = 0) := by
    intro X Y
    rw [WeierstrassCurve.Affine.equation_iff]
    show Y ^ 2 + a.1 * X * Y + a.2.2.1 * Y = X ^ 3 + a.2.1 * X ^ 2 + a.2.2.2.1 * X + a.2.2.2.2 ↔ ((Y) ^ 2 + a.1 * (X) * (Y) + a.2.2.1 * (Y) - (X) ^ 3 - a.2.1 * (X) ^ 2 - a.2.2.2.1 * (X) - a.2.2.2.2) = 0
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have ha1 : a.1 = R a (1) (1) - 1 - (R a (0) (1) - R a (0) (- 1)) / 2 - R a (1) (0) := by
    linear_combination hv11 - (1 / 2) * hv01 + (1 / 2) * hv0m1 - hv10
  have hcc1 : c.1 = R c (1) (1) - 1 - (R c (0) (1) - R c (0) (- 1)) / 2 - R c (1) (0) := by
    linear_combination hc11 - (1 / 2) * hc01 + (1 / 2) * hc0m1 - hc10
  have ha2 : a.2.1 = R a (0) (0) - (R a (1) (0) + R a (- 1) (0)) / 2 := by
    linear_combination hv00 - (1 / 2) * hv10 - (1 / 2) * hvm10
  have hcc2 : c.2.1 = R c (0) (0) - (R c (1) (0) + R c (- 1) (0)) / 2 := by
    linear_combination hc00 - (1 / 2) * hc10 - (1 / 2) * hcm10
  have ha3 : a.2.2.1 = (R a (0) (1) - R a (0) (- 1)) / 2 := by
    linear_combination (1 / 2) * hv01 - (1 / 2) * hv0m1
  have hcc3 : c.2.2.1 = (R c (0) (1) - R c (0) (- 1)) / 2 := by
    linear_combination (1 / 2) * hc01 - (1 / 2) * hc0m1
  have ha4 : a.2.2.2.1 = - 1 - (R a (1) (0) - R a (- 1) (0)) / 2 := by
    linear_combination - (1 / 2) * hv10 + (1 / 2) * hvm10
  have hcc4 : c.2.2.2.1 = - 1 - (R c (1) (0) - R c (- 1) (0)) / 2 := by
    linear_combination - (1 / 2) * hc10 + (1 / 2) * hcm10
  have ha6 : a.2.2.2.2 = - R a (0) (0) := by
    linear_combination - hv00
  have hcc6 : c.2.2.2.2 = - R c (0) (0) := by
    linear_combination - hc00
  have hrecon : R a (x) (y) = y ^ 2 - x ^ 3 + (R a (1) (1) - 1 - (R a (0) (1) - R a (0) (- 1)) / 2 - R a (1) (0)) * x * y + ((R a (0) (1) - R a (0) (- 1)) / 2) * y - (R a (0) (0) - (R a (1) (0) + R a (- 1) (0)) / 2) * x ^ 2 - (- 1 - (R a (1) (0) - R a (- 1) (0)) / 2) * x + R a (0) (0) := by
    show ((y) ^ 2 + a.1 * (x) * (y) + a.2.2.1 * (y) - (x) ^ 3 - a.2.1 * (x) ^ 2 - a.2.2.2.1 * (x) - a.2.2.2.2) = y ^ 2 - x ^ 3 + (R a (1) (1) - 1 - (R a (0) (1) - R a (0) (- 1)) / 2 - R a (1) (0)) * x * y + ((R a (0) (1) - R a (0) (- 1)) / 2) * y - (R a (0) (0) - (R a (1) (0) + R a (- 1) (0)) / 2) * x ^ 2 - (- 1 - (R a (1) (0) - R a (- 1) (0)) / 2) * x + R a (0) (0)
    linear_combination (- x * y) * hv11 + (x * y / 2 - y / 2) * hv01 + (- x * y / 2 + y / 2) * hv0m1 + (x * y - x ^ 2 / 2 - x / 2) * hv10 + (- x ^ 2 / 2 + x / 2) * hvm10 + (x ^ 2 - 1) * hv00
  have hrel : R a (0) (1) + R a (0) (- 1) = 2 + 2 * R a (0) (0) := by
    linear_combination hv01 + hv0m1 - 2 * hv00
  refine And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_))))))) (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_))))) (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_)))))))) (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_)))))) (And.intro (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (?_))))) (And.intro (And.intro (Iff.intro ?_ ?_) ?_) (?_))))))
  · exact hv00
  · exact hv10
  · exact hvm10
  · exact hv01
  · exact hv0m1
  · exact hv11
  · linear_combination hv01 + hv0m1 - 2 * hv00
  · exact ha1
  · exact ha2
  · exact ha3
  · exact ha4
  · exact ha6
  · exact hrecon
  · rw [← hrecon]
    exact heq x y
  · exact heq (0) (0)
  · exact heq (1) (0)
  · exact heq (- 1) (0)
  · exact heq (0) (1)
  · exact heq (0) (- 1)
  · exact heq (1) (1)
  · constructor
    · intro h
      obtain ⟨h00, h10, hm10, h01, h0m1, h11⟩ := h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · linear_combination ha1 - hcc1 + h11 - h10 - (1 / 2) * h01 + (1 / 2) * h0m1
      · linear_combination ha2 - hcc2 + h00 - (1 / 2) * h10 - (1 / 2) * hm10
      · linear_combination ha3 - hcc3 + (1 / 2) * h01 - (1 / 2) * h0m1
      · linear_combination ha4 - hcc4 - (1 / 2) * h10 + (1 / 2) * hm10
      · linear_combination ha6 - hcc6 - h00
    · intro h
      obtain ⟨h1, h2, h3, h4, h6⟩ := h
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · linear_combination hv00 - hc00 - h6
      · linear_combination hv10 - hc10 - h2 - h4 - h6
      · linear_combination hvm10 - hcm10 - h2 + h4 - h6
      · linear_combination hv01 - hc01 + h3 - h6
      · linear_combination hv0m1 - hc0m1 - h3 - h6
      · linear_combination hv11 - hc11 + h1 + h3 - h2 - h4 - h6
  ·
    have d1eq : 2 * (a.1 - c.1) = ((R a (1) (1) - R c (1) (1))) + ((R a (1) (1) - R c (1) (1))) + (- (R a (0) (1) - R c (0) (1))) + ((R a (0) (- 1) - R c (0) (- 1))) + (- (R a (1) (0) - R c (1) (0))) + (- (R a (1) (0) - R c (1) (0))) := by
      linear_combination 2 * (ha1 - hcc1)
    have d1g1 := abs_add_le (((R a (1) (1) - R c (1) (1)))) ((R a (1) (1) - R c (1) (1)))
    have d1g2 := abs_add_le ((((R a (1) (1) - R c (1) (1))) + ((R a (1) (1) - R c (1) (1))))) (- (R a (0) (1) - R c (0) (1)))
    have d1g3 := abs_add_le (((((R a (1) (1) - R c (1) (1))) + ((R a (1) (1) - R c (1) (1)))) + (- (R a (0) (1) - R c (0) (1))))) ((R a (0) (- 1) - R c (0) (- 1)))
    have d1g4 := abs_add_le ((((((R a (1) (1) - R c (1) (1))) + ((R a (1) (1) - R c (1) (1)))) + (- (R a (0) (1) - R c (0) (1)))) + ((R a (0) (- 1) - R c (0) (- 1))))) (- (R a (1) (0) - R c (1) (0)))
    have d1g5 := abs_add_le (((((((R a (1) (1) - R c (1) (1))) + ((R a (1) (1) - R c (1) (1)))) + (- (R a (0) (1) - R c (0) (1)))) + ((R a (0) (- 1) - R c (0) (- 1)))) + (- (R a (1) (0) - R c (1) (0))))) (- (R a (1) (0) - R c (1) (0)))
    have d1abs : |(2 : ℚ) * (a.1 - c.1)| = 2 * |a.1 - c.1| := by
      rw [abs_mul]
      norm_num
    have d1sum : |(((((((R a (1) (1) - R c (1) (1))) + ((R a (1) (1) - R c (1) (1)))) + (- (R a (0) (1) - R c (0) (1)))) + ((R a (0) (- 1) - R c (0) (- 1)))) + (- (R a (1) (0) - R c (1) (0)))) + (- (R a (1) (0) - R c (1) (0))))| ≤ 2 * |(R a (1) (1) - R c (1) (1))| + |(R a (0) (1) - R c (0) (1))| + |(R a (0) (- 1) - R c (0) (- 1))| + 2 * |(R a (1) (0) - R c (1) (0))| := by
      linarith [abs_neg ((R a (0) (1) - R c (0) (1))), abs_neg ((R a (1) (0) - R c (1) (0))), abs_neg ((R a (1) (0) - R c (1) (0)))]
    rw [← d1abs, d1eq]
    exact d1sum
  ·
    have d2eq : 2 * (a.2.1 - c.2.1) = ((R a (0) (0) - R c (0) (0))) + ((R a (0) (0) - R c (0) (0))) + (- (R a (1) (0) - R c (1) (0))) + (- (R a (- 1) (0) - R c (- 1) (0))) := by
      linear_combination 2 * (ha2 - hcc2)
    have d2g1 := abs_add_le (((R a (0) (0) - R c (0) (0)))) ((R a (0) (0) - R c (0) (0)))
    have d2g2 := abs_add_le ((((R a (0) (0) - R c (0) (0))) + ((R a (0) (0) - R c (0) (0))))) (- (R a (1) (0) - R c (1) (0)))
    have d2g3 := abs_add_le (((((R a (0) (0) - R c (0) (0))) + ((R a (0) (0) - R c (0) (0)))) + (- (R a (1) (0) - R c (1) (0))))) (- (R a (- 1) (0) - R c (- 1) (0)))
    have d2abs : |(2 : ℚ) * (a.2.1 - c.2.1)| = 2 * |a.2.1 - c.2.1| := by
      rw [abs_mul]
      norm_num
    have d2sum : |(((((R a (0) (0) - R c (0) (0))) + ((R a (0) (0) - R c (0) (0)))) + (- (R a (1) (0) - R c (1) (0)))) + (- (R a (- 1) (0) - R c (- 1) (0))))| ≤ 2 * |(R a (0) (0) - R c (0) (0))| + |(R a (1) (0) - R c (1) (0))| + |(R a (- 1) (0) - R c (- 1) (0))| := by
      linarith [abs_neg ((R a (1) (0) - R c (1) (0))), abs_neg ((R a (- 1) (0) - R c (- 1) (0)))]
    rw [← d2abs, d2eq]
    exact d2sum
  ·
    have d3eq : 2 * (a.2.2.1 - c.2.2.1) = ((R a (0) (1) - R c (0) (1))) + (- (R a (0) (- 1) - R c (0) (- 1))) := by
      linear_combination 2 * (ha3 - hcc3)
    have d3g1 := abs_add_le (((R a (0) (1) - R c (0) (1)))) (- (R a (0) (- 1) - R c (0) (- 1)))
    have d3abs : |(2 : ℚ) * (a.2.2.1 - c.2.2.1)| = 2 * |a.2.2.1 - c.2.2.1| := by
      rw [abs_mul]
      norm_num
    have d3sum : |(((R a (0) (1) - R c (0) (1))) + (- (R a (0) (- 1) - R c (0) (- 1))))| ≤ |(R a (0) (1) - R c (0) (1))| + |(R a (0) (- 1) - R c (0) (- 1))| := by
      linarith [abs_neg ((R a (0) (- 1) - R c (0) (- 1)))]
    rw [← d3abs, d3eq]
    exact d3sum
  ·
    have d4eq : 2 * (a.2.2.2.1 - c.2.2.2.1) = (- (R a (1) (0) - R c (1) (0))) + ((R a (- 1) (0) - R c (- 1) (0))) := by
      linear_combination 2 * (ha4 - hcc4)
    have d4g1 := abs_add_le ((- (R a (1) (0) - R c (1) (0)))) ((R a (- 1) (0) - R c (- 1) (0)))
    have d4abs : |(2 : ℚ) * (a.2.2.2.1 - c.2.2.2.1)| = 2 * |a.2.2.2.1 - c.2.2.2.1| := by
      rw [abs_mul]
      norm_num
    have d4sum : |((- (R a (1) (0) - R c (1) (0))) + ((R a (- 1) (0) - R c (- 1) (0))))| ≤ |(R a (1) (0) - R c (1) (0))| + |(R a (- 1) (0) - R c (- 1) (0))| := by
      linarith [abs_neg ((R a (1) (0) - R c (1) (0)))]
    rw [← d4abs, d4eq]
    exact d4sum
  ·
    have hdeq : a.2.2.2.2 - c.2.2.2.2 = - (R a (0) (0) - R c (0) (0)) := by
      linear_combination ha6 - hcc6
    rw [hdeq, abs_neg]
  ·
    have b1eq : 2 * (a.1) = (R a (1) (1)) + (R a (1) (1)) + (- (1 : ℚ)) + (- (1 : ℚ)) + (- R a (0) (1)) + (R a (0) (- 1)) + (- R a (1) (0)) + (- R a (1) (0)) := by
      linear_combination 2 * ha1
    have b1g1 := abs_add_le ((R a (1) (1))) (R a (1) (1))
    have b1g2 := abs_add_le (((R a (1) (1)) + (R a (1) (1)))) (- (1 : ℚ))
    have b1g3 := abs_add_le ((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ)))) (- (1 : ℚ))
    have b1g4 := abs_add_le (((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ)))) (- R a (0) (1))
    have b1g5 := abs_add_le ((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1)))) (R a (0) (- 1))
    have b1g6 := abs_add_le (((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1))) + (R a (0) (- 1)))) (- R a (1) (0))
    have b1g7 := abs_add_le ((((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1))) + (R a (0) (- 1))) + (- R a (1) (0)))) (- R a (1) (0))
    have b1abs : |(2 : ℚ) * (a.1)| = 2 * |a.1| := by
      rw [abs_mul]
      norm_num
    have b1sum : |((((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1))) + (R a (0) (- 1))) + (- R a (1) (0))) + (- R a (1) (0)))| ≤ 2 * |R a (1) (1)| + 2 + |R a (0) (1)| + |R a (0) (- 1)| + 2 * |R a (1) (0)| := by
      linarith [abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (R a (0) (1)), abs_neg (R a (1) (0)), abs_neg (R a (1) (0))]
    rw [← b1abs, b1eq]
    exact b1sum
  ·
    have b2eq : 2 * (a.2.1) = (R a (0) (0)) + (R a (0) (0)) + (- R a (1) (0)) + (- R a (- 1) (0)) := by
      linear_combination 2 * ha2
    have b2g1 := abs_add_le ((R a (0) (0))) (R a (0) (0))
    have b2g2 := abs_add_le (((R a (0) (0)) + (R a (0) (0)))) (- R a (1) (0))
    have b2g3 := abs_add_le ((((R a (0) (0)) + (R a (0) (0))) + (- R a (1) (0)))) (- R a (- 1) (0))
    have b2abs : |(2 : ℚ) * (a.2.1)| = 2 * |a.2.1| := by
      rw [abs_mul]
      norm_num
    have b2sum : |((((R a (0) (0)) + (R a (0) (0))) + (- R a (1) (0))) + (- R a (- 1) (0)))| ≤ 2 * |R a (0) (0)| + |R a (1) (0)| + |R a (- 1) (0)| := by
      linarith [abs_neg (R a (1) (0)), abs_neg (R a (- 1) (0))]
    rw [← b2abs, b2eq]
    exact b2sum
  ·
    have b3eq : 2 * (a.2.2.1) = (R a (0) (1)) + (- R a (0) (- 1)) := by
      linear_combination 2 * ha3
    have b3g1 := abs_add_le ((R a (0) (1))) (- R a (0) (- 1))
    have b3abs : |(2 : ℚ) * (a.2.2.1)| = 2 * |a.2.2.1| := by
      rw [abs_mul]
      norm_num
    have b3sum : |((R a (0) (1)) + (- R a (0) (- 1)))| ≤ |R a (0) (1)| + |R a (0) (- 1)| := by
      linarith [abs_neg (R a (0) (- 1))]
    rw [← b3abs, b3eq]
    exact b3sum
  ·
    have b4eq : 2 * (a.2.2.2.1) = (- (1 : ℚ)) + (- (1 : ℚ)) + (- R a (1) (0)) + (R a (- 1) (0)) := by
      linear_combination 2 * ha4
    have b4g1 := abs_add_le ((- (1 : ℚ))) (- (1 : ℚ))
    have b4g2 := abs_add_le (((- (1 : ℚ)) + (- (1 : ℚ)))) (- R a (1) (0))
    have b4g3 := abs_add_le ((((- (1 : ℚ)) + (- (1 : ℚ))) + (- R a (1) (0)))) (R a (- 1) (0))
    have b4abs : |(2 : ℚ) * (a.2.2.2.1)| = 2 * |a.2.2.2.1| := by
      rw [abs_mul]
      norm_num
    have b4sum : |((((- (1 : ℚ)) + (- (1 : ℚ))) + (- R a (1) (0))) + (R a (- 1) (0)))| ≤ 2 + |R a (1) (0)| + |R a (- 1) (0)| := by
      linarith [abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (R a (1) (0))]
    rw [← b4abs, b4eq]
    exact b4sum
  ·
    rw [ha6, abs_neg]
  · intro h
    obtain ⟨h00, h10, hm10, h01, h11⟩ := h
    rw [heq] at h00 h10 hm10 h01 h11
    have hv0m1z : R a (0) (- 1) = 2 := by
      linear_combination hrel - h01 + 2 * h00
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linear_combination ha1 + h11 - h10 - (1 / 2) * h01 + (1 / 2) * hv0m1z
    · linear_combination ha2 + h00 - (1 / 2) * h10 - (1 / 2) * hm10
    · linear_combination ha3 + (1 / 2) * h01 - (1 / 2) * hv0m1z
    · linear_combination ha4 - (1 / 2) * h10 + (1 / 2) * hm10
    · linear_combination ha6 - h00
  · intro h
    obtain ⟨h1, h2, h3, h4, h6⟩ := h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [heq]
      linear_combination hv00 - h6
    · rw [heq]
      linear_combination hv10 - h2 - h4 - h6
    · rw [heq]
      linear_combination hvm10 - h2 + h4 - h6
    · rw [heq]
      linear_combination hv01 + h3 - h6
    · rw [heq]
      linear_combination hv11 + h1 + h3 - h2 - h4 - h6
  · intro h
    obtain ⟨h1, h2, h3, h4, h6⟩ := h
    constructor
    · linear_combination hv0m1 - h3 - h6
    · rw [heq]
      intro hbad
      have hval : R a (0) (- 1) = 2 := by
        linear_combination hv0m1 - h3 - h6
      rw [hval] at hbad
      norm_num at hbad
  · intro M hM
    obtain ⟨h00, h10, hm10, h01, h0m1, h11⟩ := hM
    have u1eq : 2 * (a.1) = (R a (1) (1)) + (R a (1) (1)) + (- (1 : ℚ)) + (- (1 : ℚ)) + (- R a (0) (1)) + (R a (0) (- 1)) + (- R a (1) (0)) + (- R a (1) (0)) := by
      linear_combination 2 * ha1
    have u1g1 := abs_add_le ((R a (1) (1))) (R a (1) (1))
    have u1g2 := abs_add_le (((R a (1) (1)) + (R a (1) (1)))) (- (1 : ℚ))
    have u1g3 := abs_add_le ((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ)))) (- (1 : ℚ))
    have u1g4 := abs_add_le (((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ)))) (- R a (0) (1))
    have u1g5 := abs_add_le ((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1)))) (R a (0) (- 1))
    have u1g6 := abs_add_le (((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1))) + (R a (0) (- 1)))) (- R a (1) (0))
    have u1g7 := abs_add_le ((((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1))) + (R a (0) (- 1))) + (- R a (1) (0)))) (- R a (1) (0))
    have u1abs : |(2 : ℚ) * (a.1)| = 2 * |a.1| := by
      rw [abs_mul]
      norm_num
    have u1sum : |((((((((R a (1) (1)) + (R a (1) (1))) + (- (1 : ℚ))) + (- (1 : ℚ))) + (- R a (0) (1))) + (R a (0) (- 1))) + (- R a (1) (0))) + (- R a (1) (0)))| ≤ 2 * |R a (1) (1)| + 2 + |R a (0) (1)| + |R a (0) (- 1)| + 2 * |R a (1) (0)| := by
      linarith [abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (R a (0) (1)), abs_neg (R a (1) (0)), abs_neg (R a (1) (0))]
    have u1goal : 2 * |a.1| ≤ 2 * |R a (1) (1)| + 2 + |R a (0) (1)| + |R a (0) (- 1)| + 2 * |R a (1) (0)| := by
      rw [← u1abs, u1eq]
      exact u1sum
    have u2eq : 2 * (a.2.1) = (R a (0) (0)) + (R a (0) (0)) + (- R a (1) (0)) + (- R a (- 1) (0)) := by
      linear_combination 2 * ha2
    have u2g1 := abs_add_le ((R a (0) (0))) (R a (0) (0))
    have u2g2 := abs_add_le (((R a (0) (0)) + (R a (0) (0)))) (- R a (1) (0))
    have u2g3 := abs_add_le ((((R a (0) (0)) + (R a (0) (0))) + (- R a (1) (0)))) (- R a (- 1) (0))
    have u2abs : |(2 : ℚ) * (a.2.1)| = 2 * |a.2.1| := by
      rw [abs_mul]
      norm_num
    have u2sum : |((((R a (0) (0)) + (R a (0) (0))) + (- R a (1) (0))) + (- R a (- 1) (0)))| ≤ 2 * |R a (0) (0)| + |R a (1) (0)| + |R a (- 1) (0)| := by
      linarith [abs_neg (R a (1) (0)), abs_neg (R a (- 1) (0))]
    have u2goal : 2 * |a.2.1| ≤ 2 * |R a (0) (0)| + |R a (1) (0)| + |R a (- 1) (0)| := by
      rw [← u2abs, u2eq]
      exact u2sum
    have u3eq : 2 * (a.2.2.1) = (R a (0) (1)) + (- R a (0) (- 1)) := by
      linear_combination 2 * ha3
    have u3g1 := abs_add_le ((R a (0) (1))) (- R a (0) (- 1))
    have u3abs : |(2 : ℚ) * (a.2.2.1)| = 2 * |a.2.2.1| := by
      rw [abs_mul]
      norm_num
    have u3sum : |((R a (0) (1)) + (- R a (0) (- 1)))| ≤ |R a (0) (1)| + |R a (0) (- 1)| := by
      linarith [abs_neg (R a (0) (- 1))]
    have u3goal : 2 * |a.2.2.1| ≤ |R a (0) (1)| + |R a (0) (- 1)| := by
      rw [← u3abs, u3eq]
      exact u3sum
    have u4eq : 2 * (a.2.2.2.1) = (- (1 : ℚ)) + (- (1 : ℚ)) + (- R a (1) (0)) + (R a (- 1) (0)) := by
      linear_combination 2 * ha4
    have u4g1 := abs_add_le ((- (1 : ℚ))) (- (1 : ℚ))
    have u4g2 := abs_add_le (((- (1 : ℚ)) + (- (1 : ℚ)))) (- R a (1) (0))
    have u4g3 := abs_add_le ((((- (1 : ℚ)) + (- (1 : ℚ))) + (- R a (1) (0)))) (R a (- 1) (0))
    have u4abs : |(2 : ℚ) * (a.2.2.2.1)| = 2 * |a.2.2.2.1| := by
      rw [abs_mul]
      norm_num
    have u4sum : |((((- (1 : ℚ)) + (- (1 : ℚ))) + (- R a (1) (0))) + (R a (- 1) (0)))| ≤ 2 + |R a (1) (0)| + |R a (- 1) (0)| := by
      linarith [abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (1 : ℚ), (abs_one : |(1 : ℚ)| = 1), abs_neg (R a (1) (0))]
    have u4goal : 2 * |a.2.2.2.1| ≤ 2 + |R a (1) (0)| + |R a (- 1) (0)| := by
      rw [← u4abs, u4eq]
      exact u4sum
    have u6 : |a.2.2.2.2| = |R a (0) (0)| := by
      rw [ha6, abs_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith only [h00, abs_nonneg (R a (0) (0))]
    · linarith only [u1goal, h11, h01, h0m1, h10]
    · linarith only [u2goal, h00, h10, hm10]
    · linarith only [u3goal, h01, h0m1]
    · linarith only [u4goal, h10, hm10]
    · linarith only [u6, h00]
