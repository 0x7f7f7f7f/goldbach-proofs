import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Coords

noncomputable section
open scoped Classical Pointwise
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

private def pterm (K : Type) [Field K] (d : P →₀ ℕ) : O K := monomial d 1

private theorem pterm_mem_iff {s : Set (P →₀ ℕ)} (hs : s.Finite) (f : O K) :
    f ∈ Ideal.span (pterm K '' s) ↔
      ∀ e, coeff e f ≠ 0 → ∃ d ∈ s, d ≤ e := by
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty =>
    simp [eq_zero_iff_forall_coeff_zero]
  | @insert d s _ _ ih =>
    rw [Set.image_insert_eq, Ideal.span_insert, Submodule.mem_sup]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩ e he
      by_cases h : d ≤ e
      · exact ⟨d, Set.mem_insert _ _, h⟩
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [map_add, pterm, coeff_monomial_mul, ite_eq_right h, zero_add] at he
      obtain ⟨m, hm, hme⟩ := (ih y).mp hy e he
      exact ⟨m, Set.mem_insert_of_mem _ hm, hme⟩
    · intro hf
      let g : O K := fun n => coeff (n + d) f
      have hg (e : P →₀ ℕ) :
          coeff e (pterm K d * g) = if d ≤ e then coeff e f else 0 := by
        rw [pterm, coeff_monomial_mul, one_mul]
        split
        · next h =>
          change coeff (e - d + d) f = _
          rw [tsub_add_cancel_of_le h]
        · rfl
      refine ⟨pterm K d * g, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _),
        f - pterm K d * g, (ih _).mpr ?_, add_sub_cancel _ _⟩
      intro e he
      rw [map_sub, hg] at he
      by_cases h : d ≤ e
      · simp [h] at he
      rw [ite_eq_right h, sub_zero] at he
      obtain ⟨m, hm, hme⟩ := hf e he
      rcases Set.mem_insert_iff.mp hm with rfl | hm
      · exact (h hme).elim
      · exact ⟨m, hm, hme⟩

private theorem pterm_product (K : Type) [Field K] (s : Set (P →₀ ℕ)) :
    (pterm K '' s) * (pterm K '' s) = pterm K '' Set.image2 (· + ·) s s := by
  apply Set.ext
  intro x
  rw [Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨a + b, Set.mem_image2.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
    rw [pterm, pterm, pterm, monomial_mul_monomial, one_mul]
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_image2.mp hc
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, ?_⟩
    rw [pterm, pterm, pterm, monomial_mul_monomial, one_mul]

private def axisExp (i : P) : P →₀ ℕ := Finsupp.single i 1

private def exps (d : P →₀ ℕ) := insert d (Set.range (fun i => axisExp (uid i)))

private def covered (d e : P →₀ ℕ) : Prop :=
  ∃ a ∈ exps d, ∃ b ∈ exps d, a + b ≤ e

private theorem axis_square_iff (f : O K) (d : P →₀ ℕ) :
    f ∈ (axisIdeal (pterm K d)) ^ 2 ↔ ∀ e, coeff e f ≠ 0 → covered d e := by
  have hfin : (exps d).Finite := (Set.finite_range _).insert _
  have hgen : Set.range uvar ∪ {pterm K d} = pterm K '' exps d := by
    rw [exps, Set.image_insert_eq, Set.union_singleton, ← Set.range_comp]
    rfl
  rw [axisIdeal, hgen, pow_two, Ideal.span_mul_span, pterm_product,
    pterm_mem_iff (Set.Finite.image2 (· + ·) hfin hfin)]
  refine forall_congr' fun e => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨c, hc, hc'⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_image2.mp hc
    exact ⟨a, ha, b, hb, hc'⟩
  · rintro ⟨a, ha, b, hb, hab⟩
    exact ⟨a + b, Set.mem_image2.mpr ⟨a, ha, b, hb, rfl⟩, hab⟩

private theorem replace_exp {i j : P} (hij : i ≠ j)
    (hi : ∀ u : U, uid u ≠ i) (hj : ∀ u : U, uid u ≠ j)
    {a : P →₀ ℕ} (ha : a ∈ exps (axisExp i)) :
    ∃ b ∈ exps (axisExp i + axisExp j), b j = a i ∧ ∀ k, k ≠ j → b k = a k := by
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨u, rfl⟩
  · refine ⟨_, Set.mem_insert _ _, ?_, ?_⟩
    · simp [axisExp, hij]
    · intro k hk
      simp [axisExp, Finsupp.single_apply, Ne.symm hk]
  · refine ⟨_, Set.mem_insert_of_mem _ ⟨u, rfl⟩, ?_, fun _ _ => rfl⟩
    simp [axisExp, hi u, hj u]

private theorem replace_pair {i j : P} (hij : i ≠ j)
    (hi : ∀ u : U, uid u ≠ i) (hj : ∀ u : U, uid u ≠ j)
    {e : P →₀ ℕ} (he : e i ≤ e j) (hc : covered (axisExp i) e) :
    covered (axisExp i + axisExp j) e := by
  obtain ⟨a, ha, b, hb, hab⟩ := hc
  obtain ⟨a', ha', hja, hka⟩ := replace_exp hij hi hj ha
  obtain ⟨b', hb', hjb, hkb⟩ := replace_exp hij hi hj hb
  refine ⟨a', ha', b', hb', Finsupp.le_def.mpr fun k => ?_⟩
  by_cases hk : k = j
  · subst k
    rw [Finsupp.add_apply, hja, hjb]
    exact (hab i).trans he
  · rw [Finsupp.add_apply, hka k hk, hkb k hk]
    exact hab k

theorem square_intersection (f : O K)
    (h₁ : f ∈ (Ideal.span (Set.range uvar ∪ {MvPowerSeries.X 32}) : Ideal (O K)) ^ 2)
    (h₂ : f ∈ (Ideal.span (Set.range uvar ∪ {MvPowerSeries.X 33}) : Ideal (O K)) ^ 2) :
    f ∈ (Ideal.span (Set.range uvar ∪ {MvPowerSeries.X 32 * MvPowerSeries.X 33}) :
      Ideal (O K)) ^ 2 := by
  have hu (u : U) : uid u ≠ 32 ∧ uid u ≠ 33 := by
    have hx := pack_uid (fun _ => false) true true u
    constructor <;> intro h <;> simp [h] at hx
  have hm : (MvPowerSeries.X 32 : O K) * MvPowerSeries.X 33 =
      pterm K (axisExp 32 + axisExp 33) := by
    rw [X_def, X_def, monomial_mul_monomial, one_mul]
    rfl
  rw [hm]
  apply (axis_square_iff f _).mpr
  intro e he
  rcases le_total (e 32) (e 33) with h | h
  · exact replace_pair (by decide) (fun u => (hu u).1) (fun u => (hu u).2) h
      ((axis_square_iff f (axisExp 32)).mp h₁ e he)
  · rw [add_comm (axisExp 32)]
    exact replace_pair (by decide) (fun u => (hu u).2) (fun u => (hu u).1) h
      ((axis_square_iff f (axisExp 33)).mp h₂ e he)

end EMF
