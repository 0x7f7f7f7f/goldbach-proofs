import Mathlib
import Conjectures.Bsd.LocalFactorGivenRatioCardExpSourceApi

set_option maxHeartbeats 2000000 in
theorem Conjectures.Bsd.TwoexpthirtiethTwoexptwentyninthxcessExptwoexptwentyninth : (∀ (ι : Type) [DecidableEq ι] (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) [∀ v, Fintype (IsLocalRing.ResidueField (R v))] (s t : Finset ι) (A D : ι → ℝ) (ω : ι → ℝ) (h : ι → ℝ → ℝ), (∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, ∀ C ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ D ∈ (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}), ∀ P ∈ C, ∀ Q ∈ D, red P = red Q → C = D) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → t ⊆ s → (∀ v ∈ t, Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, ω v = ∫ x in (0 : ℝ)..1, (1 + |h v x|)) → (∀ v, Continuous (h v)) → (∀ v, 0 ≤ A v ∧ 0 < D v) → (∀ v, ∃ u : ℝ → ℝ, Continuous u ∧ (∀ x : ℝ, -A v ≤ u x ∧ u x ≤ A v) ∧ ∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u y / D v) → (∀ v, v ∈ t ∨ v ∉ s → A v = 0) → (∀ v, (0 : ((W v).baseChange (F v)).toProjective.Point) ∈ {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) ∧ (∀ v, ∃ red : (Fin 3 → R v) → ((W v).map (IsLocalRing.residue (R v))).toProjective.Point, (∀ q : Fin 3 → R v, ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i)) → (red q).point = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red ![0, 1, 0] = 0) ∧ (∀ v, ∀ P : ((W v).baseChange (F v)).toProjective.Point, ∃ q : Fin 3 → R v, (∃ i, IsUnit (q i)) ∧ P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧) ∧ (∀ v, ∀ q q' : Fin 3 → R v, (∃ i, IsUnit (q i)) → (∃ i, IsUnit (q' i)) → (⟦fun i => algebraMap (R v) (F v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (F v)) = ⟦fun i => algebraMap (R v) (F v) (q' i)⟧ → ∃ u : R v, IsUnit u ∧ ∀ i, q' i = u * q i) ∧ (∀ v, ∀ q q' : Fin 3 → R v, (∃ i, IsUnit (q i)) → (∃ i, IsUnit (q' i)) → (⟦fun i => algebraMap (R v) (F v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (F v)) = ⟦fun i => algebraMap (R v) (F v) (q' i)⟧ → (⟦fun i => IsLocalRing.residue (R v) (q i)⟧ : WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v))) = ⟦fun i => IsLocalRing.residue (R v) (q' i)⟧) ∧ (∀ v, ∃ red : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)), (∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) ∧ red 0 = ⟦![0, 1, 0]⟧ ∧ (∀ P : ((W v).baseChange (F v)).toProjective.Point, (∃ q : Fin 3 → R v, P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))) → ∃ r : Fin 3 → IsLocalRing.ResidueField (R v), red P = ⟦r⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular r) ∧ ∀ red' : ((W v).baseChange (F v)).toProjective.Point → WeierstrassCurve.Projective.PointClass (IsLocalRing.ResidueField (R v)), (∀ P : ((W v).baseChange (F v)).toProjective.Point, ∀ q : Fin 3 → R v, (∃ i, IsUnit (q i)) → P.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ → red' P = ⟦fun i => IsLocalRing.residue (R v) (q i)⟧) → red' = red) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) = ∏ v ∈ s \ t, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v) ∧ (1 : ℝ) ≤ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ∧ (∃ a d : ι → ℝ, ∃ u : ι → ℝ → ℝ, (∀ v, Continuous (u v) ∧ (∀ x : ℝ, -a v ≤ u v x ∧ u v x ≤ a v) ∧ (∀ x : ℝ, h v x = ∫ y in (0 : ℝ)..x, u v y / d v) ∧ 0 ≤ a v ∧ a v ≤ A v ∧ d v = D v ∧ (∀ x : ℝ, HasStrictDerivAt (h v) (u v x / d v) x) ∧ ω v = 1 + ∫ x in (0 : ℝ)..1, |h v x| ∧ ω v ≤ 1 + a v / d v / 2 ∧ (a v = 0 ↔ ∀ x : ℝ, h v x = 0) ∧ (A v = 0 → a v = 0) ∧ 0 < d v ∧ 1 ≤ ω v ∧ Real.log (ω v) ≤ a v / d v / 2 ∧ (a v = 0 → ω v = 1) ∧ a v / d v ≤ A v / D v ∧ ω v ≤ 1 + A v / D v / 2 ∧ Real.log (ω v) ≤ A v / D v / 2) ∧ finprod (fun v => ω v) = ∏ v ∈ s \ t, ω v ∧ (1 : ℝ) ≤ finprod (fun v => ω v) ∧ Real.log (finprod (fun v => ω v)) = ∑ v ∈ s \ t, Real.log (ω v) ∧ (∑ v ∈ s \ t, Real.log (ω v)) ≤ ∑ v ∈ s \ t, A v / D v / 2 ∧ Real.log (finprod (fun v => ω v)) ≤ ∑ v ∈ s \ t, A v / D v / 2 ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℝ) * ω v)) ≤ (∏ v ∈ s \ t, (((Fintype.card (IsLocalRing.ResidueField (R v)) ^ 2 + 1) : ℕ) : ℝ)) * Real.exp (∑ v ∈ s \ t, A v / D v / 2) ∧ (∑ v ∈ s \ t, (ω v - 1) * D v) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, Real.log (ω v) * D v) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, ∫ x in (0 : ℝ)..1, |D v * h v x|) ≤ ∑ v ∈ s \ t, A v / 2 ∧ (∑ v ∈ s \ t, Real.log (ω v) / 536870912) ≤ ∑ v ∈ s \ t, A v / D v / 1073741824 ∧ (∑ v ∈ s \ t, 536870912 * (ω v - 1)) ≤ ∑ v ∈ s \ t, 268435456 * (A v / D v) ∧ (finprod (fun v => ω v)) ^ 536870912 ≤ Real.exp (∑ v ∈ s \ t, 268435456 * (A v / D v)))) := by
  intro ι _ R _ _ _ F _ _ _ W _ s t A D ω h hred hout hts ht hω hcont hAD hdens hzero
  obtain ⟨hid, hcoord, hprim, huniq, hres, htraj, hprod, hone,
    a, d, u, hlocal, heq, hpos, hlog, hsum, hbound, hperiod, hexp, _⟩ :=
    Conjectures.Bsd.LocalFactorGivenRatioCardExpSourceApi ι R F W s t A D ω h
      hred hout hts ht hω hcont hAD hdens hzero
  have scale (i : ι) (x : ℝ) (hx : x ≤ A i / D i / 2) : x * D i ≤ A i / 2 := by
    have hD := (hAD i).2
    rw [← le_div_iff₀ hD, div_right_comm]
    exact hx
  have ex (i : ι) : (ω i - 1) * D i ≤ A i / 2 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := hlocal i
    apply scale
    linarith
  refine ⟨hid, hcoord, hprim, huniq, hres, htraj, hprod, hone,
    a, d, u, hlocal, heq, hpos, hlog, hsum, hbound, hexp.trans ?_,
    Finset.sum_le_sum (fun i _ => ex i), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.exp_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod₀
    · intro i _
      exact (Real.exp_pos _).le
    intro i _
    obtain ⟨ha, hd⟩ := hAD i
    rw [Real.exp_log (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [add_comm] using Real.add_one_le_exp (A i / D i / 2)
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩ := hlocal i
    exact scale i _ hl
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,_,_,_,_,_,_,he,_⟩ := hlocal i
    simp_rw [abs_mul, abs_of_pos (hAD i).2]
    rw [intervalIntegral.integral_const_mul]
    have hx := ex i
    rw [he] at hx
    linarith
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩ := hlocal i
    linarith only [hl]
  · apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hp,_⟩ := hlocal i
    linarith only [hp]
  · apply (Real.log_le_log_iff (pow_pos (lt_of_lt_of_le one_pos hpos) _) (Real.exp_pos _)).mp
    rw [Real.log_pow, Real.log_exp, hlog, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl⟩ := hlocal i
    norm_num
    linarith only [hl]
