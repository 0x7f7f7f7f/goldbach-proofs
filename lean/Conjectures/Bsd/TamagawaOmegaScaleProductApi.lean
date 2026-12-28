import Mathlib

theorem Conjectures.Bsd.TamagawaOmegaScaleProductApi : (∀ (ι : Type) (R : ι → Type) [∀ v, CommRing (R v)] [∀ v, IsDomain (R v)] [∀ v, IsDiscreteValuationRing (R v)] (F : ι → Type) [∀ v, Field (F v)] [∀ v, Algebra (R v) (F v)] [∀ v, IsFractionRing (R v) (F v)] (W : ∀ v, WeierstrassCurve.Projective (R v)) (s : Finset ι) (ω : ι → ℝ), (∀ v, 1 ≤ Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) → (∀ v, v ∉ s → Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) = 1) → (∀ v, 0 < ω v) → (∀ v, v ∉ s → ω v = 1) → finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) = (∏ v ∈ s, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ)) * (∏ v ∈ s, ω v) ∧ finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) = ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ) * (∏ v ∈ s, ω v) ∧ 0 < finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ∧ 0 < ∏ v ∈ s, ω v ∧ (∀ a : ℝ, 0 < a → (∏ v ∈ s, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * (a * ω v)) = a ^ s.card * finprod (fun v => ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * ω v) ∧ 0 < ∏ v ∈ s, ((Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))}) : ℕ) : ℝ) * (a * ω v)) ∧ 1 ≤ ((finprod (fun v => Nat.card (Set.range fun P : ((W v).baseChange (F v)).toProjective.Point => Set.image (P + ·) {Q : ((W v).baseChange (F v)).toProjective.Point | ∃ q : Fin 3 → (R v), Q.point = ⟦fun i => algebraMap (R v) (F v) (q i)⟧ ∧ ((W v).map (IsLocalRing.residue (R v))).toProjective.Nonsingular (fun i => IsLocalRing.residue (R v) (q i))})) : ℕ) : ℝ)) := by
  intro ι R _ _ _ F _ _ _ W s ω hge hone hωpos hωone
  have key : ∀ c : ι → ℕ, (∀ v, 1 ≤ c v) → (∀ v, v ∉ s → c v = 1) →
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        (∏ v ∈ s, ((c v : ℕ) : ℝ)) * (∏ v ∈ s, ω v) ∧
      finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ((finprod c : ℕ) : ℝ) * (∏ v ∈ s, ω v) ∧
      0 < finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
      0 < ∏ v ∈ s, ω v ∧
      (∀ a : ℝ, 0 < a → (∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v)) =
        a ^ s.card * finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
        0 < ∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v)) ∧
      1 ≤ ((finprod c : ℕ) : ℝ) := by
    intro c hcge hcone
    have hfin : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ∏ v ∈ s, ((c v : ℕ) : ℝ) * ω v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      apply hv
      show ((c v : ℕ) : ℝ) * ω v = 1
      rw [hcone v hns, hωone v hns]
      norm_num
    have hcprod : finprod c = ∏ v ∈ s, c v := by
      apply finprod_eq_prod_of_mulSupport_subset
      intro v hv
      by_contra hns
      exact hv (hcone v hns)
    have hsplit : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        (∏ v ∈ s, ((c v : ℕ) : ℝ)) * (∏ v ∈ s, ω v) := by
      rw [hfin, Finset.prod_mul_distrib]
    have hcast : (∏ v ∈ s, ((c v : ℕ) : ℝ)) = ((finprod c : ℕ) : ℝ) := by
      rw [hcprod]
      push_cast
      rfl
    have hfin2 : finprod (fun v => ((c v : ℕ) : ℝ) * ω v) =
        ((finprod c : ℕ) : ℝ) * (∏ v ∈ s, ω v) := by
      rw [hsplit, hcast]
    have hpos : 0 < finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
      rw [hfin]
      exact Finset.prod_pos (fun v _ =>
        mul_pos (Nat.cast_pos.mpr (hcge v)) (hωpos v))
    have hωprod : 0 < ∏ v ∈ s, ω v :=
      Finset.prod_pos (fun v _ => hωpos v)
    have hscale : ∀ a : ℝ, 0 < a →
        (∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v)) =
          a ^ s.card * finprod (fun v => ((c v : ℕ) : ℝ) * ω v) ∧
        0 < ∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v) := by
      intro a ha
      have h1 : (∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v)) =
          ∏ v ∈ s, a * (((c v : ℕ) : ℝ) * ω v) :=
        Finset.prod_congr rfl (fun v _ => by ring)
      have heq : (∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v)) =
          a ^ s.card * finprod (fun v => ((c v : ℕ) : ℝ) * ω v) := by
        rw [h1, Finset.prod_mul_distrib, Finset.prod_const, ← hfin]
      have hpos2 : 0 < ∏ v ∈ s, ((c v : ℕ) : ℝ) * (a * ω v) :=
        Finset.prod_pos (fun v _ =>
          mul_pos (Nat.cast_pos.mpr (hcge v)) (mul_pos ha (hωpos v)))
      exact ⟨heq, hpos2⟩
    have hrealge : 1 ≤ ((finprod c : ℕ) : ℝ) := by
      have hge1 : 1 ≤ finprod c := by
        rw [hcprod]
        exact Finset.one_le_prod (fun v _ => hcge v)
      exact_mod_cast hge1
    exact ⟨hsplit, hfin2, hpos, hωprod, hscale, hrealge⟩
  exact key _ hge hone
