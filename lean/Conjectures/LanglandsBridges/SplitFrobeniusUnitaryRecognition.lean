import Mathlib
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.RedSS
import Conjectures.LanglandsBridges.SplitFrobeniusUnitaryRecognition.Bridge
import Conjectures.LanglandsBridges.SplitFrobeniusUnitaryRecognition.Density
import Conjectures.LanglandsBridges.SplitFrobeniusUnitaryRecognition.Example
import Conjectures.LanglandsBridges.SplitFrobeniusUnitaryRecognition.Trace

theorem Conjectures.LanglandsBridges.SplitFrobeniusUnitaryRecognition : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
      [TopologicalSpace k] [IsTopologicalRing k] [T2Space k],
      (∀ (Γ ι ν K : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
        [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ]
        [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
        (H : Subgroup Γ) (s : Γ) (I : ι → Subgroup Γ) (Φ : ν → H) (n : ℕ),
        0 < n → IsOpen (H : Set Γ) → s ∉ H →
        (∀ g : Γ, g ∈ H ∨ g * s⁻¹ ∈ H) →
        Set.Finite {i : ι | ¬ (I i ≤ H)} →
        (∀ N : Subgroup Γ, N.Normal → IsOpen (N : Set Γ) → N ≤ H →
          ∀ (h : H) (S : Finset ν), ∃ i : ν, i ∉ S ∧
            ∃ g : Γ, g * (Φ i : Γ) * g⁻¹ * (h : Γ)⁻¹ ∈ N) →
        let M := Matrix (Fin n) (Fin n) k
        let J : M := Matrix.of (fun i j : Fin n =>
          if i.val + j.val + 1 = n then (-1 : k) ^ i.val else 0)
        let act : Γ → M → M := fun g x =>
          if g ∈ H then x else J * Matrix.transpose (x⁻¹) * J⁻¹
        let van : M → MvPolynomial (Fin n × Fin n) k → k :=
          fun x p => MvPolynomial.eval (fun ij : Fin n × Fin n => x ij.1 ij.2) p
        let red : (Γ → M) → Prop := fun P =>
          ∀ N : Submonoid M,
            (∀ x ∈ N, x⁻¹ ∈ N ∧ (x - 1) ^ n = 0 ∧
              (∀ p, (∀ h : H, van (P h) p = 0) → van x p = 0)) →
            (∀ x ∈ N, ∀ h : H, P h * x * P (h⁻¹ : H) ∈ N) →
            ∀ x ∈ N, x = 1
        let param : (Γ → M) → Prop := fun P =>
          red P ∧ (∀ g, IsUnit (P g)) ∧
          (∀ g h, P (g * h) = P g * act g (P h)) ∧
          (∀ i j : Fin n, Continuous (fun g => P g i j)) ∧
          (∃ L : Subalgebra K k, FiniteDimensional K L ∧
            ∀ (g : Γ) (i j : Fin n), P g i j ∈ L) ∧
          Set.Finite {i : ι | ∃ g ∈ I i, g ∉ H ∨ P g ≠ 1}
        let Φ₂ := fun i : ν => s * (Φ i : Γ) * s⁻¹
        ∀ P Q : Γ → M, param P → param Q →
          (Set.Finite {i : ν | Matrix.charpoly (P (Φ i)) ≠ Matrix.charpoly (Q (Φ i))} ∨
           Set.Finite {i : ν | Matrix.trace (P (Φ i)) ≠ Matrix.trace (Q (Φ i)) ∨
             Matrix.trace (P (Φ₂ i)) ≠ Matrix.trace (Q (Φ₂ i))}) →
          ∃ x : M, IsUnit x ∧ ∀ g, x * P g = Q g * act g x) ∧
      (letI : Fact (Nat.Prime 5) := ⟨by decide⟩
       let F := RatFunc (ZMod 5)
       let L := AlgebraicClosure F
       let G := L ≃ₐ[F] L
       ∃ (ζ x : L) (s h : G) (P Q : G → k),
         ζ ^ 3 = 1 ∧ ζ ≠ 1 ∧ x ≠ 0 ∧
         x ^ 3 = algebraMap F L (RatFunc.X : F) ∧
         s ζ = ζ ^ 2 ∧ s x = x ∧ h ζ = ζ ∧ h x = ζ * x ∧
         let act : G → k → k := fun g a => if g ζ = ζ then a else a⁻¹
         let good : (G → k) → Prop := fun R =>
           (∀ g, R g ^ 3 = 1 ∧ (g x = x → R g = 1)) ∧
           (∀ g j, R (g * j) = R g * act g (R j)) ∧
           Set.Finite {a : k | a ≠ 0 ∧ ∀ g, a * R g = R g * act g a}
         good P ∧ good Q ∧ P h ≠ Q h ∧
         (¬ ∃ a : k, a ≠ 0 ∧ ∀ g, a * P g = Q g * act g a) ∧
         ∀ g : G, g ζ = ζ →
           P g = Q (s * g * s⁻¹) ∧ Q g = P (s * g * s⁻¹))) := by
  classical
  intro k _ _ _ _ _ _
  refine ⟨?_, SFR.examplePart k⟩
  intro Γ ι ν K _ _ _ _ _ _ _ _ _ H s I Φ n _hn ho hs hc _hi hd
    M J act van red param Φ₂ P Q hp hq he
  let τ : H →* H :=
    { toFun := fun h => ⟨s * (h : Γ) * s⁻¹, (SFR.normal H s hs hc).conj_mem _ h.property s⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        simp only [Subgroup.coe_mul]
        group }
  have hsq : s * s ∈ H := by
    have hi := (hc s⁻¹).resolve_left (fun h => hs (H.inv_mem_iff.mp h))
    simpa using H.inv_mem hi
  let u : H := ⟨s * s, hsq⟩
  have d : UPEC.IndexData H s τ u := ⟨hs, hc, fun _ => rfl, rfl⟩
  obtain ⟨r, hr⟩ := SFR.restriction H P hp.2.1 hp.2.2.1
  obtain ⟨q, hq'⟩ := SFR.restriction H Q hq.2.1 hq.2.2.1
  have sr : UPEC.SS r := by
    apply UPEC.ss_of_red
    unfold UPEC.Red
    simp only [← hr.res]
    exact hp.1
  have sq : UPEC.SS q := by
    apply UPEC.ss_of_red
    unfold UPEC.Red
    simp only [← hq'.res]
    exact hq.1
  apply SFR.extendIso d hr hq'
  apply SFR.traceIso r q sr sq
  have ct (R : Γ → M) (hR : param R) : Continuous (fun g => Matrix.trace (R g)) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    exact continuous_finsetSum _ fun i _ => hR.2.2.2.1 i i
  have marked : Set.Finite {i : ν | Matrix.trace (P (Φ i)) ≠ Matrix.trace (Q (Φ i)) ∨
      Matrix.trace (P (Φ₂ i)) ≠ Matrix.trace (Q (Φ₂ i))} := by
    rcases he with e | e
    · refine e.subset fun i bad eq => ?_
      obtain ⟨h₁, h₂⟩ := SFR.marked d hr hq' (Φ i) eq
      exact bad.elim (fun h => h h₁) (fun h => h h₂)
    · exact e
  intro h
  rw [← hr.res, ← hq'.res]
  exact SFR.byDensity H s Φ ho hs hc hd _ _ (ct P hp) (ct Q hq)
    (SFR.conjTrace hr) (SFR.conjTrace hq') marked h
