import Mathlib
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWAssemble
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWRedAll
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWPositive

theorem Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification : (by
  classical
  exact
    ∀ (k Γ G C : Type) [NontriviallyNormedField k] [IsAlgClosed k] [CharZero k]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
      [TotallyDisconnectedSpace Γ] [T2Space Γ]
      [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
      [Group C] [Finite C] (W N : Subgroup Γ) (z : ↥W)
      (pr : G →* C) (δ : Γ →* C) (σ : ↥W →* G)
      (n : ℕ) (A : G →* Matrix (Fin n) (Fin n) k) (F : ℕ → Subfield k)
      (v : k → ℚ),
      let I := Fin n
      let M := Matrix I I k
      let pol := MvPolynomial (I × I) k
      let ev := fun f : pol => fun x : M => MvPolynomial.eval (fun j => x j.1 j.2) f
      let van := fun (Y : Set G) f => ∀ y ∈ Y, ev f (A y) = 0
      let zar := fun Y : Set G => {x : G | ∀ f, (van Y f → ev f (A x) = 0)}
      let red := fun Y : Set G => ∀ H : Subgroup G,
        ((∀ x ∈ H, x ∈ zar Y ∧ (A x - 1) ^ n = 0 ∧
          ∀ g ∈ Y, g * x * g⁻¹ ∈ H) → ∀ x ∈ H, x = 1)
      let K := pr.ker
      let co := fun (P : M) (w : I → ℤ) =>
        IsUnit P ∧ ∀ a : kˣ, ∃ x ∈ K,
          A x * P = P * Matrix.diagonal (fun j => ((a ^ w j : kˣ) : k))
      let par := fun (P : M) (w : I → ℤ) (g : G) =>
        ∀ i j, (w i < w j → (P⁻¹ * A g * P) i j = 0)
      (∀ a b : k, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
      (∀ a b : k, (a ≠ 0 → b ≠ 0 →
        v (a*b) = v a + v b ∧ (v a = v b ↔ ‖a‖ = ‖b‖))) →
      Monotone F → (∀ a : k, ∃ i, a ∈ F i) →
      (∀ i, IsClosed (F i : Set k) ∧
        ∀ r : ℝ, IsCompact {a : k | a ∈ F i ∧ ‖a‖ ≤ r}) →
      Dense (W : Set Γ) → N ≤ W → N.Normal → IsClosed (N : Set Γ) →
      (∀ w : ↥W, ∃ g : ↥N, ∃ t : ℤ, (w : Γ) = (g : Γ) * (z : Γ)^t) →
      (∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
        ∀ g : ↥N, ∀ t : ℤ, ((g : Γ) * (z : Γ)^t ∈ U → (d : ℤ) ∣ t))) →
      (∀ c, IsOpen {x | δ x = c} ∧ IsOpen {x | pr x = c}) →
      (∀ w : ↥W, pr (σ w) = δ w) →
      ContinuousOn σ {w : ↥W | (w : Γ) ∈ N} →
      Topology.IsClosedEmbedding A →
      (∀ x : M, ((∀ f, (van (K : Set G) f → ev f x = 0)) → ∃ g ∈ K, A g = x)) →
      (∀ f h : pol, (van (K : Set G) (f*h) → van (K : Set G) f ∨ van (K : Set G) h)) →
      red (K : Set G) → Set.Finite {x : G | x ∈ K ∧ ∀ g ∈ K, Commute x g} →
      (∀ P w, (co P w → (∀ g : ↥W, par P w (σ g)) → ∀ h : G, par P w h)) →
      (∃! f : Γ →* G, Continuous f ∧ ∀ g : ↥W, f g = σ g) ∧
      ∀ f : Γ →* G, (Continuous f → (∀ g : ↥W, f g = σ g) →
        red (Set.range f) ∧ (∀ g, pr (f g) = δ g) ∧
        (∃ i, ∀ g a b, A (f g) a b ∈ F i))) := by
  classical
  intro k Γ G C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ W N z pr δ σ n A F v
  dsimp only
  intro hna hv hmono hexhaust hclosed hW hle hn hN hdec hmod hopen hproj hc hA hK hprime hred hfin hpar
  exact PW.assemble k Γ G C W N z pr δ σ n A F v hna hv hmono hexhaust hclosed hW hle hn hN hdec
    hmod hopen hproj hc hA hK hprime hred hfin hpar
    (PW.red_all A pr hA.injective hK hred (fun Y => PW.positive_witness (UPEC.matRep A) pr.ker Y))
