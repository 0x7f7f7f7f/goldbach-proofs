import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWCompact
import Mathlib.Data.Finset.Lattice.Fold

/-! The compactness, disconnectedness and graph extension results applied below
are from `Conjectures.LanglandsBridges.E7WeilExtensionAlgebraicCoefficients`. -/

noncomputable section
namespace PW

variable {k Γ G C : Type} [NontriviallyNormedField k] [Group Γ] [TopologicalSpace Γ]
  [Group G] [TopologicalSpace G] [Group C] {n : ℕ}

theorem projection (W : Subgroup Γ) (pr : G →* C) (δ : Γ →* C) (σ : W →* G)
    (f : Γ →* G) (hW : Dense (W : Set Γ))
    (hopen : ∀ c, IsOpen {x | δ x = c} ∧ IsOpen {x | pr x = c})
    (hproj : ∀ w : W, pr (σ w) = δ w)
    (hf : Continuous f) (hext : ∀ w : W, f (w : Γ) = σ w) :
    ∀ g, pr (f g) = δ g := by
  intro g
  obtain ⟨x, ⟨hx, hy⟩, hw⟩ := hW.inter_open_nonempty _
    ((hopen (δ g)).1.inter ((hopen (pr (f g))).2.preimage hf)) ⟨g, rfl, rfl⟩
  exact (show pr (f x) = pr (f g) from hy).symm.trans
    ((congrArg pr (hext ⟨x, hw⟩)).trans ((hproj ⟨x, hw⟩).trans hx))

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- In a countable exhaustion by closed subfields one stage contains the entire
image. Translate the interior of a Baire stage and bound the finitely many
translating matrices of a compact subcover. -/
theorem coefficients (A : Γ →* Matrix (Fin n) (Fin n) k) (F : ℕ → Subfield k)
    (hmono : Monotone F) (hexhaust : ∀ a : k, ∃ i, a ∈ F i)
    (hclosed : ∀ i, IsClosed (F i : Set k)) (hA : Continuous A) :
    ∃ i, ∀ g a b, A g a b ∈ F i := by
  classical
  let D := fun i => {g : Γ | ∀ a b, A g a b ∈ F i}
  have hc (i : ℕ) : IsClosed (D i) := by
    simp only [D, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      (hclosed i).preimage (hA.matrix_elem a b)
  choose t ht using hexhaust
  let e (g : Γ) (p : Fin n × Fin n) := t (A g p.1 p.2)
  let l (g : Γ) := Finset.univ.sup (e g)
  have hl (g : Γ) : g ∈ D (l g) := by
    intro a b
    exact hmono (show e g (a,b) ≤ l g from Finset.le_sup (f := e g)
      (Finset.mem_univ (a,b))) (ht (A g a b))
  have hcov : ⋃ i, D i = Set.univ :=
    Set.eq_univ_of_forall fun g => Set.mem_iUnion.mpr ⟨_, hl g⟩
  obtain ⟨i, u, hu⟩ := nonempty_interior_of_iUnion_of_closed hc hcov
  let V (x : Γ) := (fun y => x⁻¹ * y) ⁻¹' interior (D i)
  have ho (x : Γ) : IsOpen (V x) :=
    isOpen_interior.preimage (continuous_const.mul continuous_id)
  have hv : Set.univ ⊆ ⋃ x, V x := by
    intro g _
    refine Set.mem_iUnion.mpr ⟨g * u⁻¹, ?_⟩
    change (g * u⁻¹)⁻¹ * g ∈ interior (D i)
    simpa using hu
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V ho hv
  refine ⟨max i (S.sup l), ?_⟩
  intro g a b
  obtain ⟨x, hx, hxg⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ g))
  have hy : x⁻¹ * g ∈ D i := interior_subset hxg
  have he : A g = A x * A (x⁻¹ * g) := by rw [← map_mul, mul_inv_cancel_left]
  rw [he, Matrix.mul_apply]
  refine (F _).sum_mem fun j _ => (F _).mul_mem ?_ ?_
  · exact hmono ((Finset.le_sup (f := l) hx).trans (le_max_right _ _)) (hl x a j)
  · exact hmono (le_max_left _ _) (hy j b)

variable [T2Space Γ] [TotallyDisconnectedSpace Γ] [IsTopologicalGroup G] [T2Space G]

theorem extend (W N : Subgroup Γ) (z : W) (σ : W →* G)
    (A : G →* Matrix (Fin n) (Fin n) k) (F : ℕ → Subfield k)
    (P : Matrix (Fin n) (Fin n) k) (hP : IsUnit P)
    (hna : ∀ a b : k, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hmono : Monotone F) (hexhaust : ∀ a : k, ∃ i, a ∈ F i)
    (hclosed : ∀ i, IsClosed (F i : Set k) ∧
      ∀ r : ℝ, IsCompact {a : k | a ∈ F i ∧ ‖a‖ ≤ r})
    (hW : Dense (W : Set Γ)) (hle : N ≤ W) (hn : N.Normal) (hN : IsClosed (N : Set Γ))
    (hdec : ∀ w : W, ∃ g : N, ∃ t : ℤ, (w : Γ) = (g : Γ) * (z : Γ) ^ t)
    (hmod : ∀ d : ℕ, (0 < d → ∃ U : Set Γ, IsOpen U ∧ (1 : Γ) ∈ U ∧
      ∀ g : N, ∀ t : ℤ, ((g : Γ) * (z : Γ) ^ t ∈ U → (d : ℤ) ∣ t)))
    (hc : ContinuousOn σ {w : W | (w : Γ) ∈ N}) (hA : Topology.IsClosedEmbedding A)
    (htri : ∀ i j, (j < i ∨ (P⁻¹ * A (σ z) * P) i i ≠ (P⁻¹ * A (σ z) * P) j j) →
      (P⁻¹ * A (σ z) * P) i j = 0)
    (hdiag : ∀ i, ‖(P⁻¹ * A (σ z) * P) i i‖ = 1) :
    ∃! f : Γ →* G, Continuous f ∧ ∀ w : W, f (w : Γ) = σ w := by
  let _ := WE.matrix_disconnected A hna hA
  apply WE.extend W N z σ hW hle hn hN hdec hmod hc
  apply WE.image_compact W N z σ hle hdec (WE.geom_compact W N σ hle hN hc)
  refine WE.compact_powers (conj A P hP) (σ z) hna ?_ (conj_embedding A P hP hA)
    (fun i j h => htri i j (Or.inl h)) hdiag
  intro L r
  choose e he using hexhaust
  have hs : Subfield.closure (L : Set k) ≤ F (L.sup e) := by
    apply Subfield.closure_le.mpr
    exact fun x hx => hmono (Finset.le_sup (f := e) hx) (he x)
  exact ⟨_, (hclosed (L.sup e)).2 r, fun _ hx hr => ⟨hs hx, hr⟩⟩

end PW
