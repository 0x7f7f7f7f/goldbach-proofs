import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem Conjectures.LanglandsBridges.OrdinaryEllipticComponentTransferInput : (by
  classical
  exact
    ∀ (k Γ I X : Type) [Field k] [CharZero k] [Group Γ] [Fintype I]
      [AddCommGroup X] [Module k X] [FiniteDimensional k X]
      (p : Γ →* Equiv.Perm I) (ρ : Γ →* Module.End k X)
      (pr : I → Module.End k X) (W : Subgroup Γ) (z : Submodule k X),
      let block := fun i => LinearMap.range (pr i)
      let fixed := fun i => ∀ x ∈ block i, ((∀ g, (p g i = i → ρ g x = x)) → x = 0)
      let split := fun (s : Γ → Prop) (U V : Submodule k X) =>
        ∃ a : Module.End k X,
          (∀ x ∈ V, a x ∈ U) ∧ (∀ x ∈ U, a x = x) ∧
          ∀ g, (s g → ∀ x ∈ V, a (ρ g x) = ρ g (a x))
      let ss := fun i => ∀ U : Submodule k X, (U ≤ block i →
        (∀ g, (p g i = i → ∀ x ∈ U, ρ g x ∈ U)) →
        split (fun g => p g i = i) U (block i))
      (∀ x, ((∀ g ∈ W, ρ g x = x) → x ∈ z)) →
      (∀ i, ∀ x ∈ z, pr i x = 0) →
      (∀ i j x, pr i (pr j x) = if i = j then pr j x else 0) →
      (∀ g i x, pr (p g i) (ρ g x) = ρ g (pr i x)) →
      (∀ U : Submodule k X, ((∀ g, ∀ x ∈ U, ρ g x ∈ U) →
        split (fun _ => True) U ⊤)) →
      (∀ i, fixed i ∧ ss i) ∧
      ∀ (added prior : Set I) (G V L : I → Type) [∀ i, Group (G i)]
        [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
        (full good : ∀ i, Subgroup (G i))
        (right : ∀ i, G i →* Module.End k (V i))
        (exc : ∀ i, L i → Module.End k (V i)) (val : ∀ i, L i → k),
        let atLevel := fun i (K : Subgroup (G i)) (v : V i) => ∀ g ∈ K, right i g v = v
        let eig := fun i (v : V i) => ∀ t, exc i t v = val i t • v
        let gen := fun i (v : V i) => ∀ t, ∃ n : ℕ,
          ((exc i t - val i t • (1 : Module.End k (V i)))^n) v = 0
        (∀ i ∈ added, good i ≤ full i) →
        (∀ i ∈ added, (fixed i → ss i →
          ∃ v : V i, v ≠ 0 ∧ atLevel i (full i) v ∧ eig i v)) →
        (∀ i ∈ prior, ∃ v : V i, v ≠ 0 ∧ atLevel i (good i) v ∧ gen i v) →
        ∃ v : ∀ i, V i,
          (∀ i ∈ added, atLevel i (full i) (v i) ∧ eig i (v i)) ∧
          (∀ i ∈ added ∪ prior, v i ≠ 0 ∧ atLevel i (good i) (v i) ∧ gen i (v i))) := by
  classical
  intro k Γ I X _ _ _ _ _ _ _ p ρ pr W z block fixed split ss hw hz rel cov global
  have proj (i : I) (x : X) (hx : x ∈ block i) : pr i x = x := by
    obtain ⟨v,rfl⟩ := hx
    simp [rel]
  have transport (i : I) (x : X) (hx : x ∈ block i) (g : Γ) :
      pr (p g i) (ρ g x) = ρ g x := by rw [cov, proj i x hx]
  have orth (i j : I) (x : X) (h : pr j x = x) (ne : i ≠ j) : pr i x = 0 :=
    calc
      pr i x = pr i (pr j x) := congrArg (pr i) h.symm
      _ = 0 := by rw [rel, ite_eq_right ne]
  have first (i : I) : fixed i ∧ ss i := by
    constructor
    · intro x hx inv
      have fiber (j : I) : ∃ y : X, (∀ g, p g i = j → y = ρ g x) ∧
          ((¬ ∃ g, p g i = j) → y = 0) ∧ pr j y = y := by
        by_cases h : ∃ g, p g i = j
        · obtain ⟨t, rfl⟩ := h
          refine ⟨ρ t x, ?_, fun h => False.elim (h ⟨t,rfl⟩), transport i x hx t⟩
          intro g hg
          have ht : p (g⁻¹ * t) i = i := by
            rw [map_mul, map_inv, Equiv.Perm.mul_apply, ← hg, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          calc
            ρ t x = ρ (g * (g⁻¹ * t)) x := by rw [mul_inv_cancel_left]
            _ = ρ g x := by rw [map_mul, mul_apply_eq_comp, inv _ ht]
        · exact ⟨0, fun g hg => False.elim (h ⟨g,hg⟩), fun _ => rfl, map_zero _⟩
      choose y hy using fiber
      have equi (g : Γ) (j : I) : ρ g (y j) = y (p g j) := by
        by_cases h : ∃ t, p t i = j
        · obtain ⟨t, rfl⟩ := h
          rw [(hy _).1 t rfl, (hy _).1 (g*t) (by rw [map_mul]; rfl), map_mul, mul_apply_eq_comp]
        · have no : ¬ ∃ t, p t i = p g j := by
            rintro ⟨t,ht⟩
            exact h ⟨g⁻¹*t, by rw [map_mul, map_inv, Equiv.Perm.mul_apply, ht,
              ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]⟩
          rw [(hy _).2.1 h, (hy _).2.1 no, map_zero]
      have inZ : ∑ j, y j ∈ z := by
        apply hw
        intro g _
        rw [map_sum]
        simp_rw [equi]
        exact Equiv.sum_comp (p g) y
      have hzero := hz i _ inZ
      rw [map_sum, Finset.sum_eq_single i, (hy i).2.2, (hy i).1 1 (by simp), map_one] at hzero
      · exact hzero
      · intro j _ hj
        exact orth i j _ (hy j).2.2 (Ne.symm hj)
      · simp
    · intro U hU stable
      let D : Submodule k X := ⨅ g : Γ, U.comap ((pr i).comp (ρ g))
      have memD (x) : x ∈ D ↔ ∀ g, pr i (ρ g x) ∈ U := by
        simp only [D, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
      have hD : U ≤ D := by
        intro x hx
        apply (memD x).mpr
        intro g
        by_cases h : p g i = i
        · rw [proj _ _ (hU (stable g h x hx))]
          exact stable g h x hx
        · rw [orth i _ _ (transport i x (hU hx) g) (Ne.symm h)]
          exact U.zero_mem
      have invD (g : Γ) (x : X) (hx : x ∈ D) : ρ g x ∈ D := by
        apply (memD _).mpr
        intro t
        rw [← mul_apply_eq_comp (ρ t) (ρ g), ← map_mul]
        exact (memD _).mp hx _
      obtain ⟨b, hb, hfix, comm⟩ := global D invD
      refine ⟨(pr i).comp b, ?_, ?_, ?_⟩
      · intro x _
        have hd : b x ∈ D := hb x Submodule.mem_top
        have hr := (memD _).mp hd 1
        rw [map_one] at hr
        exact hr
      · intro x hx
        rw [LinearMap.comp_apply, hfix _ (hD hx), proj _ _ (hU hx)]
      · intro g hg x _
        rw [LinearMap.comp_apply, LinearMap.comp_apply, comm g trivial _ Submodule.mem_top,
          ← cov, hg]
  refine ⟨first, ?_⟩
  intro added prior G V L _ _ _ full good right exc val atLevel eig gen hle get old
  have pick (i : I) : ∃ x : V i, (i ∈ added → atLevel i (full i) x ∧ eig i x) ∧
      (i ∈ added ∪ prior → x ≠ 0 ∧ atLevel i (good i) x ∧ gen i x) := by
    by_cases h : i ∈ added
    · obtain ⟨x,hx,hf,he⟩ := get i h (first i).1 (first i).2
      refine ⟨x, fun _ => ⟨hf,he⟩, fun _ => ⟨hx, fun g hg => hf g (hle i h hg), ?_⟩⟩
      intro t
      exact ⟨1, by simp [he t]⟩
    · by_cases hp : i ∈ prior
      · obtain ⟨x,hx⟩ := old i hp
        exact ⟨x, fun h' => False.elim (h h'), fun _ => hx⟩
      · exact ⟨0, fun h' => False.elim (h h'), fun h' => False.elim (h'.elim h hp)⟩
  choose x hx using pick
  exact ⟨x, fun i => (hx i).1, fun i => (hx i).2⟩
