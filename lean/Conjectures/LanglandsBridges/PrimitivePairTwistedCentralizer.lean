import Mathlib

section
variable {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {ζ : k} {X Y : Module.End k V}

theorem ppL (h : ∀ v : V, X (Y v) = ζ • Y (X v)) (r : ℕ) (v : V) :
    (X ^ r) (Y v) = ζ ^ r • Y ((X ^ r) v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, h, smul_smul, pow_succ,
      Module.End.mul_apply]

theorem ppR (h : ∀ v : V, X (Y v) = ζ • Y (X v)) (r : ℕ) (v : V) :
    X ((Y ^ r) v) = ζ ^ r • (Y ^ r) (X v) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, smul_smul, pow_succ',
      Module.End.mul_apply]

theorem ppIrred {n : ℕ} (hn : Module.finrank k V = n) (hz : IsPrimitiveRoot ζ n)
    (hx : Function.Bijective X) (hy : Function.Bijective Y)
    (h : ∀ v : V, X (Y v) = ζ • Y (X v))
    (P : Submodule k V) [Nontrivial P] (hX : ∀ x ∈ P, X x ∈ P)
    (hY : ∀ x ∈ P, Y x ∈ P) : P = ⊤ := by
  let U : Module.End k P := X.restrict hX
  obtain ⟨μ, hμ⟩ := U.exists_eigenvalue
  obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector
  have he : X (u : V) = μ • (u : V) :=
    congrArg (fun z : P => (z : V)) hu.apply_eq_smul
  have hu0 : (u : V) ≠ 0 := fun h0 => hu.2 (Subtype.ext h0)
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at he
    exact hu0 (hx.1 (he.trans (map_zero X).symm))
  let f : Fin n → V := fun i => (Y ^ (i : ℕ)) u
  have hi : LinearIndependent k f := by
    apply X.eigenvectors_linearIndependent' (fun i : Fin n => ζ ^ (i : ℕ) * μ)
    · intro i j hij
      exact Fin.ext (hz.pow_inj i.isLt j.isLt (mul_right_cancel₀ hμ0 hij))
    intro i
    constructor
    · apply Module.End.mem_eigenspace_iff.mpr
      dsimp only [f]
      rw [ppR h, he, map_smul, smul_smul]
    · have hii : Function.Injective (Y ^ (i : ℕ)) := by
        rw [Module.End.coe_pow]
        exact hy.1.iterate _
      exact fun h0 => hu0 (hii (h0.trans (map_zero _).symm))
  have hmem (r : ℕ) : (Y ^ r) u ∈ P := by
    induction r with
    | zero => simpa using u.property
    | succ r ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hY _ ih
  have hs := hi.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])
  apply top_unique
  rw [← hs]
  exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmem i)

end

theorem Conjectures.LanglandsBridges.PrimitivePairTwistedCentralizer : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (n : ℕ) (ζ : k) (X Y : Module.End k V),
      0 < n → Module.finrank k V = n → IsPrimitiveRoot ζ n →
      Function.Bijective X → Function.Bijective Y →
      (∀ v : V, X (Y v) = ζ • Y (X v)) →
      ∀ (a b : ℕ) (Z : Module.End k V),
        (∀ v : V, X (Z v) = (ζ ^ a) • Z (X v)) →
        (∀ v : V, Z (Y v) = (ζ ^ b) • Y (Z v)) →
        ∃! c : k, ∀ v : V, Z v = c • ((X ^ b) ((Y ^ a) v))) := by
  classical
  intro k _ _ V _ _ _ n ζ X Y hn hdim hz hx hy h a b Z hXZ hZY
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (hdim.symm ▸ hn : 0 < Module.finrank k V)
  let M : Module.End k V := (X ^ b) * (Y ^ a)
  have hM : Function.Bijective M := by
    have h1 : Function.Bijective (X ^ b) := by rw [Module.End.coe_pow]; exact hx.iterate b
    have h2 : Function.Bijective (Y ^ a) := by rw [Module.End.coe_pow]; exact hy.iterate a
    exact h1.comp h2
  have hXM (v : V) : X (M v) = ζ ^ a • M (X v) := by
    change (X * X ^ b) ((Y ^ a) v) = ζ ^ a • (X ^ b) ((Y ^ a) (X v))
    rw [← pow_succ', pow_succ, Module.End.mul_apply, ppR h, map_smul]
  have hMY (v : V) : M (Y v) = ζ ^ b • Y (M v) := by
    change (X ^ b) ((Y ^ a * Y) v) = ζ ^ b • Y ((X ^ b) ((Y ^ a) v))
    rw [← pow_succ, pow_succ', Module.End.mul_apply, ppL h]
  let E := LinearEquiv.ofBijective M hM
  let T : Module.End k V := E.symm.toLinearMap.comp Z
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have he : Z u = c • M u := by
    have h' : E.symm (Z u) = c • u := hu.apply_eq_smul
    rw [← E.symm_apply_apply (c • u)] at h'
    exact (E.symm.injective h').trans (map_smul E c u)
  let P := LinearMap.ker (Z - c • M)
  have hp (v : V) : v ∈ P ↔ Z v = c • M v := by
    simp only [P, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
  haveI : Nontrivial P := ⟨⟨⟨u, (hp u).mpr he⟩, 0, fun e => hu.2 (congrArg (fun z : P => (z : V)) e)⟩⟩
  have hX : ∀ x ∈ P, X x ∈ P := by
    intro x hx'
    apply (hp _).mpr
    apply smul_right_injective V (pow_ne_zero a (hz.ne_zero hn.ne'))
    change ζ ^ a • Z (X x) = ζ ^ a • (c • M (X x))
    rw [← hXZ, (hp x).mp hx', map_smul, hXM, smul_comm]
  have hY : ∀ x ∈ P, Y x ∈ P := by
    intro x hx'
    apply (hp _).mpr
    rw [hZY, (hp x).mp hx', map_smul, hMY, smul_comm]
  have hall := ppIrred hdim hz hx hy h P hX hY
  refine ⟨c, fun v => (hp v).mp (by rw [hall]; trivial), ?_⟩
  intro d hd
  have hne : M u ≠ 0 := fun h0 => hu.2 (hM.1 (h0.trans (map_zero _).symm))
  exact smul_left_injective k hne ((hd u).symm.trans he)

