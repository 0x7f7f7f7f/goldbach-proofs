import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem Conjectures.LanglandsBridges.ApparentCollisionSpectralOccurrence : (by
  classical
  exact
    ∀ (k R M : Type*) [Field k] [CommRing R] [IsLocalRing R] [Algebra k R]
      [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      [Module.Finite R M] (t : R) (T : Submodule R M)
      [FiniteDimensional k ↥(T.restrictScalars k)]
      (X Y : ℕ → Type*) [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
      [∀ i, Module k (X i)] [∀ i, Module k (Y i)]
      [∀ i, FiniteDimensional k (X i)] [∀ i, FiniteDimensional k (Y i)]
      (inc : X 0 →ₗ[k] M) (out : M →ₗ[k] Y 0)
      (d : ∀ i, X i →ₗ[k] Y i)
      (u : ∀ i, X (i+1) →ₗ[k] X i) (v : ∀ i, Y i →ₗ[k] Y (i+1)) (n : ℕ)
      (P D J L G : Type*) [Fintype L] [Group G]
      (nu : P → D) (lab : L → P → D) (topCoeff : D → J → k)
      (V : D → Type*) (W : P → Type*)
      [∀ a, AddCommGroup (V a)] [∀ p, AddCommGroup (W p)]
      [∀ a, Module k (V a)] [∀ p, Module k (W p)]
      (rep : ∀ a, G →* (V a ≃ₗ[k] V a)) (ten : ∀ p, G →* (W p ≃ₗ[k] W p))
      (Z : L → Type*) [∀ l, AddCommGroup (Z l)] [∀ l, Module k (Z l)]
      (q : ∀ l, Z l →ₗ[k] Y n),
      let occurs := fun p a =>
        ∃ f : V a →ₗ[k] W p, Function.Injective f ∧
          ∀ g z, f (rep a g z) = ten p g (f z)
      t ∈ IsLocalRing.maximalIdeal R → T ≠ ⊤ →
      (∀ z : M, (t • z ∈ T → z ∈ T)) →
      Function.Injective inc → (∀ z, (z ∈ LinearMap.range inc ↔ t • z = 0)) →
      Function.Surjective out → (∀ z, (out z = 0 ↔ ∃ w : M, z = t • w)) →
      (∀ i, (i < n → Function.Injective (u i) ∧ Function.Surjective (v i) ∧
        LinearMap.range (u i) = LinearMap.ker (d i) ∧
        LinearMap.range (d i) = LinearMap.ker (v i))) →
      Function.Injective topCoeff →
      (∀ l p, occurs p (lab l p)) →
      (∀ y : Y n, ∃ z : ∀ l, Z l, y = ∑ l, q l (z l)) →
      (∀ l p j z, topCoeff (lab l p) j • q l z = topCoeff (nu p) j • q l z) →
      Module.finrank k (X 0) < Module.finrank k (Y 0) ∧
      Nontrivial (Y n) ∧ (∃ l : L, lab l = nu) ∧ ∀ p, occurs p (nu p)) := by
  classical
  intro k R M _ _ _ _ _ _ _ _ _ t T _ X Y _ _ _ _ _ _ inc out d u v n P D J L G _ _
    nu lab topCoeff V W _ _ _ _ rep ten Z _ _ q occurs ht hT sat hi hit ho hot ex inj occ span eq
  let U := T.restrictScalars k
  let mul : U →ₗ[k] U :=
    { toFun := fun z => ⟨t • z.val, T.smul_mem t z.property⟩
      map_add' := by intros; exact Subtype.ext (smul_add _ _ _)
      map_smul' := by intro a z; exact Subtype.ext (smul_comm t a z.val) }
  let i := inc.codRestrict U fun x => sat _ (by
    rw [(hit _).mp (LinearMap.mem_range_self inc x)]
    exact T.zero_mem)
  let o := out.comp U.subtype
  have hir : LinearMap.range i = LinearMap.ker mul := by
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact Subtype.ext ((hit _).mp (LinearMap.mem_range_self inc x))
    · intro h
      obtain ⟨x, hx⟩ := (hit z.val).mpr (congrArg Subtype.val h)
      exact ⟨x, Subtype.ext hx⟩
  have hro : LinearMap.range mul = LinearMap.ker o := by
    ext z
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact (hot _).mpr ⟨x.val,rfl⟩
    · intro h
      obtain ⟨w, hw⟩ := (hot z.val).mp h
      exact ⟨⟨w,sat w (by rw [← hw];exact z.property)⟩,Subtype.ext hw.symm⟩
  have non : LinearMap.range o ≠ ⊤ := by
    intro hh
    apply hT
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal R) Module.Finite.fg_top
      (by rw [← Ideal.jacobson_bot]; exact IsLocalRing.maximalIdeal_le_jacobson _)
    intro x _
    obtain ⟨a, ha⟩ := (LinearMap.range_eq_top.mp hh) (out x)
    have hx : out (x - a.val) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr ha.symm
    obtain ⟨z,hz⟩ := (hot _).mp hx
    exact Submodule.mem_sup.mpr ⟨a.val,a.property,t • z,
      Submodule.smul_mem_smul ht Submodule.mem_top,by rw [← hz, add_sub_cancel]⟩
  have base : Module.finrank k (X 0) < Module.finrank k (Y 0) := by
    have a := mul.finrank_range_add_finrank_ker
    have b := o.finrank_range_add_finrank_ker
    have c := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr non)
    rw [finrank_top] at c
    have ii : Function.Injective i := fun _ _ h => hi (congrArg Subtype.val h)
    rw [← hir, LinearMap.finrank_range_of_inj ii] at a
    rw [← hro] at b
    omega
  have prop (j : ℕ) (hj : j ≤ n) : Module.finrank k (X j) < Module.finrank k (Y j) := by
    induction j with
    | zero => exact base
    | succ j ih =>
      obtain ⟨hu,hv,hu',hv'⟩ := ex j hj
      have a := (d j).finrank_range_add_finrank_ker
      have b := (v j).finrank_range_add_finrank_ker
      rw [← hu', LinearMap.finrank_range_of_inj hu] at a
      rw [← hv', LinearMap.range_eq_top.mpr hv, finrank_top] at b
      specialize ih (by omega)
      omega
  have yn : Nontrivial (Y n) :=
    Module.finrank_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) (prop n le_rfl))
  obtain ⟨y,hy⟩ := exists_ne (0 : Y n)
  obtain ⟨z,rfl⟩ := span y
  obtain ⟨l,_,hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have hlabel : lab l = nu := by
    funext p
    apply inj
    funext j
    exact smul_left_injective k hl (eq l p j (z l))
  exact ⟨base,yn,⟨l,hlabel⟩,fun p => by rw [← hlabel];exact occ l p⟩
