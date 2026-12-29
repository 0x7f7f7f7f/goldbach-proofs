import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Separation.DisjointCover
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Algebra.GroupWithZero

/- 行列式归一化、有限系数、有限分歧、不可约性与自扭。连续选根允许 ℓ 整除 n。 -/

section
namespace PL

/-- The power map is locally invertible at one, even when the residue
characteristic divides the exponent. -/
theorem local_nth_root (E : Type) [NontriviallyNormedField E] [CompleteSpace E]
    [CharZero E] (n : ℕ) (hn : 0 < n) :
    ∃ U : Set E, IsOpen U ∧ (1 : E) ∈ U ∧
      ∃ g : E → E, ContinuousOn g U ∧ ∀ y ∈ U, g y ^ n = y := by
  have hd : HasStrictDerivAt (fun x : E => x ^ n) (n : E) 1 := by
    simpa using hasStrictDerivAt_pow n (1 : E)
  have hne : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he := hd.hasStrictFDerivAt_equiv hne
  let e := he.toOpenPartialHomeomorph (fun x : E => x ^ n)
  refine ⟨e.target, e.open_target, ?_, e.symm, e.continuousOn_symm, fun _ h => e.right_inv h⟩
  simpa using he.image_mem_toOpenPartialHomeomorph_target

/-- Choose finitely many centers with a continuous assignment of points to centers. -/
theorem finite_center_choice {G : Type} [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] (O : G → Set G) (ho : ∀ x, IsOpen (O x))
    (hm : ∀ x, x ∈ O x) :
    ∃ (m : ℕ) (c : Fin m → G) (i : G → Fin m), Continuous i ∧ ∀ x, x ∈ O (c (i x)) := by
  have hc := TopologicalSpace.IsOpenCover.of_sets ho
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hm x⟩)
  obtain ⟨m, V, hV, hcov, hdis⟩ := hc.exists_finite_nonempty_disjoint_clopen_cover
  choose c hsub using fun j => (hV j).2
  choose i hi using fun x => Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  refine ⟨m, c, i, continuous_iff_continuousAt.mpr fun x => ?_, fun x => hsub _ (hi x)⟩
  refine (continuousAt_const (y := i x)).congr_of_eventuallyEq ?_
  filter_upwards [(V (i x)).isOpen.mem_nhds (hi x)] with y hy
  by_contra h
  have hd : Disjoint (V (i y)) (V (i x)) := hdis h
  have hm' : y ∈ V (i y) ⊓ V (i x) := ⟨hi y, hy⟩
  rw [disjoint_iff.mp hd] at hm'
  exact hm'

end PL
end

section
namespace PL

/-- On finitely many clopens the function differs from its value at a
chosen center by an exact power in the original complete field. -/
theorem nth_power_ratios {G E : Type} [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] [NontriviallyNormedField E]
    [CompleteSpace E] [CharZero E] (F : G → E) (hF : Continuous F)
    (hFz : ∀ x, F x ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∃ (m : ℕ) (c : Fin m → G) (i : G → Fin m) (v : G → E),
      Continuous i ∧ Continuous v ∧ ∀ x, v x ^ n = F x / F (c (i x)) := by
  obtain ⟨U, ho, h1, g, hg, hpow⟩ := local_nth_root E n hn
  let O (x : G) := (fun y => F y / F x) ⁻¹' U
  have hO (x : G) : IsOpen (O x) := ho.preimage (hF.div_const (F x))
  have hmem (x : G) : x ∈ O x := by
    change F x / F x ∈ U
    rwa [div_self (hFz x)]
  obtain ⟨m, c, i, hi, hx⟩ := finite_center_choice O hO hmem
  let r (x : G) := F x / F (c (i x))
  have hr : Continuous r :=
    hF.div (hF.comp ((continuous_of_discreteTopology (f := c)).comp hi)) fun x => hFz _
  exact ⟨m, c, i, g ∘ r, hi, hg.comp_continuous hr hx, fun x => hpow _ (hx x)⟩

/-- A continuous nowhere-zero function with coefficients in a finite
extension has continuous roots in a common finite extension. -/
theorem continuous_nth_root {G k : Type} [TopologicalSpace G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] {l : ℕ} [Fact l.Prime]
    [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k]
    [IsAlgClosed k] (f : G → k) (hf : Continuous f) (hnz : ∀ g, f g ≠ 0)
    (L : Subalgebra (Padic l) k) (hL : FiniteDimensional (Padic l) L)
    (hmem : ∀ g, f g ∈ L) (n : ℕ) (hn : 0 < n) :
    ∃ b : G → k, Continuous b ∧ (∀ g, b g ^ n = f g) ∧
      ∃ M : Subalgebra (Padic l) k, FiniteDimensional (Padic l) M ∧ ∀ g, b g ∈ M := by
  let E := Algebra.IsAlgebraic.toIntermediateField L
  have : FiniteDimensional (Padic l) E := hL
  have : CompleteSpace E := FiniteDimensional.completeSpace (Padic l) E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap (Padic l) E).injective
  let F (x : G) : E := ⟨f x, hmem x⟩
  have hF : Continuous F := hf.subtype_mk _
  have hFz (x : G) : F x ≠ 0 := fun h => hnz x (congrArg (fun t : E => (t : k)) h)
  obtain ⟨m, c, i, v, hi, hv, hp⟩ := nth_power_ratios F hF hFz n hn
  choose a ha using fun j => IsAlgClosed.exists_pow_nat_eq (f (c j)) hn
  let A := Algebra.adjoin (Padic l) (Set.range a)
  have hA : Module.Finite (Padic l) A :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range a)
      fun _ _ => Algebra.IsIntegral.isIntegral _
  refine ⟨fun x => a (i x) * (v x : k), ?_, ?_, L ⊔ A, Subalgebra.finite_sup L A, ?_⟩
  · exact ((continuous_of_discreteTopology (f := a)).comp hi).mul (continuous_subtype_val.comp hv)
  · intro x
    rw [mul_pow, ha, ← IntermediateField.coe_pow, hp, IntermediateField.coe_div]
    exact mul_div_cancel₀ _ (hnz _)
  · intro x
    have ha' : a (i x) ∈ A := Algebra.subset_adjoin ⟨i x, rfl⟩
    exact (L ⊔ A).mul_mem ((show A ≤ L ⊔ A from le_sup_right) ha')
      ((show L ≤ L ⊔ A from le_sup_left) (v x).property)

end PL
end

section
namespace PL

abbrev PCMat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

variable {G k : Type} {l n : ℕ}

def pcSame [Field k] (a b : PCMat k n) : Prop :=
  ∃ z : kˣ, a = (z : k) • b

theorem pcSame.trans [Field k] {a b c : PCMat k n}
    (h : pcSame a b) (h' : pcSame b c) : pcSame a c := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ⟨s*t, by rw [hs, ht, smul_smul, Units.val_mul]⟩

theorem pcSame.symm [Field k] {a b : PCMat k n} (h : pcSame a b) : pcSame b a := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s⁻¹, by rw [hs, smul_smul, Units.inv_mul, one_smul]⟩

theorem pcSame.mul [Field k] {a b c d : PCMat k n} (h : pcSame a b)
    (h' : pcSame c d) : pcSame (a * c) (b * d) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact ⟨s*t, by rw [hs, ht, smul_mul_assoc, mul_smul_comm, smul_smul, Units.val_mul]⟩

variable [TopologicalSpace G] [NormedField k] [Fact l.Prime] [NormedAlgebra (Padic l) k]

def pcCoeff (l : ℕ) [Fact l.Prime] [NormedAlgebra (Padic l) k] (a : G → PCMat k n) : Prop :=
  (∀ i j, Continuous (fun g => a g i j)) ∧
    ∃ L : Subalgebra (Padic l) k, FiniteDimensional (Padic l) L ∧ ∀ g i j, a g i j ∈ L

theorem pcCoeff.smul {a : G → PCMat k n} (ha : pcCoeff l a)
    (z : G → k) (hz : Continuous z) (M : Subalgebra (Padic l) k)
    (hM : FiniteDimensional (Padic l) M) (hm : ∀ g, z g ∈ M) :
    pcCoeff l (fun g => z g • a g) := by
  obtain ⟨hac, L, hL, hLmem⟩ := ha
  refine ⟨fun i j => hz.mul (hac i j), L ⊔ M, Subalgebra.finite_sup L M, fun g i j => ?_⟩
  exact (L ⊔ M).mul_mem ((show M ≤ L ⊔ M from le_sup_right) (hm g))
    ((show L ≤ L ⊔ M from le_sup_left) (hLmem g i j))

variable [CompactSpace G] [Algebra.IsAlgebraic (Padic l) k]

theorem pcCoeff.lc_smul {a : G → PCMat k n} (ha : pcCoeff l a)
    (B : G → kˣ) (hB : IsLocallyConstant B) :
    pcCoeff l (fun g => (B g : k) • a g) := by
  have hb := hB.comp (fun t : kˣ => (t : k))
  exact ha.smul _ hb.continuous (Algebra.adjoin (Padic l) (Set.range (fun g => (B g : k))))
    (Algebra.finite_adjoin_of_finite_of_isIntegral hb.range_finite
      fun _ _ => Algebra.IsIntegral.isIntegral _)
    fun g => Algebra.subset_adjoin ⟨g, rfl⟩

/-- Divide by a continuous root of the determinant, keeping the finite coefficient field. -/
theorem pcNormalize [T2Space G] [TotallyDisconnectedSpace G] [IsAlgClosed k]
    (hn : 0 < n) (a : G → PCMat k n) (ha : pcCoeff l a) (hu : ∀ g, IsUnit (a g)) :
    ∃ R : G → PCMat k n, pcCoeff l R ∧ (∀ g, pcSame (R g) (a g)) ∧ ∀ g, (R g).det = 1 := by
  obtain ⟨L, hL, hmem⟩ := ha.2
  have hdet (g : G) : (a g).det ∈ L := by
    let A : Matrix (Fin n) (Fin n) L := Matrix.of fun i j => ⟨a g i j, hmem g i j⟩
    have h : (A.det : k) = (a g).det := L.val.map_det A
    exact h ▸ A.det.property
  have hnz (g : G) : (a g).det ≠ 0 := ((a g).isUnit_iff_isUnit_det.mp (hu g)).ne_zero
  have hc : Continuous a := continuous_matrix ha.1
  obtain ⟨z, hz, hpow, M, hM, hm⟩ :=
    continuous_nth_root (fun g => (a g).det) hc.matrix_det hnz L hL hdet n hn
  have hzn (g : G) : z g ≠ 0 := by
    intro h
    exact hnz g (by rw [← hpow, h, zero_pow hn.ne'])
  let E := Algebra.IsAlgebraic.toIntermediateField M
  refine ⟨fun g => (z g)⁻¹ • a g, ha.smul _ (hz.inv₀ hzn) M hM
    (fun g => E.inv_mem (hm g)), fun g => ⟨(Units.mk0 (z g) (hzn g))⁻¹, rfl⟩, ?_⟩
  intro g
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hpow, inv_mul_cancel₀ (hnz g)]

end PL
end

section
namespace PL

variable {G k : Type} {n : ℕ}

theorem pcScan [Field k] (i : Fin n) (A D : PCMat k n) (hD : D.det = 1)
    (z : kˣ) (h : A = (z : k) • D) :
    (A * D.adjugate) i i = (z : k) := by
  rw [h, smul_mul_assoc, Matrix.mul_adjugate, hD, one_smul]
  simp

/-- The multipliers of a determinant-one projective representation take
values in the finite group of roots of unity. -/
theorem pcCocycle [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedField k] (hn : 0 < n) (R : G → PCMat k n) (hR : Continuous R)
    (hD : ∀ g, (R g).det = 1) (hp : ∀ g h, pcSame (R (g*h)) (R g * R h)) :
    ∃ c : G → G → kˣ, IsLocallyConstant (Function.uncurry c) ∧
      (∀ x y z, c x y * c (x*y) z = c y z * c x (y*z)) ∧
      (∀ x y, c x y ^ n = 1) ∧
      ∀ x y, R x * R y = (c x y : k) • R (x*y) := by
  classical
  let i : Fin n := ⟨0, hn⟩
  choose c hc using fun g h => (hp g h).symm
  have hμ (x y : G) : (c x y : k) ^ n = 1 := by
    have h := congrArg Matrix.det (hc x y)
    rw [Matrix.det_mul, hD, hD, Matrix.det_smul, hD, Fintype.card_fin, one_mul, mul_one] at h
    exact h.symm
  refine ⟨c, ?_, ?_, fun x y => Units.ext (by rw [Units.val_pow_eq_pow_val, hμ, Units.val_one]), hc⟩
  · let d (p : G × G) := (c p.1 p.2 : k)
    have hd : Continuous d := by
      have hmult := (hR.comp continuous_fst).matrix_mul (hR.comp continuous_snd)
      have hprod := hR.comp (continuous_fst.mul continuous_snd)
      exact ((hmult.matrix_mul hprod.matrix_adjugate).matrix_elem i i).congr
        fun p => pcScan i _ _ (hD _) _ (hc p.1 p.2)
    let T := (Polynomial.nthRootsFinset n (1 : k) : Set k)
    have ht : T.Finite := Finset.finite_toSet _
    have hm (p : G × G) : d p ∈ T := (Polynomial.mem_nthRootsFinset hn _).mpr (hμ p.1 p.2)
    refine (IsLocallyConstant.iff_exists_open _).mpr fun p => ?_
    refine ⟨d ⁻¹' (T \ {d p})ᶜ, (ht.sdiff.isClosed.isOpen_compl.preimage hd), ?_, ?_⟩
    · exact fun h => h.2 rfl
    · intro q hq
      apply Units.ext
      change d q = d p
      exact Classical.byContradiction fun h => hq ⟨hm q, h⟩
  · intro x y z
    let D := R (x * (y*z))
    have h₁ : R x * R y * R z = ((c x y * c (x*y) z : kˣ) : k) • D := by
      rw [hc, smul_mul_assoc, hc, smul_smul, Units.val_mul]
      rw [mul_assoc x]
    have h₂ : R x * R y * R z = ((c y z * c x (y*z) : kˣ) : k) • D := by
      rw [mul_assoc, hc y, mul_smul_comm, hc, smul_smul, Units.val_mul]
    exact Units.ext ((pcScan i _ _ (hD _) _ h₁).symm.trans (pcScan i _ _ (hD _) _ h₂))

end PL
end

section
namespace PL

variable {G k X : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [NormedField k]
    {n : ℕ}

/-- Local constancy of the correcting scalar gives a finite determinant image. -/
theorem pcDetTorsion (r : G →* PCMat k n) (B : G → kˣ) (hB : IsLocallyConstant B)
    (hdet : ∀ g, (r g).det = (B g : k) ^ n) :
    ∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1 := by
  let φ : G →* kˣ := (Matrix.detMonoidHom.comp r).toHomUnits
  have hφ : Set.Finite (Set.range φ) := by
    refine (hB.range_finite.image (fun t : kˣ => t ^ n)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨B g, ⟨g, rfl⟩, Units.ext (hdet g).symm⟩
  have : Finite φ.range := hφ.to_subtype
  refine ⟨Nat.card φ.range, Nat.card_pos, fun g => ?_⟩
  exact congrArg (fun z : φ.range => ((z : kˣ) : k))
    (pow_card_eq_one' (x := φ.rangeRestrict g))

/-- In a sufficiently small open subgroup a scalar matrix with the given
determinant bound must be the identity. -/
theorem pcFiniteRamification [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G]
    (hn : 0 < n) (I : X → Subgroup G) (S : Finset X)
    (hfin : ∀ H : Subgroup G, IsOpen (H : Set G) → Set.Finite {v | ¬ I v ≤ H})
    (r : G →* PCMat k n) (hr : Continuous r)
    (hd : ∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1)
    (hS : ∀ v ∉ S, ∀ g ∈ I v, pcSame (r g) 1) :
    Set.Finite {v : X | ∃ g ∈ I v, r g ≠ 1} := by
  classical
  obtain ⟨m, hm, hdet⟩ := hd
  let T := (fun z : k => z • (1 : PCMat k n)) ''
    (Polynomial.nthRootsFinset (n*m) (1 : k) : Set k)
  have ht : T.Finite := (Finset.finite_toSet _).image _
  have hmem (g : G) (h : pcSame (r g) 1) : r g ∈ T := by
    obtain ⟨z, hz⟩ := h
    refine ⟨(z : k), (Polynomial.mem_nthRootsFinset (Nat.mul_pos hn hm) 1).mpr ?_, hz.symm⟩
    have h' := hdet g
    rw [hz, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h'
    rw [pow_mul]
    exact h'
  have ho : IsOpen (r ⁻¹' (T \ {1})ᶜ) := ht.sdiff.isClosed.isOpen_compl.preimage hr
  have h1 : 1 ∈ r ⁻¹' (T \ {1})ᶜ := fun h => h.2 (map_one r)
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  refine (S.finite_toSet.union (hfin H.toSubgroup H.isOpen)).subset ?_
  rintro v ⟨g, hg, hne⟩
  by_cases hv : v ∈ S
  · exact Or.inl hv
  · exact Or.inr fun h => hH (h hg) ⟨hmem g (hS v hv g hg), hne⟩

end PL
end

section
namespace PL

variable {G k X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {l n : ℕ} [Fact l.Prime]
    [NormedField k] [NormedAlgebra (Padic l) k] [Algebra.IsAlgebraic (Padic l) k] [IsAlgClosed k]

/-- Correct projective representatives by a locally constant cochain. -/
theorem lift_existence (hn : 2 ≤ n) (I : X → Subgroup G) (S : Finset X) (a : G → PCMat k n)
    (hfin : ∀ H : Subgroup G, IsOpen (H : Set G) → Set.Finite {v | ¬ I v ≤ H})
    (ha : pcCoeff l a) (hu : ∀ g, IsUnit (a g))
    (hp : ∀ g h, pcSame (a (g*h)) (a g * a h))
    (hS : ∀ v ∉ S, ∀ g ∈ I v, pcSame (a g) 1)
    (htate : ∀ c : G → G → kˣ, IsLocallyConstant (Function.uncurry c) →
      (∀ x y z, c x y * c (x*y) z = c y z * c x (y*z)) →
      (∀ x y, c x y ^ n = 1) →
      ∃ B : G → kˣ, IsLocallyConstant B ∧ ∀ x y, B (x*y) = B x * B y * c x y) :
    ∃ r : G →* PCMat k n, pcCoeff l (fun g => r g) ∧ (∀ g, pcSame (r g) (a g)) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ g, (r g).det ^ m = 1) ∧
      Set.Finite {v : X | ∃ g ∈ I v, r g ≠ 1} := by
  have hn' : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  obtain ⟨R, hR, hRa, hD⟩ := pcNormalize hn' a ha hu
  have hRp (g h : G) : pcSame (R (g*h)) (R g * R h) :=
    (hRa _).trans ((hp g h).trans ((hRa g).mul (hRa h)).symm)
  obtain ⟨c, hlc, hcc, hμ, hc⟩ := pcCocycle hn' R (continuous_matrix hR.1) hD hRp
  obtain ⟨B, hB, hBc⟩ := htate c hlc hcc hμ
  let b (x : G) := (B x : k) • R x
  have hmul (x y : G) : b (x*y) = b x * b y := by
    dsimp only [b]
    rw [hBc, smul_mul_assoc, mul_smul_comm, hc, smul_smul, smul_smul,
      Units.val_mul, Units.val_mul, mul_assoc]
  have hdet (g : G) : (b g).det = (B g : k) ^ n := by
    dsimp only [b]
    rw [Matrix.det_smul, Fintype.card_fin, hD, mul_one]
  have h1 : b 1 = 1 := by
    have hu1 : IsUnit (b 1) :=
      (b 1).isUnit_iff_isUnit_det.mpr (by rw [hdet]; exact (B 1).isUnit.pow n)
    apply hu1.mul_right_inj.mp
    rw [← hmul, one_mul, mul_one]
  let r : G →* PCMat k n := ⟨⟨b, h1⟩, hmul⟩
  have hr : pcCoeff l (fun g => r g) := hR.lc_smul B hB
  have hra (g : G) : pcSame (r g) (a g) := pcSame.trans ⟨B g, rfl⟩ (hRa g)
  have ht := pcDetTorsion r B hB hdet
  exact ⟨r, hr, hra, ht, pcFiniteRamification hn' I S hfin r (continuous_matrix hr.1) ht
    (fun v hv g hg => (hra g).trans (hS v hv g hg))⟩

end PL
end

section
noncomputable section
namespace PL

variable {G k : Type} [Field k] {n : ℕ}
  {U V : Submodule k (Fin n → k)}

def scalePiece (h : IsCompl U V) (t : k) : Matrix (Fin n) (Fin n) k :=
  LinearMap.toMatrix' (t • U.projection V h + V.projection U h.symm)

theorem scalePiece_left (h : IsCompl U V) (t : k) {x : Fin n → k} (hx : x ∈ U) :
    (scalePiece h t).mulVec x = t • x := by
  rw [scalePiece, LinearMap.toMatrix'_mulVec, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.projection_apply_of_mem_left h hx,
    Submodule.projection_apply_of_mem_right h.symm hx, add_zero]

theorem scalePiece_right (h : IsCompl U V) (t : k) {x : Fin n → k} (hx : x ∈ V) :
    (scalePiece h t).mulVec x = x := by
  rw [scalePiece, LinearMap.toMatrix'_mulVec, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.projection_apply_of_mem_right h hx,
    Submodule.projection_apply_of_mem_left h.symm hx, smul_zero, zero_add]

theorem piece_ext (h : IsCompl U V) {A B : Matrix (Fin n) (Fin n) k}
    (hu : ∀ u ∈ U, A.mulVec u = B.mulVec u)
    (hv : ∀ v ∈ V, A.mulVec v = B.mulVec v) : A = B := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  have hx : x ∈ U ⊔ V := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu', v, hv', rfl⟩ := Submodule.mem_sup.mp hx
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hu _ hu', hv _ hv']

theorem scalePiece_mul (h : IsCompl U V) {s t : k} (hst : s * t = 1) :
    scalePiece h s * scalePiece h t = 1 := by
  apply piece_ext h
  · intro u hu
    rw [← Matrix.mulVec_mulVec, scalePiece_left h t hu, Matrix.mulVec_smul,
      scalePiece_left h s hu, smul_smul, mul_comm t, hst, one_smul, Matrix.one_mulVec]
  · intro v hv
    rw [← Matrix.mulVec_mulVec, scalePiece_right h t hv, scalePiece_right h s hv,
      Matrix.one_mulVec]

theorem scalePiece_unit (h : IsCompl U V) {t : k} (ht : t ≠ 0) :
    IsUnit (scalePiece h t) :=
  isUnit_iff_exists.mpr ⟨scalePiece h t⁻¹, scalePiece_mul h (mul_inv_cancel₀ ht),
    scalePiece_mul h (inv_mul_cancel₀ ht)⟩

theorem scalePiece_comm (h : IsCompl U V) (t : k) {A : Matrix (Fin n) (Fin n) k}
    (hu : ∀ u ∈ U, A.mulVec u ∈ U) (hv : ∀ v ∈ V, A.mulVec v ∈ V) :
    scalePiece h t * A = A * scalePiece h t := by
  apply piece_ext h
  · intro u hu'
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      scalePiece_left h t (hu u hu'), scalePiece_left h t hu', Matrix.mulVec_smul]
  · intro v hv'
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      scalePiece_right h t (hv v hv'), scalePiece_right h t hv']

theorem scalePiece_distinct (h : IsCompl U V) (hu : U ≠ ⊥) (hv : V ≠ ⊥)
    {s t c d : k} (hc : c ≠ 0) (he : c • scalePiece h s = d • scalePiece h t) : s = t := by
  obtain ⟨u, hu', hu₀⟩ := U.ne_bot_iff.mp hu
  obtain ⟨v, hv', hv₀⟩ := V.ne_bot_iff.mp hv
  have e := Matrix.ext_iff_mulVec.mp he v
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, scalePiece_right h s hv',
    scalePiece_right h t hv'] at e
  have hcd : c = d := smul_left_injective k hv₀ e
  have e' := Matrix.ext_iff_mulVec.mp he u
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, scalePiece_left h s hu',
    scalePiece_left h t hu', smul_smul, smul_smul, ← hcd] at e'
  exact mul_left_cancel₀ hc (smul_left_injective k hu₀ e')

theorem irreducible [Infinite k] (a : G → Matrix (Fin n) (Fin n) k)
    (hs : ∀ U : Submodule k (Fin n → k),
      (∀ (g : G) (v : Fin n → k), v ∈ U → (a g).mulVec v ∈ U) →
      ∃ V : Submodule k (Fin n → k),
        (∀ (g : G) (v : Fin n → k), v ∈ V → (a g).mulVec v ∈ V) ∧ IsCompl U V)
    (hf : Set.Finite {T : Matrix (Fin n) (Fin n) k | IsUnit T ∧ (∃ i j, T i j = 1) ∧
      ∀ g, ∃ z : kˣ, T * a g = (z : k) • (a g * T)}) :
    ∀ U : Submodule k (Fin n → k),
      (∀ (g : G) (v : Fin n → k), v ∈ U → (a g).mulVec v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  classical
  intro U hu
  by_cases hu₀ : U = ⊥
  · exact Or.inl hu₀
  right
  obtain ⟨V, hv, h⟩ := hs U hu
  by_cases hv₀ : V = ⊥
  · simpa [hv₀] using h.sup_eq_top
  exfalso
  have hentry (t : k) : ∃ i j, scalePiece h t i j ≠ 0 := by
    by_contra! e
    have hzero : scalePiece h t = 0 := Matrix.ext e
    obtain ⟨v, hv', hvne⟩ := V.ne_bot_iff.mp hv₀
    have hvv := scalePiece_right h t hv'
    rw [hzero, Matrix.zero_mulVec] at hvv
    exact hvne hvv.symm
  choose i j hij using hentry
  let c (t : k) := (scalePiece h t (i t) (j t))⁻¹
  have hc (t : k) : c t ≠ 0 := inv_ne_zero (hij t)
  let f (t : k) := c t • scalePiece h t
  apply (Set.finite_singleton (0 : k)).infinite_compl
  refine hf.of_injOn (f := f) ?_ ?_
  · intro t ht
    have ht' : t ≠ 0 := ht
    refine ⟨?_, ⟨i t, j t, ?_⟩, fun g => ⟨1, ?_⟩⟩
    · exact IsUnit.smul (Units.mk0 (c t) (hc t)) (scalePiece_unit h ht')
    · change (c t • scalePiece h t) (i t) (j t) = 1
      rw [Matrix.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ (hij t)
    · dsimp [f]
      rw [one_smul, Matrix.smul_mul, Matrix.mul_smul, scalePiece_comm h t (hu g) (hv g)]
  · intro s _ t _ he
    exact scalePiece_distinct h hu₀ hv₀ (hc s) he

end PL
end
end

section
noncomputable section
namespace PL

variable {G k X : Type} [Group G] [NormedField k] {n : ℕ}

namespace Tw

abbrev M (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k

def same (a b : M k n) : Prop := ∃ z : kˣ, a = (z : k) • b

def lift [TopologicalSpace G] (a : G → M k n) (r : G →* M k n) : Prop :=
  (∀ i j, Continuous (fun g => r g i j)) ∧ ∀ g, same (r g) (a g)

def twists (r : G →* M k n) : Set (G →* kˣ) :=
  {z | ∃ T : M k n, IsUnit T ∧ ∀ g, T * r g = (z g : k) • (r g * T)}

def away (D : X → Subgroup G) (S : Finset X) (r : G →* M k n) : Set (G →* kˣ) :=
  {z ∈ twists r | ∀ v ∈ S, ∀ g ∈ D v, z g = 1}

theorem same_rel {a b : M k n} (h : same a b) (T : M k n) (z : k) :
    T * a = z • (a * T) ↔ T * b = z • (b * T) := by
  obtain ⟨c,rfl⟩ := h
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm z (c : k)]
  exact (smul_right_injective (M k n) c.ne_zero).eq_iff

theorem twists_eq {a : G → M k n} {r r' : G →* M k n}
    (hr : ∀ g, same (r g) (a g)) (hr' : ∀ g, same (r' g) (a g)) :
    twists r = twists r' := by
  ext z
  apply exists_congr
  intro T
  exact and_congr_right fun _ => forall_congr' fun g =>
    (same_rel (hr g) T (z g)).trans (same_rel (hr' g) T (z g)).symm

theorem nonzero_entry [NeZero n] {T : M k n} (hT : IsUnit T) :
    ∃ i j, T i j ≠ 0 := by
  by_contra! h
  apply hT.ne_zero
  ext i j
  exact h i j

theorem twists_finite [NeZero n] (a : G → M k n)
    (hfin : Set.Finite {T : M k n | IsUnit T ∧ (∃ i j, T i j = 1) ∧
      ∀ g, same (T * a g) (a g * T)})
    (r : G →* M k n) (hr : ∀ g, same (r g) (a g)) : (twists r).Finite := by
  let fiber (T : M k n) : Set (G →* kˣ) := {z | ∀ g, T * r g = (z g : k) • (r g * T)}
  have hf (T : M k n) (hT : IsUnit T) : (fiber T).Finite := by
    apply Set.Subsingleton.finite
    intro z hz w hw
    apply MonoidHom.ext
    intro g
    apply Units.ext
    exact smul_left_injective k (((Group.isUnit g).map r).mul hT).ne_zero
      ((hz g).symm.trans (hw g))
  apply (hfin.biUnion (t := fiber) fun T hT => hf T hT.1).subset
  rintro z ⟨T,hT,hz⟩
  obtain ⟨i,j,hij⟩ := nonzero_entry hT
  let U : M k n := (T i j)⁻¹ • T
  have hu : IsUnit U := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero hij)).pow _).mul
      (T.isUnit_iff_isUnit_det.mp hT)
  have he (g : G) : U * r g = (z g : k) • (r g * U) := by
    dsimp only [U]
    rw [Matrix.smul_mul, Matrix.mul_smul, hz, smul_comm]
  refine Set.mem_iUnion₂.mpr ⟨U, ⟨hu, ⟨i,j,?_⟩, fun g =>
    ⟨z g, (same_rel (hr g) U (z g)).mp (he g)⟩⟩, he⟩
  exact inv_mul_cancel₀ hij

theorem twist_order (r : G →* M k n) {T : M k n} (hT : IsUnit T)
    (z : G →* kˣ) (hz : ∀ g, T * r g = (z g : k) • (r g * T)) (g : G) :
    z g ^ n = 1 := by
  have hd := congrArg Matrix.det (hz g)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    mul_comm T.det] at hd
  have hnz : (r g).det * T.det ≠ 0 :=
    (((r g).isUnit_iff_isUnit_det.mp ((Group.isUnit g).map r)).mul
      (T.isUnit_iff_isUnit_det.mp hT)).ne_zero
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact mul_right_cancel₀ hnz (hd.symm.trans (one_mul _).symm)

theorem twist_unramified [NeZero n] (a : G → M k n) (r : G →* M k n)
    (hr : ∀ g, same (r g) (a g)) {T : M k n} (hT : IsUnit T)
    (z : G →* kˣ) (hz : ∀ g, T * r g = (z g : k) • (r g * T)) (g : G)
    (hg : same (a g) 1) : z g = 1 := by
  have he := (same_rel hg T (z g)).mp ((same_rel (hr g) T (z g)).mp (hz g))
  rw [Matrix.mul_one, Matrix.one_mul] at he
  apply Units.ext
  exact smul_left_injective k hT.ne_zero (he.symm.trans (one_smul k T).symm)

variable [TopologicalSpace G]

theorem twist_continuous [NeZero n] (r : G →* M k n)
    (hr : ∀ i j, Continuous (fun g => r g i j)) {T : M k n} (hT : IsUnit T)
    (z : G →* kˣ) (hz : ∀ g, T * r g = (z g : k) • (r g * T)) :
    Continuous (fun g => (z g : k)) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  obtain ⟨i,j,hij⟩ := nonzero_entry (((Group.isUnit g).map r).mul hT)
  have h₁ : Continuous (fun y => (T * r y) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun l _ => continuous_const.mul (hr l j)
  have h₂ : Continuous (fun y => (r y * T) i j) := by
    simp only [Matrix.mul_apply]
    exact continuous_finsetSum _ fun l _ => (hr i l).mul continuous_const
  apply (h₁.continuousAt.div h₂.continuousAt hij).congr_of_eventuallyEq
  apply (h₂.continuousAt.eventually_ne hij).mono
  intro y hy
  change (z y : k) = (T * r y) i j / (r y * T) i j
  rw [hz, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hy]

end Tw

theorem self_twists [TopologicalSpace G] (hn : 2 ≤ n) (I D : X → Subgroup G)
    (S : Finset X) (a : G → Tw.M k n)
    (hur : ∀ v : X, v ∉ S → ∀ g ∈ I v, Tw.same (a g) 1)
    (hfin : Set.Finite {T : Tw.M k n | IsUnit T ∧ (∃ i j, T i j = 1) ∧
      ∀ g, Tw.same (T * a g) (a g * T)})
    (r : G →* Tw.M k n) (hr : Tw.lift a r) :
    (Tw.twists r).Finite ∧ (Tw.away D S r).Finite ∧
    (∀ z ∈ Tw.twists r, Continuous (fun g => (z g : k)) ∧
      (∀ g, z g ^ n = 1) ∧ ∀ v : X, v ∉ S → ∀ g ∈ I v, z g = 1) ∧
    ∀ r', Tw.lift a r' → Tw.twists r = Tw.twists r' ∧ Tw.away D S r = Tw.away D S r' := by
  have : NeZero n := ⟨by omega⟩
  have hf := Tw.twists_finite a hfin r hr.2
  refine ⟨hf, hf.subset (fun _ h => h.1), ?_, ?_⟩
  · rintro z ⟨T,hT,hz⟩
    exact ⟨Tw.twist_continuous r hr.1 hT z hz, Tw.twist_order r hT z hz,
      fun v hv g hg => Tw.twist_unramified a r hr.2 hT z hz g (hur v hv g hg)⟩
  · intro r' hr'
    have h := Tw.twists_eq hr.2 hr'.2
    exact ⟨h, by unfold Tw.away; rw [h]⟩

end PL
end
end
