import Mathlib
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Arithmetic
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Bounds
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Density
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Orbits
import Conjectures.GeneralizedRamanujan.CuspidalCenterNormalization.Reduction

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan
noncomputable section

variable {F : Type} [Field F] (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}

def evalAdr (p : C3.Reg n F) (a : AdeleGL F n) : Adeles F :=
  MvPolynomial.eval₂ (globalDiagonal k) (fun i =>
    if i.1 then a.val i.2.1 i.2.2 else (a⁻¹).val i.2.1 i.2.2) p

theorem evalAdr_cont (p : C3.Reg n F) : Continuous (evalAdr k p) := by
  have he : Continuous (fun (a : AdeleGL F n) (i : C3.MatrixSlot n) =>
      if i.1 then a.val i.2.1 i.2.2 else (a⁻¹).val i.2.1 i.2.2) := by
    apply continuous_pi
    rintro ⟨b,i,j⟩
    cases b
    · exact Units.continuous_coe_inv.matrix_elem i j
    · exact Units.continuous_val.matrix_elem i j
  apply ((MvPolynomial.continuous_eval (MvPolynomial.map (globalDiagonal k) p)).comp he).congr
  intro a
  exact MvPolynomial.eval_map _ _ _

theorem evalAdr_diag (p : C3.Reg n F) (a : C3.MatGroup n F) :
    evalAdr k p (Matrix.GeneralLinearGroup.map (globalDiagonal k) a) =
      globalDiagonal k (MvPolynomial.eval (C3.entriesInv a) p) := by
  rw [evalAdr, MvPolynomial.eval₂_comp]
  apply congrArg (fun f => MvPolynomial.eval₂ (globalDiagonal k) f p)
  funext i
  rw [← map_inv]
  unfold C3.entriesInv
  rw [Function.comp_apply]
  split <;> rfl

theorem evalAdr_at (p : C3.Reg n F) (a : AdeleGL F n) (v : Place F) :
    evalAdr k p a v =
      MvPolynomial.eval₂ (embedLocal v) (C3.entriesInv
        (Matrix.GeneralLinearGroup.map
          (RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v) a)) p := by
  let ev : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  have hc : ev.comp (globalDiagonal k) = embedLocal v := by
    apply RingHom.ext
    intro r
    rfl
  change ev (evalAdr k p a) = _
  rw [evalAdr, MvPolynomial.eval₂_comp_left, hc]
  apply congrArg (fun f => MvPolynomial.eval₂ (embedLocal v) f p)
  funext i
  unfold C3.entriesInv
  rw [Function.comp_apply, ← map_inv]
  split <;> rfl

theorem evalAdr_family_cont {m : ℕ} (P : Fin m → C3.Reg n F) :
    Continuous (fun a : AdeleGL F n => fun i => evalAdr k (P i) a) :=
  continuous_pi fun i => evalAdr_cont k (P i)

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Polynomial semi-invariance on all extension fields implies adelic
semi-invariance. On rational matrices one place detects equality. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem adr_semi (χ : C3.RationalCharacter H) (p : C3.Reg n F)
    (h : ∀ (K : Type) [Field K] [Algebra F K] (z : H.points K) (a : C3.MatGroup n K),
      MvPolynomial.eval₂ (algebraMap F K) (C3.entriesInv (z.val * a)) p =
        (χ.χ K z).val * MvPolynomial.eval₂ (algebraMap F K) (C3.entriesInv a) p)
    (z : H.adelic) (a : AdeleGL F n) :
    evalAdr k p (adeleGL H z * a) = (charIdele H k χ z).val * evalAdr k p a := by
  apply RestrictedProduct.ext
  intro v
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  let ev : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  have hv := congrArg (fun u : (LocalField v)ˣ => u.val) (charIdele_component H k χ z v)
  change (charIdele H k χ z).val v = (χ.component v (z v)).val at hv
  change evalAdr k p (adeleGL H z * a) v = (charIdele H k χ z).val v * evalAdr k p a v
  rw [evalAdr_at, map_mul, adeleGL_eval, hv, evalAdr_at]
  exact h (LocalField v) (z v) (GeneralLinearGroup.map ev a)

theorem adr_rat {m : ℕ} (p : Fin m → C3.Reg n F) :
    ∀ a ∈ (GeneralLinearGroup.map (n := Fin n) (globalDiagonal k (F := F))).range,
      ∀ i, ∃ t : F, globalDiagonal k t = evalAdr k (p i) a := by
  rintro _ ⟨a, rfl⟩ i
  exact ⟨_, (evalAdr_diag k (p i) a).symm⟩

theorem adr_sep (v₀ : Place F) {m : ℕ} (p : Fin m → C3.Reg n F)
    (h : ∀ a b : C3.MatGroup n F, ∀ u v : F, u ≠ 0 → v ≠ 0 →
      (∀ i, u * MvPolynomial.eval (C3.entriesInv a) (p i) =
        v * MvPolynomial.eval (C3.entriesInv b) (p i)) → a * b⁻¹ ∈ H.points F) :
    ∀ a ∈ (GeneralLinearGroup.map (n := Fin n) (globalDiagonal k (F := F))).range,
      ∀ b ∈ (GeneralLinearGroup.map (n := Fin n) (globalDiagonal k (F := F))).range,
      ∀ u v : F, u ≠ 0 → v ≠ 0 →
        (∀ i, globalDiagonal k u * evalAdr k (p i) a =
          globalDiagonal k v * evalAdr k (p i) b) → a * b⁻¹ ∈ (adeleGL H).range := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ u v hu hv he
  have hinj : Function.Injective (globalDiagonal k (F := F)) := by
    intro r s hrs
    exact (embedLocal v₀).injective (congrArg (fun x : Adeles F => x v₀) hrs)
  have hab : a * b⁻¹ ∈ H.points F := by
    apply h a b u v hu hv
    intro i
    apply hinj
    rw [map_mul, map_mul, ← evalAdr_diag, ← evalAdr_diag]
    exact he i
  rw [← map_inv, ← map_mul]
  exact ⟨H.diagonal k ⟨a * b⁻¹, hab⟩, adeleGL_diag H k _⟩

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A fixed finite family of rational operators expands a short vector to
a bounded basis when it generates the representation from any nonzero vector. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem matrix_vector_eval (g : H.adelic) (x : Fin n → F) (v : Place F) (j : Fin n) :
    (adeleGL H g).val.mulVec (adelicVector k n x) j v =
      (g v).val.val.mulVec (fun i => embedLocal v (x i)) j := by
  let r : Adeles F →+* LocalField v :=
    RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v
  change r ((adeleGL H g).val.mulVec (adelicVector k n x) j) = _
  rw [RingHom.map_mulVec]
  rfl

theorem rational_matrix_vector (a : C3.MatGroup n F) (x : Fin n → F) :
    adelicVector k n (a.val.mulVec x) =
      (GeneralLinearGroup.map (globalDiagonal k) a).val.mulVec (adelicVector k n x) := by
  funext i
  change globalDiagonal k (a.val.mulVec x i) = _
  rw [RingHom.map_mulVec]
  rfl

def CyclicTests {ι : Type} (b : ι → H.points F) : Prop :=
  ∀ x : Fin n → F, x ≠ 0 →
    Submodule.span F (Set.range fun i => (b i).val.val.mulVec x) = ⊤

theorem central_bases (hn : 0 < n) (v₀ : Place F) {ι : Type} [Finite ι]
    (b : ι → H.points F) (hb : CyclicTests H b) :
    ∃ K : Set (Fin n → Adeles F), IsCompact K ∧
      ∀ (o : C3.NormalizedOrders F) (g : H.adelic), g ∈ Subgroup.center H.adelic →
      (∀ χ : C3.RationalCharacter H, χ.p.totalDegree ≤ n → C3.characterDegree k o χ g = 0) →
      ∃ basis : Module.Basis (Fin (Module.finrank F (Fin n → F))) F (Fin n → F),
        ∀ i, (adeleGL H g).val.mulVec (adelicVector k n (basis i)) ∈ K := by
  let B : ι → Module.End F (Fin n → F) := fun i => Matrix.mulVecLin (b i).val.val
  let U := fun i => (adeleGL H (H.diagonal k (b i))).val.mulVec
  have hU : ∀ i, Continuous (U i) := fun i =>
    (continuous_const (y := (adeleGL H (H.diagonal k (b i))).val)).matrix_mulVec continuous_id
  obtain ⟨K,hK,h⟩ := degree_zero_basis k hn v₀ H B U hU hb
  refine ⟨K,hK,fun o g hg hz => h o g hz
    (fun x => (adeleGL H g).val.mulVec (adelicVector k n x)) ?_ (matrix_vector_eval H k g)⟩
  intro i x
  change (adeleGL H g).val.mulVec (adelicVector k n ((b i).val.val.mulVec x)) = _
  rw [rational_matrix_vector,← adeleGL_diag]
  unfold U
  rw [mulVec_mulVec,mulVec_mulVec,← Units.val_mul,← Units.val_mul,← map_mul,← map_mul]
  rw [Subgroup.mem_center_iff.mp hg (H.diagonal k (b i))]
end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   First select a finite family of rational matrices spanning the same
   linear space. This selection is independent of the vector to be tested. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

theorem finite_orbit_tests :
    ∃ (m : ℕ) (b : Fin m → H.points F), ∀ x : Fin n → F,
      Submodule.span F (Set.range fun i => (b i).val.val.mulVec x) =
      Submodule.span F (Set.range fun g : H.points F => g.val.val.mulVec x) := by
  classical
  let M := fun g : H.points F => g.val.val
  obtain ⟨ι,a,_,hs,hi⟩ := exists_linearIndependent' F M
  have : Finite ι := hi.finite
  let _ : Fintype ι := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let b := fun j => a (e.symm j)
  refine ⟨Fintype.card ι,b,fun x => le_antisymm ?_ ?_⟩
  · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    have hm : M g ∈ Submodule.span F (Set.range (M ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span (Set.mem_range_self g)
    change (M g).mulVec x ∈ _
    generalize M g = A at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      apply Submodule.subset_span
      exact ⟨e i,by simp [b,M]⟩
    | zero => rw [zero_mulVec]; exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [add_mulVec]
      exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      rw [smul_mulVec]
      exact Submodule.smul_mem _ c hu

theorem orbit_stable (x : Fin n → F) (g : H.points F) :
    let W := Submodule.span F (Set.range fun a : H.points F => a.val.val.mulVec x)
    ∀ y ∈ W, g.val.val.mulVec y ∈ W := by
  intro W y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    apply Submodule.subset_span
    exact ⟨g*a,(mulVec_mulVec x g.val.val a.val.val).symm⟩
  | zero => rw [mulVec_zero]; exact W.zero_mem
  | add u v _ _ hu hv =>
    rw [mulVec_add]
    exact W.add_mem hu hv
  | smul c u _ hu =>
    rw [mulVec_smul]
    exact W.smul_mem c hu

theorem irred_tests_fin
    (hi : ∀ W : Submodule F (Fin n → F),
      (∀ g : H.points F, ∀ x ∈ W, g.val.val.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (m : ℕ) (b : Fin m → H.points F), CyclicTests H b := by
  obtain ⟨m,b,hb⟩ := finite_orbit_tests H
  refine ⟨m,b,fun x hx => ?_⟩
  rw [hb]
  refine (hi _ (orbit_stable H x)).resolve_left ?_
  intro he
  have hm : x ∈ Submodule.span F (Set.range fun g : H.points F => g.val.val.mulVec x) :=
    Submodule.subset_span ⟨1,one_mulVec x⟩
  rw [he, Submodule.mem_bot] at hm
  exact hx hm

theorem irred_tests
    (hi : ∀ W : Submodule F (Fin n → F),
      (∀ g : H.points F, ∀ x ∈ W, g.val.val.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ (ι : Type) (_ : Finite ι) (b : ι → H.points F), CyclicTests H b := by
  obtain ⟨m,b,hb⟩ := irred_tests_fin H hi
  exact ⟨Fin m,inferInstance,b,hb⟩

end GRNormalization
end

section
namespace NatCyclicCoverGR
private theorem reverseInverse {G : Type} [Group G] (x y : G) :
    (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev x y
end NatCyclicCoverGR
open NatCyclicCoverGR

/- SPDX-License-Identifier: Apache-2.0
Use bounded columns for the inverse of the central element. The basis
matrix multiplies on the right, hence the rational factor is on the
left after inverting. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem cyclic_ambient_cover (hn : 0 < n) (v₀ : Place F) {ι : Type} [Finite ι]
    (b : ι → H.points F) (hb : CyclicTests H b) :
    ∃ K : Set (AdeleGL F n), IsCompact K ∧
      ∀ (o : C3.NormalizedOrders F) (z : H.adelic), z ∈ Subgroup.center H.adelic →
      (∀ χ : C3.RationalCharacter H, χ.p.totalDegree ≤ n → C3.characterDegree k o χ z = 0) →
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (globalDiagonal k (F := F))).range,
      ∃ y ∈ K, adeleGL H z = a * y := by
  obtain ⟨B,hB,bs⟩ := central_bases H k hn v₀ b hb
  obtain ⟨C,hC,mat⟩ := basis_matrix k B hB
  obtain ⟨D,hD,inv⟩ := inverse_of_degree_zero k v₀ C hC
  obtain ⟨K,hK,hmem⟩ := compact_matrix_units D C hD hC
  refine ⟨K,hK,fun o z hz zero => ?_⟩
  have zi (χ : C3.RationalCharacter H) (hχ : χ.p.totalDegree ≤ n) :
      C3.characterDegree k o χ z⁻¹ = 0 := by
    have ha := degree_mul H k o χ z z⁻¹
    have h1 := degree_mul H k o χ 1 1
    rw [one_mul] at h1
    rw [mul_inv_cancel,zero χ hχ] at ha
    omega
  obtain ⟨w,hw⟩ := bs o z⁻¹ ((Subgroup.center H.adelic).inv_mem hz) zi
  obtain ⟨a,ha⟩ := mat _ w hw
  let u := GeneralLinearGroup.map (globalDiagonal k) a
  let g := adeleGL H z⁻¹ * u
  have hdeg : matrixDegree k o g = 0 := by
    unfold g u
    rw [matrixDegree_mul,matrixDegree_diagonal,matrixDegree_adeleGL,
      zi _ (determinant_degree H),add_zero]
  refine ⟨u,⟨a,rfl⟩,g⁻¹,hmem _ (inv o g ha hdeg) ?_,?_⟩
  · rw [inv_inv]
    exact ha
  · unfold g
    rw [reverseInverse,mul_inv_cancel_left,map_inv,inv_inv]

variable (G : C3.QuasiSplitModel F n)

theorem cyclic_projective_cover (hn : 0 < n) (v₀ : Place F) {ι : Type} [Finite ι]
    (b : ι → G.group.points F) (hb : CyclicTests G.group b) {m : ℕ}
    (f : AdeleGL F n → Fin m → Adeles F) (cont : Continuous f)
    (rat : ∀ a : C3.MatGroup n F, ∀ i, ∃ t : F,
      globalDiagonal k t = f (GeneralLinearGroup.map (globalDiagonal k) a) i)
    (sep : ∀ a b : C3.MatGroup n F, ∀ u v : F, u ≠ 0 → v ≠ 0 →
      (∀ i, globalDiagonal k u * f (GeneralLinearGroup.map (globalDiagonal k) a) i =
        globalDiagonal k v * f (GeneralLinearGroup.map (globalDiagonal k) b) i) →
      a * b⁻¹ ∈ G.group.points F)
    (χ : C3.RationalCharacter G.group)
    (line : ∀ z a i, f (adeleGL G.group z * a) i = (charIdele G.group k χ z).val * f a i) :
    CoversCenter G k := by
  obtain ⟨o⟩ := orders F
  obtain ⟨K,hK,h⟩ := cyclic_ambient_cover G.group k hn v₀ b hb
  refine projective_cover G k _ (matrix_closed_embedding G.group k)
    _ (adeleGL_preimage G.group k v₀) f cont ?_ ?_ χ line o n K hK (h o)
  · rintro _ ⟨a,rfl⟩
    exact rat a
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ u v hu hv he
    refine ⟨G.group.diagonal k ⟨a*b⁻¹,sep a b u v hu hv he⟩,?_⟩
    rw [adeleGL_diag]
    exact (map_mul _ _ _).trans (by rw [map_inv])

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
A finite polynomial orbit map on GL_n separating rational left cosets.
The descent uses only the given geometric ideal of GroupModel. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

set_option maxHeartbeats 1600000 in
theorem projective_coordinates :
    ∃ (m : ℕ) (p : Fin m → C3.Reg n F) (χ : C3.RationalCharacter H),
    (∀ a b : C3.MatGroup n F, ∀ u v : F, u ≠ 0 → v ≠ 0 →
      (∀ i, u * MvPolynomial.eval (C3.entriesInv a) (p i) =
        v * MvPolynomial.eval (C3.entriesInv b) (p i)) → a * b⁻¹ ∈ H.points F) ∧
    ∀ i, ∀ (K : Type) [Field K] [Algebra F K] (z : H.points K) (a : C3.MatGroup n K),
      MvPolynomial.eval₂ (algebraMap F K) (C3.entriesInv (z.val * a)) (p i) =
        (χ.χ K z).val * MvPolynomial.eval₂ (algebraMap F K) (C3.entriesInv a) (p i) := by
  classical
  obtain ⟨s,inc,hs⟩ := finite_equations H
  obtain ⟨P,e,realize⟩ := realize_finite s
  obtain ⟨m,R,B,rb,rows,frame⟩ := row_frame (orbitRelations H P e)
  obtain ⟨χ,hχ⟩ := frame_character H P e R B rb rows frame
  let E := Fintype.equivFin (Fin m → P.I)
  refine ⟨_,fun i => plucker P R (E.symm i),χ,?_,fun i K _ _ z a =>
    plucker_action H P e R B rows frame χ hχ _ z a⟩
  intro a b u v hu hv he
  apply separate_orbit H P e s hs inc realize R B rb rows frame a b u v hu hv
  intro t
  have calc_eval (g : C3.MatGroup n F) :
      MvPolynomial.eval (C3.entriesInv g) (plucker P R t) =
        ((R * P.eval g).submatrix id t).det := by
    have e' : R.map (algebraMap F F) = R := by ext; rfl
    exact (plucker_eval P R t g).trans (by rw [e'])
  have h := he (E t)
  simp only [E.symm_apply_apply,calc_eval] at h
  exact h

variable (G : C3.QuasiSplitModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]

def AmbientBound : Prop :=
  ∃ (o : C3.NormalizedOrders F) (D : ℕ) (K : Set (AdeleGL F n)), IsCompact K ∧
    ∀ z ∈ Subgroup.center G.group.adelic,
      (∀ χ : C3.RationalCharacter G.group, χ.p.totalDegree ≤ D →
        C3.characterDegree k o χ z = 0) →
      ∃ a ∈ (GeneralLinearGroup.map (n := Fin n) (globalDiagonal k (F := F))).range,
      ∃ y ∈ K, adeleGL G.group z = a * y

theorem cover_of_ambient (ha : AmbientBound G k) : CoversCenter G k := by
  obtain ⟨o,D,K,hK,h⟩ := ha
  rcases isEmpty_or_nonempty (Place F) with h0 | hv
  · apply bounded_to_cover G k (o := o) (D := D)
    refine ⟨{1},isCompact_singleton,fun z _ _ => ⟨1,Subgroup.one_mem _,1,rfl,?_⟩⟩
    apply RestrictedProduct.ext
    intro w
    exact isEmptyElim w
  obtain ⟨v⟩ := hv
  obtain ⟨m,p,χ,sep,line⟩ := projective_coordinates G.group
  exact projective_cover G k _ (matrix_closed_embedding G.group k)
    _ (adeleGL_preimage G.group k v) (fun a i => evalAdr k (p i) a)
    (evalAdr_family_cont k p) (adr_rat k p) (adr_sep G.group k v p sep)
    χ (fun z a i => adr_semi G.group k χ (p i) (line i) z a) o D K hK h

theorem cover_of_irreducible
    (hi : ∀ W : Submodule F (Fin n → F),
      (∀ g : G.group.points F, ∀ x ∈ W, g.val.val.mulVec x ∈ W) → W = ⊥ ∨ W = ⊤) :
    CoversCenter G k := by
  obtain ⟨o⟩ := orders F
  rcases isEmpty_or_nonempty (Place F) with h0 | hv
  · apply bounded_to_cover G k (o := o) (D := n)
    refine ⟨{1},isCompact_singleton,fun z _ _ => ⟨1,Subgroup.one_mem _,1,rfl,?_⟩⟩
    apply RestrictedProduct.ext
    intro w
    exact isEmptyElim w
  by_cases hn : 0 < n
  · obtain ⟨m,b,hb⟩ := irred_tests_fin G.group hi
    obtain ⟨C,hC,h⟩ := cyclic_ambient_cover G.group k hn hv.some b hb
    exact cover_of_ambient G k ⟨o,n,C,hC,h o⟩
  · apply bounded_to_cover G k (o := o) (D := n)
    refine ⟨{1},isCompact_singleton,fun z _ _ => ⟨1,Subgroup.one_mem _,1,rfl,?_⟩⟩
    apply RestrictedProduct.ext
    intro w
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
end
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan.C3
variable {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem ambient_iff : AmbientBound G k ↔ CoversCenter G k := by
  refine ⟨cover_of_ambient G k,?_⟩
  rintro ⟨o,d,c,C,hC,h⟩
  let D := Finset.univ.sup (fun i => (c i).p.totalDegree)
  refine ⟨o,D,(adeleGL G.group) '' C,hC.image (continuous_adeleGL G.group),?_⟩
  intro z hz hdeg
  obtain ⟨_,⟨x,rfl⟩,b,hb,rfl⟩ := h z hz fun i =>
    hdeg _ (Finset.le_sup (f := fun j => (c j).p.totalDegree) (Finset.mem_univ i))
  exact ⟨_,⟨x.val,(adeleGL_diag G.group k x).symm⟩,_,⟨b,hb,rfl⟩,map_mul _ _ _⟩

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G.group.adelic →* Module.End ℂ V)

theorem normalization_of_ambient (h : AmbientBound G k) (hπ : GenericUnitaryCusp G k π) :
    ∃ η : G.group.adelic →* ℂˣ, CenterNormalization k π η :=
  normalization_of_cover G k π ((ambient_iff G k).mp h) hπ

theorem lattice_of_ambient (h : AmbientBound G k)
    (η : G.group.adelic →* ℂˣ) (hn : CenterNormalization k π η) :
    ∃ Λ : CenterLattice G.group k, Λ.subgroup ≤ (twistAction π η).ker ∧
      DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup) :=
  lattice_of_cover G k π ((ambient_iff G k).mp h) η hn
end GRNormalization
end

section
namespace NatCenterLocalGR
private theorem reverseInverse {G : Type} [Group G] (x y : G) :
    (x*y)⁻¹ = y⁻¹*x⁻¹ := mul_inv_rev x y
end NatCenterLocalGR
open NatCenterLocalGR

/- SPDX-License-Identifier: Apache-2.0
The local commutation hypothesis is established below by density.
No irreducibility of the chosen matrix realization is assumed. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Matrix
variable {F : Type} [Field F] {n : ℕ} (G : C3.QuasiSplitModel F n)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem cover_of_local (local_test : LocalLinear G.group) : CoversCenter G k := by
  obtain ⟨o⟩ := orders F
  rcases isEmpty_or_nonempty (Place F) with h0|hv
  · apply bounded_to_cover G k (o := o) (D := n)
    refine ⟨{1},isCompact_singleton,fun z _ _ => ⟨1,Subgroup.one_mem _,1,rfl,?_⟩⟩
    apply RestrictedProduct.ext
    intro w
    exact isEmptyElim w
  obtain ⟨v⟩ := hv
  have hpiece := bounded_piece k v (standardPiece G.group) le_rfl
    (commutes_of_local G.group k local_test)
  obtain ⟨C,hC,reduce⟩ := hpiece
  obtain ⟨D,hD,inv⟩ := inverse_of_degree_zero k v C hC
  obtain ⟨K,hK,mem⟩ := compact_matrix_units D C hD hC
  apply cover_of_ambient
  refine ⟨o,n,K,hK,fun z hz zero => ?_⟩
  have zi (χ : C3.RationalCharacter G.group) (hχ : χ.p.totalDegree ≤ n) :
      C3.characterDegree k o χ z⁻¹ = 0 := by
    have ha := degree_mul G.group k o χ z z⁻¹
    have h1 := degree_mul G.group k o χ 1 1
    rw [one_mul] at h1
    rw [mul_inv_cancel,zero χ hχ] at ha
    omega
  obtain ⟨a,ha⟩ := reduce o z⁻¹ ((Subgroup.center G.group.adelic).inv_mem hz) zi
  rw [standard_ad] at ha
  let u := GeneralLinearGroup.map (globalDiagonal k) a
  let g := adeleGL G.group z⁻¹ * u
  have hdeg : matrixDegree k o g = 0 := by
    unfold g u
    rw [matrixDegree_mul,matrixDegree_diagonal,matrixDegree_adeleGL,
      zi _ (determinant_degree G.group),add_zero]
  refine ⟨u,⟨a,rfl⟩,g⁻¹,mem _ (inv o g ha hdeg) ?_,?_⟩
  · rw [inv_inv]
    exact ha
  · unfold g
    rw [reverseInverse,mul_inv_cancel_left,map_inv,inv_inv]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G.group.adelic →* Module.End ℂ V)

theorem normalization_of_local (local_test : LocalLinear G.group)
    (hπ : C3.GenericUnitaryCusp G k π) :
    ∃ η : G.group.adelic →* ℂˣ, C3.CenterNormalization k π η :=
  normalization_of_cover G k π (cover_of_local G k local_test) hπ

theorem periods_of_local (local_test : LocalLinear G.group)
    (η : G.group.adelic →* ℂˣ) (hn : C3.CenterNormalization k π η) :
    ∃ Λ : C3.CenterLattice G.group k, Λ.subgroup ≤ (C3.twistAction π η).ker ∧
      DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup) :=
  lattice_of_cover G k π (cover_of_local G k local_test) η hn

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The coefficients and the point coordinates are tested by independent
linear functionals over the base field. This transfers a commutation
identity from a dense field of points to every extension field. -/
namespace GRNormalization
open Matrix MvPolynomial ResearchSupport.Defs.Ramanujan

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)

def ModelDense (K : Type) [Field K] [Algebra F K] : Prop :=
  ∀ q : C3.Reg n K, (∀ x : H.points K, MvPolynomial.eval (C3.entriesInv x.val) q = 0) →
    q ∈ Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)

private theorem lin_left {K : Type} [Field K] [Algebra F K] (ℓ : K →ₗ[F] F)
    (c : F) (x : K) : ℓ (algebraMap F K c * x) = c * ℓ x := by
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

private theorem lin_right {K : Type} [Field K] [Algebra F K] (ℓ : K →ₗ[F] F)
    (x : K) (c : F) : ℓ (x * algebraMap F K c) = ℓ x * c := by
  rw [mul_comm, lin_left, mul_comm]

private theorem contract_slot {K : Type} [Field K] [Algebra F K] (u : K →ₗ[F] F)
    (x : K) (i : C3.MatrixSlot n) :
    coefficientMap u (C x * X i) = C (u x) * X i := by
  simpa only [MvPolynomial.map_X] using coefficientMap_C_mul_map u x (X i)

theorem commute_of_dense {K L : Type} [Field K] [Field L] [Algebra F K] [Algebra F L]
    (h : ModelDense H K) (M : Sq n K) (hm : ∀ a : H.points K, Commute M a.val.val)
    (g : H.points L) (ℓ : L →ₗ[F] F) :
    Commute M ((g.val.val.map ℓ).map (algebraMap F K)) := by
  apply Matrix.ext
  intro i j
  let q : C3.Reg n K := (∑ t, C (M i t) * X (true, t, j)) -
    ∑ t, C (M t j) * X (true, i, t)
  have hq : q ∈ Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations) := by
    apply h
    intro x
    simp only [q, map_sub, map_sum, map_mul, eval_C, eval_X, sub_eq_zero]
    change (∑ t, M i t * x.val.val t j) = ∑ t, M t j * x.val.val i t
    have he := congrArg (fun m => m i j) (hm x).eq
    rw [Matrix.mul_apply, Matrix.mul_apply] at he
    exact he.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  let ev := MvPolynomial.eval₂Hom (algebraMap F L) (C3.entriesInv g.val)
  have hk : Ideal.span H.equations ≤ RingHom.ker ev :=
    Ideal.span_le.mpr fun p hp => (H.cut L _).mp g.property p hp
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro u
  have hu : ev (coefficientMap u q) = 0 := hk (coefficientMap_mem_span u hq)
  simp only [q, map_sub, map_sum, contract_slot, ev, map_mul, eval₂Hom_C, eval₂Hom_X',
    sub_eq_zero] at hu
  change (∑ t, algebraMap F L (u (M i t)) * g.val.val t j) =
    ∑ t, algebraMap F L (u (M t j)) * g.val.val i t at hu
  have he := congrArg ℓ hu
  simp only [map_sum, lin_left] at he
  simp only [map_sub, sub_eq_zero, Matrix.mul_apply, Matrix.map_apply, map_sum,
    lin_left, lin_right]
  exact he.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem local_from_dense (h : ∀ v : Place F,
    letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    ModelDense H (LocalField v)) : LocalLinear H := by
  intro v M hm g ℓ
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  exact commute_of_dense H (h v) M hm g ℓ

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The present hypotheses give a smooth integral geometric group.
Every completed field is nontrivially normed and complete, and the
identity supplies the point required for density. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan
variable {F : Type} [Field F] {n : ℕ}

theorem dense_model (H : C3.GroupModel F n) (hi : C3.ZIrreducible H.geom)
    (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K] :
    ModelDense H K := by
  let J := Ideal.span (MvPolynomial.map (algebraMap F K) '' H.equations)
  let A := C3.Reg n K ⧸ J
  obtain ⟨sm,prime⟩ := model_base_regular H hi K
  have sm' : Algebra.Smooth K A := sm
  have hp : J.IsPrime := prime
  have hd : IsDomain A := Ideal.Quotient.isDomain _
  let u := C3.entriesInv (1 : C3.MatGroup n K)
  have ker : J ≤ RingHom.ker (MvPolynomial.aeval u : C3.Reg n K →ₐ[K] K) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    change MvPolynomial.aeval u (MvPolynomial.map (algebraMap F K) p) = 0
    rw [MvPolynomial.aeval_eq_eval,MvPolynomial.eval_map]
    exact (H.cut K 1).mp (H.points K).one_mem p hp
  let x₀ : A →ₐ[K] K := Ideal.Quotient.liftₐ J (MvPolynomial.aeval u) (fun r h => ker h)
  intro p h
  apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
  apply smooth_domain_dense K A x₀
  intro x
  obtain ⟨g,hg⟩ := point_eval H K x
  exact (hg p).trans (h g)

theorem local_linear (G : C3.QuasiSplitModel F n) : LocalLinear G.group := by
  apply local_from_dense
  intro v
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  exact normed_local v (fun K _ => ∀ [Algebra F K], ModelDense G.group K)
    (fun K _ _ _ => dense_model G.group G.reductive.2.1 K)

theorem covered (G : C3.QuasiSplitModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] :
    CoversCenter G k := cover_of_local G k (local_linear G)
end GRNormalization
end
