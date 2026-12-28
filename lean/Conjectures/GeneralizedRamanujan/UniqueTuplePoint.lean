import Conjectures.GeneralizedRamanujan.GlobalLabelCharacter

/- EDGE volume II, Appendix A line 452. Maximal ideals on tuples before taking double invariants. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
def HasTuplePoints (G : Subgroup Aˣ) (n : ℕ) : Prop :=
  ∀ M : Ideal (regularTuples G n), M.IsMaximal → ∃ x, ∀ f ∈ M, f.val x = 0
end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial
variable [Module.Finite ℂ A]

def slotEntry (t : Fin n → G) (i : Fin n) (b : Bool) : A :=
  if b then (t i).val.val else ((t i).val⁻¹).val

omit [Module.Finite ℂ A] in
theorem regular_slotEntry (i : Fin n) (b : Bool) :
    RegularElement (fun t : Fin n → G => slotEntry t i b) := by
  intro l
  exact ⟨X (i,b,l),funext fun t => eval_X _⟩

theorem regular_finite_type (G : Subgroup Aˣ) (n : ℕ) : Algebra.FiniteType ℂ (regularTuples G n) := by
  classical
  let e := Module.finBasis ℂ A
  let v := fun (j : Fin n × Bool × Fin (Module.finrank ℂ A)) (t : Fin n → G) =>
    e.coord j.2.2 (slotEntry t j.1 j.2.1)
  let S := Algebra.adjoin ℂ (Set.range v)
  apply (Subalgebra.fg_iff_finiteType _).mp
  refine ⟨Finset.univ.image v,?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨j,rfl⟩
    exact regular_slotEntry j.1 j.2.1 _
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C z =>
    have he : tupleFunction G (n := n) (C z) = algebraMap ℂ _ z := funext fun _ => eval_C _
    rw [he]
    exact S.algebraMap_mem _
  | add a b ha hb =>
    have he : tupleFunction G (a+b) = tupleFunction G a + tupleFunction G b :=
      funext fun _ => map_add _ _ _
    rw [he]
    exact S.add_mem ha hb
  | mul_X p j hp =>
    have he : tupleFunction G (p * X j) = tupleFunction G p * tupleFunction G (X j) :=
      funext fun _ => map_mul _ _ _
    rw [he]
    apply S.mul_mem hp
    rcases j with ⟨i,b,l⟩
    have eq : tupleFunction G (X (i,b,l)) = ∑ k, l (e k) • v (i,b,k) := by
      funext t
      change eval _ (X _) = _
      rw [eval_X]
      change l (slotEntry t i b) = _
      conv_lhs => rw [← e.sum_repr (slotEntry t i b),map_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,map_smul,smul_eq_mul,v,Module.Basis.coord_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [eq]
    exact S.sum_mem fun k _ => S.smul_mem (Algebra.subset_adjoin (Set.mem_range_self (i,b,k))) _


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : regularTuples G n →ₐ[ℂ] ℂ)
    {x y : (Fin n → G) → A} (hx : RegularElement x) (hy : RegularElement y)
    [Module.Finite ℂ A]

def RegularElement.value (hx : RegularElement x) (χ : regularTuples G n →ₐ[ℂ] ℂ) : A :=
  let b := Module.finBasis ℂ A
  ∑ i, χ ⟨_,hx (b.coord i)⟩ • b i

theorem RegularElement.read (l : Module.Dual ℂ A) :
    l (hx.value χ) = χ ⟨_,hx l⟩ := by
  let b := Module.finBasis ℂ A
  have e : (⟨_,hx l⟩ : regularTuples G n) = ∑ i, l (b i) • (⟨_,hx (b.coord i)⟩ : regularTuples G n) := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) t).comp (regularTuples G n).val
    change l (x t) = ev _
    rw [map_sum]
    conv_lhs => rw [← b.sum_repr (x t),map_sum]
    simp only [
      map_smul,smul_eq_mul,Module.Basis.coord_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [e,map_sum]
  unfold value
  simp only [map_sum,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def fieldPoint (E : Type) [Field E] [Algebra ℂ E] [Module.Finite ℂ E] : E →ₐ[ℂ] ℂ :=
  IsAlgClosed.lift

theorem tuple_character_exists (M : Ideal (regularTuples G n)) (h : M.IsMaximal) :
    ∃ φ : regularTuples G n →ₐ[ℂ] ℂ, ∀ f ∈ M, φ f = 0 := by
  let _ := regular_finite_type G n
  let _ : Field (regularTuples G n ⧸ M) := Ideal.Quotient.field M
  let _ := finite_of_finite_type_of_isJacobsonRing ℂ (regularTuples G n ⧸ M)
  let f : (regularTuples G n ⧸ M) →ₐ[ℂ] ℂ := fieldPoint _
  refine ⟨f.comp (Ideal.Quotient.mkₐ ℂ M),fun a ha => ?_⟩
  change f (Ideal.Quotient.mk M a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable (χ : regularTuples G n →ₐ[ℂ] ℂ)
    {x y : (Fin n → G) → A} (hx : RegularElement x) (hy : RegularElement y)
    [Module.Finite ℂ A]


theorem RegularElement.value_mul :
    (hx.mul hy).value χ = hx.value χ * hy.value χ := by
  let b := Module.finBasis ℂ A
  apply (Module.finBasis ℂ A).repr.injective
  ext j
  let l := b.coord j
  let r := fun i => l.comp (LinearMap.mul ℂ A (b i))
  change l _ = l _
  have e (u v : A) : l (u*v) = ∑ i, b.coord i u * r i v := by
    conv_lhs => rw [← b.sum_repr u]
    simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,r,
      LinearMap.comp_apply,Module.Basis.coord_apply]
    rfl
  have eq : (⟨_,hx.mul hy l⟩ : regularTuples G n) =
      ∑ i, (⟨_,hx (b.coord i)⟩ : regularTuples G n) * ⟨_,hy (r i)⟩ := by
    apply Subtype.ext
    funext t
    let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) t).comp (regularTuples G n).val
    change l (x t * y t) = ev _
    rw [map_sum]
    exact e _ _
  rw [e,RegularElement.read,eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,RegularElement.read,RegularElement.read]

theorem RegularElement.value_one (he : ∀ t, x t = 1) : hx.value χ = 1 := by
  apply (Module.finBasis ℂ A).repr.injective
  ext j
  let l := (Module.finBasis ℂ A).coord j
  change l _ = l _
  rw [RegularElement.read]
  have e : (⟨_,hx l⟩ : regularTuples G n) = algebraMap ℂ _ (l 1) := by
    apply Subtype.ext
    funext t
    exact congrArg l (he t)
  rw [e,χ.commutes]
  rfl



end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial
variable [Module.Finite ℂ A] (χ : regularTuples G n →ₐ[ℂ] ℂ)

def tupleUnit (j : Fin n) : Aˣ where
  val := (regular_slotEntry j true).value χ
  inv := (regular_slotEntry j false).value χ
  val_inv := by
    rw [← RegularElement.value_mul]
    exact RegularElement.value_one χ _ (fun t => Units.val_inv _)
  inv_val := by
    rw [← RegularElement.value_mul]
    exact RegularElement.value_one χ _ (fun t => Units.inv_val _)

def polynomialSlot (p : TuplePolynomial A n) : regularTuples G n :=
  ⟨tupleFunction G p,p,rfl⟩

theorem evaluate_character (p : TuplePolynomial A n) :
    χ (polynomialSlot p) = tupleEval p (tupleUnit χ) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have e : (polynomialSlot (G := G) (n := n) (C z)) = algebraMap ℂ _ z := by
      apply Subtype.ext
      funext t
      exact eval_C _
    rw [e,χ.commutes]
    exact (eval_C _).symm
  | add a b ha hb =>
    have e : polynomialSlot (G := G) (a+b) = polynomialSlot a + polynomialSlot b :=
      Subtype.ext (funext fun _ => map_add _ _ _)
    rw [e,map_add,ha,hb]
    exact (map_add _ _ _).symm
  | mul_X p j hp =>
    have e : polynomialSlot (G := G) (p * X j) = polynomialSlot p * polynomialSlot (X j) :=
      Subtype.ext (funext fun _ => map_mul _ _ _)
    rw [e,map_mul,hp]
    unfold tupleEval
    rw [map_mul,eval_X]
    congr 1
    rcases j with ⟨i,b,l⟩
    have u : polynomialSlot (G := G) (X (i,b,l)) =
        (⟨_,regular_slotEntry i b l⟩ : regularTuples G n) :=
      Subtype.ext (funext fun _ => eval_X _)
    rw [u,← RegularElement.read]
    cases b <;> rfl


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

open MvPolynomial

def UnitClosed (G : Subgroup Aˣ) : Prop :=
  ∀ x : Aˣ, (∀ q : TuplePolynomial A 1, (∀ y ∈ G, tupleEval q (fun _ => y) = 0) →
    tupleEval q (fun _ => x) = 0) → x ∈ G

variable [Module.Finite ℂ A]
theorem tupleUnit_mem (h : UnitClosed G) (χ : regularTuples G n →ₐ[ℂ] ℂ) (j : Fin n) :
    tupleUnit χ j ∈ G := by
  apply h
  intro q hq
  let r : Fin 1 × Bool × (A →ₗ[ℂ] ℂ) → Fin n × Bool × (A →ₗ[ℂ] ℂ) := fun z => (j,z.2)
  have e (t : Fin n → Aˣ) : tupleEval (rename r q) t = tupleEval q (fun _ => t j) := by
    unfold tupleEval
    rw [eval_rename]
    rfl
  have hz : polynomialSlot (G := G) (rename r q) = 0 := by
    apply Subtype.ext
    funext t
    exact (e (fun i => (t i).val)).trans (hq _ (t j).property)
  rw [← e,← evaluate_character,hz,map_zero]

theorem tuple_points (h : UnitClosed G) (n : ℕ) : HasTuplePoints G n := by
  intro M hm
  obtain ⟨χ,hχ⟩ := tuple_character_exists M hm
  let x : Fin n → G := fun j => ⟨tupleUnit χ j,tupleUnit_mem h χ j⟩
  refine ⟨x,?_⟩
  intro f hf
  obtain ⟨p,hp⟩ := f.property
  have e : polynomialSlot p = f := Subtype.ext hp
  rw [← e]
  exact (evaluate_character χ p).symm.trans (hχ _ (e.symm ▸ hf))


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
open Integration MvPolynomial
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : DualFrame W V)

def moveTest (u : (Module.End ℂ V)ˣ) (q : MatrixTest V) :
    TuplePolynomial (Module.End ℂ V) 1 :=
  rename (fun l => (0,true,l.comp (LinearMap.mulRight ℂ u.val))) q

omit [Module.Finite ℂ V] in
theorem moveTest_eval (u x : (Module.End ℂ V)ˣ) (q : MatrixTest V) :
    tupleEval (moveTest u q) (fun _ => x) = test q (x*u).val := by
  unfold tupleEval moveTest
  rw [eval_rename]
  rfl

omit [Module.Finite ℂ V] in
theorem frame_closed : UnitClosed B.G := by
  classical
  let _ := B.groupDelta
  let _ := B.finiteDelta
  let _ := Fintype.ofFinite B.proj.range
  choose r hr using fun i : B.proj.range => i.property
  intro x hx
  by_contra hn
  have sep (i : B.proj.range) : ∃ q : MatrixTest V, Vanishes B.J q ∧
      test q (x * (r i).val⁻¹).val ≠ 0 := by
    by_contra! h
    have a := B.sub (B.closed _ h)
    exact hn (by simpa using B.G.mul_mem a (r i).property)
  choose q hq ht using sep
  let f := fun i => moveTest (r i).val⁻¹ (q i)
  have e := hx (∏ i, f i) (by
    intro y hy
    let z : B.G := ⟨y,hy⟩
    let j : B.proj.range := ⟨B.proj z,z,rfl⟩
    have m : y * (r j).val⁻¹ ∈ B.J := by
      apply (B.kernel (z * (r j)⁻¹)).mp
      rw [map_mul,map_inv,hr]
      exact mul_inv_cancel _
    unfold tupleEval
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact (moveTest_eval _ y _).trans (hq j _ m))
  unfold tupleEval at e
  rw [map_prod] at e
  exact (Finset.prod_ne_zero_iff.mpr fun i _ =>
    (moveTest_eval (r i).val⁻¹ x (q i)).trans_ne (ht i)) e

theorem frame_points (n : ℕ) : HasTuplePoints B.G n := tuple_points (frame_closed B) n


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

theorem regular_point_unique [Module.Finite ℂ A] {x y : Fin n → G}
    (M : Ideal (regularTuples G n)) (hx : ∀ f ∈ M, f.val x = 0) (h : M.IsMaximal)
    (hy : ∀ f ∈ M, f.val y = 0) : x = y := by
  let ev := (Pi.evalAlgHom ℂ (fun _ : Fin n → G => ℂ) x).comp (regularTuples G n).val
  have e : M = RingHom.ker ev := h.eq_of_le
    (RingHom.ker_ne_top ev) (fun f hf => RingHom.mem_ker.mpr (hx f hf))
  have eq (f : regularTuples G n) : f.val y = f.val x := by
    have hq : f - algebraMap ℂ _ (f.val x) ∈ M := by
      rw [e,RingHom.mem_ker,map_sub,ev.commutes]
      exact sub_self _
    exact sub_eq_zero.mp (hy _ hq)
  funext j
  apply Subtype.ext
  apply Units.ext
  apply (Module.finBasis ℂ A).repr.injective
  ext i
  exact (eq ⟨_,regular_slotEntry j true ((Module.finBasis ℂ A).coord i)⟩).symm

theorem frame_unique_point {W V : Type} [Group W] [TopologicalSpace W]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : DualFrame W V)
    (n : ℕ) (M : Ideal (regularTuples B.G n)) (hm : M.IsMaximal) :
    ∃! x : Fin n → B.G, ∀ f ∈ M, f.val x = 0 := by
  obtain ⟨x,hx⟩ := frame_points B n M hm
  exact ⟨x,hx,fun _ hy => regular_point_unique M hy hm hx⟩


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.UniqueTuplePoint :
  (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (n : ℕ) (M : Ideal (ResearchSupport.Defs.Ramanujan.C3.regularTuples B.G n)), M.IsMaximal → ∃! x : Fin n → B.G, ∀ f ∈ M, f.val x = 0) := by
  classical
  intro W V _ _ _ _ _ B n M h
  exact frame_unique_point B n M h
