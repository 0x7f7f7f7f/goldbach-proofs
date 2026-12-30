import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof06

section SourceTraceToTriple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem trace_to_triple (hu : RootMap T (neutral B) b u)
    {Y : Square m} (hy : Y ∈ lieSpace (neutral B)) (h : rootTrace (velocity u) Y ≠ 0) :
    SupportsTriple T b u := by
  let A := orbitExpansion T Y
  have hex : ∃ y ∈ A.support, rootTrace (velocity u) (A.coeff y) ≠ 0 := by
    by_contra! e
    apply h
    rw [A.total]
    unfold rootTrace lin
    rw [map_sum,Finset.mul_sum,map_sum]
    exact Finset.sum_eq_zero e
  obtain ⟨y,hys,he⟩ := hex
  have eq := trace_weights (T := T) (x := b) (velocity_weight hu) (fun t => A.eigen t y hys) he
  subst y
  have hn : A.coeff (-b) ≠ 0 := by
    intro hz
    apply he
    simp [rootTrace,lin,hz]
  have hv := nonzero_weight_root (A.in_lie hy _ hys) hn _ (neg_ne_zero.mpr hu.1)
    (fun t => A.eigen t _ hys)
  have ht := root_trace_scale hu hv (by rw [exp_velocity]; exact he)
  obtain ⟨a,hsl,_⟩ := root_sl2 hu hv ht
  exact ⟨_,a,hv,hsl⟩

theorem faithful_triple (ht : TangentTraceFaithful B.J) (hu : RootMap T (neutral B) b u) :
    SupportsTriple T b u := by
  have hn : lin (velocity u) ≠ 0 :=
    (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  by_contra h
  apply hn (ht _ (root_tangent hu) ?_)
  intro Y hy
  obtain ⟨Z,rfl⟩ := Matrix.toLinAlgEquiv'.surjective Y
  by_contra he
  exact h (trace_to_triple hu (tangent_to_lie hy) he)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceToTriple

section SourceHeightOfTriples
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def IntegralSeparation : Prop :=
  ∀ (r : ℕ) (S : Finset (Fin r → ℤ)),
    (∀ l : List (Fin r → ℤ), l ≠ [] → (∀ x ∈ l, x ∈ S) → l.sum ≠ 0) →
    ∃ H : (Fin r → ℤ) →+ ℤ, ∀ x ∈ S, 0 < H x

theorem height_of_triples (sep : IntegralSeparation) (ht : BorelTriples D) :
    ∃ H : Weight r →+ ℤ, PositiveHeight D H := by
  classical
  have hf : {x | BorelWeight D x}.Finite :=
    (finite_rootWeights D).subset fun _ h => borel_is_root h
  obtain ⟨H,hh⟩ := sep r hf.toFinset (fun l hn hl =>
    positive_list_nonzero ht l hn fun x hx => hf.mem_toFinset.mp (hl x hx))
  exact ⟨H,fun x hx => hh x (hf.mem_toFinset.mpr hx)⟩

theorem faithful_borel_triples (D : BasedDual G B r) (ht : TangentTraceFaithful B.J) :
    BorelTriples D := by
  rintro b ⟨u,hu⟩
  exact ⟨u,hu,faithful_triple ht (root_enlarge D.definedBorel.1 hu)⟩

theorem orbit_of_trace (sep : IntegralSeparation) {C : PinnedAction D}
    (hm : ∃ V, MetricExists C V) (ht : TangentTraceFaithful B.J) (hs : BorelSigns D) :
    SimpleOrbitCover D := by
  obtain ⟨H,hh⟩ := height_of_triples sep (faithful_borel_triples D ht)
  exact orbit_of_borel hm hh hs

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceHeightOfTriples

section SourceTraceZeroSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem trace_zero_solvable (L : LieSubalgebra ℂ (Module.End ℂ V))
    (ht : LieModule.traceForm ℂ L V = 0) : LieAlgebra.IsSolvable L := by
  let I := derivedSeries ℂ L 1
  have hn : LieModule.IsNilpotent I V := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero ht
  have hi : LieRing.IsNilpotent I := by
    rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
    intro x
    apply LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad (I : LieSubalgebra ℂ L)
    apply LieAlgebra.isNilpotent_ad_of_isNilpotent
    exact (LieModule.isNilpotent_iff_forall' (R := ℂ)).mp hn x
  obtain ⟨k,hk⟩ := LieAlgebra.IsSolvable.solvable ℂ I
  rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
  apply LieAlgebra.IsSolvable.mk (R := ℂ) (k := k+1)
  change derivedSeriesOfIdeal ℂ L (k+1) ⊤ = ⊥
  rw [derivedSeriesOfIdeal_add]
  exact hk

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceZeroSolvable

section SourceTraceKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

variable (J : Subgroup (Module.End ℂ V)ˣ)

def tangentSpace : Submodule ℂ (Module.End ℂ V) :=
  (Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J).choose

omit [Module.Finite ℂ V] in
theorem tangentSpace_spec (X : Module.End ℂ V) : X ∈ tangentSpace J ↔ Tangent J X :=
  (Conjectures.GeneralizedRamanujan.TangentLinearSpace _ J).choose_spec X

def traceKernel : LieSubalgebra ℂ (Module.End ℂ V) :=
  { carrier := {X | Tangent J X ∧ ∀ Y, Tangent J Y → trace ℂ V (X*Y) = 0}, add_mem' := by
      rintro X Y ⟨hx,ex⟩ ⟨hy,ey⟩
      refine ⟨(tangentSpace_spec J _).mp ((tangentSpace J).add_mem
        ((tangentSpace_spec J _).mpr hx) ((tangentSpace_spec J _).mpr hy)),?_⟩
      intro Z hz
      rw [add_mul,map_add,ex Z hz,ey Z hz,add_zero]
    zero_mem' := ⟨(tangentSpace_spec J _).mp (Submodule.zero_mem _),fun _ _ => by simp⟩
    smul_mem' := by
      rintro c X ⟨hx,ex⟩
      refine ⟨(tangentSpace_spec J _).mp ((tangentSpace J).smul_mem c
        ((tangentSpace_spec J _).mpr hx)),?_⟩
      intro Z hz
      rw [smul_mul_assoc,map_smul,ex Z hz,smul_zero]
    lie_mem' := by
      rintro X Y ⟨hx,ex⟩ ⟨hy,_⟩
      refine ⟨Conjectures.GeneralizedRamanujan.TangentCommutator _ J X Y hx hy,?_⟩
      intro Z hz
      have e := ex _ (Conjectures.GeneralizedRamanujan.TangentCommutator _ J Y Z hy hz)
      rw [mul_sub,map_sub] at e
      rw [LieRing.of_associative_ring_bracket,sub_mul,map_sub,mul_assoc,mul_assoc,
        trace_mul_comm ℂ Y,mul_assoc]
      exact e }

theorem traceKernel_solvable : LieAlgebra.IsSolvable (traceKernel J) := by
  apply trace_zero_solvable
  ext X Y
  exact X.property.2 _ Y.property.1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceKernel

section SourceKernelProducts
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration LinearMap LieAlgebra
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

def NilProducts : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsSolvable L]
    (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [LieRingModule L V] [LieModule ℂ L V] (l : List L), Module.finrank ℂ V ≤ l.length →
    (∀ x ∈ l, IsNilpotent (LieModule.toEnd ℂ L V x)) →
    (l.map (LieModule.toEnd ℂ L V)).prod = 0

omit [Module.Finite ℂ V] in
theorem kernel_conj {J : Subgroup (Module.End ℂ V)ˣ} {X : Module.End ℂ V}
    (h : X ∈ traceKernel J) (g : (Module.End ℂ V)ˣ) (hg : g ∈ J) :
    conjMap g X ∈ traceKernel J := by
  refine ⟨tangent_inner hg h.1,fun Y hy => ?_⟩
  have he := h.2 _ (tangent_inner (J.inv_mem hg) hy)
  simp only [conj_apply,inv_inv,mul_assoc] at he ⊢
  rw [trace_mul_comm ℂ g.val,mul_assoc,mul_assoc]
  exact he

theorem kernel_products (np : NilProducts) (J : Subgroup (Module.End ℂ V)ˣ)
    (l : List (Module.End ℂ V)) (hl : Module.finrank ℂ V ≤ l.length)
    (h : ∀ X ∈ l, X ∈ traceKernel J ∧ IsNilpotent X) : l.prod = 0 := by
  have := traceKernel_solvable J
  let a : List (traceKernel J) := l.attach.map fun x => ⟨x.val,(h _ x.property).1⟩
  have e : a.map (LieModule.toEnd ℂ (traceKernel J) V) = l := by
    change (l.attach.map _).map _ = _
    rw [List.map_map]
    change l.attach.map Subtype.val = l
    simp
  rw [← e]
  apply np
  · simpa [a] using hl
  intro x hx
  exact (h _ (e ▸ List.mem_map_of_mem (f := LieModule.toEnd ℂ (traceKernel J) V) hx)).2

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceKernelProducts

section SourceNullPower
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration

def nullGenerator (B : MatrixFrame F m) (X : Square m) :=
  lin X ∈ traceKernel B.J ∧ IsNilpotent X

def nullPower (B : MatrixFrame F m) (k : ℕ) : Submodule ℂ (Square m) :=
  Submodule.span ℂ {X | ∃ l : List (Square m), k ≤ l.length ∧
    (∀ Y ∈ l, nullGenerator B Y) ∧ l.prod = X}

theorem nullPower_one {X : Square m} (h : nullGenerator B X) : X ∈ nullPower B 1 :=
  Submodule.subset_span ⟨[X],le_rfl,by simpa using h,by simp⟩

theorem nullPower_mul {X Y : Square m} {i j : ℕ}
    (h : X ∈ nullPower B i) (k : Y ∈ nullPower B j) :
    X*Y ∈ nullPower B (i+j) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,pl,rfl⟩ := hx
    induction k using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s,hs,ps,rfl⟩ := hy
      exact Submodule.subset_span ⟨l++s,by rw [List.length_append]; omega,
        fun z hz => (List.mem_append.mp hz).elim (pl z) (ps z), List.prod_append⟩
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add]; exact Submodule.add_mem _ p q
    | smul c _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ c p
  | zero => simp
  | add _ _ _ _ p q => rw [add_mul]; exact Submodule.add_mem _ p q
  | smul c _ _ p => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c p

theorem nullPower_vanish (np : NilProducts) {X : Square m} (h : X ∈ nullPower B m) :
    X = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,pl,rfl⟩ := hx
    let e := Matrix.toLinAlgEquiv' (n := Fin m) (R := ℂ)
    apply e.injective
    rw [map_zero,map_list_prod]
    apply kernel_products np B.J
    · simpa using hl
    intro Y hy
    obtain ⟨Z,hz,rfl⟩ := List.mem_map.mp hy
    exact ⟨(pl _ hz).1,(pl _ hz).2.map e⟩
  | zero => rfl
  | add _ _ _ _ p q => simp [p,q]
  | smul c _ _ p => simp [p]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullPower

section SourceNullGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem nullPower_mono {i j : ℕ} (h : i ≤ j) : nullPower B j ≤ nullPower B i := by
  apply Submodule.span_mono
  rintro _ ⟨l,k,hl,rfl⟩
  exact ⟨l,h.trans k,hl,rfl⟩

theorem nullPower_nilpotent (np : NilProducts) {X : Square m} (h : X ∈ nullPower B 1) :
    IsNilpotent X := by
  have he (k : ℕ) : X^k ∈ nullPower B k := by
    induction k with
    | zero => exact Submodule.subset_span ⟨[],le_rfl,by simp,by simp⟩
    | succ k ih => rw [pow_succ]; exact nullPower_mul ih h
  exact ⟨m,nullPower_vanish np (he m)⟩

theorem nullPower_mult_step {X Y : Square m} (h : X - 1 ∈ nullPower B 1)
    (k : Y - 1 ∈ nullPower B 1) : X*Y - 1 ∈ nullPower B 1 := by
  have he := nullPower_mono (by decide : 1 ≤ 1+1) (nullPower_mul h k)
  rw [show X*Y - 1 = (X-1)*(Y-1) + (X-1) + (Y-1) by noncomm_ring]
  exact Submodule.add_mem _ (Submodule.add_mem _ he h) k

def nullGroup (B : MatrixFrame F m) : Subgroup (GLPoints m ℂ) where
  carrier := {g | g ∈ neutral B ∧ g.val - 1 ∈ nullPower B 1 ∧
    (g⁻¹).val - 1 ∈ nullPower B 1}
  one_mem' := ⟨Subgroup.one_mem _,by simp,by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨(neutral B).mul_mem hx.1 hy.1,
    nullPower_mult_step hx.2.1 hy.2.1,by
      rw [mul_inv_rev]; exact nullPower_mult_step hy.2.2 hx.2.2⟩
  inv_mem' := fun {x} hx => ⟨(neutral B).inv_mem hx.1,hx.2.2,by rw [inv_inv]; exact hx.2.1⟩

theorem null_unipotent (np : NilProducts) : AllUnipotent (nullGroup B) :=
  fun _ hx => nullPower_nilpotent np hx.2.1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullGroup

section SourceNullClosed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
theorem closed_linear_test (L : Subgroup (GLPoints m ℂ)) (S : Submodule ℂ (Square m))
    (h : ∀ g ∈ L, g.val - 1 ∈ S) (x : GLPoints m ℂ)
    (hx : ∀ p : Reg m ℂ, (∀ g ∈ L, eval (entriesInv g) p = 0) → eval (entriesInv x) p = 0) :
    x.val - 1 ∈ S := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S),Submodule.mem_dualCoannihilator]
  intro l hl
  let p := testSlot (l.comp Matrix.toLinAlgEquiv'.symm.toLinearMap) - C (l 1)
  have e (g : GLPoints m ℂ) : eval (entriesInv g) p = l (g.val - 1) := by
    unfold p
    rw [map_sub,eval_testSlot,eval_C,map_sub]
    change l (Matrix.toLinAlgEquiv'.symm (Matrix.toLinAlgEquiv' g.val)) - _ = _
    rw [AlgEquiv.symm_apply_apply]
  rw [← e]
  apply hx
  intro g hg
  rw [e]
  exact ((Submodule.mem_dualAnnihilator l).mp hl) _ (h g hg)

theorem null_closed (hc : ZClosed (neutral B)) : ZClosed (nullGroup B) := by
  intro x hx
  refine ⟨hc x (fun p hp => hx p (fun y hy => hp y hy.1)),
    closed_linear_test (nullGroup B) _ (fun _ h => h.2.1) x hx,?_⟩
  apply closed_linear_test (nullGroup B) _ (fun _ h => h.2.1)
  intro p hp
  rw [← reverse_eval]
  apply hx
  intro y hy
  rw [reverse_eval]
  exact hp _ ((nullGroup B).inv_mem hy)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullClosed

section SourceNullNormal
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

def innerSquare (g : GLPoints m ℂ) : Square m →+* Square m where
  toFun := actMatrix g
  map_one' := by simp [actMatrix]
  map_zero' := by simp [actMatrix]
  map_add' := by intros; simp [actMatrix,mul_add,add_mul]
  map_mul' X Y := by
    simp only [actMatrix,mul_assoc]
    rw [← mul_assoc (g⁻¹).val g.val,Units.inv_mul,one_mul]

theorem nullGenerator.inner {X : Square m} (h : nullGenerator B X)
    (g : GLPoints m ℂ) (hg : g ∈ neutral B) : nullGenerator B (innerSquare g X) := by
  refine ⟨?_,h.2.map (innerSquare g)⟩
  change lin (g.val * X * (g⁻¹).val) ∈ _
  unfold lin
  rw [map_mul,map_mul]
  exact kernel_conj h.1 (asGL m g) hg

theorem nullPower_inner {X : Square m} {k : ℕ} (h : X ∈ nullPower B k)
    (g : GLPoints m ℂ) (hg : g ∈ neutral B) : innerSquare g X ∈ nullPower B k := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,pl,rfl⟩ := hx
    rw [map_list_prod]
    refine Submodule.subset_span ⟨l.map (innerSquare g),by simpa using hl,?_,rfl⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact (pl z hz).inner g hg
  | zero => simp
  | add _ _ _ _ p q => rw [map_add]; exact Submodule.add_mem _ p q
  | smul c x _ p =>
    change actMatrix g (c • x) ∈ _
    simp only [actMatrix, Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ c p

theorem null_normal (B : MatrixFrame F m) : NormalIn (nullGroup B) (neutral B) := by
  refine ⟨fun _ h => h.1,?_⟩
  intro g hg x hx
  have e (y : GLPoints m ℂ) (h : y.val - 1 ∈ nullPower B 1) :
      (g*y*g⁻¹).val - 1 ∈ nullPower B 1 := by
    have a := nullPower_inner h g hg
    rw [map_sub,map_one] at a
    exact a
  refine ⟨(neutral B).mul_mem ((neutral B).mul_mem hg hx.1) ((neutral B).inv_mem hg),e x hx.2.1,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact e _ hx.2.2

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNullNormal

section SourceExpNullGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration PolynomialFlow

theorem exp_nullPower {X : Square m} (h : nullGenerator B X) (z : ℂ) :
    (expMatrix X z).val - 1 ∈ nullPower B 1 := by
  obtain ⟨d,hd⟩ := h.2.map (Matrix.toLinAlgEquiv' (R := ℂ))
  have e : (expMatrix X z).val =
      ∑ i ∈ Finset.range (d+1), (z^i / (i.factorial : ℂ)) • X^i := by
    apply Matrix.toLinAlgEquiv'.injective
    change lin (expMatrix X z).val = _
    rw [exp_lin,exp_truncated _ (d+1) (pow_eq_zero_of_le (by omega) hd)]
    simp only [truncated,map_sum,map_smul,map_pow]
  rw [e,Finset.sum_range_succ']
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨List.replicate (i+1) X,by simp,
    fun y hy => (List.mem_replicate.mp hy).2.symm ▸ h, List.prod_replicate _ _⟩

theorem exp_nullGroup {X : Square m} (h : nullGenerator B X) (z : ℂ) :
    expMatrix X z ∈ nullGroup B := by
  refine ⟨?_,exp_nullPower h z,?_⟩
  · change asGL m (expMatrix X z) ∈ B.J
    rw [expMatrix,MulEquiv.apply_symm_apply]
    exact exponential_mem B.closed h.1.1 z
  have he : (expMatrix X z)⁻¹ = expMatrix X (-z) := by
    rw [expMatrix,expMatrix,← map_inv]
    exact congrArg (asGL m).symm (Units.ext rfl)
  rw [he]
  exact exp_nullPower h _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceExpNullGroup

section SourceReductiveHeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Integration PolynomialFlow
open scoped Matrix.Norms.Operator

def UnipotentIrr : Prop :=
  ∀ (m : ℕ) (H : Subgroup (GLPoints m ℂ)), AllUnipotent H → ZIrreducible H

theorem null_trivial (np : NilProducts) (ui : UnipotentIrr) (hr : GeomReductive (neutral B)) :
    nullGroup B = ⊥ := by
  have h : AllUnipotent (nullGroup B) := null_unipotent np
  exact hr.2.2 _ (null_closed hr.1) (ui _ _ h) (null_normal B) h

theorem null_zero (np : NilProducts) (ui : UnipotentIrr) (hr : GeomReductive (neutral B))
    {X : Square m} (hx : nullGenerator B X) : X = 0 := by
  have e (z : ℂ) : expMatrix X z = 1 := by
    have h := exp_nullGroup hx z
    rw [null_trivial np ui hr] at h
    exact Subgroup.mem_bot.mp h
  have hd := expMatrix_deriv X
  simp only [e,Units.val_one] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem reductive_triple (np : NilProducts) (ui : UnipotentIrr) (hr : GeomReductive (neutral B))
    {T : TorusChart r (neutral B)} {b : Weight r} {u : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) : SupportsTriple T b u := by
  by_contra h
  apply velocity_nonzero hu
  apply null_zero np ui hr
  refine ⟨⟨root_tangent hu,?_⟩,velocity_nilpotent hu⟩
  intro Y hy
  obtain ⟨Z,rfl⟩ := Matrix.toLinAlgEquiv'.surjective Y
  by_contra he
  exact h (trace_to_triple hu (tangent_to_lie hy) he)

theorem reductive_height (sep : IntegralSeparation) (np : NilProducts) (ui : UnipotentIrr)
    (D : BasedDual G B r) : ∃ H : Weight r →+ ℤ, PositiveHeight D H := by
  apply height_of_triples sep
  rintro b ⟨u,hu⟩
  exact ⟨u,hu,reductive_triple np ui D.red (root_enlarge D.definedBorel.1 hu)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductiveHeight

section SourceZHull
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

def zHull (L : Subgroup (GLPoints m ℂ)) : Subgroup (GLPoints m ℂ) where
  carrier := {x | ∀ p : Reg m ℂ, (∀ y ∈ L, eval (entriesInv y) p = 0) → eval (entriesInv x) p = 0}
  one_mem' := fun _ h => h _ L.one_mem
  inv_mem' := by
    intro x hx p hp
    rw [← reverse_eval]
    apply hx
    intro g hg
    rw [reverse_eval]
    exact hp _ (L.inv_mem hg)
  mul_mem' := by
    intro x y hx hy p hp
    rw [← eval_rightShift]
    apply hx
    intro g hg
    rw [eval_rightShift,← eval_leftShift]
    apply hy
    intro u hu
    rw [eval_leftShift]
    exact hp _ (L.mul_mem hg hu)

theorem le_zHull (L : Subgroup (GLPoints m ℂ)) : L ≤ zHull L :=
  fun _ h _ hp => hp _ h

theorem zHull_le (hk : ZClosed K) (h : L ≤ K) : zHull L ≤ K :=
  fun x hx => hk x (fun p hp => hx p (fun g hg => hp g (h hg)))

theorem zHull_closed (L : Subgroup (GLPoints m ℂ)) : ZClosed (zHull L) :=
  fun _ h p hp => h p (fun _ k => k p hp)

theorem zHull_nonzero {p : Reg m ℂ} (h : ∃ x ∈ zHull L, eval (entriesInv x) p ≠ 0) :
    ∃ x ∈ L, eval (entriesInv x) p ≠ 0 := by
  obtain ⟨x,hx,he⟩ := h
  by_contra! k
  exact he (hx p k)

theorem zHull_irreducible (h : ZIrreducible L) : ZIrreducible (zHull L) := by
  intro p q hp hq
  obtain ⟨x,hx,e⟩ := h p q (zHull_nonzero hp) (zHull_nonzero hq)
  exact ⟨x,le_zHull L hx,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceZHull

section SourceGeneratedIrreducible
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

def openShift (L : Subgroup (GLPoints m ℂ)) (a : GLPoints m ℂ) :=
  ∀ p q : Reg m ℂ, eval (entriesInv a) p ≠ 0 → eval (entriesInv (1 : GLPoints m ℂ)) q ≠ 0 →
    ∃ g ∈ L, eval (entriesInv g) p ≠ 0 ∧ eval (entriesInv g) q ≠ 0

theorem openShift.mul {a b : GLPoints m ℂ} (ha : openShift L a) (hb : openShift L b) :
    openShift L (a*b) := by
  intro p q hp hq
  obtain ⟨y,hy,he,hf⟩ := hb (bind₁ (leftSlots a) p) q (by rwa [eval_leftShift]) hq
  rw [eval_leftShift] at he
  obtain ⟨x,hx,hu,hv⟩ := ha (rightShift p y) (rightShift q y)
    (by rwa [eval_rightShift]) (by rwa [eval_rightShift,one_mul])
  rw [eval_rightShift] at hu hv
  exact ⟨x*y,L.mul_mem hx hy,hu,hv⟩

theorem openShift.inv {a : GLPoints m ℂ} (ha : openShift L a) : openShift L a⁻¹ := by
  intro p q hp hq
  obtain ⟨x,hx,he,hf⟩ := ha (bind₁ reverseSlots p) (bind₁ reverseSlots q)
    (by rwa [reverse_eval]) (by rwa [reverse_eval,inv_one])
  rw [reverse_eval] at he hf
  exact ⟨x⁻¹,L.inv_mem hx,he,hf⟩

theorem generated_irreducible {s : Set (GLPoints m ℂ)}
    (h : ∀ a ∈ s, openShift (Subgroup.closure s) a) :
    ZIrreducible (Subgroup.closure s) := by
  let L := Subgroup.closure s
  have hs (x) (hx : x ∈ L) : openShift L x := by
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact h a ha
    | one => exact fun _ _ p q => ⟨1,L.one_mem,p,q⟩
    | mul _ _ _ _ a b => exact a.mul b
    | inv _ _ a => exact a.inv
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  obtain ⟨z,hz,he,hf⟩ := hs (x*y⁻¹) (L.mul_mem hx (L.inv_mem hy)) (rightShift p y)
    (rightShift q y) (by rwa [eval_rightShift,inv_mul_cancel_right]) (by rwa [eval_rightShift,one_mul])
  rw [eval_rightShift] at he hf
  exact ⟨z*y,L.mul_mem hz hy,he,hf⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceGeneratedIrreducible

section SourceRootOpenShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

variable {T : TorusChart r K} {b : Weight r} {u : ℂ → GLPoints m ℂ}

theorem root_reg_poly (hu : RootMap T K b u) (p : Reg m ℂ) :
    ∃ P : Polynomial ℂ, ∀ z, eval (entriesInv (u z)) p = P.eval z := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,by simp [hP,hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hu.2.2.2.2.1 i.2.1 i.2.2
    have einv (z) : (u z)⁻¹ = u (-z) := inv_eq_of_mul_eq_one_right
      (by rw [← hu.2.2.1,add_neg_cancel,hu.2.1])
    cases h : i.1
    · exact ⟨P * Q.comp (-Polynomial.X),by simp [hP,entriesInv,h,einv,hQ,Polynomial.eval_comp]⟩
    exact ⟨P * Q,by simp [hP,entriesInv,h,hQ]⟩

theorem root_openShift (hu : RootMap T K b u) (h : ∀ z, u z ∈ L) (z : ℂ) :
    openShift L (u z) := by
  intro p q hp hq
  obtain ⟨P,hP⟩ := root_reg_poly hu p
  obtain ⟨Q,hQ⟩ := root_reg_poly hu q
  rw [hP] at hp
  rw [← hu.2.1,hQ] at hq
  have hn : P*Q ≠ 0 := mul_ne_zero (by rintro rfl; simp at hp) (by rintro rfl; simp at hq)
  by_contra! he
  apply hn
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero,Polynomial.eval_mul,← hP,← hQ]
  by_cases ha : eval (entriesInv (u t)) p = 0
  · rw [ha,zero_mul]
  rw [he _ (h t) ha,mul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootOpenShift

section SourceBorelAbsorbs
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

theorem borel_absorbs {H : Subgroup (GLPoints m ℂ)} (hB : IsBorelOf L H)
    (hK : K ≤ H) (hL : L ≤ K) (hc : ZClosed K) (hs : Group.IsSolvable K)
    {T : TorusChart r H} {b : Weight r} {u : ℂ → GLPoints m ℂ}
    (hu : RootMap T H b u) (hi : ∀ z, u z ∈ K) : RootMap T L b u := by
  let S := (L : Set (GLPoints m ℂ)) ∪ Set.range u
  let J := Subgroup.closure S
  have hl : L ≤ J := fun _ h => Subgroup.subset_closure (Set.mem_union_left _ h)
  have hr (z) : u z ∈ J := Subgroup.subset_closure (Set.mem_union_right _ ⟨z,rfl⟩)
  have hj : J ≤ K := by
    unfold J
    rw [Subgroup.closure_le]
    rintro x (h|⟨z,rfl⟩)
    · exact hL h
    exact hi z
  have hk := zHull_le hc hj
  have he : ZIrreducible J := by
    apply generated_irreducible
    rintro x (h|⟨z,rfl⟩)
    · intro p q hp hq
      obtain ⟨y,hy,ep,eq⟩ := hB.2.2.1 p q ⟨x,h,hp⟩ ⟨1,L.one_mem,hq⟩
      exact ⟨y,hl hy,ep,eq⟩
    exact root_openShift hu hr z
  have hz : zHull J = L := hB.2.2.2.2 _ (hl.trans (le_zHull J)) (hk.trans hK)
    (zHull_closed J) (zHull_irreducible he)
    (Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hk))
  refine ⟨hu.1,hu.2.1,hu.2.2.1,fun z => ?_,hu.2.2.2.2⟩
  rw [← hz]
  exact le_zHull J (hr z)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceBorelAbsorbs

section SourceWeightBand
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding zpow_add
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

def weightBand (T : TorusChart r (neutral B)) (H : Weight r →+ ℤ) (i : ℕ) :
    Submodule ℂ (Square m) :=
  Submodule.span ℂ {X | ∃ b : Weight r, (i : ℤ) ≤ H b ∧
    ∀ t, innerSquare (T.t t) X = (wtEval b t : ℂ) • X}

theorem band_mono (h : i ≤ j) : weightBand T H j ≤ weightBand T H i := by
  apply Submodule.span_mono
  rintro x ⟨b,hb,e⟩
  exact ⟨b,le_trans (by exact_mod_cast h) hb,e⟩

theorem band_mul (h : X ∈ weightBand T H i) (k : Y ∈ weightBand T H j) :
    X*Y ∈ weightBand T H (i+j) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,e⟩ := hx
    induction k using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b,hb,f⟩ := hy
      refine Submodule.subset_span ⟨a+b,by rw [map_add,Nat.cast_add]; exact add_le_add ha hb,?_⟩
      intro t
      rw [map_mul,e,f,smul_mul_assoc,mul_smul_comm,smul_smul,← Units.val_mul,
        show wtEval (a+b) t = wtEval a t * wtEval b t by
          simp [wtEval,zpow_add,Finset.prod_mul_distrib]]
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add]; exact Submodule.add_mem _ p q
    | smul c _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ c p
  | zero => simp
  | add _ _ _ _ p q => rw [add_mul]; exact Submodule.add_mem _ p q
  | smul c _ _ p => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c p

theorem band_vanish (T : TorusChart r (neutral B)) (H : Weight r →+ ℤ) :
    ∃ k : ℕ, weightBand T H k = ⊥ := by
  let A := torusCoefficients T
  let S := A.support ×ˢ A.support
  let f := fun p : Weight r × Weight r => (H (p.1-p.2)).toNat
  refine ⟨S.sup f + 1,eq_bot_iff.mpr ?_⟩
  apply Submodule.span_le.mpr
  rintro X ⟨b,hb,e⟩
  change X = 0
  by_contra hx
  obtain ⟨a,ha,c,hc,rfl⟩ := A.weight_diff X hx b e
  have h : (H (a-c)).toNat ≤ S.sup f := Finset.le_sup (f := f)
    (show (a,c) ∈ S from Finset.mem_product.mpr ⟨ha,hc⟩)
  omega

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWeightBand

section SourceTorusSpan
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

def torusSpan (T : TorusChart r (neutral B)) := Submodule.span ℂ (Set.range fun t => (T.t t).val)

theorem torus_mem_span (t : SplitPoints r ℂ) : (T.t t).val ∈ torusSpan T :=
  Submodule.subset_span (Set.mem_range_self t)

theorem torusSpan_one : (1 : Square m) ∈ torusSpan T := by
  simpa using torus_mem_span (T := T) 1

theorem torusSpan_zero : torusSpan T ≤ weightBand T H 0 := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  refine Submodule.subset_span ⟨0,by simp,fun s => ?_⟩
  change (T.t s * T.t t * (T.t s)⁻¹).val = _
  rw [← map_mul,mul_comm s t,map_mul,mul_inv_cancel_right]
  simp [wtEval]

theorem torusSpan_mul (hx : X ∈ torusSpan T) (hy : Y ∈ torusSpan T) :
    X*Y ∈ torusSpan T := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem y k =>
      obtain ⟨t,rfl⟩ := k
      simpa only [map_mul,Units.val_mul] using torus_mem_span (T := T) (s*t)
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add]; exact Submodule.add_mem _ p q
    | smul c _ _ p => rw [mul_smul_comm]; exact Submodule.smul_mem _ c p
  | zero => simp
  | add _ _ _ _ p q => rw [add_mul]; exact Submodule.add_mem _ p q
  | smul c _ _ p => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c p

theorem torusSpan_comm (hx : X ∈ torusSpan T) (hy : Y ∈ torusSpan T) : X*Y = Y*X := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨s,rfl⟩ := h
    induction hy using Submodule.span_induction with
    | mem y k =>
      obtain ⟨t,rfl⟩ := k
      rw [← Units.val_mul,← Units.val_mul,← map_mul,← map_mul,mul_comm s t]
    | zero => simp
    | add _ _ _ _ p q => rw [mul_add,add_mul,p,q]
    | smul c _ _ p => rw [smul_mul_assoc,mul_smul_comm,p]
  | zero => simp
  | add _ _ _ _ p q => rw [mul_add,add_mul,p,q]
  | smul c _ _ p => rw [smul_mul_assoc,mul_smul_comm,p]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusSpan

section SourceTriangularSpace
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

def triangularSpace (T : TorusChart r (neutral B)) (H : Weight r →+ ℤ) :=
  torusSpan T ⊔ weightBand T H 1

theorem triangular_zero : triangularSpace T H ≤ weightBand T H 0 :=
  sup_le torusSpan_zero (band_mono (by decide))

theorem triangular_one : (1 : Square m) ∈ triangularSpace T H :=
  Submodule.mem_sup_left torusSpan_one

theorem triangular_product (hx : X ∈ triangularSpace T H) (hy : Y ∈ triangularSpace T H) :
    ∃ Z ∈ torusSpan T, X*Y-Z ∈ weightBand T H 1 ∧ Y*X-Z ∈ weightBand T H 1 := by
  obtain ⟨A,ha,P,hp,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨C,hc,Q,hq,rfl⟩ := Submodule.mem_sup.mp hy
  refine ⟨A*C,torusSpan_mul ha hc,?_,?_⟩
  · rw [show (A+P)*(C+Q)-A*C = A*Q + P*(C+Q) by rw [add_mul,mul_add]; abel]
    apply Submodule.add_mem
    · exact band_mul (i := 0) (j := 1) (torusSpan_zero (H := H) ha) hq
    exact band_mul (i := 1) (j := 0) hp (triangular_zero (T := T) (H := H) (Submodule.mem_sup.mpr ⟨_,hc,_,hq,rfl⟩))
  rw [torusSpan_comm ha hc,show (C+Q)*(A+P)-C*A = C*P + Q*(A+P) by rw [add_mul,mul_add]; abel]
  apply Submodule.add_mem
  · exact band_mul (i := 0) (j := 1) (torusSpan_zero (H := H) hc) hp
  exact band_mul (i := 1) (j := 0) hq (triangular_zero (T := T) (H := H) (Submodule.mem_sup.mpr ⟨_,ha,_,hp,rfl⟩))

theorem triangular_mul (hx : X ∈ triangularSpace T H) (hy : Y ∈ triangularSpace T H) :
    X*Y ∈ triangularSpace T H := by
  obtain ⟨Z,hz,h,_⟩ := triangular_product hx hy
  exact Submodule.mem_sup.mpr ⟨Z,hz,_,h,by abel⟩

theorem triangular_bracket (hx : X ∈ triangularSpace T H) (hy : Y ∈ triangularSpace T H) :
    X*Y-Y*X ∈ weightBand T H 1 := by
  obtain ⟨Z,_,h,k⟩ := triangular_product hx hy
  simpa only [sub_sub_sub_cancel_right] using (weightBand T H 1).sub_mem h k

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTriangularSpace

section SourceTriangularGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding mul_inv_rev
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

def triangularGroup (T : TorusChart r (neutral B)) (H : Weight r →+ ℤ) :
    Subgroup (GLPoints m ℂ) where
  carrier := {g | g ∈ neutral B ∧ g.val ∈ triangularSpace T H ∧ (g⁻¹).val ∈ triangularSpace T H}
  one_mem' := ⟨Subgroup.one_mem _,triangular_one,by rw [inv_one]; exact triangular_one⟩
  mul_mem' := fun {x y} hx hy => ⟨(neutral B).mul_mem hx.1 hy.1,
    triangular_mul hx.2.1 hy.2.1,by
      rw [mul_inv_rev]; exact triangular_mul hy.2.2 hx.2.2⟩
  inv_mem' := fun {x} hx => ⟨(neutral B).inv_mem hx.1,hx.2.2,by rw [inv_inv]; exact hx.2.1⟩

open MvPolynomial
theorem triangular_closed (hc : ZClosed (neutral B)) : ZClosed (triangularGroup T H) := by
  let L := triangularGroup T H
  let S := triangularSpace T H
  have h (x : GLPoints m ℂ)
      (hx : ∀ p : Reg m ℂ, (∀ g ∈ L, eval (entriesInv g) p = 0) → eval (entriesInv x) p = 0) :
      x.val ∈ S := by
    have k := closed_linear_test L S (fun _ hg => S.sub_mem hg.2.1 triangular_one) x hx
    simpa using S.add_mem k triangular_one
  intro x hx
  refine ⟨hc x (fun p hp => hx p (fun _ hg => hp _ hg.1)),h x hx,h _ ?_⟩
  intro p hp
  rw [← reverse_eval]
  apply hx
  intro y hy
  rw [reverse_eval]
  exact hp _ (L.inv_mem hy)

theorem triangular_torus : T.t.range ≤ triangularGroup T H := by
  rintro _ ⟨t,rfl⟩
  refine ⟨T.inside ⟨_,rfl⟩,Submodule.mem_sup_left (torus_mem_span t),?_⟩
  rw [← map_inv]
  exact Submodule.mem_sup_left (torus_mem_span _)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTriangularGroup

section SourceBandGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

open scoped commutatorElement
def bandGroup (T : TorusChart r (neutral B)) (H : Weight r →+ ℤ) (i : ℕ) :
    Subgroup (triangularGroup T H) where
  carrier := {g | g.val.val - 1 ∈ weightBand T H i}
  one_mem' := by change (1 : Square m) - 1 ∈ weightBand T H i; simp
  mul_mem' := by
    intro g h hg hh
    change g.val.val * h.val.val - 1 ∈ weightBand T H i
    rw [show g.val.val * h.val.val - 1 = (g.val.val - 1)*h.val.val + (h.val.val - 1) by
      rw [sub_mul,one_mul]; abel]
    exact Submodule.add_mem _ (band_mul (j := 0) (i := i) hg (triangular_zero h.property.2.1)) hh
  inv_mem' := by
    intro g hg
    change (g.val⁻¹).val - 1 ∈ weightBand T H i
    rw [show (g.val⁻¹).val - 1 = -((g.val.val - 1)*(g.val⁻¹).val) by
      rw [sub_mul,one_mul,Units.mul_inv]; abel]
    exact Submodule.neg_mem _ (band_mul (i := i) (j := 0) hg (triangular_zero g.property.2.2))

theorem comm_in_band {g h : triangularGroup T H}
    (he : g.val.val*h.val.val - h.val.val*g.val.val ∈ weightBand T H i) :
    ⁅g,h⁆ ∈ bandGroup T H i := by
  change g.val.val * h.val.val * (g.val⁻¹).val * (h.val⁻¹).val - 1 ∈ weightBand T H i
  have k := band_mul (band_mul he (triangular_zero (H := H) g.property.2.2))
    (triangular_zero (H := H) h.property.2.2)
  rwa [sub_mul,sub_mul,mul_assoc h.val.val,Units.mul_inv,mul_one,Units.mul_inv] at k

theorem comm_band_le : ⁅bandGroup T H i, bandGroup T H i⁆ ≤ bandGroup T H (i+i) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  apply comm_in_band
  have p : g.val.val - 1 ∈ weightBand T H i := hg
  have q : h.val.val - 1 ∈ weightBand T H i := hh
  have k := (weightBand T H (i+i)).sub_mem (band_mul p q) (band_mul q p)
  convert k using 1
  noncomm_ring

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceBandGroup

section SourceTriangularSolvable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

theorem derived_in_band (k : ℕ) :
    Subgroup.derivedSeries (triangularGroup T H) (k+1) ≤ bandGroup T H (2^k) := by
  induction k with
  | zero =>
    rw [pow_zero,Subgroup.derivedSeries_succ,Subgroup.commutator_le]
    intro g _ h _
    exact comm_in_band (triangular_bracket g.property.2.1 h.property.2.1)
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ,pow_succ,mul_two]
    exact (Subgroup.commutator_mono ih ih).trans comm_band_le

theorem triangular_solvable (T : TorusChart r (neutral B)) (H : Weight r →+ ℤ) :
    Group.IsSolvable (triangularGroup T H) := by
  obtain ⟨k,hk⟩ := band_vanish T H
  refine ⟨⟨k+1,eq_bot_iff.mpr ((derived_in_band k).trans ?_)⟩⟩
  intro g hg
  have e := band_mono (T := T) (H := H) (Nat.lt_two_pow_self (n := k)).le
    (show g.val.val - 1 ∈ weightBand T H (2^k) from hg)
  rw [hk] at e
  exact Subgroup.mem_bot.mpr (Subtype.ext (Units.ext (sub_eq_zero.mp e)))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTriangularSolvable

section SourceSubgroupExp
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

open MvPolynomial Integration PolynomialFlow
variable {L : Subgroup (GLPoints m ℂ)}

theorem subgroup_exp (hc : ZClosed L) (h : Y ∈ lieSpace L) (z : ℂ) : expMatrix Y z ∈ L := by
  have ht : Tangent (endGroup L) (lin Y) := by
    intro p hp
    have k : bind₁ testSlot p ∈ matrixIdeal L := by
      intro x hx
      rw [eval_test_poly]
      exact hp (asGL m x) ⟨x,hx,rfl⟩
    have hd := matrix_diff (bind₁ testSlot p) Y
    rw [(mem_lieSpace _ _).mp h _ k] at hd
    have e (t : ℂ) : readBlock (lineSlots Y t) true = 1 + t • Y := by
      ext i j
      simp [readBlock,lineSlots,baseSlot,entriesInv,deltaSlot]
    simpa only [eval_test_poly,e,lin,map_add,map_one,map_smul] using hd
  obtain ⟨g,hg,he⟩ := exponential_mem (endGroup_closed hc) ht z
  have e : g = expMatrix Y z := (asGL m).injective (by
    rw [expMatrix,MulEquiv.apply_symm_apply]; exact he)
  exact e ▸ hg

theorem orbit_in_subgroup (A : OrbitExpansion T Y) (ht : T.t.range ≤ L)
    (hy : Y ∈ lieSpace L) (b : Weight r) (hb : b ∈ A.support) :
    A.coeff b ∈ lieSpace L := by
  rw [mem_lieSpace]
  intro p hp
  apply A.zero (fun a => matrixDiff p (A.coeff a)) _ b hb
  intro t
  have h := (mem_lieSpace L _).mp (lie_conjugate L _ (ht ⟨t,rfl⟩) Y hy) p hp
  rw [A.matrix_sum,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) h
  intro a _
  rw [map_smul,smul_eq_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSubgroupExp

section SourcePositiveTriangular
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

open Integration PolynomialFlow
theorem exp_in_band (h : X ∈ weightBand T H 1) (hn : IsNilpotent X) (z : ℂ) :
    (expMatrix X z).val ∈ triangularSpace T H := by
  obtain ⟨d,hd⟩ := hn.map (Matrix.toLinAlgEquiv' (R := ℂ))
  have e : (expMatrix X z).val =
      ∑ i ∈ Finset.range d, (z^i / (i.factorial : ℂ)) • X^i := by
    apply Matrix.toLinAlgEquiv'.injective
    change lin (expMatrix X z).val = _
    rw [exp_lin,exp_truncated _ d hd]
    simp only [truncated,map_sum,map_smul,map_pow]
  rw [e]
  have he : X ∈ triangularSpace T H := Submodule.mem_sup_right h
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  clear hd hk
  induction k with
  | zero => rw [pow_zero]; exact triangular_one
  | succ k ih => rw [pow_succ]; exact triangular_mul ih he

theorem positive_triangular {b : Weight r} {u : ℂ → GLPoints m ℂ}
    (hu : RootMap T (neutral B) b u) (hh : 0 < H b) (z : ℂ) : u z ∈ triangularGroup T H := by
  have hv := (root_direction hu).to_root (velocity_nonzero hu) hu.1
  have he (w : ℂ) : u w = expMatrix (velocity u) w := by
    simpa only [one_mul] using line_unique hv hu 1 (by rw [exp_velocity,one_smul]) w
  have h : velocity u ∈ weightBand T H 1 :=
    Submodule.subset_span ⟨b,by omega,fun t => velocity_weight hu t⟩
  have k (w : ℂ) : (u w).val ∈ triangularSpace T H := by
    rw [he]
    exact exp_in_band h (velocity_nilpotent hu) w
  refine ⟨hu.2.2.2.1 z,k z,?_⟩
  rw [show (u z)⁻¹ = u (-z) from inv_eq_of_mul_eq_one_right
    (by rw [← hu.2.2.1,add_neg_cancel,hu.2.1])]
  exact k _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePositiveTriangular

section SourceBorelTriangular
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {T : TorusChart r (neutral B)} {H : Weight r →+ ℤ}
  {X Y : Square m} {i j : ℕ}

theorem borel_generated_le {K : Subgroup (GLPoints m ℂ)} (hc : ZClosed K)
    (ht : D.target.t.range ≤ K)
    (hp : ∀ (b : Weight r) (u : ℂ → GLPoints m ℂ), RootMap D.target D.borel b u →
      ∀ z, u z ∈ K) : D.borel ≤ K := by
  let L := D.borel ⊓ K
  have hl : ZClosed L := by
    intro x hx
    exact ⟨D.definedBorel.2.1 x (fun p h => hx p (fun g hg => h g hg.1)),
      hc x (fun p h => hx p (fun g hg => h g hg.2))⟩
  suffices D.borel ≤ L from this.trans inf_le_right
  apply subgroup_of_lie D.borel L D.definedBorel.2.1 D.definedBorel.2.2.1 hl inf_le_left
  intro Y hy
  let A := orbitExpansion D.target Y
  rw [A.total]
  apply Submodule.sum_mem
  intro b hb
  have h := orbit_in_subgroup A D.dualBased hy b hb
  have k := lie_mono _ _ D.definedBorel.1 h
  by_cases he : b = 0
  · apply lie_mono _ _ (show D.target.t.range ≤ L from le_inf D.dualBased ht)
    apply zero_weight_lie k
    intro t
    rw [A.eigen t b hb]
    simp [he,wtEval]
  by_cases hz : A.coeff b = 0
  · rw [hz]; exact Submodule.zero_mem _
  have hu : RootMap D.target (neutral B) b (expMatrix (A.coeff b)) :=
    nonzero_weight_root k hz b he (fun t => A.eigen t b hb)
  have hu' : RootMap D.target D.borel b (expMatrix (A.coeff b)) :=
    ⟨hu.1,hu.2.1,hu.2.2.1,subgroup_exp D.definedBorel.2.1 h,hu.2.2.2.2⟩
  have e := conjugate_root _ hu L (fun z => ⟨hu'.2.2.2.1 z,hp _ _ hu' z⟩) 1 L.one_mem
  simpa [exp_velocity] using e

theorem borel_triangular (hh : PositiveHeight D H) :
    D.borel ≤ triangularGroup D.target H := by
  apply borel_generated_le (triangular_closed D.red.1) triangular_torus
  exact fun b u hu => positive_triangular (root_enlarge D.definedBorel.1 hu) (hh b ⟨u,hu⟩)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceBorelTriangular

section SourceCommunityHeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Conjectures.GeneralizedRamanujan

theorem community_height (D : BasedDual G B r) :
    ∃ H : Weight r →+ ℤ, PositiveHeight D H :=
  reductive_height IntegralPositiveHeight SolvableNilpotentProducts UnipotentIrreducible D

theorem root_negative {x : Weight r} (hx : x ∈ rootWeights D) : -x ∈ rootWeights D := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,_,hv,_⟩ := reductive_triple SolvableNilpotentProducts UnipotentIrreducible D.red hu
  exact ⟨v,hv⟩

theorem borel_of_height {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {x : Weight r} (hx : x ∈ rootWeights D) (he : 0 < H x) : BorelWeight D x := by
  obtain ⟨u,hu⟩ := hx
  refine ⟨u,borel_absorbs D.definedBorel (K := triangularGroup D.target H)
    (fun _ hg => hg.1) (borel_triangular hh) (triangular_closed D.red.1)
    (triangular_solvable _ _) hu (positive_triangular hu he)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCommunityHeight

section SourceBorelClassification
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem perturb_height {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    (i : Fin r) : ∃ H' : Weight r →+ ℤ, PositiveHeight D H' ∧
      ∀ x, H x = 0 → H' x = x i := by
  classical
  let S := (finite_rootWeights D).toFinset
  let f := fun x : Weight r => (x i).natAbs
  let n := (↑(S.sup f : ℕ) : ℤ) + 1
  let H' : Weight r →+ ℤ := {
    toFun := fun x => n * H x + x i
    map_zero' := by simp
    map_add' := fun x y => by rw [map_add,Pi.add_apply,mul_add]; abel }
  refine ⟨H',?_,fun x hx => by change n * H x + x i = x i; rw [hx,mul_zero,zero_add]⟩
  intro x hx
  have k : (x i).natAbs ≤ S.sup f :=
    Finset.le_sup (f := f) ((finite_rootWeights D).mem_toFinset.mpr (borel_is_root hx))
  have he := mul_le_mul_of_nonneg_left (show 1 ≤ H x from hh x hx) (show 0 ≤ n by unfold n; omega)
  change 0 < n * H x + x i
  rw [mul_one] at he
  unfold n at *
  omega

theorem root_height_ne_zero {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {x : Weight r} (hx : x ∈ rootWeights D) : H x ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x ≠ 0 from hx.choose_spec.1)
  obtain ⟨H',hk,he⟩ := perturb_height hh i
  have hn : H' x ≠ 0 := by rw [he x h]; exact hi
  rcases lt_or_gt_of_ne hn with hl | hl
  · have k := hh _ (borel_of_height hk (root_negative hx) (by rw [map_neg]; omega))
    rw [map_neg] at k
    omega
  exact (hh _ (borel_of_height hk hx hl)).ne' h

theorem borel_signs (D : BasedDual G B r) : BorelSigns D := by
  obtain ⟨H,hh⟩ := community_height D
  intro x hx
  rcases lt_or_gt_of_ne (root_height_ne_zero hh hx) with hl | hl
  · exact Or.inr (borel_of_height hh (root_negative hx) (by rw [map_neg]; omega))
  exact Or.inl (borel_of_height hh hx hl)

theorem metric_orbit {C : PinnedAction D} (hm : ∃ V, MetricExists C V) :
    SimpleOrbitCover D := by
  obtain ⟨_,hh⟩ := community_height D
  exact orbit_of_borel hm hh (borel_signs D)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceBorelClassification

section SourceReductivePair
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem scaled_root (hv : RootMap T (neutral B) b v) {a : ℂ} (ha : a ≠ 0) :
    RootMap T (neutral B) b (fun z => v (a*z)) := by
  refine ⟨hv.1,by simp [hv.2.1],fun x y => by simp only [mul_add,hv.2.2.1],
    fun z => hv.2.2.2.1 _,?_,?_,?_⟩
  · intro i j
    obtain ⟨p,hp⟩ := hv.2.2.2.2.1 i j
    exact ⟨p.comp (Polynomial.C a * Polynomial.X),by simp [hp,Polynomial.eval_comp]⟩
  · obtain ⟨p,hp⟩ := hv.2.2.2.2.2.1
    exact ⟨MvPolynomial.C a⁻¹ * p,fun z => by
      rw [map_mul,MvPolynomial.eval_C,hp,inv_mul_cancel_left₀ ha]⟩
  intro t z
  rw [hv.2.2.2.2.2.2,mul_left_comm]

theorem reductive_pair (hr : GeomReductive (neutral B)) (hu : RootMap T (neutral B) b u) :
    ∃ (v : ℂ → GLPoints m ℂ) (φ : RankOne →* GLPoints m ℂ),
      RootMap T (neutral B) (-b) v ∧ (∀ z, φ (elementary z) = u z) ∧
        ∀ z, φ (negative z) = v z := by
  obtain ⟨v,a,hv,hs⟩ := reductive_triple
    Conjectures.GeneralizedRamanujan.SolvableNilpotentProducts
    Conjectures.GeneralizedRamanujan.UnipotentIrreducible hr hu
  obtain ⟨φ,he,hf⟩ := triple_integrate hu hv hs
  have ha : a ≠ 0 := fun e => hs.h_ne_zero (by rw [e,zero_smul,lie_zero])
  exact ⟨_,φ,scaled_root hv ha,he,hf⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductivePair

section SourceIntrinsicFlip
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open Conjectures.GeneralizedRamanujan
theorem intrinsic_moves (b : SimpleIndex D) {a : Weight r}
    (hc : CorootOf D.target b.val a) (x : Weight r) :
    MovesWeight D x (x - pairing x a • b.val) := by
  obtain ⟨u,h⟩ := b.property.1
  have hu := root_enlarge D.definedBorel.1 h
  obtain ⟨v,φ,hv,he,hf⟩ := reductive_pair D.red hu
  exact pair_moves_weight b.property hc φ he hf hu hv x

theorem intrinsic_reduced (D : BasedDual G B r) : ReducedSimpleRays D := by
  intro b k hx
  obtain ⟨w,hw⟩ := borel_is_root hx
  cases k with
  | zero => exact (hw.1 (zero_smul _ _)).elim
  | succ k =>
    by_contra hn
    obtain ⟨u,h⟩ := b.property.1
    have hu := root_enlarge D.definedBorel.1 h
    obtain ⟨v,a,hv,hs⟩ := reductive_triple SolvableNilpotentProducts UnipotentIrreducible D.red hu
    exact multiple_impossible LoweredPrimitiveVanishing hu hv hs k (by omega) hw

theorem intrinsic_obtuse {x b : SimpleIndex D} (hne : x ≠ b)
    {a : Weight r} (hc : CorootOf D.target b.val a) : pairing x.val a ≤ 0 := by
  obtain ⟨u,h⟩ := b.property.1
  have hu := root_enlarge D.definedBorel.1 h
  obtain ⟨v,φ,hv,he,hf⟩ := reductive_pair D.red hu
  obtain ⟨w,hw⟩ := borel_is_root x.property.1
  exact pair_obtuse φ he hf hu hv hc hw (distinct_commute (borel_signs D) hne hw hv)

theorem intrinsic_flip (b : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target b.val a) :
    Set.MapsTo (rootFlip b.val a) (rootWeights D) (rootWeights D) := by
  rintro x ⟨u,hu⟩
  obtain ⟨g,_,hg⟩ := move_root hu (reflection_ne_zero hc.1 hu.1) (intrinsic_moves b hc x)
  exact ⟨_,hg⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceIntrinsicFlip

section SourceIntrinsicCoroot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem intrinsic_dot 
    (b : SimpleIndex D) {a x : Weight r} (hc : CorootOf D.target b.val a)
    (hx : x ∈ rootWeights D) :
    pairing x a * rootDot D b.val b.val = 2 * rootDot D x b.val := by
  have e := rootDot_invariant (intrinsic_flip b hc) (rootFlip_involutive hc.1)
    hx (borel_is_root b.property.1)
  have he : rootFlip b.val a b.val = -b.val := by
    change b.val - pairing b.val a • b.val = -b.val
    rw [hc.1]; abel
  rw [he] at e
  change rootDot D (x - pairing x a • b.val) (-b.val) = _ at e
  rw [rootDot_flip] at e
  omega

theorem intrinsic_coroot 
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) {x : Weight r} (hx : BorelWeight D x) :
    ∃ (b : SimpleIndex D) (a : Weight r), CorootOf D.target b.val a ∧ 0 < pairing x a := by
  by_contra! h
  have hs (b : SimpleIndex D) : rootDot D b.val x ≤ 0 := by
    obtain ⟨a,ha⟩ := D.hasDualCoroot _ b.property
    have e := intrinsic_dot b ha (borel_is_root hx)
    have k := mul_nonpos_of_nonpos_of_nonneg (h b a ha) (rootDot_pos (borel_is_root b.property.1)).le
    rw [show rootDot D b.val x = rootDot D x b.val from
      Finset.sum_congr rfl fun _ _ => pairing_comm _ _]
    omega
  apply (rootDot_pos (borel_is_root hx)).not_ge
  exact borel_induction hh (P := fun y => rootDot D y x ≤ 0) hs
    (fun y z _ _ hy hz => by rw [rootDot_add]; exact add_nonpos hy hz) hx

theorem intrinsic_separator 
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) (b : SimpleIndex D) :
    ∃ l : Weight r →+ ℤ, l b.val = 0 ∧ ∀ c : SimpleIndex D, c ≠ b → 0 < l c.val := by
  obtain ⟨a,hc⟩ := D.hasDualCoroot _ b.property
  refine ⟨projectedHeight H b.val a,?_,fun c he => ?_⟩
  · change 2 * H b.val - pairing b.val a * H b.val = 0
    rw [hc.1,sub_self]
  change 0 < 2 * H c.val - pairing c.val a * H b.val
  have h := mul_nonpos_of_nonpos_of_nonneg (intrinsic_obtuse he hc) (hh _ b.property.1).le
  have k := hh _ c.property.1
  omega

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceIntrinsicCoroot

section SourceBasedGeneration
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

theorem intrinsic_positive 
    {H : Weight r →+ ℤ} (hh : PositiveHeight D H) {x : Weight r}
    (hx : BorelWeight D x) (hn : ¬ SimpleWeight D.target D.borel x)
    (b : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target b.val a) :
    BorelWeight D (x - pairing x a • b.val) := by
  obtain ⟨l,hb,hl⟩ := intrinsic_separator hh b
  have hp : 0 < l x := by
    rcases projected_ray_or_positive hh hb hl hx with h | ⟨_,n,rfl⟩
    · exact h
    rw [intrinsic_reduced D b n hx,one_smul] at hn
    exact (hn b.property).elim
  rcases borel_signs D _ (intrinsic_flip b hc (borel_is_root hx)) with h | h
  · exact h
  change BorelWeight D (-(x - pairing x a • b.val)) at h
  have k : 0 ≤ l (-(x - pairing x a • b.val)) :=
    (projected_ray_or_positive hh hb hl h).elim (fun e => e.le) (fun e => e.1.ge)
  simp only [map_neg,map_sub,map_zsmul,hb,smul_zero,sub_zero,neg_nonneg] at k
  exact (hp.not_ge k).elim

theorem intrinsic_step {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {x : Weight r} (hx : BorelWeight D x) (hn : ¬ SimpleWeight D.target D.borel x) :
    ∃ (b : SimpleIndex D) (a : Weight r), CorootOf D.target b.val a ∧
      heightLt H (x - pairing x a • b.val) x := by
  obtain ⟨b,a,hc,hp⟩ := intrinsic_coroot hh hx
  refine ⟨b,a,hc,?_⟩
  have h := hh _ (intrinsic_positive hh hx hn b hc)
  unfold heightLt
  rw [abs_of_pos h,abs_of_pos (hh _ hx),map_sub,map_zsmul,smul_eq_mul]
  exact sub_lt_self _ (mul_pos hp (hh _ b.property.1))

theorem intrinsic_descent {H : Weight r →+ ℤ} (hh : PositiveHeight D H) :
    ReflectionDescent D (heightLt H) := by
  intro x hx hn hk
  rcases borel_signs D x hx with h | h
  · exact intrinsic_step hh h hn
  obtain ⟨b,a,hc,hlt⟩ := intrinsic_step hh h hk
  refine ⟨b,a,hc,?_⟩
  change |H (rootFlip b.val a (-x))| < |H (-x)| at hlt
  rw [map_neg,map_neg,map_neg,abs_neg,abs_neg] at hlt
  exact hlt

theorem based_orbit (D : BasedDual G B r) : SimpleOrbitCover D := by
  obtain ⟨H,hh⟩ := community_height D
  apply orbit_of_descent (heightLt H)
  intro x hx h k
  obtain ⟨b,a,hc,hl⟩ := intrinsic_descent hh x hx h k
  exact ⟨_,intrinsic_flip b hc hx,hl,intrinsic_moves b hc x⟩

theorem based_generation (D : BasedDual G B r) : wordSubgroup D = neutral B :=
  le_antisymm (simple_inside D) (based_orbit D).generates

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceBasedGeneration

section SourceFittingCut
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}

def RepStable (ρ : Γ →* Module.End ℂ V) (W : Submodule ℂ V) :=
  ∀ g : Γ, ∀ v ∈ W, ρ g v ∈ W

def repOn (h : RepStable ρ W) : Γ →* Module.End ℂ W where
  toFun g := (ρ g).restrict (h g)
  map_one' := by ext; simp
  map_mul' g k := by ext; simp

def traceCut (ρ : Γ →* Module.End ℂ V) (U : Submodule ℂ V) :=
  ∃ C : Module.End ℂ V, LinearMap.trace ℂ V C ≠ 0 ∧
    (∀ v, C v ∈ U) ∧ ∀ g, Commute C (ρ g)

theorem fitting_cut [FiniteDimensional ℂ V] (h : traceCut ρ U) (v : V) :
    ∃ L : Submodule ℂ V, L < ⊤ ∧ RepStable ρ L ∧ ∃ x ∈ L, x - v ∈ U := by
  obtain ⟨C,hc,hu,he⟩ := h
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp C.eventually_isCompl_ker_pow_range_pow
  have hd := hn (n+1) (by omega)
  refine ⟨LinearMap.ker (C^(n+1)),lt_top_iff_ne_top.mpr ?_,?_,?_⟩
  · intro htop
    have hx : IsNilpotent C := ⟨n+1,LinearMap.ker_eq_top.mp htop⟩
    exact hc (isNilpotent_iff_eq_zero.mp (LinearMap.isNilpotent_trace_of_isNilpotent hx))
  · intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    change (C^(n+1) * ρ g) x = 0
    rw [((he g).pow_left _).eq,mul_apply_eq_comp,hx,map_zero]
  have hv : v ∈ LinearMap.ker (C^(n+1)) ⊔ LinearMap.range (C^(n+1)) := by
    rw [hd.sup_eq_top]; trivial
  obtain ⟨x,hx,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨x,hx,by rw [pow_succ',mul_apply_eq_comp,show ∀ a b : V, a - (a+b) = -b by intros; abel]
                 exact U.neg_mem (hu _)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFittingCut

section SourceStableCutLift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}

def ReductionLaw (ρ : Γ →* Module.End ℂ V) :=
  ∀ (W : Submodule ℂ V) (h : RepStable ρ W) (N : Submodule ℂ W),
    (∀ g x, repOn h g x - x ∈ N) →
      (∀ g x, repOn h g x = x) ∨ traceCut (repOn h) N

theorem stable_cut_lift [FiniteDimensional ℂ V] (hr : ReductionLaw ρ)
    (v : V) (hw : RepStable ρ W) (hd : ∀ g x, x ∈ W → ρ g x - x ∈ U)
    (he : ∃ x ∈ W, x - v ∈ U) : ∃ x ∈ W, x - v ∈ U ∧ ∀ g, ρ g x = x := by
  induction W using (measure fun M : Submodule ℂ V => finrank ℂ M).wf.induction with
  | h W ih =>
    obtain ⟨x,hx,hv⟩ := he
    rcases hr W hw (U.comap W.subtype) (fun g y => hd g _ y.property) with h|h
    · exact ⟨x,hx,hv,fun g => congrArg Subtype.val (h g ⟨x,hx⟩)⟩
    obtain ⟨L,hl,hst,y,hy,hdiff⟩ := fitting_cut h ⟨x,hx⟩
    let A := L.map W.subtype
    have hle : A ≤ W := by
      rintro _ ⟨u,_,rfl⟩
      exact u.property
    have hlt : A < W := by
      refine lt_of_le_not_ge hle (fun h => hl.not_ge ?_)
      intro u _
      obtain ⟨t,ht,heq⟩ := h u.property
      exact (W.injective_subtype heq) ▸ ht
    have hs : RepStable ρ A := by
      rintro g _ ⟨u,hu,rfl⟩
      exact ⟨repOn hw g u,hst g u hu,rfl⟩
    have hstep : ∃ z ∈ A, z - v ∈ U := by
      refine ⟨y.val,⟨y,hy,rfl⟩,?_⟩
      have k : y.val - x ∈ U := hdiff
      simpa using U.add_mem k hv
    obtain ⟨z,hz,hk⟩ := ih A (Submodule.finrank_lt_finrank_of_lt hlt) hs
      (fun g u hu => hd g u (hle hu)) hstep
    exact ⟨z,hle hz,hk⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceStableCutLift

section SourceProjectionSpace
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}

def repConj (ρ : Γ →* Module.End ℂ V) : Γ →* Module.End ℂ (Module.End ℂ V) where
  toFun g := {
    toFun X := ρ g * X * ρ g⁻¹
    map_add' X Y := by rw [mul_add,add_mul]
    map_smul' c X := by simp }
  map_one' := by
    apply LinearMap.ext
    intro X
    change ρ 1 * X * ρ (1 : Γ)⁻¹ = X
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro X
    change ρ (g*h) * X * ρ (g*h)⁻¹ = ρ g * (ρ h * X * ρ h⁻¹) * ρ g⁻¹
    rw [mul_inv_rev,map_mul,map_mul]
    simp only [mul_assoc]

def projectingSpace (U : Submodule ℂ V) : Submodule ℂ (Module.End ℂ V) :=
  { carrier := {X | (∀ v, X v ∈ U) ∧ ∃ c : ℂ, ∀ v ∈ U, X v = c • v}, add_mem' := by
      rintro X Y ⟨hx,c,hc⟩ ⟨hy,d,hd⟩
      exact ⟨fun v => U.add_mem (hx v) (hy v),c+d,fun v hv => by
        rw [LinearMap.add_apply,hc v hv,hd v hv,add_smul]⟩
    zero_mem' := ⟨fun _ => U.zero_mem,0,by simp⟩
    smul_mem' := by
      rintro c X ⟨hx,d,hd⟩
      exact ⟨fun v => U.smul_mem _ (hx v),c*d,fun v hv => by
        rw [LinearMap.smul_apply,hd v hv,mul_smul]⟩ }

def killsSpace (U : Submodule ℂ V) : Submodule ℂ (Module.End ℂ V) :=
  { carrier := {X | ∀ v ∈ U, X v = 0}, add_mem' := fun h k v hv => by rw [LinearMap.add_apply,h v hv,k v hv,add_zero]
    zero_mem' := fun _ _ => rfl
    smul_mem' := fun c _ h v hv => by rw [LinearMap.smul_apply,h v hv,smul_zero] }

theorem rep_inverse (ρ : Γ →* Module.End ℂ V) (g : Γ) (x : V) :
    ρ g (ρ g⁻¹ x) = x := by
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]; rfl

theorem repConj_scalar (hs : RepStable ρ U) {X : Module.End ℂ V} {c : ℂ}
    (h : ∀ v ∈ U, X v = c • v) (g : Γ) (v : V) (hv : v ∈ U) :
    repConj ρ g X v = c • v := by
  change ρ g (X (ρ g⁻¹ v)) = _
  rw [h _ (hs g⁻¹ v hv),map_smul,rep_inverse]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceProjectionSpace

section SourceReductionComplement
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}

theorem stable_projection [FiniteDimensional ℂ V] (hs : RepStable ρ U)
    (h : ReductionLaw (repConj ρ)) :
    ∃ P : Module.End ℂ V, (∀ v, P v ∈ U) ∧ (∀ v ∈ U, P v = v) ∧
      ∀ g, repConj ρ g P = P := by
  have hw : RepStable (repConj ρ) (projectingSpace U) := by
    rintro g X ⟨hx,c,hc⟩
    exact ⟨fun v => hs g _ (hx (ρ g⁻¹ v)),c,repConj_scalar hs hc g⟩
  have hd (g : Γ) (X : Module.End ℂ V) (hX : X ∈ projectingSpace U) : repConj ρ g X - X ∈ killsSpace U := by
    obtain ⟨_,c,hc⟩ := hX
    intro v hv
    rw [LinearMap.sub_apply,repConj_scalar hs hc g v hv,hc v hv,sub_self]
  obtain ⟨P,hp,he⟩ := Averaging.lin_projection U
  have hP : P ∈ projectingSpace U := ⟨hp,1,fun v hv => by rw [one_smul,he _ hv]⟩
  obtain ⟨Q,hq,hk,hg⟩ := stable_cut_lift h P hw hd ⟨P,hP,by simp⟩
  refine ⟨Q,hq.1,fun v hv => ?_,hg⟩
  have k : (Q-P) v = 0 := hk v hv
  rwa [LinearMap.sub_apply,he v hv,sub_eq_zero] at k

theorem complement_of_reduction [FiniteDimensional ℂ V] (hs : RepStable ρ U)
    (h : ReductionLaw (repConj ρ)) :
    ∃ W : Submodule ℂ V, IsCompl U W ∧ RepStable ρ W := by
  obtain ⟨P,hp,he,hg⟩ := stable_projection hs h
  refine ⟨LinearMap.ker P,⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩,?_⟩
  · intro x hx h0
    exact (he x hx).symm.trans h0
  · apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨P x,hp x,x - P x,by
      rw [LinearMap.mem_ker,map_sub,he _ (hp x),sub_self],add_sub_cancel _ _⟩
  intro g x hx
  have hh := congrArg (fun T : Module.End ℂ V => T (ρ g x)) (hg g)
  change ρ g (P (ρ g⁻¹ (ρ g x))) = P (ρ g x) at hh
  rw [show ρ g⁻¹ (ρ g x) = x by simp,
    LinearMap.mem_ker.mp hx,map_zero] at hh
  exact hh.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReductionComplement

section SourceCasimirCut
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
  {ρ : Γ →* Module.End ℂ V} {U W : Submodule ℂ V}

def TraceSpace (ρ : Γ →* Module.End ℂ V) :=
  ∃ S : Submodule ℂ (Module.End ℂ V), S ≠ ⊥ ∧ RepStable (repConj ρ) S ∧
    (∀ X ∈ S, (∀ Y ∈ S, LinearMap.trace ℂ V (X * Y) = 0) → X = 0) ∧
    ∀ N : Submodule ℂ V, (∀ g x, ρ g x - x ∈ N) → ∀ X ∈ S, ∀ v, X v ∈ N

theorem cut_of_space [FiniteDimensional ℂ V] (h : TraceSpace ρ)
    (hd : ∀ g x, ρ g x - x ∈ U) : traceCut ρ U := by
  obtain ⟨S,hs,hg,ht,hn⟩ := h
  obtain ⟨C,hc,hu,he⟩ := Conjectures.GeneralizedRamanujan.TraceCasimirOperator V S ht
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hs
  refine ⟨C,by rw [hc]; exact Nat.cast_ne_zero.mpr (finrank_pos (R := ℂ) (M := S)).ne',
    hu U (hn U hd),fun g => ?_⟩
  let u : (Module.End ℂ V)ˣ := ⟨ρ g,ρ g⁻¹,by rw [← map_mul,mul_inv_cancel,map_one],
    by rw [← map_mul,inv_mul_cancel,map_one]⟩
  apply he u
  intro X
  refine ⟨hg g X,fun hx => ?_⟩
  have hh := hg g⁻¹ (repConj ρ g X) hx
  rwa [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self] at hh

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceCasimirCut

section SourcePairAlgebra
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  {σ : (Fin 2 → inside G J) →* Module.End ℂ V}

def pairAlgebra (G J : Subgroup Aˣ) : Subalgebra ℂ ((Fin 2 → inside G J) → ℂ) :=
  (regularTuples G 2).map (AlgHom.pi (fun a : Fin 2 → inside G J =>
    Pi.evalAlgHom ℂ (fun _ : Fin 2 → G => ℂ) (fun i => (a i).val)))

def RationalPair (σ : (Fin 2 → inside G J) →* Module.End ℂ V) :=
  ∀ x : V, ∀ l : Dual ℂ V, (fun a => l (σ a x)) ∈ pairAlgebra G J

theorem pair_mem {f : (Fin 2 → inside G J) → ℂ} :
    f ∈ pairAlgebra G J ↔ ∃ p : regularTuples G 2, ∀ a : Fin 2 → inside G J,
      p.val (fun i => (a i).val) = f a := by
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨p,hp⟩,fun _ => rfl⟩
  · rintro ⟨p,hp⟩
    exact ⟨p.val,p.property,funext hp⟩

theorem pair_inv {f : (Fin 2 → inside G J) → ℂ} (hf : f ∈ pairAlgebra G J) :
    (fun a => f a⁻¹) ∈ pairAlgebra G J := by
  obtain ⟨p,hp⟩ := pair_mem.mp hf
  refine pair_mem.mpr ⟨⟨p.val ∘ (fun x => x⁻¹),?_⟩,fun a => hp a⁻¹⟩
  rw [← p.property.choose_spec]
  exact regular_substitute (fun i => (RegularSlot.coord i).inv) _

theorem rational_on (hr : RationalPair σ) {W : Submodule ℂ V} (hs : RepStable σ W) :
    RationalPair (repOn hs) := by
  obtain ⟨r,hr'⟩ := LinearMap.exists_leftInverse_of_injective W.subtype
    (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  intro x l
  have e : (fun a => l (repOn hs a x)) = fun a => (l.comp r) (σ a x.val) :=
    funext fun a => congrArg l (DFunLike.congr_fun hr' (repOn hs a x)).symm
  rw [e]
  exact hr x.val _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairAlgebra

section SourcePairConj
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
  {σ : (Fin 2 → inside G J) →* Module.End ℂ V}

variable [FiniteDimensional ℂ V]

def endRead (p : V × Dual ℂ V) : Dual ℂ (Module.End ℂ V) where
  toFun T := p.2 (T p.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

theorem endRead_span : Submodule.span ℂ (Set.range (endRead (V := V))) = ⊤ := by
  apply span_dual
  intro T h
  apply LinearMap.ext
  intro v
  let b := finBasis ℂ V
  have he : b.repr (T v) = 0 := by
    ext i
    exact h (v,b.coord i)
  exact b.repr.injective (he.trans (map_zero b.repr).symm)

theorem rational_conj (hr : RationalPair σ) : RationalPair (repConj σ) := by
  intro T l
  have hl : l ∈ Submodule.span ℂ (Set.range (endRead (V := V))) := by
    rw [endRead_span]; trivial
  induction hl using Submodule.span_induction with
  | mem m h =>
    obtain ⟨⟨v,k⟩,rfl⟩ := h
    let b := finBasis ℂ V
    change (fun a => k (σ a (T (σ a⁻¹ v)))) ∈ pairAlgebra G J
    have e : (fun a => k (σ a (T (σ a⁻¹ v)))) =
        ∑ i, (fun a => b.coord i (σ a⁻¹ v)) * (fun a => k (σ a (T (b i)))) := by
      funext a
      simpa only [Finset.sum_apply,Pi.mul_apply,map_sum,map_smul,smul_eq_mul,
        Basis.coord_apply] using congrArg (fun y => k (σ a (T y))) (b.sum_repr (σ a⁻¹ v)).symm
    rw [e]
    exact Subalgebra.sum_mem _ (fun i _ => mul_mem (pair_inv (hr v (b.coord i))) (hr _ k))
  | zero => exact (pairAlgebra G J).zero_mem
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul c u _ hu => exact (pairAlgebra G J).toSubmodule.smul_mem c hu

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePairConj
