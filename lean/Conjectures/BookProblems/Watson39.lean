import Mathlib
import Conjectures.BookProblems.BookProblem502

/-!
Countable paracompactness and Watson's Problem 39.

S. Watson, Problems I wish I could Solve, Open Problems in Topology (1990),
Chapter 4, section 7, pp. 52–53, problems 39 and 40 (107 and 108).
C. H. Dowker, On countably paracompact spaces, Canad. J. Math. 3 (1951),
219–224, Theorem 4. We give an independent formalization of the
product implication using a countable family of open sets in the factor.
The space is supplied by the accepted Goldbach Book Problem 502 theorem.

The arbitrary-factor implication is the countable test associated with
Atsuji, see also Dan Ma, Extracting more information from Dowker's
theorem (2017), Thm. 3. A countable nondiscrete subspace is obtained
by adjoining one missing closure point. For context see Szeptycki,
Normality in products with a countable factor, Topology Appl. 157 (2010).
For prior formal work on the compact-product and sequence cases compare
Topology by Example (D. R. MacIver and contributors, Apache-2.0),
revision 1e7f54333f8358b27b7db9f3450ac65b00b5afd4, TinyBundle027 and
TinyBundle011. This development is independent.

The approved input preserves the credit of The Formal Conjectures Authors
(Apache-2.0, google-deepmind/formal-conjectures, Chapter27.lean,
revision 3bc39c3ca064f803f3c959ece04039846e6b3b33) for the statement
of Book Problem 502 (Tall and Watson in Szeptycki, Small Dowker spaces).
Watson 39 asks whether regular T1 para-Lindelöf spaces are countably
paracompact. The normal example below gives a negative answer.
-/

namespace WatsonCover

open Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Local finiteness is required of the refining cover, with no cardinality
bound imposed on that cover. -/
def CountablyParacompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), U.Countable → (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = univ ∧
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Finite

/-- A countable supply of open sets for simultaneous closed-set separation. -/
theorem openTests (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] :
    ∃ S : Set (Set Y), S.Countable ∧ (∀ U ∈ S, IsOpen U) ∧
      ∀ A B : Set Y, IsClosed A → IsClosed B → Disjoint A B →
        ∃ U ∈ S, A ⊆ U ∧ Disjoint (closure U) B := by
  classical
  obtain ⟨b,cb,_,hb⟩ := exists_countable_basis Y
  let : Countable b := cb.to_subtype
  let joinB (t : Finset b) := ⋃ i ∈ t, (i.val : Set Y)
  refine ⟨range joinB, countable_range _, ?_, ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact isOpen_biUnion fun i _ => hb.isOpen i.property
  intro A B cA cB d
  obtain ⟨G,H,oG,oH,aG,bH,gh⟩ := normal_separation cA cB d
  let T := {i : b // (i.val : Set Y) ⊆ G}
  let f : T → Set Y := fun i => i.val.val
  have cv : A ⊆ ⋃ i, f i := by
    intro y hy
    obtain ⟨U,u,yu,s⟩ := hb.exists_subset_of_mem_open (aG hy) oG
    exact mem_iUnion.mpr ⟨⟨⟨U,u⟩,s⟩,yu⟩
  obtain ⟨t,ht⟩ := cA.isCompact.elim_finite_subcover f
    (fun i => hb.isOpen i.val.property) cv
  let r := t.image (fun i : T => i.val)
  refine ⟨joinB r,mem_range_self _,?_,?_⟩
  · intro y hy
    obtain ⟨i,it,yi⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨i.val,Finset.mem_image_of_mem _ it,yi⟩
  · have sub : joinB r ⊆ Hᶜ := by
      intro y hy
      obtain ⟨j,jr,yj⟩ := mem_iUnion₂.mp hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp jr
      exact fun yh => disjoint_left.mp gh (i.property yj) yh
    exact disjoint_left.mpr fun _ h hb' =>
      (oH.isClosed_compl.closure_subset_iff.mpr sub h) (bH hb')

/-- The set of parameters for which the entire fibre lies in a given open. -/
def inside (A : Set (X × Y)) (U : Set Y) :=
  {x : X | ∀ y, (x,y) ∈ A → y ∈ U}

theorem open_inside [CompactSpace Y] {A : Set (X × Y)} {U : Set Y}
    (cA : IsClosed A) (oU : IsOpen U) : IsOpen (inside A U) := by
  have eq : inside A U = (Prod.fst '' (A ∩ Prod.snd ⁻¹' Uᶜ))ᶜ := by
    ext x
    constructor
    · rintro h ⟨⟨z,y⟩,⟨ha,hn⟩,rfl⟩
      exact hn (h y ha)
    · intro h y ha
      by_contra hy
      exact h ⟨(x,y),⟨ha,hy⟩,rfl⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ (cA.inter
    (oU.isClosed_compl.preimage continuous_snd))).isOpen_compl

/-- From a countable family of fibre tests to a separating open set
in the product. The refining family can be uncountable. -/
theorem normal_product [NormalSpace X] (cx : CountablyParacompact X)
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [SecondCountableTopology Y] : NormalSpace (X × Y) := by
  classical
  constructor
  intro A B cA cB d
  obtain ⟨S,cs,os,sep⟩ := openTests Y
  let good (U : Set Y) := inside A U ∩ inside B (closure U)ᶜ
  have cover : ⋃₀ (good '' S) = univ := by
    apply eq_univ_of_forall
    intro x
    let e (y : Y) := (x,y)
    have ce : Continuous e := continuous_const.prodMk continuous_id
    obtain ⟨U,u,a,b⟩ := sep (e ⁻¹' A) (e ⁻¹' B) (cA.preimage ce) (cB.preimage ce)
      (disjoint_left.mpr fun _ ha hb => disjoint_left.mp d ha hb)
    exact mem_sUnion.mpr ⟨good U,mem_image_of_mem good u,
      (fun y hy => a hy),fun y hy hu => disjoint_left.mp b hu hy⟩
  obtain ⟨V,vr,cv,lf⟩ := cx _ (cs.image good) (by
    rintro _ ⟨U,u,rfl⟩
    exact (open_inside cA (os U u)).inter
      (open_inside cB isClosed_closure.isOpen_compl)) cover
  let v (i : V) := i.val
  have hv : LocallyFinite v := by
    intro x
    obtain ⟨W,o,xw,f⟩ := lf x
    refine ⟨W,o.mem_nhds xw,?_⟩
    have a := f.preimage (f := v) Subtype.val_injective.injOn
    exact a.subset fun i h => ⟨i.property,h⟩
  have choose_test (i : V) : ∃ U ∈ S, v i ⊆ good U := by
    obtain ⟨_,⟨U,u,rfl⟩,r⟩ := (vr _ i.property).2
    exact ⟨U,u,r⟩
  choose U u hu using choose_test
  have full : ⋃ i, v i = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨W,w,xw⟩ := mem_sUnion.mp (cv.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨⟨W,w⟩,xw⟩
  obtain ⟨G,cg,og,hg⟩ := exists_iUnion_eq_closure_subset
    (u := v) (fun i => (vr _ i.property).1) hv.point_finite full
  let R (i : V) := G i ×ˢ U i
  have hr : LocallyFinite R :=
    (hv.preimage_continuous (continuous_fst : Continuous (Prod.fst : X × Y → X))).subset
      fun i _ h => hg i (subset_closure h.1)
  have ro : IsOpen (⋃ i, R i) :=
    isOpen_iUnion fun i => (og i).prod (os _ (u i))
  refine ⟨⋃ i, R i,(closure (⋃ i, R i))ᶜ,ro,isClosed_closure.isOpen_compl,?_,?_,?_⟩
  · rintro ⟨x,y⟩ ha
    obtain ⟨i,xi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, G i by rw [cg]; trivial)
    exact mem_iUnion.mpr ⟨i,xi,(hu i (hg i (subset_closure xi))).1 y ha⟩
  · rintro ⟨x,y⟩ hb h
    rw [hr.closure_iUnion] at h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    change (x,y) ∈ closure (G i ×ˢ U i) at hi
    rw [closure_prod_eq] at hi
    exact (hu i (hg i hi.1)).2 y hb hi.2
  · exact disjoint_left.mpr fun _ h hn => hn (subset_closure h)

/-- One countable set which is not closed in the second factor suffices.
No sequential convergence hypothesis on that factor is needed. -/
theorem of_normal_product [T1Space Y] [NormalSpace (X × Y)]
    {S : Set Y} (cs : S.Countable) (nc : ¬ IsClosed S) :
    CountablyParacompact X := by
  classical
  obtain ⟨p,hp,np⟩ : ∃ p ∈ closure S, p ∉ S := by
    by_contra! h
    exact nc ((Set.Subset.antisymm h subset_closure : closure S = S) ▸
      (isClosed_closure : IsClosed (closure S)))
  intro U cu ou cv
  let : Countable U := cu.to_subtype
  let : Countable S := cs.to_subtype
  obtain ⟨a,ia⟩ := Countable.exists_injective_nat U
  obtain ⟨b,ib⟩ := Countable.exists_injective_nat S
  have covered (x : X) : ∃ i : U, x ∈ i.val := by
    obtain ⟨W,w,h⟩ := mem_sUnion.mp (show x ∈ ⋃₀ U by rw [cv]; trivial)
    exact ⟨⟨W,w⟩,h⟩
  let F (j : S) := (⋃ i : U, ⋃ (_ : a i ≤ b j), (i.val : Set X))ᶜ
  have cf (j : S) : IsClosed (F j) :=
    (isOpen_iUnion fun i => isOpen_iUnion fun _ => ou _ i.property).isClosed_compl
  have lf : LocallyFinite F := by
    intro x
    obtain ⟨i,hi⟩ := covered x
    refine ⟨i.val,(ou _ i.property).mem_nhds hi,
      ((finite_Iio (a i)).preimage ib.injOn).subset ?_⟩
    rintro j ⟨z,hz,zi⟩
    exact lt_of_not_ge fun h => hz (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨h,zi⟩⟩)
  let D (j : S) := F j ×ˢ ({j.val} : Set Y)
  have ld : LocallyFinite D :=
    (lf.preimage_continuous (continuous_fst : Continuous (Prod.fst : X × Y → X))).subset
      fun j _ hz => hz.1
  have cd := ld.isClosed_iUnion (fun j => (cf j).prod isClosed_singleton)
  have dh : Disjoint (⋃ j, D j) (univ ×ˢ ({p} : Set Y)) := by
    apply disjoint_left.mpr
    rintro ⟨x,y⟩ h ⟨_,hy⟩
    obtain ⟨j,_,yj⟩ := mem_iUnion.mp h
    exact np (((show y = p from hy).symm.trans (show y = j.val from yj)).symm ▸ j.property)
  obtain ⟨G,H,og,oh,gd,hh,d⟩ := normal_separation cd (isClosed_univ.prod isClosed_singleton) dh
  let row (y : Y) := fun x : X => (x,y)
  have cr (y : Y) : Continuous (row y) := continuous_id.prodMk continuous_const
  let V (i : U) := i.val ∩ ⋂ j ∈ b ⁻¹' Iio (a i), row j.val ⁻¹' G
  refine ⟨range V,?_,eq_univ_of_forall ?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    refine ⟨(ou _ i.property).inter ?_,i.val,i.property,inter_subset_left⟩
    exact ((finite_Iio _).preimage ib.injOn).isOpen_biInter fun j _ => og.preimage (cr _)
  · intro x
    have some_index : ∃ n : ℕ, ∃ i : U, a i = n ∧ x ∈ i.val := by
      obtain ⟨i,h⟩ := covered x
      exact ⟨_,i,rfl,h⟩
    obtain ⟨i,hi,xi⟩ := Nat.find_spec some_index
    refine mem_sUnion.mpr ⟨V i,mem_range_self _,xi,mem_iInter₂.mpr ?_⟩
    intro j hj
    apply gd
    refine mem_iUnion.mpr ⟨j,?_,rfl⟩
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    obtain ⟨kj,xk⟩ := mem_iUnion.mp hk
    have il : a i ≤ a k := hi.trans_le (Nat.find_min' some_index ⟨k,rfl,xk⟩)
    exact (not_lt.mpr (il.trans kj)) hj
  · intro x
    have oc := oh.preimage (continuous_const.prodMk continuous_id :
      Continuous (fun y : Y => (x,y)))
    obtain ⟨y,yh,ys⟩ := mem_closure_iff.mp hp _ oc (hh ⟨mem_univ x,rfl⟩)
    let j : S := ⟨y,ys⟩
    refine ⟨row y ⁻¹' H, oh.preimage (cr y), yh,
      (((finite_Iic (b j)).preimage ia.injOn).image V).subset ?_⟩
    rintro _ ⟨⟨i,rfl⟩,z,⟨_,hz⟩,zh⟩
    refine ⟨i,?_,rfl⟩
    change a i ≤ b j
    exact le_of_not_gt fun h => disjoint_left.mp d (mem_iInter₂.mp hz j h) zh

/-- The exact product criterion for failure in a normal space. -/
theorem iff_obstruction (X : Type) [TopologicalSpace X] [NormalSpace X] :
    ¬ CountablyParacompact X ↔
      ∀ (Y : Type) (_ : TopologicalSpace Y), T1Space Y →
        (∃ S : Set Y, S.Countable ∧ ¬ IsClosed S) → ¬ NormalSpace (X × Y) := by
  constructor
  · rintro fail Y _ _ ⟨S,c,n⟩ _
    exact fail (of_normal_product (X := X) c n)
  · intro all cx
    apply all (OnePoint ℕ) inferInstance inferInstance _ (normal_product cx _)
    refine ⟨range (OnePoint.some : ℕ → OnePoint ℕ),countable_range _,?_⟩
    intro closed
    have h := OnePoint.denseRange_coe (OnePoint.infty : OnePoint ℕ)
    rw [closed.closure_eq] at h
    obtain ⟨i,e⟩ := h
    exact OnePoint.coe_ne_infty i e

end WatsonCover

namespace WatsonCover

def ParaLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
    ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
      ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable

/-- The very same space, with normality retained. -/
theorem watson : ∃ (X : Type) (_ : TopologicalSpace X),
    T4Space X ∧ ParaLindelof X ∧ ¬ CountablyParacompact X := by
  obtain ⟨X,t,⟨n,bad⟩,p⟩ := Conjectures.BookProblems.BookProblem502
  exact ⟨X,t,n,p,fun h => bad (normal_product h unitInterval)⟩

theorem regular_counterexample : ∃ (X : Type) (_ : TopologicalSpace X),
    (RegularSpace X ∧ T1Space X) ∧ ParaLindelof X ∧ ¬ CountablyParacompact X := by
  obtain ⟨X,t,_,p,d⟩ := watson
  exact ⟨X,t,⟨inferInstance,inferInstance⟩,p,d⟩

end WatsonCover

theorem Conjectures.BookProblems.Watson39 : (by
  classical
  let CP (X : Type) [TopologicalSpace X] : Prop :=
    ∀ U : Set (Set X), U.Countable → (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
      ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
        ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Finite
  let PL (X : Type) [TopologicalSpace X] : Prop :=
    ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = Set.univ →
      ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v ∧ ∃ u ∈ U, v ⊆ u) ∧ ⋃₀ V = Set.univ ∧
        ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ {v ∈ V | (v ∩ W).Nonempty}.Countable
  exact
    (∀ (X : Type) (_ : TopologicalSpace X), T4Space X →
      ((¬ CP X) ↔ (∀ (Y : Type) (_ : TopologicalSpace Y), T1Space Y →
        (∃ S : Set Y, S.Countable ∧ ¬ IsClosed S) → ¬ NormalSpace (X × Y)))) ∧
    ∃ (X : Type) (_ : TopologicalSpace X), T4Space X ∧ PL X ∧ ¬ CP X) := by
  exact ⟨fun X _ _ => WatsonCover.iff_obstruction X, WatsonCover.watson⟩
