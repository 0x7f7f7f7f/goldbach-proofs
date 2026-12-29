import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverCountablePositiveRootFiniteWitnessSupport
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.Card.FiniteSequenceJoin

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_countable_root_component_finite_amalgamation_l
    {ω L V C' S PairPool c x y : M.Domain}
    (hw : M.IsOmega ω) (ωL : M.MemberSubset ω L)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (hc : M.mem c S)
    (hVC : M.MemberSubset V C')
    (hx : M.mem x V) (hy : M.mem y V)
    (pool : ∀ a b, M.mem a ω → M.mem b V → ∀ p,
      KPair_d M p a b → M.mem p PairPool) :
    ∃ n m b g k l, M.mem m ω ∧ Fn0_d m L b ∧ Fn0_d m V g ∧
      Fn0_d m C' g ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) c b n ∧ M.mem b S ∧
      M.mem k m ∧ M.mem l m ∧ k ≠ l ∧
      Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ M.MemberSubset g PairPool := by
  classical
  obtain_dep ⟨n, hn, fc⟩ := (supports c).mp hc
  have fcFn := fn0_of_function_l (ZF.modelsKP Z) fc
  obtain_dep ⟨o, ⟨z, _, hzo⟩, ho⟩ := hw.exists_ordinalOne_mem
  have hzO : M.mem z o := hzo.predecessor_mem
  have hoOrd : M.IsOrdinal o := (hw.isOrdinal (ZF.modelsKP Z)).mem ho
  have oz : M.IsOrdinal z := hoOrd.mem hzO
  obtainₛ f₀, f₀fn, f₀read := ⟪a ∈ o ↦ b ∈ V | b = x⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ f₁, f₁fn, f₁read := ⟪a ∈ o ↦ b ∈ V | b = y⟫ using (kp_pair_l (ZF.modelsKP Z))
  have f₀F := fn0_of_function_l (ZF.modelsKP Z) f₀fn
  have f₁F := fn0_of_function_l (ZF.modelsKP Z) f₁fn
  have f₀zx : Rd_entry_d z x f₀ := (f₀read z x).mpr ⟨hzO, rfl⟩
  have f₁zy : Rd_entry_d z y f₁ := (f₁read z y).mpr ⟨hzO, rfl⟩
  obtain_dep ⟨two, h, htwo, hadd, hfn, f₀res, f₁tail⟩ :=
    ZF.fseq_join_l (kp_pair_l (ZF.modelsKP Z)) Z hw ho ho (fn0_function_l (ZF.modelsKP Z) f₀F) (fn0_function_l (ZF.modelsKP Z) f₁F)
  have hF := fn0_of_function_l (ZF.modelsKP Z) hfn
  have hzx : Rd_entry_d z x h := ((f₀res.2 z x).mp f₀zx).2
  obtain_dep ⟨_, l₀, hl₀, hly₀⟩ := (f₁tail.2 z y).mp f₁zy
  have hl₀two : M.mem l₀ two :=
    (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) hoOrd hadd).mpr (Or.inr ⟨z, hzO, hl₀⟩)
  obtainₛ cN, cNfn, cNread := ⟪a ∈ n ↦ b ∈ V | b = x⟫ using (kp_pair_l (ZF.modelsKP Z))
  have cNF := fn0_of_function_l (ZF.modelsKP Z) cNfn
  obtain_dep ⟨m, g, hm, hmAdd, gfn, cNres, htail⟩ :=
    ZF.fseq_join_l (kp_pair_l (ZF.modelsKP Z)) Z hw hn htwo (fn0_function_l (ZF.modelsKP Z) cNF) (fn0_function_l (ZF.modelsKP Z) hF)
  have gF := fn0_of_function_l (ZF.modelsKP Z) gfn
  have hnOrd : M.IsOrdinal n := (hw.isOrdinal (ZF.modelsKP Z)).mem hn
  have htwoOrd : M.IsOrdinal two := (hw.isOrdinal (ZF.modelsKP Z)).mem htwo
  have hl₀Ord : M.IsOrdinal l₀ := htwoOrd.mem hl₀two
  have hzTwo : M.mem z two := by
    rcases ZF.ordinalAddition_left_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) hoOrd hadd with h | h
    · exact h ▸ hzO
    · exact htwoOrd.transitive o h z hzO
  obtain_dep ⟨_, k, hk, hkx⟩ := (htail.2 z x).mp hzx
  obtain_dep ⟨_, l, hl, hly⟩ := (htail.2 l₀ y).mp hly₀
  have hkm : M.mem k m :=
    (ZF.ordinalAddition_values_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) hnOrd oz htwoOrd hk hmAdd).mpr hzTwo
  have hlm : M.mem l m :=
    (ZF.ordinalAddition_values_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) hnOrd hl₀Ord htwoOrd hl hmAdd).mpr hl₀two
  have hzl₀ : z ≠ l₀ := by
    intro eq
    have hzMem : M.mem z l₀ := by
      rcases ZF.ordinalAddition_left_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) oz hl₀ with h | h
      · exact h ▸ hzO
      · exact hl₀Ord.transitive o h z hzO
    exact KP.mem_irrefl_d (ZF.modelsKP Z) l₀ (eq ▸ hzMem)
  have hkl : k ≠ l := by
    intro eq
    exact hzl₀ (ZF.ordinalAddition_right_injective Z (kp_pair_l (ZF.modelsKP Z)) hnOrd oz hl₀Ord hk (eq.symm ▸ hl))
  obtain_dep ⟨e, _, he⟩ := hw.1.1
  have heL : M.mem e L := ωL e he
  obtainₛ b, bfn, bread := ⟪a ∈ m ↦ v ∈ L |
    (a ∈ n ∧ Rd_entry_d(a, v, c)) ∨ (a ∉ n ∧ v = e)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a _
    by_cases ha : M.mem a n
    · obtain_dep ⟨v, hv, hav⟩ := fcFn.2.1 a ha
      exact ⟨v, Or.inl ⟨ha, hav⟩⟩
    · exact ⟨e, Or.inr ⟨ha, rfl⟩⟩
  case unique =>
    intro a _ v w hv hwv
    rcases hv with left | right <;> rcases hwv with left' | right'
    · exact (fn0_function_l (ZF.modelsKP Z) fcFn).1.2 a v w left.2 left'.2
    · exact (right'.1 left.1).elim
    · exact (right.1 left'.1).elim
    · exact right.2.trans right'.2.symm
  case bound =>
    intro a v _ hv
    rcases hv with ⟨_, hv⟩ | ⟨_, hv⟩
    · exact (fcFn.bound_l hv).2
    · subst v
      exact heL
  have bF := fn0_of_function_l (ZF.modelsKP Z) bfn
  have hnSub : M.MemberSubset n m := by
    rcases ZF.ordinalAddition_left_eq_or_mem Z (kp_pair_l (ZF.modelsKP Z)) htwoOrd hmAdd with h | h
    · intro a ha
      simpa [h] using ha
    · exact fun a ha => ((hw.isOrdinal (ZF.modelsKP Z)).mem hm).transitive n h a ha
  have hres : M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) c b n := by
    refine ⟨(fn0_function_l (ZF.modelsKP Z) fcFn).1.1, ?_⟩
    intro a v
    constructor
    · intro hac
      have ha : M.mem a n := (fcFn.bound_l hac).1
      exact ⟨ha, (bread a v).mpr ⟨hnSub a ha, Or.inl ⟨ha, hac⟩⟩⟩
    · rintro ⟨ha, hav⟩
      rcases ((bread a v).mp hav).2 with left | right
      · exact left.2
      · exact (right.1 ha).elim
  have hbS : M.mem b S := (supports b).mpr ⟨m, hm, fn0_function_l (ZF.modelsKP Z) bF⟩
  have hgPool : M.MemberSubset g PairPool := by
    intro p hp
    obtain_dep ⟨a, ha, v, hv, hav⟩ := gF.1 p hp
    exact pool a v (hw.transitive (ZF.modelsKP Z) m hm a ha) hv p hav
  exact ⟨n, m, b, g, k, l, hm, bF, gF, gF.mono_target_l hVC, hres, hbS,
    hkm, hlm, hkl, hkx, hly, hgPool⟩

private set_predicate Jrsa_root_value_d / jrsa_root_value_m
    (X Roots J i x) in M :=
  ⟪∃ r ∈ X, rd_entry0_sat_l(i, r, Roots) ∧ rd_entry0_sat_l(r, x, J)⟫

private theoremₛ jrsa_root_value_delta_l {d}
    (X Roots J i x : Term d) :
    (jrsa_root_value_m X Roots J i x).IsDelta0 := by
  exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

theoremₛ js_countable_root_value_table_l
    {ω κ Ksrc C' R' c' X V Roots J : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hX : M.mem X C') (hRoots : M.mem Roots C') (hJ : M.mem J C')
    (hV : M.mem V C')
    (roots : Fn0_d ω X Roots) (graph : Fn0_d X V J) :
    ∃ RootValues, M.mem RootValues C' ∧ Fn0_d ω V RootValues ∧
      ∀ i x, Rd_entry_d i x RootValues ↔
        ∃ r, M.mem r X ∧ Rd_entry_d i r Roots ∧ Rd_entry_d r x J := by
  let ρ : Env M 3 := ⟨Fin.cases J (Fin.cases Roots (fun _ => X)), fun _ => X⟩
  let φ : BinarySchema 3 := {
    code := closedₛ jrsa_root_value_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (i x : M.Domain) : φ.denote ρ i x ↔
      ∃ r, M.mem r X ∧ Rd_entry_d i r Roots ∧ Rd_entry_d r x J := by
    simp only [φ, schema_eval, jrsa_root_value_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ x, M.mem x V ∧ φ.denote ρ i x := by
    intro i hi
    obtain_dep ⟨r, hr, hir⟩ := roots.2.1 i hi
    obtain_dep ⟨x, hx, hrx⟩ := graph.2.1 r hr
    exact ⟨x, hx, (read i x).mpr ⟨r, hr, hir, hrx⟩⟩
  obtain_dep ⟨RootValues, hRootValues, hfn, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jrsa_root_value_delta_l ..)
      ρ (Fin.cases hJ (Fin.cases hRoots (fun _ => hX))) target.omega_mem hV total
  refine ⟨RootValues, hRootValues, hfn, ?_⟩
  intro i x
  constructor
  · intro hix
    exact (read i x).mp (spec i x hix)
  · rintro ⟨r, hr, hir, hrx⟩
    obtain_dep ⟨x', hx', hix'⟩ := hfn.2.1 i (roots.bound_l hir).1
    obtain_dep ⟨r', hr', hir', hr'x'⟩ := (read i x').mp (spec i x' hix')
    have eqr : r' = r := (fn0_function_l (ZF.modelsKP Z) roots).1.2 i r' r hir' hir
    subst r'
    have eqx : x' = x := (fn0_function_l (ZF.modelsKP Z) graph).1.2 r x' x hr'x' hrx
    subst x'
    exact hix'

private set_predicate Jrsa_component_value_d / jrsa_component_value_m
    (R FamilySpace Coords Families i y) in M :=
  ⟪∃ a ∈ R, ∃ F ∈ FamilySpace,
    rd_entry0_sat_l(i, a, Coords) ∧ rd_entry0_sat_l(i, F, Families) ∧
      rd_entry0_sat_l(a, y, F)⟫

private theoremₛ jrsa_component_value_delta_l {d}
    (R FamilySpace Coords Families i y : Term d) :
    (jrsa_component_value_m R FamilySpace Coords Families i y).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (?_))
  refine .conj (rd_entry0_delta_l ..) ?_
  exact .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theoremₛ js_countable_component_value_table_l
    {ω κ Ksrc C' R' c' R V FamilySpace Coords Families : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hR : M.mem R C') (hFamilySpace : M.mem FamilySpace C')
    (hCoords : M.mem Coords C') (hFamilies : M.mem Families C')
    (hV : M.mem V C')
    (coords : Fn0_d ω R Coords) (families : Fn0_d ω FamilySpace Families)
    (functions : ∀ i F, Rd_entry_d i F Families → Fn0_d R V F) :
    ∃ Components, M.mem Components C' ∧ Fn0_d ω V Components ∧
      ∀ i y, Rd_entry_d i y Components ↔
        ∃ a, M.mem a R ∧ ∃ F, M.mem F FamilySpace ∧
          Rd_entry_d i a Coords ∧ Rd_entry_d i F Families ∧ Rd_entry_d a y F := by
  let ρ : Env M 4 := ⟨Fin.cases Families (Fin.cases Coords
    (Fin.cases FamilySpace (fun _ => R))), fun _ => R⟩
  let φ : BinarySchema 4 := {
    code := closedₛ jrsa_component_value_m (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest }
  have read (i y : M.Domain) : φ.denote ρ i y ↔
      ∃ a, M.mem a R ∧ ∃ F, M.mem F FamilySpace ∧
        Rd_entry_d i a Coords ∧ Rd_entry_d i F Families ∧ Rd_entry_d a y F := by
    simp only [φ, schema_eval, jrsa_component_value_sat_l Z.1]
    rfl
  have total : ∀ i, M.mem i ω → ∃ y, M.mem y V ∧ φ.denote ρ i y := by
    intro i hi
    obtain_dep ⟨a, ha, hia⟩ := coords.2.1 i hi
    obtain_dep ⟨F, hF, hiF⟩ := families.2.1 i hi
    obtain_dep ⟨y, hy, hay⟩ := (functions i F hiF).2.1 a ha
    exact ⟨y, hy, (read i y).mpr ⟨a, ha, F, hF, hia, hiF, hay⟩⟩
  obtain_dep ⟨Components, hComponents, hfn, spec⟩ :=
    sc_uniform_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jrsa_component_value_delta_l ..)
      ρ (Fin.cases hFamilies (Fin.cases hCoords (Fin.cases hFamilySpace (fun _ => hR))))
      target.omega_mem hV total
  refine ⟨Components, hComponents, hfn, ?_⟩
  intro i y
  constructor
  · intro hiy
    exact (read i y).mp (spec i y hiy)
  · rintro ⟨a, ha, F, hF, hia, hiF, hay⟩
    obtain_dep ⟨y', hy', hiy'⟩ := hfn.2.1 i (coords.bound_l hia).1
    obtain_dep ⟨a', ha', F', hF', hia', hiF', ha'y'⟩ := (read i y').mp (spec i y' hiy')
    have eqa : a' = a := (fn0_function_l (ZF.modelsKP Z) coords).1.2 i a' a hia' hia
    subst a'
    have eqF : F' = F := (fn0_function_l (ZF.modelsKP Z) families).1.2 i F' F hiF' hiF
    subst F'
    have eqy : y' = y := (fn0_function_l (ZF.modelsKP Z) (functions i F hiF)).1.2 a y' y ha'y' hay
    subst y'
    exact hiy'

private set_predicate Jrsa_amalgamated_row_d / jrsa_amalgamated_row_m
    (ω L S V A' RootValues Components i g) in M :=
  ⟪∃ x ∈ V, ∃ y ∈ V,
    rd_entry0_sat_l(i, x, RootValues) ∧ rd_entry0_sat_l(i, y, Components) ∧
      x ∈ y ∧ y ∈ A' ∧
      ∃ b ∈ S, ∃ m ∈ ω, Fn0_d(m, V, g) ∧ Fn0_d(m, L, b) ∧
        ∃ k ∈ m, ∃ l ∈ m, k ≠ l ∧
          rd_entry0_sat_l(k, x, g) ∧ rd_entry0_sat_l(l, y, g)⟫

private theoremₛ jrsa_amalgamated_row_delta_l {d}
    (ω L S V A' RootValues Components i g : Term d) :
    (jrsa_amalgamated_row_m ω L S V A' RootValues Components i g).IsDelta0 := by
  refine .existsMem _ (.existsMem _ (?_))
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (rd_entry0_delta_l ..) ?_
  refine .conj (.mem ..) ?_
  refine .conj (.mem ..) ?_
  refine .existsMem _ (.existsMem _ (?_))
  refine .conj (fn0_delta_l ..) ?_
  refine .conj (fn0_delta_l ..) ?_
  refine .existsMem _ (.existsMem _ (?_))
  refine .conj (.neg (.atom ..)) ?_
  exact .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theoremₛ positive_root_component_support_relation_l
    {ω κ Ksrc C' R' c' L S V A' PairPool Cand₀
      X Roots J R FamilySpace Coords Families Supports Rows enum : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hw : M.IsOmega ω) (ωL : M.MemberSubset ω L)
    (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (supportRows : Fn0_d ω S Supports)
    (hL : M.mem L C') (hS : M.mem S C') (hV : M.mem V C')
    (hA' : M.mem A' C') (hCand₀ : M.mem Cand₀ C')
    (hX : M.mem X C') (hRoots : M.mem Roots C') (hJ : M.mem J C')
    (hR : M.mem R C') (hFamilySpace : M.mem FamilySpace C')
    (hCoords : M.mem Coords C') (hFamilies : M.mem Families C')
    (hVC : M.MemberSubset V C')
    (rootObjects : Fn0_d ω X Roots) (rootGraph : Fn0_d X V J)
    (familyCoords : Fn0_d ω R Coords) (familyGraphs : Fn0_d ω FamilySpace Families)
    (familyFunctions : ∀ i F, Rd_entry_d i F Families → Fn0_d R V F)
    (measure : ∀ i r a F x y,
      Rd_entry_d i r Roots → Rd_entry_d r x J →
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem x y)
    (mark : ∀ i a F y,
      Rd_entry_d i a Coords → Rd_entry_d i F Families →
      Rd_entry_d a y F → M.mem y A')
    (enumFn : Fn0_d ω Rows enum)
    (rootEnum : ∀ i r x,
      Rd_entry_d i r Roots → Rd_entry_d r x J → Rd_entry_d i x enum)
    (power : M.IsPowerSetOf Cand₀ PairPool)
    (pool : ∀ a b, M.mem a ω → M.mem b V → ∀ p,
      KPair_d M p a b → M.mem p PairPool) :
    ∃ supportRel W, M.mem supportRel C' ∧ M.mem W C' ∧
      (∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel) ∧
      (∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
        ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
          Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
          M.mem x y ∧ M.mem y A') ∧
      (∀ i x, M.mem i ω → Rd_entry_d i x enum →
        M.mem x W ∧ ∃ y, M.mem y W ∧ M.mem x y ∧ M.mem y A') := by
  obtain_dep ⟨RootValues, hRootValues, rootValues, rootRead⟩ :=
    js_countable_root_value_table_l Z target mc' hX hRoots hJ hV rootObjects rootGraph
  obtain_dep ⟨Components, hComponents, components, componentRead⟩ :=
    js_countable_component_value_table_l Z target mc' hR hFamilySpace hCoords hFamilies hV
      familyCoords familyGraphs familyFunctions
  let ρ : Env M 7 := ⟨Fin.cases Components (Fin.cases RootValues (Fin.cases A' (Fin.cases V
    (Fin.cases S (Fin.cases L (fun _ => ω)))))), fun _ => L⟩
  let φ : BinarySchema 7 := {
    code := closedₛ jrsa_amalgamated_row_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4)
      (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (i g : M.Domain) : φ.denote ρ i g ↔
      Jrsa_amalgamated_row_d ω L S V A' RootValues Components i g := by
    simp only [φ, schema_eval, jrsa_amalgamated_row_sat_l Z.1]
    rfl
  obtain_dep ⟨supportRel, hRel, _, spec⟩ :=
    sc_relation_source_l Z target.omega target.transitive mc' target.theory φ
      (by simp only [schema_read, φ]; exact jrsa_amalgamated_row_delta_l ..)
      ρ (Fin.cases hComponents (Fin.cases hRootValues (Fin.cases hA' (Fin.cases hV
        (Fin.cases hS (Fin.cases hL (fun _ => target.omega_mem)))))))
      target.omega_mem hCand₀
  have supportRead (i g : M.Domain) : Rd_entry_d i g supportRel ↔
      M.mem i ω ∧ M.mem g Cand₀ ∧
        Jrsa_amalgamated_row_d ω L S V A' RootValues Components i g := by
    exact (spec i g).trans (and_congr_right fun _ => and_congr_right fun _ => read i g)
  have total : ∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel := by
    intro i hi
    obtain_dep ⟨r, hr, hir⟩ := rootObjects.2.1 i hi
    obtain_dep ⟨x, hx, hrx⟩ := rootGraph.2.1 r hr
    obtain_dep ⟨a, ha, hia⟩ := familyCoords.2.1 i hi
    obtain_dep ⟨F, hF, hiF⟩ := familyGraphs.2.1 i hi
    obtain_dep ⟨y, hy, hay⟩ := (familyFunctions i F hiF).2.1 a ha
    have hix : Rd_entry_d i x RootValues := (rootRead i x).mpr ⟨r, hr, hir, hrx⟩
    have hiy : Rd_entry_d i y Components :=
      (componentRead i y).mpr ⟨a, ha, F, hF, hia, hiF, hay⟩
    have hxy : M.mem x y := measure i r a F x y hir hrx hia hiF hay
    have hyA' : M.mem y A' := mark i a F y hia hiF hay
    obtain_dep ⟨c, hc, hic⟩ := supportRows.2.1 i hi
    obtain_dep ⟨_, m, b, g, k, l, hm, hb, hgV, _, _, hbS, hkm, hlm, hkl, hkx, hly, hgPool⟩ :=
      js_countable_root_component_finite_amalgamation_l Z hw ωL supports hc hVC hx hy pool
    have hgCand₀ : M.mem g Cand₀ := (power g).mpr hgPool
    exact ⟨g, (supportRead i g).mpr ⟨hi, hgCand₀,
      x, hx, y, hy, hix, hiy, hxy, hyA', b, hbS, m, hm, hgV, hb,
      k, hkm, l, hlm, fun h => hkl (Z.1.eq_of_same_members k l h), hkx, hly⟩⟩
  have witness : ∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
      ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
        Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
        M.mem x y ∧ M.mem y A' := by
    intro i g _ hig
    obtain_dep ⟨x, _, y, _, hix, _, hxy, hyA', _, _, m, hm, hgV, _, k, _, l, _, _,
      hkx, hly⟩ := ((supportRead i g).mp hig).2.2
    obtain_dep ⟨r, _, hir, hrx⟩ := (rootRead i x).mp hix
    exact ⟨m, k, l, x, y, hm, hgV.mono_target_l hVC, hkx, hly,
      rootEnum i r x hir hrx, hxy, hyA'⟩
  obtain_dep ⟨W, hW, bounded⟩ :=
    positive_root_finite_support_range_bound_l Z target mc' enumFn hRel total witness
  exact ⟨supportRel, W, hRel, hW, total, witness, bounded⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
