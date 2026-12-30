import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangSequenceTransport

/-! # Lemma 4.31, S₁: named satisfaction queries and Sat transport

The query indexed by a bound-variable formula code and an internal real is
read through the existing coded satisfaction API at an actual graph `z ∘ f`.
Agreement of these queries gives transport of satisfiability, and the final
theorem packages this as the membership-level equality `Sat(U) = Sat(U,ψ)`.

The expanded Chang language itself is not defined here.  In particular, this
module does not assume that satisfaction is preserved and does not replace an
internal sequence by an external function.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u

section Queries

variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}
variable (I : 𝒞.Interpretation M)

/-- The named query `(a,f)` at a level coded by `c`.  Its witness is an actual
internal graph representing `z ∘ f`; satisfaction is read at that graph. -/
noncomputable def Jrw_chang_named_query_d
    (ω c U z a f : M.Domain) : Prop :=
  ∃ x, Fn0_d ω ω f ∧ Fn0_d ω U z ∧ Fn0_d ω U x ∧
    Cp0_d ω ω U f z x ∧ Satisfies_d I ω c a x

/-- The same indexed collection of named queries has the same truth values at
the two levels.  This is the only semantic agreement premise used below. -/
noncomputable def Jrw_chang_named_queries_agree_d
    (ω c c' U V z z' : M.Domain) : Prop :=
  ∀ a f, Jrw_chang_named_query_d I ω c U z a f ↔
    Jrw_chang_named_query_d I ω c' V z' a f

/-- Membership of `(a,x)` in the coded satisfaction set at one level. -/
noncomputable def Jrw_chang_sat_d
    (ω c U a x : M.Domain) : Prop :=
  Fn0_d ω U x ∧ Satisfies_d I ω c a x

/-- The coded set `Sat(U)` of formula-code/sequence pairs. -/
noncomputable def Jrw_chang_sat_pair_d
    (ω c U p : M.Domain) : Prop :=
  ∃ a x, KPair_d M p a x ∧ Jrw_chang_sat_d I ω c U a x

/-- The coded image `Sat(U,ψ)`: the source pair `(a,x)` belongs exactly when
the internally composed sequence `ψ ∘ x` satisfies `a` at the target level. -/
noncomputable def Jrw_chang_sat_pair_image_d
    (ω c' U V ψ p : M.Domain) : Prop :=
  ∃ a x x', KPair_d M p a x ∧ Fn0_d ω U x ∧
    Cp0_d ω U V x ψ x' ∧ Jrw_chang_sat_d I ω c' V a x'

end Queries

section Transport

variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Internal composition has a unique output graph. -/
theoremₛ jrw_chang_composition_unique_l
    {m U V a ψ x y : M.Domain}
    (ha : Fn0_d m U a)
    (hψ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V)
    (hx : Cp0_d m U V a ψ x)
    (hy : Cp0_d m U V a ψ y) : x = y := by
  refine hx.1.ext_l Z.1 hy.1 ?_
  intro i hi
  obtain_dep ⟨w, _hw, u, _hu, hiw, hwu, hiu⟩ := hx.2 i hi
  obtain_dep ⟨w', _hw', v, _hv, hiw', hw'v, hiv⟩ := hy.2 i hi
  have hww' : w' = w := ((fn0_function_l (ZF.modelsKP Z) ha).1.2 i w w' hiw hiw').symm
  subst w'
  have huv : u = v := hψ.1.2 w u v hwu hw'v
  subst v
  exact ⟨u, hiu, hiv⟩

/-- The named query evaluates to actual satisfaction at its composed graph. -/
theoremₛ jrw_chang_named_query_eval_l
    {ω U z f x c a : M.Domain}
    (hf : Fn0_d ω ω f)
    (hz : Fn0_d ω U z)
    (hx : Fn0_d ω U x)
    (hcomp : Cp0_d ω ω U f z x) :
    Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP Z)) ω c U z a f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a x := by
  constructor
  · rintro ⟨y, _hf', _hz', hy, hcy, hsat⟩
    have hxy : y = x :=
      jrw_chang_composition_unique_l Z hf (fn0_function_l (ZF.modelsKP Z) hz) hcy hcomp
    subst y
    exact hsat
  · intro hsat
    exact ⟨x, hf, hz, hx, hcomp, hsat⟩

/-- Common-index composition transports the actual value of one named query. -/
theoremₛ jrw_chang_named_query_transport_l
    {ω U V x z z' f x' c c' a : M.Domain}
    (hx : Fn0_d ω U x)
    (hz : Fn0_d ω U z)
    (hz' : Fn0_d ω V z')
    (hf : Fn0_d ω ω f)
    (hxcomp : Cp0_d ω ω U f z x)
    (hx' : Fn0_d ω V x')
    (hx'comp : Cp0_d ω ω V f z' x')
    (hquery : Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP Z)) ω c U z a f ↔
      Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP Z)) ω c' V z' a f) :
    Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a x ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c' a x' := by
  exact (jrw_chang_named_query_eval_l Z hf hz hx hxcomp).symm.trans
    (hquery.trans (jrw_chang_named_query_eval_l Z hf hz' hx' hx'comp))

/-- The same-index characterization uniquely determines the enumeration map. -/
theoremₛ jrw_chang_enumeration_map_unique_l
    {ω U V z z' ψ χ : M.Domain}
    (hz' : Fn0_d ω V z')
    (left_onto : ∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x z)
    (hψ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V)
    (hχ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) χ U V)
    (readψ : ∀ a b, Rd_entry_d a b ψ ↔ M.mem a U ∧
      ∃ i, M.mem i ω ∧ Rd_entry_d i a z ∧ Rd_entry_d i b z')
    (readχ : ∀ a b, Rd_entry_d a b χ ↔ M.mem a U ∧
      ∃ i, M.mem i ω ∧ Rd_entry_d i a z ∧ Rd_entry_d i b z') : ψ = χ := by
  have hψfn := fn0_of_function_l (ZF.modelsKP Z) hψ
  have hχfn := fn0_of_function_l (ZF.modelsKP Z) hχ
  refine hψfn.ext_l Z.1 hχfn ?_
  intro a ha
  obtain_dep ⟨i, hi, hia⟩ := (left_onto a).mp ha
  obtain_dep ⟨b, _hb, hib⟩ := hz'.2.1 i hi
  exact ⟨b, (readψ a b).mpr ⟨ha, i, hi, hia, hib⟩,
    (readχ a b).mpr ⟨ha, i, hi, hia, hib⟩⟩

/-- Round 85 least-index and common-index composition transport one internal
sequence once the shared named queries agree. -/
theoremₛ jrw_chang_sat_sequence_transport_l
    {ω U V x z z' ψ c c' a : M.Domain}
    (hω : M.IsOmega ω)
    (hx : Fn0_d ω U x)
    (hz : Fn0_d ω U z)
    (hz' : Fn0_d ω V z')
    (left_onto : ∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x z)
    (right_onto : ∀ y, M.mem y V ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i y z')
    (pattern : ∀ i j, M.mem i ω → M.mem j ω →
      ((∃ x, Rd_entry_d i x z ∧ Rd_entry_d j x z) ↔
        (∃ y, Rd_entry_d i y z' ∧ Rd_entry_d j y z')))
    (hψ : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V)
    (readψ : ∀ u v, Rd_entry_d u v ψ ↔ M.mem u U ∧
      ∃ i, M.mem i ω ∧ Rd_entry_d i u z ∧ Rd_entry_d i v z')
    (queries : Jrw_chang_named_queries_agree_d (kp_pair_l (ZF.modelsKP Z)) ω c c' U V z z') :
    ∃ f x', Fn0_d ω ω f ∧ Fn0_d ω V x' ∧
      Cp0_d ω ω U f z x ∧ Cp0_d ω U V x ψ x' ∧
      Cp0_d ω ω V f z' x' ∧
      (Jrw_chang_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c U a x ↔ Jrw_chang_sat_d (kp_pair_l (ZF.modelsKP Z)) ω c' V a x') := by
  obtain_dep ⟨f, hf, hxcomp, _hread⟩ :=
    jrw_sequence_index_real_l Z hω hx hz left_onto
  obtain_dep ⟨χ, x', hχ, readχ, hx'fn, hxχ, hx'comp⟩ :=
    jrw_sequence_index_real_transport_l Z hx hz hz' left_onto right_onto pattern hf hxcomp
  have hψχ : ψ = χ :=
    jrw_chang_enumeration_map_unique_l Z hz' left_onto hψ hχ.1.1 readψ readχ
  subst χ
  refine ⟨f, x', hf, hx'fn, hxcomp, hxχ, hx'comp, ?_⟩
  have hsat := jrw_chang_named_query_transport_l Z hx hz hz' hf hxcomp hx'fn hx'comp
    (queries a f)
  constructor
  · intro h
    exact ⟨hx'fn, hsat.mp h.2⟩
  · intro h
    exact ⟨hx, hsat.mpr h.2⟩

/-- Membership-level `Sat(U) = Sat(U,ψ)` for the actual same-index bijection.
This is the proof consumer of the named-query and sequence transport producers. -/
theoremₛ jrw_chang_sat_pair_transport_l
    {ω U V z z' c c' : M.Domain}
    (hω : M.IsOmega ω)
    (hz : Fn0_d ω U z)
    (hz' : Fn0_d ω V z')
    (left_onto : ∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x z)
    (right_onto : ∀ y, M.mem y V ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i y z')
    (pattern : ∀ i j, M.mem i ω → M.mem j ω →
      ((∃ x, Rd_entry_d i x z ∧ Rd_entry_d j x z) ↔
        (∃ y, Rd_entry_d i y z' ∧ Rd_entry_d j y z')))
    (queries : Jrw_chang_named_queries_agree_d (kp_pair_l (ZF.modelsKP Z)) ω c c' U V z z') :
    ∃ ψ, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V ∧
      (∀ a b, Rd_entry_d a b ψ ↔ M.mem a U ∧
        ∃ i, M.mem i ω ∧ Rd_entry_d i a z ∧ Rd_entry_d i b z') ∧
      ∀ p, Jrw_chang_sat_pair_d (kp_pair_l (ZF.modelsKP Z)) ω c U p ↔
        Jrw_chang_sat_pair_image_d (kp_pair_l (ZF.modelsKP Z)) ω c' U V ψ p := by
  obtain_dep ⟨ψ, hψ, readψ⟩ :=
    jrw_enumeration_map_l Z hz hz' left_onto right_onto pattern
  refine ⟨ψ, hψ, readψ, ?_⟩
  intro p
  constructor
  · rintro ⟨a, x, hpx, hsatL⟩
    obtain_dep ⟨_f, x', _hf, _hx'fn, _hxcomp, hxψ, _hx'comp, hsat⟩ :=
      jrw_chang_sat_sequence_transport_l Z hω hsatL.1 hz hz' left_onto right_onto pattern
        hψ.1.1 readψ queries (a := a)
    exact ⟨a, x, x', hpx, hsatL.1, hxψ, hsat.mp hsatL⟩
  · rintro ⟨a, x, x', hpx, hx, hxψ, hsatR⟩
    obtain_dep ⟨_f, y, _hf, _hyfn, _hxcomp, hyψ, _hycomp, hsat⟩ :=
      jrw_chang_sat_sequence_transport_l Z hω hx hz hz' left_onto right_onto pattern
        hψ.1.1 readψ queries (a := a)
    have hyx' : y = x' :=
      jrw_chang_composition_unique_l Z hx hψ.1.1 hyψ hxψ
    subst y
    exact ⟨a, x, hpx, hsat.mpr hsatR⟩

end Transport

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
