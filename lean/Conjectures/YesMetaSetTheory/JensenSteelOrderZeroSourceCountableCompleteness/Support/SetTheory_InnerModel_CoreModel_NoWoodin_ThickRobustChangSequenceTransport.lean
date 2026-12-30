import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustWitnessEnumerationMap

/-! # Lemma 4.31, S₁: least enumeration indices and their transport

This module constructs the internal real which indexes an arbitrary internal
sequence by a fixed onto enumeration.  The index is the least preimage at each
coordinate.  It then transports the resulting composition graph through the
actual same-index bijection constructed by `jrw_enumeration_map_l`.

The module stops before the semantics of the expanded Chang language.  In
particular, it does not identify elementary equivalence with satisfaction
transport. -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate_rule jrw_seq_entry := rd_entry0_sat_l

/-- A coordinate and an enumeration index have a common value. -/
set_predicate Jrw_sequence_preimage_d / Jrw_sequence_preimage_m
    (ω x z n j) in M :=
  ⟪∃ v, jrw_seq_entry(j, v, z) ∧ jrw_seq_entry(n, v, x)⟫

/-- `i` is the least enumeration index of the value of `x` at `n`. -/
set_predicate Jrw_sequence_index_edge_d / Jrw_sequence_index_edge_m
    (ω x z n i) in M :=
  ⟪∃ u, jrw_seq_entry(n, u, x) ∧ jrw_seq_entry(i, u, z) ∧
    ∀ j ∈ ω, j ∈ i → ¬ Jrw_sequence_preimage_d(ω, x, z, n, j)⟫

include Z in
/-- Every internal `ω`-sequence has a least-index representation by an actual
onto enumeration.  The returned graph is constructed internally by replacement;
no external selector or choice of preimages is used. -/
theoremₛ jrw_sequence_index_real_l
    {ω U x z : M.Domain}
    (hω : M.IsOmega ω)
    (hx : Fn0_d ω U x)
    (hz : Fn0_d ω U z)
    (z_onto : ∀ u, M.mem u U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i u z) :
    ∃ f, Fn0_d ω ω f ∧ Cp0_d ω ω U f z x ∧
      ∀ n i, Rd_entry_d n i f ↔
        M.mem n ω ∧ Jrw_sequence_index_edge_d ω x z n i := by
  obtainₛ f, hf, readf := ⟪n ∈ ω ↦ i ∈ ω |
    Jrw_sequence_index_edge_d(ω, x, z, n, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro n hn
    obtain_dep ⟨u, hu, hnu⟩ := hx.2.1 n hn
    obtain_dep ⟨i, hi, hiz⟩ := (z_onto u).mp hu
    obtainₛ allowed, readAllowed := ⟪j ∈ ω |
      Jrw_sequence_preimage_d(ω, x, z, n, j)⟫ via Z
    have nonempty : ∃ j, M.mem j allowed := by
      refine ⟨i, (readAllowed i).mpr ?_⟩
      exact ⟨hi, u, hiz, hnu⟩
    obtain_dep ⟨least, hleast, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
    obtain_dep ⟨_hleastω, v, hvz, hnv⟩ := (readAllowed least).mp hleast
    refine ⟨least, v, hnv, hvz, ?_⟩
    intro j hj hij hpre
    obtain_dep ⟨w, hjw, hnw⟩ := hpre
    exact minimal j ((readAllowed j).mpr ⟨hj, w, hjw, hnw⟩) hij
  case unique =>
    intro n _ i i' hi hi'
    obtain_dep ⟨u, hnu, hiu, hmin⟩ := hi
    obtain_dep ⟨v, hnv, hi'v, hmin'⟩ := hi'
    have huv : u = v := (fn0_function_l (ZF.modelsKP Z) hx).1.2 n u v hnu hnv
    subst v
    have hiω : M.mem i ω := (hz.bound_l hiu).1
    have hi'ω : M.mem i' ω := (hz.bound_l hi'v).1
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ((hω.isOrdinal (ZF.modelsKP Z)).mem hiω)
      ((hω.isOrdinal (ZF.modelsKP Z)).mem hi'ω) with
      heq | hii' | hi'i
    · exact heq
    · exact (hmin' i hiω hii' ⟨u, hiu, hnu⟩).elim
    · exact (hmin i' hi'ω hi'i ⟨u, hi'v, hnu⟩).elim
  case bound =>
    intro n i _ h
    obtain_dep ⟨u, _hnu, hiu, _hmin⟩ := h
    exact (hz.bound_l hiu).1
  have read (n i : M.Domain) : Rd_entry_d n i f ↔
      M.mem n ω ∧ Jrw_sequence_index_edge_d ω x z n i := readf n i
  refine ⟨f, fn0_of_function_l (ZF.modelsKP Z) hf, ?_, read⟩
  refine ⟨hx, ?_⟩
  intro n hn
  obtain_dep ⟨u, hu, hnu⟩ := hx.2.1 n hn
  obtain_dep ⟨i, hi, hni⟩ := hf.2.2 n hn
  obtain_dep ⟨_hn, v, hnv, hiv, _hmin⟩ := (read n i).mp hni
  have hvu : v = u := (fn0_function_l (ZF.modelsKP Z) hx).1.2 n v u hnv hnu
  subst v
  exact ⟨i, hi, u, hu, hni, hiv, hnu⟩

/-- The actual `jrw_enumeration_map_l` graph transports a least-index
representation to the target enumeration without changing the index real. -/
theoremₛ jrw_sequence_index_real_transport_l
    {ω U V x z z' f : M.Domain}
    (hx : Fn0_d ω U x)
    (hz : Fn0_d ω U z)
    (hz' : Fn0_d ω V z')
    (left_onto : ∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x z)
    (right_onto : ∀ y, M.mem y V ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i y z')
    (pattern : ∀ i j, M.mem i ω → M.mem j ω →
      ((∃ x, Rd_entry_d i x z ∧ Rd_entry_d j x z) ↔
        (∃ y, Rd_entry_d i y z' ∧ Rd_entry_d j y z')))
    (hf : Fn0_d ω ω f)
    (hxcomp : Cp0_d ω ω U f z x) :
    ∃ ψ x', M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V ∧
      (∀ a b, Rd_entry_d a b ψ ↔ M.mem a U ∧
        ∃ i, M.mem i ω ∧ Rd_entry_d i a z ∧ Rd_entry_d i b z') ∧
      Fn0_d ω V x' ∧ Cp0_d ω U V x ψ x' ∧
      Cp0_d ω ω V f z' x' := by
  obtain_dep ⟨ψ, hψ, readψ⟩ :=
    jrw_enumeration_map_l Z hz hz' left_onto right_onto pattern
  obtain_dep ⟨x', hx', hxψ⟩ :=
    jrw_transport_finite_support_l Z (fn0_function_l (ZF.modelsKP Z) hx) hψ.1.1
  have hx'fn : Fn0_d ω V x' := fn0_of_function_l (ZF.modelsKP Z) hx'
  refine ⟨ψ, x', hψ, readψ, hx'fn, hxψ, ⟨hx'fn, ?_⟩⟩
  intro i hi
  obtain_dep ⟨w, hw, hiw⟩ := hf.2.1 i hi
  obtain_dep ⟨u, hu, hiu⟩ := hx.2.1 i hi
  obtain_dep ⟨v, hv, hwv⟩ := hz'.2.1 w hw
  have hwu := (hxcomp.value_l hf hz hiw).mp hiu
  have huv := (readψ u v).mpr ⟨hu, w, hw, hwu, hwv⟩
  have hiv := (hxψ.value_l hx (fn0_of_function_l (ZF.modelsKP Z) hψ.1.1) hiu).mpr huv
  exact ⟨w, hw, v, hv, hiw, hwv, hiv⟩

/-- End-to-end S₁ enumeration transport.  This is the direct consumer of the
least-index producer: every internal sequence is represented by `z ∘ f`, and
the actual same-index map sends that representation to `z' ∘ f`. -/
theoremₛ jrw_chang_sequence_transport_l
    {ω U V x z z' : M.Domain}
    (hω : M.IsOmega ω)
    (hx : Fn0_d ω U x)
    (hz : Fn0_d ω U z)
    (hz' : Fn0_d ω V z')
    (left_onto : ∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x z)
    (right_onto : ∀ y, M.mem y V ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i y z')
    (pattern : ∀ i j, M.mem i ω → M.mem j ω →
      ((∃ x, Rd_entry_d i x z ∧ Rd_entry_d j x z) ↔
        (∃ y, Rd_entry_d i y z' ∧ Rd_entry_d j y z'))) :
    ∃ f ψ x', Fn0_d ω ω f ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ U V ∧
      (∀ a b, Rd_entry_d a b ψ ↔ M.mem a U ∧
        ∃ i, M.mem i ω ∧ Rd_entry_d i a z ∧ Rd_entry_d i b z') ∧
      Fn0_d ω V x' ∧
      Cp0_d ω ω U f z x ∧ Cp0_d ω U V x ψ x' ∧
      Cp0_d ω ω V f z' x' := by
  obtain_dep ⟨f, hf, hxcomp, _hread⟩ :=
    jrw_sequence_index_real_l Z hω hx hz left_onto
  obtain_dep ⟨ψ, x', hψ, readψ, hx'fn, hxψ, hx'comp⟩ :=
    jrw_sequence_index_real_transport_l Z hx hz hz' left_onto right_onto pattern hf hxcomp
  exact ⟨f, ψ, x', hf, hψ, readψ, hx'fn, hxcomp, hxψ, hx'comp⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
