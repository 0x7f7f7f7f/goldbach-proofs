import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Spaces

/-
SPDX-License-Identifier: Apache-2.0

Countably many continuous binary patterns on a compact second countable
space, with the topology of pointwise convergence. A layer is obtained
by fixing a pattern.
-/

noncomputable section
namespace SplitGraph
open Set Topology Filter TopologicalSpace

theorem para (T : Type) [TopologicalSpace T] [RegularSpace T] [Nonempty T]
    [LindelofSpace T] : ParacompactSpace T := by
  classical
  constructor
  intro α s op cv
  have ex : ∀ x : T, ∃ a, x ∈ s a := by
    intro x
    exact mem_iUnion.mp (cv.symm ▸ mem_univ x)
  choose a ha using ex
  have little (x : T) : ∃ V : Set T, IsOpen V ∧ x ∈ V ∧ closure V ⊆ s (a x) := by
    obtain ⟨V,o,b,c⟩ := isCompact_singleton.exists_isOpen_closure_subset
      ((op (a x)).mem_nhdsSet.mpr (singleton_subset_iff.mpr (ha x)))
    exact ⟨V,o,b (mem_singleton x),c⟩
  choose V ov xv hv using little
  obtain ⟨r,cr,hr⟩ := (isLindelof_univ (X := T)).elim_countable_subcover V ov
    (fun x _ => mem_iUnion.mpr ⟨x,xv x⟩)
  obtain ⟨x0⟩ : Nonempty T := inferInstance
  obtain ⟨x, xr, -⟩ := mem_iUnion₂.mp (hr (mem_univ x0))
  obtain ⟨e, rfl⟩ := cr.exists_eq_range ⟨x,xr⟩
  have covers : ∀ y : T, ∃ n, y ∈ V (e n) := by
    intro y
    obtain ⟨_, ⟨n,rfl⟩, hy⟩ := mem_iUnion₂.mp (hr (mem_univ y))
    exact ⟨n,hy⟩
  let t (n : ℕ) := s (a (e n)) \ ⋃ j ∈ Iio n, closure (V (e j))
  refine ⟨ℕ,t,fun n => (op _).sdiff ((finite_Iio n).isClosed_biUnion fun _ _ =>
    isClosed_closure),?_,?_,fun n => ⟨a (e n),sdiff_subset⟩⟩
  · apply eq_univ_of_forall
    intro y
    have cl : ∃ n, y ∈ closure (V (e n)) := (covers y).imp fun _ h => subset_closure h
    refine mem_iUnion.mpr ⟨Nat.find cl, hv _ (Nat.find_spec cl), ?_⟩
    intro h
    obtain ⟨i, lt, hi⟩ := mem_iUnion₂.mp h
    exact Nat.find_min cl lt hi
  · intro y
    obtain ⟨n, hy⟩ := covers y
    refine ⟨V (e n), (ov _).mem_nhds hy, (finite_Iic n).subset ?_⟩
    rintro i ⟨z, hz, hvz⟩
    change i ≤ n
    exact le_of_not_gt fun lt => hz.2 (mem_iUnion₂.mpr ⟨n,lt,subset_closure hvz⟩)

abbrev Bits := {v : K → Bool // Continuous v}

instance : Nonempty Bits := ⟨⟨fun _ => false,continuous_const⟩⟩

def pattern (v : Bits) : Clopens K :=
  ⟨v.val ⁻¹' {true}, (continuous_bool_rng true).mp v.property⟩

instance : Countable Bits := by
  let : Countable (Clopens K) := Clopens.countable_iff_secondCountable.mpr inferInstance
  have inj : Function.Injective pattern := by
    intro v w eq
    apply Subtype.ext
    funext p
    have h : v.val p = true ↔ w.val p = true :=
      show p ∈ pattern v ↔ p ∈ pattern w from eq ▸ Iff.rfl
    exact Bool.eq_iff_iff.mpr h
  exact inj.countable

abbrev Z := (ℝ × K) × Bits

theorem Z_layered : Layered Z := by
  obtain ⟨j,onto⟩ := exists_surjective_nat Bits
  let F (n : ℕ) : Set Z := {w | w.2 = j n}
  let : SigmaCompactSpace Bits := ⟨⟨fun n => {j n}, fun _ => isCompact_singleton,
    eq_univ_of_forall fun x => by obtain ⟨n,rfl⟩ := onto x; exact mem_iUnion.mpr ⟨n,rfl⟩⟩⟩
  refine ⟨inferInstance, para Z, F, eq_univ_of_forall ?_, fun n => ⟨?_,?_⟩⟩
  · intro z
    obtain ⟨n,e⟩ := onto z.2
    exact mem_iUnion.mpr ⟨n,e.symm⟩
  · exact isClosed_eq continuous_snd continuous_const
  · let back : (ℝ × K) → F n := fun v => ⟨(v,j n),rfl⟩
    have h : Function.LeftInverse back (fun w : F n => w.val.1) := by
      intro w
      exact Subtype.ext (Prod.ext rfl (show j n = w.val.2 from w.property.symm))
    exact (IsEmbedding.of_leftInverse h ((continuous_id.prodMk continuous_const).subtype_mk _)
      (continuous_fst.comp continuous_subtype_val)).metrizableSpace

end SplitGraph
