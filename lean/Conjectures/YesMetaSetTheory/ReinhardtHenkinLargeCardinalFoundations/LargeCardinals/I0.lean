import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.EvenOrdinal
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.RelativeConstructible
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassEmbedding

namespace Reinhardt.LargeCardinals

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory
open Reinhardt.SetTheory.NBG

universe u

noncomputable def ordinalElement
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    {ordinal : M.Domain} (hOrdinal : M.IsOrdinal ordinal) :
    (rank.model hZF).Domain :=
  ⟨ordinal, rank.ordinal_mem_l hZF hOrdinal⟩

@[simp] theorem ordinalElement_val_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    {ordinal : M.Domain} (hOrdinal : M.IsOrdinal ordinal) :
    (ordinalElement rank hZF hOrdinal).val = ordinal :=
  rfl

def AmbientOrdinalBelow (M : Structure.{u}) (left right : M.Domain) : Prop :=
  M.IsOrdinal left ∧ M.IsOrdinal right ∧ M.mem left right

def MovesOrdinal
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    (j : ClassEmbedding (rank.model hZF) (rank.model hZF))
    (ordinal : M.Domain) : Prop :=
  M.IsOrdinal ordinal ∧
    ∃ source : (rank.model hZF).Domain,
      source.val = ordinal ∧
        ∃ image : (rank.model hZF).Domain,
          j.relation source image ∧ image.val ≠ ordinal

def IsLeastMovedOrdinal
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    (j : ClassEmbedding (rank.model hZF) (rank.model hZF))
    (critical : M.Domain) : Prop :=
  M.IsOrdinal critical ∧
    MovesOrdinal rank hZF j critical ∧
      ∀ ordinal, AmbientOrdinalBelow M ordinal critical →
        ¬ MovesOrdinal rank hZF j ordinal

def IsI0At
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) (ε : M.Domain) : Prop :=
  ∃ rank : VSuccRank I ε,
    ∃ j : ClassEmbedding (rank.model hZF) (rank.model hZF),
      j.Elementary ∧
        ∃ critical : M.Domain,
          IsLeastMovedOrdinal rank hZF j critical ∧
            AmbientOrdinalBelow M critical ε

def IsEvenI0At
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) (ε : M.Domain) : Prop :=
  IsEvenOrdinal I ε ∧ IsI0At I hZF ε

def I0 {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF) : Prop :=
  ∃ ε : M.Domain, IsEvenI0At I hZF ε

theorem limitOrdinal_isEvenOrdinal_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {lambda : M.Domain} (hLambda : M.IsLimitOrdinal lambda) :
    IsEvenOrdinal I lambda := by
  obtainₛ omega, hOmega := ⟪ωₛ[M]⟫
  obtain ⟨zero, hZero, hZeroMem⟩ := hOmega.1.1
  obtain ⟨one, hOneStep, hOneMem⟩ := hOmega.1.2 zero hZeroMem
  obtain ⟨two, hTwoStep, _⟩ := hOmega.1.2 one hOneMem
  have hOne : M.IsOrdinalOne one := ⟨zero, hZero, hOneStep⟩
  have hTwo : M.IsOrdinalTwo two := ⟨one, hOne, hTwoStep⟩
  have hAt : IsEvenOrdinalAt I two lambda lambda zero :=
    (evenOrdinalAt_zero_l hZF I hTwo hZero).mpr rfl
  exact ⟨omega, two, lambda, zero, hOmega, hTwo, hLambda, hZeroMem, hAt⟩

theorem ordinalElement_exists_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    {ordinal : M.Domain} (hOrdinal : M.IsOrdinal ordinal) :
    ∃ element : (rank.model hZF).Domain, element.val = ordinal :=
  ⟨ordinalElement rank hZF hOrdinal, rfl⟩

theorem criticalPoint_moved_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    (j : ClassEmbedding (rank.model hZF) (rank.model hZF))
    {critical : M.Domain}
    (hCritical : IsLeastMovedOrdinal rank hZF j critical) :
    ∃ source image : (rank.model hZF).Domain,
      source.val = critical ∧ j.relation source image ∧ image.val ≠ critical := by
  rcases hCritical.2.1 with ⟨_, source, hSource, image, hImage, hMoved⟩
  exact ⟨source, image, hSource, hImage, hMoved⟩

theorem below_criticalPoint_fixed_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    (j : ClassEmbedding (rank.model hZF) (rank.model hZF))
    {critical ordinal : M.Domain}
    (hCritical : IsLeastMovedOrdinal rank hZF j critical)
    (hBelow : AmbientOrdinalBelow M ordinal critical)
    {source image : (rank.model hZF).Domain}
    (hSource : source.val = ordinal) (hImage : j.relation source image) :
    image.val = ordinal := by
  apply Classical.byContradiction
  intro hMoved
  exact hCritical.2.2 ordinal hBelow
    ⟨hBelow.1, source, hSource, image, hImage, hMoved⟩

theorem below_criticalPoint_has_fixed_image_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    {I : 𝒞.Interpretation M} {ε : M.Domain}
    (rank : VSuccRank I ε) (hZF : M.Models ZF)
    (j : ClassEmbedding (rank.model hZF) (rank.model hZF))
    {critical ordinal : M.Domain}
    (hCritical : IsLeastMovedOrdinal rank hZF j critical)
    (hBelow : AmbientOrdinalBelow M ordinal critical) :
    ∃ source image : (rank.model hZF).Domain,
      source.val = ordinal ∧ j.relation source image ∧ image.val = ordinal := by
  let source := ordinalElement rank hZF hBelow.1
  obtain ⟨image, hImage⟩ := j.isFunction.total source
  exact ⟨source, image, rfl, hImage,
    below_criticalPoint_fixed_l rank hZF j hCritical hBelow rfl hImage⟩

theorem evenI0At_isOrdinal_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ε : M.Domain} (hEvenI0 : IsEvenI0At I hZF ε) : M.IsOrdinal ε :=
  evenOrdinal_isOrdinal_l hZF I hEvenI0.1

theorem evenI0At_witness_nontrivial_l
    {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
    {ε : M.Domain} (hEvenI0 : IsEvenI0At I hZF ε) :
    ∃ rank : VSuccRank I ε,
      ∃ j : ClassEmbedding (rank.model hZF) (rank.model hZF),
        ∃ critical : M.Domain,
          ∃ source image : (rank.model hZF).Domain,
            IsEvenOrdinal I ε ∧ j.Elementary ∧
              AmbientOrdinalBelow M critical ε ∧
              source.val = critical ∧ j.relation source image ∧ image.val ≠ critical := by
  rcases hEvenI0 with ⟨hEven, rank, j, hElementary, critical, hCritical, hBelow⟩
  obtain ⟨source, image, hSource, hImage, hMoved⟩ :=
    criticalPoint_moved_l rank hZF j hCritical
  exact ⟨rank, j, critical, source, image,
    hEven, hElementary, hBelow, hSource, hImage, hMoved⟩

end Reinhardt.LargeCardinals
