import Conjectures.Bsd.PortErStripZeroFree.L009
import Conjectures.Bsd.PortErStripZeroFree.L012
import Conjectures.Bsd.PortErStripZeroFree.L021

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Categories/LimitCategory/TensorProduct.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Bridge CoverKernelCategory Formal MonoidalPreadditive

class Flat (T : Type) [SmallCategory T] [Preadditive T] [CoverKernelCategory T] [MonoidalCategory T] : Prop where
  cover (U : T) {E F : T} {c : E ⟶ F} : Cover c → Cover (U ◁ c)
  kernel (U : T) {E F : T} (f : E ⟶ F) : ∃ (K : T) (k : K ⟶ E), k ≫ f = 0 ∧ ∀ {S} (s : S ⟶ U ⊗ E), s ≫ U ◁ f = 0 → Within s (U ◁ k)
  iso {E F : T} (e : E ≅ F) : Cover e.hom

variable {T : Type} [SmallCategory T] [Preadditive T] [CoverKernelCategory T] [HasBinaryBiproducts T] [Nonempty T] [MonoidalCategory T] [SymmetricCategory T]
  [MonoidalPreadditive T] [Flat T] {E F R S P U : T} {M N M' N' Q : Formal T}

theorem CoverKernelCategory.Cover.right {c : E ⟶ F} (h : Cover c) (U : T) : Cover (c ▷ U) := by
  simpa using cover_comp (Flat.iso (β_ E U)) (cover_comp (Flat.cover U h) (Flat.iso (β_ U F)))

theorem CoverKernelCategory.Cover.tensor {c : E ⟶ F} {d : R ⟶ S} (h : Cover c) (k : Cover d) : Cover (c ⊗ₘ d) :=
  MonoidalCategory.tensorHom_def c d ▸ cover_comp (h.right _) (Flat.cover _ k)

theorem flat {f : F ⟶ E} {r : R ⟶ E} {a b} (e : el (free.map (U ◁ f)) a = el (free.map (U ◁ r)) b) :
    ∃ (K : T) (k : K ⟶ F), Within (k ≫ f) r ∧ ∃ y, el (free.map (U ◁ k)) y = a := by
  obtain ⟨K, k, z, H⟩ := Flat.kernel U (biprod.fst ≫ f + biprod.snd ≫ r)
  obtain ⟨y, h⟩ := (exact_map_free (by rw [← whiskerLeft_comp, z, MonoidalPreadditive.whiskerLeft_zero]) H
    (el (free.map (U ◁ biprod.inl)) a - el (free.map (U ◁ biprod.inr)) b)).1
    (by simp only [map_sub, ← elementMap_comp₂, ← Functor.map_comp, ← whiskerLeft_comp]; simp [e])
  refine ⟨K, k ≫ biprod.fst, ⟨_, _, -k ≫ biprod.snd, cover_id _, by simpa [add_eq_zero_iff_eq_neg] using z⟩, y, ?_⟩
  rw [whiskerLeft_comp, Functor.map_comp, elementMap_comp₂, h]; simp only [map_sub, ← elementMap_comp₂, ← Functor.map_comp, ← whiskerLeft_comp]; simp

abbrev Formal.tensor (M N : Formal T) : Formal T := ⟨biprod.fst ≫ M.r ▷ N.E + biprod.snd ≫ M.E ◁ N.r⟩

theorem Within.left {s : S ⟶ M.E} (h : Within s M.r) : Within (s ▷ N.E) (M.tensor N).r :=
  let ⟨_, c, u, h, e⟩ := h; ⟨_, _, u ▷ _ ≫ biprod.inl, h.right _, by simp [← comp_whiskerRight, e]⟩

theorem Within.right {s : S ⟶ N.E} (h : Within s N.r) : Within (M.E ◁ s) (M.tensor N).r :=
  let ⟨_, c, u, h, e⟩ := h; ⟨_, _, _ ◁ u ≫ biprod.inr, Flat.cover _ h, by simp [← whiskerLeft_comp, e]⟩

theorem exists_associator (M N Q : Formal T) : ∃ f : (M.tensor N).tensor Q ≅ M.tensor (N.tensor Q), Lifts f.hom (α_ _ _ _).hom := by
  refine exists_iso (M := (M.tensor N).tensor Q) (N := M.tensor (N.tensor Q)) (α_ _ _ _) ?_ ?_
  · conv => arg 1; simp only [Preadditive.add_comp, add_whiskerRight, comp_whiskerRight, Category.assoc, associator_naturality_left,
      associator_naturality_middle, associator_naturality_right]
    exact .add (.pre (.add (Within.refl.left (N := N.tensor Q)).pre.pre (Within.refl.left.right (N := N.tensor Q)).pre.pre))
      (Within.refl.right.right (N := N.tensor Q)).pre.pre
  · conv => arg 1; simp only [Preadditive.add_comp, whiskerLeft_add, whiskerLeft_comp, Category.assoc, associator_inv_naturality_left,
      associator_inv_naturality_middle, associator_inv_naturality_right]
    exact .add (Within.refl.left.left (M := M.tensor N)).pre.pre
      (.pre (.add (Within.refl.right.left (M := M.tensor N)).pre.pre (Within.refl.right (M := M.tensor N)).pre.pre))

theorem exists_braiding (M N : Formal T) : ∃ f : M.tensor N ≅ N.tensor M, Lifts f.hom (β_ _ _).hom := by
  have h (M N : Formal T) : Within ((M.tensor N).r ≫ (β_ _ _).hom) (N.tensor M).r := by
    conv => arg 1; simp
    exact .add Within.refl.right.pre.pre Within.refl.left.pre.pre
  exact exists_iso (M := M.tensor N) (N := N.tensor M) _ (h M N) (SymmetricCategory.braiding_swap_eq_inv_braiding M.E N.E ▸ h N M)

theorem exists_leftUnitor (M : Formal T) : ∃ f : (free.obj (𝟙_ T)).tensor M ≅ M, Lifts f.hom (λ_ M.E).hom :=
  exists_iso (M := .tensor ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩ M) (λ_ _) (by (conv => arg 1; simp); exact Within.refl.pre.pre)
    (by rw [leftUnitor_inv_naturality]; exact (Within.refl.right (M := ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩)).pre)

theorem exists_rightUnitor (M : Formal T) : ∃ f : M.tensor (free.obj (𝟙_ T)) ≅ M, Lifts f.hom (ρ_ M.E).hom :=
  exists_iso (M := M.tensor ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩) (ρ_ _) (by (conv => arg 1; simp); exact Within.refl.pre.pre)
    (by rw [rightUnitor_inv_naturality]; exact (Within.refl.left (N := ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩)).pre)

theorem exists_product (E F : T) : ∃ f : (free.obj E).tensor (free.obj F) ≅ free.obj (E ⊗ F), Lifts f.hom (𝟙 (E ⊗ F)) :=
  exists_iso (M := .tensor ⟨(0 : E ⟶ E)⟩ ⟨(0 : F ⟶ F)⟩) (N := ⟨0⟩) (.refl _) (by simp [Within.zero]) (by simp [Within.zero])

theorem exists_whisker (M : Formal T) (g : N ⟶ N') : ∃ h : M.tensor N ⟶ M.tensor N', ∀ {S P : T} (c : S ⟶ _) {d : P ⟶ _} {v},
    Takes g d v → Takes h (c ⊗ₘ d) (c ⊗ₘ v) := by
  obtain ⟨P, d, v, e, k⟩ := exists_takes g
  have epi U := (Flat.cover U e).epi
  obtain ⟨h, H⟩ := exists_desc (free.map (M.E ◁ d) ≫ (M.tensor N).gen) (free.map (M.E ◁ v) ≫ (M.tensor N').gen) fun x z => by
    obtain ⟨b, z⟩ := (exact_gen _ _).1 ((elementMap_comp₂ ..).symm.trans z)
    obtain ⟨a, l⟩ := elements_surjective_of_epi (free.map (M.R ◁ d)) (el (free.map biprod.fst) b)
    have ex {F} (d : P ⟶ F) := congrArg (fun f => el (free.map f) a) (whisker_exchange M.r d).symm
    simp only [Functor.map_comp, elementMap_comp₂] at ex
    obtain ⟨K, t, w, y, m⟩ := flat (f := d) (r := N.r) (a := x - el (free.map (M.r ▷ P)) a) (b := el (free.map biprod.snd) b) (by simp [← z, ex, l])
    have u := congrArg (el · y) (within_iff.1 (((k.pre t).within w).right (M := M)))
    have u' := congrArg (el · (el (free.map (M.R ◁ v)) a)) (within_iff.1 (Within.left (M := M) (N := N') .refl))
    simp only [elementMap_comp₂, elementMap_zero] at u'
    simpa [m, ex, u'] using u
  refine ⟨h, fun c d' v' k' => ?_⟩
  obtain ⟨_, s, t, e, l⟩ := cover_pull d' e
  have w : Within (s ≫ v' - t ≫ v) N'.r := within_iff.2 (by
    rw [Functor.map_sub, Preadditive.sub_comp, ← (k.pre t : _ = _), ← (k'.pre s : _ = _), l, sub_self])
  have w := within_iff.1 (w.right (M := M))
  simp only [MonoidalCategory.tensorHom_def]
  refine Takes.pre ((Flat.cover M.E e).epi.1 _ _ ?_) _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, l, ← sub_add_cancel (s ≫ v') (t ≫ v),
    whiskerLeft_add, Functor.map_add, Preadditive.add_comp, w]
  simp [← H]

theorem exists_tensorHom (f : M ⟶ M') (g : N ⟶ N') : ∃ h : M.tensor N ⟶ M'.tensor N', ∀ {S P : T} {c : S ⟶ _} {d : P ⟶ _} {u v},
    Takes f c u → Takes g d v → Takes h (c ⊗ₘ d) (u ⊗ₘ v) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨a', ha'⟩, b', hb'⟩ := (⟨exists_whisker M g, exists_braiding M N', exists_whisker N' f, exists_braiding N' M'⟩ : _ ∧ _ ∧ _ ∧ _)
  exact ⟨a ≫ b.hom ≫ a' ≫ b'.hom, fun h k => (ha _ k).comp ((hb.takes (BraidedCategory.braiding_naturality ..)).comp
    (((ha' _ h).pre _).comp (hb'.takes (by simp))))⟩

instance : MonoidalCategoryStruct (Formal T) where
  tensorObj := Formal.tensor
  tensorHom f g := (exists_tensorHom f g).choose
  whiskerLeft M _ _ g := (exists_tensorHom (𝟙 M) g).choose
  whiskerRight f N := (exists_tensorHom f (𝟙 N)).choose
  tensorUnit := free.obj (𝟙_ T)
  associator M N Q := (exists_associator M N Q).choose
  leftUnitor M := (exists_leftUnitor M).choose
  rightUnitor M := (exists_rightUnitor M).choose

variable {f : M ⟶ M'} {g : N ⟶ N'}

theorem Takes.tensor {c : S ⟶ _} {d : P ⟶ _} {u v} (h : Takes f c u) (k : Takes g d v) : Takes (f ⊗ₘ g) (c ⊗ₘ d) (u ⊗ₘ v) :=
  (exists_tensorHom f g).choose_spec h k

theorem Takes.left {d : P ⟶ _} {v} (M : Formal T) (k : Takes g d v) : Takes (M ◁ g) (M.E ◁ d) (M.E ◁ v) := by
  rw [← id_tensorHom M.E, ← id_tensorHom M.E]; exact Takes.id.tensor k

namespace Lifts

theorem tensor {u v} (h : Lifts f u) (k : Lifts g v) : Lifts (f ⊗ₘ g) (u ⊗ₘ v) :=
  Eq.trans (by rw [id_tensorHom_id, free.map_id]; exact (Category.id_comp _).symm) ((h.takes (Category.id_comp _)).tensor (k.takes (Category.id_comp _)))

theorem left {v} (k : Lifts g v) : Lifts (M ◁ g) (M.E ◁ v) := id_tensorHom M.E v ▸ tensor .id k
theorem right {u} (h : Lifts f u) : Lifts (f ▷ N) (u ▷ N.E) := tensorHom_id u N.E ▸ h.tensor .id
theorem assoc : Lifts (α_ M N Q).hom (α_ M.E N.E Q.E).hom := (exists_associator ..).choose_spec
theorem lunit : Lifts (λ_ M).hom (λ_ M.E).hom := (exists_leftUnitor _).choose_spec
theorem lifts_rightUnitor : Lifts (ρ_ M).hom (ρ_ M.E).hom := (exists_rightUnitor _).choose_spec

end Lifts

theorem Takes.natural {c : S ⟶ _} {d : P ⟶ _} {u v a a' b b' t} (e : Cover c) (h : Takes f c u) (k : Takes g d v) (ha : Lifts a a') (hb : Lifts b b')
    (l : c ≫ a' = t ≫ d) (m : u ≫ b' = t ≫ v) : f ≫ b = a ≫ g := (h.comp (hb.takes m)).ext e ((ha.takes l).comp (k.pre t))

instance : MonoidalCategory (Formal T) := .ofTensorHom
  (id_tensorHom_id := fun _ _ => (Lifts.tensor .id .id).ext .id (id_tensorHom_id ..))
  (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f f' g g' => by
    obtain ⟨⟨_, _, _, _, e, h, k⟩, _, _, _, _, e', h', k'⟩ := And.intro (exists_takes₂ f g) (exists_takes₂ f' g')
    exact ((h.tensor h').comp (k.tensor k')).ext (e.tensor e') ((h.comp k).tensor (h'.comp k')))
  (associator_naturality := fun f g h => by
    obtain ⟨⟨_, _, _, a, f⟩, ⟨_, _, _, b, g⟩, _, _, _, c, h⟩ := And.intro (exists_takes f) (And.intro (exists_takes g) (exists_takes h))
    exact ((f.tensor g).tensor h).natural ((a.tensor b).tensor c) (f.tensor (g.tensor h)) .assoc .assoc (associator_naturality ..) (associator_naturality ..))
  (leftUnitor_naturality := fun f => by
    obtain ⟨_, _, _, a, f⟩ := exists_takes f
    exact (f.left (𝟙_ _)).natural (Flat.cover _ a) f .lunit .lunit (leftUnitor_naturality _) (leftUnitor_naturality _))
  (rightUnitor_naturality := fun f => by
    obtain ⟨_, _, _, a, f⟩ := exists_takes f
    have e {E F : T} (c : E ⟶ F) : (c ⊗ₘ 𝟙 _) ≫ (ρ_ F).hom = (ρ_ E).hom ≫ c := by simp
    exact (f.tensor (.id (M := 𝟙_ _))).natural (a.tensor (cover_id _)) f .lifts_rightUnitor .lifts_rightUnitor (e _) (e _))
  (pentagon := fun _ _ _ _ => (Lifts.assoc.right.comp (.comp .assoc (.left .assoc))).ext (.comp .assoc .assoc) (pentagon ..))
  (triangle := fun _ _ => (Lifts.assoc.comp (.left .lunit)).ext (.right .lifts_rightUnitor) (triangle ..))

theorem Lifts.swap : Lifts (M := M ⊗ N) (N := N ⊗ M) (exists_braiding M N).choose.hom (β_ M.E N.E).hom := (exists_braiding M N).choose_spec

theorem Lifts.inv {f : M ≅ N} {e : M.E ≅ N.E} (h : Lifts f.hom e.hom) : Lifts f.inv e.inv := by
  rw [Lifts, Iso.comp_inv_eq, Category.assoc, (h : _ = _)]; simp

instance : SymmetricCategory (Formal T) :=
  have h {M M' N N' : Formal T} (f : M ⟶ M') (g : N ⟶ N') : (f ⊗ₘ g) ≫ (exists_braiding M' N').choose.hom = (exists_braiding M N).choose.hom ≫ (g ⊗ₘ f) := by
    obtain ⟨⟨_, _, _, a, f⟩, _, _, _, b, g⟩ := And.intro (exists_takes f) (exists_takes g)
    exact (f.tensor g).natural (a.tensor b) (g.tensor f) .swap .swap (BraidedCategory.braiding_naturality ..) (BraidedCategory.braiding_naturality ..)
  { braiding M N := (exists_braiding M N).choose
    braiding_naturality_right _ _ _ := h _
    braiding_naturality_left f _ := h f _
    hexagon_forward _ _ _ := (Lifts.assoc.comp (.comp .swap .assoc)).ext (.comp (.right .swap) (.comp .assoc (.left .swap))) (BraidedCategory.hexagon_forward ..)
    hexagon_reverse _ _ _ := (Lifts.assoc.inv.comp (.comp .swap (.inv .assoc))).ext (.comp (.left .swap) (.comp (.inv .assoc) (.right .swap)))
      (BraidedCategory.hexagon_reverse ..)
    symmetry _ _ := (Lifts.swap.comp .swap).ext .id (SymmetricCategory.symmetry ..) }

theorem Lifts.mul : Lifts (M := free.obj E ⊗ free.obj F) (exists_product E F).choose.hom (𝟙 (E ⊗ F)) := (exists_product E F).choose_spec

instance : (free (T := T)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := .refl _
      μIso E F := (exists_product E F).choose
      μIso_hom_natural_left f E := ((Lifts.map f).right.comp .mul).ext (.comp .mul (.map _)) (show f ▷ E ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ E by simp)
      μIso_hom_natural_right E f := ((Lifts.map f).left.comp .mul).ext (.comp .mul (.map _)) (show E ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ E ◁ f by simp)
      associativity E F G := (Lifts.mul.right.comp (.comp .mul (.map _))).ext (.comp .assoc (.comp (.left .mul) .mul))
        (show 𝟙 (E ⊗ F) ▷ G ≫ 𝟙 _ ≫ (α_ E F G).hom = (α_ E F G).hom ≫ E ◁ 𝟙 _ ≫ 𝟙 _ by simp)
      left_unitality E := Lifts.lunit.ext (.comp (.right .id) (.comp .mul (.map _))) (show (λ_ E).hom = 𝟙 (𝟙_ T) ▷ E ≫ 𝟙 _ ≫ (λ_ E).hom by simp)
      right_unitality E := Lifts.lifts_rightUnitor.ext (.comp (.left .id) (.comp .mul (.map _))) (show (ρ_ E).hom = E ◁ 𝟙 (𝟙_ T) ≫ 𝟙 _ ≫ (ρ_ E).hom by simp) }
  braided E F := (Lifts.mul.comp (.map _)).ext (.comp .swap .mul) (show 𝟙 _ ≫ (β_ E F).hom = (β_ E F).hom ≫ 𝟙 _ by simp)

instance : (tensorLeft M).PreservesZeroMorphisms := ⟨fun N N' =>
  (Lifts.left (v := 0) (by simp [Lifts])).ext (u' := 0) (by simp [Lifts]) MonoidalPreadditive.whiskerLeft_zero⟩

instance right_exact : PreservesFiniteColimits (tensorLeft M) := by
  suffices ∀ {N N'} (f : N ⟶ N'), PreservesColimit (parallelPair f 0) (tensorLeft M) from Functor.preservesFiniteColimits_of_preservesCokernels _
  intro N N' f
  obtain ⟨P, c, u, e, h⟩ := exists_takes f
  let r := biprod.fst ≫ N'.r + biprod.snd ≫ u
  have w : Within u r := ⟨_, _, biprod.inr, cover_id _, by simp [r]⟩
  obtain ⟨g, k⟩ := exists_gen_desc (M := N') (gen ⟨r⟩) ((within_iff (M := ⟨r⟩)).1 ⟨_, _, biprod.inl, cover_id _, by simp [r]⟩)
  have k : Lifts g (𝟙 _) := by simpa [Lifts]
  obtain ⟨z, ⟨l⟩⟩ := h.isCokernel e k w (by simp +contextual [r])
  obtain ⟨_, ⟨l'⟩⟩ := Takes.isCokernel (N := M.tensor N') (r := (M.tensor ⟨r⟩).r) (g := M ◁ g) (Flat.cover _ e) (h.left M)
    (whiskerLeft_id M.E N'.E ▸ k.left) (w.right (N := ⟨r⟩)) fun x a b => by
      have a₁ := free.map biprod.inl ≫= a
      have a₂ := free.map biprod.inr ≫= a
      simp only [← Functor.map_comp_assoc, Preadditive.comp_add, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, zero_comp, comp_zero, add_zero, zero_add] at a₁ a₂
      simp [r, a₁, a₂, b]
  exact preservesColimit_of_preserves_colimit_cocone l ((isColimitMapCoconeCoforkEquiv' _ z).symm l')

instance : PreservesFiniteLimits (tensorLeft (free.obj U)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft (free.obj U))
  have := (tensorLeft (free.obj U)).additive_of_preservesBinaryBiproducts
  suffices (tensorLeft (free.obj U)).PreservesMonomorphisms from
    have := (tensorLeft (free.obj U)).preservesHomology_of_preservesMonos_and_cokernels; Functor.preservesFiniteLimits_of_preservesHomology _
  refine ⟨fun {N N'} g _ => ?_⟩
  obtain ⟨P, d, v, e, k⟩ := exists_takes g
  suffices ∀ h : Formal.tensor ⟨(0 : U ⟶ U)⟩ N ⟶ .tensor ⟨(0 : U ⟶ U)⟩ N', Takes h (U ◁ d) (U ◁ v) → Mono h from this _ (k.left (free.obj U))
  refine fun h l => mono_iff.2 ((injective_iff_map_eq_zero _).2 fun x z => ?_)
  obtain ⟨x, rfl⟩ := have := (Flat.cover U e).epi; elements_surjective_of_epi (free.map (U ◁ d) ≫ (Formal.tensor ⟨(0 : U ⟶ U)⟩ N).gen) x
  rw [← elementMap_comp₂, Category.assoc, (l : _ = _), elementMap_comp₂] at z
  obtain ⟨b, z⟩ := (exact_gen _ _).1 z
  obtain ⟨K, t, w, y, rfl⟩ := flat (f := v) (r := N'.r) (a := x) (b := el (free.map biprod.snd) b) (by simp [← z])
  have w : Within (t ≫ d) N.r := within_iff.2 (zero_of_comp_mono g (by rw [Category.assoc]; exact Eq.trans (k.pre t) (within_iff.1 w)))
  simpa using congrArg (el · y) (within_iff.1 (w.right (M := ⟨(0 : U ⟶ U)⟩)))

end GaussianFoundations.Cat.Build
end
end

-- Slopes/Packing.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X X' : L.Sub ι} {Y Y' : L.Sub κ} {Ψ : L.Sub (ι ⊕ κ)} {Φ : L.Sub (ι ⊕ Unit)}
  {Q : L.Sub Unit}

namespace Packs
variable (p : Packs Ψ Q) (n : Neutral Ψ)
include p n

theorem neutral_base [Nonempty ι] : Neutral Q := by
  convert Neutral.comap (f := .pull fun _ => ()) (Neutral.map (f := .fst) n)
  rw [p.map_fst]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem scales (h : IsSubbundlePair X' X) (l : X ≤ Q.pow ι) : HarderNarasimhanLattice.Scales (hn 0) (hn 0) X' X (pack Ψ) 1 := by
  rw [show pack Ψ = Ψ.relImage from funext fun X => by rw [pack, inf_comm, relImage]]
  exact scales_relImage n h (fun x hx => (p.zero_iff (y := 0) (x := x) (by simpa using hx)).2 rfl ▸ zero_mem X') (p.map_fst ▸ l)

theorem ht_pack_of_le (h : Bdl X) (l : X ≤ Q.pow ι) : ht (pack Ψ X) = ht X := by simpa [p.pack_bot] using (p.scales n (isSubbundlePair_bot h) l).degree_eq

theorem ht_unpack (h : Bdl Y) : ht (unpack Ψ Y) = ht Y := by rw [← p.ht_pack_of_le n (Bdl.unpack n.1 h) (p.unpack_le Y), p.pack_unpack]

theorem alike_unpack (h : IsSubbundlePair Y' Y) : Alike Y' Y (unpack Ψ Y') (unpack Ψ Y) 1 := by
  simpa [p.pack_unpack] using (p.scales n ⟨Bdl.unpack n.1 h.1, Bdl.unpack n.1 h.2, unpack_mono h.3⟩ (p.unpack_le Y)).symm one_ne_zero

variable [Nonempty ι]

theorem ht_pack (h : Bdl X) (i : Indep X Q) : ht (pack Ψ X) = rk Q * ht X := by
  have q := p.neutral_base n
  rw [← p.pack_inf_base, p.ht_pack_of_le n (Bdl.inf h (Bdl.pow q.1)) inf_le_right, ht_inf_pow h q.1, q.2, mul_zero, add_zero]

theorem alike (h : IsSubbundlePair X' X) (i' : Indep X' Q) (i : Indep X Q) : Alike X' X (pack Ψ X') (pack Ψ X) (rk Q) := by
  have k := alike_inf_pow h (p.neutral_base n)
  simpa only [p.pack_inf_base, one_mul] using k.trans (p.scales n k.target inf_le_right).toAlike

theorem step_pack (h : IsSubbundlePair X' X) (i' : Indep X' Q) (i : Indep X Q) (a : ℝ) : step (pack Ψ X') (pack Ψ X) a = pack Ψ (step X' X a) := by
  have q := p.neutral_base n
  simpa only [hn_zero_step_eq_step, step_inf_pow h q a, p.pack_inf_base] using (p.scales n (alike_inf_pow h q).target inf_le_right).step_eq a

end Packs

namespace IsPacking
variable (p : IsPacking Φ) (n : Neutral Φ)
include p n

theorem ht_pack (h : Bdl X) (i : Indep X Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : ht (pack Φ X) = ht X / Nat.card ι := by
  have := p.nonempty
  rw [p.packs.ht_pack n h i.base, p.rk_base, inv_mul_eq_div]

theorem alike (h : IsSubbundlePair X' X) (i' : Indep X' Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (i : Indep X Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : Alike X' X (pack Φ X') (pack Φ X) (Nat.card ι)⁻¹ :=
  have := p.nonempty; p.rk_base ▸ p.packs.alike n h i'.base i.base

theorem h0_pack (h : IsSubbundlePair X' X) (w : ℝ) (i' : Indep X' Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (i : Indep X Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    h0 (pack Φ X') (pack Φ X) w = h0 X' X w / Nat.card ι := by rw [(p.alike n h).h0_eq, inv_mul_eq_div]

theorem step_pack (h : IsSubbundlePair X' X) (a : ℝ) (i' : Indep X' Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (i : Indep X Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    step (pack Φ X') (pack Φ X) a = pack Φ (step X' X a) := have := p.nonempty; p.packs.step_pack n h i'.base i.base a

variable [Nonempty κ] {X X' : L.Sub (κ × ι)}

theorem ht_packAlong (h : Bdl X) (i : Indep X Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) : ht (pack (packAlong κ Φ) X) = ht X / Nat.card ι := by
  have := p.nonempty
  rw [(p.along κ).ht_pack (Neutral.packAlong n) h i.base, p.rk_base, inv_mul_eq_div]

theorem alike_along (h : IsSubbundlePair X' X) (i' : Indep X' Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) (i : Indep X Φ := by (first | (with_reducible assumption) | (apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> (first | (with_reducible solve_by_elim (maxDepth := 2)) | (apply Indep.symm <;> apply Indep.of_apart <;> (focus (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) <;> apply Indep.apart <;> apply Indep.symm <;> (try (first | (with_reducible solve_by_elim (maxDepth := 2)) | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [On.indep_compl, On.indep, disjoint_compl_left])))))))) :
    Alike X' X (pack (packAlong κ Φ) X') (pack (packAlong κ Φ) X) (Nat.card ι)⁻¹ :=
  have := p.nonempty; p.rk_base ▸ (p.along κ).alike (Neutral.packAlong n) h i'.base i.base

end IsPacking
end GaussianFoundations
end
end

-- CurveSquare/Composition/LargeNumbers.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory
variable {T a b e ε : ℝ}

def soft (T u : ℝ) : ℝ := ‖(⟨u, T⟩ : ℂ)‖

theorem abs_le_soft (T u : ℝ) : |u| ≤ soft T u := Complex.abs_re_le_norm ⟨u, T⟩
theorem soft_sq (T u : ℝ) : soft T u ^ 2 = u ^ 2 + T ^ 2 := by rw [soft, Complex.sq_norm, Complex.normSq_mk]; ring
theorem soft_eq (T u : ℝ) : soft T u = √(u ^ 2 + T ^ 2) := Complex.norm_eq_sqrt_sq_add_sq _

theorem soft_add_le (T u d : ℝ) : soft T (u + d) ≤ soft T u + |d| := by
  convert norm_add_le (⟨u, T⟩ : ℂ) d using 2 <;> simp [soft]; congr; simp

theorem soft_le (p : 0 < T) (u d : ℝ) : soft T (u + d) ≤ soft T u + u / soft T u * d + min (2 * |d|) (d ^ 2 / T) := by
  have l : T ≤ soft T u := Complex.im_le_norm ⟨u, T⟩
  have q := p.trans_le l
  rw [← sub_le_iff_le_add', le_min_iff]; constructor
  · have : |u / soft T u * d| ≤ |d| := by
      rw [abs_mul, abs_div, abs_of_pos q]; exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one q).2 (abs_le_soft ..))
    linarith [soft_add_le T u d, (abs_le.1 this).1]
  · refine le_trans ?_ (div_le_div_of_nonneg_left (sq_nonneg d) p l)
    field_simp; nlinarith [soft_sq T u, soft_sq T (u + d), sq_nonneg (soft T u - soft T (u + d)), sq_nonneg d]

section
variable {m : Measure ℝ} [IsFiniteMeasure m]

theorem integrable_soft (i : Integrable (fun x => x) m) (T u : ℝ) : Integrable (fun x => soft T (u + x)) m :=
  ((integrable_const (soft T u)).add i.abs).mono' (by simp only [soft_eq]; fun_prop) (.of_forall fun x => (norm_norm _).trans_le (soft_add_le T u x))

def Steady (T : ℝ) (m : Measure ℝ) (a ε : ℝ) : Prop := ∀ u, ∫ x, soft T (u + x) ∂m ≤ m.real .univ * (soft T (u + a) + ε)

theorem eventually_steady (i : Integrable (fun x => x) m) (p : 0 < ε) : ∀ᶠ T in atTop, Steady T m (⨍ x, x ∂m) ε := by
  obtain rfl | _ := eq_zero_or_neZero m
  · simp [Steady]
  have z := integral_sub_average m fun x => x
  generalize ⨍ x, x ∂m = a at *
  have j : Integrable (fun x => x - a) m := i.sub (integrable_const a)
  have b {T : ℝ} (p : 0 < T) : ∀ᵐ x ∂m, ‖min (2 * |x - a|) ((x - a) ^ 2 / T)‖ ≤ 2 * |x - a| :=
    .of_forall fun x => (Real.norm_of_nonneg (by positivity)).trans_le (min_le_left ..)
  have t : Tendsto (fun T => ∫ x, min (2 * |x - a|) ((x - a) ^ 2 / T) ∂m) atTop (𝓝 (∫ x, min (2 * |x - a|) 0 ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun _ => by fun_prop) ((eventually_gt_atTop 0).mono fun _ => b) (j.abs.const_mul 2)
      (.of_forall fun x => tendsto_const_nhds.min (tendsto_const_nhds.div_atTop tendsto_id))
  filter_upwards [t.eventually_le_const (u := m.real .univ * ε) (by simp [p]), eventually_gt_atTop 0] with T l p u
  have k := (j.abs.const_mul 2).mono' (by fun_prop) (b p)
  have k' := (integrable_const (soft T (u + a))).add (j.const_mul ((u + a) / soft T (u + a)))
  refine (integral_mono (integrable_soft i T u) (k'.add k) fun x => by simpa using soft_le p (u + a) (x - a)).trans ?_
  rw [integral_add' k' k, integral_add' (integrable_const _) (j.const_mul _), integral_const, integral_const_mul, z, smul_eq_mul]; linarith

end

section
variable {L : Lin} [World L] {X X' Y Y' W W' : L.Sub Unit}

def Near (T : ℝ) (Y' Y : L.Sub Unit) (a e : ℝ) : Prop := ∀ u, h0 Y' Y u ≤ (rk Y - rk Y') * (soft T (u + a) + e)

theorem Near.top : Near T (⊥ : L.Sub Unit) ⊤ 0 0 := fun u => by
  simpa [h0_neutral] using ⟨(le_abs_self u).trans (abs_le_soft T u), norm_nonneg _⟩

theorem Near.mono (n : Near T Y' Y a e) (l : Y' ≤ Y) (p : 0 ≤ ε) : Near T Y' Y a (e + ε) :=
  fun u => (n u).trans (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.2 (rk_mono l)))

theorem Near.adds (n : Near T Y' Y a e) (p : Adds X' X Y' Y W' W) (s : Steady T (slopes X' X) b ε) : Near T W' W (a + b) (e + ε) := fun u => by
  have i := integrable_soft (integrable_slopes p.left) T (u + a)
  rw [p.h0_eq, p.rk_eq]
  refine (integral_mono_of_nonneg (.of_forall fun _ => h0_nonneg p.right _) ((i.add (integrable_const e)).const_mul (rk Y - rk Y'))
    (.of_forall fun x => (n _).trans_eq (by simp [add_rotate x]))).trans ?_
  have := mul_le_mul_of_nonneg_left (s (u + a)) (sub_nonneg.2 (rk_mono p.right.le))
  rw [integral_const_mul, integral_add' i (integrable_const e), integral_const, smul_eq_mul, ← slopes_univ p.left, ← add_assoc u]; linarith

theorem Near.h0_le (n : Near T Y' Y a e) (q : IsSubbundlePair Y' Y) : h0 Y' Y (-|a|) ≤ (rk Y - rk Y') * (|T| + e) :=
  (h0_mono q (neg_le_neg (le_abs_self a))).trans (by simpa [soft_eq, Real.sqrt_sq_eq_abs] using n (-a))

end

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] {p : ι → ℝ} {q c c' K : ℝ} {f : (ι → ℝ) → ℝ}

def walk (p : ι → ℝ) (s : ι → M) (g : M → ℝ) (x : M) : ℝ := ∑ i, p i * g (x + s i)

theorem walk_le (s : ι → M) (p₀ : 0 ≤ p) (sum : ∑ i, p i = q) (q₀ : 0 < q) (bdd : ∀ k ≥ 0, ∑ i, k i = q → f k ≤ K) (near : ∀ᶠ k in 𝓝 p, 0 ≤ k → f k ≤ c)
    (l : c < c') : ∀ᶠ n : ℕ in atTop, ∀ g, ∀ t ≥ 0, (∀ k ≥ 0, g ((n / q) • ∑ i, k i • s i) ≤ t * f k) → (walk p s)^[n] g 0 ≤ q ^ n * t * c' := by
  classical
  obtain ⟨D, D₀, maj⟩ : ∃ D ≥ 0, ∀ k ≥ 0, ∑ i, k i = q → f k ≤ c + D * ∑ i, (k i - p i) ^ 2 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 near
    refine ⟨|K - c| / δ ^ 2, by positivity, fun k k₀ e => ?_⟩
    obtain l | l := lt_or_ge (∑ i, (k i - p i) ^ 2) (δ ^ 2)
    · exact le_add_of_le_of_nonneg (h ((dist_pi_lt_iff hδ).2 fun i => abs_lt_of_sq_lt_sq
        ((Finset.single_le_sum (fun i _ => sq_nonneg (k i - p i)) (Finset.mem_univ i)).trans_lt l) hδ.le) k₀) (by positivity)
    · grw [← l, div_mul_cancel₀ _ (by positivity), ← le_abs_self]; linarith [bdd k k₀ e]
  filter_upwards [eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (D * q ^ 2)).eventually_le_const (sub_pos.2 l)] with n n₀ l g t t₀ h
  suffices k : ∀ N : ℕ, ∀ k : ι → ℝ, 0 ≤ k → ∑ i, k i + N * (q / n) = q →
      (walk p s)^[N] g ((n / q) • ∑ i, k i • s i) ≤ q ^ N * t * (c + D * (∑ i, (k i - (1 - N / n) * p i) ^ 2 + N * (q / n) ^ 2)) by
    have := k n 0 le_rfl (by simp; field_simp)
    simp [n₀.ne'] at this
    exact this.trans (by gcongr; rw [← le_sub_iff_add_le']; exact le_of_eq_of_le (by field_simp) l)
  intro N
  induction N with
  | zero => exact fun k k₀ e => (h k k₀).trans (by simpa using mul_le_mul_of_nonneg_left (maj k k₀ (by simpa using e)) t₀)
  | succ N ih =>
    intro k k₀ e
    let d i := k i - (1 - N / n) * p i
    have one j : (walk p s)^[N] g ((n / q) • ∑ i, k i • s i + s j) ≤
        q ^ N * t * (c + D * (∑ i, d i ^ 2 + (N + 1) * (q / n) ^ 2)) + q ^ N * t * D * (2 * q / n) * d j := by
      have := ih (k + Pi.single j (q / n)) (add_nonneg k₀ (Pi.single_nonneg.2 (by positivity))) (by simp [Finset.sum_add_distrib] at e ⊢; linarith)
      have e i : ((k + Pi.single j (q / n) : ι → ℝ) i - (1 - N / n) * p i) ^ 2 = d i ^ 2 + if i = j then 2 * q / n * d j + (q / n) ^ 2 else 0 := by
        split <;> simp [d, *]; ring
      simp only [e] at this
      simp [add_smul, Finset.sum_add_distrib, smul_smul, n₀.ne', q₀.ne'] at this
      linarith
    have v : ∑ i, d i ^ 2 + 2 / n * ∑ i, p i * d i ≤ ∑ i, (k i - (1 - (N + 1) / n) * p i) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => by simp only [d]; linear_combination sq_nonneg (p i / n)
    rw [Function.iterate_succ_apply']
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (one j) (p₀ j)).trans ?_
    simp only [mul_add (p _), mul_left_comm (p _) _ (d _), Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum, Nat.cast_succ]
    linear_combination mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ q ^ (N + 1) * t * D)

end GaussianFoundations.Rules.Compose
end
end

-- CurveSquare/Convexity/RiemannSumBoundsCost.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Convex
open Finset
variable {L : Lin} [World L] {A B P : ℕ → L.Sub Unit} {D Q X X' Y Y' : L.Sub Unit} {S : Set Site} {M : ℕ} {h : ℝ}

def cost (M : ℕ) (A : ℕ → L.Sub Unit) (X : L.Sub Unit) : ℝ := ∑ i ∈ range M, exc X (A i)

def count (M : ℕ) (P : ℕ → L.Sub Unit) (D X : L.Sub Unit) : ℝ := ∑ l ∈ range M, exc (X ⊓ P l) D

theorem cost_defect_nonneg₂ (M A) (X : L.Sub Unit) : 0 ≤ cost M A X := sum_nonneg fun _ _ => exc_nonneg ..
theorem count_nonneg (M P D) (X : L.Sub Unit) : 0 ≤ count M P D X := sum_nonneg fun _ _ => exc_nonneg ..
theorem cost_defect_mono₂ (M A) (l : X ≤ Y) : cost M A X ≤ cost M A Y := sum_le_sum fun _ _ => excess_mono₃ l le_rfl

theorem cost_defect_comparison (M A) (X X' : L.Sub Unit) : cost M A X - cost M A (X ⊓ X') = ∑ i ∈ range M, (exc X X' - exc (X ⊓ A i) X') := by
  rw [cost, cost, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm X X']; ring

theorem exc_eq_exc_inf_add_exc (l : Q ⊓ D ≤ X) : exc Q D = exc (Q ⊓ X) D + exc Q X := by
  simp only [excess_eq_rank_sub_rank_inf₂, inf_right_comm Q X, inf_eq_left.2 l]; ring

theorem excess_product (x : On S X) (x' : On S X') (y : On Sᶜ Y) (y' : On Sᶜ Y') : exc (X ⊓ Y) (X' ⊔ Y') = exc X X' * exc Y Y' := by
  have i {X Y : L.Sub Unit} (x : On S X := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (y : On Sᶜ Y := by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) : Indep X Y := On.indep_compl x y
  have e : X ⊓ Y ⊔ (X' ⊔ Y') = (Y' ⊔ (X ⊔ X') ⊓ (Y ⊔ Y')) ⊔ X' := by
    rw [Indep.sup_inf (i x) (i x'), Indep.inf_sup (i x y) (i x y')]; apply le_antisymm <;> order
  have f : (Y' ⊔ (X ⊔ X') ⊓ (Y ⊔ Y')) ⊓ X' = X' ⊓ (Y ⊔ Y') := by apply le_antisymm <;> order
  have g : Y' ⊓ ((X ⊔ X') ⊓ (Y ⊔ Y')) = (X ⊔ X') ⊓ Y' := by apply le_antisymm <;> order
  have a := rk_sup_add_inf (Y' ⊔ (X ⊔ X') ⊓ (Y ⊔ Y')) X'
  have b := rk_sup_add_inf Y' ((X ⊔ X') ⊓ (Y ⊔ Y'))
  rw [f, (i x' (Class.sup _ y y')).rk_inf] at a
  rw [g, (i (Class.sup _ x x') y').rk_inf, (i (Class.sup _ x x') (Class.sup _ y y')).rk_inf] at b
  rw [exc, exc, exc, e, (i x' y').rk_sup]; linarith

theorem product (M) (x : On S X) (x' : On S X') (y : On Sᶜ Y) (y' : On Sᶜ Y') (a : ∀ i, On S (A i)) (b : ∀ i, On Sᶜ (B i))
    (le : ∀ i j, A i ⊓ B j ≤ P (i + j)) :
    M * exc X X' * exc Y Y' - exc Y Y' * (cost M A X - cost M A (X ⊓ X')) - exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) ≤
      count M P (X' ⊔ Y') (X ⊓ Y) := by
  let U k := (range k).sup fun i => X ⊓ A i
  have succ k : U (k + 1) = X ⊓ A k ⊔ U k := by simp [U, range_add_one]
  let n i := exc (X ⊓ A i) (U i ⊔ X')
  have total k : ∑ i ∈ range k, n i = exc (U k) X' :=
    sum_range_induction _ (fun k => exc (U k) X') (by simp [U]) _ fun k _ => by simp only [n, exc, succ, sup_assoc]; ring
  have stairs l : ∑ i ∈ range (l + 1), n i * exc (Y ⊓ B (l - i)) Y' ≤ exc (X ⊓ Y ⊓ P l) (X' ⊔ Y') := by
    refine (sum_le_sum fun i m => ?_).trans ((sum_range_sub' (fun i => exc (X ⊓ Y ⊓ P l) (U i ⊔ X' ⊔ Y')) _).trans_le (by simp [U]))
    have := le i (l - i)
    rw [Nat.add_sub_cancel' (mem_range_succ_iff.1 m)] at this
    rw [exc_eq_exc_inf_add_exc (D := U i ⊔ X' ⊔ Y') (X := U (i + 1) ⊔ X' ⊔ Y') (by rw [succ]; order), add_sub_cancel_right, succ,
      ← excess_product (S := S) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by unfold U; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) y']
    exact excess_mono₃ (by order) le_rfl
  have first : ∑ l ∈ range M, exc (X ⊓ A l) X' ≤ ∑ l ∈ range M, ∑ i ∈ range (l + 1), n i :=
    sum_le_sum fun l _ => by rw [total, succ]; exact excess_mono₃ le_sup_left le_rfl
  have pos j : 0 ≤ exc Y Y' - exc (Y ⊓ B j) Y' := sub_nonneg.2 (excess_mono₃ inf_le_left le_rfl)
  have second : ∑ l ∈ range M, ∑ i ∈ range (l + 1), n i * (exc Y Y' - exc (Y ⊓ B (l - i)) Y') ≤ exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) := by
    rw [sum_range_diag_flip M fun i j => n i * (exc Y Y' - exc (Y ⊓ B j) Y'), cost_defect_comparison]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((total M).trans_le (excess_mono₃ (by simp [U]) le_rfl)) (sum_nonneg fun j _ => pos j))
    rw [sum_mul_sum]
    exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (by simp) fun j _ _ => mul_nonneg (exc_nonneg ..) (pos j)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at second
  rw [cost_defect_comparison M A, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, count]
  linarith [sum_le_sum fun l (_ : l ∈ range M) => stairs l, mul_le_mul_of_nonneg_left first (exc_nonneg Y Y')]

theorem count_add_le (M P) (l : D ⊓ X ≤ X' ⊔ Y') : count M P D (X ⊓ X' ⊓ Y) + count M P (X' ⊔ Y') (X ⊓ Y) ≤ count M P D (X ⊓ Y) := by
  rw [count, count, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [exc_eq_exc_inf_add_exc (Q := X ⊓ Y ⊓ P i) (D := D) (X := X' ⊔ Y') (by order), add_le_add_iff_right]
  exact excess_mono₃ (by order) le_rfl

def steps (h : ℝ) (X : L.Sub Unit) (i : ℕ) : L.Sub Unit := step ⊥ X (-(i * h))

theorem steps_inf (x : Bdl X) (y : Bdl Y) (k : Indep X Y) (i j : ℕ) : steps h X i ⊓ steps h Y j ≤ steps h (X ⊓ Y) (i + j) := by
  have s := isSubbundlePair_bot x; have t := isSubbundlePair_bot y
  have p := adds_sub_sub (bundle_step s (-(i * h))) (bundle_step t (-(j * h))) (Indep.bot_left.step (Indep.bot_left.step k.symm t _).symm s _)
  rw [steps, steps, steps, Nat.cast_add, add_mul, neg_add]
  exact (p.ge (slopesGe_step s _) (slopesGe_step t _)).le_step (isSubbundlePair_bot (Bdl.inf x y)) p.isSubbundlePair_tensor bot_le (inf_le_inf (step_le s _) (step_le t _))

theorem cost_riemannSum_le_height_add (M) (x : Bdl X) (p : 0 ≤ h) : h * cost M (steps h X) X ≤ ht X + h := by
  have s := isSubbundlePair_bot x
  rw [cost, mul_sum]
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub' (fun i : ℕ => h1 ⊥ X (i * h - h)) M).trans_le ?_)
  · have := h0_add_le s (i * h) (i * h - h)
    rw [steps, excess_of_ge₂ (step_le s _), Nat.cast_succ, add_one_mul, add_sub_cancel_right]
    linarith [h0_sub_h1 ⊥ X (i * h), h0_sub_h1 ⊥ X (i * h - h)]
  · have := h0_sub_h1 ⊥ X (-h)
    rw [(slopesLe_bot X).h0_eq s (by simpa), ht_bot, rk_bot] at this
    rw [Nat.cast_zero, zero_mul, zero_sub]; nlinarith [h1_nonneg s (M * h - h), rk_le_one X]

end GaussianFoundations.Rules.Convex
end
end

-- Zeros/Binomial/Grading.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
open Finset
variable {L : Lin} [World L] {S : Set Site} {X X' : ℕ → L.Sub Unit} {Y : L.Sub Unit} {N m n p q : ℕ} {l u v e : ℝ}

structure Layers (S : Set Site) (X : ℕ → L.Sub Unit) (N : ℕ) (l u e : ℝ) : Prop where
  zero : X 0 = ⊤
  bdl (i) : Bdl (X i)
  anti : Antitone X
  on (i) : On S (X i)
  rk_le (i) : rk (X i) - rk (X (i + 1)) ≤ u
  h1_le : ∀ i < N, h1 (X (i + 1)) (X i) (-(i * l)) ≤ e * u

def total (X X' : ℕ → L.Sub Unit) (s : ℕ) : L.Sub Unit := (range (s + 1)).sup fun i => X i ⊓ X' (s - i)

theorem h1_finsetSup {A B : ℕ → L.Sub Unit} (h : ∀ i, IsSubbundlePair (A i) (B i)) (w : ℝ) (s : Finset ℕ) :
    IsSubbundlePair (s.sup A) (s.sup B) ∧ h1 (s.sup A) (s.sup B) w ≤ ∑ i ∈ s, h1 (A i) (B i) w := by
  refine ⟨⟨Bdl.finsetSup fun i _ => (h i).1, Bdl.finsetSup fun i _ => (h i).2, sup_mono_fun fun i _ => (h i).3⟩, ?_⟩
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ k =>
    rw [sup_cons, sup_cons, sum_cons]
    grw [h1_sup_sup (h i) ⟨Bdl.finsetSup fun i _ => (h i).1, Bdl.finsetSup fun i _ => (h i).2, sup_mono_fun fun i _ => (h i).3⟩, k]

theorem sum_monomials (m n : ℕ) : 2 * ∑ s ∈ range (m + n), ∑ i ∈ range m, min n (s - i) = (m + n) * (m * n) := by
  rw [two_mul]; nth_rw 1 [← sum_range_reflect]
  rw [← sum_add_distrib, sum_const_nat fun s hs => ?_, card_range]
  nth_rw 1 [← sum_range_reflect]
  rw [← sum_add_distrib, sum_const_nat (m := n) fun i hi => by rw [mem_range] at hs hi; omega, card_range]

namespace Layers
variable (a : Layers S X N l u e) (b : Layers Sᶜ X' N l v e)
include a

theorem isSubbundlePair_succ (i) : IsSubbundlePair (X (i + 1)) (X i) := ⟨a.bdl _, a.bdl _, a.anti i.le_succ⟩
theorem nonneg (i) : 0 ≤ rk (X i) - rk (X (i + 1)) := sub_nonneg.2 (rk_mono (a.isSubbundlePair_succ i).3)

theorem corank_le_mul₂ (i : ℕ) : 1 - rk (X i) ≤ i * u := by
  induction i with
  | zero => simp [a.zero]
  | succ i h => push_cast; linarith [a.rk_le i]

include b

theorem le_total {s i j} (h : s ≤ i + j) : X i ⊓ X' j ≤ total X X' s :=
  le_sup_of_le (b := min i s) (by simp) (inf_le_inf (a.anti (by omega)) (b.anti (by omega)))

theorem bdl_total_filtration (s) : Bdl (total X X' s) := Bdl.finsetSup fun _ _ => Bdl.inf (a.bdl _) (b.bdl _)

theorem subquotient_total_succ_sup (y : Bdl Y) (s) : IsSubbundlePair (total X X' (s + 1) ⊔ Y) (total X X' s ⊔ Y) :=
  ⟨Bdl.sup (a.bdl_total_filtration b _) y, Bdl.sup (a.bdl_total_filtration b _) y, sup_le_sup_right (Finset.sup_le fun _ _ => a.le_total b (by omega)) _⟩

theorem h1_total (y : Bdl Y) {s} (h : s < N) : h1 (total X X' (s + 1) ⊔ Y) (total X X' s ⊔ Y) (-(s * l)) ≤ (s + 1) * (2 * e * u * v) := by
  have p (i j) := adds_inf (a.isSubbundlePair_succ i) (b.isSubbundlePair_succ j) ⟨S, (On _).prod (a.on _) (a.on _), (On _).prod (b.on _) (b.on _)⟩
  obtain ⟨q, k⟩ := h1_finsetSup (fun i => (p i (s - i)).isSubbundlePair_tensor) (-(s * l)) (range (s + 1))
  refine (h1_le_of_sup q (a.subquotient_total_succ_sup b y s) (le_sup_of_le_left (Finset.sup_le fun _ _ => sup_le (a.le_total b (by omega)) (a.le_total b (by omega))))
    ((sup_le le_sup_left (a.subquotient_total_succ_sup b y s).3).antisymm (sup_le_sup_left le_sup_right _)) _).trans
    (k.trans ((sum_le_card_nsmul _ _ (2 * e * u * v) fun i hi => ?_).trans (by simp)))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  rw [Nat.add_sub_cancel_left]
  have k := (p i j).h0_le_add (i * l) (-((i + j : ℕ) * l))
  rw [show i * l + -((i + j : ℕ) * l) = -(j * l) by push_cast; ring] at k
  simp only [fun (A B : L.Sub Unit) w => eq_add_of_sub_eq (h0_sub_h1 A B w), (p i j).ht_eq, (p i j).rk_eq] at k
  have := mul_le_mul_of_nonneg (a.rk_le i) (b.h1_le j (by omega)) (a.nonneg i) ((h1_nonneg (b.isSubbundlePair_succ j) _).trans (b.h1_le j (by omega)))
  have := mul_le_mul_of_nonneg (b.rk_le j) (a.h1_le i (by omega)) (b.nonneg j) ((h1_nonneg (a.isSubbundlePair_succ i) _).trans (a.h1_le i (by omega)))
  push_cast at k ⊢; linarith

theorem le_ht_total (y : Bdl Y) {s} (h : s ≤ N) :
    l * (∑ k ∈ range s, (rk (total X X' k ⊔ Y) - rk (total X X' s ⊔ Y)) - (1 - rk (total X X' s ⊔ Y))) ≤
      ht (total X X' s ⊔ Y) + s * (s + 1) * e * u * v := by
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  induction s with
  | zero => simp [total, a.zero, b.zero]
  | succ s k =>
    rw [sum_range_succ]; push_cast
    linarith [k (by omega), a.h1_total b y h, h0_nonneg (a.subquotient_total_succ_sup b y s) (-(s * l)),
      h0_sub_h1 (total X X' (s + 1) ⊔ Y) (total X X' s ⊔ Y) (-(s * l))]

theorem rank_total_sup_diff_le_mul_sum_min (hm : X m ≤ Y) (hn : ∀ i, exc (X i) (X (i + 1) ⊔ Y) ≤ u * (n * v)) (s) :
    1 - rk (total X X' s ⊔ Y) ≤ u * v * (∑ i ∈ range m, min n (s - i) : ℕ) := by
  have := sum_range_sub' (fun i => rk (X i ⊔ (total X X' s ⊔ Y))) m
  rw [a.zero, top_sup_eq, rk_top, Nat.card_unique, Nat.cast_one, sup_of_le_right (le_sup_of_le_right hm)] at this
  rw [← this, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i _ => le_trans (b := exc (X i) (X (i + 1) ⊔ (total X X' s ⊔ Y))) ?_ ?_
  · rw [exc, ← sup_assoc (X i) (X _), sup_of_le_left (a.isSubbundlePair_succ i).3]
  rcases min_choice n (s - i) with h | h <;> rw [h]
  · exact (excess_mono₃ le_rfl (by order)).trans ((hn i).trans_eq (by ring))
  have k (j) := (On.indep_compl (a.on j) (b.on (s - i))).rk_inf
  have r := rk_sup_add_inf (X (i + 1)) (X i ⊓ X' (s - i))
  rw [← inf_assoc, inf_of_le_left (a.isSubbundlePair_succ i).3, k, k] at r
  refine (excess_mono₃ le_rfl (sup_le_sup_left (le_sup_of_le_left (a.le_total b (i := i) (j := s - i) (by omega))) _)).trans ?_
  rw [excess_of_ge₂ (sup_le (a.isSubbundlePair_succ i).3 inf_le_left)]
  linarith [mul_le_mul (a.rk_le i) (b.corank_le_mul₂ (s - i)) (sub_nonneg.2 (rk_le_one _)) ((a.nonneg i).trans (a.rk_le i))]

theorem no_room (hl : 0 ≤ l) (y : Bdl Y) (hm : X m ≤ Y) (hp : X' p ≤ Y) (hn : ∀ i, exc (X i) (X (i + 1) ⊔ Y) ≤ u * (n * v)) (h : N = m + n + q + p) :
    l * ((m + n - 1) * (1 - rk Y) + q * exc (X' (m + n + q)) Y - u * v * ((m + n) * (m * n)) / 2) ≤ ht Y + N * (N + 1) * e * u * v := by
  have ends : total X X' N ≤ Y := Finset.sup_le fun i _ => (Nat.le_total m i).elim (fun k => inf_le_of_left_le ((a.anti k).trans hm))
    fun k => inf_le_of_right_le ((b.anti (by omega)).trans hp)
  have k := a.le_ht_total b y le_rfl
  rw [sup_of_le_right ends] at k
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hl) k
  rw [h, sum_range_add, sum_range_add]
  have s₁ := sum_le_sum (s := range (m + n)) fun s _ => a.rank_total_sup_diff_le_mul_sum_min b hm hn s
  have s₂ := card_nsmul_le_sum (range q) _ (exc (X' (m + n + q)) Y) fun s hs => excess_mono₃ (c := total X X' (m + n + s))
    (by simpa [a.zero] using a.le_total b (s := m + n + s) (i := 0) (j := m + n + q) (by rw [mem_range] at hs; omega)) le_rfl
  have s₃ := sum_nonneg (s := range p) fun s _ => exc_nonneg (total X X' (m + n + q + s)) Y
  rw [← mul_sum, ← Nat.cast_sum] at s₁
  rw [show ((m + n) * (m * n) : ℝ) = 2 * (_ : ℕ) by exact_mod_cast (sum_monomials m n).symm]
  simp only [exc, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add] at s₁ s₂ s₃ ⊢
  linarith

end Layers
end GaussianFoundations.Zeros.Binom
end
end

-- Galois/LinearAlgebra.lean
section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] {A B : L.Sub ι} {A' B' : L.Sub κ} {δ ε : ℝ} {S : Set Site}

theorem NearIndep.mono [Ranked L] (h : NearIndep δ A B A' B') (l : δ ≤ ε) : NearIndep ε A B A' B' := fun X x Y y => (h X x Y y).trans l

theorem rk_left_sup [Ranked L] (B : L.Sub ι) (B' : L.Sub κ) :
    rk (B.left κ ⊔ B'.right ι) = Nat.card κ * rk B + Nat.card ι * rk B' - rk (B.tens B') := by
  simpa [eq_sub_iff_add_eq, tens] using rk_sup_add_inf (B.left κ) (B'.right ι)

theorem NearIndep.exc_mul_exc_le_exc_tens_add [Ranked L] (h : NearIndep δ A B A' B') : exc A B * exc A' B' ≤ exc (A.tens A') (B.left κ ⊔ B'.right ι) + 6 * δ := by
  have d X X' x y := abs_le.1 (h X x X' y)
  have t := excess_triangle₄ (A.left κ) (A.tens A' ⊔ A.tens B' ⊔ (A ⊓ B).left κ) (B.left κ ⊔ B'.right ι)
  have u : exc (A.tens A' ⊔ A.tens B' ⊔ (A ⊓ B).left κ) (B.left κ ⊔ B'.right ι) = exc (A.tens A') (B.left κ ⊔ B'.right ι) := by
    simp only [exc, tens, left_inf]; congr 2; order
  have v : rk ((A.tens A' ⊔ A.tens B') ⊓ (A ⊓ B).left κ) ≤ rk ((A ⊓ B).tens (A' ⊔ B')) := by
    simp only [tens, right_sup]; exact rk_mono (by order)
  rw [u, exc, ← sup_assoc, ← left_sup, rk_left_sup, rk_left_sup, excess_of_ge₂ (by simp only [tens, left_inf]; order)] at t
  have m := rk_sup_add_inf (A.tens A') (A.tens B')
  have m' := rk_sup_add_inf (A.tens A' ⊔ A.tens B') ((A ⊓ B).left κ)
  rw [← tens_inf, inf_idem] at m
  rw [rk_left] at t m'
  rw [excess_eq_rank_sub_rank_inf₂ A, excess_eq_rank_sub_rank_inf₂ A']
  linear_combination t + v - m - m' + (d (A ⊔ B) B' (by simp) (by simp)).2 + (d B B' (by simp) (by simp)).1 + (d A A' (by simp) (by simp)).1 +
    (d A B' (by simp) (by simp)).1 + (d A (A' ⊓ B') (by simp) (by simp)).2 + (d (A ⊓ B) (A' ⊔ B') (by simp) (by simp)).2 +
    (rk B' - Nat.card κ) * rk_sup_add_inf A B + rk (A ⊓ B) * rk_sup_add_inf A' B'

variable [Tensor L]

theorem nearIndep (a : On S A) (b : On S B) (a' : On Sᶜ A') (b' : On Sᶜ B') (h : 0 ≤ δ) : NearIndep δ A B A' B' := fun X x Y y => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at x y
  rwa [Tensor.rk_tens (S := S) (by rcases x with rfl | rfl | rfl | rfl <;> (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by rcases y with rfl | rfl | rfl | rfl <;> (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))),
    sub_self, abs_zero]

theorem excess_tensor₂ (a : On S A) (b : On S B) (a' : On Sᶜ A') (b' : On Sᶜ B') :
    exc (A.tens A') (B.left κ ⊔ B'.right ι) = exc A B * exc A' B' := by
  refine le_antisymm ?_ (by simpa using (nearIndep a b a' b' le_rfl).exc_mul_exc_le_exc_tens_add)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Tensor.rk_tens a a', sub_le_comm,
    ← rk_tens_sup_tens ⟨S, a, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩ ⟨S, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), a'⟩ ⟨S, by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))⟩ inf_le_left inf_le_left]
  simp only [tens, left_inf, right_inf]; exact rk_mono (by order)

theorem SubField.cancel (F : SubField L) {C : L.Sub ι} {E : L.Sub Unit} (i : Indep B E) (m : F C) (h : dist C (B ⊓ E.pow ι) < ε * rk E) :
    ∃ D, F D ∧ dist B D < ε := by
  obtain ⟨S, T, cS, cT, d, oB, oE⟩ := i.exists_countable
  obtain ⟨g, c, -⟩ := exists_copies ℕ cS cT cS d
  have e0 : 0 < ε := pos_of_mul_pos_left (dist_nonneg.trans_lt h) (rk_nonneg E)
  set δ := dist C (B ⊓ E.pow ι)
  obtain ⟨s, l', l⟩ := exists_between ((div_lt_iff₀' e0).2 h)
  have s0 : 0 < s := (div_nonneg dist_nonneg e0.le).trans_lt l'
  have lim := (((tendsto_binTail_one (rk_nonneg E) (rk_le_one E) l (k := fun j => ⌈s * j⌉₊)
    (.of_forall fun j => (Nat.ceil_lt_add_one (by positivity)).le)).const_sub 1).const_mul (rk B)).add_const (δ / s)
  obtain ⟨j, j0, hj⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const (u := ε) (by simpa using (div_lt_comm₀ e0 s0).1 l'))).exists
  have sum := sum_dist_sorted_le (fun a => perm (g a) C) (fun a => perm (g a) (B ⊓ E.pow ι)) j
  simp only [Emb.dist_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have sub : Finset.range ⌈s * j⌉₊ ⊆ .range j := Finset.range_mono (Nat.ceil_le.2 (mul_le_of_le_one_left j.cast_nonneg (l.le.trans (rk_le_one E))))
  obtain ⟨r, hr, near⟩ := Finset.exists_le_of_sum_le (g := fun _ => δ / s) (Finset.nonempty_range_iff.2 (by positivity))
    (((Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => dist_nonneg).trans sum).trans (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact (le_of_eq (by field_simp; rfl)).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil (s * j)) (div_nonneg dist_nonneg s0.le))))
  refine ⟨_, F.sorted (j := j) (k := r + 1) fun a _ => F.perm_mem (g a) m, ((dist_triangle_right ..).trans (add_le_add ?_ near)).trans_lt hj⟩
  simp only [Hom.map_inf, Lax.map_pow, On.fixed oB (c.fix _)]
  rw [sorted_inf_pow (fun a _ => c.indep_shared oB oE a) r.succ_pos, dist_comm, dist_of_le inf_le_left,
    rk_inf_pow (.symm (.sorted fun a _ => (c.indep_shared oB oE a).symm)), c.rk_sorted oE, mul_one_sub]
  gcongr
  exacts [rk_nonneg B, binTail_antitone (rk_nonneg E) (rk_le_one E) j (Finset.mem_range.1 hr)]

end GaussianFoundations.Galois
end

-- Galois/Roots/SparseExpectedRank.lean
section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Equiv
variable {L N : Lin} [Sited N] {ι κ : Type} [Finite ι] [Finite κ] {R T : Set Site} {A : N.Sub ι}

def Sparse (R : Set Site) (A : N.Sub ι) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃X : N.Sub κ⦄ ⦃S⦄, On (R ∪ S) A → On (R ∪ Sᶜ) X → rk (A.tens X) ≤ rk A * rk X

omit [Sited N] in
theorem left_sorted (B : ℕ → N.Sub ι) (m k) : (sorted B m k).left κ = sorted (fun n => (B n).left κ) m k :=
  map_sorted (left κ) (by simp) (by simp) (fun _ _ => by rw [left_sup]) (fun _ _ => by rw [left_inf]) ..

theorem le_of_sorted {X : N.Sub κ} {p c : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : ∀ m, ∃ (μ : Type) (_ : Finite μ) (_ : Nonempty μ) (B : ℕ → N.Sub μ),
    (∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k) ∧ ∀ n < m, rk ((B n).tens X) = Nat.card μ * c) : c ≤ p * rk X := by
  have lim := ((show Continuous fun ε : ℝ => (p + ε) * rk X + ε * Nat.card κ by fun_prop).tendsto' 0 (p * rk X) (by simp)).mono_left
    (nhdsWithin_le_nhds (s := .Ioi 0))
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε e0 => ?_)
  obtain ⟨m, m0, big⟩ := ((eventually_gt_atTop 0).and (eventually_sum_min_binTail e0)).exists
  obtain ⟨μ, _, _, B, r, e⟩ := h m
  have n := Nat.card_pos (α := μ); have x := rk_nonneg X
  have sum := sum_rk_sorted (fun n => (B n).tens X) m
  rw [Finset.sum_congr rfl fun n l => e n (Finset.mem_range.1 l), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at sum
  have := sum.ge.trans <| le_trans (Finset.sum_le_sum fun k _ => le_min
    ((rk_mono (sorted_le (fun _ _ => inf_le_right) k.succ_pos)).trans (rk_right X).le)
    ((rk_mono (sorted_mono (Y := fun n => (B n).left κ) (fun _ _ => inf_le_left) _)).trans (by
      rw [← left_sorted, rk_left, r, mul_assoc])))
    (big p (Nat.card μ * rk X) (Nat.card κ * Nat.card μ) h0 h1 (by positivity) (by positivity))
  exact le_of_mul_le_mul_left (a := (m * Nat.card μ : ℝ)) (by linear_combination this) (by positivity)

theorem Sparse.of_off (r : R.Countable) (t : T.Countable) (h : ∀ {κ : Type} [Finite κ] {X : N.Sub κ} {U : Set Site}, U.Countable → Disjoint U T →
    On (R ∪ U) X → rk (A.tens X) ≤ rk A * rk X) : Sparse R A := by
  intro κ _ X S a x
  obtain ⟨V, l, v, a⟩ := On.exists_countable a
  obtain ⟨W, l', w, x⟩ := On.exists_countable x
  obtain ⟨g, f, d⟩ := exists_copy (T := W \ R) (r.union v) (w.mono fun _ h => h.1) t (by grind)
  have := h ((w.mono (show W \ R ⊆ W from fun _ h => h.1)).image g) d.symm (On.copy (On.mono x (by simp)) fun s m => f s (.inl m))
  rw [← (perm g).rk_eq, perm_tens, On.fixed a fun s m => f s (.inr m)]; simpa using this

theorem Sparse.of_copies {A : N.Sub Unit} (r : R.Countable) (t : T.Countable) (d : Disjoint R T) (h : ∀ g : ℕ → Perm Site, Copies R T g → ∀ m k,
    rk (sorted (fun n => perm (g n) A) m k ⊓ perm (g m) A) = rk (sorted (fun n => perm (g n) A) m k) * rk A) : Sparse R A := by
  refine .of_off r t fun {κ _ X U} u off x => ?_
  obtain ⟨g, c, -⟩ := exists_copies ℕ (r.union u) t t (d.union_left off)
  replace h := h g (c.mono Set.subset_union_left le_rfl)
  refine le_of_sorted (rk_nonneg A) (rk_le_one A) fun m => ⟨Unit, inferInstance, inferInstance, fun n => perm (g n) A, ?_, fun n _ => ?_⟩
  · induction m with
    | zero => rintro (_ | k) <;> simp
    | succ m ih =>
      rintro (_ | k); · simp
      have := rk_sup_add_inf (sorted (fun n => perm (g n) A) m (k + 1)) (sorted (fun n => perm (g n) A) m k ⊓ perm (g m) A)
      rw [← inf_assoc, inf_eq_left.2 (sorted_antitone _ m k.le_succ), h, h, ih, ih] at this
      rw [sorted_succ, binTail_succ]; linear_combination this
  · rw [← (perm (g n)).rk_eq (A.tens X), perm_tens, On.fixed x (c.fix n)]; simp

theorem Sparse.of_field [Tensor L] (r : R.Countable) (e : PartialRankEmbedding (On Rᶜ : Class L) N) {A : L.Sub ι} (a : On Rᶜ A)
    (hp : ∀ g : Perm Site, (∀ s ∈ R, g s = s) → e (perm g A) = perm g (e A)) : Sparse R (e A) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable a
  refine .of_off r t fun {κ _ X U} u off x => ?_
  cases isEmpty_or_nonempty ι
  · simp [show e A = ⊥ from bot_unique fun _ _ => Subsingleton.elim ..]
  have n := Nat.card_pos (α := ι)
  obtain ⟨p, ep⟩ : ∃ p : ℝ, rk A = Nat.card ι * p := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  obtain ⟨c, ec⟩ : ∃ c : ℝ, rk ((e A).tens X) = Nat.card ι * c := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  rw [e.rk_eq a, ep, ec, mul_assoc]; gcongr
  suffices ∀ m, ∃ (μ : Type) (_ : Finite μ) (_ : Nonempty μ) (B : ℕ → L.Sub μ), (∀ n, On Rᶜ (B n)) ∧
      (∀ k, rk (sorted B m k) = Nat.card μ * binTail p m k) ∧ ∀ n < m, rk ((e (B n)).tens X) = Nat.card μ * c by
    refine le_of_sorted (nonneg_of_mul_nonneg_right (ep ▸ rk_nonneg A) (by positivity))
      ((mul_le_iff_le_one_right (by positivity)).1 (ep ▸ rk_le_card A)) fun m => ?_
    obtain ⟨μ, _, _, B, o, s, q⟩ := this m
    refine ⟨μ, ‹_›, ‹_›, _, fun k => ?_, q⟩
    have := sorted_rel (X := B) (j := m) (fun X Y => On Rᶜ X ∧ e X = Y) (by simp) (by simp)
      (fun h k => ⟨(On _).sup h.1 k.1, by simp [h, k]⟩) (fun h k => ⟨(On _).inf h.1 k.1, by simp [h, k]⟩) (fun n _ => ⟨o n, rfl⟩) k
    rw [← this.2, e.rk_eq this.1, s]
  intro m
  induction m with
  | zero => exact ⟨Unit, inferInstance, inferInstance, fun _ => ⊥, by simp, by rintro (_ | k) <;> simp, by simp⟩
  | succ m ih =>
    obtain ⟨μ, _, _, B, b, s, q⟩ := ih
    obtain ⟨V, v, w⟩ := exists_on_family B
    obtain ⟨g, f, d⟩ := exists_copy (r.union u) t v ((disjoint_compl_right.mono_right l).union_left off)
    have f' s (m : s ∈ R) := f s (.inl m)
    have a' : On Rᶜ (perm g A) := by simpa only [g.image_compl, Site.image_of_fix f'] using On.image a g
    let B' n := if n = m then (perm g A).right μ else (B n).left ι
    have old k : sorted B' m k = (sorted B m k).left ι := by
      rw [left_sorted]; exact sorted_congr (fun n l => by simp [B', l.ne]) k
    have h k := rk_tens (On.indep ((On V).sorted (j := m) (k := k) fun n _ => w n) (On.image o g) d)
    refine ⟨μ × ι, inferInstance, inferInstance, B', fun n => by dsimp [B']; split <;> (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), ?_, fun n l => ?_⟩
    · rintro (_ | k); · simp
      have := rk_sup_add_inf (sorted B' m (k + 1)) (sorted B' m k ⊓ B' m)
      rw [← sorted_succ, ← inf_assoc, inf_eq_left.2 (sorted_antitone _ m k.le_succ), old, old, show B' m = (perm g A).right μ by simp [B'],
        ← tens, ← tens, h, h, rk_left, s, s, Emb.rk_eq, ep] at this
      rw [binTail_succ, Nat.card_prod]; push_cast; linear_combination this
    · dsimp [B']; split
      · rw [e.map_right a', hp g f', ← On.fixed x f, ← Lax.map_right, ← perm_tens, Emb.rk_eq, ← top_tens, ← rk_reindex (.prodAssoc ..), tens_assoc]
        simp [ec, mul_assoc]
      · rw [e.map_left (b n), Nat.card_prod, Nat.cast_mul, mul_comm _ (Nat.card ι : ℝ), mul_assoc, ← q n (by omega), ← rk_left,
          ← rk_reindex (⟨fun p => ((p.1.1, p.2), p.1.2), fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ : (μ × ι) × κ ≃ (μ × κ) × ι)]
        congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simpa [forall_and] using and_congr forall_comm forall_comm

end GaussianFoundations.Galois
end

-- Galois/NormalBasis/ConjugateSums.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set

theorem exists_sum {α I : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (X : I → α) (V : Set I) :
    ∃ Y ∈ closure ((fun s : Finset I => s.sup X) '' {s | ↑s ⊆ V}), ∀ i ∈ V, X i ≤ Y := by
  classical
  let f (s : Finset V) := (s.image (↑)).sup X
  have m : Monotone f := fun _ _ h => Finset.sup_mono (Finset.image_mono _ h)
  have t := (tendsto_atTop_ciSup (rk_strictMono.monotone.comp m) ⟨rk (⊤ : α), forall_mem_range.2 fun _ => rk_mono le_top⟩).cauchySeq
  obtain ⟨Y, t⟩ := cauchySeq_tendsto_of_complete (u := f) <| Metric.cauchySeq_iff'.2 fun ε p =>
    (Metric.cauchySeq_iff'.1 t ε p).imp fun s h r l => by rw [dist_comm, dist_of_le (m l)]; exact (le_abs_self _).trans_lt (h r l)
  exact ⟨Y, mem_closure_of_tendsto t (.of_forall fun s => ⟨_, by simp, rfl⟩), fun i h => ge_of_tendsto t <|
    (eventually_ge_atTop {⟨i, h⟩}).mono fun s l => Finset.le_sup (Finset.mem_image_of_mem Subtype.val (Finset.singleton_subset_iff.1 l))⟩

namespace Action
variable {L : Lin} [Sited L] [Complete L] {ι κ : Type} [Finite ι] [Finite κ] {G : Type*} [Group G] [TopologicalSpace G]
  (ρ : Action G L) {A B Y : L.Sub ι} {V V' : Set G} {g : G} {S : Set Site}

def span (V : Set G) (A : L.Sub ι) : L.Sub ι := (exists_sum (ρ · A) V).choose

theorem le_span (h : g ∈ V) : ρ g A ≤ ρ.span V A := (exists_sum (ρ · A) V).choose_spec.2 g h

theorem span_of_finset {p : L.Sub ι → Prop} (c : IsClosed {X | p X}) (h : ∀ s : Finset G, ↑s ⊆ V → p (s.sup (ρ · A))) : p (ρ.span V A) :=
  by
    refine closure_minimal ?_ c (exists_sum (ρ · A) V).choose_spec.1
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem span_le_iff : ρ.span V A ≤ Y ↔ ∀ g ∈ V, ρ g A ≤ Y :=
  ⟨fun h _ m => (ρ.le_span m).trans h, fun h => ρ.span_of_finset (p := (· ≤ Y)) isClosed_Iic fun _ l => Finset.sup_le fun g m => h g (l m)⟩

theorem span_mem {P : Class L} (c : P.Closed) (h : ∀ g ∈ V, P (ρ g A)) : P (ρ.span V A) :=
  ρ.span_of_finset (c ι) fun _ l => P.finsetSup fun g m => h g (l m)

theorem on_span (h : On S A) : On S (ρ.span V A) := ρ.span_mem (On.closed S) fun g _ => (ρ g).on h

theorem span_mono (h : V ⊆ V') (l : A ≤ B) : ρ.span V A ≤ ρ.span V' B :=
  ρ.span_le_iff.2 fun g m => ((ρ g).mono l).trans (ρ.le_span (h m))

theorem self_le_span (h : 1 ∈ V) : A ≤ ρ.span V A := by simpa using ρ.le_span (A := A) h

@[simp] theorem span_empty : ρ.span ∅ A = ⊥ := bot_unique (by simp only [span_le_iff]; simp)
@[simp] theorem span_bot : ρ.span V (⊥ : L.Sub ι) = ⊥ := bot_unique (by simp only [span_le_iff]; simp)

theorem span_union : ρ.span (V ∪ V') A = ρ.span V A ⊔ ρ.span V' A := eq_of_forall_ge_iff (by simp [span_le_iff, or_imp, forall_and])
theorem span_sup : ρ.span V (A ⊔ B) = ρ.span V A ⊔ ρ.span V B := eq_of_forall_ge_iff (by simp [span_le_iff, forall_and])

theorem span_finsetSup {I : Type*} (s : Finset I) (A : I → L.Sub ι) : ρ.span V (s.sup A) = s.sup fun i => ρ.span V (A i) := by
  induction s using Finset.cons_induction <;> simp [span_sup, *]

theorem map_span {f : L.Sub ι → L.Sub κ} (c : Continuous f) (o : On S A) (bot : f ⊥ = ⊥)
    (sup : ∀ X Y, On S X → On S Y → f (X ⊔ Y) = f X ⊔ f Y) (e : ∀ g, f (ρ g A) = ρ g (f A)) : f (ρ.span V A) = ρ.span V (f A) := by
  refine le_antisymm (ρ.span_of_finset (p := (f · ≤ _)) (isClosed_Iic.preimage c) fun s l => ?_) (ρ.span_le_iff.2 fun g m => ?_)
  · exact (Finset.sup_induction (p := fun X => On S X ∧ f X ≤ ρ.span V (f A)) (by simp [bot])
      (fun X h Y k => ⟨(On S).sup h.1 k.1, (sup X Y h.1 k.1).trans_le (sup_le h.2 k.2)⟩)
      fun g m => ⟨(ρ g).on o, (e g).trans_le (ρ.le_span (l m))⟩).2
  · rw [← e, ← sup_eq_right, ← sup _ _ ((ρ g).on o) (ρ.on_span o), sup_eq_right.2 (ρ.le_span m)]

theorem span_perm (π) : ρ.span V (perm π A) = perm π (ρ.span V A) :=
  (ρ.map_span (perm π).continuous (on_univ A) (by simp) (by simp) (by simp)).symm

theorem apply_span : ρ g (ρ.span V A) = ρ.span ((· * g⁻¹) ⁻¹' V) A := eq_of_forall_ge_iff fun Y => by
  rw [← (ρ g⁻¹).le_iff, inv_apply_apply, span_le_iff, span_le_iff, (mul_right_surjective g⁻¹).forall]; simp [mul_apply]

theorem span_apply : ρ.span V (ρ g A) = ρ.span ((g⁻¹ * ·) ⁻¹' V) A := eq_of_forall_ge_iff fun Y => by
  rw [span_le_iff, span_le_iff, (mul_left_surjective g⁻¹).forall]; simp [mul_apply]

theorem rk_span_mul : rk (ρ.span ((· * g) ⁻¹' V) A) = rk (ρ.span V A) := by rw [← (ρ g⁻¹).rk_eq (ρ.span V A), apply_span, inv_inv]

theorem fixed_span : ρ.fixed (ρ.span univ A) := ρ.fixed_apply.2 fun _ => ρ.apply_span

theorem exists_finset_span (V : Set G) (A : L.Sub ι) {ε : ℝ} (p : 0 < ε) : ∃ s : Finset G, ↑s ⊆ V ∧ rk (ρ.span V A) < rk (s.sup (ρ · A)) + ε := by
  by_contra! h
  linarith [ρ.span_of_finset (p := fun X => rk X + ε ≤ rk (ρ.span V A)) (isClosed_le (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) continuous_const) h]

variable {ρ} in
theorem Tame.exists_nhds (h : ρ.Tame A) {ε : ℝ} (p : 0 < ε) : ∃ O ∈ 𝓝 1, rk (ρ.span O A) ≤ rk A + ε :=
  let ⟨_, r, e⟩ := h ε p; ⟨_, e, (rk_mono (ρ.span_le_iff.2 fun _ => id)).trans r⟩

theorem exists_rk_span_le [IsTopologicalGroup G] [CompactSpace G] (h : V ∈ 𝓝 1) :
    ∃ n : ℕ, ∀ {ι : Type} [Finite ι] (A : L.Sub ι), rk (ρ.span univ A) ≤ n * rk (ρ.span V A) := by
  obtain ⟨s, e⟩ := CompactSpace.elim_nhds_subcover (fun g : G => (· * g⁻¹) ⁻¹' V) fun g =>
    (continuous_mul_const _).tendsto' _ _ (mul_inv_cancel g) h
  refine ⟨s.card, fun A => ?_⟩
  have l : ρ.span univ A ≤ s.sup fun g => ρ.span ((· * g⁻¹) ⁻¹' V) A := ρ.span_le_iff.2 fun g m =>
    let ⟨_, k, m⟩ := mem_iUnion₂.1 (e.ge m); Finset.le_sup_of_le k (ρ.le_span m)
  refine (rk_mono l).trans ?_
  simpa only [Finset.sup_bot, excess_bot₂, rk_span_mul, Finset.sum_const, nsmul_eq_mul] using
    exc_finsetSup_le_sum s (fun g => ρ.span ((· * g⁻¹) ⁻¹' V) A) fun _ => ⊥

end Action
end GaussianFoundations.Galois
end
end

-- Galois/NormalBasis/TameElements.lean
section
noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set MeasureTheory NNReal
variable {L : Lin} [Sited L] {ι κ : Type} [Finite ι] [Finite κ] {G : Type*} [Group G] [TopologicalSpace G]
  (ρ : Action G L) {A X Y : L.Sub ι} {O : Set G} {S : Set Site} {ε : ℝ}

theorem Tame.sigma {ρ : Action G L} {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, L.Sub (ι a)} (h : ∀ a, ρ.Tame (A a)) :
    ρ.Tame (.sigma A) := fun ε p => by
  have := Fintype.ofFinite α
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Fintype.card α)
  choose Y r e using fun a => h a η p
  refine ⟨.sigma Y, ?_, by simpa using e⟩
  grw [rk_sigma, rk_sigma, Finset.sum_le_sum fun a _ => r a]; simpa [Finset.sum_add_distrib] using l.le

theorem Tame.prod {ρ : Action G L} {B : L.Sub κ} (h : ρ.Tame A) (k : ρ.Tame B) : ρ.Tame (A.prod B) := fun ε p =>
  let ⟨Y, r, e⟩ := h _ (half_pos p); let ⟨Z, s, f⟩ := k _ (half_pos p)
  ⟨Y.prod Z, by rw [rk_prod, rk_prod]; linarith, by simp [e, f]⟩

theorem tame_of_fixed (h : ρ.fixed A) : ρ.Tame A := fun _ p => ⟨A, by linarith, .of_forall fun g => (ρ.fixed_apply.1 h g).le⟩

variable [CompactSpace G]

section
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] {φ ψ : C(G, ℝ≥0)}

omit [Group G] in
private theorem integrable {f : G → ℝ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace f)

private theorem int (φ : C(G, ℝ≥0)) (A Y : L.Sub ι) : Integrable (fun g => φ g * rk (Y ⊓ ρ g A)) μ := integrable μ (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; (have contAction := ρ.continuous A; fun_prop)))

def weightedOrbitRankVote (A : L.Sub ι) (φ : C(G, ℝ≥0)) : Super (L.Sub ι) where
  P _ := True
  d Y := ∫ g, φ g * rk (Y ⊓ ρ g A) ∂μ
  nonempty := ⟨⊥, trivial⟩
  sup _ := id
  inf _ := id
  super {Y Z} _ _ := by
    rw [← integral_add (int ..) (int ..), ← integral_add (int ..) (int ..)]
    refine integral_mono ((int ..).add (int ..)) ((int ..).add (int ..)) fun g => ?_
    simp only [← mul_add]
    rw [← rk_sup_add_inf]; gcongr _ * (?_ + ?_) <;> apply rk_mono <;> order
  bounded := ⟨_, fun Y _ => integral_mono (int ..) (ρ.int μ φ A ⊤) fun g => by dsimp only; gcongr; apply rk_mono; gcongr; exact le_top⟩
  closed c := isClosed_univ.inter <| isClosed_le continuous_const <| continuous_of_dominated (fun _ => (int ..).1)
    (fun Y => .of_forall fun g => by rw [Real.norm_of_nonneg (mul_nonneg (φ g).coe_nonneg (rk_nonneg _))]; gcongr; apply rk_mono; gcongr; exact le_top) (ρ.int μ φ A ⊤)
    (.of_forall fun g => by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop))

theorem vote_d_eq_integral_rk_inf : (ρ.weightedOrbitRankVote μ A φ).d Y = ∫ g, φ g * rk (Y ⊓ ρ g A) ∂μ := rfl

variable [Complete L]

def median (A : L.Sub ι) (φ : C(G, ℝ≥0)) : L.Sub ι := (ρ.weightedOrbitRankVote μ A φ).best (-1)

theorem vote_d_sub_rk_le_median (A Y : L.Sub ι) (φ) : (ρ.weightedOrbitRankVote μ A φ).d Y - rk Y ≤ (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ) - rk (ρ.median μ A φ) := by
  unfold median; linarith [(ρ.weightedOrbitRankVote μ A φ).H_eq (-1), (ρ.weightedOrbitRankVote μ A φ).le_H (x := Y) trivial (-1)]

theorem le_median (h : (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ) - rk (ρ.median μ A φ) ≤ (ρ.weightedOrbitRankVote μ A φ).d Y - rk Y) : Y ≤ ρ.median μ A φ :=
  Super.le_best _ trivial (by unfold median at h; rw [Super.gap, Super.H_eq]; linarith)

theorem median_mono (h : ∀ g, φ g ≤ ψ g) : ρ.median μ A φ ≤ ρ.median μ A ψ := by
  set Y := ρ.median μ A φ; set Z := ρ.median μ A ψ
  have : (ρ.weightedOrbitRankVote μ A φ).d Y - (ρ.weightedOrbitRankVote μ A φ).d (Y ⊓ Z) ≤ (ρ.weightedOrbitRankVote μ A ψ).d Y - (ρ.weightedOrbitRankVote μ A ψ).d (Y ⊓ Z) := by
    simp only [vote_d_eq_integral_rk_inf]
    rw [← integral_sub (int ..) (int ..), ← integral_sub (int ..) (int ..)]
    refine integral_mono ((int ..).sub (int ..)) ((int ..).sub (int ..)) fun g => ?_
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_right (h g) (sub_nonneg.2 (rk_mono (by order)))
  refine le_sup_left.trans (ρ.le_median μ (Y := Y ⊔ Z) ?_)
  linarith [ρ.vote_d_sub_rk_le_median μ A (Y ⊓ Z) φ, rk_sup_add_inf Y Z, (ρ.weightedOrbitRankVote μ A ψ).super (x := Y) (y := Z) trivial trivial]

theorem median_le_span (h : ∀ g, φ g ≠ 0 → g ∈ O) : ρ.median μ A φ ≤ ρ.span O A := by
  refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left ?_)
  have : (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ ⊓ ρ.span O A) = (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ) :=
    integral_congr_ae <| .of_forall fun g => by
      by_cases z : φ g = 0
      · simp [z]
      · simp only [inf_assoc, inf_eq_right.2 (ρ.le_span (A := A) (h g z))]
  linarith [ρ.vote_d_sub_rk_le_median μ A (ρ.median μ A φ ⊓ ρ.span O A) φ]

theorem dist_median (e : ∫ g, (φ g : ℝ) ∂μ = 2) (h : ∀ g, φ g ≠ 0 → dist A (ρ g A) ≤ ε) : dist A (ρ.median μ A φ) ≤ 2 * ε := by
  set Y := ρ.median μ A φ
  have : (ρ.weightedOrbitRankVote μ A φ).d Y - (ρ.weightedOrbitRankVote μ A φ).d A ≤ ∫ g, φ g * (ε + (rk Y - rk A - dist A Y) / 2) ∂μ := by
    rw [vote_d_eq_integral_rk_inf, vote_d_eq_integral_rk_inf, ← integral_sub (int ..) (int ..)]
    refine integral_mono ((int ..).sub (int ..)) (integrable μ (by fun_prop)) fun g => ?_
    by_cases z : φ g = 0
    · simp [z]
    simp only [← mul_sub, rk_inf_eq_dist, Emb.rk_eq]
    gcongr _ * ?_; linarith [h g z, dist_triangle_right A Y (ρ g A)]
  rw [integral_mul_const, e] at this
  linarith [ρ.vote_d_sub_rk_le_median μ A A φ]

variable [IsTopologicalGroup G] [μ.IsMulRightInvariant]

theorem apply_median_le {h : G} (l : ∀ g, φ (g * h⁻¹) ≤ ψ g) : ρ h (ρ.median μ A φ) ≤ ρ.median μ A ψ := by
  let χ : C(G, ℝ≥0) := ⟨fun g => φ (g * h⁻¹), by fun_prop⟩
  have e Y : (ρ.weightedOrbitRankVote μ A χ).d (ρ h Y) = (ρ.weightedOrbitRankVote μ A φ).d Y := by
    rw [vote_d_eq_integral_rk_inf, vote_d_eq_integral_rk_inf, ← integral_mul_right_eq_self _ h]
    simp only [χ, ContinuousMap.coe_mk, mul_inv_cancel_right, mul_apply, ← (ρ h).map_inf, Emb.rk_eq]
  refine (ρ.le_median μ ?_).trans (ρ.median_mono μ (φ := χ) l)
  simpa [← e] using ρ.vote_d_sub_rk_le_median μ A (ρ h⁻¹ (ρ.median μ A χ)) φ

theorem tame_median : ρ.Tame (ρ.median μ A φ) := by
  intro ε p
  let V := ρ.weightedOrbitRankVote μ A φ
  obtain ⟨w, r, l : -1 < w⟩ := ((((continuous_rk.tendsto _).comp ((V.tendsto_best (-1)).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self))).eventually_lt_const (lt_add_of_pos_right _ (half_pos p))).and self_mem_nhdsWithin).exists
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) (half_pos p)) (μ.real univ * rk A)
  lift η to ℝ≥0 using q.le
  let ψ : C(G, ℝ≥0) := ⟨fun g => φ g + η, by fun_prop⟩
  refine ⟨ρ.median μ A ψ, ?_, ?_⟩
  · have a Y : V.d Y ≤ (ρ.weightedOrbitRankVote μ A ψ).d Y := integral_mono (int ..) (int ..) fun g =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right η.2) (rk_nonneg _)
    have b Y : (ρ.weightedOrbitRankVote μ A ψ).d Y - V.d Y ≤ ∫ _, η * rk A ∂μ := by
      rw [vote_d_eq_integral_rk_inf, vote_d_eq_integral_rk_inf, ← integral_sub (int ..) (int ..)]
      refine integral_mono ((int ..).sub (int ..)) (integrable_const _) fun g => ?_
      simpa [ψ, add_mul] using mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : Y ⊓ ρ g A ≤ _)) q.le
    have c := V.mul_excess_le_gap_add_gap (x := ρ.median μ A ψ) (y := V.best w) trivial trivial (-1) w
    rw [V.gap_best, Super.gap, V.H_eq] at c
    simp only [integral_const, smul_eq_mul] at b
    have : exc (ρ.median μ A ψ) (V.best w) ≤ ε / 2 := le_of_mul_le_mul_left (by
      linarith [a (V.best (-1)), b (ρ.median μ A ψ), ρ.vote_d_sub_rk_le_median μ A (V.best (-1)) ψ]) (sub_pos.2 l)
    have r : rk (V.best w) < rk (ρ.median μ A φ) + ε / 2 := r
    linarith [rk_le_rk_add_excess (ρ.median μ A ψ) (V.best w)]
  · refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun h g => φ (g * h⁻¹) < ψ g) fun g _ =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [ψ] using q)).mono fun h l => ρ.apply_median_le μ fun g => (l g trivial).le

end

variable [Complete L] [IsTopologicalGroup G]

private theorem exists_median (X : L.Sub ι) (φ : C(G, ℝ≥0)) (n : φ 1 ≠ 0) (h : ∀ g, φ g ≠ 0 → g ∈ O ∧ dist X (ρ g X) ≤ ε) :
    ∃ A, ρ.Tame A ∧ A ≤ ρ.span O X ∧ dist X A ≤ 2 * ε ∧ (∀ S, On S X → On S A) ∧ (φ = 1 → ρ.fixed A) := by
  borelize G
  let μ : Measure G := Measure.haar.inv
  have p : 0 < ∫ g, (φ g : ℝ) ∂μ := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _)
    (fun g => (φ g).2) (by simpa)
  obtain ⟨c, e⟩ : ∃ c : ℝ≥0, c * ∫ g, (φ g : ℝ) ∂μ = 2 := ⟨⟨_, (div_pos two_pos p).le⟩, div_mul_cancel₀ _ p.ne'⟩
  let ψ : C(G, ℝ≥0) := ⟨fun g => c * φ g, by fun_prop⟩
  refine ⟨ρ.median μ X ψ, ρ.tame_median μ, ρ.median_le_span μ fun g n => (h g (right_ne_zero_of_mul n)).1,
    ρ.dist_median μ ((integral_const_mul ..).trans e) fun g n => (h g (right_ne_zero_of_mul n)).2,
    fun S ⟨T, l, c, f⟩ => ⟨T, l, c, fun π k => eq_of_le_of_rk_le (ρ.le_median μ ?_) (by simp)⟩,
    fun e => ρ.fixed_apply.2 fun g => eq_of_le_of_rk_le (ρ.apply_median_le μ (by simp [ψ, e])) (by simp)⟩
  have e g Y : rk (perm π Y ⊓ ρ g X) = rk (Y ⊓ ρ g X) := by rw [← (perm π).rk_eq (Y ⊓ _), Hom.map_inf, ← (ρ g).map_perm, f π k]
  simp [vote_d_eq_integral_rk_inf, e]

theorem near_fixed (h : ∀ g, dist X (ρ g X) ≤ ε) : ∃ Y, ρ.fixed Y ∧ dist X Y ≤ 2 * ε :=
  let ⟨A, _, _, d, _, f⟩ := ρ.exists_median (O := univ) X 1 one_ne_zero fun g _ => ⟨trivial, h g⟩; ⟨A, f rfl, d⟩

theorem exists_tame_le (o : On S X) (p : 0 < ε) (h : O ∈ 𝓝 1) : ∃ A, ρ.Tame A ∧ On S A ∧ dist X A < ε ∧ A ≤ ρ.span O X := by
  have d : ∀ᶠ g in 𝓝 1, dist X (ρ g X) < ε / 3 := (continuous_const.dist (ρ.continuous X)).continuousAt.eventually_lt continuousAt_const (by simpa)
  obtain ⟨U, l, u, m⟩ := mem_nhds_iff.1 (inter_mem h d)
  obtain ⟨f, one, zero, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) u.isClosed_compl (by simpa)
  obtain ⟨A, t, s, d, on, -⟩ := ρ.exists_median (O := O) (ε := ε / 3) X ⟨fun g => ‖f g‖₊, by fun_prop⟩ (by simp [one rfl]) fun g n =>
    And.imp_right le_of_lt (@l g (by_contra fun k => n (by simp [zero k])))
  exact ⟨A, t, on S o, by linarith, s⟩

theorem exists_tame (o : On S X) (p : 0 < ε) : ∃ A, ρ.Tame A ∧ On S A ∧ dist X A < ε :=
  (ρ.exists_tame_le o p univ_mem).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

variable {ρ}

theorem Faithful.exists_tame (f : ρ.Faithful) (h : O ∈ 𝓝 1) : ∃ (ι : Type) (_ : Finite ι) (A : L.Sub ι), ρ.Tame A ∧ A ≠ ⊥ ∧ ∀ g, ρ g A = A → g ∈ O := by
  suffices ∃ (ι : Type) (_ : Finite ι) (A : L.Sub ι), ρ.Tame A ∧ A ≠ ⊥ ∧ ∀ g ∈ (interior O)ᶜ, ρ g A ≠ A from
    let ⟨ι, _, A, t, n, e⟩ := this; ⟨ι, _, A, t, n, fun g k => interior_subset (by_contra fun m => e g m k)⟩
  refine (isOpen_interior (s := O)).isClosed_compl.isCompact.induction_on ?_ ?_ ?_ fun g m => ?_
  · exact ⟨Unit, inferInstance, ⊤, ρ.tame_of_fixed (by simp), by simp [← rk_eq_zero], by simp⟩
  · exact fun _ _ l ⟨ι, _, A, t, n, e⟩ => ⟨ι, _, A, t, n, fun g m => e g (l m)⟩
  · rintro _ _ ⟨ι, _, A, t, n, e⟩ ⟨κ, _, B, u, -, k⟩
    exact ⟨_, _, _, t.prod u, fun h => n (prod_inj.1 (h.trans prod_bot.symm)).1, fun g m => by rcases m with m | m <;> simp [e g, k g, m]⟩
  obtain ⟨ι, _, X, n⟩ : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), ρ g X ≠ X := by
    by_contra! k; exact m (f g k ▸ mem_interior_iff_mem_nhds.2 h)
  obtain ⟨A, t, -, d⟩ := ρ.exists_tame (on_univ X) (half_pos (dist_pos.2 n))
  have e : ρ g A ≠ A := fun e => by linarith [dist_triangle_right (ρ g X) X A, (ρ g).dist_eq X A, congrArg (dist (ρ g X)) e]
  exact ⟨_, mem_nhdsWithin_of_mem_nhds ((ρ.continuous A).continuousAt.eventually_ne e), ι, _, A, t, fun z => e (by simp [z]), fun _ => id⟩

theorem Faithful.exists_primitive (f : ρ.Faithful) (h : NoSmallSubgroups G) :
    ∃ (ι : Type) (_ : Finite ι) (A : L.Sub ι), ρ.Tame A ∧ ∀ g, ρ g A = A → g = 1 := by
  obtain ⟨O, m, h⟩ := h
  obtain ⟨ι, _, A, t, -, l⟩ := f.exists_tame m
  have e g : g ∈ ρ.fixing (.single A) ↔ ρ g A = A := SubField.single_le (F := .equalizer (ρ g) (.id L))
  exact ⟨ι, _, A, t, fun g k => (h _ fun g k => l g ((e g).1 k)).le ((e g).2 k)⟩

end GaussianFoundations.Galois.Action
end
end

-- Galois/NormalBasis/SeparatingConjugates.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {L : Lin} [Tensor L] {T : Set Site} {π : ℕ → Equiv.Perm Site} {A B : L.Sub Unit} {s : Finset ℕ}

def power (π : ℕ → Equiv.Perm Site) (s : Finset ℕ) (A : L.Sub Unit) : L.Sub Unit := s.inf fun i => perm (π i) A

theorem rk_power (c : Copies ∅ T π) (o : On T A) : rk (power π s A) = rk A ^ s.card := by
  simp [power, rk_finsetInf_indep ((c.indep o o).set_pairwise _)]

theorem on_power (o : On T A) : On (⋃ i ∈ s, π i '' T) (power π s A) :=
  (On _).finsetInf fun i m => On.mono (On.image o _) (subset_iUnion₂ (s := fun i _ => π i '' T) i m)

theorem rk_inf_inf_sup_le {X Y X' Y' : L.Sub Unit} (x : On T X) (y : On T Y) (x' : On Tᶜ X') (y' : On Tᶜ Y') :
    rk (X ⊓ X' ⊓ (Y ⊔ Y')) ≤ rk (X ⊓ Y) * rk X' + rk (X' ⊓ Y') * rk X := by
  have e (Y : L.Sub Unit) : (Y.left Unit).reindex (.prodPUnit _) = Y := by apply GaussianFoundations.Lin.Sub.ext; intro; simp
  have := excess_tensor₂ x y x' y'
  rw [← excess_reindex _ _ (.prodPUnit _), tens_unit, reindex_sup, ← pow_eq_right, e, pow_unit, pow_unit, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂,
    (On.indep_compl x x').rk_inf] at this
  linarith [mul_nonneg (rk_nonneg (X ⊓ Y)) (rk_nonneg (X' ⊓ Y'))]

namespace Action
variable [Complete L] {G : Type*} [Group G] [TopologicalSpace G] {ρ : Action G L} {U U' V V' V'' : Set G} {t : ℝ}

theorem span_power_le : ρ.span V (power π s A) ≤ power π s (ρ.span V A) := ρ.span_le_iff.2 fun g m => by
  simp only [power, Hom.map_finsetInf, SitedFieldEmbedding.map_perm]; exact Finset.inf_mono_fun fun _ _ => (perm _).mono (ρ.le_span m)

variable (ρ π A) in
def Separates (V V' : Set G) : Prop :=
  ∀ᶠ t in 𝓝[<] 1, ∃ C, ∀ s, rk (ρ.span V (power π s A) ⊓ ρ.span V' (power π s A)) ≤ C * (t * rk A) ^ s.card

theorem Separates.symm (h : ρ.Separates π A V V') : ρ.Separates π A V' V := by simpa only [Separates, inf_comm] using h

theorem Separates.subset (h : ρ.Separates π A V V') (l : U' ⊆ V') : ρ.Separates π A V U' :=
  h.mono fun _ h => h.imp fun _ h s => le_trans (rk_mono (inf_le_inf le_rfl (ρ.span_mono l le_rfl))) (h s)

theorem separates_empty : ρ.Separates π A V ∅ := .of_forall fun _ => ⟨0, by simp⟩

variable [IsTopologicalGroup G] (c : Copies ∅ T π) (o : On T A) (tame : ρ.Tame A) (n : A ≠ ⊥)
include c o tame

theorem separates_nhds {g g' : G} (n : ρ g A ≠ ρ g' A) : ∃ V ∈ 𝓝 g, ∃ V' ∈ 𝓝 g', ρ.Separates π A V V' := by
  have d := dist_pos.2 n
  obtain ⟨O, m, r⟩ := tame.exists_nhds (ε := dist (ρ g A) (ρ g' A) / 5) (by positivity)
  have e (g : G) : (· * g⁻¹) ⁻¹' O ∈ 𝓝 g := (continuous_mul_const _).tendsto' _ _ (mul_inv_cancel g) m
  have l : rk (ρ g (ρ.span O A) ⊓ ρ g' (ρ.span O A)) < 1 * rk A := by
    have := dist_triangle4 (ρ g A) (ρ g (ρ.span O A)) (ρ g' (ρ.span O A)) (ρ g' A)
    rw [Emb.dist_eq, Emb.dist_eq, dist_comm _ A, dist_of_le (ρ.self_le_span (A := A) (mem_of_mem_nhds m))] at this
    rw [rk_inf_eq_dist, Emb.rk_eq, Emb.rk_eq]; linarith
  refine ⟨_, e g, _, e g', Eventually.filter_mono nhdsWithin_le_nhds <| ((tendsto_id.mul_const _).eventually_const_le l).mono fun t l => ⟨1, fun s => ?_⟩⟩
  grw [rk_mono (inf_le_inf (span_power_le ..) (span_power_le ..)), ← apply_span, ← apply_span]
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (rk_nonneg _) l _).trans (one_mul _).ge)
  rw [← rk_power c ((On T).inf ((ρ g).on (ρ.on_span o)) ((ρ g').on (ρ.on_span o)))]
  simp only [power, Hom.map_inf, ← Finset.inf_inf]; rfl

variable [CompactSpace G]
include n

theorem rk_span_power_le (t0 : 0 < t) (t1 : t < 1) : ∃ C, ∀ s V, rk (ρ.span V (power π s A)) ≤ C * (rk A / t) ^ s.card := by
  have p : 0 < rk A := by simpa using rk_strictMono n.bot_lt
  obtain ⟨O, m, r⟩ := tame.exists_nhds (ε := rk A / t - rk A) (by rw [sub_pos, lt_div_iff₀ t0]; nlinarith)
  obtain ⟨C, h⟩ := ρ.exists_rk_span_le m
  refine ⟨C, fun s V => ?_⟩
  have := rk_nonneg (ρ.span O A)
  grw [rk_mono (ρ.span_mono (subset_univ V) le_rfl), h, rk_mono (span_power_le ..), rk_power c (ρ.on_span o), r, add_sub_cancel]

theorem Separates.mul_le (h : ρ.Separates π A V V') : ∀ᶠ t in 𝓝[<] 1, ∃ C, ∀ a b : Finset ℕ, b.card ≤ a.card + 1 →
    rk (ρ.span V (power π a A) ⊓ ρ.span V' (power π a A)) * rk (ρ.span V (power π b A)) ≤ C * (t * rk A) ^ (a.card + b.card) := by
  have I : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT one_pos
  have : Tendsto (fun t : ℝ => t ^ 3) (𝓝[<] 1) (𝓝[<] 1) := tendsto_nhdsWithin_iff.2
    ⟨((continuous_pow 3).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds, mem_of_superset I fun t m => pow_lt_one₀ m.1.le m.2 three_ne_zero⟩
  filter_upwards [this.eventually h, I] with t ⟨C, h⟩ ⟨t0, t1⟩
  obtain ⟨D, k⟩ := rk_span_power_le c o tame n t0 t1
  have C0 : 0 ≤ C := by simpa using (rk_nonneg _).trans (h ∅)
  have D0 : 0 ≤ D := by simpa using (rk_nonneg _).trans (k ∅ V)
  have := rk_nonneg A
  refine ⟨C * D / t ^ 2, fun a b l => (mul_le_mul (h a) (k b V) (rk_nonneg _) (by positivity)).trans ?_⟩
  calc _ = C * D / t ^ 2 * (t * rk A) ^ (a.card + b.card) * (t ^ (a.card + 1) / t ^ b.card) ^ 2 := by rw [div_pow]; field_simp; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (pow_le_pow_of_le_one t0.le t1.le l) (by positivity)))

theorem Separates.union (h : ρ.Separates π A V V') (k : ρ.Separates π A V V'') : ρ.Separates π A V (V' ∪ V'') := by
  filter_upwards [h.mul_le c o tame n, k.mul_le c o tame n] with t ⟨C, h⟩ ⟨D, k⟩
  refine ⟨C + D, fun s => ?_⟩
  obtain ⟨a, l, e⟩ := s.exists_subset_card_eq (Nat.div_le_self _ 2)
  have card := Finset.card_sdiff_add_card_eq_card l
  have le {a} (l : a ⊆ s) V : ρ.span V (power π s A) ≤ ρ.span V (power π a A) := ρ.span_mono le_rfl (Finset.inf_mono l)
  have oa V := ρ.on_span (V := V) (on_power (π := π) (s := a) o)
  have ob V : On (⋃ i ∈ a, π i '' T)ᶜ (ρ.span V (power π (s \ a) A)) := ρ.on_span <| On.compl (on_power o) <|
    disjoint_iUnion₂_left.2 fun i m => disjoint_iUnion₂_right.2 fun j m' => c.pairwise (by grind)
  replace h := h a (s \ a) (by omega); replace k := k (s \ a) a (by omega)
  rw [add_comm] at h; rw [card] at h k
  refine (rk_mono (inf_le_inf (le_inf (le l V) (le Finset.sdiff_subset V))
    (ρ.span_union.trans_le (sup_le_sup (le l V') (le Finset.sdiff_subset V''))))).trans
      ((rk_inf_inf_sup_le (oa _) (oa _) (ob _) (ob _)).trans (by linarith))

theorem separates (k : IsCompact V) (k' : IsCompact V') (h : ∀ g ∈ V, ∀ g' ∈ V', ρ g A ≠ ρ g' A) : ρ.Separates π A V V' := by
  refine .symm <| k.induction_on separates_empty (fun _ _ l h => h.subset l) (fun _ _ => .union c o tame n) fun g m => ?_
  suffices ∃ U ∈ 𝓝 g, ρ.Separates π A U V' from this.imp fun _ h => ⟨mem_nhdsWithin_of_mem_nhds h.1, h.2.symm⟩
  refine k'.induction_on ⟨univ, univ_mem, separates_empty⟩ (fun _ _ l h => h.imp fun _ h => ⟨h.1, h.2.subset l⟩) ?_ fun g' m' => ?_
  · exact fun _ _ ⟨_, m, h⟩ ⟨_, m', h'⟩ =>
      ⟨_, inter_mem m m', .union c o tame n (h.symm.subset inter_subset_left).symm (h'.symm.subset inter_subset_right).symm⟩
  · obtain ⟨U, u, U', u', h⟩ := separates_nhds c o tame (h g m g' m')
    exact ⟨U', mem_nhdsWithin_of_mem_nhds u', U, u, h⟩

end Action
end GaussianFoundations.Galois
end
end

-- Galois/Conjugate.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] {ε δ : ℝ} {S : Set Site}

theorem exists_common [Ranked Ω] {T : Type*} [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (P : ∀ {ι : Type} [Finite ι], (T → Ω.Sub ι) → Ω.Sub ι → Prop)
    (prod : ∀ {ι κ : Type} [Finite ι] [Finite κ] {A A'} {B : Ω.Sub ι} {B' : Ω.Sub κ}, P A B → P A' B' → P (fun t => (A t).prod (A' t)) (B.prod B'))
    (h : ∀ {ι : Type} [Finite ι] {A} {B : Ω.Sub ι}, P A B → Continuous A ∧ ∃ t, A t = B) :
    ∃ t, ∀ {ι : Type} [Finite ι] {A} {B : Ω.Sub ι}, P A B → A t = B := by
  let 𝒞 := {Z : Set T | ∃ (ι : Type) (_ : Finite ι) (A : T → Ω.Sub ι) (B : _), P A B ∧ {t | A t = B} = Z}
  suffices (⋂₀ 𝒞).Nonempty from this.imp fun t m _ _ _ _ p => m _ ⟨_, _, _, _, p, rfl⟩
  obtain e | n := 𝒞.eq_empty_or_nonempty; · simp [e]
  have := n.to_subtype
  have c : ∀ Z ∈ 𝒞, IsClosed Z := fun _ ⟨_, _, _, _, p, e⟩ => e ▸ isClosed_eq (h p).1 continuous_const
  refine IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed ?_ (fun _ ⟨_, _, _, _, p, e⟩ => e ▸ (h p).2) (fun Z m => (c Z m).isCompact) c
  rintro _ ⟨_, _, _, _, p, rfl⟩ _ ⟨_, _, _, _, q, rfl⟩
  exact ⟨_, ⟨_, _, _, _, prod p q, rfl⟩, by simp +contextual⟩

variable [Tensor L]

def Point.after {N : Lin} [Sited N] [Sited Ω] (x : Point N Ω) (σ : SitedFieldEmbedding L N) : Point L Ω := ⟨⟨x.toLax.comp σ.toLax, by simp⟩, by simp⟩

@[simp] theorem Point.after_apply {N : Lin} [Sited N] [Sited Ω] (x : Point N Ω) (σ : SitedFieldEmbedding L N) (X : L.Sub ι) : x.after σ X = x (σ X) := rfl

theorem Point.exc_mul_exc_le_of_nearIndep [Sited Ω] (x y : Point L Ω) {A B : L.Sub ι} {A' B' : L.Sub κ} (a : Indep A A') (b : Indep B B')
    (h : NearIndep δ (y A) (x B) (y A') (x B')) :
    exc (y A) (x B) * exc (y A') (x B') ≤ exc (y (A.tens A')) (x (B.left κ ⊔ B'.right ι)) + 8 * δ := by
  have t := excess_triangle₄ ((y A).tens (y A')) (y (A.tens A')) ((x B).left κ ⊔ (x B').right ι)
  have t' := excess_triangle₄ (y (A.tens A')) (x (B.left κ ⊔ B'.right ι)) ((x B).left κ ⊔ (x B').right ι)
  rw [excess_of_ge₂ (b := y _) (by simpa [tens] using y.inf_le (A.left κ) (A'.right ι))] at t
  rw [excess_of_ge₂ (a := x _) (by simpa using x.sup_le (B.left κ) (B'.right ι))] at t'
  have p := (abs_le.1 (h (y A) (by simp) (y A') (by simp))).2
  have q := (abs_le.1 (h (x B) (by simp) (x B') (by simp))).2
  simp only [Spec.rk_eq, rk_left_sup, rk_tens a, rk_tens b] at t t' p q
  linarith [h.exc_mul_exc_le_exc_tens_add]

theorem Test.passes [Tensor Ω] {N : SubField L} (t : Test N) (x y : Point L Ω) (h : 0 ≤ δ) : NearIndep δ (y t.A) (x t.B) (y t.A') (x t.B') :=
  let ⟨_, a, b, a', b'⟩ := t.on; nearIndep (y.on a) (x.on b) (y.on a') (x.on b') h

variable [Complete L] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

namespace Action
variable (ρ : Action G L)

theorem approximate (B : L.Sub ι) (e0 : 0 < ε) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ) (tests : List (Test (⊤ : SubField L))),
    ρ.fixed C ∧ ∀ {Ω : Lin} [Sited Ω] (x y : Point L Ω), dist (y C) (x C) ≤ δ → (∀ t ∈ tests, NearIndep δ (y t.A) (x t.B) (y t.A') (x t.B')) →
      ∃ g, dist (y B) (x (ρ g B)) < ε := by
  obtain ⟨η, h0, rfl⟩ : ∃ η > 0, ε = 6 * η := ⟨ε / 6, by positivity, by ring⟩
  obtain ⟨A, tame, -, near⟩ := ρ.exists_tame (on_univ B) h0
  obtain ⟨Y, r, ev⟩ := tame η h0
  obtain ⟨S, cS, oA, oY⟩ := Site.exists_large ((eventually_on A).and (eventually_on Y))
  have key (s : Finset G) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (P Z : L.Sub κ) (tests : List (Test (⊤ : SubField L))),
      (∀ g, ∀ h ∈ s, ρ g A ≤ ρ h Y → ρ g P ≤ Z) ∧ ∀ {Ω : Lin} [Sited Ω] (x y : Point L Ω),
        (∀ t ∈ tests, NearIndep δ (y t.A) (x t.B) (y t.A') (x t.B')) → (∀ h ∈ s, η ≤ exc (y A) (x (ρ h Y))) → δ < exc (y P) (x Z) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1 / 2, by norm_num, Unit, inferInstance, ⊤, ⊥, [], by simp, by norm_num⟩
    | cons h s _ ih =>
      obtain ⟨δ, d0, κ, _, P, Z, tests, le, big⟩ := ih
      obtain ⟨T, cT, oP, oZ⟩ := Site.exists_large ((eventually_on P).and (eventually_on Z))
      obtain ⟨π, d⟩ := Site.exists_disjoint cS cT
      have a := On.compl (On.image oA π) d; have b := On.compl (On.image ((ρ h).on oY) π) d
      refine ⟨min δ (δ * η / 9), by positivity, _, inferInstance, P.tens (perm π A), Z.left ι ⊔ (perm π (ρ h Y)).right κ,
        ⟨P, Z, _, _, by simp, T, oP, oZ, a, b⟩ :: tests, fun g k m l => ?_, fun x y pass far => ?_⟩
      · simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right, SitedFieldEmbedding.map_perm]
        obtain rfl | m := Finset.mem_cons.1 m
        exacts [le_sup_of_le_right (inf_le_of_right_le (right_mono ((perm π).mono l))), le_sup_of_le_left (inf_le_of_left_le (left_mono (le g k m l)))]
      rw [List.forall_mem_cons] at pass; rw [Finset.forall_mem_cons] at far
      have q := x.exc_mul_exc_le_of_nearIndep y ⟨T, oP, a⟩ ⟨T, oZ, b⟩ pass.1
      rw [x.map_perm, y.map_perm, Emb.excess_hom_eq] at q
      linarith [mul_lt_mul (big x y (fun t m => (pass.2 t m).mono inf_le_left) far.2) far.1 h0 (exc_nonneg ..), min_le_right δ (δ * η / 9)]
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun h => {g | ρ g A ≤ ρ h Y}) fun h =>
    ((Continuous.tendsto' (f := (· * h⁻¹)) (by fun_prop) h 1 (by simp)).eventually ev).mono fun g l => by simpa [mul_apply] using (ρ h).mono l
  obtain ⟨δ, d0, κ, _, P, Z, tests, le, big⟩ := key s
  refine ⟨δ, d0, κ, ‹_›, ρ.span .univ P, tests, ρ.fixed_span, fun x y agree pass => ?_⟩
  have l : ρ.span .univ P ≤ Z := ρ.span_le_iff.2 fun g m => let ⟨h, m, l⟩ := Set.mem_iUnion₂.1 (cover.ge m); le g h m l
  have := mt (big x y pass) (((excess_mono₃ (y.mono (ρ.self_le_span (Set.mem_univ _))) (x.mono l)).trans (excess_le_dist₂ ..)).trans agree).not_gt
  push Not at this
  obtain ⟨g, -, small⟩ := this
  have t := excess_triangle₄ (y A) (x (ρ g Y)) (x (ρ g A))
  rw [excess_of_ge₂ (a := x _) (x.mono ((ρ g).mono (by simpa using ev.self_of_nhds)))] at t
  have u := dist_eq_two_mul_excess (y A) (x (ρ g A))
  have v := x.dist_le (ρ g A) (ρ g B)
  simp only [Spec.rk_eq, Emb.rk_eq, Emb.dist_eq] at t u v
  exact ⟨g, by linarith [dist_triangle4 (y B) (y A) (x (ρ g A)) (x (ρ g B)), y.dist_le B A, dist_comm A B]⟩

theorem continuous_roots (B : L.Sub ι) (e0 : 0 < ε) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ), ρ.fixed C ∧
    ∀ {Ω : Lin} [Tensor Ω] (x y : Point L Ω), dist (y C) (x C) ≤ δ → ∃ g, dist (y B) (x (ρ g B)) < ε :=
  let ⟨δ, d0, κ, _, C, _, c, h⟩ := ρ.approximate B e0
  ⟨δ, d0, κ, _, C, c, fun x y d => h x y d fun t _ => t.passes x y d0.le⟩

theorem conjugate [Tensor Ω] (x y : Point L Ω) (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), ρ.fixed X → y X = x X) :
    ∃ g, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), y X = x (ρ g X) := by
  refine (exists_common (fun A B => ∃ X, (fun g => x (ρ g X)) = A ∧ y X = B) ?_ ?_).imp fun g e _ _ X => (e ⟨X, rfl, rfl⟩).symm
  · rintro _ _ _ _ _ _ _ _ ⟨X, rfl, rfl⟩ ⟨Y, rfl, rfl⟩; exact ⟨X.prod Y, by simp⟩
  rintro ι _ _ _ ⟨X, rfl, rfl⟩
  have c := x.continuous.comp (ρ.continuous X)
  refine ⟨c, (isCompact_range c).isClosed.closure_subset (Metric.mem_closure_range_iff.2 fun ε e0 => ?_)⟩
  obtain ⟨δ, d0, κ, _, C, c, k⟩ := ρ.continuous_roots X e0
  exact k x y (by simp [h κ C c, d0.le])

end Action

namespace GalExt
variable {K N : SubField L} (E : GalExt K N G)

theorem conjugate_point {Ω₁ : Lin} [Sited Ω₁] [Tensor Ω] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω)
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → y (τ X) = x (σ X)) : ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → y (τ X) = x (σ (E g X)) :=
  (E.action.conjugate (x.after σ.toSitedFieldEmbedding) (y.after τ.toSitedFieldEmbedding)
    fun ι _ X m => h ι _ (E.fixed_action.le m)).imp fun g e _ _ X m => by simpa [m] using e (N.toLin X)

theorem conjugate [Tensor Ω] (σ τ : PartialFieldEmb N Ω) (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), K X → τ X = σ X) :
    ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → τ X = σ (E g X) := E.conjugate_point σ τ (SitedFieldEmbedding.id Ω).toPoint (SitedFieldEmbedding.id Ω).toPoint h

theorem approximate {B : L.Sub ι} (b : N B) (e0 : 0 < ε) : ∃ δ > 0, ∃ (κ : Type) (_ : Finite κ) (C : L.Sub κ) (tests : List (Test N)), K C ∧
    ∀ {Ω₁ Ω₂ : Lin} [Sited Ω₁] [Sited Ω₂] (σ τ : PartialFieldEmb N Ω₁) (x y : Point Ω₁ Ω₂), dist (y (τ C)) (x (σ C)) ≤ δ →
      (∀ t ∈ tests, NearIndep δ (y (τ t.A)) (x (σ t.B)) (y (τ t.A')) (x (σ t.B'))) → ∃ g, dist (y (τ B)) (x (σ (E g B))) < ε := by
  obtain ⟨δ, d0, κ, _, C, tests, c, h⟩ := E.action.approximate (N.toLin B) e0
  refine ⟨δ, d0, κ, ‹_›, N.incl C, tests.map fun t => ⟨N.incl t.A, N.incl t.B, N.incl t.A', N.incl t.B', by simp, by simpa using t.on⟩,
    E.fixed_action.le c, fun σ τ x y d pass => ?_⟩
  rw [List.forall_mem_map] at pass
  simpa [b] using h (x.after σ.toSitedFieldEmbedding) (y.after τ.toSitedFieldEmbedding) d pass

end GalExt
end GaussianFoundations.Galois
end
end

-- Galois/NormalBasis/FactorExchange.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology Set
variable {L : Lin} [Tensor L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {Θ : L.Sub (Unit ⊕ Unit)} {P : L.Sub κ} {B : L.Sub ι}

theorem unpack_turn (h : IsPacking Θ) (X : L.Sub ι) : unpack (packAlong ι Θ) (turn Θ X) = X.left Unit := by
  simp [turn, (h.along ι).unpack_pack, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [h.rk_base])]

theorem rk_turn (h : IsPacking Θ) (X : L.Sub ι) : rk (turn Θ X) = rk X := by rw [← (h.along ι).rk_unpack, unpack_turn h]; simp

theorem dist_turn (h : IsPacking Θ) (X Y : L.Sub ι) : dist (turn Θ X) (turn Θ Y) = dist X Y := by
  rw [← (h.along ι).dist_unpack, unpack_turn h, unpack_turn h]; simp

theorem tens_turn_le (h : IsPacking Θ) (i : Indep P Θ) : P.tens (turn Θ B) ≤ turn Θ (P.tens B) := fun y m => by
  choose x b e using fun k => mem_turn.1 ((mem_tens.1 m).2 k)
  refine mem_turn.2 ⟨fun p => x p.1 p.2, mem_tens.2 ⟨fun j => ?_, b⟩, fun _ => e ..⟩
  have := (h.along κ).mem_pack_iff (X := P.left Unit) (x := fun p => x p.1 j) (y := fun k => y (k, j)) (mem_packAlong.2 fun _ => e ..)
  rw [h.pack_left i] at this
  exact mem_left.1 (this.1 ((mem_tens.1 m).1 j)) ()

namespace Action
variable [Complete L] {G : Type*} [Group G] [TopologicalSpace G] (ρ : Action G L) {V O : Set G} {S : Set Site} {η : ℝ}

section
variable {t : L.Sub κ → L.Sub ι → L.Sub μ} (p : IsProduct Indep t) (e : ∀ g X Y, ρ g (t X Y) = t (ρ g X) (ρ g Y)) (i : Indep P B)
include p e i

theorem le_rk_span_product : rk (ρ.span V P) * rk B ≤ rk (ρ.span V (t P B)) := by
  obtain ⟨S, oP, oB⟩ := i
  refine ρ.span_of_finset (p := (rk · * rk B ≤ _)) (isClosed_le (by (have mathRule0 := @GaussianFoundations.continuous_rk.{0}; fun_prop)) continuous_const) fun s l =>
    le_trans ?_ (rk_mono (Finset.sup_le (s := s) fun g m => ρ.le_span (l m)))
  clear l
  induction s using Finset.cons_induction with
  | empty => simp
  | cons g s _ h =>
    have := excess_mono₃ (le_refl (ρ g (t P B))) (show s.sup (ρ · (t P B)) ≤ t (s.sup (ρ · P)) ⊤ from
      Finset.sup_le fun g m => e .. ▸ p.mono (Finset.le_sup (f := (ρ · P)) m) le_top)
    rw [excess_eq_rank_sub_rank_inf₂, e, p.inf, inf_top_eq, p.rk_eq ⟨S, (ρ g).on oP, (ρ g).on oB⟩,
      p.rk_eq ⟨S, (On S).inf ((ρ g).on oP) ((On S).finsetSup fun g _ => (ρ g).on oP), (ρ g).on oB⟩, ← sub_mul, ← excess_eq_rank_sub_rank_inf₂, ← e] at this
    simp only [exc, Emb.rk_eq, Finset.sup_cons] at this ⊢; linarith

theorem rk_span_product_le : rk (ρ.span V (t P B)) ≤ rk (ρ.span V P) * rk (ρ.span V B) :=
  (rk_mono (ρ.span_le_iff.2 fun _ m => e .. ▸ p.mono (ρ.le_span m) (ρ.le_span m))).trans_eq
    (p.rk_eq (i.imp fun _ o => ⟨ρ.on_span o.1, ρ.on_span o.2⟩))

end

variable [IsTopologicalGroup G] [CompactSpace G]

theorem exists_spreader (h : O ∈ 𝓝 1) (c : S.Countable) (p : 0 < η) : ∃ (κ : Type) (_ : Finite κ) (P : L.Sub κ), On Sᶜ P ∧ 0 < rk (ρ.span univ P) ∧
    ∀ B : L.Sub ι, Indep P B → rk (ρ.span univ (P.tens B)) ≤ (1 + η) * rk (ρ.span univ P) * rk (ρ.span O B) := by
  let good (r : ℝ) := ∀ (κ : Type) [Finite κ] (P : L.Sub κ), rk (ρ.span univ P) ≤ r * rk (ρ.span O P)
  have one r (h : good r) : 1 ≤ r := by simpa [top_unique (ρ.self_le_span _), mem_of_mem_nhds ‹O ∈ _›] using h Unit ⊤
  obtain ⟨n, e⟩ := ρ.exists_rk_span_le h
  have ne : Set.Nonempty {r | good r} := ⟨n, fun _ _ => e⟩
  obtain ⟨r, g, l⟩ := exists_lt_of_csInf_lt ne (lt_mul_of_one_lt_right (one_pos.trans_le (le_csInf ne one)) (lt_add_of_pos_right 1 p))
  have bad : ¬good (r / (1 + η)) := notMem_of_lt_csInf ((div_lt_iff₀ (by linarith)).2 l) ⟨1, one⟩
  simp only [good, not_forall, not_le] at bad
  obtain ⟨κ, _, P, l⟩ := bad
  obtain ⟨π, o⟩ := exists_on_compl c P
  have r0 := one_pos.trans_le (one r g)
  refine ⟨κ, _, perm π P, o, ?_, fun B i => ?_⟩
  · rw [span_perm, Emb.rk_eq]; exact l.trans_le' (mul_nonneg (by positivity) (rk_nonneg _))
  · rw [div_mul_eq_mul_div, div_lt_iff₀' (by linarith)] at l
    grw [g _ ((perm π P).tens B), ρ.rk_span_product_le isProduct_tens (by simp [tens]) i]
    simp only [span_perm, Emb.rk_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right l.le (rk_nonneg _)

theorem swaps {k : SubField L} (l : k ≤ ρ.fixed) (h : k.Swaps ρ.fixed) : k.Swaps ⊤ := by
  intro π R cR f ι _ X _ ε p
  obtain ⟨S, cS, oX⟩ := exists_on X
  obtain ⟨A, t, oA, d⟩ := ρ.exists_tame oX (by positivity : 0 < ε / 4)
  obtain ⟨η, q, small⟩ := (show ∀ᶠ η in 𝓝 (0 : ℝ), (1 + η) * (rk A + η) + η < rk A + ε / 4 from
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨O, m, r⟩ := t.exists_nhds q
  obtain ⟨κ, _, P, o, pos, up⟩ := ρ.exists_spreader (ι := ι) m ((cS.union cR).union ((cS.union cR).image π)) q
  obtain ⟨T, s, cT, oP⟩ := On.exists_countable o
  obtain ⟨d₁, d₂⟩ := disjoint_union_left.1 (subset_compl_iff_disjoint_left.1 s)
  obtain ⟨σ, e, e'⟩ := Site.exists_glue₂ (cS.union cR) cT π 1 d₁ (by simpa using d₂)
  have iA : Indep P A := On.indep oP (On.inl oA) d₁.symm
  obtain ⟨Θ, mem, o, pk, near⟩ := h σ _ (cR.union cT) (fun s m => m.elim (fun m => (e s (.inr m)).trans (f s m)) (e' s))
    (ρ.fixed_span (A := P.tens A)) _ (mul_pos q pos)
  refine ⟨Θ, mem, On.mono o (by simp), pk, ?_⟩
  have iΘ : Indep P Θ := On.indep_compl (On.inr oP) o
  have i₁ : Indep P (turn Θ A) := Indep.symm ((Apart P).pack ((Apart P).packAlong iΘ.symm) ((Apart P).left iA.symm))
  have i₂ : Indep P (perm π A) := On.indep oP (On.image (On.inl oA) π) d₂.symm
  set Y := ρ.span univ (P.tens A)
  have le : P.tens (turn Θ A ⊔ perm π A) ≤ turn Θ Y ⊔ perm σ Y := by
    rw [tens_sup i₁ i₂]
    refine sup_le_sup ((tens_turn_le pk iΘ).trans (pack_mono (left_mono (ρ.self_le_span trivial)))) ?_
    simpa only [perm_tens, On.fixed oP e', On.congr (On.inl oA) e] using (perm σ).mono (ρ.self_le_span (A := P.tens A) (mem_univ _))
  replace le := rk_mono ((ρ.span_le_iff (V := univ)).2 fun g _ => ((ρ g).mono le).trans_eq <| show _ = turn Θ Y ⊔ perm σ Y by
    simp [Y, ρ.fixed_apply.1 (l mem), ρ.fixed_apply.1 ρ.fixed_span])
  have : rk (turn Θ A ⊔ perm π A) ≤ (1 + η) * (rk A + η) + η := le_of_mul_le_mul_left (by
    have a := (excess_le_dist₂ ..).trans near.le
    have b := up A iA
    grw [r] at b
    rw [exc, Emb.rk_eq] at a
    linarith [ρ.le_rk_span_product (V := univ) isProduct_tens (by simp [tens]) (i₁.sup_right i₂)]) pos
  rw [rk_sup_eq_dist, rk_turn pk, Emb.rk_eq] at this
  linarith [dist_triangle4 (turn Θ X) (turn Θ A) (perm π A) (perm π X), dist_turn pk X A, (perm π).dist_eq A X, dist_comm A X]

theorem rich {F : SubField L} (h : ρ.fixed.Rich) (l : ρ.fixed ≤ F) : F.Rich := ⟨h.1.mono l, (ρ.swaps le_rfl h.2).mono l le_top⟩

end Action
end GaussianFoundations.Galois
end
end

-- Galois/AutomorphismGroup.lean
section
noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub Filter Topology
variable {L : Lin}

structure BundledSubspace (L : Lin) where
  {ι : Type}
  [finite : Finite ι]
  val : L.Sub ι

instance fgx887_1 : FoundationFieldType (@BundledSubspace.finite) := @BundledSubspace.finite

variable [Sited L]

instance : Monoid (SitedFieldEmbedding L L) where
  mul σ τ := τ.comp σ
  one := .id L
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

variable (L) in
theorem exists_aut : ∃ (A : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : IsTopologicalGroup A) (_ : T2Space A) (ρ : Action A L), ρ.Faithful ∧
    (∀ σ : SitedFieldEmbedding L L, σ.Surjective → ∃ g, ρ g = σ) ∧
      ∀ (l : Filter A) g, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Tendsto (ρ · X) l (𝓝 (ρ g X))) → l ≤ 𝓝 g := by
  have : Small.{0} (SitedFieldEmbedding L L)ˣ := small_of_injective (f := fun (σ : (SitedFieldEmbedding L L)ˣ) n (X : L.Sub (Fin n)) => σ.1 X) fun σ τ h =>
    Units.ext (SitedFieldEmbedding.ext fun ι _ X => by simpa using congrFun₂ h _ (X.reindex (Finite.equivFin ι)))
  obtain ⟨A, _, ⟨e⟩⟩ : ∃ (A : Type) (_ : Group A), Nonempty (A ≃* (SitedFieldEmbedding L L)ˣ) := ⟨Shrink.{0} (SitedFieldEmbedding L L)ˣ, inferInstance, ⟨Shrink.mulEquiv⟩⟩
  let v (g : A) (p : BundledSubspace L) := (e g).1 p.val
  let _ : TopologicalSpace A := .induced v inferInstance
  have emb : IsEmbedding v := ⟨⟨rfl⟩, fun g h q => e.injective (Units.ext (SitedFieldEmbedding.ext fun ι _ X => congrFun q ⟨X⟩))⟩
  let ρ : Action A L := ⟨fun g => e g, fun _ => by rw [e.map_one]; rfl, fun _ _ _ => by rw [map_mul]; rfl,
    fun X => (continuous_apply (BundledSubspace.mk X)).comp emb.continuous⟩
  have lim (l : Filter A) g (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Tendsto (ρ · X) l (𝓝 (ρ g X))) : l ≤ 𝓝 g :=
    tendsto_id'.1 (emb.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun p => h _ p.val))
  refine ⟨A, _, _, ?_, emb.t2Space, ρ, fun g h => emb.injective (funext fun p => (h _ p.val).trans (ρ.one_apply _).symm), fun σ s => ?_, lim⟩
  · clear_value ρ
    refine @IsTopologicalGroup.mk _ _ _ ⟨continuous_iff_continuousAt.2 fun p => lim _ _ fun ι _ X => ?_⟩
      ⟨continuous_iff_continuousAt.2 fun g => lim _ _ fun ι _ X => ?_⟩ <;> rw [tendsto_map'_iff]
    · have := continuous_prod_of_continuous_lipschitzWith (fun p : L.Sub ι × A => ρ p.2 p.1) 1 ρ.continuous fun g => (ρ g).isometry.lipschitzWith
      simpa only [Function.comp_def, ρ.mul_apply] using (this.comp (((ρ.continuous X).comp continuous_fst).prodMk continuous_snd)).tendsto p
    · refine tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 ((ρ.continuous (ρ g⁻¹ X)).tendsto g)).congr fun h => ?_)
      rw [← (ρ h⁻¹).dist_eq, dist_comm]; simp
  choose f q using @s
  let τ : SitedFieldEmbedding L L := ⟨⟨.mk' f (by simp [← σ.eq_iff, -Emb.eq_iff, q]) (by simp [← σ.eq_iff, -Emb.eq_iff, q]) (by simp [← σ.eq_iff, -Emb.eq_iff, q]),
    fun X => (σ.rk_eq _).symm.trans (congrArg rk (q X))⟩, fun g X => σ.eq_iff.1 (show σ (f _) = σ (perm g (f _)) by simp only [σ.map_perm, q])⟩
  exact ⟨e.symm ⟨σ, τ, SitedFieldEmbedding.ext fun _ _ X => σ.eq_iff.1 (q (σ X)), SitedFieldEmbedding.ext fun _ _ => q⟩, by simp [ρ]⟩

variable [Complete L] {I : Type*} (l : Filter I) [l.NeBot] (σ : I → SitedFieldEmbedding L L)

def convergent : SubField L where
  Mem X := ∃ Y, Tendsto (σ · X) l (𝓝 Y)
  top := ⟨⊤, by simp⟩
  inf := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, by simpa using h.inf_nhds k⟩
  map {_ _ _ _ f _} := fun ⟨_, h⟩ => ⟨_, by simpa using tendsto_mapSub f h⟩
  comap {_ _ _ _ f _} := fun ⟨_, h⟩ => ⟨_, by simpa using tendsto_comapSub f h⟩
  perm_mem g _ := fun ⟨Y, h⟩ => ⟨_, by simpa [Function.comp_def] using ((perm g).continuous.tendsto Y).comp h⟩
  closed ι _ := isClosed_of_closure_subset fun X h => cauchy_map_iff_exists_tendsto.1 <| Metric.cauchy_iff.2 ⟨inferInstance, fun ε e0 => by
    obtain ⟨X', ⟨Y, t⟩, d⟩ := Metric.mem_closure_iff.1 h (ε / 4) (by positivity)
    refine ⟨{Z | dist Z Y < ε / 2}, (Metric.tendsto_nhds.1 t (ε / 4) (by positivity)).mono fun i k => show dist (σ i X) Y < ε / 2 from ?_,
      fun a (x : dist a Y < ε / 2) b (y : dist b Y < ε / 2) => by linarith [dist_triangle_right a b Y]⟩
    linarith [dist_triangle (σ i X) (σ i X') Y, (σ i).dist_eq X X']⟩

theorem exists_pointwise (h : ⊤ ≤ convergent l σ) : ∃ τ : SitedFieldEmbedding L L, ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Tendsto (σ · X) l (𝓝 (τ X)) := by
  choose f t using fun (ι : Type) [Finite ι] (X : L.Sub ι) => show ∃ Y, Tendsto (σ · X) l (𝓝 Y) from h (X := X) trivial
  exact ⟨⟨⟨.mk' (f _) (fun X Y => tendsto_nhds_unique (t ..) (by simpa using (t _ X).inf_nhds (t _ Y)))
    (fun m X => tendsto_nhds_unique (t ..) (by simpa using tendsto_mapSub m (t _ X)))
    fun m X => tendsto_nhds_unique (t ..) (by simpa using tendsto_comapSub m (t _ X)),
    fun X => tendsto_nhds_unique ((continuous_rk.tendsto _).comp (t _ X)) (by simp [Function.comp_def])⟩,
    fun g X => tendsto_nhds_unique (t ..) ((((perm g).continuous.tendsto _).comp (t _ X)).congr (by simp))⟩, t _⟩

theorem exists_compact_action (K : SubField L) (h : ∀ F, K ≤ F → (∀ (ι : Type) [Finite ι] (X : L.Sub ι) (R : Set (L.Sub ι)), IsCompact R →
    (∀ σ : SitedFieldEmbedding L L, K ≤ .equalizer σ (.id L) → σ X ∈ R) → F X) → ⊤ ≤ F) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G) (ρ : Action G L),
      K ≤ ρ.fixed ∧ ∀ σ : SitedFieldEmbedding L L, K ≤ .equalizer σ (.id L) → ∃ g, ρ g = σ := by
  have conv {I : Type} (𝒰 : Ultrafilter I) (σ : I → SitedFieldEmbedding L L) (k : ∀ i, K ≤ .equalizer (σ i) (.id L)) : ⊤ ≤ convergent 𝒰.1 σ :=
    h _ (fun _ _ X x => ⟨X, tendsto_nhds_of_eventually_eq (.of_forall fun i => k i x)⟩) fun ι _ X R c m =>
      (c.ultrafilter_le_nhds' (𝒰.map (σ · X)) (Eventually.of_forall (f := 𝒰.1) fun i => m _ (k i))).imp fun _ => And.right
  have onto (σ : SitedFieldEmbedding L L) (k : K ≤ .equalizer σ (.id L)) : σ.Surjective := fun {ι} _ X => by
    obtain ⟨Y, t⟩ := conv (hyperfilter ℕ) (σ ^ ·) (fun n _ _ Z z => n.rec rfl fun _ e => (congrArg (σ ·) e).trans (k z)) (X := X) trivial
    refine σ.range_apply.1 (σ.range.closed.of_dist fun ε e0 => ?_)
    have f := frequently_atTop.1 ((Metric.tendsto_nhds.1 t (ε / 2) (by positivity)).frequently.filter_mono Nat.hyperfilter_le_atTop)
    obtain ⟨m, -, a⟩ := f 0; obtain ⟨n, l, b⟩ := f (m + 1)
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + m := ⟨n - m - 1, by omega⟩
    refine ⟨_, σ.range_self ((σ ^ j) X), ((σ ^ m).dist_eq ..).symm.trans_lt ((dist_triangle_right _ _ Y).trans_lt ?_)⟩
    dsimp only at b; rw [pow_add] at b; exact (add_lt_add a b).trans_eq (add_halves ε)
  obtain ⟨A, _, _, _, _, ρ, -, all, lim⟩ := exists_aut L
  refine ⟨ρ.fixing K, _, _, inferInstance, isCompact_iff_compactSpace.1 (isCompact_iff_ultrafilter_le_nhds'.2 fun 𝒰 m => ?_), ρ.restrict _,
    fun _ _ _ x => (Action.fixed_apply _).2 fun g => g.2 x, fun σ k => ?_⟩
  · classical
    obtain ⟨τ, t⟩ := exists_pointwise _ _ (conv 𝒰 (fun g => if g ∈ ρ.fixing K then ρ g else .id L) fun g => by
      split; exacts [‹g ∈ _›, fun _ _ _ _ => rfl])
    replace t (ι : Type) [Finite ι] (X : L.Sub ι) : Tendsto (ρ · X) 𝒰 (𝓝 (τ X)) := (t X).congr' (mem_of_superset m fun g (k : g ∈ ρ.fixing K) => by simp [k])
    have k : K ≤ .equalizer τ (.id L) := fun ι _ X x =>
      tendsto_nhds_unique (t ι X) (tendsto_nhds_of_eventually_eq (mem_of_superset m fun _ k => ρ.mem_fixing.1 k x))
    obtain ⟨g, rfl⟩ := all τ (onto τ k)
    exact ⟨g, k, lim _ g t⟩
  · obtain ⟨g, rfl⟩ := all σ (onto σ k); exact ⟨⟨g, k⟩, rfl⟩

end GaussianFoundations.Galois
end
end

