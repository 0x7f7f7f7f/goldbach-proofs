import Conjectures.Bsd.PortErStripZeroFree.L004
import Conjectures.Bsd.PortErStripZeroFree.L019

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CategoriesAndStructures/Elements.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits Function Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] {A B E W W' : C} {ι κ : Type}

instance instHasFiniteBiproducts_gaussianModel : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts

variable (C) in
abbrev embedding := Abelian.FreydMitchell.functor C

instance : (embedding C).Additive := Functor.additive_of_preserves_binary_products _

def FreydMitchellElements (A : C) : Type := (embedding C).obj A

instance : AddCommGroup (FreydMitchellElements A) := inferInstanceAs (AddCommGroup ((embedding C).obj A))

def el (f : A ⟶ B) : FreydMitchellElements A →+ FreydMitchellElements B := ((embedding C).map f).hom.toAddMonoidHom

@[simp] theorem elementMap_id (a : FreydMitchellElements A) : el (𝟙 A) a = a := by unfold el; rw [(embedding C).map_id]; rfl
@[simp] theorem elementMap_comp₂ (f : A ⟶ B) (g : B ⟶ E) (a : FreydMitchellElements A) : el (f ≫ g) a = el g (el f a) := by
  unfold el; rw [(embedding C).map_comp]; rfl
@[simp] theorem elementMap_add (f g : A ⟶ B) (a : FreydMitchellElements A) : el (f + g) a = el f a + el g a := by unfold el; rw [(embedding C).map_add]; rfl
@[simp] theorem elementMap_zero (a : FreydMitchellElements A) : el (0 : A ⟶ B) a = 0 := by unfold el; rw [(embedding C).map_zero]; rfl

theorem elementMap_ext {f g : A ⟶ B} (h : ∀ a, el f a = el g a) : f = g := (embedding C).map_injective (by ext a; exact h a)

theorem mono_iff {f : A ⟶ B} : Mono f ↔ Injective (el f) :=
  ((embedding C).mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective _)

theorem epi_iff {f : A ⟶ B} : Epi f ↔ Surjective (el f) :=
  ((embedding C).epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective _)

theorem exact_iff (S : ShortComplex C) : S.Exact ↔ ∀ b, el S.g b = 0 → ∃ a, el S.f a = b :=
  (S.exact_map_iff_of_faithful (embedding C)).symm.trans (ShortComplex.moduleCat_exact_iff _)

theorem el_injective₂ (f : A ⟶ B) [Mono f] : Injective (el f) := mono_iff.1 ‹_›
theorem elements_surjective_of_epi (f : A ⟶ B) [Epi f] : Surjective (el f) := epi_iff.1 ‹_›
@[simp] theorem el_eq_zero_iff (f : A ⟶ B) [Mono f] {a} : el f a = 0 ↔ a = 0 := map_eq_zero_iff _ (el_injective₂ f)

theorem elements_exact_of_exact {S : ShortComplex C} (h : S.Exact) : Exact (el S.f) (el S.g) := fun b =>
  ⟨(exact_iff S).1 h b, by rintro ⟨a, rfl⟩; rw [← elementMap_comp₂, S.zero, elementMap_zero]⟩

theorem shortComplex_exact_of_exact_el {f : A ⟶ B} {g : B ⟶ E} (h : Exact (el f) (el g)) : ∃ w, (ShortComplex.mk f g w).Exact :=
  ⟨elementMap_ext fun a => by simpa using h.apply_apply_eq_zero a, (exact_iff _).2 fun b => (h b).1⟩

set_option maxHeartbeats 2400000 in
theorem exists_ker (f : A ⟶ B) : ∃ (K : C) (k : K ⟶ A), Mono k ∧ Exact (el k) (el f) :=
  ⟨_, kernel.ι f, inferInstance, elements_exact_of_exact (ShortComplex.exact_kernel f)⟩

set_option maxHeartbeats 2400000 in
theorem exists_coker (f : A ⟶ B) : ∃ (Q : C) (q : B ⟶ Q), Epi q ∧ Exact (el f) (el q) :=
  ⟨_, cokernel.π f, inferInstance, elements_exact_of_exact (ShortComplex.exact_cokernel f)⟩

theorem exists_image (f : A ⟶ B) : ∃ (I : C) (e : A ⟶ I) (m : I ⟶ B), Epi e ∧ Mono m ∧ e ≫ m = f :=
  ⟨_, _, _, inferInstance, inferInstance, image.fac f⟩

def ev (f : ι → (A ⟶ W)) : FreydMitchellElements A →+ (ι → FreydMitchellElements W) := .mk' (fun a i => el (f i) a) fun _ _ => by ext; simp

@[simp] theorem ev_apply (f : ι → (A ⟶ W)) (a i) : ev f a i = el (f i) a := rfl
@[simp] theorem ev_comp (u : B ⟶ A) (f : ι → (A ⟶ W)) (b) : ev (fun i => u ≫ f i) b = ev f (el u b) := by ext; simp

@[simp] theorem ev_app (m : Mat ι κ) (f : ι → (A ⟶ W)) (a) : ev (m.app f) a = m.app (ev f a) :=
  funext fun k => (m.app_natural (.mk' (fun u : A ⟶ W => el u a) (elementMap_add · · a)) f k).symm

variable [Finite ι] [Finite κ]

theorem ev_biproduct : Bijective (ev (biproduct.π fun _ : ι => W)) := by
  classical
  have := Fintype.ofFinite ι
  refine bijective_iff_has_inverse.2 ⟨fun x => ∑ i, el (biproduct.ι (fun _ => W) i) (x i), fun a => ?_, fun x => funext fun i => ?_⟩
  · have := congrArg (AddMonoidHom.mk' (fun u => el u a) (elementMap_add · · a)) (biproduct.total (f := fun _ : ι => W))
    rw [map_sum] at this; simpa using this
  · rw [ev_apply, map_sum, Finset.sum_eq_single i (fun j _ h => by rw [← elementMap_comp₂, biproduct.ι_π_ne _ h, elementMap_zero]) (by simp),
      ← elementMap_comp₂, biproduct.ι_π_self, elementMap_id]

variable (ι W) in
theorem exists_sum : ∃ (E : C) (p : ι → (E ⟶ W)), Bijective (ev p) ∧ ∀ {A : C} (f : ι → (A ⟶ W)), ∃ u, (fun i => u ≫ p i) = f :=
  ⟨_, _, ev_biproduct, fun f => ⟨biproduct.lift f, by simp⟩⟩

theorem exists_preimage (f : ι → (A ⟶ W)) (g : ι → (B ⟶ W)) :
    ∃ (K : C) (k : K ⟶ A), Mono k ∧ ∀ a, (∃ b, ev g b = ev f a) ↔ ∃ x, el k x = a := by
  obtain ⟨E, p, hp, h⟩ := exists_sum W ι
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro (h f) (h g)
  obtain ⟨Q, q, -, hq⟩ := exists_coker g
  obtain ⟨K, k, m, hk⟩ := exists_ker (f ≫ q)
  exact ⟨K, k, m, fun a => by simpa [hp.1.eq_iff, hq _] using hk a⟩

abbrev lin (W : C) : Lin where
  M := FreydMitchellElements W
  IsSub {ι} X := ∃ (A : C) (f : ι → (A ⟶ W)), (ev f).range = X
  top := ⟨_, _, AddMonoidHom.range_eq_top.2 ev_biproduct.2⟩
  inf := by
    rintro ι _ _ _ ⟨A, f, rfl⟩ ⟨B, g, rfl⟩
    obtain ⟨K, k, -, h⟩ := exists_preimage f g
    refine ⟨K, fun i => k ≫ f i, ?_⟩
    ext x; simp only [AddMonoidHom.mem_range, ev_comp, AddSubgroup.mem_inf]
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨⟨_, rfl⟩, (h _).2 ⟨y, rfl⟩⟩, by rintro ⟨⟨a, rfl⟩, e⟩; exact ((h a).1 e).imp fun _ => congrArg _⟩
  map := by rintro ι κ _ _ m _ ⟨A, f, rfl⟩; exact ⟨A, m.app f, by ext; simp⟩
  comap := by
    rintro ι κ _ _ m _ ⟨B, g, rfl⟩
    obtain ⟨E, p, hp, -⟩ := exists_sum W ι
    obtain ⟨K, k, -, h⟩ := exists_preimage (m.app p) g
    refine ⟨K, fun i => k ≫ p i, ?_⟩
    ext x; obtain ⟨a, rfl⟩ := hp.2 x
    simpa [hp.1.eq_iff] using (h a).symm

abbrev SumSubobject (W : C) (ι : Type) := (lin W).Sub ι

def im (f : ι → (A ⟶ W)) : SumSubobject W ι := ⟨(ev f).range, A, f, rfl⟩

theorem mem_im {f : ι → (A ⟶ W)} {x} : x ∈ im f ↔ ∃ a, ev f a = x := .rfl
@[simp] theorem ev_mem (f : ι → (A ⟶ W)) (a) : ev f a ∈ im f := ⟨a, rfl⟩
theorem im_le {f : ι → (A ⟶ W)} {X : SumSubobject W ι} : im f ≤ X ↔ ∀ a, ev f a ∈ X :=
  ⟨fun h a => h (ev_mem f a), by rintro h _ ⟨a, rfl⟩; exact h a⟩

theorem im_le_im (u : B ⟶ A) {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (h : ∀ i, g i = u ≫ f i) : im g ≤ im f := by
  rw [funext h]; exact im_le.2 fun a => by simp

theorem im_eq_im (u : B ⟶ A) [Epi u] {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (h : ∀ i, g i = u ≫ f i) : im g = im f :=
  (im_le_im u h).antisymm <| im_le.2 <| (elements_surjective_of_epi u).forall.2 fun b => ⟨b, by rw [funext h, ev_comp]⟩

theorem exists_im (X : SumSubobject W ι) : ∃ (A : C) (f : ι → (A ⟶ W)), Injective (ev f) ∧ im f = X := by
  obtain ⟨_, A, f, rfl⟩ := X
  obtain ⟨E, p, hp, h⟩ := exists_sum W ι
  obtain ⟨u, rfl⟩ := h f
  obtain ⟨I, e, m, _, _, rfl⟩ := exists_image u
  exact ⟨I, fun i => m ≫ p i, fun a b h => el_injective₂ m (hp.1 (by simpa using h)), (im_eq_im e (by simp)).symm⟩

theorem exists_lift {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (hf : Injective (ev f)) (l : im g ≤ im f) : ∃ u, (fun i => u ≫ f i) = g := by
  obtain ⟨E, p, hp, h⟩ := exists_sum W ι
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro (h f) (h g)
  have : Mono f := mono_iff.2 fun a b e => hf (by simp [e])
  refine ⟨Abelian.monoLift f g (elementMap_ext fun b => ?_), by simp⟩
  obtain ⟨a, e⟩ := im_le.1 l b
  rw [ev_comp, ev_comp] at e
  rw [elementMap_comp₂, ← hp.1 e, ← elementMap_comp₂, cokernel.condition, elementMap_zero, elementMap_zero]

theorem mono_of_ev {u : B ⟶ A} {f : ι → (A ⟶ W)} (h : Injective (ev fun i => u ≫ f i)) : Mono u :=
  mono_iff.2 fun a b e => h (by simp [e])

theorem ev_comp_inj (u : B ⟶ A) [Mono u] {f : ι → (A ⟶ W)} (h : Injective (ev f)) : Injective (ev fun i => u ≫ f i) :=
  fun a b e => el_injective₂ u (h (by simpa using e))

theorem ev_unit_inj (u : A ⟶ W) [Mono u] : Injective (ev fun _ : Unit => u) := fun _ _ e => el_injective₂ u (congrFun e ())

theorem map_im (m : Mat ι κ) (f : ι → (A ⟶ W)) : (im f).map m = im (m.app f) := by apply Lin.Sub.ext; intro; simp [mem_im]
theorem reindex_im (e : ι ≃ κ) (f : ι → (A ⟶ W)) : (im f).reindex e = im fun k => f (e.symm k) := by
  rw [reindex_eq_map, map_im, Mat.pull_app]
@[simp] theorem im_zero : im (fun _ : ι => (0 : A ⟶ W)) = ⊥ := le_bot_iff.1 (im_le.2 fun a => by simp [funext_iff])
theorem im_epi (u : A ⟶ W) [Epi u] : im (fun _ : Unit => u) = ⊤ :=
  top_le_iff.1 fun x _ => (elements_surjective_of_epi u (x ())).imp fun _ h => funext fun _ => h

def push (u : W ⟶ W') (X : SumSubobject W ι) : SumSubobject W' ι := ⟨X.group.map ((el u).compLeft ι), by
  obtain ⟨_, A, f, rfl⟩ := X
  exact ⟨A, fun i => f i ≫ u, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

theorem mem_push {u : W ⟶ W'} {X : SumSubobject W ι} {y} : y ∈ push u X ↔ ∃ x ∈ X, (fun i => el u (x i)) = y := .rfl

@[simp] theorem push_im (u : W ⟶ W') (f : ι → (A ⟶ W)) : push u (im f) = im fun i => f i ≫ u := by
  apply Lin.Sub.ext; intro; simp only [mem_push, mem_im, exists_exists_eq_and]; simp [funext_iff]

@[simp] theorem push_id (X : SumSubobject W ι) : push (𝟙 W) X = X := by obtain ⟨A, f, -, rfl⟩ := exists_im X; simp
@[simp] theorem push_push (u : W ⟶ W') (v : W' ⟶ E) (X : SumSubobject W ι) : push v (push u X) = push (u ≫ v) X := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X; simp

theorem push_sup (u : W ⟶ W') (X Y : SumSubobject W ι) : push u (X ⊔ Y) = push u X ⊔ push u Y :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_sup X.group Y.group _) x

theorem mem_push_iso {u : W ⟶ W'} [IsIso u] {X : SumSubobject W ι} {y} : y ∈ push u X ↔ (fun i => el (inv u) (y i)) ∈ X :=
  ⟨by rintro ⟨x, h, rfl⟩; simpa [← elementMap_comp₂] using h, fun h => ⟨_, h, by ext; simp [← elementMap_comp₂]⟩⟩

def pushHom (u : W ⟶ W') [IsIso u] : Hom (lin W) (lin W') := .mk' (push u) (fun X Y => by apply Lin.Sub.ext; intro; simp [mem_push_iso])
  (fun m X => by apply Lin.Sub.ext; intro; simp [mem_push, funext (m.app_natural (el u) _)])
  fun m X => by apply Lin.Sub.ext; intro; simp [mem_push_iso, funext (m.app_natural (el (inv u)) _)]

@[simp] theorem pushHom_apply (u : W ⟶ W') [IsIso u] (X : SumSubobject W ι) : pushHom u X = push u X := rfl

structure IsQuot (X' X : SumSubobject W ι) (Q : C) : Prop where
  le : X' ≤ X
  out : ∃ (A : C) (f : ι → (A ⟶ W)) (q : A ⟶ Q), Injective (ev f) ∧ im f = X ∧ Epi q ∧ ∀ a, el q a = 0 ↔ ev f a ∈ X'

variable {X' X Z : SumSubobject W ι} {Q : C}

theorem exists_quot (l : X' ≤ X) : ∃ Q, IsQuot X' X Q := by
  obtain ⟨⟨A, f, hf, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im X')
  obtain ⟨u, rfl⟩ := exists_lift hf l
  obtain ⟨Q, q, e, hq⟩ := exists_coker u
  exact ⟨Q, l, A, f, q, hf, rfl, e, fun a => by simp [hq a, mem_im, hf.eq_iff]⟩

theorem isQuot_im {f : ι → (A ⟶ W)} (hf : Injective (ev f)) : IsQuot ⊥ (im f) A :=
  ⟨bot_le, A, f, 𝟙 A, hf, rfl, inferInstance, fun a => by simp [map_eq_zero_iff _ hf]⟩

theorem isQuot_top (W : C) : IsQuot ⊥ (⊤ : SumSubobject W Unit) W := im_epi (𝟙 W) ▸ isQuot_im (ev_unit_inj _)

namespace IsQuot

theorem reindex (h : IsQuot X' X Q) (e : ι ≃ κ) : IsQuot (X'.reindex e) (X.reindex e) Q := by
  obtain ⟨l, A, f, q, hf, rfl, s, hq⟩ := h
  refine ⟨reindex_mono l, A, _, q, fun a b h => hf ?_, (reindex_im e f).symm, s, fun a => by simp [hq]; rfl⟩
  ext i; simpa using congrFun h (e i)

theorem push (h : IsQuot X' X Q) (u : W ⟶ W') [IsIso u] : IsQuot (push u X') (push u X) Q := by
  obtain ⟨l, A, f, q, hf, rfl, s, hq⟩ := h
  refine ⟨(pushHom u).mono l, A, _, q, fun a b h => hf ?_, (push_im u f).symm, s, fun a => by simp [hq, mem_push_iso, ← elementMap_comp₂]; rfl⟩
  ext i; exact el_injective₂ u (by simpa using congrFun h i)

theorem exists_subobject (h : IsQuot X' X Q) (l : X' ≤ Z) (l' : Z ≤ X) : ∃ Y : Subobject Q, IsQuot X' Z Y := by
  obtain ⟨-, A, f, q, hf, rfl, s, hq⟩ := h
  obtain ⟨B, g, hg, rfl⟩ := exists_im Z
  obtain ⟨u, rfl⟩ := exists_lift hf l'
  refine ⟨imageSubobject (u ≫ q), l, B, _, factorThruImageSubobject _, hg, rfl, inferInstance, fun b => ?_⟩
  rw [← el_eq_zero_iff (imageSubobject (u ≫ q)).arrow, ← elementMap_comp₂, imageSubobject_arrow_comp]; simp [hq]

theorem exists_between (h : IsQuot X' X Q) (Y : Subobject Q) : ∃ Z ≤ X, IsQuot X' Z Y := by
  obtain ⟨l, A, f, q, hf, rfl, s, hq⟩ := h
  obtain ⟨K, k, _, hk⟩ := exists_preimage (fun _ : Unit => q) fun _ => Y.arrow
  obtain ⟨u, hu⟩ := exists_lift (g := fun _ => k ≫ q) (ev_unit_inj Y.arrow) (im_le.2 fun x => by rw [ev_comp]; exact (hk _).2 ⟨x, rfl⟩)
  have hu x : el Y.arrow (el u x) = el q (el k x) := by rw [← elementMap_comp₂, congrFun hu (), elementMap_comp₂]
  simp only [funext_iff, ev_apply, forall_const] at hk
  refine ⟨im fun i => k ≫ f i, im_le_im k (by simp), fun x hx => ?_, K, _, u, ev_comp_inj k hf, rfl, epi_iff.2 fun y => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := l hx
    obtain ⟨x, rfl⟩ := (hk a).1 ⟨0, by simp [(hq a).2 hx]⟩
    exact ⟨x, by simp⟩
  · obtain ⟨a, e⟩ := elements_surjective_of_epi q (el Y.arrow y)
    obtain ⟨x, rfl⟩ := (hk a).1 ⟨y, e.symm⟩
    exact ⟨x, el_injective₂ Y.arrow (by rw [hu, e])⟩
  · rw [← el_eq_zero_iff Y.arrow, hu, hq, ev_comp]

end IsQuot
end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/RanksDegreesSlopes.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement MeasureTheory Filter Topology
variable {C : Type} [SmallCategory C] [Abelian C] {A B E F Q W W' : C} {ι κ : Type} [Finite ι] [Finite κ] {X' X Y Z : SumSubobject W ι}

theorem sum_induction {P : ∀ (ι : Type) [Finite ι], Prop} (equiv : ∀ {ι κ : Type} [Finite ι] [Finite κ], ι ≃ κ → P ι → P κ)
    (empty : P PEmpty) (sum : ∀ {ι : Type} [Finite ι], P ι → P (ι ⊕ Unit)) (ι : Type) [Finite ι] : P ι :=
  Finite.induction_empty_option (P := fun ι => ∀ [Finite ι], P ι) (fun e h _ => have := Finite.of_equiv _ e.symm; equiv e h)
    empty (fun h _ => equiv (Equiv.optionEquivSumPUnit _).symm (sum h)) ι

class Adds (χ : C → ℝ) : Prop where
  out {S : ShortComplex C} : S.ShortExact → χ S.X₂ = χ S.X₁ + χ S.X₃

def size (χ : C → ℝ) (X : SumSubobject W ι) : ℝ := χ (exists_im X).choose

section
variable (χ : C → ℝ) [Adds χ]

theorem adds {k : A ⟶ B} {q : B ⟶ Q} [Mono k] [Epi q] (h : Exact (el k) (el q)) : χ B = χ A + χ Q :=
  (shortComplex_exact_of_exact_el h).elim fun _ e => Adds.out { exact := e }

theorem adds_zero (h : ∀ a : FreydMitchellElements A, a = 0) : χ A = 0 := by
  simpa using adds χ (k := 𝟙 A) (q := 𝟙 A) fun a => by simpa using h a

theorem adds_iso (u : A ⟶ B) [Mono u] [Epi u] : χ A = χ B := by
  obtain ⟨K, k, _, h⟩ := exists_ker u
  rw [adds χ h, adds_zero χ (A := K) fun a => by simpa using h.apply_apply_eq_zero a, zero_add]

theorem size_im {f : ι → (A ⟶ W)} (hf : Injective (ev f)) : size χ (im f) = χ A := by
  have key {B} (g : ι → (B ⟶ W)) (hg : Injective (ev g)) (e : im g = im f) : χ B = χ A := by
    obtain ⟨u, rfl⟩ := exists_lift hf e.le
    have := mono_of_ev hg
    have : Epi u := epi_iff.2 fun a => (im_le.1 e.ge a).imp fun b h => hf (by simpa using h)
    exact adds_iso χ u
  obtain ⟨g, hg, e⟩ := (exists_im (im f)).choose_spec
  exact key g hg e

theorem IsQuot.size (h : IsQuot X' X Q) : χ Q = size χ X - size χ X' := by
  obtain ⟨l, A, f, q, hf, rfl, _, hq⟩ := h
  obtain ⟨B, g, hg, rfl⟩ := exists_im X'
  obtain ⟨u, rfl⟩ := exists_lift hf l
  have := mono_of_ev hg
  rw [size_im χ hf, size_im χ hg, adds χ (k := u) (q := q) fun a => by simp [hq, mem_im, hf.eq_iff]]; ring

theorem size_exact (m : Mat ι κ) (X : SumSubobject W ι) : size χ (X ⊓ ker m) + size χ (X.map m) = size χ X := by
  obtain ⟨B, g, hg, e⟩ := exists_im (X.map m)
  obtain ⟨A, f, hf, rfl⟩ := exists_im X
  rw [map_im] at e ⊢
  obtain ⟨u, hu⟩ := exists_lift hg e.ge
  have : IsQuot (im f ⊓ ker m) (im f) B := ⟨inf_le_left, A, f, u, hf, rfl,
    epi_iff.2 fun a => (im_le.1 e.le a).imp fun b h => hg (by rwa [← hu, ev_comp] at h), fun a => by
      rw [← map_eq_zero_iff _ hg, ← ev_comp, hu]; simp⟩
  rw [← e, size_im χ hg, this.size χ]; ring

@[simp] theorem size_bot : size χ (⊥ : SumSubobject W ι) = 0 := by simpa using size_exact χ (1 : Mat ι ι) (⊥ : SumSubobject W ι)

theorem size_map {f : Mat ι κ} {Y : SumSubobject W κ} (h : ∀ x ∈ X, f.app x = 0 → x = 0) (e : X.map f = Y) : size χ Y = size χ X := by
  have : X ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this, e] using size_exact χ f X

theorem size_split (X : SumSubobject W (ι ⊕ κ)) : size χ X = size χ (X.map .fst) + size χ (X.comap .inr) := by
  rw [← size_exact χ .fst, add_comm]; congr 1
  refine size_map χ (f := .inr) (fun x _ h => by simpa [funext_iff] using h) ?_
  rw [map_comap_eq, inf_comm]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro x
  exact ⟨by rintro ⟨x, -, rfl⟩; simp [funext_iff], fun h => ⟨fun k => x (.inr k), trivial, by simp_all [funext_iff]⟩⟩

@[simp] theorem size_prod (X : SumSubobject W ι) (Y : SumSubobject W κ) : size χ (X.prod Y) = size χ X + size χ Y := by simp [size_split χ (X.prod Y)]

theorem size_modular (X Y : SumSubobject W ι) : size χ (X ⊔ Y) + size χ (X ⊓ Y) = size χ X + size χ Y := by
  rw [← size_prod χ X Y, ← size_exact χ (.fst + .snd) (X.prod Y), ← Lin.Sub.sup_eq_map, add_comm]; congr 1
  refine (size_map χ (f := .pair 1 (-1)) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm ?_ fun x h => ?_)).symm
  · rw [map_le_iff]; intro x h; simpa [funext_iff] using h
  · have e i : x (.inl i) = -x (.inr i) := by simp_all [funext_iff, eq_neg_iff_add_eq_zero]
    refine ⟨fun k => x (.inl k), ⟨(mem_prod.1 h.1).1, ?_⟩, by simp [funext_iff, e]⟩
    simp only [e]; exact neg_mem (s := Y) (mem_prod.1 h.1).2

@[simp] theorem size_reindex (e : ι ≃ κ) (X : SumSubobject W ι) : size χ (X.reindex e) = size χ X := by
  obtain ⟨Q, h⟩ := exists_quot (bot_le (a := X))
  simpa using ((h.reindex e).size χ).symm.trans (h.size χ)

@[simp] theorem push_bot (u : W ⟶ W') [IsIso u] : push u (⊥ : SumSubobject W ι) = ⊥ := (pushHom u).map_bot
@[simp] theorem push_top (u : W ⟶ W') [IsIso u] : push u (⊤ : SumSubobject W ι) = ⊤ := (pushHom u).map_top

@[simp] theorem size_push (u : W ⟶ W') [IsIso u] (X : SumSubobject W ι) : size χ (push u X) = size χ X := by
  obtain ⟨Q, h⟩ := exists_quot (bot_le (a := X))
  simpa using ((h.push u).size χ).symm.trans (h.size χ)

@[simp] theorem size_top : size χ (⊤ : SumSubobject W ι) = Nat.card ι * χ W := by
  refine sum_induction (P := fun ι _ => size χ (⊤ : SumSubobject W ι) = Nat.card ι * χ W) (fun e h => ?_) ?_ (fun h => ?_) ι
  · rw [← Nat.card_congr e, ← h, ← size_reindex χ e, reindex_top]
  · simp [show (⊤ : SumSubobject W PEmpty) = ⊥ by apply GaussianFoundations.Lin.Sub.ext; intro; simp [funext_iff]]
  · rw [← Lin.Sub.prod_top, size_prod, h, Nat.card_sum, (isQuot_top W).size χ]; simp; ring

end

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]

instance : Adds (rank (C := C)) := ⟨Rules.rank_add⟩
instance : Adds (degree (C := C)) := ⟨Rules.degree_add⟩

theorem subobjectRank_mono (l : X ≤ Y) : (Bridge.size Statement.Numbers.rank) X ≤ (Bridge.size Statement.Numbers.rank) Y := by
  obtain ⟨Q, h⟩ := exists_quot l
  linarith [h.size rank, Rules.rank_nonneg Q]

theorem subobjectRank_nonneg (X : SumSubobject W ι) : 0 ≤ (Bridge.size Statement.Numbers.rank) X := by simpa using subobjectRank_mono (bot_le (a := X))

theorem element_eq_zero_of_isZero (h : IsZero A) (a : FreydMitchellElements A) : a = 0 := by rw [← elementMap_id a, h.eq_of_src (𝟙 A) 0, elementMap_zero]

theorem eq_of_size (l : X ≤ Y) (r : (Bridge.size Statement.Numbers.rank) Y ≤ (Bridge.size Statement.Numbers.rank) X) (d : (Bridge.size Statement.Numbers.degree) Y ≤ (Bridge.size Statement.Numbers.degree) X) : X = Y := by
  obtain ⟨Q, h⟩ := exists_quot l
  have z : IsZero Q := by_contra fun n => by
    linarith [h.size degree, Rules.length_pos (by linarith [h.size rank, subobjectRank_mono l]) n]
  obtain ⟨A, f, q, -, rfl, -, hq⟩ := h.out
  exact l.antisymm (im_le.2 fun a => (hq a).1 (element_eq_zero_of_isZero z _))

theorem dgr_le_of_le_of_rnk_le (l : X ≤ Y) (r : (Bridge.size Statement.Numbers.rank) Y ≤ (Bridge.size Statement.Numbers.rank) X) : (Bridge.size Statement.Numbers.degree) X ≤ (Bridge.size Statement.Numbers.degree) Y :=
  not_lt.1 fun h => h.ne (by rw [eq_of_size l r h.le])

theorem IsQuot.forall (h : IsQuot X' X Q) (p : ℝ → ℝ → Prop) :
    (∀ Y : Subobject Q, p (rank (Y : C)) (degree (Y : C))) ↔ ∀ Z, X' ≤ Z → Z ≤ X → p ((Bridge.size Statement.Numbers.rank) Z - (Bridge.size Statement.Numbers.rank) X') ((Bridge.size Statement.Numbers.degree) Z - (Bridge.size Statement.Numbers.degree) X') := by
  refine ⟨fun H Z l l' => ?_, fun H Y => ?_⟩
  · obtain ⟨Y, k⟩ := h.exists_subobject l l'
    rw [← k.size rank, ← k.size degree]; exact H Y
  · obtain ⟨Z, l, k⟩ := h.exists_between Y
    rw [k.size rank, k.size degree]; exact H Z k.le l

structure Sat (X' X : SumSubobject W ι) : Prop where
  le : X' ≤ X
  max (Z : SumSubobject W ι) : X' ≤ Z → Z ≤ X → (Bridge.size Statement.Numbers.rank) Z = (Bridge.size Statement.Numbers.rank) X' → (Bridge.size Statement.Numbers.degree) Z ≤ (Bridge.size Statement.Numbers.degree) X'

theorem IsQuot.bundle_iff (h : IsQuot X' X Q) : IsBundle Q ↔ Sat X' X := by
  have : IsBundle Q ↔ ∀ Y : Subobject Q, rank (Y : C) = 0 → degree (Y : C) ≤ 0 := forall₂_congr fun Y r =>
    ⟨by rintro rfl; exact (adds_zero degree (element_eq_zero_of_isZero ((isZero_zero C).of_iso Subobject.botCoeIsoZero))).le, fun d => by
      rw [← Y.mk_arrow, Subobject.mk_eq_bot_iff_zero]
      exact IsZero.eq_of_src (by_contra fun n => (Rules.length_pos r n).not_ge d) _ _⟩
  rw [this, h.forall fun r d => r = 0 → d ≤ 0]
  simp only [sub_eq_zero, sub_nonpos]
  exact ⟨.mk h.le, Sat.max⟩

theorem Sat.le_of_null (h : Sat X' X) (l : Z ≤ X) (r : (Bridge.size Statement.Numbers.rank) (X' ⊔ Z) ≤ (Bridge.size Statement.Numbers.rank) X') : Z ≤ X' :=
  sup_eq_left.1 (eq_of_size le_sup_left r (h.max _ le_sup_left (sup_le h.le l) (r.antisymm (subobjectRank_mono le_sup_left)))).symm

theorem Sat.mono (h : Sat X' X) (l : X' ≤ Y) (l' : Y ≤ X) : Sat X' Y := ⟨l, fun Z a b => h.max Z a (b.trans l')⟩

theorem exists_sat (l : X' ≤ X) : ∃ Z, X' ≤ Z ∧ (Bridge.size Statement.Numbers.rank) Z = (Bridge.size Statement.Numbers.rank) X' ∧ Sat Z X := by
  obtain ⟨Q, h⟩ := exists_quot l
  obtain ⟨T, t : rank (T : C) = 0, ht⟩ := Rules.exists_torsion Q
  obtain ⟨Z, l', k⟩ := h.exists_between T
  have r : (Bridge.size Statement.Numbers.rank) Z = (Bridge.size Statement.Numbers.rank) X' := by linarith [k.size rank]
  have := (h.forall fun r d => r = 0 → d ≤ degree (T : C)).1 fun Y y => by
    have e χ [Adds χ] := size_im χ (ev_unit_inj (Y.ofLE T (ht y)))
    simpa [e] using dgr_le_of_le_of_rnk_le (le_top (a := im fun _ : Unit => Y.ofLE T (ht y))) (by simp [e, t, y])
  exact ⟨Z, k.le, r, l', fun Y a b c => by linarith [this Y (k.le.trans a) b (by linarith), k.size degree]⟩

theorem sat_bot (h : IsBundle W) (X : SumSubobject W ι) : Sat ⊥ X := by
  suffices ∀ Z : SumSubobject W ι, (Bridge.size Statement.Numbers.rank) Z = 0 → (Bridge.size Statement.Numbers.degree) Z ≤ 0 from ⟨bot_le, fun Z _ _ => by simpa using this Z⟩
  refine sum_induction (P := fun ι _ => ∀ Z : SumSubobject W ι, (Bridge.size Statement.Numbers.rank) Z = 0 → (Bridge.size Statement.Numbers.degree) Z ≤ 0) (fun e h Z => ?_) (fun Z => ?_) (fun k Z r => ?_) ι
  · simpa using h (Z.reindex e.symm)
  · simp [show Z = ⊥ from le_bot_iff.1 fun _ _ => by simp [funext_iff]]
  · rw [size_split] at r ⊢
    rw [add_eq_zero_iff_of_nonneg (subobjectRank_nonneg _) (subobjectRank_nonneg _)] at r
    exact add_nonpos (k _ r.1) (by simpa using ((isQuot_top W).bundle_iff.1 h).max _ bot_le le_top (by simpa using r.2))

theorem bundle_of_inj (h : IsBundle W) {f : ι → (A ⟶ W)} (hf : Injective (ev f)) : IsBundle A :=
  (isQuot_im hf).bundle_iff.2 (sat_bot h _)

def Near (E : C) (a m : ℝ) : Prop := ∀ Y : Subobject E, degree (Y : C) ≤ a * rank (Y : C) + m

variable {a b m m' ε : ℝ}

theorem IsQuot.near_iff (h : IsQuot X' X Q) : Near Q a m ↔ ∀ Z, X' ≤ Z → Z ≤ X → (Bridge.size Statement.Numbers.degree) Z - (Bridge.size Statement.Numbers.degree) X' ≤ a * ((Bridge.size Statement.Numbers.rank) Z - (Bridge.size Statement.Numbers.rank) X') + m :=
  h.forall fun r d => d ≤ a * r + m

theorem near_iff (h : IsBundle E) : Near E a m ↔ ∫ s, max (s - a) 0 ∂Statement.slopes E ≤ m := by
  simp only [sub_eq_add_neg, isLUB_le_iff (Rules.slopes_max (-a) h).isLUB, mem_upperBounds, Set.forall_mem_range]
  exact forall_congr' fun Y => by constructor <;> intro <;> linarith

theorem slopes_finite (h : IsBundle E) : IsFiniteMeasure (Statement.slopes E) := ⟨by simp [Rules.slopes_mass h]⟩
theorem slopes_real (h : IsBundle E) : (Statement.slopes E).real .univ = rank E := by simp [Measure.real, Rules.slopes_mass h, Rules.rank_nonneg]

theorem integrable_sub (h : IsBundle E) (a : ℝ) : Integrable (fun s => s - a) (Statement.slopes E) :=
  have := slopes_finite h; (Rules.slopes_moment h).1.sub (integrable_const a)

theorem Near.tensor (hE : IsBundle E) (hF : IsBundle F) (h : Near E a m) (k : Near F b m') :
    Near (E ⊗ F) (a + b) (rank F * m + rank E * m') := by
  have := slopes_finite hE; have := slopes_finite hF
  have i := (integrable_sub hE a).pos_part.comp_fst (Statement.slopes F)
  have j := (integrable_sub hF b).pos_part.comp_snd (Statement.slopes E)
  rw [near_iff ‹_›] at h k
  rw [near_iff (Rules.bundle_tensor hE hF), Rules.slopes_tensor hE hF, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  refine (integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (i.add j) (.of_forall fun p => ?_)).trans ?_
  · dsimp; grind
  rw [integral_add' i j, integral_fun_fst fun s => max (s - a) 0, integral_fun_snd fun s => max (s - b) 0, slopes_real hE, slopes_real hF]
  exact add_le_add (mul_le_mul_of_nonneg_left h (Rules.rank_nonneg _)) (mul_le_mul_of_nonneg_left k (Rules.rank_nonneg _))

theorem tendsto_tail {μ : Measure ℝ} {f : ℝ → ℝ} (c : Continuous f) (h : Integrable f μ) :
    Tendsto (fun a => ∫ s, max (f s - a) 0 ∂μ) atTop (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := fun a s => max (f s - a) 0) (f := fun _ => 0) _
    (.of_forall fun _ => by fun_prop) ((eventually_ge_atTop 0).mono fun a p => .of_forall fun s => by dsimp; grind) h.abs
    (.of_forall fun s => tendsto_const_nhds.congr' ((eventually_ge_atTop (f s)).mono fun a p => by simp [p]))

theorem eventually_near (h : IsBundle E) (p : 0 < ε) : ∀ᶠ a in atTop, Near E a ε ∧ Near E (-a) (degree E + a * rank E + ε) := by
  have := slopes_finite h
  obtain ⟨i, e⟩ := Rules.slopes_moment h
  filter_upwards [(tendsto_tail continuous_id i).eventually_le_const p,
    (tendsto_tail continuous_neg i.neg).eventually_le_const p] with a h0 h1
  refine ⟨(near_iff h).2 h0, (near_iff h).2 ?_⟩
  have j : Integrable (fun s => max (-s - a) 0) (Statement.slopes E) := (i.neg.sub (integrable_const a)).pos_part
  simp only [show ∀ s, max (s - -a) 0 = (s - -a) + max (-s - a) 0 by grind]
  rw [integral_add (integrable_sub h _) j, integral_sub (f := fun s => s) i (integrable_const _), e]
  simp [slopes_real h]; linarith

theorem ae_zero {μ : Measure ℝ} (i : Integrable (fun s => s) μ) (z : ∫ s, s ∂μ = 0) (n : ∫ s, max s 0 ∂μ ≤ 0) : ∀ᵐ s ∂μ, s = 0 := by
  have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) i.pos_part).1 (n.antisymm (integral_nonneg fun _ => le_max_right ..))
  refine ((integral_eq_zero_iff_of_nonneg_ae (h1.mono fun _ h => ?_) i.neg).1
    ((integral_neg fun s : ℝ => s).trans (by rw [z, neg_zero]))).mono fun _ h => ?_
  all_goals simpa using h

theorem constant_iff : IsConstant E ↔ IsBundle E ∧ degree E = 0 ∧ Near E 0 0 := and_congr_right fun h => by
  obtain ⟨i, e⟩ := Rules.slopes_moment h
  simp only [near_iff h, ← e, sub_zero]
  exact ⟨fun z => ⟨integral_eq_zero_of_ae z, (integral_eq_zero_of_ae (z.mono fun _ h => by simp [h])).le⟩, fun h => ae_zero i h.1 h.2⟩

theorem dgr_nonpos_of_isConstant (h : IsConstant W) (X : SumSubobject W ι) : (Bridge.size Statement.Numbers.degree) X ≤ 0 := by
  refine sum_induction (P := fun ι _ => ∀ Z : SumSubobject W ι, (Bridge.size Statement.Numbers.degree) Z ≤ 0) (fun e h Z => ?_) (fun Z => ?_) (fun k Z => ?_) ι X
  · simpa using h (Z.reindex e.symm)
  · simp [show Z = ⊥ from le_bot_iff.1 fun _ _ => by simp [funext_iff]]
  · rw [size_split]
    exact add_nonpos (k _) (by simpa using (isQuot_top W).near_iff.1 (constant_iff.1 h).2.2 _ bot_le le_top)

structure Spectator (W : C) : Prop where
  const : IsConstant W
  rank : rank W = 1

namespace Spectator

theorem bundle (h : Spectator W) : IsBundle W := h.const.1
theorem degree (h : Spectator W) : degree W = 0 := (constant_iff.1 h.const).2.1

theorem near (h : Spectator W) (hE : IsBundle E) (k : Near E a m) : Near (W ⊗ E) a m := by
  simpa [h.rank] using (constant_iff.1 h.const).2.2.tensor h.bundle hE k

theorem tensor (h : Spectator W) (k : Spectator W') : Spectator (W ⊗ W') :=
  ⟨constant_iff.2 ⟨Rules.bundle_tensor h.bundle k.bundle, by simp [Rules.degree_tensor _ h.bundle, h.degree, k.degree],
    h.near k.bundle (constant_iff.1 k.const).2.2⟩, by simp [Rules.rank_tensor _ h.bundle, h.rank, k.rank]⟩

theorem unit : Spectator (𝟙_ C) := by
  obtain ⟨W, c, r⟩ := Rules.exists_constant (C := C) zero_le_one
  have d := (constant_iff.1 c).2.1
  refine ⟨constant_iff.2 ⟨Rules.bundle_unit, ?_, fun Y => ?_⟩, ?_⟩
  · simpa [Rules.degree_tensor _ c.1, r, d] using adds_iso Numbers.degree (ρ_ W).hom
  · have := Rules.left_exact c.1
    have : Mono (W ◁ Y.arrow) := (tensorLeft W).map_mono Y.arrow
    have := dgr_nonpos_of_isConstant c (im fun _ : Unit => W ◁ Y.arrow ≫ (ρ_ W).hom)
    rw [size_im _ (ev_unit_inj _)] at this
    simpa [Rules.degree_tensor _ c.1, r, d] using this
  · simpa [Rules.rank_tensor _ c.1, r] using adds_iso Numbers.rank (ρ_ W).hom

def prerank (h : Spectator W) : Prerank (lin W) := ⟨(Bridge.size Statement.Numbers.rank), by simp [h.rank], size_exact _, subobjectRank_mono⟩

end Spectator
end GaussianFoundations.Bridge
end
end

namespace GaussianFoundations
open CategoryTheory
section
variable {C : Type*} [Category* C]

theorem post21 {A B Z : C}
    {f1 : A ⟶ B} {f2 : B ⟶ Z}
    {g1 : A ⟶ Z}
    (h : f1 ≫ f2 = g1) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ u = g1 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

theorem post22 {A B Z F : C}
    {f1 : A ⟶ B} {f2 : B ⟶ Z}
    {g1 : A ⟶ F} {g2 : F ⟶ Z}
    (h : f1 ≫ f2 = g1 ≫ g2) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ u = g1 ≫ g2 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

theorem post23 {A B Z F G : C}
    {f1 : A ⟶ B} {f2 : B ⟶ Z}
    {g1 : A ⟶ F} {g2 : F ⟶ G} {g3 : G ⟶ Z}
    (h : f1 ≫ f2 = g1 ≫ g2 ≫ g3) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ u = g1 ≫ g2 ≫ g3 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

theorem post31 {A B J Z : C}
    {f1 : A ⟶ B} {f2 : B ⟶ J} {f3 : J ⟶ Z}
    {g1 : A ⟶ Z}
    (h : f1 ≫ f2 ≫ f3 = g1) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ f3 ≫ u = g1 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

theorem post32 {A B J Z F : C}
    {f1 : A ⟶ B} {f2 : B ⟶ J} {f3 : J ⟶ Z}
    {g1 : A ⟶ F} {g2 : F ⟶ Z}
    (h : f1 ≫ f2 ≫ f3 = g1 ≫ g2) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ f3 ≫ u = g1 ≫ g2 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

theorem post33 {A B J Z F G : C}
    {f1 : A ⟶ B} {f2 : B ⟶ J} {f3 : J ⟶ Z}
    {g1 : A ⟶ F} {g2 : F ⟶ G} {g3 : G ⟶ Z}
    (h : f1 ≫ f2 ≫ f3 = g1 ≫ g2 ≫ g3) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ f3 ≫ u = g1 ≫ g2 ≫ g3 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

theorem post52 {A B J K L Z F : C}
    {f1 : A ⟶ B} {f2 : B ⟶ J} {f3 : J ⟶ K} {f4 : K ⟶ L} {f5 : L ⟶ Z}
    {g1 : A ⟶ F} {g2 : F ⟶ Z}
    (h : f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 = g1 ≫ g2) {T : C} (u : Z ⟶ T) :
    f1 ≫ f2 ≫ f3 ≫ f4 ≫ f5 ≫ u = g1 ≫ g2 ≫ u := by
  simpa only [Category.assoc] using h =≫ u

end
end GaussianFoundations

-- CategoriesAndStructures/TensorProduct.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] {A B E Q R S W W' : C} {ι κ : Type} [Finite ι] [Finite κ]
  {X' X : SumSubobject W ι} {Y' Y : SumSubobject W' κ}

theorem exists_im_unit (X : SumSubobject W Unit) : ∃ (A : C) (f : A ⟶ W), (im fun _ => f) = X := by
  obtain ⟨A, f, -, h⟩ := exists_im X; exact ⟨A, f (), h⟩

theorem exists_epi {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (h : Injective (ev f) ∧ im f = im g) : ∃ u, Epi u ∧ ∀ i, g i = u ≫ f i := by
  obtain ⟨u, rfl⟩ := exists_lift h.1 h.2.ge
  exact ⟨u, epi_iff.2 fun a => (im_le.1 h.2.le a).imp fun b e => h.1 (by simpa using e), fun _ => rfl⟩

theorem im_le_sup (p : E ⟶ A) (q : E ⟶ B) {f g} {h : ι → (E ⟶ W)} (e : ∀ i, h i = p ≫ f i + q ≫ g i) : im h ≤ im f ⊔ im g :=
  im_le.2 fun x => mem_sup.2 ⟨_, ev_mem f (el p x), _, ev_mem g (el q x), by ext; simp [e]⟩

theorem sup_im (f : ι → (A ⟶ W)) (g : ι → (B ⟶ W)) : im f ⊔ im g = im fun i => biprod.fst ≫ f i + biprod.snd ≫ g i :=
  le_antisymm (sup_le (im_le_im biprod.inl (by simp)) (im_le_im biprod.inr (by simp))) (im_le_sup _ _ fun _ => rfl)

theorem ev_map_inj (G : C ⥤ C) [G.Additive] [G.PreservesMonomorphisms] {f : ι → (A ⟶ W)} (hf : Injective (ev f)) :
    Injective (ev fun i => G.map (f i)) := by
  have := Fintype.ofFinite ι
  have : Mono (biproduct.lift f) := mono_of_ev (f := biproduct.π fun _ : ι => W) (by simpa using hf)
  have e a := map_sum (AddMonoidHom.mk' (fun u => el (G.map u) a) (by simp)) (fun i => f i ≫ biproduct.ι (fun _ => W) i) .univ
  simp only [AddMonoidHom.mk'_apply, ← biproduct.lift_eq, G.map_comp, elementMap_comp₂] at e
  exact fun a b h => el_injective₂ (G.map (biproduct.lift f)) (by simp only [funext_iff, ev_apply] at h; simp [e, h])

set_option maxHeartbeats 2400000 in
theorem exact_map (G : C ⥤ C) [G.Additive] [PreservesFiniteColimits G] {k : A ⟶ B} {q : B ⟶ Q} [Epi q] (h : Exact (el k) (el q)) :
    Exact (el (G.map k)) (el (G.map q)) :=
  (shortComplex_exact_of_exact_el h).elim fun _ e => elements_exact_of_exact (e.map_of_epi_of_preservesCokernel G ‹_› inferInstance)

def box (Q : ι → SumSubobject W Unit) : SumSubobject W ι := inter fun i => (Q i).comap (.pull fun _ => i)

@[simp] theorem mem_box {Q : ι → SumSubobject W Unit} {x} : x ∈ box Q ↔ ∀ i, (fun _ => x i) ∈ Q i := by simp [box]

theorem im_le_box {Q : ι → SumSubobject W Unit} {f : ι → (A ⟶ W)} : im f ≤ box Q ↔ ∀ i, (im fun _ => f i) ≤ Q i := by
  simp only [im_le, mem_box]; exact forall_comm

theorem size_comap (χ : C → ℝ) [Adds χ] (m : Mat κ ι) (X : SumSubobject W ι) :
    size χ (X.comap m) = size χ (⊤ : SumSubobject W κ) + size χ X - size χ (map m ⊤ ⊔ X) := by
  have h := size_exact χ m (X.comap m)
  have k := size_exact χ m (⊤ : SumSubobject W κ)
  rw [map_comap_eq, inf_eq_right.2 (comap_mono m bot_le)] at h
  rw [top_inf_eq] at k; linarith [size_modular χ (map m ⊤) X]

variable [MonoidalCategory C] [SymmetricCategory C]

def sw (A B E : C) : A ⊗ B ⊗ E ⟶ B ⊗ A ⊗ E := (α_ A B E).inv ≫ (β_ A B).hom ▷ E ≫ (α_ B A E).hom

instance : IsIso (sw A B E) := by unfold sw; infer_instance

theorem tensorSwap_naturality (f : A ⟶ Q) (g : B ⟶ R) (h : E ⟶ S) : (f ⊗ₘ g ⊗ₘ h) ≫ sw Q R S = sw A B E ≫ (g ⊗ₘ f ⊗ₘ h) := by
  simp only [sw, Category.assoc, associator_inv_naturality_assoc, ← associator_naturality, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]

theorem tensorSwap_naturality_assoc (f : A ⟶ Q) (g : B ⟶ R) (h : E ⟶ S) {T : C} (u : _ ⟶ T) :
    (f ⊗ₘ g ⊗ₘ h) ≫ sw Q R S ≫ u = sw A B E ≫ (g ⊗ₘ f ⊗ₘ h) ≫ u := by
  simpa only [Category.assoc] using (tensorSwap_naturality f g h) =≫ u

variable [Numbers C] [Rules C]

instance instPreservesFiniteColimitsTensorLeft : PreservesFiniteColimits (tensorLeft E) := Rules.right_exact E
instance instPreservesFiniteColimitsTensorRight : PreservesFiniteColimits (tensorRight E) := preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight E)

instance instMonoidalPreadditive_gaussianModel : MonoidalPreadditive C :=
  have h (G : C ⥤ C) [PreservesFiniteColimits G] : G.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts G; G.additive_of_preservesBinaryBiproducts
  ⟨(tensorLeft _).map_zero _ _, (tensorRight _).map_zero _ _, fun _ _ => (tensorLeft _).map_add, fun _ _ => (tensorRight _).map_add⟩

instance instEpiWhiskerLeft (u : A ⟶ B) [Epi u] : Epi (E ◁ u) := (tensorLeft E).map_epi u
instance instEpiWhiskerRight (u : A ⟶ B) [Epi u] : Epi (u ▷ E) := (tensorRight E).map_epi u
instance instEpiTensorHom (u : A ⟶ B) (v : Q ⟶ R) [Epi u] [Epi v] : Epi (u ⊗ₘ v) := by rw [MonoidalCategory.tensorHom_def]; infer_instance

def tensor (X : SumSubobject W ι) (Y : SumSubobject W' κ) : SumSubobject (W ⊗ W') (ι × κ) :=
  im fun p => (exists_im X).choose_spec.choose p.1 ⊗ₘ (exists_im Y).choose_spec.choose p.2

theorem im_tensor (f : ι → (A ⟶ W)) (g : κ → (B ⟶ W')) : Bridge.tensor (im f) (im g) = im fun p => f p.1 ⊗ₘ g p.2 := by
  obtain ⟨u, _, hu⟩ := exists_epi (exists_im (im f)).choose_spec.choose_spec
  obtain ⟨v, _, hv⟩ := exists_epi (exists_im (im g)).choose_spec.choose_spec
  exact (im_eq_im (u ⊗ₘ v) fun p => by rw [tensorHom_comp_tensorHom, ← hu, ← hv]).symm

theorem tensor_mono (h : X' ≤ X) (k : Y' ≤ Y) : Bridge.tensor X' Y' ≤ Bridge.tensor X Y := by
  obtain ⟨⟨A, f, hf, rfl⟩, A', f', -, rfl⟩ := And.intro (exists_im X) (exists_im X')
  obtain ⟨⟨B, g, hg, rfl⟩, B', g', -, rfl⟩ := And.intro (exists_im Y) (exists_im Y')
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (exists_lift hf h) (exists_lift hg k)
  rw [im_tensor, im_tensor]; exact im_le_im (u ⊗ₘ v) (by simp)

@[simp] theorem bot_tensor : Bridge.tensor (⊥ : SumSubobject W ι) Y = ⊥ := by
  obtain ⟨B, g, -, rfl⟩ := exists_im Y; rw [← im_zero (A := W), im_tensor]; simp

@[simp] theorem tensor_bot : Bridge.tensor X (⊥ : SumSubobject W' κ) = ⊥ := by
  obtain ⟨B, g, -, rfl⟩ := exists_im X; rw [← im_zero (A := W), im_tensor]; simp

theorem IsQuot.tensor (b : IsBundle W) (b' : IsBundle W') (h : IsQuot X' X Q) (k : IsQuot Y' Y R) :
    IsQuot (Bridge.tensor X' Y ⊔ Bridge.tensor X Y') (Bridge.tensor X Y) (Q ⊗ R) := by
  refine ⟨sup_le (tensor_mono h.le le_rfl) (tensor_mono le_rfl k.le), ?_⟩
  obtain ⟨⟨l, A, f, q, hf, rfl, _, hq⟩, A', f', -, rfl⟩ := And.intro h (exists_im X')
  obtain ⟨⟨l', B, g, r, hg, rfl, _, hr⟩, B', g', -, rfl⟩ := And.intro k (exists_im Y')
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (exists_lift hf l) (exists_lift hg l')
  have inj : Injective (ev fun p : ι × κ => f p.1 ⊗ₘ g p.2) := fun x y e => by
    have := Rules.left_exact b
    have := Rules.left_exact (bundle_of_inj b' hg)
    have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight B)
    refine ev_map_inj (tensorRight B) hf (funext fun i => ev_map_inj (tensorLeft W) hg (funext fun k => ?_))
    have := congrFun e (i, k)
    simp only [ev_apply, MonoidalCategory.tensorHom_def, elementMap_comp₂] at this; exact this
  have eq : Exact (el (u ▷ B)) (el (q ▷ B)) := exact_map (tensorRight B) fun a => by simp [hq, mem_im, hf.eq_iff]
  have er : Exact (el (Q ◁ v)) (el (Q ◁ r)) := exact_map (tensorLeft Q) fun a => by simp [hr, mem_im, hg.eq_iff]
  refine ⟨_, _, q ⊗ₘ r, inj, (im_tensor f g).symm, inferInstance, fun c => ?_⟩
  have e1 i k : (u ≫ f i) ⊗ₘ g k = u ▷ B ≫ (f i ⊗ₘ g k) := by simp [MonoidalCategory.tensorHom_def]
  have e2 i k : f i ⊗ₘ (v ≫ g k) = A ◁ v ≫ (f i ⊗ₘ g k) := by simp [tensorHom_def']
  rw [MonoidalCategory.tensorHom_def q, elementMap_comp₂, er, Set.mem_range, (elements_surjective_of_epi (q ▷ B')).exists]
  simp only [im_tensor, e1, e2, mem_sup, mem_im, ev_comp, exists_exists_eq_and, ← map_add, inj.eq_iff]
  rw [exists_comm]; refine exists_congr fun y => ?_
  rw [← elementMap_comp₂, ← whisker_exchange, elementMap_comp₂, eq_comm, ← sub_eq_zero, ← map_sub, eq]
  simp [eq_sub_iff_add_eq]

theorem size_tensor (b : IsBundle W) (b' : IsBundle W') (s : Sat X' X) (l' : Y' ≤ Y) :
    (Bridge.size Statement.Numbers.rank) (Bridge.tensor X Y) - (Bridge.size Statement.Numbers.rank) (Bridge.tensor X' Y ⊔ Bridge.tensor X Y') = ((Bridge.size Statement.Numbers.rank) X - (Bridge.size Statement.Numbers.rank) X') * ((Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) Y') ∧
    (Bridge.size Statement.Numbers.degree) (Bridge.tensor X Y) - (Bridge.size Statement.Numbers.degree) (Bridge.tensor X' Y ⊔ Bridge.tensor X Y') = ((Bridge.size Statement.Numbers.rank) X - (Bridge.size Statement.Numbers.rank) X') * ((Bridge.size Statement.Numbers.degree) Y - (Bridge.size Statement.Numbers.degree) Y') + ((Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) Y') * ((Bridge.size Statement.Numbers.degree) X - (Bridge.size Statement.Numbers.degree) X') := by
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot l')
  simp only [← (h.tensor b b' k).size _, ← h.size _, ← k.size _]
  exact ⟨Rules.rank_tensor _ (h.bundle_iff.2 s), Rules.degree_tensor _ (h.bundle_iff.2 s)⟩

theorem subobjectRank_tensor (b : IsBundle W) (b' : IsBundle W') : (Bridge.size Statement.Numbers.rank) (Bridge.tensor X Y) = (Bridge.size Statement.Numbers.rank) X * (Bridge.size Statement.Numbers.rank) Y := by
  simpa using (size_tensor b b' (sat_bot b X) (bot_le (a := Y))).1

theorem degree_tensor₂ (b : IsBundle W) (b' : IsBundle W') : (Bridge.size Statement.Numbers.degree) (Bridge.tensor X Y) = (Bridge.size Statement.Numbers.rank) X * (Bridge.size Statement.Numbers.degree) Y + (Bridge.size Statement.Numbers.rank) Y * (Bridge.size Statement.Numbers.degree) X := by
  simpa using (size_tensor b b' (sat_bot b X) (bot_le (a := Y))).2

theorem Sat.tensor (b : IsBundle W) (b' : IsBundle W') (s : Sat X' X) (s' : Sat Y' Y) : Sat (Bridge.tensor X' Y ⊔ Bridge.tensor X Y') (Bridge.tensor X Y) := by
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot s'.le)
  exact (h.tensor b b' k).bundle_iff.1 (Rules.bundle_tensor (h.bundle_iff.2 s) (k.bundle_iff.2 s'))

theorem Sat.trans {Z : SumSubobject W ι} (s : Sat X' X) (s' : Sat X Z) : Sat X' Z := ⟨s.le.trans s'.le, fun Y l l' r =>
  s.max Y l (s'.le_of_null l' (by linarith [size_modular rank X Y, subobjectRank_mono (le_inf s.le l)])) r⟩

theorem Sat.tensor' (b : IsBundle W) (b' : IsBundle W') (s : Sat X' X) (s' : Sat Y' Y) : Sat (Bridge.tensor X' Y') (Bridge.tensor X Y) :=
  .trans (X := Bridge.tensor X Y') (by simpa using s.tensor b b' (sat_bot b' Y')) (by simpa using (sat_bot b X).tensor b b' s')

def times (Y : SumSubobject S Unit) (X : SumSubobject W ι) : SumSubobject (S ⊗ W) ι := (Bridge.tensor Y X).reindex (.punitProd ι)

theorem im_times (g : B ⟶ S) (f : ι → (A ⟶ W)) : times (im fun _ => g) (im f) = im fun i => g ⊗ₘ f i := by
  rw [times, im_tensor, reindex_im]; rfl

theorem times_mono {Y' Y : SumSubobject S Unit} (k : Y' ≤ Y) (h : X' ≤ X) : times Y' X' ≤ times Y X := reindex_mono (tensor_mono k h)

theorem times_sup (Y : SumSubobject S Unit) (X X' : SumSubobject W ι) : times Y (X ⊔ X') = times Y X ⊔ times Y X' := by
  refine le_antisymm ?_ (sup_le (times_mono le_rfl le_sup_left) (times_mono le_rfl le_sup_right))
  obtain ⟨⟨A, f, -, rfl⟩, A', f', -, rfl⟩ := And.intro (exists_im X) (exists_im X')
  obtain ⟨B, g, rfl⟩ := exists_im_unit Y
  rw [sup_im]; simp only [im_times]
  exact im_le_sup (B ◁ biprod.fst) (B ◁ biprod.snd) (by simp [tensorHom_def'])

theorem sup_times (Y Y' : SumSubobject S Unit) (X : SumSubobject W ι) : times (Y ⊔ Y') X = times Y X ⊔ times Y' X := by
  refine le_antisymm ?_ (sup_le (times_mono le_sup_left le_rfl) (times_mono le_sup_right le_rfl))
  obtain ⟨⟨A, f, rfl⟩, A', f', rfl⟩ := And.intro (exists_im_unit Y) (exists_im_unit Y')
  obtain ⟨B, g, -, rfl⟩ := exists_im X
  rw [sup_im]; simp only [im_times]
  exact im_le_sup (biprod.fst ▷ B) (biprod.snd ▷ B) (by simp [MonoidalCategory.tensorHom_def])

theorem IsQuot.times {Y : SumSubobject S Unit} (b : IsBundle S) (b' : IsBundle W) (k : IsQuot ⊥ Y R) (h : IsQuot X' X Q) :
    IsQuot (times Y X') (times Y X) (R ⊗ Q) := .reindex (by simpa using k.tensor b b' h) _

theorem box_tensor (X : ι → SumSubobject W Unit) (Y : κ → SumSubobject W' Unit) : Bridge.tensor (box X) (box Y) = box fun p => times (X p.1) (Y p.2) := by
  classical
  have := Fintype.ofFinite (ι × κ)
  refine le_antisymm ?_ fun x h => ?_
  · obtain ⟨⟨A, f, -, hf⟩, B, g, -, hg⟩ := And.intro (exists_im (box X)) (exists_im (box Y))
    rw [← hf, ← hg, im_tensor, im_le_box]
    exact fun p => (im_times _ _).ge.trans (times_mono (im_le_box.1 hf.le p.1) (im_le_box.1 hg.le p.2))
  rw [← Finset.univ_sum_single x]; refine sum_mem fun ⟨i, k⟩ _ => ?_
  obtain ⟨⟨A, f, hf⟩, B, g, hg⟩ := And.intro (exists_im_unit (X i)) (exists_im_unit (Y k))
  have := mem_box.1 h (i, k)
  rw [← hf, ← hg, im_times] at this; obtain ⟨c, e⟩ := this
  refine tensor_mono (X' := im (Pi.single i f)) (Y' := im (Pi.single k g)) (im_le_box.2 fun j => ?_) (im_le_box.2 fun j => ?_) ?_
  · by_cases e : j = i <;> simp [e, hf]
  · by_cases e : j = k <;> simp [e, hg]
  rw [im_tensor, ← congrFun e ()]
  exact ⟨c, funext fun ⟨j, l⟩ => by by_cases e : j = i <;> by_cases e' : l = k <;> simp [e, e']⟩

def up (S : C) (X : SumSubobject W ι) : SumSubobject (S ⊗ W) ι := times ⊤ X

@[simp] theorem up_im (f : ι → (A ⟶ W)) : up S (im f) = im fun i => S ◁ f i := by rw [up, ← im_epi (𝟙 S), im_times]; simp

theorem up_map (m : Mat ι κ) (X : SumSubobject W ι) : up S (X.map m) = (up S X).map m := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  simp only [map_im, up_im]; congr 1
  exact funext fun k => (m.app_natural (.mk' (S ◁ ·) (by simp)) f k).symm

theorem up_push (u : W ⟶ W') (X : SumSubobject W ι) : up S (push u X) = push (S ◁ u) (up S X) := by obtain ⟨A, f, -, rfl⟩ := exists_im X; simp

section
variable (s : Spectator S) (b : IsBundle W)
include s b

theorem subobjectRank_up (X : SumSubobject W ι) : (Bridge.size Statement.Numbers.rank) (up S X) = (Bridge.size Statement.Numbers.rank) X := by simp [up, times, subobjectRank_tensor s.bundle b, s.rank]
theorem degree_up₂ (X : SumSubobject W ι) : (Bridge.size Statement.Numbers.degree) (up S X) = (Bridge.size Statement.Numbers.degree) X := by simp [up, times, degree_tensor₂ s.bundle b, s.rank, s.degree]

theorem up_top : up S (⊤ : SumSubobject W ι) = ⊤ := eq_of_size le_top (by simp [subobjectRank_up s b, Rules.rank_tensor _ s.bundle, s.rank])
  (by simp [degree_up₂ s b, Rules.degree_tensor _ s.bundle, s.rank, s.degree])

theorem up_comap (m : Mat κ ι) (X : SumSubobject W ι) : up S (X.comap m) = (up S X).comap m := by
  have : map m ⊤ ⊔ up S X = up S (map m ⊤ ⊔ X) := by rw [← up_top s b, ← up_map]; exact (times_sup ..).symm
  refine eq_of_size ?_ ?_ ?_
  · rw [← map_le_iff, ← up_map]; exact times_mono le_rfl (map_le_iff.2 le_rfl)
  · rw [size_comap, this, ← up_top s b]; simp only [subobjectRank_up s b, size_comap, le_rfl]
  · rw [size_comap, this, ← up_top s b]; simp only [degree_up₂ s b, size_comap, le_rfl]

def upHom : Hom (lin W) (lin (S ⊗ W)) :=
  ⟨⟨up S, up_top s b, by simp [up, times], fun h => (times_mono le_rfl h).trans (up_comap s b ..).le⟩, up_map, up_comap s b⟩

@[simp] theorem upHom_apply (X : SumSubobject W ι) : upHom s b X = up S X := rfl

end

variable (C) in
abbrev UnitSubobject := SumSubobject (𝟙_ C) Unit

def act (I : UnitSubobject C) (X : SumSubobject W ι) : SumSubobject W ι := push (λ_ W).hom (times I X)

theorem im_act (g : B ⟶ 𝟙_ C) (f : ι → (A ⟶ W)) : act (im fun _ => g) (im f) = im fun i => g ▷ A ≫ (λ_ A).hom ≫ f i := by
  simp [act, im_times, MonoidalCategory.tensorHom_def]

variable (X : SumSubobject W ι) (Y : SumSubobject W' κ) (I J : UnitSubobject C)

theorem act_tensor : Bridge.tensor (act I X) Y = act I (Bridge.tensor X Y) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  obtain ⟨E, e, rfl⟩ := exists_im_unit I
  simp only [im_act, im_tensor]; exact im_eq_im (α_ E A B).hom (by simp [MonoidalCategory.tensorHom_def])

theorem tensor_act : Bridge.tensor X (act I Y) = act I (Bridge.tensor X Y) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  obtain ⟨E, e, rfl⟩ := exists_im_unit I
  simp only [im_act, im_tensor]; refine im_eq_im (sw A E B) fun p => ?_
  rw [← tensorHom_id e (A ⊗ B), ← id_tensorHom_id, ← tensorSwap_naturality_assoc]
  simp [sw, tensorHom_def']

theorem act_reindex (e : ι ≃ κ) : (act I X).reindex e = act I (X.reindex e) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, rfl⟩ := And.intro (exists_im X) (exists_im_unit I); simp only [im_act, reindex_im]

theorem push_act (u : W ⟶ W') : push u (act I X) = act I (push u X) := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, rfl⟩ := And.intro (exists_im X) (exists_im_unit I); simp [im_act]

theorem act_le : act I X ≤ X := by
  obtain ⟨⟨A, f, -, rfl⟩, B, g, rfl⟩ := And.intro (exists_im X) (exists_im_unit I)
  rw [im_act]; exact im_le_im _ fun _ => (Category.assoc ..).symm

@[simp] theorem top_act : act ⊤ X = X := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X
  rw [← im_epi (𝟙 _), im_act]; exact im_eq_im (λ_ A).hom (by simp)

@[simp] theorem act_top : act I ⊤ = I := by
  obtain ⟨B, g, rfl⟩ := exists_im_unit I
  rw [← im_epi (𝟙 _), im_act]; exact im_eq_im (ρ_ B).hom (by simp [unitors_equal])

theorem act_times (Y : SumSubobject S Unit) : times (act I Y) X = act I (times Y X) := by rw [times, act_tensor, act_reindex, times]
theorem times_act (Y : SumSubobject S Unit) : times Y (act I X) = act I (times Y X) := by rw [times, tensor_act, act_reindex, times]
theorem act_act : act (act I J) X = act I (act J X) := by rw [act, act_times, push_act]; rfl
theorem act_comm : act I (act J X) = act J (act I X) := by rw [act, times_act, push_act]; rfl
theorem sup_act : act (I ⊔ J) X = act I X ⊔ act J X := by rw [act, sup_times, push_sup]; rfl

instance : CommMonoid (UnitSubobject C) where
  mul := act
  one := ⊤
  one_mul := top_act
  mul_one := act_top
  mul_assoc I J K := act_act K I J
  mul_comm I J := by have := act_comm (⊤ : UnitSubobject C) I J; rwa [act_top, act_top] at this

theorem mul_act : act (I * J) X = act I (act J X) := act_act ..

variable (W) in
def lat (I : ι → UnitSubobject C) : SumSubobject W ι := box fun i => act (I i) ⊤

theorem lat_tensor (I : ι → UnitSubobject C) (J : κ → UnitSubobject C) : Bridge.tensor (lat W I) (lat W' J) = lat (W ⊗ W') fun p => I p.1 * J p.2 := by
  have : times (⊤ : SumSubobject W Unit) (⊤ : SumSubobject W' Unit) = ⊤ := by rw [← im_epi (𝟙 W), ← im_epi (𝟙 W'), im_times, im_epi]
  rw [lat, lat, box_tensor, lat]; congr 1; ext1 p; rw [act_times, times_act, this, mul_act]

theorem push_lat (u : W ⟶ W') [IsIso u] (I : ι → UnitSubobject C) : push u (lat W I) = lat W' I := by
  rw [← pushHom_apply]; simp only [lat, box, Hom.map_inter, Hom.map_comap]; simp [push_act]

theorem times_lat (I : ι → UnitSubobject C) : times (act J (⊤ : SumSubobject S Unit)) (lat W I) = lat (S ⊗ W) fun i => J * I i := by
  rw [show act J ⊤ = lat S fun _ : Unit => J by apply GaussianFoundations.Lin.Sub.ext; intro; simp [lat]; exact ⟨fun h _ => h, fun h => h ()⟩, times, lat_tensor]
  apply GaussianFoundations.Lin.Sub.ext; intro; simp [lat]

theorem act_lat (I : ι → UnitSubobject C) : act J (lat W I) = lat W fun i => J * I i := by rw [← push_lat (λ_ W).hom fun i => J * I i, ← times_lat, act_top, act]

theorem up_lat (I : ι → UnitSubobject C) : up S (lat W I) = lat (S ⊗ W) I := by
  rw [up, ← top_act ⊤, times_lat]; exact congrArg _ (funext fun _ => one_mul _)

variable {I J} {X' X : SumSubobject W ι}

theorem act_mono (l : I ≤ J) (h : X' ≤ X) : act I X' ≤ act J X := (pushHom _).mono (times_mono l h)
theorem subobjectRank_act (b : IsBundle W) : (Bridge.size Statement.Numbers.rank) (act I X) = (Bridge.size Statement.Numbers.rank) I * (Bridge.size Statement.Numbers.rank) X := by simp [act, times, subobjectRank_tensor Rules.bundle_unit b]
theorem degree_act₂ (b : IsBundle W) : (Bridge.size Statement.Numbers.degree) (act I X) = (Bridge.size Statement.Numbers.rank) I * (Bridge.size Statement.Numbers.degree) X + (Bridge.size Statement.Numbers.rank) X * (Bridge.size Statement.Numbers.degree) I := by simp [act, times, degree_tensor₂ Rules.bundle_unit b]

theorem Sat.push (s : Sat X' X) (u : W ⟶ W') [IsIso u] : Sat (push u X') (push u X) :=
  (exists_quot s.le).elim fun _ h => (h.push u).bundle_iff.1 (h.bundle_iff.2 s)

theorem Sat.times (b : IsBundle S) (b' : IsBundle W) (s : Sat X' X) (Y : SumSubobject S Unit) : Sat (times Y X') (times Y X) := by
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot (bot_le (a := Y)))
  exact (k.times b b' h).bundle_iff.1 (Rules.bundle_tensor (k.bundle_iff.2 (sat_bot b _)) (h.bundle_iff.2 s))

theorem Sat.act (b : IsBundle W) (s : Sat X' X) (I : UnitSubobject C) : Sat (act I X') (act I X) := (s.times Rules.bundle_unit b I).push _

end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/SymmetricCoherence.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory MonoidalCategory
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] {J : Type} {U : J → C}
  {a : J} {l l' m n : List J} (A B D E : C)

@[simp] theorem sw_comp_sw : sw A B E ≫ sw B A E = 𝟙 _ := by simp [sw, ← comp_whiskerRight_assoc]

theorem tensorSwap_tensor_left : A ◁ sw B D E ≫ sw A D (B ⊗ E) = (α_ _ _ _).inv ≫ sw (A ⊗ B) D E ≫ D ◁ (α_ A B E).hom := by
  simp only [sw, BraidedCategory.braiding_tensor_left_hom]; monoidal

theorem tensorSwap_tensor_left_assoc {T : C} (u : _ ⟶ T) :
    A ◁ sw B D E ≫ sw A D (B ⊗ E) ≫ u = (α_ _ _ _).inv ≫ sw (A ⊗ B) D E ≫ D ◁ (α_ A B E).hom ≫ u := by
  simpa only [Category.assoc] using (tensorSwap_tensor_left A B D E) =≫ u

theorem whiskerLeft_comp_tensorSwap {D E : C} (f : D ⟶ E) : A ◁ B ◁ f ≫ sw A B E = sw A B D ≫ B ◁ A ◁ f := by
  simpa using tensorSwap_naturality (𝟙 A) (𝟙 B) f

theorem whiskerLeft_comp_tensorSwap_assoc {D E : C} (f : D ⟶ E) {T : C} (u : _ ⟶ T) :
    A ◁ B ◁ f ≫ sw A B E ≫ u = sw A B D ≫ B ◁ A ◁ f ≫ u := by
  simpa only [Category.assoc] using (whiskerLeft_comp_tensorSwap A B f) =≫ u

theorem tensorSwap_braid_relation : A ◁ sw B D E ≫ sw A D _ ≫ D ◁ sw A B E = sw A B _ ≫ B ◁ sw A D E ≫ sw B D _ := by
  have := tensorSwap_naturality (β_ A B).hom (𝟙 D) (𝟙 E)
  simp only [tensorHom_id, id_tensorHom, id_whiskerRight] at this
  rw [tensorSwap_tensor_left_assoc, tensorSwap_tensor_left, sw.eq_1 A B, sw.eq_1 A B]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, post22 this, ← whiskerLeft_comp]

theorem tensorSwap_braid_relation_assoc {T : C} (u : _ ⟶ T) :
    A ◁ sw B D E ≫ sw A D _ ≫ D ◁ sw A B E ≫ u = sw A B _ ≫ B ◁ sw A D E ≫ sw B D _ ≫ u := by
  simpa only [Category.assoc] using (tensorSwap_braid_relation A B D E) =≫ u

variable (U) in
abbrev word : List J → C
  | [] => 𝟙_ C
  | a :: l => U a ⊗ word l

variable (U) in
inductive Canon : ∀ l l' : List J, (word U l ⟶ word U l') → Prop
  | refl (l : List J) : Canon l l (𝟙 _)
  | cons (a : J) {l l' : List J} {f} : Canon l l' f → Canon (a :: l) (a :: l') (U a ◁ f)
  | swap (a b : J) (l : List J) : Canon (a :: b :: l) (b :: a :: l) (sw (U a) (U b) (word U l))
  | trans {l m n : List J} {f g} : Canon l m f → Canon m n g → Canon l n (f ≫ g)

theorem Canon.perm {f} (h : Canon U l l' f) : l.Perm l' := by
  induction h with
  | refl => rfl
  | cons a _ h => exact h.cons a
  | swap => exact .swap ..
  | trans _ _ h k => exact h.trans k

theorem Canon.isIso {f} (h : Canon U l l' f) : IsIso f := by induction h <;> infer_instance

variable (U) in
theorem exists_canon (h : l.Perm l') : ∃ f, Canon U l l' f := by
  induction h with
  | nil => exact ⟨_, .refl _⟩
  | cons a _ h => exact ⟨_, h.choose_spec.cons a⟩
  | swap => exact ⟨_, .swap ..⟩
  | trans _ _ h k => exact ⟨_, h.choose_spec.trans k.choose_spec⟩

variable (U a) in
inductive IsBraidingToFront : ∀ l m : List J, (word U l ⟶ U a ⊗ word U m) → Prop
  | head (l : List J) : IsBraidingToFront (a :: l) l (𝟙 _)
  | tail (b : J) {l m : List J} {e} : IsBraidingToFront l m e → IsBraidingToFront (b :: l) (b :: m) (U b ◁ e ≫ sw (U b) (U a) (word U m))

theorem Canon.front {f e} (h : Canon U l l' f) (k : IsBraidingToFront U a l' m e) :
    ∃ n e' g, IsBraidingToFront U a l n e' ∧ Canon U n m g ∧ f ≫ e = e' ≫ U a ◁ g := by
  induction h generalizing m with
  | refl => exact ⟨_, _, _, k, .refl _, by simp⟩
  | cons b h ih =>
    cases k with
    | head => exact ⟨_, _, _, .head _, h, by simp⟩
    | tail _ k =>
      obtain ⟨n, e', g, k, c, e⟩ := ih k
      exact ⟨_, _, _, k.tail b, c.cons b, by rw [← whiskerLeft_comp_assoc, e]; simp [whiskerLeft_comp_tensorSwap]⟩
  | swap x y l =>
    cases k with
    | head => exact ⟨_, _, _, (IsBraidingToFront.head _).tail x, .refl _, by simp⟩
    | tail _ k =>
      cases k with
      | head => exact ⟨_, _, _, .head _, .refl _, by simp⟩
      | tail _ k => exact ⟨_, _, _, (k.tail y).tail x, .swap .., by simp [tensorSwap_braid_relation, whiskerLeft_comp_tensorSwap_assoc]⟩
  | trans _ _ h h' =>
    obtain ⟨_, _, _, k, c', e'⟩ := h' k
    obtain ⟨_, _, _, k, c, e⟩ := h k
    exact ⟨_, _, _, k, c.trans c', by simp [e', post22 e]⟩

theorem Canon.eq_id {f} (h : Canon U l l f) (d : l.Nodup) : f = 𝟙 _ := by
  induction l with
  | nil =>
    have key {l l' f} (h : Canon U l l' f) : l = [] → ∃ e : l = l', f = eqToHom (congrArg _ e) := by
      induction h with
      | trans _ _ h k => intro e; obtain ⟨rfl, rfl⟩ := h e; simpa using k e
      | _ => simp
    simpa using key h rfl
  | cons a l ih =>
    obtain ⟨n, e', g, k, c, e⟩ := h.front (.head l)
    have mem {l m e} (k : IsBraidingToFront U a l m e) : a ∈ l := by induction k <;> simp [*]
    cases k with
    | head => simpa [ih c d.of_cons] using e
    | tail _ k => exact (d.notMem (mem k)).elim

theorem Canon.unique {f g} (h : Canon U l l' f) (k : Canon U l l' g) (d : l'.Nodup) : f = g := by
  obtain ⟨u, c⟩ := exists_canon U h.perm.symm
  have := c.isIso
  rw [← cancel_epi u, (c.trans h).eq_id d, (c.trans k).eq_id d]

theorem word_map {g : J → J} (e : ∀ a, U a = U (g a)) (l : List J) : word U l = word U (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l h => exact congrArg₂ (fun A B : C => A ⊗ B) (e a) h

theorem Canon.map {g : J → J} (e : ∀ a, U a = U (g a)) {f} (h : Canon U l l' f) : ∃ f', Canon U (l.map g) (l'.map g) f' ∧ f ≍ f' := by
  have w := word_map e
  induction h with
  | refl l => exact ⟨_, .refl _, by rw [w l]⟩
  | cons a _ h => obtain ⟨f', c, h⟩ := h; exact ⟨_, c.cons (g a), by congr 1 <;> apply_assumption⟩
  | swap a b l => exact ⟨_, .swap (g a) (g b) (l.map g), by congr 1 <;> apply_assumption⟩
  | trans _ _ h k => obtain ⟨⟨_, c, h⟩, _, c', k⟩ := And.intro h k; exact ⟨_, c.trans c', heq_comp (w _) (w _) (w _) h k⟩

variable (U) in
inductive Join : ∀ m l n : List J, (word U m ⊗ word U l ⟶ word U n) → Prop
  | nil (l : List J) : Join [] l l (λ_ _).hom
  | cons (a : J) {m l n : List J} {f} : Join m l n f → Join (a :: m) l (a :: n) ((α_ _ _ _).hom ≫ U a ◁ f)

theorem Join.eq {f} (h : Join U m l n f) : n = m ++ l := by induction h <;> simp [*]
theorem Join.isIso {f} (h : Join U m l n f) : IsIso f := by induction h <;> infer_instance

theorem Join.unique {f g} (h : Join U m l n f) (k : Join U m l n g) : f = g := by
  induction h with
  | nil => cases k; rfl
  | cons _ _ h => cases k with | cons _ k => rw [h k]

variable (U) in
theorem exists_join (m l : List J) : ∃ f, Join U m l (m ++ l) f := m.rec ⟨_, .nil l⟩ fun a _ ⟨_, j⟩ => ⟨_, j.cons a⟩

theorem join_nil (m : List J) : Join U m [] m (ρ_ _).hom := by
  induction m with
  | nil => simpa [unitors_equal] using Join.nil (U := U) []
  | cons a m h => simpa using h.cons a

theorem Join.insert {f} (h : Join U m l n f) (a : J) :
    ∃ n' f' g, Join U m (a :: l) n' f' ∧ Canon U n' (a :: n) g ∧ f' ≫ g = sw _ (U a) _ ≫ U a ◁ f := by
  induction h with
  | nil l => exact ⟨_, _, _, .nil _, .refl _, by simp only [sw, word, braiding_tensorUnit_left]; monoidal⟩
  | cons b _ h =>
    obtain ⟨n', f', g, j, c, e⟩ := h
    refine ⟨_, _, _, j.cons b, (c.cons b).trans (.swap ..), ?_⟩
    rw [Category.assoc, ← whiskerLeft_comp_assoc, e]; simp [whiskerLeft_comp_tensorSwap, tensorSwap_tensor_left_assoc]

end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/Ideals.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] {A W : C} {ι κ P : Type} [Finite ι] [Finite κ]

def finsupps (P : Type) : Submodule ℝ (P → ℝ) :=
  ⟨⟨⟨{D | (support D).Finite}, fun h k => (h.union k).subset (support_add _ _)⟩, by simp⟩,
    fun c D h => Set.Finite.subset h (support_const_smul_subset c D)⟩

abbrev divisors (P : Type) : Divisors where
  P := P
  group := finsupps P
  sup_mem h k := (Set.Finite.union h k).subset (support_sup _ _)
  degree := ⟨⟨fun D => ∑ᶠ p, D.1 p, fun D E => finsum_add_distrib D.2 E.2⟩, fun c D => (smul_finsum c D.1).symm⟩
  degree_nonneg _ h := finsum_nonneg h

abbrev DivisorGroup (P : Type) : Type := (divisors P).group

instance : Lattice (DivisorGroup P) := (fun 𝒟 : Divisors => (inferInstance : Lattice 𝒟.group)) (divisors P)

def dd : DivisorGroup P →ₗ[ℝ] ℝ := (divisors P).degree

def prime (p : P) : DivisorGroup P := ⟨Finsupp.single p (1 : ℝ), Finsupp.hasFiniteSupport _⟩

@[simp] theorem dd_prime_eq_one (p : P) : dd (prime p) = 1 := (finsum_eq_single _ p fun q h => by simp [prime, h]).trans (by simp [prime])

theorem exists_bound (D : ι → DivisorGroup P) : ∃ N, ∀ i, D i ≤ N := Finite.exists_le D

theorem im_image (f : A ⟶ W) : (im fun _ : Unit => (imageSubobject f).arrow) = im fun _ => f :=
  (im_eq_im (factorThruImageSubobject f) (by simp)).symm

def auxiliaryTransform : Subobject W ≃o SumSubobject W Unit := RelIso.ofSurjective (OrderEmbedding.ofMapLEIff (fun Y => im fun _ => Y.arrow) fun X Y =>
  ⟨fun l => (exists_lift (ev_unit_inj _) l).elim fun u h => Subobject.le_of_comm u (congrFun h ()),
    fun l => im_le_im (X.ofLE Y l) (by simp)⟩) fun X => by obtain ⟨A, f, rfl⟩ := exists_im_unit X; exact ⟨_, im_image f⟩

theorem shf_eq_im_arrow (Y : Subobject W) : auxiliaryTransform Y = im fun _ => Y.arrow := rfl

@[simp] theorem size_ofSubobject (χ : C → ℝ) [Adds χ] (Y : Subobject W) : size χ (auxiliaryTransform Y) = χ Y := size_im χ (ev_unit_inj _)

theorem isQuot_ofSubobject_cokernel (Y : Subobject W) : IsQuot (auxiliaryTransform Y) ⊤ (cokernel Y.arrow) :=
  ⟨le_top, W, _, cokernel.π _, ev_unit_inj (𝟙 W), im_epi _, inferInstance, fun a =>
    (elements_exact_of_exact (ShortComplex.exact_cokernel Y.arrow) a).trans (by simp [shf_eq_im_arrow, mem_im, funext_iff])⟩

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] (τ : Twists C P) {D E : DivisorGroup P}

theorem ofSubobject_twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : auxiliaryTransform (twist I Y) = act (auxiliaryTransform I) (auxiliaryTransform Y) := by
  simp only [shf_eq_im_arrow, act, im_times, push_im]; exact im_image _

def power (p : P) (Δ : ℝ) : UnitSubobject C := if 0 < Δ then auxiliaryTransform (τ.O p Δ) else 1

@[simp] theorem power_zero (p : P) : power τ p 0 = 1 := by simp [power]
@[simp] theorem rank_one_ideal : (Bridge.size Statement.Numbers.rank) (1 : UnitSubobject C) = 1 := (size_top _).trans (by simp [Spectator.unit.rank])
@[simp] theorem ideal_degree_one : (Bridge.size Statement.Numbers.degree) (1 : UnitSubobject C) = 0 := (size_top _).trans (by simp [Spectator.unit.degree])

theorem size_power (p : P) {Δ : ℝ} (h : 0 ≤ Δ) : (Bridge.size Statement.Numbers.rank) (power τ p Δ) = 1 ∧ (Bridge.size Statement.Numbers.degree) (power τ p Δ) = -Δ := by
  obtain rfl | h := h.eq_or_lt
  · simp
  have := τ.length p h
  rw [(isQuot_ofSubobject_cokernel _).size rank, (isQuot_ofSubobject_cokernel _).size degree, show (⊤ : UnitSubobject C) = 1 from rfl, rank_one_ideal, ideal_degree_one] at this
  rw [power, ite_eq_left h]; constructor <;> linarith

def ideal (D : DivisorGroup P) : UnitSubobject C := ∏ᶠ p, power τ p (D.1 p)

theorem support_power (D : DivisorGroup P) : (mulSupport fun p => power τ p (D.1 p)) ⊆ support D.1 := fun p h e => h (by simp [e])

@[simp] theorem ideal_zero : ideal τ 0 = ⊤ := finprod_eq_one_of_forall_eq_one (power_zero τ)

theorem ideal_prime (p : P) {Δ : ℝ} (h : 0 < Δ) : ideal τ (Δ • prime p) = auxiliaryTransform (τ.O p Δ) :=
  (finprod_eq_single _ p fun q h => by simp [prime, h]).trans (by simp [prime, power, h])

theorem ideal_add (h : 0 ≤ D) (k : 0 ≤ E) : ideal τ (D + E) = ideal τ D * ideal τ E := by
  refine (finprod_congr fun p => ?_).trans (finprod_mul_distrib (.subset D.2 (support_power τ D)) (.subset E.2 (support_power τ E)))
  obtain e | h := (show 0 ≤ D.1 p from h p).eq_or_lt
  · simp [← e]
  obtain e | k := (show 0 ≤ E.1 p from k p).eq_or_lt
  · simp [← e]
  simp only [power, Submodule.coe_add, Pi.add_apply, h, k, add_pos h k, ite_true, ← τ.add p h k, ofSubobject_twist]; rfl

theorem size_ideal (h : 0 ≤ D) : (Bridge.size Statement.Numbers.rank) (ideal τ D) = 1 ∧ (Bridge.size Statement.Numbers.degree) (ideal τ D) = -dd D := by
  obtain ⟨s, e⟩ := Set.Finite.exists_finset_coe (s := support D.1) D.2
  rw [ideal, finprod_eq_prod_of_mulSupport_subset _ (e ▸ support_power τ D), show dd D = _ from finsum_eq_sum_of_support_subset _ e.ge]
  clear e
  induction s using Finset.cons_induction with
  | empty => simp
  | cons p s _ k =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact ⟨(subobjectRank_act Rules.bundle_unit).trans (by simp [k, size_power τ p (h p)]),
      (degree_act₂ Rules.bundle_unit).trans (by simp [k, size_power τ p (h p)])⟩

theorem coprime_finprod {I : P → UnitSubobject C} {K : UnitSubobject C} (h : ∀ p, I p ⊔ K = ⊤) : (∏ᶠ p, I p) ⊔ K = ⊤ := by
  refine finprod_induction (· ⊔ K = ⊤) (top_sup_eq K) (fun I J h k => top_le_iff.1 (k.ge.trans (sup_le ?_ le_sup_right))) h
  calc J = act I J ⊔ act J K := by rw [show act J K = act K J from mul_comm J K, ← sup_act, h, top_act]
    _ ≤ _ := sup_le_sup_left (act_le ..) _

theorem ideal_inf (h : 0 ≤ D) (k : 0 ≤ E) : ideal τ (D ⊓ E) = ideal τ D ⊔ ideal τ E := by
  have e {F} (l : D ⊓ E ≤ F) : ideal τ F = act (ideal τ (F - D ⊓ E)) (ideal τ (D ⊓ E)) := by
    have := ideal_add τ (sub_nonneg.2 l) (le_inf h k); rwa [sub_add_cancel] at this
  suffices ideal τ (D - D ⊓ E) ⊔ ideal τ (E - D ⊓ E) = ⊤ by rw [e inf_le_left, e inf_le_right, ← sup_act, this, top_act]
  refine coprime_finprod fun p => (sup_comm ..).trans (coprime_finprod fun q => ?_)
  unfold power; split_ifs with a b
  · rw [← (auxiliaryTransform (W := 𝟙_ C)).map_sup, τ.sup _ a b, (auxiliaryTransform (W := 𝟙_ C)).map_top]
    rintro rfl
    change 0 < E.1 q - min (D.1 q) (E.1 q) at a; change 0 < D.1 q - min (D.1 q) (E.1 q) at b; grind
  exacts [sup_top_eq _, top_sup_eq _, top_sup_eq _]

theorem ideal_anti (h : 0 ≤ D) (l : D ≤ E) : ideal τ E ≤ ideal τ D := by rw [← sup_eq_left, ← ideal_inf τ h (h.trans l), inf_eq_left.2 l]

variable (W) in
def amb (D : ι → DivisorGroup P) (N : DivisorGroup P) : SumSubobject W ι := lat W fun i => ideal τ (N - D i)

variable {D E : ι → DivisorGroup P} {N M : DivisorGroup P}

@[simp] theorem ambient_self_eq_top : amb W τ (fun _ : ι => N) N = ⊤ := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [amb, lat]

theorem act_ideal_ambient (h : ∀ i, D i ≤ N) (l : N ≤ M) : act (ideal τ (M - N)) (amb W τ D N) = amb W τ D M := by
  simp only [amb, act_lat, ← ideal_add τ (sub_nonneg.2 l) (sub_nonneg.2 (h _)), sub_add_sub_cancel]

theorem ambient_tensor_ambient {W' : C} {E : κ → DivisorGroup P} (h : ∀ i, D i ≤ N) (k : ∀ i, E i ≤ M) :
    Bridge.tensor (amb W τ D N) (amb W' τ E M) = amb (W ⊗ W') τ (fun p => D p.1 + E p.2) (N + M) := by
  simp only [amb, lat_tensor, ← ideal_add τ (sub_nonneg.2 (h _)) (sub_nonneg.2 (k _)), sub_add_sub_comm]

theorem ambient_sum_elim (E : κ → DivisorGroup P) : amb W τ (Sum.elim D E) N = (amb W τ D N).prod (amb W τ E N) := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [amb, lat]

theorem ambient_le_comap_of_integral {E : κ → DivisorGroup P} {f : Mat ι κ} (h : f.Integral D E) (l : ∀ k, E k ≤ N) : amb W τ D N ≤ (amb W τ E N).comap f := by
  classical
  have := Fintype.ofFinite ι
  refine fun x hx => mem_box.2 fun k => ?_
  rw [Mat.app_eq_sum]; refine fun_sum_mem fun i _ => ?_
  by_cases e : D i ≤ E k
  · exact zsmul_mem (act_mono (ideal_anti τ (sub_nonneg.2 (l k)) (sub_le_sub_left e N)) le_rfl (mem_box.1 hx i)) (f.row k i)
  · have : f.row k i = 0 := by simpa [Mat.app_single] using h k (Pi.single i 1) fun j l => Pi.single_eq_of_ne (fun h : j = i => e (h ▸ l)) _
    simp [this]

end GaussianFoundations.Bridge
end
end

-- CategoriesAndStructures/DegreesFromCharts.lean
section
noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement Filter Topology
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {W W' : C} {ι κ P : Type} [Finite ι] [Finite κ] {L : Lin} [Ranked L]

structure Chart (L : Lin) [Ranked L] (W : C) extends Hom (lin W) L where
  spec : Spectator W
  rk_eq {ι : Type} [Finite ι] (X : SumSubobject W ι) : rk (toFun X) = (Bridge.size Statement.Numbers.rank) X

instance : CoeFun (Chart L W) fun _ => ∀ {ι : Type} [Finite ι], SumSubobject W ι → L.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
@[simp] alias fgx674_1 := Chart.rk_eq

variable (τ : Twists C P) {D E : ι → DivisorGroup P} {N M : DivisorGroup P} {X Z B : SumSubobject W ι}

namespace Chart
variable (c : Chart L W)

def ExtendsBySpectator (c' : Chart L W') : Prop :=
  ∃ (S : C) (f : S ⊗ W ⟶ W'), Spectator S ∧ IsIso f ∧ ∀ {ι : Type} [Finite ι] (X : SumSubobject W ι), c' (push f (up S X)) = c X

theorem sat_iff : Sat X B ↔ X ≤ B ∧ ∀ Z ≤ B, c Z ≤ c X → Z ≤ X :=
  ⟨fun s => ⟨s.le, fun Z l h => s.le_of_null l (by rw [← c.rk_eq, ← c.rk_eq, c.map_sup, sup_eq_left.2 h])⟩, fun h => ⟨h.1, fun Z l l' r => by
    rw [l.antisymm (h.2 Z l' (eq_of_le_of_rk_le (c.mono l) (by simp [r])).ge)]⟩⟩

theorem le_of_sat (s : Sat X B) (l : Z ≤ B) (h : c Z ≤ c X) : Z ≤ X := (c.sat_iff.1 s).2 Z l h

theorem map_act (h : 0 ≤ N) : c (act (ideal τ N) X) = c X :=
  eq_of_le_of_rk_le (c.mono (act_le ..)) (by simp [subobjectRank_act c.spec.bundle, size_ideal τ h])

theorem chart_ambient_eq_top (h : ∀ i, D i ≤ N) : c (amb W τ D N) = ⊤ := by
  simp only [amb, lat, box, c.map_inter, c.map_comap, c.map_act τ (sub_nonneg.2 (h _))]; apply GaussianFoundations.Lin.Sub.ext; intro; simp

theorem exists_sat (h : ∀ i, D i ≤ N) (Z : SumSubobject W ι) : ∃ X, Sat X (amb W τ D N) ∧ c X = c Z := by
  obtain ⟨X, l, r, s⟩ := Bridge.exists_sat (inf_le_right : Z ⊓ amb W τ D N ≤ _)
  exact ⟨X, s, by rw [← eq_of_le_of_rk_le (c.mono l) (by simp only [c.rk_eq, r, le_rfl]), c.map_inf, c.chart_ambient_eq_top τ h, inf_top_eq]⟩

theorem sat_inf_ker (c : Chart L W) (s : Sat X B) (f : Mat ι κ) : Sat (X ⊓ ker f) B := c.sat_iff.2 ⟨inf_le_left.trans s.le, fun Z l h => by
  rw [c.map_inf, le_inf_iff] at h
  exact le_inf (c.le_of_sat s l h.1) (map_le_iff.1 (c.le_of_sat (sat_bot c.spec.bundle ⊤) le_top (by rw [c.map_map, map_le_iff, ← c.map_comap]; exact h.2)))⟩

def HasDeg (D : ι → DivisorGroup P) (Y : L.Sub ι) (d : ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ X, Sat X (amb W τ D N) ∧ c X = Y ∧ d = (Bridge.size Statement.Numbers.degree) X + (Bridge.size Statement.Numbers.rank) X * dd N

theorem hasDeg (h : ∀ i, D i ≤ N) (s : Sat X (amb W τ D N)) : c.HasDeg τ D (c X) ((Bridge.size Statement.Numbers.degree) X + (Bridge.size Statement.Numbers.rank) X * dd N) :=
  (eventually_ge_atTop N).mono fun M l => ⟨_, act_ideal_ambient (W := W) τ h l ▸ s.act c.spec.bundle _, c.map_act τ (sub_nonneg.2 l), by
    simp [subobjectRank_act c.spec.bundle, degree_act₂ c.spec.bundle, size_ideal τ (sub_nonneg.2 l)]; ring⟩

variable {c τ} {c' : Chart L W'} {Y : L.Sub ι} {d d' : ℝ}

theorem HasDeg.unique (h : c.HasDeg τ D Y d) (k : c.HasDeg τ D Y d') : d = d' := by
  obtain ⟨N, ⟨X, s, rfl, rfl⟩, Z, s', e, rfl⟩ := (h.and k).exists
  rw [(c.le_of_sat s s'.le e.le).antisymm (c.le_of_sat s' s.le e.ge)]

theorem HasDeg.mono (h : c.HasDeg τ D Y d) (l : c.ExtendsBySpectator c') : c'.HasDeg τ D Y d := by
  obtain ⟨S, f, sp, _, e⟩ := l
  refine Eventually.mono h fun N ⟨X, s, h, k⟩ => ⟨_, ?_, (e X).trans h, by simp [subobjectRank_up sp c.spec.bundle, degree_up₂ sp c.spec.bundle, k]⟩
  rw [amb, ← push_lat f, ← up_lat]; exact (s.times sp.bundle c.spec.bundle ⊤).push f

end Chart

variable (C L) in
structure Atlas where
  Mem {W : C} : Chart L W → Prop
  directed {W W' : C} {c : Chart L W} {c' : Chart L W'} : Mem c → Mem c' → ∃ (V : C) (d : Chart L V), Mem d ∧ c.ExtendsBySpectator d ∧ c'.ExtendsBySpectator d
  cover {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ (W : C) (c : Chart L W) (X : SumSubobject W ι), Mem c ∧ c X = Y

namespace Atlas
variable (𝒜 : Atlas C L) {c : Chart L W}

theorem exists_le (m : 𝒜.Mem c) (Y : L.Sub ι) : ∃ (V : C) (d : Chart L V) (X : SumSubobject V ι), 𝒜.Mem d ∧ c.ExtendsBySpectator d ∧ d X = Y := by
  obtain ⟨_, c', X, m', rfl⟩ := 𝒜.cover Y
  obtain ⟨V, d, m, l, _, _, -, -, e⟩ := 𝒜.directed m m'
  exact ⟨V, d, _, m, l, e X⟩

theorem cover₂ (Y : L.Sub ι) (Y' : L.Sub κ) {E : κ → DivisorGroup P} (h : ∀ i, D i ≤ N) (k : ∀ i, E i ≤ N) : ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧
    (∃ X, Sat X (amb W τ D N) ∧ c X = Y) ∧ ∃ X, Sat X (amb W τ E N) ∧ c X = Y' := by
  obtain ⟨_, c, X, m, rfl⟩ := 𝒜.cover Y
  obtain ⟨V, d, X', m, ⟨_, _, -, -, e⟩, rfl⟩ := 𝒜.exists_le m Y'
  exact ⟨V, d, m, e X ▸ d.exists_sat τ h _, d.exists_sat τ k _⟩

theorem cover_sat (Y : L.Sub ι) (h : ∀ i, D i ≤ N) : ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧ ∃ X, Sat X (amb W τ D N) ∧ c X = Y := by
  obtain ⟨W, c, m, h, -⟩ := 𝒜.cover₂ τ Y Y h h; exact ⟨W, c, m, h⟩

def chartDegree (D : ι → DivisorGroup P) (Y : L.Sub ι) : ℝ := Classical.epsilon fun d => ∃ (W : C) (c : Chart L W), 𝒜.Mem c ∧ c.HasDeg τ D Y d

theorem atlasDegree_chart_of_sat (m : 𝒜.Mem c) (h : ∀ i, D i ≤ N) (s : Sat X (amb W τ D N)) : 𝒜.chartDegree τ D (c X) = (Bridge.size Statement.Numbers.degree) X + (Bridge.size Statement.Numbers.rank) X * dd N := by
  obtain ⟨_, c', m', k⟩ := Classical.epsilon_spec (p := fun d => ∃ (W : C) (c' : Chart L W), 𝒜.Mem c' ∧ c'.HasDeg τ D (c X) d)
    ⟨_, W, c, m, c.hasDeg τ h s⟩
  obtain ⟨_, d, -, l, l'⟩ := 𝒜.directed m m'
  exact (k.mono l').unique ((c.hasDeg τ h s).mono l)

theorem atlasDegree_zero_chart_of_sat (m : 𝒜.Mem c) (s : Sat X ⊤) : 𝒜.chartDegree τ (fun _ => 0) (c X) = (Bridge.size Statement.Numbers.degree) X := by
  simpa using 𝒜.atlasDegree_chart_of_sat τ m (fun _ : ι => le_refl 0) (X := X) (by rwa [ambient_self_eq_top])

theorem le_atlasDegree_chart (m : 𝒜.Mem c) (h : ∀ i, D i ≤ N) (l : X ≤ amb W τ D N) : (Bridge.size Statement.Numbers.degree) X + (Bridge.size Statement.Numbers.rank) X * dd N ≤ 𝒜.chartDegree τ D (c X) := by
  obtain ⟨Z, l, r, s⟩ := exists_sat l
  rw [eq_of_le_of_rk_le (c.mono l) (by simp [r]), 𝒜.atlasDegree_chart_of_sat τ m h s, r]; linarith [dgr_le_of_le_of_rnk_le l r.le]

theorem atlasDegree_zero_nonpos (Y : L.Sub ι) : 𝒜.chartDegree τ (fun _ => 0) Y ≤ 0 := by
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y fun _ => le_refl 0
  rw [𝒜.atlasDegree_zero_chart_of_sat τ m (by simpa using s)]; exact dgr_nonpos_of_isConstant c.spec.const X

theorem atlasDegree_zero_chart_eq_zero (m : 𝒜.Mem c) (h : (Bridge.size Statement.Numbers.degree) X = 0) : 𝒜.chartDegree τ (fun _ => 0) (c X) = 0 :=
  (𝒜.atlasDegree_zero_nonpos τ _).antisymm (by simpa [h] using 𝒜.le_atlasDegree_chart τ m (fun _ : ι => le_refl 0) (X := X))

theorem chartDegree_add (D : ι → DivisorGroup P) (M) (Y : L.Sub ι) : 𝒜.chartDegree τ (fun i => D i + M) Y = 𝒜.chartDegree τ D Y + rk Y * dd M := by
  obtain ⟨N, h⟩ := exists_bound D
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y h
  rw [𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m (N := N + M) (by simpa using h) (by simpa [amb] using s)]; simp; ring

theorem atlasDegree_prod (D : ι → DivisorGroup P) (E : κ → DivisorGroup P) (Y Y') : 𝒜.chartDegree τ (Sum.elim D E) (.prod Y Y') = 𝒜.chartDegree τ D Y + 𝒜.chartDegree τ E Y' := by
  obtain ⟨N, b⟩ := exists_bound (Sum.elim D E)
  have h i : D i ≤ N := b (.inl i)
  have k i : E i ≤ N := b (.inr i)
  obtain ⟨W, c, m, ⟨X, s, rfl⟩, X', s', rfl⟩ := 𝒜.cover₂ τ Y Y' h k
  rw [← c.map_prod, 𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m k s', 𝒜.atlasDegree_chart_of_sat τ m b]
  · simp; ring
  rw [ambient_sum_elim]
  exact c.sat_iff.2 ⟨prod_mono s.le s'.le, fun Z l e => le_inf
    (map_le_iff.1 (c.le_of_sat s (by simpa using map_mono .fst l) (by simpa using map_mono .fst e)))
    (map_le_iff.1 (c.le_of_sat s' (by simpa using map_mono .snd l) (by simpa using map_mono .snd e)))⟩

theorem atlasDegree_le_ker_add_map {f : Mat ι κ} {E} (i : f.Integral D E) (Y : L.Sub ι) : 𝒜.chartDegree τ D Y ≤ 𝒜.chartDegree τ D (Y ⊓ ker f) + 𝒜.chartDegree τ E (Y.map f) := by
  obtain ⟨N, b⟩ := exists_bound (Sum.elim D E)
  have h i : D i ≤ N := b (.inl i)
  have k i : E i ≤ N := b (.inr i)
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y h
  have a := 𝒜.le_atlasDegree_chart τ m k (map_le_iff.2 (s.le.trans (ambient_le_comap_of_integral τ i k)))
  have e := 𝒜.atlasDegree_chart_of_sat τ m h (c.sat_inf_ker s f)
  simp only [c.map_map, c.map_inf, c.map_comap, c.map_bot] at a e
  rw [𝒜.atlasDegree_chart_of_sat τ m h s, ← size_exact rank f, ← size_exact degree f]; linarith

theorem atlasDegree_diagonal (N M : DivisorGroup P) :
    𝒜.chartDegree τ (Sum.elim (fun _ => N) fun _ => M) (ker (.fst - .snd) : L.Sub (Unit ⊕ Unit)) = dd (N ⊓ M) := by
  obtain ⟨W, c, -, m, -⟩ := 𝒜.cover (⊤ : L.Sub Unit)
  obtain ⟨K, h, k⟩ := exists_ge_ge N M
  let T (N) : SumSubobject W Unit := act (ideal τ (K - N)) ⊤
  have t {N} (l : N ≤ K) : (Bridge.size Statement.Numbers.degree) (T N) + (Bridge.size Statement.Numbers.rank) (T N) * dd K = dd N := by
    simp [T, subobjectRank_act c.spec.bundle, degree_act₂ c.spec.bundle, size_ideal τ (sub_nonneg.2 l), c.spec.rank, c.spec.degree]
  have s : T N ⊔ T M = T (N ⊔ M) := by simp only [T, ← sup_act, ← ideal_inf τ (sub_nonneg.2 h) (sub_nonneg.2 k), sub_sup]
  let D : Unit ⊕ Unit → DivisorGroup P := Sum.elim (fun _ => N) fun _ => M
  have b : ∀ i, D i ≤ K := by simp [D, h, k]
  have e χ [Adds χ] : size χ (amb W τ D K ⊓ ker (.fst - .snd)) = size χ (T N) + size χ (T M) - size χ (T (N ⊔ M)) := by
    rw [← size_modular, s, add_sub_cancel_left]
    refine size_map χ (f := .pair 1 1) (fun x _ h => by simpa [funext_iff] using h) (le_antisymm (map_le_iff.2 fun x h => ?_) fun x h => ?_)
    · exact ⟨mem_box.2 (by rintro (_ | _) <;> simp only [Mat.pair_app, Mat.one_app]; exacts [h.1, h.2]), by simp⟩
    · have e : x (.inl ()) = x (.inr ()) := by simpa [sub_eq_zero] using congrFun h.2 ()
      exact ⟨fun _ => x (.inl ()), ⟨mem_box.1 h.1 (.inl ()), e ▸ mem_box.1 h.1 (.inr ())⟩, by simp [funext_iff, e]⟩
  have a := 𝒜.atlasDegree_chart_of_sat τ m b (c.sat_inf_ker (c.sat_iff.2 ⟨le_rfl, fun _ l _ => l⟩) (.fst - .snd))
  simp only [c.map_inf, c.map_comap, c.map_bot, c.chart_ambient_eq_top τ b, top_inf_eq, e] at a
  have := congrArg dd (inf_add_sup N M)
  rw [map_add, map_add] at this
  linarith [t h, t k, t (sup_le h k)]

theorem atlasDegree_sub_mono (l : D ≤ E) {Y' Y : L.Sub ι} (l' : Y' ≤ Y) : 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ D Y' ≤ 𝒜.chartDegree τ E Y - 𝒜.chartDegree τ E Y' := by
  obtain ⟨N, k⟩ := exists_bound E
  have h i := (l i).trans (k i)
  obtain ⟨W, c, m, ⟨X, s, rfl⟩, X', s', rfl⟩ := 𝒜.cover₂ τ Y Y' h k
  have b : amb W τ D N ≤ amb W τ E N := by simpa using ambient_le_comap_of_integral τ (W := W) (f := 1) (D := D) (fun i x h => by simpa using h i (l i)) k
  have a := 𝒜.le_atlasDegree_chart τ m k (sup_le (s.le.trans b) s'.le)
  have a' := 𝒜.le_atlasDegree_chart τ m h (inf_le_left.trans s.le : X ⊓ X' ≤ _)
  rw [c.map_sup, sup_eq_left.2 l'] at a; rw [c.map_inf, inf_eq_right.2 l'] at a'
  rw [𝒜.atlasDegree_chart_of_sat τ m h s, 𝒜.atlasDegree_chart_of_sat τ m k s']
  linarith [size_modular degree X X', congrArg (· * dd N) (size_modular rank X X')]

theorem continuous_vol (D : ι → DivisorGroup P) : Continuous fun Y : L.Sub ι => 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ (fun _ => 0) Y := by
  obtain ⟨⟨N, h⟩, M, k⟩ := And.intro (exists_bound D) (Finite.exists_ge D)
  set v := fun Y : L.Sub ι => 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ (fun _ => 0) Y
  have e := 𝒜.chartDegree_add τ fun _ : ι => 0
  simp only [zero_add] at e
  have key {Y' Y} (l : Y' ≤ Y) : dist (v Y) (v Y') ≤ (|dd N| + |dd M|) * (rk Y - rk Y') := by
    have a := 𝒜.atlasDegree_sub_mono τ h l; have b := 𝒜.atlasDegree_sub_mono τ k l
    simp only [e N, e M] at a b
    have r := sub_nonneg.2 (rk_mono l)
    rw [Real.dist_eq, abs_le]; constructor <;> simp only [v]
    · linarith [mul_nonneg r (show 0 ≤ |dd N| + |dd M| + dd M by grind)]
    · linarith [mul_nonneg r (show 0 ≤ |dd N| + |dd M| - dd N by grind)]
  refine (LipschitzWith.of_dist_le' (K := |dd N| + |dd M|) fun Y Y' => ?_).continuous
  rw [dist_eq_excess_add_excess Y, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm Y']
  linarith [dist_triangle_right (v Y) (v Y') (v (Y ⊓ Y')), key (inf_le_left : Y ⊓ Y' ≤ _), key (inf_le_right : Y ⊓ Y' ≤ _)]

theorem atlasDegree_le_add_dist (Y : L.Sub ι) {ε : ℝ} (p : 0 < ε) :
    ∃ a, ∀ Y', 𝒜.chartDegree τ (fun _ => 0) Y' ≤ 𝒜.chartDegree τ (fun _ => 0) Y + ε + a * dist Y' Y := by
  obtain ⟨W, c, m, X, s, rfl⟩ := 𝒜.cover_sat τ Y fun _ => le_refl 0
  rw [ambient_self_eq_top] at s
  have b := c.spec.bundle
  obtain ⟨⟨Q, h⟩, R, k⟩ := And.intro (exists_quot s.le) (exists_quot (bot_le (a := X)))
  have bQ := h.bundle_iff.2 s; have bR := k.bundle_iff.2 (sat_bot b _)
  obtain ⟨a, ⟨nQ, -⟩, -, nR⟩ := ((eventually_near bQ (half_pos p)).and (eventually_near bR (half_pos p))).exists
  refine ⟨a, fun Y' => ?_⟩
  obtain ⟨V, d, Z₀, m', ⟨S, f, sp, _, e⟩, rfl⟩ := 𝒜.exists_le m Y'
  obtain ⟨Z, s', e'⟩ := d.exists_sat τ (fun _ => le_refl 0) Z₀
  obtain ⟨Z, rfl⟩ : ∃ Z', push f Z' = Z := ⟨push (inv f) Z, by simp⟩
  rw [← e', 𝒜.atlasDegree_zero_chart_of_sat τ m s, 𝒜.atlasDegree_zero_chart_of_sat τ m' (by simpa using s'), ← e, dist_eq_rk, ← d.map_sup, ← d.map_inf, d.rk_eq, d.rk_eq,
    ← push_sup, show push f Z ⊓ push f (up S X) = push f _ from ((pushHom f).map_inf ..).symm]
  have h1 := ((isQuot_top S).times sp.bundle b h).near_iff.1 (sp.near bQ nQ) (Z ⊔ up S X) le_sup_right (le_top.trans (up_top sp b).ge)
  have h2 := ((isQuot_top S).times sp.bundle b k).near_iff.1 (sp.near bR nR) (Z ⊓ up S X) (by simp [times]) inf_le_right
  simp only [← up.eq_1, subobjectRank_up sp b, degree_up₂ sp b, size_push, k.size rank, k.size degree, size_bot] at h1 h2 ⊢
  linarith [size_modular degree Z (up S X), degree_up₂ sp b X]

abbrev degrees : Degrees L where
  divisors := divisors P
  Bdl := ⟨fun _ => True, trivial, fun _ => id, id, id⟩
  ht Y := -𝒜.chartDegree τ (fun _ => 0) Y
  vol D Y := 𝒜.chartDegree τ D Y - 𝒜.chartDegree τ (fun _ => 0) Y
  dense := dense_univ
  closed r := isClosed_of_closure_subset fun Y h => ⟨trivial, le_of_forall_pos_le_add fun ε p => by
    obtain ⟨a, k⟩ := 𝒜.atlasDegree_le_add_dist τ Y p
    simpa using closure_minimal (t := {Y' | -𝒜.chartDegree τ (fun _ => 0) Y ≤ r + ε + a * dist Y' Y})
      (fun Y' h => by dsimp; linarith [k Y', h.2]) (isClosed_le (by fun_prop) (by fun_prop)) h⟩
  ht_nonneg _ := neg_nonneg.2 (𝒜.atlasDegree_zero_nonpos τ _)
  ht_top := by
    intro ι _
    obtain ⟨W, c, -, m, -⟩ := 𝒜.cover (⊤ : L.Sub Unit)
    simpa using 𝒜.atlasDegree_zero_chart_eq_zero τ m (X := (⊤ : SumSubobject W ι)) (by simp [c.spec.degree])
  ht_prod _ _ := by rw [← neg_add, ← atlasDegree_prod, Sum.elim_lam_const_lam_const]
  continuous_vol := 𝒜.continuous_vol τ
  vol_bot D := by
    obtain ⟨⟨W, c, -, m, -⟩, N, h⟩ := And.intro (𝒜.cover (⊤ : L.Sub Unit)) (exists_bound D)
    rw [← c.map_bot, 𝒜.atlasDegree_chart_of_sat τ m h (sat_bot c.spec.bundle _), 𝒜.atlasDegree_zero_chart_eq_zero τ m] <;> simp
  vol_zero _ := sub_self _
  vol_add D E Y := by rw [chartDegree_add, add_sub_right_comm]; rfl
  vol_prod D E Y Y' := by rw [← Sum.elim_lam_const_lam_const 0, atlasDegree_prod, atlasDegree_prod]; ring
  vol_diagonal D E := by rw [← Sum.elim_lam_const_lam_const 0, atlasDegree_diagonal, atlasDegree_diagonal, inf_idem, map_zero, sub_zero]; rfl
  exact i _ := by simpa using 𝒜.atlasDegree_le_ker_add_map τ i _

theorem deg_eq (D : ι → DivisorGroup P) (Y : L.Sub ι) : letI := 𝒜.degrees τ; deg (L := L) D Y = 𝒜.chartDegree τ D Y := by
  change _ - _ - -𝒜.chartDegree τ (fun _ => 0) Y = _; ring

end Atlas
end GaussianFoundations.Bridge
end
end

-- Categories/TameProducts.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Filter MeasureTheory Statement Bridge

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {E F : C} {w : ℝ}

theorem h₀_nonneg {C : Type} [Numbers C] (E : C) (w) : 0 ≤ h₀ E w := integral_nonneg fun _ => le_max_right ..
theorem h₁_nonneg {C : Type} [Numbers C] (E : C) (w) : 0 ≤ h₁ E w := integral_nonneg fun _ => le_max_right ..

theorem h₀_le_iff (h : IsBundle E) {m} : h₀ E w ≤ m ↔ Near E (-w) m := by simp [near_iff h, h₀]

theorem h₁_eq (h : IsBundle E) (w) : h₁ E w = h₀ E w - w * rank E - degree E := by
  have := slopes_finite h
  have i := integrable_sub h (-w)
  have e : h₁ E w = ∫ s, max (s - -w) 0 - (s - -w) ∂Statement.slopes E := integral_congr_ae (.of_forall fun s => by dsimp; grind)
  rw [e, integral_sub i.pos_part i, integral_sub (f := fun s => s) (Rules.slopes_moment h).1 (integrable_const _), (Rules.slopes_moment h).2]
  simp [h₀, slopes_real h]; ring

theorem h₀_tensor (h : IsBundle E) (k : IsBundle F) (v w) : h₀ (E ⊗ F) (v + w) ≤ rank F * h₀ E v + rank E * h₀ F w := by
  rw [h₀_le_iff (Rules.bundle_tensor h k), neg_add]; exact .tensor h k ((h₀_le_iff h).1 le_rfl) ((h₀_le_iff k).1 le_rfl)

theorem h₁_tensor (h : IsBundle E) (k : IsBundle F) (v w) : h₁ (E ⊗ F) (v + w) ≤ rank F * h₁ E v + rank E * h₁ F w := by
  rw [h₁_eq (Rules.bundle_tensor h k), h₁_eq h, h₁_eq k, Rules.rank_tensor _ h, Rules.degree_tensor _ h]; linarith [h₀_tensor h k v w]

theorem constant_tensor (h : IsConstant E) (k : IsConstant F) : IsConstant (E ⊗ F) := by
  rw [constant_iff] at *
  exact ⟨Rules.bundle_tensor h.1 k.1, by simp [Rules.degree_tensor _ h.1, h.2.1, k.2.1], by simpa using h.2.2.tensor h.1 k.1 k.2.2⟩

end

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, Numbers (C n)] (ξ : ℕ → ℝ)

theorem areConstants_le : AreConstants C ≤ IsTame C ξ := fun U h => ⟨fun n => (h.1 n).1, h.2, fun ε p => ⟨0, .of_forall fun n => by
  rw [h₀, h₁, integral_eq_zero_of_ae ((h.1 n).2.mono (by simp +contextual)), integral_eq_zero_of_ae ((h.1 n).2.mono (by simp +contextual)), add_zero]
  positivity⟩⟩

variable [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)] [∀ n, Statement.Rules (C n)]

theorem bounded_tensor {E F : ∀ n, C n} (b : ∀ n, IsBundle (E n)) : (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) →
    (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (F n) ≤ r) → ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n ⊗ F n) ≤ r := fun ⟨r, h⟩ ⟨s, k⟩ =>
  ⟨r * s, (h.and k).mono fun n l => Rules.rank_tensor _ (b n) ▸ mul_le_mul_of_nonneg l.1 l.2 (Rules.rank_nonneg _) ((Rules.rank_nonneg _).trans l.2)⟩

instance : (AreConstants C).IsMonoidal where
  prop_unit := ⟨fun n => (Spectator.unit (C := C n)).const, 1, .of_forall fun n => (Spectator.unit (C := C n)).rank.le⟩
  prop_tensor _ _ h k := ⟨fun n => constant_tensor (h.1 n) (k.1 n), bounded_tensor C (fun n => (h.1 n).1) h.2 k.2⟩

instance : (IsTame C ξ).IsMonoidal where
  prop_unit := areConstants_le C ξ _ (AreConstants C).prop_unit
  prop_tensor E F h k := ⟨fun n => Rules.bundle_tensor (h.1 n) (k.1 n), bounded_tensor C h.1 h.2.1 k.2.1, fun ε p => by
    obtain ⟨⟨b, ⟨r, hr⟩, h⟩, b', ⟨s, hs⟩, k⟩ := And.intro h k
    obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p (r + s)
    obtain ⟨⟨a, h⟩, a', k⟩ := And.intro (h δ q) (k δ q)
    refine ⟨a + a', ?_⟩
    filter_upwards [h, k, hr, hs] with n h k hr hs
    change h₀ (E n ⊗ F n) _ + h₁ (E n ⊗ F n) _ ≤ _
    grw [add_mul, neg_add, h₀_tensor (b n) (b' n), h₁_tensor (b n) (b' n), ← l, ← hr, ← hs]
    linarith [mul_le_mul_of_nonneg_left h (Rules.rank_nonneg (F n)), mul_le_mul_of_nonneg_left k (Rules.rank_nonneg (E n))]⟩

end GaussianFoundations.Cat
end
end

-- Categories/LimitCategory/LimitMeasures.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open Filter Topology MeasureTheory Set HarderNarasimhanLattice

def positivePartIntegral (μ : Measure ℝ) (w : ℝ) : ℝ := ∫ x, max (x + w) 0 ∂μ

class Moment (μ : Measure ℝ) : Prop extends IsFiniteMeasure μ where
  integrable : Integrable (fun x => x) μ

section
variable (μ ν : Measure ℝ) [Moment μ] [Moment ν] (v w : ℝ)

omit [Moment μ] in theorem positivePartIntegral_nonneg : 0 ≤ positivePartIntegral μ w := integral_nonneg fun _ => le_max_right ..

theorem integrable_shift : Integrable (fun x => x + w) μ := Moment.integrable.add (integrable_const w)

theorem integral_shift : ∫ x, x + w ∂μ = ∫ x, x ∂μ + w * μ.real univ := by simp [integral_add Moment.integrable (integrable_const w), mul_comm]

theorem positivePartIntegral_sub : positivePartIntegral μ w - (∫ x, x ∂μ + w * μ.real univ) = ∫ x, max (-x - w) 0 ∂μ := by
  rw [← integral_shift, positivePartIntegral, ← integral_sub (integrable_shift μ w).pos_part (integrable_shift μ w)]; congr; grind

theorem le_positivePartIntegral : ∫ x, x ∂μ + w * μ.real univ ≤ positivePartIntegral μ w := sub_nonneg.1 (positivePartIntegral_sub μ w ▸ integral_nonneg fun _ => le_max_right ..)

theorem positivePartIntegral_le_add : positivePartIntegral μ w ≤ positivePartIntegral μ v + max (w - v) 0 * μ.real univ := by
  rw [← sub_le_iff_le_add', positivePartIntegral, positivePartIntegral, ← integral_sub (integrable_shift μ w).pos_part (integrable_shift μ v).pos_part, mul_comm, ← smul_eq_mul,
    ← integral_const]
  exact integral_mono ((integrable_shift μ w).pos_part.sub (integrable_shift μ v).pos_part) (integrable_const _) fun x => by dsimp; grind

theorem abs_positivePartIntegral_sub_le : |positivePartIntegral μ w - positivePartIntegral μ v| ≤ |w - v| * μ.real univ := by
  have h v w : positivePartIntegral μ w - positivePartIntegral μ v ≤ |w - v| * μ.real univ := by grw [positivePartIntegral_le_add μ v w, max_le (le_abs_self (w - v)) (abs_nonneg _)]; simp
  exact abs_sub_le_iff.2 ⟨h v w, abs_sub_comm v w ▸ h w v⟩

instance : Moment (μ ∗ ν) where
  integrable := (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 ((Moment.integrable.comp_fst ν).add (Moment.integrable.comp_snd μ))

theorem integrable_ramp_and_ramp_conv : Integrable (fun y => positivePartIntegral μ (y + w)) ν ∧ positivePartIntegral (μ ∗ ν) w = ∫ y, positivePartIntegral μ (y + w) ∂ν := by
  have i : Integrable (fun p : ℝ × ℝ => max (p.1 + (p.2 + w)) 0) (μ.prod ν) := ((Moment.integrable.comp_fst ν).add ((integrable_shift ν w).comp_snd μ)).pos_part
  refine ⟨i.integral_prod_right, ?_⟩
  rw [positivePartIntegral, Measure.conv, integral_map (by fun_prop) (by fun_prop)]; simp only [add_assoc]; exact integral_prod_symm _ i

end

theorem tendsto_exists_subgradient {f ρ : ℝ → ℝ} {l : Filter ℝ} {m d : ℝ} (h : HasSubgradient f ρ) (s : ∀ c, Tendsto (· + c) l l) (t : Tendsto (fun w => f w - w * m) l (𝓝 d)) :
    Tendsto ρ l (𝓝 m) := by
  have a := (t.sub (t.comp (s (-1)))).add_const m
  have b := ((t.comp (s 1)).sub t).add_const m
  rw [sub_self, zero_add] at a b
  exact a.squeeze b (fun w => by dsimp; linarith [h w (w + -1)]) fun w => by dsimp; linarith [h w (w + 1)]

theorem exists_law {f ρ : ℝ → ℝ} {m d : ℝ} (h : HasSubgradient f ρ) (h₀ : ∀ w, 0 ≤ f w) (h₁ : ∀ w, d + w * m ≤ f w) (t₀ : Tendsto f atBot (𝓝 0))
    (t₁ : Tendsto (fun w => f w - w * m) atTop (𝓝 d)) : ∃ μ, Moment μ ∧ μ.real univ = m ∧ ∫ x, x ∂μ = d ∧ ∀ w, f w = positivePartIntegral μ w := by
  let F := h.monotone.stieltjesFunction
  have k : HasSubgradient f F := fun w v => by
    have i : Tendsto (fun u => u) (𝓝[>] w) (𝓝 w) := nhdsWithin_le_nhds
    have := (((i.sub_const w).mul_const (ρ w)).const_add (f w)).add ((i.const_sub v).mul (h.monotone.tendsto_rightLim w))
    rw [sub_self, zero_mul, add_zero] at this
    exact le_of_tendsto' this fun u => by linarith [h w u, h u v]
  have a := tendsto_exists_subgradient (m := 0) (d := 0) k (tendsto_atBot_add_const_right _ · tendsto_id) (by simpa)
  have b := tendsto_exists_subgradient k (tendsto_atTop_add_const_right _ · tendsto_id) t₁
  have := F.isFiniteMeasure a b
  let μ := F.measure.map Neg.neg
  have e : μ.real univ = m := by
    simpa [μ, Measure.real, Measure.map_apply measurable_neg, F.measure_univ a b] using (F.mono.le_of_tendsto a 0).trans (F.mono.ge_of_tendsto b 0)
  have e' w : μ.real (Ici (-w)) = F w := by simpa [μ, Measure.real, Measure.map_apply measurable_neg, F.measure_Iic a] using F.mono.le_of_tendsto a w
  obtain ⟨i, (r : ∀ w, f w = positivePartIntegral μ w)⟩ := HasSubgradient.integrable_and_eq_integral_posPart_add (μ := μ) (by simpa only [e']) t₀ h₀ (e ▸ h₁)
  have : Moment μ := ⟨i⟩
  refine ⟨μ, this, e, tendsto_nhds_unique ?_ t₁, r⟩
  have := Bridge.tendsto_tail continuous_neg i.neg
  simp only [← positivePartIntegral_sub, ← r, e, sub_add_eq_sub_sub_swap] at this
  exact tendsto_sub_nhds_zero_iff.1 this

theorem exists_tendsto {U : Ultrafilter ℕ} {f : ℕ → ℝ} (a b : ℝ) (h : ∀ᶠ n in U, f n ∈ Icc a b) : ∃ c, Tendsto f U (𝓝 c) :=
  (isCompact_Icc.ultrafilter_le_nhds' (U.map f) h).imp fun _ => And.right

structure Converges (l : Filter ℕ) (μ : ℕ → Measure ℝ) (ν : Measure ℝ) : Prop where
  mass : Tendsto (fun n => (μ n).real univ) l (𝓝 (ν.real univ))
  mean : Tendsto (fun n => ∫ x, x ∂μ n) l (𝓝 (∫ x, x ∂ν))
  ramp (w) : Tendsto (fun n => positivePartIntegral (μ n) w) l (𝓝 (positivePartIntegral ν w))

variable {μ ν : ℕ → Measure ℝ} [∀ n, Moment (μ n)] [∀ n, Moment (ν n)] {μ' ν' : Measure ℝ} [Moment μ'] [Moment ν'] {l : Filter ℕ}

theorem exists_converges {U : Ultrafilter ℕ} {r} (b : ∀ᶠ n in U, (μ n).real univ ≤ r)
    (h : ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ n in U, positivePartIntegral (μ n) (-a) ≤ ε ∧ positivePartIntegral (μ n) a - a * (μ n).real univ - ∫ x, x ∂μ n ≤ ε) :
    ∃ ν, Moment ν ∧ Converges U μ ν := by
  obtain ⟨m, hm⟩ := exists_tendsto 0 r (b.mono fun _ h => ⟨measureReal_nonneg, h⟩)
  obtain ⟨a, p, k⟩ := ((eventually_ge_atTop 0).and (h 1 one_pos)).exists
  choose f hf using fun w => exists_tendsto 0 (1 + max (w - -a) 0 * r) ((k.and b).mono fun n h => ⟨positivePartIntegral_nonneg (μ n) w, by grw [positivePartIntegral_le_add _ (-a), h.1.1, h.2]⟩)
  choose ρ hρ using fun w => exists_tendsto 0 r (b.mono fun n h => ⟨measureReal_nonneg, (measureReal_mono (subset_univ (Ici (-w)))).trans h⟩)
  obtain ⟨d, hd⟩ := exists_tendsto (U := U) (f := fun n => ∫ x, x ∂μ n) (-1 - a * r) (f 0 + 1) <| by
    filter_upwards [k, b, (hf 0).eventually_le_const (lt_add_one _)] with n k b l
    exact ⟨by nlinarith [positivePartIntegral_nonneg (μ n) a], by linarith [le_positivePartIntegral (μ n) 0]⟩
  have h₀ w : 0 ≤ f w := ge_of_tendsto' (hf w) fun _ => positivePartIntegral_nonneg ..
  have h₁ w : d + w * m ≤ f w := le_of_tendsto_of_tendsto' (hd.add (hm.const_mul w)) (hf w) fun _ => le_positivePartIntegral ..
  have t ε (p : 0 < ε) : ∀ᶠ a in atTop, dist (f (-a)) 0 ≤ ε ∧ dist (f a - a * m) d ≤ ε := (h ε p).mono fun a h => by
    have := le_of_tendsto (hf (-a)) (h.mono fun _ => And.left)
    have := le_of_tendsto (((hf a).sub (hm.const_mul a)).sub hd) (h.mono fun _ => And.right)
    constructor <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h₀ (-a), h₁ a]
  obtain ⟨ν, i, rfl, rfl, e⟩ := exists_law (ρ := ρ)
    (fun w v => le_of_tendsto_of_tendsto' ((hf w).add ((hρ w).const_mul _)) (hf v) fun n => hasSubgradient_integral_posPart_add Moment.integrable w v) h₀ h₁
    (tendsto_comp_neg_atTop_iff.1 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (t ε p).mono fun _ => And.left))
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (t ε p).mono fun _ => And.right)
  exact ⟨ν, i, hm, hd, fun w => e w ▸ hf w⟩

theorem Converges.uniform (h : Converges l μ μ') {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in l, ∀ t, |Build.positivePartIntegral (μ n) t - Build.positivePartIntegral μ' t| ≤ ε * (1 + |t|) := by
  have far μ [Moment μ] t : |Build.positivePartIntegral μ t - max t 0 * μ.real univ| ≤ Build.positivePartIntegral μ 0 + |∫ x, x ∂μ| := by
    have := positivePartIntegral_le_add μ 0 t; have := le_positivePartIntegral μ t; have := positivePartIntegral_nonneg μ t; have := positivePartIntegral_nonneg μ 0; grind
  let A := Build.positivePartIntegral μ' 0 + |∫ x, x ∂μ'|
  have near : ∀ᶠ q in l ×ˢ 𝓝ˢ (Metric.closedBall 0 (2 * (2 * A + 1) / ε)), |Build.positivePartIntegral (μ q.1) q.2 - Build.positivePartIntegral μ' q.2| ≤ ε :=
    (isCompact_closedBall _ _).mem_prod_nhdsSet_of_forall fun t _ => by
      have := (((h.ramp t).comp tendsto_fst).sub_const (Build.positivePartIntegral μ' t)).abs.add
        (((tendsto_snd (g := 𝓝 t)).sub_const t).abs.mul ((h.mass.comp tendsto_fst).add_const (μ'.real univ)))
      filter_upwards [this.eventually_le_const (u := ε) (by simpa)] with q k
      have := abs_positivePartIntegral_sub_le (μ q.1) t q.2; have := abs_positivePartIntegral_sub_le μ' t q.2
      dsimp at k; rw [mul_add] at k; generalize |q.2 - t| = u at *; grind
  filter_upwards [near.curry, ((h.ramp 0).add h.mean.abs).eventually_le_const (lt_add_one A), Metric.tendsto_nhds.1 h.mass _ (half_pos p)] with n k a m t
  rcases le_total |t| (2 * (2 * A + 1) / ε) with c | c
  · nlinarith [k.self_of_nhdsSet t (by simpa), abs_nonneg t]
  · have : |max t 0 * ((μ n).real univ - μ'.real univ)| ≤ |t| * (ε / 2) := by rw [abs_mul]; exact mul_le_mul (by grind) m.le (abs_nonneg _) (abs_nonneg _)
    have u := far (μ n) t; have v : _ ≤ A := far μ' t
    rw [div_le_iff₀ p] at c; rw [abs_le] at this u v ⊢; constructor <;> linarith

theorem Converges.conv_sub (h : Converges l μ μ') (k : Converges l ν ν') (w) :
    Tendsto (fun n => Build.positivePartIntegral (μ n ∗ ν n) w - Build.positivePartIntegral (μ' ∗ ν n) w) l (𝓝 0) := by
  refine Asymptotics.IsLittleO.tendsto_zero_of_tendsto (.of_bound fun ε p => (h.uniform p).mono fun n u => ?_)
    (k.mass.add (((k.ramp w).const_mul 2).sub (k.mean.add (k.mass.const_mul w))))
  obtain ⟨⟨i, e⟩, i', e'⟩ := And.intro (integrable_ramp_and_ramp_conv (μ n) (ν n) w) (integrable_ramp_and_ramp_conv μ' (ν n) w)
  have j := integrable_shift (ν n) w
  rw [e, e', ← integral_sub i i']
  refine (norm_integral_le_of_norm_le (g := fun y => ε * (1 + |y + w|)) (((integrable_const 1).add j.abs).const_mul ε) (.of_forall fun _ => u _)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) j.abs]
  simp only [show ∀ y, |y + w| = 2 * max (y + w) 0 - (y + w) by grind]
  rw [integral_sub (j.pos_part.const_mul 2) j, integral_const_mul, integral_shift, integral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) p.le

theorem Converges.conv (h : Converges l μ μ') (k : Converges l ν ν') (w) :
    Tendsto (fun n => Build.positivePartIntegral (μ n ∗ ν n) w) l (𝓝 (Build.positivePartIntegral (μ' ∗ ν') w)) := tendsto_sub_nhds_zero_iff.1 <| by
  simpa [Measure.conv_comm μ'] using (h.conv_sub k w).add
    (k.conv_sub (ν := fun _ => μ') (ν' := μ') ⟨tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds⟩ w)

end GaussianFoundations.Cat.Build
end
end

-- Statement/LimitCategory.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Filter Topology Statement

section
variable {C : Type} [SmallCategory C] [Abelian C] {E F G : C}

def IsShortExact (f : E ⟶ F) (g : F ⟶ G) : Prop := ∃ h, (ShortComplex.mk f g h).ShortExact

def subobjectImage (f : E ⟶ F) (Y : Subobject E) : Subobject F := imageSubobject (Y.arrow ≫ f)

def preimg (f : E ⟶ F) (Y : Subobject F) : Subobject E := (Subobject.pullback f).obj Y

def modulo (Y Y' : Subobject E) : C := subobjectImage (cokernel.π Y'.arrow) Y

end

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] (ξ : ℕ → ℝ)

structure LimitCategory where
  D : Type
  [category : SmallCategory D]
  [abelian : Abelian D]
  [monoidal : MonoidalCategory D]
  [symmetric : SymmetricCategory D]
  [numbers : Numbers D]
  [rules : Statement.Rules D]
  lim : TameSeq C ξ ⥤ D
  [braided : lim.Braided]
  bundle (E) : IsBundle (lim.obj E)
  exact {E F G : TameSeq C ξ} (f : E ⟶ F) (g : F ⟶ G) : (∀ n, IsShortExact (f.hom n) (g.hom n)) → IsShortExact (lim.map f) (lim.map g)
  tendsto_rank {E F : TameSeq C ξ} (f : E ⟶ F) :
    Tendsto (fun n => rank (subobjectImage (f.hom n) ⊤ : C n)) (hyperfilter ℕ) (𝓝 (rank (subobjectImage (lim.map f) ⊤ : D)))
  tendsto_h₀ (E : TameSeq C ξ) (w) : Tendsto (fun n => h₀ (E.obj n) (w * (ξ n).exp) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (h₀ (lim.obj E) w))
  exists_iso {M : D} : IsBundle M → ∃ E, Nonempty (lim.obj E ≅ M)
  exists_epi (M : D) : ∃ (E : _) (p : lim.obj E ⟶ M), Epi p
  recover {F : TameSeq C ξ} {Y : Subobject (lim.obj F)} : IsSubbundle Y →
    ∃ (E G : _) (f : E ⟶ F) (g : F ⟶ G), (∀ n, IsShortExact (f.hom n) (g.hom n)) ∧ subobjectImage (lim.map f) ⊤ = Y

namespace LimitCategory
instance fgx698_1 : FoundationFieldType (@category) := @category
instance fgx698_2 : FoundationFieldType (@abelian) := @abelian
instance fgx698_3 : FoundationFieldType (@monoidal) := @monoidal
instance fgx698_4 : FoundationFieldType (@symmetric) := @symmetric
instance fgx698_5 : FoundationFieldType (@numbers) := @numbers
instance fgx698_6 : FoundationFieldType (@rules) := @rules
instance fgx698_7 : FoundationFieldType (@braided) := @braided
variable {C ξ} (Λ : LimitCategory C ξ)

def HasSubobjectLimit {F : TameSeq C ξ} (X : ∀ n, Subobject (F.obj n)) (Y : Subobject (Λ.lim.obj F)) : Prop :=
  ∃ (E : _) (f : E ⟶ F), subobjectImage (Λ.lim.map f) ⊤ = Y ∧ Tendsto (fun n => distance (subobjectImage (f.hom n) ⊤) (X n)) (hyperfilter ℕ) (𝓝 0)

def TwistsTo {P : Type} (τ : ∀ n, Twists (C n) P) (τ' : Twists Λ.D P) : Prop := ∀ p, ∀ Δ > 0, ∃ (E : TameSeq C ξ) (f : E ⟶ 𝟙_ _),
  (∀ n, Mono (f.hom n) ∧ subobjectImage (f.hom n) ⊤ = (τ n).O p (Δ * (ξ n).exp)) ∧ subobjectImage (Λ.lim.map f ≫ Functor.OplaxMonoidal.η Λ.lim) ⊤ = τ'.O p Δ

abbrev strict : ConstSeq C ⥤ Λ.D := ObjectProperty.ιOfLE (areConstants_le C ξ) ⋙ Λ.lim

end LimitCategory
end GaussianFoundations.Cat
end
end

-- Categories/LimitCategory/FormalCokernels.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Opposite

class CoverKernelCategory (T : Type) [SmallCategory T] [Preadditive T] where
  Cover {E F : T} : (E ⟶ F) → Prop
  cover_id (E : T) : Cover (𝟙 E)
  cover_comp {E F G : T} {c : E ⟶ F} {d : F ⟶ G} : Cover c → Cover d → Cover (c ≫ d)
  cover_pull {E F G : T} {c : E ⟶ F} (g : G ⟶ F) : Cover c → ∃ (P : T) (d : P ⟶ G) (u : _), Cover d ∧ d ≫ g = u ≫ c
  exists_kernel {E F : T} (f : E ⟶ F) : ∃ (K : T) (k : K ⟶ E), k ≫ f = 0 ∧
    ∀ {S} (s : S ⟶ E), s ≫ f = 0 → ∃ (P : T) (d : P ⟶ S) (u : _), Cover d ∧ d ≫ s = u ≫ k

open CoverKernelCategory
variable {T : Type} [SmallCategory T] [Preadditive T] [CoverKernelCategory T] {E F R S : T}

def Within (s : S ⟶ E) (r : R ⟶ E) : Prop := ∃ (P : T) (d : P ⟶ S) (u : _), Cover d ∧ d ≫ s = u ≫ r

variable (T) in
def topology : GrothendieckTopology T where
  sieves E := {S | ∃ (P : T) (c : P ⟶ E), Cover c ∧ S c}
  top_mem' E := ⟨E, _, cover_id E, trivial⟩
  pullback_stable' _ _ S g := fun ⟨_, _, h, m⟩ =>
    let ⟨P, d, u, k, e⟩ := cover_pull g h; ⟨P, d, k, show S (d ≫ g) from e ▸ S.downward_closed m u⟩
  transitive' _ _ := fun ⟨_, _, h, m⟩ _ H => let ⟨P, _, k, m⟩ := H m; ⟨P, _, cover_comp k h, m⟩

variable (T) in
abbrev AbelianSheaf := Sheaf (topology T) AddCommGrpCat.{0}

def rep : T ⥤ AbelianSheaf T := preadditiveYoneda ⋙ presheafToSheaf _ _

instance : (rep (T := T)).Additive := by
  have := (presheafToSheaf (topology T) AddCommGrpCat).additive_of_preserves_binary_products
  have : (preadditiveYoneda (C := T)).Additive := ⟨by intros; ext; exact Preadditive.comp_add ..⟩
  unfold rep; infer_instance

variable {X Y Z : AbelianSheaf T}

def sec (x : rep.obj E ⟶ X) : X.obj.obj (op E) := x.hom.app _ ((toSheafify (topology T) (preadditiveYoneda.obj E)).app (op E) (𝟙 E))

theorem sec_comp (x : rep.obj E ⟶ X) (g : X ⟶ Y) : sec (x ≫ g) = g.hom.app _ (sec x) := rfl

theorem sec_rep (s : S ⟶ E) : sec (rep.map s) = (toSheafify (topology T) (preadditiveYoneda.obj E)).app (op S) s :=
  (let hCongr1 := toSheafify_naturality (topology T) (preadditiveYoneda.map s); congr(($hCongr1).app (op S) (𝟙 S))).symm.trans
    (congrArg ((toSheafify (topology T) (preadditiveYoneda.obj E)).app (op S)) (Category.id_comp s))

theorem sec_map (s : S ⟶ E) (x : rep.obj E ⟶ X) : sec (rep.map s ≫ x) = X.obj.map s.op (sec x) := by
  rw [sec_comp, sec_rep]
  conv_lhs => rw [← Category.comp_id s]
  exact (let hCongr1 := (toSheafify (topology T) (preadditiveYoneda.obj E) ≫ x.hom).naturality s.op; congr(($hCongr1) (𝟙 E)))

theorem sec_inj {x y : rep.obj E ⟶ X} (h : sec x = sec y) : x = y := by
  refine CategoryTheory.Sheaf.hom_ext (sheafify_hom_ext _ _ _ X.property ?_)
  ext ⟨S⟩ (s : S ⟶ E)
  have : sec (rep.map s ≫ x) = sec (rep.map s ≫ y) := by rw [sec_map, sec_map, h]
  rwa [sec_comp, sec_comp, sec_rep] at this

theorem exists_sec (a : (rep.obj E).obj.obj (op S)) : ∃ (P : T) (c : P ⟶ S) (s : P ⟶ E), Cover c ∧ sec (rep.map s) = (rep.obj E).obj.map c.op a :=
  let ⟨P, c, h, s, e⟩ := Presheaf.imageSieve_mem (topology T) (toSheafify (topology T) (preadditiveYoneda.obj E)) a
  ⟨P, c, s, h, (sec_rep s).trans e⟩

theorem separated {c : S ⟶ E} (h : Cover c) {a b : X.obj.obj (op E)} (e : X.obj.map c.op a = X.obj.map c.op b) : a = b := by
  refine Sheaf.isSeparated X E (.generate (.singleton c)) ⟨_, c, h, Sieve.le_generate _ _ _ .mk⟩ a b ?_
  rintro _ _ ⟨_, u, _, ⟨⟩, rfl⟩; simp [e]

theorem rep_epi {c : S ⟶ E} (h : Cover c) : Epi (rep.map c) := ⟨fun _ _ e => sec_inj (separated h (by rw [← sec_map, ← sec_map, e]))⟩

theorem rep_lift (p : rep.obj F ⟶ X) [Epi p] (x : rep.obj E ⟶ X) :
    ∃ (P : T) (c : P ⟶ E) (u : P ⟶ F), Cover c ∧ rep.map c ≫ x = rep.map u ≫ p := by
  have := (Sheaf.isLocallySurjective_iff_epi' _ p).2 ‹_›
  obtain ⟨_, c, h, a, e⟩ := Presheaf.imageSieve_mem (topology T) p.hom (sec x)
  obtain ⟨P, d, u, k, e'⟩ := exists_sec a
  exact ⟨P, _, u, cover_comp k h, sec_inj (by rw [sec_map, sec_comp, e', NatTrans.naturality_apply, e]; simp)⟩

theorem rep_generates {x : rep.obj E ⟶ Y} {z : rep.obj E ⟶ Z} (h : ∀ {S} (s : S ⟶ E), rep.map s ≫ x = 0 → rep.map s ≫ z = 0)
    {g : X ⟶ rep.obj E} (e : g ≫ x = 0) : g ≫ z = 0 := by
  ext ⟨S⟩ a
  obtain ⟨P, c, s, k, l⟩ := exists_sec (g.hom.app _ a)
  have key {Y} (y : _ ⟶ Y) : sec (rep.map s ≫ y) = Y.obj.map c.op ((g ≫ y).hom.app _ a) := by rw [sec_comp, l, NatTrans.naturality_apply]; rfl
  refine separated k ((key z).symm.trans ?_)
  rw [h s (sec_inj (by rw [key, e]; exact map_zero _))]; exact (map_zero _).symm

theorem within_iff_rep {s : S ⟶ E} {r : R ⟶ E} : Within s r ↔ rep.map s ≫ cokernel.π (rep.map r) = 0 := by
  refine ⟨fun ⟨_, d, u, h, e⟩ => (rep_epi h).1 _ _ (by rw [← Functor.map_comp_assoc, e]; simp), fun e => ?_⟩
  obtain ⟨P, c, u, h, e⟩ := rep_lift (Abelian.factorThruImage (rep.map r)) (kernel.lift _ _ e)
  have : sec (rep.map (c ≫ s)) = sec (rep.map (u ≫ r)) := congrArg sec (by simpa using e =≫ kernel.ι _)
  rw [sec_rep, sec_rep] at this
  obtain ⟨Q, d, k, (e : d ≫ c ≫ s = d ≫ u ≫ r)⟩ := Presheaf.equalizerSieve_mem (topology T) (toSheafify (topology T) _) _ _ this
  exact ⟨Q, _, d ≫ u, cover_comp k h, by simpa⟩

variable [HasBinaryBiproducts T]

theorem exists_relations {r : R ⟶ F} (x : rep.obj E ⟶ cokernel (rep.map r)) :
    ∃ (K : T) (k : K ⟶ E), rep.map k ≫ x = 0 ∧ ∀ {X} {g : X ⟶ _}, g ≫ x = 0 → g ≫ cokernel.π (rep.map k) = 0 := by
  obtain ⟨P, c, f, h, e⟩ := rep_lift (cokernel.π _) x
  obtain ⟨K, k, z, H⟩ := exists_kernel (biprod.fst ≫ f - biprod.snd ≫ r)
  refine ⟨K, k ≫ biprod.fst ≫ c, by simpa [e] using congrArg (rep.map · ≫ cokernel.π (rep.map r)) z, rep_generates fun s z => ?_⟩
  obtain ⟨_, d, t, h, l⟩ := cover_pull s h
  obtain ⟨_, d', u, h', l'⟩ : Within (t ≫ f) r := within_iff_rep.2 (by simpa [z, e] using congrArg (rep.map · ≫ x) l.symm)
  obtain ⟨_, d'', v, h'', l''⟩ := H (biprod.lift (d' ≫ t) u) (by simp [l'])
  exact within_iff_rep.1 ⟨_, _, v, cover_comp h'' (cover_comp h' h), by simp [← post22 l'', l]⟩

variable (T) in
structure Formal where
  {R E : T}
  r : R ⟶ E

namespace Formal

abbrev sheaf (M : Formal T) := cokernel (rep.map M.r)

instance : SmallCategory (Formal T) := inferInstanceAs (Category (InducedCategory _ sheaf))
instance instPreadditive : Preadditive (Formal T) := inferInstanceAs (Preadditive (InducedCategory _ sheaf))

variable (T) in
def inc : Formal T ⥤ AbelianSheaf T := inducedFunctor sheaf

instance : (inc T).Full := InducedCategory.full _
instance : (inc T).Faithful := InducedCategory.faithful _

theorem mem_inc (r : R ⟶ E) (p : rep.obj E ⟶ X) (e : Epi p) (z : rep.map r ≫ p = 0) (φ) (h : p ≫ φ = cokernel.π (rep.map r)) : (inc T).essImage X :=
  ⟨⟨r⟩, ⟨show cokernel (rep.map r) ≅ X from ⟨cokernel.desc _ p z, φ, coequalizer.hom_ext (by simpa), e.1 _ _ (by simp [post21 h])⟩⟩⟩

theorem mem_inc' (h : (inc T).essImage X) : ∃ (R E : T) (r : R ⟶ E), Nonempty (cokernel (rep.map r) ≅ X) := let ⟨M, e⟩ := h; ⟨_, _, M.r, e⟩

instance : (inc T).essImage.IsClosedUnderKernels := ⟨by
  rintro _ ⟨f, ι, l, hX, hY⟩
  obtain ⟨⟨_, E, r, ⟨e⟩⟩, _, F, r', ⟨e'⟩⟩ := And.intro (mem_inc' hX) (mem_inc' hY)
  obtain ⟨K, k, z, H⟩ := exists_relations (cokernel.π _ ≫ e.hom ≫ f ≫ e'.inv)
  obtain ⟨R, s, z', H'⟩ := exists_relations (rep.map k ≫ cokernel.π (rep.map r))
  obtain ⟨p, hp⟩ := kernel.lift' f (rep.map k ≫ cokernel.π _ ≫ e.hom) (by simpa using z =≫ e'.hom)
  have : Epi p := (epi_iff_surjective_up_to_refinements _).2 fun _ y => by
    obtain ⟨_, a, _, x, h⟩ := surjective_up_to_refinements_of_epi (cokernel.π _ ≫ e.hom) (y ≫ kernel.ι f)
    obtain ⟨_, b, _, v, h'⟩ := (ShortComplex.exact_cokernel (rep.map k)).exact_up_to_refinements x (H (by simp [← post33 h]))
    exact ⟨_, b ≫ a, inferInstance, v, equalizer.hom_ext (by simp [hp, h, post22 h'])⟩
  refine (inc T).essImage.prop_of_iso ((kernelIsKernel f).conePointUniqueUpToIso l) ?_
  exact mem_inc s p this (equalizer.hom_ext (by simp [hp, post31 z'])) _
    (Abelian.comp_epiDesc p _ (H' (by simpa using (kernel.ι p ≫= hp =≫ e.inv).symm)))⟩

instance : (inc T).essImage.IsClosedUnderCokernels := ⟨by
  rintro _ ⟨f, ι, l, hX, hY⟩
  obtain ⟨⟨_, E, r, ⟨e⟩⟩, _, F, r', ⟨e'⟩⟩ := And.intro (mem_inc' hX) (mem_inc' hY)
  obtain ⟨P, c, u, h, k⟩ := rep_lift (cokernel.π _) (cokernel.π _ ≫ e.hom ≫ f ≫ e'.inv)
  have := rep_epi h
  obtain ⟨R, s, hs, z, z'⟩ : ∃ (R : T) (s : R ⟶ F), rep.map s ≫ cokernel.π _ ≫ e'.hom ≫ cokernel.π f = 0 ∧ Within r' s ∧ Within u s :=
    ⟨_, biprod.fst ≫ r' + biprod.snd ≫ u, by simp [← post52 k], ⟨_, _, biprod.inl, cover_id _, by simp⟩, _, _, biprod.inr, cover_id _, by simp⟩
  rw [within_iff_rep] at z z'
  refine (inc T).essImage.prop_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso l) ?_
  have : f ≫ e'.inv ≫ cokernel.desc _ _ z = 0 := by rw [← cancel_epi (rep.map c ≫ cokernel.π _ ≫ e.hom)]; simpa [post52 k] using z'
  exact mem_inc (X := cokernel f) s _ inferInstance hs (cokernel.desc f _ this) (by simp)⟩

instance : (inc T).essImage.IsClosedUnderBinaryProducts := .mk' <| by
  rintro _ ⟨G, h⟩
  obtain ⟨⟨_, E, r, ⟨e⟩⟩, _, F, r', ⟨e'⟩⟩ := And.intro (mem_inc' (h ⟨.left⟩)) (mem_inc' (h ⟨.right⟩))
  refine (inc T).essImage.prop_of_iso (biprod.mapIso e e' ≪≫ biprod.isoProd _ _ ≪≫ HasLimit.isoOfNatIso (diagramIsoPair G).symm) ?_
  have z : Within (r ≫ biprod.inl) (biprod.map r r') := ⟨_, _, biprod.inl, cover_id _, by simp⟩
  have z' : Within (r' ≫ biprod.inr) (biprod.map r r') := ⟨_, _, biprod.inr, cover_id _, by simp⟩
  rw [within_iff_rep, Functor.map_comp_assoc] at z z'
  refine mem_inc (biprod.map r r') (biprod.lift (rep.map biprod.fst ≫ cokernel.π _) (rep.map biprod.snd ≫ cokernel.π _))
    (epi_of_epi_fac (f := biprod.desc (rep.map biprod.inl) (rep.map biprod.inr)) (h := biprod.map (cokernel.π _) (cokernel.π _)) ?_) ?_
    (biprod.desc (cokernel.desc _ _ z) (cokernel.desc _ _ z')) ?_
  · apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [← Functor.map_comp_assoc]
  · apply biprod.hom_ext <;> simp [← Functor.map_comp_assoc, -Functor.map_comp] <;> simp
  · simp [← Functor.map_comp_assoc, -Functor.map_comp, ← Preadditive.add_comp, ← Functor.map_add]

variable [Nonempty T]

instance : (inc T).essImage.ContainsZero := let ⟨E⟩ := ‹Nonempty T›; ⟨cokernel (rep.map (𝟙 E)), isZero_cokernel_of_epi _, ⟨𝟙 E⟩, ⟨.refl _⟩⟩

instance : Abelian (Formal T) :=
  have : (inc T).essImage.IsClosedUnderFiniteProducts := .mk'
  have : HasFiniteProducts (Formal T) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (inc T).toEssImage⟩
  { abelianOfEquivalence (inc T).toEssImage with toPreadditive := inferInstance }

end Formal
end GaussianFoundations.Cat.Build
end
end

-- Categories/LimitCategory/FormalCokernelMaps.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Bridge CoverKernelCategory

theorem exists_desc {D : Type} [SmallCategory D] [Abelian D] {A B Q : D} (p : A ⟶ B) [Epi p] (f : A ⟶ Q) (h : ∀ a, el p a = 0 → el f a = 0) :
    ∃ g, p ≫ g = f := ⟨_, Abelian.comp_epiDesc p f (elementMap_ext fun a => by simpa using h _ (by simp [← elementMap_comp₂]))⟩

variable {T : Type} [SmallCategory T] [Preadditive T] [CoverKernelCategory T] {E F R S P : T} {r : R ⟶ E} {s s' : S ⟶ E}

namespace Within
theorem refl : Within r r := ⟨_, _, _, cover_id _, rfl⟩
theorem zero : Within (0 : S ⟶ E) r := by simp [within_iff_rep]
theorem pre {t : P ⟶ S} (h : Within s r) : Within (t ≫ s) r := by simp_all [within_iff_rep]
theorem add (h : Within s r) (k : Within s' r) : Within (s + s') r := by simp_all [within_iff_rep]
end Within

variable [HasBinaryBiproducts T] [Nonempty T] {M N Q : Formal T}
open Formal

instance : (inc T).Additive := ⟨rfl⟩

private def proj (M : Formal T) : rep.obj M.E ⟶ (inc T).obj M := cokernel.π _
private instance : Epi (proj M) := inferInstanceAs (Epi (cokernel.π _))

private def freeIso (E : T) : rep.obj E ≅ (inc T).obj ⟨(0 : E ⟶ E)⟩ := @asIso _ _ _ _ (proj ⟨(0 : E ⟶ E)⟩) (coequalizer.π_of_eq (rep.map_zero _ _))

def free : T ⥤ Formal T where
  obj E := ⟨(0 : E ⟶ E)⟩
  map f := (inc T).preimage ((freeIso _).inv ≫ rep.map f ≫ (freeIso _).hom)
  map_comp _ _ := (inc T).map_injective (by simp)

private def freeIso' (E : T) : rep.obj E ≅ (inc T).obj (free.obj E) := freeIso E

def Formal.gen (M : Formal T) : free.obj M.E ⟶ M := (inc T).preimage ((freeIso' _).inv ≫ proj M)

@[simp] private theorem inc_free (f : E ⟶ F) : (inc T).map (free.map f) = (freeIso' _).inv ≫ rep.map f ≫ (freeIso' _).hom := (inc T).map_preimage _
@[simp] private theorem inc_gen : (inc T).map M.gen = (freeIso' _).inv ≫ proj M := (inc T).map_preimage _

instance : (free (T := T)).Additive := ⟨(inc T).map_injective (by simp)⟩
instance : Epi M.gen := (inc T).epi_of_epi_map (by rw [inc_gen]; infer_instance)

theorem gen_free : (free.obj E).gen = 𝟙 (free.obj E) := (inc T).map_injective (inc_gen.trans (freeIso E).inv_hom_id)

theorem CoverKernelCategory.Cover.epi (h : Cover r) : Epi (free.map r) := (inc T).epi_of_epi_map (by have := rep_epi h; rw [inc_free]; infer_instance)

theorem within_iff {s : S ⟶ M.E} : Within s M.r ↔ free.map s ≫ M.gen = 0 := by
  refine (within_iff_rep : _ ↔ _ ≫ proj M = 0).trans ?_
  rw [← (inc T).map_eq_zero_iff]; simp; rfl

theorem free_lift (x : free.obj E ⟶ M) : ∃ (P : T) (c : P ⟶ E) (u : _), Cover c ∧ free.map c ≫ x = free.map u ≫ M.gen :=
  let ⟨P, c, u, h, e⟩ := rep_lift (proj M) ((freeIso' E).hom ≫ (inc T).map x); ⟨P, c, u, h, (inc T).map_injective (by simpa)⟩

theorem exists_range (g : M ⟶ free.obj E) : ∃ (S : T) (s : S ⟶ E) (p : _), Epi p ∧ p ≫ g = free.map s := by
  obtain ⟨P, c, u, h, e⟩ := free_lift (M.gen ≫ g)
  exact ⟨P, u, free.map c ≫ M.gen, have := h.epi; inferInstance, by rw [Category.assoc, e, gen_free]; exact Category.comp_id _⟩

theorem exact_free {x : free.obj E ⟶ M} (z : free.map r ≫ x = 0) (h : ∀ {S} (s : S ⟶ E), free.map s ≫ x = 0 → Within s r) :
    Function.Exact (el (free.map r)) (el x) := by
  obtain ⟨K, k, -, hk⟩ := exists_ker x
  obtain ⟨S, s, p, _, e⟩ := exists_range k
  obtain ⟨P, c, u, h, l⟩ := h s (elementMap_ext fun a => by simpa [← e] using hk.apply_apply_eq_zero _)
  refine fun a => ⟨fun m => ?_, by rintro ⟨b, rfl⟩; simp [← elementMap_comp₂, z]⟩
  obtain ⟨a, rfl⟩ := (hk a).1 m
  obtain ⟨a, rfl⟩ := have := h.epi; elements_surjective_of_epi (free.map c ≫ p) a
  exact ⟨el (free.map u) a, by simp only [← elementMap_comp₂, Category.assoc, e, ← Functor.map_comp, l]⟩

theorem exact_gen (M : Formal T) : Function.Exact (el (free.map M.r)) (el M.gen) := exact_free (within_iff.1 .refl) fun _ => within_iff.2

theorem Within.of_zero (h : free.map s = 0) : Within s r := (within_iff (M := ⟨r⟩)).2 (by simp [h])

theorem Within.trans {t : P ⟶ E} (h : Within t s) (k : Within s r) : Within t r := by
  obtain ⟨_, d, u, h, e⟩ := h
  exact within_iff_rep.2 ((rep_epi h).1 _ _ (by rw [← Functor.map_comp_assoc, e, within_iff_rep.1 k.pre, comp_zero]))

theorem Within.of_cover {c : P ⟶ S} (h : Cover c) (k : Within (c ≫ s) r) : Within s r := .trans ⟨_, c, 𝟙 _, h, by simp⟩ k

theorem exact_map_free {f : E ⟶ F} (z : r ≫ f = 0) (h : ∀ {S} (s : S ⟶ E), s ≫ f = 0 → Within s r) :
    Function.Exact (el (free.map r)) (el (free.map f)) := exact_free (by simp [← Functor.map_comp, z]) fun s e =>
  let ⟨_, c, _, k, e⟩ := Within.of_zero (s := s ≫ f) (r := (0 : F ⟶ F)) (by simpa); .of_cover k (h _ (by simpa using e))

def Takes (f : M ⟶ N) (c : P ⟶ M.E) (u : P ⟶ N.E) : Prop := free.map c ≫ M.gen ≫ f = free.map u ≫ N.gen

def Lifts (f : M ⟶ N) (u : M.E ⟶ N.E) : Prop := M.gen ≫ f = free.map u ≫ N.gen

variable {f f' : M ⟶ N} {g : N ⟶ Q}

theorem exists_takes (f : M ⟶ N) : ∃ (P : T) (c : P ⟶ _) (u : _), Cover c ∧ Takes f c u := free_lift _

namespace Takes
variable {c : P ⟶ M.E} {u u' : P ⟶ N.E}

theorem id : Takes (𝟙 M) c c := by simp [Takes]
theorem comp {v} (h : Takes f c u) (k : Takes g u v) : Takes (f ≫ g) c v := ((post32 (h : _ = _)) g).trans k
theorem pre (h : Takes f c u) (t : S ⟶ P) : Takes f (t ≫ c) (t ≫ u) := by simp_all [Takes]
theorem ext (e : Cover c) (h : Takes f c u) (k : Takes f' c u) : f = f' := (cancel_epi M.gen).1 (e.epi.1 _ _ (Eq.trans h (Eq.symm k)))
theorem within (h : Takes f c u) (k : Within c M.r) : Within u N.r := within_iff.2 (Eq.trans (Eq.symm h) (by simp [post21 (within_iff.1 k)]))

end Takes

theorem exists_takes₂ (f : M ⟶ N) (g : N ⟶ Q) : ∃ (P : T) (c : P ⟶ _) (u v : _), Cover c ∧ Takes f c u ∧ Takes g u v := by
  obtain ⟨_, c, u, h, k⟩ := exists_takes f
  obtain ⟨_, d, v, h', k'⟩ := free_lift (free.map u ≫ N.gen ≫ g)
  exact ⟨_, _, _, v, cover_comp h' h, k.pre d, by simpa [Takes]⟩

namespace Lifts
variable {u u' : M.E ⟶ N.E}

theorem id : Lifts (𝟙 M) (𝟙 _) := by simp [Lifts]
theorem comp {v} (h : Lifts f u) (k : Lifts g v) : Lifts (f ≫ g) (u ≫ v) := by unfold Lifts at *; simp [post22 h, k]
theorem takes (h : Lifts f u) {c : P ⟶ M.E} {v} (e : c ≫ u = v) : Takes f c v := by subst e; simp_all [Lifts, Takes]
theorem ext (h : Lifts f u) (k : Lifts f' u') (e : u = u') : f = f' := (cancel_epi M.gen).1 (Eq.trans h (e ▸ Eq.symm k))

theorem map (u : E ⟶ F) : Lifts (free.map u) u := by unfold Lifts; rw [gen_free, gen_free]; exact (Category.id_comp _).trans (Category.comp_id _).symm

end Lifts

theorem exists_gen_desc (x : free.obj M.E ⟶ N) (z : free.map M.r ≫ x = 0) : ∃ f, M.gen ≫ f = x :=
  exists_desc _ _ fun a e => by obtain ⟨b, rfl⟩ := (exact_gen M a).1 e; simp [← elementMap_comp₂, z]

theorem exists_iso (e : M.E ≅ N.E) (h : Within (M.r ≫ e.hom) N.r) (k : Within (N.r ≫ e.inv) M.r) : ∃ f : M ≅ N, Lifts f.hom e.hom := by
  obtain ⟨f, (h : Lifts f e.hom)⟩ := exists_gen_desc (free.map e.hom ≫ N.gen) (by simpa using within_iff.1 h)
  obtain ⟨g, (k : Lifts g e.inv)⟩ := exists_gen_desc (free.map e.inv ≫ M.gen) (by simpa using within_iff.1 k)
  exact ⟨⟨f, g, (h.comp k).ext .id e.hom_inv_id, (k.comp h).ext .id e.inv_hom_id⟩, h⟩

theorem Takes.isCokernel {c : P ⟶ M.E} {u} {r : R ⟶ N.E} {g : N ⟶ ⟨r⟩} (e : Cover c) (h : Takes f c u) (k : Lifts g (𝟙 N.E)) (l : Within u r)
    (m : ∀ {Q} (x : _ ⟶ Q), free.map N.r ≫ x = 0 → free.map u ≫ x = 0 → free.map r ≫ x = 0) :
    ∃ z : f ≫ g = 0, Nonempty (IsColimit (CokernelCofork.ofπ g z)) := by
  have z : f ≫ g = 0 := (h.comp (k.takes (Category.comp_id _))).ext e (by simp [Takes, (within_iff (M := ⟨r⟩)).1 l])
  have k : N.gen ≫ g = gen ⟨r⟩ := by simpa [Lifts] using k
  have := epi_of_epi_fac k
  refine ⟨z, ⟨CokernelCofork.IsColimit.ofπ' _ _ fun x z => Classical.indefiniteDescription _ ?_⟩⟩
  refine (exists_gen_desc (M := ⟨r⟩) _ (m (N.gen ≫ x) ?_ ?_)).imp fun y e => (cancel_epi N.gen).1 (by rwa [post21 k])
  · simp [post21 ((within_iff (M := N)).1 .refl)]
  · simp [← post32 (h : _ = _), z]

end GaussianFoundations.Cat.Build
end
end

-- CategoriesAndStructures/Defs.lean
section
namespace GaussianFoundations.Statement
open CategoryTheory Filter
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {Z : Flow} (π : Primes Z) (τ : Twists C π.P)
  {W : C} (A : Z → Subobject W)

structure IsCode : Prop where
  constant : IsConstant W
  rank_one : rank W = 1
  subbundle (z) : IsSubbundle (A z)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (A z) (A z') < ε
  height_le : ∃ c, ∀ z, height (A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

def IsLipschitz : Prop := ∃ c, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
  τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p ^ j)) (A z) ≤ c * h

def IsFaithful : Prop := ∀ u, Z.pos u = 0 → (∀ z, A (z * u) = A z) → u = 1

def HasCode : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : Numbers C) (_ : Rules C)
    (τ : Twists C π.P) (W : C) (A : Z → Subobject W), IsCode π τ A ∧ IsLipschitz π τ A ∧ IsFaithful A

def CategoriesGiveWeil : Prop :=
  ∀ (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
    (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (τ : Twists C π.P) (W : C) (A : Z → Subobject W),
    Z.Lie → π.Independent → IsCode π τ A → IsLipschitz π τ A → IsFaithful A → π.WeilInequality

end GaussianFoundations.Statement
end

